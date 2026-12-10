use super::function::code_names;

pub(super) fn definitions(code: &str) -> String {
    let names_in_code: rustc_hash::FxHashSet<&str> = code_names(code).collect();
    let mut definitions = String::from("#include <stdint.h>\n\n");
    for (names, header) in [
        (&["bool", "true", "false"][..], "stdbool.h"),
        (&["size_t", "ptrdiff_t", "NULL", "wchar_t"][..], "stddef.h"),
    ] {
        if names.iter().any(|name| names_in_code.contains(name)) {
            definitions.push_str(&format!("#include <{header}>\n\n"));
        }
    }
    for name in [
        "isunordered",
        "NAN",
        "INFINITY",
        "fma",
        "fmaf",
        "sqrt",
        "sqrtf",
        "fabs",
        "fabsf",
        "trunc",
        "truncf",
        "rint",
        "rintf",
        "round",
        "roundf",
        "floor",
        "floorf",
        "ceil",
        "ceilf",
    ] {
        if names_in_code.contains(name) {
            definitions.push_str("#include <math.h>\n\n");
            break;
        }
    }
    if names_in_code.contains("FILE") && !code.contains("#include <wchar.h>") {
        definitions.push_str("#include <stdio.h>\n\n");
    }
    if names_in_code.contains("DIR") {
        definitions.push_str("typedef struct vlk_directory DIR;\n\n");
    }
    // The system headers the code includes may define these types already.
    if [
        "pthread_mutex_t",
        "pthread_mutexattr_t",
        "pthread_attr_t",
        "pthread_t",
        "pthread_key_t",
        "pid_t",
        "ssize_t",
        "off_t",
    ]
    .iter()
    .any(|name| names_in_code.contains(name))
    {
        definitions.push_str("#include <sys/types.h>\n\n");
    }
    super::prelude::section(&definitions)
}

pub(super) fn prototype(
    name: &str,
    prototype: &vlk_prototypes::prototypes::Prototype,
    format: Option<vlk_base::target::Format>,
) -> String {
    if let Some(header) = declaration_header(name, format) {
        return format!("#include <{header}>\n");
    }
    let mut records = Vec::new();
    for ty in prototype.params.iter().chain([&prototype.ret]) {
        if let Some(record) = vlk_prototypes::prototypes::record_name(ty) {
            records.push(format!("{record}; "));
        }
    }
    records.sort();
    records.dedup();
    let mut params = prototype
        .params
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    if !params.is_empty() && prototype.variadic {
        params.push_str(", ...");
    } else if params.is_empty() && !prototype.variadic {
        params.push_str("void");
    }
    // Parentheses keep function-like macros in host headers from expanding declarations.
    let text = super::declaration(&prototype.ret, &format!("({name})({params})"));
    format!("{}{text};\n", records.concat())
}

pub(super) fn declaration_header(
    name: &str,
    format: Option<vlk_base::target::Format>,
) -> Option<&'static str> {
    if name == "malloc_type_malloc" && format == Some(vlk_base::target::Format::MachO) {
        return Some("malloc/malloc.h");
    }
    if matches!(
        format,
        Some(vlk_base::target::Format::Pe | vlk_base::target::Format::Coff)
    ) {
        return None;
    }
    match name {
        "printf" | "fprintf" | "sprintf" | "snprintf" | "scanf" | "fscanf" | "sscanf"
        | "vprintf" | "vfprintf" | "vsprintf" | "vsnprintf" | "vscanf" | "vfscanf" | "vsscanf"
        | "puts" | "putchar" | "fputs" | "fputc" | "getchar" | "fgetc" | "fgets" | "fopen"
        | "fclose" | "fread" | "fwrite" | "fflush" | "perror" | "getline" | "getdelim" => {
            Some("stdio.h")
        }
        "memset" | "memcpy" | "memmove" | "memcmp" | "strlen" | "strnlen" | "strcmp"
        | "strncmp" | "strcpy" | "strncpy" | "strchr" | "strrchr" | "strstr" | "strdup" => {
            Some("string.h")
        }
        "read" | "write" | "close" | "execv" | "execvp" | "execve" | "getopt" | "fork"
        | "getpid" | "sleep" | "usleep" | "_exit" | "syscall" => Some("unistd.h"),
        "open" | "openat" | "fcntl" | "creat" => Some("fcntl.h"),
        "signal" | "raise" | "kill" => Some("signal.h"),
        // Their Mach-O prototypes spell the stack and set types by Darwin's own names.
        "sigaltstack" | "sigemptyset" | "sigfillset" | "sigaddset" | "sigdelset"
        | "sigismember" | "sigprocmask"
            if format != Some(vlk_base::target::Format::MachO) =>
        {
            Some("signal.h")
        }
        "err" | "errx" | "warn" | "warnx" | "verr" | "verrx" | "vwarn" | "vwarnx" => Some("err.h"),
        "malloc" | "calloc" | "realloc" | "free" | "abort" | "exit" | "atoi" | "strtol"
        | "strtoul" | "strtoll" | "strtoull" | "strtod" | "strtof" | "abs" => Some("stdlib.h"),
        _ => None,
    }
}
