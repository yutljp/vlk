//! The C printed for each function of the vectorized-loop fixtures, run on
//! an Armv7 processor beside the fixture's own machine code, loaded at its
//! address: both get the same arguments and buffers, which must agree
//! afterwards.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

/// The element counts each function runs with: none, the scalar tail
/// alone, and the vector loop with and without a tail.
const COUNTS: [u32; 9] = [0, 1, 3, 4, 8, 15, 16, 33, 100];
const BUFFER_BYTES: usize = 4096;

/// A function of the source: its return type, name and parameter types.
struct Prototype {
    returns: String,
    name: String,
    parameters: Vec<String>,
}

fn prototypes(source: &str) -> Vec<Prototype> {
    source
        .lines()
        .filter(|line| line.starts_with(char::is_alphabetic) && line.ends_with(") {"))
        .map(|line| {
            let (head, rest) = line.split_once('(').unwrap();
            let (returns, name) = head.rsplit_once(' ').unwrap();
            let parameters = rest
                .trim_end_matches(") {")
                .split(", ")
                .map(|parameter| {
                    let (kind, _) = parameter.rsplit_once(' ').unwrap();
                    let pointer = parameter.contains('*');
                    format!(
                        "{}{}",
                        kind.trim_end_matches('*').trim(),
                        if pointer { " *" } else { "" }
                    )
                })
                .collect();
            Prototype {
                returns: returns.to_owned(),
                name: name.to_owned(),
                parameters,
            }
        })
        .collect()
}

/// The harness: each function called with the same arguments and buffer
/// contents as fixture code and as printed C, reporting the first
/// difference.
fn harness(functions: &[(Prototype, u64, String)]) -> String {
    let mut code = format!(
        r#"#include <stdint.h>
struct block {{ int words[8]; }};
extern void vlk_write(int, const void *, int);
static uint64_t state;
static uint32_t next(void) {{
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return (uint32_t)(state >> 16);
}}
static void say(const char *text, uint32_t value) {{
    char line[64]; int length = 0;
    while (*text) line[length++] = *text++;
    for (int shift = 28; shift >= 0; shift -= 4) line[length++] = "0123456789abcdef"[(value >> shift) & 15];
    line[length++] = '\n';
    vlk_write(1, line, length);
}}
static unsigned char native[6][{BUFFER_BYTES}] __attribute__((aligned(16)));
static unsigned char printed[6][{BUFFER_BYTES}] __attribute__((aligned(16)));
static void fill(void) {{
    for (int buffer = 0; buffer < 6; buffer++)
        for (int at = 0; at < {BUFFER_BYTES}; at++)
            native[buffer][at] = printed[buffer][at] = (unsigned char)next();
}}
static int same(void) {{
    for (int buffer = 0; buffer < 6; buffer++)
        for (int at = 0; at < {BUFFER_BYTES}; at++)
            if (native[buffer][at] != printed[buffer][at]) {{
                say("buffer ", buffer);
                say("byte ", at);
                say("fixture ", native[buffer][at]);
                say("printed ", printed[buffer][at]);
                return 0;
            }}
    return 1;
}}
"#
    );
    let mut calls = String::new();
    for (index, (prototype, address, signature)) in functions.iter().enumerate() {
        let name = &prototype.name;
        writeln!(code, "{signature};").unwrap();
        let parameters = prototype.parameters.join(", ");
        writeln!(
            code,
            "typedef {} (*native_{name}_t)({parameters});",
            prototype.returns
        )
        .unwrap();
        let printed_parameters: Vec<String> = signature
            .split_once('(')
            .unwrap()
            .1
            .trim_end_matches(')')
            .split(", ")
            .map(|parameter| {
                let (kind, _) = parameter.rsplit_once([' ', '*']).unwrap();
                let pointer = parameter.matches('*').count();
                format!(
                    "{}{}",
                    kind.trim_end_matches(['*', ' ']),
                    " *".repeat(pointer)
                )
            })
            .collect();
        let mut native_arguments = Vec::new();
        let mut printed_arguments = Vec::new();
        let mut buffer = 0;
        for (kind, printed_kind) in prototype.parameters.iter().zip(&printed_parameters) {
            let (native, printed) = if kind.ends_with('*') {
                buffer += 1;
                (
                    format!("({kind})native[{}]", buffer - 1),
                    format!("({printed_kind})(uintptr_t)printed[{}]", buffer - 1),
                )
            } else if kind == "int" && native_arguments.len() + 1 == prototype.parameters.len() {
                ("(int)count".to_owned(), format!("({printed_kind})count"))
            } else {
                (
                    format!("({kind})scalar"),
                    format!("({printed_kind})({kind})scalar"),
                )
            };
            native_arguments.push(native);
            printed_arguments.push(printed);
        }
        let call = |function: String, arguments: &[String]| {
            format!("{function}({})", arguments.join(", "))
        };
        let native_call = call(
            format!("((native_{name}_t){address:#x})"),
            &native_arguments,
        );
        let printed_call = call(format!("printed_{name}"), &printed_arguments);
        let compare = if prototype.returns == "void" {
            format!("{native_call}; {printed_call};")
        } else {
            format!(
                "{returns} a = {native_call}; {returns} b = ({returns}){printed_call}; if (a != b && !(a != a && b != b)) {{ say(\"{name} returns differ, count \", count); return {}; }}",
                index + 1,
                returns = prototype.returns
            )
        };
        writeln!(
            calls,
            "    for (int count_index = 0; count_index < {}; count_index++) for (int trial = 0; trial < 4; trial++) {{\n        uint32_t count = counts[count_index]; uint32_t scalar = next(); fill();\n        {{ {compare} }}\n        if (!same()) {{ say(\"{name} differs, count \", count); return {}; }}\n    }}",
            COUNTS.len(),
            index + 1
        )
        .unwrap();
    }
    let counts: Vec<String> = COUNTS.iter().map(u32::to_string).collect();
    write!(
        code,
        "int check(void) {{\n    static const uint32_t counts[] = {{ {} }};\n    state = 0x9e3779b97f4a7c15;\n{calls}\n    return 0;\n}}\n",
        counts.join(", ")
    )
    .unwrap();
    code
}

fn build(arguments: &[&str], inputs: &[&Path], output: &Path) {
    let build = Command::new("clang")
        .args([
            "--target=armv7a-linux-gnueabihf",
            "-mfpu=vfpv3",
            "-mfloat-abi=hard",
            "-ffp-contract=off",
            "-ffreestanding",
            "-fno-builtin",
            "-nostdlib",
            "-static",
            "-O2",
        ])
        .args(arguments)
        .args(inputs)
        .arg("-o")
        .arg(output)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
}

#[test]
fn vectorized_loop_printed_c_matches_arm_linux() {
    let Some(runner) = super::ARM32.runner() else {
        return;
    };
    let root = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let scratch = root.join("target/arm32-printed-vectors");
    fs::create_dir_all(scratch.join("include")).unwrap();
    // The printed C includes <math.h>, which a target without a C library
    // lacks; the compiler's own functions stand in for the ones it uses.
    fs::write(
        scratch.join("include/math.h"),
        "#define fabsf __builtin_fabsf\n#define fabs __builtin_fabs\n#define sqrtf __builtin_sqrtf\n#define sqrt __builtin_sqrt\n#define isunordered __builtin_isunordered\n#define isnan __builtin_isnan\n",
    )
    .unwrap();
    let source = fs::read_to_string(root.join("tests/cases/arm32/vectors.c")).unwrap();
    fs::write(
        scratch.join("start.s"),
        ".syntax unified\n.arm\n.text\n.global _start\n_start:\nbl check\nmov r7, #1\nsvc #0\n.global vlk_write\nvlk_write:\npush {r7}\nmov r7, #4\nsvc #0\npop {r7}\nbx lr\n",
    )
    .unwrap();
    for mode in ["arm", "thumb"] {
        let fixture = root.join(format!("tests/fixtures/arm32/vectors.{mode}.O2.elf"));
        let mut binary = vlk::service::Binary::open(&fixture).unwrap();
        let text = binary
            .image()
            .sections
            .iter()
            .find(|section| section.name == ".text")
            .cloned()
            .unwrap();
        let mut functions = Vec::new();
        let mut objects = Vec::new();
        for prototype in prototypes(&source) {
            let address = binary.find(&prototype.name).unwrap().addr;
            let code = binary.decompile(address, None, None).unwrap();
            if code.contains("unsupported") {
                assert!(
                    code.contains("AAPCS32 multiword, floating-point or aggregate declaration"),
                    "{code}"
                );
                continue;
            }
            let definition = format!(" {}(", prototype.name);
            let renamed = code.replace(&definition, &format!(" printed_{}(", prototype.name));
            let signature = renamed
                .lines()
                .find(|line| {
                    line.contains(&format!(" printed_{}(", prototype.name)) && line.ends_with(" {")
                })
                .unwrap()
                .trim_end_matches(" {")
                .to_owned();
            let file = scratch.join(format!("{mode}-{}.c", prototype.name));
            fs::write(&file, &renamed).unwrap();
            let object = scratch.join(format!("{mode}-{}.o", prototype.name));
            // The lane helpers compute exactly in 128 bits, which a 32-bit
            // target lacks; the lanes here are at most 32 bits wide, so 64
            // bits are as exact.
            build(
                &[
                    "-c",
                    "-D__int128=long long",
                    "-isystem",
                    scratch.join("include").to_str().unwrap(),
                ],
                &[&file],
                &object,
            );
            objects.push(object);
            let address = address | u64::from(mode == "thumb");
            functions.push((prototype, address, signature));
        }
        assert!(functions.len() > 40, "{}", functions.len());
        let check = scratch.join(format!("{mode}-check.c"));
        fs::write(&check, harness(&functions)).unwrap();
        // The fixture's code, at the address it was linked for.
        let loaded = scratch.join(format!("{mode}-fixture.s"));
        fs::write(
            &loaded,
            format!(
                ".section .fixture,\"ax\",%progbits\n.incbin \"{}\", {}, {}\n",
                fixture.display(),
                text.file_offset.unwrap(),
                text.size
            ),
        )
        .unwrap();
        let executable = scratch.join(format!("{mode}-check"));
        let mut inputs: Vec<&Path> = objects.iter().map(|object| object.as_path()).collect();
        let start = scratch.join("start.s");
        inputs.extend([check.as_path(), loaded.as_path(), start.as_path()]);
        build(
            &[
                "-fuse-ld=lld",
                "-Wl,-e,_start",
                &format!("-Wl,--section-start=.fixture={:#x}", text.vaddr),
                "-Wl,--section-start=.text=0x400000",
            ],
            &inputs,
            &executable,
        );
        let output = super::ARM32.run(&runner, &scratch, &format!("{mode}-check"));
        assert!(
            output.status.success(),
            "{mode}: {:?}\n{}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        eprintln!("{mode}: {} functions agree", functions.len());
    }
}
