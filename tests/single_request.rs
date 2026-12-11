//! A function decompiled alone, from a binary nothing else was asked of,
//! prints as it does when every function of the binary is decompiled.

mod common;

use vlk::service::Binary;

fn alone_matches_whole_binary(fixture: &str) {
    let path = common::fixtures_dir().join(fixture);
    let mut whole = Binary::open(&path).expect("fixture opens");
    let addresses: Vec<u64> = whole.image().functions.keys().copied().collect();
    let text = |result: vlk::error::Result<String>| result.map_err(|error| error.to_string());
    let expected: Vec<_> = whole
        .decompile_many(&addresses, None, None)
        .expect("whole binary decompiles")
        .into_iter()
        .map(text)
        .collect();
    let alone = common::in_parallel(&addresses, |&addr| {
        text(
            Binary::open(&path)
                .expect("fixture opens")
                .decompile(addr, None, None),
        )
    });
    let differing: Vec<String> = std::iter::zip(&addresses, std::iter::zip(&alone, &expected))
        .filter(|(_, (alone, expected))| alone != expected)
        .map(|(addr, _)| format!("{addr:#x}"))
        .collect();
    assert!(
        differing.is_empty(),
        "{fixture}: {} of {} functions print differently alone: {differing:?}",
        differing.len(),
        addresses.len()
    );
}

#[test]
fn go() {
    alone_matches_whole_binary("go_probe");
}

#[test]
fn rust() {
    alone_matches_whole_binary("rust_probe");
}

#[test]
fn rust_stripped_arm64() {
    alone_matches_whole_binary("rust_probe_arm64_stripped");
}

#[test]
fn cpp() {
    alone_matches_whole_binary("cpp_virtual_x64.elf");
}

#[test]
fn cpp_stripped_arm64() {
    alone_matches_whole_binary("cpp_virtual_a64_stripped.elf");
}

#[test]
fn c_debug() {
    alone_matches_whole_binary("arm64_debug.elf");
}
