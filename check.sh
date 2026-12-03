#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  /bin/sh .chrono-harness/ci/install.sh
  export PATH="$PWD/.chrono-harness/bin:$PATH"
  export CHRONO_CHECK_SOURCE=${CHRONO_CHECK_SOURCE:-local}
  exec .chrono-harness/bin/chrono-harness check
fi
if [[ $# -ne 1 || $1 != --native ]]; then
  echo 'usage: ./check.sh [--native]' >&2
  exit 2
fi
scratch_root=$(pwd -P)/.chrono-harness/state/native-check
mkdir -p "$scratch_root"
scratch=$(mktemp -d "$scratch_root/check.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR="$scratch"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$scratch/cargo}"
cargo fmt --check --manifest-path crates/host-release/Cargo.toml
product=crates/host-release/Cargo.toml
if [ "$(uname -s)" = Linux ]; then
  cat > "$scratch/trace-cc" <<'LINKER'
#!/bin/sh
trace=$(mktemp "$TMPDIR/link-trace.XXXXXXXX")
printf '%s\n' "$@" > "$trace.argv"
/usr/bin/cc -Wl,--trace "$@" > "$trace"
status=$?
cat "$trace"
exit "$status"
LINKER
  chmod 700 "$scratch/trace-cc"
  export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }-C linker=$scratch/trace-cc"
fi
export RUSTC_LOG=rustc_codegen_ssa::back::link=info
cargo build --locked --message-format=json-render-diagnostics --manifest-path "$product" > "$scratch/build.jsonl" 2>"$scratch/product-link.log" || { status=$?; cat "$scratch/product-link.log" >&2; exit "$status"; }
cargo fmt --check --manifest-path crates/host-release-tests/Cargo.toml
coverage_failure() {
  echo "E_VERUS_COVERAGE: $*" >&2
  exit 1
}

# The CLI root participates in the proof and is compiled as Cargo's binary target.
executable=$(chrono-harness compiler-output-v1 select-cargo-bin \
  "$(pwd -P)/$product" "$(pwd -P)/crates/host-release/src/main.rs" < "$scratch/build.jsonl") ||
  coverage_failure "native release entry was not identified"
test -x "$executable" || coverage_failure "native release executable is missing"
CHRONO_HOST_RELEASE_TEST_EXE="$executable" \
  cargo test --locked --manifest-path crates/host-release-tests/Cargo.toml 2>"$scratch/tests-link.log" || { status=$?; cat "$scratch/tests-link.log" >&2; exit "$status"; }

# Read the exact library selected by Cargo in the build of the tested executable.
stem=$(chrono-host-bootstrap select-native-cargo-library "$(pwd -P)/$product" "$scratch/build.jsonl") ||
  coverage_failure "native library was not identified"
chrono-host-bootstrap check-compiler-sources native "$stem" \
  src/lib.rs src/bootstrap.rs src/files.rs src/verified_recipe.rs src/codec.rs src/identity.rs src/verified_delivery.rs src/version_order.rs src/recipe.rs src/registrations.rs \
  src/local.rs src/frontend.rs src/evidence.rs src/execution.rs src/receipt.rs src/preview.rs \
  src/process.rs src/source_history.rs src/release_document.rs src/transport.rs src/staging.rs src/delivery.rs src/publication.rs src/template_run.rs src/roadmap.rs ||
  coverage_failure "native library differs from required sources"

src=crates/host-release/src
tests=crates/host-release-tests/tests
included="$tests/../../host-release/src"

chrono-host-bootstrap check-compiler-sources proof .chrono-harness/state/release-proofs/verify.release-recipe.rlib "$src/verified_recipe.rs" "$src/bootstrap.rs" "$src/codec.rs" "$src/main.rs" "$src/committed.rs" \
  "$src/evidence.rs" "$src/execution.rs" "$src/files.rs" "$src/frontend.rs" "$src/local.rs" \
  "$src/receipt.rs" "$src/recipe.rs" \
  "$src/preview.rs" "$src/registrations.rs" "$src/release_document.rs" "$src/source_history.rs" "$src/staging.rs" "$src/transport.rs" \
  "$src/delivery.rs" "$src/publication.rs" \
  "$src/observed.rs" "$src/process.rs" "$src/template_run.rs" "$src/version_order.rs" "$src/roadmap.rs" "$src/verified_delivery.rs" "$src/identity.rs"
chrono-host-bootstrap check-compiler-sources proof .chrono-harness/state/release-proofs/verify.release-recipe-tests.rlib "$tests/verified_recipe.rs" "$included/verified_recipe.rs" "$included/bootstrap.rs" "$included/codec.rs" \
  "$included/main.rs" "$included/committed.rs" "$included/evidence.rs" "$included/execution.rs" \
  "$included/files.rs" "$included/frontend.rs" "$included/local.rs" "$included/receipt.rs" \
  "$included/recipe.rs" "$included/preview.rs" "$included/registrations.rs" \
  "$included/release_document.rs" "$included/source_history.rs" "$included/staging.rs" "$included/transport.rs" "$included/delivery.rs" \
  "$included/publication.rs" "$included/observed.rs" "$included/process.rs" "$included/template_run.rs" "$included/version_order.rs" "$included/roadmap.rs" "$included/verified_delivery.rs" "$included/identity.rs" \
  "$tests/originals.rs" "$tests/query_tool.rs" \
  "$tests/proof_support/host-release/publication.rs" "$tests/proof_support/host-release/recipe.rs" \
  "$tests/proof_support/host-release/support/execution.rs" "$tests/proof_support/host-release/support/failure_case.rs" \
  "$tests/proof_support/host-release/support/frontend.rs" "$tests/proof_support/host-release/staging.rs" \
  "$tests/proof_support/host-release/support/release_tool.rs" "$tests/proof_support/host-release/support/../../../../../../check.sh"

python3 - "$scratch/product-link.log" "$scratch/tests-link.log" <<'OBSERVE'
import hashlib
import json
from pathlib import Path
import os
import re
import shlex
import shutil
import subprocess
import sys

def command(*args):
    return subprocess.check_output(args, text=True).strip()

def observe(path):
    path = Path(path).absolute()
    if not path.is_file():
        print(json.dumps({"missing": str(path)}))
        return
    links = []
    resolved = Path(path.anchor)
    for part in path.parts[1:]:
        resolved = resolved / part
        while resolved.is_symlink():
            target = os.readlink(resolved)
            links.append([str(resolved), target])
            resolved = Path(os.path.normpath(resolved.parent / target))
    with path.open("rb") as f:
        digest = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
    print(json.dumps({"path": str(path), "resolved": str(resolved),
                      "links": links, "length": path.stat().st_size, "sha256": digest.hexdigest()}))

paths = set()
sysroot = Path(command("rustc", "--print", "sysroot"))
sdk = Path(command("xcrun", "--show-sdk-path")) if sys.platform == "darwin" else None
system_libraries = set()
link_commands = 0
for log in sys.argv[1:]:
    for line in Path(log).read_text().splitlines():
        if "rustc_codegen_ssa::back::link " not in line or "-o" not in line:
            continue
        argv = shlex.split(line)
        link_commands += 1
        for index, arg in enumerate(argv):
            if arg.startswith(str(sysroot) + "/") and Path(arg).is_file():
                paths.add(arg)
            if arg.startswith("-l") and len(arg) > 2:
                system_libraries.add(arg[2:])
            if arg == "-isysroot":
                sdk = Path(argv[index + 1])
print(json.dumps({"link_commands": link_commands, "sysroot": str(sysroot),
                  "sdk": str(sdk), "libraries": sorted(system_libraries)}))
if sdk:
    for tool in ("cc", "clang", "ld", "ar"):
        paths.add(command("xcrun", "--find", tool))
else:
    trace_dir = Path(sys.argv[1]).parent
    traces = list(trace_dir.glob("link-trace.*"))
    print(json.dumps({"actual_link_driver_calls": sum(p.suffix == ".argv" for p in traces)}))
    for trace in traces:
        for line in trace.read_text().splitlines():
            path = Path(line.strip().split("(", 1)[0])
            if path.is_absolute() and path.is_file() and not str(path).startswith(str(Path(sys.argv[1]).parent) + "/"):
                paths.add(os.path.normpath(path))
    for name in ("cc", "ld", "as", "ar"):
        path = shutil.which(name)
        if path:
            paths.add(path)
    paths.add(command("/usr/bin/cc", "-print-prog-name=collect2"))
for tool in ("cargo", "rustc", "rustfmt"):
    paths.add(command("rustup", "which", tool))
for tool in ("git", "bash", "rustup", "cargo", "rustc", "mise", "cc", "ar", "verus", "chrono-host-bootstrap"):
    tool_path = shutil.which(tool)
    if tool_path:
        paths.add(tool_path)
paths.update(("/bin/bash", "/usr/bin/git"))
# The same absolute Git program identifies both macOS host policies.
print(json.dumps({"system_git_version": command("/usr/bin/git", "--version")}))
for name in sorted(system_libraries) if sdk else []:
    path = sdk / "usr/lib" / ("lib" + name + ".tbd")
    paths.add(str(path))
    if path.is_file():
        for install_name in re.findall(r"/usr/lib/system/lib[A-Za-z0-9_+.\-]+[.]dylib", path.read_text()):
            member = sdk / (install_name[1:-len(".dylib")] + ".tbd")
            paths.add(str(member))
verus = Path(shutil.which('verus')).resolve()
bundle = ['verus','rust_verify','z3','vstd.vir','libvstd.rlib','libverus_builtin.rlib']
bundle += ['libverus_builtin_macros','libverus_state_machines_macros']
suffix = '.dylib' if sdk else '.so'
bundle = [item + suffix if item.endswith('macros') else item for item in bundle]
paths.update(str(verus.parent / item) for item in bundle)
paths.update(str(path) for path in (sysroot / 'lib').glob('librustc_driver-*'))
print(json.dumps({'verus_dir':str(verus.parent),'versions':{tool:command(tool,'--version') for tool in ('/bin/bash','cargo','rustc','rustfmt','rustup','verus')}}))
for path in sorted(paths):
    observe(path)
OBSERVE
