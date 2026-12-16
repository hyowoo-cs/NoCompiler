#!/usr/bin/env bash
set -euo pipefail

tool=${NOCOMPILER:-nocompiler}
clang=${CLANG:-clang}
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT

assemble() {
    local arch=$1 file=$2
    shift 2
    "$clang" --target="$arch" "$@" -c -x assembler "$file.s" -o "$file.o"
}

asm_source() {
    local arch=$1 body=$2
    printf '.text\n.globl sample\n.type sample, %%function\n'
    if [[ $arch == thumb* ]]; then
        printf '.thumb\n.thumb_func\n'
    fi
    printf 'sample:\n%s\n.size sample, .-sample\n' "$body"
}

case_files() {
    local prefix=$1 arch=$2 left=$3 right=$4
    shift 4
    local file body
    for file in left right; do
        body=$left
        [[ $file == left ]] || body=$right
        asm_source "$arch" "$body" > "$out/$prefix-$file.s"
        assemble "$arch" "$out/$prefix-$file" "$@"
    done
    "$tool" equiv object inspect "$out/$prefix-left.o:sample"
    printf '%s\n' "$right" > "$out/$prefix-snippet.s"
    "$tool" equiv prove "$out/$prefix-left.o:sample" "$out/$prefix-snippet.s" --in-place \
        --patched "$out/$prefix-proved.o"
    "$tool" equiv prove "$out/$prefix-left.o:sample" "$out/$prefix-proved.o:sample" --in-place
    llvm-ar rcsD "$out/$prefix.a" "$out/$prefix-left.o"
    "$tool" equiv prove "$out/$prefix.a:$prefix-left.o:sample" "$out/$prefix-right.o:sample" \
        --in-place --patched "$out/$prefix-proved.a"
    "$tool" equiv prove "$out/$prefix.a:sample" "$out/$prefix-proved.a:sample" --in-place
    "$tool" equiv object patch "$out/$prefix.a:sample" "$out/$prefix-right.o:sample" \
        --patched "$out/$prefix-tool-patched.a"
    cmp "$out/$prefix-proved.a" "$out/$prefix-tool-patched.a"
}

case_files rv64 riscv64-unknown-elf 'addi zero, zero, 1' 'addi zero, zero, 0' -march=rv64g -mno-relax
case_files rvc riscv64-unknown-elf '.half 0x0005' 'c.nop' -march=rv64gc -mno-relax
case_files a64 aarch64-none-elf 'orr xzr, x3, x4' 'orr xzr, x0, x2'
case_files thumb thumbv7em-none-eabi $'ldr r0, [r7, #8]!\nldr r1, [r7, #4]' $'ldrd r0, r1, [r7, #8]!\nnop' -mcpu=cortex-m7

reject() {
    local reason=$1
    shift
    if "$@" > "$out/reject.log" 2>&1; then
        echo "unexpected success: $*" >&2
        return 1
    fi
    if ! rg -q "$reason" "$out/reject.log"; then
        cat "$out/reject.log" >&2
        return 1
    fi
}

for name in rv64 a64 thumb; do
    case "$name" in
        rv64) arch=riscv64-unknown-elf; command='call external'; flags=(-march=rv64g -mno-relax);;
        a64) arch=aarch64-none-elf; command='bl external'; flags=();;
        thumb) arch=thumbv7em-none-eabi; command='bl external'; flags=(-mcpu=cortex-m7);;
    esac
    asm_source "$arch" "$command" > "$out/$name-call.s"
    assemble "$arch" "$out/$name-call" "${flags[@]}"
    reject 'overlaps relocation' "$tool" equiv object patch "$out/$name-call.o:sample" \
        "$out/$name-right.o:sample" --patched "$out/$name-call-patched.o"
    asm_source "$arch" '.word external' > "$out/$name-data.s"
    assemble "$arch" "$out/$name-data" "${flags[@]}"
    reject 'overlaps relocation' "$tool" equiv object patch "$out/$name-data.o:sample" \
        "$out/$name-right.o:sample" --patched "$out/$name-data-patched.o"
    case "$name" in
        rv64) body='addi zero, zero, 1'; patch_size=4;;
        a64) body='orr xzr, x0, x1'; patch_size=4;;
        thumb) body=$'ldr r0, [r7, #8]!\nldr r1, [r7, #4]'; patch_size=6;;
    esac
    asm_source "$arch" "$(printf '%s\n%s\n.word external' "$body" "$command")" \
        > "$out/$name-near-relocations.s"
    assemble "$arch" "$out/$name-near-relocations" "${flags[@]}"
    "$tool" equiv prove "$out/$name-near-relocations.o:sample" "$out/$name-right.o:sample" \
        --in-place --object-size "$patch_size" --patched "$out/$name-near-relocations-patched.o"
done
assemble riscv64-unknown-elf "$out/rv64-call" -march=rv64g -mrelax
reject 'ALIGN/RELAX' "$tool" equiv object patch "$out/rv64-call.o:sample" \
    "$out/rv64-right.o:sample" --patched "$out/rv64-call-relax-patched.o"

for name in rv64 a64 thumb; do
    case "$name" in
        rv64)
            arch=riscv64-unknown-elf; branch='.word 0x0040006f'; flags=(-march=rv64g -mno-relax)
            head='addi zero, zero, 1'; patch_size=4;;
        a64)
            arch=aarch64-none-elf; branch='b 1f'; flags=()
            head='orr xzr, x0, x1'; patch_size=4;;
        thumb)
            arch=thumbv7em-none-eabi; branch='b 1f'; flags=(-mcpu=cortex-m7)
            head=$'ldr r0, [r7, #8]!\nldr r1, [r7, #4]'; patch_size=6;;
    esac
    asm_source "$arch" "$(printf '%s\n%s\n1: nop' "$head" "$branch")" > "$out/$name-branch.s"
    assemble "$arch" "$out/$name-branch" "${flags[@]}"
    "$tool" equiv prove "$out/$name-branch.o:sample" "$out/$name-branch.o:sample" --in-place
    "$tool" equiv prove "$out/$name-branch.o:sample" "$out/$name-right.o:sample" \
        --in-place --object-size "$patch_size" --patched "$out/$name-branch-patched.o"
done
printf '.text\n.globl sample\n.type sample, %%function\nsample:\nadr x0, 1f\n1:\n.size sample, .-sample\n' > "$out/a64-dependent.s"
assemble aarch64-none-elf "$out/a64-dependent"
reject 'no placement-independent semantic derivation' "$tool" equiv prove \
    "$out/a64-dependent.o:sample" "$out/a64-right.o:sample" --in-place --patched "$out/a64-dependent-patched.o"
