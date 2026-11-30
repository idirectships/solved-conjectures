#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Pair the default Apple compiler with the SDK shipped in the same Xcode.
if [ "$(uname -s)" = Darwin ] && [ -z "${CXX:-}" ] && [ -z "${SDKROOT:-}" ]; then
    compiler=$(xcrun --find clang++)
    sdk=${compiler%/Toolchains/*}/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk
    if [ -d "$sdk" ]; then export SDKROOT="$sdk"; fi
fi
scratch=$(mktemp -d)
trap 'rm -f "$scratch"/twin "$scratch"/*.out "$scratch"/*.err; rmdir "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -pedantic-errors -Wall -Wextra -Werror -O1 \
    -fsanitize=undefined -fno-sanitize-recover=undefined verify.cpp -o "$scratch/twin"
python3 verify.py > "$scratch/python.out"
"$scratch/twin" > "$scratch/cpp.out" 2> "$scratch/cpp.err"
test ! -s "$scratch/cpp.err"
cmp "$scratch/python.out" "$scratch/cpp.out"
cat "$scratch/python.out"
for mutation in ii iii 643; do
    case "$mutation" in
        ii) witness=star-L2 ;;
        iii) witness=K2-L2 ;;
        643) witness=barbell-3 ;;
    esac
    printf 'REJECT %s\n' "$witness" > "$scratch/expected.err"
    for verifier in python cpp; do
        if [ "$verifier" = python ]; then set -- python3 verify.py; else set -- "$scratch/twin"; fi
        status=0
        "$@" --mutate "$mutation" > "$scratch/$verifier.out" 2> "$scratch/$verifier.err" || status=$?
        test "$status" -eq 1
        cmp "$scratch/expected.err" "$scratch/$verifier.err"
    done
    cmp "$scratch/python.out" "$scratch/cpp.out"
    printf 'mutation %s rejected by both at %s\n' "$mutation" "$witness"
done
