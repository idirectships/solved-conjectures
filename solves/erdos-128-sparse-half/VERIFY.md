# Verification Guide

## 1. Exact Zero-Float Python Verifier

Requires Python 3.10+ (standard library only: `fractions`, `math.isqrt`, `itertools`, `functools`, `collections`, `concurrent.futures`; tested in isolated mode `-I -S`).

### Main Certificate

```sh
python3 -I -S hard_certificate_v2.py
```

Expected exit status: `0`. Output matches [`RUN_MAIN.txt`](./RUN_MAIN.txt) byte-for-byte:

```text
weighted Andrasfai A3 1/50 chains 5040
two-pentagon mixtures 1/50 relations 25531
dense 65 {'budget': 44, 'profile': 21}
general 50422 {'budget': 22, 'covariance': 228, 'cross-budget': 1, 'densification': 30736, 'edge-root': 273, 'larger-side': 1211, 'moment': 48, 'pool-size': 1, 'profile': 43, 'regular': 260, 'root': 463, 'row-variance': 14330, 'signed-cut': 2806}
universal bound 2449/100000 improvement 3/50000 gap 449/100000
```

### Negative Control (`--mutate`)

```sh
python3 -I -S hard_certificate_v2.py --mutate
```

Expected exit status: `1`. Disabling the five-position cubic Gram saving leaves the exact singleton $(x, j, Z) = (51/125, 179/5000, 241/500)$ uncovered, matching [`RUN_MUTATE.txt`](./RUN_MUTATE.txt) byte-for-byte:

```text
uncovered singleton x=51/125, j=179/5000, Z=241/500
```

## 2. AST Zero-Float Audit

An automated Python `ast` scan of `hard_certificate_v2.py`, `certificate.py`, and `audit.py` confirms **0** `float` or `complex` literals and **0** calls to `float()`, `complex()`, or `sqrt()`. All square-root upper bounds use outward-rounded integer square roots (`math.isqrt` at scale $10^{10}$ in `certificate.sqrt_up`).

## 3. Manuscript Compilation

```sh
tectonic paper.tex
```

Compiles cleanly to `paper.pdf` with `0` errors, `0` warnings, and `0` overfull/underfull boxes.

## 4. SHA-256 Digests

```text
bb35546b1e81e22d955a07945a095cacc9c2f813078c4163437338acfff15ff4  README.md
9ef3e44bd45657abd15b00fa98e2c174867b200b945248612fa3b95410286c6e  RUN_MAIN.txt
dc1a0da22e85b0af076f5d929777b4ccf67445d1331dae009ae7533c009a98f4  RUN_MUTATE.txt
fc0b9a040835785b05bcbe2c96e60dd9cbb7228eece955a3f08d03f5dd02d1ec  audit.hpp
cf88313716a3bd0f436fc9ccd98bfa3c7c693236956aafd567aa52a796969845  audit.py
f4c01a869b58fa959f0f3b74fdc98d3eaefb01b48459576d212539a8de86fa38  certificate.py
2642fc641e7cc11948963206dae4299e36f2c0e3189bb69d2571d2121f8ee3b7  hard_certificate_v2.py
a26a294735b8e76a76a8480d7f40628c3dedaf45d85366aac4f6374d399fa62f  paper.pdf
155be307c6a8a151b03985abb437bbdbb757e732044f73780753d0647e31e54a  paper.tex
01f6df7d24262b9ff6de4f7df333e41150299d9f6d5351739872526113f5b427  rational.hpp
d045bc957ba60a136792d536659602d3e94f666ea52b06749a0b1f627a0eb87e  verify.cpp
```
