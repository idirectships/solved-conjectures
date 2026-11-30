# Verification record

Drew Garman · BeaconLight Research / iDirectShips Consulting · November 30, 2026

The release run of `python3 verify_bartnik.py` exited **0** with Python 3.15.2 and NumPy 2.5.5. NumPy is the only third-party dependency. In a Python environment with pip, install it with `python3 -m pip install numpy`.

## Exact calculations

The script contracts the Ricci tensor from the diagonal metric using rational Laurent polynomials in the lapse and its derivatives. It checks the reciprocal-lapse evolution, the boundary geometry, the pointwise calibration inequality and the local divergence identities used in the integrated mass balance. It differentiates the Cartesian metric perturbation for the ADM flux and checks the quadratic remainder algebra. Exact spherical moments give the dipole coefficients. The fill-in checks compute its curvature and boundary data.

## Numerical evolution

At unit boundary radius, the script evolves the scalar-flat lapse in log radius using classical fourth-order Runge–Kutta on 40 Gauss–Legendre nodes. The spherical Laplacian acts diagonally on Legendre coefficients. The step size depends on the largest lapse and angular resolution. The predicted mass enters only after evolution, when evaluating errors.

| $a$ | $b$ | Predicted mass | Maximum sampled mass error | ADM flux at 4000 | Absolute flux error |
|---:|---:|---:|---:|---:|---:|
| 0.75 | 0.125 | 0.21788194 | 2.61e-12 | 0.21790568 | 2.37e-5 |
| 0.60 | 0.50 | 0.30611111 | 1.10e-12 | 0.30615797 | 4.69e-5 |
| 0.55 | 0.50 | 0.33486111 | 1.76e-12 | 0.33491719 | 5.61e-5 |
| 1.20 | 0.30 | −0.22500000 | 3.64e-13 | −0.22497469 | 2.53e-5 |

At radii 1, 2, 4, 16, 64, 250, 1000 and 4000 the script requires a finite positive lapse and absolute leaf-mass error below 2e-6. The final ADM flux error must be below 1e-4. Its absolute error must decrease by a factor greater than 1/0.3 on each of the final two radius quadruplings. Floating-point results can vary across numerical libraries.

The proof identifies the ADM limit using asymptotic decay and the operator norm of the resolvent. Global parabolic existence, the maximum principle, corner positive mass and weak inverse mean curvature flow are analytic inputs. The numerical experiment supplies finite-radius evidence for the conservation law and the limit.

## SHA-256 receipts

Run the following in the extracted archive to check the payload against the recorded hashes. The verification record is covered by the separately reported archive digest.

~~~sh
sed -n '/^[0-9a-f]\{64\}  /p' VERIFY.md | shasum -a 256 -c -
~~~

~~~text
207b2fa21bbbe320b44820582c851a1c3780cdb0aff8724e6bed2a18447d5fb0  BARTNIK_ASTRA_REPORT.md
8b5938cbc38fdedc5888dbc9d03f056f7857d1cb4c68174b9e5fa0a538bf1cb6  README.md
6808dba968b9e87886d9ae1ee7e95a4f8d87b42f10941bd12c8ffb151848cb0b  paper.tex
cae11000933bfc72a20202ea43bf0d09c542e7fb9d0e857b0d6f3319cb010b4d  verify_bartnik.py
~~~
