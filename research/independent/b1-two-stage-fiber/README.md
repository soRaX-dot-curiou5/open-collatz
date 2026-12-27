# A complete four-clock B1 inverse fiber and a two-stage unequal-clock reduction

## Model and result

This is a scoped follow-up to [Open Collatz #19](https://github.com/bruscaj/open-collatz/issues/19). Use the period-seven word `H=(0,0,0,1,0,0,1)`, phase `p` modulo 7, normalized positive height `z`, and

`F(z,p)=((m z+s)/2,p+1)`, where `s=z mod 2` and `m=3` if `s=H[p]`, otherwise `m=1`. The B1 launch is `B(t)=(6t,1)` for positive integer `t`. The physical height is `n=z−1+H[p]`, with shortcut update followed by impulse `d=(0,0,1,-1,0,1,-1)`.

**Theorem.** For every integer `v≥0`, put `E_v=(183+6561v,5)`. The **complete** positive B1 inverse fiber at clock 4 is

`{u>0 : F^4 B(u)=E_v} = {6+216v, 18+648v}`.

Also `F^11 B(28+1024v)=E_v`. Thus the first-stage 11/4-clock meeting with `u=18+648v`, followed by the second-stage 4/4-clock meeting with `w=6+216v`, gives an 11/4-clock reduction from `t=28+1024v` to `w`. All endpoints have the common phase 5. The original B1 parameter decreases by `t−w=22+808v>0`, and the rank in #19 decreases by `8(t−w)=176+6464v>0`.

This classifies one target ray's short-clock fiber. It does not claim capture of `B(w)`, a universal B1 reduction, or a new general selector.

## Proof and exact guards

Each positive `u` has exactly one representation `u=r+8q`, `1≤r≤8`, `q≥0`. Propagate its first four branch choices symbolically. The slope stays even before each of the four updates, so each parity is fixed on the **whole** ray. Every intermediate normalized and physical intercept is positive; thus all eight rows are legal for all `q≥0`. The exact phase-five endpoints are:

| `r` | `F^4 B(r+8q)` height |
| ---: | ---: |
| 1 | `81q+12` |
| 2 | `81q+21` |
| 3 | `9q+4` |
| 4 | `27q+14` |
| 5 | `27q+18` |
| 6 | `243q+183` |
| 7 | `27q+24` |
| 8 | `81q+81` |

In every row, the slope divides 6561. Therefore `a_r q+b_r=183+6561v` has an integer solution exactly when `a_r | (183−b_r)`. The table leaves only `r=2,6`. For `r=2`, `q=2+81v` and `u=18+648v`. For `r=6`, `q=27v` and `u=6+216v`. Both satisfy `q≥0`. This proves the complete fiber, including the boundary `v=0`.

The source ray has the fixed symbolic path with intercepts and slopes audited in `Rays.lean`; its exact endpoint after 11 steps is `E_v`. The middle and target rays both reach `E_v` after four steps. The second-stage domain `u≡18 (mod 24)` pulls back to the full first-stage ray because `u=18+648v`. Positivity, phase and original-rank decrease follow from the explicit expressions above.

Dropping guards changes the conclusion:

- **Second-stage congruence:** `F^11B(8)=F^4B(5)`, but `F^4B(5)≠F^4B(1)`. The first meeting cannot be followed by the `u↦u/3` reduction without `u≡18 (mod 24)`.
- **Phase:** `F^1B(2)` and `B(3)` both have normalized height 18, but phases 2 and 1, respectively; height equality alone is not a phased merger.
- **Original rank:** `F^4B(5)=F^11B(8)`, yet replacing launch parameter 5 by 8 increases the original rank. A meeting alone does not give descent.
- **Positivity:** all claimed whole rays use `v≥0`, `u,w,t>0`, and every intermediate physical intercept is positive. Extending their affine polynomials to `v=−1` leaves the admissible positive domain and gives no valid B1 certificate.

## Reproduce and limits

From this directory:

```sh
python3 check.py
elan run leanprover/lean4:v4.24.0 lean Rays.lean
rg -n 'sorry|admit|^axiom ' Rays.lean
```

The Python verifier uses exact integer affine arithmetic and two separately implemented dynamics: normalized coordinates and physical shortcut-plus-impulse coordinates. It checks all eight complete inverse-fiber rows symbolically, all three meeting rays, positivity, phase, the pulled-back guard, rank and a guard counterexample. Finite scalar sampling is not used for the whole-ray proof. Lean 4.24.0 proves `Batch5Rays.two_stage`, `composed_ray` and three concrete guard counterexamples for **all** `v≥0` where applicable. The transitive axioms for the ray theorems are only `propext` and `Quot.sound`; the counterexamples have none. The complete inverse-fiber quantifier is the written modular argument from the eight independently replayed symbolic rows; it is not claimed as a Lean declaration.

This reuses the #19 affine-cylinder foundation and existing two-clock search idea. The new contribution is the complete short-clock inverse fiber of `E_v`, the explicit two-stage pullback on one infinite ray, and guard counterexamples. A global priority search and independent human review have not occurred. OpenAI Codex materially assisted derivation, Lean, Python verification and writing. Public submitter: `soRaX-dot-curiou5`. No previous byline is replaced.
