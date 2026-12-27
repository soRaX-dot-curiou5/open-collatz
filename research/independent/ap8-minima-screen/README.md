# An eight-term gap restriction for full-component minima

## Statement and scope

Let `T(n)=n/2` for even positive `n`, and `T(n)=(3n+1)/2` for odd positive `n`. Time zero is the seed. Two positive integers are in the same **full component** if their forward orbits meet, possibly at unequal times. A full-component minimum is the least member of that component.

**Theorem.** If `h>0` and all eight integers `x, x+h, ..., x+7h` are full-component minima greater than 1, then `192 | h`.

The condition is sharp for the explicitly weaker screen consisting of (i) no descent below the launch in the first eight shortcut steps and (ii) no smaller positive ancestor of the launch at any time. For every positive `h` divisible by 192, infinitely many `x` make all eight terms pass that screen. This converse does **not** assert that any of the terms are actual full-component minima.

## Proof

The exact depth-eight forward screen in [Open Collatz #170](https://github.com/bruscaj/open-collatz/issues/170) has surviving residues modulo 256

`S={27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255}`.

The source gives an affine parity-cylinder proof of this unbounded-residue classification. `check.py` reconstructs it independently in two ways. Its affine route writes `n=r+256q` for `0≤r<256`, takes `q≥1` when `r=0` or `r=1` to exclude `n=0,1`, and propagates `T^j(n)=a_j q+b_j` through `j≤8`. Before the eighth update `a_j` is even, so the parity is fixed by `b_j` on each ray. When `a_j<256`, the checker confirms that the difference from the launch is already negative at the least permitted `q`, hence is negative for every larger `q`; otherwise the difference is nonnegative for every permitted `q`. The second route enumerates all `2^8` parity prefixes by a separate dyadic lifting recurrence and obtains the same `S`. These finite exact computations, combined with the affine induction, prove the statement for every positive launch greater than 1, not just sampled launches.

Every full-component minimum greater than 1 belongs to `S` modulo 256, so every such minimum is `3 mod 4`. Comparing the first two terms gives `4 | h`. If `3` does not divide `h`, the first three terms include an `m ≡ 2 (mod 3)`. Then `a=(2m−1)/3` is a positive odd integer smaller than `m`, and `T(a)=m`, contradicting minimality. Therefore `3 | h`.

For `d=h mod 256`, the eight terms can all have residues in `S` only if some `r∈S` satisfies `r+jd mod 256 ∈ S` for `j=0,...,7`. The exact finite calculation in `Finite.lean`, using `4|d`, proves that this is equivalent to `64|d`: the allowed `d` are precisely `0,64,128,192`. Thus `64|h`. Together with `3|h`, this proves `192|h`.

For the screen converse, let `h>0` be divisible by 192 and take `x=63+768q`, `q≥0`. Every term is divisible by 3, and its residue modulo 256 is among `63,127,191,255`, all in `S`. A positive multiple of 3 has no odd immediate predecessor under `T`; its only positive immediate predecessor is its double. Induction gives the same for all ancestors, so none is smaller. Hence every term passes both parts of the screen.

The eight-term restriction is stronger than applying the three-term classification of #170 to every triple inside the eight terms. For `h=96`, all possible three-term gaps `h,2h,3h` have allowed residues `96,192,32` modulo 256; nevertheless the eight-term screen excludes `h=96`. At depth seven, the eight terms with `x=63,h=96` all pass the same forward-and-ancestor screen; at depth eight `T^8(351)=334<351`. Thus depth eight is sharp for excluding this particular gap by this screen.

## Reproduce and audit

From this directory:

```sh
python3 check.py
elan run leanprover/lean4:v4.24.0 lean Finite.lean
rg -n 'sorry|admit|^axiom ' Finite.lean
```

Observed locally on 2026-12-27: Python PASS; Lean exit 0 and `Batch5Finite.ap8_exact` has an empty axiom list; the forbidden-token search finds no matches. Lean checks the **new finite AP8 table proposition**. The general component theorem is the written argument using #170's exact depth-eight survivor theorem and the independently replayed affine arithmetic; no full Lean formalization of that bridge is claimed. No ordinary Collatz convergence, actual exceptional component, human review, or worldwide priority claim is made.

This is a follow-up to #170, not a replacement for its authorship or a second copy of its three-term result. #170 supplies the full-component definitions, eight-step survivor screen and ancestor guard. The added result is the eight-term gap restriction, its exact finite difference certificate and strictness/sharpness comparison. OpenAI Codex assisted with derivation, proof, Lean, Python checks and writing. The public submitter is `soRaX-dot-curiou5`; independent human mathematical review is requested.
