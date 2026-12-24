# Erdős Problem 256 in Lean: f(n) > √(2n) (Erdős and Szekeres 1959)


A Lean 4 proof of `Erdos256.erdos_256.variants.sqrt_two_mul_lt_f` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/256.lean)
(commit `f7c94ead`), one of the statements of
[Erdős Problem 256](https://www.erdosproblems.com/256):

| formal-conjectures declaration | statement | proof here |
|---|---|---|
| `Erdos256.erdos_256.variants.sqrt_two_mul_lt_f` | `0 < n → √(2 * n) < f n` | `Erdos256.erdos_256.variants.sqrt_two_mul_lt_f'` (`Erdos256SqrtTwoLean/Basic.lean`) |

`f n` is the infimum, over all positive integers `a₁ ≤ ⋯ ≤ aₙ`, of the maximum of
`|∏ᵢ (1 - z^{aᵢ})|` on the unit circle. So the theorem says that this maximum always exceeds
`√(2n)`.

**Source of the mathematics.** The bound is stated by P. Erdős and G. Szekeres, *On the product
∏(1 - z^{a_k})*, Acad. Serbe Sci. Publ. Inst. Math. 13 (1959), 29-34. C. Billsborough, M. Freedman,
S. Hart, G. Kowalsky, D. S. Lubinsky, A. Pomeranz and A. Sammel, *On lower bounds for
Erdős-Szekeres products*, Proc. Amer. Math. Soc. 149 (2021), 4233-4246
([doi:10.1090/proc/15503](https://doi.org/10.1090/proc/15503)), point out a gap in the 1959
argument and prove `f(n) ≥ √(2n)` with the O'Hara-Rodriguez inequality. Q. Tang, *An improved
lower bound for Erdős-Szekeres products*, Proc. Amer. Math. Soc. 154 (2026), 3381-3388
([doi:10.1090/proc/17668](https://doi.org/10.1090/proc/17668), arXiv:2509.14182), proves
`f(n) ≥ 2√n`, which implies this bound; the coefficient `ℓ¹` bound used below is the remark after
his Theorem 3.2. The mathematics is not ours; this repository contributes the Lean proof. The
Lean proof shows `s² ≥ 2n + 1/n` for every
nonzero `P ∈ ℤ[X]` with `P(0) ≠ 0`, `(X - 1)ⁿ ∣ P` and `|P| ≤ s` on the unit circle
(`core_bound`), and applies it to `P = ∏ᵢ (1 - X^{aᵢ})`. The ingredients: such a `P` has
coefficient `ℓ¹`-norm at least `2n` (`two_mul_le_sum_abs`, from the moment conditions and
Newton's identities), and Parseval applied to `P` and to `P · mirror P` (`sq_add_two_le`).

The proof uses no `native_decide` and only the axioms `propext`, `Classical.choice`,
`Quot.sound`.

## Earlier Lean work

We found no earlier Lean proof of `erdos_256.variants.sqrt_two_mul_lt_f`. At the pinned commit
formal-conjectures states it with `sorry`. We checked the Palomar registry, formal-conjectures
pull requests and issues, and a GitHub code search (2026-12-23) for `erdos_256`, `Erdos256` and
`sqrt_two_mul_lt_f`. Other statements of the same file have Lean proofs: Palomar
`PALOMAR-2026-12-21-000013` (`belov_konyagin`, `odlyzko`). `PALOMAR-2026-12-21-000081` proves a
bound on the file's `fStar` (`Erdos256.log_fStar_isBigO_sqrt`, not a formal-conjectures
declaration). These are upper bounds and do not imply this lower bound.
[rjwalters/lean-genius](https://github.com/rjwalters/lean-genius) states this bound as an axiom.
GitHub code search does not index every repository, so this is what we checked, not a proof of
priority.

Later Lean work (2026-12-24, after this repository's proof commit of 2026-12-23):
[GurdjieffTrader/lean-aportes](https://github.com/GurdjieffTrader/lean-aportes)
[`LeanAportes/ErdosSzekeresLower`](https://github.com/GurdjieffTrader/lean-aportes/tree/1e3503dab5a218e521d22b00ea4d7c7fbfb765ad/LeanAportes/ErdosSzekeresLower)
(commit `ed7cc360`) proves `erdos_256.variants.sqrt_two_mul_lt_f`, with `f(n) ≥ √(2n + 1/(2n))`
on the way, from Tang's Theorem 3.2 and Parseval; and
[`LeanAportes/ErdosSzekeresTang`](https://github.com/GurdjieffTrader/lean-aportes/tree/1e3503dab5a218e521d22b00ea4d7c7fbfb765ad/LeanAportes/ErdosSzekeresTang)
(commit `7db66706`) proves Tang's `f(n) ≥ 2√n` (`Erdos256.two_mul_sqrt_le_f`), which implies this
variant. No code is shared.

## Layout

- `Challenge.lean`: definitions copied verbatim from formal-conjectures and the statement
  (with `sorry`).
- `Solution.lean`: the same statement, proved.
- `Erdos256SqrtTwoLean/Defs.lean`: the same definitions as `Challenge.lean`;
  `Erdos256SqrtTwoLean/FCApi.lean`: five lemmas (`prodPoly_ne_zero`, `pow_X_sub_one_dvd_prodPoly`,
  `norm_prod_le_two_pow`, `bddAbove_image`, `const_one_mem_fSet`) copied from formal-conjectures.
- `Erdos256SqrtTwoLean/Basic.lean`: the proof.
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statement
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«256»)
python3 scripts/check_upstream.py fc
python3 scripts/check_defs_text.py fc
```

`check_upstream.py` compiles the proof module inside the formal-conjectures checkout with this
repository's definitions replaced by the upstream file, and checks
`example : type_of% @Erdos256.erdos_256.variants.sqrt_two_mul_lt_f := @Erdos256.erdos_256.variants.sqrt_two_mul_lt_f'`
and `#print axioms`. `check_defs_text.py` checks that every definition in `Defs.lean` and
`Challenge.lean` and the statement in `Challenge.lean` occur character for character in the
upstream files.

## Verification output

See `VERIFICATION.md` (axioms: `propext`, `Classical.choice`, `Quot.sound` only).

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement of the
statement with formal-conjectures was checked mechanically; the author reviewed the proof repository
and the verification results but did not audit the statements line by line by hand. Jingze Liu is
responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions, lemmas and statement are from formal-conjectures (Apache-2.0, The
Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
