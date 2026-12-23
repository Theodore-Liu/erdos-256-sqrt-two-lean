# Verification output (2026-12-23, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
   56 ./Challenge.lean
    5 ./Erdos256SqrtTwoLean.lean
  409 ./Erdos256SqrtTwoLean/Basic.lean
   46 ./Erdos256SqrtTwoLean/Defs.lean
   66 ./Erdos256SqrtTwoLean/FCApi.lean
   25 ./Solution.lean
  607 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema (python3 jsonschema)
schema errors: 0
$ lake build
Build completed successfully (only `Challenge.lean` uses `sorry`).
$ lake env lean <file with #print axioms>
'Erdos256.erdos_256.variants.sqrt_two_mul_lt_f' depends on axioms: [propext, Classical.choice, Quot.sound]
$ ./scripts/verify-comparator.sh
Running con-ron kernel on solution
con-ron kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0   (5m26.050s)
$ python3 scripts/check_defs_text.py <formal-conjectures>
OK   Erdos256SqrtTwoLean/Defs.lean: noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
OK   Erdos256SqrtTwoLean/Defs.lean: noncomputable def f (n : ℕ) : ℝ :=
OK   Erdos256SqrtTwoLean/Defs.lean: noncomputable def prodPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] :=
OK   Challenge.lean: noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
OK   Challenge.lean: noncomputable def f (n : ℕ) : ℝ :=
OK   Challenge.lean: noncomputable def prodPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] :=
OK   theorem erdos_256.variants.sqrt_two_mul_lt_f (n : ℕ) (hn : 0 < n) :
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: 7 declarations compared, 0 differ
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos256SqrtTwoLean/Basic.lean: rc=0
  #print axioms Erdos256.erdos_256.variants.sqrt_two_mul_lt_f': [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos256.erdos_256.variants.sqrt_two_mul_lt_f := @Erdos256.erdos_256.variants.sqrt_two_mul_lt_f'
UPSTREAM CHECK PASS
```

## What this does and does not establish

- The package builds; `Solution.lean` proves `Erdos256.erdos_256.variants.sqrt_two_mul_lt_f` with the statement of `Challenge.lean`, and
  `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`.
- Comparator: the con-ron, nanoda and Lean default kernels all accept the solution
  ("Your solution is okay!").
- Statement match with formal-conjectures: the textual check passes for every definition and the
  statement, and the proof compiled against the upstream file proves the upstream declaration
  (`type_of%`).
