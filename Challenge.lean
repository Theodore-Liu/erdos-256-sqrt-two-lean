/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 256, `f(n) > √(2n)`: statement

The definitions below are verbatim copies of the formal-conjectures definitions used by
`FormalConjectures/ErdosProblems/256.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`,
and the theorem statement is a verbatim copy of `erdos_256.variants.sqrt_two_mul_lt_f` there
(its docstring is ours).
Reference: <https://www.erdosproblems.com/256>.
-/

@[expose] public section

/-! ## Definitions

Copied verbatim from google-deepmind/formal-conjectures at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, Copyright 2026 The Formal Conjectures
Authors): `supNorm`, `f` and `prodPoly` from `FormalConjectures/ErdosProblems/256.lean`. Only
declarations needed by the statement and the proof are kept.
-/

open Polynomial Metric Filter Real

open scoped Asymptotics

namespace Erdos256

/-- The supremum of $\lvert\prod_i (1 - z^{a_i})\rvert$ on the unit circle. -/
noncomputable def supNorm {n : ℕ} (a : Fin n → ℕ) : ℝ :=
  sSup ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1)

/--
$f(n)$ is the largest constant such that
$\max_{|z|=1} \lvert\prod_i (1 - z^{a_i})\rvert \ge f(n)$
for every integers $1 \le a_1 \le \cdots \le a_n$.
-/
noncomputable def f (n : ℕ) : ℝ :=
  sInf {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a}

/-- The integer polynomial $\prod_i (1 - X^{a_i})$. -/
noncomputable def prodPoly {n : ℕ} (a : Fin n → ℕ) : ℤ[X] := ∏ i, (1 - X ^ a i)

/--
Erdős and Szekeres [ErSz59] stated that $f(n) > \sqrt{2n}$. Billsborough, Freedman, Hart,
Kowalsky, Lubinsky, Pomeranz and Sammel (Proc. Amer. Math. Soc. 149 (2021), 4233-4246,
doi:10.1090/proc/15503) report a gap in their argument.
-/
theorem erdos_256.variants.sqrt_two_mul_lt_f (n : ℕ) (hn : 0 < n) :
    √(2 * (n : ℝ)) < f n := by
  sorry

end Erdos256
