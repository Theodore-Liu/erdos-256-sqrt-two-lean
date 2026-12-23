/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Definitions for Erdős Problem 256

The same text as the definitions part of `Challenge.lean`.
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

end Erdos256
