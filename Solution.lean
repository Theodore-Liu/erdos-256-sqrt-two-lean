/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos256SqrtTwoLean

/-!
# Erdős Problem 256, `f(n) > √(2n)`: proof

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

open Polynomial Metric Filter Real

namespace Erdos256

theorem erdos_256.variants.sqrt_two_mul_lt_f (n : ℕ) (hn : 0 < n) :
    √(2 * (n : ℝ)) < f n :=
  erdos_256.variants.sqrt_two_mul_lt_f' n hn

end Erdos256
