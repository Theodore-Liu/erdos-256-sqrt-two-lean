/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos256SqrtTwoLean.Defs

/-!
# Library lemmas from formal-conjectures

`prodPoly_ne_zero`, `pow_X_sub_one_dvd_prodPoly`, `norm_prod_le_two_pow`, `bddAbove_image` and
`const_one_mem_fSet`, copied verbatim (without their `category` attributes) from formal-conjectures
`FormalConjectures/ErdosProblems/256.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, The Formal Conjectures
Authors).
-/

@[expose] public section

open Polynomial Metric Filter Real

namespace Erdos256

theorem prodPoly_ne_zero {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) : prodPoly a ≠ 0 := by
  rw [prodPoly, Finset.prod_ne_zero_iff]
  intro i _ h
  have := congrArg (fun p ↦ p.coeff 0) h
  have h0 : a i ≠ 0 := by
    have := ha i
    omega
  simp [coeff_X_pow, h0.symm] at this

theorem pow_X_sub_one_dvd_prodPoly {n : ℕ} (a : Fin n → ℕ) :
    (X - C 1) ^ n ∣ prodPoly a := by
  have : (X - C 1 : ℤ[X]) ^ n = ∏ _i : Fin n, (X - C 1) := by simp
  rw [prodPoly, this]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  have := sub_dvd_pow_sub_pow (X : ℤ[X]) 1 (a i)
  rw [one_pow] at this
  simpa using dvd_neg.mpr this

theorem norm_prod_le_two_pow {n : ℕ} (a : Fin n → ℕ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖∏ i, (1 - z ^ a i)‖ ≤ 2 ^ n := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [norm_prod]
  calc
    ∏ i, ‖1 - z ^ a i‖ ≤ ∏ _i : Fin n, (2 : ℝ) := by
      gcongr with i
      calc
        ‖1 - z ^ a i‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ a i‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz]; norm_num
    _ = 2 ^ n := by simp

theorem bddAbove_image {n : ℕ} (a : Fin n → ℕ) :
    BddAbove ((fun z : ℂ ↦ ‖∏ i, (1 - z ^ a i)‖) '' sphere (0 : ℂ) 1) := by
  refine ⟨2 ^ n, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact norm_prod_le_two_pow a hz

theorem const_one_mem_fSet (n : ℕ) :
    supNorm (fun _ : Fin n ↦ 1) ∈
      {M | ∃ a : Fin n → ℕ, (∀ i, 1 ≤ a i) ∧ Monotone a ∧ M = supNorm a} :=
  ⟨fun _ ↦ 1, fun _ ↦ le_rfl, monotone_const, rfl⟩

end Erdos256
