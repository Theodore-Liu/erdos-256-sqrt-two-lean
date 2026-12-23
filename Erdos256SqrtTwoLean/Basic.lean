/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos256SqrtTwoLean.Defs
public import Erdos256SqrtTwoLean.FCApi

@[expose] public section

open Finset Polynomial

namespace Erdos256ES

/-- Two families of `m` rationals with the same power sums of degrees `1, …, m` are equal as
multisets (Newton's identities). -/
theorem multiset_eq_of_psum_eq {m : ℕ} (α β : Fin m → ℚ)
    (h : ∀ j, 1 ≤ j → j ≤ m → ∑ i, α i ^ j = ∑ i, β i ^ j) :
    (univ.val.map α) = (univ.val.map β) := by
  have he : ∀ k, k ≤ m → (univ.val.map α).esymm k = (univ.val.map β).esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hA := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum (Fin m) ℚ k)
      have hB := congrArg (MvPolynomial.aeval β) (MvPolynomial.mul_esymm_eq_sum (Fin m) ℚ k)
      simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X]
        at hA hB
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · have h0 := congrArg (MvPolynomial.aeval α) (MvPolynomial.esymm_zero (Fin m) ℚ)
        have h0' := congrArg (MvPolynomial.aeval β) (MvPolynomial.esymm_zero (Fin m) ℚ)
        simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm, map_one] at h0 h0'
        rw [h0, h0']
      · have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
        apply mul_left_cancel₀ hk'
        rw [hA, hB]
        congr 1
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter] at ha
        have ha1 : a.1 + a.2 = k := by simpa using ha.1
        rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]
  have hcardα : Multiset.card (univ.val.map α) = m := by simp
  have hcardβ : Multiset.card (univ.val.map β) = m := by simp
  have hpoly : ((univ.val.map α).map fun t => X - C t).prod =
      ((univ.val.map β).map fun t => X - C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcardα, hcardβ]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (by simpa [Nat.lt_succ_iff] using hj)]
  have := congrArg Polynomial.roots hpoly
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using this


/-- Every multiset is the image of a family indexed by some `Fin m`. -/
theorem exists_fin_family (s : Multiset ℚ) :
    ∃ m, ∃ α : Fin m → ℚ, univ.val.map α = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, by simp⟩
  | cons a s ih =>
    obtain ⟨m, α, hα⟩ := ih
    refine ⟨m + 1, Fin.cons a α, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe, ← Fin.univ_val_map]
    simp only [Fin.cons_zero, Fin.cons_succ, hα]

/-- Multiset version: equal cardinality and equal power sums of degrees `1, …, card` force
equality. -/
theorem multiset_eq_of_psum_eq' (s t : Multiset ℚ) (hc : Multiset.card s = Multiset.card t)
    (h : ∀ j, 1 ≤ j → j ≤ Multiset.card s → (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) :
    s = t := by
  obtain ⟨m, α, rfl⟩ := exists_fin_family s
  obtain ⟨m', β, rfl⟩ := exists_fin_family t
  have hm : m' = m := by simpa using hc.symm
  subst hm
  apply multiset_eq_of_psum_eq α β
  intro j hj1 hj2
  have := h j hj1 (by simpa using hj2)
  simpa [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using this

/-- `X * P'`, the Euler operator. -/
noncomputable def theta (P : ℤ[X]) : ℤ[X] := X * derivative P

theorem coeff_theta (P : ℤ[X]) (k : ℕ) : (theta P).coeff k = P.coeff k * k := by
  rcases k with _ | k
  · simp [theta]
  · rw [theta, coeff_X_mul, coeff_derivative]
    push_cast; ring

theorem coeff_theta_iter (P : ℤ[X]) (j k : ℕ) :
    (theta^[j] P).coeff k = P.coeff k * (k : ℤ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_theta, ih]; ring

theorem dvd_theta_iter {P : ℤ[X]} {n : ℕ} (h : (X - C 1) ^ n ∣ P) (j : ℕ) :
    (X - C 1) ^ (n - j) ∣ theta^[j] P := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', theta, Nat.sub_succ]
    exact (pow_sub_one_dvd_derivative_of_pow_dvd ih).mul_left _

/-- The moment conditions: if `(X-1)^n ∣ P` then `∑ c_k k^j = 0` for `j < n`. -/
theorem moment_eq_zero {P : ℤ[X]} {n : ℕ} (h : (X - C 1) ^ n ∣ P) {j : ℕ} (hj : j < n)
    (N : ℕ) (hN : P.natDegree < N) :
    ∑ k ∈ range N, P.coeff k * (k : ℤ) ^ j = 0 := by
  have hdeg : (theta^[j] P).natDegree < N := by
    have : (theta^[j] P).natDegree ≤ P.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro M hM
      rw [coeff_theta_iter, coeff_eq_zero_of_natDegree_lt hM, zero_mul]
    omega
  have hev := eval_dvd (x := (1 : ℤ)) (dvd_theta_iter h j)
  have h0 : eval 1 ((X - C 1 : ℤ[X]) ^ (n - j)) = 0 := by
    simp [eval_pow, zero_pow (by omega : n - j ≠ 0)]
  rw [h0, zero_dvd_iff, eval_eq_sum_range' hdeg] at hev
  simpa [coeff_theta_iter] using hev

/-- **Prouhet–Tarry–Escott bound.** A nonzero integer polynomial divisible by `(X-1)^n` has
`ℓ¹`-norm of its coefficients at least `2n`. -/
theorem two_mul_le_sum_abs {P : ℤ[X]} (hP : P ≠ 0) {n : ℕ} (h : (X - C 1) ^ n ∣ P) :
    2 * (n : ℤ) ≤ ∑ k ∈ range (P.natDegree + 1), |P.coeff k| := by
  set N := P.natDegree + 1 with hNdef
  have hN : P.natDegree < N := by omega
  set p : ℕ → ℕ := fun k => (P.coeff k).toNat with hp
  set q : ℕ → ℕ := fun k => (-P.coeff k).toNat with hq
  have hcoeff : ∀ k, P.coeff k = (p k : ℤ) - q k := by
    intro k; simp only [hp, hq]; omega
  have habs : ∀ k, |P.coeff k| = (p k : ℤ) + q k := by
    intro k; simp only [hp, hq]
    rcases le_or_gt 0 (P.coeff k) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  have hpq : ∀ k, p k = 0 ∨ q k = 0 := by
    intro k; simp only [hp, hq]; omega
  -- the two multisets of exponents
  let A : Multiset ℚ := ∑ k ∈ range N, p k • {(k : ℚ)}
  let B : Multiset ℚ := ∑ k ∈ range N, q k • {(k : ℚ)}
  have hpow : ∀ (r : ℕ → ℕ) (j : ℕ),
      ((∑ k ∈ range N, r k • ({(k : ℚ)} : Multiset ℚ)).map (· ^ j)).sum =
        ∑ k ∈ range N, (r k : ℚ) * (k : ℚ) ^ j := by
    intro r j
    have hg : ∀ s : Multiset ℚ, (s.map (· ^ j)).sum =
        ((Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom (· ^ j))) s := fun s => rfl
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Multiset.map_nsmul, Multiset.sum_nsmul]
  have hmom : ∀ j < n, ∑ k ∈ range N, (p k : ℚ) * (k : ℚ) ^ j =
      ∑ k ∈ range N, (q k : ℚ) * (k : ℚ) ^ j := by
    intro j hj
    have := moment_eq_zero h hj N hN
    simp only [hcoeff, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at this
    exact_mod_cast this
  have hcardr : ∀ r : ℕ → ℕ,
      Multiset.card (∑ k ∈ range N, r k • ({(k : ℚ)} : Multiset ℚ)) = ∑ k ∈ range N, r k := by
    intro r; simp [Multiset.card_sum]
  have hcount : ∀ (r : ℕ → ℕ) (i : ℕ), i < N →
      Multiset.count (i : ℚ) (∑ k ∈ range N, r k • ({(k : ℚ)} : Multiset ℚ)) = r i := by
    intro r i hi
    rw [Multiset.count_sum']
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
  -- the total mass
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  have hmass : ∑ k ∈ range N, p k = ∑ k ∈ range N, q k := by
    have := hmom 0 hn0
    simp only [pow_zero, mul_one] at this
    exact_mod_cast this
  have hge : n ≤ ∑ k ∈ range N, p k := by
    by_contra hlt
    push Not at hlt
    have hAB : A = B := by
      apply multiset_eq_of_psum_eq'
      · simp only [A, B, hcardr, hmass]
      · intro j hj1 hj2
        simp only [A, hcardr] at hj2
        simp only [A, B, hpow]
        exact hmom j (by omega)
    apply hP
    ext i
    rcases lt_or_ge i N with hi | hi
    · have h1 := hcount p i hi
      have h2 := hcount q i hi
      have : p i = q i := by rw [← h1, ← h2]; exact congrArg _ hAB
      rw [hcoeff i, coeff_zero]
      rcases hpq i with h3 | h3 <;> omega
    · rw [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [habs, Finset.sum_add_distrib]
  have : (n : ℤ) ≤ ∑ k ∈ range N, (p k : ℤ) := by exact_mod_cast hge
  have h2 : ∑ k ∈ range N, (q k : ℤ) = ∑ k ∈ range N, (p k : ℤ) := by exact_mod_cast hmass.symm
  linarith


open Metric in
/-- Parseval for an integer polynomial viewed over `ℂ`. -/
theorem circleAverage_sq_eq (Q : ℤ[X]) :
    Real.circleAverage (fun z : ℂ ↦ ‖(Q.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 =
      ((Q.sum fun _ c => c ^ 2 : ℤ) : ℝ) := by
  rw [← sum_sq_norm_coeff_eq_circleAverage,
    support_map_of_injective _ (RingHom.injective_int _), Polynomial.sum_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coeff_map, Complex.norm_intCast, sq_abs]

open Metric in
/-- On the unit circle, `|mirror P (z)| = |P(z)|` when `P(0) ≠ 0`. -/
theorem norm_eval_mirror {P : ℤ[X]} (h0 : P.coeff 0 ≠ 0) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖(P.mirror.map (Int.castRingHom ℂ)).eval z‖ = ‖(P.map (Int.castRingHom ℂ)).eval z‖ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have htr : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hmir : P.mirror = reflect P.natDegree P := by
    simp [mirror, reverse, htr]
  let _ : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hz0)
  have key := eval₂_reflect_mul_pow (Int.castRingHom ℂ) (z⁻¹) P.natDegree P le_rfl
  rw [invOf_eq_inv, inv_inv] at key
  rw [eval_map, eval_map, hmir]
  have hconj : eval₂ (Int.castRingHom ℂ) (z⁻¹) P =
      (starRingEnd ℂ) (eval₂ (Int.castRingHom ℂ) z P) := by
    rw [hom_eval₂, Complex.inv_eq_conj hz]
    congr 1 <;> exact RingHom.ext_int _ _
  rw [hconj] at key
  have := congrArg norm key
  rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, mul_one, Complex.norm_conj] at this
  exact this

/-- The coefficient sum of squares of an integer polynomial bounds its `ℓ¹`-norm. -/
theorem sum_abs_le_sum_sq (P : ℤ[X]) :
    ∑ k ∈ range (P.natDegree + 1), |P.coeff k| ≤ P.sum fun _ c => c ^ 2 := by
  rw [Polynomial.sum_def]
  calc ∑ k ∈ range (P.natDegree + 1), |P.coeff k|
      ≤ ∑ k ∈ range (P.natDegree + 1), P.coeff k ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rcases eq_or_ne (P.coeff k) 0 with h | h
        · simp [h]
        · have h1 : 1 ≤ |P.coeff k| := Int.one_le_abs h
          rw [← sq_abs]; nlinarith
    _ = ∑ k ∈ P.support, P.coeff k ^ 2 := by
        symm
        refine Finset.sum_subset (supp_subset_range_natDegree_succ) fun k _ hk => ?_
        rw [notMem_support_iff.mp hk]; ring

/-- `∑ r_k² ≥ M₂² + 2` for `R = P · mirror P`, where `M₂ = ∑ c_k²`. -/
theorem sq_add_two_le {P : ℤ[X]} (hP : P ≠ 0) (h0 : P.coeff 0 ≠ 0) (hD : 1 ≤ P.natDegree) :
    (P.sum fun _ c => c ^ 2) ^ 2 + 2 ≤ (P * P.mirror).sum fun _ c => c ^ 2 := by
  set D := P.natDegree with hDdef
  have htr : P.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h0)
  set R := P * P.mirror with hRdef
  have hRdeg : R.natDegree = 2 * D := natDegree_mul_mirror P
  have hcD : R.coeff D = P.sum fun _ c => c ^ 2 := by
    have := coeff_mul_mirror (p := P); rwa [htr, add_zero] at this
  have hc0 : R.coeff 0 = P.coeff 0 * P.coeff D := by
    rw [hRdef, mul_coeff_zero, coeff_mirror, htr, add_zero, revAt_le (Nat.zero_le _),
      Nat.sub_zero]
  have hc2 : R.coeff (2 * D) = P.coeff D * P.coeff 0 := by
    rw [← hRdeg]
    change R.leadingCoeff = _
    rw [hRdef, leadingCoeff_mul, mirror_leadingCoeff, trailingCoeff, htr]
    rfl
  have hlead : P.coeff D ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hprod : 1 ≤ (P.coeff 0 * P.coeff D) ^ 2 := by
    have : P.coeff 0 * P.coeff D ≠ 0 := mul_ne_zero h0 hlead
    have h1 := Int.one_le_abs this
    nlinarith [sq_abs (P.coeff 0 * P.coeff D)]
  rw [Polynomial.sum_def R]
  have hsub : ({0, D, 2 * D} : Finset ℕ) ⊆ R.support := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [mem_support_iff]
    rcases hk with rfl | rfl | rfl
    · rw [hc0]; exact mul_ne_zero h0 hlead
    · rw [hcD, Polynomial.sum_def]
      apply ne_of_gt
      apply Finset.sum_pos (fun k hk => by
        have := mem_support_iff.mp hk; positivity)
      exact ⟨D, mem_support_iff.mpr hlead⟩
    · rw [hc2]; exact mul_ne_zero hlead h0
  calc (P.sum fun _ c => c ^ 2) ^ 2 + 2
      ≤ R.coeff 0 ^ 2 + R.coeff D ^ 2 + R.coeff (2 * D) ^ 2 := by
        rw [hcD, hc0, hc2]; nlinarith [hprod]
    _ = ∑ k ∈ ({0, D, 2 * D} : Finset ℕ), R.coeff k ^ 2 := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_singleton]; ring
    _ ≤ ∑ k ∈ R.support, R.coeff k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

end Erdos256ES

namespace Erdos256

open Metric Erdos256ES

theorem prodPoly_coeff_zero {n : ℕ} (a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (prodPoly a).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, prodPoly, eval_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have : a i ≠ 0 := by have := ha i; omega
  simp [zero_pow this]

theorem eval_map_prodPoly {n : ℕ} (a : Fin n → ℕ) (z : ℂ) :
    ((prodPoly a).map (Int.castRingHom ℂ)).eval z = ∏ i, (1 - z ^ a i) := by
  simp [prodPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, eval_prod, eval_sub, eval_one, eval_pow, eval_X]

/-- Core estimate: if `P ∈ ℤ[X]` is nonzero, `P(0) ≠ 0`, `(X-1)^n ∣ P` and `|P| ≤ s` on the
unit circle, then `s² ≥ 2n + 1/n`. -/
theorem core_bound {n : ℕ} (hn : 0 < n) (P : ℤ[X]) (hP : P ≠ 0) (h0 : P.coeff 0 ≠ 0)
    (hdvd : (X - C 1) ^ n ∣ P) (s : ℝ)
    (hle : ∀ z ∈ sphere (0 : ℂ) 1, ‖(P.map (Int.castRingHom ℂ)).eval z‖ ≤ s) :
    2 * (n : ℝ) + 1 / n ≤ s ^ 2 := by
  have hD : n ≤ P.natDegree := by
    have := natDegree_le_of_dvd hdvd hP
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one] at this
  obtain ⟨M2, hM2def⟩ : ∃ M2 : ℤ, M2 = P.sum fun _ c => c ^ 2 := ⟨_, rfl⟩
  obtain ⟨M4, hM4def⟩ : ∃ M4 : ℤ, M4 = (P * P.mirror).sum fun _ c => c ^ 2 := ⟨_, rfl⟩
  have hM2 : 2 * (n : ℤ) ≤ M2 := by
    rw [hM2def]; exact (two_mul_le_sum_abs hP hdvd).trans (sum_abs_le_sum_sq P)
  have hM4 : M2 ^ 2 + 2 ≤ M4 := by
    rw [hM2def, hM4def]; exact sq_add_two_le hP h0 (by omega)
  have hg : Continuous (fun z : ℂ ↦ ‖(P.map (Int.castRingHom ℂ)).eval z‖) := by fun_prop
  have hA2 : Real.circleAverage
      (fun z : ℂ ↦ ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 = M2 := by
    rw [hM2def]; exact circleAverage_sq_eq P
  have hA4 : Real.circleAverage
      (fun z : ℂ ↦ ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 4) 0 1 = M4 := by
    rw [hM4def, ← circleAverage_sq_eq (P * P.mirror)]
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_one] at hz
    simp only [Polynomial.map_mul, eval_mul, norm_mul, norm_eval_mirror h0 hz]
    ring
  have hmono : Real.circleAverage
      (fun z : ℂ ↦ ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 4) 0 1 ≤
      Real.circleAverage
      (fun z : ℂ ↦ s ^ 2 * ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 := by
    apply Real.circleAverage_mono
    · exact (hg.pow 4).continuousOn.circleIntegrable'
    · exact (continuous_const.mul (hg.pow 2)).continuousOn.circleIntegrable'
    · intro z hz
      rw [abs_one] at hz
      have h1 := hle z hz
      have h2 : 0 ≤ ‖(P.map (Int.castRingHom ℂ)).eval z‖ := norm_nonneg _
      have h3 : ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ h2 h1 2
      have h4 : 0 ≤ ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2 := sq_nonneg _
      calc ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 4
          = ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2 *
              ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2 := by ring
        _ ≤ s ^ 2 * ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h3 h4
  have hsmul : Real.circleAverage
      (fun z : ℂ ↦ s ^ 2 * ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 =
      s ^ 2 * Real.circleAverage
      (fun z : ℂ ↦ ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2) 0 1 :=
    by
      have h := Real.circleAverage_fun_smul (c := (0 : ℂ)) (R := (1 : ℝ)) (a := s ^ 2)
        (f := fun z : ℂ ↦ ‖(P.map (Int.castRingHom ℂ)).eval z‖ ^ 2)
      simpa only [smul_eq_mul] using h
  rw [hsmul, hA2, hA4] at hmono
  have hM4r : (M2 : ℝ) ^ 2 + 2 ≤ s ^ 2 * M2 := by
    have : ((M2 ^ 2 + 2 : ℤ) : ℝ) ≤ (M4 : ℝ) := by exact_mod_cast hM4
    push_cast at this; linarith
  have hM2r : 2 * (n : ℝ) ≤ M2 := by exact_mod_cast hM2
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- `s² ≥ (M₂² + 2)/M₂ ≥ (2n² + 1)/n`, since `(M₂ - 2n)(n M₂ - 1) ≥ 0`.
  have hpos : (0 : ℝ) < M2 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : (0 : ℝ) ≤ n * M2 - 1 := by nlinarith
  have key : (2 * (n : ℝ) ^ 2 + 1) * M2 ≤ n * (M2 ^ 2 + 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM2r) hfac]
  have h3 : (2 * (n : ℝ) + 1 / n) * M2 ≤ s ^ 2 * M2 := by
    have e : (2 * (n : ℝ) + 1 / n) * M2 = (2 * (n : ℝ) ^ 2 + 1) * M2 / n := by
      field_simp
    rw [e, div_le_iff₀ hn0]
    nlinarith
  exact le_of_mul_le_mul_right h3 hpos

/-- The uniform bound `supNorm a ^ 2 ≥ 2n + 1/n`. -/
theorem two_mul_add_inv_le_supNorm_sq {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) : 2 * (n : ℝ) + 1 / n ≤ supNorm a ^ 2 := by
  refine core_bound hn (prodPoly a) (prodPoly_ne_zero a ha)
    (by rw [prodPoly_coeff_zero a ha]; norm_num) (pow_X_sub_one_dvd_prodPoly a) _ ?_
  intro z hz
  rw [eval_map_prodPoly]
  exact le_csSup (bddAbove_image a) ⟨z, hz, rfl⟩

theorem erdos_256.variants.sqrt_two_mul_lt_f' (n : ℕ) (hn : 0 < n) :
    √(2 * (n : ℝ)) < f n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  calc √(2 * (n : ℝ)) < √(2 * (n : ℝ) + 1 / n) := by
        apply Real.sqrt_lt_sqrt (by positivity)
        have : (0 : ℝ) < 1 / n := by positivity
        linarith
    _ ≤ f n := by
        refine le_csInf ⟨_, const_one_mem_fSet n⟩ ?_
        rintro _ ⟨a, ha, -, rfl⟩
        have h := two_mul_add_inv_le_supNorm_sq hn a ha
        have hs0 : 0 ≤ supNorm a :=
          (norm_nonneg _).trans (le_csSup (bddAbove_image a) ⟨1, by simp, rfl⟩)
        rw [← Real.sqrt_sq hs0]
        exact Real.sqrt_le_sqrt h

end Erdos256
