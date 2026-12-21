/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneAlgebra

/-!
# Rank-one block geometry

An admissible one-slot block has exactly one free vector. Nonzero frozen factors make
that design injective and turn the rank-one completion formulas into unique minimizers.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def oneBlock (m : Fin 3) : Block 1 := ⟨m, Finset.univ⟩

@[simp] theorem admissible_oneBlock {n : ℕ} (m : Fin 3) (p q : Factors n 1) :
    admissible (oneBlock m) p q ↔ ∀ a i l, a ≠ m → q a i l = p a i l := by
  simp only [admissible, oneBlock, Finset.mem_univ, not_true_eq_false, or_false]

theorem rankOneState_of_factors {n : ℕ} (p : Factors n 1) :
    rankOneState (fun i => p 0 i 0) (fun i => p 1 i 0) (fun i => p 2 i 0) = p := by
  funext m i l
  fin_cases l
  fin_cases m <;> simp [rankOneState, Fin.ext_iff]

theorem rankOne_admissible_x {n : ℕ} (x x' y z : Fin n → ℝ) :
    admissible (oneBlock 0) (rankOneState x y z) (rankOneState x' y z) := by
  rw [admissible_oneBlock]
  intro a i l ha
  simp only [rankOneState, ite_eq_right ha]

theorem rankOne_admissible_y {n : ℕ} (x y y' z : Fin n → ℝ) :
    admissible (oneBlock 1) (rankOneState x y z) (rankOneState x y' z) := by
  rw [admissible_oneBlock]
  intro a i l ha
  by_cases h0 : a = 0 <;> simp [rankOneState, h0, ha]

theorem rankOne_admissible_z {n : ℕ} (x y z z' : Fin n → ℝ) :
    admissible (oneBlock 2) (rankOneState x y z) (rankOneState x y z') := by
  rw [admissible_oneBlock]
  intro a i l ha
  fin_cases a <;> simp_all [rankOneState, Fin.ext_iff]

/-- Every first-mode competitor is represented by its free first vector. -/
theorem rankOne_competitor_x {n : ℕ} (x y z : Fin n → ℝ) (q : Factors n 1)
    (hq : admissible (oneBlock 0) (rankOneState x y z) q) :
    rankOneState (fun i => q 0 i 0) y z = q := by
  rw [admissible_oneBlock] at hq
  have hy : (fun i => q 1 i 0) = y := by
    funext i
    simpa using hq 1 i 0 (by decide)
  have hz : (fun i => q 2 i 0) = z := by
    funext i
    simpa using hq 2 i 0 (by decide)
  rw [← hy, ← hz]
  exact rankOneState_of_factors q

theorem rankOne_competitor_y {n : ℕ} (x y z : Fin n → ℝ) (q : Factors n 1)
    (hq : admissible (oneBlock 1) (rankOneState x y z) q) :
    rankOneState x (fun i => q 1 i 0) z = q := by
  rw [admissible_oneBlock] at hq
  have hx : (fun i => q 0 i 0) = x := by
    funext i
    simpa using hq 0 i 0 (by decide)
  have hz : (fun i => q 2 i 0) = z := by
    funext i
    simpa using hq 2 i 0 (by decide)
  rw [← hx, ← hz]
  exact rankOneState_of_factors q

theorem rankOne_competitor_z {n : ℕ} (x y z : Fin n → ℝ) (q : Factors n 1)
    (hq : admissible (oneBlock 2) (rankOneState x y z) q) :
    rankOneState x y (fun i => q 2 i 0) = q := by
  rw [admissible_oneBlock] at hq
  have hx : (fun i => q 0 i 0) = x := by
    funext i
    simpa using hq 0 i 0 (by decide)
  have hy : (fun i => q 1 i 0) = y := by
    funext i
    simpa using hq 1 i 0 (by decide)
  rw [← hx, ← hy]
  exact rankOneState_of_factors q

theorem rankOne_design_x {n : ℕ} (x y z : Fin n → ℝ) (hy : y ≠ 0) (hz : z ≠ 0) :
    designInjective (oneBlock 0) (rankOneState x y z) := by
  intro q hq hf
  have hrepr := rankOne_competitor_x x y z q hq
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hz
  have he : rankOneTensor (fun i => q 0 i 0) y z = rankOneTensor x y z := by
    rw [← fitted_rankOneState, hrepr]
    simpa only [fitted_rankOneState] using hf
  have hx : (fun i => q 0 i 0) = x := by
    funext i
    have hi := congrFun (congrFun (congrFun he i) j) t
    exact mul_right_cancel₀ hj (mul_right_cancel₀ ht hi)
  rw [hx] at hrepr
  exact hrepr.symm

theorem rankOne_design_y {n : ℕ} (x y z : Fin n → ℝ) (hx : x ≠ 0) (hz : z ≠ 0) :
    designInjective (oneBlock 1) (rankOneState x y z) := by
  intro q hq hf
  have hrepr := rankOne_competitor_y x y z q hq
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hz
  have he : rankOneTensor x (fun j => q 1 j 0) z = rankOneTensor x y z := by
    rw [← fitted_rankOneState, hrepr]
    simpa only [fitted_rankOneState] using hf
  have hy : (fun j => q 1 j 0) = y := by
    funext j
    have hj := congrFun (congrFun (congrFun he i) j) t
    exact mul_left_cancel₀ hi (mul_right_cancel₀ ht hj)
  rw [hy] at hrepr
  exact hrepr.symm

theorem rankOne_design_z {n : ℕ} (x y z : Fin n → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    designInjective (oneBlock 2) (rankOneState x y z) := by
  intro q hq hf
  have hrepr := rankOne_competitor_z x y z q hq
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have he : rankOneTensor x y (fun t => q 2 t 0) = rankOneTensor x y z := by
    rw [← fitted_rankOneState, hrepr]
    simpa only [fitted_rankOneState] using hf
  have hz : (fun t => q 2 t 0) = z := by
    funext t
    have ht := congrFun (congrFun (congrFun he i) j) t
    exact mul_left_cancel₀ (mul_ne_zero hi hj) ht
  rw [hz] at hrepr
  exact hrepr.symm

end Proof
