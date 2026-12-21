/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleMatrixPlan
public import Proof.CycleBoundaryScalars
public import Proof.OpeningSpectralFrame

/-!
# A nondegenerate source matrix frame for one actual cycle
-/

@[expose] public section

noncomputable section

namespace Proof

structure CycleFrame {n r : ℕ} (s : Signs r) (T : Tensor n) (star : Bool) (theta : ℝ)
    (P Q : Matrix (Fin n) (Fin r) ℝ) where
  H : Matrix (Fin r) (Fin r) ℝ
  J : Matrix (Fin r) (Fin r) ℝ
  W : Matrix (Fin r) (Fin r) ℝ
  rankP : Function.Injective (designImage (fun i a => P i a))
  rankQ : Function.Injective (designImage (fun i a => Q i a))
  unitH : IsUnit H
  unitW : IsUnit W
  WH : W * H = J
  HW : H * W = J
  baseProduct : P * Q.transpose = tensorContraction T (initialG s)
  firstProduct : P * H * Q.transpose =
    tensorPencil s T (theta * cycleD1 (if star then bStar else 1))
  secondProduct : P * J * Q.transpose = tensorPencil s T
    (theta * (cycleD1 (if star then bStar else 1) + cycleD2 (if star then bStar else 1)))

theorem CycleFrame.planned_product {n r : ℕ} (s : Signs r) (T : Tensor n)
    (star : Bool) (theta : ℝ) (P Q : Matrix (Fin n) (Fin r) ℝ)
    (h : CycleFrame s T star theta P Q) (j : Fin 12) :
    cyclePlannedX star j.val P h.H h.W * (cyclePlannedY star j.val Q h.H h.W).transpose =
      tensorPencil s T (theta * cyclePrincipalWeight star j.val) := by
  rw [cyclePlanned_product star j P Q h.H h.J h.W h.WH h.HW,
    cyclePrincipalWeight_table]
  have hz : tensorPencil s T 0 = tensorContraction T (initialG s) := by
    funext i k
    simp only [tensorPencil, zero_mul, add_zero]
  by_cases h3 : j.val < 3
  · simpa only [ite_eq_left h3, mul_zero, hz] using h.baseProduct
  · by_cases h6 : j.val < 6
    · simpa only [ite_eq_right h3, ite_eq_left h6] using h.firstProduct
    · by_cases h8 : j.val < 8
      · simpa only [ite_eq_right h3, ite_eq_right h6, ite_eq_left h8] using h.secondProduct
      · by_cases h11 : j.val < 11
        · simpa only [ite_eq_right h3, ite_eq_right h6, ite_eq_right h8, ite_eq_left h11]
            using h.firstProduct
        · simpa only [ite_eq_right h3, ite_eq_right h6, ite_eq_right h8, ite_eq_right h11,
            mul_zero, hz] using h.baseProduct

theorem cycle_principal_pencil_transition {n r : ℕ} (s : Signs r) (T : Tensor n)
    (star : Bool) (theta : ℝ) (j : Fin 11) (hj : (cycleEntry star j).1 = true) :
    (fun i k => tensorPencil s T (theta * cyclePrincipalWeight star j.val) i k +
      planeTarget (theta * cycleWeight star j.val) (cyclePrevious star j) 0
        (tensorContraction T (initialH s)) i k) =
      tensorPencil s T (theta * cyclePrincipalWeight star (j.val + 1)) := by
  rw [cyclePrincipalWeight_step star j hj]
  funext i k
  simp only [tensorPencil, planeTarget, zero_sub, zero_pow (by decide : 2 ≠ 0),
    add_zero, div_one]
  ring

theorem cyclePlanned_auxiliary {n r : ℕ} (star : Bool) (j : Fin 11)
    (P Q : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ)
    (hj : (cycleEntry star j).1 = false) :
    cyclePlannedX star (j.val + 1) P H W = cyclePlannedX star j.val P H W ∧
      cyclePlannedY star (j.val + 1) Q H W = cyclePlannedY star j.val Q H W := by
  cases star <;> fin_cases j <;> norm_num [cycleEntry, cycleVisits] at *
  all_goals exact ⟨rfl, rfl⟩

end Proof
