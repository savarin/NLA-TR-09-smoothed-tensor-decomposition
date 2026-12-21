/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleBlockPlan
public import Proof.RectangularRanks

/-!
# Stored principal factors at all twelve cycle boundaries
-/

@[expose] public section

noncomputable section

namespace Proof

def cyclePlannedX {n r : ℕ} (star : Bool) (j : ℕ)
    (P : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ) :=
  if star then if 6 ≤ j ∧ j < 8 then P * W else P
  else if 3 ≤ j ∧ j < 11 then P * H else P

def cyclePlannedY {n r : ℕ} (star : Bool) (j : ℕ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ) :=
  if star then if 3 ≤ j ∧ j < 11 then Q * H.transpose else Q
  else if 6 ≤ j ∧ j < 8 then Q * W.transpose else Q

theorem cyclePlannedX_injective {n r : ℕ} (star : Bool) (j : ℕ)
    (P : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ)
    (hP : Function.Injective (designImage (fun i a => P i a))) (hH : IsUnit H) (hW : IsUnit W) :
    Function.Injective (designImage (fun i a => cyclePlannedX star j P H W i a)) := by
  unfold cyclePlannedX
  split_ifs
  all_goals first | exact hP | exact right_product_injective P W hP hW |
    exact right_product_injective P H hP hH

theorem cyclePlannedY_injective {n r : ℕ} (star : Bool) (j : ℕ)
    (Q : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ)
    (hQ : Function.Injective (designImage (fun i a => Q i a))) (hH : IsUnit H) (hW : IsUnit W) :
    Function.Injective (designImage (fun i a => cyclePlannedY star j Q H W i a)) := by
  unfold cyclePlannedY
  split_ifs
  all_goals first | exact hQ |
    exact right_product_injective Q H.transpose hQ ((Matrix.isUnit_transpose H).mpr hH) |
    exact right_product_injective Q W.transpose hQ ((Matrix.isUnit_transpose W).mpr hW)

theorem cyclePlanned_product {n r : ℕ} (star : Bool) (j : Fin 12)
    (P Q : Matrix (Fin n) (Fin r) ℝ) (H J W : Matrix (Fin r) (Fin r) ℝ)
    (hWH : W * H = J) (hHW : H * W = J) :
    cyclePlannedX star j.val P H W * (cyclePlannedY star j.val Q H W).transpose =
      if j.val < 3 then P * Q.transpose else if j.val < 6 then P * H * Q.transpose
      else if j.val < 8 then P * J * Q.transpose else if j.val < 11 then P * H * Q.transpose
      else P * Q.transpose := by
  have hs : P * (W * (H * Q.transpose)) = P * (J * Q.transpose) := by
    rw [← Matrix.mul_assoc W H Q.transpose, hWH]
  have ho : P * (H * (W * Q.transpose)) = P * (J * Q.transpose) := by
    rw [← Matrix.mul_assoc H W Q.transpose, hHW]
  cases star <;> fin_cases j <;>
    simp [cyclePlannedX, cyclePlannedY, Matrix.transpose_mul, Matrix.mul_assoc, hs, ho]

theorem cyclePlanned_frozen {n r : ℕ} (star : Bool) (j : Fin 11)
    (P Q : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ) :
    if cycleMode star j = 0 then
      cyclePlannedY star (j.val + 1) Q H W = cyclePlannedY star j.val Q H W
    else cyclePlannedX star (j.val + 1) P H W = cyclePlannedX star j.val P H W := by
  cases star <;> fin_cases j <;> rfl

theorem cyclePlanned_start {n r : ℕ} (star : Bool)
    (P Q : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ) :
    cyclePlannedX star 0 P H W = P ∧ cyclePlannedY star 0 Q H W = Q := by
  cases star <;> exact ⟨rfl, rfl⟩

theorem cyclePlanned_end {n r : ℕ} (star : Bool)
    (P Q : Matrix (Fin n) (Fin r) ℝ) (H W : Matrix (Fin r) (Fin r) ℝ) :
    cyclePlannedX star 11 P H W = P ∧ cyclePlannedY star 11 Q H W = Q := by
  cases star <;> exact ⟨rfl, rfl⟩

end Proof
