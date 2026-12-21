/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleWeights
public import Proof.CycleBlockPlan

/-!
# Scalar invariants at every cycle boundary and between successive cycle pairs
-/

@[expose] public section

noncomputable section

namespace Proof

def cycleBoundarySlope (star : Bool) (j : ℕ) : ℝ :=
  if j = 0 then 0 else cycleSlope star (cyclePosition (j - 1))

theorem cyclePosition_val {j : Fin 11} : cyclePosition j.val = j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

theorem cycleBoundary_before (star : Bool) (j : Fin 11) :
    cycleBoundarySlope star j.val = cyclePrevious star j := by
  unfold cycleBoundarySlope cyclePrevious
  split_ifs with hj
  · rfl
  · congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have h := j.isLt; omega)

theorem cycleBoundary_after (star : Bool) (j : Fin 11) :
    cycleBoundarySlope star (j.val + 1) = cycleSlope star j := by
  simp only [cycleBoundarySlope, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, cyclePosition_val]

theorem cycleBoundary_end (star : Bool) : cycleBoundarySlope star 11 = 0 := by
  cases star <;> rfl

theorem cycleSlope_principal (star : Bool) (j : Fin 11)
    (hj : (cycleEntry star j).1 = true) : cycleSlope star j = 0 := by
  change (if (cycleEntry star j).1 then 0 else prepSlope (cycleEntry star j).2) = 0
  rw [hj]
  rfl

theorem cyclePrevious_principal_ne_zero (star : Bool) (j : Fin 11)
    (hj : (cycleEntry star j).1 = true) : cyclePrevious star j ≠ 0 := by
  have he := (cycle_transitions star j).1
  rw [cycleSlope_principal star j hj] at he
  exact Ne.symm he

theorem cycleWeight_principal (star : Bool) (j : Fin 11)
    (hj : (cycleEntry star j).1 = true) : cycleWeight star (j.val + 1) = cycleWeight star j.val :=
    by simp only [cycleWeight, cyclePosition_val, cycleSlope_principal star j hj,
      projectionFactor, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, div_one, mul_one]

theorem cyclePrincipalWeight_step (star : Bool) (j : Fin 11)
    (hj : (cycleEntry star j).1 = true) :
    cyclePrincipalWeight star (j.val + 1) =
      cyclePrincipalWeight star j.val - cycleWeight star j.val * cyclePrevious star j := by
  change cyclePrincipalWeight star j.val +
    (if (cycleEntry star j).1 then
      -cycleWeight star j.val * cyclePrevious star (cyclePosition j.val) else 0) = _
  rw [hj, cyclePosition_val]
  simp only [ite_true]
  ring

def cycleStartTheta (pair : ℕ) (star : Bool) : ℝ :=
  if star then prepFinalTheta * pairRatio ^ pair
  else tau bStar * (prepFinalTheta * pairRatio ^ pair)

theorem cycleStartTheta_pos (pair : ℕ) (star : Bool) : 0 < cycleStartTheta pair star := by
  have hp := prepFinalTheta_pos
  have hq := pairRatio_pos_lt_one.1
  have ht := (tau_pos_lt_one bStar bStar_pos bStar_lt_one.le).1
  cases star <;> dsimp only [cycleStartTheta] <;> positivity

theorem cycleStartTheta_node (pair : ℕ) (star : Bool) :
    cycleStartTheta pair star * cycleD1 (if star then bStar else 1) =
      pairNode prepFinalTheta pair := by
  cases star
  · change (tau bStar * (prepFinalTheta * pairRatio ^ pair)) * cycleD1 1 = _
    rw [← paired_t_equal, cycleD1_eq]
    unfold pairNode
    ring
  · change (prepFinalTheta * pairRatio ^ pair) * cycleD1 bStar = _
    rw [cycleD1_eq]
    unfold pairNode
    ring

theorem cycleStartTheta_star_end (pair : ℕ) :
    cycleStartTheta pair true * tau bStar = cycleStartTheta pair false := by
  simp only [cycleStartTheta, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem cycleStartTheta_one_end (pair : ℕ) :
    cycleStartTheta pair false * tau 1 = cycleStartTheta (pair + 1) true := by
  simp only [cycleStartTheta, Bool.false_eq_true, ite_false, ite_true, pow_succ, pairRatio]
  ring

theorem cycleW_times_D1 (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    cycleW b * cycleD1 b = cycleD1 b + cycleD2 b := by
  have hd : cycleD1 b ≠ 0 := by
    rw [cycleD1_eq]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hb))
      (ne_of_gt (tau_pos_lt_one b hb hb1).1)
  exact div_mul_cancel₀ _ hd

theorem cycleStartTheta_Jnode (pair : ℕ) (star : Bool) :
    cycleW (if star then bStar else 1) * pairNode prepFinalTheta pair =
      cycleStartTheta pair star *
        (cycleD1 (if star then bStar else 1) + cycleD2 (if star then bStar else 1)) := by
  have hb : 0 < (if star then bStar else (1 : ℝ)) := by
    cases star
    · exact zero_lt_one
    · exact bStar_pos
  have hb1 : (if star then bStar else (1 : ℝ)) ≤ 1 := by
    cases star
    · exact le_rfl
    · exact bStar_lt_one.le
  rw [← cycleStartTheta_node pair star]
  calc
    _ = cycleStartTheta pair star *
        (cycleW (if star then bStar else 1) * cycleD1 (if star then bStar else 1)) := by ring
    _ = _ := by rw [cycleW_times_D1 _ hb hb1]

end Proof
