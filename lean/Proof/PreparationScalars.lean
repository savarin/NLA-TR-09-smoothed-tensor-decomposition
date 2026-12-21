/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstAuxiliaryGeneric

/-!
# The finite preparation transition scalars

The six first-visit slopes are fixed rational data. Consecutive slopes differ and every
projection multiplier is positive, so all six paired targets have nonzero scale.
-/

@[expose] public section

noncomputable section

namespace Proof

def prepPrevious (j : ℕ) : ℝ := if j = 0 then 0 else prepSlope (j - 1)

def prepTheta : ℕ → ℝ
  | 0 => 1
  | j + 1 => prepTheta j * projectionFactor (prepPrevious j) (prepSlope j)

def prepCoefficient (j : ℕ) : ℝ :=
  prepTheta j * (prepSlope j - prepPrevious j) / (1 + (prepSlope j)^2)

theorem prep_transition_different (j : Fin 6) : prepSlope j.val ≠ prepPrevious j.val := by
  fin_cases j <;> norm_num [prepPrevious, prepSlope, alpha, kappa4_formula, bStar_value]

theorem prep_transition_positive (j : Fin 6) :
    0 < projectionFactor (prepPrevious j.val) (prepSlope j.val) := by
  fin_cases j <;> norm_num [prepPrevious, prepSlope, alpha, kappa4_formula,
    bStar_value, projectionFactor]

theorem prepTheta_pos (j : ℕ) (hj : j ≤ 6) : 0 < prepTheta j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
      exact mul_pos (ih (by omega)) (prep_transition_positive ⟨j, by omega⟩)

theorem prepCoefficient_ne_zero (j : Fin 6) : prepCoefficient j.val ≠ 0 := by
  unfold prepCoefficient
  exact div_ne_zero (mul_ne_zero (ne_of_gt (prepTheta_pos j.val (by have hj := j.isLt; omega)))
    (sub_ne_zero.mpr (prep_transition_different j))) (by positivity)

/-- On finishing a pair, the next pair starts from the slope just visited. -/
theorem prepPrevious_succ (j : ℕ) : prepPrevious (j + 1) = prepSlope j := by
  simp [prepPrevious]

/-- The sixth pair returns the plane residual to slope zero. -/
theorem prepPrevious_six : prepPrevious 6 = 0 := by rfl

end Proof
