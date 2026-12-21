/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningRightRank

/-!
# The three final preparation rescalings

The groups at slopes 1/2, -1 and 0 receive increments with their existing signs. Their
new products remain nonzero, and the full plane scalar ends at prepTheta(6)/5.
-/

@[expose] public section

noncomputable section

namespace Proof

def prepExtraTwo : ℝ := prepCoefficient 2 + 2 * prepTheta 6 / 5
def prepExtraFour : ℝ := prepCoefficient 4 - 3 * prepTheta 6 / 5
def prepExtraFive : ℝ := prepCoefficient 5 + prepTheta 6 / 5
def prepExtraYScale : ℝ := prepExtraFour / prepCoefficient 4
def prepFinalTheta : ℝ := prepTheta 6 / 5

theorem prepCoefficient_two_pos : 0 < prepCoefficient 2 := by
  unfold prepCoefficient
  apply div_pos
  · apply mul_pos (prepTheta_pos 2 (by decide))
    norm_num [prepSlope, prepPrevious, alpha_one_value]
  · positivity

theorem prepCoefficient_four_neg : prepCoefficient 4 < 0 := by
  unfold prepCoefficient
  apply div_neg_of_neg_of_pos
  · apply mul_neg_of_pos_of_neg (prepTheta_pos 4 (by decide))
    norm_num [prepSlope, prepPrevious, bStar_value]
  · positivity

theorem prepCoefficient_five_pos : 0 < prepCoefficient 5 := by
  unfold prepCoefficient
  apply div_pos
  · apply mul_pos (prepTheta_pos 5 (by decide))
    norm_num [prepSlope, prepPrevious]
  · positivity

theorem prepExtraTwo_pos : 0 < prepExtraTwo := by
  have h := prepTheta_pos 6 le_rfl
  have hc := prepCoefficient_two_pos
  unfold prepExtraTwo
  linarith

theorem prepExtraFour_neg : prepExtraFour < 0 := by
  have h := prepTheta_pos 6 le_rfl
  have hc := prepCoefficient_four_neg
  unfold prepExtraFour
  linarith

theorem prepExtraFive_pos : 0 < prepExtraFive := by
  have h := prepTheta_pos 6 le_rfl
  have hc := prepCoefficient_five_pos
  unfold prepExtraFive
  linarith

theorem prepExtraYScale_ne_zero : prepExtraYScale ≠ 0 := by
  exact div_ne_zero (ne_of_lt prepExtraFour_neg) (ne_of_lt prepCoefficient_four_neg)

theorem prepFinalTheta_pos : 0 < prepFinalTheta := by
  exact div_pos (prepTheta_pos 6 le_rfl) (by norm_num)

end Proof
