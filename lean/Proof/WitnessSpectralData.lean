/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessOpening
public import Proof.SourceSpectralData
public import Proof.PrincipalDiagonalGeneric

/-!
# Static cycle data at the repeated-ratio matrix witness

The geometric nodes approach zero from below, so positivity at the first node
certifies every later principal diagonal, including the countable context interface.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem pairNode_first_le (theta : ℝ) (htheta : 0 < theta) (j : ℕ) :
    pairNode theta 0 ≤ pairNode theta j := by
  have hp : pairRatio ^ j ≤ 1 :=
    pow_le_one₀ pairRatio_pos_lt_one.1.le pairRatio_pos_lt_one.2.le
  have hc : -bStar * tau bStar * theta < 0 := by
    have ht := (tau_pos_lt_one bStar bStar_pos bStar_lt_one.le).1
    have hb := bStar_pos
    nlinarith [mul_pos (mul_pos hb ht) htheta]
  unfold pairNode
  simp only [pow_zero, mul_one]
  have he := mul_le_mul_of_nonpos_left hp hc.le
  simpa only [mul_one] using he

theorem witnessPoint_spectral {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) (hd : 0 < delta)
    (hh : 0 < 1 + pairNode prepFinalTheta 0 * delta)
    (hj : ∀ star : Bool,
      0 < 1 + cycleW (if star then bStar else 1) * pairNode prepFinalTheta 0 * delta) :
    Nonempty (SourceSpectralData s (witnessPoint n r hr s delta)) := by
  have hH : ∀ j, 0 < 1 + pairNode prepFinalTheta j * delta := by
    intro j
    have he := mul_le_mul_of_nonneg_right
      (pairNode_first_le prepFinalTheta prepFinalTheta_pos j) hd.le
    linarith
  have hJ : ∀ j, ∀ star : Bool,
      0 < 1 + cycleW (if star then bStar else 1) * pairNode prepFinalTheta j * delta := by
    intro j star
    have hw : 0 < cycleW (if star then bStar else 1) := by
      cases star
      · change 0 < cycleW 1
        linarith [cycleW_gt_one 1 (by norm_num) (by norm_num)]
      · change 0 < cycleW bStar
        linarith [cycleW_gt_one bStar bStar_pos bStar_lt_one.le]
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pairNode_first_le prepFinalTheta prepFinalTheta_pos j) hw.le) hd.le
    linarith [hj star]
  refine ⟨⟨1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [witnessPoint_S hr hn s delta, Matrix.one_mul]
  · intro a
    rw [(witnessPoint_prescriptions hr hn s delta).1]
    exact one_ne_zero
  · intro j
    rw [witnessPoint_lambda hr hn s delta]
    exact diagonal_isUnit_of_ne_zero _ (fun _ => ne_of_gt (hH j))
  · intro j a
    rw [witnessPoint_lambda hr hn s delta]
    exact ne_of_gt (hH j)
  · intro j star
    rw [witnessPoint_lambda hr hn s delta]
    exact diagonal_isUnit_of_ne_zero _
      (fun _ => div_ne_zero (ne_of_gt (hJ j star)) (ne_of_gt (hH j)))

end Proof
