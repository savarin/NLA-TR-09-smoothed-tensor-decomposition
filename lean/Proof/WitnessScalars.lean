/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalCycle

/-!
# Scalar continuation at the corrected changing-basis witness

Section 6.1: ordinary principal cycles reset xi,zeta exactly. An exceptional Y cycle changes
their product by the explicitly controlled decrement h * (1 - w).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def witnessStarZeta (xi zeta h : ℝ) : ℝ := zeta-(h-1)/xi

def witnessStarXi (xi zeta h w : ℝ) : ℝ :=
  xi-(w-1) * h/witnessStarZeta xi zeta h

/-- The two X corrections in the star cycle cancel exactly. -/
theorem witness_star_x_reset (xi zeta h w : ℝ) :
    witnessStarXi xi zeta h w-(1 - w) * h/witnessStarZeta xi zeta h = xi := by
  unfold witnessStarXi
  ring

/-- After the X reset, the two Y corrections in the star cycle cancel exactly. -/
theorem witness_star_zeta_reset (xi zeta h : ℝ) :
    witnessStarZeta xi zeta h-(1-h)/xi = zeta := by
  unfold witnessStarZeta
  ring

/-- All intermediate star-cycle bases stay nondegenerate under the displayed scalar conditions. -/
theorem witness_star_positive (xi zeta h w : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hh : 0 < h) (hh1 : h < 1) (hw : w < 1) :
    0 < witnessStarZeta xi zeta h ∧ 0 < witnessStarXi xi zeta h w := by
  have hz : 0 < witnessStarZeta xi zeta h := by
    unfold witnessStarZeta
    have hd : (h-1)/xi < 0 := div_neg_of_neg_of_pos (by linarith) hxi
    linarith
  refine ⟨hz, ?_⟩
  unfold witnessStarXi
  have hd : (w-1) * h/witnessStarZeta xi zeta h < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hh) hz
  linarith

def witnessOneXi (xi zeta h : ℝ) : ℝ := xi-(h-1)/zeta

def witnessOneZeta (xi zeta h w : ℝ) : ℝ := zeta-h * (w-1)/witnessOneXi xi zeta h

/-- The ordinary cycle's two Y corrections cancel exactly. -/
theorem witness_one_zeta_reset (xi zeta h w : ℝ) :
    witnessOneZeta xi zeta h w-h * (1 - w)/witnessOneXi xi zeta h = zeta := by
  unfold witnessOneZeta
  ring

/-- With zeta restored, the two X corrections cancel exactly. -/
theorem witness_one_x_reset (xi zeta h : ℝ) :
    witnessOneXi xi zeta h-(1-h)/zeta = xi := by
  unfold witnessOneXi
  ring

theorem witness_one_positive (xi zeta h w : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hh : 0 < h) (hh1 : h < 1) (hw : w < 1) :
    0 < witnessOneXi xi zeta h ∧ 0 < witnessOneZeta xi zeta h w := by
  have hx : 0 < witnessOneXi xi zeta h := by
    unfold witnessOneXi
    have hd : (h-1)/zeta < 0 := div_neg_of_neg_of_pos (by linarith) hzeta
    linarith
  refine ⟨hx, ?_⟩
  unfold witnessOneZeta
  have hd : h * (w-1)/witnessOneXi xi zeta h < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh (by linarith)) hx
  linarith

def witnessExceptionalZeta (xi zeta h w : ℝ) : ℝ :=
  zeta-h * (1 - w)/witnessOneXi xi zeta h

def witnessExceptionalXi (xi zeta h w : ℝ) : ℝ :=
  witnessOneXi xi zeta h-(1-h)/witnessExceptionalZeta xi zeta h w

/-- The exceptional cycle has an exact product decrement; no asymptotic notation is needed. -/
theorem witness_exceptional_product (xi zeta h w : ℝ) (hzeta : zeta ≠ 0)
    (hx : witnessOneXi xi zeta h ≠ 0) (hz : witnessExceptionalZeta xi zeta h w ≠ 0) :
    witnessExceptionalXi xi zeta h w * witnessExceptionalZeta xi zeta h w =
      xi * zeta-h * (1 - w) := by
  have hxi : witnessOneXi xi zeta h * zeta = xi * zeta-(h-1) := by
    unfold witnessOneXi
    field_simp [hzeta]
  have hze : witnessOneXi xi zeta h * witnessExceptionalZeta xi zeta h w =
      witnessOneXi xi zeta h * zeta-h * (1 - w) := by
    unfold witnessExceptionalZeta
    field_simp [hx]
  unfold witnessExceptionalXi
  rw [sub_mul, div_mul_cancel₀ _ hz]
  linarith

/-- A positive product margin controls every basis denominator during an exceptional cycle. -/
theorem witness_exceptional_positive (xi zeta h w : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hh1 : h < 1) (hmargin : h * (1 - w) < xi * zeta) :
    0 < witnessOneXi xi zeta h ∧ 0 < witnessExceptionalZeta xi zeta h w ∧
      0 < witnessExceptionalXi xi zeta h w := by
  have hx : 0 < witnessOneXi xi zeta h := by
    unfold witnessOneXi
    have hd : (h-1)/zeta < 0 := div_neg_of_neg_of_pos (by linarith) hzeta
    linarith
  have hlarger : xi < witnessOneXi xi zeta h := by
    unfold witnessOneXi
    have hd : (h-1)/zeta < 0 := div_neg_of_neg_of_pos (by linarith) hzeta
    linarith
  have hz : 0 < witnessExceptionalZeta xi zeta h w := by
    unfold witnessExceptionalZeta
    have he : h * (1 - w)/witnessOneXi xi zeta h < zeta := by
      rw [div_lt_iff₀ hx]
      nlinarith
    linarith
  refine ⟨hx, hz, ?_⟩
  have he := witness_exceptional_product xi zeta h w (ne_of_gt hzeta) (ne_of_gt hx) (ne_of_gt hz)
  nlinarith

end Proof
