/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.JointSolves

/-!
# Scalar cycle identities

Section 1's fixed slopes and Section 3's four principal increments. Positivity and the
geometric distinctness of cycle-pair nodes are proved separately from matrix invertibility.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def kappa1 (b : ℝ) : ℝ := cycleFactor (-1) (alpha b)
def kappa2 : ℝ := cycleFactor (-1) (1/2)
def kappa3 : ℝ := projectionFactor 0 (-1)

theorem kappa2_value : kappa2 = 1/5 := by
  norm_num [kappa2, cycleFactor, projectionFactor]

theorem kappa3_value : kappa3 = 1/2 := by
  norm_num [kappa3, projectionFactor]

theorem kappa4_formula (b : ℝ) : kappa4 b = 4*(1-b/2)/(5*(1+b^2)) := by
  unfold kappa4 cycleFactor projectionFactor
  have hd : (1+b^2 : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem alpha_one_value : alpha 1 = 1/50 := by
  norm_num [alpha, kappa4, cycleFactor, projectionFactor]

theorem bStar_value : bStar = 49/5002 := by
  norm_num [bStar, tau, alpha, kappa4, cycleFactor, projectionFactor]

theorem bStar_pos : 0 < bStar := by rw [bStar_value]; norm_num

theorem bStar_lt_one : bStar < 1 := by rw [bStar_value]; norm_num

theorem tau_eq_kappa (b : ℝ) : tau b = kappa1 b*kappa2*kappa3*kappa4 b := by rfl

theorem kappa4_pos_lt_one (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    0 < kappa4 b ∧ kappa4 b < 1 := by
  rw [kappa4_formula]
  have hd : 0 < (5*(1+b^2) : ℝ) := by positivity
  constructor
  · exact div_pos (by linarith) hd
  · rw [div_lt_one hd]
    nlinarith [sq_nonneg b]

theorem alpha_pos_lt (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    0 < alpha b ∧ alpha b < b ∧ alpha b < 1/2 := by
  obtain ⟨hk0, hk1⟩ := kappa4_pos_lt_one b hb hb1
  unfold alpha
  constructor
  · positivity
  · constructor <;> nlinarith

theorem kappa1_formula (b : ℝ) : kappa1 b = (1-alpha b)/(2*(1+(alpha b)^2)) := by
  unfold kappa1 cycleFactor projectionFactor
  have hd : (1+(alpha b)^2 : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem kappa1_pos_lt_one (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) :
    0 < kappa1 b ∧ kappa1 b < 1 := by
  obtain ⟨ha0, _, ha1⟩ := alpha_pos_lt b hb hb1
  rw [kappa1_formula]
  have hd : 0 < (2*(1+(alpha b)^2) : ℝ) := by positivity
  constructor
  · exact div_pos (by linarith) hd
  · rw [div_lt_one hd]
    nlinarith [sq_nonneg (alpha b)]

theorem tau_pos_lt_one (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) : 0 < tau b ∧ tau b < 1 := by
  obtain ⟨h10, h11⟩ := kappa1_pos_lt_one b hb hb1
  obtain ⟨h40, h41⟩ := kappa4_pos_lt_one b hb hb1
  rw [tau_eq_kappa, kappa2_value, kappa3_value]
  constructor
  · positivity
  · nlinarith [mul_pos h10 h40, mul_lt_mul_of_pos_left h41 h10]

def cycleD1 (b : ℝ) : ℝ := -alpha b*kappa1 b
def cycleD2 (b : ℝ) : ℝ := -kappa1 b*kappa2/2
def cycleD3 (b : ℝ) : ℝ := kappa1 b*kappa2*kappa3
def cycleD4 (b : ℝ) : ℝ := b*tau b

theorem cycleD1_eq (b : ℝ) : cycleD1 b = -b*tau b := by
  rw [cycleD1, alpha, tau_eq_kappa, kappa2_value, kappa3_value]
  ring

theorem cycleD3_eq (b : ℝ) : cycleD3 b = -cycleD2 b := by
  rw [cycleD3, cycleD2, kappa3_value]
  ring

theorem cycleD4_eq (b : ℝ) : cycleD4 b = -cycleD1 b := by
  rw [cycleD4, cycleD1_eq]
  ring

def cycleW (b : ℝ) : ℝ := (cycleD1 b+cycleD2 b)/cycleD1 b

theorem cycleW_gt_one (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) : 1 < cycleW b := by
  have ht := (tau_pos_lt_one b hb hb1).1
  have hk := (kappa1_pos_lt_one b hb hb1).1
  have hd1 : cycleD1 b < 0 := by rw [cycleD1_eq]; nlinarith
  have hd2 : cycleD2 b < 0 := by rw [cycleD2, kappa2_value]; nlinarith
  unfold cycleW
  rw [lt_div_iff_of_neg hd1]
  linarith

def pairRatio : ℝ := tau bStar*tau 1

def pairNode (theta : ℝ) (j : ℕ) : ℝ := -bStar*tau bStar*theta*pairRatio^j

theorem pairRatio_pos_lt_one : 0 < pairRatio ∧ pairRatio < 1 := by
  obtain ⟨ha0, ha1⟩ := tau_pos_lt_one bStar bStar_pos bStar_lt_one.le
  obtain ⟨hb0, hb1⟩ := tau_pos_lt_one 1 (by norm_num) (by norm_num)
  unfold pairRatio
  constructor
  · positivity
  · nlinarith [mul_lt_mul_of_pos_left hb1 ha0]

theorem pairNode_ne_zero (theta : ℝ) (htheta : 0 < theta) (j : ℕ) : pairNode theta j ≠ 0 := by
  unfold pairNode
  have hta := (tau_pos_lt_one bStar bStar_pos bStar_lt_one.le).1
  have hq := pairRatio_pos_lt_one.1
  have hc : -bStar*tau bStar*theta ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt bStar_pos)) (ne_of_gt hta))
      (ne_of_gt htheta)
  exact mul_ne_zero hc (pow_ne_zero j (ne_of_gt hq))

theorem pairNode_injective (theta : ℝ) (htheta : 0 < theta) :
    Function.Injective (pairNode theta) := by
  intro i j hij
  have hc : -bStar*tau bStar*theta ≠ 0 := by
    have ht := (tau_pos_lt_one bStar bStar_pos bStar_lt_one.le).1
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt bStar_pos))
      (ne_of_gt ht)) (ne_of_gt htheta)
  have he : pairRatio^i = pairRatio^j := mul_left_cancel₀ hc hij
  exact pow_right_injective₀ pairRatio_pos_lt_one.1 (ne_of_lt pairRatio_pos_lt_one.2) he

/-- The two cycles in a pair use the same t parameter because bStar=tau(1). -/
theorem paired_t_equal (theta : ℝ) :
    theta*cycleD1 bStar = (tau bStar*theta)*cycleD1 1 := by
  rw [cycleD1_eq, cycleD1_eq]
  unfold bStar
  ring

end Proof
