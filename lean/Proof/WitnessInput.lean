/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessParameter

/-!
# The corrected witness input frame

Section 6.1's B=F+f e transpose is full rank and excludes f from its column space.
Projection onto F identifies its coefficients exactly, including for every choice of signs.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def witnessB {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (e : Fin r) :
    Fin n → Fin r → ℝ := fun i l => F i l+(if l=e then f i else 0)

theorem witnessB_image {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (c : Fin r → ℝ) :
    designImage (witnessB F f e) c = (fun i => designImage F c i+c e * f i) := by
  funext i
  simp only [designImage, witnessB, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Projection onto the initial frame recovers every signal coefficient in the witness B. -/
theorem witnessB_frame_coordinates {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (hF : gramMatrix F = 1) (horth : ∀ l, (∑ i, F i l * f i) = 0)
    (c : Fin r → ℝ) : normalRhs F (designImage (witnessB F f e) c) = c := by
  rw [witnessB_image]
  funext l
  unfold normalRhs
  simp only [mul_add, Finset.sum_add_distrib]
  have hfirst : (∑ i, F i l * designImage F c i) = c l := by
    rw [← gram_action, hF, Matrix.one_mulVec]
  have hsecond : (∑ i, F i l * (c e * f i)) = c e * (∑ i, F i l * f i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfirst, hsecond, horth]
  ring

/-- The corrected B has full column rank. -/
theorem witnessB_injective {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (hF : gramMatrix F = 1) (horth : ∀ l, (∑ i, F i l * f i) = 0) :
    Function.Injective (designImage (witnessB F f e)) := by
  intro c d h
  have he := congrArg (normalRhs F) h
  rw [witnessB_frame_coordinates F f e hF horth c,
    witnessB_frame_coordinates F f e hF horth d] at he
  exact he

/-- The extra coordinate f is outside the corrected B column space. -/
theorem witnessB_excludes_extra {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (e : Fin r) (hF : gramMatrix F = 1) (hf : f ≠ 0)
    (horth : ∀ l, (∑ i, F i l * f i) = 0) : f ∉ Set.range (designImage (witnessB F f e)) := by
  rintro ⟨c, hc⟩
  have he := congrArg (normalRhs F) hc
  rw [witnessB_frame_coordinates F f e hF horth c] at he
  have hzero : normalRhs F f = 0 := by
    funext l
    exact horth l
  rw [hzero] at he
  rw [he, designImage_zero] at hc
  exact hf hc.symm

/-- Every geometric cycle-pair node is negative, as used in the small-delta witness. -/
theorem pairNode_negative (theta : ℝ) (htheta : 0 < theta) (j : ℕ) : pairNode theta j < 0 := by
  unfold pairNode
  have hta := (tau_pos_lt_one bStar bStar_pos bStar_lt_one.le).1
  have hq := pairRatio_pos_lt_one.1
  have hb := bStar_pos
  have hpos : 0 < bStar * tau bStar * theta * pairRatio^j := by positivity
  nlinarith

/-- A single delta works for any finite prefix of the actual two-cycle node sequence. -/
theorem exists_pair_witness_parameter (theta : ℝ) (htheta : 0 < theta) (m : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧
      delta * (∑ i : Fin m, (cycleW 1-1) * (-pairNode theta i.val)) < 1 ∧
      ∀ i : Fin m, 0 < 1+pairNode theta i.val * delta ∧ 1+pairNode theta i.val * delta < 1 ∧
        0 < (1+cycleW bStar * pairNode theta i.val * delta)/(1+pairNode theta i.val * delta) ∧
        (1+cycleW bStar * pairNode theta i.val * delta)/(1+pairNode theta i.val * delta) < 1 ∧
        0 < (1+cycleW 1 * pairNode theta i.val * delta)/(1+pairNode theta i.val * delta) ∧
        (1+cycleW 1 * pairNode theta i.val * delta)/(1+pairNode theta i.val * delta) < 1 := by
  exact exists_witness_parameter (fun i : Fin m => pairNode theta i.val)
    (fun i => pairNode_negative theta htheta i.val) (cycleW bStar) (cycleW 1)
    (cycleW_gt_one bStar bStar_pos bStar_lt_one.le) (cycleW_gt_one 1 (by norm_num) (by norm_num))

end Proof
