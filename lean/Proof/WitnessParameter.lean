/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessBases

/-!
# Choosing the witness parameter

A single positive delta simultaneously keeps both cycles' diagonal entries positive and
bounds the aggregate exceptional-cycle decrement. The choice depends on only finitely many nodes.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- The reviewed witness has a positive parameter satisfying every finite scalar basis test. -/
theorem exists_witness_parameter {m : ℕ} (nodes : Fin m → ℝ) (hnodes : ∀ i, nodes i < 0)
    (wStar wOne : ℝ) (hwStar : 1 < wStar) (hwOne : 1 < wOne) :
    ∃ delta : ℝ, 0 < delta ∧
      delta * (∑ i, (wOne-1) * (-nodes i)) < 1 ∧
      ∀ i, 0 < 1+nodes i * delta ∧ 1+nodes i * delta < 1 ∧
        0 < (1+wStar * nodes i * delta)/(1+nodes i * delta) ∧
        (1+wStar * nodes i * delta)/(1+nodes i * delta) < 1 ∧
        0 < (1+wOne * nodes i * delta)/(1+nodes i * delta) ∧
        (1+wOne * nodes i * delta)/(1+nodes i * delta) < 1 := by
  let a := fun i => -wStar * nodes i-wOne * nodes i+(wOne-1) * (-nodes i)
  have hstar : ∀ i, 0 < -wStar * nodes i := by
    intro i
    have hw : 0 < wStar := by linarith
    nlinarith [mul_neg_of_pos_of_neg hw (hnodes i)]
  have hone : ∀ i, 0 < -wOne * nodes i := by
    intro i
    have hw : 0 < wOne := by linarith
    nlinarith [mul_neg_of_pos_of_neg hw (hnodes i)]
  have hdec : ∀ i, 0 < (wOne-1) * (-nodes i) := by
    intro i
    exact mul_pos (by linarith) (neg_pos.mpr (hnodes i))
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    have h1 := hstar i
    have h2 := hone i
    have h3 := hdec i
    dsimp only [a]
    linarith
  have hleS : ∀ i, -wStar * nodes i ≤ a i := by
    intro i
    have h2 := hone i
    have h3 := hdec i
    dsimp only [a]
    linarith
  have hleO : ∀ i, -wOne * nodes i ≤ a i := by
    intro i
    have h1 := hstar i
    have h3 := hdec i
    dsimp only [a]
    linarith
  have hleD : ∀ i, (wOne-1) * (-nodes i) ≤ a i := by
    intro i
    have h1 := hstar i
    have h2 := hone i
    dsimp only [a]
    linarith
  obtain ⟨delta, hd, hbudget, hall⟩ := exists_small_positive_parameter a ha
  refine ⟨delta, hd, ?_, ?_⟩
  · have hsum : (∑ i, (wOne-1) * (-nodes i)) ≤ ∑ i, a i :=
      Finset.sum_le_sum (fun i _ => hleD i)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum hd.le) hbudget
  · intro i
    have hbs : delta * (-wStar * nodes i) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hleS i) hd.le) (hall i)
    have hbo : delta * (-wOne * nodes i) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hleO i) hd.le) (hall i)
    have hnode : nodes i * delta < 0 := mul_neg_of_neg_of_pos (hnodes i) hd
    have hscale : (wStar-1) * (nodes i * delta) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hnode
    have hh : 0 < 1+nodes i * delta := by nlinarith
    have hhs : 0 < 1+wStar * nodes i * delta := by nlinarith
    have hho : 0 < 1+wOne * nodes i * delta := by nlinarith
    refine ⟨hh, by linarith, div_pos hhs hh, ?_, div_pos hho hh, ?_⟩
    · rw [div_lt_one hh]
      nlinarith
    · rw [div_lt_one hh]
      have ho : (wOne-1) * (nodes i * delta) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hnode
      nlinarith

/-- Each exceptional decrement is exactly linear in the chosen delta. -/
theorem witness_decrement_linear (t w delta : ℝ) (hh : 1 + t * delta ≠ 0) :
    (1 + t * delta) * (1-(1+w * t * delta)/(1 + t * delta)) = (w-1) * (-t) * delta := by
  field_simp [hh]
  ring

end Proof
