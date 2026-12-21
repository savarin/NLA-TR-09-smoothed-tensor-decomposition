/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCyclePrefix

/-!
# A finite remaining decrement budget for the full corrected matrix witness
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def witnessPairDecrement (delta : ℝ) (pair : ℕ) : ℝ :=
  delta * ((cycleW 1 - 1) * (-pairNode prepFinalTheta pair))

def witnessRemaining (r : ℕ) (delta : ℝ) (pairs : ℕ) : ℝ :=
  ∑ i : Fin (3 * r - 1), if pairs ≤ i.val then witnessPairDecrement delta i.val else 0

theorem witness_pair_decrement_nonneg (delta : ℝ) (hd : 0 ≤ delta) (pair : ℕ) :
    0 ≤ witnessPairDecrement delta pair := by
  have hw := cycleW_gt_one 1 (by norm_num) (by norm_num)
  have ht := pairNode_negative prepFinalTheta prepFinalTheta_pos pair
  exact mul_nonneg hd (mul_nonneg (by linarith) (by linarith))

theorem witness_remaining_nonneg (r : ℕ) (delta : ℝ) (hd : 0 ≤ delta) (pairs : ℕ) :
    0 ≤ witnessRemaining r delta pairs := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact witness_pair_decrement_nonneg delta hd i.val
  · exact le_rfl

theorem witness_remaining_zero (r : ℕ) (delta : ℝ) :
    witnessRemaining r delta 0 =
      delta * (∑ i : Fin (3 * r - 1), (cycleW 1 - 1) * (-pairNode prepFinalTheta i.val)) := by
  simp only [witnessRemaining, Nat.zero_le, ite_true, witnessPairDecrement, Finset.mul_sum]

theorem witness_remaining_step {r : ℕ} (delta : ℝ) (pair : Fin (3 * r - 1)) :
    witnessRemaining r delta pair.val = witnessPairDecrement delta pair.val +
      witnessRemaining r delta (pair.val+1) := by
  have he : ∀ i : Fin (3 * r - 1),
      (if pair.val ≤ i.val then witnessPairDecrement delta i.val else 0) =
        (if i = pair then witnessPairDecrement delta i.val else 0) +
        (if pair.val+1 ≤ i.val then witnessPairDecrement delta i.val else 0) := by
    intro i
    by_cases hi : i = pair
    · subst i
      simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, add_zero]
    · have hv : i.val ≠ pair.val := fun h => hi (Fin.ext h)
      have hh : pair.val ≤ i.val ↔ pair.val+1 ≤ i.val := by omega
      simp only [hi, ite_false, zero_add, hh]
  unfold witnessRemaining
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem WitnessSetup.pair_decrement {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) :
    witnessH v.delta pair.val * (1 - witnessW v.delta pair.val false) =
      witnessPairDecrement v.delta pair.val := by
  have hh := (v.cycle_scalars pair).1
  have he := witness_decrement_linear (pairNode prepFinalTheta pair.val) (cycleW 1)
    v.delta (ne_of_gt hh)
  change (1 + pairNode prepFinalTheta pair.val * v.delta) *
    (1 - (1 + cycleW 1 * pairNode prepFinalTheta pair.val * v.delta) /
      (1 + pairNode prepFinalTheta pair.val * v.delta)) = _
  rw [he]
  unfold witnessPairDecrement
  ring

theorem WitnessSetup.remaining_initial {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) : witnessRemaining r v.delta 0 < 1 := by
  rw [witness_remaining_zero]
  exact v.budget

theorem witness_remaining_margin {r : ℕ} (delta : ℝ) (hd : 0 ≤ delta)
    (pair : Fin (3 * r - 1)) (xi zeta : ℝ)
    (hb : witnessRemaining r delta pair.val < xi * zeta) :
    witnessPairDecrement delta pair.val < xi * zeta := by
  rw [witness_remaining_step delta pair] at hb
  have hn := witness_remaining_nonneg r delta hd (pair.val+1)
  linarith

end Proof
