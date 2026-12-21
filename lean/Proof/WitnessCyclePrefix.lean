/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCycleExceptional

/-!
# Constructing every actual block of one complete corrected-witness cycle
-/

@[expose] public section

noncomputable section

namespace Proof

theorem WitnessSetup.cycle_prefix {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta) (hell : ell ≠ 0)
    (hmargin : star = false → r ≤ pair.val →
      witnessH v.delta pair.val * (1 - witnessW v.delta pair.val star) < xi * zeta)
    (hrecord : star = true → ell = witnessRecordedEll xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star))
    (p : Factors n (width r)) (hp : WitnessCycleState v pair star xi zeta ell 0 p) :
    ∃ q, WitnessCycleState v pair star xi zeta ell 11 q ∧
      CertifiedPrefix (inputTensor v.context.w) (cycleBlocks r pair.val star) p q := by
  apply cycle_prefix_of_state_steps (inputTensor v.context.w) pair.val star
    (fun k state => WitnessCycleState v pair star xi zeta ell k state) p hp
  intro j state hstate
  by_cases hj : (cycleEntry star j).1 = true
  · rcases cycleMode_cases star j with hm | hm
    · exact hstate.X_step v pair star xi zeta ell hxi hzeta hmargin hrecord j state hj hm
    · by_cases hex : j.val = 5 ∧ r ≤ pair.val
      · obtain ⟨hj5, hlate⟩ := hex
        have heq : j = (5 : Fin 11) := Fin.ext hj5
        subst j
        have hs : star = false := by
          cases star
          · rfl
          · norm_num [cycleMode] at hm
        subst star
        exact hstate.Y_recorded_step v pair hlate xi zeta ell hell state
      · have hdefault : j.val ≠ 5 ∨ pair.val < r := by omega
        exact hstate.Y_default_step v pair star xi zeta ell hxi hzeta hmargin
          j state hj hm hdefault
  · have hh : (cycleEntry star j).1 = false := Bool.eq_false_iff.mpr hj
    exact hstate.auxiliary_step v pair star xi zeta ell j state hh

theorem WitnessCycleState.start {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (p : Factors n (width r))
    (hgeometry : CycleInvariant (v.context.cycle pair.val star) 0 p)
    (hbases : WitnessBasisForms hr (fun i a => witnessA n r i a)
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s) xi zeta p)
    (hX : (fun i => p 0 i (recordedSlot r hr pair)) =
      witnessCycleRecordedX hr star 0 (fun i a => witnessA n r i a) ell)
    (hY : (fun i => p 1 i (recordedSlot r hr pair)) = initialExtra s) :
    WitnessCycleState v pair star xi zeta ell 0 p := by
  refine ⟨by decide, hgeometry, ?_, ⟨hX, ?_⟩⟩
  · rw [(witness_cycle_start star (decide (r ≤ pair.val)) xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star)).1,
      (witness_cycle_start star (decide (r ≤ pair.val)) xi zeta
        (witnessH v.delta pair.val) (witnessW v.delta pair.val star)).2]
    exact hbases
  · simpa [witnessCycleRecordedY] using hY

theorem WitnessCycleState.final_X {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (p : Factors n (width r))
    (hp : WitnessCycleState v pair star xi zeta ell 11 p) :
    (fun i => p 0 i (recordedSlot r hr pair)) =
      fun i => ell * witnessA n r i (firstIndex r hr) := by
  simpa [witnessCycleRecordedX] using hp.records.first

end Proof
