/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCycleY

/-!
# The late Y replacement captures a nonzero second factor while preserving both helper scalars
-/

@[expose] public section

noncomputable section

namespace Proof

theorem WitnessCycleState.Y_recorded_step {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (hpair : r ≤ pair.val)
    (xi zeta ell : ℝ) (hell : ell ≠ 0) (p : Factors n (width r))
    (hp : WitnessCycleState v pair false xi zeta ell 5 p) :
    ∃ q, ActualStep (inputTensor v.context.w) (cycleBlockAt r pair.val false 5) p q ∧
      WitnessCycleState v pair false xi zeta ell 6 q := by
  let c := v.context.cycle pair.val false
  let A := fun i a => witnessA n r i a
  let B : Fin n → Fin r → ℝ := witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)
  let f := initialExtra (n := n) s
  let h := witnessH v.delta pair.val
  let w := witnessW v.delta pair.val false
  let e := Equiv.swap (uFirstSlot r hr) (recordedSlot r hr pair)
  have hperm : cyclePermutation r hr pair false 5 = e := by
    norm_num [cyclePermutation, hpair, e]
  have hX : (fun i => p 0 i (recordedSlot r hr pair)) =
      (fun i => ell * A i (firstIndex r hr)) := by
    simpa only [witnessCycleRecordedX, Bool.false_eq_true, false_and, ite_false]
      using hp.records.first
  have hu : uFactor hr (permuteFactors (cyclePermutation r hr pair false 5) p) 0 =
      scaleOneColumn A (firstIndex r hr) ell := by
    rw [hperm]
    exact swap_u_recorded_basis hr pair p A _ ell hp.bases.first hX
  have hgeometry : CycleInvariant c (5 : Fin 11).castSucc p := hp.geometry
  have hj : (cycleEntry false (5 : Fin 11)).1 = true := by rfl
  have hm : cycleMode false (5 : Fin 11) = 1 := by norm_num [cycleMode]
  obtain ⟨q, ha, hnext, hq⟩ := v.construct_Y pair false 5 p hgeometry hj hm ell hell hu
  have hq' : permuteFactors e q = principalYStep hr (permuteFactors e p)
      (scaleFactor (w - 1) B)
      (principalYCompensation hr (scaleFactor (w - 1) B)
        (oneCoordinate (firstIndex r hr) (h/ell))) := by
    norm_num [cyclePermutation, hpair, witnessPrincipalXScale, witnessPrincipalYScale] at hq
    exact hq
  have hb := hp.bases.after_recorded_Y hr A B f _ _ pair p q _ (h/ell) hq'
  have hfresh : (fun i => p 1 i (recordedSlot r hr pair)) = f := by
    simpa [witnessCycleRecordedY] using hp.records.second
  have hcapture := witness_recorded_Y_value hr pair p q B f (w-1) (h/ell) hq' hfresh
  have hXfrozen : q 0 = p 0 := (recorded_Y_helpers hr pair p q _ (h/ell) hq').1
  refine ⟨q, ha, ⟨by decide, hnext, ?_, ?_⟩⟩
  · simpa [witnessCycleXi, witnessCycleZeta, hpair] using hb
  · constructor
    · change (fun i => q 0 i (recordedSlot r hr pair)) =
        fun i => ell * A i (firstIndex r hr)
      rw [hXfrozen]
      exact hX
    · simpa [witnessCycleRecordedY, hpair, witnessRecordedKappa] using hcapture

end Proof
