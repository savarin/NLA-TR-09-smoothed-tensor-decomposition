/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCycleAuxiliary

/-!
# Every actual witness X visit advances the full stored state, including its recording visit
-/

@[expose] public section

noncomputable section

namespace Proof

theorem WitnessCycleState.X_step {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hmargin : star = false → r ≤ pair.val →
      witnessH v.delta pair.val * (1 - witnessW v.delta pair.val star) < xi * zeta)
    (hell : star = true → ell = witnessRecordedEll xi zeta
      (witnessH v.delta pair.val) (witnessW v.delta pair.val star))
    (j : Fin 11) (p : Factors n (width r))
    (hp : WitnessCycleState v pair star xi zeta ell j.val p)
    (hj : (cycleEntry star j).1 = true) (hm : cycleMode star j = 0) :
    ∃ q, ActualStep (inputTensor v.context.w) (cycleBlockAt r pair.val star j) p q ∧
      WitnessCycleState v pair star xi zeta ell (j.val+1) q := by
  let c := v.context.cycle pair.val star
  let e := cyclePermutation r hr pair star j
  let h := witnessH v.delta pair.val
  let w := witnessW v.delta pair.val star
  let late := decide (r ≤ pair.val)
  let X := witnessCycleXi star late j.val xi zeta h w
  let Z := witnessCycleZeta star late j.val xi zeta h w
  let t := witnessPrincipalYScale star j.val h w
  let ds := witnessPrincipalXScale star (j.val+1) h w - witnessPrincipalXScale star j.val h w
  let gamma := 2 * t / Z
  have hpos := v.cycle_bases_positive pair star xi zeta hxi hzeta hmargin j.val
  have hgeometry : CycleInvariant c j.castSucc p := hp.geometry
  have hu : uFactor hr (permuteFactors e p) 1 =
      witnessYFactor (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr))
        (initialExtra s) (firstIndex r hr) Z :=
    (cyclePermutation_X_uFactor hr pair star j hm p 1).trans hp.bases.second
  have hv : vFactor hr (permuteFactors e p) 1 = initialExtra s := by
    apply cyclePermutation_X_v_second hr pair star j hm p _ hp.bases.extra
    intro hstar _
    subst star
    simpa only [witnessCycleRecordedY, Bool.true_eq_false, false_and, ite_false]
      using hp.records.second
  obtain ⟨q, ha, hnext, hq⟩ := v.construct_X pair star j p hgeometry hj hm Z
    (ne_of_gt hpos.2) hu hv
  have hmode : q 1 = p 1 := by
    funext i l
    apply ha.unique.1.1
    left
    change (1 : Fin 3) ≠ cycleMode star j
    rw [hm]
    decide
  have hb := hp.bases.after_X hr _ _ _ X Z t ds gamma p q e
    (fun state => cyclePermutation_X_uFactor hr pair star j hm state 0) hmode hq
  have hrec := witness_cycle_X_recursion star late j xi zeta h w hj hm
  have hrecords : WitnessCycleRecords hr pair star late (j.val+1)
      (fun i a => witnessA n r i a)
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s)
      ell (witnessRecordedKappa ell h w) q := by
    by_cases hj5 : j.val = 5
    · have heq : j = (5 : Fin 11) := Fin.ext hj5
      subst j
      have hstar : star = true := by
        cases star
        · norm_num [cycleMode] at hm
        · rfl
      subst star
      have hfresh : (fun i => p 0 i (recordedSlot r hr pair)) = 0 := by
        simpa [witnessCycleRecordedX] using hp.records.first
      have hq' : permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr pair)) q =
          principalXStep hr
            (permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr pair)) p)
            (scaleFactor (w - 1) (fun i a => witnessA n r i a))
            (principalXCompensationU hr (scaleFactor (w - 1) (fun i a => witnessA n r i a))
              (oneCoordinate (firstIndex r hr) (h / witnessStarZeta xi zeta h)))
            (principalXCompensationV hr (scaleFactor (w - 1) (fun i a => witnessA n r i a))
              (2 * h / witnessStarZeta xi zeta h)) := by
        norm_num [cyclePermutation, witnessPrincipalXScale, witnessPrincipalYScale,
          witnessCycleZeta] at hq
        exact hq
      have hcapture := witness_recorded_X_value hr pair p q (fun i a => witnessA n r i a)
        (w - 1) (2 * h / witnessStarZeta xi zeta h) _ hq' hfresh
      constructor
      · change (fun i => q 0 i (recordedSlot r hr pair)) =
          fun i => ell * witnessA n r i (firstIndex r hr)
        rw [hell rfl]
        exact hcapture
      · change (fun i => q 1 i (recordedSlot r hr pair)) = initialExtra s
        rw [hmode]
        simpa only [witnessCycleRecordedY, Bool.true_eq_false, false_and, ite_false]
          using hp.records.second
    · exact hp.records.other_position hr pair star late j hj5 _ _ _ _ _ p q ha.unique.1.1
  refine ⟨q, ha, ⟨by have he := j.isLt; omega, hnext, ?_, hrecords⟩⟩
  rw [hrec.1, hrec.2]
  exact hb

end Proof
