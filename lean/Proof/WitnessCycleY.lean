/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCycleX

/-!
# Ordinary Y visits advance the corrected witness scalar and recording plans
-/

@[expose] public section

noncomputable section

namespace Proof

theorem cyclePermutation_Y_default {r : ℕ} (hr : 2 ≤ r)
    (pair : Fin (3 * r - 1)) (star : Bool) (j : Fin 11) (hm : cycleMode star j = 1)
    (hdefault : j.val ≠ 5 ∨ pair.val < r) :
    cyclePermutation r hr pair star j = Equiv.refl _ := by
  cases star <;> fin_cases j <;> norm_num [cycleMode, cyclePermutation] at *
  have he : ¬r ≤ pair.val := by omega
  simp_all

theorem WitnessCycleState.Y_default_step {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (hxi : 0 < xi) (hzeta : 0 < zeta)
    (hmargin : star = false → r ≤ pair.val →
      witnessH v.delta pair.val * (1 - witnessW v.delta pair.val star) < xi * zeta)
    (j : Fin 11) (p : Factors n (width r))
    (hp : WitnessCycleState v pair star xi zeta ell j.val p)
    (hj : (cycleEntry star j).1 = true) (hm : cycleMode star j = 1)
    (hdefault : j.val ≠ 5 ∨ pair.val < r) :
    ∃ q, ActualStep (inputTensor v.context.w) (cycleBlockAt r pair.val star j) p q ∧
      WitnessCycleState v pair star xi zeta ell (j.val+1) q := by
  let c := v.context.cycle pair.val star
  let e := cyclePermutation r hr pair star j
  let h := witnessH v.delta pair.val
  let w := witnessW v.delta pair.val star
  let late := decide (r ≤ pair.val)
  let X := witnessCycleXi star late j.val xi zeta h w
  let Z := witnessCycleZeta star late j.val xi zeta h w
  let t := witnessPrincipalXScale star j.val h w
  let dt := witnessPrincipalYScale star (j.val+1) h w - witnessPrincipalYScale star j.val h w
  have he := cyclePermutation_Y_default hr pair star j hm hdefault
  have hpos := v.cycle_bases_positive pair star xi zeta hxi hzeta hmargin j.val
  have hgeometry : CycleInvariant c j.castSucc p := hp.geometry
  have hu : uFactor hr (permuteFactors e p) 0 =
      scaleOneColumn (fun i a => witnessA n r i a) (firstIndex r hr) X := by
    change uFactor hr (permuteFactors (cyclePermutation r hr pair star j) p) 0 = _
    rw [he, permuteFactors_refl]
    exact hp.bases.first
  obtain ⟨q, ha, hnext, hq⟩ := v.construct_Y pair star j p hgeometry hj hm X
    (ne_of_gt hpos.1) hu
  have hq' : q = principalYStep hr p
      (scaleFactor dt (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)))
      (principalYCompensation hr
        (scaleFactor dt (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)))
          (oneCoordinate (firstIndex r hr) (t/X))) := by
    rw [he, permuteFactors_refl, permuteFactors_refl] at hq
    exact hq
  have hb : WitnessBasisForms hr (fun i a => witnessA n r i a)
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s)
      X (Z-t*dt/X) q := by
    rw [hq']
    exact hp.bases.after_Y hr _ _ _ X Z t dt p
  have hscalar : star = true ∨ j.val ≠ 5 ∨ late = false := by
    rcases hdefault with hj | hp
    · exact Or.inr (Or.inl hj)
    · right; right
      simp only [late, decide_eq_false_iff_not]
      omega
  have hrec := witness_cycle_Y_recursion star late j xi zeta h w hj hm hscalar
  have hrecords : WitnessCycleRecords hr pair star late (j.val+1)
      (fun i a => witnessA n r i a)
      (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) (initialExtra s)
      ell (witnessRecordedKappa ell h w) q := by
    by_cases hj5 : j.val = 5
    · have heq : j = (5 : Fin 11) := Fin.ext hj5
      subst j
      have hstar : star = false := by
        cases star
        · rfl
        · norm_num [cycleMode] at hm
      subst star
      have hlate : ¬r ≤ pair.val := by rcases hdefault with hh | hh <;> omega
      have hX : (fun i => q 0 i (recordedSlot r hr pair)) =
          (fun i => p 0 i (recordedSlot r hr pair)) := by
        funext i
        rw [hq']
        exact congrFun (congrFun (principalYStep_other hr p _ _ 0 (by decide)) i) _
      have hY : (fun i => q 1 i (recordedSlot r hr pair)) =
          (fun i => p 1 i (recordedSlot r hr pair)) := by
        funext i
        rw [hq']
        exact principalYStep_admissible hr p _ _ 1 i (recordedSlot r hr pair)
          (Or.inr (tail_not_firstY r hr (.inr (.inr pair))))
      constructor
      · simpa only [witnessCycleRecordedX, Bool.false_eq_true, false_and, ite_false]
          using hX.trans hp.records.first
      · simpa [witnessCycleRecordedY, late, hlate] using hY.trans hp.records.second
    · exact hp.records.other_position hr pair star late j hj5 _ _ _ _ _ p q ha.unique.1.1
  refine ⟨q, ha, ⟨by have hh := j.isLt; omega, hnext, ?_, hrecords⟩⟩
  rw [hrec.1, hrec.2]
  exact hb

end Proof
