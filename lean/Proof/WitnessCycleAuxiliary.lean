/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessCycleState

/-!
# Every H visit advances the full corrected-witness state
-/

@[expose] public section

noncomputable section

namespace Proof

theorem WitnessCycleState.auxiliary_step {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (xi zeta ell : ℝ) (j : Fin 11) (p : Factors n (width r))
    (hp : WitnessCycleState v pair star xi zeta ell j.val p)
    (hj : (cycleEntry star j).1 = false) :
    ∃ q, ActualStep (inputTensor v.context.w) (cycleBlockAt r pair.val star j) p q ∧
      WitnessCycleState v pair star xi zeta ell (j.val+1) q := by
  let c := v.context.cycle pair.val star
  have hgeometry : CycleInvariant c j.castSucc p := hp.geometry
  obtain ⟨q, ha, hnext⟩ := hgeometry.construct_auxiliary c pair j p hj
  have hadm : admissible (auxiliaryBlock r (cycleMode star j) (cycleAuxIndex star j)) p q := by
    rw [← cycleBlockAt_auxiliary r pair.val star j hj]
    exact ha.unique.1.1
  have hbase := hp.bases.auxiliary hr _ _ _ _ _ p q _ _ hadm
  have hrec := witness_cycle_auxiliary_recursion star (decide (r ≤ pair.val)) j xi zeta
    (witnessH v.delta pair.val) (witnessW v.delta pair.val star) hj
  have hj5 : j.val ≠ 5 := by
    intro he
    have heq : j = (5 : Fin 11) := Fin.ext he
    subst j
    norm_num [cycleEntry, cycleVisits] at hj
  refine ⟨q, ha, ⟨by have h := j.isLt; omega, hnext, ?_, ?_⟩⟩
  · rw [hrec.1, hrec.2]
    exact hbase
  · exact hp.records.other_position hr pair star (decide (r ≤ pair.val)) j hj5
      _ _ _ _ _ p q ha.unique.1.1

end Proof
