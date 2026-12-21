/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CyclePrincipalOutcome

/-!
# Each actual principal block advances the entire joint cycle invariant
-/

@[expose] public section

noncomputable section

namespace Proof

theorem CycleInvariant.principal_step {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p q : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = true)
    (hstep : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q) :
    CycleInvariant c j.succ q := by
  obtain ⟨hsupport, hplane, hproduct⟩ := cycle_principal_outcome c pair j p q hp hj hstep
  have hadm : admissible (block r (cycleMode c.star j)
      (principalSlots r pair.val (cycleEntry c.star j).2 c.star (cycleMode c.star j))) p q := by
    simpa only [cycleBlockAt, hj, ite_true] using hstep.unique.1.1
  have hm2 : cycleMode c.star j ≠ 2 := by
    rcases cycleMode_cases c.star j with hm | hm <;> rw [hm] <;> decide
  have hprofile := hp.auxiliary.principal c.hr c.s c.T c.opening p q
    pair.val (cycleEntry c.star j).2 c.star (cycleMode c.star j) hm2 hadm
  have hpencil : factorProduct (gFactor c.hr q 0) (gFactor c.hr q 1) =
      tensorPencil c.s c.T (c.theta * cyclePrincipalWeight c.star (j.val + 1)) := by
    rw [hp.product c j.castSucc p] at hproduct
    exact hproduct.trans (cycle_principal_pencil_transition c.s c.T c.star c.theta j hj)
  have hprodEq : factorProduct (gFactor c.hr q 0) (gFactor c.hr q 1) =
      factorProduct (fun i a => cyclePlannedX c.star (j.val + 1) c.P c.frame.H c.frame.W i a)
        (fun i a => cyclePlannedY c.star (j.val + 1) c.Q c.frame.H c.frame.W i a) :=
    hpencil.trans (c.frame.planned_product c.s c.T c.star c.theta c.P c.Q j.succ).symm
  have hboundary : cycleBoundarySlope c.star (j.val + 1) = 0 :=
    (cycleBoundary_after c.star j).trans (cycleSlope_principal c.star j hj)
  have hplaneNext : PlaneInvariant c.s c.T q (c.theta * cycleWeight c.star (j.val + 1))
      (cycleBoundarySlope c.star (j.val + 1)) := by
    simpa only [cycleWeight_principal c.star j hj, hboundary] using hplane
  have hfrozen := cyclePlanned_frozen c.star j c.P c.Q c.frame.H c.frame.W
  by_cases hm : cycleMode c.star j = 0
  · simp only [ite_eq_left hm] at hfrozen
    have hyOld : gFactor c.hr q 1 = gFactor c.hr p 1 := by
      funext i a
      apply hstep.unique.1.1
      left
      change (1 : Fin 3) ≠ cycleMode c.star j
      rw [hm]
      decide
    have hy : gFactor c.hr q 1 =
        fun i a => cyclePlannedY c.star (j.val + 1) c.Q c.frame.H c.frame.W i a := by
      rw [hyOld, hp.second]
      funext i a
      exact congrFun (congrFun hfrozen.symm i) a
    have hx : gFactor c.hr q 0 =
        fun i a => cyclePlannedX c.star (j.val + 1) c.P c.frame.H c.frame.W i a := by
      apply factorProduct_left_injective _
        (cyclePlannedY_injective c.star (j.val + 1) c.Q c.frame.H c.frame.W c.frame.rankQ
          c.frame.unitH c.frame.unitW)
      rw [hy] at hprodEq
      exact hprodEq
    exact ⟨hsupport, hprofile, hplaneNext, hx, hy⟩
  · simp only [ite_eq_right hm] at hfrozen
    have hm1 : cycleMode c.star j = 1 := (cycleMode_cases c.star j).resolve_left hm
    have hxOld : gFactor c.hr q 0 = gFactor c.hr p 0 := by
      funext i a
      apply hstep.unique.1.1
      left
      change (0 : Fin 3) ≠ cycleMode c.star j
      rw [hm1]
      decide
    have hx : gFactor c.hr q 0 =
        fun i a => cyclePlannedX c.star (j.val + 1) c.P c.frame.H c.frame.W i a := by
      rw [hxOld, hp.first]
      funext i a
      exact congrFun (congrFun hfrozen.symm i) a
    have hy : gFactor c.hr q 1 =
        fun i a => cyclePlannedY c.star (j.val + 1) c.Q c.frame.H c.frame.W i a := by
      apply factorProduct_right_injective _
        (cyclePlannedX_injective c.star (j.val + 1) c.P c.frame.H c.frame.W c.frame.rankP
          c.frame.unitH c.frame.unitW)
      rw [hx] at hprodEq
      exact hprodEq
    exact ⟨hsupport, hprofile, hplaneNext, hx, hy⟩

end Proof
