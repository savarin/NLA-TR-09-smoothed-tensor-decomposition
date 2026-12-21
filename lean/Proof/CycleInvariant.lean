/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleFrame
public import Proof.CyclePermutationFacts
public import Proof.PrincipalCharacterization
public import Proof.PrincipalStepProducts

/-!
# The joint invariant throughout one eleven-visit cycle
-/

@[expose] public section

noncomputable section

namespace Proof

structure CycleContext (n r : ℕ) where
  hr : 2 ≤ r
  hn : r < n
  s : Signs r
  T : Tensor n
  opening : OpeningCertificate hr s T
  A : Fin n → Fin r → ℝ
  B : Fin n → Fin r → ℝ
  f : Fin n → ℝ
  star : Bool
  theta : ℝ
  positive : 0 < theta
  P : Matrix (Fin n) (Fin r) ℝ
  Q : Matrix (Fin n) (Fin r) ℝ
  frame : CycleFrame s T star theta P Q
  columns : ∀ j, (fun i => tensorContraction T (initialH s) i j) ∈
    LinearMap.range (designLinearMap A)
  rows : ∀ i, (fun j => tensorContraction T (initialH s) i j) ∈
    LinearMap.range (designLinearMap B)

structure CycleInvariant {n r : ℕ} (c : CycleContext n r) (j : Fin 12)
    (p : Factors n (width r)) : Prop where
  support : PrincipalSupport c.hr c.A c.B c.f p
  auxiliary : AuxiliaryProfile c.hr c.s c.T c.opening p
  plane : PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val)
  first : gFactor c.hr p 0 = fun i a => cyclePlannedX c.star j.val c.P c.frame.H c.frame.W i a
  second : gFactor c.hr p 1 = fun i a => cyclePlannedY c.star j.val c.Q c.frame.H c.frame.W i a

theorem CycleInvariant.first_rank {n r : ℕ} (c : CycleContext n r) (j : Fin 12)
    (p : Factors n (width r)) (h : CycleInvariant c j p) :
    Function.Injective (designImage (gFactor c.hr p 0)) := by
  rw [h.first]
  exact cyclePlannedX_injective c.star j.val c.P c.frame.H c.frame.W c.frame.rankP
    c.frame.unitH c.frame.unitW

theorem CycleInvariant.second_rank {n r : ℕ} (c : CycleContext n r) (j : Fin 12)
    (p : Factors n (width r)) (h : CycleInvariant c j p) :
    Function.Injective (designImage (gFactor c.hr p 1)) := by
  rw [h.second]
  exact cyclePlannedY_injective c.star j.val c.Q c.frame.H c.frame.W c.frame.rankQ
    c.frame.unitH c.frame.unitW

theorem CycleInvariant.product {n r : ℕ} (c : CycleContext n r) (j : Fin 12)
    (p : Factors n (width r)) (h : CycleInvariant c j p) :
    factorProduct (gFactor c.hr p 0) (gFactor c.hr p 1) =
      tensorPencil c.s c.T (c.theta * cyclePrincipalWeight c.star j.val) := by
  rw [h.first, h.second]
  exact c.frame.planned_product c.s c.T c.star c.theta c.P c.Q j

theorem CycleInvariant.auxiliary_step {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p q : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = false)
    (hstep : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q) :
    CycleInvariant c j.succ q := by
  have hactual := hstep
  rw [cycleBlockAt_auxiliary r pair.val c.star j hj] at hactual
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  obtain ⟨z, hz, hprofile, herror⟩ := cycle_auxiliary_actual c.hr c.hn c.s c.T c.opening p
    hp.auxiliary c.star j hj (cycleMode c.star j) (cycleMode_cases c.star j)
    (c.theta * cycleWeight c.star j.val) (mul_pos c.positive (cycleWeight_pos c.star j.val)) herr
  have he : z = q := hz.target_unique hactual
  rw [← he]
  refine { support := hp.support.auxiliary c.hr c.A c.B c.f p z
             (cycleMode c.star j) (cycleAuxIndex c.star j) hz.unique.1.1
           auxiliary := hprofile
           plane := ?_
           first := ?_
           second := ?_ }
  · have hn : PlaneInvariant c.s c.T z
        ((c.theta * cycleWeight c.star j.val) *
          projectionFactor (cyclePrevious c.star j) (cycleSlope c.star j))
        (cycleSlope c.star j) := herror
    change PlaneInvariant c.s c.T z (c.theta * cycleWeight c.star (j.val + 1))
      (cycleBoundarySlope c.star (j.val + 1))
    simpa only [cycleWeight, cyclePosition_val, cycleBoundary_after, mul_assoc] using hn
  · rw [auxiliary_admissible_gFactor c.hr p z (cycleMode c.star j) 0
      (cycleAuxIndex c.star j) hz.unique.1.1, hp.first]
    funext i a
    exact congrFun (congrFun
      (cyclePlanned_auxiliary c.star j c.P c.Q c.frame.H c.frame.W hj).1.symm i) a
  · rw [auxiliary_admissible_gFactor c.hr p z (cycleMode c.star j) 1
      (cycleAuxIndex c.star j) hz.unique.1.1, hp.second]
    funext i a
    exact congrFun (congrFun
      (cyclePlanned_auxiliary c.star j c.P c.Q c.frame.H c.frame.W hj).2.symm i) a

end Proof
