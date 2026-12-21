/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleInvariant

/-!
# The complete relabeled principal arrays and their exact factor increments
-/

@[expose] public section

noncomputable section

namespace Proof

theorem cycle_principalX_description {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p q : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = true)
    (hm : cycleMode c.star j = 0)
    (hstep : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q) :
    let e := cyclePermutation r c.hr pair c.star j
    ∃ G a gamma, permuteFactors e q = principalXStep c.hr (permuteFactors e p) G
      (principalXCompensationU c.hr G a) (principalXCompensationV c.hr G gamma) ∧
      ∀ i l, G i l = gFactor c.hr q 0 i l - gFactor c.hr p 0 i l := by
  intro e
  let pd := permuteFactors e p
  let qd := permuteFactors e q
  have ha := hstep
  rw [cycleBlockAt_principal r c.hr pair c.star j hj] at ha
  have hd := ha.unpermute e c.T _ p q
  simp only [ite_eq_left hm] at hd
  have hs : PrincipalSupport c.hr c.A c.B c.f pd :=
    hp.support.cyclePermutation c.hr c.A c.B c.f p pair c.star j
  have hthird : pd 2 = (initial r c.s) 2 :=
    cyclePermutation_third c.hr pair c.star j c.s p hp.auxiliary.1
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  have hplane := herr.permute c.s c.T p _ _ e
  have hg : Function.Injective (designImage (gFactor c.hr pd 1)) := by
    change Function.Injective (designImage (gFactor c.hr (permuteFactors e p) 1))
    rw [show e = cyclePermutation r c.hr pair c.star j from rfl, cyclePermutation_gFactor]
    exact hp.second_rank c j.castSucc p
  obtain ⟨G, a, gamma, hq, _, _, _, _, _⟩ :=
    hd.principalX_description c.hr (by have hn := c.hn; have hr := c.hr; omega)
      c.s c.T c.A c.B c.f pd qd _ _ hthird hs hplane hg c.columns c.rows
      (mul_pos c.positive (cycleWeight_pos c.star j.val))
      (cyclePrevious_principal_ne_zero c.star j hj) (c.opening.h_matrix_ne_zero c.hr c.s c.T)
  refine ⟨G, a, gamma, hq, ?_⟩
  have he := principalXStep_g c.hr pd G (principalXCompensationU c.hr G a)
    (principalXCompensationV c.hr G gamma)
  rw [← hq] at he
  change gFactor c.hr (permuteFactors e q) 0 =
    (fun i l => gFactor c.hr (permuteFactors e p) 0 i l + G i l) at he
  simp only [e, cyclePermutation_gFactor] at he
  intro i l
  have hv := congrFun (congrFun he i) l
  linarith only [hv]

theorem cycle_principalY_description {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p q : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = true)
    (hm : cycleMode c.star j ≠ 0)
    (hstep : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q) :
    let e := cyclePermutation r c.hr pair c.star j
    ∃ G a, permuteFactors e q = principalYStep c.hr (permuteFactors e p) G
      (principalYCompensation c.hr G a) ∧
      ∀ i l, G i l = gFactor c.hr q 1 i l - gFactor c.hr p 1 i l := by
  intro e
  let pd := permuteFactors e p
  let qd := permuteFactors e q
  have ha := hstep
  rw [cycleBlockAt_principal r c.hr pair c.star j hj] at ha
  have hd := ha.unpermute e c.T _ p q
  simp only [ite_eq_right hm] at hd
  have hs : PrincipalSupport c.hr c.A c.B c.f pd :=
    hp.support.cyclePermutation c.hr c.A c.B c.f p pair c.star j
  have hthird : pd 2 = (initial r c.s) 2 :=
    cyclePermutation_third c.hr pair c.star j c.s p hp.auxiliary.1
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  have hplane := herr.permute c.s c.T p _ _ e
  have hg : Function.Injective (designImage (gFactor c.hr pd 0)) := by
    change Function.Injective (designImage (gFactor c.hr (permuteFactors e p) 0))
    rw [show e = cyclePermutation r c.hr pair c.star j from rfl, cyclePermutation_gFactor]
    exact hp.first_rank c j.castSucc p
  obtain ⟨G, a, hq, _, _, _, _, _⟩ :=
    hd.principalY_description c.hr (by have hn := c.hn; have hr := c.hr; omega)
      c.s c.T c.A c.B c.f pd qd _ _ hthird hs hplane hg c.columns c.rows
      (mul_pos c.positive (cycleWeight_pos c.star j.val))
      (cyclePrevious_principal_ne_zero c.star j hj) (c.opening.h_matrix_ne_zero c.hr c.s c.T)
  refine ⟨G, a, hq, ?_⟩
  have he := principalYStep_g c.hr pd G (principalYCompensation c.hr G a)
  rw [← hq] at he
  change gFactor c.hr (permuteFactors e q) 1 =
    (fun i l => gFactor c.hr (permuteFactors e p) 1 i l + G i l) at he
  simp only [e, cyclePermutation_gFactor] at he
  intro i l
  have hv := congrFun (congrFun he i) l
  linarith only [hv]

end Proof
