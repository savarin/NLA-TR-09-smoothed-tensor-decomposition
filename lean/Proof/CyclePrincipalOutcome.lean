/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleInvariant

/-!
# The actual full-block principal outcome at every principal position
-/

@[expose] public section

noncomputable section

namespace Proof

theorem cycle_principal_outcome {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p q : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = true)
    (hstep : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q) :
    PrincipalSupport c.hr c.A c.B c.f q ∧
      PlaneInvariant c.s c.T q (c.theta * cycleWeight c.star j.val) 0 ∧
      factorProduct (gFactor c.hr q 0) (gFactor c.hr q 1) =
        fun i k => factorProduct (gFactor c.hr p 0) (gFactor c.hr p 1) i k +
          planeTarget (c.theta * cycleWeight c.star j.val) (cyclePrevious c.star j) 0
            (tensorContraction c.T (initialH c.s)) i k := by
  let e := cyclePermutation r c.hr pair c.star j
  let pd := permuteFactors e p
  let qd := permuteFactors e q
  have hblock := cycleBlockAt_principal r c.hr pair c.star j hj
  have ha := hstep
  rw [hblock] at ha
  have hd := ha.unpermute e c.T
    (if cycleMode c.star j = 0 then firstXBlock r else firstYBlock r) p q
  have hs : PrincipalSupport c.hr c.A c.B c.f pd :=
    hp.support.cyclePermutation c.hr c.A c.B c.f p pair c.star j
  have hthird : pd 2 = (initial r c.s) 2 :=
    cyclePermutation_third c.hr pair c.star j c.s p hp.auxiliary.1
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  have hplane : PlaneInvariant c.s c.T pd (c.theta * cycleWeight c.star j.val)
      (cyclePrevious c.star j) := herr.permute c.s c.T p _ _ e
  have ht : 0 < c.theta * cycleWeight c.star j.val :=
    mul_pos c.positive (cycleWeight_pos c.star j.val)
  have hdiff := cyclePrevious_principal_ne_zero c.star j hj
  have hM := c.opening.h_matrix_ne_zero c.hr c.s c.T
  have hsupport_back : PrincipalSupport c.hr c.A c.B c.f qd →
      PrincipalSupport c.hr c.A c.B c.f q := by
    intro hh
    have he := hh.cyclePermutation c.hr c.A c.B c.f qd pair c.star j
    simpa only [qd, e, cyclePermutation_twice] using he
  have hplane_back : PlaneInvariant c.s c.T qd (c.theta * cycleWeight c.star j.val) 0 →
      PlaneInvariant c.s c.T q (c.theta * cycleWeight c.star j.val) 0 := by
    intro hh i k t
    have he := hh i k t
    dsimp only [qd] at he
    rw [fitted_permute] at he
    exact he
  by_cases hm : cycleMode c.star j = 0
  · simp only [ite_eq_left hm] at hd
    have hg : Function.Injective (designImage (gFactor c.hr pd 1)) := by
      change Function.Injective (designImage (gFactor c.hr (permuteFactors e p) 1))
      rw [show e = cyclePermutation r c.hr pair c.star j from rfl, cyclePermutation_gFactor]
      exact hp.second_rank c j.castSucc p
    obtain ⟨G, a, gamma, hq, hfit, _, _, hsq, hpq⟩ :=
      hd.principalX_description c.hr (by have hn := c.hn; have hr := c.hr; omega)
        c.s c.T c.A c.B c.f pd qd _ _ hthird hs hplane hg c.columns c.rows ht hdiff hM
    refine ⟨hsupport_back hsq, hplane_back hpq, ?_⟩
    have hprod : factorProduct (gFactor c.hr qd 0) (gFactor c.hr qd 1) =
        fun i k => factorProduct (gFactor c.hr pd 0) (gFactor c.hr pd 1) i k +
          planeTarget (c.theta * cycleWeight c.star j.val) (cyclePrevious c.star j) 0
            (tensorContraction c.T (initialH c.s)) i k := by
      rw [hq, principalXStep_product, hfit]
    simpa only [pd, qd, e, cyclePermutation_gFactor] using hprod
  · simp only [ite_eq_right hm] at hd
    have hg : Function.Injective (designImage (gFactor c.hr pd 0)) := by
      change Function.Injective (designImage (gFactor c.hr (permuteFactors e p) 0))
      rw [show e = cyclePermutation r c.hr pair c.star j from rfl, cyclePermutation_gFactor]
      exact hp.first_rank c j.castSucc p
    obtain ⟨G, a, hq, hfit, _, _, hsq, hpq⟩ :=
      hd.principalY_description c.hr (by have hn := c.hn; have hr := c.hr; omega)
        c.s c.T c.A c.B c.f pd qd _ _ hthird hs hplane hg c.columns c.rows ht hdiff hM
    refine ⟨hsupport_back hsq, hplane_back hpq, ?_⟩
    have hprod : factorProduct (gFactor c.hr qd 0) (gFactor c.hr qd 1) =
        fun i k => factorProduct (gFactor c.hr pd 0) (gFactor c.hr pd 1) i k +
          planeTarget (c.theta * cycleWeight c.star j.val) (cyclePrevious c.star j) 0
            (tensorContraction c.T (initialH c.s)) i k := by
      rw [hq, principalYStep_product, hfit]
    simpa only [pd, qd, e, cyclePermutation_gFactor] using hprod

end Proof
