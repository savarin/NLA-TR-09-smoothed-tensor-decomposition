/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CyclePrincipalStep
public import Proof.PrincipalYActual

/-!
# Construct actual principal steps from explicit changing-basis coordinates
-/

@[expose] public section

noncomputable section

namespace Proof

theorem CycleInvariant.construct_X {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = true)
    (hm : cycleMode c.star j = 0) (a : Fin r → ℝ) (gamma : ℝ)
    (hE : Function.Injective (designImage
      (augmentFrame (uFactor c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) 1)
        (vFactor c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) 1))))
    (hcoord : (fun i => gFactor c.hr p 1 i (firstIndex r c.hr)) = fun i =>
      designImage (uFactor c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) 1)
        a i + gamma * vFactor c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) 1 i) :
    ∃ q G, ActualStep c.T (cycleBlockAt r pair.val c.star j) p q ∧
      CycleInvariant c j.succ q ∧
      permuteFactors (cyclePermutation r c.hr pair c.star j) q =
        principalXStep c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) G
          (principalXCompensationU c.hr G a) (principalXCompensationV c.hr G gamma) := by
  let e := cyclePermutation r c.hr pair c.star j
  let pd := permuteFactors e p
  have hs : PrincipalSupport c.hr c.A c.B c.f pd :=
    hp.support.cyclePermutation c.hr c.A c.B c.f p pair c.star j
  have hthird : pd 2 = (initial r c.s) 2 :=
    cyclePermutation_third c.hr pair c.star j c.s p hp.auxiliary.1
  have hg : Function.Injective (designImage (gFactor c.hr pd 1)) := by
    change Function.Injective (designImage (gFactor c.hr (permuteFactors e p) 1))
    rw [show e = cyclePermutation r c.hr pair c.star j from rfl, cyclePermutation_gFactor]
    exact hp.second_rank c j.castSucc p
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  have hplane := herr.permute c.s c.T p _ _ e
  obtain ⟨G, _, _, hfit, _⟩ := principalX_coordinates c.hr pd c.B c.f
    (c.theta * cycleWeight c.star j.val) (cyclePrevious c.star j)
    (tensorContraction c.T (initialH c.s)) hg hE hs.g
    (hs.uY c.hr c.A c.B c.f pd) (hs.vY c.hr c.A c.B c.f pd) c.rows
  have hcoord' : (fun i => gFactor c.hr pd 1 i (firstIndex r c.hr)) = fun i =>
      designImage (uFactor c.hr pd 1) a i + gamma * vFactor c.hr pd 1 i := by
    simpa only [pd, e, cyclePermutation_gFactor] using hcoord
  have ho := planeRemainder_orthogonal
    (by have hn := c.hn; have hr := c.hr; omega : 2 < n) c.s c.T
  have hx := principalX_actual c.hr (by have hn := c.hn; have hr := c.hr; omega)
    c.s c.T pd hthird _ _ _ _ ho.1 ho.2.1 ho.2.2 hplane G a gamma hfit hcoord' hg hE
    (mul_pos c.positive (cycleWeight_pos c.star j.val))
    (cyclePrevious_principal_ne_zero c.star j hj) (c.opening.h_matrix_ne_zero c.hr c.s c.T)
  let qd := principalXStep c.hr pd G (principalXCompensationU c.hr G a)
    (principalXCompensationV c.hr G gamma)
  let q := permuteFactors e.symm qd
  have ha : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q := by
    have he := hx.1.permute e.symm c.T (firstXBlock r) pd qd
    have hb := cycleBlockAt_principal r c.hr pair c.star j hj
    simp only [ite_eq_left hm] at hb
    rw [← hb] at he
    simpa only [pd, permuteFactors_inverse] using he
  exact ⟨q, G, ha, hp.principal_step c pair j p q hj ha,
    permuteFactors_inverse e.symm qd⟩

theorem CycleInvariant.construct_Y {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = true)
    (hm : cycleMode c.star j = 1) (a : Fin r → ℝ)
    (hU : Function.Injective (designImage
      (uFactor c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) 0)))
    (hcoord : designImage
      (uFactor c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) 0) a =
        fun i => gFactor c.hr p 0 i (firstIndex r c.hr)) :
    ∃ q G, ActualStep c.T (cycleBlockAt r pair.val c.star j) p q ∧
      CycleInvariant c j.succ q ∧
      permuteFactors (cyclePermutation r c.hr pair c.star j) q =
        principalYStep c.hr (permuteFactors (cyclePermutation r c.hr pair c.star j) p) G
          (principalYCompensation c.hr G a) := by
  let e := cyclePermutation r c.hr pair c.star j
  let pd := permuteFactors e p
  have hs : PrincipalSupport c.hr c.A c.B c.f pd :=
    hp.support.cyclePermutation c.hr c.A c.B c.f p pair c.star j
  have hthird : pd 2 = (initial r c.s) 2 :=
    cyclePermutation_third c.hr pair c.star j c.s p hp.auxiliary.1
  have hg : Function.Injective (designImage (gFactor c.hr pd 0)) := by
    change Function.Injective (designImage (gFactor c.hr (permuteFactors e p) 0))
    rw [show e = cyclePermutation r c.hr pair c.star j from rfl, cyclePermutation_gFactor]
    exact hp.first_rank c j.castSucc p
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  have hplane := herr.permute c.s c.T p _ _ e
  obtain ⟨G, _, hfit, _⟩ := principalY_coordinates c.hr pd c.A
    (c.theta * cycleWeight c.star j.val) (cyclePrevious c.star j)
    (tensorContraction c.T (initialH c.s)) hg hU
    (hs.gX c.hr c.A c.B c.f pd) (hs.uX c.hr c.A c.B c.f pd) c.columns
  have hcoord' : designImage (uFactor c.hr pd 0) a =
      fun i => gFactor c.hr pd 0 i (firstIndex r c.hr) := by
    simpa only [pd, e, cyclePermutation_gFactor] using hcoord
  have ho := planeRemainder_orthogonal
    (by have hn := c.hn; have hr := c.hr; omega : 2 < n) c.s c.T
  have hy := principalY_actual c.hr (by have hn := c.hn; have hr := c.hr; omega)
    c.s c.T pd hthird _ _ _ _ ho.1 ho.2.1 ho.2.2 hplane G a hfit hcoord' hg hU
    (mul_pos c.positive (cycleWeight_pos c.star j.val))
    (cyclePrevious_principal_ne_zero c.star j hj) (c.opening.h_matrix_ne_zero c.hr c.s c.T)
  let qd := principalYStep c.hr pd G (principalYCompensation c.hr G a)
  let q := permuteFactors e.symm qd
  have hactual : ActualStep c.T (firstYBlock r) pd qd :=
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  have ha : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q := by
    have he := hactual.permute e.symm c.T (firstYBlock r) pd qd
    have hb := cycleBlockAt_principal r c.hr pair c.star j hj
    have hm0 : cycleMode c.star j ≠ 0 := by rw [hm]; decide
    simp only [ite_eq_right hm0] at hb
    rw [← hb] at he
    simpa only [pd, permuteFactors_inverse] using he
  exact ⟨q, G, ha, hp.principal_step c pair j p q hj ha,
    permuteFactors_inverse e.symm qd⟩

theorem CycleInvariant.construct_auxiliary {n r : ℕ} (c : CycleContext n r)
    (pair : Fin (3 * r - 1)) (j : Fin 11) (p : Factors n (width r))
    (hp : CycleInvariant c j.castSucc p) (hj : (cycleEntry c.star j).1 = false) :
    ∃ q, ActualStep c.T (cycleBlockAt r pair.val c.star j) p q ∧
      CycleInvariant c j.succ q := by
  have herr := hp.plane
  change PlaneInvariant c.s c.T p (c.theta * cycleWeight c.star j.val)
    (cycleBoundarySlope c.star j.val) at herr
  rw [cycleBoundary_before] at herr
  obtain ⟨q, hq, _, _⟩ := cycle_auxiliary_actual c.hr c.hn c.s c.T c.opening p
    hp.auxiliary c.star j hj (cycleMode c.star j) (cycleMode_cases c.star j)
    (c.theta * cycleWeight c.star j.val) (mul_pos c.positive (cycleWeight_pos c.star j.val)) herr
  have ha : ActualStep c.T (cycleBlockAt r pair.val c.star j) p q := by
    rw [cycleBlockAt_auxiliary r pair.val c.star j hj]
    exact hq
  exact ⟨q, ha, hp.auxiliary_step c pair j p q hj ha⟩

end Proof
