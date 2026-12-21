/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessPrincipalFactors
public import Proof.CyclePrincipalConstruct
public import Proof.PrincipalStoredFactors

/-!
# Constructing the actual witness principal solves with exact scalar increments
-/

@[expose] public section

noncomputable section

namespace Proof

theorem initialExtra_ne_zero {n r : ℕ} (hn : r < n) (s : Signs r) :
    initialExtra (n := n) s ≠ 0 := by
  intro hz
  have hu := initialExtra_unit hn s
  rw [hz] at hu
  simp only [vecSq, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero] at hu
  exact zero_ne_one hu

theorem WitnessSetup.construct_X {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (j : Fin 11) (p : Factors n (width r))
    (hp : CycleInvariant (v.context.cycle pair.val star) j.castSucc p)
    (hj : (cycleEntry star j).1 = true) (hm : cycleMode star j = 0)
    (zeta : ℝ) (hzeta : zeta ≠ 0)
    (hu : uFactor hr (permuteFactors (cyclePermutation r hr pair star j) p) 1 =
      witnessYFactor (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr))
        (initialExtra s) (firstIndex r hr) zeta)
    (hv : vFactor hr (permuteFactors (cyclePermutation r hr pair star j) p) 1 =
      initialExtra s) :
    let c := v.context.cycle pair.val star
    let e := cyclePermutation r hr pair star j
    let t := witnessPrincipalYScale star j.val (witnessH v.delta pair.val)
      (witnessW v.delta pair.val star)
    let ds := witnessPrincipalXScale star (j.val + 1) (witnessH v.delta pair.val)
      (witnessW v.delta pair.val star) -
      witnessPrincipalXScale star j.val (witnessH v.delta pair.val)
        (witnessW v.delta pair.val star)
    let G := scaleFactor ds (fun i a => witnessA n r i a)
    let a := oneCoordinate (firstIndex r hr) (t / zeta)
    let gamma := 2 * t / zeta
    ∃ q, ActualStep c.T (cycleBlockAt r pair.val star j) p q ∧
      CycleInvariant c j.succ q ∧
      permuteFactors e q = principalXStep hr (permuteFactors e p) G
        (principalXCompensationU hr G a) (principalXCompensationV hr G gamma) := by
  intro c e t ds G a gamma
  have hB := witnessB_injective (initialFrame s) (initialExtra s) (firstIndex r hr)
    (initialFrame_gram hn.le s) (initialFrame_extra_orthogonal hn s)
  have hf := witnessB_excludes_extra (initialFrame s) (initialExtra s) (firstIndex r hr)
    (initialFrame_gram hn.le s) (initialExtra_ne_zero hn s) (initialFrame_extra_orthogonal hn s)
  have hE : Function.Injective (designImage
      (augmentFrame (uFactor hr (permuteFactors e p) 1) (vFactor hr (permuteFactors e p) 1))) := by
    rw [hu, hv]
    exact witnessYFactor_augment_injective _ hB _ hf _ zeta hzeta
  have hcoord : (fun i => gFactor hr p 1 i (firstIndex r hr)) = fun i =>
      designImage (uFactor hr (permuteFactors e p) 1) a i +
        gamma * vFactor hr (permuteFactors e p) 1 i := by
    have ht := v.principal_second pair.val star j.castSucc p hp
    rw [ht, hu, hv]
    exact (witness_x_coordinates _ _ _ zeta t hzeta).symm
  obtain ⟨q, G0, hactual, hnext, hq⟩ := hp.construct_X c pair j p hj hm a gamma hE hcoord
  have hd : G0 = G := by
    have he := congrArg (fun state => gFactor hr state 0) hq
    simp only [cyclePermutation_gFactor, principalXStep_g] at he
    rw [v.principal_first pair.val star j.succ q hnext,
      v.principal_first pair.val star j.castSucc p hp] at he
    funext i l
    have hh := congrFun (congrFun he i) l
    change _ = ds * witnessA n r i l
    change witnessPrincipalXScale star (j.val + 1) (witnessH v.delta pair.val)
      (witnessW v.delta pair.val star) * witnessA n r i l =
      witnessPrincipalXScale star j.val (witnessH v.delta pair.val)
        (witnessW v.delta pair.val star) * witnessA n r i l + G0 i l at hh
    dsimp only [ds]
    nlinarith only [hh]
  exact ⟨q, hactual, hnext, hd ▸ hq⟩

theorem WitnessSetup.construct_Y {n r : ℕ} {hr : 2 ≤ r} {hn : r < n} {s : Signs r}
    (v : WitnessSetup n r hr hn s) (pair : Fin (3 * r - 1)) (star : Bool)
    (j : Fin 11) (p : Factors n (width r))
    (hp : CycleInvariant (v.context.cycle pair.val star) j.castSucc p)
    (hj : (cycleEntry star j).1 = true) (hm : cycleMode star j = 1)
    (xi : ℝ) (hxi : xi ≠ 0)
    (hu : uFactor hr (permuteFactors (cyclePermutation r hr pair star j) p) 0 =
      scaleOneColumn (fun i a => witnessA n r i a) (firstIndex r hr) xi) :
    let c := v.context.cycle pair.val star
    let e := cyclePermutation r hr pair star j
    let t := witnessPrincipalXScale star j.val (witnessH v.delta pair.val)
      (witnessW v.delta pair.val star)
    let dt := witnessPrincipalYScale star (j.val + 1) (witnessH v.delta pair.val)
      (witnessW v.delta pair.val star) -
      witnessPrincipalYScale star j.val (witnessH v.delta pair.val)
        (witnessW v.delta pair.val star)
    let G := scaleFactor dt (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr))
    let a := oneCoordinate (firstIndex r hr) (t / xi)
    ∃ q, ActualStep c.T (cycleBlockAt r pair.val star j) p q ∧
      CycleInvariant c j.succ q ∧
      permuteFactors e q = principalYStep hr (permuteFactors e p) G
        (principalYCompensation hr G a) := by
  intro c e t dt G a
  have hU : Function.Injective (designImage (uFactor hr (permuteFactors e p) 0)) := by
    rw [hu]
    exact scaleOneColumn_injective _ (witnessA_injective hn.le) _ xi hxi
  have hcoord : designImage (uFactor hr (permuteFactors e p) 0) a =
      fun i => gFactor hr p 0 i (firstIndex r hr) := by
    rw [hu, v.principal_first pair.val star j.castSucc p hp]
    exact witness_y_coordinates _ _ xi t hxi
  obtain ⟨q, G0, hactual, hnext, hq⟩ := hp.construct_Y c pair j p hj hm a hU hcoord
  have hd : G0 = G := by
    have he := congrArg (fun state => gFactor hr state 1) hq
    simp only [cyclePermutation_gFactor, principalYStep_g] at he
    rw [v.principal_second pair.val star j.succ q hnext,
      v.principal_second pair.val star j.castSucc p hp] at he
    funext i l
    have hh := congrFun (congrFun he i) l
    change _ = dt * witnessB (initialFrame s) (initialExtra s) (firstIndex r hr) i l
    change witnessPrincipalYScale star (j.val + 1) (witnessH v.delta pair.val)
      (witnessW v.delta pair.val star) *
        witnessB (initialFrame s) (initialExtra s) (firstIndex r hr) i l =
      witnessPrincipalYScale star j.val (witnessH v.delta pair.val)
        (witnessW v.delta pair.val star) *
          witnessB (initialFrame s) (initialExtra s) (firstIndex r hr) i l + G0 i l at hh
    dsimp only [dt]
    nlinarith only [hh]
  exact ⟨q, hactual, hnext, hd ▸ hq⟩

end Proof
