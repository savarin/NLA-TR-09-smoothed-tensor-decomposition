/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalYObjective

/-!
# Injectivity of the actual joint G/U design
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem principalY_image_injective {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hU : Function.Injective (designImage (uFactor hr p 0))) :
    Function.Injective (fun GU : (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ) =>
      blockImage (firstYBlock r) p (principalYDelta hr GU.1 GU.2)) := by
  rintro ⟨G, U⟩ ⟨G', U'⟩ he
  change blockImage (firstYBlock r) p (principalYDelta hr G U) =
    blockImage (firstYBlock r) p (principalYDelta hr G' U') at he
  rw [principalY_image_tensor hr s p hp, principalY_image_tensor hr s p hp] at he
  have hg := initialG_unit (r := r) (by omega : 0 < n) s
  have hu := initialU_unit (r := r) hn s
  have hgu := initialG_U_orthogonal (r := r) hn s
  have heG := congrArg (fun Z : Tensor n => tensorContraction Z (initialG s)) he
  rw [tensorContraction_two_g _ _ _ _ hg hgu,
    tensorContraction_two_g _ _ _ _ hg hgu] at heG
  have hGG : G = G' := factorProduct_right_injective _ hG heG
  have heU := congrArg (fun Z : Tensor n => tensorContraction Z (initialU s)) he
  rw [tensorContraction_two_h _ _ _ _ hu hgu,
    tensorContraction_two_h _ _ _ _ hu hgu] at heU
  have hUU : U = U' := by
    apply factorProduct_right_injective _ hU
    funext i j
    have hh := congrFun (congrFun heU i) j
    dsimp only [principalYUSlice] at hh
    rw [hGG] at hh
    exact add_left_cancel hh
  exact Prod.ext hGG hUU

theorem principalY_design {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hU : Function.Injective (designImage (uFactor hr p 0))) :
    designInjective (firstYBlock r) p := by
  intro q hq hf
  let G := fun i a => gFactor hr q 1 i a - gFactor hr p 1 i a
  let U := fun i a => uFactor hr q 1 i a - uFactor hr p 1 i a
  have hqeq := principalYStep_reconstruct hr p q hq
  have he : blockImage (firstYBlock r) p (principalYDelta hr G U) =
      blockImage (firstYBlock r) p (principalYDelta hr 0 0) := by
    funext i j t
    have hfit := congrFun (congrFun (congrFun hf i) j) t
    rw [← hqeq, principalYStep, fitted_incrementFactors] at hfit
    have hz : principalYDelta hr (0 : Fin n → Fin r → ℝ) 0 = 0 := by
      funext i l
      simp only [principalYDelta, firstXGroups]
      rcases (slotGroupEquiv r hr).symm l with a | a
      · rfl
      · rcases a with a | a
        · rfl
        · rcases a with a | a <;> rfl
    rw [hz]
    have hzero : blockImage (firstYBlock r) p (0 : Fin n → Fin (width r) → ℝ) = 0 := by
      funext i j t
      simp only [blockImage, Pi.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, ite_self]
    rw [hzero]
    change fitted p i j t + blockImage (firstYBlock r) p (principalYDelta hr G U) i j t =
      fitted p i j t at hfit
    change blockImage (firstYBlock r) p (principalYDelta hr G U) i j t = 0
    linarith only [hfit]
  have hGU : (G, U) = (0, 0) := principalY_image_injective hr hn s p hp hG hU he
  have hzG : G = 0 := congrArg Prod.fst hGU
  have hzU : U = 0 := congrArg Prod.snd hGU
  rw [← hqeq]
  change principalYStep hr p G U = p
  rw [hzG, hzU]
  funext m i l
  unfold principalYStep incrementFactors principalYDelta
  have hz : firstXGroups (0 : Fin n → Fin r → ℝ) 0 0 i
      ((slotGroupEquiv r hr).symm l) = 0 := by
    rcases (slotGroupEquiv r hr).symm l with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · rcases a with a | a <;> rfl
  rw [hz, add_zero, ite_self]

end Proof
