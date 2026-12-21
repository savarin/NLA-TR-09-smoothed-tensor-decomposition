/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalXObjective

/-!
# Injectivity of the joint principal X design
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principalX_image_injective {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1)))) :
    Function.Injective (fun GUv : (Fin n → Fin r → ℝ) × (Fin n → Fin r → ℝ) × (Fin n → ℝ) =>
      blockImage (firstXBlock r) p (principalXDelta hr GUv.1 GUv.2.1 GUv.2.2)) := by
  rintro ⟨G, U, v⟩ ⟨G', U', v'⟩ he
  change blockImage (firstXBlock r) p (principalXDelta hr G U v) =
    blockImage (firstXBlock r) p (principalXDelta hr G' U' v') at he
  rw [principalX_image_tensor hr s p hp, principalX_image_tensor hr s p hp] at he
  have hg := initialG_unit (r := r) (by omega : 0 < n) s
  have hu := initialU_unit (r := r) hn s
  have hgu := initialG_U_orthogonal (r := r) hn s
  have heG := congrArg (fun Z : Tensor n => tensorContraction Z (initialG s)) he
  rw [tensorContraction_two_g _ _ _ _ hg hgu,
    tensorContraction_two_g _ _ _ _ hg hgu] at heG
  have hGG : G = G' := factorProduct_left_injective _ hG heG
  have heU := congrArg (fun Z : Tensor n => tensorContraction Z (initialU s)) he
  rw [tensorContraction_two_h _ _ _ _ hu hgu,
    tensorContraction_two_h _ _ _ _ hu hgu, hGG] at heU
  have hUV : (U, v) = (U', v') := principalXUSlice_injective hr p G' hE heU
  exact Prod.ext hGG hUV

theorem principalXDelta_zero {n r : ℕ} (hr : 2 ≤ r) :
    principalXDelta (n := n) hr 0 0 0 = 0 := by
  funext i l
  unfold principalXDelta
  rcases (slotGroupEquiv r hr).symm l with a | a
  · rfl
  · rcases a with a | a
    · rfl
    · rcases a with a | a <;> rfl

theorem principalXStep_zero {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r)) :
    principalXStep hr p 0 0 0 = p := by
  unfold principalXStep
  rw [principalXDelta_zero]
  funext m i l
  simp only [incrementFactors, Pi.zero_apply, add_zero, ite_self]

theorem principalX_design {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1)))) :
    designInjective (firstXBlock r) p := by
  intro q hq hf
  let G := fun i a => gFactor hr q 0 i a - gFactor hr p 0 i a
  let U := fun i a => uFactor hr q 0 i a - uFactor hr p 0 i a
  let v := fun i => vFactor hr q 0 i - vFactor hr p 0 i
  have heq := principalXStep_reconstruct hr p q hq
  have he : blockImage (firstXBlock r) p (principalXDelta hr G U v) =
      blockImage (firstXBlock r) p (principalXDelta hr 0 0 0) := by
    funext i j t
    have hh := congrFun (congrFun (congrFun hf i) j) t
    rw [← heq, principalXStep, fitted_incrementFactors] at hh
    rw [principalXDelta_zero]
    have hz : blockImage (firstXBlock r) p (0 : Fin n → Fin (width r) → ℝ) = 0 := by
      funext i j t
      simp only [blockImage, Pi.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, ite_self]
    rw [hz]
    change fitted p i j t + blockImage (firstXBlock r) p (principalXDelta hr G U v) i j t =
      fitted p i j t at hh
    change blockImage (firstXBlock r) p (principalXDelta hr G U v) i j t = 0
    linarith only [hh]
  have hz : (G, U, v) = (0, 0, 0) := principalX_image_injective hr hn s p hp hG hE he
  have hzG : G = 0 := congrArg Prod.fst hz
  have hzU : U = 0 := congrArg (fun x => x.2.1) hz
  have hzv : v = 0 := congrArg (fun x => x.2.2) hz
  rw [← heq]
  change principalXStep hr p G U v = p
  rw [hzG, hzU, hzv, principalXStep_zero]

end Proof
