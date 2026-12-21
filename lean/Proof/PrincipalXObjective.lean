/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalXState
public import Proof.ThreeSliceLoss

/-!
# The full joint G/U/V objective
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem factorProduct_augment {n r : ℕ} (X Y : Fin n → Fin r → ℝ) (x y : Fin n → ℝ) :
    factorProduct (fun i => Fin.snoc (X i) (x i)) (augmentFrame Y y) =
      fun i j => factorProduct X Y i j + x i * y j := by
  funext i j
  simp only [factorProduct, augmentFrame, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

theorem principalX_image_tensor {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    blockImage (firstXBlock r) p (principalXDelta hr G U v) =
      fun i j t => factorProduct G (gFactor hr p 1) i j * initialG s t +
        principalXUSlice hr p G U v i j * initialU s t := by
  funext i j t
  exact principalX_image hr s p hp G U v i j t

theorem principalX_objective {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (R : Tensor n) (theta d : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hRu : ∀ i j, vecDot (R i j) (initialU s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    residual T (principalXStep hr p G U v) = tensorSq R +
      planeLoss theta d 0 M (factorProduct G (gFactor hr p 1)) +
      frobSq (principalXUSlice hr p G U v) := by
  have he : (fun i j t => T i j t - fitted (principalXStep hr p G U v) i j t) =
      (fun i j t => R i j t + theta * M i j * (initialH s t - d * initialG s t) -
        factorProduct G (gFactor hr p 1) i j * initialG s t -
          principalXUSlice hr p G U v i j * initialU s t) := by
    funext i j t
    unfold principalXStep
    rw [fitted_incrementFactors, principalX_image hr s p hp]
    have hh := herror i j t
    linarith only [hh]
  change tensorSq (fun i j t => T i j t - fitted (principalXStep hr p G U v) i j t) = _
  rw [he]
  exact tensor_three_loss R (initialG s) (initialH s) (initialU s) theta d M
    (factorProduct G (gFactor hr p 1)) (principalXUSlice hr p G U v)
    (initialG_unit (by omega) s) (initialH_unit (by omega) s) (initialU_unit hn s)
    (initialG_H_orthogonal (by omega) s) (initialG_U_orthogonal hn s)
    (initialH_U_orthogonal hn s) hRg hRh hRu

theorem principalXUSlice_injective {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G : Fin n → Fin r → ℝ)
    (hE : Function.Injective (designImage (augmentFrame (uFactor hr p 1) (vFactor hr p 1)))) :
    Function.Injective (fun Uv : (Fin n → Fin r → ℝ) × (Fin n → ℝ) =>
      principalXUSlice hr p G Uv.1 Uv.2) := by
  rintro ⟨U, v⟩ ⟨U', v'⟩ he
  have hp : factorProduct (fun i => Fin.snoc (U i) (v i))
      (augmentFrame (uFactor hr p 1) (vFactor hr p 1)) =
      factorProduct (fun i => Fin.snoc (U' i) (v' i))
        (augmentFrame (uFactor hr p 1) (vFactor hr p 1)) := by
    rw [factorProduct_augment, factorProduct_augment]
    funext i j
    have hh := congrFun (congrFun he i) j
    change G i (firstIndex r hr) * gFactor hr p 1 j (firstIndex r hr) +
      factorProduct U (uFactor hr p 1) i j + v i * vFactor hr p 1 j =
      G i (firstIndex r hr) * gFactor hr p 1 j (firstIndex r hr) +
      factorProduct U' (uFactor hr p 1) i j + v' i * vFactor hr p 1 j at hh
    linarith only [hh]
  have hc := factorProduct_left_injective _ hE hp
  apply Prod.ext
  · funext i a
    simpa only [Fin.snoc_castSucc] using congrFun (congrFun hc i) a.castSucc
  · funext i
    simpa only [Fin.snoc_last] using congrFun (congrFun hc i) (Fin.last r)

end Proof
