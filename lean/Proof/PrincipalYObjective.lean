/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalYState
public import Proof.ThreeSliceLoss

/-!
# The joint G/U objective retains every frozen contribution
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem principalY_objective {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (p : Factors n (width r))
    (hp : p 2 = (initial r s) 2) (R : Tensor n) (theta d : ℝ) (M : PlaneMatrix n)
    (hRg : ∀ i j, vecDot (R i j) (initialG s) = 0)
    (hRh : ∀ i j, vecDot (R i j) (initialH s) = 0)
    (hRu : ∀ i j, vecDot (R i j) (initialU s) = 0)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      R i j t + theta * M i j * (initialH s t - d * initialG s t))
    (G U : Fin n → Fin r → ℝ) :
    residual T (principalYStep hr p G U) = tensorSq R+
      planeLoss theta d 0 M (factorProduct (gFactor hr p 0) G)+
      frobSq (principalYUSlice hr p G U) := by
  have he : (fun i j t => T i j t - fitted (principalYStep hr p G U) i j t) =
      (fun i j t => R i j t + theta * M i j * (initialH s t - d * initialG s t)-
        factorProduct (gFactor hr p 0) G i j * initialG s t-
          principalYUSlice hr p G U i j * initialU s t) := by
    funext i j t
    unfold principalYStep
    rw [fitted_incrementFactors, principalY_image hr s p hp]
    have hh := herror i j t
    unfold principalYUSlice
    linarith only [hh]
  change tensorSq (fun i j t => T i j t - fitted (principalYStep hr p G U) i j t) = _
  rw [he]
  exact tensor_three_loss R (initialG s) (initialH s) (initialU s) theta d M
    (factorProduct (gFactor hr p 0) G) (principalYUSlice hr p G U)
    (initialG_unit (by omega) s) (initialH_unit (by omega) s) (initialU_unit hn s)
    (initialG_H_orthogonal (by omega) s) (initialG_U_orthogonal hn s)
    (initialH_U_orthogonal hn s) hRg hRh hRu

theorem principalY_image_tensor {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (p : Factors n (width r)) (hp : p 2 = (initial r s) 2)
    (G U : Fin n → Fin r → ℝ) :
    blockImage (firstYBlock r) p (principalYDelta hr G U) =
      (fun i j t => factorProduct (gFactor hr p 0) G i j * initialG s t+
        principalYUSlice hr p G U i j * initialU s t) := by
  funext i j t
  exact principalY_image hr s p hp G U i j t

end Proof
