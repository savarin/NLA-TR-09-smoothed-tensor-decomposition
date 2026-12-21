/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ThreeSliceRemainder

/-!
# Full objective in three orthogonal slices
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem tensor_three_loss {n : ℕ} (R : Tensor n) (g h u : Fin n → ℝ)
    (theta d : ℝ) (M N C : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hu : vecSq u = 1)
    (hgh : vecDot g h = 0) (hgu : vecDot g u = 0) (hhu : vecDot h u = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0)
    (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hRu : ∀ i j, vecDot (R i j) u = 0) :
    tensorSq (fun i j t => R i j t + theta * M i j * (h t - d * g t) - N i j * g t - C i j * u t) =
      tensorSq R + planeLoss theta d 0 M N + frobSq C := by
  let R' : Tensor n := fun i j t => R i j t - C i j * u t
  have hug : vecDot u g = 0 := by simpa only [vecDot, mul_comm] using hgu
  have huh : vecDot u h = 0 := by simpa only [vecDot, mul_comm] using hhu
  have hR'g : ∀ i j, vecDot (R' i j) g = 0 := by
    intro i j
    change vecDot (fun t => R i j t - C i j * u t) g = 0
    rw [vecDot_sub_scale, hRg, hug]
    ring
  have hR'h : ∀ i j, vecDot (R' i j) h = 0 := by
    intro i j
    change vecDot (fun t => R i j t - C i j * u t) h = 0
    rw [vecDot_sub_scale, hRh, huh]
    ring
  have hnorm : tensorSq R' = tensorSq R + frobSq C := by
    have he : R' = planeTensor R u g (fun i j => -C i j) 0 := by
      funext i j t
      simp only [R', planeTensor, Pi.zero_apply, zero_mul, add_zero]
      ring
    rw [he, tensor_plane_norm R u g _ _ hu hg hug hRu hRg]
    simp only [frobSq, neg_sq, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, add_zero]
  have he : (fun i j t => R i j t + theta * M i j * (h t - d * g t) - N i j * g t - C i j * u t) =
      (fun i j t => R' i j t + theta * M i j * (h t - d * g t) - N i j * (g t + 0 * h t)) := by
    funext i j t
    dsimp only [R']
    ring
  rw [he, tensor_plane_loss R' g h theta d 0 M N hg hh hgh hR'g hR'h, hnorm]
  ring

end Proof
