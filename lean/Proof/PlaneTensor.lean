/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PlaneProjection
public import Proof.RankOneAlgebra

/-!
# Plane projection inside the full tensor objective

Orthogonal third-mode directions separate the full squared residual into its plane loss
and a frozen remainder. This supplies the tensor interpretation of Section 2, equation (1).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def tensorSq {n : ℕ} (T : Tensor n) : ℝ := ∑ i, ∑ j, ∑ t, (T i j t)^2

def planeTensor {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ) (G H : PlaneMatrix n) : Tensor n :=
  fun i j t => R i j t + G i j*g t + H i j*h t

theorem vecSq_add_plane {n : ℕ} (R g h : Fin n → ℝ) (x y : ℝ) :
    vecSq (fun t => R t+x*g t+y*h t) = vecSq R + x^2*vecSq g + y^2*vecSq h +
      2*x*vecDot R g + 2*y*vecDot R h + 2*x*y*vecDot g h := by
  have he : ∀ t, (R t+x*g t+y*h t)^2 = (R t)^2 + x^2*(g t)^2 + y^2*(h t)^2 +
      2*x*(R t*g t) + 2*y*(R t*h t) + 2*x*y*(g t*h t) := by
    intro t
    ring
  simp only [vecSq, vecDot, he, Finset.sum_add_distrib, Finset.mul_sum]

theorem orthogonal_plane_norm {n : ℕ} (R g h : Fin n → ℝ) (x y : ℝ)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : vecDot R g = 0) (hRh : vecDot R h = 0) :
    vecSq (fun t => R t+x*g t+y*h t) = vecSq R+x^2+y^2 := by
  rw [vecSq_add_plane, hg, hh, hgh, hRg, hRh]
  ring

/-- The frozen tensor remainder contributes only an additive constant to every plane fit. -/
theorem tensor_plane_norm {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ) (G H : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0) :
    tensorSq (planeTensor R g h G H) = tensorSq R+frobSq G+frobSq H := by
  have he : ∀ i j,
      (∑ t, (R i j t+G i j*g t+H i j*h t)^2) =
        (∑ t, (R i j t)^2)+(G i j)^2+(H i j)^2 := by
    intro i j
    exact orthogonal_plane_norm (R i j) g h _ _ hg hh hgh (hRg i j) (hRh i j)
  simp only [tensorSq, planeTensor, he, Finset.sum_add_distrib, frobSq]

/-- The source's plane loss is the exact full tensor objective, up to its frozen remainder. -/
theorem tensor_plane_loss {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ)
    (theta d a : ℝ) (M N : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0) :
    tensorSq (fun i j t => R i j t + theta*M i j*(h t-d*g t)-N i j*(g t+a*h t)) =
      tensorSq R+planeLoss theta d a M N := by
  have he : (fun i j t => R i j t + theta*M i j*(h t-d*g t)-N i j*(g t+a*h t)) =
      planeTensor R g h (fun i j => -theta*d*M i j-N i j)
        (fun i j => theta*M i j-a*N i j) := by
    funext i j t
    unfold planeTensor
    ring
  rw [he, tensor_plane_norm R g h _ _ hg hh hgh hRg hRh]
  simp only [frobSq, planeLoss, Finset.sum_add_distrib]
  ring

def planeResidualAfter {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ)
    (theta d a : ℝ) (M N : PlaneMatrix n) : Tensor n :=
  fun i j t => R i j t+theta*M i j*(h t-d*g t)-N i j*(g t+a*h t)

/-- The unrestricted plane target minimizes the full tensor loss with the frozen remainder. -/
theorem tensor_plane_projection_minimizes {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ)
    (theta d a : ℝ) (M N : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0) :
    tensorSq (planeResidualAfter R g h theta d a M (planeTarget theta d a M)) ≤
      tensorSq (planeResidualAfter R g h theta d a M N) := by
  unfold planeResidualAfter
  rw [tensor_plane_loss R g h theta d a M _ hg hh hgh hRg hRh,
    tensor_plane_loss R g h theta d a M N hg hh hgh hRg hRh]
  have he := plane_projection_minimizes theta d a M N
  linarith

/-- The same matrix target is unique in the full tensor objective. -/
theorem tensor_plane_projection_unique {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ)
    (theta d a : ℝ) (M N : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0) :
    tensorSq (planeResidualAfter R g h theta d a M N) =
      tensorSq (planeResidualAfter R g h theta d a M (planeTarget theta d a M)) ↔
        N = planeTarget theta d a M := by
  unfold planeResidualAfter
  rw [tensor_plane_loss R g h theta d a M N hg hh hgh hRg hRh,
    tensor_plane_loss R g h theta d a M _ hg hh hgh hRg hRh]
  constructor
  · intro he
    exact (plane_projection_eq_iff theta d a M N).mp (add_left_cancel he)
  · intro he
    subst N
    rfl

/-- The source plane projection is strict in the full tensor objective under its stated tests. -/
theorem tensor_plane_projection_strict {n : ℕ} (R : Tensor n) (g h : Fin n → ℝ)
    (theta d a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (htheta : 0 < theta) (ha : a ≠ d) (hM : M ≠ 0) :
    tensorSq (planeResidualAfter R g h theta d a M (planeTarget theta d a M)) <
      tensorSq (planeResidualAfter R g h theta d a M 0) := by
  unfold planeResidualAfter
  rw [tensor_plane_loss R g h theta d a M _ hg hh hgh hRg hRh,
    tensor_plane_loss R g h theta d a M 0 hg hh hgh hRg hRh]
  have he := plane_projection_strict theta d a M htheta ha hM
  linarith

end Proof
