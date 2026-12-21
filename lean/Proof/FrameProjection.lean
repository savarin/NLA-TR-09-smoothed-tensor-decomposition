/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SignedAxes

/-!
# Orthogonal frame fits

Section 2's first X and auxiliary X projections: fitting a matrix with frozen orthonormal
second-factor columns has the unique coefficient matrix M F.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def matrixSq {n r : ℕ} (M : Fin n → Fin r → ℝ) : ℝ := ∑ i, vecSq (M i)

def frameLoss {n r : ℕ} (M : PlaneMatrix n) (F X : Fin n → Fin r → ℝ) : ℝ :=
  ∑ i, designLoss F (M i) (X i)

def frameFit {n r : ℕ} (M : PlaneMatrix n) (F : Fin n → Fin r → ℝ) : Fin n → Fin r → ℝ :=
  fun i => normalRhs F (M i)

theorem matrixSq_nonneg {n r : ℕ} (M : Fin n → Fin r → ℝ) : 0 ≤ matrixSq M :=
  Finset.sum_nonneg (fun _ _ => vecSq_nonneg _)

theorem matrixSq_eq_zero {n r : ℕ} (M : Fin n → Fin r → ℝ) : matrixSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    funext i j
    have hi : vecSq (M i) ≤ matrixSq M :=
      Finset.single_le_sum (fun _ _ => vecSq_nonneg _) (Finset.mem_univ i)
    have hz : M i = 0 := (vecSq_eq_zero _).mp (le_antisymm (h ▸ hi) (vecSq_nonneg _))
    exact congrFun hz j
  · intro h
    subst M
    simp [matrixSq, vecSq]

theorem matrixSq_sub_eq_zero {n r : ℕ} (X Y : Fin n → Fin r → ℝ) :
    matrixSq (fun i j => X i j-Y i j) = 0 ↔ X = Y := by
  rw [matrixSq_eq_zero]
  constructor
  · intro h
    funext i j
    exact sub_eq_zero.mp (congrFun (congrFun h i) j)
  · intro h
    subst X
    funext i j
    exact sub_self _

/-- Orthogonal frame columns make the exact Gram matrix the identity. -/
theorem frame_gram_eq_one {n r : ℕ} (F : Fin n → Fin r → ℝ)
    (hF : ∀ j l, (∑ i, F i j * F i l) = if j = l then 1 else 0) : gramMatrix F = 1 := by
  funext j l
  exact hF j l

theorem frame_isometry {n r : ℕ} (F : Fin n → Fin r → ℝ)
    (hF : gramMatrix F = 1) (x : Fin r → ℝ) : vecSq (designImage F x) = vecSq x := by
  have he := gram_quadratic F x
  rw [hF, Matrix.one_mulVec] at he
  simpa only [vecSq, pow_two] using he.symm

theorem frame_injective {n r : ℕ} (F : Fin n → Fin r → ℝ)
    (hF : gramMatrix F = 1) : Function.Injective (designImage F) := by
  intro x y he
  have hz : designImage F (fun j => x j-y j) = 0 := by
    funext i
    rw [designImage_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  have hn : vecSq (fun j => x j-y j) = 0 := by
    rw [← frame_isometry F hF, hz]
    simp [vecSq]
  have hh := (vecSq_eq_zero _).mp hn
  funext j
  exact sub_eq_zero.mp (congrFun hh j)

theorem frame_normal_equations {n r : ℕ} (F : Fin n → Fin r → ℝ)
    (hF : gramMatrix F = 1) (e : Fin n → ℝ) : NormalEquations F e (normalRhs F e) := by
  rw [normalEquations_iff_gram, hF, Matrix.one_mulVec]

/-- Full-matrix completion of the square for the orthogonal frame fit. -/
theorem frame_completion {n r : ℕ} (M : PlaneMatrix n) (F X : Fin n → Fin r → ℝ)
    (hF : gramMatrix F = 1) :
    frameLoss M F X = frameLoss M F (frameFit M F) +
      matrixSq (fun i j => X i j-frameFit M F i j) := by
  have he : ∀ i, designLoss F (M i) (X i) = designLoss F (M i) (frameFit M F i) +
      vecSq (fun j => X i j-frameFit M F i j) := by
    intro i
    rw [normal_completion F (M i) (frameFit M F i) (X i) (frame_normal_equations F hF (M i))]
    change _+vecSq (designImage F (fun j => X i j-frameFit M F i j)) = _
    rw [frame_isometry F hF]
  simp only [frameLoss, he, Finset.sum_add_distrib, matrixSq]

theorem frame_projection_minimizes {n r : ℕ} (M : PlaneMatrix n) (F X : Fin n → Fin r → ℝ)
    (hF : gramMatrix F = 1) : frameLoss M F (frameFit M F) ≤ frameLoss M F X := by
  rw [frame_completion M F X hF]
  exact le_add_of_nonneg_right (matrixSq_nonneg _)

theorem frame_projection_unique {n r : ℕ} (M : PlaneMatrix n) (F X : Fin n → Fin r → ℝ)
    (hF : gramMatrix F = 1) :
    frameLoss M F X = frameLoss M F (frameFit M F) ↔ X = frameFit M F := by
  rw [frame_completion M F X hF]
  constructor
  · intro h
    apply (matrixSq_sub_eq_zero X (frameFit M F)).mp
    linarith
  · intro h
    subst X
    simp only [sub_self, matrixSq, vecSq, zero_pow (by decide : 2≠0), Finset.sum_const_zero,
      add_zero]

/-- The frame fit is exactly multiplication by the frozen frame. -/
theorem frameFit_eq_mul {n r : ℕ} (M : PlaneMatrix n) (F : Fin n → Fin r → ℝ) :
    frameFit M F = (Matrix.of M * Matrix.of F) := by
  funext i l
  simp only [frameFit, normalRhs, Matrix.mul_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The initializer supplies the orthonormal frame required by the projection theorem. -/
theorem signedFrame_gram_eq_one {n r : ℕ} (hn : r ≤ n) (s : Signs r) :
    gramMatrix (signedFrame hn s) = 1 := by
  exact frame_gram_eq_one _ (signedFrame_gram hn s)

/-- The frame loss is the ordinary squared error of the matrix product X F transpose. -/
theorem frameLoss_eq_matrixSq {n r : ℕ} (M : PlaneMatrix n) (F X : Fin n → Fin r → ℝ) :
    frameLoss M F X =
      matrixSq (fun i j => M i j-(Matrix.of X * (Matrix.of F).transpose) i j) := by
  have he : ∀ i j, designImage F (X i) j =
      (Matrix.of X * (Matrix.of F).transpose) i j := by
    intro i j
    simp only [designImage, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _
  simp only [frameLoss, designLoss, he, matrixSq, vecSq]

theorem frame_projection_strict_zero {n r : ℕ} (M : PlaneMatrix n)
    (F : Fin n → Fin r → ℝ) (hF : gramMatrix F = 1) (hfit : frameFit M F ≠ 0) :
    frameLoss M F (frameFit M F) < frameLoss M F 0 := by
  apply lt_of_le_of_ne (frame_projection_minimizes M F 0 hF)
  intro he
  exact hfit ((frame_projection_unique M F 0 hF).mp he.symm).symm

end Proof
