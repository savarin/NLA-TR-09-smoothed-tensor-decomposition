/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Contractions
public import Proof.PlaneTensor
public import Proof.RunCorrectness

/-!
# Exact full tensor loss in two orthogonal slices

Supporting the higher-rank trajectory in Section 2.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem vecDot_add_plane {n : ℕ} (R g h z : Fin n → ℝ) (x y : ℝ) :
    vecDot (fun t => R t + x * g t + y * h t) z =
      vecDot R z + x * vecDot g z + y * vecDot h z := by
  simp only [vecDot, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

def twoSliceRemainder {n : ℕ} (T : Tensor n) (g h : Fin n → ℝ) : Tensor n :=
  fun i j t => T i j t - tensorContraction T g i j * g t - tensorContraction T h i j * h t

theorem twoSliceRemainder_g {n : ℕ} (T : Tensor n) (g h : Fin n → ℝ)
    (hg : vecSq g = 1) (hgh : vecDot g h = 0) (i j : Fin n) :
    vecDot (twoSliceRemainder T g h i j) g = 0 := by
  have he : twoSliceRemainder T g h i j =
      (fun t => T i j t + (-tensorContraction T g i j) * g t +
        (-tensorContraction T h i j) * h t) := by
    funext t
    unfold twoSliceRemainder
    ring
  have hhg : vecDot h g = 0 := by simpa only [vecDot, mul_comm] using hgh
  rw [he, vecDot_add_plane, vecDot_self, hg, hhg]
  change tensorContraction T g i j + (-tensorContraction T g i j) * 1 +
    (-tensorContraction T h i j) * 0 = 0
  ring

theorem twoSliceRemainder_h {n : ℕ} (T : Tensor n) (g h : Fin n → ℝ)
    (hh : vecSq h = 1) (hgh : vecDot g h = 0) (i j : Fin n) :
    vecDot (twoSliceRemainder T g h i j) h = 0 := by
  have he : twoSliceRemainder T g h i j =
      (fun t => T i j t + (-tensorContraction T g i j) * g t +
        (-tensorContraction T h i j) * h t) := by
    funext t
    unfold twoSliceRemainder
    ring
  rw [he, vecDot_add_plane, vecDot_self, hh, hgh]
  change tensorContraction T h i j + (-tensorContraction T g i j) * 0 +
    (-tensorContraction T h i j) * 1 = 0
  ring

theorem tensor_two_slice_loss {n : ℕ} (T : Tensor n) (g h : Fin n → ℝ)
    (G H : PlaneMatrix n) (hg : vecSq g = 1) (hh : vecSq h = 1)
    (hgh : vecDot g h = 0) :
    tensorSq (fun i j t => T i j t - G i j * g t - H i j * h t) =
      tensorSq (twoSliceRemainder T g h) +
        frobSq (fun i j => tensorContraction T g i j - G i j) +
        frobSq (fun i j => tensorContraction T h i j - H i j) := by
  have he : (fun i j t => T i j t - G i j * g t - H i j * h t) =
      planeTensor (twoSliceRemainder T g h) g h
        (fun i j => tensorContraction T g i j - G i j)
        (fun i j => tensorContraction T h i j - H i j) := by
    funext i j t
    unfold planeTensor twoSliceRemainder
    ring
  rw [he]
  exact tensor_plane_norm _ _ _ _ _ hg hh hgh
    (twoSliceRemainder_g T g h hg hgh) (twoSliceRemainder_h T g h hh hgh)

/-- A unique zero-tensor fit at a zero-fit start gives the specified design injectivity. -/
theorem designInjective_of_zero_unique {n k : ℕ} (b : Block k) (p : Factors n k)
    (hp : fitted p = 0) (hu : uniqueMinimizer 0 b p p) : designInjective b p := by
  intro q hq hf
  have hfit : fitted q = 0 := hf.trans hp
  have hzero : residual 0 q = 0 := by simp [residual, hfit]
  apply hu.2 q
  refine ⟨hq, ?_⟩
  intro v _
  rw [hzero]
  exact residual_nonneg 0 v

/-- Contracting a two-slice tensor recovers its first matrix coefficient. -/
theorem tensorContraction_two_g {n : ℕ} (g h : Fin n → ℝ) (G H : PlaneMatrix n)
    (hg : vecSq g = 1) (hgh : vecDot g h = 0) :
    tensorContraction (fun i j t => G i j * g t + H i j * h t) g = G := by
  funext i j
  unfold tensorContraction
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  change G i j * vecDot g g + H i j * vecDot h g = G i j
  have hhg : vecDot h g = 0 := by simpa only [vecDot, mul_comm] using hgh
  rw [vecDot_self, hg, hhg]
  ring

/-- Contracting the same tensor recovers its second matrix coefficient. -/
theorem tensorContraction_two_h {n : ℕ} (g h : Fin n → ℝ) (G H : PlaneMatrix n)
    (hh : vecSq h = 1) (hgh : vecDot g h = 0) :
    tensorContraction (fun i j t => G i j * g t + H i j * h t) h = H := by
  funext i j
  unfold tensorContraction
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  change G i j * vecDot g h + H i j * vecDot h h = H i j
  rw [vecDot_self, hh, hgh]
  ring

end Proof
