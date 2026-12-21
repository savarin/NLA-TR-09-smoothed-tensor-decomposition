/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstYSolve

/-!
# Input tensor contractions and changed bases

Section 2's identities T(v)=A diag(C transpose v) B transpose and T(v) F Q transpose=T(v).
All matrices here describe the proof; the counted algorithm still sees only tensor entries.
-/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace Proof

def tensorContraction {n : ℕ} (T : Tensor n) (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ t, T i j t * v t

def drawMatrix {n r : ℕ} (w : Draw n r) (m : Fin 3) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i l => w (m, i, l)

def contractionWeights {n r : ℕ} (C : Matrix (Fin n) (Fin r) ℝ) (v : Fin n → ℝ) : Fin r → ℝ :=
  fun l => ∑ t, C t l * v t

def signalSlice {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ) (d : Fin r → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := A * Matrix.diagonal d * B.transpose

theorem signalSlice_apply {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (d : Fin r → ℝ) (i j : Fin n) : signalSlice A B d i j = ∑ l, A i l * B j l * d l := by
  unfold signalSlice
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Contraction of the actual smoothed input tensor has the source's diagonal-factor form. -/
theorem inputTensor_contraction {n r : ℕ} (w : Draw n r) (v : Fin n → ℝ) :
    tensorContraction (inputTensor w) v =
      signalSlice (drawMatrix w 0) (drawMatrix w 1) (contractionWeights (drawMatrix w 2) v) := by
  ext i j
  simp only [tensorContraction, Matrix.of_apply, inputTensor, signalSlice_apply,
    drawMatrix, contractionWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Q=B S inverse-transpose reconstructs every signal slice from its frame coefficients. -/
theorem signalSlice_reconstruct {n r : ℕ} (A B F : Matrix (Fin n) (Fin r) ℝ)
    (S V : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ)
    (hS : B.transpose * F = S) (hV : S * V = 1) :
    (signalSlice A B d * F) * (B * V.transpose).transpose = signalSlice A B d := by
  calc
    _ = A * Matrix.diagonal d * ((B.transpose * F)*V) * B.transpose := by
      simp only [signalSlice, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [hS, hV]; simp [signalSlice]

/-- P=A D S and Q=B S inverse-transpose factor the g contraction exactly. -/
theorem changedBasis_product {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (D S V : Matrix (Fin r) (Fin r) ℝ) (hV : S * V = 1) :
    (A * D * S) * (B * V.transpose).transpose = A * D * B.transpose := by
  calc
    _ = A * D*(S * V)*B.transpose := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [hV]; simp

/-- Conjugated diagonal transitions have exactly the principal product used by the source. -/
theorem changedBasis_transition {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (D S V R : Matrix (Fin r) (Fin r) ℝ) (hSV : S * V = 1) :
    (A * D * S) * (V * R * S) * (B * V.transpose).transpose = A * D * R * B.transpose := by
  calc
    _ = A * D*(S * V)*R*(S * V)*B.transpose := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = _ := by rw [hSV]; simp

end Proof
