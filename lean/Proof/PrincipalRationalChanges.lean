/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalForcedCycles
public import Proof.RationalSpectralVectors

/-!
# The two actual middle principal changes have the source rational spectral vectors
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem principal_x_rational_change {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (d lambda : Fin r → ℝ) (S V : Matrix (Fin r) (Fin r) ℝ)
    (hSV : S * V = 1) (t w : ℝ) (ht : ∀ a, 1 + t * lambda a ≠ 0) (e : Fin r) :
    (fun i => ((A * Matrix.diagonal d * S) * conjugate S V (cycleWMatrix lambda t w) -
      A * Matrix.diagonal d * S) i e) =
        (fun i => (w - 1) * t * rationalSpectralVector (fun i a => A i a)
          (fun a => d a * S a e) lambda t i) := by
  rw [principal_x_difference A (Matrix.diagonal d) S V _ hSV,
    cycleW_minus_one lambda t w ht]
  funext i
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, rationalSpectralVector, designImage]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem principal_y_difference {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℝ)
    (S V R : Matrix (Fin r) (Fin r) ℝ) (hSV : S * V = 1) :
    (B * V.transpose) * (conjugate S V R).transpose - B * V.transpose =
      B * (R.transpose - 1) * V.transpose := by
  have he : (B * V.transpose) * (conjugate S V R).transpose =
      B * R.transpose * V.transpose := by
    calc
      _ = B * (S * V).transpose * R.transpose * V.transpose := by
        simp only [conjugate, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hSV]; simp only [Matrix.transpose_one, Matrix.mul_one]
  rw [he, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_one]

theorem principal_y_rational_change {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℝ)
    (lambda : Fin r → ℝ) (S V : Matrix (Fin r) (Fin r) ℝ)
    (hSV : S * V = 1) (t w : ℝ) (ht : ∀ a, 1 + t * lambda a ≠ 0) (e : Fin r) :
    (fun i => ((B * V.transpose) * (conjugate S V (cycleWMatrix lambda t w)).transpose -
      B * V.transpose) i e) =
        (fun i => (w - 1) * t * rationalSpectralVector (fun i a => B i a)
          (fun a => V.transpose a e) lambda t i) := by
  rw [principal_y_difference B S V _ hSV]
  have hsym : (cycleWMatrix lambda t w).transpose = cycleWMatrix lambda t w := by
    simp only [cycleWMatrix, Matrix.diagonal_transpose]
  rw [hsym, cycleW_minus_one lambda t w ht]
  funext i
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, rationalSpectralVector, designImage]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end Proof
