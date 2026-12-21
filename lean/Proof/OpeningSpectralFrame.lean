/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PencilFrameRanks
public import Proof.PrincipalCycle

/-!
# The source spectral frame for the actual opening factors
-/

@[expose] public section

noncomputable section

namespace Proof

def openingS {n r : ℕ} (s : Signs r) (w : Draw n r) : Matrix (Fin r) (Fin r) ℝ :=
  (drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s)

theorem openingP_factorization {n r : ℕ} (s : Signs r) (w : Draw n r) :
    Matrix.of (openingP s (inputTensor w)) = drawMatrix w 0 *
      Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s)) * openingS s w := by
  unfold openingP
  rw [inputTensor_contraction]
  exact frameFit_signalSlice _ _ _ _

theorem OpeningCertificate.Q_factorization {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w))
    (V : Matrix (Fin r) (Fin r) ℝ) (hSV : openingS s w * V = 1) :
    Matrix.of h.Q = drawMatrix w 1 * V.transpose := by
  let A := drawMatrix w 0
  let B := drawMatrix w 1
  let D := Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s))
  have hprod : factorProduct (openingP s (inputTensor w))
      (fun i a => (B * V.transpose) i a) = tensorContraction (inputTensor w) (initialG s) := by
    change Matrix.of (openingP s (inputTensor w)) * (B * V.transpose).transpose = _
    rw [openingP_factorization, Matrix.transpose_mul, Matrix.transpose_transpose,
      inputTensor_contraction]
    change (A * D * openingS s w) * (V * B.transpose) = A * D * B.transpose
    calc
      _ = (A * D) * (openingS s w * V) * B.transpose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSV, Matrix.mul_one]
  exact factorProduct_right_injective _ h.rankP (h.gFit.symm.trans hprod.symm)

theorem spectral_conjugate_product {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (D S V R : Matrix (Fin r) (Fin r) ℝ) (hSV : S * V = 1) :
    (A * D * S) * conjugate S V R * (B * V.transpose).transpose =
      A * D * R * B.transpose := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = A * D * (S * V) * R * (S * V) * B.transpose := by
      simp only [conjugate, Matrix.mul_assoc]
    _ = _ := by rw [hSV]; simp only [Matrix.mul_one]

theorem cycleH_weighted_diagonal {r : ℕ} (d e lambda : Fin r → ℝ) (t : ℝ)
    (h : ∀ a, d a * lambda a = e a) :
    Matrix.diagonal d * cycleH lambda t = Matrix.diagonal (fun a => d a + t * e a) := by
  rw [cycleH, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  have he := h a
  calc
    _ = d a + t * (d a * lambda a) := by ring
    _ = _ := by rw [he]

theorem OpeningCertificate.conjugate_pencil {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (w : Draw n r) (h : OpeningCertificate hr s (inputTensor w))
    (V : Matrix (Fin r) (Fin r) ℝ) (hSV : openingS s w * V = 1)
    (hCg : ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0) (t : ℝ) :
    Matrix.of (openingP s (inputTensor w)) *
      conjugate (openingS s w) V (cycleH (sliceLambda s w) t) * (Matrix.of h.Q).transpose =
        tensorPencil s (inputTensor w) t := by
  let A := drawMatrix w 0
  let B := drawMatrix w 1
  let d := contractionWeights (drawMatrix w 2) (initialG s)
  let e := contractionWeights (drawMatrix w 2) (initialH s)
  have hratio : ∀ a, d a * sliceLambda s w a = e a := by
    intro a
    change d a * (e a / d a) = e a
    exact mul_div_cancel₀ (e a) (hCg a)
  rw [openingP_factorization, h.Q_factorization hr s w V hSV,
    spectral_conjugate_product _ _ _ _ _ _ hSV]
  unfold tensorPencil
  rw [inputTensor_contraction, inputTensor_contraction, signalSlice_linear]
  change A * Matrix.diagonal d * cycleH (sliceLambda s w) t * B.transpose =
    A * Matrix.diagonal (fun a => d a + t * e a) * B.transpose
  calc
    _ = A * (Matrix.diagonal d * cycleH (sliceLambda s w) t) * B.transpose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [cycleH_weighted_diagonal d e _ t hratio]

theorem sliceCg_nonzero_of_lambda {n r : ℕ} (s : Signs r) (w : Draw n r)
    (h : ∀ a, sliceLambda s w a ≠ 0) :
    ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0 := by
  intro a hz
  apply h a
  simp only [sliceLambda, hz, div_zero]

theorem matrix_isUnit_of_inverse {r : ℕ} (S V : Matrix (Fin r) (Fin r) ℝ)
    (hSV : S * V = 1) (hVS : V * S = 1) : IsUnit S := by
  exact ⟨⟨S, V, hSV, hVS⟩, rfl⟩

theorem conjugate_isUnit {r : ℕ} (S V R : Matrix (Fin r) (Fin r) ℝ)
    (hSV : S * V = 1) (hVS : V * S = 1) (hR : IsUnit R) : IsUnit (conjugate S V R) := by
  exact ((matrix_isUnit_of_inverse V S hVS hSV).mul hR).mul
    (matrix_isUnit_of_inverse S V hSV hVS)

end Proof
