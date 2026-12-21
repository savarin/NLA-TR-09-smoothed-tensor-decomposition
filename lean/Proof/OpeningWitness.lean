/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningPolynomials
public import Proof.WitnessFirstFits

/-!
# A concrete full-rank witness for all opening polynomial matrices

Use the corrected witness with delta=1. It tests the initial P, R0 and T(h)F minors only;
no distinct-ratio or later-recursion condition is inferred from this witness.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def matrixDraw {n r : ℕ} (A B C : Fin n → Fin r → ℝ) : Draw n r :=
  fun e => ![A, B, C] e.1 e.2.1 e.2.2

theorem matrixDraw_first {n r : ℕ} (A B C : Fin n → Fin r → ℝ) :
    drawMatrix (matrixDraw A B C) 0 = Matrix.of A := by
  ext i a
  simp only [drawMatrix, matrixDraw, Matrix.of_apply, Matrix.cons_val_zero]

theorem matrixDraw_second {n r : ℕ} (A B C : Fin n → Fin r → ℝ) :
    drawMatrix (matrixDraw A B C) 1 = Matrix.of B := by
  ext i a
  simp [drawMatrix, matrixDraw]

theorem matrixDraw_third {n r : ℕ} (A B C : Fin n → Fin r → ℝ) :
    drawMatrix (matrixDraw A B C) 2 = Matrix.of C := by
  ext i a
  simp [drawMatrix, matrixDraw]

theorem signalSlice_one {n r : ℕ} (A B : Fin n → Fin r → ℝ) :
    signalSlice (Matrix.of A) (Matrix.of B) (fun _ => 1) = factorProduct A B := by
  ext i j
  rw [signalSlice_apply]
  simp only [Matrix.of_apply, mul_one, factorProduct]

theorem signalSlice_two_first {n r : ℕ} (A B : Fin n → Fin r → ℝ) (e : Fin r) :
    signalSlice (Matrix.of A) (Matrix.of B) (fun l => 1 + (if l=e then 1 else 0)) =
      factorProduct (scaleOneColumn A e 2) B := by
  ext i j
  rw [signalSlice_apply]
  unfold factorProduct
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l = e
  · simp only [Matrix.of_apply, hl, ite_true, scaleOneColumn]
    ring
  · simp only [Matrix.of_apply, ite_eq_right hl, add_zero, mul_one, scaleOneColumn]

/-- The corrected witness realizes P=R0=T(h)F=A simultaneously, for every sign string. -/
theorem opening_witness_matrices {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (A : Fin n → Fin r → ℝ) :
    ∃ w : Draw n r,
      polynomialMatrixEval (openingPPolynomial s) w = A ∧
      polynomialMatrixEval (openingRPolynomial hr s) w = A ∧
      polynomialMatrixEval (openingHPolynomial s) w = A := by
  let F := initialFrame (n := n) s
  let f := initialExtra (n := n) s
  let g := initialG (n := n) s
  let h := initialH (n := n) s
  let u := initialU (n := n) s
  let e := firstIndex r hr
  let B := witnessB F f e
  let C : Fin n → Fin r → ℝ := fun i a => witnessC g h u e 1 i a
  let w := matrixDraw A B C
  have hc := witnessC_prescriptions g h u e 1
    (initialG_unit (by omega) s) (initialH_unit (by omega) s) (initialU_unit (by omega) s)
    (initialG_H_orthogonal (by omega) s) (initialG_U_orthogonal (by omega) s)
    (initialH_U_orthogonal (by omega) s)
  have hG : tensorContraction (inputTensor w) g = factorProduct A B := by
    change tensorContraction (inputTensor (matrixDraw A B C)) g = Matrix.of (factorProduct A B)
    rw [inputTensor_contraction, matrixDraw_first, matrixDraw_second, matrixDraw_third]
    rw [show contractionWeights (Matrix.of C) g = (fun _ => 1) from hc.1]
    exact signalSlice_one A B
  have hH : tensorContraction (inputTensor w) h = factorProduct A B := by
    change tensorContraction (inputTensor (matrixDraw A B C)) h = Matrix.of (factorProduct A B)
    rw [inputTensor_contraction, matrixDraw_first, matrixDraw_second, matrixDraw_third]
    rw [show contractionWeights (Matrix.of C) h = (fun _ => 1) from hc.2.1]
    exact signalSlice_one A B
  have hU : tensorContraction (inputTensor w) u = factorProduct (scaleOneColumn A e 2) B := by
    change tensorContraction (inputTensor (matrixDraw A B C)) u =
      Matrix.of (factorProduct (scaleOneColumn A e 2) B)
    rw [inputTensor_contraction, matrixDraw_first, matrixDraw_second, matrixDraw_third]
    rw [show contractionWeights (Matrix.of C) u = (fun l => 1 + (if l=e then 1 else 0)) from hc.2.2]
    exact signalSlice_two_first A B e
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [openingPPolynomial_eval]
    change frameFit (tensorContraction (inputTensor w) g) F = A
    rw [hG]
    exact witness_signal_frame_fit A F f e (initialFrame_gram hn.le s)
      (initialFrame_extra_orthogonal hn s)
  · rw [openingRPolynomial_eval]
    change firstXTargetU (tensorContraction (inputTensor w) g)
      (tensorContraction (inputTensor w) u) F e = A
    rw [hG, hU]
    exact witness_firstX_U A F f e (initialFrame_gram hn.le s)
      (initialFrame_extra_orthogonal hn s)
  · rw [openingHPolynomial_eval]
    change frameFit (tensorContraction (inputTensor w) h) F = A
    rw [hH]
    exact witness_signal_frame_fit A F f e (initialFrame_gram hn.le s)
      (initialFrame_extra_orthogonal hn s)

end Proof
