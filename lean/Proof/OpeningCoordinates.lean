/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.ColumnBasis

/-!
# The common right factor in the opening solves

Full rank of P=T(g)F forces B transpose F to be invertible. Its right inverse constructs Q,
which reconstructs every contracted input slice and hence the source's exact g/u targets.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- An injective rectangular product forces its square right factor to be injective. -/
theorem square_right_factor_injective {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ)
    (S : Matrix (Fin r) (Fin r) ℝ)
    (hp : Function.Injective (designImage (fun i a => (A * S) i a))) :
    Function.Injective S.mulVec := by
  intro x y hxy
  apply hp
  change (A * S).mulVec x = (A * S).mulVec y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- The first projected factor supplies the source inverse S without an extra rank hypothesis. -/
theorem opening_right_inverse {n r : ℕ} (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage
      (frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s)))) :
    ∃ V : Matrix (Fin r) (Fin r) ℝ,
      ((drawMatrix w 1).transpose * Matrix.of (initialFrame s)) * V = 1 := by
  let A := drawMatrix w 0
  let B := drawMatrix w 1
  let D := Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s))
  let F := Matrix.of (initialFrame (n := n) s)
  let S := B.transpose * F
  have he : frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s) =
      (fun i a => ((A * D) * S) i a) := by
    have hg := inputTensor_contraction w (initialG s)
    have hm : tensorContraction (inputTensor w) (initialG s) * F = (A * D) * S := by
      rw [hg]
      simp only [A, B, D, S, signalSlice, Matrix.mul_assoc]
    have hf := frameFit_eq_mul
      (fun i j => tensorContraction (inputTensor w) (initialG s) i j) (initialFrame s)
    exact hf.trans hm
  have hi : Function.Injective S.mulVec := by
    apply square_right_factor_injective (A * D) S
    rw [← he]
    exact hP
  have hu : IsUnit S := Matrix.mulVec_injective_iff_isUnit.mp hi
  exact hu.exists_right_inv

/-- This Q reconstructs every contracted slice from its projected frame coefficients. -/
theorem opening_common_right_factor {n r : ℕ} (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage
      (frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s)))) :
    ∃ Q : Fin n → Fin r → ℝ, ∀ v : Fin n → ℝ,
      factorProduct (frameFit (tensorContraction (inputTensor w) v) (initialFrame s)) Q =
        tensorContraction (inputTensor w) v := by
  obtain ⟨V, hV⟩ := opening_right_inverse s w hP
  let Q := drawMatrix w 1 * V.transpose
  refine ⟨(fun i a => Q i a), ?_⟩
  intro v
  have he := signalSlice_reconstruct (drawMatrix w 0) (drawMatrix w 1)
    (Matrix.of (initialFrame s)) ((drawMatrix w 1).transpose * Matrix.of (initialFrame s))
    V (contractionWeights (drawMatrix w 2) v) rfl hV
  have hg := inputTensor_contraction w v
  change (Matrix.of (frameFit (tensorContraction (inputTensor w) v) (initialFrame s)) *
    Q.transpose) = _
  have hf := frameFit_eq_mul
    (fun i j => tensorContraction (inputTensor w) v i j) (initialFrame s)
  change Matrix.of (frameFit (tensorContraction (inputTensor w) v) (initialFrame s)) =
    tensorContraction (inputTensor w) v * Matrix.of (initialFrame s) at hf
  rw [hf, hg]
  exact he

/-- The U target has precisely the first-G correction subtracted from its common right product. -/
theorem firstXTargetU_product {n r : ℕ} (G H : PlaneMatrix n)
    (F Q : Fin n → Fin r → ℝ) (e : Fin r) :
    factorProduct (firstXTargetU G H F e) Q =
      (fun i j => factorProduct (frameFit H F) Q i j - frameFit G F i e * Q j e) := by
  funext i j
  simp only [factorProduct, firstXTargetU, sub_mul, firstCoupling, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Thus the actual first projected matrices satisfy both exact slice identities of the second
  solve. -/
theorem opening_slice_coordinates {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage
      (frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s)))) :
    ∃ Q : Fin n → Fin r → ℝ,
      tensorContraction (inputTensor w) (initialG s) =
        factorProduct (frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s))
          Q ∧
      tensorContraction (inputTensor w) (initialU s) =
        (fun i j => frameFit (tensorContraction (inputTensor w) (initialG s)) (initialFrame s)
          i (firstIndex r hr) * Q j (firstIndex r hr) +
          factorProduct (firstXTargetU (tensorContraction (inputTensor w) (initialG s))
            (tensorContraction (inputTensor w) (initialU s)) (initialFrame s) (firstIndex r hr)) Q
              i j) ∧
      ∀ v : Fin n → ℝ,
        factorProduct (frameFit (tensorContraction (inputTensor w) v) (initialFrame s)) Q =
          tensorContraction (inputTensor w) v := by
  obtain ⟨Q, hQ⟩ := opening_common_right_factor s w hP
  refine ⟨Q, (hQ (initialG s)).symm, ?_, hQ⟩
  funext i j
  have hp := congrFun (congrFun (firstXTargetU_product
    (fun i j => tensorContraction (inputTensor w) (initialG s) i j)
    (fun i j => tensorContraction (inputTensor w) (initialU s) i j)
    (initialFrame s) Q (firstIndex r hr)) i) j
  have he := congrFun (congrFun (hQ (initialU s)) i) j
  linarith only [he, hp]

end Proof
