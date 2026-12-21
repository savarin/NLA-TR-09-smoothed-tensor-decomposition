/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RectangularRanks
public import Proof.PrincipalDiagonalGeneric

/-!
# Full-rank projected principal pencil products

The opening rank supplies full-rank A and the invertible frame coordinate matrix. A nonzero
C pencil therefore gives a full-rank projected product and forces both principal factor ranks.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def tensorPencil {n r : ℕ} (s : Signs r) (T : Tensor n) (t : ℝ) : PlaneMatrix n :=
  fun i j => tensorContraction T (initialG s) i j + t * tensorContraction T (initialH s) i j

theorem signalSlice_linear {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (d e : Fin r → ℝ) (t : ℝ) :
    (fun i j => signalSlice A B d i j + t * signalSlice A B e i j) =
      (fun i j => signalSlice A B (fun a => d a + t * e a) i j) := by
  funext i j
  simp only [signalSlice_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem frameFit_signalSlice {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ)
    (F : Fin n → Fin r → ℝ) (d : Fin r → ℝ) :
    frameFit (fun i j => signalSlice A B d i j) F =
      fun i a => ((A * Matrix.diagonal d) * (B.transpose * Matrix.of F)) i a := by
  have he := frameFit_eq_mul (fun i j => signalSlice A B d i j) F
  change frameFit (fun i j => signalSlice A B d i j) F =
    (fun i a => (signalSlice A B d * Matrix.of F) i a) at he
  exact he.trans (by funext i a; simp only [signalSlice, Matrix.mul_assoc])

theorem tensorPencil_frame_factorization {n r : ℕ} (s : Signs r) (w : Draw n r) (t : ℝ) :
    frameFit (tensorPencil s (inputTensor w) t) (initialFrame s) =
      fun i a => ((drawMatrix w 0 * Matrix.diagonal
        (fun l => contractionWeights (drawMatrix w 2) (initialG s) l +
          t * contractionWeights (drawMatrix w 2) (initialH s) l)) *
            ((drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s))) i a := by
  unfold tensorPencil
  rw [inputTensor_contraction, inputTensor_contraction, signalSlice_linear]
  exact frameFit_signalSlice _ _ _ _

/-- The source opening basis alone forces the hidden input A and frame coordinate ranks. -/
theorem opening_input_ranks {n r : ℕ} (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage (openingP s (inputTensor w)))) :
    Function.Injective (designImage (fun i a => w (0, i, a))) ∧
      IsUnit ((drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s)) := by
  let A := drawMatrix w 0
  let D := Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s))
  let S := (drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s)
  have he : openingP s (inputTensor w) = fun i a => ((A * D) * S) i a := by
    unfold openingP
    rw [inputTensor_contraction]
    exact frameFit_signalSlice _ _ _ _
  have hprod : Function.Injective (designImage (fun i a => ((A * D) * S) i a)) := by
    rw [← he]
    exact hP
  have hS := Matrix.mulVec_injective_iff_isUnit.mp (square_right_factor_injective (A * D) S hprod)
  have hA : Function.Injective (designImage (fun i a => A i a)) := by
    apply left_factor_injective A (D * S)
    simpa only [Matrix.mul_assoc] using hprod
  exact ⟨hA, hS⟩

/-- Every nonvanishing C pencil has a full-rank projected signal product. -/
theorem tensorPencil_frame_injective {n r : ℕ} (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage (openingP s (inputTensor w)))) (t : ℝ)
    (ht : ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a +
      t * contractionWeights (drawMatrix w 2) (initialH s) a ≠ 0) :
    Function.Injective (designImage (frameFit (tensorPencil s (inputTensor w) t)
      (initialFrame s))) := by
  obtain ⟨hA, hS⟩ := opening_input_ranks s w hP
  have hD := diagonal_isUnit_of_ne_zero _ ht
  rw [tensorPencil_frame_factorization]
  have he := right_product_injective (drawMatrix w 0)
    (Matrix.diagonal (fun a => contractionWeights (drawMatrix w 2) (initialG s) a +
      t * contractionWeights (drawMatrix w 2) (initialH s) a) *
        ((drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s))) hA (hD.mul hS)
  simpa only [Matrix.mul_assoc] using he

/-- Thus either mode's principal frozen factor has full rank whenever its pencil product does. -/
theorem principal_factors_rank_of_pencil {n r : ℕ} (s : Signs r) (w : Draw n r)
    (hP : Function.Injective (designImage (openingP s (inputTensor w)))) (t : ℝ)
    (ht : ∀ a, contractionWeights (drawMatrix w 2) (initialG s) a +
      t * contractionWeights (drawMatrix w 2) (initialH s) a ≠ 0)
    (X Y : Fin n → Fin r → ℝ) (hprod : factorProduct X Y = tensorPencil s (inputTensor w) t) :
    Function.Injective (designImage X) ∧ Function.Injective (designImage Y) := by
  apply factorProduct_ranks_of_frameFit X Y (initialFrame s)
  rw [hprod]
  exact tensorPencil_frame_injective s w hP t ht

end Proof
