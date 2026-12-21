/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstCyclePrelude
public import Proof.FinalRecordedBlock

/-!
# The final plane invariant supplies the exact final-block residual hypotheses

Every third-mode slice lies in the diagonal signal space, and a positive plane multiplier
with full-rank h contraction guarantees positive residual before the last solve.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def signalSliceLinearMap {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ) :
    (Fin r → ℝ) →ₗ[ℝ] PlaneMatrix n where
  toFun d := fun i j => signalSlice A B d i j
  map_add' d e := by
    funext i j
    simp only [signalSlice_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c d := by
    funext i j
    simp only [signalSlice_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem inputTensor_slice {n r : ℕ} (w : Draw n r) (t : Fin n) :
    (fun i j => inputTensor w i j t) =
      (signalSlice (drawMatrix w 0) (drawMatrix w 1) (fun a => w (2, t, a)) : PlaneMatrix n) := by
  funext i j
  simp only [inputTensor, signalSlice_apply, drawMatrix, Matrix.of_apply]

/-- The complete frozen remainder plus the final h plane is a diagonal signal slice. -/
theorem plane_remainder_signal_slices {n r : ℕ} (s : Signs r) (w : Draw n r) (theta : ℝ)
    (t : Fin n) :
    ∃ d : Fin r → ℝ,
      (fun i j => threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s)
        i j t + theta * tensorContraction (inputTensor w) (initialH s) i j * initialH s t) =
          signalSlice (drawMatrix w 0) (drawMatrix w 1) d := by
  let L := signalSliceLinearMap (drawMatrix w 0) (drawMatrix w 1)
  let cg := contractionWeights (drawMatrix w 2) (initialG s)
  let ch := contractionWeights (drawMatrix w 2) (initialH s)
  let cu := contractionWeights (drawMatrix w 2) (initialU s)
  let ct := fun a => w (2, t, a)
  let d := ct - initialG s t • cg - initialU s t • cu +
    ((theta - 1) * initialH s t) • ch
  have hct : L ct = (fun i j => inputTensor w i j t) := (inputTensor_slice w t).symm
  have hcg : L cg = (fun i j => tensorContraction (inputTensor w) (initialG s) i j) :=
    (inputTensor_contraction w (initialG s)).symm
  have hch : L ch = (fun i j => tensorContraction (inputTensor w) (initialH s) i j) :=
    (inputTensor_contraction w (initialH s)).symm
  have hcu : L cu = (fun i j => tensorContraction (inputTensor w) (initialU s) i j) :=
    (inputTensor_contraction w (initialU s)).symm
  refine ⟨d, ?_⟩
  change _ = L d
  dsimp only [d]
  rw [map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hct, hcg, hcu, hch]
  funext i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  unfold threeSliceRemainder twoSliceRemainder
  ring

theorem tensorSq_nonneg {n : ℕ} (R : Tensor n) : 0 ≤ tensorSq R := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun t _ => sq_nonneg (R i j t))))

/-- The same full residual invariant proves that the runner must attempt the last solve. -/
theorem plane_remainder_residual_positive {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) (h : OpeningCertificate hr s T)
    (p : Factors n (width r)) (theta : ℝ) (htheta : 0 < theta)
    (herror : ∀ i j t, T i j t - fitted p i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        theta * tensorContraction T (initialH s) i j * initialH s t) : 0 < residual T p := by
  let R := threeSliceRemainder T (initialG s) (initialH s) (initialU s)
  let M := fun i j => tensorContraction T (initialH s) i j
  have hg := initialG_unit (by omega : 0 < n) s
  have hh := initialH_unit (by omega : 1 < n) s
  have hgh := initialG_H_orthogonal (by omega : 1 < n) s
  have hRg := threeSliceRemainder_g T (initialG s) (initialH s) (initialU s) hg
    (initialG_U_orthogonal (by omega) s) hgh
  have hRh := threeSliceRemainder_h T (initialG s) (initialH s) (initialU s) hh hgh
    (initialH_U_orthogonal (by omega) s)
  have he : (fun i j t => T i j t - fitted p i j t) =
      planeTensor R (initialG s) (initialH s) 0 (fun i j => theta * M i j) := by
    funext i j t
    rw [herror]
    simp only [planeTensor, Pi.zero_apply, zero_mul, add_zero]
    rfl
  have hnrm := tensor_plane_norm R (initialG s) (initialH s) 0
    (fun i j => theta * M i j) hg hh hgh hRg hRh
  have h0 : frobSq (0 : PlaneMatrix n) = 0 := (frobSq_eq_zero_iff _).mpr rfl
  rw [frobSq_scale, h0, add_zero] at hnrm
  have hp : 0 < theta ^ 2 * frobSq M :=
    mul_pos (sq_pos_of_pos htheta) (frobSq_pos M (h.h_matrix_ne_zero hr s T))
  have hc := tensorSq_nonneg R
  change 0 < tensorSq (fun i j t => T i j t - fitted p i j t)
  rw [he, hnrm]
  linarith only [hp, hc]

end Proof
