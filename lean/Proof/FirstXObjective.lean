/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstXState

/-!
# The full objective of the first scheduled X update

Section 2's two-slice objective is exactly the actual full-width tensor loss, plus the
orthogonal remainder of the input. Every unselected slot remains at its stored value.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- The full fitted tensor in the first block has exactly the prescribed g and u slices. -/
theorem fitted_firstXState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    fitted (firstXState hr s X U v) =
      (fun i j t => factorProduct X (initialFrame s) i j * initialG s t +
        factorProduct (firstXCoefficients (firstIndex r hr) X U v)
          (augmentFrame (initialFrame s) (initialExtra s)) i j * initialU s t) := by
  funext i j t
  unfold fitted
  rw [sum_slot_groups r hr, firstXCoefficients_product]
  simp only [firstXState, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    ite_true, ite_false, Equiv.symm_apply_apply, firstXGroups, initial_G_second hr s,
    initial_G_third hr s, initial_U_second hr s, initial_U_third hr s,
    initial_V_second hr s, initial_V_third hr s, zero_mul, Finset.sum_const_zero, add_zero]
  have he : ∀ a : Fin r, a.val = 0 ↔ a = firstIndex r hr := by
    intro a
    change a.val = (firstIndex r hr).val ↔ a = firstIndex r hr
    exact (Fin.ext_iff).symm
  simp_rw [he]
  simp only [initialFrame, initialExtra, initialG, initialU, factorProduct, mul_add,
    mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul]
  ring

/-- Matrix frame loss is the Frobenius loss of its actual tensor-slice product. -/
theorem frameLoss_factorProduct {n r : ℕ} (G : PlaneMatrix n)
    (F X : Fin n → Fin r → ℝ) :
    frameLoss G F X = frobSq (fun i j => G i j - factorProduct X F i j) := by
  unfold frameLoss designLoss frobSq factorProduct designImage
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

/-- No frozen contribution is omitted when applying the first-X matrix minimizer theorem. -/
theorem residual_firstXState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (T : Tensor n) (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hg : vecSq (initialG (n := n) s) = 1) (hu : vecSq (initialU (n := n) s) = 1)
    (hgu : vecDot (initialG (n := n) s) (initialU s) = 0) :
    residual T (firstXState hr s X U v) =
      tensorSq (twoSliceRemainder T (initialG s) (initialU s)) +
        firstXLoss (tensorContraction T (initialG s)) (tensorContraction T (initialU s))
          (initialFrame s) (initialExtra s) (firstIndex r hr) X U v := by
  change tensorSq (fun i j t => T i j t - fitted (firstXState hr s X U v) i j t) = _
  rw [fitted_firstXState]
  have he : (fun i j t => T i j t -
      (factorProduct X (initialFrame s) i j * initialG s t +
        factorProduct (firstXCoefficients (firstIndex r hr) X U v)
          (augmentFrame (initialFrame s) (initialExtra s)) i j * initialU s t)) =
      (fun i j t => T i j t - factorProduct X (initialFrame s) i j * initialG s t -
        factorProduct (firstXCoefficients (firstIndex r hr) X U v)
          (augmentFrame (initialFrame s) (initialExtra s)) i j * initialU s t) := by
    funext i j t
    ring
  rw [he, tensor_two_slice_loss _ _ _ _ _ hg hu hgu]
  unfold firstXLoss
  have hG := frameLoss_factorProduct
    (fun i j => tensorContraction T (initialG s) i j) (initialFrame s) X
  have hH := frameLoss_factorProduct
    (fun i j => tensorContraction T (initialU s) i j)
    (augmentFrame (initialFrame s) (initialExtra s))
    (firstXCoefficients (firstIndex r hr) X U v)
  linarith only [hG, hH]

end Proof
