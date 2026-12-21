/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryAttainableActual

/-!
# Frozen factors and base residuals across auxiliary visits

Changing a selected first or second factor preserves every third factor. Adding back the
new selected matrix product gives exactly the same base tensor for the following visit.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem selectedMode_replace_other {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ)
    (m : Fin 3) (hm : m ≠ b.mode) :
    selectedMode b (replaceSelected b p E X) E m = selectedMode b p E m := by
  funext i a
  simp only [selectedMode, replaceSelected, ite_eq_right hm]

theorem replaceSelected_preserves_third {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ)
    (hm : b.mode ≠ 2) :
    (replaceSelected b p E X) 2 = p 2 := by
  funext i l
  simp only [replaceSelected, ite_eq_right (Ne.symm hm)]

/-- A mode change in the H block's specification leaves its selected physical indices unchanged. -/
theorem auxiliary_selectedMode_eq {n r : ℕ} (hr : 2 ≤ r) (a : Fin 6)
    (m m' mode : Fin 3) (p : Factors n (width r)) :
    selectedMode (auxiliaryBlock r m a) p (auxiliarySlotEquiv r hr m a) mode =
      selectedMode (auxiliaryBlock r m' a) p (auxiliarySlotEquiv r hr m' a) mode := by
  rfl

/-- The following Y solve reads exactly the X matrix installed in the preceding H solve. -/
theorem auxiliary_after_x_selected {n r : ℕ} (hr : 2 ≤ r) (a : Fin 6)
    (p : Factors n (width r)) (X : Fin n → Fin r → ℝ) :
    selectedMode (auxiliaryBlock r 1 a)
      (replaceSelected (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) X)
      (auxiliarySlotEquiv r hr 1 a) 0 = X := by
  change selectedFactor (auxiliaryBlock r 0 a)
    (replaceSelected (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) X)
      (auxiliarySlotEquiv r hr 0 a) = X
  exact selectedFactor_replace _ _ _ _

/-- Replacing X preserves the base residual obtained by adding the group's old product back. -/
theorem selected_plane_base_preserved_x {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ)
    (hm : b.mode = 0) (z : Fin n → ℝ) (hz : ∀ a t, p 2 t (E a).val = z t)
    (i j t : Fin n) :
    T i j t - fitted (replaceSelected b p E X) i j t +
      factorProduct (selectedFactor b (replaceSelected b p E X) E)
        (selectedMode b (replaceSelected b p E X) E 1) i j * z t =
      T i j t - fitted p i j t +
        factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j * z t := by
  have hm1 : (1 : Fin 3) ≠ b.mode := by rw [hm]; decide
  rw [selectedFactor_replace, selectedMode_replace_other _ _ _ _ _ hm1,
    fitted_replaceSelected_x b p E X hm z hz, factorProduct_sub_left]
  ring

theorem selected_plane_base_preserved_y {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (Y : Fin n → Fin d → ℝ)
    (hm : b.mode = 1) (z : Fin n → ℝ) (hz : ∀ a t, p 2 t (E a).val = z t)
    (i j t : Fin n) :
    T i j t - fitted (replaceSelected b p E Y) i j t +
      factorProduct (selectedMode b (replaceSelected b p E Y) E 0)
        (selectedFactor b (replaceSelected b p E Y) E) i j * z t =
      T i j t - fitted p i j t +
        factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j * z t := by
  have hm0 : (0 : Fin 3) ≠ b.mode := by rw [hm]; decide
  rw [selectedFactor_replace, selectedMode_replace_other _ _ _ _ _ hm0,
    fitted_replaceSelected_y b p E Y hm z hz, factorProduct_sub_right]
  ring

end Proof
