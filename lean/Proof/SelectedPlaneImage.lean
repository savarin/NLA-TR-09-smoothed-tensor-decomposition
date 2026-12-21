/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedReplacement

/-!
# Full tensor changes for one auxiliary group

If all selected third factors equal z, the first- or second-mode block image is a matrix
product tensor z. The identity comes from the entire stored array, including every frozen slot.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def selectedMode {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (m : Fin 3) : Fin n → Fin d → ℝ :=
  fun i a => p m i (E a).val

theorem sum_selectedDelta {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ)
    (i : Fin n) (f : Fin k → ℝ) :
    (∑ l, selectedDelta b p E X i l * f l) =
      ∑ a, selectedDelta b p E X i (E a).val * f (E a).val := by
  calc
    _ = ∑ l, if l ∈ b.columns then selectedDelta b p E X i l * f l else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l ∈ b.columns
      · simp only [ite_eq_left hl]
      · simp only [selectedDelta, dite_eq_right hl, zero_mul, ite_eq_right hl]
    _ = _ := sum_selected_reindex b.columns E _

/-- The actual selected-coordinate image for an X block is its matrix product tensor z. -/
theorem selected_plane_image_x {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ)
    (hm : b.mode = 0) (z : Fin n → ℝ)
    (hz : ∀ a t, p 2 t (E a).val = z t) (i j t : Fin n) :
    blockImage b p (selectedDelta b p E X) i j t =
      factorProduct (fun i a => X i a - selectedFactor b p E i a)
        (selectedMode b p E 1) i j * z t := by
  simp only [blockImage, ite_eq_left hm]
  have he : (∑ l, selectedDelta b p E X i l * p 1 j l * p 2 t l) =
      ∑ a, selectedDelta b p E X i (E a).val * p 1 j (E a).val * p 2 t (E a).val := by
    simpa only [mul_assoc] using sum_selectedDelta b p E X i (fun l => p 1 j l * p 2 t l)
  rw [he]
  unfold factorProduct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [selectedDelta, dite_eq_left (E a).property, selectedFactor, selectedMode, hm, hz]
  have ha : (⟨(E a).val, (E a).property⟩ : {l // l ∈ b.columns}) = E a := Subtype.ext rfl
  rw [ha, Equiv.symm_apply_apply]

/-- The actual selected-coordinate image for a Y block is its matrix product tensor z. -/
theorem selected_plane_image_y {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (Y : Fin n → Fin d → ℝ)
    (hm : b.mode = 1) (z : Fin n → ℝ)
    (hz : ∀ a t, p 2 t (E a).val = z t) (i j t : Fin n) :
    blockImage b p (selectedDelta b p E Y) i j t =
      factorProduct (selectedMode b p E 0)
        (fun j a => Y j a - selectedFactor b p E j a) i j * z t := by
  have hm0 : b.mode ≠ 0 := by rw [hm]; decide
  simp only [blockImage, ite_eq_right hm0, ite_eq_left hm]
  have he : (∑ l, p 0 i l * selectedDelta b p E Y j l * p 2 t l) =
      ∑ a, p 0 i (E a).val * selectedDelta b p E Y j (E a).val * p 2 t (E a).val := by
    have hh := sum_selectedDelta b p E Y j (fun l => p 0 i l * p 2 t l)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hh
  rw [he]
  unfold factorProduct
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [selectedDelta, dite_eq_left (E a).property, selectedFactor, selectedMode, hm, hz]
  have ha : (⟨(E a).val, (E a).property⟩ : {l // l ∈ b.columns}) = E a := Subtype.ext rfl
  rw [ha, Equiv.symm_apply_apply]

/-- Full fitted values after replacing selected X columns, with all other groups retained. -/
theorem fitted_replaceSelected_x {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ)
    (hm : b.mode = 0) (z : Fin n → ℝ)
    (hz : ∀ a t, p 2 t (E a).val = z t) (i j t : Fin n) :
    fitted (replaceSelected b p E X) i j t = fitted p i j t +
      factorProduct (fun i a => X i a - selectedFactor b p E i a)
        (selectedMode b p E 1) i j * z t := by
  rw [replaceSelected_eq_increment, fitted_incrementFactors,
    selected_plane_image_x b p E X hm z hz]

theorem fitted_replaceSelected_y {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (Y : Fin n → Fin d → ℝ)
    (hm : b.mode = 1) (z : Fin n → ℝ)
    (hz : ∀ a t, p 2 t (E a).val = z t) (i j t : Fin n) :
    fitted (replaceSelected b p E Y) i j t = fitted p i j t +
      factorProduct (selectedMode b p E 0)
        (fun j a => Y j a - selectedFactor b p E j a) i j * z t := by
  rw [replaceSelected_eq_increment, fitted_incrementFactors,
    selected_plane_image_y b p E Y hm z hz]

theorem factorProduct_sub_left {n r : ℕ} (X X' Y : Fin n → Fin r → ℝ) :
    factorProduct (fun i a => X i a - X' i a) Y =
      (fun i j => factorProduct X Y i j - factorProduct X' Y i j) := by
  funext i j
  simp only [factorProduct, sub_mul, Finset.sum_sub_distrib]

theorem factorProduct_sub_right {n r : ℕ} (X Y Y' : Fin n → Fin r → ℝ) :
    factorProduct X (fun j a => Y j a - Y' j a) =
      (fun i j => factorProduct X Y i j - factorProduct X Y' i j) := by
  funext i j
  simp only [factorProduct, mul_sub, Finset.sum_sub_distrib]

end Proof
