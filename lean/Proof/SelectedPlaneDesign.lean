/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliarySlots

/-!
# Full design rank of a one-plane auxiliary block

A nonzero shared third factor and an injective frozen matrix force all selected entries.
This proves the frozen design specification used by the actual counted solver.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem selected_plane_design_x {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 0) (z : Fin n → ℝ)
    (hz : ∀ a t, p 2 t (E a).val = z t) (hne : ∃ t, z t ≠ 0)
    (hY : Function.Injective (designImage (selectedMode b p E 1))) :
    designInjective b p := by
  apply designInjective_of_selected_fit b p E
  intro X X' hfit
  obtain ⟨t, ht⟩ := hne
  have hprod : factorProduct X (selectedMode b p E 1) =
      factorProduct X' (selectedMode b p E 1) := by
    funext i j
    have he := congrFun (congrFun (congrFun hfit i) j) t
    change fitted (replaceSelected b p E X) i j t =
      fitted (replaceSelected b p E X') i j t at he
    rw [fitted_replaceSelected_x b p E X hm z hz,
      fitted_replaceSelected_x b p E X' hm z hz,
      factorProduct_sub_left, factorProduct_sub_left] at he
    have hh : (factorProduct X (selectedMode b p E 1) i j -
        factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j) * z t =
        (factorProduct X' (selectedMode b p E 1) i j -
          factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j) * z t := by
      linarith only [he]
    have hc := mul_right_cancel₀ ht hh
    linarith only [hc]
  exact factorProduct_left_injective _ hY hprod

theorem selected_plane_design_y {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 1) (z : Fin n → ℝ)
    (hz : ∀ a t, p 2 t (E a).val = z t) (hne : ∃ t, z t ≠ 0)
    (hX : Function.Injective (designImage (selectedMode b p E 0))) :
    designInjective b p := by
  apply designInjective_of_selected_fit b p E
  intro Y Y' hfit
  obtain ⟨t, ht⟩ := hne
  have hprod : factorProduct (selectedMode b p E 0) Y =
      factorProduct (selectedMode b p E 0) Y' := by
    funext i j
    have he := congrFun (congrFun (congrFun hfit i) j) t
    change fitted (replaceSelected b p E Y) i j t =
      fitted (replaceSelected b p E Y') i j t at he
    rw [fitted_replaceSelected_y b p E Y hm z hz,
      fitted_replaceSelected_y b p E Y' hm z hz,
      factorProduct_sub_right, factorProduct_sub_right] at he
    have hh : (factorProduct (selectedMode b p E 0) Y i j -
        factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j) * z t =
        (factorProduct (selectedMode b p E 0) Y' i j -
          factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j) * z t := by
      linarith only [he]
    have hc := mul_right_cancel₀ ht hh
    linarith only [hc]
  exact factorProduct_right_injective _ hX hprod

end Proof
