/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedPlaneImage

/-!
# Transferring a matrix minimizer to the actual block

The coordinate equivalence covers every admissible competitor and all frozen entries.
An exact full-objective identity therefore transfers global minimization and uniqueness.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- An objective identity in all selected coordinates certifies the full block minimizer. -/
theorem replaceSelected_unique_of_loss {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns})
    (X0 : Fin n → Fin d → ℝ) (loss : (Fin n → Fin d → ℝ) → ℝ) (K : ℝ)
    (hobj : ∀ X, residual T (replaceSelected b p E X) = K + loss X)
    (hmin : ∀ X, loss X0 ≤ loss X)
    (hunique : ∀ X, loss X = loss X0 → X = X0) :
    uniqueMinimizer T b p (replaceSelected b p E X0) := by
  have hadm := replaceSelected_admissible b p E X0
  have hminAll : ∀ q, admissible b p q →
      residual T (replaceSelected b p E X0) ≤ residual T q := by
    intro q hq
    let Q := selectedFactor b q E
    have heq : replaceSelected b p E Q = q := replaceSelected_reconstruct b p q E hq
    rw [← heq, hobj, hobj]
    have hh := hmin Q
    linarith only [hh]
  refine ⟨⟨hadm, hminAll⟩, ?_⟩
  intro q hq
  let Q := selectedFactor b q E
  have heq : replaceSelected b p E Q = q := replaceSelected_reconstruct b p q E hq.1
  have hr : residual T q = residual T (replaceSelected b p E X0) :=
    le_antisymm (hq.2 _ hadm) (hminAll q hq.1)
  have hcoords : Q = X0 := by
    apply hunique
    rw [← heq, hobj, hobj] at hr
    exact add_left_cancel hr
  rw [← heq, hcoords]

/-- Fitted-tensor injectivity in the free matrix gives the frozen design specification. -/
theorem designInjective_of_selected_fit {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns})
    (hi : Function.Injective (fun X => fitted (replaceSelected b p E X))) :
    designInjective b p := by
  intro q hq hf
  let Q := selectedFactor b q E
  have heq : replaceSelected b p E Q = q := replaceSelected_reconstruct b p q E hq
  have hfit : fitted (replaceSelected b p E Q) =
      fitted (replaceSelected b p E (selectedFactor b p E)) := by
    rw [heq, replaceSelected_self]
    exact hf
  have hcoords := hi hfit
  rw [← heq, hcoords, replaceSelected_self]

/-- The coordinate loss also measures strict decrease relative to the actual old array. -/
theorem replaceSelected_strict_of_loss {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns})
    (X0 : Fin n → Fin d → ℝ) (loss : (Fin n → Fin d → ℝ) → ℝ) (K : ℝ)
    (hobj : ∀ X, residual T (replaceSelected b p E X) = K + loss X)
    (hstrict : loss X0 < loss (selectedFactor b p E)) :
    residual T (replaceSelected b p E X0) < residual T p := by
  have hold := hobj (selectedFactor b p E)
  rw [replaceSelected_self] at hold
  rw [hobj, hold]
  linarith only [hstrict]

end Proof
