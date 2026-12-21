/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstYRecovery

/-!
# Replacing actual selected columns

A selected-column equivalence gives free matrix coordinates for every competitor. The
replacement keeps every other scalar entry frozen, and its full fitted tensor is affine.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def selectedFactor {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) : Fin n → Fin d → ℝ :=
  fun i a => p b.mode i (E a).val

def replaceSelected {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ) : Factors n k :=
  fun m i l => if m = b.mode then
    if hl : l ∈ b.columns then X i (E.symm ⟨l, hl⟩) else p m i l
    else p m i l

/-- Reading the replaced columns returns precisely the free matrix coordinates. -/
theorem selectedFactor_replace {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ) :
    selectedFactor b (replaceSelected b p E X) E = X := by
  funext i a
  simp only [selectedFactor, replaceSelected, ite_true, dite_eq_left (E a).property]
  change X i (E.symm (E a)) = X i a
  rw [Equiv.symm_apply_apply]

theorem replaceSelected_admissible {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ) :
    admissible b p (replaceSelected b p E X) := by
  intro m i l ho
  by_cases hm : m = b.mode
  · have hl := ho.resolve_left (fun h => h hm)
    simp only [replaceSelected, ite_eq_left hm, dite_eq_right hl]
  · simp only [replaceSelected, ite_eq_right hm]

/-- No admissible competitor is excluded by the selected matrix coordinates. -/
theorem replaceSelected_reconstruct {n k d : ℕ} (b : Block k) (p q : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (hq : admissible b p q) :
    replaceSelected b p E (selectedFactor b q E) = q := by
  funext m i l
  by_cases hm : m = b.mode
  · subst m
    by_cases hl : l ∈ b.columns
    · simp only [replaceSelected, ite_true, dite_eq_left hl, selectedFactor, Equiv.apply_symm_apply]
    · simp only [replaceSelected, ite_true, dite_eq_right hl]
      exact (hq b.mode i l (Or.inr hl)).symm
  · simp only [replaceSelected, ite_eq_right hm]
    exact (hq m i l (Or.inl hm)).symm

theorem replaceSelected_self {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) :
    replaceSelected b p E (selectedFactor b p E) = p := by
  apply replaceSelected_reconstruct
  intro m i l ho
  rfl

theorem replaceSelected_injective {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) : Function.Injective (replaceSelected b p E) := by
  intro X Y h
  have he := congrArg (fun q => selectedFactor b q E) h
  simpa only [selectedFactor_replace] using he

def selectedDelta {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ) : Fin n → Fin k → ℝ :=
  fun i l => if hl : l ∈ b.columns then X i (E.symm ⟨l, hl⟩) - p b.mode i l else 0

theorem replaceSelected_eq_increment {n k d : ℕ} (b : Block k) (p : Factors n k)
    (E : Fin d ≃ {l // l ∈ b.columns}) (X : Fin n → Fin d → ℝ) :
    replaceSelected b p E X = incrementFactors b p (selectedDelta b p E X) := by
  funext m i l
  by_cases hm : m = b.mode
  · subst m
    by_cases hl : l ∈ b.columns
    · simp only [replaceSelected, incrementFactors, ite_true, selectedDelta, dite_eq_left hl]
      ring
    · simp only [replaceSelected, incrementFactors, ite_true, selectedDelta, dite_eq_right hl,
        add_zero]
  · simp only [replaceSelected, incrementFactors, ite_eq_right hm]

/-- Reindex a finite selected-column sum by its exact matrix-column equivalence. -/
theorem sum_selected_reindex {k d : ℕ} (cols : Finset (Fin k))
    (E : Fin d ≃ {l // l ∈ cols}) (f : Fin k → ℝ) :
    (∑ l, if l ∈ cols then f l else 0) = ∑ a, f (E a).val := by
  rw [E.sum_comp (fun l => f l.val)]
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun l => l ∈ cols) = cols := by
    ext l
    simp
  rw [hs]
  exact Finset.sum_subtype cols (fun _ => Iff.rfl) f

end Proof
