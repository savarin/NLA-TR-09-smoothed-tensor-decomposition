/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RunCorrectness

/-!
# Affine block coordinates

Free-column increments describe exactly the admissible block. With the other two factors
frozen, the full tensor changes by the corresponding linear design image.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def incrementFactors {n k : ℕ} (b : Block k) (p : Factors n k)
    (delta : Fin n → Fin k → ℝ) : Factors n k :=
  fun m i l => if m = b.mode then p m i l + delta i l else p m i l

def blockImage {n k : ℕ} (b : Block k) (p : Factors n k)
    (delta : Fin n → Fin k → ℝ) : Tensor n := fun i j t =>
  if b.mode = 0 then ∑ l, delta i l * p 1 j l * p 2 t l
  else if b.mode = 1 then ∑ l, p 0 i l * delta j l * p 2 t l
  else ∑ l, p 0 i l * p 1 j l * delta t l

/-- Vanishing outside the selected columns is precisely the admissibility condition. -/
theorem incrementFactors_admissible {n k : ℕ} (b : Block k) (p : Factors n k)
    (delta : Fin n → Fin k → ℝ)
    (hz : ∀ i l, l ∉ b.columns → delta i l = 0) :
    admissible b p (incrementFactors b p delta) := by
  intro m i l h
  unfold incrementFactors
  by_cases hm : m = b.mode
  · rw [ite_eq_left hm, hz i l (h.resolve_left (fun hne => hne hm))]
    exact add_zero _
  · rw [ite_eq_right hm]

/-- Every admissible factor array is obtained from its selected-mode increments. -/
theorem incrementFactors_of_admissible {n k : ℕ} (b : Block k) (p q : Factors n k)
    (hq : admissible b p q) :
    incrementFactors b p (fun i l => q b.mode i l - p b.mode i l) = q := by
  funext m i l
  unfold incrementFactors
  by_cases hm : m = b.mode
  · subst m
    rw [ite_eq_left rfl]
    ring
  · rw [ite_eq_right hm]
    exact (hq m i l (Or.inl hm)).symm

theorem admissible_increment_zero {n k : ℕ} (b : Block k) (p q : Factors n k)
    (hq : admissible b p q) (i : Fin n) (l : Fin k) (hl : l ∉ b.columns) :
    q b.mode i l - p b.mode i l = 0 := by
  rw [hq b.mode i l (Or.inr hl), sub_self]

/-- The full fitted tensor, including frozen slots, is affine in a single selected factor. -/
theorem fitted_incrementFactors {n k : ℕ} (b : Block k) (p : Factors n k)
    (delta : Fin n → Fin k → ℝ) (i j t : Fin n) :
    fitted (incrementFactors b p delta) i j t = fitted p i j t + blockImage b p delta i j t := by
  rcases b with ⟨m, cols⟩
  fin_cases m <;>
    simp [fitted, incrementFactors, blockImage, Fin.ext_iff,
      add_mul, mul_add, Finset.sum_add_distrib]

/-- The objective after a block change is the full-current-error least-squares objective. -/
theorem residual_incrementFactors {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (delta : Fin n → Fin k → ℝ) :
    residual T (incrementFactors b p delta) =
      ∑ i, ∑ j, ∑ t, (T i j t - fitted p i j t - blockImage b p delta i j t) ^ 2 := by
  unfold residual
  simp only [fitted_incrementFactors, sub_add_eq_sub_sub]

end Proof
