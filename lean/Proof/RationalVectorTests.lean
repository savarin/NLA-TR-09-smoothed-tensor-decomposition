/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalStrictPath

/-!
# Rational square tests detect nonzero stored vectors
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rationalVectorEval {ι : Type} {n : ℕ} (v : Fin n → RationalExpr ι) (x : ι → ℝ) :
    Fin n → ℝ := fun i => (v i).eval x

def rationalVectorSq {ι : Type} {n : ℕ} (v : Fin n → RationalExpr ι) : RationalExpr ι :=
  RationalExpr.sumFinite (fun i => .mul (v i) (v i))

theorem rationalVectorSq_valid {ι : Type} {n : ℕ} (v : Fin n → RationalExpr ι)
    (x : ι → ℝ) (hv : ∀ i, (v i).ValidAt x) : (rationalVectorSq v).ValidAt x := by
  exact RationalExpr.valid_sumFinite _ x (fun i => ⟨hv i, hv i⟩)

theorem rationalVectorSq_nonzero_iff {ι : Type} {n : ℕ} (v : Fin n → RationalExpr ι)
    (x : ι → ℝ) : (rationalVectorSq v).eval x ≠ 0 ↔ rationalVectorEval v x ≠ 0 := by
  have he : (rationalVectorSq v).eval x = ∑ i, ((v i).eval x) ^ 2 := by
    simp only [rationalVectorSq, RationalExpr.eval_sumFinite, RationalExpr.eval, pow_two]
  rw [he]
  constructor
  · intro hn hz
    apply hn
    have hpoint : ∀ i, (v i).eval x = 0 := fun i => congrFun hz i
    simp only [hpoint, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  · intro hv hz
    apply hv
    funext i
    have hs := Finset.single_le_sum (fun j _ => sq_nonneg ((v j).eval x))
      (Finset.mem_univ i)
    rw [hz] at hs
    exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

theorem RationalStrictRegular.final_valid {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (h : RationalStrictRegular T bs p x) :
    ∀ m i l, (rationalPathFinal T bs p m i l).ValidAt x := by
  induction bs generalizing p with
  | nil => exact h
  | cons b bs ih => exact ih _ h.2.2.2

end Proof
