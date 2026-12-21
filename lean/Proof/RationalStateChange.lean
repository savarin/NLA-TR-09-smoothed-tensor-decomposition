/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalBlockUpdate

/-!
# A rational nonzero test for changing the complete stored factor array
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def rationalStateChange {ι : Type} {n k : ℕ}
    (p q : Fin 3 → Fin n → Fin k → RationalExpr ι) : RationalExpr ι :=
  RationalExpr.sumFinite (fun a : Fin 3 × Fin n × Fin k =>
    .mul (.sub (q a.1 a.2.1 a.2.2) (p a.1 a.2.1 a.2.2))
      (.sub (q a.1 a.2.1 a.2.2) (p a.1 a.2.1 a.2.2)))

theorem rationalStateChange_valid {ι : Type} {n k : ℕ}
    (p q : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hp : ∀ m i l, (p m i l).ValidAt x) (hq : ∀ m i l, (q m i l).ValidAt x) :
    (rationalStateChange p q).ValidAt x := by
  exact RationalExpr.valid_sumFinite _ x (fun a =>
    ⟨⟨hq _ _ _, hp _ _ _⟩, ⟨hq _ _ _, hp _ _ _⟩⟩)

theorem rationalStateChange_nonzero_iff {ι : Type} {n k : ℕ}
    (p q : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) :
    (rationalStateChange p q).eval x ≠ 0 ↔ rationalFactorsEval q x ≠ rationalFactorsEval p x := by
  have he : (rationalStateChange p q).eval x =
      ∑ a : Fin 3 × Fin n × Fin k, ((q a.1 a.2.1 a.2.2).eval x -
        (p a.1 a.2.1 a.2.2).eval x) ^ 2 := by
    simp only [rationalStateChange, RationalExpr.eval_sumFinite, RationalExpr.eval, pow_two]
  rw [he]
  constructor
  · intro hn hqp
    apply hn
    have hpoint : ∀ a : Fin 3 × Fin n × Fin k,
        (q a.1 a.2.1 a.2.2).eval x = (p a.1 a.2.1 a.2.2).eval x := by
      intro a
      exact congrFun (congrFun (congrFun hqp a.1) a.2.1) a.2.2
    simp only [hpoint, sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  · intro hqp hz
    apply hqp
    funext m i l
    have hs := Finset.single_le_sum
      (fun a _ => sq_nonneg ((q a.1 a.2.1 a.2.2).eval x - (p a.1 a.2.1 a.2.2).eval x))
      (Finset.mem_univ (m, i, l))
    rw [hz] at hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

end Proof
