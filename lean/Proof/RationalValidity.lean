/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalExpressions

/-!
# A nonzero compiled denominator certifies every nested division
-/

@[expose] public section

noncomputable section

namespace Proof

def RationalExpr.ValidAt {ι : Type} (x : ι → ℝ) : RationalExpr ι → Prop
  | .const _ => True
  | .var _ => True
  | .add a b => a.ValidAt x ∧ b.ValidAt x
  | .sub a b => a.ValidAt x ∧ b.ValidAt x
  | .mul a b => a.ValidAt x ∧ b.ValidAt x
  | .div a b => a.ValidAt x ∧ b.ValidAt x ∧ b.eval x ≠ 0

theorem RationalExpr.valid_iff_denominator_ne_zero {ι : Type} (e : RationalExpr ι) (x : ι → ℝ) :
    e.ValidAt x ↔ MvPolynomial.eval x e.denominator ≠ 0 := by
  induction e with
  | const c => simp [ValidAt, denominator, compile]
  | var i => simp [ValidAt, denominator, compile]
  | add a b iha ihb =>
      change (a.ValidAt x ∧ b.ValidAt x) ↔
        MvPolynomial.eval x (a.denominator * b.denominator) ≠ 0
      rw [map_mul, mul_ne_zero_iff, ← iha, ← ihb]
  | sub a b iha ihb =>
      change (a.ValidAt x ∧ b.ValidAt x) ↔
        MvPolynomial.eval x (a.denominator * b.denominator) ≠ 0
      rw [map_mul, mul_ne_zero_iff, ← iha, ← ihb]
  | mul a b iha ihb =>
      change (a.ValidAt x ∧ b.ValidAt x) ↔
        MvPolynomial.eval x (a.denominator * b.denominator) ≠ 0
      rw [map_mul, mul_ne_zero_iff, ← iha, ← ihb]
  | div a b iha ihb =>
      change (a.ValidAt x ∧ b.ValidAt x ∧ b.eval x ≠ 0) ↔
        MvPolynomial.eval x (a.denominator * b.numerator * b.denominator) ≠ 0
      rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff]
      constructor
      · rintro ⟨ha, hb, hb0⟩
        have hDa := iha.mp ha
        have hDb := ihb.mp hb
        have hNb : MvPolynomial.eval x b.numerator ≠ 0 := by
          rw [b.compile_sound x hDb]
          exact mul_ne_zero hb0 hDb
        exact ⟨⟨hDa, hNb⟩, hDb⟩
      · rintro ⟨⟨hDa, hNb⟩, hDb⟩
        refine ⟨iha.mpr hDa, ihb.mpr hDb, ?_⟩
        intro hb0
        apply hNb
        rw [b.compile_sound x hDb, hb0, zero_mul]

theorem RationalExpr.eval_eq_fraction {ι : Type} (e : RationalExpr ι) (x : ι → ℝ)
    (hvalid : e.ValidAt x) :
    e.eval x = MvPolynomial.eval x e.numerator / MvPolynomial.eval x e.denominator := by
  have hd := (e.valid_iff_denominator_ne_zero x).mp hvalid
  apply (eq_div_iff hd).mpr
  exact (e.compile_sound x hd).symm

end Proof
