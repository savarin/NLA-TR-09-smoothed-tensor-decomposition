/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PolynomialNullSet

/-!
# Straight-line rational expressions and denominator clearing

The division compiler retains both child denominators. A nonzero compiled denominator
therefore certifies every earlier denominator in the expression, including nested divisions.
This is supporting machinery for the source's finite changing-basis rational recursion.
-/

@[expose] public section

noncomputable section

namespace Proof

inductive RationalExpr (ι : Type)
  | const : ℝ → RationalExpr ι
  | var : ι → RationalExpr ι
  | add : RationalExpr ι → RationalExpr ι → RationalExpr ι
  | sub : RationalExpr ι → RationalExpr ι → RationalExpr ι
  | mul : RationalExpr ι → RationalExpr ι → RationalExpr ι
  | div : RationalExpr ι → RationalExpr ι → RationalExpr ι

def RationalExpr.eval {ι : Type} (x : ι → ℝ) : RationalExpr ι → ℝ
  | .const c => c
  | .var i => x i
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a b => a.eval x / b.eval x

def RationalExpr.compile {ι : Type} : RationalExpr ι → MvPolynomial ι ℝ × MvPolynomial ι ℝ
  | .const c => (MvPolynomial.C c, 1)
  | .var i => (MvPolynomial.X i, 1)
  | .add a b =>
      let A := a.compile
      let B := b.compile
      (A.1 * B.2 + B.1 * A.2, A.2 * B.2)
  | .sub a b =>
      let A := a.compile
      let B := b.compile
      (A.1 * B.2 - B.1 * A.2, A.2 * B.2)
  | .mul a b =>
      let A := a.compile
      let B := b.compile
      (A.1 * B.1, A.2 * B.2)
  | .div a b =>
      let A := a.compile
      let B := b.compile
      (A.1 * B.2 * B.2, A.2 * B.1 * B.2)

def RationalExpr.numerator {ι : Type} (e : RationalExpr ι) : MvPolynomial ι ℝ := e.compile.1

def RationalExpr.denominator {ι : Type} (e : RationalExpr ι) : MvPolynomial ι ℝ := e.compile.2

/-- The polynomial pair represents the exact expression wherever its denominator is nonzero. -/
theorem RationalExpr.compile_sound {ι : Type} (e : RationalExpr ι) (x : ι → ℝ)
    (hd : MvPolynomial.eval x e.denominator ≠ 0) :
    MvPolynomial.eval x e.numerator = e.eval x * MvPolynomial.eval x e.denominator := by
  induction e with
  | const c => simp only [numerator, denominator, compile, eval, MvPolynomial.eval_C,
      map_one, mul_one]
  | var i => simp only [numerator, denominator, compile, eval, MvPolynomial.eval_X,
      map_one, mul_one]
  | add a b iha ihb =>
      have hd' : MvPolynomial.eval x a.denominator * MvPolynomial.eval x b.denominator ≠ 0 := by
        change MvPolynomial.eval x (a.denominator * b.denominator) ≠ 0 at hd
        simpa only [map_mul] using hd
      have ha := iha (mul_ne_zero_iff.mp hd').1
      have hb := ihb (mul_ne_zero_iff.mp hd').2
      change MvPolynomial.eval x (a.numerator * b.denominator + b.numerator * a.denominator) =
        (a.eval x + b.eval x) * MvPolynomial.eval x (a.denominator * b.denominator)
      rw [map_add, map_mul, map_mul, map_mul, ha, hb]
      ring
  | sub a b iha ihb =>
      have hd' : MvPolynomial.eval x a.denominator * MvPolynomial.eval x b.denominator ≠ 0 := by
        change MvPolynomial.eval x (a.denominator * b.denominator) ≠ 0 at hd
        simpa only [map_mul] using hd
      have ha := iha (mul_ne_zero_iff.mp hd').1
      have hb := ihb (mul_ne_zero_iff.mp hd').2
      change MvPolynomial.eval x (a.numerator * b.denominator - b.numerator * a.denominator) =
        (a.eval x - b.eval x) * MvPolynomial.eval x (a.denominator * b.denominator)
      rw [map_sub, map_mul, map_mul, map_mul, ha, hb]
      ring
  | mul a b iha ihb =>
      have hd' : MvPolynomial.eval x a.denominator * MvPolynomial.eval x b.denominator ≠ 0 := by
        change MvPolynomial.eval x (a.denominator * b.denominator) ≠ 0 at hd
        simpa only [map_mul] using hd
      have ha := iha (mul_ne_zero_iff.mp hd').1
      have hb := ihb (mul_ne_zero_iff.mp hd').2
      change MvPolynomial.eval x (a.numerator * b.numerator) =
        (a.eval x * b.eval x) * MvPolynomial.eval x (a.denominator * b.denominator)
      rw [map_mul, map_mul, ha, hb]
      ring
  | div a b iha ihb =>
      have hd' : MvPolynomial.eval x a.denominator * MvPolynomial.eval x b.numerator *
          MvPolynomial.eval x b.denominator ≠ 0 := by
        change MvPolynomial.eval x (a.denominator * b.numerator * b.denominator) ≠ 0 at hd
        simpa only [map_mul] using hd
      have hbD := (mul_ne_zero_iff.mp hd').2
      have hab := (mul_ne_zero_iff.mp hd').1
      have haD := (mul_ne_zero_iff.mp hab).1
      have hbN := (mul_ne_zero_iff.mp hab).2
      have ha := iha haD
      have hb := ihb hbD
      have hb0 : b.eval x ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hb
        exact hbN hb
      change MvPolynomial.eval x (a.numerator * b.denominator * b.denominator) =
        (a.eval x / b.eval x) *
          MvPolynomial.eval x (a.denominator * b.numerator * b.denominator)
      simp only [map_mul, ha, hb]
      field_simp [hb0]

/-- A valid nonzero witness certifies that both compiled polynomials are nonzero. -/
theorem RationalExpr.nonzero_polynomials_of_witness {ι : Type} (e : RationalExpr ι)
    (x : ι → ℝ) (hd : MvPolynomial.eval x e.denominator ≠ 0) (he : e.eval x ≠ 0) :
    e.numerator ≠ 0 ∧ e.denominator ≠ 0 := by
  constructor
  · intro hn
    have hs := e.compile_sound x hd
    rw [hn, map_zero] at hs
    exact (mul_ne_zero he hd) hs.symm
  · intro hn
    rw [hn, map_zero] at hd
    exact hd rfl

end Proof
