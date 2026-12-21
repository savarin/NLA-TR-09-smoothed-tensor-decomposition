/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.OpeningGeneric

/-!
# Linear polynomial tests for signed C contractions and cycle pencils
-/

@[expose] public section

noncomputable section

namespace Proof

def sliceWeightPolynomial {n r : ℕ} (s : Signs r) (bit : Fin (r + 4))
    (i : Fin n) (a : Fin r) : MvPolynomial (Entry n r) ℝ :=
  MvPolynomial.C (signScalar s bit) * MvPolynomial.X (2, i, a)

theorem sliceWeightPolynomial_eval {n r : ℕ} (s : Signs r) (bit : Fin (r + 4))
    (i : Fin n) (a : Fin r) (w : Draw n r) :
    MvPolynomial.eval w (sliceWeightPolynomial s bit i a) =
      contractionWeights (drawMatrix w 2) (signedAxis s bit.val i.val) a := by
  simp only [sliceWeightPolynomial, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have he := vecDot_axisVector (fun t => w (2, t, a)) i (signScalar s bit)
  rw [← signedAxis_eq_axisVector s bit i] at he
  change signScalar s bit * w (2, i, a) = vecDot (fun t => w (2, t, a)) _
  rw [he, mul_comm]

theorem sliceWeightPolynomial_ne_zero {n r : ℕ} (s : Signs r) (bit : Fin (r + 4))
    (i : Fin n) (a : Fin r) : sliceWeightPolynomial s bit i a ≠ 0 := by
  intro hz
  have he := congrArg (MvPolynomial.eval (fun _ : Entry n r => (1 : ℝ))) hz
  have hn := signScalar_ne_zero s bit
  apply hn
  simpa only [sliceWeightPolynomial, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, mul_one, map_zero] using he

def slicePencilPolynomial {n r : ℕ} (hn : 1 < n) (s : Signs r) (a : Fin r) (t : ℝ) :
    MvPolynomial (Entry n r) ℝ :=
  sliceWeightPolynomial s ⟨r + 1, by omega⟩ ⟨0, by omega⟩ a +
    MvPolynomial.C t * sliceWeightPolynomial s ⟨r + 2, by omega⟩ ⟨1, hn⟩ a

theorem slicePencilPolynomial_eval {n r : ℕ} (hn : 1 < n) (s : Signs r)
    (a : Fin r) (t : ℝ) (w : Draw n r) :
    MvPolynomial.eval w (slicePencilPolynomial hn s a t) =
      contractionWeights (drawMatrix w 2) (initialG s) a +
        t * contractionWeights (drawMatrix w 2) (initialH s) a := by
  simp only [slicePencilPolynomial, map_add, map_mul, MvPolynomial.eval_C,
    sliceWeightPolynomial_eval]
  rfl

/-- The g coordinate alone gives a nonzero test, for every real pencil parameter. -/
theorem slicePencilPolynomial_ne_zero {n r : ℕ} (hn : 1 < n) (s : Signs r)
    (a : Fin r) (t : ℝ) : slicePencilPolynomial hn s a t ≠ 0 := by
  let bit : Fin (r + 4) := ⟨r + 1, by omega⟩
  let w : Draw n r := fun e => if e.2.1.val = 0 then signScalar s bit else 0
  have he : MvPolynomial.eval w (slicePencilPolynomial hn s a t) = 1 := by
    simp only [slicePencilPolynomial, sliceWeightPolynomial, map_add, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    change signScalar s bit * signScalar s bit + t * (signScalar s ⟨r + 2, by omega⟩ * 0) = 1
    rw [mul_zero, mul_zero, add_zero, ← pow_two, signScalar_sq]
  intro hz
  rw [hz, map_zero] at he
  exact zero_ne_one he

end Proof
