/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SlicePolynomials
public import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# Polynomial frame coordinates and inverse-coordinate numerators

Each entry and each required adjugate coordinate is a nonzero polynomial in the input B.
Arbitrary frame matrices and swap matrices give exact witnesses for these separate tests.
-/

@[expose] public section

noncomputable section

namespace Proof

def frameCoordinatePolynomial {n r : ℕ} (hn : r ≤ n) (s : Signs r) :
    Matrix (Fin r) (Fin r) (MvPolynomial (Entry n r) ℝ) := fun a b =>
  MvPolynomial.C (signScalar s ⟨b.val, by have hb := b.isLt; omega⟩) *
    MvPolynomial.X (1, ⟨b.val, by have hb := b.isLt; omega⟩, a)

theorem frameCoordinatePolynomial_eval {n r : ℕ} (hn : r ≤ n) (s : Signs r) (w : Draw n r) :
    (MvPolynomial.eval w).mapMatrix (frameCoordinatePolynomial hn s) =
      (drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, frameCoordinatePolynomial,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  let bit : Fin (r + 4) := ⟨b.val, by have hb := b.isLt; omega⟩
  let row : Fin n := ⟨b.val, by have hb := b.isLt; omega⟩
  have he := vecDot_axisVector (fun i => w (1, i, a)) row (signScalar s bit)
  rw [← signedAxis_eq_axisVector s bit row] at he
  change signScalar s bit * w (1, row, a) = vecDot (fun i => w (1, i, a)) _
  exact (mul_comm _ _).trans he.symm

def frameMatrixDraw {n r : ℕ} (s : Signs r) (M : Matrix (Fin r) (Fin r) ℝ) : Draw n r :=
  fun e => if hi : e.2.1.val < r then
    signScalar s ⟨e.2.1.val, by omega⟩ * M e.2.2 ⟨e.2.1.val, hi⟩ else 0

theorem frameCoordinatePolynomial_witness {n r : ℕ} (hn : r ≤ n) (s : Signs r)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    (MvPolynomial.eval (frameMatrixDraw (n := n) s M)).mapMatrix
      (frameCoordinatePolynomial hn s) = M := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, frameCoordinatePolynomial,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, frameMatrixDraw,
    dite_eq_left b.isLt]
  change signScalar s ⟨b.val, by have hb := b.isLt; omega⟩ *
    (signScalar s ⟨b.val, by have hb := b.isLt; omega⟩ * M a b) = M a b
  rw [← mul_assoc, ← pow_two, signScalar_sq, one_mul]

theorem frameCoordinatePolynomial_ne_zero {n r : ℕ} (hn : r ≤ n) (s : Signs r)
    (a b : Fin r) : frameCoordinatePolynomial hn s a b ≠ 0 := by
  let M : Matrix (Fin r) (Fin r) ℝ := fun _ _ => 1
  have he := congrFun (congrFun (frameCoordinatePolynomial_witness hn s M) a) b
  intro hz
  change MvPolynomial.eval (frameMatrixDraw s M) (frameCoordinatePolynomial hn s a b) = 1 at he
  rw [hz, map_zero] at he
  exact zero_ne_one he

/-- A swap matrix has a nonzero adjugate entry in the position used for its swap. -/
theorem swap_adjugate_entry_ne_zero {r : ℕ} (e a : Fin r) :
    (Matrix.swap ℝ e a).adjugate e a ≠ 0 := by
  let M := Matrix.swap ℝ e a
  have hself : M * M = 1 := Matrix.swap_mul_self e a
  have hdet : M.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hself
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at he
    exact zero_ne_one he
  have hadj : M.adjugate = M.det • M := by
    calc
      _ = (M * M) * M.adjugate := by rw [hself, Matrix.one_mul]
      _ = M * (M * M.adjugate) := Matrix.mul_assoc _ _ _
      _ = M * (M.det • (1 : Matrix (Fin r) (Fin r) ℝ)) := by rw [Matrix.mul_adjugate]
      _ = M.det • M := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hentry : M e a = 1 := by
    have he := Matrix.mul_swap_apply_right e a e (1 : Matrix (Fin r) (Fin r) ℝ)
    simpa only [Matrix.one_mul, Matrix.one_apply_eq] using he
  rw [hadj, Matrix.smul_apply, smul_eq_mul, hentry, mul_one]
  exact hdet

theorem frameAdjugatePolynomial_ne_zero {n r : ℕ} (hn : r ≤ n) (s : Signs r)
    (e a : Fin r) : (frameCoordinatePolynomial hn s).adjugate e a ≠ 0 := by
  let M := Matrix.swap ℝ e a
  let w := frameMatrixDraw (n := n) s M
  have he := (MvPolynomial.eval w).map_adjugate (frameCoordinatePolynomial hn s)
  rw [frameCoordinatePolynomial_witness hn s M] at he
  have hc := congrFun (congrFun he e) a
  change MvPolynomial.eval w ((frameCoordinatePolynomial hn s).adjugate e a) =
    M.adjugate e a at hc
  intro hz
  rw [hz, map_zero] at hc
  exact swap_adjugate_entry_ne_zero e a hc.symm

end Proof
