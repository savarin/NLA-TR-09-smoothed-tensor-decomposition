/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PlaneTensor

/-!
# Signed coordinate frames

The initializer's signed coordinate vectors are orthonormal. These concrete identities
justify the orthogonal plane and frame projections used by the higher-rank solves.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def axisVector {n : ℕ} (q : Fin n) (epsilon : ℝ) : Fin n → ℝ :=
  fun i => if i = q then epsilon else 0

def signScalar {r : ℕ} (s : Signs r) (bit : Fin (r + 4)) : ℝ := if s bit then 1 else -1

@[simp] theorem signScalar_sq {r : ℕ} (s : Signs r) (bit : Fin (r + 4)) :
    signScalar s bit ^ 2 = 1 := by
  unfold signScalar
  split <;> norm_num

theorem signScalar_ne_zero {r : ℕ} (s : Signs r) (bit : Fin (r + 4)) :
    signScalar s bit ≠ 0 := by
  intro h
  have he := signScalar_sq s bit
  rw [h] at he
  norm_num at he

theorem vecDot_axisVector {n : ℕ} (v : Fin n → ℝ) (q : Fin n) (epsilon : ℝ) :
    vecDot v (axisVector q epsilon) = v q*epsilon := by
  simp [vecDot, axisVector, mul_ite]

theorem vecSq_axisVector {n : ℕ} (q : Fin n) (epsilon : ℝ) :
    vecSq (axisVector q epsilon) = epsilon^2 := by
  simp [vecSq, axisVector]

theorem axisVector_dot {n : ℕ} (q q' : Fin n) (epsilon epsilon' : ℝ) :
    vecDot (axisVector q epsilon) (axisVector q' epsilon') =
      if q = q' then epsilon*epsilon' else 0 := by
  rw [vecDot_axisVector]
  by_cases h : q = q'
  · subst q'
    simp [axisVector]
  · simp [axisVector, h, Ne.symm h]

/-- The original initializer direction is exactly the corresponding signed coordinate vector. -/
theorem signedAxis_eq_axisVector {n r : ℕ} (s : Signs r) (bit : Fin (r + 4)) (q : Fin n) :
    signedAxis (n := n) s bit.val q.val = axisVector q (signScalar s bit) := by
  funext i
  simp [signedAxis, bit.isLt, axisVector, signScalar, Fin.ext_iff]

theorem signedAxis_unit {n r : ℕ} (s : Signs r) (bit : Fin (r + 4)) (q : Fin n) :
    vecSq (signedAxis (n := n) s bit.val q.val) = 1 := by
  rw [signedAxis_eq_axisVector, vecSq_axisVector, signScalar_sq]

theorem signedAxes_orthogonal {n r : ℕ} (s : Signs r)
    (bit bit' : Fin (r + 4)) (q q' : Fin n) (hqq : q ≠ q') :
    vecDot (signedAxis (n := n) s bit.val q.val) (signedAxis (n := n) s bit'.val q'.val) = 0 := by
  rw [signedAxis_eq_axisVector, signedAxis_eq_axisVector, axisVector_dot, ite_eq_right hqq]

/-- The first r signed coordinate columns used in Section 1.1. -/
def signedFrame {n r : ℕ} (_hn : r ≤ n) (s : Signs r) : Fin n → Fin r → ℝ :=
  fun i j => signedAxis s j.val j.val i

theorem signedFrame_gram {n r : ℕ} (hn : r ≤ n) (s : Signs r) (j l : Fin r) :
    (∑ i, signedFrame hn s i j * signedFrame hn s i l) = if j = l then 1 else 0 := by
  let bj : Fin (r + 4) := ⟨j.val, by omega⟩
  let bl : Fin (r + 4) := ⟨l.val, by omega⟩
  let qj : Fin n := ⟨j.val, by omega⟩
  let ql : Fin n := ⟨l.val, by omega⟩
  change vecDot (signedAxis s bj.val qj.val) (signedAxis s bl.val ql.val) = _
  rw [signedAxis_eq_axisVector, signedAxis_eq_axisVector, axisVector_dot]
  by_cases h : j = l
  · subst l
    simp only [bj, bl, qj, ql, ite_true, ← pow_two, signScalar_sq]
  · have hq : qj ≠ ql := by
      intro he
      have hv := congrArg (fun q : Fin n => q.val) he
      exact h (Fin.ext hv)
    rw [ite_eq_right hq, ite_eq_right h]

/-- The next signed coordinate is orthogonal to every initial frame column. -/
theorem signedFrame_extra_orthogonal {n r : ℕ} (hn : r < n) (s : Signs r) (j : Fin r) :
    vecDot (fun i => signedFrame hn.le s i j) (signedAxis s r r) = 0 := by
  let bj : Fin (r + 4) := ⟨j.val, by omega⟩
  let br : Fin (r + 4) := ⟨r, by omega⟩
  let qj : Fin n := ⟨j.val, by omega⟩
  let qr : Fin n := ⟨r, hn⟩
  exact signedAxes_orthogonal s bj br qj qr (by
    intro he
    have hv := congrArg Fin.val he
    have hj := j.isLt
    simp only [qj, qr] at hv
    omega)

end Proof
