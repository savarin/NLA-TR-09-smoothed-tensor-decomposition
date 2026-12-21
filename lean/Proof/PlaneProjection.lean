/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Tactic

/-!
# Plane projection

Section 2, equation (1): the unrestricted matrix fit in two orthogonal third-mode slices.
The other tensor coordinates are frozen; this file proves the two-slice minimization identity,
its unique matrix increment and its strict improvement under the paper's hypotheses.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

abbrev PlaneMatrix (n : ℕ) := Fin n → Fin n → ℝ

/-- Squared Frobenius norm of a matrix, without any analytic norm coercions. -/
def frobSq {n : ℕ} (M : PlaneMatrix n) : ℝ := ∑ i, ∑ j, (M i j) ^ 2

/-- The best matrix increment in equation (1). -/
def planeTarget {n : ℕ} (theta d a : ℝ) (M : PlaneMatrix n) : PlaneMatrix n :=
  fun i j => theta * (a - d) / (1 + a ^ 2) * M i j

/-- The two orthogonal residual slices after installing matrix increment N at slope a. -/
def planeLoss {n : ℕ} (theta d a : ℝ) (M N : PlaneMatrix n) : ℝ :=
  ∑ i, ∑ j, ((-theta * d * M i j - N i j) ^ 2 +
    (theta * M i j - a * N i j) ^ 2)

theorem frobSq_nonneg {n : ℕ} (M : PlaneMatrix n) : 0 ≤ frobSq M := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (M i j)))

theorem frobSq_eq_zero_iff {n : ℕ} (M : PlaneMatrix n) : frobSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    funext i j
    have hj : (M i j) ^ 2 ≤ ∑ t, (M i t) ^ 2 :=
      Finset.single_le_sum (fun t _ => sq_nonneg (M i t)) (Finset.mem_univ j)
    have hi : (∑ t, (M i t) ^ 2) ≤ frobSq M :=
      Finset.single_le_sum
        (fun s _ => Finset.sum_nonneg (fun t _ => sq_nonneg (M s t))) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (h ▸ hj.trans hi) (sq_nonneg (M i j)))
  · intro h
    subst M
    simp [frobSq]

theorem frobSq_pos {n : ℕ} (M : PlaneMatrix n) (hM : M ≠ 0) : 0 < frobSq M := by
  have hn : frobSq M ≠ 0 := fun h => hM ((frobSq_eq_zero_iff M).mp h)
  exact lt_of_le_of_ne (frobSq_nonneg M) (Ne.symm hn)

theorem frobSq_scale {n : ℕ} (c : ℝ) (M : PlaneMatrix n) :
    frobSq (fun i j => c * M i j) = c ^ 2 * frobSq M := by
  simp only [frobSq, mul_pow, Finset.mul_sum]

/-- Completion of the square for one matrix entry. -/
theorem plane_scalar_completion (theta d a m x : ℝ) :
    (-theta * d * m - x) ^ 2 + (theta * m - a * x) ^ 2 =
      (-theta * d * m - theta * (a - d) / (1 + a ^ 2) * m) ^ 2 +
      (theta * m - a * (theta * (a - d) / (1 + a ^ 2) * m)) ^ 2 +
      (1 + a ^ 2) * (x - theta * (a - d) / (1 + a ^ 2) * m) ^ 2 := by
  have hd : (1 + a ^ 2) ≠ 0 := ne_of_gt (by positivity)
  field_simp [hd]
  ring

/-- The first residual component after the best projection has the claimed multiplier. -/
theorem plane_after_g (theta d a m : ℝ) :
    -theta * d * m - theta * (a - d) / (1 + a ^ 2) * m =
      -theta * projectionFactor d a * a * m := by
  have hd : (1 + a ^ 2) ≠ 0 := ne_of_gt (by positivity)
  unfold projectionFactor
  field_simp [hd]
  ring

/-- The second component is the same positive-plane multiplier times M. -/
theorem plane_after_h (theta d a m : ℝ) :
    theta * m - a * (theta * (a - d) / (1 + a ^ 2) * m) =
      theta * projectionFactor d a * m := by
  have hd : (1 + a ^ 2) ≠ 0 := ne_of_gt (by positivity)
  unfold projectionFactor
  field_simp [hd]
  ring

/-- The full matrix objective is its minimum plus a positive multiple of a squared norm. -/
theorem plane_completion {n : ℕ} (theta d a : ℝ) (M N : PlaneMatrix n) :
    planeLoss theta d a M N = planeLoss theta d a M (planeTarget theta d a M) +
      (1 + a ^ 2) * frobSq (fun i j => N i j - planeTarget theta d a M i j) := by
  simp only [planeLoss, frobSq, planeTarget]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact plane_scalar_completion theta d a (M i j) (N i j)

theorem plane_projection_minimizes {n : ℕ} (theta d a : ℝ) (M N : PlaneMatrix n) :
    planeLoss theta d a M (planeTarget theta d a M) ≤ planeLoss theta d a M N := by
  have hc := plane_completion theta d a M N
  have hn := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + a ^ 2)
    (frobSq_nonneg (fun i j => N i j - planeTarget theta d a M i j))
  linarith

theorem plane_projection_eq_iff {n : ℕ} (theta d a : ℝ) (M N : PlaneMatrix n) :
    planeLoss theta d a M N = planeLoss theta d a M (planeTarget theta d a M) ↔
      N = planeTarget theta d a M := by
  constructor
  · intro h
    have hc := plane_completion theta d a M N
    have hd : (1 + a ^ 2) ≠ 0 := ne_of_gt (by positivity)
    have hz : frobSq (fun i j => N i j - planeTarget theta d a M i j) = 0 := by
      have hp : (1 + a ^ 2) *
          frobSq (fun i j => N i j - planeTarget theta d a M i j) = 0 := by linarith
      exact (mul_eq_zero.mp hp).resolve_left hd
    have hm := (frobSq_eq_zero_iff _).mp hz
    funext i j
    exact sub_eq_zero.mp (congrFun (congrFun hm i) j)
  · intro h
    subst N
    rfl

/-- The exact decrease in the squared plane residual, before taking positivity. -/
theorem plane_loss_decrease {n : ℕ} (theta d a : ℝ) (M : PlaneMatrix n) :
    planeLoss theta d a M 0 - planeLoss theta d a M (planeTarget theta d a M) =
      theta ^ 2 * (a - d) ^ 2 / (1 + a ^ 2) * frobSq M := by
  have hd : (1 + a ^ 2) ≠ 0 := ne_of_gt (by positivity)
  simp only [planeLoss, planeTarget, frobSq, Pi.zero_apply, sub_zero, mul_zero]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hd]
  ring

theorem plane_projection_strict {n : ℕ} (theta d a : ℝ) (M : PlaneMatrix n)
    (htheta : 0 < theta) (ha : a ≠ d) (hM : M ≠ 0) :
    planeLoss theta d a M (planeTarget theta d a M) < planeLoss theta d a M 0 := by
  have hm := frobSq_pos M hM
  have hn : a - d ≠ 0 := sub_ne_zero.mpr ha
  have hp : 0 < theta ^ 2 * (a - d) ^ 2 / (1 + a ^ 2) * frobSq M := by positivity
  have hc := plane_loss_decrease theta d a M
  linarith

/-- Any competing matrix different from the plane target has strictly larger loss. -/
theorem plane_projection_strict_of_ne {n : ℕ} (theta d a : ℝ) (M N : PlaneMatrix n)
    (hne : N ≠ planeTarget theta d a M) :
    planeLoss theta d a M (planeTarget theta d a M) < planeLoss theta d a M N := by
  apply lt_of_le_of_ne (plane_projection_minimizes theta d a M N)
  intro he
  exact hne ((plane_projection_eq_iff theta d a M N).mp he.symm)

end Proof
