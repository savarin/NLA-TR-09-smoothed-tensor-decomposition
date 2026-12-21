/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockMinimizer

/-!
# Rank-one objective identities

Section 2's three-solve case. The squared norm of an outer product factors, and completing
the square gives the unrestricted least-squares update in each mode.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def vecSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, (v i) ^ 2

def vecDot {n : ℕ} (v w : Fin n → ℝ) : ℝ := ∑ i, v i * w i

def rankOneState {n : ℕ} (x y z : Fin n → ℝ) : Factors n 1 :=
  fun m i _ => if m = 0 then x i else if m = 1 then y i else z i

def rankOneTensor {n : ℕ} (a b c : Fin n → ℝ) : Tensor n := fun i j t => a i * b j * c t

@[simp] theorem rankOneState_x {n : ℕ} (x y z : Fin n → ℝ) (i : Fin n) (l : Fin 1) :
    rankOneState x y z 0 i l = x i := by simp [rankOneState]

@[simp] theorem rankOneState_y {n : ℕ} (x y z : Fin n → ℝ) (i : Fin n) (l : Fin 1) :
    rankOneState x y z 1 i l = y i := by simp [rankOneState]

@[simp] theorem rankOneState_z {n : ℕ} (x y z : Fin n → ℝ) (i : Fin n) (l : Fin 1) :
    rankOneState x y z 2 i l = z i := by simp [rankOneState]

@[simp] theorem fitted_rankOneState {n : ℕ} (x y z : Fin n → ℝ) :
    fitted (rankOneState x y z) = rankOneTensor x y z := by
  funext i j t
  simp [fitted, rankOneTensor]

theorem triple_sum_product {n : ℕ} (f g h : Fin n → ℝ) :
    (∑ i, ∑ j, ∑ t, f i * g j * h t) = (∑ i, f i) * (∑ j, g j) * (∑ t, h t) := by
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact expansion of the full rank-one tensor residual. -/
theorem rankOne_residual_expansion {n : ℕ} (a b c x y z : Fin n → ℝ) :
    residual (rankOneTensor a b c) (rankOneState x y z) =
      vecSq a * vecSq b * vecSq c -
      2 * vecDot a x * vecDot b y * vecDot c z + vecSq x * vecSq y * vecSq z := by
  have he : ∀ i j t,
      (a i * b j * c t - x i * y j * z t) ^ 2 =
      (a i)^2 * (b j)^2 * (c t)^2 -
        2 * ((a i * x i) * (b j * y j) * (c t * z t)) +
        (x i)^2 * (y j)^2 * (z t)^2 := by
    intro i j t
    ring
  have hc : (∑ i, ∑ j, ∑ t, 2 * ((a i * x i) * (b j * y j) * (c t * z t))) =
      2 * vecDot a x * vecDot b y * vecDot c z := by
    calc
      _ = 2 * (∑ i, ∑ j, ∑ t, (a i * x i) * (b j * y j) * (c t * z t)) := by
        simp only [Finset.mul_sum]
      _ = _ := by rw [triple_sum_product]; unfold vecDot; ring
  simp only [residual, fitted_rankOneState, rankOneTensor, he,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hc, triple_sum_product, triple_sum_product]
  rfl

theorem vecSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem vecSq_eq_zero {n : ℕ} (v : Fin n → ℝ) : vecSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i)^2 ≤ vecSq v :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (h ▸ hi) (sq_nonneg _))
  · intro h
    subst v
    simp [vecSq]

theorem vecSq_pos {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < vecSq v :=
  lt_of_le_of_ne (vecSq_nonneg v) (Ne.symm (mt (vecSq_eq_zero v).mp hv))

theorem vecSq_scale {n : ℕ} (s : ℝ) (v : Fin n → ℝ) :
    vecSq (fun i => s * v i) = s^2 * vecSq v := by
  simp only [vecSq, mul_pow, Finset.mul_sum]

theorem vecDot_scale_right {n : ℕ} (s : ℝ) (v w : Fin n → ℝ) :
    vecDot v (fun i => s * w i) = s * vecDot v w := by
  simp only [vecDot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem vecDot_self {n : ℕ} (v : Fin n → ℝ) : vecDot v v = vecSq v := by
  simp only [vecDot, vecSq, pow_two]

theorem vecSq_sub_scale {n : ℕ} (v a : Fin n → ℝ) (s : ℝ) :
    vecSq (fun i => v i - s * a i) = vecSq v - 2*s*vecDot a v + s^2*vecSq a := by
  have he : ∀ i, (v i - s * a i)^2 = (v i)^2 - 2*s*(a i*v i) + s^2*(a i)^2 := by
    intro i
    ring
  simp only [vecSq, vecDot, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]

/-- First-mode completion of the square, for arbitrary frozen nonzero factors. -/
theorem rankOne_complete_x {n : ℕ} (a b c x y z : Fin n → ℝ)
    (hy : vecSq y ≠ 0) (hz : vecSq z ≠ 0) :
    let s := vecDot b y * vecDot c z / (vecSq y * vecSq z)
    residual (rankOneTensor a b c) (rankOneState x y z) =
      residual (rankOneTensor a b c) (rankOneState (fun i => s * a i) y z) +
        (vecSq y * vecSq z) * vecSq (fun i => x i - s * a i) := by
  dsimp only
  rw [rankOne_residual_expansion, rankOne_residual_expansion, vecSq_sub_scale,
    vecSq_scale, vecDot_scale_right, vecDot_self]
  field_simp [hy, hz]
  ring

/-- Second-mode completion of the square. -/
theorem rankOne_complete_y {n : ℕ} (a b c x y z : Fin n → ℝ)
    (hx : vecSq x ≠ 0) (hz : vecSq z ≠ 0) :
    let s := vecDot a x * vecDot c z / (vecSq x * vecSq z)
    residual (rankOneTensor a b c) (rankOneState x y z) =
      residual (rankOneTensor a b c) (rankOneState x (fun i => s * b i) z) +
        (vecSq x * vecSq z) * vecSq (fun i => y i - s * b i) := by
  dsimp only
  rw [rankOne_residual_expansion, rankOne_residual_expansion, vecSq_sub_scale,
    vecSq_scale, vecDot_scale_right, vecDot_self]
  field_simp [hx, hz]
  ring

/-- Third-mode completion of the square. -/
theorem rankOne_complete_z {n : ℕ} (a b c x y z : Fin n → ℝ)
    (hx : vecSq x ≠ 0) (hy : vecSq y ≠ 0) :
    let s := vecDot a x * vecDot b y / (vecSq x * vecSq y)
    residual (rankOneTensor a b c) (rankOneState x y z) =
      residual (rankOneTensor a b c) (rankOneState x y (fun i => s * c i)) +
        (vecSq x * vecSq y) * vecSq (fun i => z i - s * c i) := by
  dsimp only
  rw [rankOne_residual_expansion, rankOne_residual_expansion, vecSq_sub_scale,
    vecSq_scale, vecDot_scale_right, vecDot_self]
  field_simp [hx, hy]
  ring

/-- Positive completion-of-square terms vanish exactly at the target vector. -/
theorem weighted_vecSq_sub_eq_zero {n : ℕ} (w : ℝ) (hw : 0 < w) (x y : Fin n → ℝ) :
    w * vecSq (fun i => x i - y i) = 0 ↔ x = y := by
  rw [mul_eq_zero, or_iff_right (ne_of_gt hw), vecSq_eq_zero]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (congrFun h i)
  · intro h
    subst x
    funext i
    exact sub_self _

theorem weighted_vecSq_sub_pos {n : ℕ} (w : ℝ) (hw : 0 < w) (x y : Fin n → ℝ)
    (hne : x ≠ y) : 0 < w * vecSq (fun i => x i - y i) := by
  have hn := mul_nonneg hw.le (vecSq_nonneg (fun i => x i - y i))
  exact lt_of_le_of_ne hn (Ne.symm (mt (weighted_vecSq_sub_eq_zero w hw x y).mp hne))

end Proof
