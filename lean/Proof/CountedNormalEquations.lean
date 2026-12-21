/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CountedEvaluations
public import Mathlib.Tactic

/-!
# Normal equations and unique minimizers

Algebraic correctness core for Section 1: a solution of the actual normal equations minimizes
least squares, and injectivity makes it unique. Connecting the stored elimination result to
these equations is a separate obligation in `CountedElimination`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def designImage {m d : ℕ} (D : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : Fin m → ℝ :=
  fun i => ∑ j, D i j * x j

def designLoss {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x : Fin d → ℝ) : ℝ := ∑ i, (e i - designImage D x i) ^ 2

def NormalEquations {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x : Fin d → ℝ) : Prop := ∀ j, ∑ i, D i j * (designImage D x i - e i) = 0

theorem designImage_sub {m d : ℕ} (D : Fin m → Fin d → ℝ) (x y : Fin d → ℝ) (i : Fin m) :
    designImage D (fun j => x j - y j) i = designImage D x i - designImage D y i := by
  simp only [designImage, mul_sub, Finset.sum_sub_distrib]

/-- The normal equations annihilate the cross term for every competing increment. -/
theorem normal_cross_zero {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x y : Fin d → ℝ) (hx : NormalEquations D e x) :
    (∑ i, (designImage D x i - e i) * designImage D (fun j => y j - x j) i) = 0 := by
  change ∀ j, ∑ i, D i j * (designImage D x i - e i) = 0 at hx
  calc
    (∑ i, (designImage D x i - e i) * designImage D (fun j => y j - x j) i) =
        ∑ i, ∑ j, (y j - x j) * (D i j * (designImage D x i - e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [designImage, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, (y j - x j) * (∑ i, D i j * (designImage D x i - e i)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := by simp only [hx, mul_zero, Finset.sum_const_zero]

/-- Completion of the square for the full design matrix, with all observation rows present. -/
theorem normal_completion {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x y : Fin d → ℝ) (hx : NormalEquations D e x) :
    designLoss D e y = designLoss D e x +
      ∑ i, (designImage D (fun j => y j - x j) i) ^ 2 := by
  have hc := normal_cross_zero D e x y hx
  have hr : ∀ i,
      (e i - designImage D y i) ^ 2 =
        (e i - designImage D x i) ^ 2 +
        (designImage D (fun j => y j - x j) i) ^ 2 +
        2 * ((designImage D x i - e i) * designImage D (fun j => y j - x j) i) := by
    intro i
    simp only [designImage_sub]
    ring
  unfold designLoss
  calc
    (∑ i, (e i - designImage D y i) ^ 2) =
        ∑ i, ((e i - designImage D x i) ^ 2 +
          (designImage D (fun j => y j - x j) i) ^ 2 +
          2 * ((designImage D x i - e i) * designImage D (fun j => y j - x j) i)) :=
      Finset.sum_congr rfl (fun i _ => hr i)
    _ = (∑ i, (e i - designImage D x i) ^ 2) +
        (∑ i, (designImage D (fun j => y j - x j) i) ^ 2) +
        2 * (∑ i, (designImage D x i - e i) * designImage D (fun j => y j - x j) i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [hc]; ring

theorem normal_equations_minimizes {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x y : Fin d → ℝ) (hx : NormalEquations D e x) : designLoss D e x ≤ designLoss D e y := by
  have hc := normal_completion D e x y hx
  have hn : 0 ≤ ∑ i, (designImage D (fun j => y j - x j) i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

/-- A normal-equation solution is the unique unconstrained least-squares minimizer. -/
theorem normal_equations_unique {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x y : Fin d → ℝ) (hx : NormalEquations D e x)
    (hD : Function.Injective (designImage D)) :
    designLoss D e y = designLoss D e x ↔ y = x := by
  constructor
  · intro h
    have hc := normal_completion D e x y hx
    have hs : (∑ i, (designImage D (fun j => y j - x j) i) ^ 2) = 0 := by linarith
    have hz : ∀ i, designImage D (fun j => y j - x j) i = 0 := by
      intro i
      have hi : (designImage D (fun j => y j - x j) i) ^ 2 ≤
          ∑ t, (designImage D (fun j => y j - x j) t) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hs ▸ hi) (sq_nonneg _))
    apply hD
    funext i
    have hi := hz i
    rw [designImage_sub] at hi
    exact sub_eq_zero.mp hi
  · intro h
    subst y
    rfl

def gramMatrix {m d : ℕ} (D : Fin m → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun j l => ∑ i, D i j * D i l

def normalRhs {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ) : Fin d → ℝ :=
  fun j => ∑ i, D i j * e i

theorem gram_action {m d : ℕ} (D : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    (gramMatrix D).mulVec x j = ∑ i, D i j * designImage D x i := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix, designImage, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem normalEquations_iff_gram {m d : ℕ} (D : Fin m → Fin d → ℝ)
    (e : Fin m → ℝ) (x : Fin d → ℝ) :
    NormalEquations D e x ↔ (gramMatrix D).mulVec x = normalRhs D e := by
  unfold NormalEquations
  simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero, ← gram_action]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

/-- The Gram quadratic form is the squared norm of the design image. -/
theorem gram_quadratic {m d : ℕ} (D : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    (∑ j, x j * (gramMatrix D).mulVec x j) = ∑ i, (designImage D x i) ^ 2 := by
  simp only [gram_action, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, x j * (D i j * designImage D x i)) =
        (∑ j, D i j * x j) * designImage D x i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [← designImage]; ring

theorem gram_injective {m d : ℕ} (D : Fin m → Fin d → ℝ)
    (hD : Function.Injective (designImage D)) : Function.Injective (gramMatrix D).mulVec := by
  intro x y hxy
  let G : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (gramMatrix D).mulVecLin
  have hg : G (x - y) = 0 := by
    rw [map_sub]
    change (gramMatrix D).mulVec x - (gramMatrix D).mulVec y = 0
    rw [hxy, sub_self]
  have hq := gram_quadratic D (x - y)
  have hz : ∑ i, (designImage D (x - y) i) ^ 2 = 0 := by
    have he : ∀ j, (gramMatrix D).mulVec (x - y) j = 0 := congrFun hg
    simpa only [he, mul_zero, Finset.sum_const_zero] using hq.symm
  have himage : designImage D x = designImage D y := by
    funext i
    have hi : (designImage D (x - y) i) ^ 2 ≤
        ∑ t, (designImage D (x - y) t) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hh : designImage D (x - y) i = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (hz ▸ hi) (sq_nonneg _))
    rw [show x - y = (fun j => x j - y j) from rfl, designImage_sub] at hh
    exact sub_eq_zero.mp hh
  exact hD himage

/-- Injective designs have exactly one normal-equation solution, with no rank assumption on e. -/
theorem normal_equations_exists_unique {m d : ℕ} (D : Fin m → Fin d → ℝ)
    (e : Fin m → ℝ) (hD : Function.Injective (designImage D)) :
    ∃! x, NormalEquations D e x := by
  let G : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (gramMatrix D).mulVecLin
  have hinj : Function.Injective G := gram_injective D hD
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj (normalRhs D e)
  refine ⟨x, (normalEquations_iff_gram D e x).mpr hx, ?_⟩
  intro y hy
  apply hinj
  exact ((normalEquations_iff_gram D e y).mp hy).trans hx.symm

end Proof
