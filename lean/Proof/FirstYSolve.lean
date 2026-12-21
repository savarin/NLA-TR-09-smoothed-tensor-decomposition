/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FactorGeometry
public import Proof.FirstXSolve

/-!
# The first coupled Y solve

Section 2's second fit has targets Y_G=Q and Y_U=Q-f a transpose. The g fit forces Y_G;
then injectivity of R forces Y_U, while R a=v cancels the frozen extra slot on u.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def firstYUSlice {n r : ℕ} (P R Y U : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) : PlaneMatrix n :=
  fun i j => P i e*Y j e+factorProduct R U i j+v i*f j

def firstYLoss {n r : ℕ} (G H : PlaneMatrix n) (P R Y U : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) : ℝ :=
  matrixSq (fun i j => G i j-factorProduct P Y i j) +
    matrixSq (fun i j => H i j-firstYUSlice P R Y U v f e i j)

theorem firstYLoss_nonneg {n r : ℕ} (G H : PlaneMatrix n)
    (P R Y U : Fin n → Fin r → ℝ) (v f : Fin n → ℝ) (e : Fin r) :
    0 ≤ firstYLoss G H P R Y U v f e :=
  add_nonneg (matrixSq_nonneg _) (matrixSq_nonneg _)

/-- The coordinate solve R a=v cancels the extra frozen u slot exactly. -/
theorem firstY_u_exact {n r : ℕ} (P R Q : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) (a : Fin r → ℝ) (hv : designImage R a = v) :
    firstYUSlice P R Q (factorAdjust Q f a) v f e =
      (fun i j => P i e*Q j e+factorProduct R Q i j) := by
  rw [show firstYUSlice P R Q (factorAdjust Q f a) v f e =
      (fun i j => P i e*Q j e+factorProduct R (factorAdjust Q f a) i j+v i*f j) from rfl,
    factorProduct_adjust, hv]
  funext i j
  unfold outerMatrix
  ring

/-- Both source slice targets are fitted exactly by the displayed Y factors. -/
theorem firstY_target_zero {n r : ℕ} (P R Q : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) (a : Fin r → ℝ) (hv : designImage R a = v) :
    firstYLoss (factorProduct P Q) (fun i j => P i e*Q j e+factorProduct R Q i j)
      P R Q (factorAdjust Q f a) v f e = 0 := by
  unfold firstYLoss
  rw [firstY_u_exact P R Q v f e a hv]
  simp only [sub_self, matrixSq, vecSq, zero_pow (by decide : 2≠0), Finset.sum_const_zero,
    add_zero]

/-- Zero loss forces the two source Y factors, without any assumption on the competing factors. -/
theorem firstY_unique {n r : ℕ} (P R Q Y U : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) (a : Fin r → ℝ)
    (hP : Function.Injective (designImage P)) (hR : Function.Injective (designImage R))
    (hv : designImage R a = v) :
    firstYLoss (factorProduct P Q) (fun i j => P i e*Q j e+factorProduct R Q i j)
      P R Y U v f e = 0 ↔ Y = Q ∧ U = factorAdjust Q f a := by
  constructor
  · intro he
    have hn1 := matrixSq_nonneg (fun i j => factorProduct P Q i j-factorProduct P Y i j)
    have hn2 := matrixSq_nonneg (fun i j =>
      (P i e*Q j e+factorProduct R Q i j)-firstYUSlice P R Y U v f e i j)
    have hz1 : matrixSq (fun i j => factorProduct P Q i j-factorProduct P Y i j) = 0 := by
      unfold firstYLoss at he
      linarith
    have hz2 : matrixSq (fun i j =>
        (P i e*Q j e+factorProduct R Q i j)-firstYUSlice P R Y U v f e i j) = 0 := by
      unfold firstYLoss at he
      linarith
    have hy : Y = Q := (exact_factor_fit_unique (factorProduct P Q) P Q hP rfl Y).mp hz1
    have huEq := (matrixSq_sub_eq_zero _ _).mp hz2
    have ht := firstY_u_exact P R Q v f e a hv
    have hprod : factorProduct R U = factorProduct R (factorAdjust Q f a) := by
      funext i j
      have hh := congrFun (congrFun huEq i) j
      have hc := congrFun (congrFun ht i) j
      rw [hy] at hh
      unfold firstYUSlice at hh hc
      linarith
    exact ⟨hy, factorProduct_right_injective R hR hprod⟩
  · rintro ⟨hY, hU⟩
    rw [hY, hU]
    exact firstY_target_zero P R Q v f e a hv

/-- The displayed Y factors minimize the entire two-slice objective. -/
theorem firstY_minimizes {n r : ℕ} (P R Q Y U : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) (a : Fin r → ℝ) (hv : designImage R a = v) :
    firstYLoss (factorProduct P Q) (fun i j => P i e*Q j e+factorProduct R Q i j)
      P R Q (factorAdjust Q f a) v f e ≤
    firstYLoss (factorProduct P Q) (fun i j => P i e*Q j e+factorProduct R Q i j)
      P R Y U v f e := by
  rw [firstY_target_zero P R Q v f e a hv]
  exact firstYLoss_nonneg _ _ _ _ _ _ _ _ _

/-- A nonexact old g fit makes the first Y solve a strict improvement. -/
theorem firstY_strict {n r : ℕ} (P R Q Y U : Fin n → Fin r → ℝ)
    (v f : Fin n → ℝ) (e : Fin r) (a : Fin r → ℝ) (hv : designImage R a = v)
    (hchange : factorProduct P Y ≠ factorProduct P Q) :
    firstYLoss (factorProduct P Q) (fun i j => P i e*Q j e+factorProduct R Q i j)
      P R Q (factorAdjust Q f a) v f e <
    firstYLoss (factorProduct P Q) (fun i j => P i e*Q j e+factorProduct R Q i j)
      P R Y U v f e := by
  rw [firstY_target_zero P R Q v f e a hv]
  have hn1 := matrixSq_nonneg (fun i j => factorProduct P Q i j-factorProduct P Y i j)
  have hne : matrixSq (fun i j => factorProduct P Q i j-factorProduct P Y i j) ≠ 0 := by
    intro hz
    exact hchange ((matrixSq_sub_eq_zero _ _).mp hz).symm
  have hp := lt_of_le_of_ne hn1 (Ne.symm hne)
  have hn2 := matrixSq_nonneg (fun i j =>
    (P i e*Q j e+factorProduct R Q i j)-firstYUSlice P R Y U v f e i j)
  unfold firstYLoss
  linarith

end Proof
