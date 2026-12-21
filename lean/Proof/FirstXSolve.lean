/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrameProjection

/-!
# The first coupled X solve

Section 2's g slice and u slice use the orthogonal frame [F,f]. The first G column also
contributes to u; this is an invertible change of the free coefficient variables.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def augmentFrame {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ) :
    Fin n → Fin (r + 1) → ℝ := fun i => Fin.snoc (F i) (f i)

/-- Adjoining an orthogonal unit column preserves orthonormality of the frame. -/
theorem augmentFrame_gram {n r : ℕ} (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (hF : gramMatrix F = 1) (hf : vecSq f = 1)
    (horth : ∀ j, (∑ i, F i j * f i) = 0) : gramMatrix (augmentFrame F f) = 1 := by
  funext j l
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa [gramMatrix, augmentFrame, vecSq, pow_two, Matrix.one_apply] using hf
    · simpa [gramMatrix, augmentFrame, mul_comm, Matrix.one_apply,
        (Fin.castSucc_ne_last l).symm] using horth l
  · refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa [gramMatrix, augmentFrame, Matrix.one_apply, Fin.castSucc_ne_last] using horth j
    · have he := congrFun (congrFun hF j) l
      simpa [gramMatrix, augmentFrame, Matrix.one_apply, Fin.castSucc_inj] using he

def firstCoupling {n r : ℕ} (e : Fin r) (X : Fin n → Fin r → ℝ) : Fin n → Fin r → ℝ :=
  fun i l => if l = e then X i e else 0

def firstXCoefficients {n r : ℕ} (e : Fin r) (X U : Fin n → Fin r → ℝ)
    (v : Fin n → ℝ) : Fin n → Fin (r + 1) → ℝ :=
  fun i => Fin.snoc (fun l => U i l+firstCoupling e X i l) (v i)

def firstXLoss {n r : ℕ} (G H : PlaneMatrix n) (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) : ℝ :=
  frameLoss G F X+frameLoss H (augmentFrame F f) (firstXCoefficients e X U v)

def firstXTargetU {n r : ℕ} (G H : PlaneMatrix n) (F : Fin n → Fin r → ℝ)
    (e : Fin r) : Fin n → Fin r → ℝ :=
  fun i l => frameFit H F i l-firstCoupling e (frameFit G F) i l

def firstXTargetV {n : ℕ} (H : PlaneMatrix n) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, H i j*f j

/-- The displayed first-solve factors realize both independent orthogonal coefficient targets. -/
theorem firstX_target_coefficients {n r : ℕ} (G H : PlaneMatrix n)
    (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (e : Fin r) :
    firstXCoefficients e (frameFit G F) (firstXTargetU G H F e) (firstXTargetV H f) =
      frameFit H (augmentFrame F f) := by
  funext i l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · simp only [firstXCoefficients, Fin.snoc_last, firstXTargetV, frameFit, normalRhs,
      augmentFrame]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  · simp only [firstXCoefficients, Fin.snoc_castSucc, firstXTargetU, sub_add_cancel,
      frameFit, normalRhs, augmentFrame]

/-- Completion of the entire two-slice first-X objective. -/
theorem firstX_completion {n r : ℕ} (G H : PlaneMatrix n) (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hF : gramMatrix F = 1) (hf : vecSq f = 1)
    (horth : ∀ j, (∑ i, F i j * f i) = 0) :
    firstXLoss G H F f e X U v =
      firstXLoss G H F f e (frameFit G F) (firstXTargetU G H F e) (firstXTargetV H f) +
      matrixSq (fun i l => X i l-frameFit G F i l) +
      matrixSq (fun i l => firstXCoefficients e X U v i l-frameFit H (augmentFrame F f) i l) := by
  unfold firstXLoss
  rw [firstX_target_coefficients, frame_completion G F X hF,
    frame_completion H (augmentFrame F f) (firstXCoefficients e X U v)
      (augmentFrame_gram F f hF hf horth)]
  ring

@[simp] theorem frameFit_augment_castSucc {n r : ℕ} (H : PlaneMatrix n)
    (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (i : Fin n) (l : Fin r) :
    frameFit H (augmentFrame F f) i l.castSucc = frameFit H F i l := by
  simp only [frameFit, normalRhs, augmentFrame, Fin.snoc_castSucc]

@[simp] theorem frameFit_augment_last {n r : ℕ} (H : PlaneMatrix n)
    (F : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (i : Fin n) :
    frameFit H (augmentFrame F f) i (Fin.last r) = firstXTargetV H f i := by
  simp only [frameFit, normalRhs, augmentFrame, Fin.snoc_last, firstXTargetV]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem firstX_minimizes {n r : ℕ} (G H : PlaneMatrix n) (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hF : gramMatrix F = 1) (hf : vecSq f = 1)
    (horth : ∀ j, (∑ i, F i j * f i) = 0) :
    firstXLoss G H F f e (frameFit G F) (firstXTargetU G H F e) (firstXTargetV H f) ≤
      firstXLoss G H F f e X U v := by
  rw [firstX_completion G H F f e X U v hF hf horth]
  have h1 := matrixSq_nonneg (fun i l => X i l-frameFit G F i l)
  have h2 := matrixSq_nonneg (fun i l =>
    firstXCoefficients e X U v i l-frameFit H (augmentFrame F f) i l)
  linarith

/-- The displayed first-X factors are the unique simultaneous minimizers of the two slice losses. -/
theorem firstX_unique {n r : ℕ} (G H : PlaneMatrix n) (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hF : gramMatrix F = 1) (hf : vecSq f = 1)
    (horth : ∀ j, (∑ i, F i j * f i) = 0) :
    firstXLoss G H F f e X U v =
      firstXLoss G H F f e (frameFit G F) (firstXTargetU G H F e) (firstXTargetV H f) ↔
      X = frameFit G F ∧ U = firstXTargetU G H F e ∧ v = firstXTargetV H f := by
  constructor
  · intro he
    have hc := firstX_completion G H F f e X U v hF hf horth
    have h1 := matrixSq_nonneg (fun i l => X i l-frameFit G F i l)
    have h2 := matrixSq_nonneg (fun i l =>
      firstXCoefficients e X U v i l-frameFit H (augmentFrame F f) i l)
    have hz1 : matrixSq (fun i l => X i l-frameFit G F i l) = 0 := by linarith
    have hz2 : matrixSq (fun i l =>
        firstXCoefficients e X U v i l-frameFit H (augmentFrame F f) i l) = 0 := by linarith
    have hx := (matrixSq_sub_eq_zero _ _).mp hz1
    have hu := (matrixSq_sub_eq_zero _ _).mp hz2
    refine ⟨hx, ?_, ?_⟩
    · funext i l
      have hh := congrFun (congrFun hu i) l.castSucc
      simp only [firstXCoefficients, Fin.snoc_castSucc, frameFit_augment_castSucc] at hh
      rw [hx] at hh
      unfold firstXTargetU
      linarith
    · funext i
      have hh := congrFun (congrFun hu i) (Fin.last r)
      simpa only [firstXCoefficients, Fin.snoc_last, frameFit_augment_last] using hh
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The first X fit is strict whenever its g-slice coefficient target is nonzero. -/
theorem firstX_strict {n r : ℕ} (G H : PlaneMatrix n) (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (hF : gramMatrix F = 1) (hf : vecSq f = 1)
    (horth : ∀ j, (∑ i, F i j * f i) = 0) (hP : frameFit G F ≠ 0) :
    firstXLoss G H F f e (frameFit G F) (firstXTargetU G H F e) (firstXTargetV H f) <
      firstXLoss G H F f e 0 0 0 := by
  apply lt_of_le_of_ne (firstX_minimizes G H F f e 0 0 0 hF hf horth)
  intro he
  have hx := ((firstX_unique G H F f e 0 0 0 hF hf horth).mp he.symm).1
  exact hP hx.symm

end Proof
