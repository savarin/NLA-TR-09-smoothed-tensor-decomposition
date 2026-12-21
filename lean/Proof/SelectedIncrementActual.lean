/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SelectedIncrementObjective

/-!
# Certified later auxiliary updates

An attainable matrix increment gives the unique strict full-width update and advances
the full tensor plane residual, without changing any frozen contribution.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem selected_increment_x_actual {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 0)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (herror : ∀ i j t, T i j t - fitted p i j t = R i j t + theta * M i j * (h t - slope * g t))
    (Q : Fin n → Fin d → ℝ)
    (hinj : Function.Injective (designImage (selectedMode b p E 1)))
    (hfit : factorProduct Q (selectedMode b p E 1) =
      (fun i j => factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j + planeTarget
        theta slope a M i j))
    (htheta : 0 < theta) (ha : a ≠ slope) (hM : M ≠ 0) :
    let q := replaceSelected b p E Q
    designInjective b p ∧ uniqueMinimizer T b p q ∧
      (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧
      residual T q < residual T p ∧
      ∀ i j t, T i j t - fitted q i j t =
        R i j t + (theta * projectionFactor slope a) * M i j * (h t - a * g t) := by
  let delta := fun A : Fin n → Fin d → ℝ =>
    (fun i j => factorProduct A (selectedMode b p E 1) i j - factorProduct (selectedFactor b p E)
      (selectedMode b p E 1) i j)
  have htarget : delta Q = planeTarget theta slope a M := by
    funext i j
    have he := congrFun (congrFun hfit i) j
    change factorProduct Q (selectedMode b p E 1) i j - factorProduct (selectedFactor b p E)
      (selectedMode b p E 1) i j = _
    linarith only [he]
  have hobj : ∀ A, residual T (replaceSelected b p E A) =
      tensorSq R + planeLoss theta slope a M (delta A) := by
    intro A
    exact selected_increment_objective_x T b p E hm R g h theta slope a M
      hg hh hgh hRg hRh hz herror A
  have hd : designInjective b p := selected_plane_design_x b p E hm
    (fun t => g t + a * h t) hz (planeDirection_nonzero g h a hg hgh) hinj
  have hu : uniqueMinimizer T b p (replaceSelected b p E Q) := by
    apply replaceSelected_unique_of_loss T b p E Q
      (fun A => planeLoss theta slope a M (delta A)) (tensorSq R) hobj
    · intro A
      rw [htarget]
      exact plane_projection_minimizes theta slope a M (delta A)
    · intro A he
      rw [htarget] at he
      have ha := (plane_projection_eq_iff theta slope a M (delta A)).mp he
      have hp : factorProduct A (selectedMode b p E 1) = factorProduct Q (selectedMode b p E 1) :=
        by
        funext i j
        have h1 := congrFun (congrFun ha i) j
        have h2 := congrFun (congrFun htarget i) j
        change factorProduct A (selectedMode b p E 1) i j - factorProduct (selectedFactor b p E)
          (selectedMode b p E 1) i j = _ at h1
        change factorProduct Q (selectedMode b p E 1) i j - factorProduct (selectedFactor b p E)
          (selectedMode b p E 1) i j = _ at h2
        linarith only [h1, h2]
      exact factorProduct_left_injective _ hinj hp
  refine ⟨hd, hu, ?_, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T b p _ hd hu cost
  · apply replaceSelected_strict_of_loss T b p E Q
      (fun A => planeLoss theta slope a M (delta A)) (tensorSq R) hobj
    have hold : delta (selectedFactor b p E) = 0 := by
      funext i j
      change factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j - factorProduct
        (selectedFactor b p E) (selectedMode b p E 1) i j = 0
      ring
    rw [htarget, hold]
    exact plane_projection_strict theta slope a M htheta ha hM
  · intro i j t
    have hf := fitted_replaceSelected_x b p E Q hm
      (fun t => g t + a * h t) hz i j t
    rw [factorProduct_sub_left] at hf
    have hp := congrFun (congrFun htarget i) j
    change factorProduct Q (selectedMode b p E 1) i j - factorProduct (selectedFactor b p E)
      (selectedMode b p E 1) i j = planeTarget theta slope a M i j at hp
    dsimp only at hf
    rw [hp] at hf
    rw [hf]
    have he := herror i j t
    have hid := plane_tensor_after_target (R i j t) theta slope a (M i j) (g t) (h t)
    unfold planeTarget
    linarith only [he, hid]

theorem selected_increment_y_actual {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 1)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (herror : ∀ i j t, T i j t - fitted p i j t = R i j t + theta * M i j * (h t - slope * g t))
    (Q : Fin n → Fin d → ℝ)
    (hinj : Function.Injective (designImage (selectedMode b p E 0)))
    (hfit : factorProduct (selectedMode b p E 0) Q =
      (fun i j => factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j + planeTarget
        theta slope a M i j))
    (htheta : 0 < theta) (ha : a ≠ slope) (hM : M ≠ 0) :
    let q := replaceSelected b p E Q
    designInjective b p ∧ uniqueMinimizer T b p q ∧
      (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧
      residual T q < residual T p ∧
      ∀ i j t, T i j t - fitted q i j t =
        R i j t + (theta * projectionFactor slope a) * M i j * (h t - a * g t) := by
  let delta := fun A : Fin n → Fin d → ℝ =>
    (fun i j => factorProduct (selectedMode b p E 0) A i j - factorProduct (selectedMode b p E 0)
      (selectedFactor b p E) i j)
  have htarget : delta Q = planeTarget theta slope a M := by
    funext i j
    have he := congrFun (congrFun hfit i) j
    change factorProduct (selectedMode b p E 0) Q i j - factorProduct (selectedMode b p E 0)
      (selectedFactor b p E) i j = _
    linarith only [he]
  have hobj : ∀ A, residual T (replaceSelected b p E A) =
      tensorSq R + planeLoss theta slope a M (delta A) := by
    intro A
    exact selected_increment_objective_y T b p E hm R g h theta slope a M
      hg hh hgh hRg hRh hz herror A
  have hd : designInjective b p := selected_plane_design_y b p E hm
    (fun t => g t + a * h t) hz (planeDirection_nonzero g h a hg hgh) hinj
  have hu : uniqueMinimizer T b p (replaceSelected b p E Q) := by
    apply replaceSelected_unique_of_loss T b p E Q
      (fun A => planeLoss theta slope a M (delta A)) (tensorSq R) hobj
    · intro A
      rw [htarget]
      exact plane_projection_minimizes theta slope a M (delta A)
    · intro A he
      rw [htarget] at he
      have ha := (plane_projection_eq_iff theta slope a M (delta A)).mp he
      have hp : factorProduct (selectedMode b p E 0) A = factorProduct (selectedMode b p E 0) Q :=
        by
        funext i j
        have h1 := congrFun (congrFun ha i) j
        have h2 := congrFun (congrFun htarget i) j
        change factorProduct (selectedMode b p E 0) A i j - factorProduct (selectedMode b p E 0)
          (selectedFactor b p E) i j = _ at h1
        change factorProduct (selectedMode b p E 0) Q i j - factorProduct (selectedMode b p E 0)
          (selectedFactor b p E) i j = _ at h2
        linarith only [h1, h2]
      exact factorProduct_right_injective _ hinj hp
  refine ⟨hd, hu, ?_, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T b p _ hd hu cost
  · apply replaceSelected_strict_of_loss T b p E Q
      (fun A => planeLoss theta slope a M (delta A)) (tensorSq R) hobj
    have hold : delta (selectedFactor b p E) = 0 := by
      funext i j
      change factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j - factorProduct
        (selectedMode b p E 0) (selectedFactor b p E) i j = 0
      ring
    rw [htarget, hold]
    exact plane_projection_strict theta slope a M htheta ha hM
  · intro i j t
    have hf := fitted_replaceSelected_y b p E Q hm
      (fun t => g t + a * h t) hz i j t
    rw [factorProduct_sub_right] at hf
    have hp := congrFun (congrFun htarget i) j
    change factorProduct (selectedMode b p E 0) Q i j - factorProduct (selectedMode b p E 0)
      (selectedFactor b p E) i j = planeTarget theta slope a M i j at hp
    dsimp only at hf
    rw [hp] at hf
    rw [hf]
    have he := herror i j t
    have hid := plane_tensor_after_target (R i j t) theta slope a (M i j) (g t) (h t)
    unfold planeTarget
    linarith only [he, hid]

end Proof
