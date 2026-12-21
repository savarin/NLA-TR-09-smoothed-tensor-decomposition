/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryFirstActual

/-!
# Attainable auxiliary fits in actual selected blocks

After the first frame projection, every auxiliary fit attains its unrestricted matrix target.
The full-objective identity certifies injectivity, uniqueness, strictness, and counted execution.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- Every attainable X target gives a complete actual block certificate. -/
theorem selected_plane_x_actual {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 0)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (hbase : ∀ i j t, T i j t - fitted p i j t +
      factorProduct (selectedFactor b p E) (selectedMode b p E 1) i j * (g t + a * h t) =
        R i j t + theta * M i j * (h t - slope * g t))
    (Q : Fin n → Fin d → ℝ)
    (hinj : Function.Injective (designImage (selectedMode b p E 1)))
    (hfit : factorProduct Q (selectedMode b p E 1) = planeTarget theta slope a M)
    (hchange : factorProduct (selectedFactor b p E) (selectedMode b p E 1) ≠
      planeTarget theta slope a M) :
    let q := replaceSelected b p E Q
    designInjective b p ∧ uniqueMinimizer T b p q ∧
      (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧ residual T q < residual T p := by
  have hobj : ∀ A, residual T (replaceSelected b p E A) = tensorSq R +
      planeFactorLoss theta slope a M A (selectedMode b p E 1) := by
    intro A
    exact selected_plane_objective_x T b p E hm R g h theta slope a M
      hg hh hgh hRg hRh hz hbase A
  have hd : designInjective b p :=
    selected_plane_design_x b p E hm (fun t => g t + a * h t) hz
      (planeDirection_nonzero g h a hg hgh) hinj
  have hu : uniqueMinimizer T b p (replaceSelected b p E Q) := by
    apply replaceSelected_unique_of_loss T b p E Q
      (fun A => planeFactorLoss theta slope a M A (selectedMode b p E 1)) (tensorSq R) hobj
    · intro A
      exact auxiliary_x_minimizes theta slope a M Q (selectedMode b p E 1) A hfit
    · intro A he
      exact (auxiliary_x_unique theta slope a M Q (selectedMode b p E 1) A hinj hfit).mp he
  refine ⟨hd, hu, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T b p _ hd hu cost
  · apply replaceSelected_strict_of_loss T b p E Q
      (fun A => planeFactorLoss theta slope a M A (selectedMode b p E 1)) (tensorSq R) hobj
    exact auxiliary_x_strict theta slope a M Q (selectedMode b p E 1)
      (selectedFactor b p E) hfit hchange

/-- Every attainable Y target gives a complete actual block certificate. -/
theorem selected_plane_y_actual {n k d : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) (E : Fin d ≃ {l // l ∈ b.columns}) (hm : b.mode = 1)
    (R : Tensor n) (g h : Fin n → ℝ) (theta slope a : ℝ) (M : PlaneMatrix n)
    (hg : vecSq g = 1) (hh : vecSq h = 1) (hgh : vecDot g h = 0)
    (hRg : ∀ i j, vecDot (R i j) g = 0) (hRh : ∀ i j, vecDot (R i j) h = 0)
    (hz : ∀ l t, p 2 t (E l).val = g t + a * h t)
    (hbase : ∀ i j t, T i j t - fitted p i j t +
      factorProduct (selectedMode b p E 0) (selectedFactor b p E) i j * (g t + a * h t) =
        R i j t + theta * M i j * (h t - slope * g t))
    (Q : Fin n → Fin d → ℝ)
    (hinj : Function.Injective (designImage (selectedMode b p E 0)))
    (hfit : factorProduct (selectedMode b p E 0) Q = planeTarget theta slope a M)
    (hchange : factorProduct (selectedMode b p E 0) (selectedFactor b p E) ≠
      planeTarget theta slope a M) :
    let q := replaceSelected b p E Q
    designInjective b p ∧ uniqueMinimizer T b p q ∧
      (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧ residual T q < residual T p := by
  have hobj : ∀ A, residual T (replaceSelected b p E A) = tensorSq R +
      planeFactorLoss theta slope a M (selectedMode b p E 0) A := by
    intro A
    exact selected_plane_objective_y T b p E hm R g h theta slope a M
      hg hh hgh hRg hRh hz hbase A
  have hd : designInjective b p :=
    selected_plane_design_y b p E hm (fun t => g t + a * h t) hz
      (planeDirection_nonzero g h a hg hgh) hinj
  have hu : uniqueMinimizer T b p (replaceSelected b p E Q) := by
    apply replaceSelected_unique_of_loss T b p E Q
      (fun A => planeFactorLoss theta slope a M (selectedMode b p E 0) A) (tensorSq R) hobj
    · intro A
      exact auxiliary_y_minimizes theta slope a M (selectedMode b p E 0) Q A hfit
    · intro A he
      exact (auxiliary_y_unique theta slope a M (selectedMode b p E 0) Q A hinj hfit).mp he
  refine ⟨hd, hu, ?_, ?_⟩
  · intro cost
    exact blockUpdate_of_uniqueMinimizer T b p _ hd hu cost
  · apply replaceSelected_strict_of_loss T b p E Q
      (fun A => planeFactorLoss theta slope a M (selectedMode b p E 0) A) (tensorSq R) hobj
    exact auxiliary_y_strict theta slope a M (selectedMode b p E 0) Q
      (selectedFactor b p E) hfit hchange

end Proof
