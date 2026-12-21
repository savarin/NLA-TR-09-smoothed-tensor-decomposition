/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SliceSpectrumGeneric
public import Proof.PrincipalCycle
public import Proof.PreparationExtraScalars

/-!
# Every principal H, J and W is invertible on one Gaussian event

The countable family covers all cycle-pair indices, including the finite frozen schedule.
The U compensation and recording replacement bases remain separate rank obligations.
-/

@[expose] public section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace Proof

def principalPencilParameter (q : Fin 3 × ℕ) : ℝ :=
  let t := pairNode prepFinalTheta q.2
  if q.1 = 0 then t else if q.1 = 1 then cycleW bStar * t else cycleW 1 * t

theorem diagonal_isUnit_of_ne_zero {r : ℕ} (d : Fin r → ℝ) (hd : ∀ a, d a ≠ 0) :
    IsUnit (Matrix.diagonal d) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun a _ => hd a))

theorem principal_diagonals_generic {n r : ℕ} (hn : 1 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        Function.Injective (sliceLambda s w) ∧
        (∀ a, sliceLambda s w a ≠ 0) ∧
        ∀ j : ℕ, let t := pairNode prepFinalTheta j
          IsUnit (cycleH (sliceLambda s w) t) ∧
          (∀ a, 1 + t * sliceLambda s w a ≠ 0) ∧
          ∀ b : Bool, let v := if b then cycleW bStar else cycleW 1
            IsUnit (cycleJ (sliceLambda s w) t v) ∧
            IsUnit (cycleWMatrix (sliceLambda s w) t v) := by
  obtain ⟨N, hm, hnull, hg⟩ := slice_spectrum_generic hn base rho hrho principalPencilParameter
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s
  have hs := hg w hw s
  refine ⟨hs.1, fun a => (hs.2 a).2.2.1, ?_⟩
  intro j
  let t := pairNode prepFinalTheta j
  have hH : ∀ a, 1 + t * sliceLambda s w a ≠ 0 := by
    intro a
    exact (hs.2 a).2.2.2 (0, j)
  refine ⟨diagonal_isUnit_of_ne_zero _ hH, hH, ?_⟩
  intro b
  let v := if b then cycleW bStar else cycleW 1
  have hJ : ∀ a, 1 + v * t * sliceLambda s w a ≠ 0 := by
    intro a
    cases b
    · exact (hs.2 a).2.2.2 (2, j)
    · exact (hs.2 a).2.2.2 (1, j)
  refine ⟨diagonal_isUnit_of_ne_zero _ hJ, ?_⟩
  exact diagonal_isUnit_of_ne_zero _ (fun a => div_ne_zero (hJ a) (hH a))

end Proof
