/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SlicePencilGeneric
public import Proof.SliceCrossPolynomials

/-!
# A common Gaussian event for distinct nonzero slice ratios and all chosen pencils
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

def sliceLambda {n r : ℕ} (s : Signs r) (w : Draw n r) : Fin r → ℝ := fun a =>
  contractionWeights (drawMatrix w 2) (initialH s) a /
    contractionWeights (drawMatrix w 2) (initialG s) a

theorem slice_spectrum_generic {n r : ℕ} {J : Type} [Countable J] (hn : 1 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) (z : J → ℝ) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        Function.Injective (sliceLambda s w) ∧
        ∀ a : Fin r,
          contractionWeights (drawMatrix w 2) (initialG s) a ≠ 0 ∧
          contractionWeights (drawMatrix w 2) (initialH s) a ≠ 0 ∧
          sliceLambda s w a ≠ 0 ∧ ∀ j : J, 1 + z j * sliceLambda s w a ≠ 0 := by
  obtain ⟨Np, hmp, hnp, hgp⟩ := slice_pencils_generic hn base rho hrho z
  obtain ⟨Nc, hmc, hnc, hgc⟩ := slice_cross_generic hn base rho hrho
  refine ⟨Np ∪ Nc, hmp.union hmc, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (Np ∪ Nc) ≤ smoothedLaw base rho Np + smoothedLaw base rho Nc :=
        measure_union_le Np Nc
      _ = 0 := by rw [hnp, hnc, zero_add]
  · intro w hw s
    have hwp : w ∉ Np := fun h => hw (Or.inl h)
    have hwc : w ∉ Nc := fun h => hw (Or.inr h)
    have hp := hgp w hwp s
    have hc := hgc w hwc s
    constructor
    · intro a b he
      by_contra hab
      apply hc a b hab
      have hr := (div_eq_div_iff (hp a).1 (hp b).1).mp he
      nlinarith only [hr]
    · intro a
      refine ⟨(hp a).1, (hp a).2.1, div_ne_zero (hp a).2.1 (hp a).1, ?_⟩
      intro j
      have he : 1 + z j * sliceLambda s w a =
          (contractionWeights (drawMatrix w 2) (initialG s) a +
            z j * contractionWeights (drawMatrix w 2) (initialH s) a) /
              contractionWeights (drawMatrix w 2) (initialG s) a := by
        unfold sliceLambda
        field_simp [(hp a).1]
      rw [he]
      exact div_ne_zero ((hp a).2.2 j) (hp a).1

end Proof
