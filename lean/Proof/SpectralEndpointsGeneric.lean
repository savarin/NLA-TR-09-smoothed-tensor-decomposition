/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FrameCoordinatesGeneric
public import Proof.SlicePencilGeneric

/-!
# Both source endpoint vectors have all coordinates nonzero on one Gaussian event
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem spectral_endpoints_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        let S := (drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s)
        let D := Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s))
        ∀ V : Matrix (Fin r) (Fin r) ℝ, S * V = 1 → ∀ a : Fin r,
          (D * S) a (firstIndex r hr) ≠ 0 ∧ V.transpose a (firstIndex r hr) ≠ 0 := by
  obtain ⟨Nf, hmf, hnf, hgf⟩ := frame_endpoints_generic hr hn.le base rho hrho
  obtain ⟨Ng, hmg, hng, hgg⟩ := slice_pencils_generic (by omega : 1 < n)
    base rho hrho (fun _ : Unit => (0 : ℝ))
  refine ⟨Nf ∪ Ng, hmf.union hmg, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (Nf ∪ Ng) ≤ smoothedLaw base rho Nf + smoothedLaw base rho Ng :=
        measure_union_le Nf Ng
      _ = 0 := by rw [hnf, hng, zero_add]
  · intro w hw s S D V hSV a
    have hwf : w ∉ Nf := fun h => hw (Or.inl h)
    have hwg : w ∉ Ng := fun h => hw (Or.inr h)
    have hf := hgf w hwf s a
    have hg := (hgg w hwg s a).1
    refine ⟨?_, hf.2.2 V hSV⟩
    change (Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s)) * S)
      a (firstIndex r hr) ≠ 0
    rw [Matrix.diagonal_mul]
    exact mul_ne_zero hg hf.1

end Proof
