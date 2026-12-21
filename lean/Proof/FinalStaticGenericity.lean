/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FinalRationalCaptures
public import Proof.SpectralEndpointsGeneric
public import Proof.PrincipalDiagonalGeneric

/-!
# All static generic conditions for the final solve on one Gaussian event

Only the actual final plane invariant and the nonzero physical capture coefficients/formulas
remain as trajectory premises. Input ranks, ratio separation, endpoint coordinates, node
separation and all denominators are derived on the same sign-independent event.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

def firstPairNodes (r : ℕ) : Fin r → ℝ := fun j => pairNode prepFinalTheta j.val

def laterPairNodes (r : ℕ) : Fin (2 * r - 1) → ℝ :=
  fun j => pairNode prepFinalTheta (r + j.val)

theorem firstPairNodes_injective (r : ℕ) : Function.Injective (firstPairNodes r) := by
  intro i j he
  exact Fin.ext (pairNode_injective prepFinalTheta prepFinalTheta_pos he)

theorem laterPairNodes_injective (r : ℕ) : Function.Injective (laterPairNodes r) := by
  intro i j he
  have hv := pairNode_injective prepFinalTheta prepFinalTheta_pos he
  exact Fin.ext (Nat.add_left_cancel hv)

/-- Every remaining final-solve assumption is an explicit assertion about the actual trajectory. -/
theorem final_static_generic {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        let S := (drawMatrix w 1).transpose * Matrix.of (initialFrame (n := n) s)
        let D := Matrix.diagonal (contractionWeights (drawMatrix w 2) (initialG s))
        ∀ V : Matrix (Fin r) (Fin r) ℝ, S * V = 1 →
        let p := fun a => (D * S) a (firstIndex r hr)
        let q := fun a => V.transpose a (firstIndex r hr)
        ∀ state : Factors n (width r), ∀ theta : ℝ, 0 < theta →
        (∀ i j t, inputTensor w i j t - fitted state i j t =
          threeSliceRemainder (inputTensor w) (initialG s) (initialH s) (initialU s) i j t +
            theta * tensorContraction (inputTensor w) (initialH s) i j * initialH s t) →
        ∀ c : Fin r → ℝ, ∀ cl dl : Fin (2 * r - 1) → ℝ,
        (∀ j, c j ≠ 0) → (∀ j, cl j ≠ 0) → (∀ j, dl j ≠ 0) →
        RationalCaptured hr state (drawMatrix w 0) (drawMatrix w 1) p q (sliceLambda s w)
          (initialExtra s) (firstPairNodes r) (laterPairNodes r) c cl dl →
        ∃ next, ActualStep (inputTensor w) (finalBlock r) state next ∧
          residual (inputTensor w) next = 0 := by
  obtain ⟨No, hmo, hno, hgo⟩ := opening_generic_certificate hr hn base rho hrho
  obtain ⟨Nd, hmd, hnd, hgd⟩ := principal_diagonals_generic (by omega : 1 < n) base rho hrho
  obtain ⟨Ne, hme, hne, hge⟩ := spectral_endpoints_generic hr hn base rho hrho
  refine ⟨No ∪ (Nd ∪ Ne), hmo.union (hmd.union hme), ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (No ∪ (Nd ∪ Ne)) ≤
          smoothedLaw base rho No + smoothedLaw base rho (Nd ∪ Ne) := measure_union_le _ _
      _ ≤ smoothedLaw base rho No + (smoothedLaw base rho Nd + smoothedLaw base rho Ne) :=
        add_le_add (le_refl (smoothedLaw base rho No)) (measure_union_le Nd Ne)
      _ = 0 := by rw [hno, hnd, hne, zero_add, zero_add]
  · intro w hw s S D V hSV p q state theta htheta herror c cl dl hc hcl hdl hcap
    have hwo : w ∉ No := fun h => hw (Or.inl h)
    have hwd : w ∉ Nd := fun h => hw (Or.inr (Or.inl h))
    have hwe : w ∉ Ne := fun h => hw (Or.inr (Or.inr h))
    obtain ⟨h⟩ := hgo w hwo s
    have hd := hgd w hwd s
    have he := hge w hwe s V hSV
    have hp : ∀ a, p a ≠ 0 := fun a => (he a).1
    have hq : ∀ a, q a ≠ 0 := fun a => (he a).2
    have hdf : ∀ j a, 1 + firstPairNodes r j * sliceLambda s w a ≠ 0 := by
      intro j a
      exact (hd.2.2 j.val).2.1 a
    have hdl' : ∀ j a, 1 + laterPairNodes r j * sliceLambda s w a ≠ 0 := by
      intro j a
      exact (hd.2.2 (r + j.val)).2.1 a
    exact final_from_rational_captures hr hn s w h state theta htheta herror p q
      (sliceLambda s w) hp hq hd.1 hd.2.1 (firstPairNodes r) (firstPairNodes_injective r)
      (laterPairNodes r) (laterPairNodes_injective r) hdf hdl' c cl dl hc hcl hdl hcap

end Proof
