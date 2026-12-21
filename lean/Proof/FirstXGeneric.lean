/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InputEntryPolynomial
public import Proof.OpeningToAuxiliary

/-!
# One common Gaussian event certifies the first actual solve

The signed frame projection contains T(0,0,0), multiplied by two nonzero signs. Its
nonvanishing therefore holds for every sign string outside the same explicit polynomial null set.
-/

@[expose] public section

open scoped BigOperators NNReal

noncomputable section

namespace Proof

theorem initialFrame_projection_entry {n r : ℕ} (hn : r ≤ n) (s : Signs r)
    (G : PlaneMatrix n) (i : Fin n) (a : Fin r) :
    frameFit G (initialFrame s) i a =
      G i ⟨a.val, by have ha := a.isLt; omega⟩ * signScalar s ⟨a.val, by omega⟩ := by
  let bit : Fin (r + 4) := ⟨a.val, by omega⟩
  let q : Fin n := ⟨a.val, by have ha := a.isLt; omega⟩
  have he : frameFit G (initialFrame s) i a =
      vecDot (G i) (signedAxis s bit.val q.val) := by
    simp only [frameFit, normalRhs, initialFrame, vecDot, bit, q, mul_comm]
  rw [he, signedAxis_eq_axisVector, vecDot_axisVector]

theorem initialG_contraction_entry {n r : ℕ} (hn : 0 < n) (s : Signs r)
    (T : Tensor n) (i j : Fin n) :
    tensorContraction T (initialG s) i j =
      T i j ⟨0, hn⟩ * signScalar s ⟨r + 1, by omega⟩ := by
  change vecDot (T i j) (signedAxis s (⟨r + 1, by omega⟩ : Fin (r + 4)).val
    (⟨0, hn⟩ : Fin n).val) = _
  rw [signedAxis_eq_axisVector, vecDot_axisVector]

/-- One nonzero input tensor coordinate forces the first projected target for every sign string. -/
theorem firstX_target_nonzero_of_entry {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (hT : T ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    frameFit (tensorContraction T (initialG s)) (initialFrame s) ≠ 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let a0 : Fin r := ⟨0, by omega⟩
  intro hz
  have he := congrFun (congrFun hz i0) a0
  have hentry : frameFit (tensorContraction T (initialG s)) (initialFrame s) i0 a0 =
      T i0 i0 i0 * signScalar s ⟨r + 1, by omega⟩ * signScalar s ⟨0, by omega⟩ := by
    calc
      _ = tensorContraction T (initialG s) i0 i0 * signScalar s ⟨0, by omega⟩ :=
        initialFrame_projection_entry hn.le s
          (fun i j => tensorContraction T (initialG s) i j) i0 a0
      _ = _ := congrArg (fun x => x * signScalar s ⟨0, by omega⟩)
        (initialG_contraction_entry (by omega) s T i0 i0)
  have hne : T i0 i0 i0 * signScalar s ⟨r + 1, by omega⟩ * signScalar s ⟨0, by omega⟩ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hT (signScalar_ne_zero s _)) (signScalar_ne_zero s _)
  exact hne (hentry.symm.trans (by simpa only [Pi.zero_apply] using he))

/-- Unconditional first-step recovery certificate on one event common to all allowed signs. -/
theorem firstX_generic_certificate {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        let q := firstXSolution hr s (inputTensor w)
        designInjective (firstXBlock r) (initial (n := n) r s) ∧
          uniqueMinimizer (inputTensor w) (firstXBlock r) (initial r s) q ∧
          residual (inputTensor w) q < residual (inputTensor w) (initial r s) ∧
          ∀ cost, ((blockUpdate (inputTensor w) (firstXBlock r) (initial r s)).run cost).1 = some
            q := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨N, hm, hnull, hgood⟩ := smoothed_tensor_entry_nonzero (by omega : 0 < r)
    base rho hrho i0 i0 i0
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s
  have hP := firstX_target_nonzero_of_entry hr hn s (inputTensor w) (hgood w hw)
  exact ⟨firstX_initial_designInjective hr hn s, firstXSolution_unique hr hn s _,
    firstX_strict_actual hr hn s _ hP, firstX_counted_update hr hn s _⟩

end Proof
