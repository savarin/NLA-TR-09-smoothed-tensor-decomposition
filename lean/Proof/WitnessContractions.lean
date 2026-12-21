/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessDraw

/-!
# Opening contractions at the corrected full matrix witness
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem witnessPoint_g {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    tensorContraction (inputTensor (witnessPoint n r hr s delta)) (initialG s) =
      factorProduct (fun i a => witnessA n r i a)
        (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
  rw [inputTensor_contraction, witnessPoint_A, witnessPoint_B,
    (witnessPoint_prescriptions hr hn s delta).1]
  ext i j
  simp only [signalSlice_apply, Matrix.of_apply, mul_one, factorProduct]

theorem witnessPoint_u {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    tensorContraction (inputTensor (witnessPoint n r hr s delta)) (initialU s) =
      factorProduct (scaleOneColumn (fun i a => witnessA n r i a) (firstIndex r hr) 2)
        (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
  rw [inputTensor_contraction, witnessPoint_A, witnessPoint_B,
    (witnessPoint_prescriptions hr hn s delta).2.2]
  ext i j
  simp only [signalSlice_apply, Matrix.of_apply, factorProduct]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a = firstIndex r hr
  · simp only [ha, ite_true, scaleOneColumn]
    ring
  · simp only [ite_eq_right ha, scaleOneColumn]
    ring

theorem witnessPoint_h {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    tensorContraction (inputTensor (witnessPoint n r hr s delta)) (initialH s) =
      factorProduct (scaleFactor delta (fun i a => witnessA n r i a))
        (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
  rw [inputTensor_contraction, witnessPoint_A, witnessPoint_B,
    (witnessPoint_prescriptions hr hn s delta).2.1]
  ext i j
  simp only [signalSlice_apply, Matrix.of_apply, factorProduct, scaleFactor]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem witnessPoint_P {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    openingP s (inputTensor (witnessPoint n r hr s delta)) =
      (fun i a => witnessA n r i a) := by
  unfold openingP
  rw [witnessPoint_g hr hn s delta]
  exact witness_signal_frame_fit _ _ _ _ (initialFrame_gram hn.le s)
    (initialFrame_extra_orthogonal hn s)

theorem witnessPoint_R {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    openingR hr s (inputTensor (witnessPoint n r hr s delta)) =
      (fun i a => witnessA n r i a) := by
  unfold openingR
  rw [witnessPoint_g hr hn s delta, witnessPoint_u hr hn s delta]
  exact witness_firstX_U _ _ _ _ (initialFrame_gram hn.le s)
    (initialFrame_extra_orthogonal hn s)

theorem witnessPoint_V {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    openingV s (inputTensor (witnessPoint n r hr s delta)) =
      (fun i => 2 * witnessA n r i (firstIndex r hr)) := by
  unfold openingV
  rw [witnessPoint_u hr hn s delta]
  exact witness_firstX_V _ _ _ _ (initialExtra_unit hn s)
    (initialFrame_extra_orthogonal hn s)

theorem witnessPoint_hFrame {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) :
    frameFit (tensorContraction (inputTensor (witnessPoint n r hr s delta)) (initialH s))
      (initialFrame s) = scaleFactor delta (fun i a => witnessA n r i a) := by
  rw [witnessPoint_h hr hn s delta]
  exact witness_signal_frame_fit _ _ _ _ (initialFrame_gram hn.le s)
    (initialFrame_extra_orthogonal hn s)

end Proof
