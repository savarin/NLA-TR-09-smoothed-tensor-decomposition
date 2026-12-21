/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessContractions

/-!
# The corrected full matrix witness certifies the actual opening solves
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem witnessPoint_opening {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) (hd : delta ≠ 0) :
    ∃ h : OpeningCertificate hr s (inputTensor (witnessPoint n r hr s delta)),
      h.Q = witnessB (initialFrame s) (initialExtra s) (firstIndex r hr) ∧
      h.c = (fun a => if a = firstIndex r hr then 2 else 0) := by
  let w := witnessPoint n r hr s delta
  have hP : Function.Injective (designImage (openingP s (inputTensor w))) := by
    rw [witnessPoint_P hr hn s delta]
    exact witnessA_injective hn.le
  have hR : Function.Injective (designImage (openingR hr s (inputTensor w))) := by
    rw [witnessPoint_R hr hn s delta]
    exact witnessA_injective hn.le
  have hH : Function.Injective (designImage
      (frameFit (tensorContraction (inputTensor w) (initialH s)) (initialFrame s))) := by
    rw [witnessPoint_hFrame hr hn s delta]
    exact scaleFactor_injective delta _ hd (witnessA_injective hn.le)
  obtain ⟨Q, hG, hU, hQ⟩ := opening_slice_coordinates hr s w hP
  have hQB : Q = witnessB (initialFrame s) (initialExtra s) (firstIndex r hr) := by
    apply factorProduct_right_injective (fun i a => witnessA n r i a)
      (witnessA_injective hn.le)
    have hg : tensorContraction (inputTensor w) (initialG s) =
        factorProduct (openingP s (inputTensor w)) Q := hG
    rw [witnessPoint_P hr hn s delta] at hg
    exact hg.symm.trans (witnessPoint_g hr hn s delta)
  rw [hQB] at hG hU hQ
  have hc : designImage (openingR hr s (inputTensor w))
      (fun a => if a = firstIndex r hr then 2 else 0) = openingV s (inputTensor w) := by
    rw [witnessPoint_R hr hn s delta, witnessPoint_V hr hn s delta]
    exact witness_coordinate_two_e _ _
  have hchange : factorProduct (openingP s (inputTensor w)) (initialFrame s) ≠
      factorProduct (openingP s (inputTensor w))
        (witnessB (initialFrame s) (initialExtra s) (firstIndex r hr)) := by
    intro he
    have hFB := factorProduct_right_injective _ hP he
    have hz : initialExtra (n := n) s = 0 := by
      funext i
      have hx := congrFun (congrFun hFB i) (firstIndex r hr)
      simp only [witnessB, ite_true] at hx
      change initialExtra s i = 0
      linarith only [hx]
    have hu := initialExtra_unit hn s
    rw [hz] at hu
    simp only [vecSq, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero] at hu
    exact zero_ne_one hu
  exact ⟨⟨_, _, hP, hR, hH, hc, hG, hU, hQ, hchange⟩, rfl, rfl⟩

theorem witnessA_first_row {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (a : Fin r) :
    witnessA n r ⟨0, by omega⟩ a = if a = firstIndex r hr then 1 else 0 := by
  have hb : a.val < r + 4 := by omega
  simp [witnessA, initialFrame, signedAxis, hb, firstIndex, Fin.ext_iff, eq_comm]

theorem witnessPoint_preparation_entry {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (delta : ℝ) (hd : delta ≠ 0) :
    inputTensor (witnessPoint n r hr s delta) ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0 := by
  let w := witnessPoint n r hr s delta
  have hv : tensorContraction (inputTensor w) (initialH s) ⟨0, by omega⟩ ⟨r, hn⟩ =
      delta * signScalar s ⟨r, by omega⟩ := by
    rw [witnessPoint_h hr hn s delta]
    simp only [factorProduct, scaleFactor, witnessA_first_row hr hn, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      witnessB, initialFrame_extra_row hn s, zero_add]
    simp only [initialExtra, signedAxis, show r < r + 4 by omega, dite_true, ite_true,
      signScalar]
  intro hz
  rw [initialH_contraction_entry (by omega) s, hz, zero_mul] at hv
  exact (mul_ne_zero hd (signScalar_ne_zero s _)) hv.symm

end Proof
