/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalVectorTests
public import Proof.RationalStrictGenericity
public import Proof.RecordedSlotPermutations

/-!
# One generic event for the actual pre-final prefix and physical recorded vectors

The tests are on the stored final X columns and later Y changes. Consequently no separate
rational syntax for the compensation-coordinate solves is needed. The full matrix witness
remains an explicit premise until its source induction is instantiated.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

def rationalPreFinalState (n r : ℕ) (s : Signs r) :
    Fin 3 → Fin n → Fin (width r) → RationalExpr (Entry n r) :=
  rationalPathFinal (rationalInputTensor n r) ((schedule r).dropLast)
    (rationalInitialState n r s)

def rationalRecordedX {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (j : Fin (3 * r - 1)) :
    Fin n → RationalExpr (Entry n r) :=
  fun i => rationalPreFinalState n r s 0 i (recordedSlot r hr j)

def rationalRecordedYChange {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (j : Fin (3 * r - 1)) : Fin n → RationalExpr (Entry n r) := fun i =>
  .sub (rationalPreFinalState n r s 1 i (recordedSlot r hr j))
    (rationalInitialState n r s 1 i (recordedSlot r hr j))

def RationalRecordingWitness {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (w : Draw n r) : Prop :=
  RationalStrictRegular (rationalInputTensor n r) ((schedule r).dropLast)
    (rationalInitialState n r s) w ∧
  ∀ j : Fin (3 * r - 1), rationalVectorEval (rationalRecordedX hr s j) w ≠ 0 ∧
    (r ≤ j.val → rationalVectorEval (rationalRecordedYChange hr s j) w ≠ 0)

def rationalRecordingTest {n r : ℕ} (hr : 2 ≤ r)
    (q : Signs r × Fin (3 * r - 1) × Bool) : RationalExpr (Entry n r) :=
  if q.2.2 then
    if r ≤ q.2.1.val then rationalVectorSq (rationalRecordedYChange hr q.1 q.2.1)
    else .const 1
  else rationalVectorSq (rationalRecordedX hr q.1 q.2.1)

theorem rational_recording_witness_test {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (w : Draw n r) (h : RationalRecordingWitness hr s w)
    (j : Fin (3 * r - 1)) (b : Bool) :
    (rationalRecordingTest hr (s, j, b)).ValidAt w ∧
      (rationalRecordingTest hr (s, j, b)).eval w ≠ 0 := by
  have hv := h.1.final_valid (rationalInputTensor n r) ((schedule r).dropLast)
    (rationalInitialState n r s) w
  cases b
  · refine ⟨?_, (rationalVectorSq_nonzero_iff _ w).mpr (h.2 j).1⟩
    exact rationalVectorSq_valid _ w (fun i => hv 0 i (recordedSlot r hr j))
  · by_cases hj : r ≤ j.val
    · simp only [rationalRecordingTest, ite_true, ite_eq_left hj]
      refine ⟨?_, (rationalVectorSq_nonzero_iff _ w).mpr ((h.2 j).2 hj)⟩
      exact rationalVectorSq_valid _ w (fun i => ⟨hv 1 i (recordedSlot r hr j), True.intro⟩)
    · simp only [rationalRecordingTest, ite_true, ite_eq_right hj, RationalExpr.ValidAt,
        RationalExpr.eval, ne_eq, one_ne_zero, not_false_eq_true, and_self]

/-- The checked recursion reaches its actual recorded endpoint on one sign-independent event. -/
theorem frozen_pre_final_recording_generic {n r : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (hwitness : ∀ s : Signs r, ∃ w : Draw n r, RationalRecordingWitness hr s w) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        let q := rationalFactorsEval (rationalPreFinalState n r s) w
        CertifiedPrefix (inputTensor w) ((schedule r).dropLast) (initial r s) q ∧
        ∀ j : Fin (3 * r - 1), (fun i => q 0 i (recordedSlot r hr j)) ≠ 0 ∧
          (r ≤ j.val →
            (fun i => q 1 i (recordedSlot r hr j) - initial r s 1 i (recordedSlot r hr j)) ≠ 0)
            := by
  obtain ⟨Np, hmp, hnp, hgp⟩ := frozen_pre_final_strict_generic hn base rho hrho
    (fun s => by obtain ⟨w, hw⟩ := hwitness s; exact ⟨w, hw.1⟩)
  have ht : ∀ a, ∃ w : Draw n r, (rationalRecordingTest hr a).ValidAt w ∧
      (rationalRecordingTest hr a).eval w ≠ 0 := by
    rintro ⟨s, j, b⟩
    obtain ⟨w, hw⟩ := hwitness s
    exact ⟨w, rational_recording_witness_test hr s w hw j b⟩
  obtain ⟨Nt, hmt, hnt, hgt⟩ := smoothed_rational_family_event hn base rho hrho
    (rationalRecordingTest hr) ht
  refine ⟨Np ∪ Nt, hmp.union hmt, ?_, ?_⟩
  · apply le_antisymm ?_ bot_le
    calc
      smoothedLaw base rho (Np ∪ Nt) ≤ smoothedLaw base rho Np + smoothedLaw base rho Nt :=
        measure_union_le Np Nt
      _ = 0 := by rw [hnp, hnt, zero_add]
  · intro w hw s q
    have hwp : w ∉ Np := fun h => hw (Or.inl h)
    have hwt : w ∉ Nt := fun h => hw (Or.inr h)
    refine ⟨hgp w hwp s, ?_⟩
    intro j
    have hx := (hgt w hwt (s, j, false)).2.2
    change (rationalVectorSq (rationalRecordedX hr s j)).eval w ≠ 0 at hx
    refine ⟨(rationalVectorSq_nonzero_iff _ w).mp hx, ?_⟩
    intro hj
    have hy := (hgt w hwt (s, j, true)).2.2
    simp only [rationalRecordingTest, ite_true, ite_eq_left hj] at hy
    exact (rationalVectorSq_nonzero_iff _ w).mp hy

end Proof
