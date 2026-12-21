/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FinalRationalCaptures
public import Proof.RationalRecordingGenericity

/-!
# Physical recorded vectors force every interpolation capture scalar to be nonzero
-/

@[expose] public section

noncomputable section

namespace Proof

def RecordedNonzero {n r : ℕ} (hr : 2 ≤ r) (state : Factors n (width r))
    (f : Fin n → ℝ) : Prop := ∀ j : Fin (3 * r - 1),
  (fun i => state 0 i (recordedSlot r hr j)) ≠ 0 ∧
    (r ≤ j.val → (fun i => state 1 i (recordedSlot r hr j) - f i) ≠ 0)

theorem finalRecorded_first_slot {r : ℕ} (hr : 2 ≤ r) (j : Fin r) :
    (finalRecordedEquiv r hr (.inl j)).val =
      recordedSlot r hr ⟨j.val, by have hj := j.isLt; omega⟩ := by
  apply Fin.ext
  rfl

theorem finalRecorded_later_slot {r : ℕ} (hr : 2 ≤ r) (j : Fin (2 * r - 1)) :
    (finalRecordedEquiv r hr (.inr j)).val =
      recordedSlot r hr ⟨r + j.val, by have hj := j.isLt; omega⟩ := by
  apply Fin.ext
  rfl

theorem RationalCaptured.scales_ne_zero {n r : ℕ} (hr : 2 ≤ r)
    (state : Factors n (width r)) (A B : Fin n → Fin r → ℝ)
    (p q lambda : Fin r → ℝ) (f : Fin n → ℝ)
    (first : Fin r → ℝ) (later : Fin (2 * r - 1) → ℝ)
    (c : Fin r → ℝ) (cl dl : Fin (2 * r - 1) → ℝ)
    (hcap : RationalCaptured hr state A B p q lambda f first later c cl dl)
    (hnz : RecordedNonzero hr state f) :
    (∀ j, c j ≠ 0) ∧ (∀ j, cl j ≠ 0) ∧ (∀ j, dl j ≠ 0) := by
  constructor
  · intro j hz
    let k : Fin (3 * r - 1) := ⟨j.val, by have hj := j.isLt; omega⟩
    apply (hnz k).1
    funext i
    have hx := (hcap.1 j i).1
    rw [finalRecorded_first_slot hr j] at hx
    change state 0 i (recordedSlot r hr k) = 0
    rw [hx, hz, zero_mul]
  · constructor
    · intro j hz
      let k : Fin (3 * r - 1) := ⟨r + j.val, by have hj := j.isLt; omega⟩
      apply (hnz k).1
      funext i
      have hx := (hcap.2 j i).1
      rw [finalRecorded_later_slot hr j] at hx
      change state 0 i (recordedSlot r hr k) = 0
      rw [hx, hz, zero_mul]
    · intro j hz
      let k : Fin (3 * r - 1) := ⟨r + j.val, by have hj := j.isLt; omega⟩
      apply (hnz k).2 (by change r ≤ r + j.val; omega)
      funext i
      have hy := (hcap.2 j i).2
      rw [finalRecorded_later_slot hr j] at hy
      change state 1 i (recordedSlot r hr k) - f i = 0
      rw [hy, hz, zero_mul, add_zero, sub_self]

theorem recordedNonzero_of_initial_difference {n r : ℕ} (hr : 2 ≤ r)
    (s : Signs r) (state : Factors n (width r))
    (h : ∀ j : Fin (3 * r - 1), (fun i => state 0 i (recordedSlot r hr j)) ≠ 0 ∧
      (r ≤ j.val →
        (fun i => state 1 i (recordedSlot r hr j) - initial r s 1 i (recordedSlot r hr j)) ≠ 0)) :
    RecordedNonzero hr state (initialExtra s) := by
  intro j
  refine ⟨(h j).1, ?_⟩
  intro hj
  have hy := (h j).2 hj
  have he : (fun i : Fin n => initial r s 1 i (recordedSlot r hr j)) = initialExtra s := by
    funext i
    exact initial_L_second hr s i j
  simpa only [congrFun he] using hy

end Proof
