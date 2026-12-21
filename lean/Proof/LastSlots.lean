/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FinalRecordedBlock
public import Proof.WitnessInput

/-!
# The frozen final block slots

The last schedule entry selects exactly the 3r-1 L slots. Their natural indexing and the
r plus (2r-1) indexing used in the interpolation proof are explicit equivalent finite types.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def finalBlock (r : ℕ) : Block (width r) :=
  block r 2 ((List.range (3*r-1)).map (lSlot r))

/-- Within width 11r, the final block consists precisely of the terminal L-slot interval. -/
theorem finalBlock_mem (r : ℕ) (hr : 2 ≤ r) (l : Fin (width r)) :
    l ∈ (finalBlock r).columns ↔ 8*r+1 ≤ l.val := by
  have hrne : r ≠ 1 := by omega
  have hl : l.val < 11*r := by simpa only [width, ite_eq_right hrne] using l.isLt
  simp only [finalBlock, block, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_map, List.mem_range, lSlot]
  constructor
  · rintro ⟨j, hj, he⟩
    omega
  · intro h
    exact ⟨l.val-(8*r+1), by omega, by omega⟩

/-- The interpolation node index is exactly the index of its stored final L slot. -/
def finalSlotEquiv (r : ℕ) (hr : 2 ≤ r) :
    Fin (3*r-1) ≃ {l : Fin (width r) // l ∈ (finalBlock r).columns} where
  toFun j := ⟨⟨8*r+1+j.val, by
    have hrne : r ≠ 1 := by omega
    rw [width, ite_eq_right hrne]
    have hj := j.isLt
    omega⟩, (finalBlock_mem r hr _).mpr (by
      change 8*r+1 ≤ 8*r+1+j.val
      omega)⟩
  invFun l := ⟨l.val.val-(8*r+1), by
    have hm := (finalBlock_mem r hr l.val).mp l.property
    have hl := l.val.isLt
    have hrne : r ≠ 1 := by omega
    simp only [width, ite_eq_right hrne] at hl
    omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp
    omega
  right_inv l := by
    apply Subtype.ext
    apply Fin.ext
    have hm := (finalBlock_mem r hr l.val).mp l.property
    dsimp
    omega

/-- The two interpolation families enumerate exactly the selected final columns. -/
def finalRecordedEquiv (r : ℕ) (hr : 2 ≤ r) :
    (Fin r ⊕ Fin (2*r-1)) ≃ {l : Fin (width r) // l ∈ (finalBlock r).columns} :=
  finSumFinEquiv.trans ((finCongr (by omega)).trans (finalSlotEquiv r hr))

theorem finalBlock_card (r : ℕ) (hr : 2 ≤ r) : (finalBlock r).columns.card = 3*r-1 := by
  have he := Fintype.card_congr (finalSlotEquiv r hr)
  simpa only [Fintype.card_fin, Fintype.card_coe] using he.symm

/-- The actual frozen schedule ends with this exact selected-column block. -/
theorem schedule_last_block (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).getLast? = some (finalBlock r) := by
  have hrne : r ≠ 1 := by omega
  simp [schedule, hrne, finalBlock, List.getLast?_cons]

end Proof
