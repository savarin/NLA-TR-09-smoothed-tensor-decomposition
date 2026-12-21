/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CycleBlockPlan

/-!
# Exactly when a physical recorded column can change in the frozen cycle
-/

@[expose] public section

noncomputable section

namespace Proof

theorem cycle_recorded_mem {r : ℕ} (hr : 2 ≤ r) (pair rec : Fin (3 * r - 1))
    (star : Bool) (j : Fin 11) :
    recordedSlot r hr rec ∈ (cycleBlockAt r pair.val star j).columns ↔
      rec = pair ∧ j.val = 5 ∧ (star = true ∨ r ≤ pair.val) := by
  by_cases hp : r ≤ pair.val
  all_goals cases star <;> fin_cases j <;>
    simp [cycleBlockAt, cycleEntry, cycleMode, cycleVisits, block, principalSlots,
      hSlots, gSlots, uSlots, List.mem_range'_1, recordedSlot_val, lSlot, hp, Fin.ext_iff] <;>
    omega

theorem cycle_recorded_other_position {n r : ℕ} (hr : 2 ≤ r)
    (pair rec : Fin (3 * r - 1)) (star : Bool) (j : Fin 11) (hj : j.val ≠ 5)
    (p q : Factors n (width r)) (hq : admissible (cycleBlockAt r pair.val star j) p q)
    (m : Fin 3) (i : Fin n) :
    q m i (recordedSlot r hr rec) = p m i (recordedSlot r hr rec) := by
  apply hq
  right
  rw [cycle_recorded_mem hr pair rec star j]
  rintro ⟨_, he, _⟩
  exact hj he

theorem cycle_recorded_other_pair {n r : ℕ} (hr : 2 ≤ r)
    (pair rec : Fin (3 * r - 1)) (hrec : rec ≠ pair) (star : Bool) (j : Fin 11)
    (p q : Factors n (width r)) (hq : admissible (cycleBlockAt r pair.val star j) p q)
    (m : Fin 3) (i : Fin n) :
    q m i (recordedSlot r hr rec) = p m i (recordedSlot r hr rec) := by
  apply hq
  right
  rw [cycle_recorded_mem hr pair rec star j]
  rintro ⟨he, _, _⟩
  exact hrec he

theorem cycle_recorded_opposite_mode {n r : ℕ} (hr : 2 ≤ r)
    (pair rec : Fin (3 * r - 1)) (star : Bool) (j : Fin 11)
    (p q : Factors n (width r)) (hq : admissible (cycleBlockAt r pair.val star j) p q)
    (i : Fin n) :
    q (if star then 1 else 0) i (recordedSlot r hr rec) =
      p (if star then 1 else 0) i (recordedSlot r hr rec) := by
  by_cases hj : j.val = 5
  · have he : j = (5 : Fin 11) := Fin.ext hj
    subst j
    apply hq
    left
    cases star
    · change (0 : Fin 3) ≠ 1
      decide
    · change (1 : Fin 3) ≠ 0
      decide
  · exact cycle_recorded_other_position hr pair rec star j hj p q hq _ i

end Proof
