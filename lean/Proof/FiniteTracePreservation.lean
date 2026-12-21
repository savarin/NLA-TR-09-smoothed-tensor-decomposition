/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RecordedSchedule

/-!
# Stored recorded columns before and after the sole possible capture edge
-/

@[expose] public section

noncomputable section

namespace Proof

theorem finite_path_constant {α : Type} {m : ℕ} (f : Fin (m + 1) → α)
    (h : ∀ j : Fin m, f j.succ = f j.castSucc) : ∀ j, f j = f 0 := by
  intro j
  refine Fin.induction rfl (fun k ih => ?_) j
  exact (h k).trans ih

theorem twelve_path_capture_edge {α : Type} (f : Fin 12 → α)
    (h : ∀ j : Fin 11, j.val ≠ 5 → f j.succ = f j.castSucc) :
    f 5 = f 0 ∧ f 11 = f 6 := by
  constructor
  · exact (h 4 (by decide)).trans ((h 3 (by decide)).trans
      ((h 2 (by decide)).trans ((h 1 (by decide)).trans (h 0 (by decide)))))
  · exact (h 10 (by decide)).trans ((h 9 (by decide)).trans
      ((h 8 (by decide)).trans ((h 7 (by decide)).trans (h 6 (by decide)))))

theorem cycle_trace_recorded_capture_edge {n r : ℕ} (hr : 2 ≤ r) (T : Tensor n)
    (pair rec : Fin (3 * r - 1)) (star : Bool) (p : Fin 12 → Factors n (width r))
    (hstep : ∀ j : Fin 11, ActualStep T (cycleBlockAt r pair.val star j)
      (p j.castSucc) (p j.succ))
    (m : Fin 3) :
    (fun i => p 5 m i (recordedSlot r hr rec)) = (fun i => p 0 m i (recordedSlot r hr rec)) ∧
      (fun i => p 11 m i (recordedSlot r hr rec)) =
        (fun i => p 6 m i (recordedSlot r hr rec)) := by
  apply twelve_path_capture_edge (fun j => fun i => p j m i (recordedSlot r hr rec))
  intro j hj
  funext i
  exact cycle_recorded_other_position hr pair rec star j hj _ _ (hstep j).unique.1.1 m i

theorem cycle_trace_recorded_other_pair {n r : ℕ} (hr : 2 ≤ r) (T : Tensor n)
    (pair rec : Fin (3 * r - 1)) (hrec : rec ≠ pair) (star : Bool)
    (p : Fin 12 → Factors n (width r))
    (hstep : ∀ j : Fin 11, ActualStep T (cycleBlockAt r pair.val star j)
      (p j.castSucc) (p j.succ)) (m : Fin 3) :
    (fun i => p 11 m i (recordedSlot r hr rec)) = (fun i => p 0 m i (recordedSlot r hr rec)) := by
  apply finite_path_constant (fun j => fun i => p j m i (recordedSlot r hr rec)) _ (Fin.last 11)
  intro j
  funext i
  exact cycle_recorded_other_pair hr pair rec hrec star j _ _ (hstep j).unique.1.1 m i

theorem cycle_trace_recorded_opposite_mode {n r : ℕ} (hr : 2 ≤ r) (T : Tensor n)
    (pair rec : Fin (3 * r - 1)) (star : Bool) (p : Fin 12 → Factors n (width r))
    (hstep : ∀ j : Fin 11, ActualStep T (cycleBlockAt r pair.val star j)
      (p j.castSucc) (p j.succ)) :
    (fun i => p 11 (if star then 1 else 0) i (recordedSlot r hr rec)) =
      (fun i => p 0 (if star then 1 else 0) i (recordedSlot r hr rec)) := by
  apply finite_path_constant
    (fun j => fun i => p j (if star then 1 else 0) i (recordedSlot r hr rec)) _ (Fin.last 11)
  intro j
  funext i
  exact cycle_recorded_opposite_mode hr pair rec star j _ _ (hstep j).unique.1.1 i

theorem cycle_trace_recorded_early_one {n r : ℕ} (hr : 2 ≤ r) (T : Tensor n)
    (pair rec : Fin (3 * r - 1)) (hearly : pair.val < r) (p : Fin 12 → Factors n (width r))
    (hstep : ∀ j : Fin 11, ActualStep T (cycleBlockAt r pair.val false j)
      (p j.castSucc) (p j.succ)) (m : Fin 3) :
    (fun i => p 11 m i (recordedSlot r hr rec)) = (fun i => p 0 m i (recordedSlot r hr rec)) := by
  apply finite_path_constant (fun j => fun i => p j m i (recordedSlot r hr rec)) _ (Fin.last 11)
  intro j
  funext i
  apply (hstep j).unique.1.1
  right
  rw [cycle_recorded_mem]
  rintro ⟨_, _, hbad⟩
  rcases hbad with hbad | hbad
  · cases hbad
  · exact (Nat.not_le_of_lt hearly) hbad

end Proof
