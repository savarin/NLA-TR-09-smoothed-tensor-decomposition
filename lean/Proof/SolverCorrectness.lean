/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.EliminationInvariants

/-!
# Correctness of the counted solver

A uniquely solvable augmented system never fails a pivot test. The stored Gauss-Jordan
algorithm returns its unique solution. The result is independent of the operation counter.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem rowSystem_identity {R : Type} [Field R] (d : ℕ) (A : List (List R))
    (hp : PrefixIdentity d d A) (x : Fin d → R) :
    RowSystem d A x ↔ ∀ a : Fin d, x a = rowRead (A[a.val]?.getD []) d := by
  have he : ∀ a : Fin d, (∑ l : Fin d, rowRead (A[a.val]?.getD []) l.val * x l) = x a := by
    intro a
    simp only [hp a _ (Fin.isLt _), ite_mul, one_mul, zero_mul]
    simp
  unfold RowSystem RowEquation
  simp only [he]

theorem identity_rhs_solution {R : Type} [Field R] (d : ℕ) (A : List (List R))
    (hA : A.length = d) (hp : PrefixIdentity d d A) :
    RowSystem d A (fun l => ((A.map (fun row => rowRead row d))[l.val]?).getD 0) := by
  rw [rowSystem_identity d A hp]
  intro a
  have ha : a.val < A.length := by rw [hA]; exact a.isLt
  simp [List.getElem?_eq_getElem ha]

/-- Complete the remaining columns of an already partially reduced unique system. -/
theorem gaussValue_correct_suffix {R : Type} [Field R] [DecidableEq R]
    (d k j : ℕ) (A : List (List R)) (hkj : j + k = d) (hA : A.length = d)
    (hp : PrefixIdentity d j A) (hu : ∃! x, RowSystem d A x) :
    ∃ delta : List R, gaussValue d (List.range' j k) A = some delta ∧
      delta.length = d ∧ RowSystem d A (fun l => delta[l.val]?.getD 0) := by
  induction k generalizing j A with
  | zero =>
      have hj : j = d := by omega
      subst j
      exact ⟨A.map (fun row => rowRead row d), rfl, by simp [hA],
        identity_rhs_solution d A hA hp⟩
  | succ k ih =>
      have hj : j < d := by omega
      obtain ⟨i, hi⟩ := pivotRow_exists d j hj A hp hu
      have hfind : ((findPivot A j (List.range' j (d - j))).run 0).1 = some i :=
        (findPivot_value _ _ _ _).trans hi
      obtain ⟨himem, hinonzero⟩ := findPivot_some A j _ i 0 hfind
      simp only [List.mem_range'_1] at himem
      have hid : i < d := by omega
      have hij : j ≤ i := himem.1
      have hequiv := eliminationMatrix_system_iff d j i A hA hj hid hinonzero
      have hu' : ∃! x, RowSystem d (eliminationMatrix d j i A) x := by
        obtain ⟨x, hx, hxunique⟩ := hu
        exact ⟨x, (hequiv x).mpr hx, fun y hy => hxunique y ((hequiv y).mp hy)⟩
      obtain ⟨delta, hdelta, hlen, hsol⟩ := ih (j + 1) (eliminationMatrix d j i A)
        (by omega) (eliminationMatrix_length d j i A)
        (eliminationMatrix_prefix d j i A hA hj hid hij hp hinonzero) hu'
      refine ⟨delta, ?_, hlen, (hequiv _).mp hsol⟩
      simp only [List.range'_succ, gaussValue, hi]
      exact hdelta

/-- The actual counted solver succeeds and returns the unique solution whenever it exists. -/
theorem gaussJordan_correct {R : Type} [Field R] [DecidableEq R]
    (d : ℕ) (A : List (List R)) (hA : A.length = d)
    (hu : ∃! x, RowSystem d A x) (cost : ℕ) :
    ∃ delta : List R, ((gaussJordan d (List.range d) A).run cost).1 = some delta ∧
      delta.length = d ∧ RowSystem d A (fun l => delta[l.val]?.getD 0) := by
  obtain ⟨delta, hd, hlen, hsol⟩ := gaussValue_correct_suffix d d 0 A (by omega) hA
    (by intro a l hl; omega) hu
  refine ⟨delta, ?_, hlen, hsol⟩
  rw [gaussJordan_value, List.range_eq_range']
  exact hd

end Proof
