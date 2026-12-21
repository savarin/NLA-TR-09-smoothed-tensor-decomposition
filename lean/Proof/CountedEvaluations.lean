/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Tactic

/-!
# Counted evaluations

The exact state counter and returned values of the elementary computations in Section 1.
These identities connect the executable implementation to its mathematical specifications.
-/

@[expose] public section

noncomputable section

namespace Proof

@[simp] theorem work_pure_run {α : Type} (a : α) (c : ℕ) :
    (pure a : Work α).run c = (a, c) := by rfl

@[simp] theorem work_bind_run {α β : Type} (f : Work α) (g : α → Work β) (c : ℕ) :
    (f >>= g).run c = (g (f.run c).1).run (f.run c).2 := by rfl

@[simp] theorem work_map_run {α β : Type} (f : Work α) (g : α → β) (c : ℕ) :
    (g <$> f).run c = (g (f.run c).1, (f.run c).2) := by rfl

@[simp] theorem cAdd_run {R : Type} [Add R] (x y : R) (c : ℕ) :
    (cAdd x y).run c = (x + y, c + 1) := by rfl

@[simp] theorem cSub_run {R : Type} [Sub R] (x y : R) (c : ℕ) :
    (cSub x y).run c = (x - y, c + 1) := by rfl

@[simp] theorem cMul_run {R : Type} [Mul R] (x y : R) (c : ℕ) :
    (cMul x y).run c = (x * y, c + 1) := by rfl

@[simp] theorem cDiv_run {R : Type} [Div R] (x y : R) (c : ℕ) :
    (cDiv x y).run c = (x / y, c + 1) := by rfl

@[simp] theorem cEqZero_run {R : Type} [Zero R] [DecidableEq R] (x : R) (c : ℕ) :
    (cEqZero x).run c = (decide (x = 0), c + 1) := by rfl

@[simp] theorem cLt_run {R : Type} [LinearOrder R] (x y : R) (c : ℕ) :
    (cLt x y).run c = (decide (x < y), c + 1) := by rfl

/-- Summing a stored list takes exactly one addition per list entry. -/
theorem sumCosted_run {R : Type} [AddMonoid R] (xs : List R) (c : ℕ) :
    (sumCosted xs).run c = (xs.sum, c + xs.length) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      change (sumCosted xs >>= fun t => cAdd x t).run c = _
      rw [work_bind_run, ih]
      simp only [cAdd_run, List.sum_cons, List.length_cons, Nat.add_assoc]

/-- Counted traversal, with an independently specified value and per-entry cost. -/
theorem mapM_run {α β : Type} (f : α → Work β) (g : α → β) (w : α → ℕ)
    (hf : ∀ a c, (f a).run c = (g a, c + w a)) (xs : List α) (c : ℕ) :
    (xs.mapM f).run c = (xs.map g, c + (xs.map w).sum) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons, work_bind_run, hf]
      simp only [work_bind_run, work_pure_run, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- A traversal returns exactly one stored result for each input, regardless of state changes. -/
theorem mapM_length {α β : Type} (f : α → Work β) (xs : List α) (c : ℕ) :
    ((xs.mapM f).run c).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons, work_bind_run]
      simp only [work_bind_run, work_pure_run, List.length_cons]
      rw [ih]

/-- The dot product returns the usual list dot product, including zero padding of a short rhs. -/
theorem dotCosted_run {R : Type} [Semiring R] (xs ys : List R) (c : ℕ) :
    (dotCosted xs ys).run c =
      ((xs.zipWith (· * ·) ys).sum, c + 2 * xs.length) := by
  induction xs generalizing ys c with
  | nil => rfl
  | cons x xs ih =>
      change (cMul x (ys.headD 0) >>= fun t =>
        dotCosted xs ys.tail >>= fun z => cAdd t z).run c = _
      simp only [work_bind_run, cMul_run, ih, cAdd_run]
      cases ys with
      | nil =>
          simp only [List.headD_eq_head?_getD, List.head?_nil, Option.getD_none, mul_zero,
            List.tail_nil, List.zipWith_nil_right, List.sum_nil, add_zero, List.length_cons]
          congr 1
          omega
      | cons y ys =>
          simp only [List.headD_eq_head?_getD, List.head?_cons, Option.getD_some,
            List.tail_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons]
          congr 1
          omega

/-- The counted per-entry initializer returns the specified entry for every dimension and sign. -/
theorem initialEntryCosted_value {n : ℕ} (r : ℕ) (s : Signs r) (m : Fin 3)
    (i : Fin n) (l : Fin (width r)) (c : ℕ) :
    ((initialEntryCosted r s m i l).run c).1 = initial r s m i l := by
  unfold initialEntryCosted initial
  split_ifs <;>
    simp only [work_bind_run, work_pure_run, cAdd_run, cMul_run]

/-- The value returned by a traversal does not depend on its accumulated counter. -/
theorem mapM_value {α β : Type} (f : α → Work β) (g : α → β)
    (hf : ∀ a c, (f a |>.run c).1 = g a) (xs : List α) (c : ℕ) :
    ((xs.mapM f).run c).1 = xs.map g := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons, work_bind_run]
      simp only [work_bind_run, work_pure_run, hf, ih, List.map_cons]

/-- The actual stored initializer is the complete mathematical initializer. -/
theorem initializeCosted_value {n : ℕ} (r : ℕ) (s : Signs r) (c : ℕ) :
    ((initializeCosted (n := n) r s).run c).1 = initial r s := by
  have hv : (((List.finRange 3).mapM fun m => (List.finRange n).mapM fun i =>
      (List.finRange (width r)).mapM (initialEntryCosted r s m i)).run c).1 =
      (List.finRange 3).map (fun m => (List.finRange n).map (fun i =>
        (List.finRange (width r)).map (initial r s m i))) := by
    apply mapM_value
    intro m cm
    apply mapM_value
    intro i ci
    exact mapM_value _ _ (fun l cl => initialEntryCosted_value r s m i l cl) _ ci
  unfold initializeCosted
  rw [work_bind_run]
  simp only [work_pure_run, hv]
  funext m i l
  fin_cases m <;> simp [← List.ofFn_eq_map, i.isLt, l.isLt]

/-- There is exactly one observation for each tensor coordinate. -/
theorem observations_length (n : ℕ) : (observations n).length = n ^ 3 := by
  simp [observations, List.length_flatMap, List.sum_replicate, pow_succ, Nat.mul_assoc]

/-- The actual error evaluation is the full error, with an exact operation count. -/
theorem errorCosted_run {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) (c : ℕ) :
    (errorCosted T p a).run c =
      (T a.1 a.2.1 a.2.2 - fitted p a.1 a.2.1 a.2.2, c + (3 * k + 1)) := by
  let f : Fin k → Work ℝ := fun l => do
    let xy ← cMul (p 0 a.1 l) (p 1 a.2.1 l)
    cMul xy (p 2 a.2.2 l)
  let g : Fin k → ℝ := fun l => p 0 a.1 l * p 1 a.2.1 l * p 2 a.2.2 l
  have hf : ∀ l c, (f l).run c = (g l, c + 2) := by
    intro l c
    simp only [f, g, work_bind_run, cMul_run]
  have hm := mapM_run f g (fun _ => 2) hf (List.finRange k) c
  have hs : ((List.finRange k).map g).sum = fitted p a.1 a.2.1 a.2.2 := by
    exact (Fin.sum_univ_def g).symm
  change ((List.finRange k).mapM f >>= fun terms =>
    sumCosted terms >>= fun value => cSub (T a.1 a.2.1 a.2.2) value).run c = _
  rw [work_bind_run, hm]
  simp only [work_bind_run, sumCosted_run, cSub_run, hs, List.length_map, List.length_finRange]
  simp [List.sum_replicate]
  congr 1
  omega

/-- The computed objective is the squared Frobenius residual, with its exact operation count. -/
theorem residualCosted_run {n k : ℕ} (T : Tensor n) (p : Factors n k) (c : ℕ) :
    (residualCosted T p).run c = (residual T p, c + n ^ 3 * (3 * k + 3)) := by
  let f : (Fin n × Fin n × Fin n) → Work ℝ := fun a => do
    let e ← errorCosted T p a
    cMul e e
  let g : (Fin n × Fin n × Fin n) → ℝ := fun a =>
    (T a.1 a.2.1 a.2.2 - fitted p a.1 a.2.1 a.2.2) ^ 2
  have hf : ∀ a c, (f a).run c = (g a, c + (3 * k + 2)) := by
    intro a c
    simp only [f, g, work_bind_run, errorCosted_run, cMul_run, pow_two]
    congr 1
  have hm := mapM_run f g (fun _ => 3 * k + 2) hf (observations n) c
  have hs : ((observations n).map g).sum = residual T p := by
    simp [observations, List.flatMap_def, List.sum_flatten, List.map_map,
      ← Fin.sum_univ_def, g, residual]
  change ((observations n).mapM f >>= sumCosted).run c = _
  rw [work_bind_run, hm]
  simp only [sumCosted_run, hs, List.length_map, observations_length]
  simp only [List.map_const', List.sum_replicate, observations_length, smul_eq_mul]
  congr 1
  ring

end Proof
