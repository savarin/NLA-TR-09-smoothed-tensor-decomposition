/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CountedEvaluations

/-!
# Guarded runner correctness

An independently certified sequence of computed strict improvements ending at zero residual
is precisely the sequence returned by the actual counted runner. The premise requires the
computed block updates themselves, so it introduces no minimizer oracle.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem residual_nonneg {n k : ℕ} (T : Tensor n) (p : Factors n k) : 0 ≤ residual T p := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- A complete successful path, with a certificate for each actual computed proposal. -/
inductive CertifiedTrajectory {n k : ℕ} (T : Tensor n) :
    List (Block k) → Factors n k → List (Factors n k) → Prop
  | terminal (p : Factors n k) (hz : residual T p = 0) : CertifiedTrajectory T [] p [p]
  | step (b : Block k) (bs : List (Block k)) (p q : Factors n k)
      (history : List (Factors n k))
      (hupdate : ∀ cost, ((blockUpdate T b p).run cost).1 = some q)
      (hstrict : residual T q < residual T p)
      (htail : CertifiedTrajectory T bs q history) :
      CertifiedTrajectory T (b :: bs) p (p :: history)

theorem CertifiedTrajectory.length {n k : ℕ} {T : Tensor n}
    {bs : List (Block k)} {p : Factors n k} {history : List (Factors n k)}
    (h : CertifiedTrajectory T bs p history) : history.length = bs.length + 1 := by
  induction h with
  | terminal => rfl
  | step b bs p q history _ _ _ ih => simp only [List.length_cons, ih]

/-- Every guard accepts the certified path, at any initial counter value. -/
theorem run_of_certified_trajectory {n k : ℕ} {T : Tensor n}
    {bs : List (Block k)} {p : Factors n k} {history : List (Factors n k)}
    (h : CertifiedTrajectory T bs p history) (cost : ℕ) :
    ((run T bs p).run cost).1 = some history := by
  induction h generalizing cost with
  | terminal p hz =>
      simp only [run, work_bind_run, residualCosted_run, cEqZero_run, hz,
        decide_true, ite_true, work_pure_run]
  | step b bs p q history hupdate hstrict htail ih =>
      have hp : residual T p ≠ 0 := ne_of_gt (lt_of_le_of_lt (residual_nonneg T q) hstrict)
      simp only [run, work_bind_run, residualCosted_run, cEqZero_run, hp,
        decide_false, Bool.false_eq_true, ite_false, hupdate, cLt_run, hstrict,
        decide_true, ite_true, work_pure_run, ih, Option.map_some]

/-- The counted initializer and runner return the whole certified mathematical history. -/
theorem execute_of_certified_trajectory {n : ℕ} (r : ℕ) (T : Tensor n) (s : Signs r)
    (history : List (Factors n (width r)))
    (h : CertifiedTrajectory T (schedule r) (initial r s) history) :
    (execute r T s).1 = some history := by
  unfold execute
  rw [work_bind_run, initializeCosted_value]
  exact run_of_certified_trajectory h _

end Proof
