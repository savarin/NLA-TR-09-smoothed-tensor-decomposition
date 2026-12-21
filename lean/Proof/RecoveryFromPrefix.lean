/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.HistoryExtraction
public import Proof.SolveCount

/-!
# The exact recovery conclusion from a certified full frozen schedule
-/

@[expose] public section

noncomputable section

namespace Proof

theorem recovery_of_complete_prefix {n r : ℕ} (hr : 1 ≤ r) (T : Tensor n) (s : Signs r)
    (q : Factors n (width r))
    (h : CertifiedPrefix T (schedule r) (initial r s) q) (hz : residual T q = 0) :
    ∃ p : Fin (solveCount r + 1) → Factors n (width r),
      (execute r T s).1 = some (List.ofFn p) ∧
      (schedule r).length = solveCount r ∧ p 0 = initial r s ∧
      residual T (p (Fin.last (solveCount r))) = 0 ∧
      ∀ t : Fin (solveCount r), ∃ b : Block (width r),
        (schedule r)[t.val]? = some b ∧ designInjective b (p t.castSucc) ∧
        uniqueMinimizer T b (p t.castSucc) (p t.succ) ∧
        residual T (p t.succ) < residual T (p t.castSucc) := by
  have hlength := schedule_length r hr
  have hindexed := h.indexed_run hz
  rw [hlength] at hindexed
  obtain ⟨p, hp0, hpz, hsteps, hrun⟩ := hindexed
  refine ⟨p, ?_, hlength, hp0, hpz, hsteps⟩
  unfold execute
  rw [work_bind_run, initializeCosted_value]
  exact hrun _

end Proof
