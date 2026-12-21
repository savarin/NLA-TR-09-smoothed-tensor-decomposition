/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RankOneInitialization
public import Proof.PolynomialNullSet
public import Proof.OperationCount

/-!
# Rank-one recovery under Gaussian smoothing

The explicit three-step path is followed by the counted implementation. A single measurable
null set, independent of initialization signs, excludes all zero input coordinates.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- Three mathematical block certificates suffice for the actual counted three-block runner. -/
theorem run_three_step {n : ℕ} (T : Tensor n) (p : Fin 4 → Factors n 1)
    (hz : residual T (p 3) = 0)
    (hstep : ∀ j : Fin 3, designInjective (oneBlock j) (p j.castSucc) ∧
      uniqueMinimizer T (oneBlock j) (p j.castSucc) (p j.succ) ∧
      residual T (p j.succ) < residual T (p j.castSucc)) (cost : ℕ) :
    ((run T [oneBlock 0, oneBlock 1, oneBlock 2] (p 0)).run cost).1 = some (List.ofFn p) := by
  have hc0 := hstep 0
  have hc1 := hstep 1
  have hc2 := hstep 2
  have htail : CertifiedTrajectory T [] (p 3) [p 3] := .terminal _ hz
  have h2 : CertifiedTrajectory T [oneBlock 2] (p 2) [p 2, p 3] :=
    .step _ _ _ _ _ (blockUpdate_of_uniqueMinimizer T _ _ _ hc2.1 hc2.2.1) hc2.2.2 htail
  have h1 : CertifiedTrajectory T [oneBlock 1, oneBlock 2] (p 1) [p 1, p 2, p 3] :=
    .step _ _ _ _ _ (blockUpdate_of_uniqueMinimizer T _ _ _ hc1.1 hc1.2.1) hc1.2.2 h2
  have h0 : CertifiedTrajectory T [oneBlock 0, oneBlock 1, oneBlock 2] (p 0)
      [p 0, p 1, p 2, p 3] :=
    .step _ _ _ _ _ (blockUpdate_of_uniqueMinimizer T _ _ _ hc0.1 hc0.2.1) hc0.2.2 h1
  have hl : List.ofFn p = [p 0, p 1, p 2, p 3] := by simp [List.ofFn_succ]
  rw [hl]
  exact run_of_certified_trajectory h0 cost

/-- Every nonzero-coordinate rank-one input has the complete required path for every sign string. -/
theorem rankOne_recovery_of_nonzero {n : ℕ} (hn : 2 ≤ n) (w : Draw n 1)
    (hw : ∀ a, w a ≠ 0) (signs : Signs 1) :
    ∃ p : Fin 4 → Factors n 1,
      (execute 1 (inputTensor w) signs).1 = some (List.ofFn p) ∧
      p 0 = initial 1 signs ∧ residual (inputTensor w) (p 3) = 0 ∧
      ∀ j : Fin 3, (schedule 1)[j.val]? = some (oneBlock j) ∧
        designInjective (oneBlock j) (p j.castSucc) ∧
        uniqueMinimizer (inputTensor w) (oneBlock j) (p j.castSucc) (p j.succ) ∧
        residual (inputTensor w) (p j.succ) < residual (inputTensor w) (p j.castSucc) := by
  let a : Fin n → ℝ := fun i => w (0, i, 0)
  let b : Fin n → ℝ := fun i => w (1, i, 0)
  let c : Fin n → ℝ := fun i => w (2, i, 0)
  let y0 : Fin n → ℝ := firstAxis (firstSign signs)
  let z0 : Fin n → ℝ := firstAxis (thirdSign signs)
  have hn0 : 0 < n := by omega
  have ha : a ≠ 0 := by
    intro h
    exact hw (0, ⟨0, hn0⟩, 0) (congrFun h ⟨0, hn0⟩)
  have hy : vecSq y0 = 1 := by rw [vecSq_firstAxis hn0, firstSign_sq]
  have hz : vecSq z0 = 1 := by rw [vecSq_firstAxis hn0, thirdSign_sq]
  have hs : vecDot b y0 ≠ 0 := by
    rw [vecDot_firstAxis hn0]
    exact mul_ne_zero (hw _) (firstSign_ne_zero signs)
  have ht : vecDot c z0 ≠ 0 := by
    rw [vecDot_firstAxis hn0]
    exact mul_ne_zero (hw _) (thirdSign_ne_zero signs)
  have hb : b ≠ fun i => vecDot b y0 * y0 i :=
    firstAxis_nonparallel hn b (firstSign signs) _ (hw _)
  have hc : c ≠ fun i => vecDot c z0 * z0 i :=
    firstAxis_nonparallel hn c (thirdSign signs) _ (hw _)
  let p := rankOnePath a b c y0 z0
  have hT : inputTensor w = rankOneTensor a b c := by
    funext i j t
    simp [inputTensor, rankOneTensor, a, b, c]
  obtain ⟨hfinal, hsteps⟩ := rankOne_path_certificate a b c y0 z0 ha hy hz hs ht hb hc
  have hinit : p 0 = initial 1 signs := (initial_one n signs).symm
  refine ⟨p, ?_, hinit, hT ▸ hfinal, ?_⟩
  · unfold execute
    rw [work_bind_run, initializeCosted_value, ← hinit, schedule_one, hT]
    exact run_three_step _ p hfinal hsteps _
  · intro j
    refine ⟨?_, ?_⟩
    · rw [schedule_one]
      fin_cases j <;> rfl
    · rw [hT]
      exact hsteps j

/-- Gaussian smoothing excludes all zero coordinates with one measurable null set. -/
theorem smoothed_coordinates_nonzero {n r : ℕ} (hn : 0 < n) (base : Factors n r)
    (rho : ℝ≥0) (hrho : 0 < rho) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ a, w a ≠ 0 := by
  obtain ⟨N, hm, hnul, hgood⟩ := smoothed_polynomial_family_event hn base rho hrho
    (fun a : Entry n r => MvPolynomial.X a) (fun a => MvPolynomial.X_ne_zero a)
  refine ⟨N, hm, hnul, ?_⟩
  intro w hw a
  simpa only [MvPolynomial.eval_X] using hgood w hw a

/-- The full frozen result restricted to rank one, including universal arithmetic cost. -/
theorem rankOne_main (n : ℕ) (hn : 2 ≤ n) (base : Factors n 1)
    (rho : ℝ≥0) (hrho : 0 < rho) :
    (∀ (T : Tensor n) (s : Signs 1), (execute 1 T s).2 ≤ arithmeticBound n 1) ∧
    ∃ N : Set (Draw n 1), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs 1,
        ∃ p : Fin (solveCount 1 + 1) → Factors n (width 1),
          (execute 1 (inputTensor w) s).1 = some (List.ofFn p) ∧
          (schedule 1).length = solveCount 1 ∧ p 0 = initial 1 s ∧
          residual (inputTensor w) (p (Fin.last (solveCount 1))) = 0 ∧
          ∀ t : Fin (solveCount 1), ∃ b : Block (width 1),
            (schedule 1)[t.val]? = some b ∧ designInjective b (p t.castSucc) ∧
            uniqueMinimizer (inputTensor w) b (p t.castSucc) (p t.succ) ∧
            residual (inputTensor w) (p t.succ) < residual (inputTensor w) (p t.castSucc) := by
  refine ⟨fun T s => execute_cost_le n 1 (by decide) T s, ?_⟩
  obtain ⟨N, hm, hnull, hgood⟩ := smoothed_coordinates_nonzero (by omega) base rho hrho
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s
  obtain ⟨p, hexecute, hinit, hfinal, hsteps⟩ :=
    rankOne_recovery_of_nonzero hn w (hgood w hw) s
  refine ⟨p, hexecute, ?_, hinit, hfinal, ?_⟩
  · exact schedule_length 1 (by decide)
  · intro t
    exact ⟨oneBlock t, hsteps t⟩

end Proof
