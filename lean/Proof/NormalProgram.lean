/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.NormalSolve
public import Proof.OperationCount

/-!
# Values of the counted normal-equation construction

The explicit dot-product loops construct the stored Gram matrix and right-hand side used
by the verified counted elimination routine.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem list_dot_ofFn {R : Type} [Semiring R] {m : ℕ} (f g : Fin m → R) :
    ((List.ofFn f).zipWith (· * ·) (List.ofFn g)).sum = ∑ i, f i * g i := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
        Fin.sum_univ_succ, ih]

theorem normalProgram_value {R : Type} [Semiring R]
    (columns : List (List R)) (errors : List R) (cost : ℕ) :
    ((normalProgram columns errors).run cost).1 = columns.map (fun col =>
      columns.map (fun other => (col.zipWith (· * ·) other).sum) ++
        [(col.zipWith (· * ·) errors).sum]) := by
  unfold normalProgram
  apply mapM_value
  intro col c
  have hgram : ∀ counter, ((columns.mapM (dotCosted col)).run counter).1 =
      columns.map (fun other => (col.zipWith (· * ·) other).sum) := by
    intro counter
    apply mapM_value (fun other => dotCosted col other)
      (fun other => (col.zipWith (· * ·) other).sum) _ columns counter
    intro other cc
    rw [dotCosted_run]
  simp only [work_bind_run, work_pure_run, hgram, dotCosted_run]

theorem normalProgram_ofFn {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (cost : ℕ) :
    ((normalProgram (List.ofFn fun j => List.ofFn fun i => D i j)
      (List.ofFn e)).run cost).1 = augmentedNormal D e := by
  rw [normalProgram_value]
  simp only [List.map_ofFn, Function.comp_def, list_dot_ofFn, augmentedNormal,
    gramMatrix, normalRhs]

/-- The actual dot-product construction followed by counted elimination solves least squares. -/
theorem normalProgram_solve {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (hD : Function.Injective (designImage D)) (cost : ℕ) :
    ∃ delta : List ℝ,
      ((do
        let normal ← normalProgram (List.ofFn fun j => List.ofFn fun i => D i j) (List.ofFn e)
        gaussJordan d (List.range d) normal).run cost).1 = some delta ∧
      delta.length = d ∧ NormalEquations D e (fun l => delta[l.val]?.getD 0) := by
  rw [work_bind_run, normalProgram_ofFn]
  have hu : ∃! x, RowSystem d (augmentedNormal D e) x := by
    obtain ⟨x, hx, hxunique⟩ := normal_equations_exists_unique D e hD
    exact ⟨x, (augmentedNormal_system_iff D e x).mpr hx,
      fun y hy => hxunique y ((augmentedNormal_system_iff D e y).mp hy)⟩
  obtain ⟨delta, hd, hlen, hsol⟩ := gaussJordan_correct d (augmentedNormal D e)
    (augmentedNormal_length D e) hu _
  exact ⟨delta, hd, hlen, (augmentedNormal_system_iff D e _).mp hsol⟩

end Proof
