/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CountedNormalEquations
public import Proof.SolverCorrectness

/-!
# Stored normal equations

The counted elimination routine, applied to the explicitly stored Gram system, returns the
unique least-squares increment when the design is injective.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def augmentedNormal {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ) : List (List ℝ) :=
  List.ofFn fun j => (List.ofFn fun l => gramMatrix D j l) ++ [normalRhs D e j]

@[simp] theorem augmentedNormal_length {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ) :
    (augmentedNormal D e).length = d := by simp [augmentedNormal]

@[simp] theorem augmentedNormal_coeff {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (a l : Fin d) : rowRead ((augmentedNormal D e)[a.val]?.getD []) l.val =
      gramMatrix D a l := by
  simp [augmentedNormal, rowRead, a.isLt, l.isLt]

@[simp] theorem augmentedNormal_rhs {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (a : Fin d) : rowRead ((augmentedNormal D e)[a.val]?.getD []) d = normalRhs D e a := by
  simp [augmentedNormal, rowRead, a.isLt]

theorem augmentedNormal_system_iff {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (x : Fin d → ℝ) : RowSystem d (augmentedNormal D e) x ↔ NormalEquations D e x := by
  rw [normalEquations_iff_gram]
  unfold RowSystem RowEquation
  simp only [augmentedNormal_coeff, augmentedNormal_rhs]
  exact ⟨fun h => funext h, fun h => congrFun h⟩

/-- The counted elimination applied to stored normal equations computes the unique minimizer. -/
theorem counted_normal_solve {m d : ℕ} (D : Fin m → Fin d → ℝ) (e : Fin m → ℝ)
    (hD : Function.Injective (designImage D)) (cost : ℕ) :
    ∃ delta : List ℝ,
      ((gaussJordan d (List.range d) (augmentedNormal D e)).run cost).1 = some delta ∧
      delta.length = d ∧
      (∀ y, designLoss D e (fun l => delta[l.val]?.getD 0) ≤ designLoss D e y) ∧
      (∀ y, designLoss D e y = designLoss D e (fun l => delta[l.val]?.getD 0) ↔
        y = (fun l => delta[l.val]?.getD 0)) := by
  have hu : ∃! x, RowSystem d (augmentedNormal D e) x := by
    obtain ⟨x, hx, hxunique⟩ := normal_equations_exists_unique D e hD
    exact ⟨x, (augmentedNormal_system_iff D e x).mpr hx,
      fun y hy => hxunique y ((augmentedNormal_system_iff D e y).mp hy)⟩
  obtain ⟨delta, hd, hlen, hsol⟩ := gaussJordan_correct d (augmentedNormal D e)
    (augmentedNormal_length D e) hu cost
  have hn := (augmentedNormal_system_iff D e _).mp hsol
  exact ⟨delta, hd, hlen, fun y => normal_equations_minimizes D e _ y hn,
    fun y => normal_equations_unique D e _ y hn hD⟩

end Proof
