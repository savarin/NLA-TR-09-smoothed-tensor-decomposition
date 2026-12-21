/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockObjective

/-!
# Correctness of the computed block minimizer

The actual increment installer parametrizes every admissible competitor. An injective stored
design therefore makes the counted block update the unique unrestricted least-squares minimizer.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem coordinateDelta_map_at_mem {n k : ℕ} (coords : List (Fin n × Fin k))
    (hn : coords.Nodup) (f : (Fin n × Fin k) → ℝ) (target : Fin n × Fin k)
    (hm : target ∈ coords) : coordinateDelta coords (coords.map f) target = f target := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  let q : Fin coords.length := ⟨j, hj⟩
  have hcoord := coordinateDelta_at_index coords hn (coords.map f) q
  simpa only [q, he, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some] using hcoord

theorem competitor_reconstruction {n k : ℕ} (b : Block k) (p q : Factors n k)
    (hq : admissible b p q) :
    applyIncrementValues b.mode (selectedCoordinates n b)
      ((selectedCoordinates n b).map fun v => q b.mode v.1 v.2 - p b.mode v.1 v.2) p = q := by
  rw [applyIncrementValues_eq_incrementFactors]
  have hd : (fun i l => coordinateDelta (selectedCoordinates n b)
      ((selectedCoordinates n b).map fun v => q b.mode v.1 v.2 - p b.mode v.1 v.2) (i, l)) =
      (fun i l => q b.mode i l - p b.mode i l) := by
    funext i l
    by_cases hl : l ∈ b.columns
    · exact coordinateDelta_map_at_mem _ (selectedCoordinates_nodup b) _ _
        ((mem_selectedCoordinates b i l).mpr hl)
    · rw [coordinateDelta_of_not_mem _ _ _ (by simpa using hl),
        admissible_increment_zero b p q hq i l hl]
  rw [hd]
  exact incrementFactors_of_admissible b p q hq

theorem blockUpdate_minimizes_stored {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (hD : Function.Injective (designImage (storedDesign b p))) :
    ∃ q, (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧ minimizes T b p q := by
  obtain ⟨delta, hlen, hn, hupdate⟩ := blockUpdate_succeeds T b p hD
  refine ⟨applyIncrementValues b.mode (selectedCoordinates n b) delta p,
    hupdate, computed_update_admissible b p delta, ?_⟩
  intro v hv
  let dv := (selectedCoordinates n b).map fun w => v b.mode w.1 w.2 - p b.mode w.1 w.2
  have hreconstruct : applyIncrementValues b.mode (selectedCoordinates n b) dv p = v :=
    competitor_reconstruction b p v hv
  have hm := normal_equations_minimizes (storedDesign b p) (storedError T p)
    (fun j => delta[j.val]?.getD 0) (fun j => dv[j.val]?.getD 0) hn
  rw [designLoss_eq_residual, designLoss_eq_residual, hreconstruct] at hm
  exact hm

theorem blockUpdate_unique_stored {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (hD : Function.Injective (designImage (storedDesign b p))) :
    ∃ q, (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧ uniqueMinimizer T b p q := by
  obtain ⟨delta, hlen, hn, hupdate⟩ := blockUpdate_succeeds T b p hD
  let q := applyIncrementValues b.mode (selectedCoordinates n b) delta p
  have hqmin : minimizes T b p q := by
    obtain ⟨v, hvupdate, hvmin⟩ := blockUpdate_minimizes_stored T b p hD
    have hvq : v = q := Option.some.inj ((hvupdate 0).symm.trans (hupdate 0))
    exact hvq ▸ hvmin
  refine ⟨q, hupdate, hqmin, ?_⟩
  intro v hv
  have hres : residual T v = residual T q :=
    le_antisymm (hv.2 q hqmin.1) (hqmin.2 v hv.1)
  let dv := (selectedCoordinates n b).map fun w => v b.mode w.1 w.2 - p b.mode w.1 w.2
  have hreconstruct : applyIncrementValues b.mode (selectedCoordinates n b) dv p = v :=
    competitor_reconstruction b p v hv.1
  have hloss : designLoss (storedDesign b p) (storedError T p) (fun j => dv[j.val]?.getD 0) =
      designLoss (storedDesign b p) (storedError T p) (fun j => delta[j.val]?.getD 0) := by
    rw [designLoss_eq_residual, designLoss_eq_residual, hreconstruct]
    exact hres
  have hfunc := (normal_equations_unique (storedDesign b p) (storedError T p)
    (fun j => delta[j.val]?.getD 0) (fun j => dv[j.val]?.getD 0) hn hD).mp hloss
  have hdlen : dv.length = (selectedCoordinates n b).length := by simp only [dv, List.length_map]
  have hlist : dv = delta := by
    apply List.ext_getElem
    · omega
    · intro i hi hi'
      have hic : i < (selectedCoordinates n b).length := by omega
      have hh := congrFun hfunc ⟨i, hic⟩
      simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.getD_some]
        using hh
  rw [← hreconstruct, hlist]

/-- The mathematical block-design specification implies injectivity of its exact stored matrix. -/
theorem storedDesign_injective {n k : ℕ} (b : Block k) (p : Factors n k)
    (h : designInjective b p) : Function.Injective (designImage (storedDesign b p)) := by
  intro x y hxy
  let coords := selectedCoordinates n b
  let delta := List.ofFn (fun j : Fin coords.length => x j - y j)
  have hdelta : (fun j : Fin coords.length => delta[j.val]?.getD 0) =
      (fun j => x j - y j) := by
    funext j
    simp [delta, j.isLt]
  have hz : ∀ a, designImage (storedDesign b p) (fun j => delta[j.val]?.getD 0) a = 0 := by
    intro a
    rw [hdelta, designImage_sub]
    exact sub_eq_zero.mpr (congrFun hxy a)
  let q := applyIncrementValues b.mode coords delta p
  have hfitted : fitted q = fitted p := by
    funext i j t
    change fitted (applyIncrementValues b.mode coords delta p) i j t = fitted p i j t
    rw [applyIncrementValues_eq_incrementFactors, fitted_incrementFactors]
    have hm : (i, j, t) ∈ observations n := by simp [observations]
    obtain ⟨a, ha, he⟩ := List.mem_iff_getElem.mp hm
    have hb := blockImage_storedDesign b p delta ⟨a, ha⟩
    simp only [he] at hb
    rw [hb, hz, add_zero]
  have hqp : q = p := h q (computed_update_admissible b p delta) hfitted
  funext j
  let v := coords[j.val]
  have he := congrArg (fun q' : Factors n k => q' b.mode v.1 v.2) hqp
  change applyIncrementValues b.mode coords delta p b.mode v.1 v.2 = p b.mode v.1 v.2 at he
  rw [applyIncrementValues_coordinate, ite_eq_left rfl] at he
  have hv : (v.1, v.2) = coords[j.val] := rfl
  rw [hv, coordinateDelta_at_index coords (selectedCoordinates_nodup b)] at he
  have hj := congrFun hdelta j
  rw [hj] at he
  linarith

/-- The actual block computation returns the unique minimizer in the frozen specification. -/
theorem blockUpdate_unique {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k)
    (h : designInjective b p) :
    ∃ q, (∀ cost, ((blockUpdate T b p).run cost).1 = some q) ∧ uniqueMinimizer T b p q := by
  exact blockUpdate_unique_stored T b p (storedDesign_injective b p h)

/-- An independently established unique minimizer is exactly the computed proposal. -/
theorem blockUpdate_of_uniqueMinimizer {n k : ℕ} (T : Tensor n) (b : Block k)
    (p q : Factors n k) (hd : designInjective b p) (hq : uniqueMinimizer T b p q)
    (cost : ℕ) : ((blockUpdate T b p).run cost).1 = some q := by
  obtain ⟨v, hv, hvunique⟩ := blockUpdate_unique T b p hd
  have hvq : v = q := hq.2 v hvunique.1
  exact hvq ▸ hv cost

/-- A unique minimizer strictly improves the objective whenever the old array is different. -/
theorem strict_of_uniqueMinimizer_of_ne {n k : ℕ} (T : Tensor n) (b : Block k)
    (p q : Factors n k) (hq : uniqueMinimizer T b p q) (hne : q ≠ p) :
    residual T q < residual T p := by
  have hp : admissible b p p := by intro m i l h; rfl
  have hle := hq.1.2 p hp
  apply lt_of_le_of_ne hle
  intro he
  have hpmin : minimizes T b p p := by
    refine ⟨hp, ?_⟩
    intro v hv
    rw [← he]
    exact hq.1.2 v hv
  exact hne (hq.2 p hpmin).symm

end Proof
