/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessBasisTransitions

/-!
# The full eleven-visit scalar basis plan for both corrected witness cycles
-/

@[expose] public section

noncomputable section

namespace Proof

def witnessCycleXi (star late : Bool) (k : ℕ) (xi zeta h w : ℝ) : ℝ :=
  if star then if 6 ≤ k ∧ k < 8 then witnessStarXi xi zeta h w else xi
  else if late then if k < 3 then xi
    else if k < 11 then witnessOneXi xi zeta h else witnessExceptionalXi xi zeta h w
  else if 3 ≤ k ∧ k < 11 then witnessOneXi xi zeta h else xi

def witnessCycleZeta (star late : Bool) (k : ℕ) (xi zeta h w : ℝ) : ℝ :=
  if star then if 3 ≤ k ∧ k < 11 then witnessStarZeta xi zeta h else zeta
  else if late then if k < 8 then zeta else witnessExceptionalZeta xi zeta h w
  else if 6 ≤ k ∧ k < 8 then witnessOneZeta xi zeta h w else zeta

theorem witness_cycle_bases_positive (star late : Bool) (k : ℕ) (xi zeta h w : ℝ)
    (hxi : 0 < xi) (hzeta : 0 < zeta) (hh : 0 < h) (hh1 : h < 1) (hw : w < 1)
    (hmargin : star = false → late = true → h * (1 - w) < xi * zeta) :
    0 < witnessCycleXi star late k xi zeta h w ∧
      0 < witnessCycleZeta star late k xi zeta h w := by
  have hs := witness_star_positive xi zeta h w hxi hzeta hh hh1 hw
  have ho := witness_one_positive xi zeta h w hxi hzeta hh hh1 hw
  cases star
  · cases late
    · simp only [witnessCycleXi, witnessCycleZeta, Bool.false_eq_true, ite_false]
      constructor <;> split_ifs <;> first | exact hxi | exact hzeta | exact ho.1 | exact ho.2
    · have he := witness_exceptional_positive xi zeta h w hxi hzeta hh1 (hmargin rfl rfl)
      simp only [witnessCycleXi, witnessCycleZeta, Bool.false_eq_true, ite_false, ite_true]
      constructor <;> split_ifs
      all_goals first | exact hxi | exact hzeta | exact he.1 | exact he.2.1 | exact he.2.2
  · simp only [witnessCycleXi, witnessCycleZeta, ite_true]
    constructor <;> split_ifs <;> first | exact hxi | exact hzeta | exact hs.1 | exact hs.2

theorem witness_cycle_X_recursion (star late : Bool) (j : Fin 11) (xi zeta h w : ℝ)
    (hj : (cycleEntry star j).1 = true) (hm : cycleMode star j = 0) :
    witnessCycleXi star late (j.val+1) xi zeta h w =
      witnessCycleXi star late j.val xi zeta h w -
        (witnessPrincipalXScale star (j.val+1) h w - witnessPrincipalXScale star j.val h w) *
          witnessPrincipalYScale star j.val h w /
            witnessCycleZeta star late j.val xi zeta h w ∧
      witnessCycleZeta star late (j.val+1) xi zeta h w =
        witnessCycleZeta star late j.val xi zeta h w := by
  cases star <;> cases late <;> fin_cases j <;>
    norm_num [cycleEntry, cycleMode, cycleVisits] at *
  all_goals norm_num [witnessCycleXi, witnessCycleZeta, witnessPrincipalXScale,
    witnessPrincipalYScale, witnessStarXi, witnessStarZeta, witnessOneXi,
    witnessExceptionalXi, witnessExceptionalZeta]
  all_goals ring

theorem witness_cycle_Y_recursion (star late : Bool) (j : Fin 11) (xi zeta h w : ℝ)
    (hj : (cycleEntry star j).1 = true) (hm : cycleMode star j = 1)
    (hdefault : star = true ∨ j.val ≠ 5 ∨ late = false) :
    witnessCycleXi star late (j.val+1) xi zeta h w =
      witnessCycleXi star late j.val xi zeta h w ∧
    witnessCycleZeta star late (j.val+1) xi zeta h w =
      witnessCycleZeta star late j.val xi zeta h w - witnessPrincipalXScale star j.val h w *
        (witnessPrincipalYScale star (j.val+1) h w - witnessPrincipalYScale star j.val h w) /
          witnessCycleXi star late j.val xi zeta h w := by
  cases star <;> cases late <;> fin_cases j <;>
    norm_num [cycleEntry, cycleMode, cycleVisits] at *
  all_goals norm_num [witnessCycleXi, witnessCycleZeta, witnessPrincipalXScale,
    witnessPrincipalYScale, witnessStarXi, witnessStarZeta, witnessOneXi,
    witnessOneZeta, witnessExceptionalXi, witnessExceptionalZeta]
  all_goals ring

theorem witness_cycle_auxiliary_recursion (star late : Bool) (j : Fin 11)
    (xi zeta h w : ℝ) (hj : (cycleEntry star j).1 = false) :
    witnessCycleXi star late (j.val+1) xi zeta h w =
      witnessCycleXi star late j.val xi zeta h w ∧
    witnessCycleZeta star late (j.val+1) xi zeta h w =
      witnessCycleZeta star late j.val xi zeta h w := by
  cases star <;> cases late <;> fin_cases j <;>
    norm_num [cycleEntry, cycleVisits, witnessCycleXi, witnessCycleZeta] at *

theorem witness_cycle_start (star late : Bool) (xi zeta h w : ℝ) :
    witnessCycleXi star late 0 xi zeta h w = xi ∧
      witnessCycleZeta star late 0 xi zeta h w = zeta := by
  cases star <;> cases late <;> norm_num [witnessCycleXi, witnessCycleZeta]

theorem witness_cycle_end (star late : Bool) (xi zeta h w : ℝ) :
    witnessCycleXi star late 11 xi zeta h w =
        (if star = false ∧ late = true then witnessExceptionalXi xi zeta h w else xi) ∧
      witnessCycleZeta star late 11 xi zeta h w =
        (if star = false ∧ late = true then witnessExceptionalZeta xi zeta h w else zeta) := by
  cases star <;> cases late <;> norm_num [witnessCycleXi, witnessCycleZeta]

end Proof
