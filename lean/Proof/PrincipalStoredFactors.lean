/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RecordedPrincipalActual

/-!
# Stored factor changes and actual L-slot capture

These equalities inspect the complete arrays installed by the certified exceptional blocks.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principalXStep_g {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    gFactor hr (principalXStep hr p G U v) 0 = fun i a => gFactor hr p 0 i a + G i a := by
  funext i a
  simp only [gFactor, principalXStep, incrementFactors, firstXBlock, block, ite_true,
    principalXDelta, Equiv.symm_apply_apply, firstXGroups]

theorem principalXStep_u {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    uFactor hr (principalXStep hr p G U v) 0 = fun i a => uFactor hr p 0 i a + U i a := by
  funext i a
  simp only [uFactor, principalXStep, incrementFactors, firstXBlock, block, ite_true,
    principalXDelta, Equiv.symm_apply_apply, firstXGroups]

theorem principalXStep_v {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    vFactor hr (principalXStep hr p G U v) 0 = fun i => vFactor hr p 0 i + v i := by
  funext i
  simp only [vFactor, principalXStep, incrementFactors, firstXBlock, block, ite_true,
    principalXDelta, Equiv.symm_apply_apply, firstXGroups]

theorem principalXStep_other {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (m : Fin 3) (hm : m ≠ 0) :
    (principalXStep hr p G U v) m = p m := by
  funext i l
  simp only [principalXStep, incrementFactors, firstXBlock, block]
  exact ite_eq_right hm

/-- The exceptional X solve writes its extra increment into the physical recorded column. -/
theorem recorded_x_capture {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (j : Fin (3 * r - 1)) (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    let e := Equiv.swap (vSlot r hr) (recordedSlot r hr j)
    let q := permuteFactors e.symm (principalXStep hr (permuteFactors e p) G U v)
    q 0 i (recordedSlot r hr j) = p 0 i (recordedSlot r hr j) + v i := by
  intro e q
  have he : e.symm (recordedSlot r hr j) = vSlot r hr := by
    exact Equiv.swap_apply_right _ _
  change principalXStep hr (permuteFactors e p) G U v 0 i (e.symm (recordedSlot r hr j)) = _
  rw [he]
  have hv := congrFun (principalXStep_v hr (permuteFactors e p) G U v) i
  change principalXStep hr (permuteFactors e p) G U v 0 i (vSlot r hr) =
    permuteFactors e p 0 i (vSlot r hr) + v i at hv
  rw [hv]
  simp only [permuteFactors, e, Equiv.swap_apply_left]

/-- The exceptional Y solve writes the replacement U coordinate into the same physical L slot. -/
theorem recorded_y_capture {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (j : Fin (3 * r - 1)) (G U : Fin n → Fin r → ℝ) (i : Fin n) :
    let e := Equiv.swap (uFirstSlot r hr) (recordedSlot r hr j)
    let q := permuteFactors e.symm (principalYStep hr (permuteFactors e p) G U)
    q 1 i (recordedSlot r hr j) = p 1 i (recordedSlot r hr j) + U i (firstIndex r hr) := by
  intro e q
  have he : e.symm (recordedSlot r hr j) = uFirstSlot r hr := by
    exact Equiv.swap_apply_right _ _
  change principalYStep hr (permuteFactors e p) G U 1 i (e.symm (recordedSlot r hr j)) = _
  rw [he]
  have hu := congrFun (congrFun (principalYStep_u hr (permuteFactors e p) G U) i)
    (firstIndex r hr)
  change principalYStep hr (permuteFactors e p) G U 1 i (uFirstSlot r hr) =
    permuteFactors e p 1 i (uFirstSlot r hr) + U i (firstIndex r hr) at hu
  rw [hu]
  simp only [permuteFactors, e, Equiv.swap_apply_left]

end Proof
