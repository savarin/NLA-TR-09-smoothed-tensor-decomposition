/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstYState

/-!
# The second actual higher-rank update

Under Section 2's source rank and coordinate conditions, the full-width second block has
injective design and the counted solver returns exactly its displayed unique minimizer.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

/-- P and R injectivity forces all second-block coordinates from the two fitted slices. -/
theorem firstY_designInjective {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (P R : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hP : Function.Injective (designImage P)) (hR : Function.Injective (designImage R)) :
    designInjective (firstYBlock r) (firstXState hr s P R v) := by
  intro q hq hf
  let Yq := fun i a => q 1 i (slotGroupEquiv r hr (.inl a))
  let Uq := fun i a => q 1 i (slotGroupEquiv r hr (.inr (.inl a)))
  have heq : q = firstYState hr s P R v Yq Uq := firstYState_reconstruct hr s P R v q hq
  rw [heq, ← firstYState_initial hr s P R v,
    fitted_firstYState, fitted_firstYState] at hf
  have hg := congrArg (fun T : Tensor n => tensorContraction T (initialG s)) hf
  rw [tensorContraction_two_g _ _ _ _ (initialG_unit (by omega) s)
      (initialG_U_orthogonal (by omega) s),
    tensorContraction_two_g _ _ _ _ (initialG_unit (by omega) s)
      (initialG_U_orthogonal (by omega) s)] at hg
  have hY : Yq = initialFrame s := factorProduct_right_injective P hP hg
  have hu := congrArg (fun T : Tensor n => tensorContraction T (initialU s)) hf
  rw [tensorContraction_two_h _ _ _ _ (initialU_unit (by omega) s)
      (initialG_U_orthogonal (by omega) s),
    tensorContraction_two_h _ _ _ _ (initialU_unit (by omega) s)
      (initialG_U_orthogonal (by omega) s)] at hu
  have hprod : factorProduct R Uq = factorProduct R (initialFrame s) := by
    funext i j
    have hi := congrFun (congrFun hu i) j
    rw [hY] at hi
    unfold firstYUSlice at hi
    linarith
  have hU : Uq = initialFrame s := factorProduct_right_injective R hR hprod
  rw [heq, hY, hU, firstYState_initial]

/-- The source target is the unique minimizer of the full actual second block. -/
theorem firstYSolution_unique {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (P R Q : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (a : Fin r → ℝ)
    (hP : Function.Injective (designImage P)) (hR : Function.Injective (designImage R))
    (hv : designImage R a = v)
    (hG : tensorContraction T (initialG s) = factorProduct P Q)
    (hH : tensorContraction T (initialU s) =
      (fun i j => P i (firstIndex r hr) * Q j (firstIndex r hr) + factorProduct R Q i j)) :
    uniqueMinimizer T (firstYBlock r) (firstXState hr s P R v)
      (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a)) := by
  have hadm := firstYState_admissible hr s P R Q (factorAdjust Q (initialExtra s) a) v
  have ht : residual T (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a)) =
      tensorSq (twoSliceRemainder T (initialG s) (initialU s)) := by
    rw [residual_firstYState hr hn s, hG, hH,
      firstY_target_zero P R Q v (initialExtra s) (firstIndex r hr) a hv, add_zero]
  have hmin : ∀ q, admissible (firstYBlock r) (firstXState hr s P R v) q →
      residual T (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a)) ≤ residual T q := by
    intro q hq
    rw [firstYState_reconstruct hr s P R v q hq, ht, residual_firstYState hr hn s]
    have hh := firstYLoss_nonneg (tensorContraction T (initialG s))
      (tensorContraction T (initialU s)) P R
      (fun i a => q 1 i (slotGroupEquiv r hr (.inl a)))
      (fun i a => q 1 i (slotGroupEquiv r hr (.inr (.inl a))))
      v (initialExtra s) (firstIndex r hr)
    linarith only [hh]
  refine ⟨⟨hadm, hmin⟩, ?_⟩
  intro q hq
  let Yq := fun i a => q 1 i (slotGroupEquiv r hr (.inl a))
  let Uq := fun i a => q 1 i (slotGroupEquiv r hr (.inr (.inl a)))
  have heq : q = firstYState hr s P R v Yq Uq := firstYState_reconstruct hr s P R v q hq.1
  have he : residual T q = tensorSq (twoSliceRemainder T (initialG s) (initialU s)) := by
    rw [← ht]
    exact le_antisymm (hq.2 _ hadm) (hmin q hq.1)
  have hz : firstYLoss (factorProduct P Q)
      (fun i j => P i (firstIndex r hr) * Q j (firstIndex r hr) + factorProduct R Q i j)
      P R Yq Uq v (initialExtra s) (firstIndex r hr) = 0 := by
    rw [heq, residual_firstYState hr hn s, hG, hH] at he
    linarith only [he]
  obtain ⟨hY, hU⟩ := (firstY_unique P R Q Yq Uq v (initialExtra s)
    (firstIndex r hr) a hP hR hv).mp hz
  rw [heq, hY, hU]

/-- The second actual counted solve returns precisely the source target at every counter. -/
theorem firstY_counted_update {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (P R Q : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (a : Fin r → ℝ)
    (hP : Function.Injective (designImage P)) (hR : Function.Injective (designImage R))
    (hv : designImage R a = v)
    (hG : tensorContraction T (initialG s) = factorProduct P Q)
    (hH : tensorContraction T (initialU s) =
      (fun i j => P i (firstIndex r hr) * Q j (firstIndex r hr) + factorProduct R Q i j))
    (cost : ℕ) :
    ((blockUpdate T (firstYBlock r) (firstXState hr s P R v)).run cost).1 =
      some (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a)) := by
  exact blockUpdate_of_uniqueMinimizer T (firstYBlock r) (firstXState hr s P R v)
    (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a))
    (firstY_designInjective hr hn s P R v hP hR)
    (firstYSolution_unique hr hn s T P R Q v a hP hR hv hG hH) cost

/-- A changed g-slice fit makes this actual second-block improvement strict. -/
theorem firstY_strict_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (P R Q : Fin n → Fin r → ℝ) (v : Fin n → ℝ) (a : Fin r → ℝ)
    (hP : Function.Injective (designImage P)) (hR : Function.Injective (designImage R))
    (hv : designImage R a = v)
    (hG : tensorContraction T (initialG s) = factorProduct P Q)
    (hH : tensorContraction T (initialU s) =
      (fun i j => P i (firstIndex r hr) * Q j (firstIndex r hr) + factorProduct R Q i j))
    (hchange : factorProduct P (initialFrame s) ≠ factorProduct P Q) :
    residual T (firstYState hr s P R v Q (factorAdjust Q (initialExtra s) a)) <
      residual T (firstXState hr s P R v) := by
  apply strict_of_uniqueMinimizer_of_ne _ _ _ _
    (firstYSolution_unique hr hn s T P R Q v a hP hR hv hG hH)
  intro he
  have hQ : Q = initialFrame s := by
    funext j a
    have hi := congrFun (congrFun (congrFun he 1) j) (slotGroupEquiv r hr (.inl a))
    simpa only [firstYState, ite_true, Equiv.symm_apply_apply, firstYGroups,
      firstXState, show (1 : Fin 3) ≠ 0 by decide, ite_false, initial_G_second hr s,
      initialFrame] using hi
  apply hchange
  rw [hQ]

end Proof
