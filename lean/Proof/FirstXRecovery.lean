/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.InitialGeometry

/-!
# The first actual higher-rank update

The first-X target is a unique minimizer of the full frozen block and hence is the result
of the actual counted solver. Strictness requires precisely the nonzero projected g target.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def firstXSolution {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n) :
    Factors n (width r) :=
  firstXState hr s
    (frameFit (tensorContraction T (initialG s)) (initialFrame s))
    (firstXTargetU (tensorContraction T (initialG s)) (tensorContraction T (initialU s))
      (initialFrame s) (firstIndex r hr))
    (firstXTargetV (tensorContraction T (initialU s)) (initialExtra s))

/-- The mathematical first target uniquely minimizes the actual full-width block objective. -/
theorem firstXSolution_unique {n r : ℕ} (hr : 2 ≤ r) (hn : r < n)
    (s : Signs r) (T : Tensor n) :
    uniqueMinimizer T (firstXBlock r) (initial r s) (firstXSolution hr s T) := by
  have hF := initialFrame_gram hn.le s
  have hf := initialExtra_unit hn s
  have horth := initialFrame_extra_orthogonal hn s
  have hg := initialG_unit (by omega : 0 < n) s
  have hu := initialU_unit (by omega : 2 < n) s
  have hgu := initialG_U_orthogonal (by omega : 2 < n) s
  have hadm : admissible (firstXBlock r) (initial r s) (firstXSolution hr s T) :=
    firstXState_admissible hr s _ _ _
  have hmin : ∀ q, admissible (firstXBlock r) (initial r s) q →
      residual T (firstXSolution hr s T) ≤ residual T q := by
    intro q hq
    rw [firstXState_reconstruct hr s q hq]
    unfold firstXSolution
    rw [residual_firstXState hr s T _ _ _ hg hu hgu,
      residual_firstXState hr s T _ _ _ hg hu hgu]
    have hh := firstX_minimizes (tensorContraction T (initialG s))
      (tensorContraction T (initialU s)) (initialFrame s) (initialExtra s) (firstIndex r hr)
      (fun i a => q 0 i (slotGroupEquiv r hr (.inl a)))
      (fun i a => q 0 i (slotGroupEquiv r hr (.inr (.inl a))))
      (fun i => q 0 i (slotGroupEquiv r hr (.inr (.inr (.inl ()))))) hF hf horth
    linarith only [hh]
  refine ⟨⟨hadm, hmin⟩, ?_⟩
  intro q hq
  let Xq := fun i a => q 0 i (slotGroupEquiv r hr (.inl a))
  let Uq := fun i a => q 0 i (slotGroupEquiv r hr (.inr (.inl a)))
  let vq := fun i => q 0 i (slotGroupEquiv r hr (.inr (.inr (.inl ()))))
  have heq : q = firstXState hr s Xq Uq vq := firstXState_reconstruct hr s q hq.1
  have hres : residual T q = residual T (firstXSolution hr s T) :=
    le_antisymm (hq.2 _ hadm) (hmin q hq.1)
  have hslice : firstXLoss (tensorContraction T (initialG s))
      (tensorContraction T (initialU s)) (initialFrame s) (initialExtra s)
      (firstIndex r hr) Xq Uq vq =
      firstXLoss (tensorContraction T (initialG s)) (tensorContraction T (initialU s))
        (initialFrame s) (initialExtra s) (firstIndex r hr)
        (frameFit (tensorContraction T (initialG s)) (initialFrame s))
        (firstXTargetU (tensorContraction T (initialG s)) (tensorContraction T (initialU s))
          (initialFrame s) (firstIndex r hr))
        (firstXTargetV (tensorContraction T (initialU s)) (initialExtra s)) := by
    rw [heq] at hres
    unfold firstXSolution at hres
    rw [residual_firstXState hr s T _ _ _ hg hu hgu,
      residual_firstXState hr s T _ _ _ hg hu hgu] at hres
    exact add_left_cancel hres
  obtain ⟨hX, hU, hv⟩ := (firstX_unique _ _ _ _ _ Xq Uq vq hF hf horth).mp hslice
  rw [heq, hX, hU, hv]
  rfl

/-- The first target on zero input is exactly the stored initializer. -/
theorem firstXSolution_zero {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) :
    firstXSolution (n := n) hr s 0 = initial r s := by
  have hX : frameFit (tensorContraction (0 : Tensor n) (initialG s)) (initialFrame s) = 0 := by
    funext i a
    simp [frameFit, normalRhs, tensorContraction]
  have hU : firstXTargetU (tensorContraction (0 : Tensor n) (initialG s))
      (tensorContraction (0 : Tensor n) (initialU s)) (initialFrame s) (firstIndex r hr) = 0 := by
    funext i a
    simp [firstXTargetU, firstCoupling, frameFit, normalRhs, tensorContraction]
  have hv : firstXTargetV (tensorContraction (0 : Tensor n) (initialU s)) (initialExtra s) = 0 := by
    funext i
    simp [firstXTargetV, tensorContraction]
  unfold firstXSolution
  rw [hX, hU, hv, firstXState_zero]

/-- The frozen first block has injective design for every allowed initialization sign string. -/
theorem firstX_initial_designInjective {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r) :
    designInjective (firstXBlock r) (initial (n := n) r s) := by
  apply designInjective_of_zero_unique _ _ (fitted_initial_zero r s)
  have he := firstXSolution_unique hr hn s (0 : Tensor n)
  rwa [firstXSolution_zero] at he

/-- The counted first update returns exactly the mathematical first target, at any counter. -/
theorem firstX_counted_update {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (cost : ℕ) :
    ((blockUpdate T (firstXBlock r) (initial r s)).run cost).1 =
      some (firstXSolution hr s T) := by
  exact blockUpdate_of_uniqueMinimizer T (firstXBlock r) (initial r s)
    (firstXSolution hr s T) (firstX_initial_designInjective hr hn s)
    (firstXSolution_unique hr hn s T) cost

/-- The actual first full-width update is strict when its principal target is nonzero. -/
theorem firstX_strict_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n)
    (hP : frameFit (tensorContraction T (initialG s)) (initialFrame s) ≠ 0) :
    residual T (firstXSolution hr s T) < residual T (initial r s) := by
  rw [← firstXState_zero hr s]
  unfold firstXSolution
  rw [residual_firstXState hr s T _ _ _ (initialG_unit (by omega) s)
      (initialU_unit (by omega) s) (initialG_U_orthogonal (by omega) s),
    residual_firstXState hr s T _ _ _ (initialG_unit (by omega) s)
      (initialU_unit (by omega) s) (initialG_U_orthogonal (by omega) s)]
  have hh := firstX_strict (tensorContraction T (initialG s))
    (tensorContraction T (initialU s)) (initialFrame s) (initialExtra s) (firstIndex r hr)
    (initialFrame_gram hn.le s) (initialExtra_unit hn s)
    (initialFrame_extra_orthogonal hn s) hP
  linarith only [hh]

end Proof
