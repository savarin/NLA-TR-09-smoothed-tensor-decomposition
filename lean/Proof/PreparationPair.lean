/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationTargets

/-!
# The actual pair at any of the six preparation groups

An untouched group's initializer values and the current plane residual certify both
strict unique updates. The certificate records every frozen factor at its current full-width value.
-/

@[expose] public section

noncomputable section

namespace Proof

def preparationXState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (j : Fin 6) (p : Factors n (width r)) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j) (prepXTarget s T j)

def preparationYState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : Fin 6) (p : Factors n (width r)) : Factors n (width r) :=
  replaceSelected (auxiliaryBlock r 1 j) (preparationXState hr s T j p)
    (auxiliarySlotEquiv r hr 1 j) h.Q

def PreparationPairSuccess {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : Fin 6) (p : Factors n (width r)) : Prop :=
  let p1 := preparationXState hr s T j p
  let p2 := preparationYState hr s T h j p
  let bx := auxiliaryBlock r 0 j
  let byBlock := auxiliaryBlock r 1 j
  (designInjective bx p ∧ uniqueMinimizer T bx p p1 ∧ residual T p1 < residual T p) ∧
  (designInjective byBlock p1 ∧ uniqueMinimizer T byBlock p1 p2 ∧ residual T p2 < residual T p1) ∧
  (∀ cost, ((blockUpdate T bx p).run cost).1 = some p1) ∧
  (∀ cost, ((blockUpdate T byBlock p1).run cost).1 = some p2) ∧
  ∀ i j' t, T i j' t - fitted p2 i j' t =
    threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j' t +
      prepTheta (j.val + 1) * tensorContraction T (initialH s) i j' *
        (initialH s t - prepPrevious (j.val + 1) * initialG s t)

/-- Every first-visit preparation pair is forced by its actual stored state. -/
theorem preparation_pair_actual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0)
    (j : Fin 6) (p : Factors n (width r))
    (hinit : ∀ mode i l, p mode i (auxiliarySlotEquiv r hr 0 j l).val =
      initial r s mode i (auxiliarySlotEquiv r hr 0 j l).val)
    (hbase : ∀ i j' t, T i j' t - fitted p i j' t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j' t +
        prepTheta j.val * tensorContraction T (initialH s) i j' *
          (initialH s t - prepPrevious j.val * initialG s t)) :
    PreparationPairSuccess hr s T h j p := by
  have hRg := threeSliceRemainder_g T (initialG s) (initialH s) (initialU s)
    (initialG_unit (by omega) s) (initialG_U_orthogonal (by omega) s)
    (initialG_H_orthogonal (by omega) s)
  have hRh := threeSliceRemainder_h T (initialG s) (initialH s) (initialU s)
    (initialH_unit (by omega) s) (initialG_H_orthogonal (by omega) s)
    (initialH_U_orthogonal (by omega) s)
  have hY : selectedMode (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j) 1 =
      initialFrame s := by
    funext i a
    change p 1 i (auxiliarySlotEquiv r hr 0 j a).val = _
    rw [hinit, auxiliary_initial_second]
  have hX : selectedFactor (auxiliaryBlock r 0 j) p (auxiliarySlotEquiv r hr 0 j) = 0 := by
    funext i a
    change p 0 i (auxiliarySlotEquiv r hr 0 j a).val = 0
    rw [hinit]
    simp only [initial, ite_true]
  obtain ⟨hne, hi, hQ, hc⟩ := h.preparation_targets hr hn s T hT j
  have he := auxiliary_pair_actual hr hn s j T p
    (threeSliceRemainder T (initialG s) (initialH s) (initialU s))
    (prepTheta j.val) (prepPrevious j.val) (tensorContraction T (initialH s))
    hRg hRh (fun a t => hinit 2 t a) hY hX hbase h.Q hne hi hQ hc
  simpa only [PreparationPairSuccess, preparationXState, preparationYState, prepXTarget,
    prepTheta, prepPrevious_succ] using he

/-- The completed group stores the intended X target and the common right factor Q. -/
theorem preparation_pair_factors {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : Fin 6) (p : Factors n (width r)) :
    selectedMode (auxiliaryBlock r 0 j) (preparationYState hr s T h j p)
      (auxiliarySlotEquiv r hr 0 j) 0 = prepXTarget s T j ∧
    selectedMode (auxiliaryBlock r 0 j) (preparationYState hr s T h j p)
      (auxiliarySlotEquiv r hr 0 j) 1 = h.Q := by
  constructor
  · rw [auxiliary_selectedMode_eq hr j 0 1 0]
    unfold preparationYState
    rw [selectedMode_replace_other _ _ _ _ 0 (by change (0 : Fin 3) ≠ 1; decide)]
    exact auxiliary_after_x_selected hr j p (prepXTarget s T j)
  · change selectedFactor (auxiliaryBlock r 1 j) (preparationYState hr s T h j p)
      (auxiliarySlotEquiv r hr 1 j) = h.Q
    exact selectedFactor_replace _ _ _ _

end Proof
