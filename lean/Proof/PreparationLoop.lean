/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationPair

/-!
# The actual six-pair preparation loop

The invariant tracks the entire stored third factor, all untouched groups, both factors of
every completed group, and the full tensor residual. Each pair is a forced counted ALS update.
-/

@[expose] public section

noncomputable section

namespace Proof

def preparedPairs {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) : ℕ → Factors n (width r)
  | 0 => openingSecondState hr s T h
  | j + 1 => if hj : j < 6 then preparationYState hr s T h ⟨j, hj⟩ (preparedPairs hr s T h j)
    else preparedPairs hr s T h j

structure PreparationInvariant {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : ℕ) (p : Factors n (width r)) : Prop where
  third : p 2 = (initial r s) 2
  unvisited : ∀ a : Fin 6, j ≤ a.val → ∀ mode i l,
    p mode i (auxiliarySlotEquiv r hr 0 a l).val = initial r s mode i (auxiliarySlotEquiv r hr 0 a
      l).val
  visited : ∀ a : Fin 6, a.val < j →
    selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 0 = prepXTarget s T a ∧
    selectedMode (auxiliaryBlock r 0 a) p (auxiliarySlotEquiv r hr 0 a) 1 = h.Q
  error : ∀ i j' t, T i j' t - fitted p i j' t =
    threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j' t +
      prepTheta j * tensorContraction T (initialH s) i j' *
        (initialH s t - prepPrevious j * initialG s t)

theorem preparationInvariant_initial {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) :
    PreparationInvariant hr s T h 0 (openingSecondState hr s T h) := by
  constructor
  · funext i l
    simp only [openingSecondState, firstYState, firstXState,
      show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
  · intro a ha mode i l
    exact firstY_auxiliary_untouched hr s _ _ _ _ _ 0 mode a l i
  · intro a ha
    omega
  · intro i j t
    simpa only [openingSecondState, prepTheta, prepPrevious, ite_true, one_mul, zero_mul,
      sub_zero] using
      firstY_plane_residual hr s T _ _ _ _ _ h.coordinate h.gFit h.uFit i j t

/-- One actual pair advances the full state invariant and preserves every other group's values. -/
theorem PreparationInvariant.step {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0)
    (j : ℕ) (hj : j < 6) (p : Factors n (width r))
    (hi : PreparationInvariant hr s T h j p) :
    PreparationInvariant hr s T h (j + 1) (preparationYState hr s T h ⟨j, hj⟩ p) := by
  let a : Fin 6 := ⟨j, hj⟩
  have hs := preparation_pair_actual hr hn s T h hT a p (hi.unvisited a le_rfl) hi.error
  constructor
  · have hx := replaceSelected_preserves_third (auxiliaryBlock r 0 a) p
      (auxiliarySlotEquiv r hr 0 a) (prepXTarget s T a) (by change (0 : Fin 3) ≠ 2; decide)
    have hy := replaceSelected_preserves_third (auxiliaryBlock r 1 a)
      (preparationXState hr s T a p) (auxiliarySlotEquiv r hr 1 a) h.Q
      (by change (1 : Fin 3) ≠ 2; decide)
    exact hy.trans (hx.trans hi.third)
  · intro b hb mode i l
    have hab : a ≠ b := by
      intro he
      have hv := congrArg Fin.val he
      change j = b.val at hv
      omega
    unfold preparationYState preparationXState
    rw [replaceSelected_auxiliary_other hr a b hab 1 0 mode,
      replaceSelected_auxiliary_other hr a b hab 0 0 mode]
    exact hi.unvisited b (by omega) mode i l
  · intro b hb
    by_cases hbj : b.val = j
    · have he : b = a := Fin.ext hbj
      subst b
      exact preparation_pair_factors hr s T h a p
    · have hbold : b.val < j := by omega
      have hab : a ≠ b := by
        intro he
        have hv := congrArg Fin.val he
        exact hbj hv.symm
      have hsame : ∀ mode, selectedMode (auxiliaryBlock r 0 b)
          (preparationYState hr s T h a p) (auxiliarySlotEquiv r hr 0 b) mode =
          selectedMode (auxiliaryBlock r 0 b) p (auxiliarySlotEquiv r hr 0 b) mode := by
        intro mode
        funext i l
        unfold selectedMode preparationYState preparationXState
        rw [replaceSelected_auxiliary_other hr a b hab 1 0 mode,
          replaceSelected_auxiliary_other hr a b hab 0 0 mode]
      rw [hsame 0, hsame 1]
      exact hi.visited b hbold
  · exact hs.2.2.2.2

/-- Every stored state in the finite six-pair loop has the complete invariant. -/
theorem preparedPairs_invariant {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) (j : ℕ) (hj : j ≤ 6) :
    PreparationInvariant hr s T h j (preparedPairs hr s T h j) := by
  induction j with
  | zero => exact preparationInvariant_initial hr s T h
  | succ j ih =>
      have hlt : j < 6 := by omega
      simp only [preparedPairs, dite_eq_left hlt]
      exact PreparationInvariant.step hr hn s T h hT j hlt _ (ih (by omega))

/-- All twelve actual auxiliary proposals are uniquely minimizing and strictly decreasing. -/
theorem preparation_all_pairs {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) (j : Fin 6) :
    PreparationPairSuccess hr s T h j (preparedPairs hr s T h j.val) := by
  have hi := preparedPairs_invariant hr hn s T h hT j.val (by have hj := j.isLt; omega)
  exact preparation_pair_actual hr hn s T h hT j _ (hi.unvisited j le_rfl) hi.error

/-- The last first-visit pair returns the full residual to slope zero, with every group stored. -/
theorem prepared_six_residual {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hT : T ⟨0, by omega⟩ ⟨r, hn⟩ ⟨1, by omega⟩ ≠ 0) (i j t : Fin n) :
    T i j t - fitted (preparedPairs hr s T h 6) i j t =
      threeSliceRemainder T (initialG s) (initialH s) (initialU s) i j t +
        prepTheta 6 * tensorContraction T (initialH s) i j * initialH s t := by
  have hi := preparedPairs_invariant hr hn s T h hT 6 le_rfl
  simpa only [prepPrevious_six, zero_mul, sub_zero] using hi.error i j t

end Proof
