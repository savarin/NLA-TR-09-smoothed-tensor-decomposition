/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CertifiedPrefix
public import Proof.TwentySchedule

/-!
# The certified actual seventeen-step preparation prefix
-/

@[expose] public section

noncomputable section

namespace Proof

def preparationPairBlocks (r j : ℕ) : List (Block (width r)) :=
  (List.range j).flatMap (fun a =>
    [auxiliaryBlock r 0 ⟨a % 6, Nat.mod_lt _ (by decide)⟩,
      auxiliaryBlock r 1 ⟨a % 6, Nat.mod_lt _ (by decide)⟩])

theorem opening_prefix {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T) :
    CertifiedPrefix T [firstXBlock r, firstYBlock r] (initial r s)
      (openingSecondState hr s T h) := by
  have hs := h.actual_steps hr hn s T
  have hx : ActualStep T (firstXBlock r) (initial r s) (firstXSolution hr s T) :=
    ⟨hs.1.1, hs.1.2.1, hs.2.2.1, hs.1.2.2⟩
  have hy : ActualStep T (firstYBlock r) (firstXSolution hr s T)
      (openingSecondState hr s T h) :=
    ⟨hs.2.1.1, hs.2.1.2.1, hs.2.2.2.1, hs.2.1.2.2⟩
  exact .step _ _ _ _ _ hx (.single hy)

theorem preparation_pair_prefix {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (j : Fin 6) (p : Factors n (width r))
    (hs : PreparationPairSuccess hr s T h j p) :
    CertifiedPrefix T [auxiliaryBlock r 0 j, auxiliaryBlock r 1 j] p
      (preparationYState hr s T h j p) := by
  have hx : ActualStep T (auxiliaryBlock r 0 j) p (preparationXState hr s T j p) :=
    ⟨hs.1.1, hs.1.2.1, hs.2.2.1, hs.1.2.2⟩
  have hy : ActualStep T (auxiliaryBlock r 1 j) (preparationXState hr s T j p)
      (preparationYState hr s T h j p) :=
    ⟨hs.2.1.1, hs.2.1.2.1, hs.2.2.2.1, hs.2.1.2.2⟩
  exact .step _ _ _ _ _ hx (.single hy)

theorem preparation_pairs_prefix {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T)
    (hpairs : ∀ a : Fin 6, PreparationPairSuccess hr s T h a (preparedPairs hr s T h a.val))
    (j : ℕ) (hj : j ≤ 6) :
    CertifiedPrefix T (preparationPairBlocks r j) (openingSecondState hr s T h)
      (preparedPairs hr s T h j) := by
  induction j with
  | zero => exact .nil _
  | succ j ih =>
      have hlt : j < 6 := by omega
      let a : Fin 6 := ⟨j, hlt⟩
      have he : (⟨j % 6, Nat.mod_lt j (by decide)⟩ : Fin 6) = a := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hlt
      have hstep := preparation_pair_prefix hr s T h a _ (hpairs a)
      have hprefix := (ih (by omega)).append hstep
      have hend : preparationYState hr s T h a (preparedPairs hr s T h j) =
          preparedPairs hr s T h (j + 1) := by
        simp only [preparedPairs, dite_eq_left hlt]
        rfl
      rw [hend] at hprefix
      simpa only [preparationPairBlocks, List.range_succ, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, he] using hprefix

theorem preparation_prefix {n r : ℕ} (hr : 2 ≤ r) (hn : r < n) (s : Signs r)
    (T : Tensor n) (h : OpeningCertificate hr s T)
    (hpairs : ∀ a : Fin 6, PreparationPairSuccess hr s T h a (preparedPairs hr s T h a.val))
    (hextras : PreparationExtrasSuccess hr s T h) :
    CertifiedPrefix T (preparationBlocks r) (initial r s) (preparedAll hr s T h) := by
  have ho := opening_prefix hr hn s T h
  have hp := preparation_pairs_prefix hr s T h hpairs 6 le_rfl
  have he : CertifiedPrefix T [auxiliaryBlock r 0 2, auxiliaryBlock r 1 4,
      auxiliaryBlock r 0 5] (preparedPairs hr s T h 6) (preparedAll hr s T h) :=
    .step _ _ _ _ _ hextras.1 (.step _ _ _ _ _ hextras.2.1 (.single hextras.2.2.1))
  have hall := (ho.append hp).append he
  exact hall

end Proof
