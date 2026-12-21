/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.AuxiliaryProfileVisit
public import Proof.RecordedPrincipalActual

/-!
# Every principal selected set preserves every H profile
-/

@[expose] public section

noncomputable section

namespace Proof

theorem principalSlots_outside (r j a : ℕ) (star : Bool) (m : Fin 3) (l : ℕ)
    (hl : l ∈ principalSlots r j a star m) : l < 2 * r + 1 ∨ 8 * r + 1 ≤ l := by
  simp only [principalSlots] at hl
  split_ifs at hl <;>
    simp only [List.mem_append, gSlots, uSlots, List.mem_range, List.mem_range'_1,
      List.mem_cons, List.not_mem_nil, or_false, lSlot] at hl <;> omega

theorem AuxiliaryProfile.principal {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) (T : Tensor n)
    (h : OpeningCertificate hr s T) (p q : Factors n (width r))
    (hp : AuxiliaryProfile hr s T h p) (j a : ℕ) (star : Bool) (m : Fin 3) (hm : m ≠ 2)
    (hq : admissible (block r m (principalSlots r j a star m)) p q) :
    AuxiliaryProfile hr s T h q := by
  have hnot : ∀ b : Fin 6, ∀ l : Fin r,
      (auxiliarySlotEquiv r hr 0 b l).val ∉
        (block r m (principalSlots r j a star m)).columns := by
    intro b l hl
    have hmem : (auxiliarySlotEquiv r hr 0 b l).val.val ∈ principalSlots r j a star m := by
      simpa only [block, Finset.mem_filter, Finset.mem_univ, true_and] using hl
    have hout := principalSlots_outside r j a star m _ hmem
    exact auxiliary_not_mem_outside 0 b _ hout (auxiliarySlotEquiv r hr 0 b l).property
  constructor
  · funext i l
    exact (hq 2 i l (Or.inl (Ne.symm hm))).trans (congrFun (congrFun hp.1 i) l)
  · intro b
    obtain ⟨x, y, hx, hy, hs, hX, hY⟩ := hp.2 b
    refine ⟨x, y, hx, hy, hs, ?_, ?_⟩
    · have he : selectedMode (auxiliaryBlock r 0 b) q (auxiliarySlotEquiv r hr 0 b) 0 =
          selectedMode (auxiliaryBlock r 0 b) p (auxiliarySlotEquiv r hr 0 b) 0 := by
        funext i l
        exact hq 0 i _ (Or.inr (hnot b l))
      exact he.trans hX
    · have he : selectedMode (auxiliaryBlock r 0 b) q (auxiliarySlotEquiv r hr 0 b) 1 =
          selectedMode (auxiliaryBlock r 0 b) p (auxiliarySlotEquiv r hr 0 b) 1 := by
        funext i l
        exact hq 1 i _ (Or.inr (hnot b l))
      exact he.trans hY

end Proof
