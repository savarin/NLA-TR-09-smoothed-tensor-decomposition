/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalStoredFactors

/-!
# Inverse transport of a recorded principal block
-/

@[expose] public section

noncomputable section

namespace Proof

theorem permuteBlock_apply_inverse {k : ℕ} (e : Equiv.Perm (Fin k)) (b : Block k) :
    permuteBlock e (permuteBlock e.symm b) = b := by
  cases b with
  | mk mode columns =>
      apply congrArg (Block.mk mode)
      ext l
      simp only [permuteBlock, Finset.mem_preimage, Equiv.symm_apply_apply]

theorem permuteBlock_inverse {k : ℕ} (e : Equiv.Perm (Fin k)) (b : Block k) :
    permuteBlock e.symm (permuteBlock e b) = b := by
  exact permuteBlock_apply_inverse e.symm b

theorem ActualStep.unpermute {n k : ℕ} (e : Equiv.Perm (Fin k)) (T : Tensor n)
    (b : Block k) (p q : Factors n k) (h : ActualStep T (permuteBlock e.symm b) p q) :
    ActualStep T b (permuteFactors e p) (permuteFactors e q) := by
  have he := h.permute e T _ p q
  simpa only [permuteBlock_apply_inverse] using he

theorem gFactor_permute_fixed {n r : ℕ} (hr : 2 ≤ r)
    (e : Equiv.Perm (Fin (width r))) (p : Factors n (width r)) (m : Fin 3)
    (hg : ∀ a, e (slotGroupEquiv r hr (.inl a)) = slotGroupEquiv r hr (.inl a)) :
    gFactor hr (permuteFactors e p) m = gFactor hr p m := by
  funext i a
  change p m i (e (slotGroupEquiv r hr (.inl a))) = p m i (slotGroupEquiv r hr (.inl a))
  rw [hg]

theorem ActualStep.target_unique {n k : ℕ} {T : Tensor n} {b : Block k}
    {p q z : Factors n k} (h : ActualStep T b p q) (hz : ActualStep T b p z) : q = z := by
  exact hz.unique.2 q h.unique.1

end Proof
