/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PreparationScalars

/-!
# Distinct auxiliary groups stay frozen at each other's visits

The actual H intervals are disjoint, even when their selected modes differ. Admissibility
therefore propagates the real initializer values on every group not yet visited.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem auxiliaryBlock_disjoint (r : ℕ) (m m' : Fin 3) (a b : Fin 6) (hab : a ≠ b) :
    Disjoint (auxiliaryBlock r m a).columns (auxiliaryBlock r m' b).columns := by
  rw [Finset.disjoint_left]
  intro l hla hlb
  have ha := (auxiliaryBlock_mem r m a l).mp hla
  have hb := (auxiliaryBlock_mem r m' b l).mp hlb
  have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · have hp := Nat.mul_le_mul_right r (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hp
    omega
  · have hp := Nat.mul_le_mul_right r (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hp
    omega

/-- Every scalar in another H group is fixed by a selected replacement. -/
theorem replaceSelected_auxiliary_other {n r : ℕ} (hr : 2 ≤ r) (a b : Fin 6)
    (hab : a ≠ b) (m m' mode : Fin 3) (p : Factors n (width r))
    (X : Fin n → Fin r → ℝ) (i : Fin n) (j : Fin r) :
    replaceSelected (auxiliaryBlock r m a) p (auxiliarySlotEquiv r hr m a) X
      mode i (auxiliarySlotEquiv r hr m' b j).val =
      p mode i (auxiliarySlotEquiv r hr m' b j).val := by
  have hd := auxiliaryBlock_disjoint r m m' a b hab
  have hnot : (auxiliarySlotEquiv r hr m' b j).val ∉ (auxiliaryBlock r m a).columns := by
    intro ha
    exact (Finset.disjoint_left.mp hd) ha (auxiliarySlotEquiv r hr m' b j).property
  exact replaceSelected_admissible _ _ _ X mode i _ (Or.inr hnot)

end Proof
