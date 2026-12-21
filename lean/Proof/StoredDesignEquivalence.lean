/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.BlockMinimizer

/-!
# Stored design injectivity implies the frozen mathematical design specification
-/

@[expose] public section

noncomputable section

namespace Proof

theorem designInjective_of_stored {n k : ℕ} (b : Block k) (p : Factors n k)
    (hD : Function.Injective (designImage (storedDesign b p))) : designInjective b p := by
  have hzero : residual (fitted p) p = 0 := by simp [residual]
  have hpmin : minimizes (fitted p) b p p := by
    refine ⟨?_, ?_⟩
    · intro m i l _
      rfl
    · intro q _
      rw [hzero]
      exact residual_nonneg _ q
  obtain ⟨q, _, hq⟩ := blockUpdate_unique_stored (fitted p) b p hD
  have hqp : p = q := hq.2 p hpmin
  rw [← hqp] at hq
  intro v hv hfit
  apply hq.2 v
  refine ⟨hv, ?_⟩
  intro z _
  have hz : residual (fitted p) v = 0 := by simp [residual, hfit]
  rw [hz]
  exact residual_nonneg _ z

end Proof
