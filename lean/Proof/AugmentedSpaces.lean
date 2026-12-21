/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessBases
public import Proof.ColumnBasis

/-!
# The signal space with one extra direction
-/

@[expose] public section

noncomputable section

namespace Proof

theorem signal_mem_augment {n r : ℕ} (B : Fin n → Fin r → ℝ) (f v : Fin n → ℝ)
    (hv : v ∈ Set.range (designImage B)) :
    v ∈ Set.range (designImage (augmentFrame B f)) := by
  obtain ⟨c, rfl⟩ := hv
  refine ⟨Fin.snoc c 0, ?_⟩
  rw [augmentFrame_design]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]

theorem extra_mem_augment {n r : ℕ} (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) :
    f ∈ Set.range (designImage (augmentFrame B f)) := by
  refine ⟨Fin.snoc (0 : Fin r → ℝ) 1, ?_⟩
  rw [augmentFrame_design]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, one_mul]
  funext i
  simp only [designImage, mul_zero, Finset.sum_const_zero, zero_add]

theorem augmentFrame_columns_mem {n r : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (hU : ∀ a, (fun i => U i a) ∈ S) (hv : v ∈ S) :
    ∀ a, (fun i => augmentFrame U v i a) ∈ S := by
  intro a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simpa only [augmentFrame, Fin.snoc_last] using hv
  · simpa only [augmentFrame, Fin.snoc_castSucc] using hU b

end Proof
