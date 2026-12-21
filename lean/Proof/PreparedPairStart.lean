/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceSpectralData
public import Proof.PrincipalSupportOpening
public import Proof.PreparationPrefix

/-!
# The actual seventeen-block prefix starts the joint repeated-pair induction
-/

@[expose] public section

noncomputable section

namespace Proof

theorem SourceContext.preparation {n r : ℕ} (c : SourceContext n r)
    (hT : inputTensor c.w ⟨0, by have hr := c.hr; have hn := c.hn; omega⟩ ⟨r, c.hn⟩
      ⟨1, by have hr := c.hr; have hn := c.hn; omega⟩ ≠ 0) :
    CertifiedPrefix (inputTensor c.w) (preparationBlocks r) (initial r c.s)
      (preparedAll c.hr c.s (inputTensor c.w) c.opening) := by
  exact Proof.preparation_prefix c.hr c.hn c.s (inputTensor c.w) c.opening
    (preparation_all_pairs c.hr c.hn c.s (inputTensor c.w) c.opening hT)
    (preparation_extras_actual c.hr c.hn c.s (inputTensor c.w) c.opening hT)

theorem SourceContext.prepared_pair_start {n r : ℕ} (c : SourceContext n r)
    (hT : inputTensor c.w ⟨0, by have hr := c.hr; have hn := c.hn; omega⟩ ⟨r, c.hn⟩
      ⟨1, by have hr := c.hr; have hn := c.hn; omega⟩ ≠ 0) :
    PairInvariant c 0 (preparedAll c.hr c.s (inputTensor c.w) c.opening) := by
  have hs := preparedAll_principalSupport c.hr c.s c.w c.opening
  have ha := preparedAll_profile c.hr c.hn c.s (inputTensor c.w) c.opening hT
  have he := preparation_extras_actual c.hr c.hn c.s (inputTensor c.w) c.opening hT
  refine ⟨hs, ha, ?_, ?_, ?_⟩
  · have hp := PlaneInvariant.zero_slope c.s (inputTensor c.w) _ prepFinalTheta he.2.2.2.2
    simpa only [cycleStartTheta, ite_true, pow_zero, mul_one] using hp
  · funext i a
    exact (preparedAll_principal c.hr c.s (inputTensor c.w) c.opening i a).1
  · funext i a
    exact (preparedAll_principal c.hr c.s (inputTensor c.w) c.opening i a).2

end Proof
