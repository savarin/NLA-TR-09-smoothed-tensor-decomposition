/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PairGeometry
public import Proof.PreparedPairStart

/-!
# The whole actual pre-final schedule preserves the source matrix and plane invariants
-/

@[expose] public section

noncomputable section

namespace Proof

theorem schedule_pre_final (r : ℕ) (hr : 2 ≤ r) :
    (schedule r).dropLast = preparationBlocks r ++ cyclePairBlocks r (3 * r - 1) := by
  rw [schedule_eq_preparation_append r hr]
  change (preparationBlocks r ++ (cyclePairBlocks r (3 * r - 1) ++ [_])).dropLast = _
  rw [← List.append_assoc, List.dropLast_concat]

theorem pre_final_geometry {n r : ℕ} (c : SourceContext n r) (q : Factors n (width r))
    (hT : inputTensor c.w ⟨0, by have hr := c.hr; have hn := c.hn; omega⟩ ⟨r, c.hn⟩
      ⟨1, by have hr := c.hr; have hn := c.hn; omega⟩ ≠ 0)
    (hpath : CertifiedPrefix (inputTensor c.w) ((schedule r).dropLast) (initial r c.s) q) :
    PairInvariant c (3 * r - 1) q := by
  rw [schedule_pre_final r c.hr] at hpath
  obtain ⟨start, hprep, hpairs⟩ := hpath.split_append _ _
  have hstart : start = preparedAll c.hr c.s (inputTensor c.w) c.opening :=
    hprep.target_unique (c.preparation hT)
  rw [hstart] at hpairs
  exact all_pairs_geometry c (3 * r - 1) le_rfl _ q (c.prepared_pair_start hT) hpairs

end Proof
