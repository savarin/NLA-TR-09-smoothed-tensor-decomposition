/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceSpectralData
public import Proof.CycleGeometry
public import Proof.PrefixComposition

/-!
# Every repeated cycle pair preserves the complete matrix and residual invariants
-/

@[expose] public section

noncomputable section

namespace Proof

theorem source_cycle_endpoint {n r : ℕ} (c : SourceContext n r)
    (pair : Fin (3 * r - 1)) (star : Bool) (p q : Factors n (width r))
    (hs : PrincipalSupport c.hr (fun i a => c.w (0, i, a)) (fun j a => c.w (1, j, a))
      (initialExtra c.s) p)
    (ha : AuxiliaryProfile c.hr c.s (inputTensor c.w) c.opening p)
    (hp : PlaneInvariant c.s (inputTensor c.w) p (cycleStartTheta pair.val star) 0)
    (hx : gFactor c.hr p 0 = openingP c.s (inputTensor c.w))
    (hy : gFactor c.hr p 1 = c.opening.Q)
    (hpath : CertifiedPrefix (inputTensor c.w) (cycleBlocks r pair.val star) p q) :
    PrincipalSupport c.hr (fun i a => c.w (0, i, a)) (fun j a => c.w (1, j, a))
      (initialExtra c.s) q ∧
    AuxiliaryProfile c.hr c.s (inputTensor c.w) c.opening q ∧
    PlaneInvariant c.s (inputTensor c.w) q
      (cycleStartTheta pair.val star * tau (if star then bStar else 1)) 0 ∧
    (gFactor c.hr q 0 = openingP c.s (inputTensor c.w)) ∧
    (gFactor c.hr q 1 = c.opening.Q) := by
  exact cycle_endpoint_of_prefix (c.cycle pair.val star) pair p q hs ha hp hx hy hpath

theorem pair_geometry {n r : ℕ} (c : SourceContext n r) (pair : Fin (3 * r - 1))
    (p mid q : Factors n (width r)) (hp : PairInvariant c pair.val p)
    (hstar : CertifiedPrefix (inputTensor c.w) (cycleBlocks r pair.val true) p mid)
    (hone : CertifiedPrefix (inputTensor c.w) (cycleBlocks r pair.val false) mid q) :
    PairInvariant c (pair.val + 1) q := by
  obtain ⟨hs, ha, hplane, hx, hy⟩ := source_cycle_endpoint c pair true p mid
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hstar
  have hmid : PlaneInvariant c.s (inputTensor c.w) mid (cycleStartTheta pair.val false) 0 := by
    change PlaneInvariant c.s (inputTensor c.w) mid
      (cycleStartTheta pair.val true * tau bStar) 0 at hplane
    rw [cycleStartTheta_star_end] at hplane
    exact hplane
  obtain ⟨hqs, hqa, hqp, hqx, hqy⟩ := source_cycle_endpoint c pair false mid q
    hs ha hmid hx hy hone
  refine ⟨hqs, hqa, ?_, hqx, hqy⟩
  change PlaneInvariant c.s (inputTensor c.w) q (cycleStartTheta pair.val false * tau 1) 0
    at hqp
  rw [cycleStartTheta_one_end] at hqp
  exact hqp

def cyclePairBlocks (r pairs : ℕ) : List (Block (width r)) :=
  (List.range pairs).flatMap (fun j => cycleBlocks r j true ++ cycleBlocks r j false)

theorem cyclePairBlocks_succ (r pairs : ℕ) :
    cyclePairBlocks r (pairs + 1) = cyclePairBlocks r pairs ++
      (cycleBlocks r pairs true ++ cycleBlocks r pairs false) := by
  simp only [cyclePairBlocks, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem all_pairs_geometry {n r : ℕ} (c : SourceContext n r) (pairs : ℕ)
    (hbound : pairs ≤ 3 * r - 1) (p q : Factors n (width r))
    (hp : PairInvariant c 0 p)
    (hpath : CertifiedPrefix (inputTensor c.w) (cyclePairBlocks r pairs) p q) :
    PairInvariant c pairs q := by
  induction pairs generalizing q with
  | zero => cases hpath; exact hp
  | succ pairs ih =>
      rw [cyclePairBlocks_succ] at hpath
      obtain ⟨start, hfront, hpair⟩ := hpath.split_append _ _
      obtain ⟨mid, hstar, hone⟩ := hpair.split_append _ _
      have hstart := ih (by omega) start hfront
      let j : Fin (3 * r - 1) := ⟨pairs, by omega⟩
      exact pair_geometry c j start mid q hstart hstar hone

end Proof
