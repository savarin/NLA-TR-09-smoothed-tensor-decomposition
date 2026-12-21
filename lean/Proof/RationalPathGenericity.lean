/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalPath

/-!
# One regular witness per initialization gives generic actual computed proposals

The common event covers every stage and every member of a countable initializer family.
The theorem concerns computed proposals; the strict stopping guards are certified separately.
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

/-- The source's rational-recursion genericity reduction, including the actual stored solver. -/
theorem rational_schedule_generic {n r k : ℕ} {S : Type} [Countable S] (hn : 0 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (T : Fin n → Fin n → Fin n → RationalExpr (Entry n r)) (bs : List (Block k))
    (p0 : S → Fin 3 → Fin n → Fin k → RationalExpr (Entry n r))
    (hT : ∀ x : Draw n r, ∀ i j t, (T i j t).ValidAt x)
    (hp : ∀ s, ∀ x : Draw n r, ∀ m i l, (p0 s m i l).ValidAt x)
    (hwitness : ∀ s, ∃ x : Draw n r, RationalPathRegular T bs (p0 s) x) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ x, x ∉ N → ∀ s,
        RationalPathRegular T bs (p0 s) x ∧ RationalComputedPath T bs (p0 s) x := by
  let J := Σ s : S, Fin (rationalPathTests T bs (p0 s)).length
  let e := fun q : J => (rationalPathTests T bs (p0 q.1))[q.2.val]
  have he : ∀ q : J, ∃ x : Draw n r, (e q).ValidAt x ∧ (e q).eval x ≠ 0 := by
    intro q
    obtain ⟨x, hx⟩ := hwitness q.1
    refine ⟨x, ?_⟩
    exact rational_path_witness_tests T bs (p0 q.1) x (hT x) hx (e q)
      (List.mem_iff_getElem.mpr ⟨q.2.val, q.2.isLt, rfl⟩)
  obtain ⟨N, hm, hnull, hg⟩ := smoothed_rational_family_event hn base rho hrho e he
  refine ⟨N, hm, hnull, ?_⟩
  intro x hx s
  apply rational_path_of_tests T bs (p0 s) x (hT x) (hp s x)
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  exact (hg x hx ⟨s, ⟨j, hj⟩⟩).2.2

end Proof
