/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalStrictPath
public import Proof.RationalInputAlgorithm

/-!
# A valid strict witness transfers the entire counted prefix to a common Gaussian event
-/

@[expose] public section

open scoped NNReal
open MeasureTheory

noncomputable section

namespace Proof

theorem rational_strict_schedule_generic {n r k : ℕ} {S : Type} [Countable S] (hn : 0 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (T : Fin n → Fin n → Fin n → RationalExpr (Entry n r)) (bs : List (Block k))
    (p0 : S → Fin 3 → Fin n → Fin k → RationalExpr (Entry n r))
    (hT : ∀ x : Draw n r, ∀ i j t, (T i j t).ValidAt x)
    (hp : ∀ s, ∀ x : Draw n r, ∀ m i l, (p0 s m i l).ValidAt x)
    (hwitness : ∀ s, ∃ x : Draw n r, RationalStrictRegular T bs (p0 s) x) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ x, x ∉ N → ∀ s,
        CertifiedPrefix (rationalTensorEval T x) bs (rationalFactorsEval (p0 s) x)
          (rationalFactorsEval (rationalPathFinal T bs (p0 s)) x) := by
  let J := Σ s : S, Fin (rationalStrictTests T bs (p0 s)).length
  let e := fun q : J => (rationalStrictTests T bs (p0 q.1))[q.2.val]
  have he : ∀ q : J, ∃ x : Draw n r, (e q).ValidAt x ∧ (e q).eval x ≠ 0 := by
    intro q
    obtain ⟨x, hx⟩ := hwitness q.1
    refine ⟨x, ?_⟩
    exact rational_strict_witness_tests T bs (p0 q.1) x (hT x) hx (e q)
      (List.mem_iff_getElem.mpr ⟨q.2.val, q.2.isLt, rfl⟩)
  obtain ⟨N, hm, hnull, hg⟩ := smoothed_rational_family_event hn base rho hrho e he
  refine ⟨N, hm, hnull, ?_⟩
  intro x hx s
  apply (rational_strict_path_of_tests T bs (p0 s) x (hT x) (hp s x) ?_).2
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
  exact (hg x hx ⟨s, ⟨j, hj⟩⟩).2.2

/-- The corrected repeated-ratio witness is needed only for the pre-final schedule. -/
theorem frozen_pre_final_strict_generic {n r : ℕ} (hn : 0 < n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho)
    (hwitness : ∀ s : Signs r, ∃ w : Draw n r,
      RationalStrictRegular (rationalInputTensor n r) ((schedule r).dropLast)
        (rationalInitialState n r s) w) :
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        CertifiedPrefix (inputTensor w) ((schedule r).dropLast) (initial r s)
          (rationalFactorsEval (rationalPathFinal (rationalInputTensor n r) ((schedule r).dropLast)
            (rationalInitialState n r s)) w) := by
  obtain ⟨N, hm, hnull, hg⟩ := rational_strict_schedule_generic hn base rho hrho
    (rationalInputTensor n r) ((schedule r).dropLast) (rationalInitialState n r)
    (fun w i j t => RationalExpr.valid_sumFinite _ w
      (fun a => ⟨⟨True.intro, True.intro⟩, True.intro⟩))
    (fun _ _ _ _ _ => True.intro) hwitness
  refine ⟨N, hm, hnull, ?_⟩
  intro w hw s
  simpa only [rationalInputTensor_eval, rationalInitialState_eval] using hg w hw s

end Proof
