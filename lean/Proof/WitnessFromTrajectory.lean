/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CaptureNonvanishing

/-!
# A full actual witness certifies the rational recursion automatically

The full design and counted proposal in each ActualStep identify the rational update.
Thus the source witness can be proved in its matrix coordinates, without an additional
induction through expression syntax or Gauss-Jordan pivot branches.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem rational_strict_regular_of_prefix {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) (q : Factors n k)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hp : ∀ m i l, (p m i l).ValidAt x)
    (hpath : CertifiedPrefix (rationalTensorEval T x) bs (rationalFactorsEval p x) q) :
    RationalStrictRegular T bs p x ∧
      rationalFactorsEval (rationalPathFinal T bs p) x = q := by
  induction bs generalizing p q with
  | nil => cases hpath; exact ⟨hp, rfl⟩
  | cons b bs ih =>
      cases hpath with
      | step _ _ _ next _ actual tail =>
          have hd := storedDesign_injective b _ actual.design
          have hnew := rational_block_update b T p x hT hp hd
          have he : next = rationalFactorsEval (rationalBlockState b T p) x :=
            Option.some.inj ((actual.computed 0).symm.trans (hnew.2 0))
          have htail : CertifiedPrefix (rationalTensorEval T x) bs
              (rationalFactorsEval (rationalBlockState b T p) x) q := by
            rw [← he]
            exact tail
          obtain ⟨hr, hlast⟩ := ih _ q hnew.1 htail
          have hne : rationalFactorsEval (rationalBlockState b T p) x ≠
              rationalFactorsEval p x := by
            intro hz
            have hs := actual.strict
            rw [he, hz] at hs
            exact (lt_irrefl _ hs)
          exact ⟨⟨hp, hd, hne, hr⟩, hlast⟩

/-- This is precisely the remaining source witness obligation, expressed on actual arrays. -/
theorem recordingWitness_of_actual_prefix {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (w : Draw n r) (q : Factors n (width r))
    (hpath : CertifiedPrefix (inputTensor w) ((schedule r).dropLast) (initial r s) q)
    (hcap : RecordedNonzero hr q (initialExtra s)) : RationalRecordingWitness hr s w := by
  have hpath' : CertifiedPrefix (rationalTensorEval (rationalInputTensor n r) w)
      ((schedule r).dropLast) (rationalFactorsEval (rationalInitialState n r s) w) q := by
    simpa only [rationalInputTensor_eval, rationalInitialState_eval] using hpath
  obtain ⟨hreg, hend⟩ := rational_strict_regular_of_prefix (rationalInputTensor n r)
    ((schedule r).dropLast) (rationalInitialState n r s) w q
    (fun i j t => RationalExpr.valid_sumFinite _ w
      (fun a => ⟨⟨True.intro, True.intro⟩, True.intro⟩))
    (fun _ _ _ => True.intro) hpath'
  refine ⟨hreg, ?_⟩
  intro j
  have hx : rationalVectorEval (rationalRecordedX hr s j) w =
      (fun i => q 0 i (recordedSlot r hr j)) := by
    exact congrArg (fun state => fun i => state 0 i (recordedSlot r hr j)) hend
  have hy : rationalVectorEval (rationalRecordedYChange hr s j) w =
      (fun i => q 1 i (recordedSlot r hr j) - initialExtra s i) := by
    funext i
    have he := congrFun (congrFun (congrFun hend 1) i) (recordedSlot r hr j)
    change (rationalPreFinalState n r s 1 i (recordedSlot r hr j)).eval w =
      q 1 i (recordedSlot r hr j) at he
    change (rationalPreFinalState n r s 1 i (recordedSlot r hr j)).eval w -
      initial r s 1 i (recordedSlot r hr j) = _
    rw [he]
    exact congrArg (fun z : ℝ => q 1 i (recordedSlot r hr j) - z)
      (initial_L_second hr s i j)
  rw [hx, hy]
  exact hcap j

end Proof
