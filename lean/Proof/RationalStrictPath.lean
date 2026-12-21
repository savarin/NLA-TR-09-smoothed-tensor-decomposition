/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalPath
public import Proof.RationalStateChange
public import Proof.StoredDesignEquivalence
public import Proof.CertifiedPrefix

/-!
# Strict rational-path tests certify the guarded counted prefix
-/

@[expose] public section

noncomputable section

namespace Proof

def rationalPathFinal {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) :
    List (Block k) → (Fin 3 → Fin n → Fin k → RationalExpr ι) →
      Fin 3 → Fin n → Fin k → RationalExpr ι
  | [], p => p
  | b :: bs, p => rationalPathFinal T bs (rationalBlockState b T p)

def rationalStrictTests {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) :
    List (Block k) → (Fin 3 → Fin n → Fin k → RationalExpr ι) → List (RationalExpr ι)
  | [], _ => []
  | b :: bs, p => rationalRankTest b p :: rationalStateChange p (rationalBlockState b T p) ::
      rationalStrictTests T bs (rationalBlockState b T p)

def RationalStrictRegular {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) :
    List (Block k) → (Fin 3 → Fin n → Fin k → RationalExpr ι) → (ι → ℝ) → Prop
  | [], p, x => ∀ m i l, (p m i l).ValidAt x
  | b :: bs, p, x => (∀ m i l, (p m i l).ValidAt x) ∧
      Function.Injective (designImage (storedDesign b (rationalFactorsEval p x))) ∧
      rationalFactorsEval (rationalBlockState b T p) x ≠ rationalFactorsEval p x ∧
      RationalStrictRegular T bs (rationalBlockState b T p) x

theorem RationalStrictRegular.current_valid {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (h : RationalStrictRegular T bs p x) : ∀ m i l, (p m i l).ValidAt x := by
  cases bs with
  | nil => exact h
  | cons => exact h.1

theorem rational_strict_witness_tests {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hw : RationalStrictRegular T bs p x) :
    ∀ e ∈ rationalStrictTests T bs p, e.ValidAt x ∧ e.eval x ≠ 0 := by
  induction bs generalizing p with
  | nil => intro e he; cases he
  | cons b bs ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rationalRankTest_valid b T p x hT hw.1,
          (rationalRankTest_nonzero_iff b p x).mpr hw.2.1⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rationalStateChange_valid p _ x hw.1
            (hw.2.2.2.current_valid T bs _ x),
            (rationalStateChange_nonzero_iff p _ x).mpr hw.2.2.1⟩
        · exact ih _ hw.2.2.2 e he

/-- The complete strict expression test family forces the actual certified prefix. -/
theorem rational_strict_path_of_tests {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hp : ∀ m i l, (p m i l).ValidAt x)
    (ht : ∀ e ∈ rationalStrictTests T bs p, e.eval x ≠ 0) :
    RationalStrictRegular T bs p x ∧
      CertifiedPrefix (rationalTensorEval T x) bs (rationalFactorsEval p x)
        (rationalFactorsEval (rationalPathFinal T bs p) x) := by
  induction bs generalizing p with
  | nil => exact ⟨hp, .nil _⟩
  | cons b bs ih =>
      let pp := rationalFactorsEval p x
      let q := rationalFactorsEval (rationalBlockState b T p) x
      let TT := rationalTensorEval T x
      have hd := (rationalRankTest_nonzero_iff b p x).mp (ht _ List.mem_cons_self)
      have hne : q ≠ pp := (rationalStateChange_nonzero_iff p _ x).mp
        (ht _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hnext := rational_block_update b T p x hT hp hd
      have htail := ih _ hnext.1 (fun e he =>
        ht e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
      obtain ⟨v, hv, huniq⟩ := blockUpdate_unique_stored TT b pp hd
      have hvq : v = q := Option.some.inj ((hv 0).symm.trans (hnext.2 0))
      have hU : uniqueMinimizer TT b pp q := hvq ▸ huniq
      have hs : ActualStep TT b pp q :=
        ⟨designInjective_of_stored b pp hd, hU, hnext.2,
          strict_of_uniqueMinimizer_of_ne TT b pp q hU hne⟩
      exact ⟨⟨hp, hd, hne, htail.1⟩, .step b bs pp q _ hs htail.2⟩

end Proof
