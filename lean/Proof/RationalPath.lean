/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalBlockUpdate
public import Proof.RationalGenericity

/-!
# The complete finite rational block recursion

A valid nonsingular witness certifies all compiled Gram tests. Off one Gaussian null set,
the entire sequence has injective stored designs and its rational states are the actual
counted proposals. Strict runner guards and exact recovery remain source-specific obligations.
-/

@[expose] public section

noncomputable section

namespace Proof

def rationalRankTest {ι : Type} {n k : ℕ} (b : Block k)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) : RationalExpr ι :=
  rationalDeterminant (rationalGram (rationalStoredDesign b p))

def rationalPathTests {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) :
    List (Block k) → (Fin 3 → Fin n → Fin k → RationalExpr ι) → List (RationalExpr ι)
  | [], _ => []
  | b :: bs, p => rationalRankTest b p :: rationalPathTests T bs (rationalBlockState b T p)

def RationalPathRegular {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) :
    List (Block k) → (Fin 3 → Fin n → Fin k → RationalExpr ι) → (ι → ℝ) → Prop
  | [], p, x => ∀ m i l, (p m i l).ValidAt x
  | b :: bs, p, x => (∀ m i l, (p m i l).ValidAt x) ∧
      Function.Injective (designImage (storedDesign b (rationalFactorsEval p x))) ∧
      RationalPathRegular T bs (rationalBlockState b T p) x

def RationalComputedPath {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) :
    List (Block k) → (Fin 3 → Fin n → Fin k → RationalExpr ι) → (ι → ℝ) → Prop
  | [], _, _ => True
  | b :: bs, p, x => Function.Injective (designImage (storedDesign b (rationalFactorsEval p x))) ∧
      (∀ cost, ((blockUpdate (rationalTensorEval T x) b (rationalFactorsEval p x)).run cost).1 =
        some (rationalFactorsEval (rationalBlockState b T p) x)) ∧
      RationalComputedPath T bs (rationalBlockState b T p) x

theorem rationalRankTest_valid {ι : Type} {n k : ℕ} (b : Block k)
    (T : Fin n → Fin n → Fin n → RationalExpr ι)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hp : ∀ m i l, (p m i l).ValidAt x) :
    (rationalRankTest b p).ValidAt x := by
  have hv := (rationalStoredData_valid b T p x hT hp).1
  apply rationalDeterminant_valid
  intro j l
  exact RationalExpr.valid_sumFinite _ x (fun i => ⟨hv i j, hv i l⟩)

theorem rationalRankTest_nonzero_iff {ι : Type} {n k : ℕ} (b : Block k)
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ) :
    (rationalRankTest b p).eval x ≠ 0 ↔
      Function.Injective (designImage (storedDesign b (rationalFactorsEval p x))) := by
  rw [rationalRankTest, rationalDeterminant_eval, rationalGram_eval, rationalStoredDesign_eval]
  let D := storedDesign b (rationalFactorsEval p x)
  constructor
  · intro hdet
    have hG : IsUnit (gramMatrix D) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    intro u v huv
    apply Matrix.mulVec_injective_iff_isUnit.mpr hG
    funext j
    rw [gram_action, gram_action, huv]
  · intro hinj
    have hG := Matrix.mulVec_injective_iff_isUnit.mp (gram_injective D hinj)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)

/-- A regular witness supplies validity and nonvanishing of every whole-path rational test. -/
theorem rational_path_witness_tests {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hw : RationalPathRegular T bs p x) :
    ∀ e ∈ rationalPathTests T bs p, e.ValidAt x ∧ e.eval x ≠ 0 := by
  induction bs generalizing p with
  | nil => intro e he; cases he
  | cons b bs ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rationalRankTest_valid b T p x hT hw.1,
          (rationalRankTest_nonzero_iff b p x).mpr hw.2.1⟩
      · exact ih _ hw.2.2 e he

/-- Nonzero whole-path tests force every computed block to follow the compiled recursion. -/
theorem rational_path_of_tests {ι : Type} {n k : ℕ}
    (T : Fin n → Fin n → Fin n → RationalExpr ι) (bs : List (Block k))
    (p : Fin 3 → Fin n → Fin k → RationalExpr ι) (x : ι → ℝ)
    (hT : ∀ i j t, (T i j t).ValidAt x) (hp : ∀ m i l, (p m i l).ValidAt x)
    (ht : ∀ e ∈ rationalPathTests T bs p, e.eval x ≠ 0) :
    RationalPathRegular T bs p x ∧ RationalComputedPath T bs p x := by
  induction bs generalizing p with
  | nil => exact ⟨hp, True.intro⟩
  | cons b bs ih =>
      have hd := (rationalRankTest_nonzero_iff b p x).mp (ht _ List.mem_cons_self)
      have hnext := rational_block_update b T p x hT hp hd
      have htail := ih _ hnext.1 (fun e he => ht e (List.mem_cons_of_mem _ he))
      exact ⟨⟨hp, hd, htail.1⟩, ⟨hd, hnext.2, htail.2⟩⟩

end Proof
