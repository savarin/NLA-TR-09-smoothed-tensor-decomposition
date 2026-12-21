/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstBlocks
public import Proof.FirstXSolve
public import Proof.TensorSplit

/-!
# All competitors in the first actual X block

Section 2: the full-width candidate keeps every unselected coordinate at its initializer value.
Conversely every admissible competitor has this form. Its fitted tensor retains all frozen groups.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def initialFrame {n r : ℕ} (s : Signs r) : Fin n → Fin r → ℝ :=
  fun i a => signedAxis s a.val a.val i

def initialExtra {n r : ℕ} (s : Signs r) : Fin n → ℝ := signedAxis s r r

def initialG {n r : ℕ} (s : Signs r) : Fin n → ℝ := signedAxis s (r + 1) 0

def initialU {n r : ℕ} (s : Signs r) : Fin n → ℝ := signedAxis s (r + 3) 2

def firstIndex (r : ℕ) (hr : 2 ≤ r) : Fin r := ⟨0, by omega⟩

def firstXGroups {n r : ℕ} (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ)
    (i : Fin n) : SlotGroup r → ℝ
  | .inl a => X i a
  | .inr (.inl a) => U i a
  | .inr (.inr (.inl _)) => v i
  | .inr (.inr (.inr _)) => 0

def firstXState {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) : Factors n (width r) :=
  fun m i l => if m = 0 then firstXGroups X U v i ((slotGroupEquiv r hr).symm l)
    else initial r s m i l

/-- Every constructed candidate changes only the selected G/U/V first factors. -/
theorem firstXState_admissible {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    admissible (firstXBlock r) (initial r s) (firstXState hr s X U v) := by
  intro m i l ho
  change m ≠ 0 ∨ l ∉ (firstXBlock r).columns at ho
  by_cases hm : m = 0
  · subst m
    have hnot := ho.resolve_left (by simp)
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    rcases a with a | a
    · exfalso
      apply hnot
      apply (firstXBlock_mem r _).mpr
      change a.val ≤ 2 * r
      have ha := a.isLt
      omega
    · rcases a with a | a
      · exfalso
        apply hnot
        apply (firstXBlock_mem r _).mpr
        change r + a.val ≤ 2 * r
        have ha := a.isLt
        omega
      · rcases a with a | a
        · exfalso
          apply hnot
          apply (firstXBlock_mem r _).mpr
          change 2 * r ≤ 2 * r
          exact le_rfl
        · simp only [firstXState, ite_true, Equiv.symm_apply_apply, firstXGroups,
            initial]
  · simp only [firstXState, ite_eq_right hm]

/-- Every admissible competitor is reconstructed from its selected entries. -/
theorem firstXState_reconstruct {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (q : Factors n (width r)) (hq : admissible (firstXBlock r) (initial r s) q) :
    q = firstXState hr s
      (fun i a => q 0 i (slotGroupEquiv r hr (.inl a)))
      (fun i a => q 0 i (slotGroupEquiv r hr (.inr (.inl a))))
      (fun i => q 0 i (slotGroupEquiv r hr (.inr (.inr (.inl ()))))) := by
  funext m i l
  by_cases hm : m = 0
  · subst m
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [firstXState, ite_true, Equiv.symm_apply_apply]
    rcases a with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · rcases a with a | a
        · cases a
          rfl
        · rcases a with a | a
          · have hnot : slotGroupEquiv r hr (.inr (.inr (.inr (.inl a)))) ∉
                (firstXBlock r).columns := by
              intro hc
              have hv := (firstXBlock_mem r _).mp hc
              change 2 * r + 1 + a.val ≤ 2 * r at hv
              omega
            have he := hq 0 i _ (Or.inr hnot)
            simpa only [firstXGroups, initial, ite_true] using he
          · have hnot : slotGroupEquiv r hr (.inr (.inr (.inr (.inr a)))) ∉
                (firstXBlock r).columns := by
              intro hc
              have hv := (firstXBlock_mem r _).mp hc
              change 8 * r + 1 + a.val ≤ 2 * r at hv
              omega
            have he := hq 0 i _ (Or.inr hnot)
            simpa only [firstXGroups, initial, ite_true] using he
  · simpa only [firstXState, ite_eq_right hm] using hq m i l (Or.inl hm)

/-- Zero selected coordinates give exactly the actual initializer. -/
theorem firstXState_zero {n r : ℕ} (hr : 2 ≤ r) (s : Signs r) :
    firstXState (n := n) hr s 0 0 0 = initial r s := by
  funext m i l
  by_cases hm : m = 0
  · subst m
    obtain ⟨a, rfl⟩ := (slotGroupEquiv r hr).surjective l
    simp only [firstXState, ite_true, Equiv.symm_apply_apply, initial]
    rcases a with a | a
    · rfl
    · rcases a with a | a
      · rfl
      · rcases a with a | a <;> rfl
  · simp only [firstXState, ite_eq_right hm]

/-- The candidate's selected coordinates are recovered without identifying any extra factors. -/
theorem firstXState_injective {n r : ℕ} (hr : 2 ≤ r) (s : Signs r)
    (X U X' U' : Fin n → Fin r → ℝ) (v v' : Fin n → ℝ)
    (h : firstXState hr s X U v = firstXState hr s X' U' v') :
    X = X' ∧ U = U' ∧ v = v' := by
  refine ⟨?_, ?_, ?_⟩
  · funext i a
    have he := congrFun (congrFun (congrFun h 0) i) (slotGroupEquiv r hr (.inl a))
    simpa only [firstXState, ite_true, Equiv.symm_apply_apply, firstXGroups] using he
  · funext i a
    have he := congrFun (congrFun (congrFun h 0) i)
      (slotGroupEquiv r hr (.inr (.inl a)))
    simpa only [firstXState, ite_true, Equiv.symm_apply_apply, firstXGroups] using he
  · funext i
    have he := congrFun (congrFun (congrFun h 0) i)
      (slotGroupEquiv r hr (.inr (.inr (.inl ()))))
    simpa only [firstXState, ite_true, Equiv.symm_apply_apply, firstXGroups] using he

/-- The coupled coefficients have exactly the U, first-G, and V products. -/
theorem firstXCoefficients_product {n r : ℕ} (F : Fin n → Fin r → ℝ)
    (f : Fin n → ℝ) (e : Fin r) (X U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    factorProduct (firstXCoefficients e X U v) (augmentFrame F f) =
      (fun i j => factorProduct U F i j + X i e * F j e + v i * f j) := by
  funext i j
  simp only [factorProduct, firstXCoefficients, augmentFrame, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, firstCoupling, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Proof
