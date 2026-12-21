/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessScalarPlan
public import Proof.RecordedSchedule

/-!
# The physical recorded visits and the unchanged helpers in the exceptional Y solve
-/

@[expose] public section

noncomputable section

namespace Proof

theorem swap_u_recorded_vFactor {n r : ℕ} (hr : 2 ≤ r)
    (idx : Fin (3 * r - 1)) (p : Factors n (width r)) (m : Fin 3) :
    vFactor hr (permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) p) m =
      vFactor hr p m := by
  funext i
  apply congrArg (p m i)
  apply Equiv.swap_apply_of_ne_of_ne
  · intro he
    have hs := (slotGroupEquiv r hr).injective he
    cases hs
  · intro he
    have hs := (slotGroupEquiv r hr).injective he
    cases hs

theorem principalYStep_vFactor {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) : vFactor hr (principalYStep hr p G U) 1 = vFactor hr p 1 := by
  funext i
  exact principalYStep_admissible hr p G U 1 i (vSlot r hr)
    (Or.inr (tail_not_firstY r hr (.inl ())))

theorem recorded_Y_helpers {n r : ℕ} (hr : 2 ≤ r) (idx : Fin (3 * r - 1))
    (p q : Factors n (width r)) (G : Fin n → Fin r → ℝ) (a : ℝ)
    (hq : permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) q =
      principalYStep hr (permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) p)
        G (principalYCompensation hr G (oneCoordinate (firstIndex r hr) a))) :
    q 0 = p 0 ∧ uFactor hr q 1 = uFactor hr p 1 ∧ vFactor hr q 1 = vFactor hr p 1 := by
  let e := Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)
  let pd := permuteFactors e p
  let U := principalYCompensation hr G (oneCoordinate (firstIndex r hr) a)
  have hX := congrArg (fun state => state 0) hq
  rw [principalYStep_other hr pd G U 0 (by decide)] at hX
  refine ⟨?_, ?_, ?_⟩
  · funext i l
    have hh := congrFun (congrFun hX i) (e.symm l)
    change q 0 i (e (e.symm l)) = p 0 i (e (e.symm l)) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  · funext i l
    by_cases hl : l = firstIndex r hr
    · subst l
      have hh := congrArg (fun state => state 1 i (recordedSlot r hr idx)) hq
      have hf := principalYStep_admissible hr pd G U 1 i (recordedSlot r hr idx)
        (Or.inr (tail_not_firstY r hr (.inr (.inr idx))))
      rw [hf] at hh
      change q 1 i (uFirstSlot r hr) = p 1 i (uFirstSlot r hr)
      simpa only [pd, permuteFactors, e, Equiv.swap_apply_right] using hh
    · have he := congrArg (fun state => uFactor hr state 1) hq
      rw [swap_u_recorded_uFactor hr idx q 1, principalYStep_u,
        swap_u_recorded_uFactor hr idx p 1] at he
      have hh := congrFun (congrFun he i) l
      simpa only [ite_eq_right hl, principalYCompensation, oneCoordinate, mul_zero,
        add_zero] using hh
  · have he := congrArg (fun state => vFactor hr state 1) hq
    simpa only [swap_u_recorded_vFactor, principalYStep_vFactor] using he

theorem WitnessBasisForms.after_recorded_Y {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (xi zeta : ℝ)
    (idx : Fin (3 * r - 1)) (p q : Factors n (width r))
    (hp : WitnessBasisForms hr A B f xi zeta p) (G : Fin n → Fin r → ℝ) (a : ℝ)
    (hq : permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) q =
      principalYStep hr (permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) p)
        G (principalYCompensation hr G (oneCoordinate (firstIndex r hr) a))) :
    WitnessBasisForms hr A B f xi zeta q := by
  obtain ⟨hX, hU, hV⟩ := recorded_Y_helpers hr idx p q G a hq
  refine ⟨?_, hU.trans hp.second, hV.trans hp.extra⟩
  change (fun i a => q 0 i (slotGroupEquiv r hr (.inr (.inl a)))) = _
  rw [hX]
  exact hp.first

theorem witness_recorded_X_value {n r : ℕ} (hr : 2 ≤ r) (idx : Fin (3 * r - 1))
    (p q : Factors n (width r)) (A : Fin n → Fin r → ℝ)
    (ds gamma : ℝ) (a : Fin r → ℝ)
    (hq : permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr idx)) q =
      principalXStep hr (permuteFactors (Equiv.swap (vSlot r hr) (recordedSlot r hr idx)) p)
        (scaleFactor ds A) (principalXCompensationU hr (scaleFactor ds A) a)
          (principalXCompensationV hr (scaleFactor ds A) gamma))
    (hfresh : (fun i => p 0 i (recordedSlot r hr idx)) = 0) :
    (fun i => q 0 i (recordedSlot r hr idx)) =
      (fun i => (-gamma * ds) * A i (firstIndex r hr)) := by
  let e := Equiv.swap (vSlot r hr) (recordedSlot r hr idx)
  have hback := congrArg (permuteFactors e.symm) hq
  rw [permuteFactors_inverse] at hback
  funext i
  rw [hback]
  rw [recorded_x_capture]
  rw [congrFun hfresh i]
  simp only [Pi.zero_apply, zero_add, principalXCompensationV, scaleFactor]
  ring

theorem witness_recorded_Y_value {n r : ℕ} (hr : 2 ≤ r) (idx : Fin (3 * r - 1))
    (p q : Factors n (width r)) (B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (dt a : ℝ)
    (hq : permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) q =
      principalYStep hr (permuteFactors (Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)) p)
        (scaleFactor dt B) (principalYCompensation hr (scaleFactor dt B)
          (oneCoordinate (firstIndex r hr) a)))
    (hfresh : (fun i => p 1 i (recordedSlot r hr idx)) = f) :
    (fun i => q 1 i (recordedSlot r hr idx)) =
      (fun i => f i + (-a * dt) * B i (firstIndex r hr)) := by
  let e := Equiv.swap (uFirstSlot r hr) (recordedSlot r hr idx)
  have hback := congrArg (permuteFactors e.symm) hq
  rw [permuteFactors_inverse] at hback
  funext i
  rw [hback]
  rw [recorded_y_capture, congrFun hfresh i]
  simp only [principalYCompensation, oneCoordinate, ite_true, scaleFactor]
  ring

end Proof
