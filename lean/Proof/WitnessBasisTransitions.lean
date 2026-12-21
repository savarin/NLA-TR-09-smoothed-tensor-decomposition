/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessRelabel

/-!
# The exact sparse basis updates at constructed principal visits
-/

@[expose] public section

noncomputable section

namespace Proof

theorem WitnessBasisForms.after_X {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (xi zeta t ds gamma : ℝ)
    (p q : Factors n (width r)) (hp : WitnessBasisForms hr A B f xi zeta p)
    (e : Equiv.Perm (Fin (width r)))
    (hfix : ∀ state : Factors n (width r),
      uFactor hr (permuteFactors e state) 0 = uFactor hr state 0)
    (hmode : q 1 = p 1)
    (hq : permuteFactors e q = principalXStep hr (permuteFactors e p)
      (scaleFactor ds A)
      (principalXCompensationU hr (scaleFactor ds A) (oneCoordinate (firstIndex r hr) (t/zeta)))
      (principalXCompensationV hr (scaleFactor ds A) gamma)) :
    WitnessBasisForms hr A B f (xi-ds*t/zeta) zeta q := by
  constructor
  · have he := congrArg (fun state => uFactor hr state 0) hq
    rw [hfix q, principalXStep_u, hfix p, hp.first] at he
    apply he.trans
    calc
      (fun i a => scaleOneColumn A (firstIndex r hr) xi i a +
        principalXCompensationU hr (scaleFactor ds A)
          (oneCoordinate (firstIndex r hr) (t/zeta)) i a) =
          factorAdjust (scaleOneColumn A (firstIndex r hr) xi)
            (fun i => ds * A i (firstIndex r hr))
              (oneCoordinate (firstIndex r hr) (t/zeta)) := by
        funext i a
        simp only [principalXCompensationU, scaleFactor, factorAdjust]
        ring
      _ = _ := witness_x_factorAdjust A (firstIndex r hr) xi zeta t ds
  · change (fun i a => q 1 i (slotGroupEquiv r hr (.inr (.inl a)))) = _
    rw [hmode]
    exact hp.second
  · change (fun i => q 1 i (vSlot r hr)) = _
    rw [hmode]
    exact hp.extra

theorem WitnessBasisForms.after_Y {n r : ℕ} (hr : 2 ≤ r)
    (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ) (xi zeta t dt : ℝ)
    (p : Factors n (width r)) (hp : WitnessBasisForms hr A B f xi zeta p) :
    WitnessBasisForms hr A B f xi (zeta-t*dt/xi)
      (principalYStep hr p (scaleFactor dt B)
        (principalYCompensation hr (scaleFactor dt B)
          (oneCoordinate (firstIndex r hr) (t/xi)))) := by
  let G := scaleFactor dt B
  let U := principalYCompensation hr G (oneCoordinate (firstIndex r hr) (t/xi))
  constructor
  · change (fun i a => principalYStep hr p G U 0 i
      (slotGroupEquiv r hr (.inr (.inl a)))) = _
    rw [principalYStep_other hr p G U 0 (by decide)]
    exact hp.first
  · rw [principalYStep_u, hp.second]
    calc
      (fun i a => witnessYFactor B f (firstIndex r hr) zeta i a +
        principalYCompensation hr (scaleFactor dt B)
          (oneCoordinate (firstIndex r hr) (t/xi)) i a) =
          factorAdjust (witnessYFactor B f (firstIndex r hr) zeta)
            (fun i => dt * B i (firstIndex r hr))
              (oneCoordinate (firstIndex r hr) (t/xi)) := by
        funext i a
        simp only [principalYCompensation, scaleFactor, factorAdjust]
        ring
      _ = _ := witness_y_factorAdjust B f (firstIndex r hr) xi zeta t dt
  · funext i
    have he := principalYStep_admissible hr p G U 1 i (vSlot r hr)
      (Or.inr (tail_not_firstY r hr (.inl ())))
    exact he.trans (congrFun hp.extra i)

end Proof
