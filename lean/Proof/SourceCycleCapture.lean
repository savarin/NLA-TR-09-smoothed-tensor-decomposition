/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SourceRationalChanges
public import Proof.CyclePrincipalDescriptions
public import Proof.FiniteTracePreservation

/-!
# Actual physical captures within a complete source cycle

The old recorded entries are retained explicitly. Freshness and later freezing are handled
by the repeated-pair invariant, rather than assumed by these local formulas.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem source_star_cycle_capture {n r : ℕ} (c : SourceContext n r)
    (pair : Fin (3 * r - 1)) (p : Fin 12 → Factors n (width r))
    (hi : ∀ j, CycleInvariant (c.cycle pair.val true) j (p j))
    (hstep : ∀ j : Fin 11, ActualStep (inputTensor c.w) (cycleBlockAt r pair.val true j)
      (p j.castSucc) (p j.succ)) :
    ∃ a : ℝ,
      ((fun i => p 11 0 i (recordedSlot r c.hr pair)) = fun i =>
        p 0 0 i (recordedSlot r c.hr pair) + a *
          rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
            (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i) ∧
      (fun i => p 11 1 i (recordedSlot r c.hr pair)) =
        (fun i => p 0 1 i (recordedSlot r c.hr pair)) := by
  obtain ⟨G, a, gamma, hq, hdiff⟩ := cycle_principalX_description (c.cycle pair.val true)
    pair 5 (p 5) (p 6) (hi 5) (by rfl)
    (by norm_num [cycleMode, SourceContext.cycle, sourceCycleContext]) (hstep 5)
  let e := Equiv.swap (vSlot r c.hr) (recordedSlot r c.hr pair)
  change permuteFactors (cyclePermutation r c.hr pair true 5) (p 6) =
    principalXStep c.hr (permuteFactors (cyclePermutation r c.hr pair true 5) (p 5)) G
      (principalXCompensationU c.hr G a) (principalXCompensationV c.hr G gamma) at hq
  have hperm : cyclePermutation r c.hr pair true (5 : Fin 11) = e := by
    norm_num [cyclePermutation, e]
  rw [hperm] at hq
  have hq' : permuteFactors e (p 6) = principalXStep c.hr (permuteFactors e (p 5)) G
      (principalXCompensationU c.hr G a) (principalXCompensationV c.hr G gamma) := hq
  have hphysical := congrArg (permuteFactors e.symm) hq'
  rw [permuteFactors_inverse] at hphysical
  have hc : ∀ i, p 6 0 i (recordedSlot r c.hr pair) =
      p 5 0 i (recordedSlot r c.hr pair) - gamma * G i (firstIndex r c.hr) := by
    intro i
    have hv := congrFun (congrFun (congrFun hphysical 0) i) (recordedSlot r c.hr pair)
    have hr := recorded_x_capture c.hr (p 5) pair G (principalXCompensationU c.hr G a)
      (principalXCompensationV c.hr G gamma) i
    have he := hv.trans hr
    change p 6 0 i (recordedSlot r c.hr pair) =
      p 5 0 i (recordedSlot r c.hr pair) + -gamma * G i (firstIndex r c.hr) at he
    linarith only [he]
  have hx5 : gFactor c.hr (p 5) 0 = openingP c.s (inputTensor c.w) := (hi 5).first
  have hx6 : gFactor c.hr (p 6) 0 = fun i l =>
      (Matrix.of (openingP c.s (inputTensor c.w)) * (c.cycle pair.val true).frame.W) i l :=
    (hi 6).first
  have hG : (fun i => G i (firstIndex r c.hr)) = fun i =>
      (cycleW bStar - 1) * pairNode prepFinalTheta pair.val *
        rationalSpectralVector (fun i l => c.w (0, i, l)) (sourceLeftEndpoint c)
          (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i := by
    apply Eq.trans _ (source_middle_x_change c pair.val)
    funext i
    have he := hdiff i (firstIndex r c.hr)
    rw [hx5, hx6] at he
    exact he
  have hends := cycle_trace_recorded_capture_edge c.hr (inputTensor c.w) pair pair true p hstep 0
  refine ⟨-gamma * ((cycleW bStar - 1) * pairNode prepFinalTheta pair.val), ?_, ?_⟩
  · funext i
    have hb := congrFun hends.1 i
    have he := congrFun hends.2 i
    have hg := congrFun hG i
    rw [he, hc, hb, hg]
    ring
  · exact cycle_trace_recorded_opposite_mode c.hr (inputTensor c.w) pair pair true p hstep

theorem source_one_cycle_capture {n r : ℕ} (c : SourceContext n r)
    (pair : Fin (3 * r - 1)) (hlate : r ≤ pair.val) (p : Fin 12 → Factors n (width r))
    (hi : ∀ j, CycleInvariant (c.cycle pair.val false) j (p j))
    (hstep : ∀ j : Fin 11, ActualStep (inputTensor c.w) (cycleBlockAt r pair.val false j)
      (p j.castSucc) (p j.succ)) :
    ∃ a : ℝ,
      ((fun i => p 11 1 i (recordedSlot r c.hr pair)) = fun i =>
        p 0 1 i (recordedSlot r c.hr pair) + a *
          rationalSpectralVector (fun i l => c.w (1, i, l)) (sourceRightEndpoint c)
            (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i) ∧
      (fun i => p 11 0 i (recordedSlot r c.hr pair)) =
        (fun i => p 0 0 i (recordedSlot r c.hr pair)) := by
  obtain ⟨G, a, hq, hdiff⟩ := cycle_principalY_description (c.cycle pair.val false)
    pair 5 (p 5) (p 6) (hi 5) (by rfl)
    (by norm_num [cycleMode, SourceContext.cycle, sourceCycleContext]) (hstep 5)
  let e := Equiv.swap (uFirstSlot r c.hr) (recordedSlot r c.hr pair)
  have hperm : cyclePermutation r c.hr pair false (5 : Fin 11) = e := by
    norm_num [cyclePermutation, hlate, e]
  change permuteFactors (cyclePermutation r c.hr pair false 5) (p 6) =
    principalYStep c.hr (permuteFactors (cyclePermutation r c.hr pair false 5) (p 5)) G
      (principalYCompensation c.hr G a) at hq
  rw [hperm] at hq
  have hphysical := congrArg (permuteFactors e.symm) hq
  rw [permuteFactors_inverse] at hphysical
  have hc : ∀ i, p 6 1 i (recordedSlot r c.hr pair) =
      p 5 1 i (recordedSlot r c.hr pair) - a (firstIndex r c.hr) * G i (firstIndex r c.hr) := by
    intro i
    have hv := congrFun (congrFun (congrFun hphysical 1) i) (recordedSlot r c.hr pair)
    have hr := recorded_y_capture c.hr (p 5) pair G (principalYCompensation c.hr G a) i
    have he := hv.trans hr
    change p 6 1 i (recordedSlot r c.hr pair) =
      p 5 1 i (recordedSlot r c.hr pair) +
        -G i (firstIndex r c.hr) * a (firstIndex r c.hr) at he
    linarith only [he]
  have hy5 : gFactor c.hr (p 5) 1 = c.opening.Q := (hi 5).second
  have hy6 : gFactor c.hr (p 6) 1 = fun i l =>
      (Matrix.of c.opening.Q * (c.cycle pair.val false).frame.W.transpose) i l := (hi 6).second
  have hG : (fun i => G i (firstIndex r c.hr)) = fun i =>
      (cycleW 1 - 1) * pairNode prepFinalTheta pair.val *
        rationalSpectralVector (fun i l => c.w (1, i, l)) (sourceRightEndpoint c)
          (sliceLambda c.s c.w) (pairNode prepFinalTheta pair.val) i := by
    apply Eq.trans _ (source_middle_y_change c pair.val)
    funext i
    have he := hdiff i (firstIndex r c.hr)
    rw [hy5, hy6] at he
    exact he
  have hends := cycle_trace_recorded_capture_edge c.hr (inputTensor c.w) pair pair false p hstep 1
  refine ⟨-a (firstIndex r c.hr) * ((cycleW 1 - 1) * pairNode prepFinalTheta pair.val), ?_, ?_⟩
  · funext i
    have hb := congrFun hends.1 i
    have he := congrFun hends.2 i
    have hg := congrFun hG i
    rw [he, hc, hb, hg]
    ring
  · exact cycle_trace_recorded_opposite_mode c.hr (inputTensor c.w) pair pair false p hstep

end Proof
