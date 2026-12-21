/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PlaneInvariant
public import Proof.ExtraBasisRanks
public import Proof.PermutationInverses

/-!
# Every actual principal solve has the source compensation formula

The extra basis ranks follow from the actual full design. Coordinate existence follows
from the stored signal-space invariant. Uniqueness identifies the complete computed array.
-/

@[expose] public section

noncomputable section

namespace Proof

theorem ActualStep.principalX_description {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (p q : Factors n (width r)) (theta d : ℝ)
    (h : ActualStep T (firstXBlock r) p q) (hp : p 2 = (initial r s) 2)
    (hs : PrincipalSupport hr A B f p) (herr : PlaneInvariant s T p theta d)
    (hG : Function.Injective (designImage (gFactor hr p 1)))
    (hMc : ∀ j, (fun i => tensorContraction T (initialH s) i j) ∈
      LinearMap.range (designLinearMap A))
    (hMr : ∀ i, (fun j => tensorContraction T (initialH s) i j) ∈
      LinearMap.range (designLinearMap B))
    (htheta : 0 < theta) (hd : d ≠ 0) (hM : tensorContraction T (initialH s) ≠ 0) :
    ∃ G c gamma,
      q = principalXStep hr p G (principalXCompensationU hr G c)
        (principalXCompensationV hr G gamma) ∧
      factorProduct G (gFactor hr p 1) =
        planeTarget theta d 0 (tensorContraction T (initialH s)) ∧
      ((fun j => gFactor hr p 1 j (firstIndex r hr)) =
        fun j => designImage (uFactor hr p 1) c j + gamma * vFactor hr p 1 j) ∧
      (∀ a, (fun i => G i a) ∈ LinearMap.range (designLinearMap A)) ∧
      PrincipalSupport hr A B f q ∧ PlaneInvariant s T q theta 0 := by
  have hE := principalX_extra_rank hr (by omega : 0 < n) s p hp h.design
  obtain ⟨G, c, gamma, hfit, hcoord⟩ := principalX_coordinates hr p B f theta d _ hG hE
    hs.g (hs.uY hr A B f p) (hs.vY hr A B f p) hMr
  have hGa := principalX_increment_mem hr p _ theta d _ G hG hfit hMc
  have ho := planeRemainder_orthogonal hn s T
  have hnew := principalX_actual hr hn s T p hp _ theta d _ ho.1 ho.2.1 ho.2.2
    herr G c gamma hfit hcoord hG hE htheta hd hM
  have hq : q = principalXStep hr p G (principalXCompensationU hr G c)
      (principalXCompensationV hr G gamma) := h.target_unique hnew.1
  refine ⟨G, c, gamma, hq, hfit, hcoord, hGa, ?_, ?_⟩
  · rw [hq]
    exact hs.compensatedX hr A B f p G c gamma hGa
  · rw [hq]
    exact PlaneInvariant.zero_slope s T _ theta hnew.2

theorem ActualStep.principalY_description {n r : ℕ} (hr : 2 ≤ r) (hn : 2 < n)
    (s : Signs r) (T : Tensor n) (A B : Fin n → Fin r → ℝ) (f : Fin n → ℝ)
    (p q : Factors n (width r)) (theta d : ℝ)
    (h : ActualStep T (firstYBlock r) p q) (hp : p 2 = (initial r s) 2)
    (hs : PrincipalSupport hr A B f p) (herr : PlaneInvariant s T p theta d)
    (hG : Function.Injective (designImage (gFactor hr p 0)))
    (hMc : ∀ j, (fun i => tensorContraction T (initialH s) i j) ∈
      LinearMap.range (designLinearMap A))
    (hMr : ∀ i, (fun j => tensorContraction T (initialH s) i j) ∈
      LinearMap.range (designLinearMap B))
    (htheta : 0 < theta) (hd : d ≠ 0) (hM : tensorContraction T (initialH s) ≠ 0) :
    ∃ G c, q = principalYStep hr p G (principalYCompensation hr G c) ∧
      factorProduct (gFactor hr p 0) G =
        planeTarget theta d 0 (tensorContraction T (initialH s)) ∧
      designImage (uFactor hr p 0) c = (fun i => gFactor hr p 0 i (firstIndex r hr)) ∧
      (∀ a, (fun j => G j a) ∈ LinearMap.range (designLinearMap B)) ∧
      PrincipalSupport hr A B f q ∧ PlaneInvariant s T q theta 0 := by
  have hU := principalY_extra_rank hr (by omega : 0 < n) s p hp h.design
  obtain ⟨G, c, hfit, hcoord⟩ := principalY_coordinates hr p A theta d _ hG hU
    (hs.gX hr A B f p) (hs.uX hr A B f p) hMc
  have hGb := principalY_increment_mem hr p _ theta d _ G hG hfit hMr
  have ho := planeRemainder_orthogonal hn s T
  have hnew := principalY_actual hr hn s T p hp _ theta d _ ho.1 ho.2.1 ho.2.2
    herr G c hfit hcoord hG hU htheta hd hM
  have hnewActual : ActualStep T (firstYBlock r) p
      (principalYStep hr p G (principalYCompensation hr G c)) :=
    ⟨hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1⟩
  have hq := h.target_unique hnewActual
  refine ⟨G, c, hq, hfit, hcoord, hGb, ?_, ?_⟩
  · rw [hq]
    exact hs.compensatedY hr A B f p G c hGb
  · rw [hq]
    exact PlaneInvariant.zero_slope s T _ theta hnew.2.2.2.2

end Proof
