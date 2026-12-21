/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.PrincipalStoredFactors

/-!
# The full stored principal product after a joint increment
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem factorProduct_add_left {n r : ℕ} (X D Y : Fin n → Fin r → ℝ) :
    factorProduct (fun i a => X i a + D i a) Y =
      fun i j => factorProduct X Y i j + factorProduct D Y i j := by
  funext i j
  simp only [factorProduct, add_mul, Finset.sum_add_distrib]

theorem factorProduct_add_right {n r : ℕ} (X Y D : Fin n → Fin r → ℝ) :
    factorProduct X (fun i a => Y i a + D i a) =
      fun i j => factorProduct X Y i j + factorProduct X D i j := by
  funext i j
  simp only [factorProduct, mul_add, Finset.sum_add_distrib]

theorem principalXStep_product {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) (v : Fin n → ℝ) :
    factorProduct (gFactor hr (principalXStep hr p G U v) 0)
      (gFactor hr (principalXStep hr p G U v) 1) =
      fun i j => factorProduct (gFactor hr p 0) (gFactor hr p 1) i j +
        factorProduct G (gFactor hr p 1) i j := by
  have hy : gFactor hr (principalXStep hr p G U v) 1 = gFactor hr p 1 := by
    funext i a
    exact congrFun (congrFun (principalXStep_other hr p G U v 1 (by decide)) i) _
  rw [principalXStep_g, hy, factorProduct_add_left]

theorem principalYStep_product {n r : ℕ} (hr : 2 ≤ r) (p : Factors n (width r))
    (G U : Fin n → Fin r → ℝ) :
    factorProduct (gFactor hr (principalYStep hr p G U) 0)
      (gFactor hr (principalYStep hr p G U) 1) =
      fun i j => factorProduct (gFactor hr p 0) (gFactor hr p 1) i j +
        factorProduct (gFactor hr p 0) G i j := by
  have hx : gFactor hr (principalYStep hr p G U) 0 = gFactor hr p 0 := by
    funext i a
    exact congrFun (congrFun (principalYStep_other hr p G U 0 (by decide)) i) _
  rw [principalYStep_g, hx, factorProduct_add_right]

end Proof
