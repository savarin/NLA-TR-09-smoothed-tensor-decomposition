/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.WitnessScalars

/-!
# Finite continuation of the changing-basis witness

The exceptional cycles have nonnegative product decrements. A bound on their finite sum
keeps every scalar basis denominator positive. A single explicit small parameter supplies
simultaneous bounds for any finite family of nonnegative coefficients.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def witnessDecrement (p : ℝ × ℝ) : ℝ := p.1 * (1-p.2)

def witnessTotal (params : List (ℝ × ℝ)) : ℝ := (params.map witnessDecrement).sum

def witnessFold : List (ℝ × ℝ) → ℝ → ℝ → ℝ × ℝ
  | [], xi, zeta => (xi, zeta)
  | p :: ps, xi, zeta => witnessFold ps (witnessExceptionalXi xi zeta p.1 p.2)
      (witnessExceptionalZeta xi zeta p.1 p.2)

def witnessGood (params : List (ℝ × ℝ)) : Prop :=
  ∀ p ∈ params, 0 < p.1 ∧ p.1 < 1 ∧ p.2 < 1

theorem witnessTotal_nonneg (params : List (ℝ × ℝ)) (hgood : witnessGood params) :
    0 ≤ witnessTotal params := by
  unfold witnessTotal
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  have hh := hgood p hp
  exact mul_nonneg hh.1.le (sub_nonneg.mpr hh.2.2.le)

/-- One total product margin suffices for every exceptional cycle in the finite witness. -/
theorem witness_fold_positive (params : List (ℝ × ℝ)) (xi zeta : ℝ)
    (hxi : 0 < xi) (hzeta : 0 < zeta) (hgood : witnessGood params)
    (hbudget : witnessTotal params < xi * zeta) :
    0 < (witnessFold params xi zeta).1 ∧ 0 < (witnessFold params xi zeta).2 ∧
      (witnessFold params xi zeta).1 * (witnessFold params xi zeta).2 =
        xi * zeta-witnessTotal params := by
  induction params generalizing xi zeta with
  | nil => simpa [witnessFold, witnessTotal] using And.intro hxi hzeta
  | cons p ps ih =>
      have hp := hgood p (List.mem_cons_self)
      have hps : witnessGood ps := fun q hq => hgood q (List.mem_cons_of_mem _ hq)
      have htotal : witnessTotal (p :: ps) = witnessDecrement p+witnessTotal ps := by
        simp only [witnessTotal, List.map_cons, List.sum_cons]
      have hnon := witnessTotal_nonneg ps hps
      have hmargin : p.1 * (1-p.2) < xi * zeta := by
        rw [htotal] at hbudget
        unfold witnessDecrement at hbudget
        linarith
      obtain ⟨hx, hz, hx'⟩ := witness_exceptional_positive xi zeta p.1 p.2 hxi hzeta hp.2.1 hmargin
      have he := witness_exceptional_product xi zeta p.1 p.2 (ne_of_gt hzeta)
        (ne_of_gt hx) (ne_of_gt hz)
      have hrest : witnessTotal ps <
          witnessExceptionalXi xi zeta p.1 p.2 * witnessExceptionalZeta xi zeta p.1 p.2 := by
        rw [he]
        rw [htotal] at hbudget
        unfold witnessDecrement at hbudget
        linarith
      obtain ⟨hxf, hzf, hprod⟩ := ih (witnessExceptionalXi xi zeta p.1 p.2)
        (witnessExceptionalZeta xi zeta p.1 p.2) hx' hz hps hrest
      refine ⟨hxf, hzf, ?_⟩
      change (witnessFold ps (witnessExceptionalXi xi zeta p.1 p.2)
        (witnessExceptionalZeta xi zeta p.1 p.2)).1 *
        (witnessFold ps (witnessExceptionalXi xi zeta p.1 p.2)
          (witnessExceptionalZeta xi zeta p.1 p.2)).2 = _
      rw [hprod, he, htotal]
      unfold witnessDecrement
      ring

/-- A uniform positive parameter controls all tests and their aggregate finite budget. -/
theorem exists_small_positive_parameter {m : ℕ} (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ delta : ℝ, 0 < delta ∧ delta * (∑ i, a i) < 1 ∧ ∀ i, delta * a i < 1 := by
  let S := ∑ i, a i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => ha i)
  have hd : 0 < 1+S := by linarith
  let delta := (1+S)⁻¹
  have hdelta : 0 < delta := inv_pos.mpr hd
  have hbudget : delta * S < 1 := by
    change (1+S)⁻¹ * S < 1
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one hd]
    linarith
  refine ⟨delta, hdelta, hbudget, ?_⟩
  intro i
  have hi : a i ≤ S := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hdelta.le) hbudget

/-- Linear small-parameter decrements automatically satisfy the finite witness product margin. -/
theorem linear_decrement_budget {m : ℕ} (a : Fin m → ℝ) (delta : ℝ)
    (hbudget : delta * (∑ i, a i) < 1) : (∑ i, delta * a i) < 1 := by
  simpa only [Finset.mul_sum] using hbudget

end Proof
