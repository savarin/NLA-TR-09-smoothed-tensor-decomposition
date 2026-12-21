/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RationalValidity
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite sums and products of rational expressions
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

def RationalExpr.sumList {ι : Type} (es : List (RationalExpr ι)) : RationalExpr ι :=
  es.foldr RationalExpr.add (.const 0)

def RationalExpr.productList {ι : Type} (es : List (RationalExpr ι)) : RationalExpr ι :=
  es.foldr RationalExpr.mul (.const 1)

theorem RationalExpr.eval_sumList {ι : Type} (es : List (RationalExpr ι)) (x : ι → ℝ) :
    (sumList es).eval x = (es.map (fun e => e.eval x)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa only [sumList, List.foldr_cons, eval, List.map_cons,
      List.sum_cons] using congrArg (fun v => e.eval x + v) ih

theorem RationalExpr.eval_productList {ι : Type} (es : List (RationalExpr ι)) (x : ι → ℝ) :
    (productList es).eval x = (es.map (fun e => e.eval x)).prod := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa only [productList, List.foldr_cons, eval, List.map_cons,
      List.prod_cons] using congrArg (fun v => e.eval x * v) ih

theorem RationalExpr.valid_sumList {ι : Type} (es : List (RationalExpr ι)) (x : ι → ℝ)
    (hv : ∀ e ∈ es, e.ValidAt x) : (sumList es).ValidAt x := by
  induction es with
  | nil => trivial
  | cons e es ih =>
      exact ⟨hv e (List.mem_cons_self), ih (fun f hf => hv f (List.mem_cons_of_mem e hf))⟩

theorem RationalExpr.valid_productList {ι : Type} (es : List (RationalExpr ι)) (x : ι → ℝ)
    (hv : ∀ e ∈ es, e.ValidAt x) : (productList es).ValidAt x := by
  induction es with
  | nil => trivial
  | cons e es ih =>
      exact ⟨hv e (List.mem_cons_self), ih (fun f hf => hv f (List.mem_cons_of_mem e hf))⟩

def RationalExpr.sumFinite {ι α : Type} [Fintype α] (f : α → RationalExpr ι) : RationalExpr ι :=
  sumList (List.ofFn (fun j => f ((Fintype.equivFin α).symm j)))

def RationalExpr.productFinite {ι α : Type} [Fintype α] (f : α → RationalExpr ι) :
    RationalExpr ι :=
  productList (List.ofFn (fun j => f ((Fintype.equivFin α).symm j)))

theorem RationalExpr.eval_sumFinite {ι α : Type} [Fintype α] (f : α → RationalExpr ι)
    (x : ι → ℝ) : (sumFinite f).eval x = ∑ a, (f a).eval x := by
  rw [sumFinite, eval_sumList, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp (Fintype.equivFin α).symm (fun a => (f a).eval x)

theorem RationalExpr.eval_productFinite {ι α : Type} [Fintype α] (f : α → RationalExpr ι)
    (x : ι → ℝ) : (productFinite f).eval x = ∏ a, (f a).eval x := by
  rw [productFinite, eval_productList, List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp (Fintype.equivFin α).symm (fun a => (f a).eval x)

theorem RationalExpr.valid_sumFinite {ι α : Type} [Fintype α] (f : α → RationalExpr ι)
    (x : ι → ℝ) (hv : ∀ a, (f a).ValidAt x) : (sumFinite f).ValidAt x := by
  apply valid_sumList
  intro e he
  rw [List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  exact hv _

theorem RationalExpr.valid_productFinite {ι α : Type} [Fintype α] (f : α → RationalExpr ι)
    (x : ι → ℝ) (hv : ∀ a, (f a).ValidAt x) : (productFinite f).ValidAt x := by
  apply valid_productList
  intro e he
  rw [List.mem_ofFn] at he
  obtain ⟨j, rfl⟩ := he
  exact hv _

end Proof
