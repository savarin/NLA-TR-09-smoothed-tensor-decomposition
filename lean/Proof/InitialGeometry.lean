/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.FirstXObjective

/-!
# Concrete geometry of the higher-rank initializer

The required frame and g/u slice conditions follow for every sign string from n>=r+1 and r>=2.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Proof

theorem initialFrame_gram {n r : ℕ} (hn : r ≤ n) (s : Signs r) :
    gramMatrix (initialFrame (n := n) s) = 1 := by
  exact frame_gram_eq_one _ (signedFrame_gram hn s)

theorem initialExtra_unit {n r : ℕ} (hn : r < n) (s : Signs r) :
    vecSq (initialExtra (n := n) s) = 1 := by
  exact signedAxis_unit s ⟨r, by omega⟩ ⟨r, hn⟩

theorem initialFrame_extra_orthogonal {n r : ℕ} (hn : r < n) (s : Signs r) (a : Fin r) :
    (∑ i, initialFrame (n := n) s i a * initialExtra s i) = 0 := by
  exact signedFrame_extra_orthogonal hn s a

theorem initialG_unit {n r : ℕ} (hn : 0 < n) (s : Signs r) :
    vecSq (initialG (n := n) s) = 1 := by
  exact signedAxis_unit s ⟨r + 1, by omega⟩ ⟨0, hn⟩

theorem initialU_unit {n r : ℕ} (hn : 2 < n) (s : Signs r) :
    vecSq (initialU (n := n) s) = 1 := by
  exact signedAxis_unit s ⟨r + 3, by omega⟩ ⟨2, hn⟩

theorem initialG_U_orthogonal {n r : ℕ} (hn : 2 < n) (s : Signs r) :
    vecDot (initialG (n := n) s) (initialU s) = 0 := by
  exact signedAxes_orthogonal s ⟨r + 1, by omega⟩ ⟨r + 3, by omega⟩
    ⟨0, by omega⟩ ⟨2, hn⟩ (by intro h; have hh := congrArg Fin.val h; simp at hh)

def initialH {n r : ℕ} (s : Signs r) : Fin n → ℝ := signedAxis s (r + 2) 1

theorem initialH_unit {n r : ℕ} (hn : 1 < n) (s : Signs r) :
    vecSq (initialH (n := n) s) = 1 := by
  exact signedAxis_unit s ⟨r + 2, by omega⟩ ⟨1, hn⟩

theorem initialG_H_orthogonal {n r : ℕ} (hn : 1 < n) (s : Signs r) :
    vecDot (initialG (n := n) s) (initialH s) = 0 := by
  exact signedAxes_orthogonal s ⟨r + 1, by omega⟩ ⟨r + 2, by omega⟩
    ⟨0, by omega⟩ ⟨1, hn⟩ (by intro h; have hh := congrArg Fin.val h; simp at hh)

theorem initialH_U_orthogonal {n r : ℕ} (hn : 2 < n) (s : Signs r) :
    vecDot (initialH (n := n) s) (initialU s) = 0 := by
  exact signedAxes_orthogonal s ⟨r + 2, by omega⟩ ⟨r + 3, by omega⟩
    ⟨1, by omega⟩ ⟨2, hn⟩ (by intro h; have hh := congrArg Fin.val h; simp at hh)

end Proof
