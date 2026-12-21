/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Challenge
public meta import Challenge

/-!
# Statement schedule export

Print the actual Challenge schedule as JSON for comparison with the independent exact replay.
This checks statement data only; it proves no recovery claim.
-/

#eval do
  for r in ([1, 2, 3, 4, 8] : List ℕ) do
    let blocks : List (ℕ × List ℕ) := (Result.schedule r).map fun
        (b : Result.Block (Result.width r)) =>
      (b.mode.val, ((List.finRange (Result.width r)).filter
        (fun l => l ∈ b.columns)).map Fin.val)
    IO.println (Lean.Json.compress (Lean.toJson (r, blocks)))
