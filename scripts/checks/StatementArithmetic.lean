/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Challenge
public meta import Challenge

/-!
# Exact arithmetic checks for the statement's elimination procedure

These execute the same generic `gaussJordan` used by the real runner, over rationals.
They check solutions and actual primitive counts, including a row swap and a failed execution.
No recovery theorem or uniform complexity bound is proved here.
-/

#eval do
  let cases : List (String × ℕ × List (List ℚ) × Option (List ℚ) × ℕ) :=
    [("one pivot", 1, [[4, 12]], some [3], 3),
     ("two pivots", 2, [[2, 1, 5], [1, 3, 7]], some [8 / 5, 9 / 5], 20),
     ("row swap", 2, [[0, 2, 4], [1, 3, 7]], some [1, 2], 21),
     ("singular", 2, [[1, 2, 3], [2, 4, 6]], none, 11)]
  for (name, d, matrix, expected, cost) in cases do
    let actual : Option (List ℚ) × ℕ :=
      (Result.gaussJordan (R := ℚ) d (List.range d) matrix).run 0
    if actual = (expected, cost) then
      IO.println s!"PASS: {name}; exact solution/failure and {cost} operations"
    else
      throw (IO.userError s!"FAIL: {name}; got {reprStr actual}")
