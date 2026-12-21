/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Proof

/-!
# TR-09: exact block ALS for once-smoothed tensors

All definitions of the algorithm are here. Modes 0, 1, 2 mean X, Y, Z. Slots are zero-based:
G = [0,r), U = [r,2r), V = 2r, H_d = [2r+1+dr,2r+1+(d+1)r), L_j = 8r+1+j.
The six H indices follow the preparation order; L_j here is the paper's L_(j+1).
The runner computes normal equations and pivoted elimination, with rejection and early stopping.
It counts every real arithmetic operation and comparison, also on failed executions.
-/

@[expose] public section

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

noncomputable section

namespace Result

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → ℝ
abbrev Factors (n k : ℕ) := Fin 3 → Fin n → Fin k → ℝ
abbrev Entry (n r : ℕ) := Fin 3 × Fin n × Fin r
abbrev Draw (n r : ℕ) := Entry n r → ℝ

def width (r : ℕ) : ℕ := if r = 1 then 1 else 11 * r
def solveCount (r : ℕ) : ℕ := if r = 1 then 3 else 66 * r - 4

def fitted {n k : ℕ} (p : Factors n k) : Tensor n :=
  fun i j t => ∑ l, p 0 i l * p 1 j l * p 2 t l

/-- Squared Frobenius residual, including every frozen slot. -/
def residual {n k : ℕ} (T : Tensor n) (p : Factors n k) : ℝ :=
  ∑ i, ∑ j, ∑ t, (T i j t - fitted p i j t) ^ 2

structure Block (k : ℕ) where
  mode : Fin 3
  columns : Finset (Fin k)

/-- Exactly the entries outside this mode and column set must stay frozen. -/
def admissible {n k : ℕ} (b : Block k) (p q : Factors n k) : Prop :=
  ∀ m i l, m ≠ b.mode ∨ l ∉ b.columns → q m i l = p m i l

/-- Injectivity of the selected-column design; its failure is a singular-design failure. -/
def designInjective {n k : ℕ} (b : Block k) (p : Factors n k) : Prop :=
  ∀ q, admissible b p q → fitted q = fitted p → q = p

/-- Global minimization over all entries of the selected columns, with everything else fixed. -/
def minimizes {n k : ℕ} (T : Tensor n) (b : Block k) (p q : Factors n k) : Prop :=
  admissible b p q ∧ ∀ v, admissible b p v → residual T q ≤ residual T v

def uniqueMinimizer {n k : ℕ} (T : Tensor n) (b : Block k)
    (p q : Factors n k) : Prop :=
  minimizes T b p q ∧ ∀ v, minimizes T b p v → v = q

/-- Exact-real RAM accounting: +, -, *, / and each real comparison cost one.
Reads, copies, fixed constants, sign bits and operations on discrete indices cost zero.
The input tensor is supplied as coordinate data; constructing it from hidden factors is not a step.
Within `execute`, all dynamic scalar arithmetic and comparisons use the six primitives below.
The scalar parameter allows the same elimination code to be replayed over exact rationals. -/
abbrev Work (α : Type) := StateM ℕ α

def charge {α : Type} (v : α) : Work α := fun cost => (v, cost + 1)
def cAdd {R : Type} [Add R] (x y : R) : Work R := charge (x + y)
def cSub {R : Type} [Sub R] (x y : R) : Work R := charge (x - y)
def cMul {R : Type} [Mul R] (x y : R) : Work R := charge (x * y)
def cDiv {R : Type} [Div R] (x y : R) : Work R := charge (x / y)
def cEqZero {R : Type} [Zero R] [DecidableEq R] (x : R) : Work Bool :=
  charge (decide (x = 0))
def cLt {R : Type} [LinearOrder R] (x y : R) : Work Bool := charge (decide (x < y))

def sumCosted {R : Type} [Add R] [Zero R] : List R → Work R
  | [] => pure 0
  | x :: xs => do cAdd x (← sumCosted xs)

def dotCosted {R : Type} [Add R] [Mul R] [Zero R] : List R → List R → Work R
  | [], _ => pure 0
  | x :: xs, ys => do
      let t ← cMul x (ys.headD 0)
      cAdd t (← dotCosted xs ys.tail)

/-- Inspect candidate pivot rows in order, counting every exact zero test. -/
def findPivot {R : Type} [Zero R] [DecidableEq R] (A : List (List R)) (j : ℕ) :
    List ℕ → Work (Option ℕ)
  | [] => pure none
  | i :: is => do
      if ← cEqZero ((A[i]?.getD [])[j]?.getD 0) then findPivot A j is
      else pure (some i)

/-- Gauss-Jordan elimination on a d-by-(d+1) augmented matrix. A missing pivot reports failure.
All row divisions and multiply/subtract operations are explicit. No matrix inverse is used. -/
def gaussJordan {R : Type} [Field R] [DecidableEq R] (d : ℕ) :
    List ℕ → List (List R) → Work (Option (List R))
  | [], A => pure (some (A.map (fun row => row[d]?.getD 0)))
  | j :: js, A => do
      match ← findPivot A j (List.range' j (d - j)) with
      | none => pure none
      | some i =>
          let rowJ := A[j]?.getD []
          let rowI := A[i]?.getD []
          let swapped := (A.set j rowI).set i rowJ
          let pivot := rowI[j]?.getD 0
          let scaled ← (List.range (d + 1)).mapM fun t => cDiv (rowI[t]?.getD 0) pivot
          let normalized := swapped.set j scaled
          let next ← (List.range d).mapM fun a => do
            if a = j then pure scaled
            else
              let row := normalized[a]?.getD []
              let c := row[j]?.getD 0
              (List.range (d + 1)).mapM fun t => do
                let product ← cMul c (scaled[t]?.getD 0)
                cSub (row[t]?.getD 0) product
          gaussJordan d js next

def projectionFactor (d a : ℝ) : ℝ := (1 + d * a) / (1 + a ^ 2)
def cycleFactor (d a : ℝ) : ℝ := projectionFactor 0 d * projectionFactor d a
def kappa4 (b : ℝ) : ℝ := cycleFactor (1 / 2) (-b)
def alpha (b : ℝ) : ℝ := b * kappa4 b / 10
def tau (b : ℝ) : ℝ :=
  cycleFactor (-1) (alpha b) * cycleFactor (-1) (1 / 2) *
    projectionFactor 0 (-1) * kappa4 b
def bStar : ℝ := tau 1

/-- H indices 0,...,5 have slopes alpha(bStar), alpha(1), 1/2, -bStar, -1, 0.
These six fixed rational numbers are precomputed constants in the arithmetic model. -/
def prepSlope : ℕ → ℝ
  | 0 => alpha bStar
  | 1 => alpha 1
  | 2 => 1 / 2
  | 3 => -bStar
  | 4 => -1
  | _ => 0

/-- For r=1 only bits 0 and r+1 are used. The theorem covers every bit string. -/
abbrev Signs (r : ℕ) := Fin (r + 4) → Bool

/-- Independent fair signs, drawn before input access and independently of the Gaussian draw. -/
def signLaw (r : ℕ) : Measure (Signs r) :=
  Measure.pi fun _ =>
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

def signedAxis {n r : ℕ} (s : Signs r) (bit axis : ℕ) (i : Fin n) : ℝ :=
  if h : bit < r + 4 then
    if i.val = axis then (if s ⟨bit, h⟩ then 1 else -1) else 0
  else 0

/-- This depends only on dimensions and signs, never on the input or its hidden factors. -/
def initial {n : ℕ} (r : ℕ) (s : Signs r) : Factors n (width r) := fun m i l =>
  let F := fun a => signedAxis s a a i
  let f := signedAxis s r r i
  let g := signedAxis s (r + 1) 0 i
  let h := signedAxis s (r + 2) 1 i
  let u := signedAxis s (r + 3) 2 i
  if m = 0 then 0
  else if r = 1 then (if m = 1 then F 0 else g)
  else if m = 1 then
    if l.val < 2 * r then F (l.val % r)
    else if l.val = 2 * r then f
    else if l.val < 8 * r + 1 then F ((l.val - (2 * r + 1)) % r)
    else f
  else if l.val < r then g + (if l.val = 0 then u else 0)
  else if l.val < 2 * r + 1 then u
  else if l.val < 8 * r + 1 then g + prepSlope ((l.val - (2 * r + 1)) / r) * h
  else u

def gSlots (r : ℕ) : List ℕ := List.range r
def uSlots (r : ℕ) : List ℕ := List.range' r r
def hSlots (r d : ℕ) : List ℕ := List.range' (2 * r + 1 + d * r) r
def lSlot (r j : ℕ) : ℕ := 8 * r + 1 + j

def block (r : ℕ) (m : Fin 3) (slots : List ℕ) : Block (width r) :=
  ⟨m, Finset.univ.filter (fun l => l.val ∈ slots)⟩

/-- Each pair is (isPrincipal, H-index or list-number). The lists are followed by G visits. -/
def cycleVisits (star : Bool) : List (Bool × ℕ) :=
  [(false, 4), (false, if star then 0 else 1), (true, 1),
   (false, 4), (false, 2), (true, 2), (false, 4), (true, 3),
   (false, 2), (false, if star then 3 else 4), (true, 4)]

/-- The two exceptions replace the default extra slots, in the very same solve. -/
def principalSlots (r j a : ℕ) (star : Bool) (m : Fin 3) : List ℕ :=
  gSlots r ++ if m = 0 then
    uSlots r ++ [if star = true ∧ a = 2 then lSlot r j else 2 * r]
  else if star = false ∧ a = 2 ∧ r ≤ j then
    List.range' (r + 1) (r - 1) ++ [lSlot r j]
  else uSlots r

/-- Alternation starts with Y after preparation; the second cycle starts with X.
The principal modes are Y,X,X,Y in cycle bStar and X,Y,Y,X in cycle 1. -/
def cycleBlocks (r j : ℕ) (star : Bool) : List (Block (width r)) :=
  (cycleVisits star).mapIdx fun t v =>
    let m : Fin 3 := if (t + if star then 0 else 11) % 2 = 0 then 1 else 0
    block r m (if v.1 then principalSlots r j v.2 star m else hSlots r v.2)

/-- Section 1.3, as explicit block data. Each j is zero-based; no mode reset between cycles. -/
def schedule (r : ℕ) : List (Block (width r)) :=
  if r = 1 then [block r 0 [0], block r 1 [0], block r 2 [0]]
  else
    [block r 0 (gSlots r ++ uSlots r ++ [2 * r]), block r 1 (gSlots r ++ uSlots r)] ++
    (List.range 6).flatMap (fun d => [block r 0 (hSlots r d), block r 1 (hSlots r d)]) ++
    [block r 0 (hSlots r 2), block r 1 (hSlots r 4), block r 0 (hSlots r 5)] ++
    (List.range (3 * r - 1)).flatMap (fun j => cycleBlocks r j true ++ cycleBlocks r j false) ++
    [block r 2 ((List.range (3 * r - 1)).map (lSlot r))]

def observations (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    (List.finRange n).map fun t => (i, j, t)

def selectedCoordinates (n : ℕ) {k : ℕ} (b : Block k) : List (Fin n × Fin k) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange k).filter (fun l => l ∈ b.columns)).map fun l => (i, l)

/-- Actual full-tensor error at one observation, including all frozen slots. -/
def errorCosted {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) : Work ℝ := do
  let terms ← (List.finRange k).mapM fun l => do
    let xy ← cMul (p 0 a.1 l) (p 1 a.2.1 l)
    cMul xy (p 2 a.2.2 l)
  cSub (T a.1 a.2.1 a.2.2) (← sumCosted terms)

def residualCosted {n k : ℕ} (T : Tensor n) (p : Factors n k) : Work ℝ := do
  let squares ← (observations n).mapM fun a => do
    let e ← errorCosted T p a
    cMul e e
  sumCosted squares

/-- One design entry for one free scalar coordinate. Discrete index tests cost zero. -/
def designEntryCosted {n k : ℕ} (b : Block k) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) (v : Fin n × Fin k) : Work ℝ := do
  if b.mode = 0 then
    if a.1 = v.1 then cMul (p 1 a.2.1 v.2) (p 2 a.2.2 v.2) else pure 0
  else if b.mode = 1 then
    if a.2.1 = v.1 then cMul (p 0 a.1 v.2) (p 2 a.2.2 v.2) else pure 0
  else
    if a.2.2 = v.1 then cMul (p 0 a.1 v.2) (p 1 a.2.1 v.2) else pure 0

/-- Storing a previously computed scalar performs no scalar arithmetic. -/
def store {n k : ℕ} (p : Factors n k) (m : Fin 3) (i : Fin n) (l : Fin k)
    (value : ℝ) : Factors n k :=
  fun a b c => if a = m ∧ b = i ∧ c = l then value else p a b c

def applyIncrements {n k : ℕ} (m : Fin 3) :
    List (Fin n × Fin k) → List ℝ → Factors n k → Work (Factors n k)
  | [], _, p => pure p
  | v :: vs, delta, p => do
      let value ← cAdd (p m v.1 v.2) (delta.headD 0)
      applyIncrements m vs delta.tail (store p m v.1 v.2 value)

/-- Form D^T D and D^T e explicitly, solve by elimination, and add the increments.
The e vector is the full current residual. There is no minimizer oracle or inverse oracle. -/
def blockUpdate {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k) :
    Work (Option (Factors n k)) := do
  let coords := selectedCoordinates n b
  let d := coords.length
  let rows := observations n
  let errors ← rows.mapM (errorCosted T p)
  let design ← rows.mapM fun a => coords.mapM (designEntryCosted b p a)
  let columns := (List.range d).map fun j => design.map fun row => row[j]?.getD 0
  let normal ← columns.mapM fun col => do
    let gramRow ← columns.mapM (dotCosted col)
    let rhs ← dotCosted col errors
    pure (gramRow ++ [rhs])
  match ← gaussJordan d (List.range d) normal with
  | none => pure none
  | some delta => return some (← applyIncrements b.mode coords delta p)

/-- Counted initializer entries, reading only precomputed slopes and signed axes.
Unlike the mathematical specification `initial`, every nontrivial addition/product is charged. -/
def initialEntryCosted {n : ℕ} (r : ℕ) (s : Signs r)
    (m : Fin 3) (i : Fin n) (l : Fin (width r)) : Work ℝ := do
  let F := fun a => signedAxis s a a i
  let f := signedAxis s r r i
  let g := signedAxis s (r + 1) 0 i
  let h := signedAxis s (r + 2) 1 i
  let u := signedAxis s (r + 3) 2 i
  if m = 0 then pure 0
  else if r = 1 then pure (if m = 1 then F 0 else g)
  else if m = 1 then
    if l.val < 2 * r then pure (F (l.val % r))
    else if l.val = 2 * r then pure f
    else if l.val < 8 * r + 1 then pure (F ((l.val - (2 * r + 1)) % r))
    else pure f
  else if l.val < r then cAdd g (if l.val = 0 then u else 0)
  else if l.val < 2 * r + 1 then pure u
  else if l.val < 8 * r + 1 then
    let ah ← cMul (prepSlope ((l.val - (2 * r + 1)) / r)) h
    cAdd g ah
  else pure u

def initializeCosted {n : ℕ} (r : ℕ) (s : Signs r) : Work (Factors n (width r)) := do
  let values ← (List.finRange 3).mapM fun m => (List.finRange n).mapM fun i =>
    (List.finRange (width r)).mapM (initialEntryCosted r s m i)
  pure fun m i l => ((values[m.val]?.getD [])[i.val]?.getD [])[l.val]?.getD 0

/-- `none` reports failure, retaining its cost. Success lists initialization and accepted iterates.
Stop at zero, including initialization; fail on a missing pivot, a nondecreasing proposal, or
positive terminal residual. Only a strictly improving proposal is installed. No restarts.
Residual evaluations and both kinds of real guard are part of the same counted execution. -/
def run {n k : ℕ} (T : Tensor n) :
    List (Block k) → Factors n k → Work (Option (List (Factors n k)))
  | [], p => do
      let loss ← residualCosted T p
      if ← cEqZero loss then pure (some [p]) else pure none
  | b :: bs, p => do
      let loss ← residualCosted T p
      if ← cEqZero loss then pure (some [p])
      else
        match ← blockUpdate T b p with
        | none => pure none
        | some q =>
            let nextLoss ← residualCosted T q
            if ← cLt nextLoss loss then return (← run T bs q).map (p :: ·)
            else pure none

/-- Complete execution, starting the operation counter at zero before initialization. -/
def execute {n : ℕ} (r : ℕ) (T : Tensor n) (s : Signs r) :
    Option (List (Factors n (width r))) × ℕ :=
  (do let p ← initializeCosted r s; run T (schedule r) p).run 0

/-- A deliberately loose polynomial bound, independent of the input, signs, rho and epsilon. -/
def arithmeticBound (n r : ℕ) : ℕ := 10 ^ 7 * (n + 1) ^ 5 * (r + 1) ^ 4

/-- Independent Gaussian entries, with arbitrary deterministic means and variance rho^2/n. -/
noncomputable def smoothedLaw {n r : ℕ} (base : Factors n r) (rho : ℝ≥0) :
    Measure (Draw n r) :=
  Measure.pi fun a => gaussianReal (base a.1 a.2.1 a.2.2) (rho ^ 2 / (n : ℝ≥0))

def inputTensor {n r : ℕ} (w : Draw n r) : Tensor n :=
  fun i j t => ∑ a, w (0, i, a) * w (1, j, a) * w (2, t, a)

/- The two block structures have the same fields but belong to separate namespaces.
These lemmas transport the copied algorithm through that explicit field-preserving map. -/
private def blockFromProof {k : ℕ} (b : Proof.Block k) : Block k :=
  ⟨b.mode, b.columns⟩

private theorem fitted_bridge {n k : ℕ} (p : Factors n k) : fitted p = Proof.fitted p := by
  rfl

private theorem residual_bridge {n k : ℕ} (T : Tensor n) (p : Factors n k) :
    residual T p = Proof.residual T p := by
  rfl

private theorem initial_bridge {n : ℕ} (r : ℕ) (s : Signs r) :
    initial (n := n) r s = Proof.initial r s := by
  rfl

private theorem initializer_bridge {n : ℕ} (r : ℕ) (s : Signs r) :
    initializeCosted (n := n) r s = Proof.initializeCosted r s := by
  rfl

private theorem sumCosted_bridge {R : Type} [Add R] [Zero R] (xs : List R) :
    sumCosted xs = Proof.sumCosted xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumCosted, Proof.sumCosted]
      rw [ih]
      rfl

private theorem dotCosted_bridge {R : Type} [Add R] [Mul R] [Zero R] (xs : List R) :
    dotCosted xs = Proof.dotCosted xs := by
  funext ys
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      simp only [dotCosted, Proof.dotCosted]
      rw [ih]
      rfl

private theorem findPivot_bridge {R : Type} [Zero R] [DecidableEq R]
    (A : List (List R)) (j : ℕ) (is : List ℕ) : findPivot A j is = Proof.findPivot A j is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
      simp only [findPivot, Proof.findPivot]
      rw [ih]
      rfl

private theorem gaussJordan_bridge {R : Type} [Field R] [DecidableEq R]
    (d : ℕ) (js : List ℕ) (A : List (List R)) :
    gaussJordan d js A = Proof.gaussJordan d js A := by
  induction js generalizing A with
  | nil => rfl
  | cons j js ih =>
      simp only [gaussJordan, Proof.gaussJordan]
      rw [findPivot_bridge]
      simp only [ih]
      rfl

private theorem errorCosted_bridge {n k : ℕ} (T : Tensor n) (p : Factors n k) :
    errorCosted T p = Proof.errorCosted T p := by
  funext a
  simp only [errorCosted, Proof.errorCosted, sumCosted_bridge]
  rfl

private theorem applyIncrements_bridge {n k : ℕ} (m : Fin 3)
    (coords : List (Fin n × Fin k)) (delta : List ℝ) (p : Factors n k) :
    applyIncrements m coords delta p = Proof.applyIncrements m coords delta p := by
  induction coords generalizing delta p with
  | nil => rfl
  | cons v vs ih =>
      simp only [applyIncrements, Proof.applyIncrements]
      simp only [ih]
      rfl

private theorem residualCosted_bridge {n k : ℕ} (T : Tensor n) (p : Factors n k) :
    residualCosted T p = Proof.residualCosted T p := by
  simp only [residualCosted, Proof.residualCosted, errorCosted_bridge, sumCosted_bridge]
  rfl

private theorem blockUpdate_bridge {n k : ℕ} (T : Tensor n) (b : Proof.Block k)
    (p : Factors n k) : blockUpdate T (blockFromProof b) p = Proof.blockUpdate T b p := by
  simp only [blockUpdate, Proof.blockUpdate, errorCosted_bridge, dotCosted_bridge,
    gaussJordan_bridge, applyIncrements_bridge]
  rfl

private theorem design_bridge {n k : ℕ} (b : Proof.Block k) (p : Factors n k) :
    designInjective (blockFromProof b) p ↔ Proof.designInjective b p := by
  rfl

private theorem unique_bridge {n k : ℕ} (T : Tensor n) (b : Proof.Block k)
    (p q : Factors n k) :
    uniqueMinimizer T (blockFromProof b) p q ↔ Proof.uniqueMinimizer T b p q := by
  rfl

private theorem run_bridge {n k : ℕ} (T : Tensor n) (bs : List (Proof.Block k))
    (p : Factors n k) : run T (bs.map blockFromProof) p = Proof.run T bs p := by
  induction bs generalizing p with
  | nil =>
      simp only [List.map_nil, run, Proof.run, residualCosted_bridge]
      rfl
  | cons b bs ih =>
      simp only [List.map_cons, run, Proof.run, residualCosted_bridge]
      rw [blockUpdate_bridge]
      simp only [ih]
      rfl

private theorem cycleBlocks_bridge (r j : ℕ) (star : Bool) :
    cycleBlocks r j star = (Proof.cycleBlocks r j star).map blockFromProof := by
  cases star <;> rfl

private theorem schedule_bridge (r : ℕ) : schedule r = (Proof.schedule r).map blockFromProof := by
  unfold schedule Proof.schedule
  split_ifs
  · rfl
  · simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
      ← cycleBlocks_bridge]
    rfl

private theorem execute_bridge {n : ℕ} (r : ℕ) (T : Tensor n) (s : Signs r) :
    execute r T s = Proof.execute r T s := by
  unfold execute Proof.execute
  rw [initializer_bridge, schedule_bridge]
  change ((Proof.initializeCosted r s >>= fun p : Proof.Factors n (Proof.width r) =>
      run T ((Proof.schedule r).map blockFromProof) p).run 0) =
    ((Proof.initializeCosted r s >>= fun p : Proof.Factors n (Proof.width r) =>
      Proof.run T (Proof.schedule r) p).run 0)
  simp only [run_bridge]

/-- Every execution, including failures on arbitrary input tensors, has polynomial arithmetic cost.
Both rank cases: one null set works for every initialization sign choice. Off that set,
the specified runner succeeds after exactly three or 66r-4 unique, strictly improving solves.
Only the input tensor and the signs enter the runner. All width slots are retained in its output. -/
theorem main_theorem (n r : ℕ) (hr : 1 ≤ r) (hn : r + 1 ≤ n)
    (base : Factors n r) (rho : ℝ≥0) (hrho : 0 < rho) :
    (∀ (T : Tensor n) (s : Signs r), (execute r T s).2 ≤ arithmeticBound n r) ∧
    ∃ N : Set (Draw n r), MeasurableSet N ∧ smoothedLaw base rho N = 0 ∧
      ∀ w, w ∉ N → ∀ s : Signs r,
        ∃ p : Fin (solveCount r + 1) → Factors n (width r),
          (execute r (inputTensor w) s).1 = some (List.ofFn p) ∧
          (schedule r).length = solveCount r ∧ p 0 = initial r s ∧
          residual (inputTensor w) (p (Fin.last (solveCount r))) = 0 ∧
          ∀ t : Fin (solveCount r), ∃ b : Block (width r),
            (schedule r)[t.val]? = some b ∧ designInjective b (p t.castSucc) ∧
            uniqueMinimizer (inputTensor w) b (p t.castSucc) (p t.succ) ∧
            residual (inputTensor w) (p t.succ) < residual (inputTensor w) (p t.castSucc) := by
  obtain ⟨hcost, N, hm, hnull, hgood⟩ := Proof.main_theorem n r hr hn base rho hrho
  refine ⟨?_, N, hm, hnull, ?_⟩
  · intro T s
    rw [execute_bridge]
    exact hcost T s
  · intro w hw s
    obtain ⟨p, hexecute, hlength, hinitial, hzero, hsteps⟩ := hgood w hw s
    refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
    · rw [execute_bridge]
      exact hexecute
    · rw [schedule_bridge]
      change ((Proof.schedule r).map (blockFromProof (k := Proof.width r))).length =
        Proof.solveCount r
      rw [List.length_map]
      exact hlength
    · rw [initial_bridge]
      exact hinitial
    · change residual (Proof.inputTensor w) (p (Fin.last (Proof.solveCount r))) = 0
      rw [residual_bridge]
      exact hzero
    · intro t
      obtain ⟨b, hb, hd, hu, hs⟩ := hsteps t
      refine ⟨blockFromProof b, ?_, (design_bridge b _).mpr hd,
        (unique_bridge _ b _ _).mpr hu, ?_⟩
      · rw [schedule_bridge]
        change ((Proof.schedule r).map (blockFromProof (k := Proof.width r)))[t.val]? =
          some (blockFromProof b)
        rw [List.getElem?_map, hb]
        rfl
      · let tt : Fin (Proof.solveCount r) := t
        change residual (Proof.inputTensor w) (p tt.succ) <
          residual (Proof.inputTensor w) (p tt.castSucc)
        rw [residual_bridge, residual_bridge]
        exact hs

end Result
