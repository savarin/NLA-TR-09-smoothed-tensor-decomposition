/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.CountedEvaluations
public import Proof.SolveCount

/-!
# Operation count

Section 7: upper bounds refer to the actual accumulated StateM counter and include failures.
-/

@[expose] public section

noncomputable section

namespace Proof

/-- A budget bounds the increase of the actual counter from every starting counter. -/
def CostLe {α : Type} (f : Work α) (budget : ℕ) : Prop :=
  ∀ c, (f.run c).2 ≤ c + budget

theorem costLe_mono {α : Type} {f : Work α} {a b : ℕ}
    (hf : CostLe f a) (hab : a ≤ b) : CostLe f b := by
  intro c
  exact (hf c).trans (Nat.add_le_add_left hab c)

theorem costLe_pure {α : Type} (v : α) : CostLe (pure v : Work α) 0 := by
  intro c
  exact le_rfl

theorem costLe_bind {α β : Type} {f : Work α} {g : α → Work β} {a b : ℕ}
    (hf : CostLe f a) (hg : ∀ v, CostLe (g v) b) : CostLe (f >>= g) (a + b) := by
  intro c
  rw [work_bind_run]
  exact (hg _ _).trans (by simpa [Nat.add_assoc] using Nat.add_le_add_right (hf c) b)

/-- A continuation bound need only hold on results actually returned by the first computation. -/
theorem costLe_bind_result {α β : Type} {f : Work α} {g : α → Work β} {a b : ℕ}
    (hf : CostLe f a) (hg : ∀ c, CostLe (g (f.run c).1) b) :
    CostLe (f >>= g) (a + b) := by
  intro c
  rw [work_bind_run]
  exact (hg c _).trans (by simpa [Nat.add_assoc] using Nat.add_le_add_right (hf c) b)

theorem costLe_map {α β : Type} {f : Work α} (g : α → β) {a : ℕ}
    (hf : CostLe f a) : CostLe (g <$> f) a := by
  intro c
  rw [work_map_run]
  exact hf c

theorem costLe_ite {α : Type} (p : Prop) [Decidable p] {f g : Work α} {a : ℕ}
    (hf : CostLe f a) (hg : CostLe g a) : CostLe (if p then f else g) a := by
  split_ifs <;> assumption

theorem costLe_mapM {α β : Type} (f : α → Work β) (xs : List α) (w : α → ℕ)
    (hf : ∀ a ∈ xs, CostLe (f a) (w a)) : CostLe (xs.mapM f) (xs.map w).sum := by
  induction xs with
  | nil => exact costLe_pure []
  | cons x xs ih =>
      rw [List.mapM_cons]
      have hx := hf x (by simp)
      have ht := ih (fun a ha => hf a (by simp [ha]))
      simpa only [List.map_cons, List.sum_cons, Nat.add_zero] using
        costLe_bind hx (fun b => costLe_bind ht (fun bs => costLe_pure (b :: bs)))

theorem costLe_mapM_const {α β : Type} (f : α → Work β) (xs : List α) (w : ℕ)
    (hf : ∀ a ∈ xs, CostLe (f a) w) : CostLe (xs.mapM f) (xs.length * w) := by
  simpa [List.sum_replicate, Nat.mul_comm] using costLe_mapM f xs (fun _ => w) hf

theorem costLe_cAdd {R : Type} [Add R] (x y : R) : CostLe (cAdd x y) 1 := by
  intro c; rw [cAdd_run]

theorem costLe_cSub {R : Type} [Sub R] (x y : R) : CostLe (cSub x y) 1 := by
  intro c; rw [cSub_run]

theorem costLe_cMul {R : Type} [Mul R] (x y : R) : CostLe (cMul x y) 1 := by
  intro c; rw [cMul_run]

theorem costLe_cDiv {R : Type} [Div R] (x y : R) : CostLe (cDiv x y) 1 := by
  intro c; rw [cDiv_run]

theorem costLe_cEqZero {R : Type} [Zero R] [DecidableEq R] (x : R) :
    CostLe (cEqZero x) 1 := by
  intro c; rw [cEqZero_run]

theorem costLe_cLt {R : Type} [LinearOrder R] (x y : R) : CostLe (cLt x y) 1 := by
  intro c; rw [cLt_run]

theorem costLe_sum {R : Type} [AddMonoid R] (xs : List R) :
    CostLe (sumCosted xs) xs.length := by
  intro c; rw [sumCosted_run]

theorem costLe_dot {R : Type} [Semiring R] (xs ys : List R) :
    CostLe (dotCosted xs ys) (2 * xs.length) := by
  intro c; rw [dotCosted_run]

theorem selectedCoordinates_length (n : ℕ) {k : ℕ} (b : Block k) :
    (selectedCoordinates n b).length =
      n * ((List.finRange k).filter (fun l => l ∈ b.columns)).length := by
  simp [selectedCoordinates, List.length_flatMap, List.sum_replicate]

theorem selectedCoordinates_length_le (n : ℕ) {k : ℕ} (b : Block k) :
    (selectedCoordinates n b).length ≤ n * k := by
  rw [selectedCoordinates_length]
  apply Nat.mul_le_mul_left n
  simpa using List.length_filter_le (fun l : Fin k => l ∈ b.columns) (List.finRange k)

theorem costLe_initialEntry {n : ℕ} (r : ℕ) (s : Signs r) (m : Fin 3)
    (i : Fin n) (l : Fin (width r)) : CostLe (initialEntryCosted r s m i l) 2 := by
  unfold initialEntryCosted
  split_ifs <;> first
    | exact costLe_mono (costLe_pure _) (by omega)
    | exact costLe_mono (costLe_cAdd _ _) (by omega)
    | exact costLe_bind (costLe_cMul _ _) (fun _ => costLe_cAdd _ _)

theorem costLe_initialize {n : ℕ} (r : ℕ) (s : Signs r) :
    CostLe (initializeCosted (n := n) r s) (6 * n * width r) := by
  have he : ∀ (m : Fin 3) (i : Fin n),
      CostLe ((List.finRange (width r)).mapM (initialEntryCosted r s m i)) (width r * 2) := by
    intro m i
    simpa only [List.length_finRange] using
      costLe_mapM_const _ (List.finRange (width r)) 2 (fun l _ => costLe_initialEntry r s m i l)
  have hi : ∀ (m : Fin 3), CostLe ((List.finRange n).mapM fun i =>
      (List.finRange (width r)).mapM (initialEntryCosted r s m i)) (n * (width r * 2)) := by
    intro m
    simpa only [List.length_finRange] using
      costLe_mapM_const _ (List.finRange n) (width r * 2) (fun i _ => he m i)
  have ha : CostLe ((List.finRange 3).mapM fun m => (List.finRange n).mapM fun i =>
      (List.finRange (width r)).mapM (initialEntryCosted r s m i))
      (3 * (n * (width r * 2))) := by
    simpa only [List.length_finRange] using
      costLe_mapM_const _ (List.finRange 3) (n * (width r * 2)) (fun m _ => hi m)
  unfold initializeCosted
  refine costLe_mono (costLe_bind ha (fun _ => costLe_pure _)) ?_
  nlinarith

theorem costLe_error {n k : ℕ} (T : Tensor n) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) : CostLe (errorCosted T p a) (3 * k + 1) := by
  intro c; rw [errorCosted_run]

theorem costLe_residual {n k : ℕ} (T : Tensor n) (p : Factors n k) :
    CostLe (residualCosted T p) (n ^ 3 * (3 * k + 3)) := by
  intro c; rw [residualCosted_run]

theorem costLe_designEntry {n k : ℕ} (b : Block k) (p : Factors n k)
    (a : Fin n × Fin n × Fin n) (v : Fin n × Fin k) :
    CostLe (designEntryCosted b p a v) 1 := by
  unfold designEntryCosted
  split_ifs <;> first
    | exact costLe_cMul _ _
    | exact costLe_mono (costLe_pure _) (by omega)

theorem costLe_findPivot {R : Type} [Zero R] [DecidableEq R]
    (A : List (List R)) (j : ℕ) (is : List ℕ) : CostLe (findPivot A j is) is.length := by
  induction is with
  | nil => exact costLe_pure none
  | cons i is ih =>
      unfold findPivot
      have h : ∀ z : Bool, CostLe (if z then findPivot A j is else pure (some i))
          is.length := by
        intro z
        cases z
        · exact costLe_mono (costLe_pure _) (by omega)
        · exact ih
      simpa only [List.length_cons, Nat.add_comm] using
        costLe_bind (costLe_cEqZero _) h

/-- A uniform elimination budget also covers malformed stored rows and early pivot failures. -/
theorem costLe_gaussJordan {R : Type} [Field R] [DecidableEq R]
    (d : ℕ) (js : List ℕ) (A : List (List R)) :
    CostLe (gaussJordan d js A) (js.length * (3 * (d + 1) ^ 2)) := by
  induction js generalizing A with
  | nil =>
      simpa only [gaussJordan, List.length_nil, Nat.zero_mul] using
        costLe_pure (some (A.map (fun row => row[d]?.getD 0)))
  | cons j js ih =>
      unfold gaussJordan
      have hp : CostLe (findPivot A j (List.range' j (d - j))) d := by
        apply costLe_mono (costLe_findPivot _ _ _)
        simp
      refine costLe_mono (costLe_bind hp
        (b := (d + 1) + (d * (2 * (d + 1)) + js.length * (3 * (d + 1) ^ 2))) ?_) ?_
      · intro pivot
        cases pivot with
        | none => exact costLe_mono (costLe_pure _) (by omega)
        | some i =>
            dsimp only
            apply costLe_bind (a := d + 1)
            · simpa only [List.length_range, Nat.mul_one] using
                costLe_mapM_const _ (List.range (d + 1)) 1 (fun _ _ => costLe_cDiv _ _)
            · intro scaled
              apply costLe_bind (a := d * (2 * (d + 1)))
              · simpa only [List.length_range] using
                  costLe_mapM_const _ (List.range d) (2 * (d + 1)) (by
                    intro a _
                    split_ifs
                    · exact costLe_mono (costLe_pure _) (by omega)
                    · simpa only [List.length_range, Nat.mul_comm] using
                        costLe_mapM_const _ (List.range (d + 1)) 2
                          (fun _ _ => costLe_bind (costLe_cMul _ _)
                            (fun _ => costLe_cSub _ _)))
              · intro next
                exact ih next
      · simp only [List.length_cons]
        nlinarith

theorem costLe_gaussJordan_full {R : Type} [Field R] [DecidableEq R]
    (d : ℕ) (A : List (List R)) :
    CostLe (gaussJordan d (List.range d) A) (3 * (d + 1) ^ 3) := by
  apply costLe_mono (costLe_gaussJordan d (List.range d) A)
  simp only [List.length_range]
  nlinarith

theorem costLe_applyIncrements {n k : ℕ} (m : Fin 3)
    (coords : List (Fin n × Fin k)) (delta : List ℝ) (p : Factors n k) :
    CostLe (applyIncrements m coords delta p) coords.length := by
  induction coords generalizing delta p with
  | nil => exact costLe_pure p
  | cons v vs ih =>
      unfold applyIncrements
      simpa only [List.length_cons, Nat.add_comm] using
        costLe_bind (costLe_cAdd _ _) (fun value => ih delta.tail (store p m v.1 v.2 value))

/-- The normal-equation fragment of `blockUpdate`, factored only to state its bound. -/
def normalProgram {R : Type} [Semiring R] (columns : List (List R)) (errors : List R) :
    Work (List (List R)) :=
  columns.mapM fun col => do
    let gramRow ← columns.mapM (dotCosted col)
    let rhs ← dotCosted col errors
    pure (gramRow ++ [rhs])

theorem costLe_normalProgram {R : Type} [Semiring R]
    (columns : List (List R)) (errors : List R) (m : ℕ)
    (hlen : ∀ col ∈ columns, col.length = m) :
    CostLe (normalProgram columns errors) (2 * m * (columns.length ^ 2 + columns.length)) := by
  unfold normalProgram
  refine costLe_mono (costLe_mapM_const _ columns (columns.length * (2 * m) + 2 * m) ?_) ?_
  · intro col hcol
    have hd : ∀ v : List R, CostLe (dotCosted col v) (2 * m) := by
      intro v
      simpa only [hlen col hcol] using costLe_dot col v
    have hg : CostLe (columns.mapM (dotCosted col)) (columns.length * (2 * m)) :=
      costLe_mapM_const _ columns (2 * m) (fun v _ => hd v)
    apply costLe_bind hg
    intro gram
    exact costLe_bind (hd errors) (fun rhs => costLe_pure (gram ++ [rhs]))
  · nlinarith

/-- A dense scalar-coordinate budget for one actual block attempt. -/
def blockBudget (n k d : ℕ) : ℕ :=
  n ^ 3 * (3 * k + 1) + n ^ 3 * d + 2 * n ^ 3 * (d ^ 2 + d) +
    3 * (d + 1) ^ 3 + d

theorem costLe_blockUpdate {n k : ℕ} (T : Tensor n) (b : Block k) (p : Factors n k) :
    CostLe (blockUpdate T b p) (blockBudget n k (selectedCoordinates n b).length) := by
  let coords := selectedCoordinates n b
  let d := coords.length
  let rows := observations n
  have he : CostLe (rows.mapM (errorCosted T p)) (n ^ 3 * (3 * k + 1)) := by
    simpa only [rows, observations_length] using
      costLe_mapM_const _ rows (3 * k + 1) (fun a _ => costLe_error T p a)
  have hd : CostLe (rows.mapM fun a => coords.mapM (designEntryCosted b p a))
      (n ^ 3 * d) := by
    simpa only [rows, observations_length] using
      costLe_mapM_const _ rows d (by
        intro a _
        simpa only [Nat.mul_one] using costLe_mapM_const _ coords 1
          (fun v _ => costLe_designEntry b p a v))
  have hn : ∀ (design : List (List ℝ)) (errors : List ℝ), design.length = n ^ 3 →
      CostLe (normalProgram
        ((List.range d).map fun j => design.map fun row => row[j]?.getD 0) errors)
        (2 * n ^ 3 * (d ^ 2 + d)) := by
    intro design errors hlen
    simpa only [List.length_map, List.length_range] using
      costLe_normalProgram
        ((List.range d).map fun j => design.map fun row => row[j]?.getD 0) errors (n ^ 3)
        (by
          intro col hcol
          rcases List.mem_map.mp hcol with ⟨j, _, rfl⟩
          simpa only [List.length_map] using hlen)
  unfold blockUpdate
  change CostLe (rows.mapM (errorCosted T p) >>= fun errors =>
    (rows.mapM fun a => coords.mapM (designEntryCosted b p a)) >>= fun design =>
    normalProgram ((List.range d).map fun j => design.map fun row => row[j]?.getD 0) errors >>=
      fun normal => gaussJordan d (List.range d) normal >>= fun answer =>
        match answer with
        | none => pure none
        | some delta => do return some (← applyIncrements b.mode coords delta p)) _
  refine costLe_mono (costLe_bind he
    (b := n ^ 3 * d + (2 * n ^ 3 * (d ^ 2 + d) + (3 * (d + 1) ^ 3 + d))) ?_) ?_
  · intro errors
    apply costLe_bind_result hd
    intro c
    have hl : (((rows.mapM fun a => coords.mapM (designEntryCosted b p a)).run c).1).length =
        n ^ 3 := by rw [mapM_length]; exact observations_length n
    apply costLe_bind (hn _ errors hl)
    intro normal
    apply costLe_bind (costLe_gaussJordan_full d normal)
    intro answer
    cases answer with
    | none => exact costLe_mono (costLe_pure _) (Nat.zero_le d)
    | some delta =>
        exact costLe_bind (costLe_applyIncrements b.mode coords delta p)
          (fun q => costLe_pure (some q))
  · dsimp only [blockBudget, d, coords]
    omega

theorem blockBudget_mono (n : ℕ) {k l d e : ℕ} (hk : k ≤ l) (hd : d ≤ e) :
    blockBudget n k d ≤ blockBudget n l e := by
  unfold blockBudget
  gcongr

theorem costLe_blockUpdate_uniform {n k : ℕ} (T : Tensor n) (b : Block k)
    (p : Factors n k) : CostLe (blockUpdate T b p) (blockBudget n k (n * k)) := by
  exact costLe_mono (costLe_blockUpdate T b p)
    (blockBudget_mono n le_rfl (selectedCoordinates_length_le n b))

/-- An attempt includes both objective evaluations and both residual/improvement guards. -/
def attemptBudget (n k : ℕ) : ℕ :=
  2 * (n ^ 3 * (3 * k + 3)) + blockBudget n k (n * k) + 2

/-- The whole guarded runner is bounded on every tensor and every block list, including failures. -/
theorem costLe_run {n k : ℕ} (T : Tensor n) (bs : List (Block k)) (p : Factors n k) :
    CostLe (run T bs p) (bs.length * attemptBudget n k + n ^ 3 * (3 * k + 3) + 1) := by
  let R := n ^ 3 * (3 * k + 3)
  let B := blockBudget n k (n * k)
  let A := attemptBudget n k
  change CostLe (run T bs p) (bs.length * A + R + 1)
  induction bs generalizing p with
  | nil =>
      unfold run
      have hg : ∀ z : Bool, CostLe (if z then pure (some [p]) else pure none) 0 := by
        intro z; cases z <;> exact costLe_pure _
      simpa only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero] using
        costLe_bind (costLe_residual T p) (fun loss => costLe_bind (costLe_cEqZero loss) hg)
  | cons b bs ih =>
      unfold run
      let tailCost := bs.length * A + R + 1
      refine costLe_mono (costLe_bind (costLe_residual T p)
        (b := 1 + (B + (R + (1 + tailCost)))) ?_) ?_
      · intro loss
        apply costLe_bind (costLe_cEqZero loss)
        intro stop
        cases stop with
        | true => exact costLe_mono (costLe_pure _) (by omega)
        | false =>
            apply costLe_bind (costLe_blockUpdate_uniform T b p)
            intro answer
            cases answer with
            | none => exact costLe_mono (costLe_pure _) (by omega)
            | some q =>
                apply costLe_bind (costLe_residual T q)
                intro nextLoss
                apply costLe_bind (costLe_cLt nextLoss loss)
                intro improves
                cases improves with
                | false => exact costLe_mono (costLe_pure _) (by omega)
                | true =>
                    exact costLe_bind (a := tailCost) (b := 0) (ih q)
                      (fun result => costLe_pure (result.map (p :: ·)))
      · dsimp only [tailCost, A, attemptBudget, R, B]
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega

/-- A bound on the actual complete execution before polynomial simplification. -/
theorem execute_cost_raw {n : ℕ} (r : ℕ) (T : Tensor n) (s : Signs r) :
    (execute r T s).2 ≤ 6 * n * width r +
      ((schedule r).length * attemptBudget n (width r) + n ^ 3 * (3 * width r + 3) + 1) := by
  simpa only [execute, Nat.zero_add] using
    (costLe_bind (costLe_initialize r s) (fun p => costLe_run T (schedule r) p)) 0

/-- The explicit loose polynomial dominates the full scalar-coordinate ledger at every size. -/
theorem arithmetic_polynomial_bound (n r : ℕ) :
    6 * n * (11 * r) +
      (66 * r) * (2 * (n ^ 3 * (3 * (11 * r) + 3)) +
        blockBudget n (11 * r) (n * (11 * r)) + 2) +
      n ^ 3 * (3 * (11 * r) + 3) + 1 ≤ arithmeticBound n r := by
  unfold arithmeticBound blockBudget
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- The frozen theorem's arithmetic-cost conjunct, for every input and every sign string. -/
theorem execute_cost_le (n r : ℕ) (hr : 1 ≤ r) (T : Tensor n) (s : Signs r) :
    (execute r T s).2 ≤ arithmeticBound n r := by
  have hw := width_le r hr
  have hs : (schedule r).length ≤ 66 * r := by
    rw [schedule_length r hr]
    exact solveCount_le r hr
  refine (execute_cost_raw r T s).trans ?_
  calc
    6 * n * width r +
        ((schedule r).length * attemptBudget n (width r) + n ^ 3 * (3 * width r + 3) + 1) ≤
      6 * n * (11 * r) +
        (66 * r) * (2 * (n ^ 3 * (3 * (11 * r) + 3)) +
          blockBudget n (11 * r) (n * (11 * r)) + 2) +
        n ^ 3 * (3 * (11 * r) + 3) + 1 := by
          unfold attemptBudget blockBudget
          simp only [Nat.add_assoc]
          gcongr
    _ ≤ arithmeticBound n r := arithmetic_polynomial_bound n r

end Proof
