/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Wide
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Evaluate

/-!
# Natural-number implementation of the signed recurrence

The computation below is the same recurrence as `Machine.run`. It uses a
common offset for both endpoints, so that almost all operations reduce
directly to natural-number arithmetic.
-/

public section

namespace Lieb.Tableau
namespace Machine.Wide

/-- The pair of translated interval entries indexed by a recurrence state. -/
abbrev T := ℕ → List ℕ → ℕ → Wide × Wide
variable (u : Input) (v : T)

/-- The interval sum of terms that join a chosen cycle to the residual block. -/
@[expose] def wideJoins (r : ℕ) (q : List ℕ) (d : ℕ) : Wide :=
  sum q.length fun j =>
    let m := q[j]?.getD 0
    times m (v (r + m - 1) (q.eraseIdx j) d).1

/-- The interval sum of terms that split the residual block. -/
@[expose] def wideCuts (r : ℕ) (q : List ℕ) (d : ℕ) : Wide :=
  sum r fun j => (v j ((r-j+1) :: q) d).1

/-- The translated fixed-point term at a given cycle type and moment degree. -/
@[expose] def fixedAt (q : List ℕ) (d : ℕ) : Wide :=
  match q with
  | [] => embed (u.moments d)
  | m :: t =>
    let init := (v (m-1) t 0).1
    if d = 0 then add init (divide (neg (times q.sum init)) u.lo u.hi)
    else add (embed ((u.moments d).product (decode init))) (divide (neg
      (wideJoins v 0 q d)) u.lo u.hi)

/-- The leading cut-and-join term using translated intervals. -/
@[expose] def lead (r : ℕ) (q : List ℕ) (d : ℕ) : Wide :=
  match r with
  | 0 => fixedAt u v q d
  | 1 => add (v 0 q (d+1)).2 (divide (neg (wideJoins v 1 q d)) u.lo u.hi)
  | m+2 =>
    let weight := times (m+1+q.sum) (v m q d).1
    add (sub (v (m+1) q (d+1)).2 (wideCuts v m q d))
      (divide (sub weight (wideJoins v (m+2) q d)) u.lo u.hi)

/-- Computes one pair of interval entries in the translated recurrence. -/
@[expose] def next (r : ℕ) (q : List ℕ) (d : ℕ) : Wide × Wide :=
  let a := lead u v r q d
  let b := match r, d with
    | m+1, k+1 => add a (v m q k).1
    | _, _ => a
  (b, a)

/-- Evaluates table indices and sorts the cycle lengths for the translated recurrence. -/
@[expose] def canonicalWide (v : T) : T := fun r q d =>
  withNat r fun i => withNat d fun j => withList (q.insertionSort (· ≤ ·)) fun a => v i a j

/-- Retains the established entries and evaluates the next support layer. -/
@[expose] def grow (u : Input) (t : ℕ) (v : T) : T := fun r q d =>
  if r + q.sum < t then v r q d else next u v r q d

/-- Iterates the translated recurrence from the exact zero table. -/
@[expose] def loop (u : Input) : ℕ → T
  | 0 => fun _ _ _ => (zero, zero)
  | t+1 => canonicalWide (grow u t (loop u t))

/-- Decodes each pair of translated intervals into the signed interval table. -/
@[expose] def read (v : T) : Table := fun r q d => (decode (v r q d).1, decode (v r q d).2)

theorem read_joins (r : ℕ) (q : List ℕ) (d : ℕ) :
    decode (wideJoins v r q d) = joins (read v) r q d := by
  simp only [wideJoins, joins, decode_sum, decode_times, read]

theorem read_cuts (r : ℕ) (q : List ℕ) (d : ℕ) :
    decode (wideCuts v r q d) = cuts (read v) r q d := by
  simp only [wideCuts, cuts, decode_sum, read]

variable (hl : 0 < u.lo) (hh : 0 < u.hi)

include hl hh

theorem read_fixed (q : List ℕ) (d : ℕ) :
    decode (fixedAt u v q d) = fixed u (read v) q d := by
  cases q with
  | nil => exact decode_embed _
  | cons m q =>
    simp only [fixedAt, fixed, read]
    split <;> simp only [decode_add, decode_divide _ _ _ hl hh, decode_neg, decode_times,
      decode_embed, read_joins]

theorem read_lead (r : ℕ) (q : List ℕ) (d : ℕ) :
    decode (lead u v r q d) = leading u (read v) r q d := by
  match r with
  | 0 => exact read_fixed u v hl hh q d
  | 1 =>
    rw [lead, leading, decode_add, decode_divide _ _ _ hl hh, decode_neg, read_joins]
    rfl
  | r+2 =>
    simp only [lead, leading, decode_add, decode_divide _ _ _ hl hh, decode_sub, read_joins,
      decode_times, read_cuts, read]

theorem read_next (r : ℕ) (q : List ℕ) (d : ℕ) :
    (decode (next u v r q d).1, decode (next u v r q d).2) = step u (read v) r q d := by
  cases r <;> cases d <;>
    simp only [next, step, decode_add, read_lead u v hl hh, read]

theorem read_grow (t : ℕ) : read (grow u t v) = extend u t (read v) := by
  funext r q d
  simp only [read, grow, extend]
  split
  · rfl
  · exact read_next u v hl hh r q d

omit hl hh in
theorem read_canonical : read (canonicalWide v) = canonical (read v) := by
  funext r q d
  unfold canonicalWide canonical read
  simp only [withNat, withList_eq]

theorem read_loop (t : ℕ) : read (loop u t) = run u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [loop, run, read_canonical, read_grow _ _ hl hh, ih]

end Machine.Wide

end Lieb.Tableau
