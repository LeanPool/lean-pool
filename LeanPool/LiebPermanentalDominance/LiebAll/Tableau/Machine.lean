/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Box
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Leading

/-!
# Interval recurrence for signed characters

The state consists of the length of the marked cycle **minus one**, a list
of other cycle lengths, and a polynomial degree. Both components of a state
value are needed, the full interval and the interval after cancellation.
-/

public section

namespace Lieb.Tableau

namespace Machine

/-- The order range and initial moment enclosures supplied to the character recurrence. -/
structure Input where
  /-- The least order for which the moment enclosures are valid. -/
  lo : ℕ
  /-- The greatest order for which the moment enclosures are valid. -/
  hi : ℕ
  /-- The signed fixed-point interval for each initial moment. -/
  moments : ℕ → Box

/-- The two interval entries indexed by residual cycle size, cycle lengths and moment degree. -/
abbrev Table := ℕ → List ℕ → ℕ → Box × Box

variable (u : Input) (v : Table)

/-- Collect terms merging the marked block with each unmarked block.
For a newly marked singleton the unmarked blocks are marked in turn
without changing their lengths. -/
@[expose] def joins (r : ℕ) (q : List ℕ) (d : ℕ) : Box :=
  Box.sum q.length fun j =>
    let m := q[j]?.getD 0
    Box.times m (v (r + m - 1) (q.eraseIdx j) d).1

/-- Terms cutting the marked block in two. The single-label end cut
has already been absorbed into the leading term. -/
@[expose] def cuts (r : ℕ) (q : List ℕ) (d : ℕ) : Box :=
  Box.sum r fun j => (v j ((r-j+1) :: q) d).1

/-- The fixed-point contribution of a cycle type, using the initial moment for the empty type. -/
@[expose] def fixed (q : List ℕ) (d : ℕ) : Box :=
  match q with
  | [] => u.moments d
  | m :: t =>
    let init := (v (m-1) t 0).1
    if d = 0 then init.add (Box.divide u.lo u.hi (Box.times q.sum init).neg)
    else ((u.moments d).product init).add (Box.divide u.lo u.hi (joins v 0 q d).neg)

/-- The leading recurrence contribution at a specified residual size and moment degree. -/
@[expose] def leading (r : ℕ) (q : List ℕ) (d : ℕ) : Box :=
  match r with
  | 0 => fixed u v q d
  | 1 => (v 0 q (d+1)).2.add (Box.divide u.lo u.hi (joins v 1 q d).neg)
  | m+2 =>
    let weight := Box.times (m+1+q.sum) (v m q d).1
    ((v (m+1) q (d+1)).2.sub (cuts v m q d)).add
      (Box.divide u.lo u.hi (weight.sub (joins v (m+2) q d)))

/-- Combines the recurrence contributions for the next pair of interval entries. -/
@[expose] def step : Table := fun r q d =>
  let a := leading u v r q d
  let b := match r, d with
    | m+1, k+1 => a.add (v m q k).1
    | _, _ => a
  (b, a)

variable {n H : ℕ} {p : Nat.Partition n} {z : ℂ}

/-- The initial enclosures needed for the recurrence. -/
structure Admissible (u : Input) (p : Nat.Partition n) (z : ℂ) (H : ℕ) : Prop where
  pos : 0 < u.lo
  lower : u.lo ≤ n
  upper : n ≤ u.hi
  norm : n * z^2 = 1
  moment : ∀ i d, d ≤ H → (u.moments d).Contains (markedTrace p z i (starPoly d) 1)

/-- The ordered size list of the cycle blocks. -/
@[expose] def lengths (cs : List (List (Fin n))) := cs.map List.length

theorem lengths_sum (cs : List (List (Fin n))) : (lengths cs).sum = cs.flatten.length :=
  List.length_flatten.symm

/-- Whether every listed cycle block has at least two vertices. -/
@[expose] def Blocks (cs : List (List (Fin n))) : Prop := ∀ a ∈ cs, 2 ≤ a.length

theorem Blocks.ne {cs : List (List (Fin n))} (hb : Blocks cs) (j : Fin cs.length) :
    cs[j] ≠ [] := by
  have h := hb cs[j] (List.getElem_mem _)
  intro he
  simp [he] at h

theorem Blocks.erase {cs : List (List (Fin n))} (hb : Blocks cs) (j : ℕ) :
    Blocks (cs.eraseIdx j) := fun _ h => hb _ (List.mem_of_mem_eraseIdx h)

/-- The assertion that the indexed table intervals contain the relevant character statistics. -/
@[expose] def Encloses (p : Nat.Partition n) (z : ℂ) (v : Table)
    (i : Fin n) (xs : List (Fin n)) (cs : List (List (Fin n))) (d : ℕ) : Prop :=
  (v xs.length (lengths cs) d).1.Contains (markedY p z i (starPoly d) xs cs) ∧
  (v xs.length (lengths cs) d).2.Contains (leadingY p z i d xs cs)

/-- The order parameter counts all labels except the marked one. -/
@[expose] def Sound (p : Nat.Partition n) (z : ℂ) (H t : ℕ) (v : Table) : Prop :=
  ∀ (i : Fin n) (xs : List (Fin n)) (cs : List (List (Fin n))) (d : ℕ),
    ((i :: xs) ++ cs.flatten).Nodup → Blocks cs →
    xs.length + cs.flatten.length + d < H →
    xs.length + cs.flatten.length < t → Encloses p z v i xs cs d

theorem cycles_perm {cs bs : List (List (Fin n))} (h : cs.Perm bs)
    (hc : cs.flatten.Nodup) : cycles cs = cycles bs := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    rw [List.flatten_cons, List.nodup_append'] at hc
    rw [cycles_cons, cycles_cons, ih hc.2.1]
  | swap a b l =>
    rw [List.flatten_cons, List.flatten_cons, List.nodup_append'] at hc
    have hd : b.Disjoint a := fun _ hx hy => hc.2.2 hx (List.mem_append_left _ hy)
    rw [cycles_cons, cycles_cons, cycles_cons a, cycles_cons, ← mul_assoc,
      (commute_formPerm hd).eq, mul_assoc]
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hc).trans (ih₂ (h₁.flatten.nodup hc))

theorem markedY_perm {cs bs : List (List (Fin n))} (h : cs.Perm bs)
    (hc : cs.flatten.Nodup) (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (Q : Polynomial ℂ) (xs : List (Fin n)) : markedY p z i Q xs cs = markedY p z i Q xs bs := by
  simp only [markedY, List.length_append, h.flatten.length_eq, h.length_eq, cycleTrace,
    cycles_perm h hc]

/-- Indexes the interval table by the nondecreasing list of cycle lengths. -/
@[expose] def sorted (v : Table) : Table := fun r q d => v r q.mergeSort d

theorem Sound.sorted {t : ℕ} {v : Table} (hv : Sound p z H t v) :
    Sound p z H t (sorted v) := by
  intro i xs cs d h hb hd ht
  let bs := cs.mergeSort (fun a b => a.length ≤ b.length)
  have e : cs.Perm bs := (List.mergeSort_perm _ _).symm
  have eq : lengths bs = (lengths cs).mergeSort := List.map_mergeSort (fun _ _ _ _ => rfl)
  have hc := (List.nodup_append'.mp h).2.1
  have hv' := hv i xs bs d ((e.flatten.append_left _).nodup h)
    (fun _ ha => hb _ (e.mem_iff.mpr ha)) (by rwa [← e.flatten.length_eq])
    (by rwa [← e.flatten.length_eq])
  unfold Encloses at hv' ⊢
  simpa only [Machine.sorted, eq, leadingY, markedY_perm e hc] using hv'

end Machine

end Lieb.Tableau
