/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dean, Haley Havard, Elizabeth
   Hawkins, Patch Heard, Andrew Lott, Alex Rice, "Notes and computations on forbidden
   differences", arXiv:2508.03650, https://arxiv.org/abs/2508.03650. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See the Lean Pool project card for the upstream source.
-/

public import LeanPool.ForbiddenDifferences.NatCertificate
public import LeanPool.ForbiddenDifferences.TableCertDefs

/-!
# Balanced-Tree Neighborhood Clearing for Halved Shifted-Prime Certificates

Provides a shallow binary-tree equivalent `checkPm1HalfCert` of `checkNatCert` for
`pm1HalfDiffs250` and `pm1HalfMask250` so that deep branch-and-bound certificate chunks evaluate
via `decide` well within Lean's default kernel recursion limit.
-/

public section

namespace ForbiddenDifferences

/-- Binary tree of difference offsets used to evaluate neighborhood bit clearing with logarithmic
kernel recursion depth. -/
inductive DiffTree where
  | leaf (d : Nat)
  | node (l r : DiffTree)

/-- Pairs adjacent `DiffTree` nodes for balanced tree construction. -/
@[expose] def pairUpDiffTrees : List DiffTree → List DiffTree
  | [] => []
  | [t] => [t]
  | t1 :: t2 :: ts => .node t1 t2 :: pairUpDiffTrees ts

/-- Repeatedly pairs `DiffTree` nodes up to `fuel` rounds to build a balanced binary tree. -/
@[expose] def buildDiffTreeFuel : Nat → List DiffTree → DiffTree
  | _, [] => .leaf 0
  | _, [t] => t
  | 0, t :: _ => t
  | fuel + 1, ts => buildDiffTreeFuel fuel (pairUpDiffTrees ts)

/-- Balanced binary tree over `pm1HalfDiffs250` for shallow kernel reduction. -/
@[expose] def pm1HalfTree : DiffTree :=
  buildDiffTreeFuel 10 (pm1HalfDiffs250.map .leaf)

/-- Sums `2 ^ x` over distinct neighborhood bits `x` of `v` that are currently set in `m`,
recursing structurally along a `DiffTree`. -/
@[expose] def sumClearedTree (N v m : Nat) : DiffTree → Nat
  | .leaf d =>
    if d == 0 then 0
    else
      (if v + d < N && natBit m (v + d) then 2 ^ (v + d) else 0) +
      (if d ≤ v && natBit m (v - d) then 2 ^ (v - d) else 0)
  | .node l r => sumClearedTree N v m l + sumClearedTree N v m r

/-- Clears all `pm1HalfDiffs250` neighbors of `v` from bitmask `m` using `sumClearedTree`. -/
@[expose] def clearPm1HalfAdj (N v m : Nat) : Nat :=
  m - sumClearedTree N v m pm1HalfTree

/-- Shallow-recursion equivalent of `checkNatCert N pm1HalfDiffs250 pm1HalfMask250 cand bound`. -/
@[expose] def checkPm1HalfCert (N cand bound : Nat) : NatCert → Bool
  | .leaf [] => cand == 0
  | .leaf (c :: cs) => if cand == 0 then true else checkLeafList N pm1HalfMask250 bound cand c cs
  | .branch v inc exc =>
    if cand == 0 then true
    else if v < N && 1 ≤ bound then
      let candExc := clearNatBit cand v
      let candInc := clearPm1HalfAdj N v candExc
      checkPm1HalfCert N candInc (bound - 1) inc &&
      checkPm1HalfCert N candExc bound exc
    else false

private def diffTreeList : DiffTree → List Nat
  | .leaf d => [d]
  | .node l r => diffTreeList l ++ diffTreeList r

private lemma diffTreeList_pm1HalfTree : diffTreeList pm1HalfTree = pm1HalfDiffs250 := by
  decide

private lemma pm1HalfDiffs250_pos : pm1HalfDiffs250.all (fun d ↦ decide (0 < d)) = true := by
  decide

private lemma pm1HalfDiffs250_strictInc :
    (pm1HalfDiffs250.zip (pm1HalfDiffs250.drop 1)).all (fun p ↦ decide (p.1 < p.2)) = true := by
  decide

private def adjBits (N v : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds =>
    (if v + d < N then [v + d] else []) ++ (if d ≤ v then [v - d] else []) ++ adjBits N v ds

private lemma clearNatAdj_cons_eq (N v m d : Nat) (ds : List Nat) :
    clearNatAdj N v m (d :: ds) =
      clearNatAdj N v
        (let m1 := if v + d < N then clearNatBit m (v + d) else m
         if d ≤ v then clearNatBit m1 (v - d) else m1) ds :=
  rfl

private lemma clearNatAdj_eq_foldl (N v m : Nat) (ds : List Nat) :
    clearNatAdj N v m ds = (adjBits N v ds).foldl clearNatBit m := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    rw [clearNatAdj_cons_eq, ih]
    simp only [adjBits, List.append_assoc, List.foldl_append]
    congr 1
    by_cases h1 : v + d < N <;> by_cases h2 : d ≤ v <;> simp [h1, h2]

private def sumBits (m : Nat) : List Nat → Nat
  | [] => 0
  | i :: is => (if natBit m i then 2 ^ i else 0) + sumBits m is

private lemma sumBits_append (m : Nat) (l1 l2 : List Nat) :
    sumBits m (l1 ++ l2) = sumBits m l1 + sumBits m l2 := by
  induction l1 with
  | nil => simp [sumBits]
  | cons i is ih => simp [sumBits, ih, Nat.add_assoc]

private lemma sumClearedTree_eq_sumBits (N v m : Nat) (t : DiffTree)
    (hpos : ∀ d ∈ diffTreeList t, 0 < d) :
    sumClearedTree N v m t = sumBits m (adjBits N v (diffTreeList t)) := by
  induction t with
  | leaf d =>
    have hd : 0 < d := hpos d (by simp [diffTreeList])
    have hd0 : (d == 0) = false := beq_false_of_ne hd.ne'
    simp only [sumClearedTree, hd0, Bool.false_eq_true, ↓reduceIte, diffTreeList, adjBits,
      List.append_nil]
    by_cases h1 : v + d < N <;> by_cases h2 : d ≤ v <;>
      simp [h1, h2, sumBits]
  | node l r ihl ihr =>
    simp only [diffTreeList, List.mem_append] at hpos
    have hl := ihl fun d hd ↦ hpos d (Or.inl hd)
    have hr := ihr fun d hd ↦ hpos d (Or.inr hd)
    have hadj : adjBits N v (diffTreeList l ++ diffTreeList r) =
        adjBits N v (diffTreeList l) ++ adjBits N v (diffTreeList r) := by
      induction diffTreeList l with
      | nil => rfl
      | cons d ds ih => simp [adjBits, ih, List.append_assoc]
    rw [sumClearedTree, hl, hr, diffTreeList, hadj, sumBits_append]

private lemma natBit_clearNatBit_ne {m i j : Nat} (hne : j ≠ i) :
    natBit (clearNatBit m i) j = natBit m j := by
  rw [natBit_clearNatBit]
  simp [hne]

private lemma sumBits_clearNatBit_of_not_mem (m i : Nat) {is : List Nat} (hi : i ∉ is) :
    sumBits (clearNatBit m i) is = sumBits m is := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [sumBits, natBit_clearNatBit_ne (Ne.symm hi.1), ih hi.2]

private lemma foldl_clearNatBit_eq_sub_sumBits {L : List Nat} (hnd : L.Nodup) (m : Nat) :
    L.foldl clearNatBit m = m - sumBits m L := by
  induction L generalizing m with
  | nil => simp [sumBits]
  | cons i is ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2 (clearNatBit m i), sumBits_clearNatBit_of_not_mem m i hnd.1,
      clearNatBit_eq_sub, Nat.sub_sub, sumBits]

private lemma nodup_of_strictInc_list : ∀ L : List Nat,
    (L.zip (L.drop 1)).all (fun p ↦ decide (p.1 < p.2)) = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: xs, h => by
    simp only [List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := nodup_of_strictInc_list (b :: xs) h.2
    rw [List.nodup_cons]
    refine ⟨?_, ih⟩
    have hlt_all : ∀ y ∈ b :: xs, a < y := by
      have hchain : ∀ (u : Nat) (ys : List Nat),
          ((u :: ys).zip ys).all (fun p ↦ decide (p.1 < p.2)) = true → ∀ y ∈ ys, u < y := by
        intro u ys hys
        induction ys generalizing u with
        | nil => intro y hy; simp at hy
        | cons z zs ihz =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
            decide_eq_true_eq] at hys
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hyzs
          · exact hys.1
          · exact lt_trans hys.1 (ihz z hys.2 y hyzs)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyxs
      · exact h.1
      · exact lt_trans h.1 (hchain b xs h.2 y hyxs)
    intro ha
    exact (hlt_all a ha).false

private lemma mem_adjBits_exists (N v : Nat) (ds : List Nat) (x : Nat)
    (hx : x ∈ adjBits N v ds) : ∃ d' ∈ ds, x = v + d' ∨ (d' ≤ v ∧ x = v - d') := by
  induction ds with
  | nil => simp [adjBits] at hx
  | cons d' ds' ih =>
    simp only [adjBits, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · split_ifs at h1 with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        exact ⟨d', by simp, Or.inl h1⟩
      · simp at h1
    · split_ifs at h2 with hle
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact ⟨d', by simp, Or.inr ⟨hle, h2⟩⟩
      · simp at h2
    · rcases ih h3 with ⟨d'', hd'', heq⟩
      exact ⟨d'', List.mem_cons_of_mem _ hd'', heq⟩

private lemma adjBits_nodup (N v : Nat) {ds : List Nat}
    (hpos : ∀ d ∈ ds, 0 < d) (hnd : ds.Nodup) : (adjBits N v ds).Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    have hd : 0 < d := hpos d (by simp)
    have ihds := ih (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) hnd.2
    simp only [adjBits, List.append_assoc]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> simp
    · rw [List.nodup_append]
      refine ⟨?_, ihds, ?_⟩
      · split_ifs <;> simp
      · intro x hx y hy hxy
        split_ifs at hx with hle
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx
          rcases mem_adjBits_exists N v ds y hy with ⟨d', hd', heq | ⟨hle', heq⟩⟩
          · have hd'pos : 0 < d' := hpos d' (List.mem_cons_of_mem _ hd')
            omega
          · have : d = d' := by omega
            exact hnd.1 (this ▸ hd')
        · simp at hx
    · intro x hx y hy hxy
      split_ifs at hx with hlt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        simp only [List.mem_append] at hy
        rcases hy with hle | hadj
        · split_ifs at hle with hle'
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hle
            omega
          · simp at hle
        · rcases mem_adjBits_exists N v ds y hadj with ⟨d', hd', heq | ⟨hle', heq⟩⟩
          · have : d = d' := by omega
            exact hnd.1 (this ▸ hd')
          · have hd'pos : 0 < d' := hpos d' (List.mem_cons_of_mem _ hd')
            omega
      · simp at hx

private lemma clearPm1HalfAdj_eq_clearNatAdj (N v m : Nat) :
    clearPm1HalfAdj N v m = clearNatAdj N v m pm1HalfDiffs250 := by
  have hpos : ∀ d ∈ pm1HalfDiffs250, 0 < d := fun d hd ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp pm1HalfDiffs250_pos d hd)
  have hnd : pm1HalfDiffs250.Nodup :=
    nodup_of_strictInc_list pm1HalfDiffs250 pm1HalfDiffs250_strictInc
  have hadj_nd : (adjBits N v pm1HalfDiffs250).Nodup := adjBits_nodup N v hpos hnd
  rw [clearPm1HalfAdj, sumClearedTree_eq_sumBits N v m pm1HalfTree
      (fun d hd ↦ hpos d (diffTreeList_pm1HalfTree ▸ hd)),
    diffTreeList_pm1HalfTree, ← foldl_clearNatBit_eq_sub_sumBits hadj_nd m,
    ← clearNatAdj_eq_foldl]

private lemma checkNatCert_branch_def (N : Nat) (diffs : List Nat) (mask cand bound v : Nat)
    (inc exc : NatCert) :
    checkNatCert N diffs mask cand bound (.branch v inc exc) =
      (if cand == 0 then true
       else if v < N && 1 ≤ bound then
         let candExc := clearNatBit cand v
         let candInc := clearNatAdj N v candExc diffs
         checkNatCert N diffs mask candInc (bound - 1) inc &&
         checkNatCert N diffs mask candExc bound exc
       else false) :=
  rfl

/-- Equivalence between `checkPm1HalfCert` and `checkNatCert N pm1HalfDiffs250 pm1HalfMask250`. -/
theorem checkPm1HalfCert_eq_checkNatCert (N cand bound : Nat) (cert : NatCert) :
    checkPm1HalfCert N cand bound cert =
      checkNatCert N pm1HalfDiffs250 pm1HalfMask250 cand bound cert := by
  induction cert generalizing cand bound with
  | leaf chunks =>
    cases chunks <;> rfl
  | branch v inc exc ihInc ihExc =>
    rw [checkNatCert_branch_def]
    simp only [checkPm1HalfCert]
    split_ifs with h0 hcond
    · rfl
    · rw [clearPm1HalfAdj_eq_clearNatAdj, ihInc, ihExc]
    · rfl

/-- Converts a verified `checkPm1HalfCert` proof into `checkNatCert` for `pm1HalfDiffs250`. -/
theorem checkNatCert_of_checkPm1HalfCert {N cand bound : Nat} {cert : NatCert}
    (h : checkPm1HalfCert N cand bound cert = true) :
    checkNatCert N pm1HalfDiffs250 pm1HalfMask250 cand bound cert = true := by
  rwa [← checkPm1HalfCert_eq_checkNatCert]

end ForbiddenDifferences
