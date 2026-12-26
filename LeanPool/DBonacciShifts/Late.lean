/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.MultiCut

/-!
# Comparing continuations in the same phase

A prefix ends in a phase given by its number of trailing ones. For a positive
shift s, take the first r with cut d r ≥ s. At lengths at least r, two legal
prefixes in the same phase agree after every common suffix. Some pair can be
distinguished at length r − 1.
-/

@[expose] public section

namespace Multinacci.Late

variable {d : ℕ}

/-- After a legal prefix, the final run determines which continuations are legal. -/
theorem domain (p u : List Bool) (x : ℕ) (h : legal d x p = true) :
    legal d x (p ++ u) = legal d (phase x p) u := by
  induction p generalizing x with
  | nil => rfl
  | cons b p ih =>
    cases b
    · exact ih 0 h
    · simp only [legal] at h
      split at h
      next lt => simpa only [List.cons_append, legal, lt, ite_true, phase] using ih _ h
      contradiction

theorem flat_length (w : List ℕ) : w.length ≤ (w.flatMap (subst d)).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h : 1 ≤ (subst d a).length := by unfold subst; split <;> simp
    omega

/-- Expanding at least t letters to depth t supplies the common continuation stem. -/
theorem shared (t : ℕ) (w : List ℕ) (hw : t ≤ w.length) :
    stem d t <+: w.flatMap (block d t) := by
  induction t generalizing w with
  | zero => simp [stem]
  | succ t ih =>
    cases w with
    | nil => simp at hw
    | cons x w =>
      rw [List.flatMap_cons, block, stem]
      have h : t ≤ (w.flatMap (subst d)).length :=
        le_trans (by simpa using hw) (flat_length _)
      have e : (w.flatMap (subst d)).flatMap (block d t) =
          w.flatMap (block d (t + 1)) := by rw [List.flatMap_assoc]; rfl
      have ih' := ih _ h
      rw [e] at ih'
      unfold subst
      split
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        apply put
        rw [← e, ← List.flatMap_cons]
        apply ih
        have := flat_length (d := d) w
        simp only [List.length_cons] at hw ⊢
        omega
      · simpa using put (block d t 0) ih'

/-- Reading beyond the current block is valid up to the length of its common continuation. -/
theorem read (hd : 2 ≤ d) (w : List ℕ) (x k t i : ℕ)
    (hw : w ++ [x] <+: block d k 0)
    (hi : i < (block d t x).length + cut d t) :
    letterAt d ((w.flatMap (block d t)).length + i) =
      (block d t x ++ stem d t)[i]? := by
  let l := k + w.length + t + 1
  obtain ⟨z, hz⟩ := hw.trans (prefix_depth hd (show k ≤ l by unfold l; omega))
  have big := grow hd l
  rw [← hz, List.length_append, List.length_append, List.length_singleton] at big
  have h := put (w.flatMap (block d t)) (put (block d t x)
    (shared (d := d) t z (by unfold l at big; omega)))
  have pf : w.flatMap (block d t) ++ (block d t x ++ stem d t) <+: block d (t + l) 0 := by
    rw [← expand_depth, ← hz]
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc] using h
  have bd := pf.length_le
  rw [List.length_append, List.length_append, stem_length] at bd
  rw [stable hd (k := t + l) (by omega)]
  obtain ⟨r, hr⟩ := pf
  rw [← hr,
    List.getElem?_append_left (by rw [List.length_append, List.length_append, stem_length]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Follow the prefix through its substitution blocks before reading the shifted letter. -/
theorem walk (hd : 2 ≤ d) (p u : List Bool) (s : ℕ) (hs : s ≤ cut d u.length)
    (w : List ℕ) (x k : ℕ) (hw : w ++ [x] <+: block d k 0)
    (h : legal d x (p ++ u) = true) :
    letterAt d ((w.flatMap (block d (p ++ u).length)).length + value d (p ++ u) + s) =
      (block d u.length (phase x p) ++ stem d u.length)[value d u + s]? := by
  induction p generalizing w x k with
  | nil =>
    rw [List.nil_append, Nat.add_assoc]
    have hv := in_block u x (d := d) h
    exact read hd w x k u.length _ hw (by omega)
  | cons b p ih =>
    have pf := expand_prefix d 1 hw
    rw [expand_depth, Nat.add_comm 1, ← lifted, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at pf
    have eq : (w.flatMap (subst d)).flatMap (block d (p ++ u).length) =
        w.flatMap (block d ((p ++ u).length + 1)) := by rw [List.flatMap_assoc]; rfl
    rw [List.cons_append, List.length_cons, value, ← eq]
    rw [List.cons_append] at h
    cases b with
    | false =>
      have a : [0] <+: subst d x := by unfold subst; split <;> simp
      simpa only [Bool.false_eq_true, ite_false, Nat.zero_add, phase] using
        ih _ 0 (k + 1) ((put _ a).trans pf) h
    | true =>
      simp only [legal] at h
      split at h
      next lt =>
        rw [subst, ite_eq_left lt, ← List.singleton_append (x := 0), ← List.append_assoc] at pf
        have r := ih _ _ (k + 1) pf h
        simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, Nat.add_assoc, weight, phase, ite_true] using r
      contradiction

/-- A long suffix determines the output from the incoming phase, including undefined output. -/
theorem full (hd : 2 ≤ d) (p u : List Bool) (hp : legal d 0 p = true)
    (s : ℕ) (hs : s ≤ cut d u.length) :
    shiftedBy d s (p ++ u) =
      if legal d (phase 0 p) u then
        (block d u.length (phase 0 p) ++ stem d u.length)[value d u + s]? else none := by
  rw [shiftedBy, ← domain p u _ hp]
  split
  next h =>
    simpa using walk hd p u s hs [] 0 0 (by simp [block]) h
  rfl

/-- The last possible distinction within one phase occurs at the cut immediately below s. -/
theorem cutoff (d s j : ℕ) (hd : 2 ≤ d) (lo : cut d j < s) (hi : s ≤ cut d (j + 1)) :
    (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
      phase 0 p = phase 0 q → j < u.length →
      shiftedBy d s (p ++ u) = shiftedBy d s (q ++ u)) ∧
    (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
      phase 0 p = phase 0 q ∧ u.length = j ∧
      shiftedBy d s (p ++ u) ≠ shiftedBy d s (q ++ u)) := by
  constructor
  · intro p q u hp hq e ht
    have b : s ≤ cut d u.length := hi.trans (cut_mono ht)
    rw [full hd p u hp s b, full hd q u hq s b, e]
  · obtain ⟨u, hu, inj, _⟩ := last_split hd s j lo hi
    refine ⟨[false], [true, false], u, rfl, ?_, rfl, hu, ?_⟩
    · simp [legal, show 1 < d from hd]
    · have neq : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, hd⟩ := by
        intro e
        have := congrArg Fin.val e
        contradiction
      exact mt (@inj ⟨0, by omega⟩ ⟨1, hd⟩) neq

end Multinacci.Late
