/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayNumericActions
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Enumerate automorphisms by extending their images one vertex at a time.
Adjacency can be checked as soon as both positions are assigned. At active size seven only the
forward images are needed for the comparison of marked edges. -/

@[expose] public section

namespace EN.Certificate

/-- Enumerate completions of a partial image list through the prescribed next choices. -/
def extendImages {k : ℕ} (next : ℕ → List (Fin k)) (allowed : List (Fin k) → Fin k → Bool) :
    ℕ → List (Fin k) → List (List (Fin k))
  | 0, assigned => [assigned]
  | r + 1, assigned => (next assigned.length).flatMap fun v =>
      if allowed assigned v then extendImages next allowed r (assigned ++ [v]) else []

theorem mem_extendImages {k : ℕ} (next : ℕ → List (Fin k)) (allowed : List (Fin k) → Fin k → Bool)
    (p r : List (Fin k))
    (h : ∀ pre v tail, pre ++ v :: tail = p ++ r → v ∈ next pre.length ∧ allowed pre v = true) :
    p ++ r ∈ extendImages next allowed r.length p := by
  induction r generalizing p with
  | nil => simp [extendImages]
  | cons v tail ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v, (h p v tail rfl).1, ?_⟩
    simp only [(h p v tail rfl).2, ↓reduceIte]
    rw [show p ++ v :: tail = (p ++ [v]) ++ tail by simp]
    exact ih (p ++ [v]) (fun pre a t he => h pre a t (by simpa using he))

/-- A vertex may only be mapped to vertices of its own colour, where the
colour records its degree and the degree multiset of its neighbours. -/
def colourTargets {n : Fin 6} (m : ActiveMask n) (j : ℕ) : List (Fin (n.val + 2)) :=
  let cs := Array.ofFn (maskVertexColour m)
  let i := Fin.ofNat (n.val + 2) j
  (List.finRange (n.val + 2)).filter fun v =>
    cs[v.val]'(by simp [cs]) == cs[i.val]'(by simp [cs])

/-- Check distinctness and compatibility with the edges to earlier positions. -/
def imageAllowed {n : Fin 6} (m : ActiveMask n) (assigned : List (Fin (n.val + 2)))
    (v : Fin (n.val + 2)) : Bool :=
  !assigned.contains v && (List.range assigned.length).all fun i =>
    maskAdj m (Fin.ofNat _ i) (Fin.ofNat _ assigned.length) ==
      maskAdj m (assigned[i]?.getD 0) v

private theorem imageAllowed_of_perm {n : Fin 6} (m : ActiveMask n)
    (p : Equiv.Perm (Fin (n.val + 2))) (hp : permuteMask m p = m)
    (pre : List (Fin (n.val + 2))) (v : Fin (n.val + 2)) (tail : List (Fin (n.val + 2)))
    (he : pre ++ v :: tail = List.ofFn p) :
    v ∈ colourTargets m pre.length ∧ imageAllowed m pre v = true := by
  have hlen : pre.length < n.val + 2 := by
    have h := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_ofFn] at h
    omega
  have hv : v = p ⟨pre.length, hlen⟩ := by
    have hh := congrArg (fun l : List (Fin (n.val + 2)) => l[pre.length]?) he
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_ofFn, hlen, dite_true, Option.some.injEq] at hh
    exact hh
  have hpre (i : ℕ) (hi : i < pre.length) :
      pre[i]?.getD 0 = p ⟨i, hi.trans hlen⟩ := by
    have hh := congrArg (fun l : List (Fin (n.val + 2)) => l[i]?) he
    rw [List.getElem?_append_left hi, List.getElem?_ofFn, dite_eq_left (hi.trans hlen)] at hh
    rw [hh, Option.getD_some]
  have hn : v ∉ pre := by
    intro hm
    obtain ⟨i, hi, hiVal⟩ := List.mem_iff_getElem.mp hm
    have h := hpre i hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some, hiVal, hv] at h
    have hh := congrArg Fin.val (p.injective h)
    change pre.length = i at hh
    omega
  constructor
  · have hpos : Fin.ofNat (n.val + 2) pre.length = ⟨pre.length, hlen⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hlen)
    rw [colourTargets]
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, ?_⟩
    simp only [Array.getElem_ofFn, Fin.eta, hpos, hv]
    exact beq_iff_eq.mpr (maskVertexColour_fixed m p hp _)
  rw [imageAllowed, Bool.and_eq_true_iff]
  refine ⟨by simp [hn], List.all_eq_true.mpr ?_⟩
  intro i hi
  have hi' := List.mem_range.mp hi
  have ofNat_eq (i : ℕ) (hi : i < n.val + 2) :
      Fin.ofNat (n.val + 2) i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [hpre i hi', hv, ofNat_eq i (hi'.trans hlen), ofNat_eq pre.length hlen]
  apply beq_iff_eq.mpr
  conv_rhs => rw [← hp]
  rw [permuteMask_adj, p.symm_apply_apply, p.symm_apply_apply]

/-- Access a finite positional image list, with zero as the default. -/
def imageFunction {k : ℕ} [NeZero k] (l : List (Fin k)) (i : Fin k) : Fin k :=
  l[i.val]?.getD 0

private theorem imageFunction_ofFn {k : ℕ} [NeZero k] (p : Fin k → Fin k) :
    imageFunction (List.ofFn p) = p := by
  funext i
  simp [imageFunction, i.isLt, Fin.eta]

/-- At each depth all earlier pairs have already been checked. -/
private def prefixOK {n : Fin 6} (m : ActiveMask n) (l : List (Fin (n.val + 2))) : Prop :=
  ∀ i j : ℕ, i < j → j < l.length →
    l[i]?.getD 0 ≠ l[j]?.getD 0 ∧
    maskAdj m (Fin.ofNat _ i) (Fin.ofNat _ j) = maskAdj m (l[i]?.getD 0) (l[j]?.getD 0)

private theorem prefix_step {n : Fin 6} (m : ActiveMask n) (l : List (Fin (n.val + 2)))
    (v : Fin (n.val + 2)) (hl : prefixOK m l) (h : imageAllowed m l v = true) :
    prefixOK m (l ++ [v]) := by
  intro i j hij hj
  simp only [List.length_append, List.length_singleton] at hj
  have hi : i < l.length := by omega
  rw [List.getElem?_append_left hi]
  by_cases hj' : j < l.length
  · rw [List.getElem?_append_left hj']
    exact hl i j hij hj'
  have he : j = l.length := by omega
  rw [he, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]
  obtain ⟨hn, ha⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, beq_iff_eq.mp (List.all_eq_true.mp ha i (List.mem_range.mpr hi))⟩
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  intro heq
  have hmem : v ∈ l := heq ▸ List.getElem_mem hi
  simp [hmem] at hn

private theorem prefix_complete {n : Fin 6} (m : ActiveMask n) (r : ℕ)
    (l out : List (Fin (n.val + 2))) (hl : prefixOK m l)
    (h : out ∈ extendImages (colourTargets m) (imageAllowed m) r l) :
    prefixOK m out ∧ out.length = l.length + r := by
  induction r generalizing l with
  | zero =>
    simp only [extendImages, List.mem_singleton] at h
    subst out
    exact ⟨hl, rfl⟩
  | succ r ih =>
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
    split at hv
    · rename_i he
      obtain ⟨hok, hlen⟩ := ih _ (prefix_step m l v hl he) hv
      simp only [List.length_append, List.length_singleton] at hlen
      exact ⟨hok, by omega⟩
    · simp at hv

/-- The incremental checks imply injectivity and preservation of all edges.
There is no need for a second enumeration of all ordered pairs at a leaf. -/
private theorem prefix_perm {n : Fin 6} (m : ActiveMask n) (l : List (Fin (n.val + 2)))
    (h : l ∈ extendImages (colourTargets m) (imageAllowed m) (n.val + 2) []) :
    ∃ p : Equiv.Perm (Fin (n.val + 2)), permuteMask m p = m ∧
    (compactAction p).images = Array.ofFn fun i => (imageFunction l i).val := by
  obtain ⟨hok, hlen⟩ := prefix_complete m _ [] l (by simp [prefixOK]) h
  simp only [List.length_nil, zero_add] at hlen
  have pair (i j : Fin (n.val + 2)) (hij : i < j) :
      imageFunction l i ≠ imageFunction l j ∧
      maskAdj m i j = maskAdj m (imageFunction l i) (imageFunction l j) := by
    have hh := hok i.val j.val hij (hlen.symm ▸ j.isLt)
    have he (a : Fin (n.val + 2)) : Fin.ofNat (n.val + 2) a.val = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [he, he] at hh
    exact hh
  have inj : Function.Injective (imageFunction l) := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((pair i j hij).1 h)
    · exact hij
    · exact False.elim ((pair j i hij).1 h.symm)
  let p := Equiv.ofBijective (imageFunction l) ⟨inj, Finite.surjective_of_injective inj⟩
  have hadj (i j) : maskAdj m i j = maskAdj m (p i) (p j) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (pair i j hij).2
    · subst j
      simp [maskAdj, LabelledPattern.adjacent]
    · rw [maskAdj_comm m i j, maskAdj_comm m (p i) (p j)]
      exact (pair j i hij).2
  refine ⟨p, ?_, rfl⟩
  apply mask_eq_of_adj_eq (S := dummy (permuteMask m p)) (T := dummy m)
  funext i j
  change maskAdj (permuteMask m p) i j = maskAdj m i j
  rw [permuteMask_adj, hadj (p.symm i) (p.symm j), p.apply_symm_apply, p.apply_symm_apply]

/-- Enumerate active-mask automorphism images by extending compatible partial assignments. -/
def backtrackImages {n : Fin 6} (m : ActiveMask n) : List (Array ℕ) :=
  (extendImages (colourTargets m) (imageAllowed m) (n.val + 2) []).map fun l =>
    Array.ofFn fun i => (imageFunction l i).val

theorem mem_backtrackImages {n : Fin 6} (m : ActiveMask n) (images : Array ℕ) :
    images ∈ backtrackImages m ↔
      ∃ p : Equiv.Perm (Fin (n.val + 2)), permuteMask m p = m ∧ (compactAction p).images =
        images := by
  unfold backtrackImages
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact prefix_perm m l hl
  · rintro ⟨p, hp, rfl⟩
    apply List.mem_map.mpr
    refine ⟨List.ofFn p, ?_, ?_⟩
    · simpa only [List.length_ofFn, List.nil_append] using
        mem_extendImages (colourTargets m) (imageAllowed m) [] (List.ofFn p) (fun pre v tail he =>
          imageAllowed_of_perm m p hp pre v tail (by simpa only [List.nil_append] using he))
    · simp only [imageFunction_ofFn, compactAction]

/-- Only the forward images affect a key without inactive vertices. -/
theorem compactZeroKeys_backtrack {n : Fin 6} (m : ActiveMask n) :
    compactZeroKeysOfMask m ((backtrackImages m).map (fun images => ⟨images, #[]⟩)) =
      compactZeroKeysOfMask m (compactStabilizer m) := by
  unfold compactZeroKeysOfMask
  split
  · apply List.flatMap_congr
    intro p _
    apply List.filterMap_congr rfl
    intro q _
    let test (s : CompactAction) : Bool :=
      let (c, d) := zeroMarkPair p q s
      let a := LabelledPattern.pairIndex p.val.1 p.val.2
      let b := LabelledPattern.pairIndex q.val.1 q.val.2
      decide (a < c ∨ a = c ∧ b ≤ d)
    have htest :
        (((backtrackImages m).map (fun images => ⟨images, #[]⟩)).all test) =
          ((compactStabilizer m).all test) := by
      simp only [List.all_map, Function.comp_def, compactStabilizer, fastStabilizer_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, mem_backtrackImages, mem_stabilizer]
      constructor
      · intro h s hs
        exact h _ ⟨s, hs, rfl⟩
      · rintro h images ⟨s, hs, rfl⟩
        exact h s hs
    change (if _ ∧ ((backtrackImages m).map (fun images => ⟨images, #[]⟩)).all test = true
      then _ else _) = (if _ ∧ (compactStabilizer m).all test = true then _ else _)
    rw [htest]
  · rfl

theorem compactKeysOfMask_seven_backtrack (m : ActiveMask 5) :
    compactKeysOfMask m (compactStabilizer m) =
      compactZeroKeysOfMask m ((backtrackImages m).map (fun images => ⟨images, #[]⟩)) :=
  (compactKeysOfMask_seven_eq _).trans (compactZeroKeys_backtrack m).symm

end EN.Certificate
