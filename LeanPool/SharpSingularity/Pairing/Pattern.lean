/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Pairing.Count

/-!
# Pattern probabilities in the pairing model

For a finite set of stubs `α` and a prescribed partial matching `R` (a finite set of
pairwise disjoint, non-degenerate stub pairs), the number of pairings of `α` containing all
pairs of `R` is `pairCount (|α| - 2|R|)`. Consequently the probability of the pattern is
`1 / ((N-1)(N-3)⋯(N-2m+1))` with `N = |α|`, `m = |R|`.
-/

@[expose] public section

namespace SharpSingularity

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- All pairings (fixed-point-free involutions) of a finite set. -/
noncomputable def allPairings (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Equiv.Perm α) := by
  classical
  exact univ.filter IsFPFInv

/-- The unordered stub pair `e` is a pair of `σ`. -/
def IsPairOf (σ : Equiv.Perm α) (e : Sym2 α) : Prop :=
  ∀ x (hx : x ∈ e), σ x = Sym2.Mem.other hx

/-- `σ` contains every pair of `R`. -/
def ContainsPairs (σ : Equiv.Perm α) (R : Finset (Sym2 α)) : Prop :=
  ∀ e ∈ R, IsPairOf σ e

/-- `R` is a partial matching: non-degenerate pairs that are pairwise disjoint. -/
def IsMatching (R : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ R, ¬ e.IsDiag) ∧ ∀ e ∈ R, ∀ e' ∈ R, ∀ x, x ∈ e → x ∈ e' → e = e'

/-- The set of stubs covered by `R`. -/
def matchSupport (R : Finset (Sym2 α)) : Finset α := R.biUnion Sym2.toFinset

omit [Fintype α] in
theorem mem_matchSupport {R : Finset (Sym2 α)} {x : α} :
    x ∈ matchSupport R ↔ ∃ e ∈ R, x ∈ e := by
  simp [matchSupport]

omit [Fintype α] in
theorem card_matchSupport {R : Finset (Sym2 α)} (hR : IsMatching R) :
    (matchSupport R).card = 2 * R.card := by
  unfold matchSupport
  rw [card_biUnion]
  · rw [sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e (hR.1 e he), sum_const,
      smul_eq_mul, mul_comm]
  · intro e he e' he' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hne (hR.2 e he e' he' x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx'))

omit [DecidableEq α] [Fintype α] in
theorem other_congr {a : α} {z z' : Sym2 α} (h : z = z') (ha : a ∈ z) (ha' : a ∈ z') :
    Sym2.Mem.other ha = Sym2.Mem.other ha' := by
  classical
  subst h; rfl

section Partner

variable {R : Finset (Sym2 α)}

/-- The pair of `R` containing a covered stub. -/
noncomputable def edgeOf (x : {x // x ∈ matchSupport R}) : Sym2 α :=
  Classical.choose (mem_matchSupport.mp x.property)

omit [Fintype α] in
theorem edgeOf_mem (x : {x // x ∈ matchSupport R}) : edgeOf x ∈ R :=
  (Classical.choose_spec (mem_matchSupport.mp x.property)).1

omit [Fintype α] in
theorem mem_edgeOf (x : {x // x ∈ matchSupport R}) : x.val ∈ edgeOf x :=
  (Classical.choose_spec (mem_matchSupport.mp x.property)).2

omit [Fintype α] in
theorem edgeOf_eq (hR : IsMatching R) (x : {x // x ∈ matchSupport R}) {e : Sym2 α}
    (he : e ∈ R) (hx : x.val ∈ e) : edgeOf x = e :=
  hR.2 _ (edgeOf_mem x) _ he _ (mem_edgeOf x) hx

/-- The partner of a covered stub in `R`. -/
noncomputable def partnerFun (x : {x // x ∈ matchSupport R}) : {x // x ∈ matchSupport R} :=
  ⟨Sym2.Mem.other (mem_edgeOf x),
    mem_matchSupport.mpr ⟨_, edgeOf_mem x, Sym2.other_mem _⟩⟩

omit [Fintype α] in
theorem partnerFun_involutive (hR : IsMatching R) : Function.Involutive (partnerFun (R := R)) := by
  intro x
  apply Subtype.ext
  have he : edgeOf (partnerFun x) = edgeOf x :=
    edgeOf_eq hR _ (edgeOf_mem x) (Sym2.other_mem (mem_edgeOf x))
  change Sym2.Mem.other (mem_edgeOf (partnerFun x)) = x.val
  exact (other_congr he _ (Sym2.other_mem (mem_edgeOf x))).trans (Sym2.other_invol _ _)

/-- The partner map as a pairing of the covered stubs. -/
noncomputable def partnerPerm (hR : IsMatching R) : Equiv.Perm {x // x ∈ matchSupport R} :=
  (partnerFun_involutive hR).toPerm

omit [Fintype α] in
theorem partnerPerm_isFPFInv (hR : IsMatching R) : IsFPFInv (partnerPerm hR) := by
  intro x
  refine ⟨partnerFun_involutive hR x, fun h => ?_⟩
  exact Sym2.other_ne (hR.1 _ (edgeOf_mem x)) (mem_edgeOf x) (congrArg Subtype.val h)

omit [Fintype α] in
theorem containsPairs_iff (hR : IsMatching R) (σ : Equiv.Perm α) :
    ContainsPairs σ R ↔
      ∀ x (hx : x ∈ matchSupport R), σ x = (partnerPerm hR ⟨x, hx⟩).val := by
  constructor
  · intro h x hx
    change σ x = Sym2.Mem.other (mem_edgeOf ⟨x, hx⟩)
    exact h _ (edgeOf_mem _) x _
  · intro h e he x hx
    have hxs : x ∈ matchSupport R := mem_matchSupport.mpr ⟨e, he, hx⟩
    rw [h x hxs]
    change Sym2.Mem.other (mem_edgeOf ⟨x, hxs⟩) = _
    exact other_congr (edgeOf_eq hR ⟨x, hxs⟩ he hx) _ _

end Partner

open Classical in
/-- **Pattern count.** The pairings containing a partial matching `R` number
`pairCount (|α| - 2|R|)`. -/
theorem card_containsPairs {R : Finset (Sym2 α)} (hR : IsMatching R) :
    ((allPairings α).filter (ContainsPairs · R)).card =
      pairCount (Fintype.card α - 2 * R.card) := by
  classical
  have e1 := extensionEquiv (fun x => x ∈ matchSupport R) (partnerPerm hR)
    (partnerPerm_isFPFInv hR)
  rw [← card_fpfInv _ {x // ¬ (x ∈ matchSupport R)} (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_matchSupport hR])]
  rw [← Fintype.card_congr e1]
  unfold allPairings
  rw [filter_filter, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
  rw [containsPairs_iff hR]

omit [DecidableEq α] [Fintype α] in
theorem containsPairs_empty_of_not_matching {R : Finset (Sym2 α)} {σ : Equiv.Perm α}
    (hσ : IsFPFInv σ) (h : ContainsPairs σ R) : IsMatching R := by
  classical
  refine ⟨fun e he hd => ?_, fun e he e' he' x hx hx' => ?_⟩
  · obtain ⟨y, z⟩ := e
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    have := h _ he y (Sym2.mem_mk_left _ _)
    rw [show Sym2.Mem.other (Sym2.mem_mk_left y y) = y from by
      have := Sym2.other_spec (Sym2.mem_mk_left y y)
      rw [Sym2.eq_iff] at this; tauto] at this
    exact (hσ y).2 this
  · have h1 := h e he x hx
    have h2 := h e' he' x hx'
    rw [← Sym2.other_spec hx, ← Sym2.other_spec hx', ← h1, ← h2]

open Classical in
/-- The pattern count is at most `pairCount (|α| - 2|R|)` for every `R`. -/
theorem card_containsPairs_le (R : Finset (Sym2 α)) :
    ((allPairings α).filter (ContainsPairs · R)).card ≤
      pairCount (Fintype.card α - 2 * R.card) := by
  by_cases hR : IsMatching R
  · exact (card_containsPairs hR).le
  · have : (allPairings α).filter (ContainsPairs · R) = ∅ := by
      rw [filter_eq_empty_iff]
      intro σ hσ h
      simp only [allPairings, mem_filter, mem_univ, true_and] at hσ
      exact hR (containsPairs_empty_of_not_matching hσ h)
    rw [this, card_empty]
    exact Nat.zero_le _

/-! ### Ratios of pairing counts -/

theorem pairCount_sub_two {N : ℕ} (h : 2 ≤ N) : pairCount N = (N - 1) * pairCount (N - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [pairCount_add_two]
  simp

/-- `pairCount N = (∏_{j<m} (N - 1 - 2j)) · pairCount (N - 2m)` when `2m ≤ N`. -/
theorem pairCount_eq_prod_mul {N m : ℕ} (h : 2 * m ≤ N) :
    pairCount N = (∏ j ∈ range m, (N - 1 - 2 * j)) * pairCount (N - 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (by omega), prod_range_succ, mul_assoc,
      pairCount_sub_two (N := N - 2 * m) (by omega)]
    congr 2
    omega

theorem pairCount_pos {N : ℕ} (h : Even N) : 0 < pairCount N := by
  unfold pairCount
  rw [ite_eq_left h]
  exact Nat.doubleFactorial_pos _

end SharpSingularity
