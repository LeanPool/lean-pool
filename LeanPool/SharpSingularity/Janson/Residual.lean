/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Janson.Regular

/-!
# Residual stub systems

* `badCount f σ = 0` iff `σ` is *bad-free*: no pair joins two stubs of the same vertex and no
  two distinct stubs of one vertex are paired into one common vertex.
* **Residual lemma.** If `R` is a partial matching with no loops (H1), no two pairs joining
  the same ordered vertex pair (H2), and each pair of `R` has a saturated endpoint vertex (all
  of its stubs covered by `R`) (H3), then the pairings containing `R` that are bad-free
  correspond to the bad-free pairings of the residual stub system on the uncovered stubs.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
  [Fintype V] [DecidableEq V] [LinearOrder V] (f : α → V)

/-- `σ` creates no loop and no multiple edge. -/
def BadFree (σ : Equiv.Perm α) : Prop :=
  (∀ x, f (σ x) ≠ f x) ∧ ∀ x y, f x = f y → f (σ x) = f (σ y) → x = y

variable {f}

omit [Fintype V] in
theorem badCount_eq_zero_iff_forall' (σ : Equiv.Perm α) :
    badCount f σ = 0 ↔ ∀ b ∈ badLabels f, ¬ ContainsPairs σ (req b) := by
  classical
  unfold badCount
  rw [card_eq_zero, filter_eq_empty_iff]

omit [Fintype V] in
theorem exists_double {σ : Equiv.Perm α} (hσ : IsFPFInv σ) {a b : α} (hab : a < b)
    (hf : f a = f b) (hf' : f (σ a) = f (σ b)) (hlt : f a < f (σ a)) :
    ∃ l ∈ badLabels f, ContainsPairs σ (req l) := by
  have hne : σ a ≠ σ b := σ.injective.ne hab.ne
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨Sum.inr ((a, b), (σ a, σ b), false),
      mem_badLabels.mpr (Or.inr ⟨_, mem_doubleLabels.mpr
        ⟨mem_loopLabels.mpr ⟨hab, hf⟩, mem_loopLabels.mpr ⟨h, hf'⟩, hlt⟩, rfl⟩), ?_⟩
    change ContainsPairs σ {s(a, σ a), s(b, σ b)}
    rw [containsPairs_pair, isPairOf_mk_iff hσ, isPairOf_mk_iff hσ]
    exact ⟨rfl, rfl⟩
  · refine ⟨Sum.inr ((a, b), (σ b, σ a), true),
      mem_badLabels.mpr (Or.inr ⟨_, mem_doubleLabels.mpr
        ⟨mem_loopLabels.mpr ⟨hab, hf⟩, mem_loopLabels.mpr ⟨h, hf'.symm⟩,
          (show f a < f (σ b) by rw [← hf']; exact hlt)⟩, rfl⟩), ?_⟩
    change ContainsPairs σ {s(a, σ a), s(b, σ b)}
    rw [containsPairs_pair, isPairOf_mk_iff hσ, isPairOf_mk_iff hσ]
    exact ⟨rfl, rfl⟩

omit [Fintype V] in
theorem exists_double_ne {σ : Equiv.Perm α} (hσ : IsFPFInv σ) {a b : α} (hab : a ≠ b)
    (hf : f a = f b) (hf' : f (σ a) = f (σ b)) (hlt : f a < f (σ a)) :
    ∃ l ∈ badLabels f, ContainsPairs σ (req l) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact exists_double hσ h hf hf' hlt
  · exact exists_double hσ h hf.symm hf'.symm (by rw [← hf, ← hf']; exact hlt)

omit [Fintype V] in
/-- **No bad structures iff bad-free.** -/
theorem badCount_eq_zero_iff_badFree {σ : Equiv.Perm α} (hσ : IsFPFInv σ) :
    badCount f σ = 0 ↔ BadFree f σ := by
  rw [badCount_eq_zero_iff_forall']
  constructor
  · intro hB
    have hloop : ∀ x, f (σ x) ≠ f x := by
      intro x hx
      have hne : x ≠ σ x := fun h => (hσ x).2 h.symm
      rcases lt_or_gt_of_ne hne with h | h
      · exact hB (Sum.inl (x, σ x))
          (mem_badLabels.mpr (Or.inl ⟨_, mem_loopLabels.mpr ⟨h, hx.symm⟩, rfl⟩))
          (by rw [req_inl, containsPairs_singleton, isPairOf_mk_iff hσ])
      · exact hB (Sum.inl (σ x, x))
          (mem_badLabels.mpr (Or.inl ⟨_, mem_loopLabels.mpr ⟨h, hx⟩, rfl⟩))
          (by rw [req_inl, containsPairs_singleton, isPairOf_mk_iff hσ, (hσ x).1])
    refine ⟨hloop, fun x y hf hf' => ?_⟩
    by_contra hxy
    rcases lt_trichotomy (f x) (f (σ x)) with hlt | heq | hlt
    · obtain ⟨b, hb, hc⟩ := exists_double_ne hσ hxy hf hf' hlt
      exact hB b hb hc
    · exact hloop x heq.symm
    · obtain ⟨b, hb, hc⟩ := exists_double_ne hσ (σ.injective.ne hxy) hf'
        (by rw [(hσ x).1, (hσ y).1]; exact hf) (by rw [(hσ x).1]; exact hlt)
      exact hB b hb hc
  · rintro ⟨hloop, hdbl⟩ b hb hc
    rcases mem_badLabels.mp hb with ⟨p, hp, rfl⟩ | ⟨⟨p, q, c⟩, ht, rfl⟩
    · rw [mem_loopLabels] at hp
      rw [req_inl, containsPairs_singleton, isPairOf_mk_iff hσ] at hc
      exact hloop p.1 (by rw [hc]; exact hp.2.symm)
    · have h := doubleData_of_mem ht
      cases c
      · change ContainsPairs _ {s(_, _), s(_, _)} at hc
        rw [containsPairs_pair, isPairOf_mk_iff hσ, isPairOf_mk_iff hσ] at hc
        exact h.hp.ne (hdbl _ _ h.fp (by rw [hc.1, hc.2]; exact h.fq))
      · change ContainsPairs _ {s(_, _), s(_, _)} at hc
        rw [containsPairs_pair, isPairOf_mk_iff hσ, isPairOf_mk_iff hσ] at hc
        exact h.hp.ne (hdbl _ _ h.fp (by rw [hc.1, hc.2]; exact h.fq.symm))

/-! ### The residual lemma -/

section Residual

variable {R : Finset (Sym2 α)}

omit [Fintype α] [LinearOrder α] in
theorem mk_mem_of_containsPairs {σ : Equiv.Perm α} (hc : ContainsPairs σ R) {x : α}
    (hx : x ∈ matchSupport R) : s(x, σ x) ∈ R := by
  obtain ⟨e, he, hxe⟩ := mem_matchSupport.mp hx
  rw [hc e he x hxe, Sym2.other_spec]
  exact he

omit [Fintype α] in
omit [LinearOrder α] in
theorem apply_not_mem_of_containsPairs {σ : Equiv.Perm α} (hσ : IsFPFInv σ)
    (hc : ContainsPairs σ R) {x : α} (hx : x ∉ matchSupport R) : σ x ∉ matchSupport R := by
  intro h
  have := mk_mem_of_containsPairs hc h
  rw [(hσ x).1] at this
  exact hx (mem_matchSupport.mpr ⟨_, this, Sym2.mem_mk_right _ _⟩)

omit [DecidableEq V] [Fintype V] [Fintype α] [LinearOrder V] in
omit [LinearOrder α] in
/-- Bad-freeness of a pairing containing `R` reduces to the uncovered stubs. -/
theorem badFree_iff_restrict {σ : Equiv.Perm α} (hσ : IsFPFInv σ) (hc : ContainsPairs σ R)
    (H1 : ∀ x y, s(x, y) ∈ R → f x ≠ f y)
    (H2 : ∀ x y x' y', s(x, y) ∈ R → s(x', y') ∈ R → f x = f x' → f y = f y' →
      s(x, y) = s(x', y'))
    (H3 : ∀ x y, s(x, y) ∈ R → (∀ z, f z = f x → z ∈ matchSupport R) ∨
      (∀ z, f z = f y → z ∈ matchSupport R)) :
    BadFree f σ ↔
      ((∀ x : {x // x ∉ matchSupport R}, f (σ x.val) ≠ f x.val) ∧
        ∀ x y : {x // x ∉ matchSupport R},
          f x.val = f y.val → f (σ x.val) = f (σ y.val) → x = y) := by
  classical
  constructor
  · rintro ⟨hl, hd⟩
    exact ⟨fun x => hl x.val, fun x y hf hf' => Subtype.ext (hd _ _ hf hf')⟩
  · rintro ⟨hl, hd⟩
    have hloop : ∀ x, f (σ x) ≠ f x := by
      intro x
      by_cases hx : x ∈ matchSupport R
      · exact (H1 _ _ (mk_mem_of_containsPairs hc hx)).symm
      · exact hl ⟨x, hx⟩
    refine ⟨hloop, ?_⟩
    have hmix : ∀ x y, x ∈ matchSupport R → y ∉ matchSupport R → f x = f y →
        f (σ x) = f (σ y) → False := by
      intro x y hx hy hf hf'
      rcases H3 _ _ (mk_mem_of_containsPairs hc hx) with h | h
      · exact hy (h y hf.symm)
      · exact apply_not_mem_of_containsPairs hσ hc hy (h _ hf'.symm)
    intro x y hf hf'
    by_cases hx : x ∈ matchSupport R <;> by_cases hy : y ∈ matchSupport R
    · have heq := H2 _ _ _ _ (mk_mem_of_containsPairs hc hx) (mk_mem_of_containsPairs hc hy)
        hf hf'
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exfalso
        apply hloop y
        rw [← h1]
        exact hf
    · exact (hmix x y hx hy hf hf').elim
    · exact (hmix y x hy hx hf.symm hf'.symm).elim
    · exact congrArg Subtype.val (hd ⟨x, hx⟩ ⟨y, hy⟩ hf hf')

open Classical in
omit [Fintype V] in
/-- **Residual lemma.** Bad-free pairings containing `R` correspond to bad-free pairings of
the residual stub system on the stubs not covered by `R`. -/
theorem card_residual (hR : IsMatching R)
    (H1 : ∀ x y, s(x, y) ∈ R → f x ≠ f y)
    (H2 : ∀ x y x' y', s(x, y) ∈ R → s(x', y') ∈ R → f x = f x' → f y = f y' →
      s(x, y) = s(x', y'))
    (H3 : ∀ x y, s(x, y) ∈ R → (∀ z, f z = f x → z ∈ matchSupport R) ∨
      (∀ z, f z = f y → z ∈ matchSupport R)) :
    ((allPairings α).filter fun σ => ContainsPairs σ R ∧ badCount f σ = 0).card =
      ((allPairings {x // x ∉ matchSupport R}).filter
        fun σ' => badCount (fun x => f x.val) σ' = 0).card := by
  classical
  unfold allPairings
  rw [filter_filter, filter_filter, ← Fintype.card_subtype, ← Fintype.card_subtype]
  have e2 := Equiv.subtypeEquiv
    (p := fun s : {σ : Equiv.Perm α // IsFPFInv σ ∧
      ∀ x (hx : x ∈ matchSupport R), σ x = (partnerPerm hR ⟨x, hx⟩).val} => BadFree f s.val)
    (q := fun r : {ρ : Equiv.Perm {x // x ∉ matchSupport R} // IsFPFInv ρ} =>
      BadFree (fun x : {x // x ∉ matchSupport R} => f x.val) r.val)
    (extensionEquiv (fun x => x ∈ matchSupport R) (partnerPerm hR)
      (partnerPerm_isFPFInv hR))
    (fun s => badFree_iff_restrict s.property.1 ((containsPairs_iff hR _).mpr s.property.2)
      H1 H2 H3)
  have e1 : {σ : Equiv.Perm α // IsFPFInv σ ∧ (ContainsPairs σ R ∧ badCount f σ = 0)} ≃
      {s : {σ : Equiv.Perm α // IsFPFInv σ ∧
        ∀ x (hx : x ∈ matchSupport R), σ x = (partnerPerm hR ⟨x, hx⟩).val} // BadFree f s.val} :=
    (Equiv.subtypeEquivRight fun σ => by
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, (containsPairs_iff hR σ).mp h2⟩, (badCount_eq_zero_iff_badFree h1).mp h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (containsPairs_iff hR σ).mpr h2, (badCount_eq_zero_iff_badFree h1).mpr h3⟩).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ (BadFree f)).symm
  have e3 : {r : {ρ : Equiv.Perm {x // x ∉ matchSupport R} // IsFPFInv ρ} //
      BadFree (fun x : {x // x ∉ matchSupport R} => f x.val) r.val} ≃
      {ρ : Equiv.Perm {x // x ∉ matchSupport R} //
        IsFPFInv ρ ∧ badCount (fun x : {x // x ∉ matchSupport R} => f x.val) ρ = 0} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun ρ =>
        and_congr_right fun h => (badCount_eq_zero_iff_badFree h).symm)
  exact Fintype.card_congr ((e1.trans e2).trans e3)

end Residual

end SharpSingularity
