/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.TopologyByExample.Theorems.BaloghCatalogue

/-!
# Coding countable catalogues for the diagonal construction

An index codes a countable family of trace-owner pairs and a further freely chosen real.
Consequently a prescribed countable set of exceptions cannot exhaust the indices coding any
one catalogue. Only countably many coordinates are needed to distinguish the predicates
in a countable family.

This file was written by Codex (OpenAI's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Cardinal

namespace TopologyByExample.Balogh

/-- The index set has cardinality continuum. -/
abbrev Index := Set ℕ

private abbrev CountableSet (α : Type) := {s : Set α // s.Countable}

private abbrev Catalogue := CountableSet Index × CountableSet (CountableSet Index × Index)

private def trace (d : CountableSet Index) (c : Set Index) : CountableSet Index :=
  ⟨d.val ∩ c, d.property.mono inter_subset_left⟩

private def value (k : Catalogue) (b : Index) (c : Set Index) : Prop :=
  (∃ a, (trace k.1 c, a) ∈ k.2.val ∧ a ∈ c) ∨
    (¬ ∃ a, (trace k.1 c, a) ∈ k.2.val) ∧ b ∈ c

private theorem mk_countableSet_le {α : Type} (hα : #α ≤ 𝔠) : #(CountableSet α) ≤ 𝔠 := by
  have hh := Cardinal.mk_bounded_set_le α ℵ₀
  trans #{s : Set α // #s ≤ ℵ₀}
  · exact mk_subtype_le_of_subset fun _ hs ↦ mk_le_aleph0_iff.mpr hs.to_subtype
  · calc _ ≤ max #α ℵ₀ ^ ℵ₀ := hh
         _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right (max_le hα aleph0_le_continuum)
         _ = 𝔠 := continuum_power_aleph0

private theorem mk_prod_le_continuum {α β : Type} (ha : #α ≤ 𝔠) (hb : #β ≤ 𝔠) :
    #(α × β) ≤ 𝔠 := by
  simp only [mk_prod, lift_id]
  exact (mul_le_mul' ha hb).trans_eq continuum_mul_self

private theorem exists_code : Nonempty ((Catalogue × Index) ↪ Index) := by
  change #(Catalogue × Index) ≤ #Index
  rw [mk_set_nat]
  have hI : #Index ≤ 𝔠 := mk_set_nat.le
  exact mk_prod_le_continuum
    (mk_prod_le_continuum (mk_countableSet_le hI)
      (mk_countableSet_le (mk_prod_le_continuum (mk_countableSet_le hI) hI))) hI

private theorem exists_outside (code : (Catalogue × Index) ↪ Index) (k : Catalogue)
    {X : Set Index} (hc : X.Countable) : ∃ t, code (k, t) ∉ X := by
  by_contra! h
  let f (t : Index) : X := ⟨code (k, t), h t⟩
  have hi : Function.Injective f := fun s t he ↦
    congrArg Prod.snd (code.injective (congrArg Subtype.val he))
  have : Countable X := hc.to_subtype
  exact (not_le_of_gt aleph0_lt_continuum) <| mk_set_nat ▸
    ((mk_le_of_injective hi).trans mk_le_aleph0)

private theorem separating_coords {F : Set (Set Index)} (hc : F.Countable) :
    ∃ d : CountableSet Index, InjOn (trace d) F := by
  classical
  have choose_x (s t : F) (hne : s ≠ t) : ∃ x : Index, ¬(x ∈ s.val ↔ x ∈ t.val) := by
    by_contra! hall
    exact hne (Subtype.ext (Set.ext hall))
  let cut (p : F × F) : Index :=
    if h : p.1 ≠ p.2 then (choose_x p.1 p.2 h).choose else ∅
  have : Countable F := hc.to_subtype
  let d : CountableSet Index := ⟨range cut, countable_range _⟩
  refine ⟨d, fun s hs t ht he ↦ ?_⟩
  by_contra hne
  let p : F × F := (⟨s, hs⟩, ⟨t, ht⟩)
  have hp : p.1 ≠ p.2 := fun eq ↦ hne (congrArg Subtype.val eq)
  have hd : cut p ∈ d.val := mem_range_self _
  have hh : cut p ∈ s ↔ cut p ∈ t := by
    have hm := Set.ext_iff.mp (congrArg Subtype.val he) (cut p)
    change (cut p ∈ d.val ∧ cut p ∈ s) ↔ (cut p ∈ d.val ∧ cut p ∈ t) at hm
    simpa [hd] using hm
  have hbad := (choose_x p.1 p.2 hp).choose_spec
  exact hbad (by simpa only [cut, dite_eq_left hp] using hh)

private theorem local_catalogue {f : Index → ℕ} {g : Index → Finset (Set Index)}
    {X A : Set Index} {M : Set (Set Index)} (hM : M.Countable) (hA : A.Countable)
    (hd : ∀ ⦃a⦄, a ∈ A → ∀ ⦃a'⦄, a' ∈ A → a ≠ a' →
      Disjoint ((g a : Set (Set Index)) \ M) ((g a' : Set (Set Index)) \ M))
    (hcover : ∀ b ∉ X, ∃ a ∈ A, f a = f b ∧ ∀ c ∈ g a, c ∈ M → (b ∈ c ↔ a ∈ c)) :
    ∃ k : Catalogue, ∀ b ∉ X, ∃ a ∈ A, f a = f b ∧ ∀ c ∈ g a, (value k b c ↔ a ∈ c) := by
  classical
  let F := M ∪ ⋃ a ∈ A, (g a : Set (Set Index))
  have hF : F.Countable := hM.union (hA.biUnion fun a _ ↦ (g a).finite_toSet.countable)
  obtain ⟨d, htrace⟩ := separating_coords hF
  let owners : Set (CountableSet Index × Index) :=
    ⋃ a ∈ A, (fun c ↦ (trace d c, a)) '' ((g a : Set (Set Index)) \ M)
  have ho : owners.Countable := hA.biUnion fun a _ ↦
    (((g a).finite_toSet.subset sdiff_subset).image _).countable
  let k : Catalogue := (d, ⟨owners, ho⟩)
  have toF {a : Index} (ha : a ∈ A) {c : Set Index} (hc : c ∈ g a) : c ∈ F :=
    Or.inr (mem_iUnion₂.mpr ⟨a, ha, hc⟩)
  have howner {z : Index} {c : Set Index} (hc : c ∈ F) :
      (trace d c, z) ∈ owners ↔ z ∈ A ∧ c ∈ g z ∧ c ∉ M := by
    constructor
    · intro hh
      obtain ⟨a, ha, t, ht, he⟩ := mem_iUnion₂.mp hh
      have htc : t = c := htrace (toF ha ht.1) hc (congrArg Prod.fst he)
      have haz : a = z := congrArg Prod.snd he
      subst t
      subst z
      exact ⟨ha, ht⟩
    · rintro ⟨ha, ht⟩
      exact mem_iUnion₂.mpr ⟨z, ha, c, ht, rfl⟩
  refine ⟨k, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, hf, hroot⟩ := hcover b hb
  refine ⟨a, ha, hf, fun c hc ↦ ?_⟩
  have ho' := fun z ↦ @howner z c (toF ha hc)
  change ((∃ z, (trace d c, z) ∈ owners ∧ z ∈ c) ∨
    (¬ ∃ z, (trace d c, z) ∈ owners) ∧ b ∈ c) ↔ a ∈ c
  by_cases hr : c ∈ M
  · simp [ho', hr, hroot c hc hr]
  · have hh := (ho' a).mpr ⟨ha, hc, hr⟩
    have hunique {z} (hz : (trace d c, z) ∈ owners) : z = a := by
      obtain ⟨hza, hzc, _⟩ := (ho' z).mp hz
      by_contra hne
      exact disjoint_left.mp (hd hza ha hne) ⟨hzc, hr⟩ ⟨hc, hr⟩
    constructor
    · rintro (⟨z, hz, hzc⟩ | ⟨hne, _⟩)
      · exact hunique hz ▸ hzc
      · exact (hne ⟨a, hh⟩).elim
    · exact fun h ↦ Or.inl ⟨a, hh, h⟩

/-- A countable family of partial catalogues at each colouring yields a single transformer. -/
theorem exists_diagonal_of_rawCatalogue
    (raw : ∀ (f : Index → ℕ) (g : Index → Finset (Set Index)) (h : Index → Finset Index),
      ∃ (X : Set Index) (M : Set (Set Index)) (A : Set Index),
        X.Countable ∧ M.Countable ∧ A.Countable ∧ A ⊆ X ∧
        (∀ a ∈ A, (h a : Set Index) ⊆ X) ∧
        (∀ ⦃a⦄, a ∈ A → ∀ ⦃a'⦄, a' ∈ A → a ≠ a' →
          Disjoint ((g a : Set (Set Index)) \ M) ((g a' : Set (Set Index)) \ M)) ∧
        ∀ b ∉ X, ∃ a ∈ A, f a = f b ∧ ∀ c ∈ g a, c ∈ M → (b ∈ c ↔ a ∈ c)) :
    ∃ (d : Set Index → Set Index), ∀ (f : Index → ℕ) (g : Index → Finset (Set Index))
      (h : Index → Finset Index), ∃ a b, a ≠ b ∧ f a = f b ∧ b ∉ h a ∧
      ∀ c ∈ g a, (b ∈ d c ↔ a ∈ c) := by
  classical
  let code := exists_code.some
  let d (c : Set Index) : Set Index := {b | ∃ k t, code (k, t) = b ∧ value k b c}
  refine ⟨d, fun f g h ↦ ?_⟩
  obtain ⟨X, M, A, hX, hM, hA, haX, hhX, hpair, hcover⟩ := raw f g h
  obtain ⟨k, hk⟩ := local_catalogue hM hA hpair hcover
  obtain ⟨t, ht⟩ := exists_outside code k hX
  obtain ⟨a, ha, hfa, htest⟩ := hk _ ht
  refine ⟨a, code (k, t), fun he ↦ ht (he ▸ haX ha), hfa, fun hh ↦ ht (hhX a ha hh), ?_⟩
  intro c hc
  refine Iff.trans ?_ (htest c hc)
  constructor
  · rintro ⟨k', t', he, hv⟩
    simpa [show k' = k from congrArg Prod.fst (code.injective he)] using hv
  · exact fun hv ↦ ⟨k, t, rfl, hv⟩

/-- A single transformer meets every countable colouring and finite set of constraints. -/
theorem exists_diagonal :
    ∃ (d : Set Index → Set Index), ∀ (f : Index → ℕ) (g : Index → Finset (Set Index))
      (h : Index → Finset Index), ∃ a b, a ≠ b ∧ f a = f b ∧ b ∉ h a ∧
      ∀ c ∈ g a, (b ∈ d c ↔ a ∈ c) :=
  exists_diagonal_of_rawCatalogue exists_rawCatalogue

end TopologyByExample.Balogh
