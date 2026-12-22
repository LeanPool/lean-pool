/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: QuasiOrder, RotationLemmas, PlaneGraphIso
module

public import LeanPool.Kepler.Graphs.ListAuxLemmas
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

/-!
# Isomorphisms of finite plane graphs

The face lists are compared up to rotations and relabeling of vertices.
-/

@[expose] public section

/-! ### Section: `QuasiOrder` -/
section
namespace Kepler.Graphs

variable {α : Type _}

/-- Quasi_Order.thy: locale `quasi_order`. A reflexive, transitive relation. -/
structure QuasiOrder (qle : α → α → Prop) : Prop where
  /-- `qle_refl` -/
  qle_refl : ∀ x, qle x x
  /-- `qle_trans` -/
  qle_trans : ∀ x y z, qle x y → qle y z → qle x z

/-- Quasi_Order.thy: `in_qle` (`x ∈≼ M ≡ ∃y ∈ M. x ≼ y`). -/
def inQle (qle : α → α → Prop) (x : α) (M : Set α) : Prop :=
  ∃ y ∈ M, qle x y

/-- Quasi_Order.thy: `subseteq_qle` (`M ⊆≼ N ≡ ∀x ∈ M. x ∈≼ N`). -/
def subseteqQle (qle : α → α → Prop) (M N : Set α) : Prop :=
  ∀ x ∈ M, inQle qle x N

/-- Quasi_Order.thy: `seteq_qle` (`M =≼ N ≡ M ⊆≼ N ∧ N ⊆≼ M`). -/
def seteqQle (qle : α → α → Prop) (M N : Set α) : Prop :=
  subseteqQle qle M N ∧ subseteqQle qle N M

variable {qle : α → α → Prop}

end Kepler.Graphs
end

/-! ### Section: `RotationLemmas` -/
section
namespace Kepler.Graphs

variable {α β : Type _}

/-- PlaneGraphIso.thy: congs (`F₁ ≅ F₂ ≡ ∃n. F₂ = rotate n F₁`). -/
def cong (xs ys : List α) : Prop := ∃ n, ys = xs.rotate n

/-- PlaneGraphIso.thy: congs_refl -/
theorem cong_refl (xs : List α) : cong xs xs :=
  ⟨0, (List.rotate_zero xs).symm⟩

/-- PlaneGraphIso.thy: congs_sym -/
theorem cong_sym {xs ys : List α} (h : cong xs ys) : cong ys xs := by
  obtain ⟨n, rfl⟩ := h
  by_cases hx : xs = []
  · subst hx
    exact ⟨0, by simp⟩
  · refine ⟨xs.length - n % xs.length, ?_⟩
    rw [List.rotate_rotate]
    have hl : 0 < xs.length := List.length_pos_iff.mpr hx
    have hlt : n % xs.length < xs.length := Nat.mod_lt _ hl
    have hsum : n + (xs.length - n % xs.length) = xs.length * (n / xs.length + 1) := by
      rw [Nat.mul_succ]
      have hdm := Nat.div_add_mod n xs.length
      omega
    rw [hsum, List.rotate_length_mul]

/-- PlaneGraphIso.thy: congs_trans -/
theorem cong_trans {xs ys zs : List α} (h1 : cong xs ys) (h2 : cong ys zs) : cong xs zs := by
  obtain ⟨n, rfl⟩ := h1
  obtain ⟨m, rfl⟩ := h2
  exact ⟨n + m, by rw [List.rotate_rotate]⟩

/-- PlaneGraphIso.thy: congs_length -/
theorem cong_length {xs ys : List α} (h : cong xs ys) : xs.length = ys.length := by
  obtain ⟨n, rfl⟩ := h
  rw [List.length_rotate]

/-- PlaneGraphIso.thy: congs_pres_nodes (membership form) -/
theorem cong_mem {xs ys : List α} (h : cong xs ys) {a : α} : a ∈ xs ↔ a ∈ ys := by
  obtain ⟨n, rfl⟩ := h
  exact List.mem_rotate.symm

/-- PlaneGraphIso.thy: congs_map -/
theorem cong_map {xs ys : List α} (f : α → β) (h : cong xs ys) :
    cong (xs.map f) (ys.map f) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, List.map_rotate f xs n⟩

section RotateTo

variable [BEq α] [LawfulBEq α]

end RotateTo

end Kepler.Graphs
end

/-! ### Section: `PlaneGraphIso` -/
section
namespace Kepler.Graphs

variable {α β γ : Type _}

/-- PlaneGraphIso.thy: `'a fgraph = 'a list list`. -/
abbrev fgraph (α : Type _) := List (List α)

/-- PlaneGraphIso.thy: `'a Fgraph = 'a list set`. -/
abbrev Fgraph (α : Type _) := Set (List α)

section CongExtras

/-- Injectivity of `map f` under pointwise injectivity on the members.
(Isabelle's `map_inj_on`, with `inj_on f (set l₁ ∪ set l₂)` unfolded.) -/
theorem map_inj_on {f : α → β} {l₁ l₂ : List α}
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₂, f a₁ = f a₂ → a₁ = a₂)
    (h : l₁.map f = l₂.map f) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.map_eq_nil_iff.mp h.symm).symm
  | cons a as ih =>
    cases l₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hb, hbs⟩ := h
      have hab : a = b := hinj a (by simp) b (by simp) hb
      subst hab
      rw [ih (fun a₁ h₁ a₂ h₂ hh =>
        hinj a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂) hh) hbs]

/-- PlaneGraphIso.thy: `list_cong_rev_iff` -/
theorem list_cong_rev_iff {xs ys : List α} : cong xs.reverse ys.reverse ↔ cong xs ys := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨xs.length - n % xs.length, by
      rw [← List.reverse_reverse ys, h, List.reverse_rotate, List.reverse_reverse,
        List.length_reverse]⟩
  · rintro ⟨n, h⟩
    exact ⟨xs.length - n % xs.length, by rw [h, List.reverse_rotate]⟩

/-- PlaneGraphIso.thy: `congs_map_eq_iff` (injectivity hypothesis unfolded). -/
theorem cong_map_eq_iff {f : α → β} {xs ys : List α}
    (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ ys, f a₁ = f a₂ → a₁ = a₂) :
    cong (xs.map f) (ys.map f) ↔ cong xs ys := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, map_inj_on (f := f) (l₁ := ys) (l₂ := xs.rotate n) ?_ ?_⟩
    · intro a₁ h₁ a₂ h₂ hh
      exact (hinj a₂ (List.mem_rotate.mp h₂) a₁ h₁ hh.symm).symm
    · exact h.trans (List.map_rotate f xs n).symm
  · exact cong_map f

end CongExtras

section HomIso

/-- PlaneGraphIso.thy: `is_pr_Hom`.  Translation of
`(map φ ` Fs₁)//{≅} = Fs₂//{≅}`, unfolded to the class-free characterization
described in the file header. -/
def isProperHom (φ : α → β) (Fs₁ : Fgraph α) (Fs₂ : Fgraph β) : Prop :=
  (∀ F ∈ Fs₁, ∃ F' ∈ Fs₂, cong (F.map φ) F') ∧ (∀ F' ∈ Fs₂, ∃ F ∈ Fs₁, cong (F.map φ) F')

/-- PlaneGraphIso.thy: `is_pr_Iso`. -/
def isProperIso (φ : α → β) (Fs₁ : Fgraph α) (Fs₂ : Fgraph β) : Prop :=
  isProperHom φ Fs₁ Fs₂ ∧ Set.InjOn φ (⋃ F ∈ Fs₁, {v | v ∈ F})

/-- PlaneGraphIso.thy: `inj_on (λxs. {xs}//{≅}) (set Fs)`, in class-free form:
no two distinct members of `Fs` are congruent. -/
def noncong (Fs : fgraph α) : Prop := ∀ F₁ ∈ Fs, ∀ F₂ ∈ Fs, cong F₁ F₂ → F₁ = F₂

/-- PlaneGraphIso.thy: `is_pr_Hom_trans` -/
theorem is_pr_Hom_trans {f : α → β} {g : β → γ} {A : Fgraph α} {B : Fgraph β} {C : Fgraph γ}
    (hf : isProperHom f A B) (hg : isProperHom g B C) : isProperHom (g ∘ f) A C := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  constructor
  · intro F hF
    obtain ⟨Fb, hFb, hc⟩ := hf1 F hF
    obtain ⟨Fc, hFc, hc'⟩ := hg1 Fb hFb
    exact ⟨Fc, hFc, cong_trans (by simpa [List.map_map] using cong_map g hc) hc'⟩
  · intro Fc hFc
    obtain ⟨Fb, hFb, hc⟩ := hg2 Fc hFc
    obtain ⟨Fa, hFa, hc'⟩ := hf2 Fb hFb
    exact ⟨Fa, hFa, cong_trans (by simpa [List.map_map] using cong_map g hc') hc⟩

/-- PlaneGraphIso.thy: `is_pr_Hom_rev` -/
theorem is_pr_Hom_rev {φ : α → β} {A : Fgraph α} {B : Fgraph β}
    (h : isProperHom φ A B) : isProperHom φ (List.reverse '' A) (List.reverse '' B) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro F ⟨F₀, hF₀, rfl⟩
    obtain ⟨F', hF', hc⟩ := h1 F₀ hF₀
    exact ⟨F'.reverse, ⟨F', hF', rfl⟩, by
      rw [List.map_reverse]; exact list_cong_rev_iff.mpr hc⟩
  · rintro F' ⟨F'₀, hF'₀, rfl⟩
    obtain ⟨F, hF, hc⟩ := h2 F'₀ hF'₀
    exact ⟨F.reverse, ⟨F, hF, rfl⟩, by
      rw [List.map_reverse]; exact list_cong_rev_iff.mpr hc⟩

/-- PlaneGraphIso.thy: `pr_Hom_pres_nodes` -/
theorem pr_Hom_pres_nodes {φ : α → β} {Fs₁ : Fgraph α} {Fs₂ : Fgraph β}
    (h : isProperHom φ Fs₁ Fs₂) :
    φ '' (⋃ F ∈ Fs₁, {v | v ∈ F}) = ⋃ F ∈ Fs₂, {v | v ∈ F} := by
  obtain ⟨h1, h2⟩ := h
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv ⊢
    obtain ⟨F, hF, hvF⟩ := hv
    obtain ⟨F', hF', hc⟩ := h1 F hF
    exact ⟨F', hF', (cong_mem hc).mp (List.mem_map_of_mem hvF)⟩
  · intro hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx
    obtain ⟨F', hF', hxF'⟩ := hx
    obtain ⟨F, hF, hc⟩ := h2 F' hF'
    have hxm : x ∈ F.map φ := (cong_mem hc).mpr hxF'
    obtain ⟨v, hvF, rfl⟩ := List.mem_map.mp hxm
    exact ⟨v, by simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨F, hF, hvF⟩, rfl⟩

/-- Node set of a face-set is unchanged by reversing every face. -/
theorem biUnion_reverse_image (G : Fgraph α) :
    (⋃ F ∈ List.reverse '' G, {v | v ∈ F}) = ⋃ F ∈ G, {v | v ∈ F} := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨F, ⟨F₀, hF₀, rfl⟩, hv⟩
    exact ⟨F₀, hF₀, List.mem_reverse.mp hv⟩
  · rintro ⟨F, hF, hv⟩
    exact ⟨F.reverse, ⟨F, hF, rfl⟩, List.mem_reverse.mpr hv⟩

/-- PlaneGraphIso.thy: `image_image_id_if` for `rev`. -/
theorem reverse_image_reverse_image (G : Fgraph α) :
    List.reverse '' (List.reverse '' G) = G := by
  rw [Set.image_image]
  ext F
  constructor
  · rintro ⟨F₀, hF₀, h⟩
    simp only [List.reverse_reverse] at h
    rw [← h]; exact hF₀
  · intro hF
    exact ⟨F, hF, by simp⟩

/-- Composition of proper isomorphisms (auxiliary for `iso_fgraph_trans`). -/
theorem is_pr_Iso_trans {φ : α → β} {φ' : β → γ} {A : Fgraph α} {B : Fgraph β} {C : Fgraph γ}
    (hφ : isProperIso φ A B) (hφ' : isProperIso φ' B C) : isProperIso (φ' ∘ φ) A C := by
  obtain ⟨hH, hinj⟩ := hφ
  obtain ⟨hH', hinj'⟩ := hφ'
  refine ⟨is_pr_Hom_trans hH hH', ?_⟩
  apply hinj'.comp hinj
  intro x hx
  have hxim : φ x ∈ φ '' (⋃ F ∈ A, {v | v ∈ F}) := Set.mem_image_of_mem φ hx
  rwa [pr_Hom_pres_nodes hH] at hxim

end HomIso

section ImproperIso

/-- PlaneGraphIso.thy: `is_Iso` (improper isomorphisms: proper, or proper onto
the reversed faces). -/
def isIsoFaceSet (φ : α → β) (Fs₁ : Fgraph α) (Fs₂ : Fgraph β) : Prop :=
  isProperIso φ Fs₁ Fs₂ ∨ isProperIso φ Fs₁ (List.reverse '' Fs₂)

/-- PlaneGraphIso.thy: `is_iso`. -/
def isIsoFaceList (φ : α → β) (Fs₁ : fgraph α) (Fs₂ : fgraph β) : Prop :=
  isIsoFaceSet φ {F | F ∈ Fs₁} {F | F ∈ Fs₂}

/-- PlaneGraphIso.thy: `iso_fgraph` (`≃`). -/
def isoFgraph (g₁ g₂ : fgraph α) : Prop := ∃ φ, isIsoFaceList φ g₁ g₂

/-- PlaneGraphIso.thy: `≃` on fgraphs. -/
scoped infixl:60 " ≃ " => Kepler.Graphs.isoFgraph

/-- PlaneGraphIso.thy: `iso_fgraph_trans` -/
theorem iso_fgraph_trans {f g h : fgraph α} (hfg : f ≃ g) (hgh : g ≃ h) : f ≃ h := by
  obtain ⟨φ, hφ⟩ := hfg
  obtain ⟨φ', hφ'⟩ := hgh
  unfold isIsoFaceList isIsoFaceSet at hφ hφ'
  rcases hφ with hφ | hφ <;> rcases hφ' with hφ' | hφ'
  · exact ⟨φ' ∘ φ, Or.inl (is_pr_Iso_trans hφ hφ')⟩
  · exact ⟨φ' ∘ φ, Or.inr (is_pr_Iso_trans hφ hφ')⟩
  · -- φ : f → rev '' g, φ' : g → h
    have hH : isProperHom (φ' ∘ φ) {F | F ∈ f} (List.reverse '' {F | F ∈ h}) :=
      is_pr_Hom_trans hφ.1 (is_pr_Hom_rev hφ'.1)
    have hinj : Set.InjOn (φ' ∘ φ) (⋃ F ∈ {F | F ∈ f}, {v | v ∈ F}) := by
      apply hφ'.2.comp hφ.2
      intro x hx
      have hxim : φ x ∈ φ '' (⋃ F ∈ {F | F ∈ f}, {v | v ∈ F}) := Set.mem_image_of_mem φ hx
      rw [pr_Hom_pres_nodes hφ.1, biUnion_reverse_image] at hxim
      exact hxim
    exact ⟨φ' ∘ φ, Or.inr ⟨hH, hinj⟩⟩
  · -- φ : f → rev '' g, φ' : g → rev '' h
    have h1 : isProperHom φ' (List.reverse '' {F | F ∈ g}) {F | F ∈ h} := by
      have hh := is_pr_Hom_rev hφ'.1
      rwa [reverse_image_reverse_image] at hh
    have hinj : Set.InjOn (φ' ∘ φ) (⋃ F ∈ {F | F ∈ f}, {v | v ∈ F}) := by
      apply hφ'.2.comp hφ.2
      intro x hx
      have hxim : φ x ∈ φ '' (⋃ F ∈ {F | F ∈ f}, {v | v ∈ F}) := Set.mem_image_of_mem φ hx
      rw [pr_Hom_pres_nodes hφ.1, biUnion_reverse_image] at hxim
      exact hxim
    exact ⟨φ' ∘ φ, Or.inl ⟨is_pr_Hom_trans hφ.1 h1, hinj⟩⟩

/-- PlaneGraphIso.thy: `qle_gr.in_qle` (`∈ₛ`). -/
def inIso (x : fgraph α) (M : Set (fgraph α)) : Prop := inQle isoFgraph x M

/-- PlaneGraphIso.thy: `qle_gr.subseteq_qle` (`⊆ₛ`). -/
def subsetIso (M N : Set (fgraph α)) : Prop := subseteqQle isoFgraph M N

/-- PlaneGraphIso.thy: `qle_gr.seteq_qle` (`=ₛ`). -/
def seteqIso (M N : Set (fgraph α)) : Prop := seteqQle isoFgraph M N

/-- `∈ₛ` from PlaneGraphIso.thy. -/
scoped infix:60 " ∈ₛ " => Kepler.Graphs.inIso
/-- `⊆ₛ` from PlaneGraphIso.thy. -/
scoped infix:60 " ⊆ₛ " => Kepler.Graphs.subsetIso
/-- `=ₛ` from PlaneGraphIso.thy. -/
scoped infix:60 " =ₛ " => Kepler.Graphs.seteqIso

end ImproperIso

section IsoCons

variable [BEq β] [LawfulBEq β]

end IsoCons

section MapLayer

/-- Isabelle's partial maps `'a ⇀ 'b` as functions into `Option`.
`map_of`: earlier entries override later ones
(Isabelle: `map_of ((x,y)#ps) = (map_of ps)(x ↦ y)`). -/
def mapOf [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (x, y) :: ps, z => if z = x then some y else mapOf ps z

@[simp] theorem mapOf_nil [DecidableEq α] (x : α) :
    mapOf ([] : List (α × β)) x = none := rfl

end MapLayer

section CompatMerge

end CompatMerge

section IsoTest

/-- `set (map rev g₂) = rev '' set g₂`. -/
theorem set_map_reverse (Fs : fgraph α) :
    {F | F ∈ Fs.map List.reverse} = List.reverse '' {F | F ∈ Fs} := by
  ext F
  constructor
  · intro h
    obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp h
    exact ⟨F₀, hF₀, rfl⟩
  · rintro ⟨F₀, hF₀, rfl⟩
    exact List.mem_map_of_mem hF₀

end IsoTest

end Kepler.Graphs
end
