/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.BingSpace
public import LeanPool.TopologyByExample.Theorems.Morita.Pairs

/-!
# Chiba–Przymusiński–Rudin, Proposition 1: the separation and the sets `V_σ`

This file carries out the first steps of the proof of Proposition 1 of K. Chiba,
T. C. Przymusiński and M. E. Rudin, *Normality of product spaces and Morita's conjectures*,
Topology Appl. 22 (1986), 19–32.

Let `Y` be a `T₁` space, let `P` be the type of pairs `(x, U)` with `U` open and `x ∈ U`, and let
`H = BingCPR P` be the modified Bing space over `P`. Assume `Y × H` is normal. The two sets
`K₀ = {(x, f_(x,U))}` and `K₁ = ⋃ (Y ∖ U) × {f_(x,U)}` are closed and disjoint, so there is an
open `V ⊇ K₀` whose closure misses `K₁`. From `V` we define, for `y ∈ Y` and a finite partial
function `σ`,

* `Γ_y`: the partial functions `γ` with `{y} × B_γ` disjoint from the closure of `V`;
* `V'_σ`: the points `y` such that `σ` is incompatible with every member of `Γ_y`;
* `V_σ`: the interior of `V'_σ`;
* `σ ∈ Σ_y`: `y ∈ V_σ` and `y ∉ V_τ` for every proper restriction `τ` of `σ`.

The main result here is the paper's Fact (3): for every `x ∈ U` with `U` open there is
`σ_(x,U) ∈ Σ_x` with `x ∈ V_σ` and the closure of `V'_σ` contained in `U`; we also record that
`σ_(x,U)` is a restriction of `f_(x,U)`, which the paper's argument uses. We also prove the order
facts about finite partial functions used later: extension is antisymmetric, and a finite partial
function has finitely many restrictions.

This part follows the paper's proof. The closedness of `K₀` and `K₁`, the monotonicity of `V_σ`,
the restriction property (c) of Fact (3) and the order facts are details supplied by us; nothing
here is claimed to be new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita.Prop1Facts

open BingCPR

/-! ### Finite partial functions -/

section Sig

variable {P : Type}

/-- The empty partial function. -/
def emptySig : Sig P := ⟨fun _ ↦ none, by simp⟩

/-- Extension of finite partial functions is antisymmetric. -/
theorem sig_le_antisymm {σ τ : Sig P} (h₁ : σ ≤ τ) (h₂ : τ ≤ σ) : σ = τ := by
  ext A : 2
  cases hσ : σ.toFun A with
  | none =>
    cases hτ : τ.toFun A with
    | none => rfl
    | some b => rw [h₂ A b hτ] at hσ; cases hσ
  | some b => exact (h₁ A b hσ).symm

/-- Strict extension is extension by a different partial function. -/
theorem sig_lt_iff {σ τ : Sig P} : τ < σ ↔ τ ≤ σ ∧ τ ≠ σ := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun h ↦ ⟨h.1, fun he ↦ h.2 (he ▸ le_rfl)⟩,
    fun h ↦ ⟨h.1, fun h' ↦ h.2 (sig_le_antisymm h.1 h')⟩⟩

/-- A set of partial functions whose domains lie in a fixed finite set is finite. -/
theorem finite_of_dom_subset {s : Set (Sig P)} (d : Finset (Set P))
    (h : ∀ σ ∈ s, ∀ A, σ.toFun A ≠ none → A ∈ d) : s.Finite := by
  have : Finite s := Finite.of_injective (fun σ : s ↦ fun A : d ↦ σ.val.toFun A) (by
    rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ he
    apply Subtype.ext
    ext A : 2
    by_cases hA : A ∈ d
    · exact congrFun he ⟨A, hA⟩
    · rw [not_ne_iff.1 (mt (h σ hσ A) hA), not_ne_iff.1 (mt (h τ hτ A) hA)])
  exact Set.toFinite s

/-- A finite partial function has finitely many restrictions. -/
theorem finite_le (σ : Sig P) : {τ | τ ≤ σ}.Finite := by
  refine finite_of_dom_subset σ.domFinset fun τ hτ A hA ↦ ?_
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hA
  exact Sig.mem_domFinset_of_eq_some (hτ A b hb)

/-- Finitely many partial functions have a given domain. -/
theorem finite_domFinset_eq (d : Finset (Set P)) : {σ : Sig P | σ.domFinset = d}.Finite :=
  finite_of_dom_subset d fun σ hσ _ hA ↦ (show σ.domFinset = d from hσ) ▸
    Sig.mem_domFinset.2 hA

open Classical in
/-- The restriction of `σ` to its domain minus the coordinate `A`. -/
def sigErase (σ : Sig P) (A : Set P) : Sig P where
  toFun B := if B = A then none else σ.toFun B
  finite_dom := σ.finite_dom.subset fun B hB ↦ by
    by_cases h : B = A
    · simp [h] at hB
    · simpa [h] using hB

/-- The value of `sigErase σ A` off `A`. -/
theorem sigErase_toFun_of_ne {σ : Sig P} {A B : Set P} (h : B ≠ A) :
    (sigErase σ A).toFun B = σ.toFun B := by
  simp [sigErase, h]

/-- Erasing a coordinate of the domain gives a strict restriction. -/
theorem sigErase_lt {σ : Sig P} {A : Set P} (hA : σ.toFun A ≠ none) : sigErase σ A < σ := by
  refine lt_iff_le_not_ge.2 ⟨fun B b hb ↦ ?_, fun h ↦ ?_⟩
  · by_cases h : B = A
    · simp [sigErase, h] at hb
    · rwa [sigErase_toFun_of_ne h] at hb
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hA
    have := h A b hb
    simp [sigErase] at this

/-- A restriction of a partial function compatible with `γ` is compatible with `γ`. -/
theorem compatible_of_le {τ σ γ : Sig P} (h : τ ≤ σ) (hc : σ.Compatible γ) : τ.Compatible γ :=
  fun A b c hb hc' ↦ hc A b c (h A b hb) hc'

end Sig

/-! ### The sets `Γ_y`, `V'_σ`, `V_σ` and `Σ_y` -/

section Sets

variable {Y P : Type} [TopologicalSpace Y] (V : Set (Y × BingCPR P))

/-- `Γ_y`: the partial functions `γ` such that `{y} × B_γ` misses the closure of `V`. -/
def gammaSet (y : Y) : Set (Sig P) := {γ | ∀ h ∈ basic γ, (y, h) ∉ closure V}

/-- `V'_σ`: the points `y` such that `σ` is incompatible with every member of `Γ_y`. -/
def preV (σ : Sig P) : Set Y := {y | ∀ γ ∈ gammaSet V y, ¬ σ.Compatible γ}

/-- `V_σ`: the interior of `V'_σ`. -/
def intV (σ : Sig P) : Set Y := interior (preV V σ)

/-- `σ ∈ Σ_y`: `y ∈ V_σ` and `y ∉ V_τ` for every proper restriction `τ` of `σ`. -/
def MinAt (y : Y) (σ : Sig P) : Prop := y ∈ intV V σ ∧ ∀ τ < σ, y ∉ intV V τ

/-- Each `V_σ` is open. -/
theorem isOpen_intV (σ : Sig P) : IsOpen (intV V σ) := isOpen_interior

/-- `V_σ ⊆ V'_σ`. -/
theorem intV_subset_preV (σ : Sig P) : intV V σ ⊆ preV V σ := interior_subset

/-- `V'_σ` grows when `σ` is extended. -/
theorem preV_mono {τ σ : Sig P} (h : τ ≤ σ) : preV V τ ⊆ preV V σ :=
  fun _ hy γ hγ hc ↦ hy γ hγ (compatible_of_le h hc)

/-- `V_σ` grows when `σ` is extended. -/
theorem intV_mono {τ σ : Sig P} (h : τ ≤ σ) : intV V τ ⊆ intV V σ :=
  interior_mono (preV_mono V h)

end Sets

/-! ### The separation `K₀`, `K₁` -/

/-- The point–open-set pairs `(x, U)` of `Y`, with `U` open and `x ∈ U`. -/
abbrev Pair (Y : Type) [TopologicalSpace Y] : Type := {q : Y × Set Y // q.1 ∈ q.2 ∧ IsOpen q.2}

variable {Y : Type} [TopologicalSpace Y]

/-- The pair of `x ∈ U` with `U` open. -/
def pair {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) : Pair Y := ⟨(x, U), hx, hU⟩

/-- `K₀ = {(x, f_(x,U))}`. -/
def K0 (Y : Type) [TopologicalSpace Y] : Set (Y × BingCPR (Pair Y)) :=
  {z | ∃ q : Pair Y, z = (q.val.1, point q)}

/-- `K₁ = ⋃ (Y ∖ U) × {f_(x,U)}`. -/
def K1 (Y : Type) [TopologicalSpace Y] : Set (Y × BingCPR (Pair Y)) :=
  {z | ∃ q : Pair Y, z.2 = point q ∧ z.1 ∉ q.val.2}

/-- A subset of `Y × H` lying over the labels is closed when each of its fibres over a label is
closed. -/
theorem isClosed_of_fiber {P : Type} {S : Set (Y × BingCPR P)}
    (hS : ∀ z ∈ S, z.2 ∈ range point) (hf : ∀ p, IsClosed {y | (y, point p) ∈ S}) :
    IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨y, h⟩ hyh
  cases h with
  | fin τ =>
    refine ⟨univ ×ˢ {fin τ}, ?_, isOpen_univ.prod (isOpen_singleton_fin τ), ⟨trivial, rfl⟩⟩
    rintro ⟨y', h'⟩ ⟨-, hh'⟩ hS'
    obtain ⟨q, hq⟩ := hS _ hS'
    rw [mem_singleton_iff.1 hh'] at hq
    cases hq
  | point p =>
    refine ⟨{y | (y, point p) ∈ S}ᶜ ×ˢ basic (restrict p { {p} }), ?_,
      (hf p).isOpen_compl.prod (isOpen_basic _), ⟨hyh, point_mem_basic_restrict_self _ _⟩⟩
    rintro ⟨y', h'⟩ ⟨hy', hh'⟩ hS'
    obtain ⟨q, hq⟩ := hS _ hS'
    simp only at hq
    subst hq
    rw [point_mem_basic_restrict_singleton.1 hh'] at hS'
    exact hy' hS'

/-- `K₀` is closed. -/
theorem isClosed_K0 [T1Space Y] : IsClosed (K0 Y) := by
  refine isClosed_of_fiber (fun z ⟨q, hq⟩ ↦ ⟨q, by rw [hq]⟩) fun p ↦ ?_
  convert isClosed_singleton (x := p.val.1) using 1
  ext y
  change (∃ q : Pair Y, (y, point p) = (q.val.1, point q)) ↔ y = p.val.1
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨rfl, hq₂⟩ := Prod.mk.inj hq
    rw [point_injective hq₂]
  · rintro rfl
    exact ⟨p, rfl⟩

/-- `K₁` is closed. -/
theorem isClosed_K1 : IsClosed (K1 Y) := by
  refine isClosed_of_fiber (fun z ⟨q, hq, _⟩ ↦ ⟨q, hq.symm⟩) fun p ↦ ?_
  convert p.property.2.isClosed_compl using 1
  ext y
  simp only [K1, mem_compl_iff]
  constructor
  · rintro ⟨q, hq, hy⟩
    rwa [point_injective hq]
  · exact fun hy ↦ ⟨p, rfl, hy⟩

/-- `K₀` and `K₁` are disjoint. -/
theorem disjoint_K0_K1 : Disjoint (K0 Y) (K1 Y) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, rfl⟩ ⟨q', hq', hy⟩
  obtain rfl : q = q' := point_injective hq'
  exact hy q.property.1

/-- If `Y × H` is normal, some open `V ⊇ K₀` has closure disjoint from `K₁`. -/
theorem exists_open_sep [T1Space Y] (hN : NormalSpace (Y × BingCPR (Pair Y))) :
    ∃ V : Set (Y × BingCPR (Pair Y)), IsOpen V ∧ K0 Y ⊆ V ∧ Disjoint (closure V) (K1 Y) := by
  obtain ⟨V, hV, hKV, hcl⟩ := normal_exists_closure_subset (isClosed_K0 (Y := Y))
    isClosed_K1.isOpen_compl (subset_compl_iff_disjoint_right.2 disjoint_K0_K1)
  exact ⟨V, hV, hKV, subset_compl_iff_disjoint_right.1 hcl⟩

/-- A neighbourhood of `(y, f_p)` in `Y × H` contains a product of an open neighbourhood of `y`
and a basic set containing `f_p`. -/
theorem exists_prod_subset {P : Type} {O : Set (Y × BingCPR P)} {y : Y} {p : P}
    (hO : O ∈ 𝓝 (y, point p)) :
    ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ σ, point p ∈ basic σ ∧ W ×ˢ basic σ ⊆ O := by
  rw [nhds_prod_eq] at hO
  obtain ⟨⟨W, σ⟩, ⟨⟨hyW, hW⟩, hσ⟩, hsub⟩ :=
    ((nhds_basis_opens y).prod (nhds_point_basis p)).mem_iff.1 hO
  exact ⟨W, hW, hyW, σ, hσ, hsub⟩

/-! ### Fact (3) -/

section Fact3

variable {V : Set (Y × BingCPR (Pair Y))}

/-- **Fact (3)** of CPR Proposition 1. For `x ∈ U` with `U` open there is `σ ∈ Σ_x` with
`closure V'_σ ⊆ U` that is a restriction of `f_(x,U)`. -/
theorem exists_fact3 (hV : IsOpen V) (hK0 : K0 Y ⊆ V) (hK1 : Disjoint (closure V) (K1 Y))
    {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) :
    ∃ σ, MinAt V x σ ∧ closure (preV V σ) ⊆ U ∧ point (pair hx hU) ∈ basic σ := by
  set q := pair hx hU
  obtain ⟨W, hW, hxW, σ, hqσ, hWσ⟩ := exists_prod_subset (hV.mem_nhds (hK0 ⟨q, rfl⟩))
  have hcl : closure (preV V σ) ⊆ U := by
    have key : ∀ y ∉ U, ∃ W', IsOpen W' ∧ y ∈ W' ∧ Disjoint W' (preV V σ) := by
      intro y hy
      have hnot : (y, point q) ∉ closure V := fun h ↦ disjoint_left.1 hK1 h ⟨q, rfl, hy⟩
      obtain ⟨W', hW', hyW', σ', hqσ', hsub⟩ :=
        exists_prod_subset (isClosed_closure.isOpen_compl.mem_nhds hnot)
      refine ⟨W', hW', hyW', disjoint_left.2 fun z hz hzV ↦ hzV σ' (fun h hh ↦ hsub ⟨hz, hh⟩) ?_⟩
      exact basic_inter_nonempty_iff.1 ⟨point q, hqσ, hqσ'⟩
    intro z hz
    by_contra hzU
    obtain ⟨W', hW', hzW', hd⟩ := key z hzU
    obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff.1 hz W' hW' hzW'
    exact disjoint_left.1 hd hw₁ hw₂
  have hxσ : x ∈ intV V σ := by
    refine mem_interior.2 ⟨W, fun z hz γ hγ hc ↦ ?_, hW, hxW⟩
    exact hγ _ (fin_union_mem_inter hc).2
      (subset_closure (hWσ ⟨hz, (fin_union_mem_inter hc).1⟩))
  obtain ⟨τ, hτσ, hmin⟩ := ((finite_le σ).inter_of_left {τ | x ∈ intV V τ}).exists_le_minimal
    (mem_inter (le_refl σ) hxσ)
  refine ⟨τ, ⟨hmin.prop.2, fun ρ hρ hxρ ↦ ?_⟩, (closure_mono (preV_mono V hτσ)).trans hcl,
    basic_anti hτσ hqσ⟩
  exact (lt_iff_le_not_ge.1 hρ).2 (hmin.2 ⟨(lt_iff_le_not_ge.1 hρ).1.trans hτσ, hxρ⟩
    (lt_iff_le_not_ge.1 hρ).1)

/-- The properties required of `σ_(x,U)`. -/
def SigSpec (V : Set (Y × BingCPR (Pair Y))) (x : Y) (U : Set Y) (σ : Sig (Pair Y)) : Prop :=
  MinAt V x σ ∧ closure (preV V σ) ⊆ U ∧
    ∀ (hx : x ∈ U) (hU : IsOpen U), point (pair hx hU) ∈ basic σ

open Classical in
/-- The chosen `σ_(x,U)`: a partial function as in Fact (3) when one exists (in particular when
`x ∈ U` and `U` is open), and the empty partial function otherwise. -/
def sig (V : Set (Y × BingCPR (Pair Y))) (x : Y) (U : Set Y) : Sig (Pair Y) :=
  if h : ∃ σ, SigSpec V x U σ then h.choose else emptySig

/-- `σ_(x,U)` satisfies Fact (3) for `x ∈ U` with `U` open. -/
theorem sig_spec (hV : IsOpen V) (hK0 : K0 Y ⊆ V) (hK1 : Disjoint (closure V) (K1 Y))
    {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) : SigSpec V x U (sig V x U) := by
  have h : ∃ σ, SigSpec V x U σ := by
    obtain ⟨σ, h₁, h₂, h₃⟩ := exists_fact3 hV hK0 hK1 hx hU
    exact ⟨σ, h₁, h₂, fun _ _ ↦ h₃⟩
  simp only [sig, h, ↓reduceDIte]
  exact h.choose_spec

/-- Fact (3)(a): `σ_(x,U) ∈ Σ_x`. -/
theorem sig_minAt (hV : IsOpen V) (hK0 : K0 Y ⊆ V) (hK1 : Disjoint (closure V) (K1 Y))
    {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) : MinAt V x (sig V x U) :=
  (sig_spec hV hK0 hK1 hx hU).1

/-- Fact (3)(b): `closure V'_σ ⊆ U` for `σ = σ_(x,U)`. -/
theorem closure_preV_sig_subset (hV : IsOpen V) (hK0 : K0 Y ⊆ V)
    (hK1 : Disjoint (closure V) (K1 Y)) {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) :
    closure (preV V (sig V x U)) ⊆ U :=
  (sig_spec hV hK0 hK1 hx hU).2.1

/-- Fact (3)(b): `closure V_σ ⊆ U` for `σ = σ_(x,U)`. -/
theorem closure_intV_sig_subset (hV : IsOpen V) (hK0 : K0 Y ⊆ V)
    (hK1 : Disjoint (closure V) (K1 Y)) {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) :
    closure (intV V (sig V x U)) ⊆ U :=
  (closure_mono (intV_subset_preV V _)).trans (closure_preV_sig_subset hV hK0 hK1 hx hU)

/-- Fact (3)(c): `σ_(x,U)` is a restriction of `f_(x,U)`. -/
theorem point_mem_basic_sig (hV : IsOpen V) (hK0 : K0 Y ⊆ V)
    (hK1 : Disjoint (closure V) (K1 Y)) {x : Y} {U : Set Y} (hx : x ∈ U) (hU : IsOpen U) :
    point (pair hx hU) ∈ basic (sig V x U) :=
  (sig_spec hV hK0 hK1 hx hU).2.2 hx hU

end Fact3

end TopologyByExample.Morita.Prop1Facts
