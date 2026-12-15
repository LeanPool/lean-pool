/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P103.Def
public import LeanPool.Dart.Proofs.RingProperties.P101.Def

/-! # Finitely cogenerated modules

A module `M` is *finitely cogenerated* when every family of submodules with zero intersection
has a finite subfamily with zero intersection. This is the module-level content of `P103`
(`PROP_000103`), which imposes the condition on `R` as a module over itself.

The `FinitelyCogenerated` predicate is defined here, once, together
with the general theory that the `LOG_*` files need:

* `isFinitelyCogenerated_of_isArtinian` — **an Artinian module is finitely cogenerated**
  (the workhorse, with an unrestricted index type), and its packaging
  `P103_left_of_isArtinianRing` against `P103`;
* `IsFinitelyCogenerated.submodule` — finite cogeneration passes to submodules;
* `Module.finite_of_isSemisimpleModule_of_isFinitelyCogenerated` — a semisimple finitely
  cogenerated module is finitely generated, hence
* `fg_socle_of_P103` — the socle of a finitely cogenerated ring is finitely generated
  (the `P103 ⟹ P99` half of `LOG_000212`).

The essentiality half (`P103 ⟹ P101`) lives in `DartLean/Slop/RingTheorems/T86.lean` as
`essSocle_of_finitelyCogenerated`, moved here from `T86.lean`; the ring-level chain of
edit. -/

@[expose] public section

universe u v

namespace DartLean



/-- `M` is **finitely cogenerated** as an `R`-module: every family of submodules with zero
intersection has a finite subfamily with zero intersection.

The index type is quantified at `Type v`, the universe of `M` (equivalently of
`Submodule R M`). This is no loss of generality — only the *image* of a family in
`Submodule R M` matters, so a family indexed by any type can be reindexed by a subset of
`Submodule R M` — and it is exactly the convention `P103` uses, so that
`P103.left R` and `IsFinitelyCogenerated R R` are the same statement
(`P103_left_iff_isFinitelyCogenerated`, an `Iff.rfl`). -/
def IsFinitelyCogenerated (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] :
    Prop :=
  ∀ (ι : Type v) (N : ι → Submodule R M), (⨅ i, N i) = ⊥ → ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥

/-- `P103` *is* finite cogeneration of `R` as a left module over itself, on the nose. -/
theorem P103_left_iff_isFinitelyCogenerated (R : Type u) [Ring R] :
    P103.left R ↔ IsFinitelyCogenerated R R := Iff.rfl

section Artinian

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- **An Artinian module is finitely cogenerated**: if a family of submodules of `M` has zero
intersection, then some finite subfamily already has zero intersection.

The proof is the classical minimality argument: the set of *finite* subintersections is nonempty,
so by `IsArtinian.set_has_minimal` it has a minimal element `⨅ i ∈ s, N i`; adjoining any index
`j` to `s` can only shrink it, so by minimality it does not shrink, i.e. `⨅ i ∈ s, N i ≤ N j` for
every `j`. Hence `⨅ i ∈ s, N i ≤ ⨅ i, N i = ⊥`.

The index type `ι` is unconstrained (any universe), as is the universe of `M`; see
`IsFinitelyCogenerated.of_isArtinian` for the packaged form. -/
theorem isFinitelyCogenerated_of_isArtinian [IsArtinian R M] {ι : Type*}
    (N : ι → Submodule R M) (hN : (⨅ i, N i) = ⊥) : ∃ s : Finset ι, (⨅ i ∈ s, N i) = ⊥ := by
  classical
  obtain ⟨-, ⟨s, rfl⟩, hmin⟩ :=
    IsArtinian.set_has_minimal (Set.range (fun s : Finset ι => ⨅ i ∈ s, N i)) ⟨_, ⟨∅, rfl⟩⟩
  refine ⟨s, le_bot_iff.mp ?_⟩
  rw [← hN]
  refine le_iInf fun j => ?_
  have hle : (⨅ i ∈ insert j s, N i) ≤ ⨅ i ∈ s, N i :=
    le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_insert_of_mem hi)
  have heq : (⨅ i ∈ insert j s, N i) = ⨅ i ∈ s, N i :=
    hle.eq_of_not_lt (hmin _ ⟨insert j s, rfl⟩)
  rw [← heq]
  exact iInf₂_le j (Finset.mem_insert_self j s)

/-- An Artinian module is finitely cogenerated (packaged form). -/
theorem IsFinitelyCogenerated.of_isArtinian [IsArtinian R M] : IsFinitelyCogenerated R M :=
  fun _ N hN => isFinitelyCogenerated_of_isArtinian N hN

end Artinian

/-- **A left Artinian ring is finitely cogenerated as a left module over itself** (`P103.left`).

This is `isFinitelyCogenerated_of_isArtinian` at `M = R`, packaged against the property `P103`;
`Ideal R` is `Submodule R R` and `IsArtinianRing R` is `IsArtinian R R` by definition, so no
transport is needed. -/
theorem P103_left_of_isArtinianRing (R : Type u) [Ring R] [IsArtinianRing R] : P103.left R :=
  fun _ N hN => isFinitelyCogenerated_of_isArtinian N hN

section Submodule

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Finite cogeneration passes to submodules: push a family of submodules of `S` forward along
`S.subtype`, apply finite cogeneration in `M`, and pull the resulting finite subfamily back. -/
theorem IsFinitelyCogenerated.submodule (h : IsFinitelyCogenerated R M) (S : Submodule R M) :
    IsFinitelyCogenerated R S := by
  intro ι P hP
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨∅, le_bot_iff.mp ?_⟩
    rw [← hP]
    exact le_iInf fun i => (hι.false i).elim
  · have hmap : (⨅ i, Submodule.map S.subtype (P i)) = ⊥ := by
      refine le_bot_iff.mp fun x hx => ?_
      rw [Submodule.mem_iInf] at hx
      obtain ⟨y, hy, rfl⟩ := hx hι.some
      have hy' : y ∈ ⨅ i, P i := by
        refine Submodule.mem_iInf _ |>.mpr fun i => ?_
        obtain ⟨z, hz, hzy⟩ := hx i
        rwa [show z = y from Subtype.ext hzy] at hz
      rw [hP] at hy'
      simpa using congrArg (Subtype.val) (Submodule.mem_bot R |>.mp hy')
    obtain ⟨s, hs⟩ := h ι (fun i => Submodule.map S.subtype (P i)) hmap
    refine ⟨s, le_bot_iff.mp fun y hy => ?_⟩
    have hy' : ∀ i ∈ s, y ∈ P i := fun i hi =>
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy i) hi
    have : (y : M) ∈ ⨅ i ∈ s, Submodule.map S.subtype (P i) :=
      (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi =>
        ⟨y, hy' i hi, rfl⟩
    rw [hs] at this
    exact Submodule.mem_bot R |>.mpr (Subtype.ext (Submodule.mem_bot R |>.mp this))

end Submodule

section Semisimple

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

/-- A simple submodule is cyclic, hence finitely generated. -/
theorem fg_of_isSimpleModule (m : Submodule R M) (hm : IsSimpleModule R m) : m.FG := by
  have hsm : IsSimpleModule R m := hm
  have hnt : Nontrivial m := IsSimpleModule.nontrivial R m
  obtain ⟨y, hy⟩ := exists_ne (0 : m)
  have : Module.Finite R m :=
    Module.finite_def.mpr ⟨{y}, by
      rw [Finset.coe_singleton]
      exact IsSimpleModule.span_singleton_eq_top R hy⟩
  exact Module.Finite.iff_fg.mp this

/-- **A semisimple finitely cogenerated module is finitely generated.**

Write `M = ⨁ (p : s) p` with `s` a set of simple submodules (Mathlib's
`IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top` plus
`iSupIndep.dfinsupp_lsum_injective`, which makes
`L : (Π₀ p : s, p) →ₗ[R] M` injective with range `⊤`). Apply finite cogeneration to the family
`N p := L '' ker (DFinsupp.lapply p)` of "vanishing `p`-th coordinate" submodules, whose
intersection is `⊥`: a finite subfamily indexed by `t : Finset s` with zero intersection must
exhaust `s`, since a nonzero element of a summand `q ∉ t` lies in every `N p`, `p ∈ t`. So `s` is
finite and `⊤ = ⨆ p ∈ s, p` is a finite supremum of cyclic submodules.

This is the "finitely generated socle" half of Anderson–Fuller, *Rings and Categories of
Modules*, Proposition 10.7; see `fg_socle_of_P103`. -/
theorem finite_of_isSemisimpleModule_of_isFinitelyCogenerated [IsSemisimpleModule R M]
    (h : IsFinitelyCogenerated R M) : Module.Finite R M := by
  classical
  obtain ⟨s, hind, hsup, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R M
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · -- No simple summands at all: `M` is the zero module.
    have htop : (⊤ : Submodule R M) = ⊥ := by rw [← hsup]; simp
    exact Module.finite_def.mpr ⟨∅, by rw [htop]; simp⟩
  rw [sSupIndep_iff] at hind
  set L := DFinsupp.lsum ℕ (fun p : s => (p : Submodule R M).subtype) with hLdef
  have hinj : Function.Injective L := hind.dfinsupp_lsum_injective
  set N : s → Submodule R M := fun p =>
    Submodule.map L (LinearMap.ker (DFinsupp.lapply p)) with hNdef
  -- The coordinate kernels have zero intersection, and `L` is injective.
  have hbot : (⨅ p, N p) = ⊥ := by
    refine le_bot_iff.mp fun x hx => ?_
    rw [Submodule.mem_iInf] at hx
    obtain ⟨p₀, hp₀⟩ := hsne
    obtain ⟨f, -, rfl⟩ := hx ⟨p₀, hp₀⟩
    have hf : ∀ p, f p = 0 := by
      intro p
      obtain ⟨g, hg, hgx⟩ := hx p
      have hgf : g = f := hinj hgx
      have := LinearMap.mem_ker.mp hg
      rw [DFinsupp.lapply_apply] at this
      rw [← hgf]
      exact this
    have : f = 0 := DFinsupp.ext hf
    simp [this]
  obtain ⟨t, ht⟩ := h s N hbot
  -- Minimality: every summand index occurs in `t`, so `s` is finite.
  have hsub : ∀ q : s, q ∈ t := by
    intro q
    by_contra hq
    have hq' : IsSimpleModule R (q : Submodule R M) := hsimple q q.property
    have hnt : Nontrivial (q : Submodule R M) := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ := exists_ne (0 : (q : Submodule R M))
    set f : Π₀ p : s, (p : Submodule R M) := DFinsupp.single q y with hfdef
    have hfne : f ≠ 0 := by
      intro hcon
      exact hy (by simpa [hfdef, DFinsupp.single_eq_zero] using hcon)
    have hmem : L f ∈ ⨅ p ∈ t, N p := by
      refine (Submodule.mem_iInf _).mpr fun p => (Submodule.mem_iInf _).mpr fun hp => ?_
      refine ⟨f, ?_, rfl⟩
      have hpq : p ≠ q := fun hcon => hq (hcon ▸ hp)
      simp [LinearMap.mem_ker, DFinsupp.lapply_apply, hfdef, DFinsupp.single_apply, hpq.symm]
    rw [ht] at hmem
    exact hfne (hinj (by simpa using hmem))
  have : Finite s :=
    Finite.of_injective (β := {x : s // x ∈ t}) (fun q => ⟨q, hsub q⟩) fun a b hab => by
      simpa using hab
  -- `⊤` is a finite supremum of cyclic submodules.
  refine Module.finite_def.mpr ?_
  rw [← hsup, sSup_eq_iSup']
  exact Submodule.fg_iSup _ fun p => fg_of_isSimpleModule _ (hsimple p p.property)

end Semisimple

/-- **The socle of a finitely cogenerated ring is finitely generated** (`P103 ⟹ P99`, the
`LOG_000212` half that does not need essentiality).

`socle R` is semisimple (`isSemisimpleModule_socle`) and inherits finite cogeneration from `R`
(`IsFinitelyCogenerated.submodule`), so
`finite_of_isSemisimpleModule_of_isFinitelyCogenerated` applies. -/
theorem fg_socle_of_P103 {R : Type u} [Ring R] (hfc : P103.left R) : (Ring.socle R).FG :=
  Module.Finite.iff_fg.mp
    (finite_of_isSemisimpleModule_of_isFinitelyCogenerated
      (IsFinitelyCogenerated.submodule hfc (Ring.socle R)))

/-! ### Ring-level: finite cogeneration gives an essential socle

Moved here from `DartLean/Slop/RingTheorems/T86.lean`, where these were proved as
`T86.sInf_ne_bot_of_isChain` / `.exists_atom_le` / `.essSocle_of_finitelyCogenerated`; `T212` had
to import a *theorem* file to reach them. -/

section EssentialSocle

variable {R : Type u} [Ring R]

/-- In a finitely cogenerated ring, a nonempty chain of nonzero left ideals has nonzero
infimum: a finite subfamily of a chain has the chain's minimum as its infimum. -/
theorem sInf_ne_bot_of_isChain (hfc : P103.left R) {c : Set (Ideal R)}
    (hc : IsChain (· ≤ ·) c) (hcne : c.Nonempty) (hc0 : ∀ L ∈ c, L ≠ ⊥) : sInf c ≠ ⊥ := by
  intro hbot
  -- Reindex the chain by its own carrier and apply finite cogeneration.
  have hinf : (⨅ i : c, (i : Ideal R)) = ⊥ := by
    rw [← hbot]
    exact le_antisymm (le_sInf fun L hL ↦ iInf_le (fun i : c ↦ (i : Ideal R)) ⟨L, hL⟩)
      (le_iInf fun i ↦ sInf_le i.property)
  obtain ⟨s, hs⟩ := hfc c (fun i ↦ (i : Ideal R)) hinf
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · -- An empty subfamily has infimum `⊤`, so `R` is the zero ring; then every ideal is `⊥`.
    simp only [Finset.notMem_empty, not_false_eq_true, iInf_neg, iInf_top] at hs
    obtain ⟨L, hL⟩ := hcne
    exact hc0 L hL (le_bot_iff.mp (hs ▸ le_top))
  · -- A chain is closed under `⊓`, so the (nonempty, finite) `inf'` lies in the chain itself.
    have hcinf : ∀ x ∈ c, ∀ y ∈ c, x ⊓ y ∈ c := by
      intro x hx y hy
      rcases eq_or_ne x y with rfl | hne
      · simpa using hx
      · rcases hc hx hy hne with h | h
        · rwa [inf_eq_left.mpr h]
        · rwa [inf_eq_right.mpr h]
    have hmem : s.inf' hsne (fun i : c ↦ (i : Ideal R)) ∈ c :=
      Finset.inf'_mem c hcinf s hsne _ fun i _ ↦ i.property
    have hle : s.inf' hsne (fun i : c ↦ (i : Ideal R)) ≤ ⊥ := by
      rw [← hs]
      exact le_iInf₂ fun i hi ↦ Finset.inf'_le _ hi
    exact hc0 _ hmem (le_bot_iff.mp hle)

/-- **A nonzero left ideal of a finitely cogenerated ring contains a minimal left ideal.**

This is the half of `LOG_000086` that is provable here, and it is exactly what gives
`P103 → P101` ("finitely cogenerated `⟹` essential socle").

Zorn's lemma applied to the order dual: by `sInf_ne_bot_of_isChain` every chain in the poset of
nonzero left ideals below `K` has a lower bound in that poset, so the poset has a minimal
element, which is an atom of `Ideal R`. -/
theorem exists_atom_le (hfc : P103.left R) {K : Ideal R} (hK : K ≠ ⊥) :
    ∃ p : Ideal R, IsAtom p ∧ p ≤ K := by
  -- Zorn in the order dual: a minimal element of `{L | L ≤ K ∧ L ≠ ⊥}`.
  have key : ∃ p : Ideal R, (p ≤ K ∧ p ≠ ⊥) ∧
      ∀ L : Ideal R, L ≤ K → L ≠ ⊥ → L ≤ p → p ≤ L := by
    obtain ⟨p, hp⟩ := zorn_le₀ (α := (Ideal R)ᵒᵈ) {L : Ideal R | L ≤ K ∧ L ≠ ⊥} (by
      intro c hcsub hc
      rcases (c : Set (Ideal R)).eq_empty_or_nonempty with rfl | hcne
      · exact ⟨K, ⟨le_rfl, hK⟩, by simp⟩
      · refine ⟨OrderDual.toDual (sInf (α := Ideal R) c), ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
        · obtain ⟨L, hL⟩ := hcne
          exact le_trans (sInf_le (α := Ideal R) hL) (hcsub hL).1
        · exact sInf_ne_bot_of_isChain hfc (hc.symm : IsChain (α := Ideal R) (· ≤ ·) c) hcne
            fun L hL ↦ (hcsub hL).2
        · exact sInf_le (α := Ideal R) hz)
    exact ⟨p, hp.1, fun L h1 h2 h3 ↦ hp.2 (show L ∈ {L : Ideal R | L ≤ K ∧ L ≠ ⊥} from ⟨h1, h2⟩) h3⟩
  obtain ⟨p, ⟨hpK, hp0⟩, hpmin⟩ := key
  refine ⟨p, ⟨hp0, fun L hL ↦ ?_⟩, hpK⟩
  by_contra hLbot
  exact absurd (hpmin L (hL.le.trans hpK) hLbot hL.le) (not_le_of_gt hL)

/-- Finitely cogenerated `⟹` essential socle (`PROP_000103 ⟹ PROP_000101`, left-handed). -/
theorem essSocle_of_finitelyCogenerated (hfc : P103.left R) : P101.left R := by
  intro K hK hcon
  obtain ⟨p, hp, hpK⟩ := exists_atom_le hfc hK
  refine hp.1 (le_bot_iff.mp (hcon ▸ le_inf ?_ hpK))
  exact TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hp)

end EssentialSocle

/-! ### A nonzero element common to all nonzero left ideals gives finite cogeneration

If some `e ≠ 0` lies in every nonzero left ideal of `R` (equivalently: the left socle is simple,
generated by `e`, and essential), then `R` is left finitely cogenerated in the strongest possible
way: a family of left ideals with zero intersection must already contain the zero ideal, so a
single-element subfamily has zero intersection. -/

/-- If a fixed nonzero `e` lies in every nonzero left ideal of `R`, then `P103.left R`. -/
theorem P103_left_of_forall_mem {R : Type u} [Ring R] (e : R) (he : e ≠ 0)
    (h : ∀ I : Ideal R, I ≠ ⊥ → e ∈ I) : P103.left R := by
  intro ι N hN
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i, e ∈ N i := fun i => h (N i) fun hi => hcon {i} (by simpa using hi)
  have : e ∈ (⨅ i, N i) := Submodule.mem_iInf _ |>.2 hmem
  rw [hN, Submodule.mem_bot] at this
  exact he this

end DartLean
