/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7Profile
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7ReversalChain

/-!
- result: Proposition 11.7, eventual reversal at each fixed arity (Stage B6, second half)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:424-436
- excerpt: "For completeness, the contradiction uses two orbit names p, r with p → r and
  there is no arrow from r to p. Repeatedly choose aligned small copies, each containing the
    previous one, and process
  their at most a^θ tuples in the large level. Whenever a tuple can still be sent to p, send it
  onward to r. From that point it cannot reach p. Coherence makes the successive small copies a
  chain of arrows. After θ⁺ rounds every θ-tuple of their union occurred at a proper round.
  Both unions exist by Lemma 11.5: the small union has total size a, and the large
  construction has total size µ. Alignment says that none of the tuples of the small union can
  reach p. Categoricity of that union at a says that its orbit p is realized, a contradiction.
  This proves eventual reversal at each fixed arity."

**Organisation** (the same as for Theorem 3.11, `AEC/Section3/RenamingKill.lean`).
- Categoricity makes every stage of a same-level chain a copy of one object, so a chain is a
  coherent family of self-arrows; it is continued through limits by the union of Lemma 11.5
  (`exists_systemChain_union`) followed by an arrow of the union back to the object
  (`selfMap_hasChainBases`).
- `exists_dead_systemMap`: the `a^θ ≤ µ` steps of one round, at the large level.
- `exists_small_dead_systemMap`: one round seen from the small object. It is placed in a large
  presentation over `H(β)`, its tuples are processed there, and `infra_11_7_aligned` gives an
  aligned small system around the image. Coherence (Lemma 11.5) makes the old small object a
  subobject of the new one, and the common profile transfers the large names.
- `exists_killed_system`: `θ⁺` rounds and their union at the small level.
- `infra_11_7_reversal`: the contradiction with the pigeonhole of
  `infra_11_7_common_profile`.
- `infra_11_7_reversal_le`, `infra_11_7_reversal_on`: the same bound for all lists of
  cardinality at most `σ` and for arrows between two objects of a level, which is the reversal
  input of the first route of Proposition 5.8.

**Differences from the wording of the text, none of them a change of hypotheses.**
- The text runs one large chain of `θ⁺ · a^θ` stages. Here, as in the formalization of
  Theorem 3.11, each round uses its own large chain of at most `a^θ` stages, starting from a
  presentation over `H(β)`; categoricity at `µ` makes every large stage a copy of that
  presentation, and the small chain of `θ⁺` rounds is a chain of self-arrows of one object of
  level `a`. The unions are those of Lemma 11.5 (`Lemma115Union`, used directly on pointed
  systems: the chains consist of self-arrows of one object, so no object codes are needed).
- "Orbit names" are the values of an arbitrary numbering (`SystemNaming.NumbersAt`); the
  final theorem uses `recordNaming`.

**Not covered here.** This file settles the reversal obligation of Proposition 11.7 only. The
first-route construction of diagrams from reversal and the orbit bound (Proposition 5.8),
saturation, naturality, exhaustion and chain unions over arbitrary linear orders remain
separate obligations of `infra_11_7_objects`.

**Hypotheses used.** Categoricity of `G_L` at the two levels `a < µ` produced by the
pigeonhole, Proposition 11.6 and Lemma 11.5 above their thresholds, and the cardinal facts
`θ⁺ ≤ a`, `a^θ ≤ µ` of the pigeonhole. No closure property of the class of categorical levels
is used, and neither profile recurrence nor reversal is assumed. Consequently the conclusion
holds at every sufficiently large level at which `G_L` is categorical, in particular on any
unbounded class of eligible levels as in the statement of Proposition 11.7.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {ι Name : Type u}

/-- **Reversal at a level, for one arity** (Proposition 5.8, first route,
`AEC/Section5/text.md:122`: "the relation of being sent to another list by an arrow is
reversible on lists of cardinality at most σ"): every self-arrow of an object of the level is
undone, on each `ι`-tuple, by a self-arrow. -/
def SystemReversalAt (D : MinimalData K) (n : ℕ) (L : Set (Finset (Fin n))) (ι : Type u)
    (κ : Cardinal.{u}) : Prop :=
  ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt κ →
    ∀ (f : PointedSystemMap PX PX) (xs : ι → Σ t, (X.vertex t).carrier),
      ∃ g : PointedSystemMap PX PX, g.mapTuple (f.mapTuple xs) = xs

/-- At a categorical level, reversal of self-arrows gives reversal of every arrow between
two objects of the level. -/
theorem SystemReversalAt.between {κ : Cardinal.{u}} (hrev : SystemReversalAt D n L ι κ)
    (hc : Lemma115Comp D n L κ) (cat : GLCategoricalAt D n L κ)
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.UniformAt κ) (hY : Y.UniformAt κ) (f : PointedSystemMap PX PY)
    (xs : ι → Σ t, (X.vertex t).carrier) :
    ∃ g : PointedSystemMap PY PX, g.mapTuple (f.mapTuple xs) = xs := by
  obtain ⟨ψ, -⟩ := cat Y X PY PX hY hX
  obtain ⟨g', hg'⟩ := hrev X PX hX (PointedSystemMap.compAt hc hX f ψ) xs
  refine ⟨PointedSystemMap.compAt hc hY ψ g', ?_⟩
  rw [PointedSystemMap.mapTuple_compAt] at hg' ⊢
  exact hg'

/-! ### The named arrow relation at a numbered level -/

section Named

variable (N : SystemNaming D n L ι Name) {κ : Cardinal.{u}}

/-- The named arrow relation is transitive: align the intermediate representatives by an
isomorphism. -/
theorem namedSystemArrow_trans (hN : N.NumbersAt κ) (hc : Lemma115Comp D n L κ)
    {p q r : Name} (h₁ : NamedSystemArrow N κ p q) (h₂ : NamedSystemArrow N κ q r) :
    NamedSystemArrow N κ p r := by
  obtain ⟨X, Y, PX, PY, hX, hY, f, xs, rfl, rfl⟩ := h₁
  obtain ⟨X', Y', PX', PY', hX', hY', f', xs', hxs', rfl⟩ := h₂
  obtain ⟨φ, -, hφ⟩ := (hN PY PX' hY hX' _ _).mp hxs'.symm
  refine ⟨X, Y', PX, PY', hX, hY',
    PointedSystemMap.compAt hc hX (PointedSystemMap.compAt hc hX f φ) f', xs, rfl, ?_⟩
  rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_compAt, hφ]

/-- A named arrow out of the name of a given tuple is realized by a self-arrow applied to
that tuple. -/
theorem exists_selfMap_of_namedSystemArrow (hN : N.NumbersAt κ) (hc : Lemma115Comp D n L κ)
    (cat : GLCategoricalAt D n L κ) {M : GeometricSystem K n L} {PM : M.IsPointed D}
    (hM : M.UniformAt κ) (xs : ι → Σ t, (M.vertex t).carrier) {q : Name}
    (h : NamedSystemArrow N κ (N.name PM xs) q) :
    ∃ k : PointedSystemMap PM PM, N.name PM (k.mapTuple xs) = q := by
  obtain ⟨X, Y, PX, PY, hX, hY, f, xs', hxs', rfl⟩ := h
  obtain ⟨φ, -, hφ⟩ := (hN PM PX hM hX _ _).mp hxs'.symm
  obtain ⟨ψ, hψ⟩ := cat Y M PY PM hY hM
  refine ⟨PointedSystemMap.compAt hc hM (PointedSystemMap.compAt hc hM φ f) ψ, ?_⟩
  rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_compAt, hφ]
  exact ((hN PY PM hY hM _ _).mpr ⟨ψ, hψ, rfl⟩).symm

/-- Failure of reversal gives an asymmetric named arrow (`text.md:120`: "two orbit names p, r
with p → r and there is no arrow from r to p"). -/
theorem exists_asymmetric_namedSystemArrow (hN : N.NumbersAt κ) (hc : Lemma115Comp D n L κ)
    (hfail : ¬ SystemReversalAt D n L ι κ) :
    ∃ p r : Name, NamedSystemArrow N κ p r ∧ ¬ NamedSystemArrow N κ r p := by
  unfold SystemReversalAt at hfail
  push Not at hfail
  obtain ⟨X, PX, hX, f, xs, hno⟩ := hfail
  refine ⟨N.name PX xs, N.name PX (f.mapTuple xs), namedSystemArrow_of_map N hX hX f xs, ?_⟩
  rintro ⟨X', Y', PX', PY', hX', hY', f', xs', hxs', hys'⟩
  obtain ⟨φ, -, hφ⟩ := (hN PX PX' hX hX' _ _).mp hxs'.symm
  obtain ⟨ψ, -, hψ⟩ := (hN PY' PX hY' hX _ _).mp hys'
  apply hno (PointedSystemMap.compAt hc hX (PointedSystemMap.compAt hc hX φ f') ψ)
  rw [PointedSystemMap.mapTuple_compAt, PointedSystemMap.mapTuple_compAt, hφ, hψ]

end Named

/-! ### Chains of self-arrows of one object -/

section SelfMaps

variable {μ : Cardinal.{u}} {M : GeometricSystem K n L} {PM : M.IsPointed D}

theorem PointedSystemMap.selfMul_assoc (hc : Lemma115Comp D n L μ) (hM : M.UniformAt μ)
    (x y z : PointedSystemMap PM PM) :
    PointedSystemMap.compAt hc hM z (PointedSystemMap.compAt hc hM y x) =
      PointedSystemMap.compAt hc hM (PointedSystemMap.compAt hc hM z y) x := by
  apply PointedSystemMap.ext_onVertex
  intro t
  apply Language.Embedding.ext
  intro w
  simp only [PointedSystemMap.compAt_apply]

/-- **The union of a chain of self-arrows** (Lemma 11.5, `text.md:120`: "Both unions exist by
Lemma 11.5"). A coherent chain of self-arrows of an object of level `µ`, of length of
cardinality at most `µ`, has a union at level `µ` with a compatible covering cocone. -/
theorem exists_systemChain_union (hu : Lemma115Union D n L μ) (hM : M.UniformAt μ)
    (δ : Ordinal.{u}) (hδ : δ ≠ 0) (hδμ : δ.card ≤ μ)
    (e : Ordinal.{u} → Ordinal.{u} → PointedSystemMap PM PM)
    (hgood : ∀ β, β < δ → ∀ γ, γ < β → ∀ ε, ε < γ → ∀ t x,
      (e β γ).onVertex t ((e γ ε).onVertex t x) = (e β ε).onVertex t x) :
    ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D)
      (g : Ordinal.{u} → PointedSystemMap PM PU), U.UniformAt μ ∧
      (∀ β, β < δ → ∀ γ, γ < β → ∀ t x,
        (g β).onVertex t ((e β γ).onVertex t x) = (g γ).onVertex t x) ∧
      ∀ t (y : (U.vertex t).carrier), ∃ β, β < δ ∧ ∃ x, (g β).onVertex t x = y := by
  classical
  let I := δ.ToType
  have : Nonempty I := ⟨Ordinal.ToType.mk ⟨0, pos_of_ne_zero hδ⟩⟩
  have hI : #I ≤ μ := by
    rw [mk_toType]
    exact hδμ
  let o : I → Ordinal.{u} := fun i => (Ordinal.ToType.mk.symm i : Set.Iio δ).val
  have ho_lt : ∀ i, o i < δ := fun i => (Ordinal.ToType.mk.symm i : Set.Iio δ).property
  have ho_mono : ∀ {i j : I}, i < j → o i < o j := fun {i j} h =>
    Subtype.coe_lt_coe.mpr (Ordinal.ToType.mk.symm.lt_iff_lt.mpr h)
  have ho_mk : ∀ β (hβ : β < δ), o (Ordinal.ToType.mk ⟨β, hβ⟩) = β := fun β hβ => by
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨β, hβ⟩) : Set.Iio δ).val = β
    rw [OrderIso.symm_apply_apply]
  let F : I → I → PointedSystemMap PM PM := fun i j =>
    if i = j then PointedSystemMap.refl PM else e (o j) (o i)
  have hFrefl : ∀ i, F i i = PointedSystemMap.refl PM := fun i => ite_eq_left rfl
  have hFlt : ∀ {i j : I}, i < j → F i j = e (o j) (o i) := fun {i j} h => ite_eq_right h.ne
  obtain ⟨U, PU, g, hU, hg, hcov, -⟩ := hu I hI (fun _ => M) (fun _ => PM) (fun _ => hM)
    (fun {i j} _ => F i j) (by
      intro i j k hij hjk t
      apply Language.Embedding.ext
      intro x
      change (F i k).onVertex t x = (F j k).onVertex t ((F i j).onVertex t x)
      rcases eq_or_lt_of_le hij with rfl | hij'
      · rw [hFrefl i]
        rfl
      · rcases eq_or_lt_of_le hjk with rfl | hjk'
        · rw [hFrefl j]
          rfl
        · rw [hFlt (hij'.trans hjk'), hFlt hij', hFlt hjk']
          exact (hgood (o k) (ho_lt k) (o j) (ho_mono hjk') (o i) (ho_mono hij') t x).symm)
  have hg' : ∀ {i j : I} (_ : i ≤ j) t x,
      (g j).onVertex t ((F i j).onVertex t x) = (g i).onVertex t x :=
    fun hij t x => DFunLike.congr_fun (hg hij t) x
  refine ⟨U, PU, fun β => if h : β < δ then g (Ordinal.ToType.mk ⟨β, h⟩)
    else g (Classical.arbitrary I), hU, ?_, ?_⟩
  · intro β hβ γ hγ t x
    have hγδ := hγ.trans hβ
    have hlt : (Ordinal.ToType.mk ⟨γ, hγδ⟩ : I) < Ordinal.ToType.mk ⟨β, hβ⟩ :=
      Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hγ)
    have hF : F (Ordinal.ToType.mk ⟨γ, hγδ⟩) (Ordinal.ToType.mk ⟨β, hβ⟩) = e β γ := by
      rw [hFlt hlt, ho_mk, ho_mk]
    have h1 := hg' hlt.le t x
    rw [hF] at h1
    simp only [hβ, hγδ, ↓reduceDIte]
    exact h1
  · intro t y
    obtain ⟨i, x, hx⟩ := hcov t y
    refine ⟨o i, ho_lt i, x, ?_⟩
    have hi : (Ordinal.ToType.mk ⟨o i, ho_lt i⟩ : I) = i := Ordinal.ToType.mk.apply_symm_apply i
    simp only [ho_lt i, ↓reduceDIte, hi]
    exact hx

/-- Coherent chains of self-arrows of an object of a categorical level continue through
their unions (`AEC/Section3/text.md:192`: "Every large union therefore has size µ and is a
copy of C_µ by categoricity"). -/
theorem selfMap_hasChainBases (hc : Lemma115Comp D n L μ) (hu : Lemma115Union D n L μ)
    (cat : GLCategoricalAt D n L μ) (hM : M.UniformAt μ) :
    HasChainBases (fun f g : PointedSystemMap PM PM => PointedSystemMap.compAt hc hM g f) μ := by
  intro δ hδ hδμ e hgood
  obtain ⟨U, PU, g, hU, hg, -⟩ := exists_systemChain_union hu hM δ hδ hδμ e
    (fun β hβ γ hγ ε hε t x => by
      have h1 : PointedSystemMap.compAt hc hM (e γ ε) (e β γ) = e β ε := hgood β hβ γ hγ ε hε
      rw [← h1, PointedSystemMap.compAt_apply])
  obtain ⟨φ, -⟩ := cat U M PU PM hU hM
  refine ⟨fun β => PointedSystemMap.compAt hc hM (g β) φ, fun β hβ γ hγ => ?_⟩
  apply PointedSystemMap.ext_onVertex
  intro t
  apply Language.Embedding.ext
  intro x
  change (PointedSystemMap.compAt hc hM (e β γ) (PointedSystemMap.compAt hc hM (g β) φ)).onVertex
    t x = (PointedSystemMap.compAt hc hM (g γ) φ).onVertex t x
  rw [PointedSystemMap.compAt_apply, PointedSystemMap.compAt_apply,
    PointedSystemMap.compAt_apply, hg β hβ γ hγ]

/-- **One round at the large level** (`text.md:120`: "process their at most a^θ tuples in the
large level. Whenever a tuple can still be sent to p, send it onward to r. From that point it
cannot reach p"). One self-arrow of an object of level `µ` sends every tuple of a family of
at most `µ` tuples to a tuple whose name cannot reach `p`. -/
theorem exists_dead_systemMap (N : SystemNaming D n L ι Name) (hN : N.NumbersAt μ)
    (hc : Lemma115Comp D n L μ) (hu : Lemma115Union D n L μ) (cat : GLCategoricalAt D n L μ)
    (hinf : ℵ₀ ≤ μ) {p r : Name} (hpr : NamedSystemArrow N μ p r)
    (hrp : ¬ NamedSystemArrow N μ r p) (hM : M.UniformAt μ) {T : Type u} (hT : #T ≤ μ)
    (tup : T → ι → Σ t, (M.vertex t).carrier) :
    ∃ g : PointedSystemMap PM PM,
      ∀ t, ¬ NamedSystemArrow N μ (N.name PM (g.mapTuple (tup t))) p := by
  refine exists_dead_of_chainBases
    (mul := fun f g : PointedSystemMap PM PM => PointedSystemMap.compAt hc hM g f)
    (fun x y z => PointedSystemMap.selfMul_assoc hc hM x y z) (PointedSystemMap.refl PM)
    (act := fun s xs => s.mapTuple xs)
    (fun s s' xs => PointedSystemMap.mapTuple_compAt hc hM s' s xs) hinf
    (selfMap_hasChainBases hc hu cat hM)
    (fun xs => ¬ NamedSystemArrow N μ (N.name PM xs) p) ?_ ?_ hT tup
  · intro s xs hdead h
    exact hdead (namedSystemArrow_trans N hN hc (namedSystemArrow_of_map N hM hM s xs) h)
  · intro xs
    by_cases hreach : NamedSystemArrow N μ (N.name PM xs) p
    · obtain ⟨k, hk⟩ := exists_selfMap_of_namedSystemArrow N hN hc cat hM xs
        (namedSystemArrow_trans N hN hc hreach hpr)
      refine ⟨k, ?_⟩
      rw [hk]
      exact hrp
    · exact ⟨PointedSystemMap.refl PM, hreach⟩

end SelfMaps

/-! ### The common profile and alignment of names -/

/-- The output of `infra_11_7_common_profile` for two levels `a < µ`. -/
structure CommonProfile (N : SystemNaming D n L ι Name) (T : PointedOrderTemplate D)
    (σ : ActiveLabel L ↪ ℕ) (θ a μ : Cardinal.{u}) where
  /-- The ordinal scale used to compare the coded profiles. -/
  β : Ordinal.{u}
  /-- The ordinals at which the common system profile is realized. -/
  Deltas : Set Ordinal.{u}
  /-- The common partial assignment of names to records. -/
  F : TiledRecordCode T σ ι → Option Name
  β_indec : AdditivelyIndecomposable β
  β_card : β.card = μ
  β_cof : a < Ordinal.cof β
  spec : ∀ δ ∈ Deltas, AdditivelyIndecomposable δ ∧ δ.card = a ∧
    θ < Ordinal.cof δ ∧ δ < (Order.succ a).ord
  cofinal : ∀ η : Ordinal.{u}, η < (Order.succ a).ord → ∃ δ ∈ Deltas, η ≤ δ
  arrows : ∀ p r, NamedSystemArrow N a p r ↔ NamedSystemArrow N μ p r
  small : ∀ δ ∈ Deltas, ∀ (R : HPresentation T σ a δ) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
      F c = some (N.name R.PX xs)
  large : ∀ (R : HPresentation T σ μ β) (c : TiledRecordCode T σ ι)
    (xs : ι → Σ t, (R.X.vertex t).carrier), c.RealizesTuple R.pres xs →
      F c = some (N.name R.PX xs)

section Kill

variable {N : SystemNaming D n L ι Name} {T : PointedOrderTemplate D}
  {σ : ActiveLabel L ↪ ℕ} {θ a μ b : Cardinal.{u}}

/-- **Alignment of names** (`text.md:118`, Proposition 3.9). Inside a presentation over `H(β)`
at level `µ`, at most `a` parameters lie in an aligned small system of level `a`, and the name
of every `θ`-tuple of the small system equals the name of its image in the large one. -/
theorem CommonProfile.exists_aligned (C : CommonProfile N T σ θ a μ) (hT : TiledFacts T n L b)
    (hba : b ≤ a) (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ) (hθa : Order.succ θ ≤ a) (haμ : a < μ)
    (R : HPresentation T σ μ C.β) {χ : Type u} (ys : χ → Σ s, (R.X.vertex s).carrier)
    (hχ : #χ ≤ a) :
    ∃ (A' : GeometricSystem K n L) (PA' : A'.IsPointed D) (k : PointedSystemMap PA' R.PX),
      A'.UniformAt a ∧ (∀ s, Model.card (A'.vertex s) = a) ∧
      (∀ j, ∃ x : (A'.vertex (ys j).1).carrier, k.onVertex (ys j).1 x = (ys j).2) ∧
      ∀ xs : ι → Σ t, (A'.vertex t).carrier, N.name PA' xs = N.name R.PX (k.mapTuple xs) := by
  have hainf : ℵ₀ ≤ a := hT.inf.trans hba
  have hβlim : Order.IsSuccLimit C.β :=
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hainf).trans_lt C.β_cof)
  have hd := R.isAt hβlim C.β_card
  obtain ⟨δ, hδ, d', hd', heb, het, A', PA', pA', k, hA', hcard, hcov, hrec⟩ :=
    infra_11_7_aligned T σ θ a μ C.β hθ hθa haμ C.β_indec C.β_card C.β_cof C.Deltas C.spec
      C.cofinal (hT.presents a hba) (hT.arrows a μ hba (hba.trans haμ.le)) R.d hd R.eb R.et
      R.pres ys hχ
  let R' : HPresentation T σ a δ :=
    ⟨d', fun i => Classical.choice (heb i), fun i => Classical.choice (het i), A', PA', hA', pA'⟩
  refine ⟨A', PA', k, hA', hcard, hcov, fun xs => ?_⟩
  obtain ⟨c, hc⟩ := TiledRecordCode.exists_realizing (σ := σ) pA' xs
  have h1 := C.small δ hδ R' c xs hc
  have h2 := C.large R c (k.mapTuple xs) (hrec hι c xs hc)
  exact Option.some.inj (h1.symm.trans h2)

/-- **One round seen from the small object** (`text.md:120`). An object of level `a` has a
self-arrow sending every `θ`-tuple to a tuple whose name cannot reach `p` in the arrow
relation of level `µ`. -/
theorem exists_small_dead_systemMap (C : CommonProfile N T σ θ a μ)
    (hT : TiledFacts T n L b) (hba : b ≤ a) (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ)
    (hθa : Order.succ θ ≤ a) (haμ : a < μ) (hpow : a ^ θ ≤ μ)
    (hNa : N.NumbersAt a) (hNμ : N.NumbersAt μ)
    (cata : GLCategoricalAt D n L a) (catμ : GLCategoricalAt D n L μ)
    {p r : Name} (hpr : NamedSystemArrow N μ p r) (hrp : ¬ NamedSystemArrow N μ r p)
    {A : GeometricSystem K n L} {PA : A.IsPointed D} (hA : A.UniformAt a) :
    ∃ h : PointedSystemMap PA PA, ∀ us : ι → Σ t, (A.vertex t).carrier,
      ¬ NamedSystemArrow N μ (N.name PA (h.mapTuple us)) p := by
  classical
  have hbμ : b ≤ μ := hba.trans haμ.le
  have hainf : ℵ₀ ≤ a := hT.inf.trans hba
  have hca := hT.comp a hba
  have hβlim : Order.IsSuccLimit C.β :=
    Ordinal.one_lt_cof_iff.1 ((one_le_aleph0.trans hainf).trans_lt C.β_cof)
  obtain ⟨R⟩ := HPresentation.exists_of_presents (hT.presents μ hbμ) σ hβlim C.β_card
  -- A copy of `A` inside the large presentation.
  obtain ⟨A₀, PA₀, f₀, hA₀, hcard₀, -, -⟩ := C.exists_aligned hT hba hθ hι hθa haμ R
    (χ := PEmpty.{u + 1}) (fun z => z.elim) (by simp)
  obtain ⟨ψ, hψ⟩ := cata A A₀ PA PA₀ hA hA₀
  let f : PointedSystemMap PA R.PX := PointedSystemMap.compAt hca hA ψ f₀
  have hcardA : ∀ t, #(A.vertex t).carrier = a := fun t =>
    (Cardinal.mk_congr (Equiv.ofBijective _ (hψ t))).trans (hcard₀ t)
  have hχ : #(Σ t : Finset (Fin n), (A.vertex t).carrier) ≤ a := by
    rw [Cardinal.mk_sigma]
    calc Cardinal.sum (fun t : Finset (Fin n) => #(A.vertex t).carrier)
        = Cardinal.sum (fun _ : Finset (Fin n) => a) := by simp only [hcardA]
      _ = Cardinal.lift.{u} #(Finset (Fin n)) * a := by
          rw [Cardinal.sum_const, Cardinal.lift_uzero]
      _ ≤ ℵ₀ * a :=
          mul_le_mul' (Cardinal.lift_lt_aleph0.mpr (Cardinal.mk_lt_aleph0 _)).le le_rfl
      _ = a := Cardinal.aleph0_mul_eq hainf
  have hTup : #(ι → Σ t : Finset (Fin n), (A.vertex t).carrier) ≤ μ := by
    rw [← Cardinal.power_def]
    exact ((Cardinal.power_le_power_right hχ).trans
      (Cardinal.power_le_power_left (aleph0_pos.trans_le hainf).ne' hι)).trans hpow
  -- Process all tuples of `A` in the large level.
  obtain ⟨g, hdead⟩ := exists_dead_systemMap N hNμ (hT.comp μ hbμ) (hT.union μ hbμ) catμ
    (hT.inf.trans hbμ) hpr hrp R.uniform hTup (fun us => f.mapTuple us)
  let gf : PointedSystemMap PA R.PX := PointedSystemMap.compAt hca hA f g
  -- An aligned small system around the image.
  obtain ⟨A', PA', k, hA', -, hcov, hnames⟩ := C.exists_aligned hT hba hθ hι hθa haμ R
    (χ := Σ t : Finset (Fin n), (A.vertex t).carrier)
    (fun z => ⟨z.1, gf.onVertex z.1 z.2⟩) hχ
  have hfac : ∀ t, ∃ i : Language.Embedding K.τ (A.vertex t).carrier (A'.vertex t).carrier,
      (k.onVertex t).comp i = gf.onVertex t := fun t =>
    exists_factor_embedding (gf.onVertex t) (k.onVertex t) (fun x => hcov ⟨t, x⟩)
  choose i hi using hfac
  have hi' : ∀ t x, k.onVertex t (i t x) = gf.onVertex t x := fun t x =>
    DFunLike.congr_fun (hi t) x
  -- Coherence: the old small object is a subobject of the aligned one.
  obtain ⟨h₁, hh₁⟩ := hT.coherence a hba A A' R.X PA PA' R.PX hA gf k i
    (by
      intro s t h
      apply Language.Embedding.ext
      intro x
      apply (k.onVertex t).injective
      have e1 := DFunLike.congr_fun (gf.comm h) x
      have e2 := DFunLike.congr_fun (k.comm h) (i s x)
      simp only [Language.Embedding.comp_apply] at e1 e2 ⊢
      rw [hi', e1, e2, hi'])
    (by
      intro t
      apply Language.Embedding.ext
      intro m
      apply (k.onVertex t).injective
      have e1 := DFunLike.congr_fun (gf.pointed t) m
      have e2 := DFunLike.congr_fun (k.pointed t) m
      simp only [Language.Embedding.comp_apply] at e1 e2 ⊢
      rw [hi', e1, e2])
    hi
  obtain ⟨ψ', hψ'⟩ := cata A' A PA' PA hA' hA
  refine ⟨PointedSystemMap.compAt hca hA h₁ ψ', fun us => ?_⟩
  have e1 : N.name PA ((PointedSystemMap.compAt hca hA h₁ ψ').mapTuple us) =
      N.name PA' (h₁.mapTuple us) := by
    rw [PointedSystemMap.mapTuple_compAt]
    exact ((hNa PA' PA hA' hA _ _).mpr ⟨ψ', hψ', rfl⟩).symm
  have e2 : k.mapTuple (h₁.mapTuple us) = g.mapTuple (f.mapTuple us) := by
    funext j
    refine congrArg (Sigma.mk (us j).1) ?_
    change k.onVertex (us j).1 (h₁.onVertex (us j).1 (us j).2) =
      g.onVertex (us j).1 (f.onVertex (us j).1 (us j).2)
    rw [hh₁, hi', PointedSystemMap.compAt_apply]
  rw [e1, hnames, e2]
  exact hdead us

/-- **The `θ⁺` rounds and their union** (`text.md:120`: "After θ⁺ rounds every θ-tuple of
their union occurred at a proper round ... Alignment says that none of the tuples of the small
union can reach p"). Some object of level `a` has no `θ`-tuple named `p`. -/
theorem exists_killed_system (C : CommonProfile N T σ θ a μ)
    (hT : TiledFacts T n L b) (hba : b ≤ a) (hθ : ℵ₀ ≤ θ) (hι : #ι ≤ θ)
    (hθa : Order.succ θ ≤ a) (haμ : a < μ) (hpow : a ^ θ ≤ μ)
    (hNa : N.NumbersAt a) (hNμ : N.NumbersAt μ)
    (cata : GLCategoricalAt D n L a) (catμ : GLCategoricalAt D n L μ)
    {p r : Name} (hpr : NamedSystemArrow N μ p r) (hrp : ¬ NamedSystemArrow N μ r p) :
    ∃ (U : GeometricSystem K n L) (PU : U.IsPointed D), U.UniformAt a ∧
      ∀ xs : ι → Σ t, (U.vertex t).carrier, N.name PU xs ≠ p := by
  classical
  have hca := hT.comp a hba
  obtain ⟨A, -, PA, -, hA, -, -, -, -, -⟩ := (C.arrows p r).mpr hpr
  obtain ⟨h, hdead⟩ := exists_small_dead_systemMap C hT hba hθ hι hθa haμ hpow hNa hNμ cata catμ
    hpr hrp hA (PA := PA)
  let mul : PointedSystemMap PA PA → PointedSystemMap PA PA → PointedSystemMap PA PA :=
    fun f g => PointedSystemMap.compAt hca hA g f
  have hassoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := fun x y z =>
    PointedSystemMap.selfMul_assoc hca hA x y z
  have hbases : HasChainBases mul a := selfMap_hasChainBases hca (hT.union a hba) cata hA
  let Λ : Ordinal.{u} := (Order.succ θ).ord
  have hΛc : Λ.card ≤ a := by
    change (Order.succ θ).ord.card ≤ a
    rw [card_ord]
    exact hθa
  have hΛlim : Order.IsSuccLimit Λ := isSuccLimit_ord (hθ.trans (Order.le_succ θ))
  have hΛ0 : Λ ≠ 0 := hΛlim.bot_lt.ne'
  let k : Ordinal.{u} → PointedSystemMap PA PA → PointedSystemMap PA PA := fun _ _ => h
  let e := mulChainRec mul (PointedSystemMap.refl PA) k
  have hspec := fun α (hα : α.card ≤ a) =>
    mulChainRec_spec hassoc (PointedSystemMap.refl PA) hbases k α hα
  have hcardlt : ∀ α, α < Λ → α.card ≤ a := fun α hα =>
    (Ordinal.card_le_card hα.le).trans hΛc
  obtain ⟨U, PU, g, hU, hg, hcov⟩ := exists_systemChain_union (hT.union a hba) hA Λ hΛ0 hΛc e
    (fun β hβ γ hγ ε hε t x => by
      have h1 : PointedSystemMap.compAt hca hA (e γ ε) (e β γ) = e β ε :=
        (hspec β (hcardlt β hβ)).1 γ hγ ε hε
      rw [← h1, PointedSystemMap.compAt_apply])
  refine ⟨U, PU, hU, fun xs hxs => ?_⟩
  -- Every coordinate of the tuple lies in a stage; all of them lie before one stage `γ`.
  have hcoord : ∀ j : ι, ∃ β, β < Λ ∧ ∃ x : (A.vertex (xs j).1).carrier,
      (g β).onVertex (xs j).1 x = (xs j).2 := fun j => hcov (xs j).1 (xs j).2
  choose idx hidx y hy using hcoord
  have hsup : (⨆ j, idx j) < Λ := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ hidx
    change #ι < (Order.succ θ).ord.cof
    rw [(isRegular_succ hθ).cof_ord]
    exact hι.trans_lt (Order.lt_succ θ)
  let γ : Ordinal.{u} := Order.succ (⨆ j, idx j)
  have hγ : γ < Λ := hΛlim.succ_lt hsup
  have hidxγ : ∀ j, idx j < γ := fun j => (Ordinal.le_iSup idx j).trans_lt (Order.lt_succ _)
  obtain ⟨bb, hbb⟩ := (hspec γ (hcardlt γ hγ)).2 (zero_le.trans_lt (Order.lt_succ _)).ne'
  let zs : ι → Σ t, (A.vertex t).carrier := fun j =>
    ⟨(xs j).1, (bb (idx j)).onVertex (xs j).1 (y j)⟩
  have hxs_eq : (g γ).mapTuple (h.mapTuple zs) = xs := by
    funext j
    have h1 := hg γ hγ (idx j) (hidxγ j) (xs j).1 (y j)
    have h2 : e γ (idx j) = PointedSystemMap.compAt hca hA (bb (idx j)) h := hbb (idx j) (hidxγ j)
    rw [h2, PointedSystemMap.compAt_apply] at h1
    exact congrArg (Sigma.mk (xs j).1) (h1.trans (hy j))
  have harrow : NamedSystemArrow N a (N.name PA (h.mapTuple zs)) (N.name PU xs) := by
    have h3 := namedSystemArrow_of_map N hA hU (g γ) (h.mapTuple zs)
    rwa [hxs_eq] at h3
  rw [hxs] at harrow
  exact hdead zs ((C.arrows _ _).mp harrow)

end Kill

/-! ### Eventual reversal -/

/-- **Eventual reversal at each fixed arity** (`AEC/Section11/text.md:120`, "This proves
eventual reversal at each fixed arity"). For every arity `ι` there is a bound past which
every level at which `G_L` is categorical has the reversal property for `ι`-tuples: each
self-arrow of an object of the level is undone on each `ι`-tuple by a self-arrow.

The class of categorical levels is not assumed closed in any way; if the failing categorical
levels were unbounded, `infra_11_7_common_profile` would give two of them with a common
profile, and `exists_killed_system` an object of the smaller level omitting an orbit name which
categoricity realizes there. -/
theorem infra_11_7_reversal (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (ι : Type u) :
    ∃ b : Cardinal.{u}, ∀ κ, b ≤ κ → GLCategoricalAt D n L κ → SystemReversalAt D n L ι κ := by
  classical
  obtain ⟨T, b₀, hT⟩ := exists_tiledFacts K D hD hD0 hls hL
  obtain ⟨labels, hlabels⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨labels, hlabels⟩
  let θ : Cardinal.{u} := ℵ₀ ⊔ #ι
  have hθ : ℵ₀ ≤ θ := le_sup_left
  have hι : #ι ≤ θ := le_sup_right
  let N := recordNaming T σ ι θ
  let S : Set Cardinal.{u} := {κ | b₀ ≤ κ ∧ Order.succ θ ≤ κ ∧ GLCategoricalAt D n L κ ∧
    ¬ SystemReversalAt D n L ι κ}
  by_contra hno
  have hS : ∀ B : Cardinal.{u}, ∃ κ ∈ S, B < κ := by
    intro B
    by_contra hB
    apply hno
    refine ⟨Order.succ (B ⊔ b₀ ⊔ Order.succ θ), fun κ hκ cat => ?_⟩
    by_contra hrev
    have hlt : B ⊔ b₀ ⊔ Order.succ θ < κ := (Order.lt_succ _).trans_le hκ
    exact hB ⟨κ, ⟨(le_sup_right.trans le_sup_left).trans hlt.le, le_sup_right.trans hlt.le,
      cat, hrev⟩, (le_sup_left.trans le_sup_left).trans_lt hlt⟩
  have hN : ∀ κ ∈ S, b₀ ≤ κ → N.NumbersAt κ := fun κ hκ hb =>
    recordNaming_numbersAt hD hls hT σ hθ hι hb hκ.2.1 hκ.2.2.1
  obtain ⟨a, haS, μ, hμS, -, hba, hθa, haμ, hpow, β, Deltas, F, hβind, hβcard, hβcof, hspec,
      hcofinal, harrows, hsmall, hlarge⟩ := infra_11_7_common_profile hT σ hθ hι N S hS hN 0
  let C : CommonProfile N T σ θ a μ :=
    ⟨β, Deltas, F, hβind, hβcard, hβcof, hspec, hcofinal, harrows, hsmall, hlarge⟩
  have hNa : N.NumbersAt a := hN a haS hba
  have hNμ : N.NumbersAt μ := hN μ hμS (hba.trans haμ.le)
  obtain ⟨p, r, hpr, hrp⟩ :=
    exists_asymmetric_namedSystemArrow N hNa (hT.comp a hba) haS.2.2.2
  have hprμ : NamedSystemArrow N μ p r := (harrows p r).mp hpr
  have hrpμ : ¬ NamedSystemArrow N μ r p := fun h => hrp ((harrows r p).mpr h)
  obtain ⟨U, PU, hU, hnone⟩ := exists_killed_system C hT hba hθ hι hθa haμ hpow hNa hNμ
    haS.2.2.1 hμS.2.2.1 hprμ hrpμ
  obtain ⟨X, Y, PX, PY, hX, hY, f, xs, hxs, -⟩ := hpr
  obtain ⟨φ, hφ⟩ := haS.2.2.1 X U PX PU hX hU
  exact hnone (φ.mapTuple xs) (((hNa PX PU hX hU _ _).mpr ⟨φ, hφ, rfl⟩).symm.trans hxs)

/-- **Eventual reversal on lists of cardinality at most `σ`**, the reversal input of the first
route of Proposition 5.8 (`AEC/Section5/text.md:122`: "For each infinite σ, at all sufficiently
large eligible levels, the relation of being sent to another list by an arrow is reversible on
lists of cardinality at most σ"; `AEC/Section11/text.md:124`: "the required arity-by-arity
reversal ... were proved above"). One bound serves all index types of cardinality at most `σ`:
a nonempty shorter tuple is padded by repetitions (`AEC/Section3/text.md:176`), and the bound
also serves arrows between two objects of the level. -/
theorem infra_11_7_reversal_le (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (σ : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, ∀ κ, b ≤ κ → GLCategoricalAt D n L κ →
      ∀ (ι : Type u), #ι ≤ σ →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt κ → Y.UniformAt κ →
          ∀ (f : PointedSystemMap PX PY) (xs : ι → Σ t, (X.vertex t).carrier),
            ∃ g : PointedSystemMap PY PX, g.mapTuple (f.mapTuple xs) = xs := by
  classical
  obtain ⟨b, hb⟩ := infra_11_7_reversal K D hD hD0 hls hL (Below σ)
  obtain ⟨c, hc⟩ := infra_11_5_comp K D hD hls hL
  refine ⟨b ⊔ c, fun κ hκ cat ι hι X Y PX PY hX hY f xs => ?_⟩
  have hrev₀ := hb κ (le_sup_left.trans hκ) cat
  have hcκ := hc κ (le_sup_right.trans hκ)
  have hrev : SystemReversalAt D n L ι κ := by
    intro X PX hX f xs
    by_cases hne : Nonempty ι
    · have hle : #ι ≤ #(Below σ) := by
        rw [mk_ord_toType]
        exact hι
      obtain ⟨i⟩ := (Cardinal.le_def _ _).mp hle
      have hsurj : Function.Surjective (Function.invFun i) :=
        Function.invFun_surjective i.injective
      obtain ⟨g, hg⟩ := hrev₀ X PX hX f (fun j => xs (Function.invFun i j))
      refine ⟨g, funext fun k => ?_⟩
      obtain ⟨j, rfl⟩ := hsurj k
      exact congrFun hg j
    · exact ⟨PointedSystemMap.refl PX, funext fun k => (hne ⟨k⟩).elim⟩
  exact hrev.between hcκ cat hX hY f xs

/-- Eventual reversal on a class of categorical levels, in the form of the hypotheses of
Proposition 11.7 (`AEC/Section11/text.md:110`: "Suppose that G_L is categorical at every level
in an unbounded class of eligible levels"). Neither unboundedness nor any closure property of
the class `T` is needed for this step. -/
theorem infra_11_7_reversal_on (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (T : Set Cardinal.{u})
    (hcat : ∀ μ ∈ T, GLCategoricalAt D n L μ) (σ : Cardinal.{u}) :
    ∃ b : Cardinal.{u}, ∀ μ ∈ T, b ≤ μ →
      ∀ (ι : Type u), #ι ≤ σ →
        ∀ (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D),
          X.UniformAt μ → Y.UniformAt μ →
          ∀ (f : PointedSystemMap PX PY) (xs : ι → Σ t, (X.vertex t).carrier),
            ∃ g : PointedSystemMap PY PX, g.mapTuple (f.mapTuple xs) = xs := by
  obtain ⟨b, hb⟩ := infra_11_7_reversal_le K D hD hD0 hls hL σ
  exact ⟨b, fun μ hμ hbμ => hb μ hbμ (hcat μ hμ)⟩

end
end AEC
