/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverG

/-! ## C1. Surfaces with boundary, intrinsically; the two accepted facts behind the count -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov

/-- the closed half plane -/
abbrev HP : Type := {z : ℝ × ℝ // 0 ≤ z.2}

/-- `Y` is locally homeomorphic to the closed half plane: a surface, possibly with boundary
-/
def HSurf (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ e : OpenPartialHomeomorph Y HP, y ∈ e.source

/-- the closed end `0` of the half-open interval -/
def z0 : Ico (0 : ℝ) 1 := ⟨0, by norm_num⟩

/--
A boundary circle of a surface with its one-sided collar: `E` induces a homeomorphism of `(ℝ/ℤ) ×
[0, 1)` onto an open set. The circle is `s ↦ E (s, 0)`; its forbidden point is `E (0, 0)`.
-/
structure Col (Y : Type) [TopologicalSpace Y] where
  /-- The periodic parametrization of the one-sided collar. -/
  E : ℝ × Ico (0 : ℝ) 1 → Y
  cont : Continuous E
  opn : IsOpenMap E
  per : ∀ s r, E (s + 1, r) = E (s, r)
  inj : ∀ s s' r r', E (s, r) = E (s', r') → r = r' ∧ ∃ m : ℤ, s' = s + m

/-- the circle -/
def Col.c {Y : Type} [TopologicalSpace Y] (C : Col Y) (s : ℝ) : Y := C.E (s, z0)

/-- the circle without its forbidden point -/
def Col.o {Y : Type} [TopologicalSpace Y] (C : Col Y) : Set Y := C.c '' Ioo 0 1

/-- the statement of `ArcFact` for a function `T` -/
def ArcFor (T : ℕ → ℕ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y],
    HSurf Y →
      ∀ n,
        Gen n Y →
          ∀ C C' : Col Y,
            Disjoint (range C.c) (range C'.c) →
              ∀ (N : ℕ) (a : Fin N → unitInterval → Y),
                (∀ i,
                    Continuous (a i) ∧
                      Injective (a i) ∧
                        a i 0 ∈ C.o ∧
                          a i 1 ∈ C'.o ∧
                            ∀ y ∈ Ioo (0 : unitInterval) 1,
                              a i y ∉ range C.c ∧ a i y ∉ range C'.c) →
                  (∀ i j,
                      i ≠ j →
                        Disjoint (range (a i)) (range (a j)) ∧
                          ¬Hom univ C.o C'.o (a i) (a j)) →
                    N ≤ T n

/-- **Counting disjoint arcs on a surface.** For every `n` there is a number `T n` such that the
following holds. Let `Y` be a connected surface with boundary (Hausdorff, second countable) whose
fundamental group has at most `n` generators, and `C ≠ C'` two boundary circles, each with one
forbidden point. Then disjoint embedded arcs from `C` to `C'` that are pairwise not homotopic
in `Y` with end points sliding on the circles minus the forbidden points number at most `T n`.

ACCEPTED, textbook surface topology: Euler's formula for the complement of a system of disjoint,
pairwise not homotopic arcs (for arcs on surfaces see Farb-Margalit, A primer on mapping class
groups, Section 1.2); used in [Jas26a, proof of Lemma 3.7]. No dynamics.

Degenerate cases (checked on paper only). `Y` need not be compact and may have further boundary
components, circles or lines, even infinitely many. By the classification of surfaces of
finite type, the interior of `Y` is a closed surface of genus `g` without `n₀ + 2` disks or
points, since the fundamental group is finitely generated; two of the holes belong to `C` and
`C'`. The
other boundary components carry no forbidden point; they are collars of ends of the interior, or
lines that bound half planes in it, and pushing arcs and homotopies off them changes nothing. The
group is free of rank `2 g + n₀ + 1 ≤ n`, so there are finitely many `(g, n₀)`, and the number of
arcs is at most `6 g + 3 n₀ + 2`. For the closed annulus, `g = n₀ = 0`, the bound is `2`, and it
is attained: two disjoint arcs cut the annulus into two rectangles, each with one forbidden point.
(For non-orientable surfaces replace `2 g` by the number of crosscaps.) -/
def ArcFact : Prop := ∃ T : ℕ → ℕ, ArcFor T

/--
**Existence of coverings.** Let `Y` be path connected, locally path connected and semilocally
simply connected. Every subgroup `Γ` of the fundamental group is the image of the fundamental
group of a path connected covering.

PROVED (`SCov.covFact`), textbook: Hatcher, Algebraic Topology, Proposition 1.36. -/
def CovFact : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y],
    (∀ y : Y, ∃ U ∈ 𝓝 y, ∀ γ : Path y y, range γ ⊆ U → γ.Homotopic (.refl y)) →
      ∀ (y : Y) (Γ : Subgroup (FundamentalGroup Y y)),
        ∃ (Z : Type) (_ : TopologicalSpace Z) (p : C(Z, Y)) (z : Z) (h : p z = y),
          PathConnectedSpace Z ∧ IsCoveringMap p ∧ (FundamentalGroup.mapOfEq p h).range = Γ

/-! ## C2. Local properties -/

/-- the charts as a `ChartedSpace` -/
@[reducible]
def HSurf.charted {Y : Type} [TopologicalSpace Y] (h : HSurf Y) : ChartedSpace HP Y
    where
  atlas := range fun y => (h y).choose
  chartAt y := (h y).choose
  mem_chart_source y := (h y).choose_spec
  chart_mem_atlas y := ⟨y, rfl⟩

lemma convex_HP : Convex ℝ {z : ℝ × ℝ | 0 ≤ z.2} :=
  (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

lemma HSurf.lpc {Y : Type} [TopologicalSpace Y] (h : HSurf Y) : LocallyPathConnectedSpace Y := by
  have : LocallyPathConnectedSpace HP := convex_HP.locallyPathConnectedSpace
  have := h.charted
  exact ChartedSpace.locallyPathConnectedSpace HP Y

/-- from homotopies with fixed ends to classes of paths -/
lemma Hom.homotopic {Y : Type} [TopologicalSpace Y] {S B B' : Set Y} {x y : Y}
    (hB : B ⊆ { x }) (hB' : B' ⊆ { y }) {γ γ' : Path x y} (h : Hom S B B' γ γ') :
    γ.Homotopic γ' :=
  by
  obtain ⟨H, h1, -, h3, h4, h5, h6⟩ := h.exists_map
  refine ⟨⟨⟨⟨H, h1⟩, h5, h6⟩, ?_⟩⟩
  rintro t z (rfl | rfl)
  · exact (hB (h3 t)).trans γ.source.symm
  · exact (hB' (h4 t)).trans γ.target.symm

lemma HSurf.slsc {Y : Type} [TopologicalSpace Y] (h : HSurf Y) (y : Y) :
    ∃ U ∈ 𝓝 y, ∀ γ : Path y y, range γ ⊆ U → γ.Homotopic (.refl y) :=
  by
  obtain ⟨e, he⟩ := h y
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 e.open_target
  have h1 : (e y).val ∈ O := by have := e.map_source he; rw [← hO'] at this; exact this
  obtain ⟨r, hr, h2⟩ := Metric.isOpen_iff.1 hO _ h1
  let P : ℝ × ℝ → HP := fun z => ⟨(z.1, max z.2 0), le_max_right _ _⟩
  have hP : Continuous P := by fun_prop
  have hP' : ∀ z : HP, P z.val = z := fun z => Subtype.ext (Prod.ext rfl (max_eq_left z.property))
  let K : Set (ℝ × ℝ) := Metric.ball (e y).val r ∩ {z | 0 ≤ z.2}
  have hK : Convex ℝ K := (convex_ball _ _).inter convex_HP
  have hKt : MapsTo P K e.target := fun z hz =>
    by
    have : P z = ⟨z, hz.2⟩ := hP' ⟨z, hz.2⟩
    rw [this, ← hO']; exact h2 hz.1
  refine
    ⟨e.source ∩ e ⁻¹' (Subtype.val ⁻¹' Metric.ball (e y).val r),
      (e.isOpen_inter_preimage
            (Metric.isOpen_ball.preimage continuous_subtypeVal)).mem_nhds
        ⟨he, show (e y).val ∈ Metric.ball (e y).val r from Metric.mem_ball_self hr⟩,
      fun γ hγ => ?_⟩
  have hs : ∀ t, γ t ∈ e.source := fun t => (hγ ⟨t, rfl⟩).1
  have hc : Continuous fun t => (e (γ t)).val :=
    continuous_subtypeVal.comp (e.continuousOn.comp_continuous γ.continuous hs)
  have h3 :=
    hom_convex (S := univ) hK (γ := e.symm ∘ P)
      (e.continuousOn_symm.comp hP.continuousOn hKt) (mapsTo_univ _ _) hc
      (continuous_const (y := (e y).val)) (fun t => ⟨(hγ ⟨t, rfl⟩).2, (e (γ t)).property⟩)
      (fun _ => ⟨Metric.mem_ball_self hr, (e y).property⟩) (by simp) (by simp)
  have e1 : (e.symm ∘ P) ∘ (fun t => (e (γ t)).val) = γ :=
    by funext t; simp only [comp_apply, hP']; exact e.left_inv (hs t)
  have e2 : (e.symm ∘ P) ∘ (fun _ : unitInterval => (e y).val) = Path.refl y := by
    funext t
    simp only [comp_apply, hP']
    exact e.left_inv he
  rw [e1, e2] at h3
  refine Hom.homotopic ?_ ?_ h3
  · simp only [γ.source, comp_apply, hP', e.left_inv he]; exact subset_rfl
  · simp only [γ.target, comp_apply, hP', e.left_inv he]; exact subset_rfl

/-- a space with a local homeomorphism to a surface is a surface -/
lemma HSurf.of_loc {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (h : HSurf Y)
    {p : Z → Y} (hp : IsLocalHomeomorph p) : HSurf Z := fun z =>
  by
  obtain ⟨e, he, rfl⟩ := hp z
  obtain ⟨e', he'⟩ := h (e z)
  exact ⟨e.trans e', by rw [OpenPartialHomeomorph.trans_source]; exact ⟨he, he'⟩⟩

/-! ## C3. Second countability of connected spaces over a surface (Poincaré, Volterra) -/

/-- **Poincaré, Volterra.** A connected space with a separated local homeomorphism to a second
countable, locally connected space is second countable. -/
theorem secondCountable_of_loc {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [SecondCountableTopology Y] [LocallyConnectedSpace Y] [ConnectedSpace Z] {p : Z → Y}
    (hp : IsLocalHomeomorph p) (hs : IsSeparatedMap p) : SecondCountableTopology Z := by
  have hb : TopologicalSpace.IsTopologicalBasis {W : Set Y | IsOpen W ∧ IsPreconnected W} := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun W hW => hW.1)
        fun y O hy hO => ?_
    exact ⟨connectedComponentIn O y, ⟨hO.connectedComponentIn,
        isPreconnected_connectedComponentIn⟩, mem_connectedComponentIn hy,
        connectedComponentIn_subset _ _⟩
  obtain ⟨𝔘, hU, hUc, hUb⟩ := hb.exists_countable
  -- a sheet over `W`
  let Sh : Set Y → Set Z → Prop := fun W V => IsOpen V ∧ V.Nonempty ∧ ∃ σ : Y → Z,
      ContinuousOn σ W ∧ (∀ w ∈ W, p (σ w) = w) ∧ σ '' W = V
  have hcov : ∀ z, ∃ W ∈ 𝔘, ∃ V, Sh W V ∧ z ∈ V := fun z => by
    obtain ⟨e, he, rfl⟩ := hp z
    obtain ⟨W, hW, h1, h2⟩ := hUb.exists_subset_of_mem_open (e.map_source he) e.open_target
    exact ⟨W, hW, e.symm '' W, ⟨e.symm.isOpen_image_of_subset_source (hU hW).1 h2, ⟨_, e z, h1,
        rfl⟩, e.symm, e.continuousOn_symm.mono h2, fun w hw => e.right_inv (h2 hw), rfl⟩,
      e z, h1, e.left_inv he⟩
  have huniq : ∀ W ∈ 𝔘, ∀ V V', Sh W V → Sh W V' → (V ∩ V').Nonempty → V = V' := by
    rintro W hW _ _ ⟨-, -, σ, h1, h2, rfl⟩ ⟨-, -, σ', h1', h2', rfl⟩ ⟨_, ⟨w, hw, rfl⟩, w', hw', e⟩
    have : w' = w := by rw [← h2 w hw, ← e, h2' w' hw']
    subst this
    exact (hs.eqOn_of_comp_eqOn hp.isLocallyInjective (hU hW).2 h1 h1' (fun u hu => (h2 u
        hu).trans (h2' u hu).symm) hw e.symm).image_eq
  have hsc : ∀ W V, Sh W V → SecondCountableTopology V := by
    rintro W _ ⟨ho, -, σ, h1, h2, rfl⟩
    have h3 : Injective fun v : σ '' W => p v := by
      rintro ⟨_, w, hw, rfl⟩ ⟨_, w', hw', rfl⟩ (e : p (σ w) = p (σ w'))
      rw [h2 w hw, h2 w' hw'] at e; subst e; rfl
    exact ((hp.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
        h3).isInducing.secondCountableTopology
  let 𝔖 : Set (Set Z) := {V | ∃ W ∈ 𝔘, Sh W V}
  have hS : ∀ V ∈ 𝔖, {V' ∈ 𝔖 | (V' ∩ V).Nonempty}.Countable := by
    rintro V ⟨W₀, -, hV⟩
    have := hsc _ _ hV
    have h1 : {V' ∈ 𝔖 | (V' ∩ V).Nonempty} = ⋃ W ∈ 𝔘, {V' | Sh W V' ∧ (V' ∩ V).Nonempty} := by
      ext V'; simp only [𝔖, mem_ofPred_eq, mem_iUnion]; tauto
    rw [h1]
    refine hUc.biUnion fun W hW => Set.PairwiseDisjoint.countable_of_isOpen (α := V) (s :=
        fun V' => Subtype.val ⁻¹' V') (fun V₁ h1 V₂ h2 hne => ?_) (fun V' h => h.1.1.preimage
        continuous_subtypeVal)
      fun V' h => by obtain ⟨z, h3, h4⟩ := h.2; exact ⟨⟨z, h4⟩, h3⟩
    exact disjoint_left.2 fun x hx hx' => hne (huniq W hW _ _ h1.1 h2.1 ⟨x, hx, hx'⟩)
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨W₀, hW₀, V₀, hV₀, -⟩ := hcov z₀
  let 𝔄 : ℕ → Set (Set Z) := fun n => Nat.rec {V₀} (fun _ A => ⋃ V ∈ A, {V' ∈ 𝔖 | (V' ∩
      V).Nonempty}) n
  have hA : ∀ n, (𝔄 n).Countable ∧ 𝔄 n ⊆ 𝔖 := by
    intro n
    induction n with
    | zero => exact ⟨countable_singleton _, by intro V (hV : V = V₀); rw [hV]; exact ⟨W₀, hW₀, hV₀⟩⟩
    | succ n ih => exact ⟨ih.1.biUnion fun V hV => hS V (ih.2 hV), iUnion₂_subset fun V hV => fun
        V' h => h.1⟩
  let 𝔅 : Set (Set Z) := ⋃ n, 𝔄 n
  have hB : 𝔅.Countable := countable_iUnion fun n => (hA n).1
  have hB' : 𝔅 ⊆ 𝔖 := iUnion_subset fun n => (hA n).2
  have ho : ∀ V ∈ 𝔖, IsOpen V := fun V hV => by obtain ⟨W, -, h⟩ := hV; exact h.1
  have hun : ⋃₀ 𝔅 = univ := by
    refine IsClopen.eq_univ ⟨⟨?_⟩, isOpen_sUnion fun V hV => ho V (hB' hV)⟩ ?_
    · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      obtain ⟨W, hW, V, hV, hzV⟩ := hcov z
      refine mem_of_superset (hV.1.mem_nhds hzV) fun x hx hx' => hz ?_
      obtain ⟨V', hV', hx'⟩ := hx'
      obtain ⟨n, hn⟩ := mem_iUnion.1 hV'
      exact ⟨V, mem_iUnion.2 ⟨n + 1, mem_iUnion₂.2 ⟨V', hn, ⟨W, hW, hV⟩, x, hx, hx'⟩⟩, hzV⟩
    · obtain ⟨z, hz⟩ := hV₀.2.1
      exact ⟨z, V₀, mem_iUnion.2 ⟨0, rfl⟩, hz⟩
  have := hB.to_subtype
  have h2 : ∀ V : 𝔅, SecondCountableTopology V.val :=
    fun V => by obtain ⟨W, -, h⟩ := hB' V.property; exact hsc _ _ h
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun V : 𝔅 => V.val)
      (fun V => ho _ (hB' V.property)) (by rw [← sUnion_eq_iUnion]; exact hun)

end MLC.SCov
