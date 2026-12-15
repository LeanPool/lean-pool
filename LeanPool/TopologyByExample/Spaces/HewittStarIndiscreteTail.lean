/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcPathTools
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.HewittBaseCondensation

/-!
# Hewitt star indiscrete tail

We first build a regular, Hausdorff, strongly connected, path-connected, locally path-connected,
countably metacompact space `TopologyByExample.HewittStarIndiscreteTail.BaseSpace`: the Hewitt
star condensation over `unitInterval` anchored at `base 1` in which every raw point outside
`{base 0, base 1}` is joined to `base 1` by a copy of
`TopologyByExample.BernsteinNiemytzkiCorkscrew.Space` (no corkscrew end is attached to `base 0`).

We then form `TopologyByExample.HewittStarIndiscreteTail` by blowing up `base 0` into an
indiscrete pair `{of (base 0), twin}` via the induced topology along
`proj : HewittStarIndiscreteTail → BaseSpace` (`of x ↦ x`, `twin ↦ base 0`).

* `of (base 0)` and `twin` are distinct inseparable points, so the space is not T₀.
* Pulling back the topology of the regular, locally path-connected, countably metacompact space
  `BaseSpace` along the surjection `proj` preserves regularity, strong connectedness, path
  connectedness, local path connectedness, and countable metacompactness.
* The space is not completely regular, as it is strongly connected yet separates `of (base 0)`
  from the closed singleton `{of (base 1)}`.
* Because no corkscrew end is attached to `base 0`, every point `base s` (`0 < s < 1/2`)
  separates `base 0` from points of root coordinate `> s` inside the grown neighbourhood `W` of
  `base 0` in `BaseSpace`, and has a unique preimage under `proj`; hence no injective path can
  join `of (base 0)` to `twin`, so the space is neither arc connected nor locally arc connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal unitInterval

namespace TopologyByExample

namespace HewittStarIndiscreteTail

open HewittBaseCondensation DoubleJones

/-! ### The regular star-condensed interval base -/

/-- Raw points of the condensation over `unitInterval` outside `{base 0, base 1}`. -/
abbrev Attachable :=
  {x : RawPoint unitInterval // x ≠ .base (0 : unitInterval) ∧ x ≠ .base (1 : unitInterval)}

/-- The attachable raw points have the same cardinality as `unitInterval ⊕ ℝ`. -/
theorem cardinal_attachable : #Attachable = #(unitInterval ⊕ ℝ) := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (cardinal_rawPoint unitInterval).le
  · exact Cardinal.mk_le_of_injective
      (f := fun i : unitInterval ⊕ ℝ ↦
        (⟨.cork i 0 (Niemytzki.axisPt 0),
          ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩ : Attachable))
      fun _ _ h ↦ by
        have := congrArg Subtype.val h
        cases this
        rfl

/-- A fixed bijection attaching a Bernstein–Niemytzki corkscrew copy to every attachable raw
point. -/
def starEnum : (unitInterval ⊕ ℝ) ≃ Attachable :=
  Classical.choice (Cardinal.eq.mp cardinal_attachable.symm)

/-- The star attachment map: every corkscrew copy `i` joins `(starEnum i).val` at `.pos` to
`.base 1` at `.neg`, never touching `base 0`. -/
def starAttach (i : unitInterval ⊕ ℝ) : RawPoint unitInterval × RawPoint unitInterval :=
  ((starEnum i).val, .base (1 : unitInterval))

/-- The underlying regular star-condensed interval before blowing up `base 0`. -/
abbrev BaseSpace : Type :=
  HewittBaseCondensation.Condensed unitInterval starAttach

/-- The anchor point `base starAttach 1` in `BaseSpace`. -/
def anchorPt : BaseSpace :=
  base starAttach (1 : unitInterval)

/-- The unattached point `base starAttach 0` in `BaseSpace` that will be blown up. -/
def blownPt : BaseSpace :=
  base starAttach (0 : unitInterval)

private theorem blownPt_ne_anchorPt : blownPt ≠ anchorPt := fun h ↦
  zero_ne_one (base_injective h)

private theorem locallyPathConnectedSpace_base : LocallyPathConnectedSpace BaseSpace := by
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  infer_instance

private theorem countablyMetacompactSpace_base : CountablyMetacompactSpace BaseSpace :=
  countablyMetacompactSpace_condensed

private theorem stronglyConnectedSpace_base : StronglyConnectedSpace BaseSpace := by
  refine ⟨fun f x y ↦ ?_⟩
  have hnon0 (z : BaseSpace) (hz0 : z ≠ blownPt) : f z = f anchorPt := by
    by_cases hza : z = anchorPt
    · exact congrArg f hza
    · have hne0 : z.toRaw ≠ .base (0 : unitInterval) := fun h ↦ hz0 (Condensed.ext h)
      have hne1 : z.toRaw ≠ .base (1 : unitInterval) := fun h ↦ hza (Condensed.ext h)
      let i := starEnum.symm ⟨z.toRaw, hne0, hne1⟩
      have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq
        (f.comp ⟨copy starAttach i, continuous_copy i⟩)
      change f (copy starAttach i .neg) = f (copy starAttach i .pos) at h
      have hpos : copy starAttach i .pos = z := Condensed.ext (by
        change (starEnum i).val = z.toRaw
        simp [i])
      rw [hpos] at h
      exact h.symm
  have hblown : f blownPt = f anchorPt := by
    let a : ℕ → unitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 2), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
    have ha_tend : Tendsto a atTop (𝓝 (0 : unitInterval)) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      exact hinv.congr fun n ↦ (one_div _).symm
    have hfa : ∀ n : ℕ, f (base starAttach (a n)) = f anchorPt := by
      intro n
      apply hnon0
      intro hEq
      have ha0 : ((a n : unitInterval) : ℝ) = 0 := congrArg Subtype.val (base_injective hEq)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp only [a] at ha0
      linarith
    have ht1 : Tendsto (fun n ↦ f (base starAttach (a n))) atTop (𝓝 (f blownPt)) :=
      ((f.continuous.comp continuous_base).tendsto 0).comp ha_tend
    have ht2 : Tendsto (fun n ↦ f (base starAttach (a n))) atTop (𝓝 (f anchorPt)) := by
      simp [hfa]
    exact tendsto_nhds_unique ht1 ht2
  have hconst (z : BaseSpace) : f z = f anchorPt := by
    by_cases hz : z = blownPt
    · exact hz ▸ hblown
    · exact hnon0 z hz
  exact (hconst x).trans (hconst y).symm

private theorem pathPreconnectedSpace_base : PathPreconnectedSpace BaseSpace := by
  refine ⟨fun x y ↦ ?_⟩
  have hjoin (z : BaseSpace) : Joined z anchorPt := by
    by_cases hz0 : z = blownPt
    · subst hz0
      exact ⟨{
        toFun := base starAttach
        continuous_toFun := continuous_base
        source' := rfl
        target' := rfl
      }⟩
    · by_cases hza : z = anchorPt
      · subst hza; exact Joined.refl _
      · have hne0 : z.toRaw ≠ .base (0 : unitInterval) := fun h ↦ hz0 (Condensed.ext h)
        have hne1 : z.toRaw ≠ .base (1 : unitInterval) := fun h ↦ hza (Condensed.ext h)
        let i := starEnum.symm ⟨z.toRaw, hne0, hne1⟩
        obtain ⟨p, _⟩ := BernsteinNiemytzkiCorkscrew.arcConnectedSpace.exists_injective_path
          .pos .neg (by intro h; cases h)
        have hpos : copy starAttach i .pos = z := Condensed.ext (by
          change (starEnum i).val = z.toRaw
          simp [i])
        exact ⟨{
          toFun := fun t ↦ copy starAttach i (p t)
          continuous_toFun := (continuous_copy i).comp p.continuous
          source' := by rw [p.source]; exact hpos
          target' := by rw [p.target]; rfl
        }⟩
  exact (hjoin x).trans (hjoin y).symm

end HewittStarIndiscreteTail

/-! ### Blowing up `base 0` into an indiscrete pair -/

/-- The Hewitt star indiscrete tail: `HewittStarIndiscreteTail.BaseSpace` with the single point
`base 0` blown up into an indiscrete pair `{of (base 0), twin}`. -/
inductive HewittStarIndiscreteTail : Type where
  /-- A point copied from `BaseSpace`. -/
  | of (x : HewittStarIndiscreteTail.BaseSpace)
  /-- The twin of `of (base 0)`, inseparable from it. -/
  | twin

namespace HewittStarIndiscreteTail

open HewittBaseCondensation DoubleJones

/-- Projection collapsing the indiscrete pair `{of blownPt, twin}` to `blownPt`. -/
def proj : HewittStarIndiscreteTail → BaseSpace
  | .of x => x
  | .twin => blownPt

instance instTopologicalSpace : TopologicalSpace HewittStarIndiscreteTail :=
  TopologicalSpace.induced proj inferInstance

instance : Nonempty HewittStarIndiscreteTail := ⟨twin⟩

instance : Nontrivial HewittStarIndiscreteTail := ⟨⟨of blownPt, twin, fun h ↦ by cases h⟩⟩

/-- `HewittStarIndiscreteTail` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton HewittStarIndiscreteTail :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

theorem continuous_proj : Continuous proj := continuous_induced_dom

theorem continuous_of : Continuous of :=
  continuous_induced_rng.mpr continuous_id

theorem of_injective : Function.Injective of := fun _ _ h ↦ by cases h; rfl

theorem proj_surjective : Function.Surjective proj := fun x ↦ ⟨of x, rfl⟩

/-- `of blownPt` and `twin` are inseparable, so `HewittStarIndiscreteTail` is not T₀. -/
theorem not_t0Space : ¬T0Space HewittStarIndiscreteTail := by
  intro h
  have hinsep : Inseparable (of blownPt) twin := by
    rw [inseparable_iff_forall_isOpen]
    intro U hU
    obtain ⟨V, _, rfl⟩ := isOpen_induced_iff.mp hU
    rfl
  exact (fun hEq : of blownPt = twin ↦ by cases hEq) hinsep.eq

/-- `HewittStarIndiscreteTail` is regular, inheriting regularity from `BaseSpace` via the
induced topology. -/
theorem regularSpace : RegularSpace HewittStarIndiscreteTail :=
  IsInducing.regularSpace ⟨rfl⟩

/-- `HewittStarIndiscreteTail` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace HewittStarIndiscreteTail := by
  refine ⟨fun f x y ↦ ?_⟩
  have hbase : ∀ u v : BaseSpace, f (of u) = f (of v) :=
    stronglyConnectedSpace_base.apply_eq_apply (f.comp ⟨of, continuous_of⟩)
  have htwin : f twin = f (of blownPt) := by
    have hinsep : Inseparable twin (of blownPt) := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      obtain ⟨V, _, rfl⟩ := isOpen_induced_iff.mp hU
      rfl
    exact (hinsep.map f.continuous).eq
  cases x with
  | of u =>
    cases y with
    | of v => exact hbase u v
    | twin => exact (hbase u blownPt).trans htwin.symm
  | twin =>
    cases y with
    | of v => exact htwin.trans (hbase blownPt v)
    | twin => rfl

/-- `HewittStarIndiscreteTail` is not completely regular: it is strongly connected, yet
`of blownPt` does not belong to the closed set `{of anchorPt}`. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace HewittStarIndiscreteTail := by
  intro hCR
  have hcl : IsClosed ({of anchorPt} : Set HewittStarIndiscreteTail) := by
    have hEq : ({of anchorPt} : Set HewittStarIndiscreteTail) = proj ⁻¹' {anchorPt} := by
      ext z
      cases z with
      | of x => simp [proj, of_injective.eq_iff]
      | twin => simp [proj, blownPt_ne_anchorPt]
    rw [hEq]
    exact isClosed_singleton.preimage continuous_proj
  have hnot : of blownPt ∉ ({of anchorPt} : Set HewittStarIndiscreteTail) := fun h ↦
    blownPt_ne_anchorPt (of_injective h)
  obtain ⟨f, hf_cont, hf0, hf1⟩ := hCR.completely_regular (of blownPt) {of anchorPt} hcl hnot
  let g : C(HewittStarIndiscreteTail, ℝ) :=
    ⟨fun z ↦ (f z : ℝ), continuous_subtype_val.comp hf_cont⟩
  have heq := stronglyConnectedSpace.apply_eq_apply g (of blownPt) (of anchorPt)
  change (f (of blownPt) : ℝ) = (f (of anchorPt) : ℝ) at heq
  rw [hf0, hf1 rfl] at heq
  norm_num at heq

/-- `HewittStarIndiscreteTail` is path connected. -/
theorem pathPreconnectedSpace : PathPreconnectedSpace HewittStarIndiscreteTail := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := pathPreconnectedSpace_base.joined (proj x) (proj y)
  let qFun : unitInterval → HewittStarIndiscreteTail :=
    fun t ↦ if t = 0 then x else if t = 1 then y else of (p t)
  have hproj_q : proj ∘ qFun = p := by
    ext t
    dsimp only [Function.comp_def, qFun]
    by_cases h0 : t = 0
    · simp [h0]
    · by_cases h1 : t = 1
      · simp [h1]
      · simp [h0, h1, proj]
  have hq_cont : Continuous qFun := by
    rw [continuous_induced_rng]
    simpa only [hproj_q] using p.continuous
  exact ⟨{
    toFun := qFun
    continuous_toFun := hq_cont
    source' := by simp [qFun]
    target' := by
      have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
      simp [qFun, h10]
  }⟩

/-- `HewittStarIndiscreteTail` is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace HewittStarIndiscreteTail := by
  let _ := locallyPathConnectedSpace_base
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨V, ⟨hV_nhds, hV_pc⟩, hVW⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis (proj x)).mem_iff.mp (hW_open.mem_nhds hxO)
  refine ⟨proj ⁻¹' V, continuous_proj.continuousAt.preimage_mem_nhds hV_nhds, ?_,
    (preimage_mono hVW).trans hOU⟩
  refine ⟨x, show proj x ∈ V from mem_of_mem_nhds hV_nhds, fun y hy ↦ ?_⟩
  obtain ⟨p, hp⟩ := hV_pc.joinedIn (proj x) (mem_of_mem_nhds hV_nhds) (proj y) hy
  let qFun : unitInterval → HewittStarIndiscreteTail :=
    fun t ↦ if t = 0 then x else if t = 1 then y else of (p t)
  have hproj_q : proj ∘ qFun = p := by
    ext t
    dsimp only [Function.comp_def, qFun]
    by_cases h0 : t = 0
    · simp [h0]
    · by_cases h1 : t = 1
      · simp [h1]
      · simp [h0, h1, proj]
  have hq_cont : Continuous qFun := by
    rw [continuous_induced_rng]
    simpa only [hproj_q] using p.continuous
  let q : Path x y :=
    { toFun := qFun
      continuous_toFun := hq_cont
      source' := by simp [qFun]
      target' := by
        have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
        simp [qFun, h10] }
  refine ⟨q, fun t ↦ ?_⟩
  change proj (qFun t) ∈ V
  have : proj (qFun t) = p t := congrFun hproj_q t
  rw [this]
  exact hp t

/-- `HewittStarIndiscreteTail` is countably metacompact: any countable open cover is the preimage
of a countable open cover of `BaseSpace`, whose point-finite open refinement pulls back directly. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace HewittStarIndiscreteTail := by
  let _ := countablyMetacompactSpace_base
  refine ⟨fun U hUc hUo hUcov ↦ ?_⟩
  have hpre_eq : ∀ u ∈ U, proj ⁻¹' (of ⁻¹' u) = u := by
    intro u hu
    obtain ⟨w, _, rfl⟩ := isOpen_induced_iff.mp (hUo u hu)
    rfl
  let U' : Set (Set BaseSpace) := (fun u ↦ of ⁻¹' u) '' U
  have hU'c : U'.Countable := hUc.image _
  have hU'o : ∀ u' ∈ U', IsOpen u' := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hUo u hu).preimage continuous_of
  have hU'cov : ⋃₀ U' = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨u, hu, hyu⟩ := mem_sUnion.mp (hUcov ▸ mem_univ (of y))
    exact mem_sUnion.mpr ⟨of ⁻¹' u, ⟨u, hu, rfl⟩, hyu⟩
  obtain ⟨V', hV'o, hV'cov, hV'pf, hV'ref⟩ :=
    countablyMetacompactSpace_base.pointFinite_refinement U' hU'c hU'o hU'cov
  let V : Set (Set HewittStarIndiscreteTail) := (fun w ↦ proj ⁻¹' w) '' V'
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hV'o w hw).preimage continuous_proj
  · apply eq_univ_of_forall
    intro x
    obtain ⟨w, hw, hxw⟩ := mem_sUnion.mp (hV'cov ▸ mem_univ (proj x))
    exact mem_sUnion.mpr ⟨proj ⁻¹' w, ⟨w, hw, rfl⟩, hxw⟩
  · intro x
    have hfin : {w : V' | proj x ∈ w.val}.Finite := hV'pf (proj x)
    have : Finite {w : V' | proj x ∈ w.val} := hfin.to_subtype
    let f : {v : V | x ∈ v.val} → {w : V' | proj x ∈ w.val} := fun v ↦
      ⟨⟨v.val.property.choose, v.val.property.choose_spec.1⟩, by
        have hv : proj ⁻¹' v.val.property.choose = v.val.val := v.val.property.choose_spec.2
        have hx : x ∈ v.val.val := v.property
        rwa [← hv] at hx⟩
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ hEq
      have hw : v₁.val.property.choose = v₂.val.property.choose :=
        congrArg (fun z : {w : V' | proj x ∈ w.val} ↦ z.val.val) hEq
      apply Subtype.ext
      apply Subtype.ext
      rw [← v₁.val.property.choose_spec.2, ← v₂.val.property.choose_spec.2, hw]
    have : Finite {v : V | x ∈ v.val} := Finite.of_injective f hf_inj
    exact Set.toFinite _
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u', ⟨u, hu, rfl⟩, hwu⟩ := hV'ref w hw
    exact ⟨u, hu, by rw [← hpre_eq u hu]; exact preimage_mono hwu⟩

/-! ### Failure of arc connectedness and local arc connectedness -/

private def starEndTail (b : Bool) : Set BernsteinNiemytzkiCorkscrew.Space :=
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  if b then h.choose_spec.choose else h.choose

private theorem isOpen_starEndTail (b : Bool) : IsOpen (starEndTail b) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  cases b
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2.1

private theorem disjoint_starEndTail : Disjoint (starEndTail false) (starEndTail true) := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  exact h.choose_spec.choose_spec.2.2.2.2

private theorem tip_mem_starEndTail_iff (b c : Bool) : tip c ∈ starEndTail b ↔ c = b := by
  let h := t2_separation
    (show (DoubleJones.Space.neg : BernsteinNiemytzkiCorkscrew.Space) ≠ .pos by intro h; cases h)
  have hneg : tip false ∈ starEndTail false := h.choose_spec.choose_spec.2.2.1
  have hpos : tip true ∈ starEndTail true := h.choose_spec.choose_spec.2.2.2.1
  have hdisj := disjoint_starEndTail
  cases b <;> cases c
  · simp [hneg]
  · simp [disjoint_right.mp hdisj hpos]
  · simp [disjoint_left.mp hdisj hneg]
  · simp [hpos]

private def starTailGrow (V : Set unitInterval) : Set BaseSpace :=
  grow starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail)

private theorem isOpen_starTailGrow {V : Set unitInterval} (hV : IsOpen V) :
    IsOpen (starTailGrow V) :=
  isOpen_grow (fun _ _ h ↦ h) (fun _ b c ↦ tip_mem_starEndTail_iff b c) hV
    (fun _ ↦ isOpen_empty) (fun _ b ↦ isOpen_starEndTail b)

private theorem mem_starTailGrow_iff {V : Set unitInterval} {x : BaseSpace} :
    x ∈ starTailGrow V ↔ ∃ b ∈ V, x ∈ starTailGrow {b} := by
  constructor
  · intro hx
    change Reached starAttach V (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed b hb => exact ⟨b, hb, Reached.baseSeed b rfl⟩
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ ht ih =>
      obtain ⟨b, hb, hrb⟩ := ih
      exact ⟨b, hb, Reached.child i k y c hrb ht⟩
  · rintro ⟨b, hb, hrb⟩
    exact grow_mono (singleton_subset_iff.mpr hb) (fun _ ↦ Subset.rfl) (fun _ _ ↦ Subset.rfl) hrb

private theorem eq_of_mem_starTailGrow_singleton {b₁ b₂ : unitInterval} {x : BaseSpace}
    (h₁ : x ∈ starTailGrow {b₁}) (h₂ : x ∈ starTailGrow {b₂}) : b₁ = b₂ := by
  change Reached starAttach {b₁} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at h₁
  induction h₁ with
  | baseSeed b hb =>
    have hb₁ : b = b₁ := hb
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        (base starAttach b) from h₂) with
    | baseSeed _ hb₂ => exact hb₁.symm.trans hb₂
  | corkSeed _ _ _ h => exact False.elim h
  | child i k y c₁ _ ht₁ ih =>
    cases (show Reached starAttach {b₂} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        ⟨.cork i k y⟩ from h₂) with
    | corkSeed _ _ _ h => exact False.elim h
    | child _ _ _ c₂ hp₂ ht₂ =>
      have hc : c₁ = c₂ := by
        cases c₁ <;> cases c₂
        · rfl
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₁ ht₂)
        · exact False.elim (disjoint_left.mp disjoint_starEndTail ht₂ ht₁)
        · rfl
      subst hc
      exact ih hp₂

/-- Because no corkscrew end is attached to `base 0`, `starTailGrow {0}` is a singleton. -/
private theorem starTailGrow_zero_eq_singleton :
    starTailGrow {(0 : unitInterval)} = {blownPt} := by
  ext x
  constructor
  · intro hx
    change Reached starAttach {(0 : unitInterval)} (fun _ ↦ ∅) (fun _ ↦ starEndTail) x at hx
    induction hx with
    | baseSeed p hp =>
      have : p = 0 := hp
      exact congrArg (base starAttach) this
    | corkSeed _ _ _ h => exact False.elim h
    | child i k y c _ _ ih =>
      exfalso
      cases c
      · exact blownPt_ne_anchorPt ih.symm
      · exact (starEnum i).property.1 (congrArg Condensed.toRaw ih)
  · rintro rfl
    exact Reached.baseSeed 0 rfl

/-- For any `b₀ ≠ 1`, removing `base starAttach b₀` from `starTailGrow {b₀}` leaves an open set
in `BaseSpace`. -/
private theorem isOpen_starTailGrow_singleton_sdiff {b₀ : unitInterval} (hb₀ : b₀ ≠ 1) :
    IsOpen (starTailGrow {b₀} \ {base starAttach b₀}) := by
  classical
  let S : Set BaseSpace := starTailGrow {b₀} \ {base starAttach b₀}
  refine isOpen_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · have hpre : base starAttach ⁻¹' S = ∅ := by
      ext b
      simp only [S, preimage_sdiff, starTailGrow, preimage_base_grow, Set.mem_sdiff,
        mem_singleton_iff, mem_preimage, base_injective.eq_iff, and_not_self, mem_empty_iff_false]
    rw [hpre]
    exact isOpen_empty
  · have hanchor_not : anchor starAttach i false ∉ starTailGrow {b₀} := by
      intro hmem
      have : (1 : unitInterval) ∈ base starAttach ⁻¹' starTailGrow {b₀} := hmem
      dsimp only [starTailGrow] at this
      rw [preimage_base_grow] at this
      exact hb₀ this.symm
    have hpre_grow : copy starAttach i ⁻¹' starTailGrow {b₀} =
        if anchor starAttach i true ∈ starTailGrow {b₀} then starEndTail true else ∅ := by
      dsimp only [starTailGrow]
      rw [preimage_copy_grow (S := fun _ ↦ ∅) (fun _ _ h ↦ h)
        (fun _ b c ↦ tip_mem_starEndTail_iff b c)]
      ext t
      simp only [empty_union, mem_iUnion]
      constructor
      · rintro ⟨b, hb, ht⟩
        cases b
        · exact (hanchor_not hb).elim
        · simpa [hb] using ht
      · intro ht
        by_cases hpos : anchor starAttach i true ∈
            grow starAttach {b₀} (fun _ ↦ ∅) (fun _ ↦ starEndTail)
        · simp only [hpos, ↓reduceIte] at ht
          exact ⟨true, hpos, ht⟩
        · simp only [hpos, ↓reduceIte] at ht
          exact ht.elim
    have hpre_pt : copy starAttach i ⁻¹' {base starAttach b₀} =
        if anchor starAttach i true = base starAttach b₀ then
          ({DoubleJones.Space.pos} : Set BernsteinNiemytzkiCorkscrew.Space)
        else ∅ := by
      ext t
      cases t with
      | neg =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, fun h ↦ by cases h⟩
        · exact ⟨fun hEq ↦ (hb₀ (base_injective hEq).symm).elim, False.elim⟩
      | pos =>
        change anchor starAttach i true = base starAttach b₀ ↔ _
        split_ifs with hEq <;> simp [hEq]
      | point k y =>
        simp only [mem_preimage, mem_singleton_iff]
        split_ifs
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · intro h; cases h
        · constructor
          · intro hEq; have := congrArg Condensed.toRaw hEq; cases this
          · exact False.elim
    rw [preimage_sdiff, hpre_grow, hpre_pt]
    split_ifs
    · exact (isOpen_starEndTail true).sdiff isClosed_singleton
    · exact (isOpen_starEndTail true).sdiff isClosed_empty
    · exact isOpen_empty.sdiff isClosed_singleton
    · exact isOpen_empty.sdiff isClosed_empty

/-- Cut-point lemma inside `W = starTailGrow {t | (t : ℝ) < 1 / 2}`: any continuous curve in `W`
whose endpoints have roots on opposite sides of `s` (`0 < s < 1/2`) must hit `base starAttach s`. -/
private theorem exists_hit_of_cross {γ : unitInterval → BaseSpace} (hγ_cont : Continuous γ)
    {a c : unitInterval} (hac : a ≤ c)
    (hγ_in : ∀ t ∈ Icc a c, γ t ∈ starTailGrow {u : unitInterval | (u : ℝ) < 1 / 2})
    {s : unitInterval} (hs_lt : (s : ℝ) < 1 / 2)
    {p₁ p₂ : unitInterval}
    (hp₁_reach : γ a ∈ starTailGrow {p₁}) (hp₂_reach : γ c ∈ starTailGrow {p₂})
    (hcross : ((p₁ : ℝ) < (s : ℝ) ∧ (s : ℝ) < (p₂ : ℝ)) ∨
      ((s : ℝ) < (p₁ : ℝ) ∧ (p₂ : ℝ) < (s : ℝ))) :
    ∃ t ∈ Ioo a c, γ t = base starAttach s := by
  let U₀ : Set unitInterval := {u | (u : ℝ) < 1 / 2}
  let L : Set unitInterval := {u | (u : ℝ) < (s : ℝ)}
  let R : Set unitInterval := {u | (s : ℝ) < (u : ℝ) ∧ (u : ℝ) < 1 / 2}
  have hL_open : IsOpen L := isOpen_lt continuous_subtype_val continuous_const
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hs_ne_one : s ≠ 1 := fun hEq ↦ by
    have : (s : ℝ) = 1 := congrArg Subtype.val hEq
    linarith
  let O_L : Set BaseSpace := starTailGrow L
  let O_R : Set BaseSpace := starTailGrow R
  let O_C : Set BaseSpace := starTailGrow {s} \ {base starAttach s}
  have hOL_open : IsOpen O_L := isOpen_starTailGrow hL_open
  have hOR_open : IsOpen O_R := isOpen_starTailGrow hR_open
  have hOC_open : IsOpen O_C := isOpen_starTailGrow_singleton_sdiff hs_ne_one
  by_contra hno
  push Not at hno
  have hp₁U : p₁ ∈ U₀ := by
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hγ_in a (left_mem_Icc.mpr hac))
    exact (eq_of_mem_starTailGrow_singleton hp₁_reach hqr) ▸ hqU
  have hp₂U : p₂ ∈ U₀ := by
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hγ_in c (right_mem_Icc.mpr hac))
    exact (eq_of_mem_starTailGrow_singleton hp₂_reach hqr) ▸ hqU
  have hne_all : ∀ t ∈ Icc a c, γ t ≠ base starAttach s := by
    intro t ht hEq
    have hta : t ≠ a := by
      intro h; subst h
      have heq := eq_of_mem_starTailGrow_singleton hp₁_reach (hEq ▸ Reached.baseSeed _ rfl)
      have : (p₁ : ℝ) = (s : ℝ) := congrArg Subtype.val heq
      rcases hcross with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have htc : t ≠ c := by
      intro h; subst h
      have heq := eq_of_mem_starTailGrow_singleton hp₂_reach (hEq ▸ Reached.baseSeed _ rfl)
      have : (p₂ : ℝ) = (s : ℝ) := congrArg Subtype.val heq
      rcases hcross with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    exact hno t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htc⟩ hEq
  have hpart : ∀ t ∈ Icc a c, γ t ∈ O_L ∨ γ t ∈ O_R ∪ O_C := by
    intro t ht
    obtain ⟨q, hqU, hqr⟩ := mem_starTailGrow_iff.mp (hγ_in t ht)
    rcases lt_trichotomy (q : ℝ) (s : ℝ) with hlt | heq | hgt
    · exact Or.inl (mem_starTailGrow_iff.mpr ⟨q, hlt, hqr⟩)
    · exact Or.inr (Or.inr ⟨Subtype.ext heq ▸ hqr, hne_all t ht⟩)
    · exact Or.inr (Or.inl (mem_starTailGrow_iff.mpr ⟨q, ⟨hgt, hqU⟩, hqr⟩))
  have hdisj : Disjoint O_L (O_R ∪ O_C) := by
    rw [Set.disjoint_left]
    intro z hzL hzRC
    obtain ⟨q₁, hq₁L, hr₁⟩ := mem_starTailGrow_iff.mp hzL
    rcases hzRC with hzR | ⟨hzs, _⟩
    · obtain ⟨q₂, hq₂R, hr₂⟩ := mem_starTailGrow_iff.mp hzR
      have hqeq : q₁ = q₂ := eq_of_mem_starTailGrow_singleton hr₁ hr₂
      subst hqeq
      exact lt_asymm hq₁L hq₂R.1
    · have hqeq : q₁ = s := eq_of_mem_starTailGrow_singleton hr₁ hzs
      subst hqeq
      exact lt_irrefl _ (show (q₁ : ℝ) < (q₁ : ℝ) from hq₁L)
  have hconn : IsPreconnected (γ '' Icc a c) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hsub : γ '' Icc a c ⊆ O_L ∪ (O_R ∪ O_C) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hpart t ht
  have hneL : (γ '' Icc a c ∩ O_L).Nonempty := by
    rcases hcross with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨γ a, ⟨a, left_mem_Icc.mpr hac, rfl⟩, mem_starTailGrow_iff.mpr ⟨p₁, h1, hp₁_reach⟩⟩
    · exact ⟨γ c, ⟨c, right_mem_Icc.mpr hac, rfl⟩, mem_starTailGrow_iff.mpr ⟨p₂, h2, hp₂_reach⟩⟩
  have hneR : (γ '' Icc a c ∩ (O_R ∪ O_C)).Nonempty := by
    rcases hcross with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨γ c, ⟨c, right_mem_Icc.mpr hac, rfl⟩,
        Or.inl (mem_starTailGrow_iff.mpr ⟨p₂, ⟨h2, hp₂U⟩, hp₂_reach⟩)⟩
    · exact ⟨γ a, ⟨a, left_mem_Icc.mpr hac, rfl⟩,
        Or.inl (mem_starTailGrow_iff.mpr ⟨p₁, ⟨h1, hp₁U⟩, hp₁_reach⟩)⟩
  obtain ⟨z, _, hzL, hzRC⟩ :=
    hconn O_L (O_R ∪ O_C) hOL_open (hOR_open.union hOC_open) hsub hneL hneR
  exact Set.disjoint_left.mp hdisj hzL hzRC

/-- No injective continuous path in `HewittStarIndiscreteTail` joins `of blownPt` to `twin`. -/
private theorem no_injective_path_blownPt_twin
    (γ : Path (of blownPt) twin) (hγ_inj : Function.Injective γ) : False := by
  let U₀ : Set unitInterval := {u | (u : ℝ) < 1 / 2}
  have hU₀_open : IsOpen U₀ := isOpen_lt continuous_subtype_val continuous_const
  let W : Set BaseSpace := starTailGrow U₀
  have hW_open : IsOpen W := isOpen_starTailGrow hU₀_open
  let O : Set HewittStarIndiscreteTail := proj ⁻¹' W
  have hO_open : IsOpen O := hW_open.preimage continuous_proj
  have h0W : blownPt ∈ W := Reached.baseSeed 0 (by norm_num [U₀])
  -- Find `t₁ ∈ (0, 1/2)` with `γ([0, t₁]) ⊆ O`.
  have h0_nhds : γ ⁻¹' O ∈ 𝓝 (0 : unitInterval) :=
    γ.continuous.continuousAt.preimage_mem_nhds (hO_open.mem_nhds (by simpa [O, proj] using h0W))
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhds_iff.mp h0_nhds
  let r₁ : ℝ := min (ε₁ / 2) (1 / 4)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hε₁_pos) (by norm_num)
  have hr₁_lt_half : r₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let t₁ : unitInterval := ⟨r₁, hr₁_pos.le, hr₁_lt_half.le.trans (by norm_num)⟩
  have hγ_left : ∀ t ∈ Icc (0 : unitInterval) t₁, proj (γ t) ∈ W := by
    intro t ht
    have hdist : dist t (0 : unitInterval) < ε₁ := by
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.property.1]
      exact (show (t : ℝ) ≤ r₁ from ht.2).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hε₁_pos))
    exact hε₁_ball hdist
  have hγ_t₁_ne0 : proj (γ t₁) ≠ blownPt := by
    intro hEq
    cases h : γ t₁ with
    | of x =>
      have hx : x = blownPt := by simpa [h, proj] using hEq
      have h0 : t₁ = 0 := hγ_inj (by rw [h, hx, γ.source])
      have : r₁ = 0 := congrArg Subtype.val h0
      linarith
    | twin =>
      have h1 : t₁ = 1 := hγ_inj (by rw [h, γ.target])
      have : r₁ = 1 := congrArg Subtype.val h1
      linarith
  obtain ⟨p₁, hp₁U, hp₁_reach⟩ :=
    mem_starTailGrow_iff.mp (hγ_left t₁ (right_mem_Icc.mpr t₁.property.1))
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by
    rcases eq_or_lt_of_le p₁.property.1 with h0 | hpos
    · exfalso
      have hp₁0 : p₁ = 0 := Subtype.ext h0.symm
      rw [hp₁0, starTailGrow_zero_eq_singleton] at hp₁_reach
      exact hγ_t₁_ne0 hp₁_reach
    · exact hpos
  -- Find `t₂ ∈ (1/2, 1)` with `γ([t₂, 1]) ⊆ O`.
  have h1_nhds : γ ⁻¹' O ∈ 𝓝 (1 : unitInterval) :=
    γ.continuous.continuousAt.preimage_mem_nhds (hO_open.mem_nhds (by simpa [O, proj] using h0W))
  obtain ⟨ε₂, hε₂_pos, hε₂_ball⟩ := Metric.mem_nhds_iff.mp h1_nhds
  let r₂ : ℝ := min (ε₂ / 2) (1 / 4)
  have hr₂_pos : 0 < r₂ := lt_min (half_pos hε₂_pos) (by norm_num)
  have hr₂_le : r₂ ≤ 1 / 4 := min_le_right _ _
  let t₂ : unitInterval := ⟨1 - r₂, by linarith, by linarith⟩
  have ht₁_lt_t₂ : t₁ < t₂ := by
    change r₁ < 1 - r₂
    linarith [min_le_right (ε₁ / 2) (1 / 4)]
  have hγ_right : ∀ t ∈ Icc t₂ (1 : unitInterval), proj (γ t) ∈ W := by
    intro t ht
    have hdist : dist t (1 : unitInterval) < ε₂ := by
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr t.property.2)]
      have ht_ge : 1 - r₂ ≤ (t : ℝ) := ht.1
      have hr₂_lt : r₂ < ε₂ := (min_le_left _ _).trans_lt (half_lt_self hε₂_pos)
      linarith
    exact hε₂_ball hdist
  have hγ_t₂_ne0 : proj (γ t₂) ≠ blownPt := by
    intro hEq
    cases h : γ t₂ with
    | of x =>
      have hx : x = blownPt := by simpa [h, proj] using hEq
      have h0 : t₂ = 0 := hγ_inj (by rw [h, hx, γ.source])
      have : 1 - r₂ = 0 := congrArg Subtype.val h0
      linarith
    | twin =>
      have h1 : t₂ = 1 := hγ_inj (by rw [h, γ.target])
      have : 1 - r₂ = 1 := congrArg Subtype.val h1
      linarith
  obtain ⟨p₂, hp₂U, hp₂_reach⟩ :=
    mem_starTailGrow_iff.mp (hγ_right t₂ (left_mem_Icc.mpr t₂.property.2))
  have hp₂_pos : (0 : ℝ) < (p₂ : ℝ) := by
    rcases eq_or_lt_of_le p₂.property.1 with h0 | hpos
    · exfalso
      have hp₂0 : p₂ = 0 := Subtype.ext h0.symm
      rw [hp₂0, starTailGrow_zero_eq_singleton] at hp₂_reach
      exact hγ_t₂_ne0 hp₂_reach
    · exact hpos
  -- Choose a shared positive cut-point `s = min p₁ p₂ / 2`.
  let sv : ℝ := min (p₁ : ℝ) (p₂ : ℝ) / 2
  have hsv_pos : 0 < sv := half_pos (lt_min hp₁_pos hp₂_pos)
  have hsv_lt_p₁ : sv < (p₁ : ℝ) :=
    (half_lt_self (lt_min hp₁_pos hp₂_pos)).trans_le (min_le_left _ _)
  have hsv_lt_p₂ : sv < (p₂ : ℝ) :=
    (half_lt_self (lt_min hp₁_pos hp₂_pos)).trans_le (min_le_right _ _)
  have hsv_lt_half : sv < 1 / 2 := hsv_lt_p₁.trans hp₁U
  let s : unitInterval := ⟨sv, hsv_pos.le, hsv_lt_half.le.trans (by norm_num)⟩
  have h0_reach : proj (γ 0) ∈ starTailGrow {(0 : unitInterval)} := by
    rw [γ.source]; exact Reached.baseSeed 0 rfl
  have h1_reach : proj (γ 1) ∈ starTailGrow {(0 : unitInterval)} := by
    rw [γ.target]; exact Reached.baseSeed 0 rfl
  obtain ⟨u, hu, hγu⟩ := exists_hit_of_cross (s := s) (continuous_proj.comp γ.continuous)
    t₁.property.1 hγ_left hsv_lt_half h0_reach hp₁_reach (Or.inl ⟨hsv_pos, hsv_lt_p₁⟩)
  obtain ⟨v, hv, hγv⟩ := exists_hit_of_cross (s := s) (continuous_proj.comp γ.continuous)
    t₂.property.2 hγ_right hsv_lt_half hp₂_reach h1_reach (Or.inr ⟨hsv_lt_p₂, hsv_pos⟩)
  have hs_ne0 : base starAttach s ≠ blownPt := fun hEq ↦ by
    have : sv = 0 := congrArg Subtype.val (base_injective hEq)
    linarith
  have hpre_unique : ∀ z : HewittStarIndiscreteTail, proj z = base starAttach s →
      z = of (base starAttach s) := by
    intro z hz
    cases z with
    | of x => exact congrArg of hz
    | twin => exact (hs_ne0 hz.symm).elim
  have huv : u = v := hγ_inj ((hpre_unique (γ u) hγu).trans (hpre_unique (γ v) hγv).symm)
  exact (hu.2.trans (ht₁_lt_t₂.trans hv.1)).ne huv

/-- `HewittStarIndiscreteTail` is not arc connected: no injective path joins `of blownPt` to
`twin`. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace HewittStarIndiscreteTail := by
  intro hAC
  obtain ⟨γ, hγ_inj⟩ := hAC.exists_injective_path (of blownPt) twin (fun h ↦ by cases h)
  exact no_injective_path_blownPt_twin γ hγ_inj

/-- `HewittStarIndiscreteTail` is not locally arc connected at `of blownPt`: every open
neighbourhood of `of blownPt` also contains `twin`, yet no injective path joins them. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace HewittStarIndiscreteTail := by
  intro hLAC
  obtain ⟨V, hV_open, h0V, _, hV_ac⟩ := hLAC.exists_open (of blownPt) univ
    isOpen_univ (mem_univ _)
  obtain ⟨W, _, rfl⟩ := isOpen_induced_iff.mp hV_open
  have htwinV : twin ∈ proj ⁻¹' W := h0V
  have hne : (⟨of blownPt, h0V⟩ : proj ⁻¹' W) ≠ ⟨twin, htwinV⟩ := fun h ↦ by
    have := congrArg Subtype.val h
    cases this
  obtain ⟨γ_sub, hγ_inj⟩ := hV_ac.exists_injective_path _ _ hne
  let γ : Path (of blownPt) twin := γ_sub.map continuous_subtype_val
  exact no_injective_path_blownPt_twin γ fun s t h ↦
    hγ_inj (Subtype.ext h)

/-- `HewittStarIndiscreteTail` has a closed point, namely `of anchorPt`. -/
theorem hasClosedPoint : HasClosedPoint HewittStarIndiscreteTail := by
  refine ⟨of anchorPt, ?_⟩
  have hne : blownPt ≠ anchorPt := fun h ↦ by
    have := congrArg Subtype.val (base_injective h)
    norm_num at this
  have hpre : proj ⁻¹' ({anchorPt} : Set BaseSpace) = {of anchorPt} := by
    ext x
    cases x with
    | of y => simp [proj]
    | twin => simp [proj, hne]
  rw [← hpre]
  exact isClosed_singleton.preimage continuous_induced_dom

end HewittStarIndiscreteTail

end TopologyByExample
