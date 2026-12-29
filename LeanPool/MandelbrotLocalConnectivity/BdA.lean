/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.MandelbrotLocalConnectivity.Assembly

/-!
# Uncountably many failures of local connectivity in a compact connected set

Paper proof: `notes-review/Bdry-proof.md`, section 1 (known: Moore, Whyburn, "continuum of
convergence"; here only the count is needed).
* `bump`: a component of `X ∩ closedBall p ε` that is not all of the connected set `X` meets every
  smaller sphere around `p` that it surrounds;
* `bad_seq`, `ulim`: the components near a bad point, and their limit along an ultrafilter;
* **`bad_continuum`**, `bad_no_cut`: a bad point is in arbitrarily small continua of bad points
  that no closed set with finitely many points in `X` cuts;
* **`cik_of_traps`**, `lcAt_of_traps`: small neighborhoods with finitely many points of `X` on the
  frontier give local connectivity;
* **`lcAt_of_countable`**: if `M` is locally connected at all points outside a countable set, then
  at all points.
-/

@[expose] public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.Bd

variable {X : Set ℂ} {p : ℂ} {ε : ℝ}

/-- `X` has small connected neighborhoods at `q` (connected im kleinen) -/
def Cik (X : Set ℂ) (q : ℂ) : Prop :=
  ∀ δ > 0, ∃ V ⊆ X ∩ ball q δ, IsPreconnected V ∧ q ∈ V ∧ V ∈ 𝓝[X] q

lemma cik_iff (c : M) : Cik M c ↔ LCAt c :=
  by
  constructor
  · intro h U hU
    obtain ⟨δ, hδ, hU'⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨V, h1, h2, h3, h4⟩ := h δ hδ
    have e : Subtype.val '' (Subtype.val ⁻¹' V : Set M) = V := by
      rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 fun x hx => (h1 hx).1
    refine ⟨Subtype.val ⁻¹' V, ?_, fun x hx => hU' (h1 hx).2, ⟨c, h3⟩, ?_⟩
    · exact (mem_nhds_subtype_iff_nhdsWithin).2 (by rwa [e])
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, e]; exact h2
  · intro h δ hδ
    obtain ⟨V, h1, h2, h3⟩ := h (ball c δ) (ball_mem_nhds _ hδ)
    refine
      ⟨Subtype.val '' V, ?_, h3.isPreconnected.image _ continuous_subtypeVal.continuousOn,
        ⟨c, mem_of_mem_nhds h1, rfl⟩, (mem_nhds_subtype_iff_nhdsWithin).1 h1⟩
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x.property, h2 hx⟩

/-- components of closed sets are closed -/
lemma closed_comp {Z : Set ℂ} (hZ : IsClosed Z) {x : ℂ} : IsClosed (connectedComponentIn Z x) := by
  by_cases hx : x ∈ Z
  · rw [connectedComponentIn_eq_image hx]
    exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

/--
**Boundary bumping**: a component of `X ∩ closedBall p ε` meets the sphere, if `X` is connected
and not in the open ball.
-/
lemma bump (hX : IsPreconnected X) (hc : IsCompact X) {x : ℂ} (hx : x ∈ X)
    (hxb : x ∈ closedBall p ε) (hout : ∃ y ∈ X, y ∉ ball p ε) :
    (connectedComponentIn (X ∩ closedBall p ε) x ∩ sphere p ε).Nonempty :=
  by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  set Z := X ∩ closedBall p ε with hZ
  have hZc : IsCompact Z := hc.inter_right isClosed_closedBall
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZc
  have hxZ : x ∈ Z :=
    ⟨hx, hxb⟩
      -- a relatively clopen set that contains the component and avoids the sphere
  have hinter := connectedComponent_eq_iInter_isClopen (⟨x, hxZ⟩ : Z)
  have hcomp :
    connectedComponentIn Z x = Subtype.val '' connectedComponent (⟨x, hxZ⟩ : Z) :=
    connectedComponentIn_eq_image hxZ
  have hS : IsOpen {z : Z | (z : ℂ) ∉ sphere p ε} :=
    (isClosed_sphere.preimage continuous_subtypeVal).isOpen_compl
  have hsub :
    (⋂ s : { s : Set Z // IsClopen s ∧ (⟨x, hxZ⟩ : Z) ∈ s }, (s : Set Z)) ⊆
      {z : Z | (z : ℂ) ∉ sphere p ε} :=
    fun z hz h => by
    rw [← hinter] at hz
    have h1 : (z : ℂ) ∈ connectedComponentIn Z x ∩ sphere p ε :=
      ⟨hcomp ▸ mem_image_of_mem _ hz, h⟩
    rw [hcon] at h1; exact h1
  have : Nonempty { s : Set Z // IsClopen s ∧ (⟨x, hxZ⟩ : Z) ∈ s } :=
    ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨s, hs⟩ :=
    exists_subset_nhds_of_isCompact' (V :=
      fun s : { s : Set Z // IsClopen s ∧ (⟨x, hxZ⟩ : Z) ∈ s } => (s : Set Z))
      (fun a b =>
        ⟨⟨a.val ∩ b.val, a.property.1.inter b.property.1, a.property.2, b.property.2⟩,
            inter_subset_left,
          inter_subset_right⟩)
      (fun s => s.property.1.isClosed.isCompact) (fun s => s.property.1.isClosed)
      (hS.mem_nhdsSet.2 hsub)
        -- it is clopen in `X`
  set A : Set ℂ := Subtype.val '' (s : Set Z) with hA
  have hAc : IsClosed A := (s.property.1.isClosed.isCompact.image continuous_subtypeVal).isClosed
  have hBc : IsClosed (Subtype.val '' (s : Set Z)ᶜ ∪ (X \ ball p ε)) :=
    ((s.property.1.compl.isClosed.isCompact.image continuous_subtypeVal).isClosed).union
      (hc.isClosed.sdiff isOpen_ball)
  have hxA : x ∈ A := ⟨_, s.property.2, rfl⟩
  obtain ⟨y, hy, hyb⟩ := hout
  obtain ⟨w, hw, hwA, hwB⟩ :=
    isPreconnected_closed_iff.1 hX A _ hAc hBc
      (fun z hz => by
        by_cases h : z ∈ closedBall p ε
        · by_cases h' : (⟨z, hz, h⟩ : Z) ∈ (s : Set Z)
          · exact Or.inl ⟨_, h', rfl⟩
          · exact Or.inr (Or.inl ⟨_, h', rfl⟩)
        · exact Or.inr (Or.inr ⟨hz, fun h' => h (ball_subset_closedBall h')⟩))
      ⟨x, hx, hxA⟩ ⟨y, hy, Or.inr ⟨hy, hyb⟩⟩
  obtain ⟨v, hv, rfl⟩ := hwA
  rcases hwB with ⟨u, hu, e⟩ | h
  · exact hu (Subtype.ext e ▸ hv)
  · exact
      hs hv (le_antisymm (mem_closedBall.1 v.property.2) (not_lt.1 fun h' => h.2 (mem_ball.2 h')))

/--
a connected set that contains `x` near `p` and a point far from `p` meets the spheres between
-/
lemma cross {C : Set ℂ} (hC : IsPreconnected C) {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) {ρ : ℝ}
    (h1 : dist x p ≤ ρ) (h2 : ρ ≤ dist y p) : ∃ q ∈ C, dist q p = ρ :=
  by
  obtain ⟨q, hq, e⟩ :=
    hC.intermediate_value hx hy (f := fun z => dist z p) (by fun_prop) ⟨h1, h2⟩
  exact ⟨q, hq, e⟩

/--
**The components near a bad point**: `x k → p`, in components of `X ∩ closedBall p ε` that reach
the sphere, and no point is in infinitely many of them.
-/
lemma bad_seq (hX : IsPreconnected X) (hc : IsCompact X) (hp : p ∈ X) (hbad : ¬Cik X p) :
    ∃ ε > 0,
      ∃ x : ℕ → ℂ,
        (∀ k, x k ∈ X ∩ closedBall p ε) ∧
          Tendsto x atTop (𝓝 p) ∧
            (∀ k, (connectedComponentIn (X ∩ closedBall p ε) (x k) ∩ sphere p ε).Nonempty) ∧
              ∀ v, ∀ᶠ k in atTop, v ∉ connectedComponentIn (X ∩ closedBall p ε) (x k) :=
  by
  unfold Cik at hbad
  push Not at hbad
  obtain ⟨δ, hδ, hbad⟩ := hbad
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  set Z := X ∩ closedBall p ε with hZ
  have hZc : IsClosed Z := (hc.inter_right isClosed_closedBall).isClosed
  have hpZ : p ∈ Z := ⟨hp, mem_closedBall_self hε0.le⟩
  have hCn : connectedComponentIn Z p ∉ 𝓝[X] p :=
    hbad _
      (fun z hz =>
        ⟨(connectedComponentIn_subset _ _ hz).1,
          by
          have := mem_closedBall.1 (connectedComponentIn_subset _ _ hz).2
          exact mem_ball.2 (by linarith)⟩)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hpZ)
  have hx :
    ∀ k : ℕ, ∃ x ∈ X, dist x p < min ε (1 / (k + 1)) ∧ x ∉ connectedComponentIn Z p :=
    fun k => by
    by_contra! h
    exact
      hCn
        (mem_nhdsWithin.2
          ⟨ball p (min ε (1 / (k + 1))), isOpen_ball,
            mem_ball_self (lt_min hε0 (by positivity)), fun z hz =>
            h z hz.2 (mem_ball.1 hz.1)⟩)
  choose x hxX hxd hxC using hx
  have hxZ : ∀ k, x k ∈ Z := fun k =>
    ⟨hxX k, mem_closedBall.2 ((hxd k).le.trans (min_le_left _ _))⟩
  have hlim : Tendsto x atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg)
        (fun k => ((hxd k).trans_le (min_le_right _ _)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  have hout : ∃ y ∈ X, y ∉ ball p ε := by
    by_contra! h
    have e : Z = X := inter_eq_left.2 fun z hz => ball_subset_closedBall (h z hz)
    exact hxC 0 (hX.subset_connectedComponentIn hp e.symm.subset (hxX 0))
  refine ⟨ε, hε0, x, hxZ, hlim, fun k => bump hX hc (hxX k) (hxZ k).2 hout, fun v => ?_⟩
  by_contra hcon
  have hf : ∃ᶠ k in atTop, x k ∈ connectedComponentIn Z v :=
    (not_eventually.1 hcon).mono fun k hk => by
      rw [← connectedComponentIn_eq (not_not.1 hk)]; exact mem_connectedComponentIn (hxZ k)
  have hpv : p ∈ connectedComponentIn Z v :=
    (closed_comp hZc).mem_of_frequently_of_tendsto hf hlim
  obtain ⟨k, hk⟩ := hf.exists
  exact hxC k (by rw [← connectedComponentIn_eq hpv]; exact hk)

/-- the limit of sets along an ultrafilter -/
def ulim (𝒰 : Ultrafilter ℕ) (C : ℕ → Set ℂ) : Set ℂ :=
  {z | ∀ U ∈ 𝓝 z, ∀ᶠ k in (𝒰 : Filter ℕ), (C k ∩ U).Nonempty}

lemma ulim_closed (𝒰 : Ultrafilter ℕ) (C : ℕ → Set ℂ) : IsClosed (ulim 𝒰 C) := by
  refine isClosed_of_closure_subset fun z hz U hU => ?_
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 hU
  obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1 hz O hOo hzO
  exact (hw O (hOo.mem_nhds hwO)).mono fun k hk => hk.mono (inter_subset_inter_right _ hO)

lemma mem_ulim {𝒰 : Ultrafilter ℕ} {C : ℕ → Set ℂ} {y : ℕ → ℂ} {z : ℂ}
    (h : ∀ᶠ k in (𝒰 : Filter ℕ), y k ∈ C k) (hy : Tendsto y 𝒰 (𝓝 z)) : z ∈ ulim 𝒰 C :=
  fun U hU => by filter_upwards [h, hy.eventually hU] with k h1 h2 using ⟨_, h1, h2⟩

lemma ulim_sub {𝒰 : Ultrafilter ℕ} {C : ℕ → Set ℂ} {Z : Set ℂ} (hZ : IsClosed Z)
    (h : ∀ k, C k ⊆ Z) : ulim 𝒰 C ⊆ Z := fun z hz =>
  by
  refine hZ.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)
  obtain ⟨k, w, h1, h2⟩ := (hz U hU).exists
  exact ⟨w, h2, h k h1⟩

/-- a limit of connected subsets of a compact set is connected -/
lemma ulim_conn {𝒰 : Ultrafilter ℕ} {C : ℕ → Set ℂ} {Z : Set ℂ} (hZ : IsCompact Z)
    (h : ∀ k, C k ⊆ Z) (hC : ∀ k, IsPreconnected (C k)) : IsPreconnected (ulim 𝒰 C) :=
  by
  have hLc : IsCompact (ulim 𝒰 C) :=
    hZ.of_isClosed_subset (ulim_closed _ _) (ulim_sub hZ.isClosed h)
  refine isPreconnected_closed_iff.2 fun A B hA hB hAB ⟨a, haL, haA⟩ ⟨b, hbL, hbB⟩ => ?_
  by_contra hcon
  have hd : Disjoint (ulim 𝒰 C ∩ A) (ulim 𝒰 C ∩ B) :=
    disjoint_left.2 fun z hz hz' => hcon ⟨z, hz.1, hz.2, hz'.2⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hLc.inter_right hA) (hLc.inter_right hB) hd
  have h1 : ∀ᶠ k in (𝒰 : Filter ℕ), C k ⊆ U ∪ V :=
    by
    by_contra h2
    have h3 : ∀ᶠ k in (𝒰 : Filter ℕ), ∃ y ∈ C k, y ∉ U ∪ V :=
      (Ultrafilter.eventually_not.2 h2).mono fun k hk => not_subset.1 hk
    obtain ⟨k₀, y₀, hy₀, -⟩ := h3.exists
    choose! y hy hy' using fun k (hk : ∃ y ∈ C k, y ∉ U ∪ V) => hk
    obtain ⟨z, -, hz⟩ :=
      hZ.ultrafilter_le_nhds (𝒰.map y)
        (le_principal_iff.2 (mem_map.2 (h3.mono fun k hk => h k (hy k hk))))
    have hz' : Tendsto y 𝒰 (𝓝 z) := hz
    have h4 : z ∉ U ∪ V :=
      (hU.union hV).isClosed_compl.mem_of_tendsto hz' (h3.mono fun k hk => hy' k hk)
    have h5 : z ∈ ulim 𝒰 C := mem_ulim (h3.mono fun k hk => hy k hk) hz'
    rcases hAB h5 with h6 | h6
    · exact h4 (Or.inl (hAU ⟨h5, h6⟩))
    · exact h4 (Or.inr (hBV ⟨h5, h6⟩))
  obtain ⟨k, h2, h3, h4⟩ :=
    (h1.and
        ((haL U (hU.mem_nhds (hAU ⟨haL, haA⟩))).and
          (hbL V (hV.mem_nhds (hBV ⟨hbL, hbB⟩))))).exists
  obtain ⟨w, -, hw, hw'⟩ := hC k U V hU hV h2 h3 h4
  exact disjoint_left.1 hUV hw hw'

/-- **A continuum of bad points that is not cut.** If `X` is not locally connected at `p`, there
are arbitrarily small nondegenerate continua `L ∋ p` in `X` that consist of bad points, such that
every closed set `l` with finitely many points
in `X` has `L \ l` on one side: `L \ l` is in one component of the complement of `l`. (`L` is in a
limit of components of `X ∩ closedBall p ε`, and a point is in finitely many of them only.) -/
theorem bad_continuum (hX : IsPreconnected X) (hc : IsCompact X) (hp : p ∈ X) (hbad : ¬ Cik X p)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L ⊆ X ∩ closedBall p δ, IsCompact L ∧ IsPreconnected L ∧ p ∈ L ∧
    L.Nontrivial ∧ (∀ a ∈ L, ¬ Cik X a) ∧
    ∀ l : Set ℂ, IsClosed l → (X ∩ l).Finite → ∀ a ∈ L, a ∉ l → ∀ b ∈ L, b ∉ l → b ∈
        connectedComponentIn lᶜ a := by
  obtain ⟨ε, hε, x, hxZ, hlim, hsph, hfin⟩ := bad_seq hX hc hp hbad
  set Z := X ∩ closedBall p ε with hZ
  have hZc : IsCompact Z := hc.inter_right isClosed_closedBall
  set C : ℕ → Set ℂ := fun k => connectedComponentIn Z (x k) with hC
  have hCZ : ∀ k, C k ⊆ Z := fun k => connectedComponentIn_subset _ _
  have hCc : ∀ k, IsPreconnected (C k) := fun k => isPreconnected_connectedComponentIn
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  set L := ulim 𝒰 C with hL
  have hLZ : L ⊆ Z := ulim_sub hZc.isClosed hCZ
  have hLc : IsCompact L := hZc.of_isClosed_subset (ulim_closed _ _) hLZ
  have hLp : IsPreconnected L := ulim_conn hZc hCZ hCc
  have hpL : p ∈ L := mem_ulim (Eventually.of_forall fun k => mem_connectedComponentIn (hxZ k))
      (hlim.mono_left h𝒰)
  -- a point on the sphere
  obtain ⟨e, heL, he⟩ : ∃ e ∈ L, dist e p = ε := by
    choose y hy hy' using hsph
    obtain ⟨e, -, h1⟩ := hZc.ultrafilter_le_nhds (𝒰.map y) (le_principal_iff.2 (mem_map.2
        (Eventually.of_forall fun k => hCZ k (hy k))))
    have h2 : Tendsto y 𝒰 (𝓝 e) := h1
    exact ⟨e, mem_ulim (Eventually.of_forall hy) h2, mem_sphere.1 (isClosed_sphere.mem_of_tendsto
        h2 (Eventually.of_forall hy'))⟩
  -- the points inside are bad
  have hLb : ∀ a ∈ L, dist a p < ε → ¬ Cik X a := fun a ha hap h => by
    obtain ⟨V, hV, hVc, haV, hVn⟩ := h (ε - dist a p) (by linarith)
    have hVZ : V ⊆ Z := fun z hz => ⟨(hV hz).1, mem_closedBall.2 (by
      have h1 := mem_ball.1 (hV hz).2
      linarith [dist_triangle z a p])⟩
    obtain ⟨U, hU, haU, hUV⟩ := mem_nhdsWithin.1 hVn
    obtain ⟨k, ⟨u, huC, huU⟩, hk⟩ := ((ha U (hU.mem_nhds haU)).and ((hfin a).filter_mono h𝒰)).exists
    refine hk ?_
    have h1 : C k = connectedComponentIn Z u := connectedComponentIn_eq huC
    change a ∈ C k
    rw [h1]
    exact hVc.subset_connectedComponentIn (hUV ⟨huU, (hCZ k huC).1⟩) hVZ haV
  -- one side
  have hLs : ∀ l : Set ℂ, IsClosed l → (X ∩ l).Finite → ∀ a ∈ L, a ∉ l → ∀ b ∈ L,
      b ∉ l → b ∈ connectedComponentIn lᶜ a := fun l hl hlf a ha hal b hb hbl => by
    have h1 : ∀ᶠ k in atTop, ∀ v ∈ X ∩ l, v ∉ C k := (eventually_all_finite hlf).2 fun v _ => hfin v
    have ho : ∀ z, IsOpen (connectedComponentIn lᶜ z) := fun z =>
        hl.isOpen_compl.connectedComponentIn
    obtain ⟨k, h2, ⟨u, hu, hu'⟩, w, hw, hw'⟩ := ((h1.filter_mono h𝒰).and ((ha _ ((ho a).mem_nhds
        (mem_connectedComponentIn hal))).and (hb _ ((ho b).mem_nhds (mem_connectedComponentIn
        hbl))))).exists
    have h3 : C k ⊆ connectedComponentIn lᶜ u := (hCc k).subset_connectedComponentIn hu fun z hz
        hzl => h2 z ⟨(hCZ k hz).1, hzl⟩ hz
    rw [connectedComponentIn_eq hu', connectedComponentIn_eq (h3 hw), ← connectedComponentIn_eq hw']
    exact mem_connectedComponentIn hbl
  -- a smaller piece
  set r := min δ (ε / 2) with hr
  have hr0 : 0 < r := lt_min hδ (by positivity)
  have hrε : r ≤ ε / 2 := min_le_right _ _
  have hsub : connectedComponentIn (L ∩ closedBall p r) p ⊆ L ∩ closedBall p r :=
      connectedComponentIn_subset _ _
  have hpr : p ∈ L ∩ closedBall p r := ⟨hpL, mem_closedBall_self hr0.le⟩
  obtain ⟨y, hy, hyr⟩ := bump hLp hLc hpL hpr.2 ⟨e, heL, fun h => by have := mem_ball.1 h; linarith⟩
  have hclo : IsClosed (L ∩ closedBall p r) := (hLc.inter_right isClosed_closedBall).isClosed
  refine ⟨connectedComponentIn (L ∩ closedBall p r) p, fun z hz => ⟨(hLZ (hsub hz).1).1,
      closedBall_subset_closedBall (min_le_left _ _) (hsub hz).2⟩, hLc.of_isClosed_subset
      (closed_comp hclo) fun z hz => (hsub hz).1,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn hpr, ⟨p,
        mem_connectedComponentIn hpr, y, hy, fun h => ?_⟩, fun a ha => hLb a (hsub ha).1 ?_,
        fun l hl hlf a ha hal b hb hbl => hLs l hl hlf a (hsub ha).1 hal b (hsub hb).1 hbl⟩
  · rw [← h, mem_sphere, dist_self] at hyr; exact hr0.ne hyr
  · have := mem_closedBall.1 (hsub ha).2; linarith

/--
**Finite traps.** If `p` has arbitrarily small neighborhoods with finitely many points of `X` on
the frontier, then `X` is locally connected at `p`.
-/
theorem cik_of_traps (hX : IsPreconnected X) (hc : IsCompact X) (hp : p ∈ X)
    (h : ∀ δ > 0, ∃ N ∈ 𝓝 p, N ⊆ ball p δ ∧ (X ∩ frontier N).Finite) : Cik X p :=
  by
  by_contra hbad
  obtain ⟨L, -, -, -, hpL, hLn, -, h1⟩ := bad_continuum hX hc hp hbad one_pos
  obtain ⟨b, hb, hbp⟩ := hLn.exists_ne p
  have hd : 0 < dist b p := dist_pos.2 hbp
  obtain ⟨N, hN, hNb, hNf⟩ := h (dist b p / 2) (by positivity)
  have hpi : p ∈ interior N := mem_interior_iff_mem_nhds.2 hN
  have hbN : b ∉ closure N := fun h2 => by
    have :=
      mem_closedBall.1
        (closure_minimal (hNb.trans ball_subset_closedBall) isClosed_closedBall h2);
    linarith
  have h2 :=
    h1 (frontier N) isClosed_frontier hNf p hpL (fun h => h.2 hpi) b hb fun h =>
      hbN
        h.1
          -- the component of `p` is in the interior
  obtain ⟨w, hw, hw1, hw2⟩ :=
    isPreconnected_connectedComponentIn (F := (frontier N)ᶜ) (x := p) (interior N)
      (closure N)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases h3 : z ∈ closure N
        · exact Or.inl (by_contra fun h4 => connectedComponentIn_subset _ _ hz ⟨h3, h4⟩)
        · exact Or.inr h3)
      ⟨p, mem_connectedComponentIn fun h => h.2 hpi, hpi⟩ ⟨b, h2, hbN⟩
  exact hw2 (interior_subset_closure hw1)

/-- the same for `M` -/
theorem lcAt_of_traps (hM : IsConnected M) (c : M)
    (h : ∀ δ > 0, ∃ N ∈ 𝓝 (c : ℂ), N ⊆ ball (c : ℂ) δ ∧ (M ∩ frontier N).Finite) : LCAt c :=
  (cik_iff c).1 (cik_of_traps hM.isPreconnected isCompact_M c.property h)

/-- **A bad point has bad points on all small spheres around it.** -/
theorem bad_spheres (hX : IsPreconnected X) (hc : IsCompact X) (hp : p ∈ X)
    (hbad : ¬Cik X p) : ∃ ε > 0, ∀ ρ ∈ Ioo 0 ε, ∃ q ∈ X, dist q p = ρ ∧ ¬Cik X q :=
  by
  obtain ⟨L, hLX, -, hLp, hpL, hLn, h1, -⟩ := bad_continuum hX hc hp hbad one_pos
  obtain ⟨b, hb, hbp⟩ := hLn.exists_ne p
  refine ⟨dist b p, dist_pos.2 hbp, fun ρ hρ => ?_⟩
  obtain ⟨q, hq, e⟩ :=
    cross hLp hpL hb (p := p) (ρ := ρ) (by rw [dist_self]; exact hρ.1.le) hρ.2.le
  exact ⟨q, (hLX hq).1, e, h1 q hq⟩

/--
**The set of points where a compact connected set is not locally connected is empty or
uncountable.**
-/
theorem cik_of_countable (hX : IsPreconnected X) (hc : IsCompact X) {E : Set ℂ}
    (hE : E.Countable) (h : ∀ x ∈ X, x ∉ E → Cik X x) : ∀ x ∈ X, Cik X x := fun p hp =>
  by
  by_contra hbad
  obtain ⟨ε, hε, h1⟩ := bad_spheres hX hc hp hbad
  have h2 : Ioo 0 ε ⊆ (fun z => dist z p) '' E := fun ρ hρ =>
    by
    obtain ⟨q, hq, hd, hb⟩ := h1 ρ hρ
    exact ⟨q, by_contra fun hE => hb (h q hq hE), hd⟩
  exact (Cardinal.Real.Ioo_countable_iff.1 ((hE.image _).mono h2)).not_gt hε

/-- **`M` is locally connected if it is so at all points outside a countable set.** -/
theorem lcAt_of_countable (hM : IsConnected M) {E : Set M} (hE : E.Countable)
    (h : ∀ c ∉ E, LCAt c) : ∀ c, LCAt c := fun c =>
  (cik_iff c).1
    (cik_of_countable hM.isPreconnected isCompact_M (hE.image Subtype.val)
      (fun x hx hxE => (cik_iff ⟨x, hx⟩).2 (h _ fun h1 => hxE ⟨_, h1, rfl⟩)) c c.property)

end MLC.Bd
