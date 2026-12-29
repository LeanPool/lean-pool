/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.KahnTreeA1

/-! # The fields `ends_ne`, `blocks`, `dist` of `KahnTree`

The statements of `MLC/KahnTreeBase.lean` and `MLC/KahnTreeA1.lean` about subarcs of the tree are
carried over to homotopy classes of aligned arcs on the sphere.
-/

@[expose] public section

noncomputable section
open Set Filter Topology Metric unitInterval

namespace MLC.KahnTree
open MLC.Prim
open MLC.AlignM (DD DT tree sys Sph inc dn coe_dn dn_cont coe_Dl coe_Fl fS BasinJordan)
open AmpFinal (Proper Hom Trivial Sys)

/-! ## 1. Paths in the holes -/

section General
variable {p : ℕ} [NeZero p] (S : Sys p)

lemma Dl_closed (l : ℕ) : IsClosed (S.Dl l) := by
  have := S.Dl_add l 0
  rw [zero_add] at this
  rw [this]; exact S.D0_closed.preimage (S.it l).continuous

/-- a path in the holes that starts in a disk stays in it -/
lemma path_comp {l : ℕ} (g : C(I, S.S)) (hg : ∀ s, g s ∈ S.Fl l) (h0 : g 0 ∈ S.Dl l) :
    g 1 ∈ S.Dl l ∧ S.comp l (g 0) = S.comp l (g 1) :=
  by
  have h1 : range g ⊆ S.Dl l :=
    AmpFinal.stay (Dl_closed S l) S.Out_closed (S.Dl_Out l) (AmpFinal.range_pre g)
      (by rintro _ ⟨s, rfl⟩; exact hg s) ⟨g 0, ⟨0, rfl⟩, h0⟩
  exact
    ⟨h1 ⟨1, rfl⟩,
      connectedComponentIn_eq
        ((AmpFinal.range_pre g).subset_connectedComponentIn ⟨0, rfl⟩ h1 ⟨1, rfl⟩)⟩

lemma Fl_mono {m l : ℕ} (h : m ≤ l) : S.Fl m ⊆ S.Fl l := union_subset_union_left _ (S.Dl_mono h)

/-- homotopic arcs have their ends in the same disks -/
lemma hom_ends {m l : ℕ} (hml : m ≤ l) {x x' : C(I, S.S)} (h : Hom (S.Fl m) x x')
    (h0 : x 0 ∈ S.Dl m) (h1 : x 1 ∈ S.Dl m) :
    x' 0 ∈ S.Dl m ∧
      x' 1 ∈ S.Dl m ∧ S.comp l (x 0) = S.comp l (x' 0) ∧ S.comp l (x 1) = S.comp l (x' 1) :=
  by
  obtain ⟨H, e0, e1, h2⟩ := AmpFinal.hom_iff.1 h
  let g : I → C(I, S.S) := fun t => ⟨fun s => H (s, t), by fun_prop⟩
  have a0 : g 0 0 = x 0 := e0 0
  have a1 : g 0 1 = x' 0 := e1 0
  have b0 : g 1 0 = x 1 := e0 1
  have b1 : g 1 1 = x' 1 := e1 1
  have k0 : ∀ s, g 0 s ∈ S.Fl m := fun s => (h2 s).1
  have k1 : ∀ s, g 1 s ∈ S.Fl m := fun s => (h2 s).2.1
  have r0 := path_comp S (g 0) k0 (by rwa [a0])
  have r1 := path_comp S (g 1) k1 (by rwa [b0])
  have q0 :=
    path_comp S (g 0) (fun s => Fl_mono S hml (k0 s)) (by rw [a0]; exact S.Dl_mono hml h0)
  have q1 :=
    path_comp S (g 1) (fun s => Fl_mono S hml (k1 s)) (by rw [b0]; exact S.Dl_mono hml h1)
  rw [a0, a1] at q0; rw [b0, b1] at q1; rw [a1] at r0; rw [b1] at r1
  exact ⟨r0.1, r1.1, q0.2, q1.2⟩

/-- a trivial arc has both ends in one disk -/
lemma triv_ends {l : ℕ} {x : C(I, S.S)} (h : Trivial (S.Fl l) x) (h0 : x 0 ∈ S.Dl l) :
    S.comp l (x 0) = S.comp l (x 1) :=
  by
  obtain ⟨H, e0, h1, h2⟩ := h
  have k0 : ∀ s, H (s, 0) ∈ S.Fl l := fun s =>
    by
    by_cases hs : s = 1
    · rw [hs]; exact h2 0
    · exact (h1 s hs).1
  have k1 : ∀ s, H (s, 1) ∈ S.Fl l := fun s =>
    by
    by_cases hs : s = 1
    · rw [hs]; exact h2 1
    · exact (h1 s hs).2.1
  let g₀ : C(I, S.S) := ⟨fun s => H (s, 0), by fun_prop⟩
  let g₁ : C(I, S.S) := ⟨fun t => H (1, t), by fun_prop⟩
  let g₂ : C(I, S.S) := ⟨fun s => H (σ s, 1), by fun_prop⟩
  have r0 := path_comp S g₀ k0 (by change H (0, 0) ∈ _; rwa [e0])
  have r1 := path_comp S g₁ h2 r0.1
  have a2 : g₂ 0 = g₁ 1 := by change H (σ 0, 1) = H (1, 1); rw [symm_zero]
  have r2 := path_comp S g₂ (fun s => k1 _) (by rw [a2]; exact r1.1)
  have b0 : g₀ 0 = x 0 := e0 0
  have b2 : g₂ 1 = x 1 := by change H (σ 1, 1) = _; rw [symm_one]; exact e0 1
  rw [← b0, ← b2, r0.2, ← r2.2, a2]; exact r1.2

end General

/-! ## 2. The model -/

section Mod
variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
  {φ : Set ℂ → ℂ → ℂ} (M : Model a p φ) (Mo : Height.Model a p) (hJ : JordanFact)
  (hAF : ArcFact)

local notation "𝕊" => sys hS hBJ a p φ Mo

/-- the disk on the sphere -/
def jj (C : Set ℂ) : Set Sph := (↑) '' C
lemma jj_inj : Function.Injective jj := OnePoint.coe_injective.image_injective

lemma Dl_eq (l : ℕ) : (𝕊).Dl l = jj (DT a p l) := by
  ext x; constructor
  · intro hx
    have hne : x ≠ OnePoint.infty := fun h => disjoint_left.1 ((𝕊).Dl_Out l) hx h
    rw [← coe_dn hne] at hx
    exact ⟨dn x, (coe_Dl hS hBJ a p φ Mo l _).1 hx, coe_dn hne⟩
  · rintro ⟨w, hw, rfl⟩; exact (coe_Dl hS hBJ a p φ Mo l _).2 hw

/-- the disks of `Sys.comp` are the disks of the plane -/
lemma comp_coe (l : ℕ) {w : ℂ} (hw : w ∈ DT a p l) :
    (𝕊).comp l (w : Sph) = jj (connectedComponentIn (DT a p l) w) :=
  by
  have hwS : (w : Sph) ∈ (𝕊).Dl l := (coe_Dl hS hBJ a p φ Mo l _).2 hw
  refine Subset.antisymm ?_ ?_
  · have h1 : (𝕊).comp l (w : Sph) ⊆ jj (DT a p l) :=
      (connectedComponentIn_subset _ _).trans (Dl_eq hS hBJ Mo l).subset
    have h2 : (↑) '' ((↑) ⁻¹' (𝕊).comp l (w : Sph) : Set ℂ) = (𝕊).comp l (w : Sph) :=
      image_preimage_eq_of_subset (h1.trans (image_subset_range _ _))
    rw [← h2]
    refine
      image_mono
        (IsPreconnected.subset_connectedComponentIn ?_ (mem_connectedComponentIn hwS)
          fun v hv => ?_)
    · rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, h2];
      exact isPreconnected_connectedComponentIn
    · exact (coe_Dl hS hBJ a p φ Mo l _).1 (connectedComponentIn_subset _ _ hv)
  · refine
      (isPreconnected_connectedComponentIn.image _
            OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        ⟨w, mem_connectedComponentIn hw, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (coe_Dl hS hBJ a p φ Mo l _).2 (connectedComponentIn_subset _ _ hv)

include M hJ hAF

/-- an aligned horizontal arc has a representative in the tree of level `l` -/
lemma rep {l : ℕ} {x : C(I, Sph)} (hx : (𝕊).HArc l x) (ha : (𝕊).Aligned l x) :
    ∃ g : C(I, ℂ),
      Hom ((𝕊).Fl l) x (inc.comp g) ∧
        g 0 ∈ DT a p l ∧ g 1 ∈ DT a p l ∧ ∀ t, t ≠ 0 → t ≠ 1 → g t ∈ QQ a φ l \ DT a p l :=
  by
  obtain ⟨x', h1, h2⟩ := ha
  obtain ⟨e0, e1, -, -⟩ := hom_ends 𝕊 le_rfl h1 hx.2.1 hx.2.2.1
  have hni : ∀ t, x' t ≠ OnePoint.infty := fun t =>
    by
    by_cases t0 : t = 0
    · rw [t0]; exact fun h => disjoint_left.1 ((𝕊).Dl_Out l) e0 h
    by_cases t1 : t = 1
    · rw [t1]; exact fun h => disjoint_left.1 ((𝕊).Dl_Out l) e1 h
    exact fun h => h1.right.2.2 t t0 t1 (Or.inr h)
  let g : C(I, ℂ) := ⟨fun t => dn (x' t), dn_cont.comp_continuous x'.continuous hni⟩
  have hg : ∀ t, ((g t : ℂ) : Sph) = x' t := fun t => coe_dn (hni t)
  have e : inc.comp g = x' := ContinuousMap.ext hg
  refine
    ⟨g, e ▸ h1, (coe_Dl hS hBJ a p φ Mo l _).1 (by rw [hg]; exact e0),
      (coe_Dl hS hBJ a p φ Mo l _).1 (by rw [hg]; exact e1), fun t t0 t1 => ?_⟩
  have h3 : g t ∉ DT a p l := fun h =>
    h1.right.2.2 t t0 t1 (by have := (coe_Fl hS hBJ a p φ Mo l _).2 h; rwa [hg] at this)
  have h4 : (f a)^[l] (g t) ∈ tree a p φ :=
    by
    obtain ⟨w, hw, hw'⟩ : (𝕊).it l (x' t) ∈ jj (tree a p φ) := h2 t t0 t1
    rw [← hg] at hw'
    have : (𝕊).it l ((g t : ℂ) : Sph) = (((f a)^[l] (g t) : ℂ) : Sph) := AlignM.it_coe a l _
    rw [this] at hw'
    exact OnePoint.coe_injective hw' ▸ hw
  have h5 : g t ∈ (f a)^[l] ⁻¹' tree a p φ := h4
  rw [pre_tree M hJ hAF] at h5
  exact ⟨h5.resolve_left h3, h3⟩

omit [NeZero p] hJ hAF M in
/-- a path between the disks runs in one component of the tree without the disks -/
lemma path_X {E : Set ℂ} {K : Set ℂ} {o : ℂ} {Y : Set ℂ} (g : C(I, ℂ))
    (h : ∀ t, t ≠ 0 → t ≠ 1 → g t ∈ hull K φ o Y \ E) :
    ∃ X,
      IsX K φ o Y E X ∧ g 0 ∈ closure X ∧ g 1 ∈ closure X ∧ ∀ t, t ≠ 0 → t ≠ 1 → g t ∈ X :=
  by
  have hI : ∀ t : I, t ∈ Ioo (0 : I) 1 ↔ t ≠ 0 ∧ t ≠ 1 := fun t =>
    ⟨fun h => ⟨h.1.ne', h.2.ne⟩, fun h =>
      ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩⟩
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : m ∈ Ioo (0 : I) 1 :=
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have hP : IsPreconnected (g '' Ioo (0 : I) 1) :=
    isPreconnected_Ioo.image _ g.continuous.continuousOn
  have hs : g '' Ioo (0 : I) 1 ⊆ connectedComponentIn (hull K φ o Y \ E) (g m) :=
    hP.subset_connectedComponentIn ⟨m, hm, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact h t ((hI t).1 ht).1 ((hI t).1 ht).2)
  have hc : ∀ t : I, g t ∈ closure (connectedComponentIn (hull K φ o Y \ E) (g m)) :=
    fun t =>
    by
    refine closure_mono hs (image_closure_subset_closure_image g.continuous ⟨t, ?_, rfl⟩)
    rw [closure_Ioo zero_ne_one]; exact ⟨t.property.1, t.property.2⟩
  exact
    ⟨_, ⟨g m, h m ((hI m).1 hm).1 ((hI m).1 hm).2, rfl⟩, hc 0, hc 1, fun t t0 t1 =>
      hs ⟨t, (hI t).2 ⟨t0, t1⟩, rfl⟩⟩

/-- a loop in the closure of a component of the tree without the disks is trivial -/
lemma loop_triv {l : ℕ} {X : Set ℂ} (hX : IsX (fill a) φ 0 (YY a l) (DT a p l) X)
    (g : C(I, ℂ)) (g0 : g 0 ∈ closure X ∩ DT a p l) (g1 : g 1 = g 0)
    (h : ∀ t, t ≠ 0 → t ≠ 1 → g t ∈ X) : Trivial ((𝕊).Fl l) (inc.comp g) :=
  by
  have B := dk M Mo hJ hAF l
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := B.A.geod
  have hq := B.cl_X hX g0.1
  have hg : ∀ t, g t ∈ closure X := fun t =>
    by
    by_cases t0 : t = 0
    · rw [t0]; exact g0.1
    by_cases t1 : t = 1
    · rw [t1, g1]; exact g0.1
    exact subset_closure (h t t0 t1)
  have hgQ := fun t => B.cl_X hX (hg t)
  have hcont : Continuous fun z : I × I => c (g z.2) (g 0) (z.1 : ℝ) := by
    refine
      c1.comp_continuous (f := fun z : I × I => (g z.2, g 0, (z.1 : ℝ))) (by fun_prop)
        fun z => ⟨hgQ _, hq, z.1.property⟩
  have hself : ∀ s : I, c (g 0) (g 0) s = g 0 := fun s => by
    have := c2 _ hq _ hq s s.property; rwa [B.A.self (B.A.sub hq)] at this
  refine
    ⟨inc.comp ⟨_, hcont⟩, fun t => ?_, fun s hs => ⟨?_, ?_, fun t t0 t1 => ?_⟩, fun t => ?_⟩
  · change ((c (g t) (g 0) ((0 : I) : ℝ) : ℂ) : Sph) = _
    rw [Set.Icc.coe_zero, c3 _ (hgQ t) _ hq]; rfl
  · refine (coe_Fl hS hBJ a p φ Mo l _).2 ?_
    change c (g 0) (g 0) (s : ℝ) ∈ _; rw [hself]; exact g0.2
  · refine (coe_Fl hS hBJ a p φ Mo l _).2 ?_
    change c (g 1) (g 0) (s : ℝ) ∈ _; rw [g1, hself]; exact g0.2
  · intro hF
    have hF : c (g t) (g 0) (s : ℝ) ∈ DT a p l := (coe_Fl hS hBJ a p φ Mo l _).1 hF
    have hne : g t ≠ g 0 := fun e => (hX.sub (h t t0 t1)).2 (e ▸ g0.2)
    refine
      (hX.sub (B.half hX (h t t0 t1) g0.1 (c2 _ (hgQ t) _ hq s s.property) fun e => hs ?_)).2 hF
    have h1 : c (g t) (g 0) s = c (g t) (g 0) 1 := by rw [c4 _ (hgQ t) _ hq]; exact e
    exact Subtype.ext (c5 _ (hgQ t) _ hq hne s.property (right_mem_Icc.2 zero_le_one) h1)
  · refine (coe_Fl hS hBJ a p φ Mo l _).2 ?_
    change c (g t) (g 0) ((1 : I) : ℝ) ∈ _
    rw [Set.Icc.coe_one, c4 _ (hgQ t) _ hq]; exact g0.2

/--
an aligned horizontal arc has a representative between two disks in one component of the tree
without the disks
-/
lemma rep' {l : ℕ} {x : C(I, Sph)} (hx : (𝕊).HArc l x) (ha : (𝕊).Aligned l x) :
    ∃ g : C(I, ℂ),
      Hom ((𝕊).Fl l) x (inc.comp g) ∧
        ∃ X,
          IsX (fill a) φ 0 (YY a l) (DT a p l) X ∧
            g 0 ∈ closure X ∩ DT a p l ∧
              g 1 ∈ closure X ∩ DT a p l ∧ (∀ t, t ≠ 0 → t ≠ 1 → g t ∈ X) ∧ g 0 ≠ g 1 :=
  by
  obtain ⟨g, h1, h2, h3, h4⟩ := rep hS hBJ M Mo hJ hAF hx ha
  obtain ⟨X, hX, k1, k2, k3⟩ := path_X g h4
  refine ⟨g, h1, X, hX, ⟨k1, h2⟩, ⟨k2, h3⟩, k3, fun e => hx.2.2.2.1 ?_⟩
  exact AmpFinal.triv_congr h1 (loop_triv hS hBJ M Mo hJ hAF hX g ⟨k1, h2⟩ e.symm k3)

/--
**`KahnTree.ends_ne`** [Kah06, 4.2, 4.3]: an aligned horizontal arc has its ends in different disks.
-/
theorem ends_ne (l : ℕ) (x : C(I, Sph)) (hx : (𝕊).HArc l x) (ha : (𝕊).Aligned l x) :
    (𝕊).comp l (x 0) ≠ (𝕊).comp l (x 1) :=
  by
  have B := dk M Mo hJ hAF l
  obtain ⟨g, h1, X, hX, k0, k1, -, hne⟩ := rep' hS hBJ M Mo hJ hAF hx ha
  obtain ⟨-, -, e0, e1⟩ := hom_ends 𝕊 le_rfl h1 hx.2.1 hx.2.2.1
  have e0 : (𝕊).comp l (x 0) = (𝕊).comp l ((g 0 : ℂ) : Sph) := e0
  have e1 : (𝕊).comp l (x 1) = (𝕊).comp l ((g 1 : ℂ) : Sph) := e1
  rw [e0, e1, comp_coe hS hBJ Mo l k0.2, comp_coe hS hBJ Mo l k1.2]
  exact fun h => B.ends' (B.ed hX k0.1 k1.1 k0.2 k1.2 hne) (jj_inj h)

/-- an arc of the tree between two disks is an aligned horizontal arc -/
lemma ed_arc {l : ℕ} {x y : ℂ} (h : Ed (fill a) φ 0 (YY a l) (DT a p l) x y) :
    ∃ e : C(I, ℂ),
      e 0 = x ∧ e 1 = y ∧ (𝕊).HArc l (inc.comp e) ∧ (𝕊).Aligned l (inc.comp e) :=
  by
  have B := dk M Mo hJ hAF l
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := B.A.geod
  have hcont : Continuous fun t : I => c x y (t : ℝ) :=
    c1.comp_continuous (f := fun t : I => (x, y, (t : ℝ))) (by fun_prop) fun t =>
      ⟨h.xQ, h.yQ, t.property⟩
  let e : C(I, ℂ) := ⟨_, hcont⟩
  have e0 : e 0 = x := c3 _ h.xQ _ h.yQ
  have e1 : e 1 = y := c4 _ h.xQ _ h.yQ
  have hinj : Function.Injective e := fun s t hst =>
    Subtype.ext (c5 _ h.xQ _ h.yQ h.ne s.property t.property hst)
  have hint : ∀ t, t ≠ 0 → t ≠ 1 → e t ∉ DT a p l := fun t t0 t1 =>
    h.int _ (c2 _ h.xQ _ h.yQ t t.property) (fun h' => t0 (hinj (h'.trans e0.symm))) fun h' =>
      t1 (hinj (h'.trans e1.symm))
  have hP : Proper ((𝕊).Fl l) (inc.comp e) :=
    ⟨(coe_Fl hS hBJ a p φ Mo l _).2 (e0 ▸ h.xE), (coe_Fl hS hBJ a p φ Mo l _).2 (e1 ▸ h.yE),
      fun t t0 t1 hF => hint t t0 t1 ((coe_Fl hS hBJ a p φ Mo l _).1 hF)⟩
  have d0 : ((e 0 : ℂ) : Sph) ∈ (𝕊).Dl l := (coe_Dl hS hBJ a p φ Mo l _).2 (e0 ▸ h.xE)
  have d1 : ((e 1 : ℂ) : Sph) ∈ (𝕊).Dl l := (coe_Dl hS hBJ a p φ Mo l _).2 (e1 ▸ h.yE)
  refine
    ⟨e, e0, e1,
      ⟨hP, d0, d1, fun ht => ?_, _, Hom.refl hP, OnePoint.coe_injective.comp hinj⟩, _,
      Hom.refl hP, fun t _ _ => ?_⟩
  · have h1 : (𝕊).comp l ((e 0 : ℂ) : Sph) = (𝕊).comp l ((e 1 : ℂ) : Sph) :=
      triv_ends 𝕊 ht d0
    rw [comp_coe hS hBJ Mo l (e0 ▸ h.xE), comp_coe hS hBJ Mo l (e1 ▸ h.yE), e0, e1] at h1
    exact B.ends' h (jj_inj h1)
  · have h1 : e t ∈ (f a)^[l] ⁻¹' tree a p φ := by
      rw [pre_tree M hJ hAF]; exact Or.inr (B.A.seg_sub h.xQ h.yQ (c2 _ h.xQ _ h.yQ t t.property))
    exact ⟨_, h1, (AlignM.it_coe a l _).symm⟩

/-- the edges of the graph `ℋ_l` are the arcs of the tree between two disks -/
lemma H_adj (l : ℕ) (u v : Set Sph) :
    ((𝕊).H l).Adj u v ↔
      ∃ x y,
        Ed (fill a) φ 0 (YY a l) (DT a p l) x y ∧
          u = jj (connectedComponentIn (DT a p l) x) ∧
            v = jj (connectedComponentIn (DT a p l) y) :=
  by
  have B := dk M Mo hJ hAF l
  constructor
  · rintro ⟨-, x, hx, ha, hs⟩
    obtain ⟨g, h1, X, hX, k0, k1, -, hne⟩ := rep' hS hBJ M Mo hJ hAF hx ha
    obtain ⟨-, -, e0, e1⟩ := hom_ends 𝕊 le_rfl h1 hx.2.1 hx.2.2.1
    have e0 : (𝕊).comp l (x 0) = (𝕊).comp l ((g 0 : ℂ) : Sph) := e0
    have e1 : (𝕊).comp l (x 1) = (𝕊).comp l ((g 1 : ℂ) : Sph) := e1
    rw [e0, e1, comp_coe hS hBJ Mo l k0.2, comp_coe hS hBJ Mo l k1.2] at hs
    have hE := B.ed hX k0.1 k1.1 k0.2 k1.2 hne
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, hE, rfl, rfl⟩
    · exact ⟨_, _, B.ed_symm hE, rfl, rfl⟩
  · rintro ⟨x, y, h, rfl, rfl⟩
    obtain ⟨e, e0, e1, h1, h2⟩ := ed_arc hS hBJ M Mo hJ hAF h
    refine ⟨fun h' => B.ends' h (jj_inj h'), _, h1, h2, ?_⟩
    change _ = s((𝕊).comp l ((e 0 : ℂ) : Sph), (𝕊).comp l ((e 1 : ℂ) : Sph))
    rw [comp_coe hS hBJ Mo l (e0 ▸ h.xE), comp_coe hS hBJ Mo l (e1 ▸ h.yE), e0, e1]

/-- two paths with the same ends in a component of the tree without the disks are homotopic
-/
lemma hom_X {l : ℕ} {X : Set ℂ} (hX : IsX (fill a) φ 0 (YY a l) (DT a p l) X)
    (g g' : C(I, ℂ)) (g0 : g 0 ∈ closure X ∩ DT a p l) (g1 : g 1 ∈ closure X ∩ DT a p l)
    (e0 : g 0 = g' 0) (e1 : g 1 = g' 1) (h : ∀ t, t ≠ 0 → t ≠ 1 → g t ∈ X)
    (h' : ∀ t, t ≠ 0 → t ≠ 1 → g' t ∈ X) : Hom ((𝕊).Fl l) (inc.comp g) (inc.comp g') :=
  by
  have B := dk M Mo hJ hAF l
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := B.A.geod
  have hc :
    ∀ g : C(I, ℂ),
      g 0 ∈ closure X →
        g 1 ∈ closure X → (∀ t, t ≠ 0 → t ≠ 1 → g t ∈ X) → ∀ t, g t ∈ QQ a φ l :=
    fun g h0 h1 h t => by
    refine B.cl_X hX ?_
    by_cases t0 : t = 0
    · rw [t0]; exact h0
    by_cases t1 : t = 1
    · rw [t1]; exact h1
    exact subset_closure (h t t0 t1)
  have q := hc g g0.1 g1.1 h
  have q' := hc g' (e0 ▸ g0.1) (e1 ▸ g1.1) h'
  have hcont : Continuous fun z : I × I => c (g z.2) (g' z.2) (z.1 : ℝ) := by
    refine
      c1.comp_continuous (f := fun z : I × I => (g z.2, g' z.2, (z.1 : ℝ))) (by fun_prop)
        fun z => ⟨q _, q' _, z.1.property⟩
  have hself : ∀ t : I, g t = g' t → ∀ s : I, c (g t) (g' t) s = g t := fun t e s => by
    have := c2 _ (q t) _ (q' t) s s.property; rw [← e, B.A.self (B.A.sub (q t))] at this; rw [← e];
    exact this
  refine
    AmpFinal.hom_iff.2
      ⟨inc.comp ⟨_, hcont⟩, fun t => ?_, fun t => ?_, fun s =>
        ⟨?_, ?_, fun t t0 t1 hF => ?_⟩⟩
  · change ((c (g t) (g' t) ((0 : I) : ℝ) : ℂ) : Sph) = _
    rw [Set.Icc.coe_zero, c3 _ (q t) _ (q' t)]; rfl
  · change ((c (g t) (g' t) ((1 : I) : ℝ) : ℂ) : Sph) = _
    rw [Set.Icc.coe_one, c4 _ (q t) _ (q' t)]; rfl
  · refine (coe_Fl hS hBJ a p φ Mo l _).2 ?_
    change c (g 0) (g' 0) (s : ℝ) ∈ _; rw [hself 0 e0]; exact g0.2
  · refine (coe_Fl hS hBJ a p φ Mo l _).2 ?_
    change c (g 1) (g' 1) (s : ℝ) ∈ _; rw [hself 1 e1]; exact g1.2
  · have hF : c (g t) (g' t) (s : ℝ) ∈ DT a p l := (coe_Fl hS hBJ a p φ Mo l _).1 hF
    exact
      (hX.sub
            (B.A.conv hX.pre (hX.sub.trans sdiff_subset) (h t t0 t1) (h' t t0 t1)
              (c2 _ (q t) _ (q' t) s s.property))).2
        hF

/-- **`KahnTree.blocks`** [Kah06, 4.3, 4.7]: the graph `ℋ_l` is a tree of complete graphs, and
`P^l` is injective on the arcs of a block with a common end. -/
theorem blocks : ∃ B : ∀ l, Amp.Blocks.{0, 0} ((𝕊).H l), ∀ l (Q : (B l).B) x x', (𝕊).HArc l x →
    (𝕊).Aligned l x → (𝕊).HArc l x' → (𝕊).Aligned l x' →
    (𝕊).comp l (x 0) = (𝕊).comp l (x' 0) → (𝕊).comp l (x 0) ∈ (B l).verts Q → (𝕊).comp l (x 1)
        ∈ (B l).verts Q →
    (𝕊).comp l (x' 1) ∈ (B l).verts Q → Hom ((𝕊).Fl 0) (((𝕊).it l).comp x) (((𝕊).it l).comp x')
        → Hom ((𝕊).Fl l) x x' := by
  refine ⟨fun l => (dk M Mo hJ hAF l).blocks jj_inj (H_adj hS hBJ M Mo hJ hAF l),
      fun l Q x x' hx ha hx' ha' h0 v0 v1 v1' hh => ?_⟩
  have B := dk M Mo hJ hAF l
  set Bl := B.blocks jj_inj (H_adj hS hBJ M Mo hJ hAF l) with hBl
  -- the representatives run in the component `Q`
  have key : ∀ x, (𝕊).HArc l x → (𝕊).Aligned l x → (𝕊).comp l (x 0) ∈ Bl.verts Q → (𝕊).comp l (x
      1) ∈ Bl.verts Q → ∃ g : C(I, ℂ), Hom ((𝕊).Fl l) x (inc.comp g) ∧
      g 0 ∈ closure Q.val ∩ DT a p l ∧ g 1 ∈ closure Q.val ∩ DT a p l ∧ (∀ t, t ≠ 0 → t ≠ 1 → g t ∈
          Q.val) ∧ (𝕊).comp l (x 0) = jj (connectedComponentIn (DT a p l) (g 0)) := by
    intro x hx ha v0 v1
    have hne := ends_ne hS hBJ M Mo hJ hAF l x hx ha
    obtain ⟨g, h1, X, hX, k0, k1, k2, -⟩ := rep' hS hBJ M Mo hJ hAF hx ha
    obtain ⟨-, -, e0, e1⟩ := hom_ends 𝕊 le_rfl h1 hx.2.1 hx.2.2.1
    have e0 : (𝕊).comp l (x 0) = (𝕊).comp l ((g 0 : ℂ) : Sph) := e0
    have e1 : (𝕊).comp l (x 1) = (𝕊).comp l ((g 1 : ℂ) : Sph) := e1
    rw [comp_coe hS hBJ Mo l k0.2] at e0
    rw [comp_coe hS hBJ Mo l k1.2] at e1
    have hQ : Q = ⟨X, hX⟩ := Bl.edge_unique hne v0 v1 ⟨g 0, k0, e0⟩ ⟨g 1, k1, e1⟩
    subst hQ
    exact ⟨g, h1, k0, k1, k2, e0⟩
  obtain ⟨g, h1, k0, k1, k2, e0⟩ := key x hx ha v0 v1
  obtain ⟨g', h1', k0', k1', k2', e0'⟩ := key x' hx' ha' (h0 ▸ v0) v1'
  have g0 : g 0 = g' 0 := B.one Q.property k0.1 k0'.1 k0.2 (by
    rw [e0, e0'] at h0; rw [jj_inj h0]; exact mem_connectedComponentIn k0'.2)
  have g1 : g 1 = g' 1 := by
    by_contra hne
    have hE := ed_image M hJ hAF (B.ed Q.property k1.1 k1'.1 k1.2 k1'.2 hne)
    have hF : (𝕊).it l ⁻¹' (𝕊).Fl 0 = (𝕊).Fl l := by rw [← (𝕊).Fl_add, zero_add]
    have m1 : Hom ((𝕊).Fl 0) (((𝕊).it l).comp x) (((𝕊).it l).comp (inc.comp g)) :=
        Hom.map _ (by rw [hF]; exact h1)
    have m2 : Hom ((𝕊).Fl 0) (((𝕊).it l).comp x') (((𝕊).it l).comp (inc.comp g')) :=
        Hom.map _ (by rw [hF]; exact h1')
    have m3 := (m1.symm.trans hh).trans m2
    have it : ∀ w : ℂ, (𝕊).it l (w : Sph) = (((f a)^[l] w : ℂ) : Sph) := fun w => AlignM.it_coe a
        l w
    have i0 : ((((𝕊).it l).comp (inc.comp g)) 0) ∈ (𝕊).Dl 0 := by
      change (𝕊).it l ((g 0 : ℂ) : Sph) ∈ _
      rw [it]; exact (coe_Dl hS hBJ a p φ Mo 0 _).2 (iter_DT.1 (by rw [zero_add]; exact k0.2))
    have i1 : ((((𝕊).it l).comp (inc.comp g)) 1) ∈ (𝕊).Dl 0 := by
      change (𝕊).it l ((g 1 : ℂ) : Sph) ∈ _
      rw [it]; exact (coe_Dl hS hBJ a p φ Mo 0 _).2 hE.xE
    obtain ⟨-, -, -, e⟩ := hom_ends 𝕊 le_rfl m3 i0 i1
    have e : (𝕊).comp 0 ((𝕊).it l ((g 1 : ℂ) : Sph)) = (𝕊).comp 0 ((𝕊).it l ((g' 1 : ℂ) : Sph)) := e
    rw [it, it, comp_coe hS hBJ Mo 0 hE.xE, comp_coe hS hBJ Mo 0 hE.yE] at e
    exact (dk M Mo hJ hAF 0).ends' hE (jj_inj e)
  exact (h1.trans (hom_X hS hBJ M Mo hJ hAF Q.property g g' k0 k1 g0 g1 k2 k2')).trans h1'.symm

/-- **`KahnTree.dist`** [Kah06, Corollary 4.10]; [Jas26a, (2.2)]. -/
theorem dist (l : ℕ) (x : C(I, Sph)) (hx : (𝕊).HArc 0 x) (ha : (𝕊).Aligned 0 x) :
    2 ^ l ≤ ((𝕊).H (p * l)).dist ((𝕊).comp (p * l) (x 0)) ((𝕊).comp (p * l) (x 1)) :=
  by
  have B := dk M Mo hJ hAF 0
  obtain ⟨g, h1, X, hX, k0, k1, -, hne⟩ := rep' hS hBJ M Mo hJ hAF hx ha
  obtain ⟨-, -, e0, e1⟩ := hom_ends 𝕊 (Nat.zero_le (p * l)) h1 hx.2.1 hx.2.2.1
  have e0 : (𝕊).comp (p * l) (x 0) = (𝕊).comp (p * l) ((g 0 : ℂ) : Sph) := e0
  have e1 : (𝕊).comp (p * l) (x 1) = (𝕊).comp (p * l) ((g 1 : ℂ) : Sph) := e1
  have hs : DT a p 0 ⊆ DT a p (p * l) := by simpa using DT_mono M (p := p) 0 (p * l)
  rw [e0, e1, comp_coe hS hBJ Mo _ (hs k0.2), comp_coe hS hBJ Mo _ (hs k1.2)]
  exact
    dist_ge M Mo hJ hAF l (B.ed hX k0.1 k1.1 k0.2 k1.2 hne) jj_inj
      (H_adj hS hBJ M Mo hJ hAF (p * l))

end Mod
end MLC.KahnTree
