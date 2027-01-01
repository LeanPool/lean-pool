/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FunnelFactsA

/-! ## 3. Lifts through the double cover -/

@[expose] public section

section
open Set Filter Topology Complex Metric Function
open scoped Real ContDiff

namespace MLC.FunnelFacts
open MLC.Annul MLC.Harnack MLC.Pseudo MLC.CoverFacts
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.PlanarPairs (Double)

section Lift
variable {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀)
include B

lemma dbl_cont : Continuous F := B.proper.continuous

lemma dbl_loc {u : ℂ} (hu : u ≠ x₀) : ∃ e : OpenPartialHomeomorph ℂ ℂ, u ∈ e.source ∧ F = e :=
  B.cov.isLocalHomeomorphOn u fun h => hu (B.single u h)

lemma dbl_inj {u : ℂ} (hu : u ≠ x₀) : ∃ V, IsOpen V ∧ u ∈ V ∧ InjOn F V := by
  obtain ⟨e, h1, h2⟩ := dbl_loc B hu
  exact ⟨e.source, e.open_source, h1, by rw [h2]; exact e.injOn⟩

lemma dbl_open {u : ℂ} (hu : u ≠ x₀) {O : Set ℂ} (hO : O ∈ 𝓝 u) : F '' O ∈ 𝓝 (F u) := by
  obtain ⟨e, h1, h2⟩ := dbl_loc B hu
  rw [h2, ← e.map_nhds_eq h1]; exact image_mem_map hO

/-- neighborhoods of `K` with preimage in a given neighborhood of the preimage of `K` -/
lemma dbl_nbhd {K O : Set ℂ} (hO : IsOpen O) (h : ∀ u, F u ∈ K → u ∈ O) :
    ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ u, F u ∈ O' → u ∈ O :=
  by
  refine
    ⟨(F '' Oᶜ)ᶜ, (B.proper.isClosedMap _ hO.isClosed_compl).isOpen_compl, ?_, fun u hu =>
      by_contra fun h => hu ⟨u, h, rfl⟩⟩
  rintro x hx ⟨u, hu, rfl⟩; exact hu (h u hx)

lemma dbl_lift {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C)
    (h0 : ∀ y ∈ C, g y ≠ F x₀) {y₀ a : ℂ} (hy : y₀ ∈ C) (ha : F a = g y₀) :
    ∃ G : ℂ → ℂ, ContinuousOn G C ∧ (∀ y ∈ C, F (G y) = g y) ∧ G y₀ = a := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    B.cov.existsUnique_continuousMap_lifts
      (⟨fun y : C => g y, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(C, ℂ)) (a₀ :=
      ⟨y₀, hy⟩) (e₀ := a) ha (fun y => h0 y y.property)
  have h2 : ∀ y : C, F (L y) = g y := fun y => congrFun h2 y
  refine ⟨fun y => if h : y ∈ C then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (C.domRestrict fun y => if h : y ∈ C then L ⟨y, h⟩ else 0) = fun y => L y := by
      ext y; simp [Set.domRestrict]
    rw [this]; exact L.continuous
  · simp only [hy, dite_true]; rw [h2]
  · simp only [hy, dite_true]; exact h1

lemma dbl_uniq {C : Set ℂ} (hC : IsPreconnected C) {f g : ℂ → ℂ} (hf : ContinuousOn f C)
    (hg : ContinuousOn g C) (h0 : ∀ y ∈ C, F (f y) ≠ F x₀) (he : ∀ y ∈ C, F (f y) = F (g y))
    {y₀ : ℂ} (hy : y₀ ∈ C) (h : f y₀ = g y₀) : ∀ y ∈ C, f y = g y :=
  MLC.ArmLoop.lift_eq hC hf hg (fun y hy => dbl_inj B fun h => h0 y hy (by rw [h])) he hy h

end Lift

/-- the two lifts of a map of the strip -/
structure Two (F : ℂ → ℂ) (E' : ℂ → ℂ) (m : ℝ) (R R' : ℂ → ℂ) : Prop where
  c : ContinuousOn R (S m)
  c' : ContinuousOn R' (S m)
  e : ∀ z ∈ S m, F (R z) = E' z
  e' : ∀ z ∈ S m, F (R' z) = E' z
  ne : ∀ z ∈ S m, R z ≠ R' z
  all : ∀ z ∈ S m, ∀ u, F u = E' z → u = R z ∨ u = R' z

lemma Two.swap {F E' R R' : ℂ → ℂ} {m : ℝ} (T : Two F E' m R R') : Two F E' m R' R :=
  ⟨T.c', T.c, T.e', T.e, fun z hz h => T.ne z hz h.symm, fun z hz u hu => (T.all z hz u hu).symm⟩

section Two
variable {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) {E' : ℂ → ℂ} {m : ℝ}
include B

lemma exists_two (hm : 0 < m) (hE : ContinuousOn E' (S m)) (h0 : ∀ z ∈ S m, E' z ≠ F x₀) :
    ∃ R R', Two F E' m R R' := by
  have hz₀ := mid_mem hm
  obtain ⟨a, b, hab, hf⟩ := Set.ncard_eq_two.1 (B.two _ (h0 _ hz₀))
  have ha : F a = _ := (hf ▸ mem_insert a { b } : a ∈ F ⁻¹' {E' _})
  have hb : F b = _ := (hf ▸ mem_insert_of_mem a rfl : b ∈ F ⁻¹' {E' _})
  obtain ⟨R, r1, r2, r3⟩ := dbl_lift B (convex_S m) hE h0 hz₀ ha
  obtain ⟨R', r1', r2', r3'⟩ := dbl_lift B (convex_S m) hE h0 hz₀ hb
  have hne : ∀ z ∈ S m, R z ≠ R' z := fun z hz h =>
    hab
      (by
        rw [← r3, ← r3']
        exact
          dbl_uniq B (convex_S m).isPreconnected r1 r1'
            (fun y hy => by rw [r2 y hy]; exact h0 y hy)
            (fun y hy => by rw [r2 y hy, r2' y hy]) hz h _ hz₀)
  refine ⟨R, R', r1, r1', r2, r2', hne, fun z hz u hu => ?_⟩
  obtain ⟨x, y, -, hxy⟩ := Set.ncard_eq_two.1 (B.two _ (h0 z hz))
  have h1 : R z ∈ ({ x, y } : Set ℂ) := hxy ▸ (r2 z hz : R z ∈ F ⁻¹' {E' z})
  have h2 : R' z ∈ ({ x, y } : Set ℂ) := hxy ▸ (r2' z hz : R' z ∈ F ⁻¹' {E' z})
  have h3 : u ∈ ({ x, y } : Set ℂ) := hxy ▸ (hu : u ∈ F ⁻¹' {E' z})
  have h4 := hne z hz
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    first
    | exact absurd (h1.trans h2.symm) h4
    | exact Or.inl (h3.trans h1.symm)
    | exact Or.inr (h3.trans h2.symm)

variable {R R' : ℂ → ℂ} (T : Two F E' m R R')
include T

lemma Two.shift (hm : 0 < m) (h0 : ∀ z ∈ S m, E' z ≠ F x₀)
    (hp : ∀ z ∈ S m, E' (z + 1) = E' z) :
    (∀ z ∈ S m, R (z + 1) = R z) ∨ ∀ z ∈ S m, R (z + 1) = R' z ∧ R' (z + 1) = R z :=
  by
  have hz₀ := mid_mem hm
  have hc : ContinuousOn (fun z => R (z + 1)) (S m) :=
    T.c.comp (by fun_prop) fun z hz => add_one_mem hz
  have he : ∀ z ∈ S m, F (R (z + 1)) = E' z := fun z hz => by
    rw [T.e _ (add_one_mem hz), hp z hz]
  rcases T.all _ hz₀ _ (he _ hz₀) with h | h
  · exact
      Or.inl
        (dbl_uniq B (convex_S m).isPreconnected hc T.c
          (fun y hy => by rw [he y hy]; exact h0 y hy)
          (fun y hy => by rw [he y hy, T.e y hy]) hz₀ h)
  · right
    have h1 :=
      dbl_uniq B (convex_S m).isPreconnected hc T.c'
        (fun y hy => by rw [he y hy]; exact h0 y hy)
        (fun y hy => by rw [he y hy, T.e' y hy]) hz₀ h
    refine fun z hz =>
      ⟨h1 z hz,
        (T.all z hz _ (by rw [T.e' _ (add_one_mem hz), hp z hz])).resolve_right fun h2 =>
          ?_⟩
    exact T.ne _ (add_one_mem hz) ((h1 z hz).trans h2.symm)

lemma Two.opn (h0 : ∀ z ∈ S m, E' z ≠ F x₀) (ho : ∀ O ⊆ S m, IsOpen O → IsOpen (E' '' O)) :
    ∀ O ⊆ S m, IsOpen O → IsOpen (R '' O) := fun O hO hOo =>
  by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨V, v1, v2, v3⟩ :=
    dbl_inj B (u := R z) fun h => h0 z (hO hz) (by rw [← T.e z (hO hz), h])
  have h1 : IsOpen (O ∩ R ⁻¹' V) := (T.c.mono hO).isOpen_inter_preimage hOo v1
  have h2 : V ∩ F ⁻¹' (E' '' (O ∩ R ⁻¹' V)) ⊆ R '' O :=
    by
    rintro v ⟨hv, y, ⟨hy, hyV⟩, he⟩
    exact ⟨y, hy, v3 hyV hv (by rw [T.e y (hO hy), he])⟩
  exact
    mem_of_superset
      ((v1.inter ((ho _ (inter_subset_left.trans hO) h1).preimage (dbl_cont B))).mem_nhds
        ⟨v2, z, ⟨hz, v2⟩, (T.e z (hO hz)).symm⟩)
      h2

end Two

section Steps
variable {F : ℂ → ℂ} {x₀ : ℂ} (B : Double F x₀) {K₁ K₂ Y : Set ℂ} {E' : ℂ → ℂ} {m : ℝ}
  (T : TM K₂ Y E' m)
include B T

/-- **The step away from the critical point** -/
theorem stepOne (hK₁ : IsCompact K₁) (hK₂ : IsClosed K₂) (hmap : ∀ u ∈ K₁, F u ∈ K₂)
    (hsur : ∀ y ∈ K₂, ∃ u ∈ K₁, F u = y) (hinj : InjOn F K₁) (hx : x₀ ∉ K₁)
    (hback : ∀ u, F u ∈ Y → u ∈ Y) (hcv : F x₀ ∉ Y) :
    ∃ E, TM K₁ Y E m ∧ ∀ z ∈ S m, F (E z) = E' z :=
  by
  have hF := dbl_cont B
  have h0 : ∀ z ∈ S m, E' z ≠ F x₀ := fun z hz h =>
    hcv
      (h ▸ T.maps hz)
        -- a neighborhood of `K₁` on which `F` is injective
  obtain ⟨W, w1, w2, w3, w4⟩ : ∃ W, IsOpen W ∧ K₁ ⊆ W ∧ InjOn F W ∧ x₀ ∉ W :=
    by
    obtain ⟨t, ht, hti⟩ :=
      hinj.exists_mem_nhdsSet hK₁ (fun _ _ => hF.continuousAt) fun x hx' =>
        by
        obtain ⟨V, v1, v2, v3⟩ := dbl_inj B (u := x) fun h => hx (h ▸ hx')
        exact ⟨V, v1.mem_nhds v2, v3⟩
    obtain ⟨o, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 ht
    exact
      ⟨o ∩ { x₀ }ᶜ, o1.inter isOpen_compl_singleton, fun u hu =>
        ⟨o2 hu, fun h => hx (h ▸ hu)⟩, hti.mono fun u hu => o3 hu.1, fun h => h.2 rfl⟩
  have hWK : ∀ u ∈ W, F u ∈ K₂ → u ∈ K₁ := fun u hu h =>
    by
    obtain ⟨v, hv, he⟩ := hsur _ h
    rw [← w3 (w2 hv) hu he]; exact hv
  obtain ⟨U, V, u1, u2, u3, u4, u5⟩ :=
    normal_separation hK₁.isClosed ((hK₂.preimage hF).sdiff w1)
      (disjoint_left.2 fun u hu h => h.2 (w2 hu))
  set O1 : Set ℂ := U ∩ W with hO1
  have o1 : IsOpen O1 := u1.inter w1
  have o3 : K₁ ⊆ O1 := fun u hu => ⟨u3 hu, w2 hu⟩
  have o4 : InjOn F O1 := w3.mono inter_subset_right
  have o5 : Disjoint O1 V := u5.mono_left inter_subset_left
  have hpre : ∀ u, F u ∈ K₂ → u ∈ O1 ∨ u ∈ V := fun u hu =>
    by
    by_cases h : u ∈ W
    · exact Or.inl (o3 (hWK u h hu))
    · exact Or.inr (u4 ⟨hu, h⟩)
  have o6 : IsOpen (F '' O1) :=
    isOpen_iff_mem_nhds.2
      (by rintro _ ⟨u, hu, rfl⟩; exact dbl_open B (fun h => w4 (h ▸ hu.2)) (o1.mem_nhds hu))
  obtain ⟨O', q1, q2, q3⟩ := dbl_nbhd B (K := K₂) (o1.union u2) hpre
  obtain ⟨e0, he0, k0⟩ :=
    T.low (O' ∩ F '' O1) (q1.inter o6) fun y hy =>
      ⟨q2 hy, by obtain ⟨u, hu, he⟩ := hsur y hy; exact ⟨u, o3 hu, he⟩⟩
  have hm := T.m_pos
  set μ := min e0 m with hμ
  have hμ0 : 0 < μ := lt_min he0 hm
  have hsub : S μ ⊆ S m := S_mono (min_le_right _ _)
  have hz₀ := mid_mem hμ0
  set z₀ : ℂ := ((μ / 2 : ℝ) : ℂ) * I
  obtain ⟨R, R', Tw, r6⟩ : ∃ R R', Two F E' m R R' ∧ R z₀ ∈ O1 :=
    by
    obtain ⟨R, R', Tw⟩ := exists_two B hm T.cont h0
    obtain ⟨u, hu, he⟩ := (k0 _ (hsub hz₀) (hz₀.2.trans_le (min_le_left _ _))).2
    rcases Tw.all _ (hsub hz₀) u he with h | h
    · exact ⟨R, R', Tw, h ▸ hu⟩
    · exact ⟨R', R, Tw.swap, h ▸ hu⟩
  have hEO : ∀ z ∈ S μ, R z ∈ O1 := fun z hz =>
    by
    have h1 : IsPreconnected (R '' S μ) :=
      (convex_S μ).isPreconnected.image _ (Tw.c.mono hsub)
    refine
      h1.subset_left_of_subset_union o1 u2 o5 ?_ ⟨R z₀, mem_image_of_mem _ hz₀, r6⟩
        (mem_image_of_mem _ hz)
    rintro _ ⟨v, hv, rfl⟩
    exact
      q3 _
        (by rw [Tw.e v (hsub hv)]; exact (k0 v (hsub hv) (hv.2.trans_le (min_le_left _ _))).1)
  have hper : ∀ z ∈ S m, R (z + 1) = R z :=
    (Tw.shift B hm h0 T.period).resolve_right fun h =>
      by
      have h1 :=
        o4 (hEO _ (add_one_mem hz₀)) (hEO _ hz₀)
          (by
            rw [Tw.e _ (hsub (add_one_mem hz₀)), Tw.e _ (hsub hz₀), T.period _ (hsub hz₀)])
      exact Tw.ne _ (hsub hz₀) (h1.symm.trans (h _ (hsub hz₀)).1)
  obtain ⟨e, he, i1⟩ := T.inj
  refine
    ⟨R,
      ⟨hm, Tw.c, fun z hz => hback _ (by rw [Tw.e z hz]; exact T.maps hz), hper,
        fun O hO hKO => ?_,
        ⟨e, he, fun z hz w hw h1 h2 h3 =>
          i1 z hz w hw h1 h2 (by rw [← Tw.e z hz, ← Tw.e w hw, h3])⟩,
        fun t ht => ?_, Tw.opn B h0 T.opn⟩,
      Tw.e⟩
  · obtain ⟨O'', s1, s2, s3⟩ :=
      dbl_nbhd B (K := K₂) ((hO.inter o1).union u2) fun u hu =>
        (hpre u hu).imp (fun h => ⟨hKO (hWK u h.2 hu), h⟩) _root_.id
    obtain ⟨ε, hε, k⟩ := T.low O'' s1 s2
    refine ⟨min ε μ, lt_min hε hμ0, fun z hz h => ?_⟩
    have h1 := hEO z ⟨hz.1, h.trans_le (min_le_right _ _)⟩
    rcases s3 (R z) (by rw [Tw.e z hz]; exact k z hz (h.trans_le (min_le_left _ _))) with
      h2 | h2
    · exact h2.1
    · exact absurd h2 (disjoint_left.1 o5 h1)
  · obtain ⟨O, s1, s2, s3⟩ := T.onto (min t μ) (lt_min ht hμ0)
    refine
      ⟨F ⁻¹' O ∩ O1, (s1.preimage hF).inter o1, fun u hu => ⟨s2 (hmap u hu), o3 hu⟩,
        fun u hu huK => ?_⟩
    obtain ⟨v, hv, hvt, h1⟩ := s3 _ hu.1 fun h => huK (hWK u hu.2.2 h)
    have hvμ : v ∈ S μ := ⟨hv.1, hvt.trans_le (min_le_right _ _)⟩
    exact
      ⟨v, hv, hvt.trans_le (min_le_left _ _), o4 (hEO v hvμ) hu.2 (by rw [Tw.e v hv, h1])⟩

/-- **The step at the critical point**: the double cover -/
theorem stepTwo {P : ℂ → ℂ} {h : ℝ} (A : AC K₁ Y P h) (hd₁ : Disjoint K₁ Y) (hd₂ : Disjoint K₂ Y)
    (hmap : ∀ u ∈ K₁, F u ∈ K₂) (hpre : ∀ u, F u ∈ K₂ → u ∈ K₁)
    (hback : ∀ u, F u ∈ Y → u ∈ Y) (hcv : F x₀ ∉ Y) : ∃ E, TM K₁ Y E (m / 2) ∧ ∀ z ∈ S (m / 2),
        F (E z) = E' (2 * z) := by
  have hF := dbl_cont B
  have h0 : ∀ z ∈ S m, E' z ≠ F x₀ := fun z hz h => hcv (h ▸ T.maps hz)
  have hm := T.m_pos
  have hi' : ∀ z : ℂ, (2 * z).im = 2 * z.im := fun z => by simp
  have hi : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z => by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ)
      by norm_num, div_ofReal_im]
  have hYK : ∀ v ∈ S m, E' v ∉ K₂ := fun v hv h => disjoint_left.1 hd₂ h (T.maps hv)
  obtain ⟨R, R', Tw⟩ := exists_two B hm T.cont h0
  have near : ∀ O, IsOpen O → K₁ ⊆ O → ∃ ε > 0, ∀ v ∈ S m, v.im < ε → R v ∈ O ∧ R' v ∈ O :=
      fun O hO hKO => by
    obtain ⟨O', q1, q2, q3⟩ := dbl_nbhd B (K := K₂) hO fun u hu => hKO (hpre u hu)
    obtain ⟨ε, hε, k⟩ := T.low O' q1 q2
    exact ⟨ε, hε, fun v hv h => ⟨q3 _ (by rw [Tw.e v hv]; exact k v hv h),
        q3 _ (by rw [Tw.e' v hv]; exact k v hv h)⟩⟩
  have back : ∀ t > 0, ∃ O, IsOpen O ∧ K₁ ⊆ O ∧ ∀ u ∈ O, u ∉ K₁ → ∃ v ∈ S m, v.im < t ∧ (u =
      R v ∨ u = R' v) := fun t ht => by
    obtain ⟨O, q1, q2, q3⟩ := T.onto t ht
    refine ⟨F ⁻¹' O, q1.preimage hF, fun u hu => q2 (hmap u hu), fun u hu huK => ?_⟩
    obtain ⟨v, hv, hvt, he⟩ := q3 _ hu fun h => huK (hpre u h)
    exact ⟨v, hv, hvt, Tw.all v hv u he.symm⟩
  obtain ⟨e, he, i1⟩ := T.inj
  -- the lift is not periodic
  have hsh : ∀ z ∈ S m, R (z + 1) = R' z ∧ R' (z + 1) = R z := (Tw.shift B hm h0
      T.period).resolve_left fun hper => by
    set μ := min e m with hμ
    have hμ0 : 0 < μ := lt_min he hm
    have hsub : S μ ⊆ S m := S_mono (min_le_right _ _)
    obtain ⟨O, q1, q2, q3⟩ := back μ hμ0
    obtain ⟨d, hd, k⟩ := A.low O q1 q2
    set δ := min d h with hδ
    have hδ0 : 0 < δ := lt_min hd A.h_pos
    have hsubδ : S δ ⊆ S h := S_mono (min_le_right _ _)
    have hC : IsPreconnected (P '' S δ) := (convex_S δ).isPreconnected.image _
        (A.diff.continuousOn.mono hsubδ)
    obtain ⟨O₃, p1, p2, p3⟩ := A.onto δ hδ0
    obtain ⟨e', he', k'⟩ := near O₃ p1 p2
    have hopen : IsOpen (R '' S μ) := Tw.opn B h0 T.opn _ hsub (isOpen_S μ)
    have hopen' : IsOpen (R' '' S μ) := Tw.swap.opn B h0 T.opn _ hsub (isOpen_S μ)
    have hv₀ : ((min e' μ / 2 : ℝ) : ℂ) * I ∈ S (min e' μ) := mid_mem (lt_min he' hμ0)
    set v₀ : ℂ := ((min e' μ / 2 : ℝ) : ℂ) * I
    have hv₀μ : v₀ ∈ S μ := S_mono (min_le_right _ _) hv₀
    have hv₀' : v₀ ∈ S m := hsub hv₀μ
    obtain ⟨m1, m2⟩ := k' v₀ hv₀' (hv₀.2.trans_le (min_le_left _ _))
    have inC : ∀ u ∈ O₃, F u = E' v₀ → u ∈ P '' S δ := fun u hu h => by
      obtain ⟨z, hz, hzt, rfl⟩ := p3 u hu fun h' => hYK v₀ hv₀' (h ▸ hmap u h')
      exact ⟨z, ⟨hz.1, hzt⟩, rfl⟩
    have m1' := inC _ m1 (Tw.e v₀ hv₀')
    have m2' := inC _ m2 (Tw.e' v₀ hv₀')
    have cov : ∀ u ∈ P '' S δ, u ∈ R '' S μ ∨ u ∈ R' '' S μ := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨v, hv, hvt, h | h⟩ := q3 (P z) (k z (hsubδ hz) (hz.2.trans_le (min_le_left _ _)))
          fun h => disjoint_left.1 hd₁ h (A.maps (hsubδ hz))
      · exact Or.inl ⟨v, ⟨hv.1, hvt⟩, h.symm⟩
      · exact Or.inr ⟨v, ⟨hv.1, hvt⟩, h.symm⟩
    have hR1 : ∀ v ∈ S m, ∀ n : ℤ, R (v + n) = R v := fun v hv n => by
      have := per_int (f := R) (c := 0) (fun z hz => by rw [hper z hz, add_zero])
          hv n; rwa [mul_zero, add_zero] at this
    have nn : ∀ v ∈ S μ, ∀ w ∈ S μ, R v ≠ R' w := fun v hv w hw h => by
      obtain ⟨n, hn⟩ := i1 v (hsub hv) w (hsub hw) (hv.2.trans_le (min_le_left _ _))
          (hw.2.trans_le (min_le_left _ _)) (by
        rw [← Tw.e v (hsub hv), ← Tw.e' w (hsub hw), h])
      refine Tw.ne w (hsub hw) ?_
      rw [← h, hn, hR1 v (hsub hv) n]
    obtain ⟨u₁, -, h7, h8⟩ := hC _ _ hopen hopen' (fun u hu => cov u hu) ⟨_, m1', v₀, hv₀μ, rfl⟩
        ⟨_, m2', v₀, hv₀μ, rfl⟩
    obtain ⟨v1, hv1, e1⟩ := h7
    obtain ⟨v2, hv2, e2⟩ := h8
    exact nn v1 hv1 v2 hv2 (e1.trans e2.symm)
  have r6 : ∀ z ∈ S (m / 2), ∀ n : ℤ, R (2 * (z + n)) = R (2 * z) := fun z hz n => by
    have := per_int (f := fun z => R (2 * z)) (c := 0) (fun z hz => by
      rw [show 2 * (z + 1) = 2 * z + 1 + 1 by ring, (hsh _ (add_one_mem (two_mem hz))).1,
          (hsh _ (two_mem hz)).2, add_zero]) hz n
    simpa using this
  have hEc : ContinuousOn (fun z => R (2 * z)) (S (m / 2)) := Tw.c.comp (by fun_prop)
      fun z hz => two_mem hz
  refine ⟨fun z => R (2 * z), ⟨by positivity, hEc, fun z hz => hback _
    (by rw [Tw.e _ (two_mem hz)]; exact T.maps (two_mem hz)),
    fun z hz => by have := r6 z hz 1; rwa [Int.cast_one] at this, fun O hO hKO => ?_, ⟨e / 2,
        by positivity, fun z hz w hw h1 h2 h3 => ?_⟩, fun t ht => ?_, fun O hO hOo => ?_⟩,
        fun z hz => Tw.e _ (two_mem hz)⟩
  · obtain ⟨ε, hε, k⟩ := near O hO hKO
    exact ⟨ε / 2, by positivity, fun z hz h => (k _ (two_mem hz) (by rw [hi']; linarith)).1⟩
  · beta_reduce at h3
    obtain ⟨n, hn⟩ := i1 _ (two_mem hz) _ (two_mem hw) (by rw [hi']; linarith)
        (by rw [hi']; linarith) (by rw [← Tw.e _ (two_mem hz), ← Tw.e _ (two_mem hw), h3])
    rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
    · exact ⟨k, by rw [hk] at hn; push_cast at hn; linear_combination hn / 2⟩
    · exfalso
      have h5 : 2 * w = 2 * (z + k) + 1 := by rw [hn, hk]; push_cast; ring
      have h6 := two_mem (add_int_mem hz k)
      rw [h5, (hsh _ h6).1, ← r6 z hz k] at h3
      exact Tw.ne _ h6 h3
  · obtain ⟨O, q1, q2, q3⟩ := back (2 * t) (by positivity)
    refine ⟨O, q1, q2, fun u hu huK => ?_⟩
    obtain ⟨v, hv, hvt, h | h⟩ := q3 u hu huK
    · exact ⟨v / 2, half_mem hv, by rw [hi]; linarith, by rw [mul_div_cancel₀ _
        (two_ne_zero' ℂ), ← h]⟩
    · refine ⟨(v + 1) / 2, half_mem (add_one_mem hv), by rw [hi]; simp; linarith, ?_⟩
      rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), (hsh v hv).1, ← h]
  · have h1 : (fun z => R (2 * z)) '' O = R '' ((fun z : ℂ => z / 2) ⁻¹' O) := by
      ext u; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨2 * z, by rw [mem_preimage,
          mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]; exact hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z / 2, hz, by dsimp only; rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)]⟩
    rw [h1]
    refine Tw.opn B h0 T.opn _ (fun z hz => ?_) (hOo.preimage (by fun_prop))
    have := two_mem (hO hz)
    beta_reduce at this
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at this

end Steps
end MLC.FunnelFacts
end
