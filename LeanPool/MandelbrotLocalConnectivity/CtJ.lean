/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlC

/-!
# The lifts of the leaves of one rectangle

`Strand V φ K₀ q X`: one rectangle `q : (0, X) × (0, 1) → ℂ`, whose vertical lines are to be
lifted by the immersion `φ` of `V`, from the copy `K₀` of the island where they start.
* `Good x T g`: `g` lifts the line over `x` on `(0, T)` and starts at `K₀`. It is unique
  (`Good.eqOn`).
* `Strand.spread`: a good lift over `x₀` up to `T` spreads to the lines next to it, up to any
  height `< T`, holomorphically. Near the start this is the local inverse of `φ` near `K₀`; it
  needs that the lines
  start UNIFORMLY (field `start`; from `im_low`). Over a compact piece of the line it is an open
  injective map near the lifted piece (`exists_tube`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

/-! ## 1. Immersions -/
section Im
variable {V : Set ℂ} {φ : ℂ → ℂ}

lemma imm_open (hV : IsOpen V) (hd : DifferentiableOn ℂ φ V) (hi : ∀ z ∈ V, deriv φ z ≠ 0)
    {G : Set ℂ} (hG : IsOpen G) (hGV : G ⊆ V) : IsOpen (φ '' G) :=
  by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 : HasStrictDerivAt φ (deriv φ z) z :=
    (hd.analyticAt (hV.mem_nhds (hGV hz))).hasStrictDerivAt
  rw [← h1.map_nhds_eq (hi z (hGV hz))]
  exact image_mem_map (hG.mem_nhds hz)

lemma imm_inj (hV : IsOpen V) (hd : DifferentiableOn ℂ φ V) (hi : ∀ z ∈ V, deriv φ z ≠ 0)
    {z : ℂ} (hz : z ∈ V) : ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ V ∧ InjOn φ O :=
  by
  have h1 : HasStrictDerivAt φ (deriv φ z) z :=
    (hd.analyticAt (hV.mem_nhds hz)).hasStrictDerivAt
  have h2 := h1.hasStrictFDerivAt_equiv (hi z hz)
  let e := h2.toOpenPartialHomeomorph φ
  exact
    ⟨e.source ∩ V, e.open_source.inter hV, ⟨h2.mem_toOpenPartialHomeomorph_source, hz⟩,
      inter_subset_right, e.injOn.mono inter_subset_left⟩

/-- two lifts of the same map that agree at a point of a connected set agree on it -/
lemma lift_eqOn (hV : IsOpen V) (hd : DifferentiableOn ℂ φ V) (hi : ∀ z ∈ V, deriv φ z ≠ 0)
    {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f g : X → ℂ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (mf : MapsTo f s V) (mg : MapsTo g s V)
    (h : ∀ x ∈ s, φ (f x) = φ (g x)) {a : X} (ha : a ∈ s) (hfg : f a = g a) : EqOn f g s :=
  by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  let f' : s → V := fun x => ⟨f x, mf x.property⟩
  let g' : s → V := fun x => ⟨g x, mg x.property⟩
  have cf : Continuous f' := (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _
  have cg : Continuous g' := (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _
  have hinj : IsLocallyInjective fun v : V => φ v :=
    by
    intro v
    obtain ⟨O, h1, h2, h3, h4⟩ := imm_inj hV hd hi v.property
    exact
      ⟨Subtype.val ⁻¹' O, h1.preimage continuous_subtypeVal, h2, fun a ha b hb e =>
        Subtype.ext (h4 ha hb e)⟩
  have hsep : IsSeparatedMap fun v : V => φ v := T2Space.isSeparatedMap _
  have h1 : f' = g' :=
    hsep.eq_of_comp_eq hinj cf cg (funext fun x => h x x.property) ⟨a, ha⟩ (Subtype.ext hfg)
  intro x hx
  exact congrArg Subtype.val (congrFun h1 ⟨x, hx⟩)

/-- the local inverse near a set on a neighbourhood of which `φ` is injective -/
lemma inv_near (hV : IsOpen V) (hd : DifferentiableOn ℂ φ V) (hi : ∀ z ∈ V, deriv φ z ≠ 0)
    {A O : Set ℂ} (hO : IsOpen O) (hAO : A ⊆ O) (hOV : O ⊆ V) (hin : InjOn φ O) :
    ∃ σ : ℂ → ℂ,
      IsOpen (φ '' O) ∧
        ContinuousOn σ (φ '' O) ∧
          (∀ y ∈ φ '' O, σ y ∈ O ∧ φ (σ y) = y) ∧ Tendsto σ (𝓝ˢ (φ '' A)) (𝓝ˢ A) :=
  by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := Fl.exists_inv hO (hd.mono hOV) hin
  refine
    ⟨σ, h1, h2.continuousOn, fun y hy => ⟨h3 hy, h4 y hy⟩,
      Filter.tendsto_def.2 fun N hN => ?_⟩
  obtain ⟨N', n1, n2, n3⟩ := mem_nhdsSet_iff_exists.1 hN
  refine
    mem_nhdsSet_iff_exists.2
      ⟨φ '' (N' ∩ O), imm_open hV hd hi (n1.inter hO) (inter_subset_right.trans hOV),
        image_mono (subset_inter n2 hAO), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact n3 (by rw [h5 z hz.2]; exact hz.1)

end Im

/-! ## 2. One rectangle -/

/-- one rectangle over the immersion `φ : V → ℂ`; its vertical lines start at `φ(K₀)`, uniformly -/
structure Strand (V : Set ℂ) (φ : ℂ → ℂ) (K₀ : Set ℂ) (q : ℂ → ℂ) (X : ℝ) : Prop where
  opn : IsOpen V
  holo : DifferentiableOn ℂ φ V
  imm : ∀ z ∈ V, deriv φ z ≠ 0
  near : ∃ O, IsOpen O ∧ K₀ ⊆ O ∧ O ⊆ V ∧ InjOn φ O
  q_holo : DifferentiableOn ℂ q (Bx X)
  start : ∀ x ∈ Ioo 0 X, Tendsto q (𝓝[{w | 0 < w.im}] (x : ℂ)) (𝓝ˢ (φ '' K₀))

/-- `g` lifts the line over `x` up to the height `T`, starting at `K₀` -/
structure Good (V : Set ℂ) (φ : ℂ → ℂ) (K₀ : Set ℂ) (q : ℂ → ℂ) (x T : ℝ) (g : ℝ → ℂ) : Prop where
  cont : ContinuousOn g (Ioo 0 T)
  mem : ∀ y ∈ Ioo 0 T, g y ∈ V
  eq : ∀ y ∈ Ioo 0 T, φ (g y) = q (x + y * I)
  start : Tendsto g (𝓝[>] 0) (𝓝ˢ K₀)

lemma re_pt (x y : ℝ) : (x + y * I : ℂ).re = x := by simp
lemma im_pt (x y : ℝ) : (x + y * I : ℂ).im = y := by simp

lemma pt_mem {A B : Set ℝ} {x y : ℝ} (hx : x ∈ A) (hy : y ∈ B) : (x + y * I : ℂ) ∈ A ×ℂ B :=
  ⟨by simpa using hx, by simpa using hy⟩

namespace Strand
variable {V K₀ : Set ℂ} {φ q : ℂ → ℂ} {X : ℝ} (H : Strand V φ K₀ q X)

lemma mem_Bx {x y : ℝ} (hx : x ∈ Ioo 0 X) (hy : y ∈ Ioo (0 : ℝ) 1) :
    (x + y * I : ℂ) ∈ Bx X :=
  pt_mem hx hy

lemma tendsto_line (x : ℝ) :
    Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝[>] 0) (𝓝[{w | 0 < w.im}] (x : ℂ)) :=
  tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun y : ℝ => (x + y * I : ℂ)).tendsto' _ _
            (by simp)).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy⟩

include H in
lemma _root_.MLC.Ct.Good.eqOn {x T T' : ℝ} {g g' : ℝ → ℂ} (h : Good V φ K₀ q x T g)
    (h' : Good V φ K₀ q x T' g') (hT : 0 < T) (hTT : T ≤ T') : EqOn g g' (Ioo 0 T) :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := H.near
  have hO : O ∈ 𝓝ˢ K₀ := o1.mem_nhdsSet.2 o2
  obtain ⟨y, h1, h2, h3⟩ :=
    ((h.start.eventually_mem hO).and
        ((h'.start.eventually_mem hO).and (Ioo_mem_nhdsGT hT))).exists
  have hs : Ioo 0 T ⊆ Ioo 0 T' := Ioo_subset_Ioo_right hTT
  exact
    lift_eqOn H.opn H.holo H.imm isPreconnected_Ioo h.cont (h'.cont.mono hs) h.mem
      (fun y hy => h'.mem y (hs hy)) (fun y hy => by rw [h.eq y hy, h'.eq y (hs hy)]) h3
      (o4 h1 h2 (by rw [h.eq y h3, h'.eq y (hs h3)]))

include H in
/-- lifts exist near the start, in a whole rectangle -/
lemma exists_low {x₀ : ℝ} (hx : x₀ ∈ Ioo 0 X) :
    ∃ r > 0,
      r ≤ 1 ∧
        (∀ x : ℝ, |x - x₀| < r → x ∈ Ioo 0 X) ∧
          ∃ Λ : ℂ → ℂ,
            ContinuousOn Λ {w | |w.re - x₀| < r ∧ w.im ∈ Ioo 0 r} ∧
              ∀ x : ℝ, |x - x₀| < r → Good V φ K₀ q x r fun y => Λ (x + y * I) :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := H.near
  obtain ⟨σ, s1, s2, s3, s4⟩ := inv_near H.opn H.holo H.imm o1 o2 o3 o4
  have h1 := (H.start x₀ hx).eventually_mem (s1.mem_nhdsSet.2 (image_mono o2))
  obtain ⟨ε, h2, h3⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hm : 0 < min 1 (min (ε / 2) (min x₀ (X - x₀))) :=
    lt_min one_pos (lt_min (by linarith) (lt_min hx.1 (sub_pos.2 hx.2)))
  set r := min 1 (min (ε / 2) (min x₀ (X - x₀)))
  have r1 : r ≤ 1 := min_le_left _ _
  have r2 : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r ≤ x₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have r4 : r ≤ X - x₀ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hX : ∀ x : ℝ, |x - x₀| < r → x ∈ Ioo 0 X := fun x hx => by
    obtain ⟨h4, h5⟩ := abs_lt.1 hx; constructor <;> linarith
  have hq : ∀ w : ℂ, |w.re - x₀| < r → w.im ∈ Ioo 0 r → q w ∈ φ '' O := fun w h4 h5 =>
    h3
      ⟨by
        rw [mem_ball, dist_eq_norm]
        have h6 := norm_le_abs_re_add_abs_im (w - x₀)
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h6
        rw [abs_of_pos h5.1] at h6
        linarith [h5.2], h5.1⟩
  have hB : ∀ w : ℂ, |w.re - x₀| < r → w.im ∈ Ioo 0 r → w ∈ Bx X := fun w h4 h5 =>
    ⟨hX _ h4, h5.1, h5.2.trans_le r1⟩
  have hc : ContinuousOn (fun w => σ (q w)) {w | |w.re - x₀| < r ∧ w.im ∈ Ioo 0 r} :=
    s2.comp (H.q_holo.continuousOn.mono fun w hw => hB w hw.1 hw.2) fun w hw =>
      hq w hw.1 hw.2
  refine
    ⟨r, hm, r1, hX, fun w => σ (q w), hc, fun x hx' =>
      ⟨?_, fun y hy => ?_, fun y hy => ?_, ?_⟩⟩
  · exact hc.comp (by fun_prop) fun y hy => ⟨by simpa using hx', by simpa using hy⟩
  · exact o3 (s3 _ (hq _ (by simpa using hx') (by simpa using hy))).1
  · exact (s3 _ (hq _ (by simpa using hx') (by simpa using hy))).2
  · exact s4.comp ((H.start x (hX x hx')).comp (tendsto_line x))

include H in
/-- over a compact piece of a line, a lift extends to a neighbourhood -/
lemma exists_tube {x₀ T a b : ℝ} {g : ℝ → ℂ} (h : Good V φ K₀ q x₀ T g) (hx : x₀ ∈ Ioo 0 X)
    (hT : T ≤ 1) (ha : 0 < a) (hb : b < T) :
    ∃ (W : Set ℂ) (G : ℂ → ℂ),
      IsOpen W ∧
        W ⊆ Bx X ∧
          DifferentiableOn ℂ G W ∧
            (∀ w ∈ W, G w ∈ V ∧ φ (G w) = q w) ∧
              ∀ y ∈ Icc a b, (x₀ + y * I : ℂ) ∈ W ∧ G (x₀ + y * I) = g y :=
  by
  classical
  have hI : Icc a b ⊆ Ioo 0 T := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℂ × ℂ → ℂ × ℂ, ∀ z, Θ z = (z.1, φ z.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ → ℂ × ℂ, ∀ y, c y = (x₀ + y * I, g y) := ⟨_, fun _ => rfl⟩
  have hc : ContinuousOn c (Icc a b) := by
    rw [funext hc']; exact
      (by fun_prop : Continuous fun y : ℝ => (x₀ + y * I : ℂ)).continuousOn.prodMk
        (h.cont.mono hI)
  have hZ : IsCompact (c '' Icc a b) := isCompact_Icc.image_of_continuousOn hc
  have cV : ∀ z ∈ c '' Icc a b, z.1 ∈ Bx X ∧ z.2 ∈ V :=
    by
    rintro _ ⟨y, hy, rfl⟩
    rw [hc']; exact ⟨mem_Bx hx ⟨(hI hy).1, (hI hy).2.trans_le hT⟩, h.mem y (hI hy)⟩
  have Θc : ∀ z : ℂ × ℂ, z.2 ∈ V → ContinuousAt Θ z := fun z hz =>
    by
    rw [funext hΘ]
    exact
      continuousAt_fst.prodMk
        (ContinuousAt.comp (g := φ) (f := Prod.snd)
          (H.holo.continuousOn.continuousAt (H.opn.mem_nhds hz)) continuousAt_snd)
  have Θ1 : ∀ {u v}, Θ u = Θ v → u.1 = v.1 := fun {u v} e => by
    rw [hΘ, hΘ] at e
    exact (Prod.ext_iff.1 e).1
  have Θ2 : ∀ {u v}, Θ u = Θ v → φ u.2 = φ v.2 := fun {u v} e => by
    rw [hΘ, hΘ] at e
    exact (Prod.ext_iff.1 e).2
  have Zi : InjOn Θ (c '' Icc a b) :=
    by
    rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ e
    have h1 := Θ1 e
    rw [hc', hc'] at h1
    have h2 := congrArg im h1
    simp only [im_pt] at h2; rw [h2]
  obtain ⟨t, t1, t2⟩ :=
    Zi.exists_mem_nhdsSet hZ (fun z hz => Θc z (cV z hz).2) fun z hz =>
      by
      obtain ⟨O, o1, o2, o3, o4⟩ := imm_inj H.opn H.holo H.imm (cV z hz).2
      exact
        ⟨univ ×ˢ O, (isOpen_univ.prod o1).mem_nhds ⟨mem_univ _, o2⟩, fun u hu v hv e =>
          Prod.ext (Θ1 e) (o4 hu.2 hv.2 (Θ2 e))⟩
  obtain ⟨N₁, n1, n2, n3⟩ := mem_nhdsSet_iff_exists.1 t1
  obtain ⟨N, hN⟩ : ∃ N, N = N₁ ∩ Bx X ×ˢ V := ⟨_, rfl⟩
  have No : IsOpen N := hN ▸ n1.inter ((isOpen_Bx X).prod H.opn)
  have Ni : InjOn Θ N := t2.mono (hN ▸ inter_subset_left.trans n3)
  have NV : ∀ u ∈ N, u.1 ∈ Bx X ∧ u.2 ∈ V := fun u hu => by rw [hN] at hu; exact hu.2
  have Θo : ∀ M ⊆ N, IsOpen M → IsOpen (Θ '' M) := fun M hM hMo =>
    by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := isOpen_prod_iff.1 hMo z.1 z.2 hz
    have hBV : B ⊆ V := fun v hv => (NV _ (hM (a5 (⟨a3, hv⟩ : (z.1, v) ∈ A ×ˢ B)))).2
    rw [hΘ]
    refine
      mem_of_superset
        ((a1.prod (imm_open H.opn H.holo H.imm a2 hBV)).mem_nhds
          ⟨a3, mem_image_of_mem _ a4⟩)
        ?_
    rintro ⟨u, _⟩ ⟨hu, v, hv, rfl⟩
    exact ⟨(u, v), a5 ⟨hu, hv⟩, hΘ _⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Bx X ∩ (fun w => (w, q w)) ⁻¹' (Θ '' N) := ⟨_, rfl⟩
  have qc : ContinuousOn (fun w => (w, q w)) (Bx X) :=
    continuousOn_id.prodMk H.q_holo.continuousOn
  have Wo : IsOpen W := hW ▸ qc.isOpen_inter_preimage (isOpen_Bx X) (Θo N Subset.rfl No)
  have WB : W ⊆ Bx X := hW ▸ inter_subset_left
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ w ∈ W, (w, G w) ∈ N ∧ φ (G w) = q w :=
    by
    have : ∀ w : ℂ, ∃ v, w ∈ W → (w, v) ∈ N ∧ φ v = q w := fun w =>
      by
      by_cases hw : w ∈ W
      · have hw' := hw
        rw [hW] at hw'
        obtain ⟨-, ⟨u, v⟩, h1, h2⟩ := hw'
        rw [hΘ] at h2
        have h3 : u = w := congrArg Prod.fst h2
        subst h3
        exact ⟨v, fun _ => ⟨h1, congrArg Prod.snd h2⟩⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose G hG using this
    exact ⟨G, hG⟩
  have Gu : ∀ w ∈ W, ∀ v, (w, v) ∈ N → φ v = q w → G w = v := fun w hw v h1 h2 =>
    by
    have :=
      Ni (hG w hw).1 h1 (by rw [hΘ, hΘ]; exact Prod.ext rfl ((hG w hw).2.trans h2.symm))
    exact congrArg Prod.snd this
  have Gc : ContinuousOn G W := fun w hw =>
    by
    refine ContinuousAt.continuousWithinAt fun A hA => ?_
    obtain ⟨A', a1, a2, a3⟩ := _root_.mem_nhds_iff.1 hA
    have h1 : IsOpen (Θ '' (N ∩ univ ×ˢ A')) :=
      Θo _ inter_subset_left (No.inter (isOpen_univ.prod a2))
    have h2 :=
      (qc.isOpen_inter_preimage (isOpen_Bx X) h1).mem_nhds (x := w)
        ⟨WB hw, (w, G w), ⟨(hG w hw).1, mem_univ _, a3⟩, by
          rw [hΘ]
          exact Prod.ext rfl (hG w hw).2⟩
    change ∀ᶠ u in 𝓝 w, G u ∈ A
    filter_upwards [h2, Wo.mem_nhds hw] with u hu hu'
    obtain ⟨-, ⟨u', v⟩, ⟨h3, -, h4⟩, h5⟩ := hu
    rw [hΘ] at h5
    have h6 : u' = u := congrArg Prod.fst h5
    subst h6
    rw [Gu u' hu' v h3 (congrArg Prod.snd h5)]
    exact a1 h4
  have GV : ∀ w ∈ W, G w ∈ V := fun w hw => (NV _ (hG w hw).1).2
  refine ⟨W, G, Wo, WB, ?_, fun w hw => ⟨GV w hw, (hG w hw).2⟩, fun y hy => ?_⟩
  · exact
      Harnack.differentiableOn_of_lift Wo (H.q_holo.mono WB) Gc (fun w hw => (hG w hw).2)
        fun w hw =>
        ⟨_, H.imm _ (GV w hw),
          (H.holo.analyticAt (H.opn.mem_nhds (GV w hw))).hasStrictDerivAt⟩
  · have h1 : (x₀ + y * I, g y) ∈ N := by
      rw [← hc', hN]
      exact ⟨n2 (mem_image_of_mem _ hy), cV _ (mem_image_of_mem _ hy)⟩
    have h2 : (x₀ + y * I : ℂ) ∈ W := by
      rw [hW]
      exact ⟨(NV _ h1).1, _, h1, by rw [hΘ]; exact Prod.ext rfl (h.eq y (hI hy))⟩
    exact ⟨h2, Gu _ h2 _ h1 (h.eq y (hI hy))⟩

include H in
/-- **A good lift spreads to the lines next to it.** -/
theorem spread {x₀ T y₀ : ℝ} {g : ℝ → ℂ} (h : Good V φ K₀ q x₀ T g) (hx : x₀ ∈ Ioo 0 X) (hT : T ≤ 1)
  (hy : y₀ ∈ Ioo 0 T) :
    ∃ (W : Set ℂ) (G : ℂ → ℂ), IsOpen W ∧ (x₀ + y₀ * I : ℂ) ∈ W ∧ W ⊆ Bx X ∧ DifferentiableOn ℂ G W
      ∧ ∀ w ∈ W, ∃ T' g', T' ≤ 1 ∧ w.im < T' ∧ Good V φ K₀ q w.re T' g' ∧ g' w.im = G w := by
  obtain ⟨r, r0, r1, rX, Λ, l1, l2⟩ := H.exists_low hx
  obtain ⟨η, e0, e1⟩ := exists_between (lt_min r0 hy.1)
  have e2 : η < r := e1.trans_le (min_le_left _ _)
  have e3 : η < y₀ := e1.trans_le (min_le_right _ _)
  obtain ⟨b, b1, b2⟩ := exists_between hy.2
  obtain ⟨W, G, w1, w2, w3, w4, w5⟩ := H.exists_tube h hx hT (half_pos e0) b2
  -- a rectangle around the compact piece
  obtain ⟨u, v, u1, v1, u2, v2, huv⟩ := generalized_tube_lemma (s := {x₀}) (t := Icc (η / 2) b)
    isCompact_singleton isCompact_Icc
    (n := (fun z : ℝ × ℝ => (z.1 + z.2 * I : ℂ)) ⁻¹' W) (w1.preimage (by fun_prop))
      (by rintro ⟨x, y⟩ ⟨hx', hy'⟩; rw [mem_preimage, mem_singleton_iff.1 hx']; exact (w5 y hy').1)
  obtain ⟨ε, ε0, ε1⟩ := Metric.isOpen_iff.1 u1 x₀ (u2 rfl)
  obtain ⟨r', r0', r2, r3⟩ : ∃ r' > 0, r' ≤ r ∧ r' ≤ ε := ⟨min r ε, lt_min r0 ε0, min_le_left _ _,
    min_le_right _ _⟩
  have hW : ∀ x : ℝ, |x - x₀| < r' → ∀ y ∈ Icc (η / 2) b, (x + y * I : ℂ) ∈ W := fun x h1 y h2 =>
    huv (⟨ε1 (by rw [mem_ball, Real.dist_eq]; exact h1.trans_le r3), v2 h2⟩ : (x, y) ∈ u ×ˢ v)
  have hr : ∀ x : ℝ, |x - x₀| < r' → |x - x₀| < r := fun x h => h.trans_le r2
  have hab : ∀ x : ℝ, |x - x₀| < r' ↔ x ∈ Ioo (x₀ - r') (x₀ + r') := fun x => by
    rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- the two lifts agree on the overlap
  obtain ⟨C, hCd⟩ : ∃ C : Set ℂ, C = Ioo (x₀ - r') (x₀ + r') ×ℂ Ioo (η / 2) η := ⟨_, rfl⟩
  have Cc : IsPreconnected C := hCd ▸ (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
  have hC : ∀ w ∈ C, |w.re - x₀| < r' ∧ w.im ∈ Ioo (η / 2) η :=
    fun w hw => by rw [hCd] at hw; exact ⟨(hab _).2 hw.1, hw.2⟩
  have Cpt : ∀ x y : ℝ, |x - x₀| < r' → y ∈ Ioo (η / 2) η → (x + y * I : ℂ) ∈ C := fun x y h1 h2 =>
    hCd ▸ pt_mem ((hab x).1 h1) h2
  have CW : C ⊆ W := fun w hw => by
    have := hW _ (hC w hw).1 w.im ⟨(hC w hw).2.1.le, by linarith [(hC w hw).2.2]⟩
    rwa [re_add_im] at this
  have CΛ : ∀ w ∈ C, Λ w ∈ V ∧ φ (Λ w) = q w := fun w hw => by
    have h1 : w.im ∈ Ioo 0 r := ⟨by linarith [(hC w hw).2.1], by linarith [(hC w hw).2.2]⟩
    have h2 := l2 _ (hr _ (hC w hw).1)
    have h3 := h2.mem _ h1
    have h4 := h2.eq _ h1
    simp only [re_add_im] at h3 h4
    exact ⟨h3, h4⟩
  have hG0 : ∀ y ∈ Ioo 0 (min r T), g y = Λ (x₀ + y * I) := by
    have h1 := l2 x₀ (by simpa using r0)
    rcases le_total r T with hrT | hrT
    · rw [min_eq_left hrT]; exact fun y hy => ((Good.eqOn H h1 h r0 hrT) hy).symm
    · rw [min_eq_right hrT]; exact Good.eqOn H h h1 (hy.1.trans hy.2) hrT
  have agree : EqOn G Λ C := lift_eqOn H.opn H.holo H.imm Cc (w3.continuousOn.mono CW)
    (l1.mono fun w hw => ⟨hr _ (hC w hw).1, by linarith [(hC w hw).2.1], by linarith [(hC w
    hw).2.2]⟩)
    (fun w hw => (w4 w (CW hw)).1) (fun w hw => (CΛ w hw).1) (fun w hw => by rw [(w4 w (CW hw)).2,
      (CΛ w hw).2]) (Cpt x₀ (3 / 4 * η) (by simpa using r0') ⟨by linarith, by linarith⟩)
    (by rw [(w5 (3 / 4 * η) ⟨by linarith, by linarith⟩).2]; exact hG0 _ ⟨by linarith,
      lt_min (by linarith) (by linarith [hy.2])⟩)
  -- the lifts of the neighbours
  have good : ∀ x : ℝ, |x - x₀| < r' → Good V φ K₀ q x b fun y => if y < 3 / 4 * η then Λ (x + y *
    I) else G (x + y * I) := fun x hx' => by
    have L := l2 x (hr x hx')
    have k1 : ∀ y ∈ Ioo 0 η, (if y < 3 / 4 * η then Λ (x + y * I) else G (x + y * I)) =
      Λ (x + y * I) := fun y hy' => by
      split_ifs with hc
      · rfl
      · exact agree (Cpt x y hx' ⟨by linarith, hy'.2⟩)
    have k2 : ∀ y ∈ Ioo (η / 2) b, (if y < 3 / 4 * η then Λ (x + y * I) else G (x + y * I)) =
      G (x + y * I) := fun y hy' => by
      split_ifs with hc
      · exact (agree (Cpt x y hx' ⟨hy'.1, by linarith⟩)).symm
      · rfl
    have k3 : ∀ y ∈ Ioo 0 b, y ∈ Ioo 0 η ∨ y ∈ Ioo (η / 2) b := fun y hy' => by
      rcases lt_or_ge y η with h1 | h1
      · exact .inl ⟨hy'.1, h1⟩
      · exact .inr ⟨by linarith, hy'.2⟩
    refine ⟨fun y hy' => ContinuousAt.continuousWithinAt ?_, fun y hy' => ?_, fun y hy' => ?_,
      L.start.congr' ?_⟩
    · rcases k3 y hy' with h1 | h1
      · refine ((L.cont.continuousAt (Ioo_mem_nhds h1.1 (h1.2.trans e2)))).congr ?_
        filter_upwards [Ioo_mem_nhds h1.1 h1.2] with z hz using (k1 z hz).symm
      · have h2 : ContinuousAt (fun y : ℝ => G (x + y * I)) y :=
          ContinuousAt.comp (g := G) (f := fun y : ℝ => (x + y * I : ℂ))
            (w3.continuousOn.continuousAt (w1.mem_nhds (hW x hx' y ⟨h1.1.le, h1.2.le⟩)))
            (by fun_prop)
        refine h2.congr ?_
        filter_upwards [Ioo_mem_nhds h1.1 h1.2] with z hz using (k2 z hz).symm
    · rcases k3 y hy' with h1 | h1
      · simp only [k1 y h1]; exact L.mem y ⟨h1.1, h1.2.trans e2⟩
      · simp only [k2 y h1]; exact (w4 _ (hW x hx' y ⟨h1.1.le, h1.2.le⟩)).1
    · rcases k3 y hy' with h1 | h1
      · simp only [k1 y h1]; exact L.eq y ⟨h1.1, h1.2.trans e2⟩
      · simp only [k2 y h1]; exact (w4 _ (hW x hx' y ⟨h1.1.le, h1.2.le⟩)).2
    · filter_upwards [Ioo_mem_nhdsGT e0] with y hy' using (k1 y hy').symm
  have hD : ∀ w ∈ Ioo (x₀ - r') (x₀ + r') ×ℂ Ioo η b, |w.re - x₀| < r' ∧ w ∈ W := fun w hw => by
    have h1 : |w.re - x₀| < r' := (hab _).2 hw.1
    have := hW _ h1 w.im ⟨by linarith [hw.2.1], hw.2.2.le⟩
    rw [re_add_im] at this; exact ⟨h1, this⟩
  refine ⟨Ioo (x₀ - r') (x₀ + r') ×ℂ Ioo η b, G, isOpen_Ioo.reProdIm isOpen_Ioo, pt_mem ((hab x₀).1
    (by simpa using r0')) ⟨e3, b1⟩, fun w hw => w2 (hD w hw).2,
    w3.mono fun w hw => (hD w hw).2, fun w hw => ⟨b, _, (b2.trans_le hT).le, hw.2.2,
      good w.re (hD w hw).1, ?_⟩⟩
  have h1 : ¬ w.im < 3 / 4 * η := not_lt.2 (by linarith [hw.2.1])
  simp only [h1, ite_false, re_add_im]

end Strand
end MLC.Ct
