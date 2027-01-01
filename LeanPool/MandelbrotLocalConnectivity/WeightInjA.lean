/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WeightInj
public import LeanPool.MandelbrotLocalConnectivity.SurfacePairA

/-!
# The map `χ` of the annular covers for the time-`t` weights

See [Jas26a, Section 2.3(b), (c), Section 4.1].

`f = F^t` is a covering of `V' \ 𝒦`, `V' = F^{-(N-t)}(U)`, by `f⁻¹(V') \ f⁻¹(𝒦)`. `G : S h →
f⁻¹(V') \ f⁻¹(𝒦)` is the annular cover at a hole `B`, `P : S h₂ → U \ 𝒦` the one at the end
`B₂ ⊇ f(B)`. The composition of `f` with the inclusion `V' \ 𝒦 ⊆ U \ 𝒦` lifts to `χ : S h → S h₂`,
`P ∘ χ = f ∘ G`, that is `Chg (f ∘ G) h P h₂ χ`.

* `Setup.exists_chi`: there is a `χ` that is low at the lower line.
* `Setup.chi_inj`: `χ` is injective, from the marking (`Height.Mark₂`).
* `Setup.chi_low_iff`: points whose image under `χ` is low are low: the lower line of `S h₂` comes
  from the lower line of `S h` only.
* `chi_theta`, `chi_joins`: `χ` takes the pairs of ideal intervals of the covers `G` to those of
  the covers `P`, exactly (no integer translation is needed).
* `setup_iter`: the case `f = F^t`. All is proved; the hypotheses are the data of a planar pair.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.WeightInj
open MLC.Surf
open Funnel (S isOpen_S S_mono)

/-! ## 1. Maps with the lifting properties of a covering -/

/--
The lifting properties of coverings that `lift_inj` uses. Unlike coverings, they pass to
compositions for trivial reasons.
-/
structure Lifting {E A : Type} [TopologicalSpace E] [TopologicalSpace A] (q : E → A) :
    Prop where
  cont : Continuous q
  hom :
    ∀ {T : Type} [TopologicalSpace T] (k : C(unitInterval × T, A)) (g : C(T, E)),
      (∀ x, k (0, x) = q (g x)) →
        ∃ L : C(unitInterval × T, E), (∀ x, L (0, x) = g x) ∧ ∀ z, q (L z) = k z
  uniq :
    ∀ {T : Type} [TopologicalSpace T] [PreconnectedSpace T] {g₁ g₂ : T → E},
      Continuous g₁ →
        Continuous g₂ → (∀ x, q (g₁ x) = q (g₂ x)) → ∀ a, g₁ a = g₂ a → ∀ x, g₁ x = g₂ x
  lift :
    ∀ {T : Type} [TopologicalSpace T] [SimplyConnectedSpace T] [LocallyPathConnectedSpace T]
      (k : C(T, A)) (a : T) (e : E), q e = k a → ∃ g : C(T, E), g a = e ∧ ∀ x, q (g x) = k x

lemma Lifting.of_cov {E A : Type} [TopologicalSpace E] [TopologicalSpace A] {q : E → A}
    (h : IsCoveringMap q) : Lifting q
    where
  cont := h.continuous
  hom k g
    h0 :=
    ⟨h.liftHomotopy k g h0, fun x => h.liftPath_zero _ _ _, fun z =>
      congr_fun (h.liftPath_lifts _ _ _) z.1⟩
  uniq h1 h2 he a ha := fun x => congr_fun (h.eq_of_comp_eq h1 h2 (funext he) a ha) x
  lift k a e
    he := by
    obtain ⟨g, ⟨g1, g2⟩, -⟩ := h.existsUnique_continuousMap_lifts k a e he
    exact ⟨g, g1, fun x => congr_fun g2 x⟩

lemma Lifting.comp {E D A : Type} [TopologicalSpace E] [TopologicalSpace D]
    [TopologicalSpace A] {f : D → A} {q : E → D} (hf : Lifting f) (hq : Lifting q) :
    Lifting (f ∘ q) where
  cont := hf.cont.comp hq.cont
  hom k g
    h0 :=
    by
    obtain ⟨L, l1, l2⟩ := hf.hom k ⟨fun x => q (g x), hq.cont.comp g.continuous⟩ h0
    obtain ⟨M, m1, m2⟩ := hq.hom L g l1
    exact ⟨M, m1, fun z => by rw [comp_apply, m2, l2]⟩
  uniq h1 h2 he a
    ha :=
    hq.uniq h1 h2 (hf.uniq (hq.cont.comp h1) (hq.cont.comp h2) he a (congrArg q ha)) a ha
  lift k a e
    he := by
    obtain ⟨g, g1, g2⟩ := hf.lift k a (q e) he
    obtain ⟨g', g1', g2'⟩ := hq.lift g a e g1.symm
    exact ⟨g', g1', fun x => by rw [comp_apply, g2', g2]⟩

/-- `lift_inj` for a map with the lifting properties. -/
theorem Lifting.inj {A B E' E : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E'] [TopologicalSpace E] [PreconnectedSpace E']
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {q : E' → A} (hq : Lifting q)
    {j : A → B} {Φ : A ≃ₜ B} {H : C(unitInterval × A, B)} (h0 : ∀ x, H (0, x) = j x)
    (h1 : ∀ x, H (1, x) = Φ x) (hj : Injective j) {π : E → B} (hπ : Continuous π)
    {J : E' → E} (hJ : Continuous J) (hJj : ∀ x, π (J x) = j (q x)) : Injective J :=
  by
  intro x y h
  have hc := hq.cont
  obtain ⟨L, l1, l2⟩ :=
    hq.hom
      (⟨fun z => Φ.symm (H (unitInterval.symm z.1, q z.2)), by fun_prop⟩ :
        C(unitInterval × E', A))
      (.id E') (fun x => by simp [h1])
  obtain ⟨Ψ, e1, e2⟩ :=
    hq.lift (⟨fun e => Φ.symm (π e), by fun_prop⟩ : C(E, A)) (J x) (L (1, x))
      (by rw [l2]; simp [h0, hJj])
  have h2 : ∀ u, Ψ (J u) = L (1, u) :=
    hq.uniq (Ψ.continuous.comp hJ) (by fun_prop) (fun u => by rw [e2, l2]; simp [h0, hJj]) x
      e1
  have hxy : q x = q y := hj (by rw [← hJj, ← hJj, h])
  have h3 :=
    hq.uniq (g₁ := fun t : unitInterval => L (t, x)) (g₂ := fun t : unitInterval =>
      L (t, y)) (by fun_prop) (by fun_prop) (fun t => by rw [l2, l2]; simp [hxy]) 1
      (by rw [← h2, ← h2, h]) 0
  simpa [l1] using h3

/-! ## 2. The annular covers of the ends -/

/-- The annular cover of [Jas26a, Section 2.2], as a topological covering. -/
theorem acov_of_annular {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (C : Height.AnnularCover U 𝒦 K₀ h P) (hK : K₀ ⊆ 𝒦) : ACov U 𝒦 K₀ P h
    where
  pos := C.pos
  cont := C.holo.continuousOn
  maps := C.cover.choose
  cov := C.cover.choose_spec
  period := C.period
  low O hO
    hKO := by
    obtain ⟨ε, h1, h2⟩ := C.collar.low O hO hKO
    exact
      ⟨min ε (h / 2), lt_min h1 (half_pos C.pos), fun z hz hd =>
        h2 z ⟨hz.1, hd.trans_le (min_le_right _ _)⟩ (hd.trans_le (min_le_left _ _))⟩
  inj :=
    ⟨h / 2, half_pos C.pos, fun z hz w hw h1 h2 => C.collar.inj z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩⟩
  onto t
    ht := by
    have h3 : 0 < min t (h / 4) := lt_min ht (by linarith [C.pos])
    refine
      ⟨_, C.collar.nhd _ h3 ((min_le_right _ _).trans_lt (by linarith [C.pos])),
        subset_union_left, ?_⟩
    rintro u (hu | ⟨z, hz, rfl⟩) hu'
    · exact absurd (hK hu) hu'.2
    · exact
        ⟨z, ⟨hz.1, hz.2.trans_le ((min_le_right _ _).trans (by linarith [C.pos]))⟩,
          hz.2.trans_le (min_le_left _ _), rfl⟩

lemma strip_ne {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) : ∃ z ∈ S h, z.im < ε :=
  by
  have h1 := lt_min hh hε
  have h2 := min_le_left h ε
  have h3 := min_le_right h ε
  exact
    ⟨((min h ε / 2 : ℝ) : ℂ) * I,
      ⟨by simp only [im_ofReal_mul, I_im, mul_one]; linarith, by
        simp only [im_ofReal_mul, I_im, mul_one]; linarith⟩,
      by simp only [im_ofReal_mul, I_im, mul_one]; linarith⟩

lemma strip_inst {h : ℝ} (hh : 0 < h) :
    SimplyConnectedSpace (S h) ∧
      LocallyPathConnectedSpace (S h) ∧ PreconnectedSpace (S h) :=
  by
  obtain ⟨z, hz, -⟩ := strip_ne hh hh
  have : ContractibleSpace (S h) := (Strips.convex_S h).contractibleSpace ⟨z, hz⟩
  exact
    ⟨inferInstance, (isOpen_S h).locallyPathConnectedSpace,
      Subtype.preconnectedSpace (Strips.convex_S h).isPreconnected⟩

/-- a map of the strip from a map of the subtype -/
lemma exists_ext {h : ℝ} {g : S h → ℂ} (hg : Continuous g) :
    ∃ X : ℂ → ℂ, ContinuousOn X (S h) ∧ ∀ u (hu : u ∈ S h), X u = g ⟨u, hu⟩ := by
  classical
  have e : ∀ u (hu : u ∈ S h), (if hu : u ∈ S h then g ⟨u, hu⟩ else 0) = g ⟨u, hu⟩ :=
    fun u hu => dite_eq_left hu
  refine ⟨fun u => if hu : u ∈ S h then g ⟨u, hu⟩ else 0, ?_, e⟩
  rw [continuousOn_iff_continuous_domRestrict]; exact hg.congr fun u => (e u u.property).symm

/-! ## 3. The map `χ` -/

/-- the data: `f = F^t`, `V' = F^{-(N-t)}(U)` -/
structure Setup (f : ℂ → ℂ) (U V' 𝒦 B B₂ : Set ℂ) (G P : ℂ → ℂ) (h h₂ : ℝ) : Prop where
  cont : Continuous f
  closed : IsClosedMap f
  cov : IsCoveringMapOn f 𝒦ᶜ
  op : IsOpen V'
  KV : 𝒦 ⊆ V'
  VU : V' ⊆ U
  mark : Height.Mark₂ 𝒦 U V'
  C : ACov (f ⁻¹' V') (f ⁻¹' 𝒦) B G h
  C₂ : ACov U 𝒦 B₂ P h₂
  sub : B₂ ⊆ 𝒦
  BB : MapsTo f B B₂

namespace Setup
variable {f : ℂ → ℂ} {U V' 𝒦 B B₂ : Set ℂ} {G P : ℂ → ℂ} {h h₂ : ℝ}
  (X : Setup f U V' 𝒦 B B₂ G P h h₂)
include X

lemma maps : MapsTo (f ∘ G) (S h) (V' \ 𝒦) := fun _ hz => X.C.maps hz

/-- `f ∘ G` has the lifting properties of a covering of `V' \ 𝒦` -/
lemma lifting : Lifting X.maps.restrict :=
  by
  have h1 : IsCoveringMap ((V' \ 𝒦).restrictPreimage f) :=
    (X.cov.mono (show V' \ 𝒦 ⊆ 𝒦ᶜ from fun _ hz => hz.2)).isCoveringMap_restrictPreimage
  exact (Lifting.of_cov h1).comp (Lifting.of_cov X.C.cov)

/-- a lift of `f ∘ G` through a given point -/
lemma exists_chg {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h₂) (he : P w = f (G z)) :
    ∃ χ, Chg (f ∘ G) h P h₂ χ ∧ χ z = w :=
  by
  obtain ⟨i1, i2, -⟩ := strip_inst X.C.pos
  obtain ⟨g, g1, g2, g3, g4⟩ :=
    X.C₂.lift_sc (f := fun u : S h => f (G u)) (X.cont.comp X.C.cont.domRestrict)
      (fun u => ⟨X.VU (X.maps u.property).1, (X.maps u.property).2⟩) ⟨z, hz⟩ hw he
  obtain ⟨χ, c1, c2⟩ := exists_ext g1
  exact
    ⟨χ,
      ⟨c1, fun u hu => by rw [c2 u hu]; exact g2 _, fun u hu => by
        rw [c2 u hu]
        exact g3 _⟩,
      by rw [c2 z hz, g4]⟩

/-- **`χ` exists, and it is low at the lower line.** -/
theorem exists_chi :
    ∃ χ, Chg (f ∘ G) h P h₂ χ ∧ ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (χ z).im < ε :=
  by
  have hh := X.C.pos
  have hh₂ := X.C₂.pos
  have Glo : ∀ O, IsOpen O → 𝒦 ⊆ O → ∃ δ > 0, δ ≤ h ∧ ∀ z ∈ S δ, f (G z) ∈ O :=
    fun O hO hK =>
    by
    obtain ⟨δ, h1, h2⟩ :=
      X.C.low (f ⁻¹' O) (hO.preimage X.cont) fun b hb => hK (X.sub (X.BB hb))
    exact
      ⟨min δ h, lt_min h1 hh, min_le_right _ _, fun z hz =>
        h2 z ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩ (hz.2.trans_le (min_le_left _ _))⟩
  obtain ⟨O, o1, o2, o3⟩ :=
    X.C₂.gap (r₀ := h₂ / 2) (r := h₂ / 2) (by linarith) (by linarith)
  obtain ⟨O', o1', o2', o3'⟩ := X.C₂.onto (h₂ / 2) (by linarith)
  obtain ⟨δ', d1', d2'⟩ :=
    X.C.low (f ⁻¹' O') (o1'.preimage X.cont) fun b hb => o2' (X.BB hb)
  obtain ⟨δ, d1, d2, d3⟩ := Glo O o1 o2
  obtain ⟨z₀, hz₀, hz₀'⟩ := strip_ne d1 d1'
  have hs := S_mono d2
  obtain ⟨w, w1, w2, w3⟩ :=
    o3' (f (G z₀)) (d2' z₀ (hs hz₀) hz₀') ⟨X.VU (X.maps (hs hz₀)).1, (X.maps (hs hz₀)).2⟩
  obtain ⟨χ, c, c0⟩ := X.exists_chg (hs hz₀) w1 w3
  have x3 : ∀ z ∈ S δ, (χ z).im < h₂ / 2 :=
    by
    refine
      (low_or_high (Strips.convex_S δ).isPreconnected (c.cont.mono hs) le_rfl fun z hz =>
            o3 _ (c.maps (hs hz)) (by rw [c.eq z (hs hz)]; exact d3 z hz)).resolve_right
        fun h1 => ?_
    have := h1 _ hz₀; rw [c0] at this; linarith
  refine ⟨χ, c, fun ε hε => ?_⟩
  obtain ⟨O₂, q1, q2, q3⟩ :=
    X.C₂.gap (r₀ := min ε (h₂ / 2)) (r := h₂ / 2) (lt_min hε (by linarith)) (by linarith)
  obtain ⟨δ₂, k1, k2, k3⟩ := Glo O₂ q1 q2
  have hs' : S (min δ δ₂) ⊆ S h := S_mono ((min_le_left _ _).trans d2)
  obtain ⟨z₁, hz₁, -⟩ := strip_ne (lt_min d1 k1) one_pos
  refine ⟨min δ δ₂, lt_min d1 k1, fun z hz hd => ?_⟩
  rcases
    low_or_high (Strips.convex_S (min δ δ₂)).isPreconnected (c.cont.mono hs')
      (min_le_right _ _)
      (fun z hz =>
        q3 _ (c.maps (hs' hz))
          (by rw [c.eq z (hs' hz)]; exact k3 z (S_mono (min_le_right _ _) hz))) with
    h1 | h1
  · exact (h1 z ⟨hz.1, hd⟩).trans_le (min_le_left _ _)
  · exact absurd (h1 _ hz₁) (not_lt.2 (x3 _ (S_mono (min_le_left _ _) hz₁)).le)

variable {χ : ℂ → ℂ} (c : Chg (f ∘ G) h P h₂ χ)
include c

/-- **`χ` is injective** [Jas26a, Section 2.3(c)]: "it lifts to the universal covers". -/
theorem chi_inj : InjOn χ (S h) :=
  by
  obtain ⟨-, -, i3⟩ := strip_inst X.C.pos
  obtain ⟨j1, j2, -⟩ := strip_inst X.C₂.pos
  obtain ⟨Φ, H, h0, h1, -⟩ := mark₂_data X.KV X.VU X.mark
  have h2 : Injective c.maps.restrict :=
    X.lifting.inj h0 h1 (inclusion_injective _) (X.C₂.cov.continuous)
      (c.cont.mapsToRestrict c.maps) fun x => Subtype.ext (c.eq x x.property)
  exact fun x hx y hy e => congrArg Subtype.val (@h2 ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext e))

/-- the inverse branch of `χ` on a low strip whose image under `P` is in `V'` -/
lemma exists_sec {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ ≤ h₂) (hP : ∀ v ∈ S δ, P v ∈ V') {w : ℂ}
    (hw : w ∈ S h) (hwδ : χ w ∈ S δ) :
    ∃ g : C(S δ, S h),
      g ⟨χ w, hwδ⟩ = ⟨w, hw⟩ ∧ (∀ v : S δ, f (G (g v)) = P v) ∧ ∀ v : S δ, χ (g v) = v :=
  by
  obtain ⟨i1, i2, i3⟩ := strip_inst hδ
  have hs := S_mono hδ₂
  have hk :
    Continuous fun v : S δ => (⟨P v, hP v v.property, (X.C₂.maps (hs v.property)).2⟩ : ↥(V' \ 𝒦)) :=
    Continuous.subtype_mk (X.C₂.cont.mono hs).domRestrict _
  obtain ⟨g, g1, g2⟩ :=
    X.lifting.lift ⟨_, hk⟩ ⟨χ w, hwδ⟩ ⟨w, hw⟩ (Subtype.ext (c.eq w hw).symm)
  have g2' : ∀ v : S δ, f (G (g v)) = P v := fun v => congrArg Subtype.val (g2 v)
  refine ⟨g, g1, g2', ?_⟩
  have k1 : Continuous fun v : S δ => χ (g v) :=
    c.cont.comp_continuous (by fun_prop) fun v => (g v).property
  have h1 :=
    X.C₂.uniq (s := (univ : Set (S δ))) isPreconnected_univ (f := fun v => χ (g v)) (g :=
      fun v => (v : ℂ)) k1.continuousOn (by fun_prop) (fun v _ => c.maps (g v).property)
      (fun v _ => hs v.property) (fun v _ => (c.eq _ (g v).property).trans (g2' v)) (x₀ := ⟨χ w,
          hwδ⟩)
      trivial (by simp only [g1])
  exact fun v => h1 v trivial

/-- **Points whose image is low are low**, for a `χ` that is low at the lower line. -/
theorem chi_low_iff (hlow : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (χ z).im < ε) : ∀ ε > 0,
    ∃ δ > 0, ∀ z ∈ S h, (χ z).im < δ → z.im < ε := by
  intro ε hε
  have hh := X.C.pos
  -- a neighborhood `W` of `𝒦`, over which the points are low or high
  obtain ⟨O, o1, o2, o3⟩ := X.C.gap (r₀ := min ε (h / 2)) (r := h / 2) (lt_min hε (by linarith))
      (by linarith)
  have hW : IsOpen (f '' Oᶜ)ᶜ := (X.closed _ o1.isClosed_compl).isOpen_compl
  have hKW : 𝒦 ⊆ (f '' Oᶜ)ᶜ := by rintro k hk ⟨a, ha, rfl⟩; exact ha (o2 hk)
  obtain ⟨δ', d1, d2⟩ := X.C₂.low _ (hW.inter X.op) (subset_inter (X.sub.trans hKW)
      (X.sub.trans X.KV))
  obtain ⟨δ, hδ, hδ', hδ₂⟩ : ∃ δ > 0, δ ≤ δ' ∧ δ ≤ h₂ := ⟨min δ' h₂, lt_min d1 X.C₂.pos,
      min_le_left _ _, min_le_right _ _⟩
  have hs := S_mono hδ₂
  have hP : ∀ v ∈ S δ, P v ∈ (f '' Oᶜ)ᶜ ∩ V' := fun v hv => d2 v (hs hv) (hv.2.trans_le hδ')
  -- a low point `w` with a low image
  obtain ⟨e, e1, e2⟩ := hlow δ hδ
  obtain ⟨w, hw, hw'⟩ := strip_ne hh (lt_min e1 (lt_min hε (half_pos hh)))
  have hwδ : χ w ∈ S δ := ⟨(c.maps hw).1, e2 w hw (hw'.trans_le (min_le_left _ _))⟩
  obtain ⟨g, g1, g2', g3⟩ := X.exists_sec c hδ hδ₂ (fun v hv => (hP v hv).2) hw hwδ
  -- it is low
  obtain ⟨-, -, i3⟩ := strip_inst hδ
  have k1 : Continuous fun v : S δ => ((g v : S h) : ℂ) := continuous_subtypeVal.comp g.continuous
  have k2 : ∀ v : S δ, G (g v) ∈ O := fun v => by
    by_contra hO
    have h1 : f (G (g v)) ∈ f '' Oᶜ := mem_image_of_mem f hO
    rw [g2' v] at h1
    exact (hP v v.property).1 h1
  have k3 : ∀ v : S δ, ((g v : S h) : ℂ).im < min ε (h / 2) ∨ h / 2 < ((g v : S h) : ℂ).im :=
      fun v => o3 _ (g v).property (k2 v)
  have g4 : ∀ v ∈ (univ : Set (S δ)), ((g v : S h) : ℂ).im < min ε (h / 2) := by
    refine (low_or_high isPreconnected_univ k1.continuousOn (min_le_right _ _) fun v _ => k3
        v).resolve_right fun h1 => ?_
    have h2 := h1 ⟨χ w, hwδ⟩ trivial
    rw [g1] at h2
    have h3 := (hw'.trans_le (min_le_right _ _)).trans_le (min_le_right ε (h / 2))
    exact lt_asymm h2 h3
  refine ⟨δ, hδ, fun z hz hd => ?_⟩
  have hv : χ z ∈ S δ := ⟨(c.maps hz).1, hd⟩
  have h5 : ((g ⟨χ z, hv⟩ : S h) : ℂ) = z := X.chi_inj c (g _).property hz (g3 ⟨χ z, hv⟩)
  have h6 := g4 ⟨χ z, hv⟩ trivial
  rw [h5] at h6
  exact h6.trans_le (min_le_left _ _)

end Setup

/-! ## 4. Pairs of ideal intervals -/

section Pair
variable {f : ℂ → ℂ} {U V' 𝒦 B B₂ B' B₂' : Set ℂ} {G P G' P' : ℂ → ℂ} {h h₂ h' h₂' : ℝ}
  {χ χ' : ℂ → ℂ}

/--
**`χ` maps the lifts that join the ideal intervals of `Θ` to lifts that join those of `Θ₂`.**
-/
theorem chi_joins (c : Chg (f ∘ G) h P h₂ χ)
    (hlow : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (χ z).im < ε)
    (hlow' : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S h', z.im < δ → (χ' z).im < ε) {Θ Θ₂ : ℂ → ℂ}
    (T : Chg G h G' h' Θ) (hΘ : ∀ z ∈ S h, χ' (Θ z) = Θ₂ (χ z)) {γ φ : ℝ → ℂ}
    (J : Joins G h Θ γ φ) : Joins P h₂ Θ₂ (fun u => f (γ u)) (fun u => χ (φ u))
    where
  lf :=
    ⟨c.cont.comp J.lf.cont J.lf.mem, fun u hu => c.maps (J.lf.mem u hu), fun u hu => by
      rw [c.eq _ (J.lf.mem u hu), comp_apply, J.lf.eq u hu]⟩
  low ε
    hε := by
    obtain ⟨δ, h1, h2⟩ := hlow ε hε
    obtain ⟨η, k1, k2⟩ := J.low δ h1
    exact ⟨η, k1, fun u hu hd => h2 _ (J.lf.mem u hu) (k2 u hu hd)⟩
  high ε
    hε := by
    obtain ⟨δ, h1, h2⟩ := hlow' ε hε
    obtain ⟨η, k1, k2⟩ := J.high δ h1
    exact
      ⟨η, k1, fun u hu hd => by
        change (Θ₂ (χ (φ u))).im < ε; rw [← hΘ _ (J.lf.mem u hu)]
        exact h2 _ (T.maps (J.lf.mem u hu)) (k2 u hu hd)⟩

end Pair

/-! ## 5. The iterates of a planar pair -/

section Iter
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {U : Set ℂ}

lemma mark₂_zero (𝒦 U : Set ℂ) : Height.Mark₂ 𝒦 U U :=
  ⟨id,
    ⟨continuousOn_id, fun _ h => h, id, continuousOn_id, fun _ h => h, fun _ _ => rfl,
      fun _ _ => rfl⟩,
    image_id _, fun q => q.2,
    ⟨continuousOn_snd, fun _ hq => hq.2, fun _ _ => rfl, fun _ _ => rfl⟩, univ, isOpen_univ,
    subset_univ _, fun _ _ _ _ => rfl⟩

/--
**The case of a planar pair**: `f = F^t`, `V' = F^{-(N-t)}(U)`, `t ≤ N`. `M` is the second
conclusion of Theorem 2.5, a part of `Height.Marked`. `C` is the cover at a hole `B` of
`U_N \ F^{-t}(𝒦)`, and `P` the cover of `U \ 𝒦` at the `K i` that contains `F^t(B)`. -/
theorem setup_iter (Db : Dbl F x₀) (Cy : Cyc F x₀ K) {N t : ℕ} (ht : t ≤ N)
    (hU : IsOpen U) (hUU : F ⁻¹' U ⊆ U) (hKU : (⋃ i, K i) ⊆ U)
    (M : ∀ n, 1 ≤ n → n ≤ N → Height.Mark₂ (⋃ i, K i) U (F^[n] ⁻¹' U)) {B : Set ℂ}
    {G : ℂ → ℂ} {h : ℝ} (C : ACov (F^[N] ⁻¹' U) (Tn F K t) B G h) {i : ZMod p} {h₂ : ℝ}
    {P : ℂ → ℂ} (A : Height.AnnularCover U (⋃ j, K j) (K i) h₂ P)
    (hB : MapsTo F^[t] B (K i)) :
    Setup F^[t] U (F^[N - t] ⁻¹' U) (⋃ j, K j) B (K i) G P h h₂
    where
  cont := Db.cont.iterate t
  closed := by
    induction t with
    | zero => exact IsClosedMap.id
    | succ t ih =>
      rw [iterate_succ]
      exact (IsProperMap.isClosedMap (by
                clear ih C hB ht
                induction t with
                | zero => exact isProperMap_id
                | succ t ih => rw [iterate_succ]; exact ih.comp Db.proper)).comp
          Db.proper.isClosedMap
  cov :=
    (Db.cov_iter t).mono
      (compl_subset_compl.2 (by rintro _ ⟨k, -, rfl⟩; exact mem_iUnion.2 ⟨_, Cy.cv k⟩))
  op := hU.preimage (Db.cont.iterate _)
  KV :=
    by
    have h1 : ∀ n, MapsTo F^[n] (⋃ j, K j) (⋃ j, K j) := fun n =>
      MapsTo.iterate
        (fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hz
          exact mem_iUnion.2 ⟨j + 1, by rw [← Cy.onto]; exact ⟨z, hj, rfl⟩⟩)
        n
    exact fun z hz => hKU (h1 _ hz)
  VU :=
    by
    have h1 : ∀ n, F^[n] ⁻¹' U ⊆ U := fun n => by
      induction n with
      | zero => exact subset_rfl
      | succ n ih => rw [iterate_succ']; exact fun z hz => ih (hUU hz)
    exact h1 _
  mark := by
    rcases Nat.eq_zero_or_pos (N - t) with h0 | h0
    · rw [h0]; exact mark₂_zero _ _
    · exact M _ h0 (Nat.sub_le _ _)
  C :=
    by
    have : F^[t] ⁻¹' (F^[N - t] ⁻¹' U) = F^[N] ⁻¹' U := by
      rw [← preimage_comp, ← iterate_add, Nat.sub_add_cancel ht]
    rw [this]; exact C
  C₂ := acov_of_annular A (subset_iUnion K i)
  sub := subset_iUnion K i
  BB := hB

end Iter
end MLC.WeightInj
