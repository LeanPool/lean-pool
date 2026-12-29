/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimC

/-! # The pair of ideal intervals of a proper path ([Jas26a, Sections 2.3, 3.3, 4])

`V` is a surface (an open set of the plane), `A` its holes, `B ⊆ A` one end. `ACov V A B G h`: the
strip `S h` is the annular cover of `V \ A` at `B`, purely topologically; the conformal structure
is not fixed, as `U_N` carries the structure pulled back by `F^[N]`. The strip is simply
connected, so `G` is also the universal covering, and the lower line is the ideal interval `I`
over `B`. For a second end
`B'` with the cover `G'` and a map `Θ` with `G' ∘ Θ = G`, the ideal interval `J` is the preimage
under `Θ` of the lower line. So a pair `(I, J)` is given by `(G, Θ)`. A lift `φ` *joins* `I` and
`J` if `φ` is low at its
start (`LowS φ`) and `Θ ∘ φ` is low at its end (`LowE (Θ ∘ φ)`).

No hypotheses besides the covers. -/

@[expose] public section

open Set Filter Topology Complex Metric Function unitInterval
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (OHomV OTriv OPath OHtp Beg flip)

/-! ## 31. Annular covers as topological coverings -/

/--
`G`, on the strip `0 < Im z < h`, is the annular cover of `V \ A` at the end `B`. As
`CoverFacts.AC`, without a conformal structure.
-/
structure ACov (V A B : Set ℂ) (G : ℂ → ℂ) (h : ℝ) : Prop where
  pos : 0 < h
  cont : ContinuousOn G (S h)
  maps : MapsTo G (S h) (V \ A)
  cov : IsCoveringMap maps.restrict
  period : ∀ z ∈ S h, G (z + 1) = G z
  low : ∀ O, IsOpen O → B ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → G z ∈ O
  inj : ∃ ε > 0, ∀ z ∈ S h, ∀ w ∈ S h, z.im < ε → w.im < ε → G z = G w → ∃ m : ℤ, w = z + m
  onto : ∀ t > 0, ∃ O, IsOpen O ∧ B ⊆ O ∧ ∀ u ∈ O, u ∈ V \ A → ∃ z ∈ S h, z.im < t ∧ G z = u

/-- `φ` lifts the open path `γ` -/
structure Lf (G : ℂ → ℂ) (h : ℝ) (γ φ : ℝ → ℂ) : Prop where
  cont : ContinuousOn φ (Ioo 0 1)
  mem : ∀ u ∈ Ioo (0 : ℝ) 1, φ u ∈ S h
  eq : ∀ u ∈ Ioo (0 : ℝ) 1, G (φ u) = γ u

/-- `φ` tends to the lower line at its start -/
def LowS (φ : ℝ → ℂ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Ioo (0 : ℝ) 1, u < δ → (φ u).im < ε
/-- `φ` tends to the lower line at its end -/
def LowE (φ : ℝ → ℂ) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Ioo (0 : ℝ) 1, 1 - u < δ → (φ u).im < ε
/-- `φ` tends to the upper line at its start -/
def HighS (h : ℝ) (φ : ℝ → ℂ) : Prop := ∀ r < h, ∃ δ > 0, ∀ u ∈ Ioo (0 : ℝ) 1, u < δ → r < (φ u).im
/-- `φ` tends to the upper line at its end -/
def HighE (h : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∀ r < h, ∃ δ > 0, ∀ u ∈ Ioo (0 : ℝ) 1, 1 - u < δ → r < (φ u).im

lemma lowS_flip {φ : ℝ → ℂ} : LowS (flip φ) ↔ LowE φ :=
  by
  constructor <;> intro H ε hε <;> obtain ⟨δ, h1, h2⟩ := H ε hε <;>
    refine ⟨δ, h1, fun u hu hd => ?_⟩
  · have := h2 (1 - u) (AlignM.io hu) hd; simpa [AlignM.flip] using this
  · exact h2 (1 - u) (AlignM.io hu) (by linarith)

lemma lowE_flip {φ : ℝ → ℂ} : LowE (flip φ) ↔ LowS φ := by rw [← lowS_flip, AlignM.flip_flip]

lemma highS_flip {h : ℝ} {φ : ℝ → ℂ} : HighS h (flip φ) ↔ HighE h φ :=
  by
  constructor <;> intro H ε hε <;> obtain ⟨δ, h1, h2⟩ := H ε hε <;>
    refine ⟨δ, h1, fun u hu hd => ?_⟩
  · have := h2 (1 - u) (AlignM.io hu) hd; simpa [AlignM.flip] using this
  · exact h2 (1 - u) (AlignM.io hu) (by linarith)

lemma Lf.flip {G : ℂ → ℂ} {h : ℝ} {γ φ : ℝ → ℂ} (L : Lf G h γ φ) :
    Lf G h (flip γ) (flip φ) :=
  ⟨L.cont.comp (by fun_prop) fun _ hu => AlignM.io hu, fun _ hu => L.mem _ (AlignM.io hu),
    fun _ hu => L.eq _ (AlignM.io hu)⟩

lemma Lf.congr {G : ℂ → ℂ} {h : ℝ} {γ γ' φ φ' : ℝ → ℂ} (L : Lf G h γ φ)
    (e : ∀ u ∈ Ioo (0 : ℝ) 1, γ u = γ' u) (e' : ∀ u ∈ Ioo (0 : ℝ) 1, φ u = φ' u) :
    Lf G h γ' φ' :=
  ⟨L.cont.congr fun u hu => (e' u hu).symm, fun u hu => e' u hu ▸ L.mem u hu, fun u hu => by
    rw [← e' u hu, L.eq u hu, e u hu]⟩

lemma LowS.congr {φ φ' : ℝ → ℂ} (L : LowS φ) (e : ∀ u ∈ Ioo (0 : ℝ) 1, φ u = φ' u) :
    LowS φ' := fun ε hε => by
  obtain ⟨δ, h1, h2⟩ := L ε hε
  exact ⟨δ, h1, fun u hu hd => e u hu ▸ h2 u hu hd⟩
lemma LowE.congr {φ φ' : ℝ → ℂ} (L : LowE φ) (e : ∀ u ∈ Ioo (0 : ℝ) 1, φ u = φ' u) :
    LowE φ' := fun ε hε => by
  obtain ⟨δ, h1, h2⟩ := L ε hε
  exact ⟨δ, h1, fun u hu hd => e u hu ▸ h2 u hu hd⟩

namespace ACov
variable {V A B : Set ℂ} {G : ℂ → ℂ} {h : ℝ} (C : ACov V A B G h)
include C

lemma per (m : ℤ) {z : ℂ} (hz : z ∈ S h) : G (z + m) = G z := by
  have := Funnel.per_int (f := G) (c := 0) (fun z hz => by rw [C.period z hz, add_zero]) hz m
  rwa [mul_zero, add_zero] at this

/-- **The gap.** Points of the strip over a small neighborhood of the holes are low or high.
-/
lemma gap {r₀ r : ℝ} (h0 : 0 < r₀) (hr : r < h) :
    ∃ O, IsOpen O ∧ A ⊆ O ∧ ∀ z ∈ S h, G z ∈ O → z.im < r₀ ∨ r < z.im :=
  by
  have hsub : Icc (0 : ℝ) 1 ×ℂ Icc r₀ r ⊆ S h := fun z hz =>
    ⟨h0.trans_le hz.2.1, hz.2.2.trans_lt hr⟩
  have hc : IsCompact (G '' (Icc (0 : ℝ) 1 ×ℂ Icc r₀ r)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (C.cont.mono hsub)
  refine ⟨_, hc.isClosed.isOpen_compl, ?_, fun z hz hO => ?_⟩
  · rintro a ha ⟨z, hz, rfl⟩; exact (C.maps (hsub hz)).2 ha
  · by_contra! hcon
    refine hO ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨⟨?_, ?_⟩, ?_⟩, C.per _ hz⟩
    · simpa only [Int.cast_neg, add_re, neg_re, intCast_re, le_add_neg_iff_add_le, zero_add]
        using Int.floor_le z.re
    · simp; linarith [Int.lt_floor_add_one z.re]
    · simpa using hcon

/-- lifts of maps of a space that is simply connected -/
lemma lift_sc {T : Type*} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] {f : T → ℂ} (hf : Continuous f) (hm : ∀ x, f x ∈ V \ A)
    (x₀ : T) {z : ℂ} (hz : z ∈ S h) (he : G z = f x₀) :
    ∃ g : T → ℂ, Continuous g ∧ (∀ x, g x ∈ S h) ∧ (∀ x, G (g x) = f x) ∧ g x₀ = z :=
  by
  obtain ⟨g, ⟨g1, g2⟩, -⟩ :=
    C.cov.existsUnique_continuousMap_lifts
      (⟨fun x => ⟨f x, hm x⟩, by fun_prop⟩ : C(T, ↥(V \ A))) x₀ ⟨z, hz⟩ (Subtype.ext he)
  exact
    ⟨fun x => g x, by fun_prop, fun x => (g x).property, fun x =>
      congrArg Subtype.val (congrFun g2 x), congrArg Subtype.val g1⟩

/-- lifts are unique -/
lemma uniq {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f g : T → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfm : ∀ x ∈ s, f x ∈ S h)
    (hgm : ∀ x ∈ s, g x ∈ S h) (he : ∀ x ∈ s, G (f x) = G (g x)) {x₀ : T} (hx : x₀ ∈ s)
    (h0 : f x₀ = g x₀) : ∀ x ∈ s, f x = g x :=
  by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have h1 :=
    C.cov.eq_of_comp_eq (g₁ := fun x : s => (⟨f x, hfm x x.property⟩ : S h)) (g₂ := fun x : s =>
      (⟨g x, hgm x x.property⟩ : S h)) (by exact hf.domRestrict.subtype_mk _)
      (by exact hg.domRestrict.subtype_mk _) (funext fun x => Subtype.ext (he x x.property))
      ⟨x₀, hx⟩ (Subtype.ext h0)
  exact fun x hx => congrArg Subtype.val (congrFun h1 ⟨x, hx⟩)

/-- a lift of a path with a given value at one point -/
lemma exists_lf {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo 0 1))
    (hm : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ V \ A) {u₀ : ℝ} (hu : u₀ ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ S h) (he : G z = γ u₀) : ∃ φ, Lf G h γ φ ∧ φ u₀ = z :=
  by
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo 0 1).contractibleSpace ⟨u₀, hu⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  obtain ⟨g, g1, g2, g3, g4⟩ :=
    C.lift_sc (f := fun u : Ioo (0 : ℝ) 1 => γ u) hγ.domRestrict (fun u => hm u u.property)
      ⟨u₀, hu⟩ hz he
  have e :
    ∀ u (hu : u ∈ Ioo (0 : ℝ) 1),
      (if hu : u ∈ Ioo (0 : ℝ) 1 then g ⟨u, hu⟩ else 0) = g ⟨u, hu⟩ :=
    fun u hu => dite_eq_left hu
  refine
    ⟨fun u => if hu : u ∈ Ioo (0 : ℝ) 1 then g ⟨u, hu⟩ else 0,
      ⟨?_, fun u hu => ?_, fun u hu => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]; exact g1.congr fun u => (e u u.property).symm
  · rw [e u hu]; exact g2 _
  · rw [e u hu]; exact g3 _
  · dsimp only; rw [e u₀ hu]; exact g4

/-- **Homotopies of proper paths lift.** -/
theorem lift_htp {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, H (s, u) ∈ V \ A) {φ : ℝ → ℂ}
    (L : Lf G h (fun u => H (0, u)) φ) :
    ∃ Φ : ℝ × ℝ → ℂ,
      ContinuousOn Φ (Icc 0 1 ×ˢ Ioo 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, Lf G h (fun u => H (s, u)) fun u => Φ (s, u)) ∧
          ∀ u ∈ Ioo (0 : ℝ) 1, Φ (0, u) = φ u :=
  by
  let H' : C(I × Ioo (0 : ℝ) 1, ↥(V \ A)) :=
    ⟨fun q => ⟨H (q.1, q.2), hm _ q.1.property _ q.2.property⟩,
      by
      refine Continuous.subtype_mk ?_ _
      exact
        hH.comp_continuous (f := fun q : I × Ioo (0 : ℝ) 1 => ((q.1 : ℝ), (q.2 : ℝ)))
          (by fun_prop) fun q => ⟨q.1.property, q.2.property⟩⟩
  let f' : C(Ioo (0 : ℝ) 1, S h) :=
    ⟨fun u => ⟨φ u, L.mem u u.property⟩, L.cont.domRestrict.subtype_mk _⟩
  have h0 : ∀ u, H' (0, u) = (C.maps.restrict G (S h) (V \ A)) (f' u) := fun u =>
    Subtype.ext (L.eq u u.property).symm
  set Λ := C.cov.liftHomotopy H' f' h0
  have e :
    ∀ s (hs : s ∈ Icc (0 : ℝ) 1) u (hu : u ∈ Ioo (0 : ℝ) 1),
      (if hq : s ∈ Icc (0 : ℝ) 1 ∧ u ∈ Ioo (0 : ℝ) 1 then (Λ (⟨s, hq.1⟩, ⟨u, hq.2⟩) : ℂ)
        else 0) =
        Λ (⟨s, hs⟩, ⟨u, hu⟩) :=
    fun s hs u hu => dite_eq_left (c := s ∈ Icc (0 : ℝ) 1 ∧ u ∈ Ioo (0 : ℝ) 1) ⟨hs, hu⟩
  have hc :
    ContinuousOn
      (fun q : ℝ × ℝ =>
        if hq : q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 then
          (Λ (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩) : ℂ)
        else 0)
      (Icc 0 1 ×ˢ Ioo 0 1) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 :
      Continuous fun q : (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =>
        (Λ (⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2⟩) : ℂ) :=
      by fun_prop
    exact h1.congr fun q => (e _ q.property.1 _ q.property.2).symm
  refine
    ⟨_, hc, fun s hs =>
      ⟨hc.comp (f := fun u : ℝ => (s, u)) (by fun_prop) fun u hu => ⟨hs, hu⟩, fun u hu =>
        ?_, fun u hu => ?_⟩,
      fun u hu => ?_⟩
  · dsimp only; rw [e s hs u hu]; exact Subtype.property _
  · dsimp only; rw [e s hs u hu];
    exact
      congrArg Subtype.val (congrFun (C.cov.liftHomotopy_lifts H' f' h0) (⟨s, hs⟩, ⟨u, hu⟩))
  · dsimp only; rw [e 0 ⟨le_rfl, zero_le_one⟩ u hu];
    exact congrArg Subtype.val (C.cov.liftHomotopy_zero H' f' h0 ⟨u, hu⟩)

end ACov

/-! ## 32. The ends of a lift -/

/-- the dichotomy for connected sets -/
lemma low_or_high {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f : T → ℂ} (hf : ContinuousOn f s) {r₀ r : ℝ} (h0 : r₀ ≤ r)
    (hg : ∀ x ∈ s, (f x).im < r₀ ∨ r < (f x).im) :
    (∀ x ∈ s, (f x).im < r₀) ∨ ∀ x ∈ s, r < (f x).im :=
  by
  have h1 : IsPreconnected ((fun x => (f x).im) '' s) :=
    hs.image _ (continuous_im.comp_continuousOn hf)
  have h2 : Disjoint (Iio r₀) (Ioi r) :=
    disjoint_left.2 fun x hx hx' => by simp only [mem_Iio, mem_Ioi] at hx hx'; linarith
  rcases
    h1.subset_or_subset isOpen_Iio isOpen_Ioi h2
      (by rintro _ ⟨x, hx, rfl⟩; exact hg x hx) with
    h | h
  · exact .inl fun x hx => h ⟨x, hx, rfl⟩
  · exact .inr fun x hx => h ⟨x, hx, rfl⟩

namespace ACov
variable {V A B B' : Set ℂ} {G G' : ℂ → ℂ} {h h' : ℝ} (C : ACov V A B G h)
include C

/-- a lift that is low somewhere near the start stays low there -/
lemma lowS_of {γ φ : ℝ → ℂ} (hγ : OPath A γ) (L : Lf G h γ φ) {r : ℝ} (hr : r < h)
    (hf : ∀ δ > 0, ∃ u ∈ Ioo (0 : ℝ) 1, u < δ ∧ (φ u).im < r) : LowS φ := fun ε hε =>
  by
  have h0 : 0 < min ε (h / 2) := lt_min hε (by linarith [C.pos])
  obtain ⟨O, o1, o2, o3⟩ :=
    C.gap (r₀ := min ε (h / 2)) (r := max r (h / 2)) h0 (max_lt hr (by linarith [C.pos]))
  obtain ⟨δ, d1, d2⟩ := hγ.src O o1 o2
  refine ⟨δ, d1, fun u hu hd => ?_⟩
  have hsub : ∀ u ∈ Ioo (0 : ℝ) (min δ 1), u ∈ Ioo (0 : ℝ) 1 ∧ u < δ := fun u hu =>
    ⟨⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩, hu.2.trans_le (min_le_left _ _)⟩
  obtain ⟨v, v1, v2, v3⟩ := hf δ d1
  rcases
    low_or_high isPreconnected_Ioo (L.cont.mono fun u hu => (hsub u hu).1)
      ((min_le_right _ _).trans (le_max_right r (h / 2)))
      (fun u hu =>
        o3 _ (L.mem u (hsub u hu).1)
          (by rw [L.eq u (hsub u hu).1]; exact d2 u (hsub u hu).1 (hsub u hu).2)) with
    h1 | h1
  · exact (h1 u ⟨hu.1, lt_min hd hu.2⟩).trans_le (min_le_left _ _)
  · exact absurd (h1 v ⟨v1.1, lt_min v2 v1.2⟩) (not_lt.2 (v3.le.trans (le_max_left _ _)))

/-- **A lift of a proper path tends to the lower line or to the upper line at its start.** -/
theorem dichS {γ φ : ℝ → ℂ} (hγ : OPath A γ) (L : Lf G h γ φ) : LowS φ ∨ HighS h φ := by
  classical
  by_cases H : ∃ r < h, ∀ δ > 0, ∃ u ∈ Ioo (0 : ℝ) 1, u < δ ∧ (φ u).im < r
  · obtain ⟨r, h1, h2⟩ := H; exact .inl (C.lowS_of hγ L h1 h2)
  · push Not at H
    refine .inr fun r hr => ?_
    obtain ⟨δ, h1, h2⟩ := H ((r + h) / 2) (by linarith)
    exact ⟨δ, h1, fun u hu hd => by linarith [h2 u hu hd]⟩

theorem dichE {γ φ : ℝ → ℂ} (hγ : OPath A γ) (L : Lf G h γ φ) : LowE φ ∨ HighE h φ := by
  rw [← lowS_flip, ← highS_flip]; exact C.dichS hγ.flip L.flip

/-- the start of the lifts of a homotopy stays low -/
lemma htp_lowS {H Φ : ℝ × ℝ → ℂ} (hH : OHtp A H) (hc : ContinuousOn Φ (Icc 0 1 ×ˢ Ioo 0 1))
    (L : ∀ s ∈ Icc (0 : ℝ) 1, Lf G h (fun u => H (s, u)) fun u => Φ (s, u))
    (h0 : LowS fun u => Φ (0, u)) : LowS fun u => Φ (1, u) :=
  by
  refine
    C.lowS_of (hH.slice AlignM.i1) (L 1 AlignM.i1) (r := h / 2) (by linarith [C.pos])
      fun δ₀ hδ₀ => ?_
  obtain ⟨O, o1, o2, o3⟩ :=
    C.gap (r₀ := h / 2) (r := h / 2) (by linarith [C.pos]) (by linarith [C.pos])
  obtain ⟨δ, d1, d2⟩ := hH.src O o1 o2
  obtain ⟨δ', e1, e2⟩ := h0 (h / 2) (by linarith [C.pos])
  have hm : 0 < min (min δ δ') (min δ₀ 1) := by positivity
  set u := min (min δ δ') (min δ₀ 1) / 2 with hu
  have u1 : u < δ := by have := (min_le_left _ (min δ₀ 1)).trans (min_le_left δ δ'); linarith
  have u2 : u < δ' := by
    have := (min_le_left _ (min δ₀ 1)).trans (min_le_right δ δ')
    linarith
  have u3 : u < δ₀ := by
    have := (min_le_right (min δ δ') _).trans (min_le_left δ₀ 1)
    linarith
  have u4 : u ∈ Ioo (0 : ℝ) 1 := by
    have := (min_le_right (min δ δ') _).trans (min_le_right δ₀ 1)
    exact ⟨by linarith, by linarith⟩
  refine ⟨u, u4, u3, ?_⟩
  rcases
    low_or_high (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) (f := fun s => Φ (s, u))
      (hc.comp (by fun_prop) fun s hs => ⟨hs, u4⟩) le_rfl
      (fun s hs =>
        o3 _ ((L s hs).mem u u4) (by rw [(L s hs).eq u u4]; exact d2 s hs u u4 u1)) with
    h1 | h1
  · exact h1 1 AlignM.i1
  · exact absurd (h1 0 AlignM.i0) (not_lt.2 (e2 u u4 u2).le)

lemma htp_lowE {H Φ : ℝ × ℝ → ℂ} (hH : OHtp A H) (hc : ContinuousOn Φ (Icc 0 1 ×ˢ Ioo 0 1))
    (L : ∀ s ∈ Icc (0 : ℝ) 1, Lf G h (fun u => H (s, u)) fun u => Φ (s, u))
    (h0 : LowE fun u => Φ (0, u)) : LowE fun u => Φ (1, u) :=
  by
  have :=
    C.htp_lowS (Φ := fun q => Φ (q.1, 1 - q.2)) hH.flip
      (hc.comp (by fun_prop) fun q hq => ⟨hq.1, AlignM.io hq.2⟩) (fun s hs => (L s hs).flip)
      (lowS_flip.2 h0)
  exact lowS_flip.1 this

/-- **Lifts of a path that starts at the end `B`.** -/
theorem exists_low {γ : ℝ → ℂ} (hγ : OPath A γ) (hV : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ V)
    (hB : Beg γ B) : ∃ φ, Lf G h γ φ ∧ LowS φ :=
  by
  have hp := C.pos
  obtain ⟨O, o1, o2, o3⟩ := C.gap (r₀ := h / 2) (r := h / 2) (by linarith) (by linarith)
  obtain ⟨O', o1', o2', o3'⟩ := C.onto (h / 2) (by linarith)
  obtain ⟨δ, d1, d2⟩ := hγ.src O o1 o2
  obtain ⟨δ', e1, e2⟩ := hB O' o1' o2'
  have hm : 0 < min (min δ δ') 1 := by positivity
  set u := min (min δ δ') 1 / 2 with hu
  have u1 : u < δ := by have := (min_le_left (min δ δ') 1).trans (min_le_left δ δ'); linarith
  have u2 : u < δ' := by
    have := (min_le_left (min δ δ') 1).trans (min_le_right δ δ')
    linarith
  have u4 : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by have := min_le_right (min δ δ') 1; linarith⟩
  have hm' : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ V \ A := fun u hu => ⟨hV u hu, hγ.avoid u hu⟩
  obtain ⟨z, z1, z2, z3⟩ := o3' _ (e2 u u4 u2) (hm' u u4)
  obtain ⟨φ, f1, f2⟩ := C.exists_lf hγ.cont hm' u4 z1 z3
  refine ⟨φ, f1, C.lowS_of hγ f1 (r := h / 2) (by linarith) fun δ₀ hδ₀ => ?_⟩
  have hsub : ∀ v ∈ Ioc (0 : ℝ) u, v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨hv.1, hv.2.trans_lt u4.2⟩
  have hv : min δ₀ u / 2 ∈ Ioc (0 : ℝ) u :=
    ⟨by have := u4.1; positivity, by linarith [min_le_right δ₀ u, u4.1]⟩
  refine ⟨min δ₀ u / 2, hsub _ hv, ?_, ?_⟩
  · have : 0 < min δ₀ u := lt_min hδ₀ u4.1
    linarith [min_le_left δ₀ u]
  rcases
    low_or_high isPreconnected_Ioc (f1.cont.mono hsub) le_rfl
      (fun v hv =>
        o3 _ (f1.mem v (hsub v hv))
          (by rw [f1.eq v (hsub v hv)]; exact d2 v (hsub v hv) (hv.2.trans_lt u1))) with
    h1 | h1
  · exact h1 _ hv
  · exact absurd (h1 u ⟨u4.1, le_rfl⟩) (not_lt.2 (by rw [f2]; exact z2.le))

/--
**A path with a lift that is low at both ends is trivial**: it can be squeezed into every
neighborhood of the holes.
-/
theorem otriv {γ φ : ℝ → ℂ} (hBA : B ⊆ A) (L : Lf G h γ φ) (h1 : LowS φ) (h2 : LowE φ) :
    OTriv V A γ := fun O hO hA => by
  have hp := C.pos
  obtain ⟨ε, hε, h3⟩ := C.low O hO (hBA.trans hA)
  set c := min (ε / h) 1 with hc
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 := min_le_right _ _
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - c) ∧ 1 - s * (1 - c) ≤ 1 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  let Φ : ℝ × ℝ → ℂ := fun q =>
    ((φ q.2).re : ℂ) + (((1 - q.1 * (1 - c)) * (φ q.2).im : ℝ) : ℂ) * Complex.I
  have him : ∀ s u, (Φ (s, u)).im = (1 - s * (1 - c)) * (φ u).im := fun s u => by simp [Φ]
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, (Φ (s, u)).im ≤ (φ u).im :=
    fun s hs u hu => by rw [him]; nlinarith [(L.mem u hu).1, (hf s hs).2]
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, Φ (s, u) ∈ S h := fun s hs u hu =>
    ⟨by rw [him]; exact mul_pos (hf s hs).1 (L.mem u hu).1,
      (hle s hs u hu).trans_lt (L.mem u hu).2⟩
  have hφ : ContinuousOn (fun q : ℝ × ℝ => φ q.2) (Icc 0 1 ×ˢ Ioo 0 1) :=
    L.cont.comp (by fun_prop) fun q hq => hq.2
  have hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Ioo 0 1) :=
    by
    have a1 := continuous_re.comp_continuousOn hφ
    have a2 := continuous_im.comp_continuousOn hφ
    exact
      (continuous_ofReal.comp_continuousOn a1).add
        ((continuous_ofReal.comp_continuousOn
              (((by fun_prop :
                      Continuous fun q : ℝ × ℝ => 1 - q.1 * (1 - c)).continuousOn).mul
                a2)).mul
          continuousOn_const)
  refine
    ⟨fun u => G (Φ (1, u)),
      ⟨fun q => G (Φ q),
        ⟨C.cont.comp hΦ fun q hq => hS _ hq.1 _ hq.2, fun s hs u hu =>
          (C.maps (hS s hs u hu)).2, fun O' hO' hA' => ?_, fun O' hO' hA' => ?_⟩,
        fun s hs u hu => (C.maps (hS s hs u hu)).1, fun u hu => ?_, fun _ _ => rfl⟩,
      fun u hu => h3 _ (hS 1 AlignM.i1 u hu) ?_⟩
  · obtain ⟨ε', k1, k2⟩ := C.low O' hO' (hBA.trans hA')
    obtain ⟨δ, d1, d2⟩ := h1 ε' k1
    exact
      ⟨δ, d1, fun s hs u hu hd =>
        k2 _ (hS s hs u hu) ((hle s hs u hu).trans_lt (d2 u hu hd))⟩
  · obtain ⟨ε', k1, k2⟩ := C.low O' hO' (hBA.trans hA')
    obtain ⟨δ, d1, d2⟩ := h2 ε' k1
    exact
      ⟨δ, d1, fun s hs u hu hd =>
        k2 _ (hS s hs u hu) ((hle s hs u hu).trans_lt (d2 u hu hd))⟩
  · have : Φ (0, u) = φ u := by apply Complex.ext <;> simp [Φ]
    dsimp only; rw [this, L.eq u hu]
  · rw [him]
    have h4 : c * h ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_left (ε / h) 1) hp.le;
      rwa [div_mul_cancel₀ _ hp.ne'] at this
    nlinarith [(L.mem u hu).1, (L.mem u hu).2]

/--
**`I ≠ J` for a non-trivial path**: a lift that starts at the lower line `I` ends at the upper line.
-/
theorem high_of_not_triv {γ φ : ℝ → ℂ} (hBA : B ⊆ A) (hγ : OPath A γ) (hn : ¬OTriv V A γ)
    (L : Lf G h γ φ) (h1 : LowS φ) : HighE h φ :=
  (C.dichE hγ L).resolve_left fun h2 => hn (C.otriv hBA L h1 h2)

end ACov

/-! ## 33. Pairs of ideal intervals -/

/--
`Θ` changes the annular cover `G` at `B` to the annular cover `G'` at `B'`. The pair of ideal
intervals that it determines: `I`, the lower line of `S h`, and `J`, the preimage of the lower
line of `S h'`.
-/
structure Chg (G : ℂ → ℂ) (h : ℝ) (G' : ℂ → ℂ) (h' : ℝ) (Θ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Θ (S h)
  maps : MapsTo Θ (S h) (S h')
  eq : ∀ z ∈ S h, G' (Θ z) = G z

/-- **`φ` is a lift of `γ` that joins the ideal intervals `I` and `J` of `Θ`.** -/
structure Joins (G : ℂ → ℂ) (h : ℝ) (Θ : ℂ → ℂ) (γ φ : ℝ → ℂ) : Prop where
  lf : Lf G h γ φ
  low : LowS φ
  high : LowE fun u => Θ (φ u)

lemma Chg.lf {G G' Θ : ℂ → ℂ} {h h' : ℝ} (X : Chg G h G' h' Θ) {γ φ : ℝ → ℂ}
    (L : Lf G h γ φ) : Lf G' h' γ fun u => Θ (φ u) :=
  ⟨X.cont.comp L.cont L.mem, fun u hu => X.maps (L.mem u hu), fun u hu => by
    rw [X.eq _ (L.mem u hu), L.eq u hu]⟩

section Pair
variable {V A B B' : Set ℂ} {G G' : ℂ → ℂ} {h h' : ℝ} (C : ACov V A B G h) (C' : ACov V A B' G' h')
include C C'

lemma ACov.exists_chg {z w : ℂ} (hz : z ∈ S h) (hw : w ∈ S h') (he : G' w = G z) :
    ∃ Θ, Chg G h G' h' Θ ∧ Θ z = w :=
  by
  classical
  have : ContractibleSpace (S h) := (Strips.convex_S h).contractibleSpace ⟨z, hz⟩
  have : LocallyPathConnectedSpace (S h) := (isOpen_S h).locallyPathConnectedSpace
  obtain ⟨g, g1, g2, g3, g4⟩ :=
    C'.lift_sc (f := fun u : S h => G u) C.cont.domRestrict (fun u => C.maps u.property) ⟨z, hz⟩ hw
      he
  have e : ∀ u (hu : u ∈ S h), (if hu : u ∈ S h then g ⟨u, hu⟩ else 0) = g ⟨u, hu⟩ :=
    fun u hu => dite_eq_left hu
  refine
    ⟨fun u => if hu : u ∈ S h then g ⟨u, hu⟩ else 0, ⟨?_, fun u hu => ?_, fun u hu => ?_⟩,
      ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]; exact g1.congr fun u => (e u u.property).symm
  · rw [e u hu]; exact g2 _
  · rw [e u hu]; exact g3 _
  · dsimp only; rw [e z hz]; exact g4

/-- **A proper path from `B` to `B'` determines a pair `(I, J)`.** -/
theorem exists_pair {γ : ℝ → ℂ} (hγ : OPath A γ) (hV : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ V)
    (hB : Beg γ B) (hB' : Beg (flip γ) B') : ∃ Θ φ, Chg G h G' h' Θ ∧ Joins G h Θ γ φ :=
  by
  obtain ⟨φ, f1, f2⟩ := C.exists_low hγ hV hB
  obtain ⟨ψ, g1, g2⟩ := C'.exists_low hγ.flip (fun u hu => hV _ (AlignM.io hu)) hB'
  have g1' : Lf G' h' γ (flip ψ) := by have := g1.flip; rwa [AlignM.flip_flip] at this
  obtain ⟨Θ, t1, t2⟩ :=
    C.exists_chg C' (f1.mem _ AlignM.ih) (g1'.mem _ AlignM.ih)
      (by rw [g1'.eq _ AlignM.ih, f1.eq _ AlignM.ih])
  refine ⟨Θ, φ, t1, f1, f2, ?_⟩
  have h1 :=
    C'.uniq isPreconnected_Ioo (t1.lf f1).cont g1'.cont (t1.lf f1).mem g1'.mem
      (fun u hu => by rw [(t1.lf f1).eq u hu, g1'.eq u hu]) AlignM.ih t2
  exact (lowE_flip.2 g2).congr fun u hu => (h1 u hu).symm

/-- **Homotopic proper paths have lifts that join the same pair of ideal intervals.** -/
theorem pair_hom {Θ : ℂ → ℂ} (X : Chg G h G' h' Θ) {γ δ φ : ℝ → ℂ} (e : OHomV V A γ δ)
    (J : Joins G h Θ γ φ) : ∃ ψ, Joins G h Θ δ ψ :=
  by
  obtain ⟨H, h1, h2, h3, h4⟩ := e
  obtain ⟨Φ, a1, a2, a3⟩ :=
    C.lift_htp h1.cont (fun s hs u hu => ⟨h2 s hs u hu, h1.avoid s hs u hu⟩)
      (J.lf.congr (fun u hu => (h3 u hu).symm) fun _ _ => rfl)
  refine
    ⟨fun u => Φ (1, u), (a2 1 AlignM.i1).congr h4 fun _ _ => rfl,
      C.htp_lowS h1 a1 a2 (J.low.congr fun u hu => (a3 u hu).symm), ?_⟩
  exact
    C'.htp_lowE (Φ := fun q => Θ (Φ q)) h1
      (X.cont.comp a1 fun q hq => (a2 _ hq.1).mem _ hq.2) (fun s hs => X.lf (a2 s hs))
      (J.high.congr fun u hu => by rw [a3 u hu])

/--
**For a homotopy to the reversed path the lift joins `J` to `I`**: `flip ψ` is a lift of `δ`, low
at its end, and `Θ ∘ flip ψ` is low at its start.
-/
theorem pair_hom_rev {Θ : ℂ → ℂ} (X : Chg G h G' h' Θ) {γ δ φ : ℝ → ℂ}
    (e : OHomV V A γ (flip δ)) (J : Joins G h Θ γ φ) :
    ∃ ψ, Lf G h δ ψ ∧ LowE ψ ∧ LowS fun u => Θ (ψ u) :=
  by
  obtain ⟨ψ, j⟩ := pair_hom C C' X e J
  refine ⟨flip ψ, ?_, lowE_flip.2 j.low, ?_⟩
  · have := j.lf.flip; rwa [AlignM.flip_flip] at this
  · exact lowS_flip.2 j.high

end Pair
end MLC.Surf
