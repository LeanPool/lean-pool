/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Pseudo
public import LeanPool.MandelbrotLocalConnectivity.HybridCharts

/-! # The model graph, disjoint small Julia sets, and motions of paths

Three pieces of [Jas26a] (primitive copies): Appendix A.3 (Lemmas A.2, A.3 and the choice of `Θ`),
Lemma 5.1 and Lemma 7.1.

Results.
* `lemma_A_2a`, `lemma_A_2a'`, `Model.lemma_A_2b`, `T_seg`: Lemma A.2 (a), (a, second part), (b),
  (c). Regulated arcs exist and are unique (`Cont.straighten`, `Cont.unique`), and `Cont.two`
  identifies `Reg` with the paper's definition.
* `separated`: Lemma A.3, for finite sets of angles that contain with an angle all angles of rays
  with the same landing point.
* `exists_graph`: the finite set `Θ`; its conclusion is the pair of hypotheses `hΘ`, `hA3` of
  `MLC.Pseudo.faces` and `MLC.Pseudo.lemma_7_2`.
* `last_primitive`, `lemma_5_1`: Lemma 5.1. `smallCopy`: the structure `MLC.Pseudo.SmallCopy`,
  whose field `disj` is Lemma 5.1. `quarter_not_small`: `1/4` lies in no small copy.
* `lemma71 : MLC.HC.Lemma71`: Lemma 7.1, without hypotheses (from `MLC.Thurston.lemma_7_1_path`).

Hypotheses. All are ACCEPTED; none is NEW.
* `JordanFact`, `ArcFact`: plane and general topology. `Cont`: the filled Julia set of a
  hyperbolic polynomial and its Fatou components. `Model`: Böttcher coordinates, hyperbolicity.
  `StarFacts`: rays landing together.
  `MLC.Pseudo.Rays`, `MLC.Pseudo.Basin`: as in `MLC/Pseudo.lean`.
* `SmallJuliaSets`: small filled Julia sets of tuned parameters. `TuningData`, `TuningFacts`: as
  in `MLC/Tuning.lean`, `MLC/Shrink.lean`.

Differences from the paper. In the proof of Lemma A.3 the fixed point of `P^r` on the finite tree
is found directly, and the count of sectors is replaced by a pigeonhole argument on the germs at
`y` of the arcs `[y, o_i]`.
That `1/4` lies in no small copy enters `lemma_5_1` through the class `TuningData.Quarter`;
`quarter_not_small` and `quarter_notMem_of` prove it by the paper's argument from accepted facts.
The citations were recalled from the paper, the cited sources were not opened. -/

@[expose] public section

section
open Set Filter Topology Metric
namespace MLC.Prim

/-! ## 1. Arcs -/

/-- `A` is an arc in the plane from `x` to `z` (the point `x` if `x = z`). -/
def Arc (x z : ℂ) (A : Set ℂ) : Prop :=
  ∃ (γ : ℝ → ℂ) (a b : ℝ),
    a ≤ b ∧
      ContinuousOn γ (Icc a b) ∧ InjOn γ (Icc a b) ∧ γ a = x ∧ γ b = z ∧ γ '' Icc a b = A

namespace Arc
variable {x z u v w : ℂ} {A B : Set ℂ}

lemma symm (h : Arc x z A) : Arc z x A :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine
    ⟨fun t => γ (-t), -b, -a, by linarith, hc.comp (by fun_prop) hm, fun s hs t ht h => ?_,
      by simp, by simp, ?_⟩
  · have := hi (hm hs) (hm ht) h; linarith
  · ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, hm ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

lemma refl (x : ℂ) : Arc x x { x } :=
  ⟨fun _ => x, 0, 0, le_rfl, continuousOn_const, by simp, rfl, rfl, by simp⟩

lemma left_mem (h : Arc x z A) : x ∈ A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h; exact ⟨a, left_mem_Icc.2 hab, rfl⟩
lemma right_mem (h : Arc x z A) : z ∈ A := h.symm.left_mem

lemma isCompact (h : Arc x z A) : IsCompact A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h; exact isCompact_Icc.image_of_continuousOn hc

lemma isPreconnected (h : Arc x z A) : IsPreconnected A := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h; exact isPreconnected_Icc.image _ hc

lemma eq_singleton (h : Arc x x A) : A = {x} := by
  obtain ⟨γ, a, b, hab, hc, hi, h1, h2, rfl⟩ := h
  have : a = b := hi (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) (h1.trans h2.symm)
  subst this; simp [h1]

lemma of_param {γ : ℝ → ℂ} {a b s t : ℝ} (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Arc (γ s) (γ t) (γ '' Icc s t) :=
  ⟨γ, s, t, hst, hc.mono (Icc_subset_Icc hs ht), hi.mono (Icc_subset_Icc hs ht), rfl, rfl,
    rfl⟩

lemma split (h : Arc x z A) (hu : u ∈ A) :
    ∃ A₁ A₂, Arc x u A₁ ∧ Arc u z A₂ ∧ A₁ ∪ A₂ = A ∧ A₁ ∩ A₂ = { u } :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hu
  refine
    ⟨_, _, of_param hc hi le_rfl hs.1 hs.2, of_param hc hi hs.1 hs.2 le_rfl, by
      rw [← image_union, Icc_union_Icc_eq_Icc hs.1 hs.2], ?_⟩
  ext w; constructor
  · rintro ⟨⟨t, ht, rfl⟩, ⟨t', ht', h⟩⟩
    have := hi ⟨hs.1.trans ht'.1, ht'.2⟩ ⟨ht.1, ht.2.trans hs.2⟩ h
    have e : t = s := le_antisymm ht.2 (this ▸ ht'.1)
    rw [e]; rfl
  · rintro rfl; exact ⟨⟨s, right_mem_Icc.2 hs.1, rfl⟩, ⟨s, left_mem_Icc.2 hs.2, rfl⟩⟩

/-- the subarc between two points -/
lemma sub (h : Arc x z A) (hu : u ∈ A) (hv : v ∈ A) : ∃ A' ⊆ A, Arc u v A' := by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := hu
  obtain ⟨t, ht, rfl⟩ := hv
  rcases le_total s t with h | h
  · exact ⟨_, image_mono (Icc_subset_Icc hs.1 ht.2), of_param hc hi hs.1 h ht.2⟩
  · exact ⟨_, image_mono (Icc_subset_Icc ht.1 hs.2), (of_param hc hi ht.1 h hs.2).symm⟩

lemma concat (h : Arc x u A) (h' : Arc u z B) (hAB : A ∩ B = { u }) : Arc x z (A ∪ B) :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, hu, rfl⟩ := h
  obtain ⟨δ, c, d, hcd, hc', hi', hu', rfl, rfl⟩ := h'
  set σ : ℝ → ℝ := fun t => t - b + c with hσ
  have hm : MapsTo σ (Icc b (b + (d - c))) (Icc c d) := fun t ht => by
    simp only [hσ, mem_Icc] at ht ⊢; constructor <;> linarith [ht.1, ht.2]
  set g : ℝ → ℂ := fun t => if t ≤ b then γ t else δ (σ t) with hg
  have g1 : EqOn g γ (Icc a b) := fun t ht => ite_eq_left ht.2
  have g2 : EqOn g (fun t => δ (σ t)) (Icc b (b + (d - c))) := fun t ht =>
    by
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst this; simp only [hg, le_rfl, ite_true, hσ]; rw [hu, sub_self, zero_add, hu']
    · exact ite_eq_right h
  have hU : Icc a (b + (d - c)) = Icc a b ∪ Icc b (b + (d - c)) :=
    (Icc_union_Icc_eq_Icc hab (by linarith)).symm
  have i2 : g '' Icc b (b + (d - c)) = δ '' Icc c d :=
    by
    rw [g2.image_eq]
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hm ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - c + b, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [hσ]
      congr 1
      ring
  have i1 : g '' Icc a b = γ '' Icc a b := g1.image_eq
  have j2 : InjOn g (Icc b (b + (d - c))) := fun s hs t ht h =>
    by
    rw [g2 hs, g2 ht] at h
    have := hi' (hm hs) (hm ht) h
    simp only [hσ] at this; linarith
  have j1 : InjOn g (Icc a b) := fun s hs t ht h => by
    rw [g1 hs, g1 ht] at h
    exact hi hs ht h
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc b (b + (d - c)), g s = g t → s = t :=
    fun s hs t ht h =>
    by
    have h1 : g s ∈ γ '' Icc a b := i1 ▸ mem_image_of_mem g hs
    have h2 : g s ∈ δ '' Icc c d := i2 ▸ h ▸ mem_image_of_mem g ht
    have h3 : g s = u := by
      have : g s ∈ γ '' Icc a b ∩ δ '' Icc c d := ⟨h1, h2⟩
      rwa [hAB] at this
    have h4 : g b = u := (g1 (right_mem_Icc.2 hab)).trans hu
    rw [j1 hs (right_mem_Icc.2 hab) (h3.trans h4.symm),
      j2 ht (left_mem_Icc.2 (by linarith)) (h.symm.trans (h3.trans h4.symm))]
  refine
    ⟨g, a, b + (d - c), by linarith, ?_, ?_, g1 (left_mem_Icc.2 hab), ?_, by
      rw [hU, image_union, i1, i2]⟩
  · rw [hU]
    exact
      (hc.congr g1).union_of_isClosed ((hc'.comp (by fun_prop) hm).congr g2) isClosed_Icc
        isClosed_Icc
  · rw [hU]
    rintro s (hs | hs) t (ht | ht) h
    · exact j1 hs ht h
    · exact key s hs t ht h
    · exact (key t ht s hs h.symm).symm
    · exact j2 hs ht h
  · rw [g2 (right_mem_Icc.2 (by linarith))]; simp only [hσ]; congr 1; ring

/-- the first point of the arc in a closed set -/
lemma first (h : Arc x z A) (hB : IsClosed B) (hz : z ∈ B) :
    ∃ v ∈ B, ∃ A' ⊆ A, Arc x v A' ∧ A' ∩ B = { v } :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := h
  have h1 : IsClosed (Icc a b ∩ γ ⁻¹' B) := hc.preimage_isClosed_of_isClosed isClosed_Icc hB
  have h2 : IsCompact (Icc a b ∩ γ ⁻¹' B) :=
    isCompact_Icc.of_isClosed_subset h1 inter_subset_left
  obtain ⟨s, ⟨hs, hs'⟩, hmin⟩ := h2.exists_isLeast ⟨b, right_mem_Icc.2 hab, hz⟩
  refine
    ⟨γ s, hs', _, image_mono (Icc_subset_Icc le_rfl hs.2), of_param hc hi le_rfl hs.1 hs.2,
      ?_⟩
  ext w; constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    rw [le_antisymm ht.2 (hmin ⟨⟨ht.1, ht.2.trans hs.2⟩, h⟩)]; rfl
  · rintro rfl; exact ⟨⟨s, right_mem_Icc.2 hs.1, rfl⟩, hs'⟩

lemma image (h : Arc x z A) {f : ℂ → ℂ} (hf : ContinuousOn f A) (hi : InjOn f A) :
    Arc (f x) (f z) (f '' A) :=
  by
  obtain ⟨γ, a, b, hab, hc, hi', rfl, rfl, rfl⟩ := h
  exact
    ⟨f ∘ γ, a, b, hab, hf.comp hc (mapsTo_image _ _), hi.comp hi' (mapsTo_image _ _), rfl,
      rfl, image_comp _ _ _⟩

/-- the maximal subarc about `w` with no interior point on `B` -/
lemma maximal (h : Arc x z A) (hB : IsClosed B) (hx : x ∈ B) (hz : z ∈ B) (hw : w ∈ A)
    (hwB : w ∉ B) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ ∃ A' ⊆ A, Arc a b A' ∧ w ∈ A' ∧ A' ∩ B = { a, b } :=
  by
  obtain ⟨A₁, A₂, h1, h2, h3, h4⟩ := h.split hw
  obtain ⟨a, ha, A₁', k1, k2, k3⟩ := h1.symm.first hB hx
  obtain ⟨b, hb, A₂', l1, l2, l3⟩ := h2.first hB hz
  have h5 : A₁' ∩ A₂' = { w } :=
    Subset.antisymm ((inter_subset_inter k1 l1).trans h4.subset)
      (singleton_subset_iff.2 ⟨k2.left_mem, l2.left_mem⟩)
  refine
    ⟨a, ha, b, hb, fun h => ?_, A₁' ∪ A₂',
      union_subset (k1.trans (h3 ▸ subset_union_left)) (l1.trans (h3 ▸ subset_union_right)),
      k2.symm.concat l2 h5, Or.inl k2.left_mem, by rw [union_inter_distrib_right, k3, l3]; rfl⟩
  have : a ∈ A₁ ∩ A₂ := ⟨k1 k2.right_mem, l1 (h ▸ l2.right_mem)⟩
  rw [h4] at this
  exact hwB (this ▸ ha)

/-- the triangle: an arc from `x` to `z` in the union of two arcs with a common end -/
lemma triangle (h : Arc x w A) (h' : Arc w z B) : ∃ C ⊆ A ∪ B, Arc x z C :=
  by
  obtain ⟨v, hv, A', h1, h2, h3⟩ := h.first h'.isCompact.isClosed h'.left_mem
  obtain ⟨B', h4, h5⟩ := h'.sub hv h'.right_mem
  refine
    ⟨A' ∪ B', union_subset_union h1 h4,
      h2.concat h5 (Subset.antisymm ((inter_subset_inter_right _ h4).trans h3.subset) ?_)⟩
  exact singleton_subset_iff.2 ⟨h2.right_mem, h5.left_mem⟩

end Arc

/-! ## 2. Arcs in finitely many radii -/

/-- the closed ray from `0` through `e` (`{0}` if `e = 0`) -/
def ray (e : ℂ) : Set ℂ := {u | ∃ t : ℝ, 0 ≤ t ∧ u = (t : ℂ) * e}

lemma isClosed_ray (e : ℂ) : IsClosed (ray e) :=
  by
  by_cases he : e = 0
  · have : ray e = {0} := by
      ext u; constructor
      · rintro ⟨t, -, rfl⟩; simp [he]
      · rintro rfl; exact ⟨0, le_rfl, by simp⟩
    rw [this]; exact isClosed_singleton
  have : ray e = (fun u : ℂ => u / e) ⁻¹' (Complex.ofReal '' Ici 0) :=
    by
    ext u; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by field_simp⟩
    · rintro ⟨t, ht, h⟩; refine ⟨t, ht, ?_⟩; rw [h]; field_simp
  rw [this]
  exact
    ((Complex.isUniformEmbedding_ofReal.isClosedEmbedding.isClosedMap _
          isClosed_Ici)).preimage
      (by fun_prop)

lemma zero_mem_ray (e : ℂ) : (0 : ℂ) ∈ ray e := ⟨0, le_rfl, by simp⟩
lemma self_mem_ray (e : ℂ) : e ∈ ray e := ⟨1, zero_le_one, by simp⟩

lemma ray_eq {e u : ℂ} (h : u ∈ ray e) (h0 : u ≠ 0) : ray u = ray e := by
  obtain ⟨t, ht, rfl⟩ := h
  have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
  have ht' : t ≠ 0 := by exact_mod_cast ht0
  ext v; constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s * t, by positivity, by push_cast; ring⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s / t, by positivity, by push_cast; field_simp⟩

lemma eq_of_ray {e u v : ℂ} (hu : u ∈ ray e) (hv : v ∈ ray e) (h : ‖u‖ = ‖v‖) : u = v :=
  by
  obtain ⟨t, ht, rfl⟩ := hu
  obtain ⟨s, hs, rfl⟩ := hv
  by_cases he : e = 0
  · simp [he]
  have : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg hs] at h
  rw [mul_right_cancel₀ this h]

/-- A connected set in finitely many rays that misses `0` lies in one ray. -/
lemma one_ray {S : Set ℂ} (hS : IsPreconnected S) (h0 : (0 : ℂ) ∉ S) {E : Set ℂ}
    (hE : E.Finite) (h : S ⊆ ⋃ e ∈ E, ray e) {a : ℂ} (ha : a ∈ S) : S ⊆ ray a :=
  by
  have hc : ContinuousOn (fun u : ℂ => u / (‖u‖ : ℂ)) S :=
    continuousOn_id.div (by fun_prop) fun u hu => by
      simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]; exact fun h => h0 (h ▸ hu)
  have hm : ∀ u ∈ S, u / (‖u‖ : ℂ) ∈ (fun u : ℂ => u / (‖u‖ : ℂ)) '' E := fun u hu =>
    by
    obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 (h hu)
    obtain ⟨t, ht, rfl⟩ := hue
    refine ⟨e, he, ?_⟩
    have h1 : (t : ℂ) * e ≠ 0 := fun h => h0 (h ▸ hu)
    have h2 := left_ne_zero_of_mul h1
    have h3 : (‖e‖ : ℂ) ≠ 0 := by simpa using right_ne_zero_of_mul h1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, Complex.ofReal_mul]
    field_simp
  intro u hu
  · have h1 : u / (‖u‖ : ℂ) = a / (‖a‖ : ℂ) :=
      hS.constant_of_mapsTo ((hE.image _).isDiscrete) hc hm hu ha
    have hu0 : (‖u‖ : ℂ) ≠ 0 := by simpa using fun h : u = 0 => h0 (h ▸ hu)
    have ha0 : ‖a‖ ≠ 0 := by simpa using fun h : a = 0 => h0 (h ▸ ha)
    refine ⟨‖u‖ / ‖a‖, by positivity, ?_⟩
    rw [div_eq_iff hu0] at h1
    exact h1.trans (by push_cast; ring)

/-- An arc in finitely many rays lies in two of them (in the two through its ends). -/
lemma two_rays {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) {E : Set ℂ} (hE : E.Finite)
    (h : γ '' Icc a b ⊆ ⋃ e ∈ E, ray e) : γ '' Icc a b ⊆ ray (γ a) ∪ ray (γ b) :=
  by
  by_cases h0 : ∃ s ∈ Icc a b, γ s = 0
  · obtain ⟨s, hs, hs0⟩ := h0
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_trichotomy t s with hts | rfl | hts
    · left
      have hsub : Ico a s ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩
      refine
        one_ray (isPreconnected_Ico.image γ (hc.mono hsub)) ?_ hE
          ((image_mono hsub).trans h) ⟨a, ⟨le_rfl, ht.1.trans_lt hts⟩, rfl⟩
          ⟨t, ⟨ht.1, hts⟩, rfl⟩
      rintro ⟨t', h1, h2⟩; exact h1.2.ne (hi (hsub h1) hs (h2.trans hs0.symm))
    · rw [hs0]; exact Or.inl (zero_mem_ray _)
    · right
      have hsub : Ioc s b ⊆ Icc a b := fun t ht => ⟨hs.1.trans ht.1.le, ht.2⟩
      refine
        one_ray (isPreconnected_Ioc.image γ (hc.mono hsub)) ?_ hE
          ((image_mono hsub).trans h) ⟨b, ⟨hts.trans_le ht.2, le_rfl⟩, rfl⟩
          ⟨t, ⟨hts, ht.2⟩, rfl⟩
      rintro ⟨t', h1, h2⟩; exact h1.1.ne' (hi (hsub h1) hs (h2.trans hs0.symm))
  · push Not at h0
    refine
      subset_union_of_subset_left
        (one_ray (isPreconnected_Icc.image γ hc) ?_ hE h ⟨a, left_mem_Icc.2 hab, rfl⟩) _
    rintro ⟨s, hs, hs0⟩; exact h0 s hs hs0

/-- The signed distance to `0` along a ray. -/
lemma signed_cont {E : Set ℂ} (hE : E.Finite) (d : ℂ) [∀ u, Decidable (u ∈ ray d)] :
    ContinuousOn (fun u => if u ∈ ray d then ‖u‖ else -‖u‖) (⋃ e ∈ E, ray e) :=
  by
  have hsub : (⋃ e ∈ E, ray e) ⊆ ray d ∪ ⋃ e ∈ {e ∈ E | e ∉ ray d}, ray e :=
    by
    intro u hu
    obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 hu
    by_cases h : e ∈ ray d
    · left
      by_cases he0 : e = 0
      · obtain ⟨t, -, rfl⟩ := hue; rw [he0, mul_zero]; exact zero_mem_ray d
      · rw [← ray_eq h he0]; exact hue
    · exact Or.inr (mem_iUnion₂.2 ⟨e, ⟨he, h⟩, hue⟩)
  refine ContinuousOn.mono ?_ hsub
  refine
    ContinuousOn.union_of_isClosed
      (continuous_norm.continuousOn.congr fun u hu => ite_eq_left hu)
      (continuous_norm.neg.continuousOn.congr fun u hu => ?_) (isClosed_ray d)
      ((hE.subset (sep_subset _ _)).isClosed_biUnion fun e _ => isClosed_ray e)
  obtain ⟨e, he, hue⟩ := mem_iUnion₂.1 hu
  by_cases h : u ∈ ray d
  · by_cases h0 : u = 0
    · simp [h0]
    · exact absurd ((ray_eq h h0) ▸ (ray_eq hue h0).symm ▸ self_mem_ray e : e ∈ ray d) he.2
  · exact ite_eq_right h

/-- Two arcs with the same ends in finitely many rays agree. -/
lemma star_unique {a b : ℂ} {A B E : Set ℂ} (hE : E.Finite) (hA : Arc a b A) (hB : Arc a b B)
    (hAE : A ⊆ ⋃ e ∈ E, ray e) (hBE : B ⊆ ⋃ e ∈ E, ray e) : A ⊆ B := by
  classical
  intro w hw
  by_contra hwB
  have haw : a ≠ w := fun h => hwB (h ▸ hB.left_mem)
  have hbw : b ≠ w := fun h => hwB (h ▸ hB.right_mem)
  obtain ⟨d, hd, hd'⟩ : ∃ d, w ∈ ray d ∧ (w = 0 → a ∈ ray d) := by
    by_cases h : w = 0
    · exact ⟨a, h ▸ zero_mem_ray a, fun _ => self_mem_ray a⟩
    · exact ⟨w, self_mem_ray w, fun h' => absurd h' h⟩
  set g : ℂ → ℝ := fun u => if u ∈ ray d then ‖u‖ else -‖u‖ with hg
  have gc : ContinuousOn g (⋃ e ∈ E, ray e) := signed_cont hE d
  have gw : g w = ‖w‖ := ite_eq_left hd
  have gval : ∀ c : ℝ, 0 < c → ∀ u v, g u = c → g v = c → u = v := by
    intro c hc u v hu hv
    have : ∀ u, g u = c → u ∈ ray d ∧ ‖u‖ = c := fun u hu => by
      by_cases h : u ∈ ray d
      · exact ⟨h, by rw [← hu]; exact (ite_eq_left h).symm⟩
      · have : g u = -‖u‖ := ite_eq_right h
        linarith [norm_nonneg u]
    exact eq_of_ray (this u hu).1 (this v hv).1 ((this u hu).2.trans (this v hv).2.symm)
  have gne : ∀ u, u ≠ w → g u ≠ ‖w‖ := fun u hu h => by
    by_cases h0 : w = 0
    · rw [h0, norm_zero] at h
      by_cases h1 : u ∈ ray d
      · rw [hg] at h; simp only [h1, ite_true, norm_eq_zero] at h; exact hu (h.trans h0.symm)
      · rw [hg] at h; simp only [h1, ite_false, neg_eq_zero, norm_eq_zero] at h; exact hu (h.trans
          h0.symm)
    · exact hu (gval ‖w‖ (norm_pos_iff.2 h0) u w h gw)
  -- a level that `g` takes on both sides of `w`
  have key : ∀ c : ℝ, 0 < c → c ≠ ‖w‖ → (c ∈ uIcc (g a) (g w)) → (c ∈ uIcc (g w) (g b)) → False :=
      by
    intro c hc hcw h1 h2
    obtain ⟨A₁, A₂, k1, k2, k3, k4⟩ := hA.split hw
    have c1 : ContinuousOn g A₁ := gc.mono ((k3 ▸ subset_union_left).trans hAE)
    have c2 : ContinuousOn g A₂ := gc.mono ((k3 ▸ subset_union_right).trans hAE)
    obtain ⟨u, hu, hu'⟩ := (k1.isPreconnected.image g c1).ordConnected.uIcc_subset ⟨a,
        k1.left_mem, rfl⟩ ⟨w, k1.right_mem, rfl⟩ h1
    obtain ⟨v, hv, hv'⟩ := (k2.isPreconnected.image g c2).ordConnected.uIcc_subset ⟨w,
        k2.left_mem, rfl⟩ ⟨b, k2.right_mem, rfl⟩ h2
    have huv := gval c hc u v hu' hv'
    have : u ∈ A₁ ∩ A₂ := ⟨hu, huv ▸ hv⟩
    rw [k4] at this
    rw [mem_singleton_iff.1 this, gw] at hu'
    exact hcw hu'.symm
  -- `B` misses `w`
  have hBg : ¬ ‖w‖ ∈ uIcc (g a) (g b) := fun h => by
    obtain ⟨u, hu, hu'⟩ := (hB.isPreconnected.image g (gc.mono hBE)).ordConnected.uIcc_subset ⟨a,
        hB.left_mem, rfl⟩ ⟨b, hB.right_mem, rfl⟩ h
    exact gne u (fun h => hwB (h ▸ hu)) hu'
  have h1 := gne a haw; have h2 := gne b hbw
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
  · have hw0 : 0 < ‖w‖ := by
      rcases (norm_nonneg w).eq_or_lt with h | h
      · have h3 := hd' (norm_eq_zero.1 h.symm)
        have : g a = ‖a‖ := ite_eq_left h3
        linarith [norm_nonneg a]
      · exact h
    obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt hw0 (max_lt h1 h2))
    have m1 := (le_max_left _ _).trans_lt hc1
    have m2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hc1
    have m3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hc1
    exact key c m1 hc2.ne (gw ▸ mem_uIcc_of_le m2.le hc2.le) (gw ▸ mem_uIcc_of_ge m3.le hc2.le)
  · exact hBg (mem_uIcc_of_le h1.le h2.le)
  · exact hBg (mem_uIcc_of_ge h2.le h1.le)
  · obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min h1 h2)
    exact key c ((norm_nonneg w).trans_lt hc1) hc1.ne' (gw ▸ mem_uIcc_of_ge hc1.le (hc2.trans_le
        (min_le_left _ _)).le)
      (gw ▸ mem_uIcc_of_le hc1.le (hc2.trans_le (min_le_right _ _)).le)

/-- Two points of the plane are joined by a path that is a segment, or two radii: it is injective,
in the rays through the points, and inside the open disk if the
points are in the closed one. -/
lemma exists_leg {p q : ℂ} (hpq : p ≠ q) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) : ∃ l : ℝ → ℂ,
    ContinuousOn l (Icc 0 1) ∧ InjOn l (Icc 0 1) ∧ l 0 = p ∧ l 1 = q ∧
    (∀ t ∈ Icc (0 : ℝ) 1, l t ∈ ray p ∪ ray q) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖l t‖ ≤ 1)
        ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ‖l t‖ < 1 := by
  have cv : ∀ p q : ℂ, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → p ∈ ray q → p ≠ q → ∃ l : ℝ → ℂ, ContinuousOn l (Icc 0
      1) ∧ InjOn l (Icc 0 1) ∧ l 0 = p ∧ l 1 = q ∧
      (∀ t ∈ Icc (0 : ℝ) 1, l t ∈ ray p ∪ ray q) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ‖l t‖ ≤ 1)
          ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ‖l t‖ < 1 := by
    rintro p q hp hq ⟨s, hs, rfl⟩ hpq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
    have hs1 : s ≠ 1 := by rintro rfl; simp at hpq
    have hqn := norm_pos_iff.2 hq0
    have e : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) * (s * q) + t * q = (((1 - t) * s + t : ℝ) : ℂ) * q :=
        fun t => by push_cast; ring
    have hn : ‖(s : ℂ) * q‖ = s * ‖q‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * s + t := fun t ht => add_nonneg (mul_nonneg (by
        linarith [ht.2]) hs) ht.1
    have hnt : ∀ t ∈ Icc (0 : ℝ) 1, ‖(((1 - t) * s + t : ℝ) : ℂ) * q‖ = (1 - t) * (s * ‖q‖)
        + t * ‖q‖ := fun t ht => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos t ht)]; ring
    rw [hn] at hp
    refine ⟨fun t => (((1 - t) * s + t : ℝ) : ℂ) * q, by fun_prop, fun t ht t' ht' h => ?_,
        by simp, by simp, fun t ht => Or.inr ⟨_, hpos t ht, rfl⟩, fun t ht => ?_, fun t ht => ?_⟩
    · have h1 := mul_right_cancel₀ hq0 h
      have h2 : (1 - t) * s + t = (1 - t') * s + t' := by exact_mod_cast h1
      have h3 : (t - t') * (1 - s) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd (by linarith) hs1
    · simp only; rw [hnt t ht]; nlinarith [ht.1, ht.2]
    · simp only; rw [hnt t ⟨ht.1.le, ht.2.le⟩]
      rcases lt_or_gt_of_ne (show s * ‖q‖ ≠ ‖q‖ from fun h => hs1 (by field_simp at h; exact h))
          with h | h
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
  by_cases h1 : p ∈ ray q
  · exact cv p q hp hq h1 hpq
  by_cases h2 : q ∈ ray p
  · obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := cv q p hq hp h2 hpq.symm
    have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2],
        by linarith [ht.1]⟩
    exact ⟨fun t => l (1 - t), l1.comp (by fun_prop) hm, fun t ht t' ht' h => by
        have := l2 (hm ht) (hm ht') h; linarith, by simpa using l4, by simpa using l3,
      fun t ht => (l5 _ (hm ht)).symm, fun t ht => l6 _ (hm ht), fun t ht => l7 _ ⟨by linarith
          [ht.2], by linarith [ht.1]⟩⟩
  have hp0 : p ≠ 0 := fun h => h1 (h ▸ zero_mem_ray q)
  have hq0 : q ≠ 0 := fun h => h2 (h ▸ zero_mem_ray p)
  have hpn := norm_pos_iff.2 hp0; have hqn := norm_pos_iff.2 hq0
  -- `max 0 (1 - 2 t) p + max 0 (2 t - 1) q`
  have e1 : ∀ t : ℝ, t ≤ 1 / 2 → ((max 0 (1 - 2 * t) : ℝ) : ℂ) * p + ((max 0 (2 * t - 1) : ℝ) : ℂ)
      * q = ((1 - 2 * t : ℝ) : ℂ) * p := fun t ht => by
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]; simp
  have e2 : ∀ t : ℝ, 1 / 2 ≤ t → ((max 0 (1 - 2 * t) : ℝ) : ℂ) * p + ((max 0 (2 * t - 1) : ℝ) : ℂ)
      * q = ((2 * t - 1 : ℝ) : ℂ) * q := fun t ht => by
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]; simp
  have n1 : ∀ t : ℝ, t ≤ 1 / 2 → ‖((1 - 2 * t : ℝ) : ℂ) * p‖ = (1 - 2 * t) * ‖p‖ :=
      fun t ht => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ∀ t : ℝ, 1 / 2 ≤ t → ‖((2 * t - 1 : ℝ) : ℂ) * q‖ = (2 * t - 1) * ‖q‖ :=
      fun t ht => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have cross : ∀ t t' : ℝ, t ≤ 1 / 2 → 1 / 2 ≤ t' → ((1 - 2 * t : ℝ) : ℂ) * p = ((2 * t' - 1 : ℝ)
      : ℂ) * q → t = t' := fun t t' h h' heq => by
    rcases h.eq_or_lt with h3 | h3
    · subst h3
      have : ((2 * t' - 1 : ℝ) : ℂ) = 0 := by
        have h4 : ((2 * t' - 1 : ℝ) : ℂ) * q = 0 := by rw [← heq]; norm_num
        exact (mul_eq_zero.1 h4).resolve_right hq0
      have : 2 * t' - 1 = 0 := by exact_mod_cast this
      linarith
    · exfalso; refine h1 ⟨(2 * t' - 1) / (1 - 2 * t), div_nonneg (by linarith) (by linarith), ?_⟩
      have h4 : ((1 - 2 * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - 2 * t ≠ 0)
      rw [Complex.ofReal_div, div_mul_eq_mul_div, ← heq]; field_simp
  refine ⟨fun t => ((max 0 (1 - 2 * t) : ℝ) : ℂ) * p + ((max 0 (2 * t - 1) : ℝ) : ℂ) * q,
      by fun_prop, fun t ht t' ht' h => ?_, by norm_num, by norm_num, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
  · simp only at h
    rcases le_total t (1 / 2) with k | k <;> rcases le_total t' (1 / 2) with k' | k'
    · rw [e1 t k, e1 t' k'] at h
      have : 1 - 2 * t = 1 - 2 * t' := by exact_mod_cast mul_right_cancel₀ hp0 h
      linarith
    · rw [e1 t k, e2 t' k'] at h; exact cross t t' k k' h
    · rw [e2 t k, e1 t' k'] at h; exact (cross t' t k' k h.symm).symm
    · rw [e2 t k, e2 t' k'] at h
      have : 2 * t - 1 = 2 * t' - 1 := by exact_mod_cast mul_right_cancel₀ hq0 h
      linarith
  · simp only
    rcases le_total t (1 / 2) with k | k
    · rw [e1 t k]; exact Or.inl ⟨_, by linarith, rfl⟩
    · rw [e2 t k]; exact Or.inr ⟨_, by linarith, rfl⟩
  · simp only
    rcases le_total t (1 / 2) with k | k
    · rw [e1 t k, n1 t k]; nlinarith [ht.1]
    · rw [e2 t k, n2 t k]; nlinarith [ht.2]
  · simp only
    rcases le_total t (1 / 2) with k | k
    · rw [e1 t k, n1 t k]; nlinarith [ht.1]
    · rw [e2 t k, n2 t k]; nlinarith [ht.2]

end MLC.Prim
end

section
open Set Filter Topology Metric
namespace MLC.Prim

/-! ## 3. Full locally connected continua and regulated arcs -/

/--
`V` is a component of the interior of `K`. For a filled Julia set these are the bounded Fatou
components.
-/
def Comp (K V : Set ℂ) : Prop :=
  ∃ w ∈ interior K, V = connectedComponentIn (interior K) w

/--
A Jordan curve in a full compact set lies in the closure of one component of the interior: the
curve bounds a domain (Jordan curve theorem), whose points are not in the
unbounded connected set `Kᶜ`. The curve is given as two arcs with common ends. PROVED
(`PlaneRest.jordanFact`; textbook).
-/
def JordanFact : Prop :=
  ∀ K : Set ℂ,
    IsCompact K →
      IsPreconnected Kᶜ →
        ∀ x z A B,
          x ≠ z →
            Arc x z A →
              Arc x z B → A ∩ B = { x, z } → A ∪ B ⊆ K → ∃ V, Comp K V ∧ A ∪ B ⊆ closure V

/--
A connected relatively open subset `U` of a locally connected compact set is arcwise connected
(Mazurkiewicz-Moore-Menger). PROVED (`PlaneRest.arcFact`; textbook).
-/
def ArcFact : Prop :=
  ∀ K : Set ℂ,
    IsCompact K →
      LocallyConnectedSpace K →
        ∀ O : Set ℂ,
          IsOpen O →
            IsPreconnected (K ∩ O) → ∀ x ∈ K ∩ O, ∀ z ∈ K ∩ O, ∃ A ⊆ K ∩ O, Arc x z A

/--
A full locally connected continuum `K` with coordinates `φ V` on the closures of the components
`V` of its interior. The preimages under `φ V` of the radii are the internal rays of `V`.
For `K = K(P)`, `P` hyperbolic, ALL FIELDS ARE ACCEPTED, with the citations of Appendix A.3:
* `compact`, `conn`, `full`: [Mil90, 6.7, §17]; `lc`: [Mil90, Theorem 17.5];
* `null`: the diameters of the components of the interior tend to `0` [Lyu, Exercises 1.33 and
  1.34];
* `one`: each component of `K \ VBar` has closure meeting `VBar` in one point [Mil00b, Lemma 4.6];
* `cont`, `inj`, `im`, `im'`: `V` is a Jordan domain [Mil00b, Lemma 4.6], so that a Riemann map
  (here: a Böttcher coordinate of the first return, pulled back) extends to the closure
  (Carathéodory).
-/
structure Cont (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) : Prop where
  compact : IsCompact K
  conn : IsPreconnected K
  full : IsPreconnected Kᶜ
  lc : LocallyConnectedSpace K
  null : ∀ ε > 0, {V | Comp K V ∧ ε < diam V}.Finite
  one :
    ∀ V,
      Comp K V →
        ∀ w ∈ K \ closure V,
          (closure (connectedComponentIn (K \ closure V) w) ∩ closure V).Subsingleton
  cont : ∀ V, Comp K V → ContinuousOn (φ V) (closure V)
  inj : ∀ V, Comp K V → InjOn (φ V) (closure V)
  im : ∀ V, Comp K V → φ V '' closure V = closedBall 0 1
  im' : ∀ V, Comp K V → φ V '' V = ball 0 1

/--
`A ⊆ K` is regulated: it meets the closure of every component of the interior in finitely many
internal rays. For arcs this is the definition of the paper, with two internal rays: `Cont.two`.
-/
def Reg (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (A : Set ℂ) : Prop :=
  A ⊆ K ∧
    ∀ V, Comp K V → ∃ E : Set ℂ, E.Finite ∧ ∀ w ∈ A ∩ closure V, φ V w ∈ ⋃ e ∈ E, ray e

variable {K : Set ℂ} {φ : Set ℂ → ℂ → ℂ} {A B V W : Set ℂ} {x z u v w : ℂ}

lemma Reg.mono (h : Reg K φ A) (hB : B ⊆ A) : Reg K φ B :=
  ⟨hB.trans h.1, fun V hV => by
    obtain ⟨E, h1, h2⟩ := h.2 V hV
    exact ⟨E, h1, fun w hw => h2 w ⟨hB hw.1, hw.2⟩⟩⟩

lemma Reg.union (h : Reg K φ A) (h' : Reg K φ B) : Reg K φ (A ∪ B) :=
  ⟨union_subset h.1 h'.1, fun V hV => by
    obtain ⟨E, h1, h2⟩ := h.2 V hV
    obtain ⟨E', h1', h2'⟩ := h'.2 V hV
    refine ⟨E ∪ E', h1.union h1', fun w hw => ?_⟩
    rw [biUnion_union]
    exact hw.1.imp (fun h => h2 w ⟨h, hw.2⟩) fun h => h2' w ⟨h, hw.2⟩⟩

namespace Comp
lemma isOpen (h : Comp K V) : IsOpen V := by obtain ⟨w, hw, rfl⟩ := h; exact
    isOpen_interior.connectedComponentIn
lemma nonempty (h : Comp K V) : V.Nonempty := by obtain ⟨w, hw, rfl⟩ := h; exact ⟨w,
    mem_connectedComponentIn hw⟩
lemma conn (h : Comp K V) : IsPreconnected V := by obtain ⟨w, hw, rfl⟩ := h; exact
    isPreconnected_connectedComponentIn
lemma sub_int (h : Comp K V) : V ⊆ interior K := by
  obtain ⟨w, hw, rfl⟩ := h
  exact connectedComponentIn_subset _ _
lemma sub (h : Comp K V) : V ⊆ K := h.sub_int.trans interior_subset
lemma eq_comp (h : Comp K V) (hw : w ∈ V) : V = connectedComponentIn (interior K) w := by
  obtain ⟨w', hw', rfl⟩ := h; exact connectedComponentIn_eq hw
lemma absorb (h : Comp K V) {S : Set ℂ} (hS : IsPreconnected S) (hSK : S ⊆ interior K)
    (h1 : (S ∩ V).Nonempty) : S ⊆ V :=
  by
  obtain ⟨w, hw, hw'⟩ := h1
  rw [h.eq_comp hw']; exact hS.subset_connectedComponentIn hw hSK
lemma eq_of (h : Comp K V) (h' : Comp K W) (h1 : (V ∩ W).Nonempty) : V = W :=
  Subset.antisymm (h'.absorb h.conn h.sub_int h1)
    (h.absorb h'.conn h'.sub_int (inter_comm V W ▸ h1))
lemma disj (h : Comp K V) (h' : Comp K W) (h1 : V ≠ W) : Disjoint V (closure W) :=
  Disjoint.closure_right
    (disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 fun h2 => h1 (h.eq_of h' h2)))
    h.isOpen
/-- an interior point in the closure of a component lies in the component -/
lemma mem_of_int (h : Comp K V) (hw : w ∈ closure V) (hw' : w ∈ interior K) : w ∈ V := by
  have h1 : Comp K (connectedComponentIn (interior K) w) := ⟨w, hw', rfl⟩
  have h2 := mem_connectedComponentIn hw'
  rw [h.eq_of h1 ?_]
  · exact h2
  · obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 hw _ h1.isOpen h2
    exact ⟨u, hu', hu⟩
end Comp

/-- the inverse of a continuous injection of a compact set -/
lemma exists_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {S : Set X} (hS : IsCompact S) {g : X → Y} (hg : ContinuousOn g S)
    (hi : InjOn g S) : ∃ ψ : Y → X, ContinuousOn ψ (g '' S) ∧ ∀ w ∈ S, ψ (g w) = w :=
  by
  have h1 : ∀ w ∈ S, Function.invFunOn g S (g w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  refine
    ⟨Function.invFunOn g S,
      continuousOn_iff_isClosed.2 fun t ht =>
        ⟨g '' (S ∩ t),
          ((hS.inter_right ht).image_of_continuousOn (hg.mono inter_subset_left)).isClosed,
          ?_⟩,
      h1⟩
  ext w; constructor
  · rintro ⟨h2, ⟨v, hv, rfl⟩⟩
    rw [mem_preimage, h1 v hv] at h2
    exact ⟨⟨v, ⟨hv, h2⟩, rfl⟩, ⟨v, hv, rfl⟩⟩
  · rintro ⟨⟨v, hv, rfl⟩, h3⟩
    exact ⟨by rw [mem_preimage, h1 v hv.1]; exact hv.2, h3⟩

namespace Cont
variable (H : Cont K φ)
include H

lemma cl_sub (hV : Comp K V) : closure V ⊆ K := closure_minimal hV.sub H.compact.isClosed

lemma cl_inter (hV : Comp K V) (hW : Comp K W) (h : V ≠ W) :
    (closure V ∩ closure W).Subsingleton :=
  by
  obtain ⟨w, hw⟩ := hW.nonempty
  have h1 : W ⊆ K \ closure V := fun v hv =>
    ⟨hW.sub hv, fun h2 => disjoint_left.1 (hW.disj hV h.symm) hv h2⟩
  refine (H.one V hV w (h1 hw)).anti ?_
  rw [inter_comm]
  exact inter_subset_inter_left _ (closure_mono (hW.conn.subset_connectedComponentIn hw h1))

/-- An arc in `K` meets the closure of a component in a connected set. -/
lemma ordConn (hV : Comp K V) {γ : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hK : MapsTo γ (Icc a b) K) {s t r : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hs' : γ s ∈ closure V) (ht' : γ t ∈ closure V) (h1 : s ≤ r)
    (h2 : r ≤ t) : γ r ∈ closure V := by
  by_contra hr
  have m1 : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.1 (h2.trans ht.2)
  have m2 : Icc r t ⊆ Icc a b := Icc_subset_Icc (hs.1.trans h1) ht.2
  obtain ⟨s', ⟨k1, k2⟩, k3⟩ :=
    (isCompact_Icc.of_isClosed_subset
          ((hc.mono m1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure)
          inter_subset_left).exists_isGreatest
      ⟨s, left_mem_Icc.2 h1, hs'⟩
  obtain ⟨t', ⟨l1, l2⟩, l3⟩ :=
    (isCompact_Icc.of_isClosed_subset
          ((hc.mono m2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure)
          inter_subset_left).exists_isLeast
      ⟨t, right_mem_Icc.2 h2, ht'⟩
  have hsr : s' < r := lt_of_le_of_ne k1.2 fun h => hr (h ▸ k2)
  have hrt : r < t' := lt_of_le_of_ne l1.1 fun h => hr (h ▸ l2)
  have hI : Icc s' t' ⊆ Icc a b := Icc_subset_Icc (m1 k1).1 (m2 l1).2
  have h3 : γ '' Ioo s' t' ⊆ K \ closure V :=
    by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hK (hI ⟨hq.1.le, hq.2.le⟩), fun h => ?_⟩
    rcases le_total q r with h4 | h4
    · exact absurd (k3 ⟨⟨k1.1.trans hq.1.le, h4⟩, h⟩) (not_le.2 hq.1)
    · exact absurd (l3 ⟨⟨h4, hq.2.le.trans l1.2⟩, h⟩) (not_le.2 hq.2)
  have h4 : γ '' Ioo s' t' ⊆ connectedComponentIn (K \ closure V) (γ r) :=
    (isPreconnected_Ioo.image _
          (hc.mono (Ioo_subset_Icc_self.trans hI))).subset_connectedComponentIn
      ⟨r, ⟨hsr, hrt⟩, rfl⟩ h3
  have h5 : γ '' Icc s' t' ⊆ closure (connectedComponentIn (K \ closure V) (γ r)) :=
    by
    have e : closure (Ioo s' t') = Icc s' t' := closure_Ioo (hsr.trans hrt).ne
    refine Subset.trans ?_ (closure_mono h4)
    rw [← e]; exact ContinuousOn.image_closure (e ▸ hc.mono hI)
  have hst := (hsr.trans hrt).le
  have :=
    H.one V hV (γ r) (h3 ⟨r, ⟨hsr, hrt⟩, rfl⟩) ⟨h5 ⟨s', left_mem_Icc.2 hst, rfl⟩, k2⟩
      ⟨h5 ⟨t', right_mem_Icc.2 hst, rfl⟩, l2⟩
  exact (hsr.trans hrt).ne (hi (hI (left_mem_Icc.2 hst)) (hI (right_mem_Icc.2 hst)) this)

/-- the modification of an arc in one component -/
lemma modify (hV : Comp K V) {γ : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hK : MapsTo γ (Icc a b) K) :
    ∃ (S : Set ℝ) (g : ℝ → ℂ),
      IsOpen S ∧
        S ⊆ Icc a b ∧
          (∀ t ∈ S, γ t ∈ closure V ∧ g t ∈ V) ∧
            (∀ t ∉ S, g t = γ t) ∧
              ContinuousOn g (Icc a b) ∧
                (∀ t ∈ S, ∀ t' ∈ Icc a b, γ t' ∈ closure V → g t = g t' → t = t') ∧
                  ∃ E : Set ℂ,
                    E.Finite ∧
                      ∀ t ∈ Icc a b, γ t ∈ closure V → φ V (g t) ∈ ⋃ e ∈ E, ray e :=
  by
  set I := Icc a b ∩ γ ⁻¹' closure V with hI
  by_cases hsub : I.Subsingleton
  · refine
      ⟨∅, γ, isOpen_empty, empty_subset _, by simp, by simp, hc, by simp,
        (fun t => φ V (γ t)) '' I, hsub.finite.image _, fun t ht ht' => ?_⟩
    exact mem_iUnion₂.2 ⟨_, ⟨t, ⟨ht, ht'⟩, rfl⟩, self_mem_ray _⟩
  have hIc : IsCompact I :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  have hIne : I.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro h; rw [h] at hsub; exact hsub subsingleton_empty
  obtain ⟨s, hs, hs'⟩ := hIc.exists_isLeast hIne
  obtain ⟨t, ht, ht'⟩ := hIc.exists_isGreatest hIne
  have hst : s < t :=
    by
    refine lt_of_le_of_ne (hs' ht) fun h => hsub fun q hq q' hq' => ?_
    rw [le_antisymm (h ▸ ht' hq) (hs' hq), le_antisymm (h ▸ ht' hq') (hs' hq')]
  have hst' : 0 < t - s := by linarith
  have hsubI : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1.1 ht.1.2
  have hIcc : ∀ r ∈ Icc s t, γ r ∈ closure V := fun r hr =>
    H.ordConn hV hc hi hK hs.1 ht.1 hs.2 ht.2 hr.1 hr.2
  have hcl : IsCompact (closure V) :=
    H.compact.of_isClosed_subset isClosed_closure (H.cl_sub hV)
  obtain ⟨ψ, p1, p2⟩ := exists_inv hcl (H.cont V hV) (H.inj V hV)
  have hn : ∀ w ∈ closure V, ‖φ V w‖ ≤ 1 := fun w hw =>
    by
    have : φ V w ∈ closedBall (0 : ℂ) 1 := H.im V hV ▸ mem_image_of_mem _ hw
    simpa using this
  have hne : φ V (γ s) ≠ φ V (γ t) := fun h =>
    hst.ne (hi hs.1 ht.1 (H.inj V hV hs.2 ht.2 h))
  obtain ⟨l, l1, l2, l3, l4, l5, l6, l7⟩ := exists_leg hne (hn _ hs.2) (hn _ ht.2)
  set τ : ℝ → ℝ := fun r => (r - s) / (t - s) with hτ
  have hτm : MapsTo τ (Icc s t) (Icc 0 1) := fun r hr =>
    ⟨div_nonneg (by linarith [hr.1]) hst'.le, (div_le_one hst').2 (by linarith [hr.2])⟩
  have hτo : ∀ r ∈ Ioo s t, τ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨div_pos (by linarith [hr.1]) hst', (div_lt_one hst').2 (by linarith [hr.2])⟩
  have hτi : ∀ r r', τ r = τ r' → r = r' := fun r r' h => by
    simp only [hτ] at h
    field_simp at h; linarith
  have ψφ : ∀ u : ℂ, ‖u‖ ≤ 1 → ψ u ∈ closure V ∧ φ V (ψ u) = u := fun u hu =>
    by
    have : u ∈ φ V '' closure V := by rw [H.im V hV]; simpa using hu
    obtain ⟨w, hw, rfl⟩ := this
    rw [p2 w hw]; exact ⟨hw, rfl⟩
  have ψV : ∀ u : ℂ, ‖u‖ < 1 → ψ u ∈ V := fun u hu =>
    by
    have : u ∈ φ V '' V := by rw [H.im' V hV]; simpa using hu
    obtain ⟨w, hw, rfl⟩ := this
    rw [p2 w (subset_closure hw)]; exact hw
  classical
  set g : ℝ → ℂ := fun r => if r ∈ Icc s t then ψ (l (τ r)) else γ r with hg
  have g1 : ∀ r ∈ Icc s t, g r = ψ (l (τ r)) := fun r hr => ite_eq_left hr
  have g2 : ∀ r ∉ Icc s t, g r = γ r := fun r hr => ite_eq_right hr
  have gs : g s = γ s := by
    rw [g1 s (left_mem_Icc.2 hst.le)]
    simp only [hτ, sub_self, zero_div, l3]; exact p2 _ hs.2
  have gt : g t = γ t := by
    rw [g1 t (right_mem_Icc.2 hst.le)]
    simp only [hτ, div_self hst'.ne', l4]
    exact p2 _ ht.2
  have g3 : ∀ r ∉ Ioo s t, g r = γ r := fun r hr =>
    by
    by_cases h : r ∈ Icc s t
    · rcases h.1.eq_or_lt with h1 | h1
      · rw [← h1, gs]
      · rcases h.2.eq_or_lt with h2 | h2
        · rw [h2, gt]
        · exact absurd ⟨h1, h2⟩ hr
    · exact g2 r h
  have gc : ContinuousOn g (Icc s t) :=
    by
    refine ContinuousOn.congr ?_ g1
    exact
      p1.comp (l1.comp (by fun_prop) hτm) fun r hr => by
        rw [H.im V hV]
        simpa using l6 _ (hτm hr)
  refine
    ⟨Ioo s t, g, isOpen_Ioo, Ioo_subset_Icc_self.trans hsubI, fun r hr =>
      ⟨hIcc r ⟨hr.1.le, hr.2.le⟩, ?_⟩, g3, ?_, fun r hr r' hr' h1 h2 => ?_,
      {φ V (γ s), φ V (γ t)}, by simp, fun r hr hr' => ?_⟩
  · rw [g1 r ⟨hr.1.le, hr.2.le⟩]; exact ψV _ (l7 _ (hτo r hr))
  · have e : Icc a b = (Icc a s ∪ Icc t b) ∪ Icc s t :=
      by
      ext r; constructor
      · intro hr
        rcases le_total r s with h | h
        · exact Or.inl (Or.inl ⟨hr.1, h⟩)
        · rcases le_total r t with h' | h'
          · exact Or.inr ⟨h, h'⟩
          · exact Or.inl (Or.inr ⟨h', hr.2⟩)
      · rintro ((h | h) | h)
        · exact ⟨h.1, h.2.trans hs.1.2⟩
        · exact ⟨ht.1.1.trans h.1, h.2⟩
        · exact hsubI h
    have e' : Icc a s ∪ Icc t b ⊆ Icc a b := e ▸ subset_union_left
    have h3 : ContinuousOn g (Icc a s ∪ Icc t b) :=
      (hc.mono e').congr fun r hr =>
        g3 r fun h => by
          rcases hr with hr | hr
          · exact absurd hr.2 (not_le.2 h.1)
          · exact absurd hr.1 (not_le.2 h.2)
    rw [e]; exact h3.union_of_isClosed gc (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  · have hr'' : r' ∈ Icc s t := ⟨hs' ⟨hr', h1⟩, ht' ⟨hr', h1⟩⟩
    have hr3 : r ∈ Icc s t := ⟨hr.1.le, hr.2.le⟩
    rw [g1 r hr3, g1 r' hr''] at h2
    have h3 := congrArg (φ V) h2
    rw [(ψφ _ (l6 _ (hτm hr3))).2, (ψφ _ (l6 _ (hτm hr''))).2] at h3
    exact hτi _ _ (l2 (hτm hr3) (hτm hr'') h3)
  · have hr'' : r ∈ Icc s t := ⟨hs' ⟨hr, hr'⟩, ht' ⟨hr, hr'⟩⟩
    rw [g1 r hr'', (ψφ _ (l6 _ (hτm hr''))).2]
    rcases l5 _ (hτm hr'') with h | h
    · exact mem_iUnion₂.2 ⟨_, Or.inl rfl, h⟩
    · exact mem_iUnion₂.2 ⟨_, Or.inr rfl, h⟩

/--
**Existence of regulated arcs**: an arc in `K` can be replaced by a regulated arc with the same
ends, changing it only inside the components of the interior.
-/
theorem straighten (hA : Arc x z A) (hAK : A ⊆ K) :
    ∃ B, Arc x z B ∧ Reg K φ B ∧ B ⊆ A ∪ interior K :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := hA
  have hK : MapsTo γ (Icc a b) K := fun t ht => hAK ⟨t, ht, rfl⟩
  have hex := fun (V : Set ℂ) (hV : Comp K V) => H.modify hV hc hi hK
  choose! S g hSo hSI hSV hgS hgc hgi E hE hgE using hex
  have hdis : ∀ V, Comp K V → ∀ W, Comp K W → ∀ t, t ∈ S V → t ∈ S W → V = W :=
    by
    intro V hV W hW t h1 h2
    by_contra hne
    have ho : S V ∩ S W ∈ 𝓝 t := ((hSo V hV).inter (hSo W hW)).mem_nhds ⟨h1, h2⟩
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ho
    have h3 : t + ε / 2 ∈ S V ∩ S W := hb (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith)
    have :=
      H.cl_inter hV hW hne ⟨(hSV V hV t h1).1, (hSV W hW t h2).1⟩
        ⟨(hSV V hV _ h3.1).1, (hSV W hW _ h3.2).1⟩
    have := hi (hSI V hV h1) (hSI V hV h3.1) this
    linarith
  classical
  set G : ℝ → ℂ := fun t => if h : ∃ V, Comp K V ∧ t ∈ S V then g h.choose t else γ t with
    hG
  have G1 : ∀ V, Comp K V → ∀ t ∈ S V, G t = g V t := fun V hV t ht =>
    by
    have h : ∃ V, Comp K V ∧ t ∈ S V := ⟨V, hV, ht⟩
    have : h.choose = V := hdis _ h.choose_spec.1 V hV t h.choose_spec.2 ht
    simp only [hG, dite_eq_left h, this]
  have G2 : ∀ t, (¬∃ V, Comp K V ∧ t ∈ S V) → G t = γ t := fun t h => dite_eq_right h
  have hbd : ∀ V, Comp K V → Bornology.IsBounded (closure V) := fun V hV =>
    H.compact.isBounded.subset (H.cl_sub hV)
  have Gc : ContinuousOn G (Icc a b) :=
    by
    refine continuousOn_of_uniform_approx_of_continuousOn fun U hU => ?_
    obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
    have hF := H.null (ε / 2) (by positivity)
    refine
      ⟨fun t => γ t + ∑ V ∈ hF.toFinset, (g V t - γ t),
        hc.add
          (continuousOn_finsetSum _ fun V hV => (hgc V ((hF.mem_toFinset.1 hV).1)).sub hc),
        fun t ht => hU ?_⟩
    by_cases h : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h
      have h0 : ∀ W ∈ hF.toFinset, W ≠ V → g W t - γ t = 0 := fun W hW hne =>
        by
        have hW' := (hF.mem_toFinset.1 hW).1
        rw [hgS W hW' t fun h => hne (hdis W hW' V hV t h hVt), sub_self]
      rw [G1 V hV t hVt]
      beta_reduce
      by_cases hm : V ∈ hF.toFinset
      · rw [Finset.sum_eq_single_of_mem V hm h0]; simpa using hε
      · rw [Finset.sum_eq_zero fun W hW => h0 W hW fun h => hm (h ▸ hW), add_zero]
        have h1 : ¬ε / 2 < diam V := fun h => hm (hF.mem_toFinset.2 ⟨hV, h⟩)
        have h2 :=
          dist_le_diam_of_mem (hbd V hV) (subset_closure (hSV V hV t hVt).2)
            (hSV V hV t hVt).1
        rw [diam_closure] at h2
        linarith
    · beta_reduce
      rw [G2 t h, Finset.sum_eq_zero fun W hW => ?_]
      · simpa using hε
      · have hW' := (hF.mem_toFinset.1 hW).1
        rw [hgS W hW' t fun h' => h ⟨W, hW', h'⟩, sub_self]
          -- a point of a component is on `G` only at its own parameters
  have Gi' : ∀ V, Comp K V → ∀ t ∈ S V, ∀ t' ∈ Icc a b, G t = G t' → t = t' :=
    by
    intro V hV t ht t' ht' h
    rw [G1 V hV t ht] at h
    have h1 := (hSV V hV t ht).2
    by_cases h2 : ∃ W, Comp K W ∧ t' ∈ S W
    · obtain ⟨W, hW, hWt⟩ := h2
      rw [G1 W hW t' hWt] at h
      have : V = W := hV.eq_of hW ⟨g V t, h1, h ▸ (hSV W hW t' hWt).2⟩
      subst this
      exact hgi V hV t ht t' ht' (hSV V hV t' hWt).1 h
    · rw [G2 t' h2] at h
      refine hgi V hV t ht t' ht' (subset_closure (h ▸ h1)) ?_
      rw [h, hgS V hV t' fun h' => h2 ⟨V, hV, h'⟩]
  have Gends : ∀ t ∈ Icc a b, (∀ V, Comp K V → t ∉ S V) → G t = γ t := fun t _ h =>
    G2 t fun ⟨V, hV, h'⟩ => h V hV h'
  have hopen : ∀ V, Comp K V → a ∉ S V ∧ b ∉ S V := fun V hV =>
    by
    constructor
    · intro h
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((hSo V hV).mem_nhds h)
      have :=
        (hSI V hV
            (hb
              (show a - ε / 2 ∈ ball a ε by
                rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
                linarith))).1
      linarith
    · intro h
      obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhds_iff.1 ((hSo V hV).mem_nhds h)
      have :=
        (hSI V hV
            (hb'
              (show b + ε / 2 ∈ ball b ε by
                rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
                linarith))).2
      linarith
  refine
    ⟨G '' Icc a b,
      ⟨G, a, b, hab, Gc, fun t ht t' ht' h => ?_,
        Gends a (left_mem_Icc.2 hab) fun V hV => (hopen V hV).1,
        Gends b (right_mem_Icc.2 hab) fun V hV => (hopen V hV).2, rfl⟩,
      ⟨?_, fun V hV => ⟨E V, hE V hV, ?_⟩⟩, ?_⟩
  · by_cases h1 : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h1; exact Gi' V hV t hVt t' ht' h
    · by_cases h2 : ∃ V, Comp K V ∧ t' ∈ S V
      · obtain ⟨V, hV, hVt⟩ := h2; exact (Gi' V hV t' hVt t ht h.symm).symm
      · rw [G2 t h1, G2 t' h2] at h; exact hi ht ht' h
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h1; rw [G1 V hV t hVt]; exact hV.sub (hSV V hV t hVt).2
    · rw [G2 t h1]; exact hK ht
  · rintro _ ⟨⟨t, ht, rfl⟩, h⟩
    by_cases h1 : ∃ W, Comp K W ∧ t ∈ S W
    · obtain ⟨W, hW, hWt⟩ := h1
      have h2 := (hSV W hW t hWt).2
      rw [G1 W hW t hWt] at h ⊢
      have : V = W := by
        by_contra hne
        exact disjoint_left.1 (hW.disj hV (Ne.symm hne)) h2 h
      subst this
      exact hgE V hV t ht (hSV V hV t hWt).1
    · rw [G2 t h1] at h ⊢
      have := hgE V hV t ht h
      rwa [hgS V hV t fun h' => h1 ⟨V, hV, h'⟩] at this
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : ∃ V, Comp K V ∧ t ∈ S V
    · obtain ⟨V, hV, hVt⟩ := h1; rw [G1 V hV t hVt];
      exact Or.inr (hV.sub_int (hSV V hV t hVt).2)
    · rw [G2 t h1]; exact Or.inl ⟨t, ht, rfl⟩

/--
A regulated arc that ends at the center of a component meets its closure in one internal ray.
-/
lemma one' (hA : Arc x z A) (hR : Reg K φ A) (hV : Comp K V) (hz : z ∈ closure V)
    (h0 : φ V z = 0) : ∃ e : ℂ, ∀ w ∈ A ∩ closure V, φ V w ∈ ray e :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, rfl, rfl, rfl⟩ := hA
  obtain ⟨E, hE, hE'⟩ := hR.2 V hV
  have hK : MapsTo γ (Icc a b) K := fun t ht => hR.1 ⟨t, ht, rfl⟩
  set I := Icc a b ∩ γ ⁻¹' closure V with hI
  have hIc : IsCompact I :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
  have hb : b ∈ I := ⟨right_mem_Icc.2 hab, hz⟩
  obtain ⟨s, hs, hs'⟩ := hIc.exists_isLeast ⟨b, hb⟩
  have hsubI : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1.1 le_rfl
  have hIcc : ∀ r ∈ Icc s b, γ r ∈ closure V := fun r hr =>
    H.ordConn hV hc hi hK hs.1 hb.1 hs.2 hb.2 hr.1 hr.2
  have :=
    two_rays (γ := fun r => φ V (γ r)) (hs' hb) ((H.cont V hV).comp (hc.mono hsubI) hIcc)
      (fun r hr r' hr' h =>
        hi (hsubI hr) (hsubI hr') (H.inj V hV (hIcc r hr) (hIcc r' hr') h))
      hE (by rintro _ ⟨r, hr, rfl⟩; exact hE' _ ⟨⟨r, hsubI hr, rfl⟩, hIcc r hr⟩)
  refine ⟨φ V (γ s), ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, h'⟩
  rcases this ⟨r, ⟨hs' ⟨hr, h'⟩, hr.2⟩, rfl⟩ with h | h
  · exact h
  · simp only [h0] at h
    obtain ⟨t, -, h⟩ := h
    rw [h, mul_zero]; exact zero_mem_ray _

/-- **Uniqueness of regulated arcs.** -/
theorem unique (hJ : JordanFact) (hA : Arc x z A) (hB : Arc x z B) (hA' : Reg K φ A)
    (hB' : Reg K φ B) : A = B :=
  by
  have key : ∀ {A B : Set ℂ}, Arc x z A → Arc x z B → Reg K φ A → Reg K φ B → A ⊆ B :=
    by
    intro A B hA hB hA' hB' w hw
    by_contra hwB
    obtain ⟨a, ha, b, hb, hab, A₁, h1, h2, h3, h4⟩ :=
      hA.maximal hB.isCompact.isClosed hB.left_mem hB.right_mem hw hwB
    obtain ⟨B₁, h5, h6⟩ := hB.sub ha hb
    have h7 : A₁ ∩ B₁ = { a, b } :=
      Subset.antisymm ((inter_subset_inter_right _ h5).trans h4.subset)
        (by
          rintro u (rfl | rfl)
          · exact ⟨h2.left_mem, h6.left_mem⟩
          · exact ⟨h2.right_mem, h6.right_mem⟩)
    obtain ⟨V, hV, hV'⟩ :=
      hJ K H.compact H.full a b A₁ B₁ hab h2 h6 h7
        (union_subset (h1.trans hA'.1) (h5.trans hB'.1))
    have hAV := subset_union_left.trans hV'
    have hBV := subset_union_right.trans hV'
    obtain ⟨E, e1, e2⟩ := hA'.2 V hV
    obtain ⟨E', e1', e2'⟩ := hB'.2 V hV
    have h8 :=
      star_unique (e1.union e1') (h2.image ((H.cont V hV).mono hAV) ((H.inj V hV).mono hAV))
        (h6.image ((H.cont V hV).mono hBV) ((H.inj V hV).mono hBV))
        (by rintro _ ⟨u, hu, rfl⟩; rw [biUnion_union]; exact Or.inl (e2 u ⟨h1 hu, hAV hu⟩))
        (by rintro _ ⟨u, hu, rfl⟩; rw [biUnion_union]; exact Or.inr (e2' u ⟨h5 hu, hBV hu⟩))
    obtain ⟨w', h9, h10⟩ := h8 ⟨w, h3, rfl⟩
    exact hwB (H.inj V hV (hBV h9) (hAV h3) h10 ▸ h5 h9)
  exact Subset.antisymm (key hA hB hA' hB') (key hB hA hB' hA')

end Cont

open Classical in
/-- the regulated arc `[x, z]` -/
noncomputable def seg (K : Set ℂ) (φ : Set ℂ → ℂ → ℂ) (x z : ℂ) : Set ℂ :=
  if h : ∃ A, Arc x z A ∧ Reg K φ A then h.choose else ∅

namespace Cont
variable (H : Cont K φ) (hJ : JordanFact) (hAF : ArcFact)
include H hAF

lemma seg_spec (hx : x ∈ K) (hz : z ∈ K) : Arc x z (seg K φ x z) ∧ Reg K φ (seg K φ x z) :=
  by
  have h : ∃ A, Arc x z A ∧ Reg K φ A :=
    by
    obtain ⟨A, h1, h2⟩ :=
      hAF K H.compact H.lc univ isOpen_univ (by rw [inter_univ]; exact H.conn) x
        ⟨hx, trivial⟩ z ⟨hz, trivial⟩
    obtain ⟨B, h3, h4, -⟩ := H.straighten h2 (h1.trans inter_subset_left)
    exact ⟨B, h3, h4⟩
  rw [seg, dite_eq_left h]; exact h.choose_spec

lemma seg_self (hx : x ∈ K) : seg K φ x x = {x} := (H.seg_spec hAF hx hx).1.eq_singleton

include hJ

lemma seg_eq (hA : Arc x z A) (hR : Reg K φ A) : seg K φ x z = A := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF (hR.1 hA.left_mem) (hR.1 hA.right_mem)
  exact H.unique hJ h1 hA h2 hR

lemma seg_symm (hx : x ∈ K) (hz : z ∈ K) : seg K φ z x = seg K φ x z := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  exact H.seg_eq hJ hAF h1.symm h2

/-- subarcs of regulated arcs are regulated -/
lemma seg_split (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) :
    seg K φ x u ∪ seg K φ u z = seg K φ x z ∧ seg K φ x u ∩ seg K φ u z = { u } :=
  by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨A₁, A₂, k1, k2, k3, k4⟩ := h1.split hu
  rw [H.seg_eq hJ hAF k1 (h2.mono (k3 ▸ subset_union_left)),
    H.seg_eq hJ hAF k2 (h2.mono (k3 ▸ subset_union_right))]
  exact ⟨k3, k4⟩

lemma seg_sub (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (hv : v ∈ seg K φ x z) :
    seg K φ u v ⊆ seg K φ x z :=
  by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨A', h3, h4⟩ := h1.sub hu hv
  rw [H.seg_eq hJ hAF h4 (h2.mono h3)]; exact h3

lemma seg_triangle (hx : x ∈ K) (hw : w ∈ K) (hz : z ∈ K) :
    seg K φ x z ⊆ seg K φ x w ∪ seg K φ w z :=
  by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hw
  obtain ⟨h3, h4⟩ := H.seg_spec hAF hw hz
  obtain ⟨C, h5, h6⟩ := h1.triangle h3
  rw [H.seg_eq hJ hAF h6 ((h2.union h4).mono h5)]; exact h5

/-- the arcs from `x` are linearly ordered -/
lemma seg_linear (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (hv : v ∈ seg K φ x z) :
    u ∈ seg K φ x v ∨ v ∈ seg K φ x u :=
  by
  have hK : ∀ w ∈ seg K φ x z, w ∈ K := fun w hw => (H.seg_spec hAF hx hz).2.1 hw
  obtain ⟨h1, h2⟩ := H.seg_split hJ hAF hx hz hu
  obtain ⟨h3, h4⟩ := H.seg_split hJ hAF hx hz hv
  rcases h1 ▸ hv with h | h
  · exact Or.inr h
  rcases h3 ▸ hu with h' | h'
  · exact Or.inl h'
  · obtain ⟨-, h5⟩ := H.seg_split hJ hAF (hK u hu) hz h
    have : u ∈ seg K φ u v ∩ seg K φ v z :=
      ⟨(H.seg_spec hAF (hK u hu) (hK v hv)).1.left_mem, h'⟩
    rw [h5] at this
    rw [mem_singleton_iff.1 this]
    exact Or.inl (H.seg_spec hAF hx (hK v hv)).1.right_mem

/-- if `u ∈ [x, z]` and `x ∈ [u, z]` then `u = x` -/
lemma seg_antisymm (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (h : x ∈ seg K φ u z) :
    u = x := by
  have h2 := (H.seg_split hJ hAF hx hz hu).2
  have : x ∈ seg K φ x u ∩ seg K φ u z :=
    ⟨(H.seg_spec hAF hx ((H.seg_spec hAF hx hz).2.1 hu)).1.left_mem, h⟩
  rw [h2] at this; exact (mem_singleton_iff.1 this).symm

/-- an end of `[x, z]` is not inside a subarc -/
lemma seg_end (hx : x ∈ K) (hz : z ∈ K) (hu : u ∈ seg K φ x z) (hv : v ∈ seg K φ x z)
    (h : x ∈ seg K φ u v) : x = u ∨ x = v :=
  by
  have hK : ∀ w ∈ seg K φ x z, w ∈ K := fun w hw => (H.seg_spec hAF hx hz).2.1 hw
  rcases H.seg_linear hJ hAF hx hz hu hv with h1 | h1
  · exact Or.inl (H.seg_antisymm hJ hAF hx (hK v hv) h1 h).symm
  · exact
      Or.inr
        (H.seg_antisymm hJ hAF hx (hK u hu) h1
            (H.seg_symm hJ hAF (hK v hv) (hK u hu) ▸ h)).symm

/-- if the arcs from `y` to `u` and to `v` meet only at `y`, then `y ∈ [u, v]` -/
lemma seg_branch {y : ℂ} (hy : y ∈ K) (hu : u ∈ K) (hv : v ∈ K) (h : y ∉ seg K φ u v) :
    ∃ w ≠ y, w ∈ seg K φ y u ∧ w ∈ seg K φ y v :=
  by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hy hu
  obtain ⟨h3, h4⟩ := H.seg_spec hAF hy hv
  have h5 : seg K φ y u ∩ seg K φ y v = { y } :=
    Subset.antisymm (fun w hw => by by_contra hne; exact hcon w hne hw.1 hw.2)
      (singleton_subset_iff.2 ⟨h1.left_mem, h3.left_mem⟩)
  refine h ?_
  rw [H.seg_eq hJ hAF (h1.symm.concat h3 h5) (h2.union h4)]
  exact Or.inl h1.left_mem

/-- `[u, w]` is small for `u ∈ [x, z]` near `w` -/
lemma seg_small (hx : x ∈ K) (hz : z ∈ K) (hw : w ∈ seg K φ x z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ u ∈ seg K φ x z, dist u w < η → seg K φ u w ⊆ ball w δ := by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨γ, a, b, hab, hc, hi, e1, e2, e3⟩ := h1
  rw [← e3] at hw ⊢
  obtain ⟨s, hs, rfl⟩ := hw
  obtain ⟨ψ, p1, p2⟩ := exists_inv isCompact_Icc hc hi
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.continuousOn_iff.1 hc s hs δ hδ
  obtain ⟨η, hη, hη'⟩ := Metric.continuousOn_iff.1 p1 (γ s) ⟨s, hs, rfl⟩ ρ hρ
  refine ⟨η, hη, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hd
  have h3 := hη' _ ⟨t, ht, rfl⟩ hd
  rw [p2 t ht, p2 s hs] at h3
  have h4 : ∀ r ∈ uIcc t s, r ∈ Icc a b ∧ dist r s < ρ := fun r hr => by
    refine ⟨uIcc_subset_Icc ht hs hr, lt_of_le_of_lt ?_ h3⟩
    rw [uIcc_comm] at hr
    rw [dist_comm r, dist_comm t]; exact Real.dist_left_le_of_mem_uIcc hr
  have h5 : Arc (γ t) (γ s) (γ '' uIcc t s) := by
    rcases le_total t s with h | h
    · rw [uIcc_of_le h]; exact Arc.of_param hc hi ht.1 h hs.2
    · rw [uIcc_of_ge h]; exact (Arc.of_param hc hi hs.1 h ht.2).symm
  rw [H.seg_eq hJ hAF h5 (h2.mono (e3 ▸ image_mono fun r hr => (h4 r hr).1))]
  rintro _ ⟨r, hr, rfl⟩
  exact hρ' r (h4 r hr).1 (h4 r hr).2

omit hJ in
/-- `[x, z]` has points near `x` -/
lemma seg_near (hx : x ∈ K) (hz : z ∈ K) (hne : x ≠ z) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u ∈ seg K φ x z, u ≠ x ∧ dist u x < ρ :=
  by
  obtain ⟨γ, a, b, hab, hc, hi, e1, e2, e3⟩ := (H.seg_spec hAF hx hz).1
  have hab' : a < b := lt_of_le_of_ne hab fun h => hne (by rw [← e1, ← e2, h])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hc a (left_mem_Icc.2 hab) ρ hρ
  have ht : a < min b (a + δ / 2) := lt_min hab' (by linarith)
  have ht' : min b (a + δ / 2) ∈ Icc a b := ⟨ht.le, min_le_left _ _⟩
  refine
    ⟨γ (min b (a + δ / 2)), e3 ▸ ⟨_, ht', rfl⟩, fun h =>
      ht.ne' (hi ht' (left_mem_Icc.2 hab) (h.trans e1.symm)), ?_⟩
  rw [← e1]
  refine hδ' _ ht' ?_
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith [min_le_right b (a + δ / 2)]

/-- there is a last point of a closed set on `[x, z]` -/
lemma seg_last (hx : x ∈ K) (hz : z ∈ K) {C : Set ℂ} (hC : IsClosed (C ∩ seg K φ x z))
    (hv : v ∈ C ∩ seg K φ x z) :
    ∃ y ∈ C ∩ seg K φ x z,
      v ∈ seg K φ x y ∧ ∀ y' ∈ C ∩ seg K φ x z, y ∈ seg K φ x y' → y' = y :=
  by
  obtain ⟨h1, h2⟩ := H.seg_spec hAF hx hz
  obtain ⟨γ, a, b, hab, hc, hi, e1, e2, e3⟩ := h1
  have hsg : ∀ s ∈ Icc a b, seg K φ x (γ s) = γ '' Icc a s := fun s hs => by
    rw [← e1]
    exact
      H.seg_eq hJ hAF (Arc.of_param hc hi le_rfl hs.1 hs.2)
        (h2.mono (e3 ▸ image_mono (Icc_subset_Icc le_rfl hs.2)))
  have hI : IsCompact (Icc a b ∩ γ ⁻¹' (C ∩ seg K φ x z)) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hC)
      inter_subset_left
  obtain ⟨t, ht, rfl⟩ : v ∈ γ '' Icc a b := e3 ▸ hv.2
  obtain ⟨s, ⟨hs, hsC⟩, hs'⟩ := hI.exists_isGreatest ⟨t, ht, hv⟩
  refine ⟨γ s, hsC, ?_, fun y' hy' h => ?_⟩
  · rw [hsg s hs]; exact ⟨t, ⟨ht.1, hs' ⟨ht, hv⟩⟩, rfl⟩
  · obtain ⟨r, hr, rfl⟩ : y' ∈ γ '' Icc a b := e3 ▸ hy'.2
    rw [hsg r hr] at h
    obtain ⟨q, hq, hq'⟩ := h
    have : q = s := hi ⟨hq.1, hq.2.trans hr.2⟩ hs hq'
    rw [le_antisymm (hs' ⟨hr, hy'⟩) (this ▸ hq.2)]

/-- **Lemma A.2 (a)**, first statement: every arc in `K` from `x` to `z` contains `[x, z] ∩ J`. -/
theorem lemma_A_2a (hA : Arc x z A) (hAK : A ⊆ K) : seg K φ x z ∩ frontier K ⊆ A := by
  obtain ⟨B, h1, h2, h3⟩ := H.straighten hA hAK
  rintro w ⟨hw, hw'⟩
  rw [H.seg_eq hJ hAF h1 h2] at hw
  exact (h3 hw).resolve_right fun h => hw'.2 h

/--
**Lemma A.2 (a)**, second statement: a point `w ∈ J` of `[x, z] \ {x, z}` separates `x` from `z`
in `K`.
-/
theorem lemma_A_2a' (hx : x ∈ K) (hz : z ∈ K) (hw : w ∈ seg K φ x z) (hwJ : w ∈ frontier K)
    (hwx : w ≠ x) (hwz : w ≠ z) : z ∉ connectedComponentIn (K \ { w }) x :=
  by
  intro hmem
  have := H.lc
  set F : Set K := Subtype.val ⁻¹' ({ w }ᶜ : Set ℂ) with hF
  set C := connectedComponentIn F ⟨x, hx⟩ with hC
  have hFo : IsOpen F := isOpen_compl_singleton.preimage continuous_subtypeVal
  have hCo : IsOpen C := hFo.connectedComponentIn
  obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hCo
  have e : K ∩ O = Subtype.val '' C := by rw [← hOC, Subtype.image_preimage_coe]
  have hzC : (⟨z, hz⟩ : K) ∈ C :=
    by
    set D := connectedComponentIn (K \ { w }) x with hD
    have hDK : D ⊆ K \ { w } := connectedComponentIn_subset _ _
    have h1 : IsPreconnected (Subtype.val ⁻¹' D : Set K) :=
      by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hDK.trans sdiff_subset)]
      exact isPreconnected_connectedComponentIn
    have hxD : (⟨x, hx⟩ : K) ∈ (Subtype.val ⁻¹' D : Set K) :=
      mem_connectedComponentIn (show x ∈ K \ { w } from ⟨hx, hwx.symm⟩)
    have hzD : (⟨z, hz⟩ : K) ∈ (Subtype.val ⁻¹' D : Set K) := hmem
    exact h1.subset_connectedComponentIn hxD (fun u hu => (hDK hu).2) hzD
  have hpre : IsPreconnected (K ∩ O) := by
    rw [e]; exact isPreconnected_connectedComponentIn.image _ continuous_subtypeVal.continuousOn
  have hxO : x ∈ K ∩ O := by
    rw [e]
    exact ⟨⟨x, hx⟩, mem_connectedComponentIn (show (⟨x, hx⟩ : K) ∈ F from hwx.symm), rfl⟩
  have hzO : z ∈ K ∩ O := by rw [e]; exact ⟨⟨z, hz⟩, hzC, rfl⟩
  obtain ⟨A, h1, h2⟩ := hAF K H.compact H.lc O hO hpre x hxO z hzO
  have h3 := h1 (H.lemma_A_2a hJ hAF h2 (h1.trans inter_subset_left) ⟨hw, hwJ⟩)
  rw [e] at h3
  obtain ⟨u, hu, rfl⟩ := h3
  exact connectedComponentIn_subset _ _ hu rfl

end Cont
end MLC.Prim
end

section
open Set Filter Topology Metric
open MLC.Thurston (z)
namespace MLC.Prim

/-! ## 4. Dynamics on the filled Julia set -/

/-- the filled Julia set of `f_a` -/
def fill (a : ℂ) : Set ℂ := {w | Bornology.IsBounded (range fun n : ℕ => (f a)^[n] w)}

variable {a : ℂ} {p : ℕ}

lemma f_cont (a : ℂ) : Continuous (f a) := by unfold f; fun_prop
lemma fit_cont (a : ℂ) (n : ℕ) : Continuous (f a)^[n] := (f_cont a).iterate n
lemma f_neg (a w : ℂ) : f a (-w) = f a w := by unfold f; ring
lemma f_eq {u v : ℂ} (h : f a u = f a v) : u = v ∨ u = -v := by
  unfold f at h; exact sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h)
lemma f_surj (a w : ℂ) : ∃ v, f a v = w := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (w - a) (n := 2) (by norm_num)
  exact ⟨v, by unfold f; rw [hv]; ring⟩
lemma f_open (a : ℂ) : IsOpenMap (f a) := by simpa using Pseudo.isOpenMap_iter a 1

lemma fill_iff {w : ℂ} : f a w ∈ fill a ↔ w ∈ fill a :=
  by
  have e :
    (range fun n : ℕ => (f a)^[n] w) = insert w (range fun n : ℕ => (f a)^[n] (f a w)) :=
    by
    ext v; constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n + 1, rfl⟩
  change
    Bornology.IsBounded (range fun n : ℕ => (f a)^[n] (f a w)) ↔
      Bornology.IsBounded (range fun n : ℕ => (f a)^[n] w)
  rw [e, Bornology.isBounded_insert]

lemma fill_neg {w : ℂ} (h : w ∈ fill a) : -w ∈ fill a :=
  fill_iff.1 (by rw [f_neg]; exact fill_iff.2 h)

lemma fill_iter {w : ℂ} (h : w ∈ fill a) (n : ℕ) : (f a)^[n] w ∈ fill a := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact fill_iff.2 ih

lemma int_iff {w : ℂ} : f a w ∈ interior (fill a) ↔ w ∈ interior (fill a) :=
  by
  constructor
  · intro h
    exact
      mem_interior.2
        ⟨f a ⁻¹' interior (fill a), fun v hv =>
          fill_iff.1 (interior_subset (s := fill a) hv),
          isOpen_interior.preimage (f_cont a), h⟩
  · intro h
    refine
      mem_interior.2 ⟨f a '' interior (fill a), ?_, f_open a _ isOpen_interior, ⟨w, h, rfl⟩⟩
    rintro _ ⟨v, hv, rfl⟩; exact fill_iff.2 (interior_subset hv)

lemma int_iter {w : ℂ} (n : ℕ) : (f a)^[n] w ∈ interior (fill a) ↔ w ∈ interior (fill a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', int_iff, ih]

/-- `P` maps components of the interior onto components of the interior. -/
lemma Comp.image {V : Set ℂ} (hc : IsCompact (fill a)) (hV : Comp (fill a) V) :
    Comp (fill a) (f a '' V) :=
  by
  obtain ⟨w, hw⟩ := hV.nonempty
  have hwi : f a w ∈ interior (fill a) := int_iff.2 (hV.sub_int hw)
  have hWc : Comp (fill a) (connectedComponentIn (interior (fill a)) (f a w)) :=
    ⟨_, hwi, rfl⟩
  have hwW := mem_connectedComponentIn hwi
  set W := connectedComponentIn (interior (fill a)) (f a w) with hW
  have h1 : f a '' V ⊆ W :=
    hWc.absorb (hV.conn.image _ (f_cont a).continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact int_iff.2 (hV.sub_int hv)) ⟨_, ⟨w, hw, rfl⟩, hwW⟩
  have h2 : W ⊆ f a '' V :=
    by
    refine
      hWc.conn.subset_of_closure_inter_subset (f_open a _ hV.isOpen) ⟨_, hwW, ⟨w, hw, rfl⟩⟩
        ?_
    rintro v ⟨hv, hvW⟩
    have hcl : IsCompact (closure V) :=
      hc.of_isClosed_subset isClosed_closure (closure_minimal hV.sub hc.isClosed)
    have h3 : closure (f a '' V) ⊆ f a '' closure V :=
      closure_minimal (image_mono subset_closure) (hcl.image (f_cont a)).isClosed
    obtain ⟨u, hu, rfl⟩ := h3 hv
    exact ⟨u, hV.mem_of_int hu (int_iff.1 (hWc.sub_int hvW)), rfl⟩
  rw [Subset.antisymm h1 h2]; exact hWc

lemma Comp.neg {V : Set ℂ} (hV : Comp (fill a) V) : Comp (fill a) ((fun w => -w) '' V) :=
  by
  have hi : ∀ w ∈ interior (fill a), -w ∈ interior (fill a) := fun w hw =>
    int_iff.1 (by rw [f_neg]; exact int_iff.2 hw)
  obtain ⟨w, hw⟩ := hV.nonempty
  have h1 : Comp (fill a) (connectedComponentIn (interior (fill a)) (-w)) :=
    ⟨_, hi w (hV.sub_int hw), rfl⟩
  have h2 := mem_connectedComponentIn (hi w (hV.sub_int hw))
  have key :
    ∀ {V W : Set ℂ},
      Comp (fill a) V → Comp (fill a) W → ∀ w ∈ V, -w ∈ W → (fun w => -w) '' V ⊆ W :=
    fun hV hW w hw hw' =>
    hW.absorb (hV.conn.image _ continuous_neg.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact hi v (hV.sub_int hv)) ⟨_, ⟨w, hw, rfl⟩, hw'⟩
  have h3 := key hV h1 w hw h2
  have h4 := key h1 hV (-w) h2 (by simpa using hw)
  have : (fun w => -w) '' V = connectedComponentIn (interior (fill a)) (-w) :=
    Subset.antisymm h3 fun v hv => ⟨-v, h4 ⟨v, hv, rfl⟩, by simp⟩
  rw [this]; exact h1

/-- the component of the interior that contains `z_i` -/
noncomputable def U (a : ℂ) (i : ℕ) : Set ℂ := connectedComponentIn (interior (fill a)) (z a i)

/-- The structure theory of a superattracting quadratic polynomial `P = f_a`, `P^p(0) = 0`, that
Appendix A.3 cites. ALL FIELDS ARE PROVED where used (`MFacts.exists_model`).
* `cont`: see `Cont`;
* `rays`: `P` maps internal rays into internal rays (they are preimages of radii of Böttcher
  coordinates of `P^p`) [Mil90, 6.7]; `rays_neg`: so does `z ↦ -z`, as `P(-z) = P(z)`;
* `center`: the internal rays of the component of `z_i` start at `z_i`;
* `attr`: every bounded Fatou component is mapped by an iterate into the immediate basin of the
  critical cycle `O` [McM94, Theorem 3.2 and Corollary 3.7];
* `rep`: `O` is the only non-repelling cycle [McM94, Theorem 3.2 and Corollary 3.7]. -/
structure Model (a : ℂ) (p : ℕ) (φ : Set ℂ → ℂ → ℂ) : Prop where
  pos : 0 < p
  per : z a p = 0
  cont : Cont (fill a) φ
  rays : ∀ V, Comp (fill a) V → ∀ e, ∃ e', ∀ w ∈ closure V, φ V w ∈ ray e → φ (f a '' V) (f a w)
      ∈ ray e'
  rays_neg : ∀ V, Comp (fill a) V → ∀ e, ∃ e', ∀ w ∈ closure V, φ V w ∈ ray e → φ ((fun w => -w)
      '' V) (-w) ∈ ray e'
  center : ∀ i, φ (U a i) (z a i) = 0
  attr : ∀ w ∈ interior (fill a), ∃ i, Tendsto (fun n => (f a)^[n * p] w) atTop (𝓝 (z a i))
  rep : ∀ n, 0 < n → ∀ w, (f a)^[n] w = w → (∃ i, w = z a i) ∨ 1 < ‖deriv (f a)^[n] w‖

section Super
variable (hp : 0 < p) (h0 : z a p = 0)

lemma z_add (i j : ℕ) : z a (i + j) = (f a)^[i] (z a j) := Function.iterate_add_apply _ _ _ _

include h0

lemma z_per (i : ℕ) : z a (i + p) = z a i := by rw [z_add, h0]; rfl
lemma z_per_mul (i n : ℕ) : z a (i + n * p) = z a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, ← add_assoc, z_per h0, ih]
lemma z_mod (i : ℕ) : z a (i % p) = z a i := by
  conv_rhs => rw [← Nat.mod_add_div i p, mul_comm]
  exact (z_per_mul h0 _ _).symm
lemma z_fix (i : ℕ) : (f a)^[p] (z a i) = z a i := by rw [← z_add, add_comm, z_per h0]

include hp

/-- the critical cycle is superattracting -/
lemma super_attr (i : ℕ) :
    ∃ ε > 0,
      ∀ w ∈ ball (z a i) ε,
        w ∈ fill a ∧ Tendsto (fun n => (f a)^[n * p] w) atTop (𝓝 (z a i)) :=
  by
  obtain ⟨k, hk, hk'⟩ : ∃ k < p, z a (k + i) = 0 :=
    by
    refine ⟨(p - i % p) % p, Nat.mod_lt _ hp, ?_⟩
    have : ((p - i % p) % p + i) % p = 0 :=
      by
      rw [Nat.mod_add_mod, Nat.add_mod]
      have := Nat.mod_lt i hp
      rcases Nat.eq_zero_or_pos (i % p) with h | h
      · simp [h]
      · rw [Nat.mod_eq_of_lt (show p - i % p < p by omega), Nat.sub_add_cancel this.le,
          Nat.mod_self]
    rw [← z_mod h0, this]; rfl
  have hd : HasDerivAt (f a)^[p] 0 (z a i) :=
    by
    have e : (f a)^[p] = (f a)^[p - 1 - k] ∘ f a ∘ (f a)^[k] := by
      rw [← Function.iterate_succ', ← Function.iterate_add]; congr 1; omega
    have h1 : HasDerivAt (f a) 0 ((f a)^[k] (z a i)) :=
      by
      rw [← z_add, hk']
      have : HasDerivAt (fun w : ℂ => w ^ 2 + a) ((2 : ℕ) * (0 : ℂ) ^ (2 - 1)) 0 :=
        (hasDerivAt_pow 2 (0 : ℂ)).add_const a
      have e2 : f a = fun w : ℂ => w ^ 2 + a := rfl
      rw [e2]; simpa using this
    have h2 := h1.comp (z a i) (Pseudo.f_iter_diff a k (z a i)).hasDerivAt
    have h3 :=
      (Pseudo.f_iter_diff a (p - 1 - k) (f a ((f a)^[k] (z a i)))).hasDerivAt.comp (z a i)
        h2
    rw [e]; simpa using h3
  have h1 := (hasDerivAt_iff_isLittleO.1 hd).def (c := 1 / 2) (by norm_num)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ w ∈ ball (z a i) ε, ‖(f a)^[p] w - z a i‖ ≤ 1 / 2 * ‖w - z a i‖ := fun w hw =>
    by simpa [z_fix h0] using h2 w hw
  have h4 :
    ∀ w ∈ ball (z a i) ε, ∀ n, ‖(f a)^[n * p] w - z a i‖ ≤ (1 / 2) ^ n * ‖w - z a i‖ :=
    by
    intro w hw n
    induction n with
    | zero => simp
    | succ n
      ih =>
      have h5 : (f a)^[n * p] w ∈ ball (z a i) ε :=
        by
        rw [mem_ball_iff_norm] at hw ⊢
        refine lt_of_le_of_lt (ih.trans ?_) hw
        exact
          mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
      rw [show (n + 1) * p = p + n * p by ring, Function.iterate_add_apply]
      calc
        _ ≤ 1 / 2 * ‖(f a)^[n * p] w - z a i‖ := h3 _ h5
        _ ≤ 1 / 2 * ((1 / 2) ^ n * ‖w - z a i‖) := by gcongr
        _ = _ := by ring
  refine ⟨ε, hε, fun w hw => ⟨?_, ?_⟩⟩
  · have hB :
      Bornology.IsBounded (⋃ r ∈ Finset.range p, (f a)^[r] '' closedBall (z a i) ε) :=
      ((Finset.range p).finite_toSet.isCompact_biUnion fun r _ =>
          (isCompact_closedBall _ _).image (fit_cont a r)).isBounded
    refine hB.subset ?_
    rintro _ ⟨n, rfl⟩
    refine
      mem_iUnion₂.2
        ⟨n % p, Finset.mem_range.2 (Nat.mod_lt _ hp), (f a)^[(n / p) * p] w, ?_, ?_⟩
    · rw [mem_ball_iff_norm] at hw
      rw [mem_closedBall_iff_norm]
      refine ((h4 w (mem_ball_iff_norm.2 hw) _).trans ?_).trans hw.le
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    · rw [← Function.iterate_add_apply]; congr 1; rw [mul_comm]; exact Nat.mod_add_div n p
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h5 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖w - z a i‖) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
              (by norm_num)).mul_const
          ‖w - z a i‖
    exact squeeze_zero (fun _ => norm_nonneg _) (h4 w hw) h5

lemma z_int (i : ℕ) : z a i ∈ interior (fill a) := by
  obtain ⟨ε, hε, h⟩ := super_attr hp h0 i
  exact mem_interior.2 ⟨ball (z a i) ε, fun w hw => (h w hw).1, isOpen_ball, mem_ball_self hε⟩

lemma U_comp (i : ℕ) : Comp (fill a) (U a i) := ⟨_, z_int hp h0 i, rfl⟩
lemma z_mem_U (i : ℕ) : z a i ∈ U a i := mem_connectedComponentIn (z_int hp h0 i)

lemma U_image (hc : IsCompact (fill a)) (i n : ℕ) :
    (f a)^[n] '' closure (U a i) ⊆ closure (U a (n + i)) := by
  induction n with
  | zero => simp
  | succ n
    ih =>
    have h1 : f a '' U a (n + i) = U a (n + 1 + i) :=
      by
      refine
        ((U_comp hp h0 _).image hc).eq_of (U_comp hp h0 _)
          ⟨z a (n + 1 + i), ⟨z a (n + i), z_mem_U hp h0 _, ?_⟩, z_mem_U hp h0 _⟩
      rw [show n + 1 + i = (n + i) + 1 by ring];
      exact (Function.iterate_succ_apply' _ _ _).symm
    rw [Function.iterate_succ', image_comp, ← h1]
    exact (image_mono ih).trans (image_closure_subset_closure_image (f_cont a))

end Super

namespace Model
variable {φ : Set ℂ → ℂ → ℂ} (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact)
include M

lemma z_fill (i : ℕ) : z a i ∈ fill a := interior_subset (z_int M.pos M.per i)

/-- periodic points in the interior are on the critical cycle -/
lemma per_int {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : (f a)^[n] w = w)
    (hi : w ∈ interior (fill a)) : ∃ i, w = z a i :=
  by
  obtain ⟨i, h⟩ := M.attr w hi
  have h1 : Tendsto (fun k : ℕ => k * n) atTop atTop := tendsto_id.atTop_mul_const' hn
  have h2 : (fun k : ℕ => (f a)^[(k * n) * p] w) = fun _ => w :=
    by
    ext k
    rw [show k * n * p = n * (k * p) by ring, Function.iterate_mul]
    exact Function.iterate_fixed hw _
  have h3 := h.comp h1
  have h4 : Tendsto (fun _ : ℕ => w) atTop (𝓝 (z a i)) := by rw [← h2]; exact h3
  exact ⟨i, tendsto_nhds_unique tendsto_const_nhds h4⟩

/-- `P` maps regulated sets to regulated sets. -/
lemma reg_image {A : Set ℂ} (hA : Reg (fill a) φ A) : Reg (fill a) φ (f a '' A) :=
  by
  refine ⟨by rintro _ ⟨v, hv, rfl⟩; exact fill_iff.2 (hA.1 hv), fun W hW => ?_⟩
  obtain ⟨w, hw⟩ := hW.nonempty
  obtain ⟨v, rfl⟩ := f_surj a w
  have hvi := int_iff.1 (hW.sub_int hw)
  have hV : Comp (fill a) (connectedComponentIn (interior (fill a)) v) := ⟨v, hvi, rfl⟩
  have hvV := mem_connectedComponentIn hvi
  set V := connectedComponentIn (interior (fill a)) v
  have e1 : f a '' V = W := (hV.image M.cont.compact).eq_of hW ⟨_, ⟨v, hvV, rfl⟩, hw⟩
  have hV' := hV.neg
  have e2 : f a '' ((fun w => -w) '' V) = W := by
    rw [← e1, ← image_comp]
    exact image_congr fun u _ => f_neg a u
  have hcl : closure W ⊆ f a '' closure V :=
    by
    rw [← e1]
    exact
      closure_minimal (image_mono subset_closure)
        ((M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub hV)).image
            (f_cont a)).isClosed
  obtain ⟨E, hE, hE'⟩ := hA.2 V hV
  obtain ⟨F, hF, hF'⟩ := hA.2 _ hV'
  choose r hr using M.rays V hV
  choose s hs using M.rays _ hV'
  rw [e1] at hr; rw [e2] at hs
  refine ⟨r '' E ∪ s '' F, (hE.image r).union (hF.image s), ?_⟩
  rintro _ ⟨⟨u, hu, rfl⟩, huW⟩
  obtain ⟨u', hu', h⟩ := hcl huW
  rcases f_eq h with h | h
  · subst h
    obtain ⟨e, he, he'⟩ := mem_iUnion₂.1 (hE' u' ⟨hu, hu'⟩)
    exact mem_iUnion₂.2 ⟨r e, Or.inl ⟨e, he, rfl⟩, hr e u' hu' he'⟩
  · have hu2 : u ∈ closure ((fun w => -w) '' V) :=
      by
      refine image_closure_subset_closure_image continuous_neg ⟨u', hu', ?_⟩
      simp only [h, neg_neg]
    obtain ⟨e, he, he'⟩ := mem_iUnion₂.1 (hF' u ⟨hu, hu2⟩)
    exact mem_iUnion₂.2 ⟨s e, Or.inr ⟨e, he, rfl⟩, hs e u hu2 he'⟩

/-- `z ↦ -z` maps regulated sets to regulated sets. -/
lemma reg_neg {A : Set ℂ} (hA : Reg (fill a) φ A) : Reg (fill a) φ ((fun w => -w) '' A) :=
  by
  refine ⟨by rintro _ ⟨v, hv, rfl⟩; exact fill_neg (hA.1 hv), fun W hW => ?_⟩
  have hV := hW.neg
  obtain ⟨E, hE, hE'⟩ := hA.2 _ hV
  choose r hr using M.rays_neg _ hV
  have e1 : (fun w : ℂ => -w) '' ((fun w => -w) '' W) = W := by rw [← image_comp]; simp
  rw [e1] at hr
  refine ⟨r '' E, hE.image r, ?_⟩
  rintro _ ⟨⟨u, hu, rfl⟩, huW⟩
  have hu2 : u ∈ closure ((fun w => -w) '' W) :=
    image_closure_subset_closure_image continuous_neg ⟨-u, huW, by simp⟩
  obtain ⟨e, he, he'⟩ := mem_iUnion₂.1 (hE' u ⟨hu, hu2⟩)
  exact mem_iUnion₂.2 ⟨r e, ⟨e, he, rfl⟩, hr e u hu2 he'⟩

/-- the regulated arc `[x, z]` in `K(P)` -/
local notation "⟦" x ", " z "⟧ₐ" => seg (fill a) φ x z

variable {x y u v w : ℂ}

include hAF in
lemma seg_fill (hx : x ∈ fill a) (hy : y ∈ fill a) (hu : u ∈ ⟦x, y⟧ₐ) : u ∈ fill a :=
  (M.cont.seg_spec hAF hx hy).2.1 hu
include hAF in
lemma left (hx : x ∈ fill a) (hy : y ∈ fill a) : x ∈ ⟦x, y⟧ₐ :=
  (M.cont.seg_spec hAF hx hy).1.left_mem
include hAF in
lemma right (hx : x ∈ fill a) (hy : y ∈ fill a) : y ∈ ⟦x, y⟧ₐ :=
  (M.cont.seg_spec hAF hx hy).1.right_mem

include hJ hAF

/-- `[u, -u]` contains `0`, by the symmetry `z ↦ -z`. -/
lemma zero_mem_symm (hu : u ∈ fill a) : (0 : ℂ) ∈ ⟦u, -u⟧ₐ :=
  by
  obtain ⟨h1, h2⟩ := M.cont.seg_spec hAF hu (fill_neg hu)
  have h3 : (fun w => -w) '' ⟦u, -u⟧ₐ = ⟦u, -u⟧ₐ :=
    by
    have h4 : Arc (-u) u ((fun w => -w) '' ⟦u, -u⟧ₐ) := by
      simpa using h1.image continuous_neg.continuousOn neg_injective.injOn
    rw [← M.cont.seg_eq hJ hAF h4 (M.reg_neg h2), M.cont.seg_symm hJ hAF hu (fill_neg hu)]
  obtain ⟨γ, s, t, hst, hc, hi, e1, e2, e3⟩ := h1
  rw [← e3] at h3 ⊢
  obtain ⟨ψ, p1, p2⟩ := exists_inv isCompact_Icc hc hi
  have hneg : ∀ r ∈ Icc s t, -γ r ∈ γ '' Icc s t := fun r hr =>
    h3 ▸ ⟨γ r, ⟨r, hr, rfl⟩, rfl⟩
  set h : ℝ → ℝ := fun r => ψ (-γ r) - r with hh
  have hhc : ContinuousOn h (Icc s t) := (p1.comp hc.neg hneg).sub continuousOn_id
  have a1 : h s = t - s := by simp only [hh]; rw [e1, ← e2, p2 t (right_mem_Icc.2 hst)]
  have a2 : h t = s - t := by simp only [hh]; rw [e2, neg_neg, ← e1, p2 s (left_mem_Icc.2 hst)]
  obtain ⟨r, hr, hr'⟩ :=
    intermediate_value_Icc' hst hhc
      (show (0 : ℝ) ∈ Icc (h t) (h s) by rw [a1, a2]; constructor <;> linarith)
  obtain ⟨q, hq, hq'⟩ := hneg r hr
  have h5 : q = r := by simp only [hh, ← hq', p2 q hq] at hr'; linarith
  subst h5
  exact ⟨q, hq, by have := hq'; linear_combination (1 / 2 : ℂ) * this⟩

/--
**Lemma A.2 (b)**: if `0` is not an interior point of `[x, z]`, then `P` maps `[x, z]`
homeomorphically onto `[P(x), P(z)]`.
-/
theorem lemma_A_2b (hx : x ∈ fill a) (hy : y ∈ fill a)
    (h : (0 : ℂ) ∈ ⟦x, y⟧ₐ → 0 = x ∨ 0 = y) :
    InjOn (f a) ⟦x, y⟧ₐ ∧ f a '' ⟦x, y⟧ₐ = ⟦f a x, f a y⟧ₐ :=
  by
  have hK := fun u (hu : u ∈ ⟦x, y⟧ₐ) => M.seg_fill hAF hx hy hu
  have hi : InjOn (f a) ⟦x, y⟧ₐ := by
    intro u hu v hv huv
    rcases f_eq huv with h1 | h1
    · exact h1
    have hv' : v = -u := by rw [h1, neg_neg]
    subst hv'
    have h2 := M.zero_mem_symm hJ hAF (hK u hu)
    have h3 := M.cont.seg_sub hJ hAF hx hy hu hv h2
    have h4 : (0 : ℂ) = u ∨ (0 : ℂ) = -u :=
      by
      rcases h h3 with h4 | h4
      · rw [h4] at h2 ⊢; exact M.cont.seg_end hJ hAF hx hy hu hv h2
      · rw [h4] at h2 ⊢
        have e := M.cont.seg_symm hJ hAF hx hy
        exact M.cont.seg_end hJ hAF hy hx (e ▸ hu) (e ▸ hv) h2
    rcases h4 with h4 | h4
    · rw [← h4]; simp
    · have : u = 0 := by rw [← neg_neg u, ← h4, neg_zero]
      rw [this]; simp
  obtain ⟨h1, h2⟩ := M.cont.seg_spec hAF hx hy
  exact
    ⟨hi, (M.cont.seg_eq hJ hAF (h1.image (f_cont a).continuousOn hi) (M.reg_image h2)).symm⟩

end Model
end MLC.Prim
end

section
open Set Filter Topology Metric
open MLC.Thurston (z)
namespace MLC.Prim

/-! ## 5. The trees `T_k` and the periodic point (proof of Lemma A.3) -/

/--
What the relation "not separated" on the points `o_i = P^i(0)` satisfies (proved in Section 6): an
equivalence relation invariant under the shift, and a point of `O` on
an arc between two points of a class is in the class. -/
structure Classes (a : ℂ) (p : ℕ) (φ : Set ℂ → ℂ → ℂ) (Sim : ℕ → ℕ → Prop) : Prop where
  refl : ∀ i, Sim i i
  symm : ∀ i j, Sim i j → Sim j i
  trans : ∀ i j k, Sim i j → Sim j k → Sim i k
  shift : ∀ i j, Sim i j → Sim (i + 1) (j + 1)
  per : Sim p 0
  arc : ∀ i j k, Sim i j → z a k ∈ seg (fill a) φ (z a i) (z a j) → Sim k i

namespace Classes
variable {a : ℂ} {p : ℕ} {φ : Set ℂ → ℂ → ℂ} {Sim : ℕ → ℕ → Prop} (C : Classes a p φ Sim)
include C

lemma shiftn {i j : ℕ} (h : Sim i j) (n : ℕ) : Sim (i + n) (j + n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact C.shift _ _ ih

lemma add {i j : ℕ} (h : Sim i 0) (h' : Sim j 0) : Sim (i + j) 0 :=
  C.trans _ _ _ (by simpa using C.shiftn h j) h'

/-- "the class of `o_0` is `{o_j : r | j}` for a divisor `r` of `p`" -/
lemma exists_r (h : ¬∀ i < p, ∀ j < p, Sim i j → i = j) :
    ∃ r, 0 < r ∧ r < p ∧ r ∣ p ∧ ∀ i, Sim i 0 ↔ r ∣ i := by
  classical
  have h1 : ∃ k, 0 < k ∧ k < p ∧ Sim k 0 :=
    by
    push Not at h
    obtain ⟨i, hi, j, hj, hij, hne⟩ := h
    have key : ∀ i j, i < j → j < p → Sim i j → ∃ k, 0 < k ∧ k < p ∧ Sim k 0 :=
      fun i j h1 h2 h3 => by
      have := C.shiftn h3 (p - j)
      rw [Nat.add_sub_cancel' h2.le] at this
      exact ⟨i + (p - j), by omega, by omega, C.trans _ _ _ this C.per⟩
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact key i j h1 hj hij
    · exact key j i h1 hi (C.symm _ _ hij)
  have h2 : ∃ k, 0 < k ∧ Sim k 0 := by obtain ⟨k, k1, k2, k3⟩ := h1; exact ⟨k, k1, k3⟩
  obtain ⟨r0, r1⟩ := Nat.find_spec h2
  set r := Nat.find h2
  have hmul : ∀ q, Sim (r * q) 0 := fun q => by
    induction q with
    | zero => exact C.refl _
    | succ q ih => rw [mul_add, mul_one]; exact C.add ih r1
  have hdiv : ∀ i, Sim i 0 ↔ r ∣ i := by
    intro i
    constructor
    · intro hi
      by_contra hd
      have h3 : 0 < i % r := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
      have h4 : Sim (i % r) 0 :=
        by
        have := C.shiftn (C.symm _ _ (hmul (i / r))) (i % r)
        rw [zero_add, Nat.div_add_mod] at this
        exact C.trans _ _ _ this hi
      exact Nat.find_min h2 (Nat.mod_lt i r0) ⟨h3, h4⟩
    · rintro ⟨q, rfl⟩; exact hmul q
  obtain ⟨k, k1, k2, k3⟩ := h1
  exact ⟨r, r0, (Nat.find_min' h2 ⟨k1, k3⟩).trans_lt k2, (hdiv p).1 C.per, hdiv⟩

end Classes

/-! ### An arc with repelling fixed points only -/

lemma repel_near {ψ : ℂ → ℂ} (hd : Differentiable ℂ ψ) {q : ℂ} (hq : ψ q = q)
    (h : 1 < ‖deriv ψ q‖) : ∃ η > 0, ∀ w, dist w q < η → w ≠ q → dist w q < dist (ψ w) q :=
  by
  have h1 :=
    (hasDerivAt_iff_isLittleO.1 (hd q).hasDerivAt).def (c := (‖deriv ψ q‖ - 1) / 2)
      (by linarith)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun w hw hne => ?_⟩
  have h3 := h2 hw
  rw [hq, smul_eq_mul] at h3
  rw [dist_eq_norm, dist_eq_norm]
  have h4 : 0 < ‖w - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h5 := norm_sub_norm_le ((w - q) * deriv ψ q) ((w - q) * deriv ψ q - (ψ w - q))
  rw [sub_sub_cancel, norm_sub_rev ((w - q) * deriv ψ q), norm_mul] at h5
  nlinarith

/-- "The fixed points of `ψ` on `γ` … are repelling, so near each of them `ψ` moves the points of
`γ` away from it on both sides": a homeomorphism of an arc that fixes the
ends has a fixed point that is not repelling. -/
lemma no_repelling {A : Set ℂ} {y e : ℂ} (hA : Arc y e A) (hne : y ≠ e) {ψ : ℂ → ℂ}
    (hd : Differentiable ℂ ψ) (hi : InjOn ψ A) (him : ψ '' A = A)
    (h1 : ψ y = y) (h2 : ψ e = e) (hrep : ∀ q ∈ A, ψ q = q → 1 < ‖deriv ψ q‖) : False := by
  obtain ⟨γ, s, t, hst, hc, hγ, e1, e2, rfl⟩ := hA
  have hst' : s < t := lt_of_le_of_ne hst fun h => hne (by rw [← e1, ← e2, h])
  obtain ⟨τ, p1, p2⟩ := exists_inv isCompact_Icc hc hγ
  have hmem : ∀ q ∈ Icc s t, ψ (γ q) ∈ γ '' Icc s t := fun q hq => him ▸ ⟨γ q, ⟨q, hq, rfl⟩, rfl⟩
  set h : ℝ → ℝ := fun q => τ (ψ (γ q)) with hh
  have hhI : MapsTo h (Icc s t) (Icc s t) := fun q hq => by
    obtain ⟨q', hq', he⟩ := hmem q hq
    simp only [hh, ← he, p2 q' hq']; exact hq'
  have hγh : ∀ q ∈ Icc s t, γ (h q) = ψ (γ q) := fun q hq => by
    obtain ⟨q', hq', he⟩ := hmem q hq
    simp only [hh, ← he, p2 q' hq']
  have hhc : ContinuousOn h (Icc s t) := p1.comp (hd.continuous.comp_continuousOn hc) hmem
  have hhi : InjOn h (Icc s t) := fun q hq q' hq' he => hγ hq hq' (hi ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
      (by rw [← hγh q hq, ← hγh q' hq', he]))
  have hs : h s = s := by simp only [hh]; rw [e1, h1, ← e1]; exact p2 s (left_mem_Icc.2 hst)
  have ht : h t = t := by simp only [hh]; rw [e2, h2, ← e2]; exact p2 t (right_mem_Icc.2 hst)
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc hst (by rw [hs, ht]; exact hst) hhc hhi
  -- every point is fixed
  have hfix : ∀ q ∈ Icc s t, h q = q := by
    intro q hq
    by_contra hqne
    have hIt : ∀ n, h^[n] q ∈ Icc s t := fun n => by
      induction n with
      | zero => exact hq
      | succ n ih => rw [Function.iterate_succ_apply']; exact hhI ih
    obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n => h^[n] q) atTop (𝓝 l) := by
      rcases lt_or_gt_of_ne hqne with h3 | h3
      · have : Antitone fun n => h^[n] q := antitone_nat_of_succ_le fun n => by
          induction n with
          | zero => exact h3.le
          | succ n ih =>
            exact (Function.iterate_succ_apply' h (n + 1) q).le.trans ((hmono.monotoneOn (hIt _)
                (hIt _) ih).trans (Function.iterate_succ_apply' h n q).ge)
        exact ⟨_, tendsto_atTop_ciInf this ⟨s, by rintro _ ⟨n, rfl⟩; exact (hIt n).1⟩⟩
      · have : Monotone fun n => h^[n] q := monotone_nat_of_le_succ fun n => by
          induction n with
          | zero => exact h3.le
          | succ n ih =>
            exact (Function.iterate_succ_apply' h n q).le.trans ((hmono.monotoneOn (hIt _) (hIt _)
                ih).trans (Function.iterate_succ_apply' h (n + 1) q).ge)
        exact ⟨_, tendsto_atTop_ciSup this ⟨t, by rintro _ ⟨n, rfl⟩; exact (hIt n).2⟩⟩
    have hlI : l ∈ Icc s t := isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall hIt)
    have hwithin : Tendsto (fun n => h^[n] q) atTop (𝓝[Icc s t] l) := tendsto_nhdsWithin_iff.2
        ⟨hl, Eventually.of_forall hIt⟩
    have hlf : h l = l := by
      have h3 := (hhc l hlI).tendsto.comp hwithin
      have h4 : Tendsto (fun n => h^[n + 1] q) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique h3 (h4.congr fun n => Function.iterate_succ_apply' _ _ _)
    have hne' : ∀ n, h^[n] q ≠ l := fun n => by
      induction n with
      | zero => exact fun h3 => hqne (by rw [show q = l from h3]; exact hlf)
      | succ n ih => rw [Function.iterate_succ_apply']; exact fun h3 => ih (hhi (hIt n)
          hlI (h3.trans hlf.symm))
    have hψl : ψ (γ l) = γ l := by rw [← hγh l hlI, hlf]
    obtain ⟨η, hη, h5⟩ := repel_near hd hψl (hrep _ ⟨l, hlI, rfl⟩ hψl)
    have h6 : Tendsto (fun n => γ (h^[n] q)) atTop (𝓝 (γ l)) := (hc l hlI).tendsto.comp hwithin
    obtain ⟨n₀, h7⟩ := Metric.tendsto_atTop.1 h6 η hη
    have hpos : 0 < dist (γ (h^[n₀] q)) (γ l) := dist_pos.2 fun h8 => hne' n₀ (hγ (hIt _) hlI h8)
    have h8 : ∀ k, dist (γ (h^[n₀] q)) (γ l) ≤ dist (γ (h^[n₀ + k] q)) (γ l) := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine ih.trans ?_
        rw [← add_assoc, Function.iterate_succ_apply', hγh _ (hIt _)]
        exact (h5 _ (h7 _ (by omega)) fun h9 => hne' _ (hγ (hIt _) hlI h9)).le
    obtain ⟨n₁, h9⟩ := Metric.tendsto_atTop.1 h6 _ hpos
    exact absurd (h9 (n₀ + n₁) (by omega)) (not_lt.2 (h8 n₁))
  -- but the fixed points are isolated
  obtain ⟨η, hη, h5⟩ := repel_near hd h1 (hrep y ⟨s, left_mem_Icc.2 hst, e1⟩ h1)
  obtain ⟨δ, hδ, h6⟩ := Metric.continuousOn_iff.1 hc s (left_mem_Icc.2 hst) η hη
  have hq : min t (s + δ / 2) ∈ Icc s t := ⟨(lt_min hst' (by linarith)).le, min_le_left _ _⟩
  have hq' : s < min t (s + δ / 2) := lt_min hst' (by linarith)
  have h7 := h6 _ hq (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right t (s
      + δ / 2)])
  rw [e1] at h7
  have h8 := h5 _ h7 fun h8 => hq'.ne' (hγ hq (left_mem_Icc.2 hst) (h8.trans e1.symm))
  rw [← hγh _ hq, hfix _ hq] at h8
  exact lt_irrefl _ h8

section Core
variable {a : ℂ} {p : ℕ} {φ : Set ℂ → ℂ → ℂ} {Sim : ℕ → ℕ → Prop} (M : Model a p φ)
  (hJ : JordanFact) (hAF : ArcFact) (C : Classes a p φ Sim)

local notation "⟦" x ", " z "⟧ₐ" => seg (fill a) φ x z

/-- the tree `T_k`, the union of the arcs between the points of the class of `o_k` -/
def T (a : ℂ) (φ : Set ℂ → ℂ → ℂ) (Sim : ℕ → ℕ → Prop) (k : ℕ) : Set ℂ :=
  {w | ∃ i j, Sim i k ∧ Sim j k ∧ w ∈ seg (fill a) φ (z a i) (z a j)}

local notation "𝒯" => T a φ Sim

include M hAF in
lemma T_fill {k : ℕ} {w : ℂ} (h : w ∈ 𝒯 k) : w ∈ fill a := by
  obtain ⟨i, j, -, -, h⟩ := h; exact M.seg_fill hAF (M.z_fill i) (M.z_fill j) h

include M hAF in
lemma z_mem_T {i k : ℕ} (h : Sim i k) : z a i ∈ 𝒯 k :=
  ⟨i, i, h, h, M.left hAF (M.z_fill i) (M.z_fill i)⟩

include M hJ hAF

/-- **Lemma A.2 (c)** in the form used: `T_k` contains the arc between any two of its points. -/
lemma T_seg {k : ℕ} {u v : ℂ} (hu : u ∈ 𝒯 k) (hv : v ∈ 𝒯 k) : ⟦u, v⟧ₐ ⊆ 𝒯 k := by
  have hu' := T_fill M hAF hu; have hv' := T_fill M hAF hv
  obtain ⟨i, j, h1, h2, h3⟩ := hu
  obtain ⟨i', j', h1', h2', h3'⟩ := hv
  have zi := M.z_fill i; have zj := M.z_fill j; have zi' := M.z_fill i'; have zj' := M.z_fill j'
  intro w hw
  rcases M.cont.seg_triangle hJ hAF hu' zi hv' hw with h | h
  · exact ⟨i, j, h1, h2, M.cont.seg_sub hJ hAF zi zj h3 (M.left hAF zi zj) h⟩
  rcases M.cont.seg_triangle hJ hAF zi zi' hv' h with h | h
  · exact ⟨i, i', h1, h1', h⟩
  · exact ⟨i', j', h1', h2', M.cont.seg_sub hJ hAF zi' zj' (M.left hAF zi' zj') h3' h⟩

include C

omit M hJ hAF in
lemma T_z {i k : ℕ} (h : z a i ∈ 𝒯 k) : Sim i k := by
  obtain ⟨j, j', h1, h2, h3⟩ := h
  exact C.trans _ _ _ (C.arc j j' i (C.trans _ _ _ h1 (C.symm _ _ h2)) h3) h1

/-- "after splitting at `0` the arcs of `T_0` through `0`, we get `P(T_k) ⊂ T_{k+1}`" -/
lemma T_step {k : ℕ} {w : ℂ} (h : w ∈ 𝒯 k) : f a w ∈ 𝒯 (k + 1) :=
  by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  have zi := M.z_fill i; have zj := M.z_fill j
  have hz : ∀ i, f a (z a i) = z a (i + 1) := fun i =>
    (Function.iterate_succ_apply' _ _ _).symm
  have key :
    ∀ i j,
      Sim i k →
        Sim j k →
          ((0 : ℂ) ∈ ⟦z a i, z a j⟧ₐ → 0 = z a i ∨ 0 = z a j) →
            w ∈ ⟦z a i, z a j⟧ₐ → f a w ∈ 𝒯 (k + 1) :=
    fun i j h1 h2 h0 h3 =>
    by
    refine ⟨i + 1, j + 1, C.shift _ _ h1, C.shift _ _ h2, ?_⟩
    rw [← hz, ← hz, ← (M.lemma_A_2b hJ hAF (M.z_fill i) (M.z_fill j) h0).2]
    exact ⟨w, h3, rfl⟩
  by_cases h0 : (0 : ℂ) ∈ ⟦z a i, z a j⟧ₐ
  · have h4 : Sim 0 k := T_z C (i := 0) ⟨i, j, h1, h2, h0⟩
    have h5 := (M.cont.seg_split hJ hAF zi zj h0).1
    rcases h5 ▸ h3 with h | h
    · refine key i 0 h1 h4 (fun h' => Or.inr rfl) h
    · refine key 0 j h4 h2 (fun h' => Or.inl rfl) h
  · exact key i j h1 h2 (fun h => absurd h h0) h3

variable {r : ℕ} (hr : 0 < r) (hrp : r < p) (hdvd : r ∣ p) (hS : ∀ i, Sim i 0 ↔ r ∣ i)
include hr hS

omit M hJ hAF hr in
lemma T_zero {k : ℕ} (h0 : 0 < k) (hk : k < r) : (0 : ℂ) ∉ 𝒯 k := fun h =>
  absurd (Nat.le_of_dvd h0 ((hS k).1 (C.symm _ _ (T_z C (i := 0) h)))) (not_le.2 hk)

omit hr in
/-- `P^r` maps the arcs of `T_0` without `0` inside homeomorphically to arcs of `T_0` -/
lemma F_seg {u v : ℂ} (hu : u ∈ 𝒯 0) (hv : v ∈ 𝒯 0)
    (h : (0 : ℂ) ∈ ⟦u, v⟧ₐ → 0 = u ∨ 0 = v) :
    InjOn (f a)^[r] ⟦u, v⟧ₐ ∧ (f a)^[r] '' ⟦u, v⟧ₐ = ⟦(f a)^[r] u, (f a)^[r] v⟧ₐ :=
  by
  have key :
    ∀ k ≤ r,
      InjOn (f a)^[k] ⟦u, v⟧ₐ ∧
        (f a)^[k] '' ⟦u, v⟧ₐ = ⟦(f a)^[k] u, (f a)^[k] v⟧ₐ ∧
          (f a)^[k] u ∈ 𝒯 k ∧ (f a)^[k] v ∈ 𝒯 k :=
    by
    intro k hk
    induction k with
    | zero => exact ⟨injOn_id _, by simp, hu, hv⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      have h5 : (0 : ℂ) ∈ ⟦(f a)^[k] u, (f a)^[k] v⟧ₐ → 0 = (f a)^[k] u ∨ 0 = (f a)^[k] v :=
        by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact h
        · exact fun h => absurd (T_seg M hJ hAF h3 h4 h) (T_zero C hS hk0 hk)
      obtain ⟨h6, h7⟩ := M.lemma_A_2b hJ hAF (T_fill M hAF h3) (T_fill M hAF h4) h5
      rw [Function.iterate_succ', image_comp, h2, h7]
      exact
        ⟨h6.comp h1 (mapsTo_iff_image_subset.2 h2.subset), rfl, T_step M hJ hAF C h3,
          T_step M hJ hAF C h4⟩
  exact ⟨(key r le_rfl).1, (key r le_rfl).2.1⟩

omit hr in
lemma F_T {w : ℂ} (h : w ∈ 𝒯 0) : (f a)^[r] w ∈ 𝒯 0 := by
  have h1 : ∀ k, (f a)^[k] w ∈ 𝒯 k := fun k => by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact T_step M hJ hAF C ih
  obtain ⟨i, j, h2, h3, h4⟩ := h1 r
  have h5 : Sim r 0 := (hS r).2 dvd_rfl
  exact ⟨i, j, C.trans _ _ _ h2 h5, C.trans _ _ _ h3 h5, h4⟩

omit hJ hr hS in
lemma zero_T : (0 : ℂ) ∈ 𝒯 0 := z_mem_T M hAF (i := 0) (C.refl 0)

omit C hr in
/-- `T_0` is the union of the arcs from `0` to the finitely many points of its class -/
lemma T_cover (hdvd : r ∣ p) {w : ℂ} (h : w ∈ 𝒯 0) : ∃ t < p / r, w ∈ ⟦0, z a (r * t)⟧ₐ :=
  by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  have key : ∀ i, Sim i 0 → w ∈ ⟦0, z a i⟧ₐ → ∃ t < p / r, w ∈ ⟦0, z a (r * t)⟧ₐ :=
    fun i hi hw =>
    by
    obtain ⟨t, ht⟩ : r ∣ i % p := (Nat.dvd_mod_iff hdvd).2 ((hS i).1 hi)
    refine ⟨t, ?_, by rw [← ht, z_mod M.per]; exact hw⟩
    have := Nat.mod_lt i M.pos
    rw [ht] at this
    exact (Nat.lt_div_iff_mul_lt' hdvd _).2 this
  rcases M.cont.seg_triangle hJ hAF (M.z_fill i) h0 (M.z_fill j) h3 with h | h
  · exact key i h1 (M.cont.seg_symm hJ hAF (M.z_fill i) h0 ▸ h)
  · exact key j h2 h

omit hr in
/-- moving on towards the image -/
lemma F_move {x : ℂ} (hx : x ∈ 𝒯 0) (hS' : x ∈ ⟦0, (f a)^[r] x⟧ₐ) (hne : (f a)^[r] x ≠ x) :
    ∃ x' ∈ 𝒯 0, x' ∈ ⟦0, (f a)^[r] x'⟧ₐ ∧ x' ≠ x ∧ x ∈ ⟦0, x'⟧ₐ :=
  by
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  set F := (f a)^[r] with hF
  have hFx := F_T M hJ hAF C hS hx
  have kx := T_fill M hAF hx; have kF := T_fill M hAF hFx
  have hη : 0 < dist (F x) x / 2 := by have := dist_pos.2 hne; positivity
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.continuousAt_iff.1 (fit_cont a r).continuousAt (dist (F x) x / 2) hη
  obtain ⟨ρ, hρ, hρ'⟩ := M.cont.seg_small hJ hAF kx kF (M.left hAF kx kF) (lt_min hδ hη)
  obtain ⟨x', hx', hxne, hxd⟩ := M.cont.seg_near hAF kx kF (Ne.symm hne) hρ
  have hsub := T_seg M hJ hAF hx hFx
  have kx' := T_fill M hAF (hsub hx')
  have hFx' := F_T M hJ hAF C hS (hsub hx')
  have kF' := T_fill M hAF hFx'
  obtain ⟨s1, s2⟩ := M.cont.seg_split hJ hAF h0 kF hS'
  have h3 : ⟦x, x'⟧ₐ ⊆ ⟦x, F x⟧ₐ := M.cont.seg_sub hJ hAF kx kF (M.left hAF kx kF) hx'
  have h4 : (0 : ℂ) ∈ ⟦x, x'⟧ₐ → 0 = x ∨ 0 = x' := fun h =>
    Or.inl
      (by
        have : (0 : ℂ) ∈ ⟦0, x⟧ₐ ∩ ⟦x, F x⟧ₐ := ⟨M.left hAF h0 kx, h3 h⟩
        rw [s2] at this; exact this)
  have h5 := (F_seg M hJ hAF C hS hx (hsub hx') h4).2
  have h6 : x' ∉ ⟦F x', F x⟧ₐ :=
    by
    rw [M.cont.seg_symm hJ hAF kF kF', ← h5]
    rintro ⟨w, hw, hw'⟩
    have h7 := hρ' x' hx' hxd (M.cont.seg_symm hJ hAF kx kx' ▸ hw)
    have h8 := hδ' (lt_of_lt_of_le (mem_ball.1 h7) (min_le_left _ _))
    have h9 : dist x' x < dist (F x) x / 2 :=
      lt_of_lt_of_le (mem_ball.1 (hρ' x' hx' hxd (M.left hAF kx' kx))) (min_le_right _ _)
    rw [hw'] at h8
    have := dist_triangle_left (F x) x x'
    linarith
  have h7 : x' ∈ ⟦0, F x⟧ₐ := s1 ▸ Or.inr hx'
  refine
    ⟨x', hsub hx', (M.cont.seg_triangle hJ hAF h0 kF' kF h7).resolve_right h6, hxne, ?_⟩
  rcases M.cont.seg_linear hJ hAF h0 kF hS' h7 with h | h
  · exact h
  · exact
      absurd
        (by
          have : x' ∈ ⟦0, x⟧ₐ ∩ ⟦x, F x⟧ₐ := ⟨h, hx'⟩
          rw [s2] at this; exact this)
        hxne

omit hr in
/-- the points that lie between `0` and their image form a closed set on each arc -/
lemma F_closed {y : ℂ} (hy : y ∈ 𝒯 0) :
    IsClosed ({x | x ∈ 𝒯 0 ∧ x ∈ ⟦0, (f a)^[r] x⟧ₐ} ∩ ⟦0, y⟧ₐ) :=
  by
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  have h0T := zero_T M hAF C
  have ky := T_fill M hAF hy
  have hsub := T_seg M hJ hAF h0T hy
  set F := (f a)^[r] with hF
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxy : x ∈ ⟦0, y⟧ₐ :=
    (M.cont.seg_spec hAF h0 ky).1.isCompact.isClosed.closure_subset
      (closure_mono inter_subset_right hx)
  have hxT := hsub hxy
  have kx := T_fill M hAF hxT
  have hFx := F_T M hJ hAF C hS hxT
  have kF := T_fill M hAF hFx
  refine ⟨⟨hxT, ?_⟩, hxy⟩
  by_contra hcon
  have hne : F x ≠ x := fun h => hcon (h.symm ▸ M.right hAF h0 kx)
  obtain ⟨ε, hε, hε'⟩ :=
    Metric.isOpen_iff.1 (M.cont.seg_spec hAF h0 kF).1.isCompact.isClosed.isOpen_compl x hcon
  have hη : 0 < dist (F x) x / 2 := by have := dist_pos.2 hne; positivity
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.continuousAt_iff.1 (fit_cont a r).continuousAt (dist (F x) x / 2) hη
  obtain ⟨ρ, hρ, hρ'⟩ := M.cont.seg_small hJ hAF h0 ky hxy (lt_min hδ hη)
  obtain ⟨u, ⟨⟨huT, hu⟩, huy⟩, hd⟩ := Metric.mem_closure_iff.1 hx (min ε ρ) (lt_min hε hρ)
  rw [dist_comm] at hd
  have ku := T_fill M hAF huT
  have hFu := F_T M hJ hAF C hS huT
  have kFu := T_fill M hAF hFu
  have h1 := hρ' u huy (hd.trans_le (min_le_right _ _))
  have h5 := (F_seg M hJ hAF C hS huT hxT (M.cont.seg_end hJ hAF h0 ky huy hxy)).2
  rcases M.cont.seg_triangle hJ hAF h0 kF kFu hu with h | h
  · exact hε' (hd.trans_le (min_le_left _ _)) h
  · rw [M.cont.seg_symm hJ hAF kFu kF, ← h5] at h
    obtain ⟨w, hw, hw'⟩ := h
    have h8 := hδ' (lt_of_lt_of_le (mem_ball.1 (h1 hw)) (min_le_left _ _))
    have h9 : dist u x < dist (F x) x / 2 :=
      lt_of_lt_of_le (mem_ball.1 (h1 (M.left hAF ku kx))) (min_le_right _ _)
    rw [hw'] at h8
    have := dist_triangle_left (F x) x u
    linarith

omit hr in
/--
"`P^r` has a fixed point `y ∈ T_0`, as finite trees have the fixed point property": proved here by
following the arcs from `x` to `P^r(x)`.
-/
theorem F_fixed (hdvd : r ∣ p) : ∃ y ∈ 𝒯 0, (f a)^[r] y = y := by
  classical
  by_contra hcon
  push Not at hcon
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  have h0T := zero_T M hAF C
  set F := (f a)^[r] with hF
  set S : Set ℂ := {x | x ∈ 𝒯 0 ∧ x ∈ ⟦0, F x⟧ₐ} with hSdef
  have hSne : S.Nonempty :=
    ⟨0, h0T, M.left hAF h0 (T_fill M hAF (F_T M hJ hAF C hS h0T))⟩
  have hX : ∀ t, z a (r * t) ∈ 𝒯 0 := fun t => z_mem_T M hAF ((hS _).2 (dvd_mul_right _ _))
  set A : ℂ → Finset ℕ := fun x =>
    (Finset.range (p / r)).filter fun t => x ∈ ⟦0, z a (r * t)⟧ₐ with hA
  have hAm : ∀ x t, t ∈ A x ↔ t < p / r ∧ x ∈ ⟦0, z a (r * t)⟧ₐ := fun x t => by
    simp only [hA, Finset.mem_filter, Finset.mem_range]
  have hAmono : ∀ x y, x ∈ ⟦0, y⟧ₐ → A y ⊆ A x := fun x y hxy t ht =>
    by
    rw [hAm] at ht ⊢
    exact
      ⟨ht.1, M.cont.seg_sub hJ hAF h0 (M.z_fill _) (M.left hAF h0 (M.z_fill _)) ht.2 hxy⟩
        -- a point of `S` on the fewest arcs
  obtain ⟨y, hy, hmin⟩ : ∃ y ∈ S, ∀ y' ∈ S, (A y).card ≤ (A y').card :=
    by
    have h1 : ∃ n, ∃ y ∈ S, (A y).card = n := ⟨_, hSne.some, hSne.some_mem, rfl⟩
    obtain ⟨y, hy, hy'⟩ := Nat.find_spec h1
    exact ⟨y, hy, fun y' h => hy' ▸ Nat.find_min' h1 ⟨y', h, rfl⟩⟩
  obtain ⟨t, ht, hyt⟩ := T_cover M hJ hAF hS hdvd hy.1
  obtain ⟨y', ⟨hy', hy't⟩, hyy', hlast⟩ :=
    M.cont.seg_last hJ hAF h0 (M.z_fill _) (F_closed M hJ hAF C hS (hX t)) ⟨hy, hyt⟩
  obtain ⟨y'', k1, k2, k3, k4⟩ := F_move M hJ hAF C hS hy'.1 hy'.2 (hcon y' hy'.1)
  have e1 : A y' ⊆ A y := hAmono _ _ hyy'
  have e2 : A y'' ⊆ A y' := hAmono _ _ k4
  have e3 : A y'' = A y := Finset.eq_of_subset_of_card_le (e2.trans e1) (hmin y'' ⟨k1, k2⟩)
  have h3 : t ∈ A y'' := e3 ▸ (hAm y t).2 ⟨ht, hyt⟩
  exact k3 (hlast y'' ⟨⟨k1, k2⟩, ((hAm _ _).1 h3).2⟩ k4)

/-! ### The germs of the arcs at `y` -/

variable {y : ℂ} (hy : y ∈ T a φ Sim 0) (hyF : (f a)^[r] y = y)
  (hdis : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (closure (U a i)) (closure (U a j)))

omit hJ hAF hS C in
include hrp hyF hdis in
/--
"The point `y` is not in a Fatou component": nor in the closure of one that contains a point of `O`
-/
lemma y_notU (i : ℕ) : y ∉ closure (U a i) :=
  by
  intro h
  have hU : ∀ i, U a (i % p) = U a i := fun i => by unfold U; rw [z_mod M.per]
  have h1 : y ∈ closure (U a (r + i)) :=
    by
    have := U_image M.pos M.per M.cont.compact i r ⟨y, h, rfl⟩
    rwa [hyF] at this
  rw [← hU] at h h1
  refine
    disjoint_left.1 (hdis _ (Nat.mod_lt _ M.pos) _ (Nat.mod_lt _ M.pos) fun he => ?_) h1 h
  have h2 : (r + i) ≡ 0 + i [MOD p] := by rw [zero_add]; exact he
  have h3 := Nat.ModEq.add_right_cancel' i h2
  have := (Nat.modEq_zero_iff_dvd.1 h3)
  exact absurd (Nat.le_of_dvd hr this) (not_le.2 hrp)

omit C hr hS in
/-- the direction at `y` of an inner point of the arc `[y, u]` -/
lemma dir_sub {y u v : ℂ} (ky : y ∈ fill a) (ku : u ∈ fill a) (hv : v ∈ ⟦y, u⟧ₐ)
    (hne : v ≠ y) : y ∉ ⟦v, u⟧ₐ := fun h => by
  exact hne (M.cont.seg_antisymm hJ hAF ky ku hv h)

omit C hr hS in
lemma dir_symm {y u v : ℂ} (ku : u ∈ fill a) (kv : v ∈ fill a) (h : y ∉ ⟦u, v⟧ₐ) : y ∉ ⟦v, u⟧ₐ := by
  rwa [M.cont.seg_symm hJ hAF ku kv]

omit C hr hS in
lemma dir_trans {y u v w : ℂ} (ku : u ∈ fill a) (kv : v ∈ fill a) (kw : w ∈ fill a)
    (h : y ∉ ⟦u, v⟧ₐ) (h' : y ∉ ⟦v, w⟧ₐ) : y ∉ ⟦u, w⟧ₐ := fun h1 =>
  (M.cont.seg_triangle hJ hAF ku kv kw h1).elim h h'

/-- "with no other one on `[y, x]`" -/
def Clean (a : ℂ) (φ : Set ℂ → ℂ → ℂ) (Sim : ℕ → ℕ → Prop) (y : ℂ) (j : ℕ) : Prop :=
  Sim j 0 ∧ ∀ i, Sim i 0 → z a i ∈ seg (fill a) φ y (z a j) → z a i = z a j

omit C hr hS in
/-- the first point of the class of `o_0` on an arc from `y` -/
lemma nearest {y : ℂ} (ky : y ∈ fill a) (hne : ∀ i, y ≠ z a i) {j : ℕ} (hj : Sim j 0) :
    ∃ j', Clean a φ Sim y j' ∧ y ∉ ⟦z a j, z a j'⟧ₐ :=
  by
  set X : Set ℂ := {w | ∃ i, Sim i 0 ∧ w = z a i} with hX
  have hXf : X.Finite :=
    ((finite_Iio p).image (z a)).subset
      (by rintro _ ⟨i, -, rfl⟩; exact ⟨i % p, Nat.mod_lt _ M.pos, z_mod M.per i⟩)
  obtain ⟨h1, h2⟩ := M.cont.seg_spec hAF ky (M.z_fill j)
  obtain ⟨_, ⟨j', hj', rfl⟩, A', h3, h4, h5⟩ := h1.first hXf.isClosed ⟨j, hj, rfl⟩
  have h6 := M.cont.seg_eq hJ hAF h4 (h2.mono h3)
  rw [← h6] at h3 h5
  refine ⟨j', ⟨hj', fun i hi h => ?_⟩, ?_⟩
  · have : z a i ∈ ⟦y, z a j'⟧ₐ ∩ X := ⟨h, i, hi, rfl⟩
    rw [h5] at this; exact this
  · exact
      dir_symm M hJ hAF (M.z_fill _) (M.z_fill _)
        (dir_sub M hJ hAF ky (M.z_fill j) (h3 (M.right hAF ky (M.z_fill _))) (hne _).symm)

omit hr in
include hy hyF in
/--
`P^r` maps `[y, x]` homeomorphically onto `[y, P^r(x)]` for `x` with no other point of the class
of `o_0` on `[y, x]`
-/
lemma clean_seg {j : ℕ} (hj : Clean a φ Sim y j) :
    InjOn (f a)^[r] ⟦y, z a j⟧ₐ ∧ (f a)^[r] '' ⟦y, z a j⟧ₐ = ⟦y, z a (r + j)⟧ₐ :=
  by
  have h :=
    F_seg M hJ hAF C hS hy (z_mem_T M hAF hj.1) fun h => Or.inr (hj.2 0 (C.refl 0) h)
  rwa [hyF, ← z_add] at h

include hy hyF hrp hdvd hdis

/-- The case `s = p / r` of the proof of Lemma A.3: the points of the class of `o_0` do not all
lie in different directions from `y`. -/
lemma endgame (hcl : ∀ j, Sim j 0 → Clean a φ Sim y j) : False := by
  have hyU := y_notU M hr hrp hyF hdis
  have hne : ∀ i, y ≠ z a i := fun i h => hyU i (h ▸ subset_closure (z_mem_U M.pos M.per i))
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  have ky := T_fill M hAF hy
  set A := ⟦y, 0⟧ₐ with hA
  obtain ⟨hA1, hA2⟩ : Arc y 0 A ∧ Reg (fill a) φ A := M.cont.seg_spec hAF ky h0
  -- the iterates of `P^r` on `[y, e] ⊂ [y, 0]`
  have key : ∀ e ∈ A, ∀ k, InjOn ((f a)^[r])^[k] ⟦y, e⟧ₐ ∧ ((f a)^[r])^[k] '' ⟦y, e⟧ₐ = ⟦y,
      ((f a)^[r])^[k] e⟧ₐ ∧ ((f a)^[r])^[k] e ∈ ⟦y, z a (r * k)⟧ₐ := by
    intro e he k
    induction k with
    | zero => exact ⟨injOn_id _, by simp, he⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hck := hcl (r * k) ((hS _).2 (dvd_mul_right _ _))
      set e' := ((f a)^[r])^[k] e with he'
      have hzk := z_mem_T M hAF hck.1
      have he'T := T_seg M hJ hAF hy hzk h3
      have h4 : (0 : ℂ) ∈ ⟦y, e'⟧ₐ → 0 = y ∨ 0 = e' := fun h => by
        have h5 := M.cont.seg_sub hJ hAF ky (M.z_fill _) (M.left hAF ky (M.z_fill _)) h3 h
        have h6 : (0 : ℂ) = z a (r * k) := hck.2 0 (C.refl 0) h5
        right
        have h7 := M.cont.seg_symm hJ hAF ky (T_fill M hAF he'T)
        rw [← h6] at h3
        have h8 := M.cont.seg_symm hJ hAF ky h0
        exact (M.cont.seg_antisymm hJ hAF h0 ky (h8 ▸ h3) (h7 ▸ h)).symm
      obtain ⟨h5, h6⟩ := F_seg M hJ hAF C hS hy he'T h4
      rw [hyF] at h6
      obtain ⟨-, h7⟩ := clean_seg M hJ hAF C hS hy hyF hck
      rw [Function.iterate_succ', image_comp, h2, h6, Function.comp_apply]
      refine ⟨h5.comp h1 (mapsTo_iff_image_subset.2 h2.subset), rfl, ?_⟩
      rw [show r * (k + 1) = r + r * k by ring, ← h7]
      exact ⟨e', h3, rfl⟩
  have hm : r * (p / r) = p := Nat.mul_div_cancel' hdvd
  have hψ : ((f a)^[r])^[p / r] = (f a)^[p] := by rw [← Function.iterate_mul, hm]
  have hzp : z a (r * (p / r)) = 0 := by rw [hm]; exact M.per
  -- the point `e` where `[y, 0]` enters the disk
  set V := U a 0 with hV
  have hVc : Comp (fill a) V := U_comp M.pos M.per 0
  have h0V : (0 : ℂ) ∈ V := z_mem_U M.pos M.per 0
  obtain ⟨e, he, heV, heV'⟩ : ∃ e ∈ A, e ∈ closure V ∧ e ∉ V := by
    by_contra hcon
    push Not at hcon
    have h1 : A ⊆ V := hA1.isPreconnected.subset_left_of_subset_union hVc.isOpen
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun w hw => by by_cases h : w ∈ closure V
                      · exact Or.inl (hcon w hw h)
                      · exact Or.inr h) ⟨0, hA1.right_mem, h0V⟩
    exact hyU 0 (subset_closure (h1 hA1.left_mem))
  obtain ⟨d, hd⟩ := M.cont.one' hA1 hA2 hVc (subset_closure h0V) (M.center 0)
  have hnorm : ∀ w ∈ closure V, w ∉ V → ‖φ V w‖ = 1 := fun w hw hw' => by
    have h1 : φ V w ∈ closedBall (0 : ℂ) 1 := M.cont.im V hVc ▸ mem_image_of_mem _ hw
    refine le_antisymm (by simpa using h1) (not_lt.1 fun h2 => ?_)
    have h3 : φ V w ∈ φ V '' V := by rw [M.cont.im' V hVc]; simpa using h2
    obtain ⟨v, hv, hv'⟩ := h3
    exact hw' (M.cont.inj V hVc (subset_closure hv) hw hv' ▸ hv)
  obtain ⟨k1, k2, k3⟩ := key e he (p / r)
  rw [hzp, hψ] at k3
  rw [hψ] at k1 k2
  have hpV : (f a)^[p] e ∈ closure V := by
    have := U_image M.pos M.per M.cont.compact 0 p ⟨e, heV, rfl⟩
    have h2 : U a (p + 0) = V := by unfold V U; rw [add_zero, M.per]; rfl
    rwa [h2] at this
  have hpV' : (f a)^[p] e ∉ V := fun h => heV' (hVc.mem_of_int heV ((int_iter p).1 (hVc.sub_int h)))
  have hee : (f a)^[p] e = e := M.cont.inj V hVc hpV heV (eq_of_ray (hd _ ⟨k3, hpV⟩) (hd _ ⟨he,
      heV⟩) ((hnorm _ hpV hpV').trans (hnorm _ heV heV').symm))
  have hyp : (f a)^[p] y = y := by rw [← hψ]; exact Function.iterate_fixed hyF _
  rw [hee] at k2
  have keK := M.seg_fill hAF ky h0 he
  refine no_repelling (M.cont.seg_spec hAF ky keK).1 (fun h => hyU 0 (h ▸ heV))
      (Pseudo.f_iter_diff a p) k1 k2 hyp hee fun q hq hq' => ?_
  rcases M.rep p M.pos q hq' with ⟨i, rfl⟩ | h
  · exfalso
    have hqA : z a i ∈ A := M.cont.seg_sub hJ hAF ky h0 hA1.left_mem he hq
    have h1 := T_z C (T_seg M hJ hAF hy (zero_T M hAF C) hqA)
    have h2 : z a i = 0 := (hcl 0 (C.refl 0)).2 i h1 hqA
    rw [h2] at hq
    have h3 : (0 : ℂ) = e := by
      have e1 := M.cont.seg_symm hJ hAF ky h0
      have e2 := M.cont.seg_symm hJ hAF ky keK
      exact (M.cont.seg_antisymm hJ hAF h0 ky (e1 ▸ he) (e2 ▸ hq)).symm
    exact heV' (h3 ▸ h0V)
  · exact h

/-- "By induction all `s` sectors `ρ^t(V)` contain such points, so `s ≤ p/r`" and "Hence `r s <
p`": some iterate `P^n`, `0 < n < p`, fixes `y` and maps points of `K(P)` arbitrarily near `y`
to points in the same direction from `y`. -/
lemma germs {N : Set ℂ} (hN : N ∈ 𝓝 y) :
    ∃ n, 0 < n ∧ n < p ∧ (f a)^[n] y = y ∧ ∃ u ∈ N, u ∈ fill a ∧ u ≠ y ∧ (f a)^[n]
        u ∈ fill a ∧ y ∉ ⟦u, (f a)^[n] u⟧ₐ := by
  have hyU := y_notU M hr hrp hyF hdis
  have hne : ∀ i, y ≠ z a i := fun i h => hyU i (h ▸ subset_closure (z_mem_U M.pos M.per i))
  have h0 : (0 : ℂ) ∈ fill a := M.z_fill 0
  have ky := T_fill M hAF hy
  set F := (f a)^[r] with hF
  set m := p / r with hm
  have hrm : r * m = p := Nat.mul_div_cancel' hdvd
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hrm; have := M.pos; omega
  have hFk : ∀ k, F^[k] = (f a)^[r * k] := fun k => (Function.iterate_mul _ _ _).symm
  have hFy : ∀ k, F^[k] y = y := fun k => Function.iterate_fixed hyF k
  -- a small arc `[y, u₀]`
  obtain ⟨j₀, hj₀, -⟩ := nearest M hJ hAF ky hne (C.refl 0)
  have kj₀ := M.z_fill j₀
  have hN0 : ∀ k ∈ Finset.range m, F^[k] ⁻¹' (N ∩ {0}ᶜ) ∈ 𝓝 y := fun k _ => by
    have h1 : N ∩ {0}ᶜ ∈ 𝓝 (F^[k] y) := by
      rw [hFy]
      exact inter_mem hN (isOpen_compl_singleton.mem_nhds (hne 0))
    exact (hFk k ▸ (fit_cont a (r * k))).continuousAt h1
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 ((Filter.biInter_finset_mem _).2 hN0)
  obtain ⟨ρ, hρ, hρ'⟩ := M.cont.seg_small hJ hAF ky kj₀ (M.left hAF ky kj₀) hδ
  obtain ⟨u₀, hu₀, hune, hud⟩ := M.cont.seg_near hAF ky kj₀ (hne _) hρ
  have hu₀T := T_seg M hJ hAF hy (z_mem_T M hAF hj₀.1) hu₀
  have ku₀ := T_fill M hAF hu₀T
  have hsmall : ∀ w ∈ ⟦y, u₀⟧ₐ, ∀ k < m, F^[k] w ∈ N ∧ F^[k] w ≠ 0 := fun w hw k hk => by
    have h1 := hδ' (hρ' u₀ hu₀ hud (M.cont.seg_symm hJ hAF ky ku₀ ▸ hw))
    exact mem_iInter₂.1 h1 k (Finset.mem_range.2 hk)
  -- its images
  have key : ∀ k ≤ m, InjOn F^[k] ⟦y, u₀⟧ₐ ∧ F^[k] '' ⟦y, u₀⟧ₐ = ⟦y, F^[k] u₀⟧ₐ ∧ F^[k]
      u₀ ∈ 𝒯 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨injOn_id _, by simp, hu₀T⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have h4 : (0 : ℂ) ∉ ⟦y, F^[k] u₀⟧ₐ := by
        rw [← h2]; rintro ⟨w, hw, hw'⟩; exact (hsmall w hw k (by omega)).2 hw'
      obtain ⟨h5, h6⟩ := F_seg M hJ hAF C hS hy h3 fun h => absurd h h4
      rw [← hF, hyF] at h6
      rw [Function.iterate_succ', image_comp, h2, h6, Function.comp_apply]
      exact ⟨h5.comp h1 (mapsTo_iff_image_subset.2 h2.subset), rfl, F_T M hJ hAF C hS h3⟩
  have hkne : ∀ k ≤ m, F^[k] u₀ ≠ y := fun k hk h => hune ((key k hk).1 (M.right hAF ky ku₀)
      (M.left hAF ky ku₀) (h.trans (hFy k).symm))
  -- each image has the direction of a point of the class with no other one before it
  have dir : ∀ k < m, ∃ j, Clean a φ Sim y j ∧ y ∉ ⟦F^[k] u₀, z a j⟧ₐ := by
    intro k hk
    induction k with
    | zero => exact ⟨j₀, hj₀, dir_sub M hJ hAF ky kj₀ hu₀ hune⟩
    | succ k ih =>
      obtain ⟨j, hj, h1⟩ := ih (by omega)
      obtain ⟨-, h2, h3⟩ := key k (by omega)
      have ku := T_fill M hAF h3
      obtain ⟨v, hv, hv1, hv2⟩ := M.cont.seg_branch hJ hAF ky ku (M.z_fill j) h1
      obtain ⟨c1, c2⟩ := clean_seg M hJ hAF C hS hy hyF hj
      obtain ⟨-, h2', h3'⟩ := key (k + 1) (by omega)
      have ku' := T_fill M hAF h3'
      have hFv1 : F v ∈ ⟦y, F^[k + 1] u₀⟧ₐ := by
        rw [← h2', Function.iterate_succ', image_comp, h2]; exact ⟨v, hv1, rfl⟩
      have hFv2 : F v ∈ ⟦y, z a (r + j)⟧ₐ := c2 ▸ ⟨v, hv2, rfl⟩
      have hFvne : F v ≠ y := fun h => hv (c1 hv2 (M.left hAF ky (M.z_fill j)) (h.trans hyF.symm))
      have kFv := M.seg_fill hAF ky ku' hFv1
      have d1 := dir_symm M hJ hAF kFv ku' (dir_sub M hJ hAF ky ku' hFv1 hFvne)
      have d2 := dir_sub M hJ hAF ky (M.z_fill _) hFv2 hFvne
      obtain ⟨j', hj', d3⟩ := nearest M hJ hAF ky hne (C.add ((hS r).2 dvd_rfl) hj.1)
      exact ⟨j', hj', dir_trans M hJ hAF ku' (M.z_fill _) (M.z_fill _) (dir_trans M hJ hAF ku' kFv
          (M.z_fill _) d1 d2) d3⟩
  choose! g hg hg' using dir
  by_cases hinj : ∀ t < m, ∀ t' < m, z a (g t) = z a (g t') → t = t'
  · -- `s = p / r`
    exfalso
    classical
    refine endgame M hJ hAF C hr hrp hdvd hS hy hyF hdis fun j hj => ?_
    set X := (Finset.range m).image fun t => z a (r * t) with hX
    have hXm : ∀ i, Sim i 0 → z a i ∈ X := fun i hi => by
      obtain ⟨t, ht⟩ : r ∣ i % p := (Nat.dvd_mod_iff hdvd).2 ((hS i).1 hi)
      refine Finset.mem_image.2 ⟨t, Finset.mem_range.2 ?_, by rw [← ht, z_mod M.per]⟩
      have := Nat.mod_lt i M.pos
      rw [ht] at this
      exact (Nat.lt_div_iff_mul_lt' hdvd _).2 this
    have h1 : (Finset.range m).image (fun t => z a (g t)) = X := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hw
        exact hXm _ (hg t (Finset.mem_range.1 ht)).1
      · rw [Finset.card_image_of_injOn fun t ht t' ht' h => hinj t (Finset.mem_range.1 ht)
          t' (Finset.mem_range.1 ht') h]
        exact Finset.card_image_le
    obtain ⟨t, ht, h2⟩ := Finset.mem_image.1 (h1 ▸ hXm j hj)
    have h2 : z a (g t) = z a j := h2
    have h3 := hg t (Finset.mem_range.1 ht)
    exact ⟨hj, fun i hi h => by rw [← h2] at h ⊢; exact h3.2 i hi h⟩
  · push Not at hinj
    obtain ⟨t, ht, t', ht', h1, h2⟩ := hinj
    have main : ∀ t t', t < t' → t' < m → z a (g t) = z a (g t') → ∃ n, 0 < n ∧ n < p ∧ (f a)^[n]
        y = y ∧ ∃ u ∈ N, u ∈ fill a ∧ u ≠ y ∧ (f a)^[n] u ∈ fill a ∧ y ∉ ⟦u, (f a)^[n] u⟧ₐ := by
      intro t t' h1 h2 h3
      have hu := (key t (by omega)).2.2; have hu' := (key t' h2.le).2.2
      have e1 : (f a)^[r * (t' - t)] (F^[t] u₀) = F^[t'] u₀ := by
        rw [← hFk, ← Function.iterate_add_apply, Nat.sub_add_cancel h1.le]
      refine ⟨r * (t' - t), Nat.mul_pos hr (by omega), ?_, by rw [← hFk]; exact hFy _, F^[t] u₀,
          (hsmall _ (M.right hAF ky ku₀) t (by omega)).1, T_fill M hAF hu, hkne t (by omega), ?_,
          ?_⟩
      · calc r * (t' - t) < r * m := Nat.mul_lt_mul_of_pos_left (by omega) hr
          _ = p := hrm
      · rw [e1]; exact T_fill M hAF hu'
      · rw [e1]
        have d1 := hg' t (by omega)
        rw [h3] at d1
        exact dir_trans M hJ hAF (T_fill M hAF hu) (M.z_fill _) (T_fill M hAF hu')
            d1 (dir_symm M hJ hAF (T_fill M hAF hu') (M.z_fill _) (hg' t' h2))
    rcases lt_or_gt_of_ne h2 with h | h
    · exact main t t' h ht' h1
    · exact main t' t h ht h1.symm

omit hr hrp hdvd hS hy hyF in
/--
**The core of the proof of Lemma A.3**: if two of `o_0, …, o_{p-1}` are in one class, there are a
repelling periodic point `y` inside an arc between two points of a class, and an iterate `P^n`, `0
< n < p`,
that fixes `y` and the directions at `y`. -/
theorem core (hcl : ¬∀ i < p, ∀ j < p, Sim i j → i = j) :
    ∃ y ∈ fill a,
      y ∉ interior (fill a) ∧
        (∀ i, y ≠ z a i) ∧
          (∃ i j, Sim i j ∧ y ∈ ⟦z a i, z a j⟧ₐ) ∧
            ∀ N ∈ 𝓝 y,
              ∃ n,
                0 < n ∧
                  n < p ∧
                    (f a)^[n] y = y ∧
                      ∃ u ∈ N,
                        u ∈ fill a ∧ u ≠ y ∧ (f a)^[n] u ∈ fill a ∧ y ∉ ⟦u, (f a)^[n] u⟧ₐ :=
  by
  obtain ⟨r, hr, hrp, hdvd, hS⟩ := C.exists_r hcl
  obtain ⟨y, hy, hyF⟩ := F_fixed M hJ hAF C hS hdvd
  have hyU := y_notU M hr hrp hyF hdis
  have hne : ∀ i, y ≠ z a i := fun i h => hyU i (h ▸ subset_closure (z_mem_U M.pos M.per i))
  refine
    ⟨y, T_fill M hAF hy, fun h => ?_, hne, ?_, fun N hN =>
      germs M hJ hAF C hr hrp hdvd hS hy hyF hdis hN⟩
  · obtain ⟨i, hi⟩ := M.per_int hr hyF h; exact hne i hi
  · obtain ⟨i, j, h1, h2, h3⟩ := hy
    exact ⟨i, j, C.trans _ _ _ h1 (C.symm _ _ h2), h3⟩

end Core
end MLC.Prim
end

section
open Set Filter Topology Metric
open MLC.Thurston (z)
open MLC.Pseudo (Rays Lands Ang graph Basin)
namespace MLC.Prim

/-! ## 6. Stars and separation; Lemma A.3 -/

variable {a : ℂ} {p : ℕ} {R : ℂ → ℝ → ℝ → ℂ}

/-- the star at `v`: `v` with all external rays landing at `v` -/
def star (R : ℂ → ℝ → ℝ → ℂ) (a v : ℂ) : Set ℂ :=
  {w | w = v ∨ ∃ θ t, 0 < t ∧ Lands R a θ v ∧ w = R a θ t}

/-- The facts on rays landing together that Appendix A.3 cites, for `P = f_a` with `K(P)` locally
connected. BOTH FIELDS ARE PROVED where used (`StarRot.starFacts`).
* `sep`: if `x, z ∈ K(P) \ {v}` lie in different components of `K(P) \ {v}`, they lie in different
  sectors of the star at `v` [McM94, Corollary 6.7]; stated only for `v` that `P^l` maps to a
  repelling periodic point.
* `rot`: let `y` be a repelling fixed point of `P^n`. If, near `y`, a point of `K(P)` and its
  image under `P^n` lie in one sector of the star at `y`, then `P^n` fixes every ray at `y`.
  Indeed `P^n` is a
  local homeomorphism at `y` that preserves the cyclic order of the finitely many rays at `y`
  [Mil00b, Lemma 2.11(b)], so it permutes rays and sectors as a rotation, and a rotation that
  fixes one sector is the identity. -/
structure StarFacts (R : ℂ → ℝ → ℝ → ℂ) (a : ℂ) : Prop where
  sep : ∀ v ∈ fill a, v ∉ interior (fill a) → ∀ l n, 0 < n → (f a)^[n] ((f a)^[l] v) = (f a)^[l]
      v → 1 < ‖deriv (f a)^[n] ((f a)^[l] v)‖ →
    ∀ x ∈ fill a \ {v}, ∀ w ∈ fill a \ {v}, w ∉ connectedComponentIn (fill a \ {v})
        x → w ∉ connectedComponentIn (star R a v)ᶜ x
  rot : ∀ y ∈ fill a, ∀ n, 0 < n → (f a)^[n] y = y → 1 < ‖deriv (f a)^[n] y‖ →
    ∃ N ∈ 𝓝 y, ∀ u ∈ N, u ∈ fill a → u ≠ y → (f a)^[n] u ∈ connectedComponentIn (star R a y)ᶜ u →
        ∀ θ, Lands R a θ y → ∃ k : ℤ, 2 ^ n * θ = θ + k

/--
the union of the full rays with angles in `Θ` and their landing points (`Γ` in the paper) -/
def full (R : ℂ → ℝ → ℝ → ℂ) (a : ℂ) (Θ : Finset ℝ) : Set ℂ :=
  {w | ∃ θ ∈ Θ, (∃ t, 0 < t ∧ w = R a θ t) ∨ Lands R a θ w}

/--
`Θ` is the set of angles of a finite union of stars of the family `Σ`: after `l` doublings its
angles have a period `k < p`, and with an angle it contains, modulo `1`, all angles of rays
landing at the same point.
-/
def Good (p : ℕ) (R : ℂ → ℝ → ℝ → ℂ) (a : ℂ) (Θ : Finset ℝ) : Prop :=
  (∀ θ ∈ Θ, ∃ l k, Ang p θ l k) ∧
    ∀ θ ∈ Θ, ∀ v, Lands R a θ v → ∀ θ', Lands R a θ' v → ∃ n : ℤ, θ' + n ∈ Θ

/-- `o_i` and `o_j` are not separated by finitely many stars of `Σ` -/
def Sim (p : ℕ) (R : ℂ → ℝ → ℝ → ℂ) (a : ℂ) (i j : ℕ) : Prop :=
  ∀ Θ, Good p R a Θ → z a j ∈ connectedComponentIn (full R a Θ)ᶜ (z a i)

section
variable (hR : Rays R) (ha : a ∈ MLC.M)
include hR ha

lemma ray_add (θ : ℝ) (n : ℤ) {t : ℝ} (ht : 0 < t) : R a (θ + n) t = R a θ t :=
  ((hR.inj a ha θ (θ + n) t t ht ht).2 ⟨rfl, n, rfl⟩).symm

lemma lands_add {θ : ℝ} {v : ℂ} (n : ℤ) (h : Lands R a θ v) : Lands R a (θ + n) v := by
  refine Tendsto.congr' ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht using (ray_add hR ha θ n ht).symm

lemma ray_notMem (θ : ℝ) {t : ℝ} (ht : 0 < t) : R a θ t ∉ fill a := hR.esc a ha θ t ht

/-- The rays of angles `θ / 2` and `(θ + 1) / 2` are symmetric. -/
lemma ray_half (θ : ℝ) {t : ℝ} (ht : 0 < t) : R a ((θ + 1) / 2) t = -R a (θ / 2) t :=
  by
  have h1 : f a (R a (θ / 2) t) = R a θ (2 * t) := by rw [hR.step a ha _ _ ht]; congr 1; ring
  have h2 : f a (R a ((θ + 1) / 2) t) = R a θ (2 * t) := by
    rw [hR.step a ha _ _ ht, show 2 * ((θ + 1) / 2) = θ + (1 : ℤ) by push_cast; ring,
      ray_add hR ha _ _ (by positivity)]
  rcases f_eq (h2.trans h1.symm) with h | h
  · obtain ⟨-, n, hn⟩ := (hR.inj a ha _ _ _ _ ht ht).1 h
    exfalso
    have h3 : (2 * n : ℝ) = -1 := by linarith
    have h4 : 2 * n = -1 := by exact_mod_cast h3
    omega
  · exact h

/--
the landing points of rays with preperiodic angles: they are on the Julia set and end on repelling
cycles
-/
lemma lands_facts (hp : 0 < p) (h0 : z a p = 0) {θ : ℝ} {l k : ℕ} (hθ : Ang p θ l k) {v : ℂ}
    (hv : Lands R a θ v) :
    v ∈ fill a ∧
      v ∉ interior (fill a) ∧
        (f a)^[k] ((f a)^[l] v) = (f a)^[l] v ∧ 1 < ‖deriv (f a)^[k] ((f a)^[l] v)‖ :=
  by
  obtain ⟨hk, hkp, n, hn⟩ := hθ
  have hint : ∀ {θ v}, Lands R a θ v → v ∉ interior (fill a) := fun {θ v} hv h =>
    by
    have h1 := (hv.eventually (isOpen_interior.mem_nhds h)).and self_mem_nhdsWithin
    obtain ⟨t, h2, h3⟩ := h1.exists
    exact ray_notMem hR ha θ h3 (interior_subset h2)
  have hv' := hv.image hR ha l
  obtain ⟨w, h1, h2, h3⟩ :=
    hR.land_per a ha (2 ^ l * θ) k hk ⟨n, by rw [← hn, pow_add]; ring⟩
  have h4 := h1.unique hv'
  subst h4
  have hper : (f a)^[l] v ∈ fill a :=
    by
    change Bornology.IsBounded (range fun n : ℕ => (f a)^[n] ((f a)^[l] v))
    refine ((finite_Iio k).image fun i => (f a)^[i] ((f a)^[l] v)).isBounded.subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n % k, Nat.mod_lt _ hk, Function.IsPeriodicPt.iterate_mod_apply h2 n⟩
  have hvf : v ∈ fill a := by
    clear hint hv hv' h1 h2 h3 hn
    induction l with
    | zero => exact hper
    | succ l ih => rw [Function.iterate_succ_apply'] at hper; exact ih (fill_iff.1 hper)
  refine ⟨hvf, hint hv, h2, h3.resolve_right fun h => hint hv' ?_⟩
  have hO : (range fun n => z a n).Finite :=
    ((finite_Iio p).image (z a)).subset
      (by rintro _ ⟨i, rfl⟩; exact ⟨i % p, Nat.mod_lt _ hp, z_mod h0 i⟩)
  rw [hO.isClosed.closure_eq] at h
  obtain ⟨i, hi⟩ := h
  rw [← hi]; exact z_int hp h0 i

lemma z_notMem_full (hp : 0 < p) (h0 : z a p = 0) {Θ : Finset ℝ} (hΘ : Good p R a Θ)
    (i : ℕ) : z a i ∈ (full R a Θ)ᶜ :=
  by
  rintro ⟨θ, hθ, ⟨t, ht, h⟩ | h⟩
  · exact ray_notMem hR ha θ ht (h ▸ interior_subset (z_int hp h0 i))
  · obtain ⟨l, k, hlk⟩ := hΘ.1 θ hθ
    exact (lands_facts hR ha hp h0 hlk h).2.1 (z_int hp h0 i)

omit hR ha in
/-- the angles of `P⁻¹(Γ)` -/
noncomputable def half (Θ : Finset ℝ) : Finset ℝ :=
  Θ.image (fun θ => θ / 2) ∪ Θ.image fun θ => (θ + 1) / 2

omit hR ha in
lemma mem_half {Θ : Finset ℝ} {η : ℝ} : η ∈ half Θ ↔ ∃ θ ∈ Θ, η = θ / 2 ∨ η = (θ + 1) / 2 := by
  simp only [half, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨θ, h, rfl⟩ | ⟨θ, h, rfl⟩)
    · exact ⟨θ, h, Or.inl rfl⟩
    · exact ⟨θ, h, Or.inr rfl⟩
  · rintro ⟨θ, h, rfl | rfl⟩
    · exact Or.inl ⟨θ, h, rfl⟩
    · exact Or.inr ⟨θ, h, rfl⟩

/-- "`Σ` contains `P⁻¹(S)`" -/
lemma good_half {Θ : Finset ℝ} (hΘ : Good p R a Θ) : Good p R a (half Θ) :=
  by
  constructor
  · intro η hη
    obtain ⟨θ, hθ, h⟩ := mem_half.1 hη
    obtain ⟨l, k, h1, h2, n, hn⟩ := hΘ.1 θ hθ
    refine ⟨l + 1, k, h1, h2, ?_⟩
    have e1 : (2 : ℝ) ^ (l + 1 + k) = 2 * 2 ^ (l + k) := by
      rw [show l + 1 + k = l + k + 1 by ring, pow_succ]; ring
    have e2 : (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l := by rw [pow_succ]; ring
    rw [e1, e2]
    rcases h with rfl | rfl
    · exact ⟨n, by linarith⟩
    · refine ⟨n + 2 ^ (l + k) - 2 ^ l, ?_⟩
      push_cast; linarith
  · intro η hη v hv η' hη'
    obtain ⟨θ, hθ, h⟩ := mem_half.1 hη
    have h1 : Lands R a θ (f a v) :=
      by
      have h2 := hv.image hR ha 1
      rcases h with rfl | rfl
      · rw [show (2 : ℝ) ^ 1 * (θ / 2) = θ by ring] at h2; exact h2
      · have h3 := lands_add hR ha (-1) h2
        rw [show (2 : ℝ) ^ 1 * ((θ + 1) / 2) + ((-1 : ℤ) : ℝ) = θ by push_cast; ring] at h3;
        exact h3
    obtain ⟨n, hn⟩ := hΘ.2 θ hθ _ h1 _ (hη'.image hR ha 1)
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact ⟨m, mem_half.2 ⟨_, hn, Or.inl (by push_cast; ring)⟩⟩
    · exact ⟨m + 1, mem_half.2 ⟨_, hn, Or.inr (by push_cast; ring)⟩⟩

/-- "a path avoiding `P⁻¹(S)` maps to a path avoiding `S`" -/
lemma full_half {Θ : Finset ℝ} (hΘ : Good p R a Θ) {w : ℂ} (hw : f a w ∈ full R a Θ) :
    w ∈ full R a (half Θ) := by
  obtain ⟨θ, hθ, h⟩ := hw
  have m1 : θ / 2 ∈ half Θ := mem_half.2 ⟨θ, hθ, Or.inl rfl⟩
  have m2 : (θ + 1) / 2 ∈ half Θ := mem_half.2 ⟨θ, hθ, Or.inr rfl⟩
  rcases h with ⟨t, ht, h⟩ | h
  · have h1 : f a (R a (θ / 2) (t / 2)) = R a θ t := by
      rw [hR.step a ha _ _ (by positivity)]; congr 1 <;> ring
    rcases f_eq (h.trans h1.symm) with h2 | h2
    · exact ⟨_, m1, Or.inl ⟨t / 2, by positivity, h2⟩⟩
    · exact
        ⟨_, m2,
          Or.inl ⟨t / 2, by positivity, by rw [ray_half hR ha _ (by positivity)]; exact h2⟩⟩
  · obtain ⟨l, k, h1, h2, h3⟩ := (good_half hR ha hΘ).1 _ m1
    obtain ⟨v, hv⟩ := hR.land a ha (θ / 2) l k h1 h3
    have h4 := hv.image hR ha 1
    rw [show (2 : ℝ) ^ 1 * (θ / 2) = θ by ring] at h4
    rcases f_eq (h.unique h4) with h5 | h5
    · exact ⟨_, m1, Or.inr (h5 ▸ hv)⟩
    · refine ⟨_, m2, Or.inr ?_⟩
      rw [h5]
      refine Tendsto.congr' ?_ (Tendsto.neg hv)
      filter_upwards [self_mem_nhdsWithin] with t ht using (ray_half hR ha θ ht).symm

/-- a star of a vertex of `Γ` lies in `Γ` -/
lemma star_sub {Θ : Finset ℝ} (hΘ : Good p R a Θ) {θ : ℝ} (hθ : θ ∈ Θ) {v : ℂ}
    (hv : Lands R a θ v) : star R a v ⊆ full R a Θ :=
  by
  rintro w (rfl | ⟨θ', t, ht, h1, rfl⟩)
  · exact ⟨θ, hθ, Or.inr hv⟩
  · obtain ⟨n, hn⟩ := hΘ.2 θ hθ v hv θ' h1
    exact ⟨_, hn, Or.inl ⟨t, ht, (ray_add hR ha _ _ ht).symm⟩⟩

variable {φ : Set ℂ → ℂ → ℂ} (M : Model a p φ) (hJ : JordanFact) (hAF : ArcFact)
  (hS : StarFacts R a)
include M hJ hAF hS

/-- the relation "not separated" -/
lemma classes : Classes a p φ (Sim p R a)
    where
  refl i Θ hΘ := mem_connectedComponentIn (z_notMem_full hR ha M.pos M.per hΘ i)
  symm i j h Θ hΘ := by
    rw [← connectedComponentIn_eq (h Θ hΘ)]; exact mem_connectedComponentIn (z_notMem_full hR ha
        M.pos M.per hΘ i)
  trans i j k h h' Θ hΘ := by rw [connectedComponentIn_eq (h Θ hΘ)]; exact h' Θ hΘ
  shift i j h Θ
    hΘ := by
    have h1 := h _ (good_half hR ha hΘ)
    have h2 :=
      mem_connectedComponentIn (z_notMem_full hR ha M.pos M.per (good_half hR ha hΘ) i)
    have hz : ∀ i, f a (z a i) = z a (i + 1) := fun i =>
      (Function.iterate_succ_apply' _ _ _).symm
    rw [← hz, ← hz]
    refine
      (isPreconnected_connectedComponentIn.image _
            (f_cont a).continuousOn).subset_connectedComponentIn
        ⟨_, h2, rfl⟩ ?_ ⟨_, h1, rfl⟩
    rintro _ ⟨w, hw, rfl⟩ hw'
    exact connectedComponentIn_subset _ _ hw (full_half hR ha hΘ hw')
  per Θ hΘ := by
    rw [M.per]
    exact mem_connectedComponentIn (z_notMem_full hR ha M.pos M.per hΘ 0)
  arc i j k h hk Θ
    hΘ := by
    have zi := M.z_fill i; have zj := M.z_fill j
    refine
      IsPreconnected.subset_connectedComponentIn (F := (full R a Θ)ᶜ)
        (M.cont.seg_spec hAF zi zj).1.isPreconnected hk (fun w hw hw' => ?_)
        (M.left hAF zi zj)
    have hwK := M.seg_fill hAF zi zj hw
    obtain ⟨θ, hθ, ⟨t, ht, h1⟩ | h1⟩ := hw'
    · exact ray_notMem hR ha θ ht (h1 ▸ hwK)
    obtain ⟨l, m, hlm⟩ := hΘ.1 θ hθ
    obtain ⟨-, k2, k3, k4⟩ := lands_facts hR ha M.pos M.per hlm h1
    have hne : ∀ i, w ≠ z a i := fun i h => k2 (h ▸ z_int M.pos M.per i)
    have h2 := M.cont.lemma_A_2a' hJ hAF zi zj hw ⟨subset_closure hwK, k2⟩ (hne i) (hne j)
    have h3 := hS.sep w hwK k2 l m hlm.1 k3 k4 _ ⟨zi, (hne i).symm⟩ _ ⟨zj, (hne j).symm⟩ h2
    exact
      h3
        (connectedComponentIn_mono _ (compl_subset_compl.2 (star_sub hR ha hΘ hθ h1))
          (h Θ hΘ))

/-- **Lemma A.3**: any two distinct points of `O` are separated, by finitely many stars of `Σ`. -/
theorem separated (hdis : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (closure (U a i)) (closure (U a j))) :
    ∀ i < p, ∀ j < p, Sim p R a i j → i = j := by
  by_contra hcon
  have C := classes hR ha M hJ hAF hS
  obtain ⟨y, ky, hyi, hyz, ⟨i, j, hij, hy⟩, hN⟩ := core M hJ hAF C hdis hcon
  have zi := M.z_fill i; have zj := M.z_fill j
  -- some `P^n`, `n < p`, fixes the rays at `y`
  have hrot : ∀ n : ℕ, ∃ N ∈ 𝓝 y, 0 < n → (f a)^[n] y = y → ∀ u ∈ N, u ∈ fill a → u ≠ y → (f a)^[n]
      u ∈ connectedComponentIn (star R a y)ᶜ u →
      ∀ θ, Lands R a θ y → ∃ k : ℤ, 2 ^ n * θ = θ + k := fun n => by
    by_cases h : 0 < n ∧ (f a)^[n] y = y
    · obtain ⟨N, h1, h2⟩ := hS.rot y ky n h.1 h.2 ((M.rep n h.1 y h.2).resolve_left fun ⟨i, hi⟩ =>
        hyz i hi)
      exact ⟨N, h1, fun _ _ => h2⟩
    · exact ⟨univ, univ_mem, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose N hN1 hN2 using hrot
  obtain ⟨n, hn, hnp, hny, u, hu, ku, huy, kPu, hdir⟩ := hN _ ((Filter.biInter_finset_mem
      (Finset.range p)).2 fun n _ => hN1 n)
  have hstar : ∀ {S : Set ℂ}, S ⊆ fill a → y ∉ S → S ⊆ (star R a y)ᶜ := fun hSK hyS w hw hw' => by
    rcases hw' with rfl | ⟨θ, t, ht, -, rfl⟩
    · exact hyS hw
    · exact ray_notMem hR ha θ ht (hSK hw)
  have hray : ∀ θ, Lands R a θ y → ∃ k : ℤ, 2 ^ n * θ = θ + k := by
    refine hN2 n hn hny u (mem_iInter₂.1 hu n (Finset.mem_range.2 hnp)) ku huy ?_
    obtain ⟨s1, s2⟩ := M.cont.seg_spec hAF ku kPu
    exact s1.isPreconnected.subset_connectedComponentIn s1.left_mem (hstar s2.1 hdir) s1.right_mem
  -- the star at `y` belongs to `Σ`
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hfin : {θ : ℝ | 0 ≤ θ ∧ θ < 1 ∧ Lands R a θ y}.Finite := by
    refine ((Set.finite_Icc (0 : ℤ) (2 ^ n)).image fun k : ℤ => (k : ℝ) / (2 ^ n - 1)).subset ?_
    rintro θ ⟨h1, h2, h3⟩
    obtain ⟨k, hk⟩ := hray θ h3
    have e : (k : ℝ) = (2 ^ n - 1) * θ := by linarith
    refine ⟨k, ⟨?_, ?_⟩, ?_⟩
    · have : (0 : ℝ) ≤ k := by rw [e]; exact mul_nonneg (by linarith) h1
      exact_mod_cast this
    · have : (k : ℝ) ≤ 2 ^ n := by rw [e]; nlinarith
      exact_mod_cast this
    · simp only [e]; field_simp [show (2 : ℝ) ^ n - 1 ≠ 0 by linarith]
  have hmem : ∀ θ, θ ∈ hfin.toFinset ↔ 0 ≤ θ ∧ θ < 1 ∧ Lands R a θ y := fun θ => hfin.mem_toFinset
  have hgood : Good p R a hfin.toFinset := by
    refine ⟨fun θ hθ => ?_, fun θ hθ v hv θ' hθ' => ?_⟩
    · obtain ⟨k, hk⟩ := hray θ ((hmem θ).1 hθ).2.2
      exact ⟨0, n, hn, hnp, k, by simpa using hk⟩
    · have h1 := hv.unique ((hmem θ).1 hθ).2.2
      subst h1
      refine ⟨-⌊θ'⌋, (hmem _).2 ⟨?_, ?_, lands_add hR ha _ hθ'⟩⟩
      · push_cast; linarith [Int.floor_le θ']
      · push_cast; linarith [Int.lt_floor_add_one θ']
  have hsub : star R a y ⊆ full R a hfin.toFinset := by
    rintro w (rfl | ⟨θ, t, ht, h1, rfl⟩)
    · by_contra hcon
      -- no ray at all lands at `y`: then `sep` fails
      have hno : ∀ θ, ¬ Lands R a θ w := fun θ h1 => hcon ⟨θ + ((-⌊θ⌋ : ℤ) : ℝ), (hmem _).2 ⟨by
          push_cast; linarith [Int.floor_le θ], by push_cast; linarith [Int.lt_floor_add_one θ],
          lands_add hR ha _ h1⟩, Or.inr (lands_add hR ha _ h1)⟩
      have h2 := M.cont.lemma_A_2a' hJ hAF zi zj hy ⟨subset_closure ky, hyi⟩ (hyz i) (hyz j)
      have h3 := hS.sep w ky hyi 0 n hn hny ((M.rep n hn w hny).resolve_left fun ⟨i, hi⟩ =>
          hyz i hi) _ ⟨zi, (hyz i).symm⟩ _ ⟨zj, (hyz j).symm⟩ h2
      have e : star R a w = {w} := by
        ext v; constructor
        · rintro (h | ⟨θ, t, -, h, -⟩)
          · exact h
          · exact absurd h (hno θ)
        · exact fun h => Or.inl h
      rw [e] at h3
      exact h3 ((isConnected_compl_singleton_of_one_lt_rank (by simp)
          w).isPreconnected.subset_connectedComponentIn (x := z a i) (hyz i).symm subset_rfl (hyz
          j).symm)
    · exact ⟨θ + ((-⌊θ⌋ : ℤ) : ℝ), (hmem _).2 ⟨by push_cast; linarith [Int.floor_le θ],
        by push_cast; linarith [Int.lt_floor_add_one θ], lands_add hR ha _ h1⟩,
        Or.inl ⟨t, ht, (ray_add hR ha _ _ ht).symm⟩⟩
  have h2 := M.cont.lemma_A_2a' hJ hAF zi zj hy ⟨subset_closure ky, hyi⟩ (hyz i) (hyz j)
  have h3 := hS.sep y ky hyi 0 n hn hny ((M.rep n hn y hny).resolve_left fun ⟨i, hi⟩ => hyz i hi)
      _ ⟨zi, (hyz i).symm⟩ _ ⟨zj, (hyz j).symm⟩ h2
  exact h3 (connectedComponentIn_mono _ (compl_subset_compl.2 hsub) (hij _ hgood))

omit hJ hAF hS in
/-- points separated by full rays are separated by the graph cut off at the equipotential -/
lemma comp_graph_sub {Θ Θ' : Finset ℝ} (hsub : Θ' ⊆ Θ) (i : ℕ) :
    connectedComponentIn (graph R Θ a)ᶜ (z a i) ⊆
      connectedComponentIn (full R a Θ')ᶜ (z a i) :=
  by
  by_cases hzi : z a i ∈ (graph R Θ a)ᶜ
  swap
  · rw [connectedComponentIn_eq_empty hzi]; exact empty_subset _
  set E : Set ℂ := range fun θ => R a θ 1 with hE
  set C := connectedComponentIn (graph R Θ a)ᶜ (z a i) with hC
  have hEg : E ⊆ graph R Θ a := by rintro _ ⟨θ, rfl⟩; exact Or.inl ⟨θ, rfl⟩
  have hKE : fill a ⊆ Eᶜ := by rintro w hw ⟨θ, rfl⟩; exact ray_notMem hR ha θ one_pos hw
  have hi0 : z a i ∈ connectedComponentIn Eᶜ 0 :=
    M.cont.conn.subset_connectedComponentIn (M.z_fill 0) hKE (M.z_fill i)
  have hCW : C ⊆ connectedComponentIn Eᶜ 0 :=
    by
    rw [connectedComponentIn_eq hi0]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hEg)
  refine
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzi) fun w hw hw' => ?_
  have hwg := connectedComponentIn_subset _ _ hw
  obtain ⟨θ, hθ, ⟨t, ht, rfl⟩ | h⟩ := hw'
  swap
  · exact hwg (Or.inr ⟨θ, hsub hθ, Or.inr h⟩)
  have ht1 : 1 < t :=
    not_le.1 fun h =>
      hwg
        (Or.inr ⟨θ, hsub hθ, Or.inl ⟨t, ht, h, rfl⟩⟩)
          -- the part of the plane outside the equipotential
  set Q : Set ℂ := (fun x : ℝ × ℝ => R a x.1 x.2) '' (univ ×ˢ Ioi 1) with hQ
  have hQc : IsPreconnected Q :=
    by
    refine
      (isPreconnected_univ.prod isPreconnected_Ioi).image _
        (hR.cont.comp (f := fun x : ℝ × ℝ => (a, x.1, x.2)) (by fun_prop) fun x hx =>
          ⟨ha, mem_univ _, ?_⟩)
    exact one_pos.trans (show (1 : ℝ) < x.2 from hx.2)
  have hQE : Q ⊆ Eᶜ := by
    rintro _ ⟨⟨η, s⟩, ⟨-, hs⟩, rfl⟩ ⟨η', h⟩
    have hs : (1 : ℝ) < s := hs
    have := ((hR.inj a ha _ _ _ _ one_pos (one_pos.trans hs)).1 h).1
    exact hs.ne this
  have h1 : Q ⊆ connectedComponentIn Eᶜ 0 :=
    by
    rw [connectedComponentIn_eq (hCW hw)]
    exact hQc.subset_connectedComponentIn ⟨(θ, t), ⟨mem_univ _, ht1⟩, rfl⟩ hQE
  refine hR.esc a ha θ t ht ((hR.eqpot a ha).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine h1 ⟨(2 ^ n * θ, 2 ^ n * t), ⟨mem_univ _, ?_⟩, (hR.steps ha θ ht n).symm⟩
  exact lt_of_lt_of_le ht1 (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num)))

end

/--
The components of the immediate basin in `Basin` contain the components of the interior of `K(P)`.
-/
lemma U_sub_basin {φ : Set ℂ → ℂ → ℂ} (M : Model a p φ) {D : ℕ → Set ℂ} (B : Basin a p D)
    {i : ℕ} (hi : i < p) : closure (U a i) ⊆ D i :=
  by
  rw [B.eq i hi]
  set b : ℂ → Set ℂ := fun c => {w | Tendsto (fun n => (f a)^[n * p] w) atTop (𝓝 c)} with hb
  have hbo : ∀ k, IsOpen (b (z a k)) := fun k =>
    by
    obtain ⟨ε, hε, h⟩ := super_attr M.pos M.per k
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hw : Tendsto (fun n => (f a)^[n * p] w) atTop (𝓝 (z a k)) := hw
    obtain ⟨n, hn⟩ := (hw.eventually (ball_mem_nhds _ hε)).exists
    filter_upwards [(isOpen_ball.preimage (fit_cont a (n * p))).mem_nhds hn] with v hv
    have h1 := (h _ hv).2
    refine (tendsto_add_atTop_iff_nat n).1 (h1.congr fun m => ?_)
    rw [← Function.iterate_add_apply, add_mul]
  have h1 : U a i ⊆ b (z a i) :=
    by
    refine
      (U_comp M.pos M.per i).conn.subset_left_of_subset_union (v :=
        ⋃ k ∈ {k | z a k ≠ z a i}, b (z a k)) (hbo i) (isOpen_biUnion fun k _ => hbo k) ?_
        ?_ ⟨z a i, z_mem_U M.pos M.per i, ?_⟩
    · refine
        disjoint_iUnion₂_right.2 fun k hk =>
          disjoint_left.2 fun w hw hw' => hk (tendsto_nhds_unique hw' hw)
    · intro w hw
      obtain ⟨k, hk⟩ := M.attr w ((U_comp M.pos M.per i).sub_int hw)
      by_cases h : z a k = z a i
      · left; rw [← h]; exact hk
      · exact Or.inr (mem_iUnion₂.2 ⟨k, h, hk⟩)
    · obtain ⟨ε, hε, h⟩ := super_attr M.pos M.per i
      exact (h _ (mem_ball_self hε)).2
  exact
    closure_mono
      ((U_comp M.pos M.per i).conn.subset_connectedComponentIn (z_mem_U M.pos M.per i)
        (interior_maximal h1 (U_comp M.pos M.per i).isOpen))

/-- the center is in the Mandelbrot set -/
lemma center_mem {φ : Set ℂ → ℂ → ℂ} (M : Model a p φ) : a ∈ MLC.M := M.z_fill 0

/--
**Lemma A.3 with the choice of `Θ` after it**: the hypotheses `hΘ` and `hA3` of
`MLC.Pseudo.faces`, `MLC.Pseudo.lemma_7_2` and `MLC.Pseudo.classIn_of_copy`.
-/
theorem exists_graph {φ : Set ℂ → ℂ → ℂ} {D : ℕ → Set ℂ} (hJ : JordanFact) (hAF : ArcFact)
    (M : Model a p φ) (B : Basin a p D) (hR : Rays R) (hS : StarFacts R a) :
    ∃ Θ : Finset ℝ,
      (∀ θ ∈ Θ, ∃ l k, Ang p θ l k) ∧
        ∀ i < p, ∀ j < p, i ≠ j → z a j ∉ connectedComponentIn (graph R Θ a)ᶜ (z a i) :=
  by
  classical
  have ha := center_mem M
  have h1 :=
    separated hR ha M hJ hAF hS fun i hi j hj hij =>
      (B.disj i hi j hj hij).mono (U_sub_basin M B hi) (U_sub_basin M B hj)
  have h2 :
    ∀ i j,
      ∃ Θ,
        Good p R a Θ ∧
          (i < p → j < p → i ≠ j → z a j ∉ connectedComponentIn (full R a Θ)ᶜ (z a i)) :=
    fun i j => by
    by_cases h : i < p ∧ j < p ∧ i ≠ j
    · have h3 : ¬Sim p R a i j := fun h' => h.2.2 (h1 i h.1 j h.2.1 h')
      unfold Sim at h3; push Not at h3
      obtain ⟨Θ, h4, h5⟩ := h3
      exact ⟨Θ, h4, fun _ _ _ => h5⟩
    · exact ⟨∅, ⟨by simp, by simp⟩, fun k1 k2 k3 => absurd ⟨k1, k2, k3⟩ h⟩
  choose Θ hG hs using h2
  refine
    ⟨(Finset.range p).biUnion fun i => (Finset.range p).biUnion fun j => Θ i j, fun θ hθ =>
      ?_, fun i hi j hj hij h => hs i j hi hj hij (comp_graph_sub hR ha M ?_ i h)⟩
  · simp only [Finset.mem_biUnion] at hθ
    obtain ⟨i, -, j, -, h⟩ := hθ
    exact (hG i j).1 θ h
  · intro θ hθ
    exact
      Finset.mem_biUnion.2
        ⟨i, Finset.mem_range.2 hi, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, hθ⟩⟩

end MLC.Prim
end

section
open Set Filter Topology Metric
open MLC.Thurston (z)
open MLC.Pseudo (Rays Lands Ang graph Basin)
namespace MLC.Prim

/-! ## 7. The structures `Model` and `StarFacts` can be met: `P = z²` -/

lemma f0_iter (n : ℕ) (w : ℂ) : (f 0)^[n] w = w ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; unfold f; rw [add_zero, ← pow_mul, pow_succ]

lemma fill0 : fill 0 = closedBall 0 1 := by
  ext w
  rw [mem_closedBall_zero_iff]
  constructor
  · intro h
    by_contra hw
    push Not at hw
    obtain ⟨C, hC⟩ :=
      isBounded_iff_forall_norm_le.1
        (show Bornology.IsBounded (range fun n : ℕ => (f 0)^[n] w) from h)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hw
    have h1 := hC _ ⟨n, rfl⟩
    simp only [f0_iter, norm_pow] at h1
    have h2 : ‖w‖ ^ n ≤ ‖w‖ ^ 2 ^ n := pow_le_pow_right₀ hw.le Nat.lt_two_pow_self.le
    linarith
  · intro h
    change Bornology.IsBounded (range fun n : ℕ => (f 0)^[n] w)
    refine isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [f0_iter, norm_pow]; exact pow_le_one₀ (norm_nonneg w) h

end MLC.Prim
end

section
open Set Filter Topology Metric
open MLC.Thurston (z)
namespace MLC.Prim

/-! ## 8. Lemma 5.1 -/

/-- The set-theoretic heart of the proof of Lemma 5.1, third paragraph. `K'` is the small filled
Julia set of period `q` that contains `0` and `K ⊆ K'` the one of period `q d`; the children of
the parent that contains `0`
are disjoint, and distinct parents meet only in fixed points of `g = f_c^q`. Then all small filled
Julia sets of period `q d` are pairwise disjoint. No hypothesis on `K`, `K'` beyond the listed
ones is needed. -/
theorem children_disjoint {c : ℂ} {q d : ℕ} (hq : 0 < q) (hd : 2 ≤ d) {K K' : Set ℂ}
    (hKK : K ⊆ K') (hK' : (f c)^[q] '' K' = K') (hK : (f c)^[q * d] '' K = K)
    (hmeet : ∀ i < q, ∀ j < q, i ≠ j → ∀ x ∈ (f c)^[i] '' K' ∩ (f c)^[j] '' K', (f c)^[q] x = x)
    (hch : ∀ s < d, ∀ t < d, s ≠ t → Disjoint ((f c)^[q * s] '' K) ((f c)^[q * t] '' K)) :
    ∀ i < q * d, ∀ j < q * d, i ≠ j → Disjoint ((f c)^[i] '' K) ((f c)^[j] '' K) := by
  have im : ∀ i j, (f c)^[i] '' ((f c)^[j] '' K) = (f c)^[i + j] '' K := fun i j => by rw [←
      image_comp, ← Function.iterate_add]
  have hmul : ∀ n, (f c)^[q * d * n] '' K = K := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, ← im, hK, ih]
  -- the index of a child modulo `d`
  have hmod : ∀ s, (f c)^[q * s] '' K = (f c)^[q * (s % d)] '' K := fun s => by
    conv_lhs => rw [← Nat.mod_add_div s d, mul_add, ← mul_assoc, ← im, hmul]
  have hch' : ∀ s t, s % d ≠ t % d → Disjoint ((f c)^[q * s] '' K) ((f c)^[q * t] '' K) :=
      fun s t h => by
    rw [hmod s, hmod t]; exact hch _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) h
  -- two children of any parent
  have hsib : ∀ i ≤ q, ∀ s t, s % d ≠ t % d → Disjoint ((f c)^[i + q * s] '' K) ((f c)^[i + q * t]
      '' K) := by
    intro i hi s t h
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 : ∀ s, x ∈ (f c)^[i + q * s] '' K → (f c)^[q - i] x ∈ (f c)^[q * (s + 1)] '' K :=
        fun s hx => by
      have : (f c)^[q - i] x ∈ (f c)^[q - i] '' ((f c)^[i + q * s] '' K) := ⟨x, hx, rfl⟩
      rw [im] at this
      rwa [show q - i + (i + q * s) = q * (s + 1) by rw [mul_add]; omega] at this
    refine disjoint_left.1 (hch' (s + 1) (t + 1) fun h2 => h ?_) (h1 s hx) (h1 t hx')
    exact Nat.ModEq.add_right_cancel' 1 h2
  have hpar : ∀ i s, (f c)^[i + q * s] '' K ⊆ (f c)^[i] '' K' := fun i s => by
    have h1 : ∀ s, (f c)^[q * s] '' K ⊆ K' := fun s => by
      induction s with
      | zero => simpa using hKK
      | succ s ih =>
        rw [show q * (s + 1) = q + q * s by ring, ← im]
        exact (image_mono ih).trans hK'.subset
    rw [← im]; exact image_mono (h1 s)
  intro i hi j hj hij
  refine disjoint_left.2 fun x hx hx' => ?_
  have ei := Nat.mod_add_div i q; have ej := Nat.mod_add_div j q
  have hi0 := Nat.mod_lt i hq; have hj0 := Nat.mod_lt j hq
  rw [← ei] at hx; rw [← ej] at hx'
  by_cases h : i % q = j % q
  · rw [h] at hx ei
    have hsd : i / q < d := (Nat.div_lt_iff_lt_mul hq).2 (by rw [mul_comm]; exact hi)
    have htd : j / q < d := (Nat.div_lt_iff_lt_mul hq).2 (by rw [mul_comm]; exact hj)
    refine disjoint_left.1 (hsib _ hj0.le _ _ fun h1 => hij ?_) hx hx'
    rw [Nat.mod_eq_of_lt hsd, Nat.mod_eq_of_lt htd] at h1
    exact (ei.symm.trans (by rw [h1])).trans ej
  · -- children of distinct parents
    have hfix := hmeet _ hi0 _ hj0 h x ⟨hpar _ _ hx, hpar _ _ hx'⟩
    have h1 : x ∈ (f c)^[i % q + q * (i / q + 1)] '' K := by
      have : (f c)^[q] x ∈ (f c)^[q] '' ((f c)^[i % q + q * (i / q)] '' K) := ⟨x, hx, rfl⟩
      rw [im, hfix] at this
      rwa [show q + (i % q + q * (i / q)) = i % q + q * (i / q + 1) by ring] at this
    refine disjoint_left.1 (hsib _ hi0.le (i / q) (i / q + 1) fun h2 => ?_) hx h1
    have h3 : 0 ≡ 1 [MOD d] := Nat.ModEq.add_left_cancel' (i / q) h2
    have := (Nat.modEq_zero_iff_dvd.1 h3.symm)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)

/-- The critical orbit of `f_{1/4}` tends to `1/2`. -/
lemma quarter_orbit : Tendsto (fun n => (f (1 / 4))^[n] 0) atTop (𝓝 (1 / 2)) :=
  by
  set g : ℝ → ℝ := fun x => x ^ 2 + 1 / 4 with hg
  have e : ∀ n, (f (1 / 4))^[n] 0 = ((g^[n] 0 : ℝ) : ℂ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [f, hg]
  have hI : ∀ n, 0 ≤ g^[n] 0 ∧ g^[n] 0 ≤ 1 / 2 := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [hg]
      constructor <;> nlinarith [ih.1, ih.2]
  have hm : Monotone fun n => g^[n] 0 :=
    monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply']
      simp only [hg]
      nlinarith [sq_nonneg (g^[n] 0 - 1 / 2)]
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n => g^[n] 0) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup hm ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (hI n).2⟩⟩
  have h1 : Tendsto (fun n => g^[n + 1] 0) atTop (𝓝 (g l)) :=
    by
    have hc : Continuous g := by fun_prop
    exact ((hc.tendsto l).comp hl).congr fun n => (Function.iterate_succ_apply' _ _ _).symm
  have h2 : g l = l := tendsto_nhds_unique h1 (hl.comp (tendsto_add_atTop_nat 1))
  have h3 : l = 1 / 2 := by simp only [hg] at h2; nlinarith [sq_nonneg (l - 1 / 2)]
  have h4 := (Complex.continuous_ofReal.tendsto l).comp hl
  rw [h3] at h4
  refine (h4.congr fun n => (e n).symm).trans (by norm_num)

lemma quarter_deriv (q : ℕ) : deriv (f (1 / 4))^[q] (1 / 2) = 1 := by
  have h1 : HasDerivAt (f (1 / 4)) 1 (1 / 2) := by
    have := (hasDerivAt_pow 2 (1 / 2 : ℂ)).add_const (1 / 4)
    have e : f (1 / 4) = fun w : ℂ => w ^ 2 + 1 / 4 := rfl
    rw [e]; convert this using 1; norm_num
  have := HasDerivAt.iterate _ h1 (by unfold f; norm_num) q
  rw [this.deriv, one_pow]

/--
"But `1/4` lies in no small copy" (proof of Lemma 5.1, second paragraph): `f_{1/4}` has neither
the parabolic cycle of the root of a small copy of period `q > 1` (`hroot`: a periodic point of
exact period `q`, or
of multiplier other than `1`, that is not repelling; [Mil00b, Lemma 6.3 and Remark 6.4],
ACCEPTED), nor a simple renormalization of period `q` whose small filled Julia sets meet at most
in repelling fixed
points of `f^q` ([McM94, Theorem 7.3], ACCEPTED). `hfs`: `f_{1/4}` has at most one non-repelling
cycle, the fixed point `1/2` (Fatou, Douady-Hubbard, ACCEPTED).
-/
theorem quarter_not_small {q : ℕ} (hq : 1 < q)
    (hfs :
      ∀ n, 0 < n → ∀ y, (f (1 / 4))^[n] y = y → ‖deriv (f (1 / 4))^[n] y‖ ≤ 1 → y = 1 / 2)
    (h :
      (∃ n y,
          0 < n ∧
            (f (1 / 4))^[n] y = y ∧
              ‖deriv (f (1 / 4))^[n] y‖ ≤ 1 ∧
                ((n = q ∧ ∀ m, 0 < m → m < q → (f (1 / 4))^[m] y ≠ y) ∨
                  deriv (f (1 / 4))^[n] y ≠ 1)) ∨
        ∃ K : Set ℂ,
          IsCompact K ∧
            (0 : ℂ) ∈ K ∧
              (f (1 / 4))^[q] '' K = K ∧
                ∀ i < q,
                  ∀ j < q,
                    i ≠ j →
                      ∀ x ∈ (f (1 / 4))^[i] '' K ∩ (f (1 / 4))^[j] '' K,
                        (f (1 / 4))^[q] x = x ∧ 1 < ‖deriv (f (1 / 4))^[q] x‖) :
    False := by
  rcases h with ⟨n, y, hn, h1, h2, h3⟩ | ⟨K, hK, h0, hc, hm⟩
  · have hy := hfs n hn y h1 h2
    subst hy
    rcases h3 with ⟨-, h3⟩ | h3
    · exact h3 1 one_pos hq (by simp only [Function.iterate_one, f]; norm_num)
    · exact h3 (quarter_deriv n)
  · have hmem : ∀ i, (1 / 2 : ℂ) ∈ (f (1 / 4))^[i] '' K := fun i =>
      by
      have hz : ∀ n, (f (1 / 4))^[q * n] 0 ∈ K := fun n => by
        induction n with
        | zero => exact h0
        | succ n ih =>
          rw [show q * (n + 1) = q + q * n by ring, Function.iterate_add_apply];
          exact hc.subset ⟨_, ih, rfl⟩
      have h1 : Tendsto (fun n : ℕ => i + q * n) atTop atTop :=
        tendsto_atTop_mono (fun n => show n ≤ i + q * n by nlinarith) tendsto_id
      refine
        (hK.image (fit_cont _ i)).isClosed.mem_of_tendsto (quarter_orbit.comp h1)
          (Eventually.of_forall fun n => ?_)
      exact ⟨_, hz n, (Function.iterate_add_apply _ _ _ _).symm⟩
    have := (hm 0 (by omega) 1 hq (by norm_num) (1 / 2) ⟨hmem 0, hmem 1⟩).2
    rw [quarter_deriv, norm_one] at this
    exact lt_irrefl _ this

section Words
variable (T : TuningData)

/--
The main component of the copy with word `u` is attached at its root to another hyperbolic
component (all hyperbolic components of `M` are main components of copies). A copy is primitive if
this fails.
-/
def Attached (u : List T.P) : Prop :=
  ∃ v, T.main v ≠ T.main u ∧ T.root u ∈ closure (T.main v)

/-- the parameter `T.comp v y` is not a satellite root of the copy with word `v` -/
def OffRoot (v : List T.P) (y : M) : Prop :=
  v = [] ∨ (y : ℂ) ≠ 1 / 4 ∨ ∃ u i, v = u ++ [i] ∧ ¬T.satellite i

/--
The small filled Julia sets: `𝒦 v y` is the one that contains `0`, of the renormalization of `f_c`
of the period of the word `v`, `c = T.comp v y` (for `v = []` the filled Julia set of `f_y`). ALL
FIELDS ARE PROVED where used (`small_tuning`).
* `compact` … `cyc`: off a satellite root `f_c` is simply renormalizable with this period [Lyu99,
  §§5.1-5.2] (for `v = []` nothing is claimed but `f(K) = K`);
* `meet`: two distinct small filled Julia sets of one period meet at most in a repelling fixed
  point of `f_c^q` [McM94, Theorem 7.3];
* `nested`: the small filled Julia set of the deeper renormalization lies in that of the shallower
  one [McM94, Theorem 7.1], [Lyu99, §5.2];
* `conj`: with `c = T.comp w y`, the renormalization of `f_c` of the period of `w` is conjugate to
  `f_y` on its filled Julia set (definition of the tuning map), and the conjugacy carries the
  small filled Julia set of the next level to that of
  `f_y` [McM94, Theorem 7.1];
* `prime`: at a parameter of a primitive prime copy (attached at its root to no hyperbolic
  component [Lyu99, §5.1]) the small filled Julia sets are pairwise disjoint [DL26,
  §§2.2.3-2.2.4].
-/
structure SmallJuliaSets (𝒦 : List T.P → M → Set ℂ) : Prop where
  compact : ∀ v y, OffRoot T v y → IsCompact (𝒦 v y)
  conn : ∀ v y, OffRoot T v y → IsConnected (𝒦 v y)
  full : ∀ v y, OffRoot T v y → IsPreconnected (𝒦 v y)ᶜ
  zero_mem : ∀ v y, OffRoot T v y → (0 : ℂ) ∈ 𝒦 v y
  cyc : ∀ v y, OffRoot T v y → (f (T.comp v y : M))^[T.wordPeriod v] '' 𝒦 v y = 𝒦 v y
  meet :
    ∀ v y,
      OffRoot T v y →
        ∀ i < T.wordPeriod v,
          ∀ j < T.wordPeriod v,
            i ≠ j →
              ∀ x ∈ (f (T.comp v y : M))^[i] '' 𝒦 v y ∩ (f (T.comp v y : M))^[j] '' 𝒦 v y,
                (f (T.comp v y : M))^[T.wordPeriod v] x = x ∧
                  1 < ‖deriv (f (T.comp v y : M))^[T.wordPeriod v] x‖
  nested : ∀ w i y, OffRoot T (w ++ [i]) y → 𝒦 (w ++ [i]) y ⊆ 𝒦 w (T.τ i y)
  conj :
    ∀ w y,
      OffRoot T w y →
        ∃ h : ℂ → ℂ,
          InjOn h (𝒦 w y) ∧
            (∀ u ∈ 𝒦 w y, h ((f (T.comp w y : M))^[T.wordPeriod w] u) = f y (h u)) ∧
              ∀ i x, y = T.τ i x → OffRoot T [i] x → h '' 𝒦 (w ++ [i]) x = 𝒦 [i] x
  prime :
    ∀ i,
      ¬T.satellite i →
        ∀ y,
          ∀ s < T.period i,
            ∀ t < T.period i,
              s ≠ t →
                Disjoint ((f (T.τ i y : M))^[s] '' 𝒦 [i] y)
                  ((f (T.τ i y : M))^[t] '' 𝒦 [i] y)

variable {T}

lemma comp_snoc (w : List T.P) (i : T.P) (y : M) : T.comp (w ++ [i]) y = T.comp w (T.τ i y) := by
  rw [T.comp_append]; rfl

lemma wordPeriod_snoc (w : List T.P) (i : T.P) :
    T.wordPeriod (w ++ [i]) = T.wordPeriod w * T.period i := by simp [TuningData.wordPeriod]

/--
**Lemma 5.1**, first claim: the last letter of a primitive copy is primitive. `hsat` [Mil00b,
Remark 6.4 and Theorem 8.2], ACCEPTED: the satellites of a hyperbolic component are the images of
the satellites of the main
cardioid under its tuning map, and the copies of the latter are the satellite prime types. `F`:
small copies miss the main cardioid, ACCEPTED.
-/
theorem last_primitive
    (hsat : ∀ w i, T.satellite i → T.root (w ++ [i]) ∈ closure (T.main w))
    (F : TuningFacts T) {w : List T.P} {i : T.P} (h : ¬Attached T (w ++ [i])) :
    ¬T.satellite i :=
  by
  refine fun hs => h ⟨w, fun he => ?_, hsat w i hs⟩
  have h1 : T.center w ∈ T.main w := ⟨_, ⟨⟨0, zero_mem_M⟩, zero_mem_Card, rfl⟩, rfl⟩
  rw [he] at h1
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := h1
  rw [comp_snoc] at hx
  have h2 := T.comp_injective w (Subtype.val_injective hx)
  exact F.card_disj i x (by rw [h2]; exact zero_mem_Card)

/-- **Lemma 5.1**: at every parameter of a primitive copy the small filled Julia sets are pairwise
disjoint. The parameter `c = T.comp (w ++ [i]) y` may be the root of the copy. -/
theorem lemma_5_1 [T.Quarter] {𝒦 : List T.P → M → Set ℂ} (S : SmallJuliaSets T 𝒦) {w : List T.P}
    {i : T.P} (hi : ¬ T.satellite i) (y : M) :
    ∀ j < T.wordPeriod (w ++ [i]), ∀ k < T.wordPeriod (w ++ [i]), j ≠ k →
      Disjoint ((f (T.comp (w ++ [i]) y : M))^[j] '' 𝒦 (w ++ [i]) y) ((f (T.comp (w ++ [i])
          y : M))^[k] '' 𝒦 (w ++ [i]) y) := by
  -- the parameter is the root of no shallower copy, since `1/4` is in no small copy
  have hoff : OffRoot T (w ++ [i]) y := Or.inr (Or.inr ⟨w, i, rfl, hi⟩)
  have hoff1 : OffRoot T [i] y := Or.inr (Or.inr ⟨[], i, rfl, hi⟩)
  have hoffw : OffRoot T w (T.τ i y) := Or.inr (Or.inl (T.quarter_notMem i y))
  set c : ℂ := ((T.comp (w ++ [i]) y : M) : ℂ) with hc
  have hcw : ((T.comp w (T.τ i y) : M) : ℂ) = c := by rw [hc, comp_snoc]
  have hK' := S.cyc w _ hoffw
  have hK := S.cyc _ _ hoff
  have hmeet := S.meet w _ hoffw
  obtain ⟨h, h1, h2, h3⟩ := S.conj w _ hoffw
  have h3 := h3 i y rfl hoff1
  have hnest := S.nested w i y hoff
  rw [hcw] at hK' hmeet h2
  rw [wordPeriod_snoc] at hK ⊢
  refine children_disjoint (T.one_le_wordPeriod w) (T.two_le_period i) hnest hK' hK (fun i hi j hj
      hij x hx => (hmeet i hi j hj hij x hx).1) fun s hs t ht hst => ?_
  set q := T.wordPeriod w
  -- the children in the parent that contains `0` are those of `f_y`, `y = τ_n(·)`
  have hit : ∀ u ∈ 𝒦 w (T.τ i y), ∀ s, (f c)^[q * s] u ∈ 𝒦 w (T.τ i y) ∧ h ((f c)^[q * s] u) =
      (f (T.τ i y : M))^[s] (h u) := fun u hu s => by
    induction s with
    | zero => exact ⟨hu, rfl⟩
    | succ s ih =>
      rw [show q * (s + 1) = q + q * s by ring, Function.iterate_add_apply, h2 _ ih.1, ih.2,
          Function.iterate_succ_apply']
      exact ⟨hK'.subset ⟨_, ih.1, rfl⟩, rfl⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
  refine disjoint_left.1 (S.prime i hi y s hs t ht hst) ⟨h u, h3 ▸ ⟨u, hu, rfl⟩, rfl⟩ ⟨h v,
      h3 ▸ ⟨v, hv, rfl⟩, ?_⟩
  rw [← (hit v (hnest hv) t).2, huv, (hit u (hnest hu) s).2]

open Classical in
/-- The small filled Julia sets over the copy with word `v`, as a function of the parameter.
-/
noncomputable def Kof (𝒦 : List T.P → M → Set ℂ) (v : List T.P) (c : ℂ) : Set ℂ :=
  if h : ∃ y, ((T.comp v y : M) : ℂ) = c then 𝒦 v h.choose else ∅

lemma Kof_eq (𝒦 : List T.P → M → Set ℂ) (v : List T.P) (y : M) :
    Kof 𝒦 v (T.comp v y : M) = 𝒦 v y :=
  by
  have h : ∃ y', ((T.comp v y' : M) : ℂ) = (T.comp v y : M) := ⟨y, rfl⟩
  rw [Kof, dite_eq_left h]
  exact congrArg _ (T.comp_injective v (Subtype.val_injective h.choose_spec))

/--
The structure `SmallCopy` of `MLC/Pseudo.lean`, with its field `disj` (Lemma 5.1) proved: only
accepted facts are left. `hM`: `M` is connected (Douady-Hubbard), `h0`: the center is periodic
with the period of the copy; both ACCEPTED.
-/
theorem smallCopy [T.Quarter] {𝒦 : List T.P → M → Set ℂ} (S : SmallJuliaSets T 𝒦)
    (hM : IsPreconnected MLC.M) {w : List T.P} {i : T.P} (hi : ¬T.satellite i)
    (h0 : (f (T.center (w ++ [i])))^[T.wordPeriod (w ++ [i])] 0 = 0) :
    Pseudo.SmallCopy (Subtype.val '' T.copy (w ++ [i])) (T.center (w ++ [i]))
      (T.wordPeriod (w ++ [i])) (Kof 𝒦 (w ++ [i])) :=
  by
  have hoff : ∀ y, OffRoot T (w ++ [i]) y := fun y => Or.inr (Or.inr ⟨w, i, rfl, hi⟩)
  have key :
    ∀ {Q : ℂ → Prop},
      (∀ y : M, Q (T.comp (w ++ [i]) y : M)) →
        ∀ c ∈ Subtype.val '' T.copy (w ++ [i]), Q c :=
    by rintro Q h _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact h y
  have hcont : ∀ v, Continuous (T.comp v) := fun v => by
    induction v with
    | nil => exact continuous_id
    | cons j v ih => exact (T.cont j).comp ih
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 hM
  refine
    ⟨T.one_le_wordPeriod _, by rintro _ ⟨x, -, rfl⟩; exact x.property,
      ⟨⟨_, ⟨_, ⟨⟨0, zero_mem_M⟩, rfl⟩, rfl⟩⟩,
        (isPreconnected_range (hcont _)).image _ continuous_subtypeVal.continuousOn⟩,
      ⟨_, ⟨⟨0, zero_mem_M⟩, rfl⟩, rfl⟩, h0, key fun y => ?_, key fun y => ?_,
      key fun y => ?_, key fun y => ?_, key fun y => ?_, key fun y => ?_⟩
  all_goals rw [Kof_eq]
  · exact S.compact _ _ (hoff y)
  · exact S.conn _ _ (hoff y)
  · exact S.full _ _ (hoff y)
  · exact S.zero_mem _ _ (hoff y)
  · exact S.cyc _ _ (hoff y)
  · exact lemma_5_1 S hi y

end Words

/-! ## 9. Lemma 7.1 -/

/-- **Lemma 7.1** in the form used by Section 8. -/
theorem lemma71 : HC.Lemma71 := by
  intro p hp a a' h
  obtain ⟨g, hg⟩ := h
  have e : ∀ s, (g s).2 0 = 0 ∧ (g s).2 1 = (f (g s).1)^[p] 0 := fun s =>
    ⟨(hg s).2.1, (hg s).2.2.1⟩
  have :=
    Thurston.lemma_7_1_path hp (c := fun s => (g s).1) (by fun_prop)
      (fun s =>
        ⟨fun i j hi hj h => by
          by_contra hij
          exact (hg s).1.1 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hij h,
          fun i h1 h2 => (hg s).1.2 i (Finset.mem_Ico.2 ⟨h1, h2⟩)⟩)
      (Γ := fun x => (g x.1).2 x.2) (by fun_prop) (fun s => (e s).1) (fun s => (e s).2)
      (fun x i h1 hi => (hg x.1).2.2.2 i (Finset.mem_Ico.2 ⟨h1, hi⟩) x.2) (fun t => by simp)
      (fun t => by simp)
  simpa using this

end MLC.Prim
end
