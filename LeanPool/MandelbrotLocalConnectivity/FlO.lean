/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlM

/-!
# Lifts between filled annular covers are proper, and at most two to one

`notes-review/Bounds-blueprint.md`, package A6e, the general part. Let `F₁ : Filled U₁ … D₁`, `F :
Filled U … D`, let `G : U₁ ∖ 𝒦₁ → U ∖ 𝒦` be a covering, and `Gl : D₁ → D` a lift of `G`, with the
map `T : S h₁ → S h` in the strips, `T(z + 1) = T z + d`.

* `cov_of_proper`: a proper holomorphic map without critical points is a covering.
* `Filled.e_ac`: `D` is the filled annular cover of itself.
* `strip_inv`: **`T` has an inverse** (lift `P` through `G ∘ P₁`). So `d ≠ 0`, and `T⁻¹` maps
  compact heights to compact heights (`inv_mid`) and low points to low points (`inv_low`).
* `lift_proper`: **`Gl : D₁ → D` is proper**. `lift_two`: if `Gl` is at most two to one near
  `K₁'`, it is at most two to one (`|d| ≤ 2`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Funnel MLC.CoverFacts MLC.CanonProof

/-- a proper holomorphic map without critical points is a covering -/
theorem cov_of_proper {A B : Set ℂ} {F : ℂ → ℂ} (hA : IsOpen A) (hB : IsOpen B)
    (hF : DifferentiableOn ℂ F A) (hm : MapsTo F A B) (hd : ∀ z ∈ A, deriv F z ≠ 0)
    (hp : ∀ M, IsCompact M → M ⊆ B → IsCompact (A ∩ F ⁻¹' M)) :
    ∃ hm : MapsTo F A B, IsCoveringMap hm.restrict :=
  by
  refine ⟨hm, ?_⟩
  have hcont : Continuous hm.restrict :=
    (continuousOn_iff_continuous_domRestrict.1 hF.continuousOn).subtype_mk _
  have : LocallyCompactSpace B := hB.locallyCompactSpace
  have hprop : IsProperMap hm.restrict :=
    isProperMap_iff_isCompact_preimage.2
      ⟨hcont, fun M hM =>
        by
        have h1 :=
          hp _ (hM.image continuous_subtypeVal) (by rintro _ ⟨y, -, rfl⟩; exact y.property)
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        convert h1 using 1
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.property, _, hx, rfl⟩
        · rintro ⟨hz, y, hy, e⟩; refine ⟨⟨z, hz⟩, ?_, rfl⟩;
          rwa [mem_preimage,
            show MapsTo.restrict F A B hm ⟨z, hz⟩ = y from Subtype.ext e.symm]⟩
  refine
    isCoveringMap_iff_isCoveringMapOn_univ.2
      (hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => ?_)
        ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 ?_).mono (subset_univ _)))
  · -- the fibers are finite
    have h1 := hp {(y : ℂ)} isCompact_singleton (singleton_subset_iff.2 y.property)
    choose! V v1 v2 v3 v4 using fun z (hz : z ∈ A) => inj_near hA hF hz (hd z hz)
    obtain ⟨t, t1, t2⟩ :=
      h1.elim_nhds_subcover V fun z hz => (v1 z hz.1).mem_nhds (v2 z hz.1)
    have h2 : (A ∩ F ⁻¹' {(y : ℂ)}).Finite :=
      by
      refine
        (t.finite_toSet.biUnion (t := fun x => (A ∩ F ⁻¹' {(y : ℂ)}) ∩ V x) fun x hx =>
              ?_).subset
          fun z hz => ?_
      · exact
          Subsingleton.finite fun a ha b hb =>
            v4 x (t1 x hx).1 ha.2 hb.2 ((ha.1.2 : F a = y).trans (hb.1.2 : F b = y).symm)
      · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (t2 hz); exact mem_biUnion hx ⟨hz, hzx⟩
    refine Finite.of_finite_image (h2.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x.property, congrArg Subtype.val (mem_singleton_iff.1 hx)⟩
  · refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
    obtain ⟨V, v1, v2, v3, v4⟩ := inj_near hA hF x.property (hd x x.property)
    refine
      ⟨Subtype.val ⁻¹' V, (v1.preimage continuous_subtypeVal).mem_nhds v2,
        .of_continuous_injective_isOpenMap (hcont.comp continuous_subtypeVal) ?_
          fun O hO => ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
      exact Subtype.ext (Subtype.ext (v4 ha hb (congrArg Subtype.val e)))
    · obtain ⟨O₁, o1, rfl⟩ := isOpen_induced_iff.1 hO
      obtain ⟨O₂, o2, rfl⟩ := isOpen_induced_iff.1 o1
      have h1 :=
        Short.isOpen_image (o2.inter v1) (hF.mono (inter_subset_right.trans v3))
          (v4.mono inter_subset_right)
      convert h1.preimage (continuous_subtypeVal (p := (· ∈ B))) using 1
      ext w; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨a.val.val, ⟨ha, a.property⟩, rfl⟩
      · rintro ⟨a, ⟨ha, ha'⟩, e⟩; exact ⟨⟨⟨a, v3 ha'⟩, ha'⟩, ha, Subtype.ext e⟩

/-! ## The strip chart -/

/-- `D` is the filled annular cover of itself -/
theorem Filled.e_ac {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Filled U 𝒦 K h P D K' ρ E) : AC K' (D \ K') E h
    where
  h_pos := F.ac.h_pos
  diff := F.e_holo
  maps z hz := F.e_maps hz
  deriv_ne z hz := F.e_deriv hz
  period := F.e_per
  surj y hy := F.e_onto' hy.1 hy.2
  lift C hC g hg hgm y₀ hy a ha
    e :=
    by
    have hm : MapsTo (fun y => ρ (g y)) C (U \ 𝒦) := fun y hy =>
      ⟨F.maps (hgm hy).1, fun h => (hgm hy).2 (F.pre ▸ ⟨(hgm hy).1, h⟩)⟩
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      F.ac.lift C hC _ (F.holo.continuousOn.comp hg fun y hy => (hgm hy).1) hm y₀ hy a ha
        (by rw [← F.e_lift a ha, e]; rfl)
    exact
      ⟨G, g1, g2,
        lift_uniq F.d_open hC.isPreconnected F.holo F.imm (F.e_holo.continuousOn.comp g1 g2)
          hg (fun y hy => (F.e_maps (g2 hy)).1)
          (fun y hy => by rw [F.e_lift _ (g2 hy), g3 y hy]; rfl) hy (by rw [g4, e]),
        g4⟩
  low := F.e_low
  inj := ⟨1, one_pos, fun z hz w hw _ _ e => F.e_inj z hz w hw e⟩
  onto t ht := F.e_near ht

/-! ## Lifts of coverings -/

section
variable {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ} {U₁ 𝒦₁ K₁ : Set ℂ}
  {h₁ : ℝ} {P₁ : ℂ → ℂ} {D₁ K₁' : Set ℂ} {ρ₁ E₁ G Gl T : ℂ → ℂ} {d : ℤ}

/-- the data of a lift of a covering -/
structure LiftC (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (ρ E : ℂ → ℂ)
    (U₁ 𝒦₁ K₁ : Set ℂ) (h₁ : ℝ) (P₁ : ℂ → ℂ) (D₁ K₁' : Set ℂ) (ρ₁ E₁ G Gl T : ℂ → ℂ)
    (d : ℤ) : Prop where
  F : Filled U 𝒦 K h P D K' ρ E
  F₁ : Filled U₁ 𝒦₁ K₁ h₁ P₁ D₁ K₁' ρ₁ E₁
  o₁ : IsOpen (U₁ \ 𝒦₁)
  g_diff : DifferentiableOn ℂ G (U₁ \ 𝒦₁)
  g_ne : ∀ z ∈ U₁ \ 𝒦₁, deriv G z ≠ 0
  g_cov : ∃ hm : MapsTo G (U₁ \ 𝒦₁) (U \ 𝒦), IsCoveringMap hm.restrict
  cont : ContinuousOn Gl D₁
  maps : MapsTo Gl D₁ D
  lift : ∀ z ∈ D₁, ρ (Gl z) = G (ρ₁ z)
  core : MapsTo Gl K₁' K'
  t_diff : DifferentiableOn ℂ T (S h₁)
  t_maps : MapsTo T (S h₁) (S h)
  t_lift : ∀ z ∈ S h₁, Gl (E₁ z) = E (T z)
  t_add : ∀ z ∈ S h₁, T (z + 1) = T z + d

namespace LiftC
variable (H : LiftC U 𝒦 K h P D K' ρ E U₁ 𝒦₁ K₁ h₁ P₁ D₁ K₁' ρ₁ E₁ G Gl T d)
include H

lemma t_int {z : ℂ} (hz : z ∈ S h₁) (n : ℤ) : T (z + n) = T z + n * d :=
  per_int (f := T) (c := (d : ℂ)) H.t_add hz n

/-- **the lift in the strips has an inverse** -/
theorem strip_inv :
    ∃ R : ℂ → ℂ,
      ContinuousOn R (S h) ∧
        MapsTo R (S h) (S h₁) ∧ (∀ w ∈ S h, T (R w) = w) ∧ ∀ z ∈ S h₁, R (T z) = z :=
  by
  have hPT : ∀ z ∈ S h₁, P (T z) = G (P₁ z) := fun z hz => by
    rw [← H.F.e_lift _ (H.t_maps hz), ← H.t_lift z hz, H.lift _ (H.F₁.e_maps hz).1,
      H.F₁.e_lift z hz]
  have hz₀ : ((h₁ / 2 : ℝ) : ℂ) * I ∈ S h₁ := by have := H.F₁.ac.h_pos; constructor <;> simp only
      [im_ofReal_mul, I_im, mul_one] <;> linarith
  set z₀ : ℂ := ((h₁ / 2 : ℝ) : ℂ) * I
  obtain ⟨q, q1, q2, q3, q4⟩ :=
    Tw.cov_lift H.g_cov (convex_S h) H.F.ac.diff.continuousOn H.F.ac.maps (H.t_maps hz₀)
      (H.F₁.ac.maps hz₀) (hPT z₀ hz₀).symm
  obtain ⟨R, r1, r2, r3, r4⟩ :=
    H.F₁.ac.lift (S h) (convex_S h) q q1 q2 _ (H.t_maps hz₀) z₀ hz₀ q4.symm
  have hT := H.t_diff.continuousOn
  refine ⟨R, r1, r2, ?_, ?_⟩
  · exact
      lift_uniq (f := fun w => T (R w)) (g := id) (isOpen_S h) (convex_S h).isPreconnected
        H.F.ac.diff H.F.ac.deriv_ne (hT.comp r1 r2) continuousOn_id
        (fun w hw => H.t_maps (r2 hw))
        (fun w hw => by rw [hPT _ (r2 hw), r3 w hw, q3 w hw]; rfl) (H.t_maps hz₀)
        (by simp only [r4]; rfl)
  · have h1 : EqOn (fun z => P₁ (R (T z))) P₁ (S h₁) :=
      lift_uniq H.o₁ (convex_S h₁).isPreconnected H.g_diff H.g_ne
        (H.F₁.ac.diff.continuousOn.comp (r1.comp hT H.t_maps) fun z hz => r2 (H.t_maps hz))
        H.F₁.ac.diff.continuousOn (fun z hz => H.F₁.ac.maps (r2 (H.t_maps hz)))
        (fun z hz => by rw [r3 _ (H.t_maps hz), q3 _ (H.t_maps hz), hPT z hz]) hz₀
        (by simp only [r4])
    exact
      lift_uniq (f := fun z => R (T z)) (g := id) (isOpen_S h₁) (convex_S h₁).isPreconnected
        H.F₁.ac.diff H.F₁.ac.deriv_ne (r1.comp hT H.t_maps) continuousOn_id
        (fun z hz => r2 (H.t_maps hz)) (fun z hz => h1 hz) hz₀ (by simp only [r4]; rfl)

variable {R : ℂ → ℂ} (r1 : ContinuousOn R (S h)) (r2 : MapsTo R (S h) (S h₁))
  (r3 : ∀ w ∈ S h, T (R w) = w) (r4 : ∀ z ∈ S h₁, R (T z) = z)

include r2 r3 r4 in
lemma inv_add {w : ℂ} (hw : w ∈ S h) (n : ℤ) : R (w + n * d) = R w + n := by
  rw [← r4 (R w + n) (by exact_mod_cast CanonProof.add_mem (r2 hw) n), H.t_int (r2 hw), r3 w hw]

include r2 r3 r4 in
lemma d_ne : d ≠ 0 := by
  rintro rfl
  have hw : ((h / 2 : ℝ) : ℂ) * I ∈ S h := by have := H.F.ac.h_pos; constructor <;> simp only
      [im_ofReal_mul, I_im, mul_one] <;> linarith
  have := H.inv_add r2 r3 r4 hw 1
  simp at this

include r1 r2 r3 r4 in
/-- compact heights -/
lemma inv_mid {a b : ℝ} (ha : 0 < a) (hb : b < h) :
    ∃ M < h₁, ∀ w : ℂ, a ≤ w.im → w.im ≤ b → (R w).im ≤ M :=
  by
  have hd := H.d_ne r2 r3 r4
  have hd' : (0 : ℝ) < |(d : ℝ)| := abs_pos.2 (by exact_mod_cast hd)
  have hh := H.F₁.ac.h_pos
  have hsub : Icc 0 |(d : ℝ)| ×ℂ Icc a b ⊆ S h := fun z hz =>
    ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  rcases (Icc 0 |(d : ℝ)| ×ℂ Icc a b).eq_empty_or_nonempty with he | hne
  · refine ⟨h₁ / 2, by linarith, fun w h1 h2 => ?_⟩
    have : ((w.im : ℝ) : ℂ) * I ∈ Icc 0 |(d : ℝ)| ×ℂ Icc a b :=
      ⟨by simp, by simpa using ⟨h1, h2⟩⟩
    rw [he] at this; exact absurd this (notMem_empty _)
  obtain ⟨x, hx, hx'⟩ :=
    (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn hne
      (continuous_im.comp_continuousOn (r1.mono hsub))
  refine ⟨(R x).im, (r2 (hsub hx)).2, fun w h1 h2 => ?_⟩
  have hw : w ∈ S h :=
    ⟨ha.trans_le h1, h2.trans_lt hb⟩
      -- move `w` to the rectangle
  obtain ⟨n, hn⟩ : ∃ n : ℤ, w.re + n * d ∈ Icc 0 |(d : ℝ)| :=
    by
    have k1 := Int.floor_le (w.re / |(d : ℝ)|);
    have k2 := (Int.lt_floor_add_one (w.re / |(d : ℝ)|)).le
    rw [le_div_iff₀ hd'] at k1; rw [div_le_iff₀ hd'] at k2
    rcases abs_cases (d : ℝ) with ⟨e, -⟩ | ⟨e, -⟩
    · refine ⟨-⌊w.re / |(d : ℝ)|⌋, ?_⟩; rw [e] at k1 k2 ⊢; push_cast;
      constructor <;> linarith
    · refine ⟨⌊w.re / |(d : ℝ)|⌋, ?_⟩; rw [e] at k1 k2 ⊢; constructor <;> linarith
  have h3 :=
    hx'
      (show w + n * d ∈ Icc 0 |(d : ℝ)| ×ℂ Icc a b from
        ⟨by simpa using hn, by simpa using ⟨h1, h2⟩⟩)
  simp only [mem_ofPred_eq, comp_apply] at h3
  rw [H.inv_add r2 r3 r4 hw] at h3
  simpa using h3

include r1 r3 r4 in
/-- low points go to low points -/
lemma inv_low {e : ℝ} (he : 0 < e) (he' : e < h₁) :
    ∃ m > 0, ∀ w ∈ S h, w.im < m → (R w).im < e :=
  by
  have hseg : Icc (0 : ℝ) 1 ×ℂ { e } ⊆ S h₁ := fun z hz =>
    ⟨by rw [show z.im = e from hz.2]; exact he, by rw [show z.im = e from hz.2]; exact he'⟩
  obtain ⟨x, hx, hx'⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
          (isCompact_singleton (x := e))).exists_isMinOn
      ⟨(e : ℂ) * I, by simp [mem_reProdIm]⟩
      (continuous_im.comp_continuousOn (H.t_diff.continuousOn.mono hseg))
  have hm0 :=
    H.t_maps
      (hseg hx)
        -- the image of the line at height `e` is above `m`
  have hline : ∀ z : ℂ, z.im = e → (T x).im ≤ (T z).im := fun z hz =>
    by
    have hzS : z ∈ S h₁ := ⟨by rw [hz]; exact he, by rw [hz]; exact he'⟩
    have k1 := Int.floor_le z.re; have k2 := (Int.lt_floor_add_one z.re).le
    have h3 :=
      hx'
        (show z + (-⌊z.re⌋ : ℤ) ∈ Icc (0 : ℝ) 1 ×ℂ { e } from
          ⟨by simp only [mem_preimage, add_re, intCast_re, mem_Icc]; push_cast; constructor <;>
              linarith, by simpa using hz⟩)
    simp only [mem_ofPred_eq, comp_apply] at h3
    rw [H.t_int hzS] at h3
    simpa using h3
  refine
    ⟨(T x).im, hm0.1, fun w hw hwm => ?_⟩
      -- a low point with a low image
  obtain ⟨O, o1, o2, o3⟩ := H.F.e_near hm0.1
  obtain ⟨ε, e1, e2⟩ :=
    H.F₁.e_low _ (H.cont.isOpen_inter_preimage H.F₁.d_open o1) fun z hz =>
      ⟨H.F₁.sub hz, o2 (H.core hz)⟩
  have hpos : 0 < min ε e := lt_min e1 he
  set ζ : ℂ := ((min ε e / 2 : ℝ) : ℂ) * I with hζ
  have hζi : ζ.im = min ε e / 2 := by simp only [hζ, im_ofReal_mul, I_im, mul_one]
  have hζe : ζ.im < e := by rw [hζi]; have := min_le_right ε e; linarith
  have hζS : ζ ∈ S h₁ := ⟨by rw [hζi]; positivity, hζe.trans he'⟩
  have h1 := (e2 ζ hζS (by rw [hζi]; have := min_le_left ε e; linarith)).2
  rw [mem_preimage, H.t_lift ζ hζS] at h1
  obtain ⟨z, hz, hz', e3⟩ := o3 _ h1 (H.F.e_maps (H.t_maps hζS)).2
  obtain ⟨n, hn⟩ := H.F.e_inj z hz _ (H.t_maps hζS) e3
  have h2 : (T ζ).im < (T x).im := by rw [hn]; simpa using hz'
  by_contra! hcon
  have hsub : S (T x).im ⊆ S h := S_mono hm0.2.le
  obtain ⟨u, hu, hu'⟩ :=
    (convex_S (T x).im).isPreconnected.intermediate_value
      (⟨(H.t_maps hζS).1, h2⟩ : T ζ ∈ S (T x).im) (⟨hw.1, hwm⟩ : w ∈ S (T x).im) (f :=
      fun w => (R w).im) (continuous_im.comp_continuousOn (r1.mono hsub))
      ⟨by simp only [r4 ζ hζS]; exact hζe.le, hcon⟩
  have := hline _ hu'
  rw [r3 u (hsub hu)] at this
  exact absurd hu.2 (not_lt.2 this)

/-- **the lift is proper** -/
theorem lift_proper {A : Set ℂ} (hA : IsCompact A) (hAD : A ⊆ D) : IsCompact (D₁ ∩ Gl ⁻¹' A) := by
  obtain ⟨R, r1, r2, r3, r4⟩ := H.strip_inv
  have hh := H.F.ac.h_pos; have hh₁ := H.F₁.ac.h_pos
  -- `A` is below some height
  have : Nonempty (Ioo 0 h) := ⟨⟨h / 2, by constructor <;> linarith⟩⟩
  obtain ⟨⟨b, hb0, hb⟩, hbA⟩ := hA.elim_directed_cover (fun t : Ioo 0 h => K' ∪ E '' S t)
      (fun t => ann_open H.F.e_ac t.property.1 t.property.2.le) (fun y hy => by
      by_cases h1 : y ∈ K'
      · exact mem_iUnion.2 ⟨⟨h / 2, by constructor <;> linarith⟩, .inl h1⟩
      · obtain ⟨z, hz, rfl⟩ := H.F.e_onto' (hAD hy) h1
        refine mem_iUnion.2 ⟨⟨(z.im + h) / 2, by constructor <;> linarith [hz.1, hz.2]⟩, .inr ⟨z,
            ⟨hz.1, ?_⟩, rfl⟩⟩
        change z.im < (z.im + h) / 2; linarith [hz.2])
    (fun a b => ⟨⟨max a b, lt_max_of_lt_left a.property.1, max_lt a.property.2 b.property.2⟩,
        union_subset_union_right
        _ (image_mono (S_mono (le_max_left _ _))), union_subset_union_right _ (image_mono (S_mono
        (le_max_right _ _)))⟩)
  obtain ⟨m, m1, m2⟩ := H.inv_low r1 r3 r4 (e := h₁ / 2) (by linarith) (by linarith)
  obtain ⟨M, M1, M2⟩ := H.inv_mid r1 r2 r3 r4 m1 hb
  have hM : max M (h₁ / 2) < h₁ := max_lt M1 (by linarith)
  set Q := K₁' ∪ E₁ '' {z | 0 < z.im ∧ z.im ≤ max M (h₁ / 2)} with hQ
  have hQD : Q ⊆ D₁ := union_subset H.F₁.sub (by rintro _ ⟨z, hz, rfl⟩; exact (H.F₁.e_maps ⟨hz.1,
      hz.2.trans_lt hM⟩).1)
  have hQc : IsCompact Q := isCompact_of_isClosed_isBounded (ann_closed H.F₁.e_ac H.F₁.cpt le_rfl
      hM) (H.F₁.bdd.subset hQD)
  have e : D₁ ∩ Gl ⁻¹' A = Q ∩ Gl ⁻¹' A := by
    refine Subset.antisymm (fun x hx => ⟨?_, hx.2⟩) fun x hx => ⟨hQD hx.1, hx.2⟩
    by_cases h1 : x ∈ K₁'
    · exact .inl h1
    · obtain ⟨z, hz, rfl⟩ := H.F₁.e_onto' hx.1 h1
      have h2 := hbA hx.2
      rw [H.t_lift z hz] at h2
      obtain ⟨y, hy, e⟩ := h2.resolve_left (H.F.e_maps (H.t_maps hz)).2
      have hy' : y ∈ S h := ⟨hy.1, lt_trans hy.2 hb⟩
      obtain ⟨n, hn⟩ := H.F.e_inj y hy' _ (H.t_maps hz) e
      have h3 : (T z).im < b := by rw [hn]; simpa using hy.2
      refine .inr ⟨z, ⟨hz.1, ?_⟩, rfl⟩
      rw [← r4 z hz]
      rcases lt_or_ge (T z).im m with h4 | h4
      · exact (m2 _ (H.t_maps hz) h4).le.trans (le_max_right _ _)
      · exact (M2 _ h4 h3.le).trans (le_max_left _ _)
  rw [e]
  exact hQc.of_isClosed_subset ((H.cont.mono hQD).preimage_isClosed_of_isClosed hQc.isClosed
      hA.isClosed) inter_subset_left

/-- **the lift is at most two to one**, if it is so near `K₁'` -/
theorem lift_two {N : Set ℂ} (hN : IsOpen N) (hKN : K₁' ⊆ N)
    (h2 : ∀ w, {z ∈ N | Gl z = w}.encard ≤ 2) (w : ℂ) : {z ∈ D₁ | Gl z = w}.encard ≤ 2 :=
  by
  obtain ⟨R, r1, r2, r3, r4⟩ := H.strip_inv
  have hh := H.F.ac.h_pos; have hh₁ := H.F₁.ac.h_pos
  by_cases hwK : w ∈ K'
  · refine
      (encard_le_encard (s := {z ∈ D₁ | Gl z = w}) (t := {z ∈ N | Gl z = w}) fun z hz =>
            ⟨hKN ?_, hz.2⟩).trans
        (h2 w)
    by_contra h1
    obtain ⟨ζ, hζ, rfl⟩ := H.F₁.e_onto' hz.1 h1
    exact
      (H.F.e_maps (H.t_maps hζ)).2 (H.t_lift ζ hζ ▸ (show Gl (E₁ ζ) = w from hz.2) ▸ hwK)
  by_cases hwD : w ∈ D
  swap
  · rw [show {z ∈ D₁ | Gl z = w} = ∅ from
        eq_empty_of_forall_notMem fun z hz => hwD (hz.2 ▸ H.maps hz.1)];
    simp
  have hd := H.d_ne r2 r3 r4
  have hE : ∀ ω ∈ S h, Gl (E₁ (R ω)) = E ω := fun ω hω => by
    rw [H.t_lift _ (r2 hω), r3 ω hω]
      -- `|d| ≤ 2`
  have hd2 : |d| ≤ 2 := by
    obtain ⟨ε, e1, e2⟩ := H.F₁.e_low N hN hKN
    have hpos : 0 < min ε (h₁ / 2) := lt_min e1 (by linarith)
    obtain ⟨m, m1, m2⟩ :=
      H.inv_low r1 r3 r4 (e := min ε (h₁ / 2)) hpos
        ((min_le_right _ _).trans_lt (by linarith))
    have hpos' : 0 < min m h := lt_min m1 hh
    set ω : ℂ := ((min m h / 2 : ℝ) : ℂ) * I with hω
    have hωi : ω.im = min m h / 2 := by simp only [hω, im_ofReal_mul, I_im, mul_one]
    have hj : ∀ j : ℤ, ω + j ∈ S h ∧ (ω + j).im < m := fun j =>
      by
      have k1 := min_le_left m h; have k2 := min_le_right m h
      have k3 : (ω + j).im = min m h / 2 := by rw [add_im, intCast_im, add_zero, hωi]
      exact ⟨⟨by rw [k3]; positivity, by rw [k3]; linarith⟩, by rw [k3]; linarith⟩
    have hz : ∀ j : ℤ, E₁ (R (ω + j)) ∈ {z ∈ N | Gl z = E ω} := fun j =>
      ⟨e2 _ (r2 (hj j).1) ((m2 _ (hj j).1 (hj j).2).trans_le (min_le_left _ _)), by
        rw [hE _ (hj j).1]; exact H.F.e_int (by simpa using (hj 0).1) j⟩
    have hne : ∀ i j : ℤ, E₁ (R (ω + i)) = E₁ (R (ω + j)) → d ∣ i - j := fun i j e =>
      by
      obtain ⟨n, hn⟩ := H.F₁.e_inj _ (r2 (hj j).1) _ (r2 (hj i).1) e.symm
      have h3 := congrArg T hn
      rw [r3 _ (hj i).1, H.t_int (r2 (hj j).1), r3 _ (hj j).1] at h3
      have h4 : ((i - j : ℤ) : ℂ) = ((n * d : ℤ) : ℂ) := by push_cast; linear_combination h3
      exact ⟨n, by rw [mul_comm]; exact_mod_cast h4⟩
    by_contra! hcon
    have hnd : ∀ k : ℤ, k ≠ 0 → |k| ≤ 2 → ¬d ∣ k := fun k k1 k2 k3 => by
      have := Int.le_of_dvd (abs_pos.2 k1) ((abs_dvd_abs d k).2 k3); omega
    have h5 :
      ({E₁ (R (ω + (0 : ℤ))), E₁ (R (ω + (1 : ℤ))), E₁ (R (ω + (2 : ℤ)))} : Set ℂ) ⊆
        {z ∈ N | Gl z = E ω} :=
      by
      rintro y (rfl | rfl | rfl)
      exacts [hz 0, hz 1, hz 2]
    have h6 := (encard_le_encard h5).trans (h2 _)
    rw [encard_insert_of_notMem,
      encard_pair fun e => hnd _ (by norm_num) (by norm_num) (hne _ _ e)] at h6
    · norm_num at h6
    · rintro (e | e)
      exacts [hnd _ (by norm_num) (by norm_num) (hne _ _ e),
        hnd _ (by norm_num) (by norm_num) (hne _ _ e)]
  obtain ⟨ω, hω, rfl⟩ := H.F.e_onto' hwD hwK
  have hω' : ∀ j : ℤ, ω + j ∈ S h := fun j => by exact_mod_cast CanonProof.add_mem hω j
  refine
    (encard_le_encard (t := {E₁ (R (ω + (0 : ℤ))), E₁ (R (ω + (1 : ℤ)))}) ?_).trans
      ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
  rintro z ⟨hz, hz'⟩
  obtain ⟨ζ, hζ, rfl⟩ := H.F₁.e_onto' hz fun h1 => hwK (hz' ▸ H.core h1)
  rw [H.t_lift ζ hζ] at hz'
  obtain ⟨j, hj⟩ := H.F.e_inj ω hω _ (H.t_maps hζ) hz'.symm
  have key : E₁ ζ = E₁ (R (ω + (j % d : ℤ))) := by
    rw [← r4 ζ hζ, hj,
      show ω + (j : ℂ) = ω + ((j % d : ℤ) : ℂ) + ((j / d : ℤ) : ℂ) * d
        by
        have h7 : ((j : ℤ) : ℂ) = ((j % d + d * (j / d) : ℤ) : ℂ) := by
          rw [Int.emod_add_mul_ediv]
        rw [h7]; push_cast; ring,
      H.inv_add r2 r3 r4 (hω' _), H.F₁.e_int (r2 (hω' _))]
  have k1 := Int.emod_nonneg j hd; have k2 := Int.emod_lt_abs j hd
  rw [key]
  rcases (by omega : j % d = 0 ∨ j % d = 1) with e | e
  · rw [e]; exact .inl rfl
  · rw [e]; exact .inr rfl

end LiftC
end
end MLC.Fl
