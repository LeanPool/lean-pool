/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.UzA
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
public import TauCeti.Topology.Covering.LocalSection
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings of plane domains by the disk, II: domains that omit two points

* `DCov.of_cov`: a holomorphic covering map (in the sense of topology) of an open set is a disk
  covering;
* `jcov`: the modular function `j` is a disk covering of `ℂ \ {0, 1728}` by a part of the upper
  half-plane (Tau Ceti: `jQuotient_bijective`, `isCoveringMap_quotientMk_freeLocus`);
* **`exists_dcov`** (uniformization of plane domains): if `Y ⊂ ℂ` is open and omits two points,
  then for each `y ∈ Y` there is a disk covering `P : 𝔻 → Y` with `P 0 = y`.
Only Mathlib and Tau Ceti are used, and no hypotheses.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open MulAction UpperHalfPlane
open scoped MatrixGroups Manifold

namespace MLC.Uz

/--
a continuous lift of a holomorphic function through a holomorphic function without critical points
is holomorphic
-/
lemma hol_lift {D V : Set ℂ} {P F f : ℂ → ℂ} (hD : IsOpen D) (hV : IsOpen V)
    (hP : DifferentiableOn ℂ P V) (hP' : ∀ z ∈ V, deriv P z ≠ 0) (hF : ContinuousOn F D)
    (hFV : MapsTo F D V) (hf : DifferentiableOn ℂ f D) (h : ∀ z ∈ D, P (F z) = f z) :
    DifferentiableOn ℂ F D := fun z hz =>
  by
  have h1 : HasStrictDerivAt P (deriv P (F z)) (F z) :=
    (hP.analyticAt (hV.mem_nhds (hFV hz))).hasStrictDerivAt
  have h2 := h1.to_localInverse (hP' _ (hFV hz))
  have h3 := h1.hasStrictFDerivAt_equiv (hP' _ (hFV hz)) |>.eventually_left_inverse
  have h4 : HasDerivAt f (deriv f z) z := (hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt
  rw [h z hz] at h2
  have hFc : ContinuousAt F z := hF.continuousAt (hD.mem_nhds hz)
  refine
    ((h2.hasDerivAt.comp z h4).congr_of_eventuallyEq
        ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hFc.eventually h3, hD.mem_nhds hz] with w h5 h6
  rw [comp_apply, ← h w h6]; exact h5.symm

/-- a holomorphic covering map is a disk covering -/
theorem DCov.of_cov {V Y : Set ℂ} {P : ℂ → ℂ} (hV : IsOpen V) (hP : DifferentiableOn ℂ P V)
    (hm : MapsTo P V Y) (hc : IsCoveringMap hm.restrict) : DCov V P Y :=
  by
  have hder : ∀ z ∈ V, deriv P z ≠ 0 := fun z hz =>
    by
    obtain ⟨e, he, hee⟩ := hc.isLocalHomeomorph ⟨z, hz⟩
    have h1 : IsOpen (Subtype.val '' e.source) := hV.isOpenMap_subtypeVal _ e.open_source
    refine
      TauCeti.deriv_ne_zero_of_injOn (hP.mono (by rintro _ ⟨x, -, rfl⟩; exact x.property)) h1 ?_
        ⟨⟨z, hz⟩, he, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    refine congrArg Subtype.val (e.injOn hx hy ?_)
    rw [← hee]; exact Subtype.ext hxy
  refine ⟨hP, hm, hder, fun f hf hfm a ha b hb e => ?_⟩
  have hcv := convex_ball (0 : ℂ) 1
  have : ContractibleSpace (ball (0 : ℂ) 1) := hcv.contractibleSpace ⟨a, ha⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := hcv.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    hc.existsUnique_continuousMap_lifts
      (⟨fun y : ball (0 : ℂ) 1 => ⟨f y, hfm y.property⟩,
          (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn).subtype_mk _⟩ :
        C(ball (0 : ℂ) 1, Y))
      ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.ext e)
  classical
  let F : ℂ → ℂ := fun y => if h : y ∈ ball (0 : ℂ) 1 then L ⟨y, h⟩ else 0
  have hF : ∀ y (hy : y ∈ ball (0 : ℂ) 1), F y = L ⟨y, hy⟩ := fun y hy => dite_eq_left hy
  have hFc : ContinuousOn F (ball 0 1) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (ball (0 : ℂ) 1).domRestrict F = fun y => (L y : ℂ) from
        funext fun y => hF y y.property]
    exact continuous_subtypeVal.comp L.continuous
  have hFm : MapsTo F (ball 0 1) V := fun y hy => by rw [hF y hy]; exact (L _).property
  have hFP : ∀ y ∈ ball (0 : ℂ) 1, P (F y) = f y := fun y hy => by
    rw [hF y hy]
    exact congrArg Subtype.val (congrFun h2 ⟨y, hy⟩)
  exact ⟨F, hol_lift isOpen_ball hV hP hder hFc hFm hf hFP, hFm, hFP, by rw [hF a ha, h1]⟩

/-- a biholomorphic map is a disk covering -/
lemma DCov.of_inv {V Y : Set ℂ} {P Q : ℂ → ℂ} (hV : IsOpen V) (hP : DifferentiableOn ℂ P V)
    (hQ : DifferentiableOn ℂ Q Y) (hm : MapsTo P V Y) (hm' : MapsTo Q Y V)
    (h : ∀ z ∈ V, Q (P z) = z) (h' : ∀ z ∈ Y, P (Q z) = z) : DCov V P Y
    where
  diff := hP
  maps := hm
  der _
    hz :=
    TauCeti.deriv_ne_zero_of_injOn hP hV (fun x hx y hy e => by rw [← h x hx, ← h y hy, e])
      hz
  lift f hf hfm a _ b hb
    e :=
    ⟨fun z => Q (f z), hQ.comp hf hfm, fun _ hz => hm' (hfm hz), fun _ hz => h' _ (hfm hz),
      by beta_reduce; rw [← e, h b hb]⟩

/-- **A disk covering is a covering map** (onto an open set) in the sense of topology. -/
theorem DCov.isCov {V Y : Set ℂ} {P : ℂ → ℂ} (hV : IsOpen V) (hY : IsOpen Y)
    (h : DCov V P Y) : IsCoveringMap h.maps.restrict :=
  by
  have hcP : Continuous h.maps.restrict :=
    (continuousOn_iff_continuous_domRestrict.1 h.diff.continuousOn).subtype_mk _
  have : LocallyConnectedSpace Y := hY.locallyConnectedSpace
  refine
    IsCoveringMap.of_isLocallyInjective_of_forall_exists_section hcP (fun z => ?_)
      (T2Space.isSeparatedMap _) fun y => ?_
  · obtain ⟨U, hU, hUi⟩ :=
      (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (h.diff.analyticAt (hV.mem_nhds z.property))).2
        (h.der z z.property)
    obtain ⟨W, hWU, hW, hzW⟩ := _root_.mem_nhds_iff.1 hU
    exact
      ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtypeVal, hzW, fun a ha b hb e =>
        Subtype.ext (hUi (hWU ha) (hWU hb) (congrArg Subtype.val e))⟩
  · obtain ⟨ε, hε, hεY⟩ := Metric.isOpen_iff.1 hY y y.property
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hin : ∀ {x : ℂ}, x ∈ ball (y : ℂ) ε → (x - y) / ε ∈ ball (0 : ℂ) 1 := fun hx => by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hε.le, div_lt_one hε,
        ← dist_eq_norm];
      exact hx
    have hback : ∀ x : ℂ, (y : ℂ) + ε * ((x - y) / ε) = x := fun x => by
      rw [mul_div_cancel₀ _ hε']; ring
    refine
      ⟨Subtype.val ⁻¹' ball (y : ℂ) ε,
        continuous_subtypeVal.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε),
        fun e he => ?_⟩
    obtain ⟨F, h1, h2, h3, h4⟩ :=
      h.lift (fun ζ => (y : ℂ) + ε * ζ) (by fun_prop)
        (fun ζ hζ =>
          hεY
            (by
              rw [mem_ball_zero_iff] at hζ
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
                Real.norm_of_nonneg hε.le];
              nlinarith))
        _ (hin he) e e.property (hback _).symm
    classical
    let s : Y → V := fun x =>
      if hx : (x : ℂ) ∈ ball (y : ℂ) ε then ⟨F ((x - y) / ε), h2 (hin hx)⟩ else e
    have hs :
      ∀ x : Y, ∀ hx : (x : ℂ) ∈ ball (y : ℂ) ε, s x = ⟨F ((x - y) / ε), h2 (hin hx)⟩ :=
      fun x hx => dite_eq_left hx
    refine ⟨s, ?_, fun x hx => ?_, ?_⟩
    · rw [IsInducing.subtypeVal.continuousOn_iff]
      have h5 :
        ContinuousOn (fun x : Y => F (((x : ℂ) - y) / ε))
          (Subtype.val ⁻¹' ball (y : ℂ) ε) :=
        h1.continuousOn.comp (by fun_prop) fun x hx => hin hx
      exact h5.congr fun x hx => by rw [comp_apply, hs x hx]
    · rw [hs x hx]
      exact Subtype.ext ((h3 _ (hin hx)).trans (hback _))
    · rw [hs _ he]; exact Subtype.ext h4

/-! ## 1. The modular function -/

/-- the modular group in `PSL(2, ℝ)` -/
local notation "Γ₁" => (MonoidHom.range psl2zToPSL2R)

/-- `j` on the complex numbers -/
noncomputable def J (z : ℂ) : ℂ := TauCeti.ModularForm.j (ofComplex z)

/-- the part of the upper half-plane without elliptic points -/
def Hs : Set ℂ := {z | 0 < z.im ∧ J z ≠ 0 ∧ J z ≠ 1728}

lemma J_coe (z : ℍ) : J z = TauCeti.ModularForm.j z := by rw [J, ofComplex_apply]

lemma J_diff : DifferentiableOn ℂ J {z | 0 < z.im} :=
  UpperHalfPlane.mdifferentiable_iff.1 TauCeti.ModularForm.j_mdifferentiable

lemma free_iff (z : ℍ) : z ∈ TauCeti.freeLocus Γ₁ ℍ ↔ J z ≠ 0 ∧ J z ≠ 1728 :=
  by
  rw [TauCeti.mem_freeLocus, TauCeti.ModularGroup.stabilizer_psl2zToPSL2RRange_eq_bot_iff,
    J_coe, ← TauCeti.ModularForm.j_ρ, ← TauCeti.ModularForm.j_I, ←
    TauCeti.ModularGroup.jQuotient_mk, ← TauCeti.ModularGroup.jQuotient_mk ρ, ←
    TauCeti.ModularGroup.jQuotient_mk UpperHalfPlane.I,
    TauCeti.ModularGroup.jQuotient_injective.ne_iff,
    TauCeti.ModularGroup.jQuotient_injective.ne_iff]
  exact and_comm

lemma J_rho : J (ρ : ℍ) = 0 := by rw [J_coe, TauCeti.ModularForm.j_ρ]
lemma J_I : J (UpperHalfPlane.I : ℍ) = 1728 := by rw [J_coe, TauCeti.ModularForm.j_I]

lemma isOpen_up : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

lemma J_open {s : Set ℂ} (hs : s ⊆ {z | 0 < z.im}) (ho : IsOpen s) : IsOpen (J '' s) :=
  by
  refine
    ((J_diff.analyticOnNhd isOpen_up).is_constant_or_isOpen
          (convex_halfSpace_im_gt 0).isPreconnected).resolve_left
      ?_ s hs ho
  rintro ⟨w, hw⟩
  have h1 := hw ((ρ : ℍ) : ℂ) (ρ : ℍ).im_pos
  have h2 := hw ((UpperHalfPlane.I : ℍ) : ℂ) (UpperHalfPlane.I : ℍ).im_pos
  rw [J_rho] at h1; rw [J_I, ← h1] at h2; norm_num at h2

lemma isOpen_Hs : IsOpen Hs :=
  by
  have h1 : IsOpen ({z : ℂ | 0 < z.im} ∩ J ⁻¹' {0, 1728}ᶜ) :=
    J_diff.continuousOn.isOpen_inter_preimage isOpen_up (toFinite _).isClosed.isOpen_compl
  convert h1 using 1
  ext z; simp [Hs]

/-- `j` on the free locus -/
noncomputable def jf (z : TauCeti.freeLocus Γ₁ ℍ) : ({0, 1728}ᶜ : Set ℂ) :=
  ⟨J (z : ℍ), by simpa using (free_iff z).1 z.property⟩

lemma jf_eq (a b : TauCeti.freeLocus Γ₁ ℍ) : jf a = jf b ↔ a ∈ orbit Γ₁ b :=
  by
  rw [jf, jf, Subtype.mk.injEq, J_coe, J_coe, ← TauCeti.ModularGroup.jQuotient_mk, ←
    TauCeti.ModularGroup.jQuotient_mk, TauCeti.ModularGroup.jQuotient_injective.eq_iff,
    Quotient.eq, orbitRel_apply]
  constructor
  · rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, hg⟩; exact ⟨g, congrArg Subtype.val hg⟩

lemma jf_cov : IsCoveringMap jf :=
  by
  have hc : Continuous jf :=
    ((TauCeti.ModularForm.j_mdifferentiable.continuous.comp continuous_subtypeVal).congr
          fun z => (J_coe _).symm).subtype_mk
      _
  have ho : IsOpenMap jf := fun s hs =>
    by
    have h1 : IsOpen ((fun z : TauCeti.freeLocus Γ₁ ℍ => ((z : ℍ) : ℂ)) '' s) :=
      by
      rw [← image_image (fun z : ℍ => (z : ℂ)) (fun z : TauCeti.freeLocus Γ₁ ℍ => (z : ℍ))]
      exact
        UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
          ((TauCeti.isOpen_freeLocus Γ₁ ℍ).isOpenMap_subtypeVal _ hs)
    have h2 := J_open (by rintro _ ⟨z, -, rfl⟩; exact (z : ℍ).im_pos) h1
    rw [image_image] at h2
    rw [show
        jf '' s = Subtype.val ⁻¹' ((fun z : TauCeti.freeLocus Γ₁ ℍ => J ((z : ℍ) : ℂ)) '' s)
        from by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, h⟩; exact ⟨z, hz, Subtype.ext h⟩]
    exact h2.preimage continuous_subtypeVal
  have hs : Surjective jf := fun w =>
    by
    obtain ⟨p, hp⟩ := TauCeti.ModularGroup.jQuotient_bijective.2 w
    induction p using Quotient.inductionOn with
    | _ z
    rw [TauCeti.ModularGroup.jQuotient_mk, ← J_coe] at hp
    have hw : (w : ℂ) ≠ 0 ∧ (w : ℂ) ≠ 1728 :=
      by
      have h1 := w.property
      rwa [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h1
    exact ⟨⟨z, (free_iff z).2 (by rw [hp]; exact hw)⟩, Subtype.ext hp⟩
  have h : IsQuotientCoveringMap jf Γ₁ :=
    { toIsQuotientMap := ho.isQuotientMap hc hs
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := fun {a b} => jf_eq a b
      disjoint := (TauCeti.isQuotientCoveringMap_quotientMk_freeLocus Γ₁ ℍ).disjoint }
  exact h.isCoveringMap

/-- **`j` is a disk covering of the plane without two points.** -/
theorem jcov : DCov Hs J ({0, 1728}ᶜ) :=
  by
  have hm : MapsTo J Hs ({0, 1728}ᶜ) := fun z hz => by simpa using hz.2
  let e : Hs ≃ₜ TauCeti.freeLocus Γ₁ ℍ :=
    { toFun := fun z => ⟨⟨z, z.property.1⟩, (free_iff _).2 z.property.2⟩
      invFun := fun w => ⟨((w : ℍ) : ℂ), (w : ℍ).im_pos, (free_iff w).1 w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 continuous_subtypeVal).subtype_mk
          _
      continuous_invFun :=
        (UpperHalfPlane.continuous_coe.comp continuous_subtypeVal).subtype_mk _ }
  exact DCov.of_cov isOpen_Hs (J_diff.mono fun z hz => hz.1) hm (jf_cov.comp_homeomorph e)

/-! ## 2. Domains that omit two points -/

/-- the Cayley map of the disk to the upper half-plane with `0 ↦ w` -/
noncomputable def Cay (w ζ : ℂ) : ℂ := (w - (starRingEnd ℂ) w * ζ) / (1 - ζ)

lemma one_sub_ne {ζ : ℂ} (h : ζ ∈ ball (0 : ℂ) 1) : 1 - ζ ≠ 0 := fun e => by
  rw [mem_ball_zero_iff, ← sub_eq_zero.1 e, norm_one] at h; exact lt_irrefl _ h

/-- the Cayley map as a disk covering of an open subset of the upper half-plane -/
lemma cay_cov {w : ℂ} (hw : 0 < w.im) {V : Set ℂ} (hV : IsOpen V)
    (hVu : V ⊆ {z | 0 < z.im}) :
    IsOpen (ball 0 1 ∩ Cay w ⁻¹' V) ∧ DCov (ball 0 1 ∩ Cay w ⁻¹' V) (Cay w) V :=
  by
  have hd : DifferentiableOn ℂ (Cay w) (ball 0 1) := fun ζ hζ =>
    by
    have := one_sub_ne hζ
    unfold Cay;
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop) this).differentiableWithinAt
  have ho : IsOpen (ball 0 1 ∩ Cay w ⁻¹' V) :=
    hd.continuousOn.isOpen_inter_preimage isOpen_ball hV
  have hwc : w - (starRingEnd ℂ) w ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hden : ∀ z ∈ V, z - (starRingEnd ℂ) w ≠ 0 := fun z hz h =>
    by
    have h1 := congrArg Complex.im h; have h2 : 0 < z.im := hVu hz
    simp at h1; linarith
  have hinv : ∀ z ∈ V, Cay w ((z - w) / (z - (starRingEnd ℂ) w)) = z := fun z hz =>
    by
    have h1 := hden z hz
    have h2 :
      1 - (z - w) / (z - (starRingEnd ℂ) w) =
        (w - (starRingEnd ℂ) w) / (z - (starRingEnd ℂ) w) :=
      by field_simp; ring
    rw [Cay, h2]; field_simp; ring
  refine
    ⟨ho,
      DCov.of_inv (Q := fun z => (z - w) / (z - (starRingEnd ℂ) w)) ho
        (hd.mono inter_subset_left)
        (fun z hz =>
          ((by fun_prop : DifferentiableAt ℂ (fun z => z - w) z).div (by fun_prop)
              (hden z hz)).differentiableWithinAt)
        (fun z hz => hz.2) (fun z hz => ⟨?_, ?_⟩) (fun ζ hζ => ?_) hinv⟩
  · have h1 := hden z hz
    have h2 : 0 < z.im := hVu hz
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h1), ←
      sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]; nlinarith [mul_pos h2 hw]
  · rw [mem_preimage, hinv z hz]; exact hz
  · have h1 := one_sub_ne hζ.1
    have h2 := hden _ hζ.2
    rw [div_eq_iff h2, Cay]; field_simp; ring

/--
**Uniformization of plane domains.** An open set `Y ⊂ ℂ` that omits two points has, for each `y ∈
Y`, a disk covering `P : 𝔻 → Y` with `P 0 = y`.
-/
theorem exists_dcov {Y : Set ℂ} (hY : IsOpen Y) (hY2 : Yᶜ.Nontrivial) {y : ℂ} (hy : y ∈ Y) :
    ∃ P : ℂ → ℂ, P 0 = y ∧ DCov (ball 0 1) P Y :=
  by
  obtain ⟨a, ha, b, hb, hab⟩ := hY2
  have hk : (b - a) / 1728 ≠ 0 := div_ne_zero (sub_ne_zero.2 hab.symm) (by norm_num)
  set A : ℂ → ℂ := fun z => a + (b - a) / 1728 * z with hA
  have hAc : Continuous A := by fun_prop
  have hAinv : ∀ z, A ((z - a) / ((b - a) / 1728)) = z := fun z =>
    by
    change a + (b - a) / 1728 * ((z - a) / ((b - a) / 1728)) = z
    rw [mul_div_cancel₀ _ hk]; ring
  have hY' : IsOpen (A ⁻¹' Y) := hY.preimage hAc
  have c1 : DCov (A ⁻¹' Y) A Y :=
    DCov.of_inv (Q := fun z => (z - a) / ((b - a) / 1728)) hY' (by fun_prop) (by fun_prop)
      (fun _ hz => hz) (fun z hz => by rw [mem_preimage, hAinv]; exact hz)
      (fun z _ => by
        change (a + (b - a) / 1728 * z - a) / ((b - a) / 1728) = z
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hk])
      fun z _ => hAinv z
  have hsub : A ⁻¹' Y ⊆ ({0, 1728}ᶜ : Set ℂ) := fun z hz h =>
    by
    rcases h with rfl | h
    · exact ha (by simpa [hA] using hz)
    · rw [mem_singleton_iff] at h; subst h
      exact
        hb
          (by
            have : A 1728 = b := by simp only [hA]; ring
            rw [← this]; exact hz)
  have c2 := jcov.restr hsub
  have hV : IsOpen (Hs ∩ J ⁻¹' (A ⁻¹' Y)) :=
    jcov.diff.continuousOn.isOpen_inter_preimage isOpen_Hs hY'
  obtain ⟨w, hwV, hw⟩ : ∃ w ∈ Hs ∩ J ⁻¹' (A ⁻¹' Y), A (J w) = y :=
    by
    obtain ⟨p, hp⟩ :=
      TauCeti.ModularGroup.jQuotient_bijective.2 ((y - a) / ((b - a) / 1728))
    induction p using Quotient.inductionOn with
    | _ z
    rw [TauCeti.ModularGroup.jQuotient_mk, ← J_coe] at hp
    have h1 : A (J z) = y := by rw [hp, hAinv]
    have h2 : J z ∈ A ⁻¹' Y := by rw [mem_preimage, h1]; exact hy
    exact ⟨z, ⟨⟨z.im_pos, by simpa using hsub h2⟩, h2⟩, h1⟩
  obtain ⟨hU, c3⟩ := cay_cov (w := w) hwV.1.1 hV fun z hz => hz.1.1
  have hC0 : Cay w 0 = w := by simp [Cay]
  obtain ⟨P, hP0, c4⟩ :=
    bounded hU inter_subset_left
      ⟨mem_ball_self one_pos, by rw [mem_preimage, hC0]; exact hwV⟩
  exact
    ⟨A ∘ J ∘ Cay w ∘ P, by simp only [comp_apply, hP0, hC0, hw],
      c1.comp hY' isOpen_ball (c2.comp hV isOpen_ball (c3.comp hU isOpen_ball c4))⟩

end MLC.Uz
