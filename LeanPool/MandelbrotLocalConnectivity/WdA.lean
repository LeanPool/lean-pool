/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TwB
public import LeanPool.MandelbrotLocalConnectivity.FlC
public import LeanPool.MandelbrotLocalConnectivity.TwoCoords
public import LeanPool.MandelbrotLocalConnectivity.FunnelFacts

/-!
# Widths in `𝕍`, lower half: `SchwarzAnn`, `WidthLow`

`notes-review/Bounds-blueprint.md`, package D1.

* `schwarzAnn`: **Schwarz for annuli.** A holomorphic map `T : S h₁ → S h₂` with `T (z + 1) = T z
  + 1` exists only if
  `h₁ ≤ h₂`. No condition at the lower line (unlike `Height.le_of_hol`): the hyperbolic
  translation length `π / h` of
  `z ↦ z + 1` in `S h` does not increase (Schwarz-Pick in the half-plane, `Two.schwarz_pick`).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real UpperHalfPlane

namespace MLC.Wd
open MLC.Funnel MLC.CoverFacts

/-- the statement of the blueprint, section 8 -/
def SchwarzAnn : Prop :=
  ∀ (h₁ h₂ : ℝ) (T : ℂ → ℂ),
    0 < h₁ →
      0 < h₂ →
        DifferentiableOn ℂ T (S h₁) →
          MapsTo T (S h₁) (S h₂) → (∀ z ∈ S h₁, T (z + 1) = T z + 1) → h₁ ≤ h₂

/-- `exp (π z / h)` maps the strip `S h` into the upper half-plane -/
lemma exp_mem_Hp {h : ℝ} (hh : 0 < h) {u : ℂ} (hu : u ∈ S h) : exp ((π / h : ℝ) * u) ∈ Two.Hp := by
  change 0 < (exp _).im
  rw [Complex.exp_im]
  have e : (((π / h : ℝ) : ℂ) * u).im = π / h * u.im := by simp
  rw [e]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by have := hu.1; positivity) ?_)
  calc π / h * u.im < π / h * h := by gcongr; exact hu.2
    _ = π := by field_simp

/-- `h / π · log` maps the upper half-plane into `S h` -/
lemma log_mem_S {h : ℝ} (hh : 0 < h) {w : ℂ} (hw : w ∈ Two.Hp) :
    ((h / π : ℝ) : ℂ) * log w ∈ S h :=
  by
  have hw' : 0 < w.im := hw
  have e : (((h / π : ℝ) : ℂ) * log w).im = h / π * arg w := by simp [log_im]
  have h1 : 0 < arg w :=
    lt_of_le_of_ne (arg_nonneg_iff.2 hw'.le) fun h0 => by
      have := (arg_eq_zero_iff.1 h0.symm).2; linarith
  have h2 : arg w < π := arg_lt_pi_iff.2 (.inr hw'.ne')
  refine ⟨by rw [e]; positivity, ?_⟩
  rw [e]
  calc
    h / π * arg w < h / π * π := by gcongr
    _ = h := by field_simp

/-- `(λ - 1)² / λ` increases on `λ ≥ 1` -/
lemma sq_div_mono {a b : ℝ} (ha : 1 < a) (hab : a < b) : (a - 1) ^ 2 / a < (b - 1) ^ 2 / b := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 (show 1 < a * b by nlinarith))]

/-- **Schwarz for annuli**: a holomorphic map `S h₁ → S h₂` of degree one gives `h₁ ≤ h₂`.
-/
theorem schwarzAnn : SchwarzAnn :=
  by
  intro h₁ h₂ T h1 h2 hT hm hp
  set q : ℂ → ℂ := fun w => exp ((π / h₂ : ℝ) * T (((h₁ / π : ℝ) : ℂ) * log w))
  have hq : DifferentiableOn ℂ q Two.Hp :=
    by
    intro w hw
    have hl : DifferentiableAt ℂ log w :=
      differentiableAt_log (mem_slitPlane_iff.2 (.inr (ne_of_gt hw)))
    have hT' : DifferentiableAt ℂ T (((h₁ / π : ℝ) : ℂ) * log w) :=
      hT.differentiableAt ((isOpen_S h₁).mem_nhds (log_mem_S h1 hw))
    exact ((((hT'.comp w (hl.const_mul _)).const_mul _).cexp)).differentiableWithinAt
  have hqm : MapsTo q Two.Hp Two.Hp := fun w hw =>
    exp_mem_Hp h2
      (hm (log_mem_S h1 hw))
        -- the points `exp (π z / h₁)` for `z = h₁ i / 2` and `z + 1`
  set z₀ : ℂ := ((h₁ / 2 : ℝ) : ℂ) * I
  have hz₀ : z₀ ∈ S h₁ := mid_mem h1
  have hz₁ : z₀ + 1 ∈ S h₁ := ⟨by simpa using hz₀.1, by simpa using hz₀.2⟩
  set l₁ := Real.exp (π / h₁)
  set l₂ := Real.exp (π / h₂)
  have hl₁ : 1 < l₁ := Real.one_lt_exp_iff.2 (by positivity)
  have hl₂ : 1 < l₂ := Real.one_lt_exp_iff.2 (by positivity)
  have hback : ∀ z ∈ S h₁, ((h₁ / π : ℝ) : ℂ) * log (exp ((π / h₁ : ℝ) * z)) = z :=
    fun z hz =>
    by
    have e : (((π / h₁ : ℝ) : ℂ) * z).im = π / h₁ * z.im := by simp
    have h3 : π / h₁ * z.im < π := by
      calc
        π / h₁ * z.im < π / h₁ * h₁ := by gcongr; exact hz.2
        _ = π := by field_simp
    rw [log_exp (by rw [e]; have := hz.1; nlinarith [Real.pi_pos, div_pos Real.pi_pos h1])
        (by rw [e]; exact h3.le)]
    rw [← mul_assoc, ← ofReal_mul, div_mul_div_comm, mul_comm h₁ π,
      div_self (by positivity), ofReal_one, one_mul]
  set a : ℍ := ⟨exp ((π / h₁ : ℝ) * z₀), exp_mem_Hp h1 hz₀⟩
  set b : ℍ := ⟨exp ((π / h₁ : ℝ) * (z₀ + 1)), exp_mem_Hp h1 hz₁⟩
  have hsp := Two.schwarz_pick hq hqm a b
  set u : ℂ := exp ((π / h₂ : ℝ) * T z₀)
  have hu : 0 < u.im := exp_mem_Hp h2 (hm hz₀)
  have hqa : q a = u := by simp only [q, a]; rw [hback z₀ hz₀]
  have hqb : q b = u * l₂ := by
    simp only [q, b]; rw [hback _ hz₁, hp z₀ hz₀, mul_add, exp_add, mul_one]
    simp [u, l₂, ofReal_exp]
  have hb : (b : ℂ) = a * l₁ := by
    simp only [a, b]; rw [mul_add, exp_add, mul_one]; simp [l₁, ofReal_exp]
  have ha : (a : ℂ).im = 1 := by
    simp only [a, z₀, Complex.exp_im]
    have e : (((π / h₁ : ℝ) : ℂ) * (((h₁ / 2 : ℝ) : ℂ) * I)).re = 0 := by simp
    have e' : (((π / h₁ : ℝ) : ℂ) * (((h₁ / 2 : ℝ) : ℂ) * I)).im = π / 2 := by
      simp
      field_simp
    rw [e, e', Real.exp_zero, Real.sin_pi_div_two, one_mul]
  have ha' : (a : ℂ).re = 0 :=
    by
    simp only [a, z₀, Complex.exp_re]
    have e' : (((π / h₁ : ℝ) : ℂ) * (((h₁ / 2 : ℝ) : ℂ) * I)).im = π / 2 := by
      simp
      field_simp
    rw [e', Real.cos_pi_div_two, mul_zero]
  -- Hyperbolic cosine of the two distances.
  have hc :=
    Real.cosh_le_cosh.2
      ((abs_of_nonneg dist_nonneg).trans_le (hsp.trans (abs_of_nonneg dist_nonneg).symm.le))
  rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist] at hc
  simp only [← UpperHalfPlane.coe_im] at hc
  rw [hqa, hqb, hb, dist_eq_norm, dist_eq_norm] at hc
  have e1 : u - u * l₂ = u * ((1 - l₂ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (a : ℂ) - a * l₁ = a * ((1 - l₁ : ℝ) : ℂ) := by push_cast; ring
  have na : ‖(a : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply, ha, ha'];
    ring
  rw [e1, e2, norm_mul, norm_mul, norm_real, norm_real, na, Real.norm_eq_abs,
    Real.norm_eq_abs] at hc
  have imul : ∀ (v : ℂ) (r : ℝ), (v * r).im = v.im * r := fun v r => by simp
  rw [imul, imul, ha] at hc
  have hnu : u.im ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    nlinarith only [sq_nonneg u.re]
  have key : (l₂ - 1) ^ 2 / l₂ ≤ (l₁ - 1) ^ 2 / l₁ :=
    by
    have k1 : (l₂ - 1) ^ 2 / l₂ ≤ (‖u‖ * |1 - l₂|) ^ 2 / (u.im * (u.im * l₂)) :=
      by
      rw [mul_pow, sq_abs, div_le_div_iff₀ (by linarith) (by positivity)]
      have : (l₂ - 1) ^ 2 = (1 - l₂) ^ 2 := by ring
      rw [this];
      nlinarith [mul_nonneg (sq_nonneg (1 - l₂)) (sub_nonneg.2 hnu), sq_nonneg u.im]
    have k2 : (1 * |1 - l₁|) ^ 2 / (1 * (1 * l₁)) = (l₁ - 1) ^ 2 / l₁ := by
      rw [one_mul, sq_abs, one_mul, one_mul]; ring
    have hc' :
      (‖u‖ * |1 - l₂|) ^ 2 / (2 * u.im * (u.im * l₂)) ≤
        (1 * |1 - l₁|) ^ 2 / (2 * 1 * (1 * l₁)) :=
      by linarith
    have e3 : ∀ X A : ℝ, X / (2 * A) = X / A / 2 := fun X A => by rw [div_div, mul_comm]
    rw [mul_assoc 2, mul_assoc (2 : ℝ) 1, e3, e3] at hc'
    linarith
  by_contra! hlt
  have : l₁ < l₂ := Real.exp_lt_exp.2 (div_lt_div_of_pos_left Real.pi_pos h2 hlt)
  exact absurd key (not_le.2 (sq_div_mono hl₁ this))

/-! ## Annular covers of their images -/

/--
`Height.AnnularCover` in the form `CoverFacts.AC`, for the image of the cover: no condition on `U
∖ 𝒦` (compare `FunnelFacts.AC_of`)
-/
theorem ac_img {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (C : Height.AnnularCover U 𝒦 K₀ h P) :
    AC K₀ (P '' S h) P h := by
  classical
  obtain ⟨hm, cov⟩ := C.cover
  have hh := C.pos
  have hinj : ∀ z ∈ S h, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ S h ∧ InjOn P V := fun z hz =>
    by
    obtain ⟨e, he, heq⟩ := cov.isLocalHomeomorph ⟨z, hz⟩
    refine
      ⟨(↑) '' e.source, (isOpen_S h).isOpenEmbedding_subtypeVal.isOpenMap _ e.open_source,
        ⟨_, he, rfl⟩, by rintro _ ⟨y, -, rfl⟩; exact y.property, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg _ (e.injOn hx hy (by rw [← heq]; exact Subtype.ext hxy))
  refine
    ⟨hh, C.holo, mapsTo_image _ _, fun z hz => ?_, C.period, fun y hy => ?_,
      fun D hD g hg hgm0 y₀ hy a ha hPa => ?_, fun O hO hKO => ?_,
      ⟨h / 2, by positivity, fun z hz w hw h1 h2 h3 =>
        C.collar.inj z ⟨hz.1, h1⟩ w ⟨hw.1, h2⟩ h3⟩,
      fun t ht => ?_⟩
  · obtain ⟨V, v1, v2, v3, v4⟩ := hinj z hz
    exact MLC.Koebe.deriv_ne_zero_of_injOn v1 (C.holo.mono v3) v4 v2
  · obtain ⟨z, hz, rfl⟩ := hy; exact ⟨z, hz, rfl⟩
  · have hgm : MapsTo g D (U \ 𝒦) := fun y hy => by
      obtain ⟨z, hz, e⟩ := hgm0 hy; rw [← e]
      exact hm hz
    have : ContractibleSpace D := hD.contractibleSpace ⟨_, hy⟩
    have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
    obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
      cov.existsUnique_continuousMap_lifts
        (⟨fun y : D => (⟨g y, hgm y.property⟩ : ↥(U \ 𝒦)),
            (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ :
          C(D, ↥(U \ 𝒦)))
        (⟨y₀, hy⟩ : D) ⟨a, ha⟩ (Subtype.ext hPa)
    have h2 : ∀ y : D, P (L y) = g y := fun y => congrArg Subtype.val (congrFun h2 y)
    refine
      ⟨fun y => if h : y ∈ D then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have :
        (D.domRestrict fun y => if h : y ∈ D then (L ⟨y, h⟩ : ℂ) else 0) = fun y =>
          (L y : ℂ) :=
        by ext y; simp [Set.domRestrict]
      rw [this]; exact continuous_subtypeVal.comp L.continuous
    · simp only [hy, dite_true]; exact (L ⟨y, hy⟩).property
    · simp only [hy, dite_true]; rw [h2]
    · simp only [hy, dite_true]; rw [h1]
  · obtain ⟨ε, hε, k⟩ := C.collar.low O hO hKO
    exact
      ⟨min ε (h / 2), by positivity, fun z hz hz' =>
        k z ⟨hz.1, hz'.trans_le (min_le_right _ _)⟩ (hz'.trans_le (min_le_left _ _))⟩
  · have ht' : 0 < min t (h / 4) := by positivity
    refine
      ⟨_, C.collar.nhd _ ht' ((min_le_right _ _).trans_lt (by linarith)), subset_union_left,
        fun u hu huK => ?_⟩
    obtain ⟨z, hz, he⟩ := hu.resolve_left huK
    exact
      ⟨z, ⟨hz.1, hz.2.trans ((min_le_right _ _).trans_lt (by linarith))⟩,
        hz.2.trans_le (min_le_left _ _), he⟩

/-- the range of a covering map is closed (and open) -/
lemma cov_range_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsCoveringMap f) : IsClosed (range f) :=
  by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨-, W, hyW, hWo, -, H, -⟩ := hf y
  refine ⟨W, fun x hx ⟨e, he⟩ => ?_, hWo, hyW⟩
  have := (H ⟨e, by rw [mem_preimage, he]; exact hx⟩).2
  exact hy ⟨this.val, this.property⟩

/--
**The image of an annular cover is a union of components**: a preconnected set in `U ∖ 𝒦` that
meets it lies in it
-/
lemma subset_img {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (C : Height.AnnularCover U 𝒦 K₀ h P)
    {A : Set ℂ} (hA : IsPreconnected A) (hAU : A ⊆ U \ 𝒦) (hne : (A ∩ P '' S h).Nonempty) :
    A ⊆ P '' S h := by
  obtain ⟨hm, cov⟩ := C.cover
  have hR : IsClopen (range hm.restrict) :=
    ⟨cov_range_closed cov, cov.isOpenMap.isOpen_range⟩
  have hs : IsPreconnected (Subtype.val ⁻¹' A : Set ↥(U \ 𝒦)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hAU];
    exact hA
  have hne' : ((Subtype.val ⁻¹' A : Set ↥(U \ 𝒦)) ∩ range hm.restrict).Nonempty := by
    obtain ⟨y, hyA, z, hz, rfl⟩ := hne; exact ⟨⟨P z, hm hz⟩, hyA, ⟨⟨z, hz⟩, rfl⟩⟩
  intro y hy
  obtain ⟨⟨z, hz⟩, e⟩ :=
    hs.subset_isClopen hR hne' (show (⟨y, hAU hy⟩ : ↥(U \ 𝒦)) ∈ Subtype.val ⁻¹' A from hy)
  exact ⟨z, hz, by simpa using congrArg Subtype.val e⟩

/-! ## The lift of a map that is injective near the island -/

/--
**The lift to the annular covers.** `g` maps `Y'` to `Y`, is injective and conformal near `K'`,
and `g K' = K`. Then `g ∘ P' = P ∘ J` with `J` of degree one, respecting the
lower lines (`Tw.Bd`). The argument of `Tw.Imm.exists_lift`. -/
theorem lift_near {K' Y' K Y : Set ℂ} {P' P g : ℂ → ℂ} {h' h : ℝ} (hP' : AC K' Y' P' h')
    (hP : AC K Y P h) (hKY : Disjoint K Y) (hgd : DifferentiableOn ℂ g Y')
    (hgm : MapsTo g Y' Y) {O : Set ℂ} (o1 : IsOpen O) (o2 : K' ⊆ O) (o4 : InjOn g O)
    (od : DifferentiableOn ℂ g O) (oi : ∀ z ∈ O, deriv g z ≠ 0) (himg : g '' K' = K) :
    ∃ J b, Tw.Bd J h' h b ∧ ∀ z ∈ S h', P (J z) = g (P' z) :=
  by
  have hm := hP'.h_pos
  have hgo : ∀ V ⊆ O, IsOpen V → IsOpen (g '' V) := fun V hV ho =>
    isOpen_iff_mem_nhds.2
      (by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := od.analyticAt (o1.mem_nhds (hV hz))
        rw [← h1.hasStrictDerivAt.map_nhds_eq (oi z (hV hz))];
        exact image_mem_map (ho.mem_nhds hz))
  have hE : DifferentiableOn ℂ (fun z => g (P' z)) (S h') :=
    hgd.comp hP'.diff fun z hz => hP'.maps hz
  obtain ⟨J, J1, J2⟩ :=
    hP.lift_LM hKY hm (E := fun z => g (P' z)) hE.continuousOn
      (fun z hz => hgm (hP'.maps hz)) (fun z hz => by simp only [hP'.period z hz])
      (fun V hV hKV =>
        by
        obtain ⟨ε, h1, h2⟩ :=
          hP'.low (O ∩ g ⁻¹' V) (od.continuousOn.isOpen_inter_preimage o1 hV) fun z hz =>
            ⟨o2 hz, hKV (himg ▸ mem_image_of_mem _ hz)⟩
        exact ⟨ε, h1, fun z hz h3 => (h2 z hz h3).2⟩)
      (by
        obtain ⟨ε, h1, h2⟩ := hP'.inj
        obtain ⟨δ, h3, h4⟩ := hP'.low O o1 o2
        exact
          ⟨min ε δ, lt_min h1 h3, fun z hz w hw k1 k2 k3 =>
            h2 z hz w hw (k1.trans_le (min_le_left _ _)) (k2.trans_le (min_le_left _ _))
              (o4 (h4 z hz (k1.trans_le (min_le_right _ _)))
                (h4 w hw (k2.trans_le (min_le_right _ _))) k3)⟩)
      (fun t ht => by
        obtain ⟨V, h1, h2, h3⟩ := hP'.onto t ht
        refine ⟨g '' (V ∩ O), hgo _ inter_subset_right (h1.inter o1), fun x hx => ?_, ?_⟩
        · rw [← himg] at hx; obtain ⟨z, hz, rfl⟩ := hx; exact ⟨z, ⟨h2 hz, o2 hz⟩, rfl⟩
        · rintro _ ⟨z, hz, rfl⟩ h4
          obtain ⟨w, hw, hw', rfl⟩ := h3 z hz.1 fun h => h4 (himg ▸ mem_image_of_mem _ h)
          exact ⟨w, hw, hw', rfl⟩)
      ⟨1, one_pos, hE.mono inter_subset_left⟩
  have hJ : DifferentiableOn ℂ J (S h') := hP.lift_diff (isOpen_S h') hE J1.cont J1.maps J2
  obtain ⟨b, hb⟩ := Tw.exists_bd hm (J := J) (h := h) ⟨hJ, J1.period, J1.maps, J1.lower⟩
  exact ⟨J, b, hb, J2⟩

/-! ## [Dep, Lemma 2], lower half -/

/--
the statement of the blueprint, section 8, with `Fl.Filled`: `Bn` = all bushes of level `n`, `Ci ⊆
Bn ∩ B` one of them; `h₁` is the height upstairs (in `𝕍 = D`), `h₂` in `V`
-/
def WidthLow : Prop :=
  ∀ (V 𝔅 B : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D B' : Set ℂ) (ρ E : ℂ → ℂ) (Bn Ci : Set ℂ)
    (h₁ h₂ : ℝ) (P₁ P₂ : ℂ → ℂ),
    Fl.Filled V 𝔅 B h P D B' ρ E →
      Bn ⊆ 𝔅 →
        Ci ⊆ Bn ∩ B →
          Height.AnnularCover D (B' ∩ ρ ⁻¹' Bn) (B' ∩ ρ ⁻¹' Ci) h₁ P₁ →
            Height.AnnularCover V Bn Ci h₂ P₂ → h₁ ≤ h₂

/-- **[Dep, Lemma 2], lower half: `W_i(V) ≤ W_i(𝕍)`.** -/
theorem widthLow : WidthLow :=
  by
  intro V 𝔅 B h P D B' ρ E Bn Ci h₁ h₂ P₁ P₂ F hBn hCi A₁ A₂
  have Y₁ := ac_img A₁
  have Y₂ := ac_img A₂
  obtain ⟨hm₁, -⟩ := A₁.cover
  obtain ⟨hm₂, -⟩ := A₂.cover
  have off : ∀ x ∈ D \ (B' ∩ ρ ⁻¹' Bn), ρ x ∈ V \ Bn := fun x hx =>
    ⟨F.maps hx.1, fun hb => hx.2 ⟨by rw [← F.pre]; exact ⟨hx.1, hBn hb⟩, hb⟩⟩
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  have hci : B' ∩ ρ ⁻¹' Ci ⊆ O := fun x hx =>
    o2
      hx.1
        -- the image of `ρ ∘ P₁` lies in the image of `P₂`
  have into : ∀ z ∈ S h₁, ρ (P₁ z) ∈ P₂ '' S h₂ :=
    by
    have hA : IsPreconnected ((fun z => ρ (P₁ z)) '' S h₁) :=
      (convex_S h₁).isPreconnected.image _
        ((F.holo.continuousOn.comp A₁.holo.continuousOn fun z hz => (hm₁ hz).1))
    refine fun z hz =>
      subset_img A₂ hA (by rintro _ ⟨w, hw, rfl⟩; exact off _ (hm₁ hw)) ?_ ⟨z, hz, rfl⟩
    obtain ⟨O₂, q1, q2, q3⟩ := Y₂.onto 1 one_pos
    obtain ⟨ε, hε, k⟩ :=
      Y₁.low (O ∩ ρ ⁻¹' O₂) ((F.holo.mono o3).continuousOn.isOpen_inter_preimage o1 q1)
        fun x hx => ⟨hci hx, q2 hx.2⟩
    have hz₀ : ((min ε h₁ / 2 : ℝ) : ℂ) * I ∈ S h₁ :=
      S_mono (min_le_right _ _) (mid_mem (lt_min hε A₁.pos))
    have hlow : (((min ε h₁ / 2 : ℝ) : ℂ) * I).im < ε :=
      by simp; linarith [min_le_left ε h₁, lt_min hε A₁.pos]
    have h1 := (k _ hz₀ hlow).2
    obtain ⟨w, hw, -, hw'⟩ := q3 _ h1 fun h2 => (off _ (hm₁ hz₀)).2 (hCi h2).1
    exact ⟨_, ⟨_, hz₀, rfl⟩, ⟨w, hw, hw'⟩⟩
  have hdisj : Disjoint Ci (P₂ '' S h₂) :=
    disjoint_left.2 fun x hx ⟨w, hw, e⟩ => (hm₂ hw).2 (e ▸ (hCi hx).1)
  have himg : ρ '' (B' ∩ ρ ⁻¹' Ci) = Ci := by
    rw [image_inter_preimage, F.img]
    exact inter_eq_right.2 (hCi.trans inter_subset_right)
  obtain ⟨J, b, hb, -⟩ :=
    lift_near Y₁ Y₂ hdisj (F.holo.mono (by rintro _ ⟨w, hw, rfl⟩; exact (hm₁ hw).1))
      (by rintro _ ⟨w, hw, rfl⟩; exact into w hw) o1 hci o4 (F.holo.mono o3)
      (fun z hz => F.imm z (o3 hz)) himg
  exact Height.le_of_hol A₁.pos hb.hol
/-! ## Schwarz for annuli with a degree -/

/--
**Schwarz for annuli, degree `d ≠ 0`**: `T : S h₁ → S h₂` holomorphic with `T (z + 1) = T z + d`
gives `h₁ |d| ≤ h₂`.
-/
theorem schwarzAnn_deg {h₁ h₂ : ℝ} {T : ℂ → ℂ} {d : ℤ} (hd : d ≠ 0) (h1 : 0 < h₁)
    (h2 : 0 < h₂) (hT : DifferentiableOn ℂ T (S h₁)) (hm : MapsTo T (S h₁) (S h₂))
    (hp : ∀ z ∈ S h₁, T (z + 1) = T z + d) : h₁ * |d| ≤ h₂ :=
  by
  have hdc : ((d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have him : ∀ w : ℂ, (w / ((d : ℝ) : ℂ)).im = w.im / d := fun w => div_ofReal_im w d
  have hab : (0 : ℝ) < |(d : ℝ)| := abs_pos.2 hdr
  rcases lt_or_gt_of_ne hdr with hneg | hpos
  · -- `d < 0`: `T / d + i h₂ / |d|`
    set c : ℂ := ((h₂ / |(d : ℝ)| : ℝ) : ℂ) * I
    have :=
      schwarzAnn h₁ (h₂ / |(d : ℝ)|) (fun z => T z / ((d : ℝ) : ℂ) + c) h1 (by positivity)
        ((hT.div_const _).add_const _)
        (fun z hz => by
          have k := hm hz
          have e : (T z / ((d : ℝ) : ℂ) + c).im = (T z).im / d + h₂ / |(d : ℝ)| := by
            rw [add_im, him]; simp [c]
          rw [abs_of_neg hneg] at e ⊢
          have e' : (T z).im / (d : ℝ) + h₂ / -(d : ℝ) = (h₂ - (T z).im) / -(d : ℝ) := by
            rw [show (T z).im / (d : ℝ) = -(T z).im / -(d : ℝ) by rw [neg_div_neg_eq], ←
              add_div];
            ring_nf
          have hn : 0 < -(d : ℝ) := neg_pos.2 hneg
          refine ⟨?_, ?_⟩ <;> rw [e, e']
          · exact div_pos (by linarith [k.2]) hn
          · exact div_lt_div_of_pos_right (by linarith [k.1]) hn)
        (fun z hz =>
          by
          have e1 : (d : ℂ) / ((d : ℝ) : ℂ) = 1 := by
            rw [ofReal_intCast]
            exact div_self (by exact_mod_cast hd)
          simp only [hp z hz]; rw [add_div, e1]; ring)
    rw [le_div_iff₀ hab] at this; rwa [Int.cast_abs]
  · have :=
      schwarzAnn h₁ (h₂ / |(d : ℝ)|) (fun z => T z / ((d : ℝ) : ℂ)) h1 (by positivity)
        (hT.div_const _)
        (fun z hz => by
          have k := hm hz
          rw [abs_of_pos hpos]
          change 0 < (T z / ((d : ℝ) : ℂ)).im ∧
            (T z / ((d : ℝ) : ℂ)).im < h₂ / (d : ℝ)
          rw [him]
          exact ⟨div_pos k.1 hpos, div_lt_div_of_pos_right k.2 hpos⟩)
        (fun z hz => by
          simp only [hp z hz]
          rw [add_div]
          congr 1
          exact div_self hdc)
    rw [le_div_iff₀ hab] at this; rwa [Int.cast_abs]

/-! ## The annular cover is the widest collar -/

/--
**A holomorphic collar of `K` of height `m` in `U ∖ 𝒦` gives `m ≤ h`** for the annular cover of `U
∖ 𝒦` at `K`: the collar lifts with degree one (`AC.lift_LM`),
then `Height.le_of_hol`. -/
theorem collar_le {U 𝒦 K : Set ℂ} {h m : ℝ} {P R : ℂ → ℂ}
    (A : Height.AnnularCover U 𝒦 K h P) (hK : K ⊆ 𝒦) (hm : 0 < m)
    (hR : DifferentiableOn ℂ R (S m)) (hRm : MapsTo R (S m) (U \ 𝒦))
    (hRp : ∀ z ∈ S m, R (z + 1) = R z)
    (hRl : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S m, z.im < ε → R z ∈ O)
    (hRi :
      ∃ ε > 0, ∀ z ∈ S m, ∀ w ∈ S m, z.im < ε → w.im < ε → R z = R w → ∃ n : ℤ, w = z + n)
    (hRo :
      ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ u ∈ O, u ∉ K → ∃ z ∈ S m, z.im < t ∧ R z = u) :
    m ≤ h := by
  have Y := ac_img A
  obtain ⟨hmP, -⟩ := A.cover
  have hdisj : Disjoint K (P '' S h) :=
    disjoint_left.2 fun x hx ⟨w, hw, e⟩ => (hmP hw).2 (e ▸ hK hx)
  have into : MapsTo R (S m) (P '' S h) :=
    by
    refine fun z hz =>
      subset_img A ((convex_S m).isPreconnected.image _ hR.continuousOn)
        (by rintro _ ⟨w, hw, rfl⟩; exact hRm hw) ?_ ⟨z, hz, rfl⟩
    obtain ⟨O, o1, o2, o3⟩ := Y.onto 1 one_pos
    obtain ⟨ε, hε, k⟩ := hRl O o1 o2
    have hz₀ : ((min ε m / 2 : ℝ) : ℂ) * I ∈ S m :=
      S_mono (min_le_right _ _) (mid_mem (lt_min hε hm))
    have hlow : (((min ε m / 2 : ℝ) : ℂ) * I).im < ε :=
      by simp; linarith [min_le_left ε m, lt_min hε hm]
    obtain ⟨w, hw, -, hw'⟩ := o3 _ (k _ hz₀ hlow) fun h1 => (hRm hz₀).2 (hK h1)
    exact ⟨_, ⟨_, hz₀, rfl⟩, ⟨w, hw, hw'⟩⟩
  obtain ⟨J, J1, J2⟩ :=
    Y.lift_LM hdisj hm hR.continuousOn into hRp hRl hRi hRo
      ⟨1, one_pos, hR.mono inter_subset_left⟩
  exact
    Height.le_of_hol hm
      ⟨Y.lift_diff (isOpen_S m) hR J1.cont J1.maps J2, J1.period, J1.maps, J1.lower⟩

/-! ## Lifts through a covering -/

lemma cov_lift {X Y : Set ℂ} {F : ℂ → ℂ} (hm : MapsTo F X Y)
    (cov : IsCoveringMap hm.restrict) {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ}
    (hg : ContinuousOn g C) (hgm : MapsTo g C Y) {y₀ : ℂ} (hy : y₀ ∈ C) {a : ℂ} (ha : a ∈ X)
    (hPa : F a = g y₀) :
    ∃ G, ContinuousOn G C ∧ MapsTo G C X ∧ (∀ y ∈ C, F (G y) = g y) ∧ G y₀ = a := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts
      (⟨fun y : C => (⟨g y, hgm y.property⟩ : ↥Y),
          (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ :
        C(C, ↥Y))
      (⟨y₀, hy⟩ : C) ⟨a, ha⟩ (Subtype.ext hPa)
  have h2 : ∀ y : C, F (L y) = g y := fun y => congrArg Subtype.val (congrFun h2 y)
  refine
    ⟨fun y => if h : y ∈ C then L ⟨y, h⟩ else 0, ?_, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have :
      (C.domRestrict fun y => if h : y ∈ C then (L ⟨y, h⟩ : ℂ) else 0) = fun y =>
        (L y : ℂ) :=
      by ext y; simp [Set.domRestrict]
    rw [this]; exact continuous_subtypeVal.comp L.continuous
  · simp only [hy, dite_true]; exact (L ⟨y, hy⟩).property
  · simp only [hy, dite_true]; rw [h2]
  · simp only [hy, dite_true]; rw [h1]

lemma cov_uniq {X Y : Set ℂ} {F : ℂ → ℂ} (hm : MapsTo F X Y)
    (cov : IsCoveringMap hm.restrict) {C : Set ℂ} (hC : IsPreconnected C) {f g : ℂ → ℂ}
    (hf : ContinuousOn f C) (hg : ContinuousOn g C) (hfm : MapsTo f C X)
    (hgm : MapsTo g C X) (he : ∀ y ∈ C, F (f y) = F (g y)) {y₀ : ℂ} (hy₀ : y₀ ∈ C)
    (h0 : f y₀ = g y₀) : EqOn f g C :=
  by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  have :=
    cov.eq_of_comp_eq (g₁ := fun y : C => (⟨f y, hfm y.property⟩ : ↥X)) (g₂ := fun y : C =>
      (⟨g y, hgm y.property⟩ : ↥X)) ((continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _)
      ((continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _)
      (funext fun y => Subtype.ext (he y y.property)) ⟨y₀, hy₀⟩ (Subtype.ext h0)
  intro y hy
  exact congrArg Subtype.val (congrFun this ⟨y, hy⟩)

/-! ## 2.2 of `Chain.md`: `w_n / 2 ≤ W_i(V) ≤ w_n` -/

/-- **[Br 1, Correction]: `W_j ≤ w_n`.** `F = f^i : U' ∖ F⁻¹𝒦 → V ∖ 𝒦` is a covering (`U' = U_i`,
`𝒦 = 𝔅^n`), injective on a neighbourhood `O` of `Kj = B_j`
with `F (B_j) = K₀ = B_0`. Then the annular cover of `V ∖ 𝒦` at `B_j` is at most as wide as that
at `B_0`: `1/hj ≤ 1/h₀`.
*Proof.* Lift `P₀` through the covering to `Q`, equal to `(F|O)⁻¹ ∘ P₀` near the lower line; `Q`
is a holomorphic collar of `B_j` of height `h₀` in `V ∖ 𝒦`;
`collar_le`. -/
theorem width_le_of_cover {V U' 𝒦 K₀ Kj O : Set ℂ} {F : ℂ → ℂ} {h₀ hj : ℝ} {P₀ Pj : ℂ → ℂ}
    (hU'o : IsOpen U') (hU' : U' ⊆ V) (hinv : U' ∩ 𝒦 ⊆ F ⁻¹' 𝒦) (hFd : DifferentiableOn ℂ F U')
        (hFi : ∀ z ∈ U' \ F ⁻¹' 𝒦, deriv F z ≠ 0)
    (hcov : ∃ hm : MapsTo F (U' \ F ⁻¹' 𝒦) (V \ 𝒦), IsCoveringMap hm.restrict)
    (hKj : Kj ⊆ 𝒦) (o1 : IsOpen O) (o2 : Kj ⊆ O) (o3 : O ⊆ U') (o4 : InjOn F O) (himg : F '' Kj =
        K₀)
    (A₀ : Height.AnnularCover V 𝒦 K₀ h₀ P₀) (Aj : Height.AnnularCover V 𝒦 Kj hj Pj) : h₀ ≤ hj := by
  obtain ⟨hm, cov⟩ := hcov
  have Y₀ := ac_img A₀
  obtain ⟨hm₀, -⟩ := A₀.cover
  have od : DifferentiableOn ℂ F O := hFd.mono o3
  have hinvO : ∀ W, IsOpen W → ∃ σ : ℂ → ℂ, IsOpen (F '' (O ∩ W)) ∧ (∀ x ∈ F '' (O ∩ W),
      σ x ∈ O ∩ W ∧ F (σ x) = x) := fun W hW => by
    obtain ⟨σ, s1, -, s3, s4, -⟩ := Fl.exists_inv (o1.inter hW) (od.mono inter_subset_left)
        (o4.mono inter_subset_left)
    exact ⟨σ, s1, fun x hx => ⟨s3 hx, s4 x hx⟩⟩
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv o1 od o4
  have hK₀ : ∀ W, Kj ⊆ W → K₀ ⊆ F '' (O ∩ W) := fun W hW => himg ▸ image_mono (subset_inter o2 hW)
  obtain ⟨μ₀, hμ₀, k₀⟩ := Y₀.low _ s1 (by simpa using hK₀ univ (subset_univ _))
  set μ := min μ₀ h₀
  have hμ : 0 < μ := lt_min hμ₀ A₀.pos
  have hsub : S μ ⊆ S h₀ := S_mono (min_le_right _ _)
  have hlowμ : ∀ z ∈ S μ, P₀ z ∈ F '' O := fun z hz => k₀ z (hsub hz) (hz.2.trans_le (min_le_left
      _ _))
  have hσX : ∀ z ∈ S μ, σ (P₀ z) ∈ U' \ F ⁻¹' 𝒦 := fun z hz =>
    ⟨o3 (s3 (hlowμ z hz)), fun h => (hm₀ (hsub hz)).2 (by rw [← s4 _ (hlowμ z hz)]; exact h)⟩
  set z₁ : ℂ := ((μ / 2 : ℝ) : ℂ) * I
  have hz₁ : z₁ ∈ S μ := mid_mem hμ
  obtain ⟨Q, q1, q2, q3, q4⟩ := cov_lift hm cov (convex_S h₀) A₀.holo.continuousOn hm₀ (hsub hz₁)
      (hσX z₁ hz₁) (s4 _ (hlowμ z₁ hz₁))
  have hQσ : EqOn Q (fun z => σ (P₀ z)) (S μ) := cov_uniq hm cov (convex_S μ).isPreconnected
      (q1.mono hsub)
    (s2.continuousOn.comp (A₀.holo.continuousOn.mono hsub) hlowμ) (q2.mono_left hsub)
        hσX (fun y hy => by rw [q3 y (hsub hy), s4 _ (hlowμ y hy)]) hz₁ q4
  have hadd : ∀ {m : ℝ} {z : ℂ}, z ∈ S m → z + 1 ∈ S m := fun hz => Fl.add_one_mem hz
  have hper : ∀ z ∈ S h₀, Q (z + 1) = Q z := by
    have := cov_uniq hm cov (convex_S h₀).isPreconnected (q1.comp (by fun_prop) fun z hz => hadd
        hz) q1 (fun z hz => q2 (hadd hz)) q2
      (fun y hy => by change F (Q (y + 1)) = F (Q y); rw [q3 _ (hadd hy), q3 y hy, A₀.period y hy])
          (hsub hz₁)
      (by
        change Q (z₁ + 1) = Q z₁
        rw [hQσ (hadd hz₁), hQσ hz₁]
        simp only [A₀.period z₁ (hsub hz₁)])
    exact fun z hz => this hz
  have hQd : DifferentiableOn ℂ Q (S h₀) := Harnack.differentiableOn_of_lift (isOpen_S h₀)
      A₀.holo q1 q3
    fun s hs => ⟨deriv F (Q s), hFi _ (q2 hs), (hFd.analyticAt (hU'o.mem_nhds (q2
        hs).1)).hasStrictDerivAt⟩
  -- `Q` is a collar of `Kj`
  refine collar_le Aj hKj A₀.pos hQd (fun z hz => ⟨hU' (q2 hz).1, fun h => (q2 hz).2 (hinv ⟨(q2
      hz).1, h⟩)⟩) hper ?_ ?_ ?_
  · intro W hW hKW
    obtain ⟨τ, t1, t2⟩ := hinvO W hW
    obtain ⟨ε, hε, k⟩ := Y₀.low _ t1 (hK₀ W hKW)
    refine ⟨min ε μ, lt_min hε hμ, fun z hz hz' => ?_⟩
    have hzμ : z ∈ S μ := ⟨hz.1, hz'.trans_le (min_le_right _ _)⟩
    have h1 := t2 _ (k z hz (hz'.trans_le (min_le_left _ _)))
    rw [hQσ hzμ]; change σ (P₀ z) ∈ W; rw [← h1.2, s5 _ h1.1.1]; exact h1.1.2
  · obtain ⟨ε, hε, i⟩ := Y₀.inj
    exact ⟨ε, hε, fun z hz w hw h1 h2 h3 => i z hz w hw h1 h2 (by rw [← q3 z hz, ← q3 w hw, h3])⟩
  · intro t ht
    obtain ⟨W₀, w1, w2, w3⟩ := Y₀.onto (min t μ) (lt_min ht hμ)
    refine ⟨O ∩ F ⁻¹' W₀, od.continuousOn.isOpen_inter_preimage o1 w1, fun x hx => ⟨o2 hx,
        w2 (himg ▸ mem_image_of_mem F hx)⟩, fun u hu huK => ?_⟩
    have hFu : F u ∉ K₀ := fun h => by
      rw [← himg] at h; obtain ⟨v, hv, e⟩ := h; exact huK (o4 (o2 hv) hu.1 e ▸ hv)
    obtain ⟨z, hz, hzt, e⟩ := w3 _ hu.2 hFu
    have hzμ : z ∈ S μ := ⟨hz.1, hzt.trans_le (min_le_right _ _)⟩
    exact ⟨z, hz, hzt.trans_le (min_le_left _ _), by rw [hQσ hzμ]; simp only [e, s5 u hu.1]⟩

end MLC.Wd
