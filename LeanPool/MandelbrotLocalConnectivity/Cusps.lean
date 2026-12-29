/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.MetricSpace.Contracting
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.Loop
public import LeanPool.MandelbrotLocalConnectivity.Cylinder
public import Aesop

/-!
# Cusps of a punctured plane, and adding an unseen point

Sections 2 and 3 of the nearly-neutral paper [Jas26d], for `d = 2`, i.e. `P z = z ^ 2 + c` (all
that MLC needs).

ACCEPTED input, the structure `Uniformization` (its only two fields): existence of the cusp
charts, and the hyperbolic
area `2 π (#E - 1)` of `ℂ \ E` (Gauss–Bonnet). There is no NEW hypothesis. The lifting property of
the charts, monotonicity,
Schwarz–Pick, uniqueness of charts up to rotation, the covering step (2.5), and the fact that
charts are local
isometries are proved.

| paper | here |
|---|---|
| Lemma 2.1 (a), (b) | `lemma_2_1_a`, `CuspChart.lemma_2_1_b`, `lemma_2_1_b_disjoint` |
| Lemma 2.1 (c) | `HempelBound` (statement only; quoted literature, not used here) |
| Lemma 2.2 | `lemma_2_2_a` (2.1), `lemma_2_2_b` and `lemma_2_2_c` (2.2) |
| Lemma 2.3 | `lemma_2_3` |
| Lemma 2.4 | `lemma_2_4_a` (2.3), `lemma_2_4_b_sets`, `lemma_2_4_b` (2.4) |
| Lemma 2.5 | `lemma_2_5` |
| Proposition 2.6 | `prop_2_6`, `prop_2_6_quant` |
| Lemma 3.1 | `lemma_3_1` |
| Proposition 3.2 | `prop_3_2`, `prop_3_2_quant` |
| Lemma 3.3 | `lemma_3_3`, `lemma_3_3'` |
| Proposition 3.4 | `prop_3_4`, `prop_3_4_quant` |
| Proposition 3.5 | `prop_3_5` |

Differences in the proofs: Rouché's theorem is replaced by a fixed point argument; Lemma 2.3
compares all charts with the
chart of `ℂ \ {0, 1}` instead of using Montel's theorem; Lemma 3.1 uses four-point sums instead of
Laplacians; Proposition
3.5 uses `entire_rigid` instead of the great Picard theorem. The rotation `ζ` of a lift is kept
instead of being
normalized to `1`. All constants are chosen before `E`, `V`, the cycle and its period.
-/

@[expose] public section

namespace MLC.Cusp

section PartA

open Set Filter Topology Metric
open scoped Real unitInterval

/-! ## 1. Lifting through coverings of plane domains -/

/-- `q` restricted to the open set `U` is holomorphic and covers `X`. -/
structure Cov (q : ℂ → ℂ) (U X : Set ℂ) : Prop where
  isOpen : IsOpen U
  diff : DifferentiableOn ℂ q U
  cover : IsCoveringMapOn (U.domRestrict q) X

lemma Cov.exists_injOn {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {u : ℂ} (hu : u ∈ U)
    (hX : q u ∈ X) :
    ∃ V, IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧ InjOn q V := by
  obtain ⟨e, he, hq⟩ := h.cover.isLocalHomeomorphOn ⟨u, hu⟩ hX
  refine ⟨Subtype.val '' e.source, h.isOpen.isOpenMap_subtypeVal _ e.open_source, ⟨_, he, rfl⟩,
      ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have : e x = e y := by rw [← hq]; exact hxy
    rw [e.injOn hx hy this]

lemma Cov.deriv_ne {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {u : ℂ} (hu : u ∈ U) (hX : q u ∈ X) :
    deriv q u ≠ 0 := by
  obtain ⟨V, hV, huV, hVU, hinj⟩ := h.exists_injOn hu hX
  exact Koebe.deriv_ne_zero_of_injOn hV (h.diff.mono hVU) hinj huV

/-- Homotopy lifting, for functions with values in the plane. -/
lemma Cov.homotopy {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {A : Type*} [TopologicalSpace A]
    {H : I × A → ℂ} (hH : Continuous H) (hHX : ∀ x, H x ∈ X) {f₀ : A → ℂ} (hf₀ : Continuous f₀)
    (hf₀U : ∀ a, f₀ a ∈ U) (h0 : ∀ a, H (0, a) = q (f₀ a)) :
    ∃ K : I × A → ℂ, Continuous K ∧ (∀ x, K x ∈ U) ∧ (∀ x, q (K x) = H x) ∧
      (∀ a, K (0, a) = f₀ a) ∧ ∀ a, (∀ t, H (t, a) = H (0, a)) → ∀ t, K (t, a) = f₀ a := by
  have cov := h.cover.isCoveringMap_restrictPreimage
  have hmem : ∀ a, U.domRestrict q ⟨f₀ a, hf₀U a⟩ ∈ X := fun a => by
    change q (f₀ a) ∈ X; rw [← h0]; exact hHX _
  let H' : C(I × A, X) := ⟨fun x => ⟨H x, hHX x⟩, hH.subtype_mk _⟩
  let f' : C(A, U.domRestrict q ⁻¹' X) := ⟨fun a => ⟨⟨f₀ a, hf₀U a⟩, hmem a⟩,
    (hf₀.subtype_mk _).subtype_mk _⟩
  have H0 : ∀ a, H' (0, a) = X.restrictPreimage (U.domRestrict q) (f' a) := fun a => Subtype.ext
      (h0 a)
  have hl : ∀ x, q ((cov.liftHomotopy H' f' H0 x).val.val) = H x := fun x =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H' f' H0) x)
  have hz : ∀ a, (cov.liftHomotopy H' f' H0 (0, a)) = f' a := cov.liftHomotopy_zero H' f' H0
  refine ⟨fun x => (cov.liftHomotopy H' f' H0 x).val.val, by fun_prop, fun x => (cov.liftHomotopy H'
      f' H0 x).val.property,
    hl, fun a => by simp only [hz]; rfl, fun a ha t => ?_⟩
  have h2 : (fun t : I => cov.liftHomotopy H' f' H0 (t, a)) = fun _ => f' a := by
    refine cov.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0 (hz a)
    funext t
    have := congrFun (cov.liftHomotopy_lifts H' f' H0) (t, a)
    simp only [Function.comp_apply] at this ⊢
    rw [this, ← H0]
    exact Subtype.ext (ha t)
  have := congrFun h2 t
  simp only at this ⊢
  rw [this]; rfl

/-- Lifting a holomorphic map from a convex open set. -/
theorem Cov.lift {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hc : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hfX : MapsTo f Ω X) {z₀ b : ℂ} (hz₀ : z₀ ∈ Ω)
        (hb : b ∈ U)
    (hqb : q b = f z₀) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ MapsTo F Ω U ∧ (∀ z ∈ Ω, q (F z) = f z) ∧ F z₀ = b := by
  have hmem : ∀ x : I × Ω, z₀ + ((x.1 : ℝ) : ℂ) * (x.2 - z₀) ∈ Ω := fun x => by
    have := hc hz₀ x.2.property (sub_nonneg.2 x.1.property.2) x.1.property.1 (by ring)
    convert this using 1
    simp only [Complex.real_smul]; push_cast; ring
  obtain ⟨K, hK, hKU, hqK, -, hKc⟩ := h.homotopy (A := Ω)
    (H := fun x => f (z₀ + ((x.1 : ℝ) : ℂ) * (x.2 - z₀)))
    (hf.continuousOn.comp_continuous (by fun_prop) hmem) (fun x => hfX (hmem x)) (f₀ := fun _ => b)
    continuous_const (fun _ => hb) (fun a => by simp [hqb])
  classical
  let F : ℂ → ℂ := fun z => if hz : z ∈ Ω then K (1, ⟨z, hz⟩) else 0
  have hF : ∀ z (hz : z ∈ Ω), F z = K (1, ⟨z, hz⟩) := fun z hz => dite_eq_left hz
  have hFc : ContinuousOn F Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Ω.domRestrict F = fun z => K (1, z) := funext fun z => hF z z.property
    rw [this]; fun_prop
  have hFq : ∀ z ∈ Ω, q (F z) = f z := fun z hz => by rw [hF z hz, hqK]; simp
  have hFU : MapsTo F Ω U := fun z hz => by rw [hF z hz]; exact hKU _
  refine ⟨F, ?_, hFU, hFq, ?_⟩
  · refine MLC.Harnack.differentiableOn_of_lift hΩ hf hFc hFq fun s hs => ?_
    have h1 : q (F s) ∈ X := by rw [hFq s hs]; exact hfX hs
    exact ⟨_, h.deriv_ne (hFU hs) h1,
      (h.diff.analyticAt (h.isOpen.mem_nhds (hFU hs))).hasStrictDerivAt⟩
  · rw [hF z₀ hz₀]
    exact hKc ⟨z₀, hz₀⟩ (fun t => by simp) 1

/-- Lifting a holomorphic map from a disk, over a puncture: `f` maps the center to `q a ∉ X` and
the rest of the
disk into `X`. This contains the statement that `f` maps small loops to multiples of the
peripheral loop. -/
theorem Cov.lift_puncture {q : ℂ → ℂ} {U X : Set ℂ} (h : Cov q U X) {a : ℂ} (ha : AnalyticAt ℂ q a)
    (ha' : deriv q a ≠ 0) (haX : q a ∉ X) (haU : ∀ᶠ u in 𝓝[≠] a, u ∈ U) {f : ℂ → ℂ} {z₀ : ℂ}
        {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hf0 : f z₀ = q a) (hfX : ∀ z ∈ ball z₀ R,
        z ≠ z₀ → f z ∈ X) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball z₀ R) ∧ (∀ z ∈ ball z₀ R, z ≠ z₀ → F z ∈ U) ∧
      (∀ z ∈ ball z₀ R, q (F z) = f z) ∧ F z₀ = a := by
  have hz0 : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hs := ha.hasStrictDerivAt
  set g := hs.localInverse q (deriv q a) a ha' with hg
  have hga : AnalyticAt ℂ g (q a) := ha.analyticAt_localInverse ha'
  have hgr : ∀ᶠ y in 𝓝 (q a), q (g y) = y := (hs.hasStrictFDerivAt_equiv
      ha').eventually_right_inverse
  have hg0 : g (q a) = a := (hs.hasStrictFDerivAt_equiv ha').eventually_left_inverse.self_of_nhds
  have hfa : AnalyticAt ℂ f z₀ := hf.analyticAt (ball_mem_nhds _ hR)
  have hgf : AnalyticAt ℂ (fun z => g (f z)) z₀ := AnalyticAt.comp (g := g) (by rw [hf0]; exact
      hga) hfa
  have hgf0 : g (f z₀) = a := by rw [hf0, hg0]
  have e1 : ∀ᶠ z in 𝓝 z₀, q (g (f z)) = f z := hfa.continuousAt.eventually (hf0 ▸ hgr)
  have e2 : ∀ᶠ z in 𝓝 z₀, g (f z) ≠ a → g (f z) ∈ U := by
    have : Tendsto (fun z => g (f z)) (𝓝 z₀) (𝓝 a) := by
      have := hgf.continuousAt.tendsto; rwa [hgf0] at this
    have := this.eventually (eventually_nhdsWithin_iff.1 haU)
    exact this
  obtain ⟨ε', hε', hb⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (hgf.eventually_analyticAt.and (ball_mem_nhds z₀ hR))))
  set ε := ε' / 2
  have hε : 0 < ε := half_pos hε'
  have hεb : ∀ z, z ≠ z₀ → ‖z - z₀‖ ≤ ε → g (f z) ∈ U ∧ q (g (f z)) = f z ∧ ContinuousAt (fun z =>
      g (f z)) z := by
    intro z hz hzε
    obtain ⟨h1, h2, h3, h4⟩ := hb z (by rw [mem_ball, dist_eq_norm]; simp only [ε] at hzε; linarith)
    refine ⟨h2 fun h5 => haX ?_, h1, h3.continuousAt⟩
    rw [← h5, h1]; exact hfX z h4 hz
  let A : Set ℂ := ball 0 R \ {0}
  let s : I × A → ℝ := fun x => (1 - x.1) * min 1 (ε / ‖(x.2 : ℂ)‖) + x.1
  have hA : ∀ x : A, 0 < ‖(x : ℂ)‖ := fun x => norm_pos_iff.2 x.property.2
  have hs1 : ∀ x, 0 < s x ∧ s x ≤ 1 := fun x => by
    have h1 : 0 < min 1 (ε / ‖(x.2 : ℂ)‖) := lt_min one_pos (div_pos hε (hA _))
    have h2 : min 1 (ε / ‖(x.2 : ℂ)‖) ≤ 1 := min_le_left _ _
    have h3 := x.1.property.1; have h4 := x.1.property.2
    simp only [s]
    constructor
    · rcases h3.eq_or_lt with h5 | h5
      · rw [← h5]; simpa using h1
      · nlinarith
    · nlinarith
  have hsc : Continuous s := by
    have : Continuous fun x : I × A => ε / ‖(x.2 : ℂ)‖ :=
      continuous_const.div (by fun_prop) fun x => (hA _).ne'
    simp only [s]; fun_prop
  have hmem : ∀ x : I × A, z₀ + (s x : ℂ) * x.2 ∈ ball z₀ R ∧ z₀ + (s x : ℂ) * x.2 ≠ z₀ :=
      fun x => by
    have h1 := hs1 x
    constructor
    · have h2 : ‖(x.2 : ℂ)‖ < R := by simpa using x.2.property.1
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1.1.le]
      nlinarith [hA x.2]
    · simp only [ne_eq, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
      exact ⟨h1.1.ne', x.2.property.2⟩
  have hs0 : ∀ a : A, ‖(s (0, a) : ℂ) * a‖ ≤ ε := fun a => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs1 _).1.le]
    simp only [s, Icc.coe_zero, sub_zero, one_mul, add_zero]
    calc _ ≤ ε / ‖(a : ℂ)‖ * ‖(a : ℂ)‖ := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp [(hA a).ne']
  obtain ⟨K, hK, hKU, hqK, hK0, hKc⟩ := h.homotopy (A := A) (H := fun x => f (z₀ + (s x : ℂ) * x.2))
    (hf.continuousOn.comp_continuous (by fun_prop) fun x => (hmem x).1) (fun x => hfX _ (hmem x).1
        (hmem x).2)
    (f₀ := fun a => g (f (z₀ + (s (0, a) : ℂ) * a)))
    (by
      rw [continuous_iff_continuousAt]
      intro a
      have h1 := (hεb _ (hmem (0, a)).2 (by simpa using hs0 a)).2.2
      exact ContinuousAt.comp (f := fun a : A => z₀ + (s (0, a) : ℂ) * a) h1 (by fun_prop))
    (fun a => (hεb _ (hmem (0, a)).2 (by simpa using hs0 a)).1)
    (fun a => (hεb _ (hmem (0, a)).2 (by simpa using hs0 a)).2.1.symm)
  classical
  let F : ℂ → ℂ := fun z => if hz : z - z₀ ∈ A then K (1, ⟨z - z₀, hz⟩) else a
  have hAm : ∀ z ∈ ball z₀ R, z ≠ z₀ → z - z₀ ∈ A := fun z hz hne =>
    ⟨by simpa [dist_eq_norm] using hz, by simpa [sub_eq_zero] using hne⟩
  have hF : ∀ z (hz : z - z₀ ∈ A), F z = K (1, ⟨z - z₀, hz⟩) := fun z hz => dite_eq_left hz
  have hF0 : F z₀ = a := dite_eq_right (by simp [A])
  have hFU : ∀ z ∈ ball z₀ R, z ≠ z₀ → F z ∈ U := fun z hz hne => by
    rw [hF z (hAm z hz hne)]; exact hKU _
  have hFq : ∀ z ∈ ball z₀ R, q (F z) = f z := fun z hz => by
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [hF0, hf0]
    · rw [hF z (hAm z hz hne), hqK]; simp [s]
  have hFn : ∀ z ∈ ball z₀ R, ‖z - z₀‖ ≤ ε → F z = g (f z) := fun z hz hzε => by
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [hF0, hgf0]
    · have hsa : ∀ t, s (t, ⟨z - z₀, hAm z hz hne⟩) = 1 := fun t => by
        have : min 1 (ε / ‖z - z₀‖) = 1 :=
          min_eq_left ((one_le_div (hA ⟨z - z₀, hAm z hz hne⟩)).2 hzε)
        simp only [s, this]; ring
      rw [hF z (hAm z hz hne), hKc _ (fun t => by simp only [hsa]) 1]
      simp only [hsa]; simp
  have hO : IsOpen (ball z₀ R \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hd : DifferentiableOn ℂ F (ball z₀ R \ {z₀}) := by
    refine MLC.Harnack.differentiableOn_of_lift hO (hf.mono sdiff_subset) ?_
      (fun s hs => hFq s hs.1) fun s hs => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (ball z₀ R \ {z₀}).domRestrict F = fun z : ↥(ball z₀ R \ {z₀}) =>
          K (1, ⟨(z : ℂ) - z₀, hAm z z.property.1 z.property.2⟩) :=
        funext fun z => hF z (hAm z z.property.1 z.property.2)
      rw [this]
      refine hK.comp (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
    · have h1 : q (F s) ∈ X := by rw [hFq s hs.1]; exact hfX s hs.1 hs.2
      exact ⟨_, h.deriv_ne (hFU s hs.1 hs.2) h1,
        (h.diff.analyticAt (h.isOpen.mem_nhds (hFU s hs.1 hs.2))).hasStrictDerivAt⟩
  refine ⟨F, fun z hz => ?_, hFU, hFq, hF0⟩
  rcases eq_or_ne z z₀ with rfl | hne
  · refine (hgf.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [ball_mem_nhds z hR, ball_mem_nhds z hε] with w h1 h2
    exact hFn w h1 (by simpa [dist_eq_norm] using (mem_ball.1 h2).le)
  · exact (hd.differentiableAt (hO.mem_nhds ⟨hz, hne⟩)).differentiableWithinAt

end PartA

section PartB

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 2. Schwarz–Pick -/

/-- The automorphism of the unit disk that maps `0` to `a`. -/
noncomputable def mob (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

lemma mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 + conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h]; simp
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

lemma mob_id (a z : ℂ) : ‖1 + conj a * z‖ ^ 2 - ‖z + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma norm_mob_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 (mob_den ha hz))]
  have h := mob_id a z
  have h1 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma mob_zero (a : ℂ) : mob a 0 = a := by simp [mob]

lemma mapsTo_mob {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢; exact norm_mob_lt ha hz

lemma differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) : DifferentiableOn ℂ (mob a) (ball 0 1) := by
  intro z hz
  have := mob_den ha (mem_ball_zero_iff.1 hz)
  exact DifferentiableAt.differentiableWithinAt (by unfold mob; fun_prop (disch := assumption))

lemma hasDerivAt_mob (a : ℂ) : HasDerivAt (mob a) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
  have h := ((hasDerivAt_id' (0 : ℂ)).add_const a).fun_div
    (((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_add 1) (by simp)
  refine h.congr_deriv ?_
  have := Complex.mul_conj' a
  simp [this]

lemma mob_neg_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : mob a (mob (-a) z) = z := by
  have h1 := mob_den (a := -a) (by simpa using ha) hz
  have h2 := mob_den ha (norm_mob_lt (a := -a) (by simpa using ha) hz)
  have h3 : mob (-a) z * (1 + conj (-a) * z) = z + -a := div_mul_cancel₀ _ h1
  rw [mob, div_eq_iff h2]
  apply mul_right_cancel₀ h1
  simp only [map_neg] at h3 ⊢
  linear_combination (1 - conj a * z) * h3

/-- The pseudohyperbolic distance of the unit disk; the hyperbolic distance is `log ((1 + δ) / (1
- δ))`. -/
noncomputable def pd (a b : ℂ) : ℝ := ‖a - b‖ / ‖1 - conj a * b‖

lemma pd_eq (a b : ℂ) : pd a b = ‖mob (-a) b‖ := by
  rw [pd, mob, norm_div, map_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, norm_sub_rev]

lemma pd_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : pd a b < 1 := by
  rw [pd_eq]; exact norm_mob_lt (by simpa using ha) hb

lemma pd_nonneg (a b : ℂ) : 0 ≤ pd a b := by unfold pd; positivity

lemma pd_comm (a b : ℂ) : pd a b = pd b a := by
  unfold pd
  rw [norm_sub_rev, ← Complex.norm_conj (1 - conj a * b)]
  simp [mul_comm]

lemma pd_zero (a : ℂ) : pd 0 a = ‖a‖ := by simp [pd]

/-- Schwarz–Pick, for two points. -/
lemma pd_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1)
    (ball 0 1)) {a b : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) : pd (F a) (F b) ≤ pd a b := by
  have ha' := mem_ball_zero_iff.1 ha
  have hb' := mem_ball_zero_iff.1 hb
  have hFa := mem_ball_zero_iff.1 (hm ha)
  have hna : ‖-a‖ < 1 := by simpa using ha'
  have hnF : ‖-F a‖ < 1 := by simpa using hFa
  have h1 : DifferentiableOn ℂ (fun z => mob (-F a) (F (mob a z))) (ball 0 1) :=
    (differentiableOn_mob hnF).comp (hF.comp (differentiableOn_mob ha') (mapsTo_mob ha'))
      (hm.comp (mapsTo_mob ha'))
  have h2 : MapsTo (fun z => mob (-F a) (F (mob a z))) (ball 0 1) (ball 0 1) :=
    (mapsTo_mob hnF).comp (hm.comp (mapsTo_mob ha'))
  have h3 := Complex.norm_le_norm_of_mapsTo_ball h1 (h2.mono_right ball_subset_closedBall)
    (by simp [mob_zero]; simp [mob]) (norm_mob_lt hna hb')
  rw [mob_neg_mob ha' hb'] at h3
  rw [pd_eq, pd_eq]; exact h3

/-- Schwarz–Pick, infinitesimal. -/
lemma norm_deriv_le_pick {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0
    1) (ball 0 1)) :
    ‖deriv F 0‖ ≤ 1 - ‖F 0‖ ^ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF0 := mem_ball_zero_iff.1 (hm h00)
  have hnF : ‖-F 0‖ < 1 := by simpa using hF0
  have hpos : 0 < 1 - ‖F 0‖ ^ 2 := by nlinarith [norm_nonneg (F 0)]
  have h1 : DifferentiableOn ℂ (fun z => mob (-F 0) (F z)) (ball 0 1) := (differentiableOn_mob
      hnF).comp hF hm
  have h2 := Complex.norm_deriv_le_one_of_mapsTo_ball h1
    (((mapsTo_mob hnF).comp hm).mono_right (by
      simp only [mob, add_neg_cancel, zero_div]
      exact ball_subset_closedBall)) one_pos
  have h3 : HasDerivAt (mob (-F 0)) (1 - ‖F 0‖ ^ 2 : ℝ)⁻¹ (F 0) := by
    have hd : 1 + conj (-F 0) * F 0 = ((1 - ‖F 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_neg, neg_mul, Complex.conj_mul']; push_cast; ring
    have hd0 : ((1 - ‖F 0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h := ((hasDerivAt_id' (F 0)).add_const (-F 0)).fun_div
      (((hasDerivAt_id' (F 0)).const_mul (conj (-F 0))).const_add 1) (by rw [hd]; exact hd0)
    refine h.congr_deriv ?_
    rw [hd]; field_simp; simp
  have h4 := (h3.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt).deriv
  change deriv (fun z => mob (-F 0) (F z)) 0 = _ at h4
  rw [h4, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀
      hpos, mul_one] at h2
  exact h2

/-- Schwarz–Pick for maps to the right half-plane. -/
lemma half_two_point {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hpos : ∀ z ∈ ball (0 : ℂ)
    1, 0 < (g z).re)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖g z - g 0‖ ≤ ‖z‖ * ‖g z + conj (g 0)‖ ∧ ‖deriv g 0‖ ≤ 2 *
        (g 0).re := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ w ∈ ball (0 : ℂ) 1, g w + conj (g 0) ≠ 0 := fun w hw h => by
    have := congrArg Complex.re h
    simp at this; linarith [hpos w hw, hpos 0 h00]
  set φ : ℂ → ℂ := fun w => (g w - g 0) / (g w + conj (g 0)) with hφ
  have hd : DifferentiableOn ℂ φ (ball 0 1) := (hg.sub_const _).div (hg.add_const _) hne
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hm : MapsTo φ (ball 0 1) (ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff, hφ, norm_div, div_lt_one (norm_pos_iff.2 (hne w hw))]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have h1 := hpos w hw; have h2 := hpos 0 h00
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos h1 h2]
  constructor
  · have := Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) hφ0
      (mem_ball_zero_iff.1 hz)
    rwa [hφ, norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z hz))] at this
  · have h1 := norm_deriv_le_pick hd hm
    have hg0 := (hg.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h2 := ((hg0.sub_const (g 0)).fun_div (hg0.add_const (conj (g 0))) (hne 0 h00)).deriv
    have h3 : g 0 + conj (g 0) = ((2 * (g 0).re : ℝ) : ℂ) := by rw [Complex.add_conj]
    have h4 : 0 < 2 * (g 0).re := by linarith [hpos 0 h00]
    have h5 : ((2 * (g 0).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
    rw [show deriv φ 0 = deriv g 0 / ((2 * (g 0).re : ℝ) : ℂ) by
      rw [hφ, h2, h3]; field_simp; ring, norm_div, Complex.norm_real, Real.norm_of_nonneg h4.le,
          hφ0] at h1
    rw [div_le_iff₀ h4] at h1; simpa using h1

/-- (2.1), analytic part (Carathéodory): `Re g ≥ 0` and `g 0 = κ` real. -/
theorem caratheodory {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hpos : ∀ z ∈ ball (0 : ℂ)
    1, 0 ≤ (g z).re)
    {κ : ℝ} (h0 : g 0 = κ) {t : ℂ} (ht : ‖t‖ < 1) :
    ‖g t - κ‖ ≤ 2 * κ * ‖t‖ / (1 - ‖t‖) ∧ ‖deriv g t‖ ≤ 2 * κ / (1 - ‖t‖) ^ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have htb : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ht
  have h1t : 0 < 1 - ‖t‖ := by linarith
  -- it suffices to treat `g + ε`
  suffices H : ∀ ε : ℝ, 0 < ε → ‖g t - κ‖ ≤ 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) ∧
      ‖deriv g t‖ ≤ 2 * (κ + ε) / (1 - ‖t‖) ^ 2 by
    constructor
    · have hl : Tendsto (fun ε : ℝ => 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖)) (𝓝[>] 0) (𝓝 (2 * κ * ‖t‖ / (1
        - ‖t‖))) := by
        have : Continuous fun ε : ℝ => 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) := by fun_prop
        simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
      exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => (H ε hε).1)
    · have hl : Tendsto (fun ε : ℝ => 2 * (κ + ε) / (1 - ‖t‖) ^ 2) (𝓝[>] 0) (𝓝 (2 * κ / (1 - ‖t‖)
        ^ 2)) := by
        have : Continuous fun ε : ℝ => 2 * (κ + ε) / (1 - ‖t‖) ^ 2 := by fun_prop
        simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
      exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => (H ε hε).2)
  intro ε hε
  have hκ : 0 ≤ κ := by simpa [h0] using hpos 0 h00
  have hκε : 0 < κ + ε := by linarith
  set G : ℂ → ℂ := fun z => g z + ε
  have hG : DifferentiableOn ℂ G (ball 0 1) := hg.add_const _
  have hGp : ∀ z ∈ ball (0 : ℂ) 1, 0 < (G z).re := fun z hz => by
    have := hpos z hz; simp [G]; linarith
  have hG0 : G 0 = ((κ + ε : ℝ) : ℂ) := by simp [G, h0]
  have h1 : ‖g t - κ‖ ≤ 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) := by
    have h2 := (half_two_point hG hGp htb).1
    rw [hG0, Complex.conj_ofReal] at h2
    have h3 : G t - ((κ + ε : ℝ) : ℂ) = g t - κ := by simp [G]
    have h4 : G t + ((κ + ε : ℝ) : ℂ) = (g t - κ) + ((2 * (κ + ε) : ℝ) : ℂ) := by simp [G]; ring
    rw [h3, h4] at h2
    have h5 := norm_add_le (g t - κ) ((2 * (κ + ε) : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 2 * (κ + ε))] at h5
    rw [le_div_iff₀ h1t]
    nlinarith [mul_le_mul_of_nonneg_left h5 (norm_nonneg t)]
  refine ⟨h1, ?_⟩
  have h2 : DifferentiableOn ℂ (fun z => G (mob t z)) (ball 0 1) := hG.comp (differentiableOn_mob
      ht) (mapsTo_mob ht)
  have h3 := (half_two_point h2 (fun z hz => hGp _ (mapsTo_mob ht hz)) h00).2
  have h4 : HasDerivAt (fun z => G (mob t z)) (deriv g t * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.comp (h₂ := G) 0 ?_ (hasDerivAt_mob t)
    rw [mob_zero]
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt).add_const _
  have h5 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  rw [h4.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h5.le] at h3
  simp only [mob_zero] at h3
  have h6 : (G t).re ≤ (κ + ε) + 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) := by
    have h7 : (G t).re = (g t - κ).re + (κ + ε) := by simp [G]; ring
    have := (Complex.re_le_norm (g t - κ)).trans h1
    rw [h7]; linarith
  have h8 : (κ + ε) + 2 * (κ + ε) * ‖t‖ / (1 - ‖t‖) = (κ + ε) * (1 + ‖t‖) / (1 - ‖t‖) := by
    field_simp; ring
  rw [h8] at h6
  have h9 : ‖deriv g t‖ * (1 - ‖t‖ ^ 2) ≤ 2 * ((κ + ε) * (1 + ‖t‖) / (1 - ‖t‖)) :=
      h3.trans (by linarith)
  rw [le_div_iff₀ (by positivity)]
  rw [show 2 * ((κ + ε) * (1 + ‖t‖) / (1 - ‖t‖)) = 2 * (κ + ε) * (1 + ‖t‖) / (1 - ‖t‖) by ring,
    le_div_iff₀ h1t] at h9
  have h10 : 0 < 1 + ‖t‖ := by linarith [norm_nonneg t]
  refine le_of_mul_le_mul_right ?_ h10
  calc _ = ‖deriv g t‖ * (1 - ‖t‖ ^ 2) * (1 - ‖t‖) := by ring
    _ ≤ _ := h9

end PartB

section PartC

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 3. Cusp charts, the cusp radius, the hyperbolic density -/

/-- `pe` is a cusp chart of `ℂ \ E` at `e` [Jas26d, 2.1]: it is holomorphic on the unit disk, `pe
0 = e`, `pe' 0 ≠ 0`,
and it is a covering of `ℂ \ E` on the punctured disk. (That its fundamental group is generated by
a small loop about
`e` is a consequence of `pe' 0 ≠ 0`, so it is not a separate field.) -/
structure CuspChart (E : Set ℂ) (e : ℂ) (pe : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ pe (ball 0 1)
  zero : pe 0 = e
  deriv_ne : deriv pe 0 ≠ 0
  maps : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → pe t ∉ E
  cover : IsCoveringMapOn ((ball (0 : ℂ) 1 \ {0}).domRestrict pe) Eᶜ

/-- The cusp radius `R_e = |π_e' 0|` (junk value `0` if there is no chart). -/
noncomputable def rad (E : Set ℂ) (e : ℂ) : ℝ :=
  open Classical in if h : ∃ pe, CuspChart E e pe then ‖deriv h.choose 0‖ else 0

/-- The cost at `e` of enlarging `E` to `E'`. -/
noncomputable def cost (E E' : Set ℂ) (e : ℂ) : ℝ := Real.log (rad E e / rad E' e)

/-- The spacing `s_e` of `e` in `E`. -/
noncomputable def spacing (E : Set ℂ) (e : ℂ) : ℝ := infDist e (E \ {e})

/-- The density `λ_X` of the hyperbolic metric (curvature `-1`), defined as the smallest `2 / |f'
0|` over the
holomorphic maps `f` of the unit disk to `X` with `f 0 = z`. For `X = ℂ \ E` it is the density for
which the
charts are local isometries: `CuspChart.lam_mul`. -/
noncomputable def lam (X : Set ℂ) (z : ℂ) : ℝ :=
  sInf {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) X ∧ f 0 =
      z ∧ deriv f 0 ≠ 0 ∧
    l = 2 / ‖deriv f 0‖}

/-- The textbook facts, PROVED (`Tn.cuspU`), used in Sections 2 and 3 (uniformization;
Gauss–Bonnet). -/
structure Uniformization : Prop where
  /-- Existence of the cusp charts. -/
  chart : ∀ E : Set ℂ, E.Finite → E.Nontrivial → ∀ e ∈ E, ∃ pe, CuspChart E e pe
  /-- `ℂ \ E` has hyperbolic area `2 π (#E - 1)`. -/
  area : ∀ E : Finset ℂ, (E : Set ℂ).Nontrivial →
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) = ENNReal.ofReal (2 * π *
        (E.card - 1))

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

lemma h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

lemma CuspChart.cov (h : CuspChart E e p) : Cov p (ball 0 1 \ {0}) Eᶜ :=
  ⟨isOpen_ball.sdiff isClosed_singleton, h.diff.mono sdiff_subset, h.cover⟩

lemma CuspChart.analyticAt (h : CuspChart E e p) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1)
    : AnalyticAt ℂ p t :=
  h.diff.analyticAt (isOpen_ball.mem_nhds ht)

/-- Lifting of a map that sends a disk to `ℂ \ E`, except that the center goes to the puncture
`e`. -/
lemma CuspChart.lift (h : CuspChart E e p) (he : e ∈ E) {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z₀ R)) (hf0 : f z₀ = e) (hfX : ∀ z ∈ ball z₀ R,
        z ≠ z₀ → f z ∉ E) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball z₀ R) ∧ MapsTo F (ball z₀ R) (ball 0 1) ∧
      (∀ z ∈ ball z₀ R, z ≠ z₀ → F z ≠ 0) ∧ (∀ z ∈ ball z₀ R, p (F z) = f z) ∧ F z₀ = 0 := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h.cov.lift_puncture (h.analyticAt h00)
      h.deriv_ne (by rw [h.zero]; exact fun h => h he)
    (by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with u hu hne using ⟨hu, hne⟩)
    hR hf (by rw [hf0, h.zero]) hfX
  refine ⟨F, h1, fun z hz => ?_, fun z hz hne => (h2 z hz hne).2, h3, h4⟩
  rcases eq_or_ne z z₀ with rfl | hne
  · rw [h4]; exact h00
  · exact (h2 z hz hne).1

lemma CuspChart.hasDerivAt (h : CuspChart E e p) : HasDerivAt p (deriv p 0) 0 :=
  (h.analyticAt h00).differentiableAt.hasDerivAt

/-- Comparison of a chart with a map `f` of the disk that sends `0` to the puncture. -/
lemma CuspChart.compare (h : CuspChart E e p) (he : e ∈ E) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 = e)
    (hfX : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ∉ E) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (ball 0 1) ∧
        MapsTo F (ball 0 1) (ball 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F z ≠ 0) ∧
            (∀ z ∈ ball (0 : ℂ) 1, p (F z) = f z) ∧
              F 0 = 0 ∧
                (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖z‖) ∧
                  ‖deriv F 0‖ ≤ 1 ∧ deriv f 0 = deriv p 0 * deriv F 0 :=
  by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := h.lift he one_pos hf hf0 hfX
  refine
    ⟨F, h1, h2, h3, h4, h5, fun z hz =>
      Complex.norm_le_norm_of_mapsTo_ball h1 (h2.mono_right ball_subset_closedBall) h5
        (mem_ball_zero_iff.1 hz),
      ?_, ?_⟩
  · exact
      Complex.norm_deriv_le_one_of_mapsTo_ball h1
        (by rw [h5]; exact h2.mono_right ball_subset_closedBall) one_pos
  · have h6 : HasDerivAt p (deriv p 0) (F 0) := by rw [h5]; exact h.hasDerivAt
    have h7 := h6.comp 0 (h1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h8 : p ∘ F =ᶠ[𝓝 0] f := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using h4 z hz
    exact (h7.congr_of_eventuallyEq h8.symm).deriv

/-- Monotonicity: `R_e^{E'} ≤ R_e^E` for `E ⊆ E'`. -/
lemma CuspChart.norm_deriv_le (h : CuspChart E e p) (h' : CuspChart E' e q) (hE : E ⊆ E')
    (he : e ∈ E) :
    ‖deriv q 0‖ ≤ ‖deriv p 0‖ := by
  obtain ⟨F, -, -, -, -, -, -, h1, h2⟩ := h.compare he h'.diff h'.zero fun z hz hne hm => h'.maps
      z hz hne (hE hm)
  rw [h2, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma CuspChart.rad_eq (h : CuspChart E e p) (he : e ∈ E) : rad E e = ‖deriv p 0‖ := by
  have hex : ∃ pe, CuspChart E e pe := ⟨p, h⟩
  rw [rad, dite_eq_left hex]
  exact le_antisymm (h.norm_deriv_le hex.choose_spec subset_rfl he) (hex.choose_spec.norm_deriv_le
      h subset_rfl he)

lemma CuspChart.rad_pos (h : CuspChart E e p) (he : e ∈ E) : 0 < rad E e := by
  rw [h.rad_eq he]; exact norm_pos_iff.2 h.deriv_ne

lemma isCov_id {X : Type*} [TopologicalSpace X] : IsCoveringMap (id : X → X) :=
  isCoveringMap_iff_isCoveringMapOn_univ.2 fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage
      (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit _).symm,
        fun _ => rfl⟩

/-- The chart of the punctured disk; so `CuspChart` is satisfiable. -/
lemma cuspChart_id : CuspChart ({0} ∪ (ball (0 : ℂ) 1)ᶜ) 0 id := by
  have hO : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hc : ({0} ∪ (ball (0 : ℂ) 1)ᶜ)ᶜ = ball (0 : ℂ) 1 \ {0} := by ext; simp [and_comm]
  refine ⟨differentiableOn_id, rfl, by simp, fun t ht h0 => by simpa [h0] using ht, ?_⟩
  rw [hc]
  have hO' : IsOpen ((ball (0 : ℂ) 1 \ {0}).domRestrict id ⁻¹' (ball (0 : ℂ) 1 \ {0})) :=
    hO.preimage continuous_subtypeVal
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ hO hO' ?_
  have : IsCoveringMap (fun x : (((ball (0 : ℂ) 1 \ {0}).domRestrict id) ⁻¹' (ball (0 : ℂ)
      1 \ {0})) => x.val) := by
    let ψ : (((ball (0 : ℂ) 1 \ {0}).domRestrict id) ⁻¹' (ball (0 : ℂ) 1 \ {0})) ≃ₜ (ball (0 : ℂ)
        1 \ {0} : Set ℂ) :=
      ⟨⟨fun x => x.val, fun x => ⟨x, x.property⟩, fun _ => rfl, fun _ => rfl⟩, by fun_prop,
          by fun_prop⟩
    exact (IsCoveringMap.comp_homeomorph_iff (f := id) ψ).2 isCov_id
  exact this

/-! ### The universal covering -/

/-- A holomorphic covering of `X` by the unit disk, in the form used below: it is locally
injective and disks lift. -/
structure Univ (X : Set ℂ) (p : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ p (ball 0 1)
  maps : MapsTo p (ball 0 1) X
  deriv_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv p z ≠ 0
  lift : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) X → ∀ a ∈ ball (0 : ℂ)
      1,
    ∀ b ∈ ball (0 : ℂ) 1, p b = f a → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      MapsTo F (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, p (F z) = f z) ∧ F a = b

/-- The map of the disk to the right half-plane that sends `0` to `w`. -/
noncomputable def hp (w z : ℂ) : ℂ := (w + conj w * z) / (1 - z)

lemma one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h] at hz; simp at hz

lemma hp_zero (w : ℂ) : hp w 0 = w := by simp [hp]

lemma hp_re {w z : ℂ} (hw : 0 < w.re) (hz : ‖z‖ < 1) : 0 < (hp w z).re := by
  have h1 := Complex.normSq_pos.2 (one_sub_ne hz)
  have h2 : (hp w z).re = w.re * (1 - ‖z‖ ^ 2) / Complex.normSq (1 - z) := by
    rw [hp, Complex.div_re, ← add_div, Complex.sq_norm, Complex.normSq_apply z]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [h2]
  have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

lemma hasDerivAt_hp (w : ℂ) {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt (hp w) (((2 * w.re : ℝ) : ℂ)
    / (1 - z) ^ 2) z := by
  have h := (((hasDerivAt_id' z).const_mul (conj w)).const_add w).fun_div ((hasDerivAt_id'
      z).const_sub 1)
    (one_sub_ne hz)
  refine h.congr_deriv ?_
  rw [← Complex.add_conj]; congr 1; ring

/-- The inverse of `hp w`. -/
noncomputable def hpi (w y : ℂ) : ℂ := (y - w) / (y + conj w)

lemma hpi_den {w y : ℂ} (hw : 0 < w.re) (hy : 0 < y.re) : y + conj w ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this; linarith

lemma hpi_lt {w y : ℂ} (hw : 0 < w.re) (hy : 0 < y.re) : ‖hpi w y‖ < 1 := by
  rw [hpi, norm_div, div_lt_one (norm_pos_iff.2 (hpi_den hw hy))]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [mul_pos hw hy]

lemma hp_hpi {w y : ℂ} (hw : 0 < w.re) (hy : 0 < y.re) : hp w (hpi w y) = y := by
  have h1 := hpi_den hw hy
  have h2 := one_sub_ne (hpi_lt hw hy)
  have h3 : hpi w y * (y + conj w) = y - w := div_mul_cancel₀ _ h1
  rw [hp, div_eq_iff h2]
  linear_combination h3

lemma hpi_hp {w z : ℂ} (hw : 0 < w.re) (hz : ‖z‖ < 1) : hpi w (hp w z) = z := by
  have h1 := hpi_den hw (hp_re hw hz)
  have h2 := one_sub_ne hz
  have h3 : hp w z * (1 - z) = w + conj w * z := div_mul_cancel₀ _ h2
  rw [hpi, div_eq_iff h1]
  linear_combination h3

/-- Lifting to the half-plane through `y ↦ exp (-y)`. -/
lemma punct_lift {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) (ball 0 1 \ {0})) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {y : ℂ}
    (hy : Complex.exp (-y) = F a) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, Complex.exp (-H z) =
        F z ∧ 0 < (H z).re) ∧
      H a = y := by
  obtain ⟨l, -, hl, hle⟩ := Koebe.exists_log hF fun z hz => (hm hz).2
  have hF0 : F 0 ≠ 0 := (hm h00).2
  have hFa : F a ≠ 0 := (hm ha).2
  have he : ∀ z ∈ ball (0 : ℂ) 1, Complex.exp (-(y - (l z - l a))) = F z := fun z hz => by
    rw [show -(y - (l z - l a)) = -y + (l z - l a) by ring, Complex.exp_add, Complex.exp_sub, hy,
        hle z hz, hle a ha]
    field_simp
  refine ⟨fun z => y - (l z - l a), fun z hz => ((hl z hz).differentiableAt.sub_const _).const_sub
      _ |>.differentiableWithinAt,
    fun z hz => ⟨he z hz, ?_⟩, by simp⟩
  have h1 := mem_ball_zero_iff.1 (hm hz).1
  rw [← he z hz, Complex.norm_exp, Real.exp_lt_one_iff] at h1
  simpa using h1

/-- The universal covering obtained from a cusp chart. -/
lemma CuspChart.univ (h : CuspChart E e p) {w : ℂ} (hw : 0 < w.re) : Univ Eᶜ fun z => p
    (Complex.exp (-hp w z)) := by
  have hmaps : MapsTo (fun z => Complex.exp (-hp w z)) (ball 0 1) (ball 0 1 \ {0}) := fun z hz => by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hp_re hw (mem_ball_zero_iff.1 hz)
  have hd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => Complex.exp (-hp w z))
      (Complex.exp (-hp w z) * -(((2 * w.re : ℝ) : ℂ) / (1 - z) ^ 2)) z := fun z hz =>
    (hasDerivAt_hp w (mem_ball_zero_iff.1 hz)).fun_neg.cexp
  have hX : ∀ z ∈ ball (0 : ℂ) 1, p (Complex.exp (-hp w z)) ∉ E := fun z hz => h.maps _ (hmaps
      hz).1 (hmaps hz).2
  refine ⟨DifferentiableOn.fun_comp (g := p) h.diff
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz => (hmaps hz).1,
    hX, fun z hz => ?_, fun f hf hfX a ha b hb hab => ?_⟩
  · have h1 := HasDerivAt.comp (h₂ := p) (h := fun z => Complex.exp (-hp w z)) z
      (h.analyticAt (hmaps hz).1).differentiableAt.hasDerivAt (hd z hz)
    rw [Function.comp_def] at h1
    rw [h1.deriv]
    have h2 : ((2 * w.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * w.re ≠ 0)
    have h3 := one_sub_ne (mem_ball_zero_iff.1 hz)
    exact mul_ne_zero (h.cov.deriv_ne (hmaps hz) (hX z hz))
      (mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.2 (div_ne_zero h2 (pow_ne_zero 2 h3))))
  · obtain ⟨F, h1, h2, h3, h4⟩ := h.cov.lift isOpen_ball (convex_ball 0 1) hf hfX ha (hmaps hb) hab
    obtain ⟨H, h5, h6, h7⟩ := punct_lift h1 h2 ha h4.symm
    refine ⟨fun z => hpi w (H z), (h5.sub_const _).div (h5.add_const _) fun z hz => hpi_den hw (h6
        z hz).2,
      fun z hz => mem_ball_zero_iff.2 (hpi_lt hw (h6 z hz).2), fun z hz => ?_, ?_⟩
    · simp only
      rw [hp_hpi hw (h6 z hz).2, (h6 z hz).1, h3 z hz]
    · simp only
      rw [h7, hpi_hp hw (mem_ball_zero_iff.1 hb)]

/-- The chart is onto `ℂ \ E`. -/
lemma CuspChart.surj (h : CuspChart E e p) (hE : IsPathConnected Eᶜ) {v : ℂ} (hv : v ∉ E) :
    ∃ t ∈ ball (0 : ℂ) 1, t ≠ 0 ∧ p t = v := by
  have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, by simp⟩
    rw [mem_ball_zero_iff]; norm_num
  obtain ⟨γ, hγ⟩ := (hE.joinedIn (p (1 / 2)) (h.maps _ h2.1 h2.2) v hv)
  obtain ⟨K, -, hKU, hqK, -⟩ := h.cov.homotopy (A := Unit) (H := fun x => γ x.1) (by fun_prop)
      (fun x => hγ x.1)
    (f₀ := fun _ => 1 / 2) continuous_const (fun _ => h2) (fun _ => by simp)
  exact ⟨K (1, ()), (hKU _).1, (hKU _).2, by rw [hqK]; simp⟩

lemma isPathConnected_compl (hE : E.Finite) : IsPathConnected Eᶜ :=
  hE.countable.isPathConnected_compl_of_one_lt_rank (by simp)

/-- A universal covering with `p 0` prescribed. -/
lemma CuspChart.exists_univ (h : CuspChart E e p) (hE : IsPathConnected Eᶜ) {v : ℂ} (hv : v ∉ E) :
    ∃ P, Univ Eᶜ P ∧ P 0 = v := by
  obtain ⟨t, ht, ht0, htv⟩ := h.surj hE hv
  have hw : 0 < (-Complex.log t).re := by
    rw [Complex.neg_re, Complex.log_re, neg_pos]
    exact Real.log_neg (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht)
  refine ⟨_, h.univ hw, ?_⟩
  simp only [hp_zero, neg_neg]
  rw [Complex.exp_log ht0, htv]

/-! ### The density -/

lemma lam_nonneg (X : Set ℂ) (z : ℂ) : 0 ≤ lam X z :=
  Real.sInf_nonneg (by rintro _ ⟨f, -, -, -, -, rfl⟩; positivity)

lemma lam_bdd (X : Set ℂ) (z : ℂ) : BddBelow {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) X ∧ f 0 = z ∧ deriv f 0 ≠ 0 ∧ l = 2 / ‖deriv f 0‖} :=
  ⟨0, by rintro _ ⟨f, -, -, -, -, rfl⟩; positivity⟩

/-- Schwarz–Pick for `lam`: holomorphic maps of the disk do not increase the metric. -/
lemma lam_mul_le {X : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f
    (ball 0 1) X)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : lam X (f t) * ‖deriv f t‖ ≤ 2 / (1 - ‖t‖ ^ 2) := by
  have ht' := mem_ball_zero_iff.1 ht
  have h1 : 0 < 1 - ‖t‖ ^ 2 := by nlinarith [norm_nonneg t]
  rcases eq_or_ne (deriv f t) 0 with h0 | h0
  · rw [h0, norm_zero, mul_zero]; positivity
  have hd : HasDerivAt (fun z => f (mob t z)) (deriv f t * ((1 - ‖t‖ ^ 2 : ℝ) : ℂ)) 0 := by
    refine HasDerivAt.comp (h₂ := f) 0 ?_ (hasDerivAt_mob t)
    rw [mob_zero]
    exact (hf.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have hp := norm_pos_iff.2 h0
  have h2 : lam X (f t) ≤ 2 / (‖deriv f t‖ * (1 - ‖t‖ ^ 2)) := by
    refine csInf_le (lam_bdd _ _) ⟨fun z => f (mob t z), hf.comp (differentiableOn_mob ht')
        (mapsTo_mob ht'),
      hm.comp (mapsTo_mob ht'), by simp [mob_zero], ?_, ?_⟩
    · rw [hd.deriv]; exact mul_ne_zero h0 (by exact_mod_cast h1.ne')
    · rw [hd.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le]
  calc _ ≤ 2 / (‖deriv f t‖ * (1 - ‖t‖ ^ 2)) * ‖deriv f t‖ := by gcongr
    _ = _ := by field_simp

lemma lam_nonempty {X : Set ℂ} (hX : IsOpen X) {z : ℂ} (hz : z ∈ X) :
    {l | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) X ∧ f 0 =
        z ∧ deriv f 0 ≠ 0 ∧
      l = 2 / ‖deriv f 0‖}.Nonempty := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hX z hz
  have hd : HasDerivAt (fun w : ℂ => z + ε * w) (ε : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (ε : ℂ)).const_add z
  refine ⟨_, fun w => z + ε * w, by fun_prop, fun w hw => hb ?_, by simp, ?_, rfl⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
    have := mem_ball_zero_iff.1 hw
    nlinarith
  · rw [hd.deriv]; exact_mod_cast hε.ne'

/-- `λ_X ≥ λ_Y` for `X ⊆ Y`. -/
lemma lam_anti {X Y : Set ℂ} (hX : IsOpen X) (hXY : X ⊆ Y) {z : ℂ} (hz : z ∈ X) : lam Y z ≤ lam X
    z :=
  csInf_le_csInf (lam_bdd _ _) (lam_nonempty hX hz)
    (by rintro _ ⟨f, h1, h2, h3, h4, rfl⟩; exact ⟨f, h1, h2.mono_right hXY, h3, h4, rfl⟩)

/-- The universal covering is a local isometry. -/
lemma Univ.lam_mul {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    lam X (P z) * ‖deriv P z‖ = 2 / (1 - ‖z‖ ^ 2) := by
  refine le_antisymm (lam_mul_le h.diff h.maps hz) ?_
  have hp := norm_pos_iff.2 (h.deriv_ne z hz)
  have hz' := mem_ball_zero_iff.1 hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [← div_le_iff₀ hp]
  refine le_csInf (lam_nonempty hX (h.maps hz)) ?_
  rintro _ ⟨f, hf, hm, hf0, hf', rfl⟩
  obtain ⟨F, hF, hFm, hPF, hF0⟩ := h.lift f hf hm 0 h00 z hz hf0.symm
  have h2 := norm_deriv_le_pick hF hFm
  have h3 : deriv f 0 = deriv P z * deriv F 0 := by
    have h6 : HasDerivAt P (deriv P z) (F 0) := by
      rw [hF0]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h7 := h6.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h8 : P ∘ F =ᶠ[𝓝 0] f := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using hPF z hz
    exact (h7.congr_of_eventuallyEq h8.symm).deriv
  rw [hF0] at h2
  have h4 : 0 < ‖deriv f 0‖ := norm_pos_iff.2 hf'
  rw [div_div]
  refine div_le_div_of_nonneg_left (by norm_num) h4 ?_
  rw [h3, norm_mul]
  nlinarith

/-- The cusp charts are local isometries from `|dt| / (|t| log (1/|t|))` to `λ_X |dz|`. -/
theorem CuspChart.lam_mul (h : CuspChart E e p) (hE : IsClosed E) {t : ℂ} (ht : t ∈ ball (0 : ℂ)
    1) (ht0 : t ≠ 0) :
    lam Eᶜ (p t) * ‖deriv p t‖ = 1 / (‖t‖ * -Real.log ‖t‖) := by
  have hl : 0 < -Real.log ‖t‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1
      ht))
  have hw : (-Complex.log t).re = -Real.log ‖t‖ := by rw [Complex.neg_re, Complex.log_re]
  have hw' : 0 < (-Complex.log t).re := hw ▸ hl
  have h1 := (h.univ hw').lam_mul hE.isOpen_compl h00
  have h2 : Complex.exp (-hp (-Complex.log t) 0) = t := by rw [hp_zero, neg_neg, Complex.exp_log
      ht0]
  have h3 := (hasDerivAt_hp (-Complex.log t) (z := 0) (by simp)).fun_neg.cexp
  have h4 : HasDerivAt p (deriv p t) (Complex.exp (-hp (-Complex.log t) 0)) := by
    rw [h2]; exact (h.analyticAt ht).differentiableAt.hasDerivAt
  have h5 := HasDerivAt.comp (h₂ := p) (h := fun z => Complex.exp (-hp (-Complex.log t) z)) 0 h4 h3
  rw [Function.comp_def] at h5
  rw [h5.deriv] at h1
  simp only [h2, hw] at h1
  rw [norm_mul, norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (by
      linarith)] at h1
  have := norm_pos_iff.2 ht0
  simp at h1
  rw [eq_div_iff (by positivity)]
  linarith

end PartC

section PartD

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 4. Lemma 2.1 -/

/-- Koebe's quarter theorem. -/
theorem quarter {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1)) :
    ball (f 0) (‖deriv f 0‖ / 4) ⊆ f '' ball 0 1 := by
  intro w hw
  by_contra hcon
  have hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ w := fun z hz h => hcon ⟨z, hz, h⟩
  have ha := Koebe.deriv_ne_zero_of_injOn isOpen_ball hf hinj h00
  have hw0 : w - f 0 ≠ 0 := sub_ne_zero.2 (hne 0 h00).symm
  have hwz : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz => sub_ne_zero.2 (hne z hz).symm
  set k : ℂ → ℂ := fun z => (w - f z)⁻¹ with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (hf.const_sub w).inv hwz
  have hki : InjOn k (ball 0 1) := fun x hx y hy h => hinj hx hy (sub_right_injective
      (inv_injective h))
  have h1 := Koebe.second_coeff hkd hki
  have hk1 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt k (deriv f z / (w - f z) ^ 2) z := fun z hz => by
    have := ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_sub w).fun_inv (hwz
        z hz)
    simpa using this
  have hf' := (hf.deriv isOpen_ball).differentiableAt (ball_mem_nhds _ one_pos)
  have hk2 : deriv (deriv k) 0 = deriv (deriv f) 0 / (w - f 0) ^ 2 + 2 * deriv f 0 ^ 2 / (w - f 0)
      ^ 3 := by
    have h2 : deriv k =ᶠ[𝓝 0] fun z => deriv f z / (w - f z) ^ 2 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hk1 z hz).deriv
    rw [h2.deriv_eq]
    have h3 := hf'.hasDerivAt.fun_div (((hf.differentiableAt (ball_mem_nhds _
        one_pos)).hasDerivAt.const_sub w).fun_pow 2)
      (pow_ne_zero 2 hw0)
    rw [h3.deriv]; field_simp; ring
  have h4 := Koebe.second_coeff hf hinj
  rw [hk2, (hk1 0 h00).deriv] at h1
  set A := ‖deriv f 0‖
  set d := ‖w - f 0‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 hw0
  have hA : 0 < A := norm_pos_iff.2 ha
  have h5 : 2 * A ^ 2 / d ^ 3 ≤ 4 * (A / d ^ 2) + 4 * A / d ^ 2 := by
    have h6 := norm_sub_le (deriv (deriv f) 0 / (w - f 0) ^ 2 + 2 * deriv f 0 ^ 2 / (w - f 0) ^ 3)
      (deriv (deriv f) 0 / (w - f 0) ^ 2)
    rw [add_sub_cancel_left] at h6
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat] at h6 h1
    refine h6.trans (add_le_add h1 ?_)
    gcongr
  have h7 : A ≤ 4 * d := by
    have h8 : 2 * A ^ 2 / d ^ 3 * d ^ 3 ≤ (4 * (A / d ^ 2) + 4 * A / d ^ 2) * d ^ 3 := by gcongr
    rw [show (4 * (A / d ^ 2) + 4 * A / d ^ 2) * d ^ 3 = 8 * A * d by field_simp; ring,
      div_mul_cancel₀ _ (by positivity)] at h8
    nlinarith
  have := mem_ball.1 hw
  rw [dist_eq_norm] at this
  linarith

/-- The quarter theorem on an arbitrary disk. -/
theorem quarter' {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hinj : InjOn f (ball a r)) : ball (f a) (r * ‖deriv f a‖ / 4) ⊆ f '' ball a r := by
  have hm : MapsTo (fun z : ℂ => a + r * z) (ball 0 1) (ball a r) := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 := quarter (f := fun z => f (a + r * z)) (hf.comp (by fun_prop) hm) (fun x hx y hy h => by
    have := hinj (hm hx) (hm hy) h
    exact mul_left_cancel₀ hr0 (add_left_cancel this))
  have h2 : HasDerivAt (fun z : ℂ => a + r * z) (r : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)).const_add a
  have h3 : HasDerivAt f (deriv f a) (a + r * 0) := by
    simpa using (hf.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  have h4 := HasDerivAt.comp (h₂ := f) (0 : ℂ) h3 h2
  rw [Function.comp_def] at h4
  rw [h4.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_zero, add_zero,
      mul_comm] at h1
  refine h1.trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hm hz, rfl⟩

lemma spacing_nonneg (E : Set ℂ) (e : ℂ) : 0 ≤ spacing E e := infDist_nonneg

lemma diff_nonempty (hE : E.Nontrivial) (e : ℂ) : (E \ {e}).Nonempty := by
  obtain ⟨x, hx, hne⟩ := hE.exists_ne e; exact ⟨x, hx, hne⟩

lemma exists_nearest (hE : E.Finite) (hE' : E.Nontrivial) (e : ℂ) :
    ∃ e' ∈ E, e' ≠ e ∧ spacing E e = ‖e' - e‖ := by
  obtain ⟨x, hx, h⟩ := (hE.sdiff (t := {e})).isCompact.exists_infDist_eq_dist (diff_nonempty hE'
      e) e
  exact ⟨x, hx.1, hx.2, by rw [spacing, h, dist_comm, dist_eq_norm]⟩

lemma spacing_pos (hE : E.Finite) (hE' : E.Nontrivial) (e : ℂ) : 0 < spacing E e := by
  obtain ⟨x, -, hne, h⟩ := exists_nearest hE hE' e
  rw [h]; exact norm_pos_iff.2 (sub_ne_zero.2 hne)

lemma spacing_le {x : ℂ} (hx : x ∈ E) (hne : x ≠ e) : spacing E e ≤ ‖x - e‖ := by
  rw [← dist_eq_norm, dist_comm]; exact infDist_le_dist_of_mem ⟨hx, hne⟩

lemma notMem_of_dist {z : ℂ} (hz : z ∈ ball e (spacing E e)) (hne : z ≠ e) : z ∉ E := fun h => by
  have := spacing_le h hne
  rw [mem_ball, dist_eq_norm] at hz; linarith

/-- `C₀`, the cusp radius of `ℂ \ {0, 1}` at `0`. (Its value is `16`.) -/
noncomputable def C₀ : ℝ := rad {0, 1} 0

/-- `u = 1 / (12 C₀)`. -/
noncomputable def u₀ : ℝ := 1 / (12 * C₀)

lemma pair_finite : ({0, 1} : Set ℂ).Finite := by simp
lemma pair_nontrivial : ({0, 1} : Set ℂ).Nontrivial := nontrivial_pair zero_ne_one

/-- Every chart factors, up to an affine map, through the chart of `ℂ \ {0, 1}`. This replaces the
normal families
in the proof of Lemma 2.3. -/
lemma CuspChart.normalized (h : CuspChart E e p) (he : e ∈ E) {e' : ℂ} (he' : e' ∈ E) (hne : e' ≠ e)
    {p₀ : ℂ → ℂ} (h₀ : CuspChart {0, 1} 0 p₀) :
    ∃ F : ℂ → ℂ, MapsTo F (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → F z ≠ 0) ∧ F 0 =
        0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, p z = e + (e' - e) * p₀ (F z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖z‖) ∧ ‖deriv p 0‖ ≤ ‖e' - e‖ * ‖deriv p₀ 0‖ := by
  have hd : e' - e ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨F, -, h2, h3, h4, h5, h6, h7, h8⟩ := h₀.compare (by simp) (f := fun z => (p z - e)
      / (e' - e))
    ((h.diff.sub_const _).div_const _) (by simp [h.zero]) (fun z hz hz0 hm => by
      rcases hm with h1 | h1
      · rw [div_eq_zero_iff, or_iff_left hd, sub_eq_zero] at h1
        exact h.maps z hz hz0 (h1 ▸ he)
      · rw [mem_singleton_iff, div_eq_one_iff_eq hd, sub_left_inj] at h1
        exact h.maps z hz hz0 (h1 ▸ he'))
  refine ⟨F, h2, h3, h5, fun z hz => ?_, h6, ?_⟩
  · rw [h4 z hz]; field_simp; ring
  · have h9 := ((h.hasDerivAt.sub_const e).div_const (e' - e)).deriv
    rw [h9, div_eq_iff hd] at h8
    rw [h8, norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left h7 (norm_nonneg (deriv p₀ 0)), norm_nonneg (e' - e),
      mul_nonneg (norm_nonneg (deriv p₀ 0)) (norm_nonneg (e' - e))]

/-- The local inverse of the chart on `D(e, s_e)`. -/
lemma CuspChart.exists_inverse (h : CuspChart E e p) (he : e ∈ E) (hs : 0 < spacing E e) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball e (spacing E e)) ∧ MapsTo φ (ball e (spacing E e))
        (ball 0 1) ∧
      φ e = 0 ∧ (∀ z ∈ ball e (spacing E e), p (φ z) = z) ∧ ‖deriv φ e‖ = 1 / rad E e ∧
      ∀ z ∈ ball e (spacing E e), ‖φ z‖ ≤ ‖z - e‖ / spacing E e := by
  obtain ⟨φ, h1, h2, -, h3, h4⟩ := h.lift he hs differentiableOn_id rfl fun z hz hne =>
      notMem_of_dist hz hne
  refine ⟨φ, h1, h2, h4, h3, ?_, fun z hz => ?_⟩
  · have h5 : HasDerivAt p (deriv p 0) (φ e) := by rw [h4]; exact h.hasDerivAt
    have h6 := HasDerivAt.comp (h₂ := p) e h5 (h1.differentiableAt (ball_mem_nhds _ hs)).hasDerivAt
    have h7 : p ∘ φ =ᶠ[𝓝 e] id := by filter_upwards [ball_mem_nhds e hs] with z hz using h3 z hz
    have h8 := (h6.congr_of_eventuallyEq h7.symm).unique (hasDerivAt_id e)
    rw [h.rad_eq he, eq_div_iff (norm_pos_iff.2 h.deriv_ne).ne', mul_comm, ← norm_mul, h8, norm_one]
  · have := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 (by
    rw [h4]; exact h2.mono_right ball_subset_closedBall) hz
    rw [h4, dist_zero_right, dist_eq_norm] at this
    rw [div_mul_eq_mul_div, one_mul] at this; exact this

/-- **Lemma 2.1(a).** -/
theorem lemma_2_1_a (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial) (he : e ∈ E) :
    spacing E e ≤ rad E e ∧ rad E e ≤ C₀ * spacing E e := by
  obtain ⟨p, h⟩ := hU.chart E hE hE' e he
  have hs := spacing_pos hE hE' e
  constructor
  · obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := h.exists_inverse he hs
    have h6 := Complex.norm_deriv_le_div_of_mapsTo_ball h1 (by
      rw [h3]; exact h2.mono_right ball_subset_closedBall) hs
    rw [h5] at h6
    exact (one_div_le_one_div (h.rad_pos he) hs).1 h6
  · obtain ⟨e', he', hne, hs'⟩ := exists_nearest hE hE' e
    obtain ⟨p₀, h₀⟩ := hU.chart {0, 1} pair_finite pair_nontrivial 0 (by simp)
    obtain ⟨F, -, -, -, -, -, h6⟩ := h.normalized he he' hne h₀
    rw [h.rad_eq he, C₀, h₀.rad_eq (by simp), hs', mul_comm]; exact h6

lemma one_le_C₀ (hU : Uniformization) : 1 ≤ C₀ := by
  have h := (lemma_2_1_a hU pair_finite pair_nontrivial (e := 0) (by simp)).1
  obtain ⟨x, hx, hne, hs⟩ := exists_nearest pair_finite pair_nontrivial 0
  rcases hx with rfl | hx
  · exact absurd rfl hne
  · rw [mem_singleton_iff.1 hx] at hs
    rw [hs] at h; simpa [C₀] using h

lemma u₀_pos (hU : Uniformization) : 0 < u₀ := by
  have := one_le_C₀ hU; unfold u₀; positivity

lemma u₀_le (hU : Uniformization) : u₀ ≤ 1 / 12 := by
  have := one_le_C₀ hU
  unfold u₀; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- **Lemma 2.1(b)**, for each chart. -/
theorem CuspChart.lemma_2_1_b (h : CuspChart E e p) (hU : Uniformization) (hE : E.Finite)
    (hE' : E.Nontrivial)
    (he : e ∈ E) : InjOn p (ball 0 u₀) ∧ MapsTo p (ball 0 u₀) (ball e (spacing E e / 3)) := by
  have hs := spacing_pos hE hE' e
  obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := h.exists_inverse he hs
  have hsub : ball e (spacing E e / 3) ⊆ ball e (spacing E e) := ball_subset_ball (by linarith)
  have hinj : InjOn φ (ball e (spacing E e)) := fun x hx y hy hxy => by rw [← h4 x hx, ← h4 y hy,
      hxy]
  have h6 := quarter' (by linarith) (h1.mono hsub) (hinj.mono hsub)
  have h7 := (lemma_2_1_a hU hE hE' he).2
  have hC := one_le_C₀ hU
  have hR := h.rad_pos he
  have h8 : u₀ ≤ spacing E e / 3 * ‖deriv φ e‖ / 4 := by
    rw [h5, u₀, show spacing E e / 3 * (1 / rad E e) / 4 = spacing E e / (12 * rad E e)
        by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h9 : ∀ x ∈ ball (0 : ℂ) u₀, ∃ z ∈ ball e (spacing E e / 3), φ z = x := fun x hx =>
    h6 (by rw [h3]; exact ball_subset_ball h8 hx)
  constructor
  · intro x hx y hy hxy
    obtain ⟨z, hz, rfl⟩ := h9 x hx
    obtain ⟨w, hw, rfl⟩ := h9 y hy
    rw [h4 z (hsub hz), h4 w (hsub hw)] at hxy; rw [hxy]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := h9 x hx
    rw [h4 z (hsub hz)]; exact hz

/-- **Lemma 2.1(b)**, last clause: the images of `D(0, u)` are pairwise disjoint. -/
theorem lemma_2_1_b_disjoint (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial)
    {e₁ e₂ : ℂ} (h₁ : e₁ ∈ E)
    (h₂ : e₂ ∈ E) (hne : e₁ ≠ e₂) {p₁ p₂ : ℂ → ℂ} (hp₁ : CuspChart E e₁ p₁) (hp₂ : CuspChart E e₂
        p₂) :
    Disjoint (p₁ '' ball 0 u₀) (p₂ '' ball 0 u₀) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h1 := (hp₁.lemma_2_1_b hU hE hE' h₁).2 hx
  have h2 := (hp₂.lemma_2_1_b hU hE hE' h₂).2 hy
  rw [hxy] at h2
  rw [mem_ball, dist_eq_norm] at h1 h2
  have h3 := spacing_le h₂ hne.symm
  have h4 := spacing_le h₁ hne
  rw [norm_sub_rev] at h4
  have h5 := norm_sub_le (p₁ x - e₁) (p₁ x - e₂)
  rw [sub_sub_sub_cancel_left] at h5
  have := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  linarith

/-- **Lemma 2.1(c)** is Hempel's bound [Hem79], quoted by the paper and not used in Sections 2 and
3, here with some constant `C`; Hempel's constant is `Γ(1/4)⁴ / 4π²`.
Only stated here; proved in `MLC/HempelA.lean` (`Gauss.hempel`) from the uniformization theorem. -/
def HempelBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → 1 / (‖z‖ * (C + |Real.log
    ‖z‖|)) ≤ lam {0, 1}ᶜ z

/-! ## 5. Lemma 2.3 (proved here without normal families) -/

/-- **Lemma 2.3.** -/
theorem lemma_2_3 (hU : Uniformization) {a : ℝ} (ha0 : 0 < a) (ha : a < 1) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (E : Set ℂ), E.Finite → E.Nontrivial → ∀ e ∈ E, ∀ p,
        CuspChart E e p →
      ∀ t : ℂ, ‖t‖ ≤ a → ‖p t - e‖ ≤ C * spacing E e ∧ ∀ e' ∈ E, e' ≠ e → c * ‖e - e'‖ ≤ ‖p t -
          e'‖ := by
  obtain ⟨p₀, h₀⟩ := hU.chart {0, 1} pair_finite pair_nontrivial 0 (by simp)
  have hsub : closedBall (0 : ℂ) a ⊆ ball 0 1 := closedBall_subset_ball ha
  have hK : IsCompact (closedBall (0 : ℂ) a) := isCompact_closedBall _ _
  have hne : (closedBall (0 : ℂ) a).Nonempty := ⟨0, mem_closedBall_self ha0.le⟩
  have hc := h₀.diff.continuousOn.mono hsub
  obtain ⟨x, hx, hxm⟩ := hK.exists_isMaxOn hne hc.norm
  obtain ⟨y, hy, hym⟩ := hK.exists_isMinOn hne (hc.sub (continuousOn_const (c := (1 : ℂ)))).norm
  have hy1 : 0 < ‖p₀ y - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    rcases eq_or_ne y 0 with rfl | h0
    · rw [h₀.zero] at h; exact zero_ne_one h
    · exact h₀.maps y (hsub hy) h0 (by rw [h]; simp)
  refine ⟨max 1 ‖p₀ x‖, ‖p₀ y - 1‖, le_max_left _ _, hy1, fun E hE hE' e he p h t ht => ⟨?_,
      fun e' he' hne' => ?_⟩⟩
  · obtain ⟨e', he', hne', hs⟩ := exists_nearest hE hE' e
    obtain ⟨F, -, -, -, h4, h5, -⟩ := h.normalized he he' hne' h₀
    have ht1 : t ∈ ball (0 : ℂ) 1 := hsub (by simpa using ht)
    have h6 : F t ∈ closedBall (0 : ℂ) a := by simpa using (h5 t ht1).trans ht
    rw [h4 t ht1, add_sub_cancel_left, norm_mul, hs, mul_comm]
    gcongr
    exact (hxm h6).trans (le_max_right _ _)
  · obtain ⟨F, -, -, -, h4, h5, -⟩ := h.normalized he he' hne' h₀
    have ht1 : t ∈ ball (0 : ℂ) 1 := hsub (by simpa using ht)
    have h6 : F t ∈ closedBall (0 : ℂ) a := by simpa using (h5 t ht1).trans ht
    rw [h4 t ht1, show e + (e' - e) * p₀ (F t) - e' = (e' - e) * (p₀ (F t) - 1) by ring, norm_mul,
      norm_sub_rev e e', mul_comm]
    gcongr
    exact hym h6

/-! ## 6. The lift of an inclusion; (2.1) -/

lemma cost_nonneg (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (hE' : E'.Finite)
    (hEE : E ⊆ E') (he : e ∈ E) :
    0 ≤ cost E E' e := by
  obtain ⟨p, h⟩ := hU.chart E hE hEn e he
  obtain ⟨q, h'⟩ := hU.chart E' hE' (hEn.mono hEE) e (hEE he)
  have h1 := h.norm_deriv_le h' hEE he
  refine Real.log_nonneg ?_
  rw [one_le_div (h'.rad_pos (hEE he)), h.rad_eq he, h'.rad_eq (hEE he)]; exact h1

/-- The lift `ι` of the inclusion `ℂ \ E' ⊆ ℂ \ E` to the cusp charts at `e` is `ι t = ζ t exp (-g
t)`, `|ζ| = 1`,
`Re g ≥ 0`, and `g 0` is the cost. (The paper rotates the chart so that `ζ = 1`.) -/
theorem CuspChart.exists_incl (h : CuspChart E e p) (h' : CuspChart E' e q) (hEE : E ⊆ E')
    (he : e ∈ E) :
    ∃ (ζ : ℂ) (g : ℂ → ℂ), ‖ζ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1,
        0 ≤ (g t).re) ∧
      g 0 = cost E E' e ∧ ∀ t ∈ ball (0 : ℂ) 1, p (ζ * t * Complex.exp (-g t)) = q t := by
  obtain ⟨F, h1, h2, h3, h4, h5, -, -, h8⟩ := h.compare he h'.diff h'.zero fun z hz hne hm =>
      h'.maps z hz hne (hEE hm)
  set k := dslope F 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds _
      one_pos)).2 h1
  have hFk : ∀ z, F z = z * k z := fun z => by
    have := sub_smul_dslope F 0 z
    simp only [sub_zero, smul_eq_mul, h5] at this
    rw [hk, this]
  have hk0 : k 0 = deriv F 0 := dslope_same F 0
  have hF' : deriv F 0 ≠ 0 := fun h0 => h'.deriv_ne (by rw [h8, h0, mul_zero])
  have hkne : ∀ z ∈ ball (0 : ℂ) 1, k z ≠ 0 := fun z hz h0 => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hF' (hk0 ▸ h0)
    · exact h3 z hz hz0 (by rw [hFk, h0, mul_zero])
  have hk1 : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ 1 := fun z hz => by
    have := Complex.norm_dslope_le_div_of_mapsTo_ball h1
      (by rw [h5]; exact h2.mono_right ball_subset_closedBall) hz
    simpa using this
  obtain ⟨l, hl0, hl, hle⟩ := Koebe.exists_log hkd hkne
  have hF0 : 0 < ‖deriv F 0‖ := norm_pos_iff.2 hF'
  have hcost : cost E E' e = -Real.log ‖deriv F 0‖ := by
    have hp := norm_pos_iff.2 h.deriv_ne
    rw [cost, h.rad_eq he, h'.rad_eq (hEE he), h8, norm_mul, ← Real.log_inv]
    congr 1; field_simp
  have hζ : ∀ z ∈ ball (0 : ℂ) 1, deriv F 0 / ‖deriv F 0‖ * Complex.exp (-(cost E E' e - l z)) =
      k z := fun z hz => by
    have h9 : Complex.exp (-(cost E E' e : ℂ)) = ‖deriv F 0‖ := by
      rw [hcost]; push_cast; rw [neg_neg, ← Complex.ofReal_exp, Real.exp_log hF0]
    have h10 : (‖deriv F 0‖ : ℂ) ≠ 0 := by exact_mod_cast hF0.ne'
    rw [neg_sub, sub_eq_add_neg, Complex.exp_add, h9, hle z hz, hk0]
    field_simp
  refine ⟨deriv F 0 / ‖deriv F 0‖, fun z => cost E E' e - l z, by simp [hF0.ne'],
    fun z hz => ((hl z hz).differentiableAt.const_sub _).differentiableWithinAt, fun z hz => ?_,
        by simp [hl0],
    fun z hz => ?_⟩
  · have h11 := hk1 z hz
    rw [← hζ z hz, norm_mul, norm_div, Complex.norm_real, norm_norm, div_self hF0.ne', one_mul,
        Complex.norm_exp,
      Real.exp_le_one_iff] at h11
    simpa using h11
  · rw [mul_right_comm, hζ z hz, mul_comm, ← hFk, h4 z hz]

/-- **Lemma 2.2, (2.1).** -/
theorem lemma_2_2_a (h : CuspChart E e p) (h' : CuspChart E' e q) (hEE : E ⊆ E') (he : e ∈ E) :
    ∃ (ζ : ℂ) (g : ℂ → ℂ), ‖ζ‖ = 1 ∧ DifferentiableOn ℂ g (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1,
        0 ≤ (g t).re) ∧
      g 0 = cost E E' e ∧ (∀ t ∈ ball (0 : ℂ) 1, p (ζ * t * Complex.exp (-g t)) = q t) ∧
      ∀ t : ℂ, ‖t‖ < 1 → ‖g t - cost E E' e‖ ≤ 2 * cost E E' e * ‖t‖ / (1 - ‖t‖) ∧
        ‖deriv g t‖ ≤ 2 * cost E E' e / (1 - ‖t‖) ^ 2 := by
  obtain ⟨ζ, g, h1, h2, h3, h4, h5⟩ := h.exists_incl h' hEE he
  exact ⟨ζ, g, h1, h2, h3, h4, h5, fun t ht => caratheodory h2 h3 h4 ht⟩

/-- The cost is at most the logarithm of the ratio of the spacings, plus `log C₀`. -/
lemma cost_le (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (hE' : E'.Finite)
    (hEE : E ⊆ E') (he : e ∈ E) :
    cost E E' e ≤ Real.log (C₀ * spacing E e / spacing E' e) := by
  have hEn' := hEn.mono hEE
  have h1 := lemma_2_1_a hU hE hEn he
  have h2 := lemma_2_1_a hU hE' hEn' (hEE he)
  have h3 := spacing_pos hE hEn e
  have h4 := spacing_pos hE' hEn' e
  have : 0 < rad E e := h3.trans_le h1.1
  have : 0 < rad E' e := h4.trans_le h2.1
  refine Real.log_le_log (by positivity) ?_
  have : 0 < C₀ * spacing E e := lt_of_lt_of_le ‹0 < rad E e› h1.2
  gcongr
  · exact h1.2
  · exact h2.1

/-- **Lemma 2.2, second bound of (2.2)** (true for every `e ∈ E`, not only for a nearest point). -/
theorem lemma_2_2_c (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (he : e ∈ E)
    {v : ℂ} (hv : v ∉ E) :
    cost E (insert v E) e ≤ log⁺ (spacing E e / ‖v - e‖) + Real.log C₀ := by
  have hC := one_le_C₀ hU
  have h1 := cost_le hU hE hEn (hE.insert v) (subset_insert v E) he
  have h3 := spacing_pos hE hEn e
  have hve : 0 < ‖v - e‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hv (h ▸ he))
  have h4 : min (spacing E e) ‖v - e‖ ≤ spacing (insert v E) e := by
    rw [spacing.eq_1 (insert v E), le_infDist (diff_nonempty (hEn.mono (subset_insert v E)) e)]
    rintro x ⟨hx, hne⟩
    rw [dist_comm, dist_eq_norm]
    rcases hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (spacing_le hx hne)
  have h5 : 0 < min (spacing E e) ‖v - e‖ := lt_min h3 hve
  refine h1.trans ?_
  have h6 : C₀ * spacing E e / spacing (insert v E) e ≤ C₀ * max 1 (spacing E e / ‖v - e‖) := by
    rw [mul_div_assoc]
    gcongr
    calc _ ≤ spacing E e / min (spacing E e) ‖v - e‖ := by gcongr
      _ ≤ _ := by
        rcases le_total (spacing E e) ‖v - e‖ with h7 | h7
        · rw [min_eq_left h7, div_self h3.ne']; exact le_max_left _ _
        · rw [min_eq_right h7]; exact le_max_right _ _
  refine (Real.log_le_log (by have := h5.trans_le h4; positivity) h6).trans ?_
  rw [Real.log_mul (by positivity) (by positivity), add_comm, Real.posLog_eq_log_max_one (by
      positivity)]

end PartD

section PartF

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 7. The area comparison: first bound of (2.2) -/

lemma hasFDerivWithinAt_real {f : ℂ → ℂ} {S : Set ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    HasFDerivWithinAt f ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)
        S z :=
  (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

/-- Change of variables for an injective holomorphic function. -/
lemma lintegral_image_holo {f : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hf : ∀ z ∈ S,
    DifferentiableAt ℂ f z)
    (hinj : InjOn f S) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in f '' S, g z = ∫⁻ z in S, ENNReal.ofReal (‖deriv f z‖ ^ 2) * g (f z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (fun z hz =>
      hasFDerivWithinAt_real (hf z hz)) hinj g]
  exact lintegral_congr fun z => by rw [Cyl.abs_det_smulRight]

lemma measurableSet_image_holo {f : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S) (hf : ∀ z ∈ S,
    DifferentiableAt ℂ f z)
    (hinj : InjOn f S) : MeasurableSet (f '' S) :=
  measurable_image_of_fderivWithin hS (fun z hz => hasFDerivWithinAt_real (hf z hz)) hinj

/-- The band `Y < y < 2 Y`, `y = -log |t|`. -/
def band (Y : ℝ) : Set ℂ := {t | Real.exp (-(2 * Y)) < ‖t‖ ∧ ‖t‖ < Real.exp (-Y)}

lemma isOpen_band (Y : ℝ) : IsOpen (band Y) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The requirements on `Y` in the proof of Lemma 2.2. -/
structure GoodY (Y : ℝ) : Prop where
  pos : 0 < Y
  lt_u : Real.exp (-Y) < u₀
  lt : Real.exp (-Y) < 1 / 8
  small : 24 * Y * Real.exp (-Y) ≤ 1

lemma exists_goodY (hU : Uniformization) : ∃ Y, GoodY Y := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun x : ℝ => 24 * (x ^ 1 * Real.exp (-x))) atTop (𝓝 (24 * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 24
  rw [mul_zero] at h2
  obtain ⟨Y, a, b, c, d⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((h1.eventually_lt_const (u₀_pos
      hU)).and
    ((h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)).and (h2.eventually_lt_const
        one_pos)))).exists
  exact ⟨Y, a, b, c, by rw [pow_one, ← mul_assoc] at d; exact d.le⟩

lemma GoodY.two_lt {Y : ℝ} (h : GoodY Y) : 2 < Y := by
  by_contra hc
  have h1 : Real.exp (-2) ≤ Real.exp (-Y) := Real.exp_le_exp.2 (by linarith [not_lt.1 hc])
  have h2 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]; norm_num
  have h3 : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h4 : (1 : ℝ) / 8 < (Real.exp 1 ^ 2)⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by positivity) h3
  linarith [h.lt]

lemma band_mem {Y : ℝ} {t : ℂ} (ht : t ∈ band Y) :
    0 < ‖t‖ ∧ t ≠ 0 ∧ Y < -Real.log ‖t‖ ∧ -Real.log ‖t‖ < 2 * Y := by
  have h0 : 0 < ‖t‖ := (Real.exp_pos _).trans ht.1
  refine ⟨h0, norm_pos_iff.1 h0, ?_, ?_⟩
  · have := (Real.log_lt_iff_lt_exp h0).2 ht.2; linarith
  · have := (Real.lt_log_iff_exp_lt h0).2 ht.1; linarith

/-- The ratio of the two densities on the band. -/
lemma band_ratio (h : CuspChart E e p) (h' : CuspChart E' e q) (hc : IsClosed E)
    (hc' : IsClosed E') (hEE : E ⊆ E') (he : e ∈ E) (hκ : 0 ≤ cost E E' e) {Y : ℝ}
    (hY : GoodY Y) {t : ℂ} (ht : t ∈ band Y) :
    ∃ ρ : ℝ,
      0 ≤ ρ ∧
        lam Eᶜ (q t) = ρ * lam E'ᶜ (q t) ∧
          ρ ≤ 1 - min 1 (cost E E' e) / (8 * Y + 2) ∧ (cost E E' e ≤ 1 → 1 / 4 ≤ ρ) :=
  by
  obtain ⟨ζ, g, hζ, hgd, hgp, -, hpq, hgb⟩ := lemma_2_2_a h h' hEE he
  set κ := cost E E' e
  obtain ⟨ht0, htn, hy1, hy2⟩ := band_mem ht
  have hY2 := hY.two_lt
  have h8 : ‖t‖ < 1 / 8 := ht.2.trans hY.lt
  have ht1 : ‖t‖ < 1 := by linarith
  have htb : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ht1
  obtain ⟨hg1, hg2⟩ := hgb t ht1
  set y := -Real.log ‖t‖ with hy
  have hyp : 0 < y := by
    linarith [hY.pos]
      -- the lift
  set F : ℂ → ℂ := fun t => ζ * t * Complex.exp (-g t) with hF
  have hgt := (hgd.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt
  have hFd : HasDerivAt F (ζ * Complex.exp (-g t) * (1 - t * deriv g t)) t :=
    by
    have := ((hasDerivAt_id' t).const_mul ζ).fun_mul hgt.fun_neg.cexp
    refine this.congr_deriv ?_
    ring
  have hFn : ‖F t‖ = ‖t‖ * Real.exp (-(g t).re) := by simp [hF, hζ, Complex.norm_exp]
  have hgp' := hgp t htb
  have hFlt : ‖F t‖ < 1 := by
    rw [hFn]
    have : Real.exp (-(g t).re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hF0 : F t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (norm_pos_iff.1 (by rw [hζ]; norm_num)) htn)
      (Complex.exp_ne_zero _)
  have hFl : -Real.log ‖F t‖ = y + (g t).re := by
    rw [hFn, Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hqd : deriv q t = deriv p (F t) * (ζ * Complex.exp (-g t) * (1 - t * deriv g t)) :=
    by
    have h1 :=
      HasDerivAt.comp (h₂ := p) t
        (h.analyticAt (mem_ball_zero_iff.2 hFlt)).differentiableAt.hasDerivAt hFd
    have h2 : p ∘ F =ᶠ[𝓝 t] q := by
      filter_upwards [isOpen_ball.mem_nhds htb] with z hz using hpq z hz
    exact (h1.congr_of_eventuallyEq h2.symm).deriv
  have hl1 := h.lam_mul hc (mem_ball_zero_iff.2 hFlt) hF0
  have hl2 := h'.lam_mul hc' htb htn
  rw [show p (F t) = q t from hpq t htb, hFl] at hl1
  rw [← hy] at hl2
  have hq0 : 0 < ‖deriv q t‖ :=
    by
    rcases (norm_nonneg (deriv q t)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hl2
      have : 0 < 1 / (‖t‖ * y) := by positivity
      linarith
    · exact h0
  have hyg : 0 < y + (g t).re := by linarith
  have hratio : lam Eᶜ (q t) * ‖deriv q t‖ = ‖1 - t * deriv g t‖ / (‖t‖ * (y + (g t).re)) :=
    by
    rw [hqd, norm_mul, ← mul_assoc, hl1, hFn, norm_mul, norm_mul, hζ, Complex.norm_exp,
      Complex.neg_re]
    have := Real.exp_pos (-(g t).re)
    field_simp
      -- estimates
  have hb1 : ‖t * deriv g t‖ ≤ 3 * κ * Real.exp (-Y) :=
    by
    rw [norm_mul]
    have h1 : 2 * κ / (1 - ‖t‖) ^ 2 ≤ 3 * κ :=
      by
      rw [div_le_iff₀ (by nlinarith)]
      have : (2 : ℝ) / 3 ≤ (1 - ‖t‖) ^ 2 := by nlinarith
      nlinarith
    calc
      _ ≤ Real.exp (-Y) * (3 * κ) :=
        mul_le_mul ht.2.le (hg2.trans h1) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have hb2 : ‖g t - κ‖ ≤ κ / 3 := by
    refine hg1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb3 := abs_le.1 ((Complex.abs_re_le_norm (g t - κ)).trans hb2)
  simp only [Complex.sub_re, Complex.ofReal_re] at hb3
  have hb4 : ‖1 - t * deriv g t‖ ≤ 1 + 3 * κ * Real.exp (-Y) := by
    have := norm_sub_le (1 : ℂ) (t * deriv g t); rw [norm_one] at this; linarith
  have hb5 : 1 - 3 * κ * Real.exp (-Y) ≤ ‖1 - t * deriv g t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (t * deriv g t); rw [norm_one] at this; linarith
  refine ⟨‖1 - t * deriv g t‖ * y / (y + (g t).re), by positivity, ?_, ?_, fun hκ1 => ?_⟩
  · refine mul_right_cancel₀ hq0.ne' ?_
    rw [hratio, mul_assoc, hl2]
    field_simp
  · have h1 : ‖1 - t * deriv g t‖ * y / (y + (g t).re) ≤ (y + κ / 4) / (y + κ / 2) :=
      by
      rw [div_le_div_iff₀ hyg (by linarith)]
      have h2 : ‖1 - t * deriv g t‖ * y ≤ y + κ / 4 :=
        by
        have h3 : ‖1 - t * deriv g t‖ * y ≤ (1 + 3 * κ * Real.exp (-Y)) * y := by gcongr
        have h4 : 12 * (y * Real.exp (-Y)) ≤ 1 :=
          by
          have : y * Real.exp (-Y) ≤ 2 * Y * Real.exp (-Y) := by gcongr
          linarith [hY.small]
        nlinarith
      have h5 : y + κ / 2 ≤ y + (g t).re := by linarith [hb3.1]
      exact mul_le_mul h2 h5 (by linarith) (by linarith)
    refine h1.trans ?_
    have h6 : (y + κ / 4) / (y + κ / 2) = 1 - (κ / 4) / (y + κ / 2) := by field_simp; ring
    rw [h6]
    have h7 : min 1 κ / (8 * Y + 2) ≤ κ / 4 / (y + κ / 2) :=
      by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      rcases le_total 1 κ with h8 | h8
      · rw [min_eq_left h8]
        have : 0 ≤ Y * (κ - 1) := mul_nonneg hY.pos.le (by linarith)
        linarith
      · rw [min_eq_right h8]
        have h9 : κ * y ≤ κ * (2 * Y) := mul_le_mul_of_nonneg_left hy2.le hκ
        have h10 : κ * κ ≤ κ * 1 := mul_le_mul_of_nonneg_left h8 hκ
        linarith
    linarith
  · rw [le_div_iff₀ hyg]
    have h1 : 5 / 8 ≤ ‖1 - t * deriv g t‖ :=
      by
      have : κ * Real.exp (-Y) ≤ 1 * (1 / 8) :=
        mul_le_mul hκ1 hY.lt.le (Real.exp_pos _).le one_pos.le
      linarith
    nlinarith [hb3.2]

/-- The area of the band in the cusp, a lower bound. -/
noncomputable def bandArea (Y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (Real.exp (-Y) * (2 * Y))) ^ 2) * volume (band Y)

lemma bandArea_pos {Y : ℝ} (hY : 0 < Y) : 0 < bandArea Y ∧ bandArea Y ≠ ⊤ := by
  have h1 : 0 < volume (band Y) := by
    refine (isOpen_band Y).measure_pos _ ⟨((Real.exp (-(3 / 2 * Y)) : ℝ) : ℂ), ?_⟩
    simp only [band, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos
        _), Real.exp_lt_exp]
    constructor <;> linarith
  have h2 : volume (band Y) ≠ ⊤ :=
    ((measure_mono (t := ball (0 : ℂ) (Real.exp (-Y))) (fun t (ht : t ∈ band Y) =>
      mem_ball_zero_iff.2 ht.2)).trans_lt measure_ball_lt_top).ne
  exact ⟨ENNReal.mul_pos (by simpa using by positivity) h1.ne', ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top h2⟩

lemma band_subset {Y : ℝ} (hY : GoodY Y) : band Y ⊆ ball 0 u₀ := fun _ ht =>
  mem_ball_zero_iff.2 (ht.2.trans hY.lt_u)

lemma GoodY.sub_one {Y : ℝ} (hY : GoodY Y) : band Y ⊆ ball 0 1 := fun t ht =>
  mem_ball_zero_iff.2 (ht.2.trans (hY.lt.trans (by norm_num)))

lemma bandArea_le (h' : CuspChart E' e q) (hc' : IsClosed E') {Y : ℝ} (hY : GoodY Y)
    (hinj : InjOn q (band Y)) :
    bandArea Y ≤ ∫⁻ z in q '' band Y, ENNReal.ofReal (lam E'ᶜ z ^ 2) := by
  rw [lintegral_image_holo (isOpen_band Y).measurableSet
    (fun z hz => (h'.analyticAt (hY.sub_one hz)).differentiableAt) hinj, bandArea,
        ← setLIntegral_const]
  refine setLIntegral_mono' (isOpen_band Y).measurableSet fun t ht => ?_
  obtain ⟨ht0, htn, hy1, hy2⟩ := band_mem ht
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_comm ‖deriv q t‖, h'.lam_mul hc'
      (hY.sub_one ht) htn]
  have hY0 := hY.pos
  have h1 : 0 < -Real.log ‖t‖ := by linarith
  have h2 := ht.2
  gcongr

lemma superadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (s : Finset ι) (f : α → ℝ≥0∞)
    (g : ι → α → ℝ≥0∞) : ∫⁻ a, f a ∂μ + ∑ i ∈ s, ∫⁻ a, g i a ∂μ ≤ ∫⁻ a, (f a + ∑ i ∈ s, g i a)
        ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    calc _ = ∫⁻ a, g i a ∂μ + (∫⁻ a, f a ∂μ + ∑ i ∈ s, ∫⁻ a, g i a ∂μ) := by abel
      _ ≤ ∫⁻ a, g i a ∂μ + ∫⁻ a, (f a + ∑ i ∈ s, g i a) ∂μ := by gcongr
      _ ≤ ∫⁻ a, (g i a + (f a + ∑ i ∈ s, g i a)) ∂μ := le_lintegral_add _ _
      _ = _ := lintegral_congr fun a => by abel

/-- The area gained in the cusps is at most `2 π`: `∑ c₁ min(1, κ_e) ≤ 2 π`. -/
lemma sum_min_cost (hU : Uniformization) {Y : ℝ} (hY : GoodY Y) (E : Finset ℂ) (hE : (E : Set
    ℂ).Nontrivial) {v : ℂ}
    (hv : v ∉ E) :
    ∑ e ∈ E, min 1 (cost E (insert v (E : Set ℂ)) e) / (8 * Y + 2) * (bandArea Y).toReal ≤ 2 * π
        := by
  set E' : Set ℂ := insert v (E : Set ℂ) with hE'
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  have hEf' : E'.Finite := hEf.insert v
  have hEE : (E : Set ℂ) ⊆ E' := subset_insert _ _
  have hEn' := hE.mono hEE
  have hp : ∀ e ∈ E, ∃ p, CuspChart E e p := fun e he => hU.chart E hEf hE e he
  have hq : ∀ e ∈ E, ∃ q, CuspChart E' e q := fun e he => hU.chart E' hEf' hEn' e (hEE he)
  choose! p hp using hp
  choose! q hq using hq
  have hκ : ∀ e ∈ E, 0 ≤ cost E E' e := fun e he => cost_nonneg hU hEf hE hEf' hEE he
  set m : ℂ → ℝ := fun e => min 1 (cost E E' e) / (8 * Y + 2) with hm
  have hY0 := hY.pos
  have hm0 : ∀ e ∈ E, 0 ≤ m e ∧ m e ≤ 1 := fun e he => by
    have h1 : 0 ≤ min 1 (cost E E' e) := le_min one_pos.le (hκ e he)
    refine ⟨by positivity, ?_⟩
    rw [hm]; simp only
    rw [div_le_one (by linarith)]
    linarith [min_le_left 1 (cost E E' e)]
  have hinj : ∀ e ∈ E, InjOn (q e) (band Y) := fun e he =>
    ((hq e he).lemma_2_1_b hU hEf' hEn' (hEE he)).1.mono (band_subset hY)
  set A : ℂ → Set ℂ := fun e => q e '' band Y with hA
  have hAm : ∀ e ∈ E, MeasurableSet (A e) := fun e he => measurableSet_image_holo (isOpen_band
      Y).measurableSet
    (fun z hz => ((hq e he).analyticAt (hY.sub_one hz)).differentiableAt) (hinj e he)
  have hAd : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ z, z ∈ A e₁ → z ∈ A e₂ → e₁ = e₂ := fun e₁ h₁ e₂ h₂ z hz₁ hz₂
      => by
    by_contra hne
    exact Set.disjoint_left.1 (lemma_2_1_b_disjoint hU hEf' hEn' (hEE h₁) (hEE h₂) hne (hq _ h₁)
        (hq _ h₂))
      (image_mono (band_subset hY) hz₁) (image_mono (band_subset hY) hz₂)
  have hAsub : ∀ e ∈ E, A e ⊆ E'ᶜ := fun e he => by
    rintro _ ⟨t, ht, rfl⟩; exact (hq e he).maps t (hY.sub_one ht) (band_mem ht).2.1
  -- pointwise inequality
  have hpt : ∀ z ∈ E'ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) + ∑ e ∈ E, (A e).indicator
      (fun z => ENNReal.ofReal (m e) * ENNReal.ofReal (lam E'ᶜ z ^ 2)) z ≤ ENNReal.ofReal (lam E'ᶜ
          z ^ 2) := by
    intro z hz
    have hmono : lam (E : Set ℂ)ᶜ z ≤ lam E'ᶜ z := lam_anti hEf'.isClosed.isOpen_compl
        (compl_subset_compl.2 hEE) hz
    have hl0 := lam_nonneg (E : Set ℂ)ᶜ z
    by_cases hex : ∃ e₀ ∈ E, z ∈ A e₀
    · obtain ⟨e₀, he₀, hz₀⟩ := hex
      rw [Finset.sum_eq_single e₀ (fun e he hne => indicator_of_notMem (fun h => hne (hAd e he e₀
          he₀ z h hz₀)) _)
        (fun h => absurd he₀ h), indicator_of_mem hz₀, ← ENNReal.ofReal_mul (hm0 e₀ he₀).1,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (hm0 e₀ he₀).1 (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨t, ht, rfl⟩ := hz₀
      obtain ⟨ρ, h0, h1, h2, -⟩ := band_ratio (hp e₀ he₀) (hq e₀ he₀) hEf.isClosed hEf'.isClosed
          hEE he₀ (hκ e₀ he₀)
        hY ht
      have h3 : ρ ≤ 1 - m e₀ := h2
      rw [h1, mul_pow]
      have h4 : ρ ^ 2 + m e₀ ≤ 1 := by nlinarith [(hm0 e₀ he₀).1, (hm0 e₀ he₀).2]
      nlinarith [sq_nonneg (lam E'ᶜ (q e₀ t))]
    · push Not at hex
      rw [Finset.sum_eq_zero fun e he => indicator_of_notMem (hex e he) _, add_zero]
      gcongr
  have h1 := superadd (μ := volume.restrict E'ᶜ) E (fun z => ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^
      2))
    (fun e => (A e).indicator fun z => ENNReal.ofReal (m e) * ENNReal.ofReal (lam E'ᶜ z ^ 2))
  have h2 := h1.trans (setLIntegral_mono' hEf'.isClosed.isOpen_compl.measurableSet hpt)
  have h3 : ∫⁻ z in E'ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) = ENNReal.ofReal (2 * π * (E.card
      - 1)) := by
    rw [← hU.area E hE]
    refine setLIntegral_congr ?_
    have : E'ᶜ = (E : Set ℂ)ᶜ \ {v} := by ext; simp [hE', and_comm]
    rw [this]; exact sdiff_null_ae_eq_self (by simp)
  have h4 : ∫⁻ z in E'ᶜ, ENNReal.ofReal (lam E'ᶜ z ^ 2) = ENNReal.ofReal (2 * π * E.card) := by
    have := hU.area (insert v E) (by rw [Finset.coe_insert]; exact hEn')
    rw [Finset.coe_insert, Finset.card_insert_of_notMem hv] at this
    rw [this]; congr 1; push_cast; ring
  have h5 : ∀ e ∈ E, ENNReal.ofReal (m e) * bandArea Y ≤ ∫⁻ z in E'ᶜ, (A e).indicator
      (fun z => ENNReal.ofReal (m e) * ENNReal.ofReal (lam E'ᶜ z ^ 2)) z := fun e he => by
    rw [setLIntegral_indicator (hAm e he), inter_eq_left.2 (hAsub e he),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact bandArea_le (hq e he) hEf'.isClosed hY (hinj e he)
  have hb := bandArea_pos hY0
  have hcard : (1 : ℝ) ≤ E.card := by
    exact_mod_cast Finset.card_pos.2 (by obtain ⟨x, hx⟩ := hE.nonempty; exact ⟨x, hx⟩)
  have h6 : ENNReal.ofReal (2 * π * (E.card - 1)) + ENNReal.ofReal (∑ e ∈ E, m e * (bandArea
      Y).toReal) ≤
      ENNReal.ofReal (2 * π * E.card) := by
    rw [← h3, ← h4]
    refine le_trans ?_ h2
    gcongr
    rw [ENNReal.ofReal_sum_of_nonneg fun e he => mul_nonneg (hm0 e he).1 ENNReal.toReal_nonneg]
    refine Finset.sum_le_sum fun e he => ?_
    rw [ENNReal.ofReal_mul (hm0 e he).1, ENNReal.ofReal_toReal hb.2]
    exact h5 e he
  have hs0 : 0 ≤ ∑ e ∈ E, m e * (bandArea Y).toReal :=
    Finset.sum_nonneg fun e he => mul_nonneg (hm0 e he).1 ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_add (by have := Real.pi_pos; nlinarith) hs0,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  linarith

/-- **Lemma 2.2, first bound of (2.2).** The constant is absolute: independent of `E`, `#E` and
`v`. -/
theorem lemma_2_2_b (hU : Uniformization) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (E : Finset ℂ), (E : Set ℂ).Nontrivial → ∀ v ∉ E, ∀ e' ∈ E,
      (∀ x ∈ E, ‖v - e'‖ ≤ ‖v - x‖) → ∑ e ∈ E.erase e', cost E (insert v (E : Set ℂ)) e ≤ C₁ := by
  obtain ⟨Y, hY⟩ := exists_goodY hU
  have hb := bandArea_pos hY.pos
  have hb' : 0 < (bandArea Y).toReal := ENNReal.toReal_pos hb.1.ne' hb.2
  have hY0 := hY.pos
  set M := max 1 (Real.log (2 * C₀)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hC := one_le_C₀ hU
  set c := (bandArea Y).toReal / (8 * Y + 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨2 * π * M / c, by positivity, fun E hE v hv e' he' hnear => ?_⟩
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  set E' : Set ℂ := insert v (E : Set ℂ) with hE'
  have hEE : (E : Set ℂ) ⊆ E' := subset_insert _ _
  have hκ : ∀ e ∈ E, 0 ≤ cost E E' e := fun e he => cost_nonneg hU hEf hE (hEf.insert v) hEE he
  have h1 := sum_min_cost hU hY E hE hv
  have h2 : ∀ e ∈ E.erase e', cost E E' e ≤ M * min 1 (cost E E' e) := fun e he => by
    obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
    have h3 : cost E E' e ≤ Real.log (2 * C₀) := by
      refine (cost_le hU hEf hE (hEf.insert v) hEE he).trans ?_
      have hs := spacing_pos hEf hE e
      have h4 : spacing E e / 2 ≤ spacing E' e := by
        rw [spacing.eq_1 E', le_infDist (diff_nonempty (hE.mono hEE) e)]
        rintro x ⟨hx, hxe⟩
        rw [dist_comm, dist_eq_norm]
        rcases hx with rfl | hx
        · have h5 := spacing_le (e := e) (E := (E : Set ℂ)) he' (Ne.symm hne)
          have h6 := hnear e he
          have h7 := norm_sub_le (x - e) (x - e')
          rw [sub_sub_sub_cancel_left] at h7
          linarith
        · have := spacing_le (e := e) hx hxe; linarith
      refine Real.log_le_log (by have := spacing_pos (hEf.insert v) (hE.mono hEE) e; positivity) ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h0 := hκ e he
    rcases le_total 1 (cost E E' e) with h4 | h4
    · rw [min_eq_left h4, mul_one]; exact h3.trans (le_max_right _ _)
    · rw [min_eq_right h4]; nlinarith
  have h3 : ∑ e ∈ E, min 1 (cost E E' e) * c ≤ 2 * π := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) h1
    rw [hc]; ring
  rw [← Finset.sum_mul] at h3
  calc _ ≤ ∑ e ∈ E.erase e', M * min 1 (cost E E' e) := Finset.sum_le_sum h2
    _ ≤ ∑ e ∈ E, M * min 1 (cost E E' e) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _)
        fun e he _ => mul_nonneg (by linarith) (le_min one_pos.le (hκ e he))
    _ = M * ∑ e ∈ E, min 1 (cost E E' e) := by rw [Finset.mul_sum]
    _ ≤ M * (2 * π / c) := by gcongr; rw [le_div_iff₀ hc0]; exact h3
    _ = _ := by ring

end PartF

section PartG

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 8. Inverses of maps close to rotations -/

/-- A right inverse with values in `U` of an injective holomorphic function is holomorphic. -/
lemma differentiableOn_of_rightInverse {f T : ℂ → ℂ} {U W : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (hW : IsOpen W) (hT : MapsTo T W U) (hfT : ∀ x ∈ W, f (T x) = x)
        : DifferentiableOn ℂ T W := by
  intro x hx
  have h1 := hT hx
  have h2 := Koebe.deriv_ne_zero_of_injOn hU hf hinj h1
  have hs := (hf.analyticAt (hU.mem_nhds h1)).hasStrictDerivAt
  have hl := (hs.hasStrictFDerivAt_equiv h2).eventually_left_inverse.self_of_nhds
  have hr := (hs.hasStrictFDerivAt_equiv h2).eventually_right_inverse
  have hd := (hs.to_localInverse h2).hasDerivAt
  change hs.localInverse f _ _ h2 (f (T x)) = T x at hl
  change ∀ᶠ y in 𝓝 (f (T x)), f (hs.localInverse f _ _ h2 y) = y at hr
  rw [hfT x hx] at hl hr hd
  refine (hd.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h3 : ∀ᶠ y in 𝓝 x, hs.localInverse f _ _ h2 y ∈ U :=
    hd.continuousAt.eventually (by rw [hl]; exact hU.mem_nhds h1)
  filter_upwards [hr, h3, hW.mem_nhds hx] with y hy hyU hyW
  exact hinj (hT hyW) hyU (by rw [hy, hfT y hyW])

lemma lipschitz_of_deriv {g : ℂ → ℂ} {ρ G : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hG : ∀ t ∈ ball (0 : ℂ) ρ, ‖deriv g t‖ ≤ G) {t s : ℂ} (ht : t ∈ ball (0 : ℂ) ρ)
        (hs : s ∈ ball (0 : ℂ) ρ) :
    ‖g t - g s‖ ≤ G * ‖t - s‖ :=
  (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => hg.differentiableAt (isOpen_ball.mem_nhds hx)) hG hs ht

/-- `t ↦ t exp (-g t)` is injective where `g` is nearly constant. -/
lemma inj_mul_exp {g : ℂ → ℂ} {ρ G κ η : ℝ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖g t - κ‖ ≤ η ∧ ‖deriv g t‖ ≤ G) (hη : η ≤ 1 / 8)
        (hG : ρ * G ≤ 1 / 8) :
    InjOn (fun t => t * Complex.exp (-g t)) (ball 0 ρ) := by
  intro t ht s hs h
  simp only at h
  have h1 : t = s * Complex.exp (g t - g s) := by
    rw [sub_eq_add_neg, Complex.exp_add, mul_left_comm, ← h, mul_left_comm, ← Complex.exp_add]; simp
  have h2 := lipschitz_of_deriv hg (fun t ht => (hb t ht).2) ht hs
  have h3 : ‖g t - g s‖ ≤ 1 := by
    have := norm_sub_le (g t - κ) (g s - κ)
    rw [sub_sub_sub_cancel_right] at this
    linarith [(hb t ht).1, (hb s hs).1]
  have h4 : ‖t - s‖ ≤ ‖s‖ * (2 * (G * ‖t - s‖)) := by
    have h5 : t - s = s * (Complex.exp (g t - g s) - 1) := by rw [mul_sub, ← h1, mul_one]
    calc ‖t - s‖ = ‖s‖ * ‖Complex.exp (g t - g s) - 1‖ := by rw [← norm_mul, ← h5]
      _ ≤ _ := by gcongr; exact (Complex.norm_exp_sub_one_le h3).trans (by gcongr)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hb t ht).2
  have h6 := mem_ball_zero_iff.1 hs
  have h7 : ‖s‖ * G ≤ 1 / 8 := (mul_le_mul_of_nonneg_right h6.le hG0).trans hG
  have h8 : ‖t - s‖ ≤ 1 / 4 * ‖t - s‖ := by nlinarith [norm_nonneg (t - s)]
  have h9 : ‖t - s‖ = 0 := by linarith [norm_nonneg (t - s)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h9)

/-- The inverse of `t ↦ t exp (-g t)` (in place of Rouché's theorem). -/
lemma exists_inv_mul_exp {g : ℂ → ℂ} {ρ G κ η : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0
    ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖g t - κ‖ ≤ η ∧ ‖deriv g t‖ ≤ G) (hη : η ≤ 1 / 8)
        (hG : ρ * G ≤ 1 / 8) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (ball 0 (ρ * Real.exp (-(κ + η)))) ∧
      MapsTo T (ball 0 (ρ * Real.exp (-(κ + η)))) (ball 0 ρ) ∧
      ∀ x ∈ ball (0 : ℂ) (ρ * Real.exp (-(κ + η))), T x * Complex.exp (-g (T x)) = x := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hb 0 (mem_ball_self hρ)).2
  have hex : ∀ x ∈ ball (0 : ℂ) (ρ * Real.exp (-(κ + η))), ∃ t ∈ ball (0 : ℂ) ρ, t * Complex.exp
      (-g t) = x := by
    intro x hx
    set r := ‖x‖ * Real.exp (κ + η) with hr
    have hrρ : r < ρ := by
      have := mem_ball_zero_iff.1 hx
      calc r < ρ * Real.exp (-(κ + η)) * Real.exp (κ + η) := by rw [hr]; gcongr
        _ = ρ := by rw [mul_assoc, ← Real.exp_add]; simp
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
    set F : ℂ → ℂ := fun t => x * Complex.exp (g t) with hF
    have hFn : ∀ t ∈ ball (0 : ℂ) ρ, ‖F t‖ ≤ r := fun t ht => by
      rw [hF, norm_mul, Complex.norm_exp, hr]
      gcongr
      have := (Complex.re_le_norm (g t - κ)).trans (hb t ht).1
      simp at this; linarith
    have hm : MapsTo F (closedBall 0 r) (closedBall 0 r) := fun t ht => by
      simpa using hFn t (hsub ht)
    have hc : ContractingWith (1 / 2) (hm.restrict F (closedBall 0 r) (closedBall 0 r)) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun t s => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      simp only [MapsTo.val_restrict_apply]
      have ht := hsub t.property; have hs := hsub s.property
      have h2 := lipschitz_of_deriv hg (fun t ht => (hb t ht).2) ht hs
      have h3 : ‖g t - g s‖ ≤ 1 := by
        have := norm_sub_le (g t - κ) (g s - κ)
        rw [sub_sub_sub_cancel_right] at this
        linarith [(hb t ht).1, (hb s hs).1]
      have h5 : F t - F s = F s * (Complex.exp (g t - g s) - 1) := by
        simp only [hF]; rw [Complex.exp_sub]; field_simp
      rw [h5, norm_mul]
      calc _ ≤ ρ * (2 * (G * ‖(t : ℂ) - s‖)) := by
            gcongr
            · exact (hFn s hs).trans hrρ.le
            · exact (Complex.norm_exp_sub_one_le h3).trans (by gcongr)
        _ = 2 * (ρ * G) * ‖(t : ℂ) - s‖ := by ring
        _ ≤ 1 / 2 * ‖(t : ℂ) - s‖ := by gcongr; linarith
        _ = _ := by simp
    obtain ⟨t, ht, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
        hm hc
      (mem_closedBall_self (by positivity : 0 ≤ r)) (edist_ne_top _ _)
    refine ⟨t, hsub ht, ?_⟩
    have : x * Complex.exp (g t) = t := hfix
    calc _ = x * Complex.exp (g t) * Complex.exp (-g t) := by rw [this]
      _ = x := by rw [mul_assoc, ← Complex.exp_add]; simp
  choose! T hT1 hT2 using hex
  refine ⟨T, ?_, hT1, hT2⟩
  exact differentiableOn_of_rightInverse (f := fun t => t * Complex.exp (-g t)) isOpen_ball
    (differentiableOn_id.mul hg.neg.cexp) (inj_mul_exp hg hb hη hG) isOpen_ball hT1 hT2

/-! ## 9. The covering step `P ∘ π = π ∘ rotation`, for `P z = z ^ 2 + c` -/

/-- `P⁻¹ F` for `P z = z ^ 2 + c`. -/
def pre (c : ℂ) (F : Set ℂ) : Set ℂ := (fun z => z ^ 2 + c) ⁻¹' F

lemma pre_finite (c : ℂ) {F : Set ℂ} (hF : F.Finite) : (pre c F).Finite := by
  have h : pre c F = ⋃ w ∈ F, {z | z ^ 2 = w - c} := by
    ext z; simp [pre, eq_sub_iff_add_eq]
  rw [h]
  refine hF.biUnion fun w _ => ?_
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) (n := 2) two_pos
  refine ({s, -s} : Set ℂ).toFinite.subset fun z hz => ?_
  have : z ^ 2 = s ^ 2 := by rw [hs]; exact hz
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

lemma cov_sq (c : ℂ) {F : Set ℂ} (hc : c ∈ F) : Cov (fun z => z ^ 2 + c) univ Fᶜ := by
  refine ⟨isOpen_univ, by fun_prop, ?_⟩
  have h1 := (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℂ).isCoveringMapOn_eval
  have h2 : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℂ).eval = fun z => z ^ 2 + c :=
      by ext; simp
  rw [h2] at h1
  have h3 : IsCoveringMapOn (fun z => z ^ 2 + c) Fᶜ := h1.mono fun x hx => by
    rintro ⟨z, hz, rfl⟩
    have hz₀ : z = 0 := by simpa using hz
    exact hx (by simpa [hz₀] using hc)
  exact h3.comp_homeomorph (Homeomorph.Set.univ ℂ)

/-- (2.5): in the cusp charts `P` is a rotation. -/
theorem covering_step {c a : ℂ} {F : Set ℂ} (hc : c ∈ F) (ha : a ≠ 0) (haF : a ^ 2 + c ∈ F)
    (h : CuspChart (pre c F) a p) (h' : CuspChart F (a ^ 2 + c) q) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (∀ t ∈ ball (0 : ℂ) 1, p t ^ 2 + c = q (ζ * t)) ∧
      ‖2 * a‖ * rad (pre c F) a = rad F (a ^ 2 + c) := by
  have hP : ∀ z : ℂ, HasDerivAt (fun z => z ^ 2 + c) (2 * z) z := fun z => by
    simpa using (hasDerivAt_pow 2 z).add_const c
  have ha2 : (2 * a) ≠ 0 := mul_ne_zero two_ne_zero ha
  -- lift of `q` through `P`, then through `p`
  obtain ⟨k, hk1, -, hk3, hk4⟩ := (cov_sq c hc).lift_puncture (a := a) (f := q) (z₀ := 0)
      (by fun_prop)
    (by rw [(hP a).deriv]; exact ha2) (fun h => h haF) (by simp) one_pos h'.diff h'.zero h'.maps
  obtain ⟨G, hG1, hG2, -, hG4, hG5, -, hG7, -⟩ := h.compare (f := k) haF hk1 hk4 fun z hz hne hm =>
    h'.maps z hz hne (by rw [← hk3 z hz]; exact hm)
  obtain ⟨F₁, hF1, hF2, -, hF4, hF5, -, hF7, hF8⟩ := h'.compare haF (f := fun z => p z ^ 2 + c)
    ((h.diff.pow 2).add_const c) (by simp only [h.zero]) fun z hz hne hm => h.maps z hz hne hm
  have hd1 : deriv q 0 = deriv q 0 * (deriv F₁ 0 * deriv G 0) := by
    have h1 : HasDerivAt F₁ (deriv F₁ 0) (G 0) := by
      rw [hG5]; exact (hF1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h2 := h1.comp 0 (hG1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h3 : HasDerivAt q (deriv q 0) ((F₁ ∘ G) 0) := by
      rw [Function.comp_apply, hG5, hF5]; exact h'.hasDerivAt
    have h4 := h3.comp 0 h2
    have h5 : q ∘ F₁ ∘ G =ᶠ[𝓝 0] q := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      simp only [Function.comp_apply]
      rw [hF4 _ (hG2 hz), hG4 z hz, hk3 z hz]
    exact (h4.congr_of_eventuallyEq h5.symm).deriv
  have hd2 : deriv F₁ 0 * deriv G 0 = 1 := mul_left_cancel₀ h'.deriv_ne (by rw [mul_one]; exact
      hd1.symm)
  have hF1n : ‖deriv F₁ 0‖ = 1 := by
    have h1 := congrArg norm hd2
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (deriv F₁ 0), norm_nonneg (deriv G 0)]
  obtain ⟨ζ, hζ1, hζ2⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) hF1
    (by rw [hF5]; exact hF2.mono_right ball_subset_closedBall) ⟨0, h00,
        by rw [dslope_same, hF1n]; simp⟩
  refine ⟨ζ, by simpa using hζ1, fun t ht => ?_, ?_⟩
  · have := hζ2 ht
    simp only [hF5, sub_zero, smul_eq_mul, zero_add] at this
    rw [← hF4 t ht, this, mul_comm]
  · have h1 : HasDerivAt (fun z => p z ^ 2 + c) (2 * a * deriv p 0) 0 := by
      have := (hP (p 0)).comp 0 h.hasDerivAt
      rw [h.zero] at this; exact this
    rw [h1.deriv] at hF8
    have h2 := congrArg norm hF8
    rw [norm_mul (2 * a), norm_mul (deriv q 0), hF1n, mul_one] at h2
    rw [h.rad_eq haF, h'.rad_eq haF]; exact h2

/-! ## 10. Cycles; Lemma 2.4 -/

/-- `b` runs through a cycle of `P z = z ^ 2 + c` of exact period `n` (`p` in the paper), indexed
by `ℕ`, periodically. -/
structure Cycle (c : ℂ) (n : ℕ) (b : ℕ → ℂ) : Prop where
  pos : 0 < n
  step : ∀ i, b (i + 1) = b i ^ 2 + c
  per : ∀ i, b (i + n) = b i
  inj : InjOn b (Iio n)

/-- The multiplier `∏ P' (b_i)`. -/
def mult (n : ℕ) (b : ℕ → ℂ) : ℂ := ∏ i ∈ Finset.range n, 2 * b i

/-- The points of the cycle. -/
noncomputable def orb (n : ℕ) (b : ℕ → ℂ) : Finset ℂ := (Finset.range n).image b

/-- `E ⊇ B` and `V` as in Lemma 2.4(a): finite, `V ∩ E = ∅`, `P(E) ∪ {c} ⊆ E ∪ V`. -/
structure Added (c : ℂ) (b : ℕ → ℂ) (E V : Set ℂ) : Prop where
  fin : E.Finite
  nontriv : E.Nontrivial
  finV : V.Finite
  disj : Disjoint E V
  cycle : ∀ i, b i ∈ E
  image : ∀ z ∈ E, z ^ 2 + c ∈ E ∪ V
  crit : c ∈ E ∪ V

variable {c : ℂ} {n : ℕ} {b : ℕ → ℂ} {V : Set ℂ}

lemma Added.subset_pre (h : Added c b E V) : E ⊆ pre c (E ∪ V) := fun z hz => h.image z hz

lemma Added.fin' (h : Added c b E V) : (E ∪ V).Finite := h.fin.union h.finV

lemma Added.nontriv' (h : Added c b E V) : (E ∪ V).Nontrivial := h.nontriv.mono subset_union_left

/-- The sum over a period does not depend on the starting point. -/
lemma sum_period {M : Type*} [AddCommGroup M] {f : ℕ → M} (hf : ∀ i, f (i + n) = f i) (i : ℕ) :
    ∑ m ∈ Finset.range n, f (i + m) = ∑ m ∈ Finset.range n, f m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun m => f (i + m)) n
    have h2 := Finset.sum_range_succ' (fun m => f (i + m)) n
    rw [h1, hf i, add_zero] at h2
    have h3 := add_right_cancel h2
    rw [h3]
    exact Finset.sum_congr rfl fun m _ => by congr 1; ring

lemma sum_window {f : ℕ → ℝ} (hf : ∀ i, f (i + n) = f i) (h0 : ∀ i, 0 ≤ f i) (i : ℕ) {l : ℕ}
    (hl : l ≤ n) :
    ∑ m ∈ Finset.range l, f (i + m) ≤ ∑ m ∈ Finset.range n, f m := by
  rw [← sum_period hf i]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun _ _ _ => h0 _

/-- **Lemma 2.4(a)**, with (2.3). (`d = 2`.) -/
theorem lemma_2_4_a (hU : Uniformization) (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (h : Added c b E
    V) :
    (∀ i, 0 ≤ cost E (pre c (E ∪ V)) (b i)) ∧
    (∀ i, ‖2 * b i‖ * rad (pre c (E ∪ V)) (b i) = rad (E ∪ V) (b (i + 1))) ∧
    (∀ i, Real.log (‖2 * b i‖ * rad E (b i) / rad E (b (i + 1))) =
      cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1))) ∧
    ∑ i ∈ Finset.range n, cost E (pre c (E ∪ V)) (b i) =
      Real.log ‖mult n b‖ + ∑ i ∈ Finset.range n, cost E (E ∪ V) (b i) := by
  have hpf := pre_finite c h.fin'
  have hE1 : ∀ i, b (i + 1) ∈ E ∪ V := fun i => Or.inl (h.cycle _)
  have hrad : ∀ i, 0 < rad E (b i) := fun i => by
    obtain ⟨p, hp⟩ := hU.chart E h.fin h.nontriv _ (h.cycle i); exact hp.rad_pos (h.cycle i)
  have hrad1 : ∀ i, 0 < rad (E ∪ V) (b i) := fun i => by
    obtain ⟨p, hp⟩ := hU.chart _ h.fin' h.nontriv' _ (Or.inl (h.cycle i)); exact hp.rad_pos
        (Or.inl (h.cycle i))
  have h2 : ∀ i, ‖2 * b i‖ * rad (pre c (E ∪ V)) (b i) = rad (E ∪ V) (b (i + 1)) := fun i => by
    have hm : b i ^ 2 + c ∈ E ∪ V := by rw [← hC.step]; exact hE1 i
    obtain ⟨p, hp⟩ := hU.chart _ hpf (h.nontriv.mono h.subset_pre) _ (h.subset_pre (h.cycle i))
    obtain ⟨q, hq⟩ := hU.chart _ h.fin' h.nontriv' _ hm
    obtain ⟨-, -, -, h3⟩ := covering_step h.crit (hb i) hm hp hq
    rw [h3, hC.step]
  have hn : ∀ i, 0 < ‖2 * b i‖ := fun i => norm_pos_iff.2 (mul_ne_zero two_ne_zero (hb i))
  have hrad2 : ∀ i, 0 < rad (pre c (E ∪ V)) (b i) := fun i => by
    have := h2 i; have h3 := hrad1 (i + 1); rw [← this] at h3
    exact pos_of_mul_pos_right h3 (hn i).le
  have h3 : ∀ i, Real.log (‖2 * b i‖ * rad E (b i) / rad E (b (i + 1))) =
      cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1)) := fun i => by
    have a1 := hrad i; have a2 := hrad (i + 1); have a3 := hrad1 (i + 1); have a4 :=
        hrad2 i; have a5 := hn i
    rw [cost, cost, ← Real.log_div (by positivity) (by positivity), ← h2 i]
    congr 1; field_simp
  refine ⟨fun i => cost_nonneg hU h.fin h.nontriv hpf h.subset_pre (h.cycle i), h2, h3, ?_⟩
  have h4 : ∑ i ∈ Finset.range n, Real.log (‖2 * b i‖ * rad E (b i) / rad E (b (i + 1))) =
      Real.log ‖mult n b‖ := by
    have : ∀ i, Real.log (‖2 * b i‖ * rad E (b i) / rad E (b (i + 1))) =
        Real.log ‖2 * b i‖ + (Real.log (rad E (b i)) - Real.log (rad E (b (i + 1)))) := fun i => by
      rw [Real.log_div (mul_pos (hn i) (hrad i)).ne' (hrad _).ne', Real.log_mul (hn i).ne' (hrad
          i).ne']; ring
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub', mult, norm_prod, Real.log_prod fun i _ =>
        (hn i).ne']
    have := hC.per 0
    rw [zero_add] at this
    rw [this, sub_self, add_zero]
  have h5 := sum_period (n := n) (f := fun i => cost E (E ∪ V) (b i)) (fun i => by rw [hC.per]) 1
  simp only [h3, Finset.sum_sub_distrib] at h4
  have h6 : ∑ i ∈ Finset.range n, cost E (E ∪ V) (b (i + 1)) = ∑ i ∈ Finset.range n,
      cost E (E ∪ V) (b (1 + i)) :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm]
  rw [h6, h5] at h4
  linarith

lemma mem_orb {i : ℕ} (hC : Cycle c n b) : b i ∈ orb n b := by
  have h : ∀ k, b (i % n + n * k) = b (i % n) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hC.per, ih]
  refine Finset.mem_image.2 ⟨i % n, Finset.mem_range.2 (Nat.mod_lt _ hC.pos), ?_⟩
  rw [← h (i / n), Nat.mod_add_div]

lemma orb_nontrivial (hC : Cycle c n b) (hn : 2 ≤ n) : (orb n b : Set ℂ).Nontrivial :=
  ⟨b 0, mem_orb hC, b 1, mem_orb hC, fun h => zero_ne_one (hC.inj (by simp; omega)
      (by simp; omega) h)⟩

/-- `b 0` has the smallest modulus `r > 0`, and `r'` is the second smallest one, counted with
multiplicity. -/
structure Moduli (n : ℕ) (b : ℕ → ℂ) (r' : ℝ) : Prop where
  pos : b 0 ≠ 0
  low : ∀ i, ‖b 0‖ ≤ ‖b i‖
  mem : ∃ j, 0 < j ∧ j < n ∧ ‖b j‖ = r'
  second : ∀ j, 0 < j → j < n → r' ≤ ‖b j‖

lemma Moduli.ne {r' : ℝ} (h : Moduli n b r') (i : ℕ) : b i ≠ 0 :=
  norm_pos_iff.1 ((norm_pos_iff.2 h.pos).trans_le (h.low i))

/-- **Lemma 2.4(b)**, the elementary statements: `c ∉ B`, `dist(c, B) = |c - b_1| = r ^ 2`, and
`P⁻¹(B ∪ {c}) = {0} ∪ B ∪ -B`. -/
theorem lemma_2_4_b_sets (hC : Cycle c n b) {r' : ℝ} (hr : Moduli n b r') :
    c ∉ orb n b ∧ infDist c (orb n b) = ‖c - b 1‖ ∧ ‖c - b 1‖ = ‖b 0‖ ^ 2 ∧ (∀ x ∈ orb n b,
        ‖c - b 1‖ ≤ ‖c - x‖) ∧
      pre c (insert c (orb n b : Set ℂ)) = {0} ∪ ((orb n b : Set ℂ) ∪ (fun z => -z)
          '' (orb n b : Set ℂ)) := by
  have hd : ∀ i, ‖c - b (i + 1)‖ = ‖b i‖ ^ 2 := fun i => by
    rw [hC.step, sub_add_cancel_right, norm_neg, norm_pow]
  have hpred : ∀ x ∈ orb n b, ∃ i, x = b (i + 1) := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨i + n - 1, ?_⟩
    rw [Nat.sub_add_cancel (by have := hC.pos; omega), hC.per]
  have h1 : ‖c - b 1‖ = ‖b 0‖ ^ 2 := hd 0
  have h2 : ∀ x ∈ orb n b, ‖c - b 1‖ ≤ ‖c - x‖ := fun x hx => by
    obtain ⟨i, rfl⟩ := hpred x hx
    rw [h1, hd]; gcongr; exact hr.low i
  have h3 : c ∉ orb n b := fun h => by
    have := h2 c h
    rw [sub_self, norm_zero, h1] at this
    have := norm_pos_iff.2 hr.pos
    nlinarith
  refine ⟨h3, ?_, h1, h2, ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (mem_orb hC)
    · rw [le_infDist ⟨b 1, mem_orb hC⟩]
      intro x hx; rw [dist_eq_norm]; exact h2 x hx
  · ext z
    simp only [pre, mem_preimage, mem_insert_iff, add_eq_right, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true,
      pow_eq_zero_iff, singleton_union, mem_union, mem_image, Finset.mem_coe]
    refine or_congr_right ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hpred _ h
      rw [hC.step, add_left_inj, sq_eq_sq_iff_eq_or_eq_neg] at hi
      rcases hi with rfl | rfl
      · exact Or.inl (mem_orb hC)
      · exact Or.inr ⟨_, mem_orb hC, rfl⟩
    · rintro (h | ⟨x, h, rfl⟩)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; rw [← hC.step]; exact mem_orb hC
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; rw [neg_sq, ← hC.step]; exact mem_orb hC

/-- `E = B`, `V = {c}` satisfies the hypotheses of Lemma 2.4(a). -/
lemma added_orb (hC : Cycle c n b) (hn : 2 ≤ n) (hc : c ∉ orb n b) : Added c b (orb n b) {c} where
  fin := (orb n b).finite_toSet
  nontriv := orb_nontrivial hC hn
  finV := finite_singleton _
  disj := by simpa using hc
  cycle _ := mem_orb hC
  image z hz := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    rw [← hC.step]; exact Or.inl (mem_orb hC)
  crit := Or.inr rfl

/-- **Lemma 2.4(b)**, (2.4), for `d = 2`, with `L = r' / r`. The constant is absolute: independent
of the period. -/
theorem lemma_2_4_b (hU : Uniformization) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (r' : ℝ), Cycle c n b → 2 ≤ n → Moduli n b r' →
      ∑ i ∈ Finset.range n, cost (orb n b) (orb n b ∪ {c}) (b i) ≤ 2 * Real.log (r' / ‖b 0‖) + C₂ ∧
      Real.log (r' / ‖b 0‖) - C₂ ≤ cost (orb n b) (pre c (orb n b ∪ {c})) (b 0) ∧
      ∑ i ∈ Finset.Ico 1 n, cost (orb n b) (pre c (orb n b ∪ {c})) (b i) ≤
        Real.log ‖mult n b‖ + Real.log (r' / ‖b 0‖) + 2 * C₂ := by
  obtain ⟨C₁, hC1, hC₁⟩ := lemma_2_2_b hU
  have hC0 := one_le_C₀ hU
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC0
  have hl2C : Real.log (2 * C₀) = Real.log 2 + Real.log C₀ := Real.log_mul (by norm_num)
      (by positivity)
  refine ⟨C₁ + Real.log (2 * C₀), by rw [hl2C]; linarith, fun c n b r' hC hn hr => ?_⟩
  obtain ⟨hc, -, hc1, hc2, -⟩ := lemma_2_4_b_sets hC hr
  have hA := added_orb hC hn hc
  obtain ⟨hκs, -, -, hsum⟩ := lemma_2_4_a hU hC hr.ne hA
  have hB := orb_nontrivial hC hn
  have hr0 : 0 < ‖b 0‖ := norm_pos_iff.2 hr.pos
  obtain ⟨j, hj0, hjn, hj⟩ := hr.mem
  have hL1 : ‖b 0‖ ≤ r' := hj ▸ hr.low j
  set L := r' / ‖b 0‖ with hL
  have hL1' : 1 ≤ L := (one_le_div hr0).2 hL1
  have hrL : r' = L * ‖b 0‖ := by rw [hL]; field_simp
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1'
  -- first bound
  have hs1 : spacing (orb n b) (b 1) ≤ 2 * L ^ 2 * ‖b 0‖ ^ 2 := by
    have hne : b (j + 1) ≠ b 1 := fun h => by
      rcases (Nat.lt_or_ge (j + 1) n) with h1 | h1
      · have := hC.inj (show j + 1 ∈ Iio n from h1) (show 1 ∈ Iio n by simp; omega) h; omega
      · have h2 : j + 1 = 0 + n := by omega
        rw [h2, hC.per] at h
        exact zero_ne_one (hC.inj (by simp; omega) (by simp; omega) h)
    refine (spacing_le (mem_orb hC) hne).trans ?_
    rw [hC.step, hC.step 0, add_sub_add_right_eq_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, hj, hrL]
    nlinarith [sq_nonneg ‖b 0‖, mul_nonneg (sub_nonneg.2 (one_le_pow₀ hL1' : 1 ≤ L ^ 2))
        (sq_nonneg ‖b 0‖)]
  have hins : (orb n b ∪ {c} : Set ℂ) = insert c (orb n b : Set ℂ) := union_singleton
  have hsumκ : ∑ i ∈ Finset.range n, cost (orb n b) (orb n b ∪ {c}) (b i) =
      ∑ x ∈ orb n b, cost (orb n b) (orb n b ∪ {c}) x := by
    rw [orb, Finset.sum_image fun x hx y hy h => hC.inj (by simpa using hx) (by simpa using hy) h]
  have hfirst : ∑ i ∈ Finset.range n, cost (orb n b) (orb n b ∪ {c}) (b i) ≤
      2 * Real.log L + (C₁ + Real.log (2 * C₀)) := by
    rw [hsumκ, ← Finset.add_sum_erase _ _ (mem_orb hC : b 1 ∈ orb n b), hins]
    have h1 := hC₁ (orb n b) hB c hc (b 1) (mem_orb hC) hc2
    have h2 := lemma_2_2_c hU (orb n b).finite_toSet hB (mem_orb hC : b 1 ∈ orb n b) hc
    have h3 : log⁺ (spacing (orb n b) (b 1) / ‖c - b 1‖) ≤ Real.log 2 + 2 * Real.log L := by
      have h4 : Real.log 2 + 2 * Real.log L = Real.log (2 * L ^ 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      rw [h4, Real.posLog_def]
      refine max_le (Real.log_nonneg (by nlinarith)) ?_
      refine Real.log_le_log (div_pos (spacing_pos (orb n b).finite_toSet hB _)
          (by rw [hc1]; positivity)) ?_
      rw [hc1, div_le_iff₀ (by positivity)]; exact hs1
    rw [hl2C]; linarith
  -- second bound
  have hsecond : Real.log L - (C₁ + Real.log (2 * C₀)) ≤ cost (orb n b) (pre c (orb n b ∪
      {c})) (b 0) := by
    rcases lt_or_ge L 2 with h2 | h2
    · have h3 : Real.log L ≤ Real.log 2 := Real.log_le_log (by linarith) h2.le
      have := hκs 0
      rw [hl2C]; linarith
    · have hpre0 : (0 : ℂ) ∈ pre c (orb n b ∪ {c}) := by simp [pre]
      have hpf := pre_finite c hA.fin'
      have hpn := hA.nontriv.mono hA.subset_pre
      have hs := spacing_le hpre0 hr.pos.symm
      rw [zero_sub, norm_neg] at hs
      have h3 := (lemma_2_1_a hU hpf hpn (hA.subset_pre (hA.cycle 0))).2
      have h4 := (lemma_2_1_a hU hA.fin hA.nontriv (hA.cycle 0)).1
      have h4' := (lemma_2_1_a hU hpf hpn (hA.subset_pre (hA.cycle 0))).1
      have h6 : (L - 1) * ‖b 0‖ ≤ spacing (orb n b) (b 0) := by
        rw [spacing, le_infDist (diff_nonempty hB _)]
        rintro x ⟨hx, hne⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        have hi0 : 0 < i := Nat.pos_of_ne_zero fun h => hne (by rw [h]; rfl)
        have h7 := hr.second i hi0 (Finset.mem_range.1 hi)
        have h8 := norm_sub_norm_le (b i) (b 0)
        rw [dist_comm, dist_eq_norm]
        rw [hrL] at h7; linarith
      have h7 : 0 < rad (pre c (orb n b ∪ {c})) (b 0) := (spacing_pos hpf hpn _).trans_le h4'
      have h8 : L / (2 * C₀) ≤ rad (orb n b) (b 0) / rad (pre c (orb n b ∪ {c})) (b 0) := by
        rw [div_le_div_iff₀ (by positivity) h7]
        have h9 : rad (pre c (orb n b ∪ {c})) (b 0) ≤ C₀ * ‖b 0‖ := h3.trans (by gcongr)
        have h10 : L * ‖b 0‖ ≤ 2 * rad (orb n b) (b 0) := by nlinarith
        calc _ ≤ L * (C₀ * ‖b 0‖) := by gcongr
          _ = C₀ * (L * ‖b 0‖) := by ring
          _ ≤ C₀ * (2 * rad (orb n b) (b 0)) := by gcongr
          _ = _ := by ring
      have h9 := Real.log_le_log (by positivity) h8
      rw [Real.log_div (by positivity) (by positivity)] at h9
      rw [cost]; linarith
  refine ⟨hfirst, hsecond, ?_⟩
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), ← Finset.range_eq_Ico] at hsum
  rw [zero_add] at hsum
  linarith

end PartG

section PartH

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E V : Set ℂ} {c : ℂ} {n : ℕ} {b : ℕ → ℂ}

/-! ## 11. One step, and the composition of `l` steps, with constants independent of the period -/

/-- The constant of (2.1) on `|t| < ρ`. -/
noncomputable def A₁ (ρ : ℝ) : ℝ := 2 * ρ / (1 - ρ) ^ 2

lemma A₁_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ A₁ ρ := by unfold A₁; positivity

/-- (2.1) in the form used: `|g - κ| ≤ A κ` and `ρ |g'| ≤ A κ` on `|t| < ρ`. -/
lemma bounds_A₁ {g : ℂ → ℂ} {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (h : ∀ t : ℂ, ‖t‖ < 1 → ‖g t - κ‖ ≤ 2 * κ * ‖t‖ / (1 - ‖t‖) ∧ ‖deriv g t‖ ≤ 2 * κ / (1 - ‖t‖)
        ^ 2) :
    ∀ t ∈ ball (0 : ℂ) ρ, ‖g t - κ‖ ≤ A₁ ρ * κ ∧ ‖deriv g t‖ ≤ A₁ ρ * κ / ρ := by
  intro t ht
  have ht' := mem_ball_zero_iff.1 ht
  obtain ⟨h1, h2⟩ := h t (ht'.trans hρ1)
  have h3 : 0 < 1 - ρ := by linarith
  have h4 : 0 < 1 - ‖t‖ := by linarith
  constructor
  · refine h1.trans ?_
    calc 2 * κ * ‖t‖ / (1 - ‖t‖) ≤ 2 * κ * ρ / (1 - ρ) ^ 2 := by
          refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
          nlinarith
      _ = _ := by rw [A₁]; ring
  · refine h2.trans ?_
    calc 2 * κ / (1 - ‖t‖) ^ 2 ≤ 2 * κ / (1 - ρ) ^ 2 := by gcongr
      _ = _ := by rw [A₁]; field_simp

/-- One step `S = ι ∘ ζ ∘ (ι^*)⁻¹` in the cusp charts of `E`: `P ∘ p₁ = p₂ ∘ S`, `S x = ζ x exp (𝓔
x)`. -/
theorem step (hU : Uniformization) (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (h : Added c b E V)
    (i : ℕ) {p₁ p₂ : ℂ → ℂ}
    (h₁ : CuspChart E (b i) p₁) (h₂ : CuspChart E (b (i + 1)) p₂) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hA : A₁ ρ * (cost E (pre c (E ∪ V)) (b i) + cost E (E ∪ V) (b (i + 1))) ≤ 1 / 8) :
    ∃ (ζ : ℂ) (Er : ℂ → ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Er (ball 0 (ρ * Real.exp (-((1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b i))))) ∧
      InjOn (fun x => ζ * x * Complex.exp (Er x))
        (ball 0 (ρ * Real.exp (-((1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b i))))) ∧
      Er 0 = ((cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1)) : ℝ) : ℂ) ∧
      ∀ x ∈ ball (0 : ℂ) (ρ * Real.exp (-((1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b i)))),
        ‖ζ * x * Complex.exp (Er x)‖ < 1 ∧
        ‖Er x - ((cost E (pre c (E ∪ V)) (b i) - cost E (E ∪ V) (b (i + 1)) : ℝ) : ℂ)‖ ≤
          A₁ ρ * (cost E (pre c (E ∪ V)) (b i) + cost E (E ∪ V) (b (i + 1))) ∧
        p₁ x ^ 2 + c = p₂ (ζ * x * Complex.exp (Er x)) := by
  have hE1 : b i ^ 2 + c ∈ E ∪ V := by rw [← hC.step]; exact Or.inl (h.cycle _)
  have hpf := pre_finite c h.fin'
  have hpn := h.nontriv.mono h.subset_pre
  obtain ⟨ps, hps⟩ := hU.chart _ hpf hpn _ (h.subset_pre (h.cycle i))
  obtain ⟨q, hq⟩ := hU.chart _ h.fin' h.nontriv' _ hE1
  obtain ⟨ζ₂, hζ₂, hrot, -⟩ := covering_step h.crit (hb i) hE1 hps hq
  rw [← hC.step] at hq
  obtain ⟨ζs, gs, hζs, hgsd, hgsp, hgs0, hps', hgsb⟩ := lemma_2_2_a h₁ hps h.subset_pre (h.cycle i)
  obtain ⟨ζ₁, g, hζ₁, hgd, hgp, hg0, hq', hgb⟩ := lemma_2_2_a h₂ hq subset_union_left (h.cycle _)
  have hκs : 0 ≤ cost E (pre c (E ∪ V)) (b i) := cost_nonneg hU h.fin h.nontriv hpf h.subset_pre
      (h.cycle i)
  have hκ : 0 ≤ cost E (E ∪ V) (b (i + 1)) := cost_nonneg hU h.fin h.nontriv h.fin'
      subset_union_left (h.cycle _)
  set κs := cost E (pre c (E ∪ V)) (b i)
  set κ := cost E (E ∪ V) (b (i + 1))
  have hA0 := A₁_nonneg hρ
  have b1 := bounds_A₁ hκs hρ hρ1 hgsb
  have b2 := bounds_A₁ hκ hρ hρ1 hgb
  have hsub : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  have hx1 : A₁ ρ * κs ≤ 1 / 8 := by nlinarith [mul_nonneg hA0 hκ]
  have hx2 : A₁ ρ * κ ≤ 1 / 8 := by nlinarith [mul_nonneg hA0 hκs]
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_inv_mul_exp hρ (hgsd.mono hsub)
      b1 hx1 (by rw [mul_div_cancel₀ _ hρ.ne']; exact hx1)
  rw [show κs + A₁ ρ * κs = (1 + A₁ ρ) * κs by ring] at hT1 hT2 hT3
  set R := ρ * Real.exp (-((1 + A₁ ρ) * κs))
  have hR : 0 < R := by positivity
  have hζs0 : ζs ≠ 0 := norm_pos_iff.1 (by rw [hζs]; norm_num)
  have hζ₁0 : ζ₁ ≠ 0 := norm_pos_iff.1 (by rw [hζ₁]; norm_num)
  have hζ₂0 : ζ₂ ≠ 0 := norm_pos_iff.1 (by rw [hζ₂]; norm_num)
  have hrot1 : MapsTo (fun x => ζs⁻¹ * x) (ball 0 R) (ball 0 R) := fun x hx => by
    simpa [hζs] using hx
  have hrot2 : MapsTo (fun x => ζ₂ * x) (ball 0 ρ) (ball 0 ρ) := fun x hx => by
    simpa [hζ₂] using hx
  have hTρ : ∀ x ∈ ball (0 : ℂ) R, T (ζs⁻¹ * x) ∈ ball (0 : ℂ) ρ := fun x hx => hT2 (hrot1 hx)
  have hT0 : T 0 = 0 := by
    have := hT3 0 (mem_ball_self hR)
    exact (mul_eq_zero.1 this).resolve_right (Complex.exp_ne_zero _)
  set Er : ℂ → ℂ := fun x => gs (T (ζs⁻¹ * x)) - g (ζ₂ * T (ζs⁻¹ * x)) with hEr
  have hTd : DifferentiableOn ℂ (fun x => T (ζs⁻¹ * x)) (ball 0 R) := hT1.comp (by fun_prop) hrot1
  -- the value of the step
  have hS : ∀ x ∈ ball (0 : ℂ) R, ζ₁ * ζ₂ * ζs⁻¹ * x * Complex.exp (Er x) =
      ζ₁ * (ζ₂ * T (ζs⁻¹ * x)) * Complex.exp (-g (ζ₂ * T (ζs⁻¹ * x))) := fun x hx => by
    have h1 := hT3 _ (hrot1 hx)
    simp only at h1
    have h2 : T (ζs⁻¹ * x) = ζs⁻¹ * x * Complex.exp (gs (T (ζs⁻¹ * x))) := by
      nth_rewrite 2 [← h1]
      rw [mul_assoc, ← Complex.exp_add]; simp
    rw [hEr]; simp only
    rw [sub_eq_add_neg, Complex.exp_add]
    calc _ = ζ₁ * (ζ₂ * (ζs⁻¹ * x * Complex.exp (gs (T (ζs⁻¹ * x))))) * Complex.exp (-g (ζ₂ * T
        (ζs⁻¹ * x))) := by ring
      _ = _ := by rw [← h2]
  refine ⟨ζ₁ * ζ₂ * ζs⁻¹, Er, by simp [hζs, hζ₁, hζ₂], ?_, ?_, ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact ((hgsd.mono hsub).comp hTd hTρ).sub ((hgd.mono hsub).comp (hTd.const_mul ζ₂)
      fun x hx => hrot2 (hTρ x hx))
  · intro x hx y hy hxy
    simp only at hxy
    rw [hS x hx, hS y hy, mul_assoc ζ₁, mul_assoc ζ₁] at hxy
    have h1 := inj_mul_exp (hgd.mono hsub) b2 hx2 (by rw [mul_div_cancel₀ _ hρ.ne']; exact hx2)
      (hrot2 (hTρ x hx)) (hrot2 (hTρ y hy)) (mul_left_cancel₀ hζ₁0 hxy)
    have h2 := mul_left_cancel₀ hζ₂0 h1
    have h3 := hT3 _ (hrot1 hx)
    have h4 := hT3 _ (hrot1 hy)
    simp only at h3 h4
    rw [h2, h4] at h3
    exact (mul_left_cancel₀ (inv_ne_zero hζs0) h3).symm
  · simp only [hEr, mul_zero, hT0, hgs0, hg0]; push_cast; ring
  · rw [hS x hx]
    have h1 := hrot2 (hTρ x hx)
    have h2 := hgp _ (hsub h1)
    have h3 := mem_ball_zero_iff.1 (hsub h1)
    simp only at h2 h3
    rw [norm_mul, norm_mul, hζ₁, one_mul, Complex.norm_exp]
    have h4 : Real.exp (-g (ζ₂ * T (ζs⁻¹ * x))).re ≤ 1 := Real.exp_le_one_iff.2 (by simpa using h2)
    nlinarith [norm_nonneg (ζ₂ * T (ζs⁻¹ * x))]
  · have h1 := (b1 _ (hTρ x hx)).1
    have h2 := (b2 _ (hrot2 (hTρ x hx))).1
    have h3 := norm_sub_le (gs (T (ζs⁻¹ * x)) - κs) (g (ζ₂ * T (ζs⁻¹ * x)) - κ)
    simp only at h2
    rw [show Er x - ((κs - κ : ℝ) : ℂ) = (gs (T (ζs⁻¹ * x)) - κs) - (g (ζ₂ * T (ζs⁻¹ * x)) - κ) by
      simp only [hEr]; push_cast; ring]
    linarith
  · have h1 := hsub (hTρ x hx)
    have h2 := hrot _ h1
    have h3 := hps' _ h1
    have h4 := hT3 _ (hrot1 hx)
    simp only at h4
    rw [mul_assoc, h4, mul_inv_cancel_left₀ hζs0] at h3
    rw [← h3] at h2
    rw [h2, hS x hx, hq' _ (hsub (hrot2 (hTρ x hx)))]

/-- The data of `l` steps from `b_i` in the cusp charts of `E`, on `|x| < h`:
`P^l ∘ π_{b_i} = π_{b_{i+l}} ∘ Φ`, `Φ x = ζ x exp (𝓔 x)`, with `𝓔` close to `D` within `A`. -/
structure Steps (c : ℂ) (p₁ p₂ : ℂ → ℂ) (l : ℕ) (h D A : ℝ) (ζ : ℂ) (Er : ℂ → ℂ) : Prop where
  norm : ‖ζ‖ = 1
  diff : DifferentiableOn ℂ Er (ball 0 h)
  inj : InjOn (fun x => ζ * x * Complex.exp (Er x)) (ball 0 h)
  zero : Er 0 = D
  lt : ∀ x ∈ ball (0 : ℂ) h, ‖ζ * x * Complex.exp (Er x)‖ < 1
  bound : ∀ x ∈ ball (0 : ℂ) h, ‖Er x - D‖ ≤ A
  semi : ∀ x ∈ ball (0 : ℂ) h, (fun z => z ^ 2 + c)^[l] (p₁ x) = p₂ (ζ * x * Complex.exp (Er x))

lemma Steps.norm_eq {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l
    h D A ζ Er)
    (x : ℂ) : ‖ζ * x * Complex.exp (Er x)‖ = ‖x‖ * Real.exp (Er x).re := by
  rw [norm_mul, norm_mul, H.norm, one_mul, Complex.norm_exp]

lemma Steps.re_bound {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l
    h D A ζ Er)
    {x : ℂ} (hx : x ∈ ball (0 : ℂ) h) : D - A ≤ (Er x).re ∧ (Er x).re ≤ D + A := by
  have := abs_le.1 ((Complex.abs_re_le_norm _).trans (H.bound x hx))
  simp at this; constructor <;> linarith

/-- **Composition of `l` steps** (the heart of Lemma 2.5, Proposition 2.6 and Proposition 3.4).
The hypotheses only
involve partial sums of costs along the orbit; nothing depends on the period. -/
theorem chain (hU : Uniformization) (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (h : Added c b E V)
    {pr : ℂ → ℂ → ℂ}
    (hpr : ∀ i, CuspChart E (b i) (pr (b i))) (i : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {r : ℝ}
        (hr1 : r ≤ 1)
    (l : ℕ)
    (hA : ∀ m < l, A₁ ρ * (cost E (pre c (E ∪ V)) (b (i + m)) + cost E (E ∪ V) (b (i + m + 1)))
        ≤ 1 / 8)
    (hD : ∀ m < l, r * Real.exp (∑ j ∈ Finset.range m, (cost E (pre c (E ∪ V)) (b (i + j))
        - cost E (E ∪ V) (b (i + j + 1)))
      + A₁ ρ * ∑ j ∈ Finset.range m, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
          (b (i + j + 1)))
      + (1 + A₁ ρ) * cost E (pre c (E ∪ V)) (b (i + m))) ≤ ρ) :
    ∃ ζ Er, Steps c (pr (b i)) (pr (b (i + l))) l r
      (∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V) (b (i + j + 1))))
      (A₁ ρ * ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
          (b (i + j + 1)))) ζ Er := by
  induction l with
  | zero =>
    refine ⟨1, fun _ => 0, by simp, by fun_prop, fun x _ y _ hxy => by simpa using hxy, by simp,
        fun x hx => ?_,
      by simp, by simp⟩
    have := mem_ball_zero_iff.1 hx
    simp; linarith
  | succ l ih =>
    obtain ⟨ζ, Er, H⟩ := ih (fun m hm => hA m (by omega)) (fun m hm => hD m (by omega))
    obtain ⟨ζ', Er', h1, h2, h3, h4, h5⟩ := step hU hC hb h (i + l) (hpr (i + l))
        (hpr (i + l + 1)) hρ hρ1 (hA l (by omega))
    set D := ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V)
        (b (i + j + 1)))
    set A := A₁ ρ * ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
        (b (i + j + 1)))
    set κs := cost E (pre c (E ∪ V)) (b (i + l))
    set κ := cost E (E ∪ V) (b (i + l + 1))
    set R := ρ * Real.exp (-((1 + A₁ ρ) * κs))
    set Φ : ℂ → ℂ := fun x => ζ * x * Complex.exp (Er x) with hΦ
    have hm : MapsTo Φ (ball 0 r) (ball 0 R) := fun x hx => by
      have h6 := H.re_bound hx
      have h7 := hD l (by omega)
      rw [mem_ball_zero_iff, hΦ, H.norm_eq]
      have h8 := mem_ball_zero_iff.1 hx
      calc ‖x‖ * Real.exp (Er x).re ≤ ‖x‖ * Real.exp (D + A) := by gcongr; exact h6.2
        _ < r * Real.exp (D + A) := by gcongr
        _ = r * Real.exp (D + A + (1 + A₁ ρ) * κs) * Real.exp (-((1 + A₁ ρ) * κs)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ R := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    have hcomp : ∀ x, ζ' * ζ * x * Complex.exp (Er x + Er' (Φ x)) = ζ' * Φ x * Complex.exp (Er' (Φ
        x)) := fun x => by
      rw [Complex.exp_add, hΦ]; ring
    have hΦd : DifferentiableOn ℂ Φ (ball 0 r) := ((differentiableOn_id.const_mul ζ)).mul
        H.diff.cexp
    refine ⟨ζ' * ζ, fun x => Er x + Er' (Φ x), by rw [norm_mul, h1, H.norm, one_mul],
        H.diff.add (h2.comp hΦd hm),
      fun x hx y hy hxy => ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [hcomp] at hxy
      exact H.inj hx hy (h3 (hm hx) (hm hy) hxy)
    · have : Φ 0 = 0 := by simp [hΦ]
      simp only [this, h4, H.zero]
      rw [Finset.sum_range_succ, ← Complex.ofReal_add]
    · simp only [hcomp]; exact (h5 _ (hm hx)).1
    · have h6 := H.bound x hx
      have h7 := (h5 _ (hm hx)).2.1
      have h8 := norm_add_le (Er x - D) (Er' (Φ x) - ((κs - κ : ℝ) : ℂ))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      rw [show Er x + Er' (Φ x) - ((D + (κs - κ) : ℝ) : ℂ) = Er x - D + (Er' (Φ x) - ((κs - κ : ℝ)
          : ℂ)) by
        push_cast; ring]
      linarith
    · simp only [hcomp]
      rw [Function.iterate_succ_apply', H.semi x hx]
      exact (h5 _ (hm hx)).2.2

/-- Partial sums of costs are bounded by the sums over a period. -/
lemma partial_sums (hU : Uniformization) (hC : Cycle c n b) (h : Added c b E V) {S : ℝ}
    (hS : ∑ i ∈ Finset.range n, (cost E (E ∪ V) (b i) + cost E (pre c (E ∪ V)) (b i)) ≤ S) (i : ℕ) :
    (∀ l ≤ n, ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
        (b (i + j + 1))) ≤ S) ∧
    (∀ l ≤ n, |∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V)
        (b (i + j + 1)))| ≤ S) ∧
    ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b j) ∧ 0 ≤ cost E (E ∪ V) (b j) := by
  have h0 : ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b j) ∧ 0 ≤ cost E (E ∪ V) (b j) := fun j =>
    ⟨cost_nonneg hU h.fin h.nontriv (pre_finite c h.fin') h.subset_pre (h.cycle j),
      cost_nonneg hU h.fin h.nontriv h.fin' subset_union_left (h.cycle j)⟩
  have h1 : ∀ l ≤ n, ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
      (b (i + j + 1))) ≤ S := by
    intro l hl
    have a1 := sum_window (n := n) (f := fun i => cost E (pre c (E ∪ V)) (b i)) (fun i => by rw
        [hC.per])
      (fun j => (h0 j).1) i hl
    have a2 := sum_window (n := n) (f := fun i => cost E (E ∪ V) (b i)) (fun i => by rw [hC.per])
      (fun j => (h0 j).2) (i + 1) hl
    rw [Finset.sum_add_distrib] at hS ⊢
    have a3 : ∑ j ∈ Finset.range l, cost E (E ∪ V) (b (i + j + 1)) = ∑ j ∈ Finset.range l,
        cost E (E ∪ V) (b (i + 1 + j)) :=
      Finset.sum_congr rfl fun j _ => by rw [add_right_comm]
    rw [a3]; linarith
  refine ⟨h1, fun l hl => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
      ?_).trans (h1 l hl)), h0⟩
  exact abs_sub_le_iff.2 ⟨by linarith [(h0 (i + j)).1, (h0 (i + j + 1)).2], by linarith [(h0 (i +
      j)).1, (h0 (i + j + 1)).2]⟩

end PartH

section PartJ

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E V : Set ℂ} {c e : ℂ} {n : ℕ} {b : ℕ → ℂ} {p : ℂ → ℂ}

/-! ## 12. Lemma 2.5 -/

/-- Koebe bounds for a chart near the cusp. -/
lemma CuspChart.near (h : CuspChart E e p) (hU : Uniformization) (hE : E.Finite) (hE' :
    E.Nontrivial) (he : e ∈ E)
    {x : ℂ} (hx : ‖x‖ ≤ u₀ / 2) : rad E e * ‖x‖ / 4 ≤ ‖p x - e‖ ∧ ‖p x - e‖ ≤ 4 * rad E e * ‖x‖ :=
        by
  have hu := u₀_pos hU
  have hu1 := u₀_le hU
  have hinj := (h.lemma_2_1_b hU hE hE' he).1
  have hd : DifferentiableOn ℂ p (ball 0 u₀) := h.diff.mono (ball_subset_ball (by linarith))
  have hxu : x ∈ ball (0 : ℂ) u₀ := mem_ball_zero_iff.2 (by linarith)
  constructor
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hx0' := norm_pos_iff.2 hx0
    have hsub : ball (0 : ℂ) ‖x‖ ⊆ ball 0 u₀ := ball_subset_ball (by linarith)
    have h1 := quarter' hx0' (hd.mono hsub) (hinj.mono hsub)
    by_contra hcon
    push Not at hcon
    have h2 : p x ∈ ball (p 0) (‖x‖ * ‖deriv p 0‖ / 4) := by
      rw [mem_ball, dist_eq_norm, h.zero, ← h.rad_eq he, mul_comm]; exact hcon
    obtain ⟨y, hy, hyx⟩ := h1 h2
    have := hinj (hsub hy) hxu hyx
    rw [this] at hy; simp at hy
  · have hu0 : (u₀ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hm : MapsTo (fun z : ℂ => u₀ * z) (ball 0 1) (ball 0 u₀) := fun z hz => by
      have := mem_ball_zero_iff.1 hz
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]; nlinarith
    have hz : ‖x / u₀‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_le_iff₀ hu]; linarith
    have h1 := Koebe.growth (f := fun z => p (u₀ * z)) (hd.comp (by fun_prop) hm)
      (fun a ha b hb hab => mul_left_cancel₀ hu0 (hinj (hm ha) (hm hb) hab)) (z := x / u₀)
          (by linarith)
    have h2 : HasDerivAt (fun z => p (u₀ * z)) (deriv p 0 * u₀) 0 := by
      refine HasDerivAt.comp (h₂ := p) 0 (by rw [mul_zero]; exact h.hasDerivAt) ?_
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (u₀ : ℂ)
    rw [h2.deriv, mul_zero, h.zero, mul_div_cancel₀ _ hu0, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.le,
      ← h.rad_eq he] at h1
    refine h1.trans ?_
    have h3 : u₀ * ‖x / (u₀ : ℂ)‖ = ‖x‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le]; field_simp
    rw [mul_assoc, h3, div_le_iff₀ (by nlinarith [norm_nonneg (x / (u₀ : ℂ))])]
    have h4 : 1 / 4 ≤ (1 - ‖x / (u₀ : ℂ)‖) ^ 2 := by nlinarith [norm_nonneg (x / (u₀ : ℂ))]
    have h5 := (h.rad_pos he).le
    nlinarith [mul_nonneg h5 (norm_nonneg x)]

lemma Steps.hasDerivAt {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂
    l h D A ζ Er)
    (hh : 0 < h) : HasDerivAt (fun x => ζ * x * Complex.exp (Er x)) (ζ * Real.exp D) 0 := by
  have h1 := (H.diff.differentiableAt (ball_mem_nhds _ hh)).hasDerivAt
  have h2 := ((hasDerivAt_id' (0 : ℂ)).const_mul ζ).fun_mul h1.cexp
  refine h2.congr_deriv ?_
  rw [H.zero]; simp

lemma Steps.diffΦ {p₁ p₂ : ℂ → ℂ} {l : ℕ} {h D A : ℝ} {ζ : ℂ} {Er : ℂ → ℂ} (H : Steps c p₁ p₂ l h
    D A ζ Er) :
    DifferentiableOn ℂ (fun x => ζ * x * Complex.exp (Er x)) (ball 0 h) :=
  (differentiableOn_id.const_mul ζ).mul H.diff.cexp

/-- The conclusion of Lemma 2.5 for a map `f` near `e₁` with values near `e₂`. -/
structure Compar (E : Set ℂ) (e₁ e₂ : ℂ) (p₂ : ℂ → ℂ) (ρ₀ C : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (ball e₁ (ρ₀ * spacing E e₁))
  inj : InjOn f (ball e₁ (ρ₀ * spacing E e₁))
  bound : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), C⁻¹ * (‖z - e₁‖ / spacing E e₁) ≤ ‖f z - e₂‖ /
      spacing E e₂ ∧
    ‖f z - e₂‖ / spacing E e₂ ≤ C * (‖z - e₁‖ / spacing E e₁)
  maps : MapsTo f (ball e₁ (ρ₀ * spacing E e₁)) (p₂ '' ball 0 u₀)
  maps' : MapsTo f (ball e₁ (ρ₀ * spacing E e₁)) (ball e₂ (spacing E e₂ / 3))

/-- A map which is `Φ` in the cusp charts, with `|x| / M ≤ |Φ x| ≤ M |x|`. -/
lemma compar_of_chart (hU : Uniformization) (hE : E.Finite) (hE' : E.Nontrivial) {e₁ e₂ : ℂ}
    (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    {p₁ p₂ : ℂ → ℂ} (h₁ : CuspChart E e₁ p₁) (h₂ : CuspChart E e₂ p₂) {Φ f : ℂ → ℂ} {ρ₀ M : ℝ}
        (hM : 1 ≤ M)
    (hρ₀ : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (hρu : ρ₀ * M ≤ u₀ / 2) (hΦd : DifferentiableOn ℂ Φ (ball 0 ρ₀))
        (hΦi : InjOn Φ (ball 0 ρ₀))
    (hΦ : ∀ x ∈ ball (0 : ℂ) ρ₀, ‖x‖ ≤ M * ‖Φ x‖ ∧ ‖Φ x‖ ≤ M * ‖x‖) (hf : ∀ x ∈ ball (0 : ℂ) ρ₀,
        f (p₁ x) = p₂ (Φ x)) :
    Compar E e₁ e₂ p₂ ρ₀ (16 * C₀ * M) f := by
  have hs1 := spacing_pos hE hE' e₁
  have hs2 := spacing_pos hE hE' e₂
  have hC := one_le_C₀ hU
  have hu := u₀_pos hU
  obtain ⟨φ, hφd, -, hφ0, hφ1, -, hφ2⟩ := h₁.exists_inverse he₁ hs1
  have hsub : ball e₁ (ρ₀ * spacing E e₁) ⊆ ball e₁ (spacing E e₁) := ball_subset_ball (by
      nlinarith)
  have hφm : MapsTo φ (ball e₁ (ρ₀ * spacing E e₁)) (ball 0 ρ₀) := fun z hz => by
    have h1 := hφ2 z (hsub hz)
    rw [mem_ball_zero_iff]
    refine h1.trans_lt ?_
    rw [div_lt_iff₀ hs1, ← dist_eq_norm]; exact hz
  have hfeq : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), f z = p₂ (Φ (φ z)) := fun z hz => by
    rw [← hf _ (hφm hz), hφ1 z (hsub hz)]
  have hΦu : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), ‖Φ (φ z)‖ ≤ u₀ / 2 := fun z hz => by
    have h1 := (hΦ _ (hφm hz)).2
    have h2 := mem_ball_zero_iff.1 (hφm hz)
    calc _ ≤ M * ‖φ z‖ := h1
      _ ≤ M * ρ₀ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact hρu
  have hΦb : ∀ z ∈ ball e₁ (ρ₀ * spacing E e₁), Φ (φ z) ∈ ball (0 : ℂ) u₀ := fun z hz =>
    mem_ball_zero_iff.2 (by linarith [hΦu z hz])
  have hub := h₂.lemma_2_1_b hU hE hE' he₂
  have hu1 := u₀_le hU
  refine ⟨?_, ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine DifferentiableOn.congr (f := fun z => p₂ (Φ (φ z))) ?_ hfeq
    exact DifferentiableOn.fun_comp (g := p₂) (h₂.diff.mono (ball_subset_ball (by linarith : u₀ ≤
        1)))
      (hΦd.fun_comp (hφd.mono hsub) hφm) hΦb
  · intro z hz w hw hzw
    rw [hfeq z hz, hfeq w hw] at hzw
    have h1 := hΦi (hφm hz) (hφm hw) (hub.1 (hΦb z hz) (hΦb w hw) hzw)
    rw [← hφ1 z (hsub hz), ← hφ1 w (hsub hw), h1]
  · rw [hfeq z hz]
    have h1 := h₂.near hU hE hE' he₂ (hΦu z hz)
    have h2 := lemma_2_1_a hU hE hE' he₂
    have h3 := hΦ _ (hφm hz)
    have h4 := hφ2 z (hsub hz)
    have h5 := lemma_2_1_a hU hE hE' he₁
    have hφu : ‖φ z‖ ≤ u₀ / 2 := by
      have := mem_ball_zero_iff.1 (hφm hz); nlinarith
    have h6 := (h₁.near hU hE hE' he₁ hφu).2
    rw [hφ1 z (hsub hz)] at h6
    have h7 : ‖z - e₁‖ / spacing E e₁ ≤ 4 * C₀ * ‖φ z‖ := by
      rw [div_le_iff₀ hs1]
      calc _ ≤ 4 * rad E e₁ * ‖φ z‖ := h6
        _ ≤ 4 * (C₀ * spacing E e₁) * ‖φ z‖ := by gcongr; exact h5.2
        _ = _ := by ring
    constructor
    · have h8 : ‖Φ (φ z)‖ / 4 ≤ ‖p₂ (Φ (φ z)) - e₂‖ / spacing E e₂ := by
        rw [le_div_iff₀ hs2]
        calc _ = spacing E e₂ * ‖Φ (φ z)‖ / 4 := by ring
          _ ≤ rad E e₂ * ‖Φ (φ z)‖ / 4 := by gcongr; exact h2.1
          _ ≤ _ := h1.1
      rw [inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ 4 * C₀ * ‖φ z‖ := h7
        _ ≤ 4 * C₀ * (M * ‖Φ (φ z)‖) := by gcongr; exact h3.1
        _ = 16 * C₀ * M * (‖Φ (φ z)‖ / 4) := by ring
        _ ≤ _ := by gcongr
    · rw [div_le_iff₀ hs2]
      calc _ ≤ 4 * rad E e₂ * ‖Φ (φ z)‖ := h1.2
        _ ≤ 4 * (C₀ * spacing E e₂) * (M * ‖φ z‖) := by gcongr; exacts [h2.2, h3.2]
        _ ≤ 4 * (C₀ * spacing E e₂) * (M * (‖z - e₁‖ / spacing E e₁)) := by gcongr
        _ = 4 * (C₀ * M * (‖z - e₁‖ / spacing E e₁) * spacing E e₂) := by ring
        _ ≤ 16 * (C₀ * M * (‖z - e₁‖ / spacing E e₁) * spacing E e₂) := by gcongr; norm_num
        _ = _ := by ring
  · rw [hfeq z hz]; exact mem_image_of_mem _ (hΦb z hz)
  · rw [hfeq z hz]; exact hub.2 (hΦb z hz)

/-- **Lemma 2.5.** For every `S` there are `ρ₀` and `C`, depending on `S` only (not on the period,
nor on `#E`), such that
if the costs of `V` and of the full preimage have sum at most `S`, then `P^l`, `1 ≤ l ≤ n`, and
the branch `Ψ` of
its inverse with `Ψ(b_{i+l}) = b_i`, are univalent and nearly linear on the disks of radius `ρ₀`
times the spacing. -/
theorem lemma_2_5 (hU : Uniformization) {S : ℝ} (hS0 : 0 ≤ S) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 / 3 ∧ 1 ≤ C ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (E V : Set ℂ)
        (pr : ℂ → ℂ → ℂ),
      Cycle c n b → (∀ i, b i ≠ 0) → Added c b E V → (∀ i, CuspChart E (b i) (pr (b i))) →
      ∑ i ∈ Finset.range n, (cost E (E ∪ V) (b i) + cost E (pre c (E ∪ V)) (b i)) ≤ S →
      ∀ i l, 1 ≤ l → l ≤ n →
        Compar E (b i) (b (i + l)) (pr (b (i + l))) ρ₀ C (fun z => z ^ 2 + c)^[l] ∧
        ∃ Ψ : ℂ → ℂ, Compar E (b (i + l)) (b i) (pr (b i)) ρ₀ C Ψ ∧ Ψ (b (i + l)) = b i ∧
          ∀ w ∈ ball (b (i + l)) (ρ₀ * spacing E (b (i + l))), (fun z => z ^ 2 + c)^[l] (Ψ w) =
              w := by
  have hu := u₀_pos hU
  have hu1 := u₀_le hU
  have hC0 := one_le_C₀ hU
  set ρ := min (u₀ / 2) (1 / (64 * (S + 1))) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρu : ρ ≤ u₀ / 2 := min_le_left _ _
  have hρS : ρ ≤ 1 / (64 * (S + 1)) := min_le_right _ _
  have hA0 := A₁_nonneg hρ
  have hA8 : A₁ ρ ≤ 8 * ρ := by
    rw [A₁, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hρ.le (by nlinarith : 0 ≤ (1 - ρ) ^ 2 - 1 / 4)]
  have hAS : A₁ ρ * (S + 1) ≤ 1 / 8 := by
    calc _ ≤ 8 * (1 / (64 * (S + 1))) * (S + 1) := by gcongr; linarith
      _ = 1 / 8 := by field_simp; norm_num
  set M := Real.exp (S + 1 / 8) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by linarith)
  set r := ρ * Real.exp (-(2 * S + 1 / 4)) with hrdef
  have hr : 0 < r := by positivity
  have hrM : r * M ≤ ρ := by
    rw [hrdef, hM, mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 (by linarith))
  have hrρ : r ≤ ρ := (le_mul_of_one_le_right hr.le hM1).trans hrM
  set ρ₀ := r * Real.exp (-S) / 4 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρ₀r : ρ₀ ≤ r := by
    have : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hρ₀]; nlinarith
  refine ⟨ρ₀, 16 * C₀ * M, hρ₀0, by linarith, by nlinarith, fun c n b E V pr hC hb h hpr hS i l
      hl1 hl => ?_⟩
  obtain ⟨s1, s2, s0⟩ := partial_sums hU hC h hS i
  have hpos : ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)) :=
      fun j =>
    add_nonneg (s0 _).1 (s0 _).2
  have hone : ∀ m < l, cost E (pre c (E ∪ V)) (b (i + m)) + cost E (E ∪ V) (b (i + m + 1)) ≤ S :=
      fun m hm =>
    (Finset.single_le_sum (f := fun j => cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
        (b (i + j + 1)))
      (fun j _ => hpos j) (Finset.self_mem_range_succ m)).trans (s1 _ (by omega))
  obtain ⟨ζ, Er, H⟩ := chain hU hC hb h hpr i hρ (by linarith) (r := r) (by linarith) l
    (fun m hm => by nlinarith [hone m hm, hpos m]) (fun m hm => by
      have a1 := (abs_le.1 (s2 m (by omega))).2
      have a2 := s1 m (by omega)
      have a3 := hone m hm
      have a4 := (s0 (i + m + 1)).2
      have a5 : cost E (pre c (E ∪ V)) (b (i + m)) ≤ S := by linarith
      rw [hrdef, mul_assoc, ← Real.exp_add]
      refine mul_le_of_le_one_right hρ.le (Real.exp_le_one_iff.2 ?_)
      have a6 := mul_le_mul_of_nonneg_left a2 hA0
      have a7 := mul_le_mul_of_nonneg_left a5 hA0
      linarith)
  set D := ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V)
      (b (i + j + 1)))
  have hD := abs_le.1 (s2 l hl)
  have hAl : A₁ ρ * ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
      (b (i + j + 1))) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left (s1 l hl) hA0; linarith
  set Φ : ℂ → ℂ := fun x => ζ * x * Complex.exp (Er x) with hΦ
  have hΦb : ∀ x ∈ ball (0 : ℂ) r, ‖x‖ ≤ M * ‖Φ x‖ ∧ ‖Φ x‖ ≤ M * ‖x‖ := fun x hx => by
    have h1 := H.re_bound hx
    simp only [hΦ, H.norm_eq]
    constructor
    · rw [mul_left_comm, hM, ← Real.exp_add]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by linarith [h1.1, hD.1]))
    · rw [mul_comm, hM]
      gcongr
      linarith [h1.2, hD.2]
  have hsub : ball (0 : ℂ) ρ₀ ⊆ ball 0 r := ball_subset_ball hρ₀r
  have hρ₀M : ρ₀ * M ≤ u₀ / 2 := (mul_le_mul_of_nonneg_right hρ₀r (by positivity)).trans
      (hrM.trans hρu)
  refine ⟨compar_of_chart hU h.fin h.nontriv (h.cycle _) (h.cycle _) (hpr _) (hpr _)
      hM1 hρ₀0 (by linarith) hρ₀M
    (H.diffΦ.mono hsub) (H.inj.mono hsub) (fun x hx => hΦb x (hsub hx)) (fun x hx => H.semi x
        (hsub hx)), ?_⟩
  -- the inverse branch
  have hq := quarter' hr H.diffΦ H.inj
  rw [(H.hasDerivAt hr).deriv, mul_zero, zero_mul, norm_mul, H.norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hq
  have hq' : ∀ y ∈ ball (0 : ℂ) ρ₀, ∃ x ∈ ball (0 : ℂ) r, Φ x = y := fun y hy => hq
      (ball_subset_ball (by
    rw [hρ₀]; gcongr; linarith [hD.1]) hy)
  choose! T hT1 hT2 using hq'
  have hTd := differentiableOn_of_rightInverse isOpen_ball H.diffΦ H.inj isOpen_ball hT1 hT2
  have hTi : InjOn T (ball 0 ρ₀) := fun x hx y hy hxy => by rw [← hT2 x hx, ← hT2 y hy, hxy]
  have hT0 : T 0 = 0 := by
    have h1 := hT2 0 (mem_ball_self hρ₀0)
    refine H.inj (hT1 0 (mem_ball_self hρ₀0)) (mem_ball_self hr) ?_
    change Φ (T 0) = Φ 0
    rw [h1]; simp [hΦ]
  obtain ⟨φ, -, -, hφ0, hφ1, -, hφ2⟩ := (hpr (i + l)).exists_inverse (h.cycle _) (spacing_pos
      h.fin h.nontriv _)
  have hinj2 := ((hpr (i + l)).lemma_2_1_b hU h.fin h.nontriv (h.cycle _)).1
  have hρ₀1 : ρ₀ ≤ 1 := by linarith
  have hs := spacing_pos h.fin h.nontriv (b (i + l))
  have hφb : ∀ y ∈ ball (0 : ℂ) ρ₀, ∀ w ∈ ball (b (i + l)) (ρ₀ * spacing E (b (i + l))),
      pr (b (i + l)) y = w → φ w = y := by
    intro y hy w hw hyw
    have hw' : w ∈ ball (b (i + l)) (spacing E (b (i + l))) := ball_subset_ball (by nlinarith) hw
    have h1 := hφ2 w hw'
    have h2 : ‖φ w‖ < ρ₀ := h1.trans_lt (by rw [div_lt_iff₀ hs, ← dist_eq_norm]; exact hw)
    refine hinj2 (mem_ball_zero_iff.2 (by linarith)) (ball_subset_ball (by linarith) hy) ?_
    rw [hφ1 w hw', hyw]
  -- `Ψ` is defined through the chart on all of the image of the disk
  classical
  set Ψ : ℂ → ℂ := fun w => pr (b i) (T (Function.invFunOn (pr (b (i + l))) (ball 0 ρ₀) w)) with hΨ
  have hΨ' : ∀ y ∈ ball (0 : ℂ) ρ₀, Ψ (pr (b (i + l)) y) = pr (b i) (T y) := fun y hy => by
    have h1 : InjOn (pr (b (i + l))) (ball 0 ρ₀) := hinj2.mono (ball_subset_ball (by linarith))
    simp only [hΨ, h1.leftInvOn_invFunOn hy]
  refine ⟨Ψ, compar_of_chart hU h.fin h.nontriv (h.cycle _) (h.cycle _) (hpr _) (hpr _)
      hM1 hρ₀0 (by linarith) hρ₀M
    hTd hTi (fun y hy => ?_) hΨ', ?_, fun w hw => ?_⟩
  · have h1 := hΦb _ (hT1 _ hy)
    rw [hT2 y hy] at h1
    exact ⟨h1.2, h1.1⟩
  · have := hΨ' 0 (mem_ball_self hρ₀0)
    rw [(hpr _).zero, hT0, (hpr _).zero] at this; exact this
  · have hw' : w ∈ ball (b (i + l)) (spacing E (b (i + l))) := ball_subset_ball (by nlinarith) hw
    have h2 : φ w ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.2
      ((hφ2 w hw').trans_lt (by rw [div_lt_iff₀ hs, ← dist_eq_norm]; exact hw))
    have h3 := hΨ' _ h2
    rw [hφ1 w hw'] at h3
    rw [h3, H.semi _ (hT1 _ h2)]
    have h4 := hT2 _ h2
    simp only [hΦ] at h4
    rw [h4, hφ1 w hw']

/-! ## 13. Proposition 3.4 -/

lemma hasDerivAt_iterate_cycle (hC : Cycle c n b) (i l : ℕ) :
    HasDerivAt (fun z => z ^ 2 + c)^[l] (∏ j ∈ Finset.range l, 2 * b (i + j)) (b i) ∧
      (fun z => z ^ 2 + c)^[l] (b i) = b (i + l) := by
  induction l with
  | zero => simpa using hasDerivAt_id (b i)
  | succ l ih =>
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * b (i + l)) ((fun z => z ^ 2 + c)^[l] (b i))
        := by
      rw [ih.2]; simpa using (hasDerivAt_pow 2 (b (i + l))).add_const c
    constructor
    · rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
      exact h1.comp _ ih.1
    · rw [Function.iterate_succ_apply', ih.2, ← add_assoc, hC.step]

lemma mult_ne (hb : ∀ i, b i ≠ 0) : mult n b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero two_ne_zero (hb i)

lemma prod_period (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (i : ℕ) : ∏ j ∈ Finset.range n,
    2 * b (i + j) = mult n b := by
  induction i with
  | zero => simp [mult]
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.prod_range_succ (fun m => 2 * b (i + m)) n
    have h2 := Finset.prod_range_succ' (fun m => 2 * b (i + m)) n
    rw [h1, hC.per i, add_zero] at h2
    have h3 := mul_right_cancel₀ (mul_ne_zero two_ne_zero (hb i)) h2
    rw [h3]
    exact Finset.prod_congr rfl fun m _ => by congr 2; ring

/-- **Proposition 3.4, quantitative form**: for every `h < 1` and `ε > 0` there is `δ > 0`,
independent of the period
and of `#E`, such that if `∑ κ_i ≤ δ` and `|log |μ|| ≤ δ` then `∑ κ^*_i ≤ ε` and all `P^l`, `1 ≤ l
≤ n`, are
`ε`-close to rotations in the cusp charts, on `|t| < h`. -/
theorem prop_3_4_quant (hU : Uniformization) {h ε : ℝ} (hh0 : 0 < h) (hh : h < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (E V : Set ℂ) (pr : ℂ → ℂ → ℂ),
      Cycle c n b → (∀ i, b i ≠ 0) → Added c b E V → (∀ i, CuspChart E (b i) (pr (b i))) →
      ∑ i ∈ Finset.range n, cost E (E ∪ V) (b i) ≤ δ → |Real.log ‖mult n b‖| ≤ δ →
      ∑ i ∈ Finset.range n, cost E (pre c (E ∪ V)) (b i) ≤ ε ∧
      ∀ i l, 1 ≤ l → l ≤ n → ∃ (Φ : ℂ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 ∧ DifferentiableOn ℂ Φ (ball 0 h)
          ∧ InjOn Φ (ball 0 h) ∧
        MapsTo Φ (ball 0 h) (ball 0 1) ∧
        (∀ t ∈ ball (0 : ℂ) h, (fun z => z ^ 2 + c)^[l] (pr (b i) t) = pr (b (i + l)) (Φ t)) ∧
        (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧ (l = n → ζ =
            mult n b / ‖mult n b‖) := by
  set h₁ := (1 + h) / 2 with hh₁
  set ρ := (3 + h) / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have h1ρ : h₁ < ρ := by rw [hh₁, hρ]; linarith
  have h₁0 : 0 < h₁ := by positivity
  have hA0 := A₁_nonneg hρ0
  -- the choice of `δ`
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A₁ ρ * (3 * δ) ≤ 1 / 8 ∧ h₁ * Real.exp ((2 + 2 * A₁ ρ)
      * (3 * δ)) ≤ ρ ∧
      (1 + A₁ ρ) * (3 * δ) ≤ 1 ∧ 2 * ((1 + A₁ ρ) * (3 * δ)) * (1 + 4 / (1 - h)) ≤ ε ∧ 2 * δ ≤ ε :=
          by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have c1 : ContinuousAt (fun δ => A₁ ρ * (3 * δ)) 0 := by fun_prop
    have c2 : ContinuousAt (fun δ => h₁ * Real.exp ((2 + 2 * A₁ ρ) * (3 * δ))) 0 := by fun_prop
    have c3 : ContinuousAt (fun δ => (1 + A₁ ρ) * (3 * δ)) 0 := by fun_prop
    have c4 : ContinuousAt (fun δ => 2 * ((1 + A₁ ρ) * (3 * δ)) * (1 + 4 / (1 - h))) 0 :=
        by fun_prop
    have c5 : ContinuousAt (fun δ : ℝ => 2 * δ) 0 := by fun_prop
    filter_upwards [c1.eventually_lt continuousAt_const (by simp : A₁ ρ * (3 * 0) < 1 / 8),
      c2.eventually_lt continuousAt_const (by simpa using h1ρ : h₁ * Real.exp ((2 + 2 * A₁ ρ)
          * (3 * 0)) < ρ),
      c3.eventually_lt continuousAt_const (by simp : (1 + A₁ ρ) * (3 * 0) < 1),
      c4.eventually_lt continuousAt_const (by simpa using hε : 2 * ((1 + A₁ ρ) * (3 * 0))
          * (1 + 4 / (1 - h)) < ε),
      c5.eventually_lt continuousAt_const (by simpa using hε : (2 : ℝ) * 0 < ε)] with δ a b c d e
    exact ⟨a.le, b.le, c.le, d.le, e.le⟩
  obtain ⟨δ, ⟨d1, d2, d3, d4, d5⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  refine ⟨δ, hδ, fun c n b E V pr hC hb hAd hpr hκ hμ => ?_⟩
  obtain ⟨-, -, -, hsum⟩ := lemma_2_4_a hU hC hb hAd
  have hμ' := abs_le.1 hμ
  have hκs : ∑ i ∈ Finset.range n, cost E (pre c (E ∪ V)) (b i) ≤ 2 * δ := by linarith
  refine ⟨hκs.trans d5, fun i l hl1 hl => ?_⟩
  obtain ⟨s1, s2, s0⟩ := partial_sums hU hC hAd (S := 3 * δ)
    (by rw [Finset.sum_add_distrib]; linarith) i
  have hpos : ∀ j, 0 ≤ cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V) (b (i + j + 1)) :=
      fun j =>
    add_nonneg (s0 _).1 (s0 _).2
  have hone : ∀ m < l, cost E (pre c (E ∪ V)) (b (i + m)) + cost E (E ∪ V) (b (i + m + 1))
      ≤ 3 * δ := fun m hm =>
    (Finset.single_le_sum (f := fun j => cost E (pre c (E ∪ V)) (b (i + j)) + cost E (E ∪ V)
        (b (i + j + 1)))
      (fun j _ => hpos j) (Finset.self_mem_range_succ m)).trans (s1 _ (by omega))
  obtain ⟨ζ, Er, H⟩ := chain hU hC hb hAd hpr i hρ0 hρ1 (r := h₁) (by linarith) l
    (fun m hm => (mul_le_mul_of_nonneg_left (hone m hm) hA0).trans d1) (fun m hm => by
      have a1 := (abs_le.1 (s2 m (by omega))).2
      have a2 := s1 m (by omega)
      have a3 := hone m hm
      have a4 := (s0 (i + m + 1)).2
      have a5 : cost E (pre c (E ∪ V)) (b (i + m)) ≤ 3 * δ := by linarith
      refine le_trans ?_ d2
      gcongr
      have a6 := mul_le_mul_of_nonneg_left a2 hA0
      have a7 := mul_le_mul_of_nonneg_left a5 hA0
      linarith)
  set D := ∑ j ∈ Finset.range l, (cost E (pre c (E ∪ V)) (b (i + j)) - cost E (E ∪ V)
      (b (i + j + 1)))
  set Φ : ℂ → ℂ := fun x => ζ * x * Complex.exp (Er x) with hΦ
  set η := (1 + A₁ ρ) * (3 * δ) with hη
  have hη0 : 0 < η := by positivity
  have hEr : ∀ x ∈ ball (0 : ℂ) h₁, ‖Er x‖ ≤ η := fun x hx => by
    have a1 := H.bound x hx
    have a2 := s2 l hl
    have a3 := mul_le_mul_of_nonneg_left (s1 l hl) hA0
    have a4 := norm_add_le (Er x - D) (D : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at a4
    rw [hη]; linarith
  have hclose : ∀ x ∈ ball (0 : ℂ) h₁, ‖Φ x - ζ * x‖ ≤ 2 * η := fun x hx => by
    have a1 : Φ x - ζ * x = ζ * x * (Complex.exp (Er x) - 1) := by rw [hΦ]; ring
    rw [a1, norm_mul, norm_mul, H.norm, one_mul]
    have a2 := Complex.norm_exp_sub_one_le ((hEr x hx).trans d3)
    have a3 := mem_ball_zero_iff.1 hx
    have a4 : ‖x‖ ≤ 1 := by linarith
    calc _ ≤ 1 * (2 * η) := mul_le_mul a4 (a2.trans (by
      linarith [hEr x hx])) (norm_nonneg _) one_pos.le
      _ = _ := one_mul _
  have hhh : h < h₁ := by rw [hh₁]; linarith
  have hsub : ball (0 : ℂ) h ⊆ ball 0 h₁ := ball_subset_ball hhh.le
  refine ⟨Φ, ζ, H.norm, H.diffΦ.mono hsub, H.inj.mono hsub, fun x hx => mem_ball_zero_iff.2 (H.lt
      x (hsub hx)),
    fun t ht => H.semi t (hsub ht), fun t ht => ?_, fun hln => ?_⟩
  · have hr0 : 0 < (1 - h) / 4 := by linarith
    have hcb : closedBall t ((1 - h) / 4) ⊆ ball (0 : ℂ) h₁ := fun z hz => by
      rw [mem_closedBall, dist_eq_norm] at hz
      have := mem_ball_zero_iff.1 ht
      have h3 := norm_sub_norm_le z t
      rw [mem_ball_zero_iff, hh₁]; linarith
    have hd : DifferentiableOn ℂ (fun x => Φ x - ζ * x) (ball 0 h₁) := H.diffΦ.sub (by fun_prop)
    have a1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      ((hd.mono hcb).diffContOnCl_ball subset_rfl) (fun z hz => hclose z (hcb
          (sphere_subset_closedBall hz)))
    have a2 : HasDerivAt (fun x => Φ x - ζ * x) (deriv Φ t - ζ) t := by
      have := (H.diffΦ.differentiableAt (isOpen_ball.mem_nhds (hsub ht))).hasDerivAt.sub
        ((hasDerivAt_id' t).const_mul ζ)
      rwa [mul_one] at this
    rw [a2.deriv] at a1
    have a3 := hclose t (hsub ht)
    calc _ ≤ 2 * η + 2 * η / ((1 - h) / 4) := add_le_add a3 a1
      _ = 2 * η * (1 + 4 / (1 - h)) := by field_simp
      _ ≤ ε := d4
  · subst hln
    have a1 := H.hasDerivAt h₁0
    have a2 := (hpr i).hasDerivAt
    have a3 := hasDerivAt_iterate_cycle hC i l
    have a4 : HasDerivAt (fun z => z ^ 2 + c)^[l] (mult l b) (pr (b i) 0) := by
      rw [(hpr i).zero, ← prod_period hC hb i]; exact a3.1
    have a5 := a4.comp 0 a2
    have a6 : HasDerivAt (pr (b (i + l))) (deriv (pr (b i)) 0) (Φ 0) := by
      rw [hC.per]; simp only [hΦ, mul_zero, zero_mul]; exact a2
    have a7 := a6.comp 0 a1
    have a8 : pr (b (i + l)) ∘ Φ =ᶠ[𝓝 0] (fun z => z ^ 2 + c)^[l] ∘ pr (b i) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) h₁0] with x hx using (H.semi x hx).symm
    have a9 := (a5.congr_of_eventuallyEq a8).unique a7
    rw [mul_comm] at a9
    have a10 := mul_left_cancel₀ (hpr i).deriv_ne a9
    have a11 : ((Real.exp D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos D).ne'
    rw [a10, norm_mul, H.norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_div_cancel_right₀ _ a11]

/-- **Proposition 3.4**, as in the paper, for sequences of cycles. -/
theorem prop_3_4 (hU : Uniformization) {c : ℕ → ℂ} {n : ℕ → ℕ} {b : ℕ → ℕ → ℂ} {E V : ℕ → Set ℂ}
    {pr : ℕ → ℂ → ℂ → ℂ}
    (hC : ∀ k, Cycle (c k) (n k) (b k)) (hb : ∀ k i, b k i ≠ 0) (hA : ∀ k, Added (c k) (b k) (E k)
        (V k))
    (hpr : ∀ k i, CuspChart (E k) (b k i) (pr k (b k i))) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hμ : Tendsto (fun k => mult (n k) (b k)) atTop (𝓝 ξ))
    (hκ : Tendsto (fun k => ∑ i ∈ Finset.range (n k), cost (E k) (E k ∪ V k) (b k i)) atTop (𝓝 0)) :
    Tendsto (fun k => ∑ i ∈ Finset.range (n k), cost (E k) (pre (c k) (E k ∪ V k)) (b k i))
        atTop (𝓝 0) ∧
    ∀ h, 0 < h → h < 1 → ∀ ε > 0, ∀ᶠ k in atTop, ∀ i l, 1 ≤ l → l ≤ n k → ∃ (Φ : ℂ → ℂ) (ζ : ℂ),
        ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ Φ (ball 0 h) ∧ InjOn Φ (ball 0 h) ∧ MapsTo Φ (ball 0 h) (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) h, (fun z => z ^ 2 + c k)^[l] (pr k (b k i) t) = pr k (b k (i + l))
          (Φ t)) ∧
      (∀ t ∈ ball (0 : ℂ) h, ‖Φ t - ζ * t‖ + ‖deriv Φ t - ζ‖ ≤ ε) ∧
      (l = n k → ζ = mult (n k) (b k) / ‖mult (n k) (b k)‖) := by
  have hlog : Tendsto (fun k => |Real.log ‖mult (n k) (b k)‖|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => Real.log ‖mult (n k) (b k)‖) atTop (𝓝 (Real.log ‖ξ‖)) :=
      (Real.continuousAt_log (by rw [hξ]; norm_num)).tendsto.comp hμ.norm
    rw [hξ, Real.log_one] at h1
    simpa using h1.abs
  have key : ∀ δ > 0, ∀ᶠ k in atTop, ∑ i ∈ Finset.range (n k), cost (E k) (E k ∪ V k) (b k i) ≤ δ ∧
      |Real.log ‖mult (n k) (b k)‖| ≤ δ := fun δ hδ =>
    ((hκ.eventually_lt_const hδ).and (hlog.eventually_lt_const hδ)).mono fun k hk => ⟨hk.1.le,
        hk.2.le⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := prop_3_4_quant hU (h := 1 / 2) (by norm_num) (by norm_num) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (key δ hδ)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := (H (c k) (n k) (b k) (E k) (V k) (pr k) (hC k) (hb k) (hA k) (hpr k)
        (hN k hk).1 (hN k hk).2).1
    have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (n k)) => (lemma_2_4_a hU (hC k)
        (hb k) (hA k)).1 i
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
  · intro h h0 h1 ε hε
    obtain ⟨δ, hδ, H⟩ := prop_3_4_quant hU h0 h1 hε
    filter_upwards [key δ hδ] with k hk
    exact (H (c k) (n k) (b k) (E k) (V k) (pr k) (hC k) (hb k) (hA k) (hpr k) hk.1 hk.2).2

end PartJ

section PartK

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 14. The one-point contribution `k` of Lemma 3.1 -/

/-- `exp k`, as a function of the pseudohyperbolic distance `δ = tanh (l / 2)`: the density of the
disk minus a point
over that of the disk. With `y = -log δ` it is `sinh y / y`. -/
noncomputable def kk (δ : ℝ) : ℝ := (1 - δ ^ 2) / (2 * δ * -Real.log δ)

lemma kk_eq {δ : ℝ} (h0 : 0 < δ) : kk δ = Real.sinh (-Real.log δ) / -Real.log δ := by
  rw [kk, Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log h0]
  rcases eq_or_ne (Real.log δ) 0 with h | h
  · simp [h]
  · field_simp

lemma neg_log_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < -Real.log δ := neg_pos.2 (Real.log_neg
    h0 h1)

lemma one_le_kk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 1 ≤ kk δ := by
  have h := neg_log_pos h0 h1
  rw [kk_eq h0, one_le_div h]; exact Real.self_le_sinh_iff.2 h.le

lemma convexOn_sinh : ConvexOn ℝ (Ici 0) Real.sinh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn ?_
  rw [Real.deriv_sinh]
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  exact Real.cosh_le_cosh.2 (by rwa [abs_of_pos hx, abs_of_pos hy])

lemma kk_anti {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h : δ₁ ≤ δ₂) (h1 : δ₂ < 1) : kk δ₂ ≤ kk δ₁ := by
  have h2 : 0 < δ₂ := h0.trans_le h
  have a := neg_log_pos h0 (h.trans_lt h1)
  have b := neg_log_pos h2 h1
  have c : -Real.log δ₂ ≤ -Real.log δ₁ := neg_le_neg (Real.log_le_log h0 h)
  rw [kk_eq h0, kk_eq h2]
  set y := -Real.log δ₁
  set x := -Real.log δ₂
  have h3 := convexOn_sinh.2 (mem_Ici.2 a.le) (mem_Ici.2 (le_refl (0 : ℝ))) (div_nonneg b.le a.le)
    (sub_nonneg.2 ((div_le_one a).2 c)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero] at h3
  rw [div_mul_cancel₀ _ a.ne'] at h3
  rw [div_le_div_iff₀ b a]
  calc _ ≤ x / y * Real.sinh y * y := by gcongr
    _ = _ := by field_simp

/-- `k ≤ y ^ 2` for `y = -log δ ≤ 1`. -/
lemma log_kk_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hy : -Real.log δ ≤ 1) : Real.log (kk δ)
    ≤ (-Real.log δ) ^ 2 := by
  have h := neg_log_pos h0 h1
  have hk := one_le_kk h0 h1
  refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
  rw [kk_eq h0] at hk ⊢
  set y := -Real.log δ
  have b1 := Real.exp_bound (x := y) (by rw [abs_of_pos h]; exact hy) (n := 3) (by norm_num)
  have b2 := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_pos h]; exact hy) (n := 3)
      (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_pos h] at b1 b2
  have c1 := (abs_le.1 b1).2
  have c2 := (abs_le.1 b2).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at c1 c2
  rw [Real.sinh_eq, sub_le_iff_le_add, div_le_iff₀ h]
  nlinarith [pow_pos h 3]

/-! ## 15. A four-point form of the Liouville equation -/

/-- The sum over the four points `± s`, `± i s`. -/
noncomputable def four {M : Type*} [Add M] (t : ℂ → M) (s : ℝ) : M := t s + t (-s)
    + t (Complex.I * s) + t (-(Complex.I * s))

lemma tendsto_rot (u : ℂ) : Tendsto (fun s : ℝ => u * (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun s : ℝ => u * (s : ℂ) := by fun_prop
  simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)

/-- The sum over four points of an analytic function that vanishes at `0` is `o(s ^ 2)`. -/
lemma four_analytic {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0) :
    Tendsto (fun s : ℝ => four (fun z => (h z).re) s / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
  set h₁ := dslope h 0
  set h₂ := dslope h₁ 0
  set h₃ := dslope h₂ 0 with hh₃
  have a1 : AnalyticAt ℂ h₁ 0 := hh.dslope 0
  have a2 : AnalyticAt ℂ h₂ 0 := a1.dslope 0
  have a3 : AnalyticAt ℂ h₃ 0 := a2.dslope 0
  have e1 : ∀ z, h z = z * h₁ z := fun z => by simpa [h0] using (sub_smul_dslope h 0 z).symm
  have e2 : ∀ z, h₁ z = h₁ 0 + z * h₂ z := fun z => by
    have := sub_smul_dslope h₁ 0 z; simp only [sub_zero, smul_eq_mul] at this; rw [this]; ring
  have e3 : ∀ z, h₂ z = h₂ 0 + z * h₃ z := fun z => by
    have := sub_smul_dslope h₂ 0 z; simp only [sub_zero, smul_eq_mul] at this; rw [this]; ring
  have e : ∀ z, h z = z * h₁ 0 + z ^ 2 * h₂ 0 + z ^ 3 * h₃ z := fun z => by rw [e1, e2, e3]; ring
  have hc : ∀ u : ℂ, Tendsto (fun s : ℝ => h₃ (u * s)) (𝓝[>] 0) (𝓝 (h₃ 0)) := fun u =>
    a3.continuousAt.tendsto.comp (tendsto_rot u)
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, (((s : ℂ) * (h₃ (1 * s) - h₃ (-1 * s) - Complex.I * h₃ (Complex.I
      * s)
      + Complex.I * h₃ (-Complex.I * s))).re) = four (fun z => (h z).re) s / s ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [eq_div_iff (by positivity)]
    simp only [four, ← Complex.add_re]
    rw [e s, e (-s), e (Complex.I * s), e (-(Complex.I * s)), mul_comm (Complex.re _),
        ← Complex.re_ofReal_mul]
    congr 1
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
    push_cast
    simp only [one_mul, neg_mul, mul_pow, neg_pow (Complex.I * (s : ℂ)), hI, hI3]
    ring
  refine Tendsto.congr' key ?_
  have h4 : Tendsto (fun s : ℝ => (s : ℂ) * (h₃ (1 * s) - h₃ (-1 * s) - Complex.I * h₃ (Complex.I
      * s)
      + Complex.I * h₃ (-Complex.I * s))) (𝓝[>] 0) (𝓝 (0 * (h₃ 0 - h₃ 0 - Complex.I * h₃ 0 +
          Complex.I * h₃ 0))) := by
    refine Tendsto.mul (by simpa using tendsto_rot 1) ?_
    exact (((hc 1).sub (hc (-1))).sub ((hc Complex.I).const_mul _)).add ((hc
        (-Complex.I)).const_mul _)
  rw [zero_mul] at h4
  have h5 := (Complex.continuous_re.tendsto _).comp h4
  rw [Complex.zero_re] at h5; exact h5

/-- The four-point sum of the square of a real part. -/
lemma four_sq {k : ℂ → ℂ} (hk : AnalyticAt ℂ k 0) (h0 : k 0 = 0) :
    Tendsto (fun s : ℝ => four (fun z => (k z).re ^ 2) s / s ^ 2) (𝓝[>] 0) (𝓝 (2 * ‖deriv k 0‖ ^
        2)) := by
  set k₁ := dslope k 0 with hk₁
  have a1 : AnalyticAt ℂ k₁ 0 := hk.dslope 0
  have e1 : ∀ z, k z = z * k₁ z := fun z => by simpa [h0] using (sub_smul_dslope k 0 z).symm
  have k10 : k₁ 0 = deriv k 0 := dslope_same k 0
  have hc : ∀ u : ℂ, Tendsto (fun s : ℝ => (u * k₁ (u * s)).re ^ 2) (𝓝[>] 0) (𝓝 ((u * deriv k
      0).re ^ 2)) := fun u => by
    have h1 : Tendsto (fun s : ℝ => u * k₁ (u * s)) (𝓝[>] 0) (𝓝 (u * deriv k 0)) := by
      rw [← k10]; exact (a1.continuousAt.tendsto.comp (tendsto_rot u)).const_mul u
    exact ((Complex.continuous_re.tendsto _).comp h1).pow 2
  have key : ∀ᶠ s : ℝ in 𝓝[>] 0, (1 * k₁ (1 * s)).re ^ 2 + (-1 * k₁ (-1 * s)).re ^ 2 +
      (Complex.I * k₁ (Complex.I * s)).re ^ 2 + (-Complex.I * k₁ (-Complex.I * s)).re ^ 2 =
      four (fun z => (k z).re ^ 2) s / s ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h1 : ∀ u : ℂ, (k (u * s)).re ^ 2 = s ^ 2 * (u * k₁ (u * s)).re ^ 2 := fun u => by
      rw [e1, show u * (s : ℂ) * k₁ (u * s) = s * (u * k₁ (u * s)) by ring,
          Complex.re_ofReal_mul]; ring
    rw [eq_div_iff (by positivity)]
    have h2 := h1 1; have h3 := h1 (-1); have h4 := h1 Complex.I; have h5 := h1 (-Complex.I)
    simp only [four]
    rw [show k s = k (1 * s) by rw [one_mul], show k (-s) = k (-1 * s) by rw [neg_one_mul],
      show -(Complex.I * (s : ℂ)) = -Complex.I * s by rw [neg_mul], h2, h3, h4, h5]
    ring
  refine Tendsto.congr' key ?_
  have h6 := (((hc 1).add (hc (-1))).add (hc Complex.I)).add (hc (-Complex.I))
  convert h6 using 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

/-- The logarithm of the density `|g'| / Re g`, the pullback of the hyperbolic metric of the right
half-plane. -/
noncomputable def ld (g : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (‖deriv g z‖ / (g z).re)

/-- **Four-point Liouville equation**: for `t = log (|g'| / Re g)`, the four-point sum of `t - t
0` is
`exp (2 t 0) s ^ 2 + o(s ^ 2)`. This replaces `Δ t = exp (2 t)` in the proof of Lemma 3.1. -/
lemma four_ld {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hpos : 0 < (g 0).re) (hd : deriv g 0 ≠ 0) :
    Tendsto (fun s : ℝ => four (fun z => ld g z - ld g 0) s / s ^ 2) (𝓝[>] 0) (𝓝 (Real.exp (ld g
        0) ^ 2)) := by
  set a := (g 0).re with ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  -- the harmonic part
  set h : ℂ → ℂ := fun z => Complex.log (deriv g z / deriv g 0) with hh
  have hha : AnalyticAt ℂ h 0 := (hg.deriv.div analyticAt_const hd).clog (by simp [hd])
  have hh0 : h 0 = 0 := by simp [hh]
  set k : ℂ → ℂ := fun z => (g z - g 0) / a with hk
  have hka : AnalyticAt ℂ k 0 := (hg.sub analyticAt_const).div analyticAt_const ha0
  have hk0 : k 0 = 0 := by simp [hk]
  have hkd : deriv k 0 = deriv g 0 / a := ((hg.differentiableAt.hasDerivAt.sub_const _).div_const
      _).deriv
  set x : ℂ → ℝ := fun z => (k z).re with hx
  have hxc : Tendsto x (𝓝 0) (𝓝 0) := by
    have := (Complex.continuous_re.continuousAt.comp hka.continuousAt).tendsto
    rw [Function.comp_apply, hk0, Complex.zero_re] at this; exact this
  have hg1 : ∀ z, (g z).re = a * (1 + x z) := fun z => by
    simp only [hx, hk]
    rw [Complex.div_ofReal_re, Complex.sub_re, ← ha]; field_simp; ring
  -- the remainder of `log (1 + x)`
  set R : ℂ → ℝ := fun z => Real.log (1 + x z) - x z + x z ^ 2 / 2 with hR
  have hRb : ∀ᶠ z in 𝓝 (0 : ℂ), |R z| ≤ 2 * |x z| * x z ^ 2 := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), |x z| < 1 / 2 := by
      have := hxc.abs; rw [abs_zero] at this; exact this.eventually_lt_const (by norm_num)
    filter_upwards [h1] with z hz
    have h2 := Real.abs_log_sub_add_sum_range_le (x := -x z) (by rw [abs_neg]; linarith) 2
    rw [abs_neg] at h2
    have h3 : (∑ i ∈ Finset.range 2, (-x z) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - -x z) =
        R z := by
      simp only [hR, Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; rw
          [sub_neg_eq_add]; ring
    rw [h3] at h2
    refine h2.trans ?_
    rw [div_le_iff₀ (by linarith), ← sq_abs (x z)]
    have aux : ∀ w : ℝ, 0 ≤ w → w < 1 / 2 → w ^ (2 + 1) ≤ 2 * w * w ^ 2 * (1 - w) :=
        fun w h0 h1 => by
      have := mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1.le)
      have e : 2 * w * w ^ 2 * (1 - w) - w ^ (2 + 1) = 2 * (w ^ 3 * (1 / 2 - w)) := by ring
      exact sub_nonneg.1 (e ▸ mul_nonneg two_pos.le this)
    exact aux _ (abs_nonneg _) hz
  have hlx : ∀ᶠ z in 𝓝 (0 : ℂ), ld g z - ld g 0 = (h z).re - x z + x z ^ 2 / 2 - R z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), -1 < x z := hxc.eventually_const_lt (by norm_num)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), deriv g z ≠ 0 := hg.deriv.continuousAt.eventually_ne hd
    filter_upwards [h1, h2] with z hz hz'
    have h3 : 0 < 1 + x z := by linarith
    rw [ld, ld, Real.log_div (norm_ne_zero_iff.2 hz') (by rw [hg1]; positivity),
      Real.log_div (norm_ne_zero_iff.2 hd) (by positivity), hg1, Real.log_mul hpos.ne' h3.ne']
    simp only [hh, hR, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 hz') (norm_ne_zero_iff.2 hd)]
    ring
  have l1 := four_analytic hha hh0
  have l2 := four_analytic hka hk0
  have l3 := four_sq hka hk0
  have l4 : Tendsto (fun s : ℝ => four R s / s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hu : ∀ u : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, |R (u * s)| ≤ 2 * |x (u * s)| * x (u * s) ^ 2 := fun u =>
      (tendsto_rot u).eventually hRb
    have hxu : ∀ u : ℂ, Tendsto (fun s : ℝ => |x (u * s)|) (𝓝[>] 0) (𝓝 0) := fun u => by
      have := (hxc.comp (tendsto_rot u)).abs; simpa using this
    set m : ℝ → ℝ := fun s => |x (1 * s)| + |x (-1 * s)| + |x (Complex.I * s)| + |x (-Complex.I *
        s)| with hm
    have hm0 : Tendsto m (𝓝[>] 0) (𝓝 0) := by
      have := (((hxu 1).add (hxu (-1))).add (hxu Complex.I)).add (hxu (-Complex.I))
      simp only [add_zero] at this; exact this
    refine squeeze_zero_norm' (a := fun s => 2 * m s * (four (fun z => (k z).re ^ 2) s / s ^ 2)) ?_
      (by simpa using (hm0.const_mul 2).mul l3)
    filter_upwards [hu 1, hu (-1), hu Complex.I, hu (-Complex.I), self_mem_nhdsWithin]
        with s h1 h2 h3 h4 (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs 2), ← mul_div_assoc]
    gcongr
    simp only [four]
    rw [show (s : ℂ) = 1 * s by rw [one_mul], show -(1 * (s : ℂ)) = -1 * s by ring,
      show Complex.I * (1 * (s : ℂ)) = Complex.I * s by rw [one_mul], show -(Complex.I * (s : ℂ))
          = -Complex.I * s by ring]
    change |R (1 * s) + R (-1 * s) + R (Complex.I * s) + R (-Complex.I * s)| ≤ 2 * m s *
      (x (1 * s) ^ 2 + x (-1 * s) ^ 2 + x (Complex.I * s) ^ 2 + x (-Complex.I * s) ^ 2)
    have n1 := abs_nonneg (x (1 * s)); have n2 := abs_nonneg (x (-1 * s))
    have n3 := abs_nonneg (x (Complex.I * s)); have n4 := abs_nonneg (x (-Complex.I * s))
    have t1 : |R (1 * s)| ≤ 2 * m s * x (1 * s) ^ 2 :=
      h1.trans (by gcongr; simp only [hm]; linarith)
    have t2 : |R (-1 * s)| ≤ 2 * m s * x (-1 * s) ^ 2 :=
      h2.trans (by gcongr; simp only [hm]; linarith)
    have t3 : |R (Complex.I * s)| ≤ 2 * m s * x (Complex.I * s) ^ 2 := h3.trans (by
        gcongr; simp only [hm]; linarith)
    have t4 : |R (-Complex.I * s)| ≤ 2 * m s * x (-Complex.I * s) ^ 2 :=
        h4.trans (by gcongr; simp only [hm]; linarith)
    have := abs_add_le (R (1 * s) + R (-1 * s) + R (Complex.I * s)) (R (-Complex.I * s))
    have := abs_add_le (R (1 * s) + R (-1 * s)) (R (Complex.I * s))
    have := abs_add_le (R (1 * s)) (R (-1 * s))
    linarith
  have hsum : ∀ᶠ s : ℝ in 𝓝[>] 0, four (fun z => (h z).re) s / s ^ 2 - four (fun z => (k z).re)
      s / s ^ 2 +
      1 / 2 * (four (fun z => (k z).re ^ 2) s / s ^ 2) - four R s / s ^ 2 =
      four (fun z => ld g z - ld g 0) s / s ^ 2 := by
    have hu : ∀ u : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, ld g (u * s) - ld g 0 = (h (u * s)).re - x (u * s)
        + x (u * s) ^ 2 / 2 -
      R (u * s) := fun u => (tendsto_rot u).eventually hlx
    filter_upwards [hu 1, hu (-1), hu Complex.I, hu (-Complex.I)] with s h1 h2 h3 h4
    rw [one_mul] at h1; rw [neg_one_mul] at h2; rw [neg_mul] at h4
    simp only [four, h1, h2, h3, h4, hx]
    ring
  have l5 := ((l1.sub l2).add (l3.const_mul (1 / 2))).sub l4
  refine (Tendsto.congr' hsum l5).trans (le_of_eq ?_)
  congr 1
  have h5 : 0 < ‖deriv g 0‖ := norm_pos_iff.2 hd
  rw [ld, Real.exp_log (by positivity), hkd, norm_div, Complex.norm_real, Real.norm_of_nonneg
      hpos.le]
  ring

end PartK

section PartL

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 16. Comparison with the product of one-point contributions (maximum principle) -/

/-- Schwarz–Pick for `lam`, for maps between open sets. -/
lemma lam_comp_le {X Y : Set ℂ} (hX : IsOpen X) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h X)
    (hm : MapsTo h X Y) {z : ℂ}
    (hz : z ∈ X) : lam Y (h z) * ‖deriv h z‖ ≤ lam X z := by
  refine le_csInf (lam_nonempty hX hz) ?_
  rintro _ ⟨f, h1, h2, h3, h4, rfl⟩
  have h5 := lam_mul_le (hh.comp h1 h2) (hm.comp h2) h00
  have h6 : HasDerivAt h (deriv h z) (f 0) := by rw [h3]; exact (hh.differentiableAt (hX.mem_nhds
      hz)).hasDerivAt
  have h7 := h6.comp 0 (h1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  rw [h7.deriv, Function.comp_apply, h3, norm_mul] at h5
  rw [le_div_iff₀ (norm_pos_iff.2 h4)]
  simpa [mul_assoc] using h5

lemma Univ.exists_section {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (P a) ∧ g (P a) = a ∧ ∀ᶠ y in 𝓝 (P a), P (g y) = y := by
  have hs := (h.diff.analyticAt (isOpen_ball.mem_nhds ha)).hasStrictDerivAt
  have hd := h.deriv_ne a ha
  exact ⟨hs.localInverse P _ a hd, (h.diff.analyticAt (isOpen_ball.mem_nhds
      ha)).analyticAt_localInverse hd,
    (hs.hasStrictFDerivAt_equiv hd).eventually_left_inverse.self_of_nhds,
    (hs.hasStrictFDerivAt_equiv hd).eventually_right_inverse⟩

/-- The density is continuous and positive. -/
lemma Univ.lam_cont {X : Set ℂ} {P : ℂ → ℂ} (h : Univ X P) (hX : IsOpen X) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousAt (lam X) (P a) ∧ 0 < lam X (P a) := by
  have hform : ∀ b ∈ ball (0 : ℂ) 1, lam X (P b) = 2 / (1 - ‖b‖ ^ 2) / ‖deriv P b‖ := fun b hb => by
    rw [eq_div_iff (norm_ne_zero_iff.2 (h.deriv_ne b hb))]; exact h.lam_mul hX hb
  have ha' := mem_ball_zero_iff.1 ha
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hd := h.deriv_ne a ha
  constructor
  · obtain ⟨g, hg, hga, hPg⟩ := h.exists_section ha
    have h1 : ∀ᶠ y in 𝓝 (P a), g y ∈ ball (0 : ℂ) 1 :=
      hg.continuousAt.eventually (by rw [hga]; exact isOpen_ball.mem_nhds ha)
    have h2 : ContinuousAt (fun b => 2 / (1 - ‖b‖ ^ 2) / ‖deriv P b‖) (g (P a)) := by
      rw [hga]
      have c1 : ContinuousAt (deriv P) a := ((h.diff.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds ha)).continuousAt
      have c2 : ContinuousAt (fun b : ℂ => 1 - ‖b‖ ^ 2) a := by fun_prop
      have c3 : ContinuousAt (fun b : ℂ => 2 / (1 - ‖b‖ ^ 2)) a := continuousAt_const.div c2
          hpos.ne'
      exact c3.div c1.norm (norm_ne_zero_iff.2 hd)
    have h3 : ContinuousAt (fun y => 2 / (1 - ‖g y‖ ^ 2) / ‖deriv P (g y)‖) (P a) :=
      ContinuousAt.comp (g := fun b => 2 / (1 - ‖b‖ ^ 2) / ‖deriv P b‖) (f := g) h2 hg.continuousAt
    refine h3.congr ?_
    filter_upwards [h1, hPg] with y hy1 hy2
    rw [← hform _ hy1, hy2]
  · rw [hform a ha]
    have := norm_pos_iff.2 hd
    positivity

lemma one_sub_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖mob a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
  have h := norm_pos_iff.2 (mob_den ha hz)
  rw [← mob_id, mob, norm_div, div_pow, sub_div, div_self (by positivity)]

lemma hasDerivAt_mob' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob a) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * z) ^ 2) z := by
  have h := ((hasDerivAt_id' z).add_const a).fun_div (((hasDerivAt_id' z).const_mul (conj
      a)).const_add 1) (mob_den ha hz)
  refine h.congr_deriv ?_
  congr 1
  have := Complex.mul_conj' a
  push_cast
  linear_combination -this

/-- The logarithmic density of the disk, pulled back by `F`. -/
lemma ld_disk {F : ℂ → ℂ} {ζ : ℂ} (hF : DifferentiableAt ℂ F ζ) (h1 : ‖F ζ‖ < 1) :
    0 < ((1 + F ζ) / (1 - F ζ)).re ∧ ld (fun ζ => (1 + F ζ) / (1 - F ζ)) ζ = Real.log (‖deriv F ζ‖
        * (2 / (1 - ‖F ζ‖ ^ 2))) ∧
      deriv (fun ζ => (1 + F ζ) / (1 - F ζ)) ζ = 2 * deriv F ζ / (1 - F ζ) ^ 2 := by
  have hne := one_sub_ne h1
  have h2 := (hF.hasDerivAt.const_add 1).fun_div (hF.hasDerivAt.const_sub 1) hne
  have h3 : deriv (fun ζ => (1 + F ζ) / (1 - F ζ)) ζ = 2 * deriv F ζ / (1 - F ζ) ^ 2 := by
    rw [h2.deriv]; congr 1; ring
  have h4 : ((1 + F ζ) / (1 - F ζ)).re = (1 - ‖F ζ‖ ^ 2) / ‖1 - F ζ‖ ^ 2 := by
    rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply (F ζ)]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im]
    ring
  have h5 := norm_pos_iff.2 hne
  have h6 : 0 < 1 - ‖F ζ‖ ^ 2 := by nlinarith [norm_nonneg (F ζ)]
  refine ⟨by rw [h4]; positivity, ?_, h3⟩
  rw [ld, h3, h4, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  congr 1; field_simp

/-- The logarithmic density of the punctured disk, pulled back by `y`. -/
lemma ld_punct {y : ℂ → ℂ} {ζ y₀ : ℂ} (hy : DifferentiableAt ℂ y ζ) (h0 : y ζ ≠ 0)
    (h1 : ‖y ζ‖ < 1) (hy₀ : y₀ ≠ 0)
    (hs : y ζ / y₀ ∈ Complex.slitPlane) :
    0 < (-Complex.log (y ζ / y₀) - Complex.log y₀).re ∧
      ld (fun ζ => -Complex.log (y ζ / y₀) - Complex.log y₀) ζ = Real.log (‖deriv y ζ‖ / (‖y ζ‖ *
          -Real.log ‖y ζ‖)) ∧
      deriv (fun ζ => -Complex.log (y ζ / y₀) - Complex.log y₀) ζ = -(deriv y ζ / y ζ) := by
  have h2 : (-Complex.log (y ζ / y₀) - Complex.log y₀).re = -Real.log ‖y ζ‖ := by
    rw [Complex.sub_re, Complex.neg_re, Complex.log_re, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.2 h0) (norm_ne_zero_iff.2 hy₀)]; ring
  have h3 : deriv (fun ζ => -Complex.log (y ζ / y₀) - Complex.log y₀) ζ = -(deriv y ζ / y ζ) := by
    rw [(((hy.hasDerivAt.div_const y₀).clog hs).fun_neg.sub_const _).deriv]; field_simp
  have h4 := neg_log_pos (norm_pos_iff.2 h0) h1
  refine ⟨by rw [h2]; exact h4, ?_, h3⟩
  rw [ld, h3, h2, norm_neg, norm_div, div_div]

lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i ∈ s,
    1 ≤ x i) :
    1 + ∑ i ∈ s, (x i - 1) ≤ ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have h2 := hx i (Finset.mem_insert_self i s)
    have h3 := Finset.sum_nonneg fun j hj => sub_nonneg.2 (hx j (Finset.mem_insert_of_mem hj))
    nlinarith

lemma pd_pos {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) (h : z ≠ w) : 0 < pd w z := by
  rw [pd_eq]
  refine norm_pos_iff.2 (div_ne_zero ?_ (mob_den (by simpa using hw) hz))
  rw [← sub_eq_add_neg]; exact sub_ne_zero.2 h

/-- The quotient of the pullback of `λ_Ω` by the comparison density. -/
noncomputable def quo (Ω : Set ℂ) (f₀ : ℂ → ℂ) (W : Finset ℂ) (z : ℂ) : ℝ :=
  lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2) / ∏ w ∈ W, kk (pd w z)
/-- The quotient has no interior maximum larger than `1`. -/
lemma quo_no_max {Ω : Set ℂ} (hΩ : IsOpen Ω) {f₀ f : ℂ → ℂ} (hf : Univ Ω f) {W : Finset ℂ}
    (hWb : ∀ w ∈ W, ‖w‖ < 1)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (hzW : z₀ ∉ W) (hf₀ : AnalyticAt ℂ f₀ z₀) (hf₀d : deriv f₀ z₀ ≠ 0)
        (h0 : f 0 = f₀ z₀)
    (h1 : 1 < quo Ω f₀ W z₀) (hmax : ∀ᶠ z in 𝓝 z₀, quo Ω f₀ W z ≤ quo Ω f₀ W z₀) : False := by
  -- the local lift `F` of `f` through `f₀`
  have hs := hf₀.hasStrictDerivAt
  set g := hs.localInverse f₀ _ z₀ hf₀d
  have hg : AnalyticAt ℂ g (f₀ z₀) := hf₀.analyticAt_localInverse hf₀d
  have hg0 : g (f₀ z₀) = z₀ := (hs.hasStrictFDerivAt_equiv
      hf₀d).eventually_left_inverse.self_of_nhds
  have hgr : ∀ᶠ y in 𝓝 (f₀ z₀), f₀ (g y) = y := (hs.hasStrictFDerivAt_equiv
      hf₀d).eventually_right_inverse
  have hfa : AnalyticAt ℂ f 0 := hf.diff.analyticAt (ball_mem_nhds _ one_pos)
  set F : ℂ → ℂ := fun ζ => g (f ζ) with hF
  have hFa : AnalyticAt ℂ F 0 := AnalyticAt.comp (g := g) (by rw [h0]; exact hg) hfa
  have hF0 : F 0 = z₀ := by simp only [hF, h0, hg0]
  have hfF : ∀ᶠ ζ in 𝓝 (0 : ℂ), f₀ (F ζ) = f ζ := hfa.continuousAt.eventually (by rw [h0]; exact
      hgr)
  have hFc : Tendsto F (𝓝 0) (𝓝 z₀) := by have := hFa.continuousAt.tendsto; rwa [hF0] at this
  have hf₀e : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ f₀ (F ζ) := hFc.eventually hf₀.eventually_analyticAt
  have hFe : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ F ζ := hFa.eventually_analyticAt
  have hder : ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv f ζ = deriv f₀ (F ζ) * deriv F ζ := by
    filter_upwards [hfF.eventually_nhds, hf₀e, hFe] with ζ h2 h3 h4
    have h5 := h3.differentiableAt.hasDerivAt.comp ζ h4.differentiableAt.hasDerivAt
    exact (h5.congr_of_eventuallyEq (h2.mono fun _ h => h.symm)).deriv
  have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have hFb : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖F ζ‖ < 1 := hFc.norm.eventually_lt_const hz₀
  have hFW : ∀ᶠ ζ in 𝓝 (0 : ℂ), F ζ ∉ W := hFc.eventually
      (W.finite_toSet.isClosed.isOpen_compl.mem_nhds hzW)
  have hFd : deriv F 0 ≠ 0 := fun h => hf.deriv_ne 0 h00 (by rw [hder.self_of_nhds, h, mul_zero])
  have hFd' : ∀ᶠ ζ in 𝓝 (0 : ℂ), deriv F ζ ≠ 0 := hFa.deriv.continuousAt.eventually_ne hFd
  -- half-plane coordinates of the densities
  set g₀ : ℂ → ℂ := fun ζ => (1 + F ζ) / (1 - F ζ) with hg₀
  set gD : ℂ → ℂ := fun ζ => (1 + ζ) / (1 - ζ) with hgD
  set y : ℂ → ℂ → ℂ := fun w ζ => mob (-w) (F ζ) with hy
  set gw : ℂ → ℂ → ℂ := fun w ζ => -Complex.log (y w ζ / y w 0) - Complex.log (y w 0) with hgw
  have ld0 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ld g₀ ζ = Real.log (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2))) := by
    filter_upwards [hFe, hFb] with ζ h2 h3 using (ld_disk h2.differentiableAt h3).2.1
  have ldD : ∀ᶠ ζ in 𝓝 (0 : ℂ), ld gD ζ = Real.log (2 / (1 - ‖ζ‖ ^ 2)) := by
    filter_upwards [hball] with ζ h2
    have := (ld_disk (F := fun ζ => ζ) (ζ := ζ) differentiableAt_id (mem_ball_zero_iff.1 h2)).2.1
    rw [hgD, this]; simp
  have hya : ∀ w ∈ W, AnalyticAt ℂ (y w) 0 := fun w hw => by
    have h2 : AnalyticAt ℂ (mob (-w)) (F 0) := by
      rw [hF0]
      exact (differentiableOn_mob (by simpa using hWb w hw)).analyticAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 hz₀))
    exact h2.comp hFa
  have hy0 : ∀ w ∈ W, y w 0 ≠ 0 := fun w hw => by
    have h2 := pd_pos (hWb w hw) hz₀ fun h => hzW (h ▸ hw)
    rw [pd_eq] at h2; simp only [hy, hF0]; exact norm_pos_iff.1 h2
  have ldw : ∀ w ∈ W, ∀ᶠ ζ in 𝓝 (0 : ℂ), ld (gw w) ζ = ld g₀ ζ + Real.log (kk (pd w (F ζ))) :=
      fun w hw => by
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), y w ζ / y w 0 ∈ Complex.slitPlane := by
      refine ((hya w hw).continuousAt.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
      change y w 0 / y w 0 ∈ _
      rw [div_self (hy0 w hw)]; exact Complex.one_mem_slitPlane
    filter_upwards [h2, hFe, hFb, hFW, ld0, hFd'] with ζ h2 h3 h4 h5 h6 h7
    have hw1 : ‖-w‖ < 1 := by simpa using hWb w hw
    have h8 := pd_pos (hWb w hw) h4 fun h => h5 (h ▸ hw)
    have h9 : ‖y w ζ‖ = pd w (F ζ) := (pd_eq _ _).symm
    have hyd : HasDerivAt (y w) (((1 - ‖-w‖ ^ 2 : ℝ) : ℂ) / (1 + conj (-w) * F ζ) ^ 2 * deriv F ζ)
        ζ :=
      (hasDerivAt_mob' hw1 h4).comp ζ h3.differentiableAt.hasDerivAt
    have hy1 : ‖y w ζ‖ < 1 := norm_mob_lt hw1 h4
    have h10 := (ld_punct hyd.differentiableAt (norm_pos_iff.1 (by rw [h9]; exact h8))
        hy1 (hy0 w hw) h2).2.1
    rw [hgw, h10, h6, hyd.deriv, h9]
    have hk := one_le_kk h8 (pd_lt_one (hWb w hw) h4)
    have p1 : 0 < 1 - ‖F ζ‖ ^ 2 := by nlinarith [norm_nonneg (F ζ)]
    have p2 := norm_pos_iff.2 h7
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    have hden := norm_pos_iff.2 (mob_den hw1 h4)
    have p3 : 0 < 1 - ‖-w‖ ^ 2 := by nlinarith [norm_nonneg (-w)]
    have h11 := one_sub_mob hw1 h4
    rw [← pd_eq] at h11
    have p4 := neg_log_pos h8 (pd_lt_one (hWb w hw) h4)
    rw [kk, h11, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg p3.le]
    field_simp
  -- the logarithm of the quotient
  have hlogQ : ∀ᶠ ζ in 𝓝 (0 : ℂ), 0 < quo Ω f₀ W (F ζ) ∧
      Real.log (quo Ω f₀ W (F ζ)) = ld gD ζ - ld g₀ ζ - ∑ w ∈ W, (ld (gw w) ζ - ld g₀ ζ) := by
    have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ∀ w ∈ W, ld (gw w) ζ = ld g₀ ζ + Real.log (kk (pd w (F ζ))) :=
      (Filter.eventually_all_finset W).2 ldw
    filter_upwards [h2, hball, hfF, hder, hFb, hFW, ld0, ldD, hFd'] with ζ h2 h3 h4 h5 h6 h7 h8 h9
        h10
    have a1 := hf.lam_mul hΩ h3
    rw [h5, ← h4, norm_mul, ← mul_assoc] at a1
    have p1 : 0 < 1 - ‖F ζ‖ ^ 2 := by nlinarith [norm_nonneg (F ζ)]
    have p2 := norm_pos_iff.2 h10
    have p3 : 0 < 1 - ‖ζ‖ ^ 2 := by have := mem_ball_zero_iff.1 h3; nlinarith [norm_nonneg ζ]
    have p4 : ∀ w ∈ W, 0 < kk (pd w (F ζ)) := fun w hw => one_pos.trans_le
      (one_le_kk (pd_pos (hWb w hw) h6 fun h => h7 (h ▸ hw)) (pd_lt_one (hWb w hw) h6))
    have p5 := Finset.prod_pos p4
    have a2 : quo Ω f₀ W (F ζ) = 2 / (1 - ‖ζ‖ ^ 2) / (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2)))
        / ∏ w ∈ W, kk (pd w (F ζ)) := by
      rw [quo, ← a1]; field_simp
    have p6 : 0 < 2 / (1 - ‖ζ‖ ^ 2) / (‖deriv F ζ‖ * (2 / (1 - ‖F ζ‖ ^ 2))) := by positivity
    refine ⟨by rw [a2]; positivity, ?_⟩
    rw [a2, Real.log_div p6.ne' p5.ne', Real.log_div (by positivity) (by positivity),
        Real.log_prod fun w hw => (p4 w hw).ne',
      h8, h9]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [h2 w hw, h8]; ring
  obtain ⟨hQ0, hQ0l⟩ := hlogQ.self_of_nhds
  rw [hF0] at hQ0 hQ0l
  -- the limit of the four-point sums
  have t0 := four_ld (g := g₀) ((analyticAt_const.add hFa).div (analyticAt_const.sub hFa)
      (one_sub_ne (by rw [hF0]; exact hz₀)))
    (ld_disk hFa.differentiableAt (by rw [hF0]; exact hz₀)).1 (by
      rw [(ld_disk hFa.differentiableAt (by rw [hF0]; exact hz₀)).2.2]
      exact div_ne_zero (mul_ne_zero two_ne_zero hFd) (pow_ne_zero 2 (one_sub_ne
          (by rw [hF0]; exact hz₀))))
  have hD1 := ld_disk (F := fun ζ => ζ) (ζ := 0) differentiableAt_id (by simp)
  have tD := four_ld (g := gD) ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub
      analyticAt_id) (by simp))
    hD1.1 (by rw [hgD, hD1.2.2]; simp)
  have tw : ∀ w ∈ W, Tendsto (fun s : ℝ => four (fun z => ld (gw w) z - ld (gw w) 0) s / s ^ 2)
      (𝓝[>] 0)
      (𝓝 (Real.exp (ld (gw w) 0) ^ 2)) := fun w hw => by
    have hs0 : y w 0 / y w 0 ∈ Complex.slitPlane := by rw [div_self (hy0 w hw)]; exact
        Complex.one_mem_slitPlane
    have hy1 : ‖y w 0‖ < 1 := norm_mob_lt (by simpa using hWb w hw) (by rw [hF0]; exact hz₀)
    have h2 := ld_punct (hya w hw).differentiableAt (hy0 w hw) hy1 (hy0 w hw) hs0
    refine four_ld ((((hya w hw).div analyticAt_const (hy0 w hw)).clog hs0).neg.sub
        analyticAt_const) h2.1 ?_
    rw [hgw, h2.2.2]
    refine neg_ne_zero.2 (div_ne_zero ?_ (hy0 w hw))
    have hw1 : ‖-w‖ < 1 := by simpa using hWb w hw
    have hF1 : ‖F 0‖ < 1 := by rw [hF0]; exact hz₀
    have hyd : HasDerivAt (y w) (((1 - ‖-w‖ ^ 2 : ℝ) : ℂ) / (1 + conj (-w) * F 0) ^ 2 * deriv F 0)
        0 :=
      (hasDerivAt_mob' hw1 hF1).comp 0 hFa.differentiableAt.hasDerivAt
    have p3 : 0 < 1 - ‖-w‖ ^ 2 := by nlinarith [norm_nonneg (-w)]
    rw [hyd.deriv]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast p3.ne') (pow_ne_zero 2 (mob_den hw1 hF1))) hFd
  have tlim := (tD.sub t0).sub (tendsto_finsetSum W fun w hw => (tw w hw).sub t0)
  have hle : Real.exp (ld gD 0) ^ 2 - Real.exp (ld g₀ 0) ^ 2 -
      ∑ w ∈ W, (Real.exp (ld (gw w) 0) ^ 2 - Real.exp (ld g₀ 0) ^ 2) ≤ 0 := by
    refine le_of_tendsto tlim ?_
    have hneg : ∀ᶠ ζ in 𝓝 (0 : ℂ), (ld gD ζ - ld gD 0) - (ld g₀ ζ - ld g₀ 0) -
        ∑ w ∈ W, ((ld (gw w) ζ - ld (gw w) 0) - (ld g₀ ζ - ld g₀ 0)) ≤ 0 := by
      filter_upwards [hlogQ, hFc.eventually hmax] with ζ h2 h3
      have h4 := Real.log_le_log h2.1 h3
      rw [h2.2, hQ0l] at h4
      have h5 : ∑ w ∈ W, ((ld (gw w) ζ - ld (gw w) 0) - (ld g₀ ζ - ld g₀ 0)) =
          ∑ w ∈ W, (ld (gw w) ζ - ld g₀ ζ) - ∑ w ∈ W, (ld (gw w) 0 - ld g₀ 0) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun w _ => by ring
      rw [h5]; linarith
    have hu : ∀ u : ℂ, ∀ᶠ s : ℝ in 𝓝[>] 0, (ld gD (u * s) - ld gD 0) - (ld g₀ (u * s) - ld g₀ 0) -
        ∑ w ∈ W, ((ld (gw w) (u * s) - ld (gw w) 0) - (ld g₀ (u * s) - ld g₀ 0)) ≤ 0 := fun u =>
      (tendsto_rot u).eventually hneg
    filter_upwards [hu 1, hu (-1), hu Complex.I, hu (-Complex.I), self_mem_nhdsWithin]
        with s h2 h3 h4 h5 (hs : 0 < s)
    rw [one_mul] at h2; rw [neg_one_mul] at h3; rw [neg_mul] at h5
    have h6 : ∑ w ∈ W, (four (fun z => ld (gw w) z - ld (gw w) 0) s / s ^ 2 - four (fun z => ld g₀
        z - ld g₀ 0) s / s ^ 2) =
        (∑ w ∈ W, ((ld (gw w) s - ld (gw w) 0) - (ld g₀ s - ld g₀ 0)) +
         ∑ w ∈ W, ((ld (gw w) (-s) - ld (gw w) 0) - (ld g₀ (-s) - ld g₀ 0)) +
         ∑ w ∈ W, ((ld (gw w) (Complex.I * s) - ld (gw w) 0) - (ld g₀ (Complex.I * s) - ld g₀ 0)) +
         ∑ w ∈ W, ((ld (gw w) (-(Complex.I * s)) - ld (gw w) 0) - (ld g₀ (-(Complex.I * s))
             - ld g₀ 0))) / s ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [four]; ring
    rw [h6, ← sub_div, ← sub_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    simp only [four]
    linarith
  -- the contradiction
  have hD2 : ld gD 0 = Real.log 2 := by rw [ldD.self_of_nhds]; simp
  have hlog1 := Real.log_pos h1
  rw [hQ0l, hD2] at hlog1
  rw [hD2, Real.exp_log two_pos] at hle
  set α := Real.exp (ld g₀ 0) with hα
  have hα0 : 0 < α := Real.exp_pos _
  set x : ℂ → ℝ := fun w => Real.exp (ld (gw w) 0 - ld g₀ 0) with hx
  have hx1 : ∀ w ∈ W, 1 ≤ x w := fun w hw => by
    refine Real.one_le_exp ?_
    rw [(ldw w hw).self_of_nhds, add_sub_cancel_left, hF0]
    exact Real.log_nonneg (one_le_kk (pd_pos (hWb w hw) hz₀ fun h => hzW (h ▸ hw))
        (pd_lt_one (hWb w hw) hz₀))
  have hxα : ∀ w, Real.exp (ld (gw w) 0) = α * x w :=
    fun w => by rw [hα, hx, ← Real.exp_add]; ring_nf
  have h3 : α * ∏ w ∈ W, x w < 2 := by
    rw [hα, hx, ← Real.exp_sum, ← Real.exp_add, ← Real.lt_log_iff_exp_lt two_pos]; linarith
  have h4 := one_add_sum_le_prod W (x := fun w => x w ^ 2) fun w hw => one_le_pow₀ (hx1 w hw)
  rw [Finset.prod_pow] at h4
  have h5 : ∑ w ∈ W, (Real.exp (ld (gw w) 0) ^ 2 - α ^ 2) = α ^ 2 * ∑ w ∈ W, (x w ^ 2 - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by rw [hxα]; ring
  rw [h5] at hle
  have h6 : 0 < α * ∏ w ∈ W, x w := mul_pos hα0 (Finset.prod_pos fun w hw => one_pos.trans_le (hx1
      w hw))
  have h7 : (α * ∏ w ∈ W, x w) ^ 2 < 4 := by nlinarith
  rw [mul_pow] at h7
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg α)]

end PartL

section PartN

open Set Filter Topology Metric
open scoped Real ComplexConjugate ENNReal

lemma cuspChart_id_compl : (({0} ∪ (ball (0 : ℂ) 1)ᶜ)ᶜ : Set ℂ) = ball (0 : ℂ) 1 \ {0} :=
    by ext; simp [and_comm]

/-- The density of the punctured disk. -/
lemma lam_punct {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) :
    lam (ball (0 : ℂ) 1 \ {0}) t = 1 / (‖t‖ * -Real.log ‖t‖) := by
  have h1 := cuspChart_id.lam_mul (isClosed_singleton.union isOpen_ball.isClosed_compl) ht h0
  rw [cuspChart_id_compl] at h1
  simpa using h1

lemma continuousAt_kk {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : ContinuousAt kk δ := by
  have := neg_log_pos h0 h1
  unfold kk
  exact (by fun_prop : ContinuousAt (fun δ : ℝ => 1 - δ ^ 2) δ).div
    ((by fun_prop : ContinuousAt (fun δ : ℝ => 2 * δ) δ).mul (Real.continuousAt_log h0.ne').neg)
        (by positivity)

lemma continuousAt_pd {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : ContinuousAt (pd w) z := by
  have h : 1 - conj w * z ≠ 0 := fun h => by
    have h1 : ‖conj w * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg w, norm_nonneg z]
  unfold pd
  exact (by fun_prop : ContinuousAt (fun z => ‖w - z‖) z).div (by fun_prop) (norm_ne_zero_iff.2 h)

/-- Behaviour of the quotient at the punctures. -/
lemma quo_near_puncture {Ω : Set ℂ} {f₀ : ℂ → ℂ} {W : Finset ℂ} (hWb : ∀ w ∈ W, ‖w‖ < 1) {w : ℂ}
    (hw : w ∈ W) {ε : ℝ}
    (hε : 0 < ε) (hd : DifferentiableOn ℂ f₀ (ball w ε)) (hm : ∀ z ∈ ball w ε, z ≠ w → f₀ z ∈ Ω)
        {y : ℝ} (hy : 1 < y) :
    ∀ᶠ z in 𝓝[≠] w, quo Ω f₀ W z < y := by
  have hw1 := hWb w hw
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hdw : ‖1 - conj w * w‖ = 1 - ‖w‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real,
      Real.norm_of_nonneg hw2.le]
  set d : ℂ → ℝ := fun z => ‖1 - conj w * z‖ with hddef
  have hdc : Tendsto d (𝓝[≠] w) (𝓝 (1 - ‖w‖ ^ 2)) := by
    have : Continuous d := by fun_prop
    rw [← hdw]; exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun z => -Real.log ‖z - w‖) (𝓝[≠] w) atTop := by
    have h1 : Tendsto (fun z : ℂ => ‖z - w‖) (𝓝[≠] w) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun z : ℂ => ‖z - w‖ := by fun_prop
        simpa using this.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := w) (s := {w}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with z hz using norm_pos_iff.2 (sub_ne_zero.2 hz)
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  -- the bound, and its limit
  have hB : Tendsto (fun z => d z / (1 - ‖w‖ ^ 2) * (1 + (Real.log (d z) - Real.log ε)
      / (-Real.log ‖z - w‖ + Real.log ε)))
      (𝓝[≠] w) (𝓝 ((1 - ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) * (1 + 0))) := by
    refine (hdc.div_const _).mul (tendsto_const_nhds.add ?_)
    exact Tendsto.div_atTop (((Real.continuousAt_log hw2.ne').tendsto.comp hdc).sub_const _)
      (tendsto_atTop_add_const_right _ _ hl)
  rw [div_self hw2.ne', add_zero, mul_one] at hB
  have hWn : ∀ᶠ z in 𝓝[≠] w, z ∉ W := by
    have h1 : ((W.erase w : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w :=
      (W.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with z h2 h3 h4
    exact h2 (by simpa using ⟨h4, h3⟩)
  have hz1 : ∀ᶠ z in 𝓝[≠] w, ‖z‖ < 1 :=
    (continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hw1
  filter_upwards [hB.eventually_lt_const hy, hWn, hz1, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds w hε)]
    with z h1 h2 h3 h4 h5
  refine lt_of_le_of_lt ?_ h1
  have h4 : z ≠ w := h4
  have hzw : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 h4)
  have hzε : ‖z - w‖ < ε := by rw [← dist_eq_norm]; exact h5
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdz : 0 < d z := by
    have := norm_pos_iff.2 (mob_den (a := -w) (by simpa using hw1) h3)
    simp only [map_neg, neg_mul, ← sub_eq_add_neg] at this; exact this
  -- bound for the density
  have hN : lam Ω (f₀ z) * ‖deriv f₀ z‖ * (‖z - w‖ * -Real.log (‖z - w‖ / ε)) ≤ 1 := by
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have hmk : ∀ t ∈ ball (0 : ℂ) 1 \ {0}, w + ε * t ∈ ball w ε ∧ w + ε * t ≠ w := fun t ht => by
      constructor
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hε.le]
        have := mem_ball_zero_iff.1 ht.1; nlinarith
      · simpa [hε.ne'] using ht.2
    have hO : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have htm : (z - w) / ε ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, div_ne_zero (sub_ne_zero.2 h4) hε0⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le,
          div_lt_one hε]; exact hzε
    have h6 := lam_comp_le (Y := Ω) hO (h := fun t => f₀ (w + ε * t)) (hd.comp (by fun_prop)
        fun t ht => (hmk t ht).1)
      (fun t ht => hm _ (hmk t ht).1 (hmk t ht).2) htm
    have h7 : w + ε * ((z - w) / ε) = z := by field_simp; ring
    have h8 : HasDerivAt (fun t : ℂ => f₀ (w + ε * t)) (deriv f₀ z * ε) ((z - w) / ε) := by
      refine HasDerivAt.comp (h₂ := f₀) _ ?_ (by simpa using ((hasDerivAt_id' ((z - w)
          / (ε : ℂ))).const_mul (ε : ℂ)).const_add w)
      rw [h7]; exact (hd.differentiableAt (isOpen_ball.mem_nhds h5)).hasDerivAt
    rw [h8.deriv, h7, lam_punct htm.1 htm.2, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hε.le] at h6
    have h9 := neg_log_pos (div_pos hzw hε) ((div_lt_one hε).2 hzε)
    rw [le_div_iff₀ (by positivity)] at h6
    calc _ = lam Ω (f₀ z) * (‖deriv f₀ z‖ * ε) * (‖z - w‖ / ε * -Real.log (‖z - w‖ / ε)) :=
        by field_simp
      _ ≤ 1 := h6
  have hlε : 0 < -Real.log ‖z - w‖ + Real.log ε := by
    have h9 := neg_log_pos (div_pos hzw hε) ((div_lt_one hε).2 hzε)
    rw [Real.log_div hzw.ne' hε.ne'] at h9; linarith
  rw [Real.log_div hzw.ne' hε.ne', show ∀ a b : ℝ, -(a - b) = -a + b from fun a b => by ring] at hN
  set N := lam Ω (f₀ z) * ‖deriv f₀ z‖
  have hN0 : 0 ≤ N := mul_nonneg (lam_nonneg _ _) (norm_nonneg _)
  have hk1 : ∀ x ∈ W, 1 ≤ kk (pd x z) := fun x hx =>
    one_le_kk (pd_pos (hWb x hx) h3 fun h => h2 (h ▸ hx)) (pd_lt_one (hWb x hx) h3)
  have hkw : 0 < kk (pd w z) := one_pos.trans_le (hk1 w hw)
  have hprod : kk (pd w z) ≤ ∏ x ∈ W, kk (pd x z) := by
    rw [← Finset.mul_prod_erase W _ hw]
    refine le_mul_of_one_le_right hkw.le ?_
    have := one_add_sum_le_prod (W.erase w) (x := fun x => kk (pd x z)) fun x hx => hk1 x
        (Finset.mem_of_mem_erase hx)
    have h9 := Finset.sum_nonneg fun x (hx : x ∈ W.erase w) => sub_nonneg.2 (hk1 x
        (Finset.mem_of_mem_erase hx))
    linarith
  have hpdw : pd w z = ‖z - w‖ / d z := by rw [pd, norm_sub_rev]
  have hpdp := pd_pos hw1 h3 h4
  have h1m : 1 - pd w z ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / d z ^ 2 := by
    have := one_sub_mob (a := -w) (by simpa using hw1) h3
    rw [← pd_eq, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg] at this; exact this
  have hlm : -Real.log (pd w z) = -Real.log ‖z - w‖ + Real.log (d z) := by
    rw [hpdw, Real.log_div hzw.ne' hdz.ne']; ring
  have hlm0 := neg_log_pos hpdp (pd_lt_one hw1 h3)
  have hkf : (1 - ‖z‖ ^ 2) / 2 / kk (pd w z) = d z / (1 - ‖w‖ ^ 2) * (‖z - w‖ * -Real.log (pd w
      z)) := by
    rw [kk, h1m]; nth_rewrite 1 [hpdw]; field_simp
  calc quo Ω f₀ W z ≤ N * ((1 - ‖z‖ ^ 2) / 2) / kk (pd w z) := by rw [quo]; gcongr
    _ = d z / (1 - ‖w‖ ^ 2) * (N * (‖z - w‖ * -Real.log (pd w z))) :=
        by rw [mul_div_assoc, hkf]; ring
    _ = d z / (1 - ‖w‖ ^ 2) * (N * (‖z - w‖ * (-Real.log ‖z - w‖ + Real.log ε)) *
          (-Real.log (pd w z) / (-Real.log ‖z - w‖ + Real.log ε))) := by field_simp
    _ ≤ d z / (1 - ‖w‖ ^ 2) * (1 * (-Real.log (pd w z) / (-Real.log ‖z - w‖ + Real.log ε))) :=
        by gcongr
    _ = _ := by rw [hlm]; field_simp; ring

/-- **The finite comparison** in the proof of Lemma 3.1: `ω ≤ σ`, for a map `f₀` defined beyond
the closed disk
(so that no boundary behaviour of an extremal metric is needed). -/
theorem compare_finite {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩu : ∀ y ∈ Ω, ∃ f, Univ Ω f ∧ f 0 = y)
    {U : Set ℂ} (hU : IsOpen U)
    (hUb : closedBall (0 : ℂ) 1 ⊆ U) {f₀ : ℂ → ℂ} (hf₀ : DifferentiableOn ℂ f₀ U) (hd : ∀ z ∈ U,
        deriv f₀ z ≠ 0)
    {W : Finset ℂ} (hW : ∀ z ∈ closedBall (0 : ℂ) 1, f₀ z ∈ Ω ↔ z ∉ W) (hWb : ∀ w ∈ W, ‖w‖ < 1)
        {z : ℂ} (hz : ‖z‖ < 1)
    (hzW : z ∉ W) : quo Ω f₀ W z ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  set q : ℂ → ℝ := fun z => if z ∈ W then 1 else quo Ω f₀ W z with hq
  have hN : ∀ x ∈ closedBall (0 : ℂ) 1, x ∉ W → ContinuousAt (fun z => lam Ω (f₀ z)
      * ‖deriv f₀ z‖) x := fun x hx hxW => by
    obtain ⟨f, hf, hf0⟩ := hΩu (f₀ x) ((hW x hx).2 hxW)
    have h1 := (hf.lam_cont hΩ h00).1
    rw [hf0] at h1
    have h2 := (hf₀.differentiableAt (hU.mem_nhds (hUb hx))).continuousAt
    have h3 := ((hf₀.deriv hU).differentiableAt (hU.mem_nhds (hUb hx))).continuousAt
    exact (ContinuousAt.comp (g := lam Ω) h1 h2).mul h3.norm
  have hWc : ∀ x ∉ W, ∀ᶠ z in 𝓝 x, z ∉ W := fun x hx =>
      W.finite_toSet.isClosed.isOpen_compl.mem_nhds hx
  have husc : UpperSemicontinuousOn q (closedBall 0 1) := by
    intro x hx y hy
    by_cases hxW : x ∈ W
    · have hy1 : 1 < y := by simpa [hq, hxW] using hy
      have hx1 := hWb x hxW
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).inter
        ((W.erase x).finite_toSet.isClosed.isOpen_compl)) x ⟨mem_ball_zero_iff.2 hx1, by simp⟩
      have h1 := quo_near_puncture (Ω := Ω) (f₀ := f₀) hWb hxW hε
        (hf₀.mono fun z hz => hUb (ball_subset_closedBall (hb hz).1))
        (fun z hz hne => (hW z (ball_subset_closedBall (hb hz).1)).2 fun h => (hb hz).2 (by simpa
            using ⟨h, hne⟩)) hy1
      refine nhdsWithin_le_nhds ?_
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with z h2
      by_cases hzW : z ∈ W
      · simpa [hq, hzW] using hy1
      · have : z ≠ x := fun h => hzW (h ▸ hxW)
        simpa [hq, hzW] using h2 this
    · have hyq : quo Ω f₀ W x < y := by simpa [hq, hxW] using hy
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hx1 | hx1
      · -- interior point: continuity
        have h2 : ContinuousAt (quo Ω f₀ W) x := by
          unfold quo
          refine ((hN x hx hxW).mul (by fun_prop)).div ?_ ?_
          · refine tendsto_finsetProd W fun w hw => ?_
            have h3 := pd_pos (hWb w hw) hx1 fun h => hxW (h ▸ hw)
            exact ContinuousAt.comp (g := kk) (continuousAt_kk h3 (pd_lt_one (hWb w hw) hx1))
              (continuousAt_pd (hWb w hw) hx1.le)
          · exact Finset.prod_ne_zero_iff.2 fun w hw => (one_pos.trans_le (one_le_kk
              (pd_pos (hWb w hw) hx1 fun h => hxW (h ▸ hw)) (pd_lt_one (hWb w hw) hx1))).ne'
        refine nhdsWithin_le_nhds ?_
        filter_upwards [h2.eventually_lt_const hyq, hWc x hxW] with z h3 h4
        simpa [hq, h4] using h3
      · -- boundary point
        have h0y : 0 < y := by
          have : quo Ω f₀ W x = 0 := by simp [quo, hx1]
          rwa [this] at hyq
        have h2 : ContinuousAt (fun z => lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2)) x :=
          (hN x hx hxW).mul (by fun_prop)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h2.eventually_lt_const (u := y)
            (by simp only [hx1]; simpa using h0y)),
          mem_nhdsWithin_of_mem_nhds (hWc x hxW), self_mem_nhdsWithin] with z h3 h4 h5
        simp only [hq, h4, ite_false]
        have h3 : lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2) < y := h3
        have h4 : z ∉ W := h4
        rcases (mem_closedBall_zero_iff.1 h5).lt_or_eq with hz1 | hz1
        · refine lt_of_le_of_lt ?_ h3
          have h6 : 1 ≤ ∏ w ∈ W, kk (pd w z) := by
            have hk1 : ∀ w ∈ W, 1 ≤ kk (pd w z) := fun w hw =>
              one_le_kk (pd_pos (hWb w hw) hz1 fun h => h4 (h ▸ hw)) (pd_lt_one (hWb w hw) hz1)
            have h7 := one_add_sum_le_prod W hk1
            have h8 := Finset.sum_nonneg fun w (hw : w ∈ W) => sub_nonneg.2 (hk1 w hw)
            linarith
          have h9 : 0 ≤ lam Ω (f₀ z) * ‖deriv f₀ z‖ * ((1 - ‖z‖ ^ 2) / 2) :=
            mul_nonneg (mul_nonneg (lam_nonneg _ _) (norm_nonneg _)) (by nlinarith [norm_nonneg z])
          exact div_le_self h9 h6
        · have : quo Ω f₀ W z = 0 := by simp [quo, hz1]
          rw [this]; exact h0y
  obtain ⟨z₀, hz₀, hmax⟩ := husc.exists_isMaxOn ⟨0, mem_closedBall_self zero_le_one⟩
      (isCompact_closedBall _ _)
  have h1 : 1 < q z₀ := by
    have h2 := hmax (mem_closedBall_zero_iff.2 hz.le)
    have h3 : q z ≤ q z₀ := h2
    have h4 : q z = quo Ω f₀ W z := by simp [hq, hzW]
    rw [h4] at h3; linarith
  have hz₀W : z₀ ∉ W := fun h => by simp [hq, h] at h1
  have hq0 : q z₀ = quo Ω f₀ W z₀ := by simp [hq, hz₀W]
  have hz₀1 : ‖z₀‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀) fun h => ?_
    rw [hq0] at h1; simp [quo, h] at h1; linarith
  obtain ⟨f, hf, hf0⟩ := hΩu (f₀ z₀) ((hW z₀ hz₀).2 hz₀W)
  refine quo_no_max hΩ hf hWb hz₀1 hz₀W (hf₀.analyticAt (hU.mem_nhds (hUb hz₀))) (hd _ (hUb hz₀))
      hf0 (hq0 ▸ h1) ?_
  filter_upwards [hWc z₀ hz₀W, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀1)] with z' h2 h3
  have h4 : q z' ≤ q z₀ := hmax (ball_subset_closedBall h3)
  have h5 : q z' = quo Ω f₀ W z' := ite_eq_right h2
  rwa [h5, hq0] at h4

end PartN

section PartO

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

/-! ## 17. The universal covering: deck transformations, fundamental domain, unfolding -/

variable {X : Set ℂ} {P : ℂ → ℂ} {v : ℂ}

lemma Univ.local_inj (h : Univ X P) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ V, IsOpen V ∧ a ∈ V ∧ V ⊆ ball 0 1 ∧ InjOn P V := by
  have hs := (h.diff.analyticAt (isOpen_ball.mem_nhds ha)).hasStrictDerivAt
  have h1 := (hs.hasStrictFDerivAt_equiv (h.deriv_ne a ha)).eventually_left_inverse
  obtain ⟨V, hV, hVo, haV⟩ := _root_.eventually_nhds_iff.1 (h1.and (isOpen_ball.mem_nhds ha))
  exact ⟨V, hVo, haV, fun x hx => (hV x hx).2, fun x hx y hy hxy => by
    rw [← (hV x hx).1, ← (hV y hy).1, hxy]⟩

lemma Univ.lift_unique (h : Univ X P) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hFm : MapsTo F (ball 0 1) (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1, P (F z) = P (G z)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hFG : F a =
        G a) :
    EqOn F G (ball 0 1) := by
  obtain ⟨V, hV, haV, -, hinj⟩ := h.local_inj (hFm ha)
  have hn := isOpen_ball.mem_nhds ha
  refine (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd
      isOpen_ball)
    (convex_ball _ _).isPreconnected ha ?_
  have h1 := (hF.differentiableAt hn).continuousAt.eventually (hV.mem_nhds haV)
  have h2 := (hG.differentiableAt hn).continuousAt.eventually (hV.mem_nhds (hFG ▸ haV))
  filter_upwards [h1, h2, hn] with z h3 h4 h5 using hinj h3 h4 (he z h5)

/-- Deck transformations are isometries of the disk. -/
lemma Univ.deck (h : Univ X P) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1)
    (hab : P b = P a) :
    ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ MapsTo γ (ball 0 1) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, P (γ z) = P z) ∧ γ a = b ∧ InjOn γ (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, pd (γ x) (γ y) = pd x y := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h.lift P h.diff h.maps a ha b hb hab
  obtain ⟨σ, k1, k2, k3, k4⟩ := h.lift P h.diff h.maps b hb a ha hab.symm
  have hid : EqOn (fun z => σ (γ z)) (fun z => z) (ball 0 1) :=
    h.lift_unique (F := fun z => σ (γ z)) (G := fun z => z) (k1.comp h1 h2) differentiableOn_id
        (fun z hz => k2 (h2 hz))
      (fun z hz => by rw [k3 _ (h2 hz), h3 z hz]) ha (by simp only [h4, k4])
  refine ⟨γ, h1, h2, h3, h4, fun x hx y hy hxy => ?_, fun x hx y hy => le_antisymm (pd_le h1 h2 hx
      hy) ?_⟩
  · have a1 : σ (γ x) = x := hid hx
    have a2 : σ (γ y) = y := hid hy
    rw [← a1, ← a2, hxy]
  · have a1 : σ (γ x) = x := hid hx
    have a2 : σ (γ y) = y := hid hy
    have := pd_le k1 k2 (h2 hx) (h2 hy)
    rwa [a1, a2] at this

lemma Univ.surj (h : Univ X P) (hX : IsOpen X) (hc : IsPreconnected X) : ∀ x ∈ X,
    ∃ z ∈ ball (0 : ℂ) 1, P z = x := by
  -- a disk of `X` that meets the image is contained in it
  have key : ∀ x r, 0 < r → ball x r ⊆ X → (∃ z ∈ ball (0 : ℂ) 1, P z ∈ ball x r)
      → ball x r ⊆ P '' ball 0 1 := by
    rintro x r hr hb ⟨z, hz, hzr⟩ y hy
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hin : ∀ y ∈ ball x r, (y - x) / r ∈ ball (0 : ℂ) 1 := fun y hy => by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_lt_one hr, ← dist_eq_norm]
      exact hy
    have hback : ∀ y : ℂ, x + r * ((y - x) / r) = y := fun y => by field_simp; ring
    obtain ⟨F, -, h2, h3, -⟩ := h.lift (fun t => x + r * t) (by fun_prop) (fun t ht => hb (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
      have := mem_ball_zero_iff.1 ht; nlinarith)) _ (hin _ hzr) z hz (hback _).symm
    exact ⟨F ((y - x) / r), h2 (hin y hy), by rw [h3 _ (hin y hy), hback]⟩
  have hsub : X ⊆ P '' ball 0 1 := by
    refine hc.subset_of_closure_inter_subset (isOpen_iff.2 ?_) ⟨P 0, h.maps h00, 0, h00, rfl⟩ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨r, hr, hb⟩ := isOpen_iff.1 hX _ (h.maps hz)
      exact ⟨r, hr, key _ r hr hb ⟨z, hz, mem_ball_self hr⟩⟩
    · rintro x ⟨hx, hxX⟩
      obtain ⟨r, hr, hb⟩ := isOpen_iff.1 hX _ hxX
      obtain ⟨_, ⟨z, hz, rfl⟩, hzr⟩ := Metric.mem_closure_iff.1 hx r hr
      exact key x r hr hb ⟨z, hz, by rwa [mem_ball, dist_comm]⟩ (mem_ball_self hr)
  exact fun x hx => hsub hx

/-- The fiber over `v`. -/
def fib (P : ℂ → ℂ) (v : ℂ) : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ P w = v}

lemma Univ.fib_finite (h : Univ X P) (v : ℂ) {r : ℝ} (hr : r < 1) : (fib P v ∩ closedBall 0
    r).Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall
      (0 : ℂ) r)
    inter_subset_right
  have hx1 : x ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hx
  obtain ⟨V, hV, hxV, -, hinj⟩ := h.local_inj hx1
  have hf := accPt_iff_frequently.1 hacc
  have hPx : P x = v := by
    by_contra hne
    have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds hx1)).continuousAt.eventually_ne hne
    obtain ⟨y, ⟨-, hy⟩, hy'⟩ := (hf.and_eventually h1).exists
    exact hy' hy.1.2
  obtain ⟨y, ⟨hyx, hy⟩, hy'⟩ := (hf.and_eventually (hV.mem_nhds hxV)).exists
  exact hyx (hinj hy' hxV (by rw [hPx]; exact hy.1.2))

lemma Univ.fib_countable (h : Univ X P) (v : ℂ) : (fib P v).Countable := by
  refine (countable_iUnion fun n : ℕ => (h.fib_finite v (r := 1 - 1 / ((n : ℝ) + 1)) (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)).countable).mono fun w hw => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hw.1))
  exact mem_iUnion.2 ⟨n, hw, mem_closedBall_zero_iff.2 (by linarith)⟩

/-- A fundamental domain, cut into countably many pieces. -/
lemma Univ.exists_pieces (h : Univ X P) (hs : ∀ x ∈ X, ∃ z ∈ ball (0 : ℂ) 1, P z = x) :
    ∃ S : ℕ → Set ℂ, (∀ n, MeasurableSet (S n)) ∧ (∀ n, S n ⊆ ball 0 1) ∧ (∀ n, InjOn P (S n)) ∧
      (∀ m n, m ≠ n → Disjoint (P '' S m) (P '' S n)) ∧ ⋃ n, P '' S n = X := by
  choose! V hVo hzV hVb hVi using fun a (ha : a ∈ ball (0 : ℂ) 1) => h.local_inj ha
  obtain ⟨T, hTb, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := ball (0 : ℂ) 1)
      (f := V)
    fun x hx => mem_nhdsWithin_of_mem_nhds ((hVo x hx).mem_nhds (hzV x hx))
  have hTn : T.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hT h00; simp [hne] at this
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTn
  have hfb : ∀ n, f n ∈ ball (0 : ℂ) 1 := fun n => hTb (hf ▸ mem_range_self n)
  set B : ℕ → Set ℂ := fun n => V (f n)
  have hBb : ∀ n, B n ⊆ ball 0 1 := fun n => hVb _ (hfb n)
  have hBi : ∀ n, InjOn P (B n) := fun n => hVi _ (hfb n)
  have hBm : ∀ n, MeasurableSet (P '' B n) := fun n => measurableSet_image_holo (hVo _ (hfb
      n)).measurableSet
    (fun z hz => h.diff.differentiableAt (isOpen_ball.mem_nhds (hBb n hz))) (hBi n)
  set D := disjointed fun n => P '' B n with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n => MeasurableSet.disjointed hBm n
  have hDs : ∀ n, D n ⊆ P '' B n := fun n => disjointed_subset _ n
  classical
  have hPm : Measurable ((ball (0 : ℂ) 1).piecewise P fun _ => 0) :=
    ContinuousOn.measurable_piecewise h.diff.continuousOn continuousOn_const measurableSet_ball
  have hSD : ∀ n, P '' (B n ∩ ((ball (0 : ℂ) 1).piecewise P fun _ => 0) ⁻¹' D n) = D n :=
      fun n => by
    ext x; constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      rwa [mem_preimage, piecewise_eq_of_mem _ _ _ (hBb n hz)] at hz'
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hDs n hx
      exact ⟨z, ⟨hz, by rwa [mem_preimage, piecewise_eq_of_mem _ _ _ (hBb n hz)]⟩, rfl⟩
  refine ⟨fun n => B n ∩ ((ball (0 : ℂ) 1).piecewise P fun _ => 0) ⁻¹' D n,
    fun n => (hVo _ (hfb n)).measurableSet.inter (hPm (hDm n)), fun n => inter_subset_left.trans
        (hBb n),
    fun n => (hBi n).mono inter_subset_left, fun m n hmn => ?_, ?_⟩
  · rw [hSD, hSD]; exact disjoint_disjointed _ hmn
  · simp only [hSD]
    rw [hD, iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => ?_) fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact h.maps (hBb n hz)
    · obtain ⟨z, hz, rfl⟩ := hs x hx
      have h1 := hT hz
      rw [hf] at h1
      simp only [mem_range, iUnion_exists, iUnion_iUnion_eq', mem_iUnion] at h1
      obtain ⟨n, hn⟩ := h1
      exact mem_iUnion.2 ⟨n, z, hn, rfl⟩

/-- The square of the density of the disk. -/
noncomputable def dsq (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((2 / (1 - ‖z‖ ^ 2)) ^ 2)

lemma measurable_dsq : Measurable dsq := by unfold dsq; fun_prop

/-- **Unfolding.** -/
theorem Univ.unfold (h : Univ X P) (hX : IsOpen X) (hs : ∀ x ∈ X, ∃ z ∈ ball (0 : ℂ) 1, P z = x)
    (h0 : P 0 = v)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) {H : ℂ → ℝ≥0∞}
    (hH : ∀ z ∈ ball (0 : ℂ) 1, H (P z) ≤ ∑' w : fib P v, k (pd w z)) :
    ∫⁻ x in X, H x * ENNReal.ofReal (lam X x ^ 2) ≤ ∫⁻ z in ball (0 : ℂ) 1, k ‖z‖ * dsq z := by
  obtain ⟨S, hSm, hSb, hSi, hSd, hSX⟩ := h.exists_pieces hs
  have : Countable (fib P v) := (h.fib_countable v).to_subtype
  have hdP : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ P z := fun z hz => h.diff.differentiableAt
      (isOpen_ball.mem_nhds hz)
  have hdeck : ∀ w : fib P v, ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ (ball 0 1) ∧ MapsTo γ (ball 0 1)
      (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, P (γ z) = P z) ∧ γ w = 0 ∧ InjOn γ (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, pd (γ x) (γ y) = pd x y := fun w =>
    h.deck w.property.1 h00 (by rw [h0, w.property.2])
  choose γ g1 g2 g3 g4 g5 g6 using hdeck
  have hdγ : ∀ w, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (γ w) z := fun w z hz =>
    (g1 w).differentiableAt (isOpen_ball.mem_nhds hz)
  -- the deck transformations preserve the metric
  have hiso : ∀ w, ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv (γ w) z‖ ^ 2) * dsq (γ w z) =
      dsq z := fun w z hz => by
    have e1 := h.lam_mul hX (g2 w hz)
    have e2 := h.lam_mul hX hz
    have h3 : HasDerivAt P (deriv P (γ w z) * deriv (γ w) z) z := by
      refine (HasDerivAt.comp (h₂ := P) z (hdP _ (g2 w hz)).hasDerivAt (hdγ w z
          hz).hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (g3 w y hy).symm
    rw [h3.deriv, norm_mul, ← g3 w z hz, ← mul_assoc, e1] at e2
    rw [dsq, dsq, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_comm ‖_‖, e2]
  have hpdm : ∀ w : ℂ, Measurable fun z => k (pd w z) := fun w => hk.comp (by unfold pd; fun_prop)
  calc ∫⁻ x in X, H x * ENNReal.ofReal (lam X x ^ 2)
      = ∑' n, ∫⁻ x in P '' S n, H x * ENNReal.ofReal (lam X x ^ 2) := by
        rw [← lintegral_iUnion (fun n => measurableSet_image_holo (hSm n) (fun z hz => hdP z (hSb
            n hz)) (hSi n))
          (fun m n hmn => hSd m n hmn), hSX]
    _ = ∑' n, ∫⁻ z in S n, H (P z) * dsq z := by
        congr 1; ext n
        rw [lintegral_image_holo (hSm n) (fun z hz => hdP z (hSb n hz)) (hSi n)]
        refine setLIntegral_congr_fun (hSm n) fun z hz => ?_
        have e1 := h.lam_mul hX (hSb n hz)
        simp only [dsq]
        rw [← e1, mul_pow, ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ ∑' n, ∫⁻ z in S n, ∑' w : fib P v, k (pd w z) * dsq z := by
        refine _root_.tsum_le_tsum fun n => setLIntegral_mono' (hSm n) fun z hz => ?_
        rw [ENNReal.tsum_mul_right]
        gcongr
        exact hH z (hSb n hz)
    _ = ∑' n, ∑' w : fib P v, ∫⁻ z in γ w '' S n, k ‖z‖ * dsq z := by
        congr 1; ext n
        rw [lintegral_tsum (f := fun (w : fib P v) z => k (pd w z) * dsq z) fun w => ((hpdm w).mul
            measurable_dsq).aemeasurable]
        congr 1; ext w
        rw [lintegral_image_holo (hSm n) (fun z hz => hdγ w z (hSb n hz)) ((g5 w).mono (hSb n))]
        refine setLIntegral_congr_fun (hSm n) fun z hz => ?_
        have hzb := hSb n hz
        have e1 := g6 w w w.property.1 z hzb
        rw [g4, pd_zero] at e1
        rw [e1, ← hiso w z hzb]; ring
    _ = ∑' q : ℕ × fib P v, ∫⁻ z in γ q.2 '' S q.1, k ‖z‖ * dsq z := (_root_.tsum_prod
        (f := fun n (w : fib P v) => ∫⁻ z in γ w '' S n, k ‖z‖ * dsq z)).symm
    _ = ∫⁻ z in ⋃ q : ℕ × fib P v, γ q.2 '' S q.1, k ‖z‖ * dsq z := by
        rw [lintegral_iUnion]
        · exact fun q => measurableSet_image_holo (hSm _) (fun z hz => hdγ _ z (hSb _ hz))
            ((g5 _).mono (hSb _))
        · rintro ⟨n, w⟩ ⟨m, w'⟩ hne
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', heq⟩
          simp only at hz hz' heq
          have hzb := hSb _ hz
          have hzb' := hSb _ hz'
          have hP : P z' = P z := by rw [← g3 w' z' hzb', heq, g3 w z hzb]
          have hnm : n = m := by
            by_contra hnm
            exact Set.disjoint_left.1 (hSd n m hnm) ⟨z, hz, rfl⟩ ⟨z', hz', hP⟩
          subst hnm
          have hzz : z' = z := hSi n hz' hz hP
          subst hzz
          have h5 := h.lift_unique (g1 w') (g1 w) (g2 w') (fun y hy => by rw [g3 w' y hy,
              g3 w y hy]) hzb heq
          have h6 : γ w' w = 0 := by rw [h5 w.property.1, g4]
          have h7 : (w : ℂ) = w' := g5 w' w.property.1 w'.property.1 (by rw [h6, g4])
          exact hne (by rw [Subtype.ext h7])
    _ ≤ _ := lintegral_mono_set (iUnion_subset fun q => by
        rintro _ ⟨z, hz, rfl⟩; exact g2 _ (hSb _ hz))

/-- `ω ≤ σ`: the pointwise comparison in the universal covering of `X`. -/
theorem Univ.log_ratio_le (h : Univ X P) (hX : IsOpen X) (hΩ : ∀ y ∈ X \ {v}, ∃ f, Univ (X \ {v})
    f ∧ f 0 = y)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzv : P z ≠ v) :
    ENNReal.ofReal (Real.log (lam (X \ {v}) (P z) / lam X (P z))) ≤
      ∑' w : fib P v, ENNReal.ofReal (Real.log (kk (pd w z))) := by
  classical
  have hΩo : IsOpen (X \ {v}) := hX.sdiff isClosed_singleton
  have hz1 := mem_ball_zero_iff.1 hz
  rw [tsum_subtype (fib P v) fun w => ENNReal.ofReal (Real.log (kk (pd w z)))]
  set T := ∑' w, (fib P v).indicator (fun w => ENNReal.ofReal (Real.log (kk (pd w z)))) w with hT
  by_cases hTt : T = ⊤
  · rw [hTt]; exact le_top
  have hNpos : 0 < lam (X \ {v}) (P z) := by
    obtain ⟨f, hf, hf0⟩ := hΩ (P z) ⟨h.maps hz, hzv⟩
    have := (hf.lam_cont hΩo h00).2; rwa [hf0] at this
  have hd := norm_pos_iff.2 (h.deriv_ne z hz)
  set L : ℝ → ℝ := fun r => Real.log (lam (X \ {v}) (P z) * ‖deriv P z‖ * ((r ^ 2 - ‖z‖ ^ 2)
      / (2 * r))) with hL
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hL1 : L 1 = Real.log (lam (X \ {v}) (P z) / lam X (P z)) := by
    have e := h.lam_mul hX hz
    have hlX : lam X (P z) = 2 / (1 - ‖z‖ ^ 2) / ‖deriv P z‖ := by rw [eq_div_iff hd.ne']; exact e
    simp only [hL]; rw [hlX]; congr 1; field_simp
  have hLc : ContinuousAt L 1 := by
    refine ContinuousAt.log ?_ (by simp only [one_pow, mul_one]; positivity)
    have c1 : ContinuousAt (fun r : ℝ => r ^ 2 - ‖z‖ ^ 2) 1 := by fun_prop
    have c2 : ContinuousAt (fun r : ℝ => 2 * r) 1 := by fun_prop
    exact continuousAt_const.mul (c1.div c2 (mul_ne_zero two_ne_zero one_ne_zero))
  rw [← hL1, ← ENNReal.ofReal_toReal hTt]
  refine ENNReal.ofReal_le_ofReal ?_
  have hLt : Tendsto L (𝓝[<] 1) (𝓝 (L 1)) := hLc.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_frequently hLt ?_
  -- good radii
  have hdense : Dense (((fun w : ℂ => ‖w‖) '' fib P v)ᶜ : Set ℝ) := ((h.fib_countable v).image
      _).dense_compl ℝ
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨l, hl, hlU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hU
  have hl1 : l < 1 := hl
  obtain ⟨r, hrg, hr⟩ := hdense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (max_lt hl1 hz1 : max l
      ‖z‖ < 1))
  have hr : max l ‖z‖ < r ∧ r < 1 := hr
  refine ⟨r, hlU ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩, ?_⟩
  have hzr : ‖z‖ < r := (le_max_right _ _).trans_lt hr.1
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  set S := (h.fib_finite v hr.2).toFinset with hS
  have hSmem : ∀ w, w ∈ S ↔ (w ∈ ball (0 : ℂ) 1 ∧ P w = v) ∧ ‖w‖ ≤ r := fun w => by
    rw [hS, Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]; rfl
  have hSr : ∀ w ∈ S, ‖w‖ < r := fun w hw => by
    obtain ⟨h1, h2⟩ := (hSmem w).1 hw
    exact lt_of_le_of_ne h2 fun h => hrg ⟨w, h1, h⟩
  have hdiv : ∀ w : ℂ, ‖w‖ < r → ‖w / r‖ < 1 := fun w hw => by rwa [norm_div, hrn, div_lt_one hr0]
  have hmul : ∀ u : ℂ, (r : ℂ) * (u / r) = u := fun u => by field_simp
  have hzS : z ∉ S := fun hzS => hzv ((hSmem z).1 hzS).1.2
  set U' : Set ℂ := (fun u : ℂ => (r : ℂ) * u) ⁻¹' ball 0 1 with hU'
  have hcm := compare_finite (Ω := X \ {v}) hΩo hΩ (U := U') (isOpen_ball.preimage (by fun_prop))
      (fun u hu => by
      rw [hU', mem_preimage, mem_ball_zero_iff, norm_mul, hrn]
      have := mem_closedBall_zero_iff.1 hu; nlinarith) (f₀ := fun u => P (r * u))
    (h.diff.comp (by fun_prop) fun u hu => hu) (fun u hu => by
      have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
      have h2 := HasDerivAt.comp (h₂ := P) u h1 ((hasDerivAt_id' u).const_mul (r : ℂ))
      rw [Function.comp_def] at h2
      rw [h2.deriv]; exact mul_ne_zero (h.deriv_ne _ hu) (by simpa using hrc))
    (W := S.image fun w => w / r) (fun u hu => by
      have hu1 := mem_closedBall_zero_iff.1 hu
      have hrb : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_mul, hrn]; nlinarith
      have hrb' : ‖(r : ℂ) * u‖ ≤ r := by rw [norm_mul, hrn]; nlinarith
      constructor
      · rintro ⟨-, h1⟩ h2
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h2
        rw [hmul] at h1; exact h1 ((hSmem w).1 hw).1.2
      · intro h1
        refine ⟨h.maps hrb, fun h2 => h1 (Finset.mem_image.2 ⟨r * u, (hSmem _).2 ⟨⟨hrb, h2⟩,
            hrb'⟩, ?_⟩)⟩
        field_simp) (fun u hu => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu; exact hdiv w (hSr w hw)) (hdiv z hzr)
          (fun hu => by
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.1 hu
      have : w = z := by have := congrArg (fun u => (r : ℂ) * u) hwz; simpa only [hmul] using this
      exact hzS (this ▸ hw))
  have hder : deriv (fun u => P (r * u)) (z / r) = deriv P z * r := by
    have h1 : HasDerivAt P (deriv P z) (r * (z / r)) := by
      rw [hmul]; exact (h.diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := HasDerivAt.comp (h₂ := P) (z / r) h1 ((hasDerivAt_id' (z / (r : ℂ))).const_mul (r :
        ℂ))
    rw [Function.comp_def] at h2
    rw [h2.deriv, mul_one]
  rw [quo, Finset.prod_image fun a _ b _ hab => by
    have := congrArg (fun u => (r : ℂ) * u) hab; simpa only [hmul] using this] at hcm
  simp only [hder, hmul] at hcm
  have hk1 : ∀ w ∈ S, 1 ≤ kk (pd (w / r) (z / r)) ∧ kk (pd (w / r) (z / r)) ≤ kk (pd w z) :=
      fun w hw => by
    have hwr := hdiv w (hSr w hw)
    have hzr' := hdiv z hzr
    have hwz : z ≠ w := fun h => hzS (h ▸ hw)
    have hne : z / r ≠ w / r := fun h => hwz (by
      have := congrArg (fun u => (r : ℂ) * u) h; simpa only [hmul] using this)
    refine ⟨one_le_kk (pd_pos hwr hzr' hne) (pd_lt_one hwr hzr'), ?_⟩
    refine kk_anti (pd_pos ((hSr w hw).trans hr.2) hz1 hwz) ?_ (pd_lt_one hwr hzr')
    have := pd_le (F := fun u => (r : ℂ) * u) (by fun_prop) (fun u hu => by
      rw [mem_ball_zero_iff, norm_mul, hrn]; have := mem_ball_zero_iff.1 hu; nlinarith
          [norm_nonneg u])
      (mem_ball_zero_iff.2 hwr) (mem_ball_zero_iff.2 hzr')
    simpa only [hmul] using this
  have hprod : 0 < ∏ w ∈ S, kk (pd (w / r) (z / r)) := Finset.prod_pos fun w hw =>
      one_pos.trans_le (hk1 w hw).1
  rw [div_le_one hprod] at hcm
  have hle : lam (X \ {v}) (P z) * ‖deriv P z‖ * ((r ^ 2 - ‖z‖ ^ 2) / (2 * r)) ≤ ∏ w ∈ S,
      kk (pd w z) := by
    refine le_trans (le_of_eq ?_) (hcm.trans (Finset.prod_le_prod₀ (fun w hw => zero_le_one.trans
        (hk1 w hw).1)
      fun w hw => (hk1 w hw).2))
    rw [norm_mul, norm_div, hrn]; field_simp
  have hpos : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hk2 : ∀ w ∈ S, 1 ≤ kk (pd w z) := fun w hw => (hk1 w hw).1.trans (hk1 w hw).2
  calc L r ≤ Real.log (∏ w ∈ S, kk (pd w z)) := Real.log_le_log (by positivity) hle
    _ = ∑ w ∈ S, Real.log (kk (pd w z)) := Real.log_prod fun w hw => (one_pos.trans_le (hk2 w
        hw)).ne'
    _ ≤ T.toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hTt, ENNReal.ofReal_sum_of_nonneg fun w hw =>
          Real.log_nonneg (hk2 w hw)]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w hw => ?_)) (_root_.sum_le_tsum S)
      rw [indicator_of_mem]; exact ((hSmem w).1 hw).1

end PartO

section PartQ

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

/-! ## 18. Lemma 3.1 -/

/-- The distance of the metric `λ_X |dz|`: the infimum of the lengths of the `C¹` paths in `X`
from `z` to `v`. -/
noncomputable def hypDist (X : Set ℂ) (z v : ℂ) : ℝ :=
  sInf {ℓ | ∃ γ γ' : ℝ → ℂ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t) ∧
    ContinuousOn γ' (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = z ∧ γ 1 = v ∧
    ℓ = ∫ t in (0 : ℝ)..1, lam X (γ t) * ‖γ' t‖}

/-- `tanh (D / 2)`. -/
noncomputable def th (D : ℝ) : ℝ := (Real.exp D - 1) / (Real.exp D + 1)

lemma th_bounds {D : ℝ} (hD : 1 ≤ D) : 2 / 5 ≤ th D ∧ th D < 1 ∧ 1 - th D ^ 2 ≤ 4 * Real.exp (-D)
    := by
  have h1 : 2.7 ≤ Real.exp D := by
    have := Real.exp_le_exp.2 hD; have := Real.exp_one_gt_d9; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [th, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [th, div_lt_one (by linarith)]; linarith
  · have h2 : 1 - th D ^ 2 = 4 * Real.exp D / (Real.exp D + 1) ^ 2 := by
      have : Real.exp D + 1 ≠ 0 := by linarith
      rw [th]; field_simp; ring
    rw [h2, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma log_lt_of_lt_th {D x : ℝ} (h0 : 0 ≤ x) (hx : x < th D) : Real.log ((1 + x) / (1 - x)) < D :=
    by
  have h2 := Real.exp_pos D
  have h1 : x < 1 := hx.trans (by rw [th, div_lt_one (by linarith)]; linarith)
  rw [th, lt_div_iff₀ (by linarith)] at hx
  rw [Real.log_lt_iff_lt_exp (div_pos (by linarith) (by linarith)), div_lt_iff₀ (by linarith)]
  linarith
/-- The distance in `X` is at most the distance in the disk. -/
lemma hypDist_le {X : Set ℂ} {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 1)) (hm : MapsTo P
    (ball 0 1) X) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    hypDist X (P z) (P w) ≤ Real.log ((1 + pd w z) / (1 - pd w z)) := by
  have hw1 := mem_ball_zero_iff.1 hw
  have hz1 := mem_ball_zero_iff.1 hz
  have hw2 : ‖-w‖ < 1 := by simpa using hw1
  set ζ := mob (-w) z with hζ
  have hζ1 : ‖ζ‖ < 1 := norm_mob_lt hw2 hz1
  rw [pd_eq, ← hζ]
  set x := ‖ζ‖ with hxd
  have hx0 : 0 ≤ x := norm_nonneg _
  set Q : ℂ → ℂ := fun u => P (mob w u) with hQ
  have hQd : DifferentiableOn ℂ Q (ball 0 1) := hP.comp (differentiableOn_mob hw1) (mapsTo_mob hw1)
  have hQm : MapsTo Q (ball 0 1) X := hm.comp (mapsTo_mob hw1)
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * ζ ∈ ball (0 : ℂ) 1 ∧ ‖((1 - t : ℝ) : ℂ)
      * ζ‖ = (1 - t) * x := fun t ht => by
    have : ‖((1 - t : ℝ) : ℂ) * ζ‖ = (1 - t) * x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    refine ⟨?_, this⟩
    rw [mem_ball_zero_iff, this]; nlinarith [ht.1, ht.2]
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - ((1 - t) * x) ^ 2 := fun t ht => by
    have h1 : (1 - t) * x < 1 := by rw [← (hin t ht).2]; exact mem_ball_zero_iff.1 (hin t ht).1
    have h2 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx0
    nlinarith
  set γ : ℝ → ℂ := fun t => Q (((1 - t : ℝ) : ℂ) * ζ) with hγ
  set γ' : ℝ → ℂ := fun t => deriv Q (((1 - t : ℝ) : ℂ) * ζ) * -ζ with hγ'
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * ζ) (-ζ) t := by
      have := (((hasDerivAt_id' t).const_sub 1).ofReal_comp).mul_const ζ
      simpa using this
    have h2 := (hQd.differentiableAt (isOpen_ball.mem_nhds (hin t ht).1)).hasDerivAt
    have h3 := h2.scomp t h1
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    simp [hγ', mul_comm]
  have hγc : ContinuousOn γ' (Icc 0 1) := by
    refine ContinuousOn.mul (ContinuousOn.comp (t := ball (0 : ℂ) 1) (hQd.deriv
        isOpen_ball).continuousOn (by fun_prop)
      fun t ht => (hin t ht).1) continuousOn_const
  have hmain : hypDist X (P z) (P w) ≤ ∫ t in (0 : ℝ)..1, lam X (γ t) * ‖γ' t‖ := by
    unfold hypDist
    refine csInf_le ⟨0, ?_⟩ ⟨γ, γ', hγd, hγc, fun t ht => hQm (hin t ht).1, ?_, ?_, rfl⟩
    · rintro _ ⟨γ, γ', -, -, -, -, -, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ => mul_nonneg (lam_nonneg _ _)
          (norm_nonneg _)
    · simp only [hγ, hQ, sub_zero, Complex.ofReal_one, one_mul]
      rw [hζ, mob_neg_mob hw1 hz1]
    · simp [hγ, hQ, mob_zero]
  refine hmain.trans ?_
  clear_value x
  · by_cases hi : IntervalIntegrable (fun t => lam X (γ t) * ‖γ' t‖) volume 0 1
    swap
    · rw [intervalIntegral.integral_undef hi]
      exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    have hcont : ContinuousOn (fun t : ℝ => 2 * x / (1 - ((1 - t) * x) ^ 2)) (Icc 0 1) := by
      have c1 : ContinuousOn (fun t : ℝ => 1 - ((1 - t) * x) ^ 2) (Icc 0 1) := by fun_prop
      exact continuousOn_const.div c1 fun t ht => (hden t ht).ne'
    have hle := intervalIntegral.integral_mono_on zero_le_one hi
      (hcont.intervalIntegrable_of_Icc zero_le_one) fun t ht => by
        have h1 := lam_mul_le hQd hQm (hin t ht).1
        rw [(hin t ht).2] at h1
        calc lam X (γ t) * ‖γ' t‖ = lam X (Q (((1 - t : ℝ) : ℂ) * ζ)) * ‖deriv Q (((1 - t : ℝ)
            : ℂ) * ζ)‖ * x := by
              simp only [hγ, hγ', norm_mul, norm_neg]; rw [← hxd]; ring
          _ ≤ 2 / (1 - ((1 - t) * x) ^ 2) * x := by gcongr
          _ = _ := by ring
    refine hle.trans (le_of_eq ?_)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Real.log (1 - (1 - t) * x)
        - Real.log (1 + (1 - t) * x))
        (2 * x / (1 - ((1 - t) * x) ^ 2)) t := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 := hden t ht
      have h2 : 0 ≤ (1 - t) * x := mul_nonneg (by linarith [ht.2]) hx0
      have h3 : 0 < 1 - (1 - t) * x := by nlinarith
      have h4 : 0 < 1 + (1 - t) * x := by linarith
      have h5 : HasDerivAt (fun t : ℝ => (1 - t) * x) (-x) t := by
        have := ((hasDerivAt_id' t).const_sub 1).mul_const x; simpa using this
      refine (((h5.const_sub 1).log h3.ne').sub ((h5.const_add 1).log h4.ne')).congr_deriv ?_
      have h6 : 1 - ((1 - t) * x) ^ 2 = (1 - (1 - t) * x) * (1 + (1 - t) * x) := by ring
      rw [h6]
      clear h5 h6 h1
      generalize (1 - t) * x = a at *
      have h7 := h3.ne'
      have h8 := h4.ne'
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact hcont.integrableOn_Icc)]
    rw [Real.log_div (by linarith) (by linarith)]
    simp

/-- The radial integral `∫_D^∞ 2 π sinh l k(l) dl` of Lemma 3.1, in the disk. -/
lemma radial_integral {τ : ℝ} (h0 : 2 / 5 ≤ τ) (h1 : τ < 1) :
    ∫⁻ z in ball (0 : ℂ) 1, (if τ ≤ ‖z‖ then ENNReal.ofReal (Real.log (kk ‖z‖)) else 0) * dsq z ≤
      ENNReal.ofReal (13 * π * (1 - τ ^ 2)) := by
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, (if τ ≤ ‖z‖ then ENNReal.ofReal (Real.log (kk ‖z‖)) else 0)
      * dsq z ≤
      ((ball (0 : ℂ) τ)ᶜ).indicator (fun _ => ENNReal.ofReal 13) z := fun z hz => by
    by_cases hτ : τ ≤ ‖z‖
    · rw [ite_eq_left hτ, indicator_of_mem (by simpa using hτ), dsq]
      have hz1 := mem_ball_zero_iff.1 hz
      set δ := ‖z‖
      have hδ : 2 / 5 ≤ δ := h0.trans hτ
      have hδ0 : 0 < δ := by linarith
      have hy : -Real.log δ ≤ 1 := by
        rw [neg_le, ← Real.log_exp (-1)]
        refine Real.log_le_log (Real.exp_pos _) (le_trans ?_ hδ)
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.exp_one_gt_d9; norm_num at *; linarith
      have hk := log_kk_le hδ0 hz1 hy
      have hk0 := Real.log_nonneg (one_le_kk hδ0 hz1)
      rw [← ENNReal.ofReal_mul hk0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy2 : -Real.log δ ≤ (1 - δ) / δ := by
        have := Real.one_sub_inv_le_log_of_pos hδ0
        rw [sub_div, div_self hδ0.ne', one_div]; linarith
      have hy0 := (neg_log_pos hδ0 hz1).le
      have h2 : 0 < 1 - δ ^ 2 := by nlinarith
      calc Real.log (kk δ) * (2 / (1 - δ ^ 2)) ^ 2 ≤ ((1 - δ) / δ) ^ 2 * (2 / (1 - δ ^ 2)) ^ 2 := by
            gcongr; exact hk.trans (by gcongr)
        _ = 4 / (δ * (1 + δ)) ^ 2 := by
            have h3 : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
            have h4 : 1 - δ ≠ 0 := by linarith
            rw [h3]; field_simp; norm_num
        _ ≤ 13 := by
            rw [div_le_iff₀ (by positivity)]
            have h5 : 14 / 25 ≤ δ * (1 + δ) := by nlinarith
            nlinarith
    · rw [ite_eq_right hτ, zero_mul]; exact zero_le
  refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
  rw [setLIntegral_indicator measurableSet_ball.compl, setLIntegral_const]
  have hset : (ball (0 : ℂ) τ)ᶜ ∩ ball 0 1 = ball 0 1 \ ball 0 τ := by ext; simp [and_comm]
  rw [hset, measure_sdiff (ball_subset_ball h1.le) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne,
    Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by
        positivity),
    ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [NNReal.coe_real_pi]; ring

/-- The core of Lemma 3.1, with the distance measured in the universal covering. -/
theorem lemma_3_1_core (hU : Uniformization) (E : Finset ℂ) (hE : (E : Set ℂ).Nontrivial) {v : ℂ}
    (hv : v ∉ E) {τ : ℝ}
    (h0 : 2 / 5 ≤ τ) (h1 : τ < 1) {S : Set ℂ} (hSE : S ⊆ (E : Set ℂ)ᶜ)
    (hS : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) (E : Set ℂ)ᶜ →
      ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, f w = v → f z ∈ S → τ ≤ pd w z) :
    ∫⁻ z in S, ENNReal.ofReal (Real.log (lam (insert v (E : Set ℂ))ᶜ z / lam (E : Set ℂ)ᶜ z)) *
      ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) ≤ ENNReal.ofReal (13 * π * (1 - τ ^ 2)) := by
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  set X := (E : Set ℂ)ᶜ with hX
  have hXo : IsOpen X := hEf.isClosed.isOpen_compl
  have hvX : v ∈ X := by simpa [hX] using hv
  have hΩ : (insert v (E : Set ℂ))ᶜ = X \ {v} := by ext; simp [hX, and_comm]
  obtain ⟨e, he⟩ := hE.nonempty
  obtain ⟨pe, hpe⟩ := hU.chart E hEf hE e he
  obtain ⟨P, hP, hP0⟩ := hpe.exists_univ (isPathConnected_compl hEf) (v := v) (by simpa using hv)
  have hs := hP.surj hXo (isPathConnected_compl hEf).isConnected.isPreconnected
  have hΩu : ∀ y ∈ X \ {v}, ∃ f, Univ (X \ {v}) f ∧ f 0 = y := fun y hy => by
    have hE'f := hEf.insert v
    obtain ⟨pe', hpe'⟩ := hU.chart (insert v (E : Set ℂ)) hE'f (hE.mono (subset_insert _ _))
        e (mem_insert_of_mem _ he)
    rw [← hΩ] at hy ⊢
    exact hpe'.exists_univ (isPathConnected_compl hE'f) hy
  rw [hΩ]
  classical
  -- a measurable set containing `S`
  set O : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ ∃ w ∈ fib P v, pd w z < τ} with hO
  have hOo : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, w, hw, hwz⟩
    have hc := continuousAt_pd (mem_ball_zero_iff.1 hw.1) (mem_ball_zero_iff.1 hz).le
    filter_upwards [isOpen_ball.mem_nhds hz, hc.eventually_lt_const hwz] with y h1 h2 using ⟨h1,
        w, hw, h2⟩
  have hPO : IsOpen (P '' O) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have ha := (hP.diff.analyticAt (isOpen_ball.mem_nhds hz.1)).hasStrictDerivAt
    rw [← ha.map_nhds_eq (hP.deriv_ne z hz.1)]
    exact image_mem_map (hOo.mem_nhds hz)
  set A := X \ P '' O with hA
  have hAm : MeasurableSet A := hXo.measurableSet.diff hPO.measurableSet
  have hSA : S ⊆ A := fun x hx => ⟨hSE hx, by
    rintro ⟨z, ⟨hz, w, hw, hwz⟩, rfl⟩
    exact absurd (hS P hP.diff hP.maps w hw.1 z hz hw.2 hx) (not_le.2 hwz)⟩
  refine (lintegral_mono_set hSA).trans ?_
  set k : ℝ → ℝ≥0∞ := fun δ => if τ ≤ δ then ENNReal.ofReal (Real.log (kk δ)) else 0 with hk
  have hkm : Measurable k := by
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    unfold kk; fun_prop
  set H : ℂ → ℝ≥0∞ := A.indicator fun x => ENNReal.ofReal (Real.log (lam (X \ {v}) x / lam X x))
      with hH
  have hun := hP.unfold hXo hs hP0 hkm (H := H) fun z hz => by
    by_cases hzA : P z ∈ A
    · rw [hH, indicator_of_mem hzA]
      have hzO : ∀ w ∈ fib P v, τ ≤ pd w z := fun w hw => by
        by_contra hlt
        exact hzA.2 ⟨z, ⟨hz, w, hw, not_le.1 hlt⟩, rfl⟩
      have hzv : P z ≠ v := fun h => by
        have := hzO z ⟨hz, h⟩
        rw [pd, sub_self, norm_zero, zero_div] at this; linarith
      refine (hP.log_ratio_le hXo hΩu hz hzv).trans (le_of_eq ?_)
      congr 1; ext w
      rw [hk]; simp only
      rw [ite_eq_left (hzO w w.property)]
    · rw [hH, indicator_of_notMem hzA]; exact zero_le
  refine le_trans (le_of_eq ?_) (hun.trans (radial_integral h0 h1))
  have h3 : ∀ x, H x * ENNReal.ofReal (lam X x ^ 2) = A.indicator (fun x =>
      ENNReal.ofReal (Real.log (lam (X \ {v}) x / lam X x)) * ENNReal.ofReal (lam X x ^ 2)) x :=
          fun x => by
    by_cases hx : x ∈ A
    · rw [hH, indicator_of_mem hx, indicator_of_mem hx]
    · rw [hH, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [lintegral_congr h3, setLIntegral_indicator hAm, inter_eq_left.2 sdiff_subset]

/-- **Lemma 3.1.** The constant is absolute: independent of `E`, `#E`, `v` and `D`. The integrand
is nonnegative, so
the integral is a Lebesgue integral with values in `[0, ∞]`; `lam (insert v E)ᶜ` is `λ_{X \ {v}}`.
The proof replaces
the comparison of Laplacians by a comparison of sums over four points, the exhaustion of a
discrete set by finite
sets by an exhaustion of the disk, and computes the last integral in the disk. -/
theorem lemma_3_1 (hU : Uniformization) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ E : Finset ℂ, (E : Set ℂ).Nontrivial → ∀ v ∉ E, ∀ D : ℝ, 1 ≤ D →
      ∫⁻ z in {z | z ∈ (E : Set ℂ)ᶜ ∧ D ≤ hypDist (E : Set ℂ)ᶜ z v},
        ENNReal.ofReal (Real.log (lam (insert v (E : Set ℂ))ᶜ z / lam (E : Set ℂ)ᶜ z)
            * lam (E : Set ℂ)ᶜ z ^ 2) ≤
      ENNReal.ofReal (C₃ * Real.exp (-D)) := by
  refine ⟨52 * π, by positivity, fun E hE v hv D hD => ?_⟩
  obtain ⟨h0, h1, h2⟩ := th_bounds hD
  have h3 := lemma_3_1_core hU E hE hv h0 h1 (S := {z | z ∈ (E : Set ℂ)ᶜ ∧ D ≤ hypDist (E : Set
      ℂ)ᶜ z v}) (fun z hz => hz.1)
    fun f hf hm w hw z hz hfw hfz => by
      by_contra hlt
      have h4 := hypDist_le hf hm hw hz
      rw [hfw] at h4
      exact absurd (hfz.2.trans h4) (not_le.2 (log_lt_of_lt_th (pd_nonneg _ _) (not_le.1 hlt)))
  have h5 : ENNReal.ofReal (13 * π * (1 - th D ^ 2)) ≤ ENNReal.ofReal (52 * π * Real.exp (-D)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.pi_pos; nlinarith
  refine le_trans (le_of_eq ?_) (h3.trans h5)
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul' (sq_nonneg _)]

end PartQ

section PartR

open Set Filter Topology Metric MeasureTheory
open scoped Real ComplexConjugate ENNReal

variable {E E' : Set ℂ} {e : ℂ} {p q : ℂ → ℂ}

/-! ## 19. Proposition 3.2 and Lemma 3.3 -/

/-- `v` is not in the `a`-part of the cusps of `ℂ \ E` at the points of `S`. -/
def UnseenAt (E S : Set ℂ) (v : ℂ) (a : ℝ) : Prop :=
  ∀ e ∈ S, ∀ p, CuspChart E e p → ∀ t ∈ ball (0 : ℂ) a, p t ≠ v

/-- `v_n` is **unseen** from `S_n ⊆ E_n`: for every `a < 1`, eventually `v_n ∉ π_e(D(0, a))` for
all `e ∈ S_n`. (Every
chart is allowed; they differ by rotations of the disk.) -/
def Unseen (E S : ℕ → Set ℂ) (v : ℕ → ℂ) : Prop := ∀ a < 1, ∀ᶠ n in atTop, UnseenAt (E n) (S n)
    (v n) a

lemma UnseenAt.mono {E S : Set ℂ} {v : ℂ} {a b : ℝ} (h : UnseenAt E S v b) (hab : a ≤ b)
    : UnseenAt E S v a :=
  fun e he p hp t ht => h e he p hp t (ball_subset_ball hab ht)

/-- If `v` is not seen in the `a`-part of the cusp, its cost is at most `log (1 / a)`. -/
lemma cost_le_of_unseen (hU : Uniformization) (hE : E.Finite) (hEn : E.Nontrivial) (he : e ∈ E)
    {v : ℂ} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hv : UnseenAt E {e} v a) : cost E (insert v E) e ≤ Real.log (1 /
        a) := by
  obtain ⟨p, h⟩ := hU.chart E hE hEn e he
  have he' : e ∈ insert v E := mem_insert_of_mem _ he
  obtain ⟨q, h'⟩ := hU.chart (insert v E) (hE.insert v) (hEn.mono (subset_insert _ _)) e he'
  have hm : ∀ t ∈ ball (0 : ℂ) 1, (a : ℂ) * t ∈ ball (0 : ℂ) a := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have := mem_ball_zero_iff.1 ht; nlinarith
  have hsub : ball (0 : ℂ) a ⊆ ball 0 1 := ball_subset_ball ha1.le
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  obtain ⟨F, -, -, -, -, -, -, h7, h8⟩ := h'.compare he' (f := fun t => p (a * t))
    (h.diff.comp (by fun_prop) fun t ht => hsub (hm t ht)) (by simp [h.zero]) fun t ht ht0 => by
      rintro (h1 | h1)
      · exact hv e rfl p h _ (hm t ht) h1
      · exact h.maps _ (hsub (hm t ht)) (mul_ne_zero hac ht0) h1
  have hd : deriv (fun t => p (a * t)) 0 = deriv p 0 * a := by
    have h1 : HasDerivAt p (deriv p 0) ((a : ℂ) * 0) := by rw [mul_zero]; exact h.hasDerivAt
    have h2 := HasDerivAt.comp (h₂ := p) 0 h1 ((hasDerivAt_id' (0 : ℂ)).const_mul (a : ℂ))
    rw [Function.comp_def] at h2
    rw [h2.deriv, mul_one]
  rw [hd] at h8
  have h9 := congrArg norm h8
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h9
  have p1 := norm_pos_iff.2 h.deriv_ne
  have p2 := norm_pos_iff.2 h'.deriv_ne
  rw [cost, h.rad_eq he, h'.rad_eq he']
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_div_iff₀ p2 ha0, h9, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) h7

lemma pd_far {α : ℝ} (h0 : 0 ≤ α) {x y : ℂ} (hx : α ≤ ‖x‖) (hx1 : ‖x‖ < 1) (hy : ‖y‖ < 1 / 8) :
    1 - pd x y ^ 2 ≤ 2 * (1 - α ^ 2) := by
  have h1 := one_sub_mob (a := -x) (z := y) (by simpa using hx1) (by linarith)
  rw [← pd_eq, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg] at h1
  have h2 : 7 / 8 ≤ ‖1 - conj x * y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj x * y)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg x, norm_nonneg y]
  rw [h1, div_le_iff₀ (by positivity)]
  have h3 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h4 : 1 - ‖x‖ ^ 2 ≤ 1 - α ^ 2 := by nlinarith
  have h5 : 1 / 2 ≤ ‖1 - conj x * y‖ ^ 2 := by nlinarith
  calc (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) ≤ (1 - α ^ 2) * 1 := by
        gcongr <;> nlinarith [norm_nonneg y]
    _ ≤ 2 * (1 - α ^ 2) * ‖1 - conj x * y‖ ^ 2 := by nlinarith

/-- **Proposition 3.2, quantitative form.** The number `a` depends on `η` only: not on `E`, `S`,
`#S` or `v`. -/
theorem prop_3_2_quant (hU : Uniformization) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ E S : Finset ℂ, (E : Set ℂ).Nontrivial → S ⊆ E → ∀ v ∉ E,
        UnseenAt E S v a →
      ∑ e ∈ S, cost E (insert v (E : Set ℂ)) e ≤ η := by
  obtain ⟨Y, hY⟩ := exists_goodY hU
  have hb := bandArea_pos hY.pos
  have hb' : 0 < (bandArea Y).toReal := ENNReal.toReal_pos hb.1.ne' hb.2
  have hY0 := hY.pos
  set c := 1 / (16 * (8 * Y + 2)) with hc
  have hc0 : 0 < c := by positivity
  set b := (bandArea Y).toReal with hbd
  -- the radii
  set s := min (1 / 4) (c * b * η / (13 * π)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 4 := min_le_left _ _
  have hs2 : 13 * π * s ≤ c * b * η := by
    have := min_le_right (1 / 4) (c * b * η / (13 * π))
    rw [← hs, le_div_iff₀ (by positivity)] at this; linarith
  set τ := √(1 - s) with hτ
  have hτ2 : τ ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ1 : τ < 1 := by nlinarith
  have hτ3 : 2 / 5 ≤ τ := by nlinarith
  set a := √(1 - s / 2) with ha
  have ha2 : a ^ 2 = 1 - s / 2 := Real.sq_sqrt (by linarith)
  have ha00 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a < 1 := by nlinarith
  have ha3 : 1 / 2 ≤ a := by nlinarith
  have ha0 : 0 < a := by linarith
  refine ⟨a, ha0, ha1, fun E S hE hSE v hv hun => ?_⟩
  have hEf : (E : Set ℂ).Finite := E.finite_toSet
  set E' : Set ℂ := insert v (E : Set ℂ) with hE'
  have hEf' : E'.Finite := hEf.insert v
  have hEE : (E : Set ℂ) ⊆ E' := subset_insert _ _
  have hEn' := hE.mono hEE
  have hp : ∀ e ∈ S, ∃ p, CuspChart E e p := fun e he => hU.chart E hEf hE e (hSE he)
  have hq : ∀ e ∈ S, ∃ q, CuspChart E' e q := fun e he => hU.chart E' hEf' hEn' e (hEE (hSE he))
  choose! p hp using hp
  choose! q hq using hq
  have hκ : ∀ e ∈ S, 0 ≤ cost E E' e := fun e he => cost_nonneg hU hEf hE hEf' hEE (hSE he)
  have hκ1 : ∀ e ∈ S, cost E E' e ≤ 1 := fun e he => by
    refine (cost_le_of_unseen hU hEf hE (hSE he) ha0 ha1 fun x hx => ?_).trans ?_
    · rw [mem_singleton_iff.1 hx]; exact hun e he
    · refine (Real.log_le_log (by positivity) ?_).trans_eq (Real.log_exp 1)
      rw [div_le_iff₀ ha0]
      have := Real.exp_one_gt_d9; norm_num at this; nlinarith
  have hinj : ∀ e ∈ S, InjOn (q e) (band Y) := fun e he =>
    ((hq e he).lemma_2_1_b hU hEf' hEn' (hEE (hSE he))).1.mono (band_subset hY)
  set A : ℂ → Set ℂ := fun e => q e '' band Y with hA
  have hAm : ∀ e ∈ S, MeasurableSet (A e) := fun e he => measurableSet_image_holo (isOpen_band
      Y).measurableSet
    (fun z hz => ((hq e he).analyticAt (hY.sub_one hz)).differentiableAt) (hinj e he)
  have hAd : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint (A e₁) (A e₂) := fun e₁ h₁ e₂ h₂ hne =>
    (lemma_2_1_b_disjoint hU hEf' hEn' (hEE (hSE h₁)) (hEE (hSE h₂)) hne (hq _ h₁) (hq _ h₂)).mono
      (image_mono (band_subset hY)) (image_mono (band_subset hY))
  have hAsub : ∀ e ∈ S, A e ⊆ E'ᶜ := fun e he => by
    rintro _ ⟨t, ht, rfl⟩; exact (hq e he).maps t (hY.sub_one ht) (band_mem ht).2.1
  -- the bands are far from `v`
  have hfar := lemma_3_1_core hU E hE hv hτ3 hτ1 (S := ⋃ e ∈ S, A e)
    (iUnion₂_subset fun e he => (hAsub e he).trans (compl_subset_compl.2 hEE)) (by
      intro f hf hm w hw z hz hfw hfz
      obtain ⟨e, he, t, ht, hqt⟩ := mem_iUnion₂.1 hfz
      have ht1 := hY.sub_one ht
      obtain ⟨F, -, h2, h3, h4, -, h6, -, -⟩ := (hp e he).compare (hSE he) (hq e he).diff (hq e
          he).zero
        fun x hx hne hm => (hq e he).maps x hx hne (hEE hm)
      have hFt := h6 t ht1
      obtain ⟨g, g1, g2, g3, g4⟩ := (hp e he).cov.lift isOpen_ball (convex_ball (0 : ℂ) 1) hf hm hz
        (b := F t) ⟨h2 ht1, h3 t ht1 (band_mem ht).2.1⟩ (by rw [h4 t ht1, hqt])
      have h7 := pd_le g1 (fun x hx => (g2 hx).1) hw hz
      rw [g4] at h7
      have h8 : a ≤ ‖g w‖ := by
        by_contra hlt
        exact hun e he (p e) (hp e he) (g w) (mem_ball_zero_iff.2 (not_le.1 hlt)) (by rw [g3 w hw,
            hfw])
      have h9 := pd_far ha00 h8 (mem_ball_zero_iff.1 (g2 hw).1) (hFt.trans_lt (ht.2.trans hY.lt))
      have h10 : τ ^ 2 ≤ pd (g w) (F t) ^ 2 := by rw [hτ2]; rw [ha2] at h9; linarith
      exact ((pow_le_pow_iff_left₀ hτ0 (pd_nonneg _ _) two_ne_zero).1 h10).trans h7)
  -- lower bound for the integral over a band
  have hlow : ∀ e ∈ S, ENNReal.ofReal (c * cost E E' e) * bandArea Y ≤ ∫⁻ z in A e,
      ENNReal.ofReal (Real.log (lam E'ᶜ z / lam (E : Set ℂ)ᶜ z)) * ENNReal.ofReal (lam (E : Set
          ℂ)ᶜ z ^ 2) := fun e he => by
    refine le_trans (mul_le_mul_right (bandArea_le (hq e he) hEf'.isClosed hY (hinj e he)) _) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hAm e he) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ρ, h0, h1, h2, h3⟩ := band_ratio (hp e he) (hq e he) hEf.isClosed hEf'.isClosed hEE
        (hSE he) (hκ e he) hY ht
    have h4 := h3 (hκ1 e he)
    rw [min_eq_right (hκ1 e he)] at h2
    have hl := (hq e he).lam_mul hEf'.isClosed (hY.sub_one ht) (band_mem ht).2.1
    have hl0 : 0 < lam E'ᶜ (q e t) := by
      refine lt_of_le_of_ne (lam_nonneg _ _) fun h => ?_
      rw [← h, zero_mul] at hl
      have h5 := (band_mem ht).1; have h6 := (band_mem ht).2.2.1
      have : 0 < 1 / (‖t‖ * -Real.log ‖t‖) := by
        have : 0 < -Real.log ‖t‖ := by linarith
        positivity
      linarith
    have hρ : 0 < ρ := by linarith
    have hlog : cost E E' e / (8 * Y + 2) ≤ Real.log (lam E'ᶜ (q e t) / lam (E : Set ℂ)ᶜ (q e t))
        := by
      rw [h1, show lam E'ᶜ (q e t) / (ρ * lam E'ᶜ (q e t)) = ρ⁻¹ by field_simp, Real.log_inv]
      have := Real.log_le_sub_one_of_pos hρ; linarith
    have hκe := hκ e he
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (le_trans (by positivity) hlog)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c * cost E E' e * lam E'ᶜ (q e t) ^ 2 =
          cost E E' e / (8 * Y + 2) * ((1 / 4 * lam E'ᶜ (q e t)) ^ 2) :=
              by rw [hc]; field_simp; ring
      _ ≤ _ := by
        rw [h1] at hlog ⊢
        have h5 : 1 / 4 * lam E'ᶜ (q e t) ≤ ρ * lam E'ᶜ (q e t) := by gcongr
        have h6 : 0 ≤ cost E E' e / (8 * Y + 2) := by positivity
        exact mul_le_mul hlog (by gcongr) (by positivity) (h6.trans hlog)
  rw [lintegral_biUnion_finset (fun e he e' he' hne => hAd e he e' he' hne) hAm] at hfar
  have h1 := (Finset.sum_le_sum hlow).trans hfar
  have h2 : ∀ e ∈ S, ENNReal.ofReal (c * cost E E' e) * bandArea Y = ENNReal.ofReal (c * cost E E'
      e * b) := fun e he => by
    rw [ENNReal.ofReal_mul (mul_nonneg hc0.le (hκ e he)), hbd, ENNReal.ofReal_toReal hb.2]
  rw [Finset.sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg fun e he =>
    mul_nonneg (mul_nonneg hc0.le (hκ e he)) hb'.le, ENNReal.ofReal_le_ofReal_iff (by
      rw [hτ2]; have := Real.pi_pos; nlinarith), hτ2] at h1
  have h3 : ∑ e ∈ S, c * cost E E' e * b = c * b * ∑ e ∈ S, cost E E' e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [h3] at h1
  have h4 : c * b * ∑ e ∈ S, cost E E' e ≤ c * b * η := by linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **Proposition 3.2.** -/
theorem prop_3_2 (hU : Uniformization) {E S : ℕ → Finset ℂ} {v : ℕ → ℂ} (hE : ∀ n,
    (E n : Set ℂ).Nontrivial)
    (hS : ∀ n, S n ⊆ E n) (hv : ∀ n, v n ∉ E n) (hun : Unseen (fun n => E n) (fun n => S n) v) :
    Tendsto (fun n => ∑ e ∈ S n, cost (E n) (insert (v n) (E n : Set ℂ)) e) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro η hη
  obtain ⟨a, -, ha1, h⟩ := prop_3_2_quant hU (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hun a ha1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h (E n) (S n) (hE n) (hS n) (v n) (hv n) (hN n hn.le)
  have h2 : 0 ≤ ∑ e ∈ S n, cost (E n) (insert (v n) (E n : Set ℂ)) e := Finset.sum_nonneg fun e he
      =>
    cost_nonneg hU (E n).finite_toSet (hE n) ((E n).finite_toSet.insert _) (subset_insert _ _)
        (hS n he)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith

/-- **Lemma 3.3.** The hypothesis is stated as `dist(v, E \ S) ≤ ε dist(v, S)` eventually, for
every `ε > 0`, with
`dist` read through its witnesses: there is `x ∈ E \ S` with `|v - x| ≤ ε |v - e|` for all `e ∈
S`. For finite sets with
`E \ S` nonempty this is the paper's hypothesis. -/
theorem lemma_3_3 (hU : Uniformization) {E S : ℕ → Set ℂ} {v : ℕ → ℂ} (hEf : ∀ n, (E n).Finite)
    (hE : ∀ n, (E n).Nontrivial) (hS : ∀ n, S n ⊆ E n)
    (hd : ∀ ε > 0, ∀ᶠ n in atTop, ∃ x ∈ E n \ S n, ∀ e ∈ S n, ‖v n - x‖ ≤ ε * ‖v n - e‖)
        : Unseen E S v := by
  intro a ha
  obtain ⟨C, c, hC, hc, h⟩ := lemma_2_3 hU (a := max a (1 / 2)) (by positivity) (max_lt ha (by
      norm_num))
  filter_upwards [hd (c / (2 * C)) (by positivity)] with n hn e he p hp t ht hpt
  obtain ⟨x, hx, hxe⟩ := hn
  have hne : x ≠ e := fun h => hx.2 (h ▸ he)
  obtain ⟨h1, h2⟩ := h (E n) (hEf n) (hE n) e (hS n he) p hp t ((mem_ball_zero_iff.1 ht).le.trans
      (le_max_left _ _))
  have h3 := h2 x hx.1 hne
  have h4 := hxe e he
  rw [hpt] at h1 h3
  have h5 := spacing_pos (hEf n) (hE n) e
  have h6 := spacing_le hx.1 hne
  have h7 : c / (2 * C) * ‖v n - e‖ ≤ c / 2 * spacing (E n) e := by
    calc _ ≤ c / (2 * C) * (C * spacing (E n) e) := by gcongr
      _ = _ := by field_simp
  have h8 : c * spacing (E n) e ≤ c * ‖e - x‖ := by
    gcongr
    rw [norm_sub_rev]; exact h6
  nlinarith [mul_pos hc h5]

end PartR

section PartS

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {c : ℂ} {n : ℕ} {b : ℕ → ℂ}

/-! ## 20. Proposition 2.6 -/

/-- Second-order estimate for univalent functions, from the growth theorem and the Schwarz lemma. -/
lemma koebe_second {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    {u : ℂ}
    (hu : ‖u‖ < 1 / 2) : ‖f u - f 0 - deriv f 0 * u‖ ≤ 10 * ‖deriv f 0‖ * ‖u‖ ^ 2 := by
  set k := dslope f 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds _
      one_pos)).2 hf
  have hk0 : k 0 = deriv f 0 := dslope_same f 0
  have hfk : ∀ z, f z - f 0 = z * k z := fun z => by
    have := sub_smul_dslope f 0 z; simp only [sub_zero, smul_eq_mul] at this; rw [hk, this]
  have hb : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖k z‖ ≤ 4 * ‖deriv f 0‖ := fun z hz => by
    have hz1 := mem_ball_zero_iff.1 hz
    rcases eq_or_ne z 0 with rfl | h0
    · rw [hk0]; linarith [norm_nonneg (deriv f 0)]
    have h1 := Koebe.growth hf hinj (z := z) (by linarith)
    rw [hfk, norm_mul, mul_comm ‖deriv f 0‖, mul_div_assoc] at h1
    refine (le_of_mul_le_mul_left h1 (norm_pos_iff.2 h0)).trans ?_
    rw [div_le_iff₀ (by nlinarith [norm_nonneg z])]
    have h2 : 1 / 4 ≤ (1 - ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (deriv f 0))]
  have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 5 * ‖deriv f 0‖)
    (hkd.mono (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1))) (fun z hz => by
      rw [mem_closedBall, dist_eq_norm, hk0]
      have := norm_sub_le (k z) (deriv f 0); linarith [hb z hz]) (mem_ball_zero_iff.2 hu)
  rw [dist_eq_norm, dist_zero_right, hk0] at h3
  rw [hfk, show u * k u - deriv f 0 * u = u * (k u - deriv f 0) by ring, norm_mul]
  calc _ ≤ ‖u‖ * (5 * ‖deriv f 0‖ / (1 / 2) * ‖u‖) := by gcongr
    _ = _ := by ring

lemma Cycle.ne_zero_idx (hC : Cycle c n b) : ∀ i, 1 ≤ i → i < n → b 0 ≠ b i := fun i h1 h2 h => by
  have := hC.inj (show 0 ∈ Iio n by simp; omega) (show i ∈ Iio n from h2) h; omega

/-- The spacing of `b_1` is comparable to `r' ^ 2`. -/
lemma spacing_b1 (hC : Cycle c n b) (hn : 2 ≤ n) {r' L : ℝ} (hr : Moduli n b r') (hL : 2 ≤ L)
    (hrL : r' = L * ‖b 0‖) :
    L ^ 2 * ‖b 0‖ ^ 2 / 2 ≤ spacing (orb n b) (b 1) := by
  rw [spacing, le_infDist (diff_nonempty (orb_nontrivial hC hn) _)]
  rintro x ⟨hx, hx1⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have hi := Finset.mem_range.1 hi
  have hi1 : i ≠ 1 := fun h => hx1 (by rw [h]; rfl)
  obtain ⟨j, hj0, hjn, hj⟩ : ∃ j, 0 < j ∧ j < n ∧ b (j + 1) = b i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact ⟨n - 1, by omega, by omega, by rw [show n - 1 + 1 = 0 + n by omega, hC.per, h]⟩
    · exact ⟨i - 1, by omega, by omega, by rw [show i - 1 + 1 = i by omega]⟩
  have h1 := hr.second j hj0 hjn
  rw [← hj, dist_comm, dist_eq_norm, hC.step, show b 1 = b 0 ^ 2 + c from hC.step 0,
      add_sub_add_right_eq_sub]
  have h2 := norm_sub_norm_le (b j ^ 2) (b 0 ^ 2)
  rw [norm_pow, norm_pow] at h2
  rw [hrL] at h1
  have h3 : (L * ‖b 0‖) ^ 2 ≤ ‖b j‖ ^ 2 := by gcongr
  have h4 : 2 * ‖b 0‖ ^ 2 ≤ L ^ 2 * ‖b 0‖ ^ 2 := by gcongr; nlinarith
  nlinarith
/-- The part of Proposition 2.6 before the limit, with a bound `L₀` on `L` that depends on `T`
only. -/
theorem prop_2_6_quant (hU : Uniformization) {T : ℝ} (hT : 1 ≤ T) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (c : ℂ)
    (n : ℕ) (b : ℕ → ℂ) (r' : ℝ), Cycle c n b → 2 ≤ n → Moduli n b r' → ‖mult n b‖ ≤ 2 → L₀ ≤ r' /
    ‖b 0‖ → InjOn (fun z => z ^ 2 + c)^[n - 1] (ball (b 1) (T * ‖b 0‖ ^ 2)) ∧ HasDerivAt (fun z =>
    z ^ 2 + c)^[n - 1] (mult n b / (2 * b 0)) (b 1) ∧ ∀ l, l + 2 ≤ n → MapsTo (fun z => z ^ 2 +
    c)^[l] (ball (b 1) (T * ‖b 0‖ ^ 2)) (ball (b (l + 1)) (spacing (orb n b) (b (l + 1)) / 3)) ∧
    Disjoint ((fun z => z ^ 2 + c)^[l] '' ball (b 1) (T * ‖b 0‖ ^ 2)) (ball 0 (T * ‖b 0‖)) := by
  obtain ⟨C₂, hC2, H⟩ := lemma_2_4_b hU
  have hu := u₀_pos hU
  have hu1 := u₀_le hU
  have hT0 : 0 < T := by linarith
  set Q := 8 * T * Real.exp (2 * C₂) with hQ
  have hQ0 : 0 < Q := by positivity
  -- the choice of `L₀`
  have hev : ∀ᶠ L : ℝ in atTop, Q / L ≤ u₀ / 2 ∧ 8 * (Q / L) * (Real.log 2 + 3 * Real.log L + 3 *
      C₂) ≤ 1 / 8 ∧ 2 * T + 2 ≤ L := by
    have c1 : Tendsto (fun L : ℝ => Q / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have c2 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have c3 : Tendsto (fun L : ℝ => 8 * (Q / L) * (Real.log 2 + 3 * C₂) + 24 * Q * (Real.log L /
        L)) atTop (𝓝 0) := by
      have := ((c1.const_mul 8).mul_const (Real.log 2 + 3 * C₂)).add (c2.const_mul (24 * Q))
      simpa using this
    filter_upwards [c1.eventually_lt_const (half_pos hu), c3.eventually_lt_const (by norm_num : (0
      : ℝ) < 1 / 8), eventually_ge_atTop (2 * T + 2)] with L h1 h2 h3
    refine ⟨h1.le, le_trans (le_of_eq ?_) h2.le, h3⟩
    ring
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 L₀, le_max_left _ _, fun c n b r' hC hn hr hμ hL => ?_⟩
  obtain ⟨hc, -, -, -, -⟩ := lemma_2_4_b_sets hC hr
  have hAd := added_orb hC hn hc
  obtain ⟨k1, -, k3⟩ := H c n b r' hC hn hr
  have hr0 : 0 < ‖b 0‖ := norm_pos_iff.2 hr.pos
  set L := r' / ‖b 0‖ with hLd
  obtain ⟨l1, l2, l3⟩ := hL₀ L ((le_max_right _ _).trans hL)
  have hrL : r' = L * ‖b 0‖ := by rw [hLd]; field_simp
  have hL0 : 0 < L := by linarith
  have hb := hr.ne
  have hlogμ : Real.log ‖mult n b‖ ≤ Real.log 2 := Real.log_le_log (norm_pos_iff.2 (mult_ne hb)) hμ
  set B : Set ℂ := (orb n b : Set ℂ) with hB
  have hBf : B.Finite := (orb n b).finite_toSet
  have hBn : B.Nontrivial := orb_nontrivial hC hn
  have hchart : ∀ x ∈ B, ∃ p, CuspChart B x p := fun x hx => hU.chart B hBf hBn x hx
  choose! pr hpr using hchart
  have hpr' : ∀ i, CuspChart B (b i) (pr (b i)) := fun i => hpr _ (hAd.cycle i)
  -- costs
  set κs : ℕ → ℝ := fun i => cost B (pre c (B ∪ {c})) (b i) with hκs
  set κ : ℕ → ℝ := fun i => cost B (B ∪ {c}) (b i) with hκ
  have s0 : ∀ i, 0 ≤ κs i ∧ 0 ≤ κ i := fun i => ⟨cost_nonneg hU hBf hBn (pre_finite c hAd.fin')
    hAd.subset_pre (hAd.cycle i), cost_nonneg hU hBf hBn hAd.fin' subset_union_left (hAd.cycle i)⟩
  set K := Real.log 2 + Real.log L + 2 * C₂ with hK
  have hsS : ∀ m, m + 1 ≤ n → ∑ j ∈ Finset.range m, κs (1 + j) ≤ K := fun m hm => by
    have h1 : ∑ j ∈ Finset.range m, κs (1 + j) = ∑ i ∈ Finset.Ico 1 (m + 1), κs i := by
      rw [Finset.sum_Ico_eq_sum_range]; rfl
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hm)
        fun i _ _ => (s0 i).1).trans ?_
    refine k3.trans ?_
    rw [hK]; linarith
  have hsκ : ∀ m, m ≤ n → ∑ j ∈ Finset.range m, κ (1 + j + 1) ≤ 2 * Real.log L + C₂ :=
      fun m hm => by
    have h1 := sum_window (n := n) (f := κ) (fun i => by simp only [hκ, hC.per]) (fun i => (s0
        i).2) 2 hm
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h1.trans k1)
    congr 1; ring
  set W := Real.log 2 + 3 * Real.log L + 3 * C₂ with hW
  have hWK : W = K + (2 * Real.log L + C₂) := by rw [hW, hK]; ring
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set ρ := Q / L with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hA0 := A₁_nonneg hρ
  have hA8 : A₁ ρ ≤ 8 * ρ := by
    rw [A₁, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hρ.le (by nlinarith : 0 ≤ (1 - ρ) ^ 2 - 1 / 4)]
  have hW0 : 0 ≤ W := by positivity
  have hAW : A₁ ρ * W ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hA8 hW0).trans l2
  set rc := 2 * T / L ^ 2 with hrc
  have hrc0 : 0 < rc := by positivity
  have hrcρ : rc * Real.exp (K + 1 / 8) ≤ ρ := by
    have h1 : Real.exp (K + 1 / 8) = 2 * L * Real.exp (2 * C₂) * Real.exp (1 / 8) := by
      rw [hK, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log two_pos, Real.exp_log hL0]
    have h2 : Real.exp (1 / 8) ≤ 2 := by
      have h3 : Real.exp (1 / 8) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by
          have := Real.log_two_gt_d9; norm_num at *; linarith)
      rwa [Real.exp_log two_pos] at h3
    rw [h1, hrc, hρd, hQ]
    calc _ = 4 * T * Real.exp (2 * C₂) / L * Real.exp (1 / 8) := by field_simp; ring
      _ ≤ 4 * T * Real.exp (2 * C₂) / L * 2 := by gcongr
      _ = _ := by ring
  have hrc1 : rc ≤ 1 := by
    have : 1 ≤ Real.exp (K + 1 / 8) := Real.one_le_exp (by positivity)
    nlinarith
  -- the steps
  have hsteps : ∀ l, l + 1 ≤ n → ∃ ζ Er, Steps c (pr (b 1)) (pr (b (1 + l))) l rc
      (∑ j ∈ Finset.range l, (κs (1 + j) - κ (1 + j + 1))) (A₁ ρ * ∑ j ∈ Finset.range l,
          (κs (1 + j) + κ (1 + j + 1))) ζ Er := by
    intro l hl
    refine chain hU hC hb hAd hpr' 1 hρ hρ1 hrc1 l (fun m hm => ?_) fun m hm => ?_
    · have h1 : κs (1 + m) ≤ K := (Finset.single_le_sum (f := fun j => κs (1 + j))
        (fun j _ => (s0 _).1) (Finset.self_mem_range_succ m)).trans (hsS (m + 1) (by omega))
      have h2 : κ (1 + m + 1) ≤ 2 * Real.log L + C₂ := (Finset.single_le_sum (f :=
          fun j => κ (1 + j + 1))
        (fun j _ => (s0 _).2) (Finset.self_mem_range_succ m)).trans (hsκ (m + 1) (by omega))
      refine le_trans ?_ hAW
      gcongr
      change κs (1 + m) + κ (1 + m + 1) ≤ W
      linarith
    · refine le_trans ?_ hrcρ
      change rc * Real.exp (∑ j ∈ Finset.range m, (κs (1 + j) - κ (1 + j + 1)) + A₁ ρ * ∑ j ∈
        Finset.range m, (κs (1 + j) + κ (1 + j + 1)) + (1 + A₁ ρ) * κs (1 + m)) ≤ _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hrc0.le
      have h1 := hsS (m + 1) (by omega)
      rw [Finset.sum_range_succ] at h1
      have h2 := hsκ m (by omega)
      have h3 : 0 ≤ ∑ j ∈ Finset.range m, κ (1 + j + 1) := Finset.sum_nonneg fun j _ => (s0 _).2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h4 : A₁ ρ * (∑ j ∈ Finset.range m, κs (1 + j) + κs (1 + m) + ∑ j ∈ Finset.range m,
          κ (1 + j + 1)) ≤ A₁ ρ * W := by
        gcongr; linarith only [h1, h2, hWK]
      nlinarith only [h1, h3, h4, hAW]
  -- the modulus of the images in the charts
  have himg : ∀ l, l + 1 ≤ n → ∀ ζ Er, Steps c (pr (b 1)) (pr (b (1 + l))) l rc
      (∑ j ∈ Finset.range l, (κs (1 + j) - κ (1 + j + 1))) (A₁ ρ * ∑ j ∈ Finset.range l,
          (κs (1 + j) + κ (1 + j + 1))) ζ Er →
      ∀ x ∈ ball (0 : ℂ) rc, ζ * x * Complex.exp (Er x) ∈ ball (0 : ℂ) u₀ := by
    intro l hl ζ Er HS x hx
    rw [mem_ball_zero_iff, HS.norm_eq]
    have h1 := (HS.re_bound hx).2
    have h2 := hsS l hl
    have h3 := hsκ l (by omega)
    have h4 : 0 ≤ ∑ j ∈ Finset.range l, κ (1 + j + 1) := Finset.sum_nonneg fun j _ => (s0 _).2
    have h5 : A₁ ρ * (∑ j ∈ Finset.range l, κs (1 + j) + ∑ j ∈ Finset.range l, κ (1 + j + 1))
        ≤ A₁ ρ * W := by
      gcongr; linarith only [h2, h3, hWK]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
    have h6 := mem_ball_zero_iff.1 hx
    calc
      ‖x‖ * Real.exp (Er x).re ≤ rc * Real.exp (K + 1 / 8) := by
        gcongr
        linarith only [h1, h2, h4, h5, hAW]
      _ ≤ ρ := hrcρ
      _ < u₀ := by linarith
  have hne := hC.ne_zero_idx
  have hs1 : L ^ 2 * ‖b 0‖ ^ 2 / 2 ≤ spacing B (b 1) := spacing_b1 hC hn hr (by linarith) hrL
  have hTL : T * ‖b 0‖ ^ 2 ≤ L ^ 2 * ‖b 0‖ ^ 2 / 2 := by
    have : T ≤ L ^ 2 / 2 := by nlinarith
    calc _ ≤ L ^ 2 / 2 * ‖b 0‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hs0 : 0 < spacing B (b 1) := lt_of_lt_of_le (by positivity) hs1
  obtain ⟨φ, hφd, -, -, hφ1, -, hφ2⟩ := (hpr' 1).exists_inverse (hAd.cycle 1) hs0
  have hsub : ball (b 1) (T * ‖b 0‖ ^ 2) ⊆ ball (b 1) (spacing B (b 1)) := ball_subset_ball
      (hTL.trans hs1)
  have hφm : ∀ z ∈ ball (b 1) (T * ‖b 0‖ ^ 2), φ z ∈ ball (0 : ℂ) rc := fun z hz => by
    rw [mem_ball_zero_iff]
    refine (hφ2 z (hsub hz)).trans_lt ?_
    rw [mem_ball, dist_eq_norm] at hz
    calc _ < T * ‖b 0‖ ^ 2 / spacing B (b 1) := by gcongr
      _ ≤ T * ‖b 0‖ ^ 2 / (L ^ 2 * ‖b 0‖ ^ 2 / 2) := by gcongr
      _ = rc := by rw [hrc]; field_simp
  have hub : ∀ i, InjOn (pr (b i)) (ball 0 u₀) ∧ MapsTo (pr (b i)) (ball 0 u₀) (ball (b i)
      (spacing B (b i) / 3)) := fun i =>
    (hpr' i).lemma_2_1_b hU hBf hBn (hAd.cycle i)
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · obtain ⟨ζ, Er, HS⟩ := hsteps (n - 1) (by omega)
    intro z hz w hw hzw
    have h1 := HS.semi _ (hφm z hz)
    have h2 := HS.semi _ (hφm w hw)
    rw [hφ1 z (hsub hz)] at h1
    rw [hφ1 w (hsub hw)] at h2
    rw [h1, h2] at hzw
    have h3 := HS.inj (hφm z hz) (hφm w hw) ((hub _).1 (himg _ (by omega) ζ Er HS _ (hφm z hz))
      (himg _ (by omega) ζ Er HS _ (hφm w hw)) hzw)
    rw [← hφ1 z (hsub hz), h3, hφ1 w (hsub hw)]
  · have h1 := (hasDerivAt_iterate_cycle hC 1 (n - 1)).1
    refine h1.congr_deriv ?_
    rw [eq_div_iff (mul_ne_zero two_ne_zero (hb 0)), mult]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.prod_range_succ', Nat.add_sub_cancel]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [add_comm]
  · obtain ⟨ζ, Er, HS⟩ := hsteps l (by omega)
    have hmaps : MapsTo (fun z => z ^ 2 + c)^[l] (ball (b 1) (T * ‖b 0‖ ^ 2))
        (ball (b (l + 1)) (spacing B (b (l + 1)) / 3)) := fun z hz => by
      have h1 := HS.semi _ (hφm z hz)
      rw [hφ1 z (hsub hz)] at h1
      rw [h1, add_comm l 1]
      exact (hub _).2 (himg _ (by omega) ζ Er HS _ (hφm z hz))
    refine ⟨hmaps, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hw
    have h1 := hmaps hz
    set w := (fun z => z ^ 2 + c)^[l] z
    rw [mem_ball, dist_eq_norm] at h1
    rw [mem_ball_zero_iff] at hw
    have h2 := hr.second (l + 1) (by omega) (by omega)
    rw [hrL] at h2
    have h3 := spacing_le (e := b (l + 1)) (hAd.cycle 0) (hne (l + 1) (by omega) (by omega))
    have h4 := norm_sub_le (b 0) (b (l + 1))
    have h5 := norm_sub_norm_le (b (l + 1)) (b (l + 1) - w)
    rw [sub_sub_cancel, norm_sub_rev (b (l + 1)) w] at h5
    have h6 : (3 * T + 1) * ‖b 0‖ ≤ 2 * L * ‖b 0‖ := by gcongr; linarith
    linarith only [h1, h2, h3, h4, h5, h6, hw]

/-- **Proposition 2.6** (`d = 2`), for sequences of cycles; `L = r' / r → ∞`. The locally uniform
convergence
(2.6) is written with balls. -/
theorem prop_2_6 (hU : Uniformization) {c : ℕ → ℂ} {n : ℕ → ℕ} {b : ℕ → ℕ → ℂ} {r' : ℕ → ℝ}
    (hC : ∀ k, Cycle (c k) (n k) (b k)) (hn : ∀ k, 2 ≤ n k) (hr : ∀ k, Moduli (n k) (b k) (r' k))
    (hμ : ∀ k, ‖mult (n k) (b k)‖ ≤ 2) (hL : Tendsto (fun k => r' k / ‖b k 0‖) atTop atTop) :
    (∀ T, 1 ≤ T → ∀ᶠ k in atTop,
      (InjOn (fun z => z ^ 2 + c k)^[n k - 1] (ball (b k 1) (T * ‖b k 0‖ ^ 2)) ∧
        HasDerivAt (fun z => z ^ 2 + c k)^[n k - 1] (mult (n k) (b k) / (2 * b k 0)) (b k 1)) ∧
      ∀ l, l + 2 ≤ n k →
        MapsTo (fun z => z ^ 2 + c k)^[l] (ball (b k 1) (T * ‖b k 0‖ ^ 2))
          (ball (b k (l + 1)) (spacing (orb (n k) (b k)) (b k (l + 1)) / 3)) ∧
        Disjoint ((fun z => z ^ 2 + c k)^[l] '' ball (b k 1) (T * ‖b k 0‖ ^ 2)) (ball 0 (T * ‖b k
            0‖))) ∧
    ∀ R > 0, ∀ ε > 0, ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖(fun z => z ^ 2 + c k)^[n k] (b k 0 * z) / b k 0 - (1 + mult (n k) (b k) / 2 * (z ^ 2 -
          1))‖ ≤ ε := by
  constructor
  · intro T hT
    obtain ⟨L₀, -, H⟩ := prop_2_6_quant hU hT
    filter_upwards [hL.eventually_ge_atTop L₀] with k hk
    obtain ⟨h1, h2, h3⟩ := H (c k) (n k) (b k) (r' k) (hC k) (hn k) (hr k) (hμ k) hk
    exact ⟨⟨h1, h2⟩, h3⟩
  · intro R hR ε hε
    set M := R ^ 2 + 1 with hM
    have hM0 : 0 < M := by positivity
    set T := max (2 * M + 1) (10 * M ^ 2 / ε) with hT
    have hT1 : 2 * M + 1 ≤ T := le_max_left _ _
    have hT2 : 10 * M ^ 2 / ε ≤ T := le_max_right _ _
    have hT0 : 0 < T := by linarith
    obtain ⟨L₀, -, H⟩ := prop_2_6_quant hU (T := T) (by linarith)
    filter_upwards [hL.eventually_ge_atTop L₀] with k hk z hz
    obtain ⟨h1, h2, -⟩ := H (c k) (n k) (b k) (r' k) (hC k) (hn k) (hr k) (hμ k) hk
    have hb0 := (hr k).pos
    have hr0 : 0 < ‖b k 0‖ := norm_pos_iff.2 hb0
    have hμk := hμ k
    set μ := mult (n k) (b k)
    set β := b k 0
    set s : ℝ := T * ‖β‖ ^ 2 with hs
    have hs0 : 0 < s := by positivity
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    set G := (fun z => z ^ 2 + c k)^[n k - 1] with hG
    have hGd : Differentiable ℂ G := by
      have : Differentiable ℂ fun z : ℂ => z ^ 2 + c k := by fun_prop
      exact this.iterate _
    have hm : ∀ u ∈ ball (0 : ℂ) 1, b k 1 + s * u ∈ ball (b k 1) s := fun u hu => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le]
      have := mem_ball_zero_iff.1 hu; nlinarith
    set f : ℂ → ℂ := fun u => G (b k 1 + s * u) with hf
    have hfd : HasDerivAt f (μ / (2 * β) * s) 0 := by
      refine HasDerivAt.comp (h₂ := G) 0 (by simpa using h2) ?_
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (s : ℂ)).const_add (b k 1)
    have hf0 : f 0 = β := by
      have := (hasDerivAt_iterate_cycle (hC k) 1 (n k - 1)).2
      rw [show 1 + (n k - 1) = 0 + n k by have := hn k; omega, (hC k).per] at this
      simp only [hf, mul_zero, add_zero]; exact this
    set w := β ^ 2 * (z ^ 2 - 1) with hw
    have hwn : ‖w‖ ≤ ‖β‖ ^ 2 * M := by
      rw [hw, norm_mul, norm_pow]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_one, hM]; gcongr
    have hus : ‖w / s‖ ≤ M / T := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_le_div_iff₀ hs0 hT0, hs]
      calc _ ≤ ‖β‖ ^ 2 * M * T := by gcongr
        _ = _ := by ring
    have hu : ‖w / s‖ < 1 / 2 := hus.trans_lt (by rw [div_lt_div_iff₀ hT0 two_pos]; linarith)
    have h3 := koebe_second (f := f) (hGd.comp (by fun_prop)).differentiableOn (fun x hx y hy hxy
        => by
      have := h1 (hm x hx) (hm y hy) hxy
      exact mul_left_cancel₀ hsc (add_left_cancel this)) hu
    have hret : (fun z => z ^ 2 + c k)^[n k] (β * z) = f (w / s) := by
      have h4 : b k 1 + s * (w / s) = (β * z) ^ 2 + c k := by
        rw [mul_div_cancel₀ _ hsc, show b k 1 = β ^ 2 + c k from (hC k).step 0, hw]; ring
      simp only [hf]
      rw [h4, hG, ← Function.iterate_succ_apply, show (n k - 1).succ = n k by have := hn k; omega]
    rw [hfd.deriv, hf0, ← hret] at h3
    have h5 : μ / (2 * β) * s * (w / s) = β * (μ / 2 * (z ^ 2 - 1)) := by rw [hw]; field_simp
    have h6 : (fun z => z ^ 2 + c k)^[n k] (β * z) / β - (1 + μ / 2 * (z ^ 2 - 1)) =
        ((fun z => z ^ 2 + c k)^[n k] (β * z) - β - μ / (2 * β) * s * (w / s)) / β := by
      rw [h5]; field_simp; ring
    rw [h6, norm_div, div_le_iff₀ hr0]
    refine h3.trans ?_
    have h7 : ‖μ / (2 * β) * s‖ ≤ T * ‖β‖ := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          Complex.norm_ofNat, hs]
      calc _ ≤ 2 / (2 * ‖β‖) * (T * ‖β‖ ^ 2) := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 10 * (T * ‖β‖) * (M / T) ^ 2 := by gcongr
      _ = 10 * M ^ 2 / T * ‖β‖ := by field_simp
      _ ≤ ε * ‖β‖ := by
        gcongr
        rw [div_le_iff₀ hT0]; rw [div_le_iff₀ hε] at hT2; linarith

end PartS

section PartT

open Set Filter Topology Metric
open scoped Real ComplexConjugate

variable {E : Set ℂ} {e : ℂ} {p : ℂ → ℂ}

/-!
## 21. Points away from a separated set are seen from every cusp, with bounds independent of the set
-/

lemma cross_bound {a b v : ℂ} {l l' s Λ c₀ : ℝ} (hs : 0 ≤ s) (h1 : ‖v - l * a‖ ≤ s)
    (h2 : ‖v - l' * b‖ ≤ s)
    (ha : ‖a‖ ≤ Λ) (hb : ‖b‖ ≤ Λ) (hc : c₀ ≤ |(conj a * b).im|) : c₀ * ‖v‖ ≤ 2 * s * Λ ^ 2 := by
  have hΛ : 0 ≤ Λ := (norm_nonneg a).trans ha
  have key : (((conj a * b).im : ℝ) : ℂ) * v = ((conj v * b).im : ℝ) * a - ((conj v * a).im : ℝ)
      * b := by
    apply Complex.ext <;> simp <;> ring
  have e1 : (conj v * b).im = (conj (v - l' * b) * b).im := by simp; ring
  have e2 : (conj v * a).im = (conj (v - l * a) * a).im := by simp; ring
  have b1 : |(conj v * b).im| ≤ s * Λ := by
    rw [e1]; refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]; gcongr
  have b2 : |(conj v * a).im| ≤ s * Λ := by
    rw [e2]; refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]; gcongr
  have h3 := congrArg norm key
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := norm_sub_le ((((conj v * b).im : ℝ) : ℂ) * a) (((conj v * a).im : ℝ) * b)
  rw [← h3, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h4
  calc c₀ * ‖v‖ ≤ |(conj a * b).im| * ‖v‖ := by gcongr
    _ ≤ _ := h4
    _ ≤ s * Λ * Λ + s * Λ * Λ := by gcongr
    _ = _ := by ring

/-- A path of two segments from `1 / 2` to `w` that stays away from a `1`-separated set that
contains `0`. -/
lemma exists_path {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ E : Set ℂ, (∀ x ∈ E, ∀ y ∈ E, x ≠ y → 1 ≤ ‖x - y‖) → (0 : ℂ) ∈ E → ∀ w : ℂ,
        ‖w‖ ≤ R →
      (∀ x ∈ E, ε ≤ ‖w - x‖) → ∃ q : ℂ, ‖q‖ ≤ R + 3 ∧
        (∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ E, s ≤ ‖1 / 2 + l * (q - 1 / 2) - x‖) ∧
        ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ E, s ≤ ‖w + l * (q - w) - x‖ := by
  classical
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (R + 4))
      (e := 1 / 2) (by norm_num)
  set M : ℕ := 2 * htf.toFinset.card + 1 with hM
  have hM0 : (0 : ℝ) < M := by rw [hM]; positivity
  clear_value M
  set ε' := min ε (1 / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  set Λ := 2 * R + 4 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set s := min 1 (ε' / (4 * M * Λ ^ 2)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  refine ⟨s, hs0, fun E hsep h0E w hw hwE => ?_⟩
  set q : ℕ → ℂ := fun j => ((R + 2 : ℝ) : ℂ) + ((j / M : ℝ) : ℂ) * Complex.I with hq
  have hqre : ∀ j, (q j).re = R + 2 := fun j => by simp [hq]
  have hqim : ∀ j, (q j).im = j / M := fun j => by simp [hq]
  have hτ : ∀ j < M, (j / M : ℝ) ≤ 1 := fun j hj => by rw [div_le_one hM0]; exact_mod_cast hj.le
  have hqn : ∀ j < M, ‖q j‖ ≤ R + 3 := fun j hj => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    linarith [hτ j hj]
  set a : Bool → ℂ := fun i => if i then w else 1 / 2 with ha
  have han : ∀ i, ‖a i‖ ≤ R + 1 := fun i => by
    cases i
    · simp only [ha]; norm_num; linarith
    · simp only [ha]; norm_num; linarith
  have haE : ∀ i, ∀ x ∈ E, ε' ≤ ‖a i - x‖ := fun i x hx => by
    cases i
    · have h1 : a false = 1 / 2 := by simp [ha]
      rw [h1]
      refine (min_le_right _ _).trans ?_
      rcases eq_or_ne x 0 with rfl | hx0
      · norm_num
      · have h2 := hsep x hx 0 h0E hx0
        rw [sub_zero] at h2
        have h3 := norm_sub_norm_le x (1 / 2)
        rw [norm_sub_rev] at h3; norm_num at h3 ⊢; linarith
    · have h1 : a true = w := by simp [ha]
      rw [h1]; exact (min_le_left _ _).trans (hwE x hx)
  by_contra hcon
  push Not at hcon
  have hbad : ∀ j < M, ∃ i : Bool, ∃ l ∈ Icc (0 : ℝ) 1, ∃ x ∈ E, ‖a i + l * (q j - a i)
      - x‖ < s := fun j hj => by
    by_cases h1 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ E, s ≤ ‖1 / 2 + l * (q j - 1 / 2) - x‖
    · obtain ⟨l, hl, x, hx, h2⟩ := hcon (q j) (hqn j hj) h1
      exact ⟨true, l, hl, x, hx, by simpa [ha] using h2⟩
    · push Not at h1
      obtain ⟨l, hl, x, hx, h2⟩ := h1
      exact ⟨false, l, hl, x, hx, by simpa [ha] using h2⟩
  choose! i l hl x hx hlx using hbad
  have hcov : ∀ j < M, ∃ y ∈ t, x j ∈ ball y (1 / 2) := fun j hj => by
    have h1 : ‖a (i j) + l j * (q j - a (i j))‖ ≤ R + 3 := by
      have h2 : a (i j) + l j * (q j - a (i j)) = ((1 - l j : ℝ) : ℂ) * a (i j) + (l j : ℂ)
          * q j := by push_cast; ring
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      have h3 := (hl j hj).1; have h4 := (hl j hj).2
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by
          linarith), Real.norm_of_nonneg h3]
      nlinarith [han (i j), hqn j hj]
    have h5 := norm_sub_norm_le (x j) (a (i j) + l j * (q j - a (i j)))
    rw [norm_sub_rev] at h5
    have h6 := hlx j hj
    have h7 : s ≤ 1 := min_le_left _ _
    have := ht (mem_closedBall_zero_iff.2 (by linarith : ‖x j‖ ≤ R + 4))
    simpa using this
  choose! y hy hxy using hcov
  obtain ⟨j, hj, k, hk, hjk, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s :=
      Finset.range M)
    (t := (Finset.univ : Finset Bool) ×ˢ htf.toFinset) (f := fun j => (i j, y j)) (by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]; omega)
          (fun j hj => by
      simp only [Finset.coe_product, Finset.coe_univ, mem_prod, mem_univ, true_and]
      simpa using hy j (Finset.mem_range.1 (Finset.mem_coe.1 hj)))
  have hj := Finset.mem_range.1 hj
  have hk := Finset.mem_range.1 hk
  obtain ⟨hi, hyy⟩ := Prod.mk.inj heq
  have hxx : x j = x k := by
    by_contra hne
    have h1 := hsep _ (hx j hj) _ (hx k hk) hne
    have h2 := hxy j hj
    have h3 := hxy k hk
    rw [← hyy] at h3
    rw [mem_ball] at h2 h3
    have h4 := dist_triangle_right (x j) (x k) (y j)
    rw [dist_eq_norm] at h4; linarith
  have h1 := hlx j hj
  have h2 := hlx k hk
  rw [← hxx, ← hi] at h2
  have hu : ∀ j < M, ‖q j - a (i j)‖ ≤ Λ := fun j hj => by
    refine (norm_sub_le _ _).trans ?_; rw [hΛ]; linarith [hqn j hj, han (i j)]
  have hu' : ‖q k - a (i j)‖ ≤ Λ := by rw [hi]; exact hu k hk
  have hcross : 1 / M ≤ |(conj (q j - a (i j)) * (q k - a (i j))).im| := by
    have h3 : (conj (q j - a (i j)) * (q k - a (i j))).im = (R + 2 - (a (i j)).re) * ((k : ℝ) - j)
        / M := by
      simp only [map_sub, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
          Complex.conj_im, hqre, hqim]
      field_simp; ring
    have h4 : 1 ≤ R + 2 - (a (i j)).re := by
      have := (Complex.abs_re_le_norm (a (i j))).trans (han _); have := (abs_le.1 this).2; linarith
    have h5 : 1 ≤ |(k : ℝ) - j| := by
      have : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs (by omega)
      exact_mod_cast this
    rw [h3, abs_div, abs_mul, abs_of_pos hM0, abs_of_pos (by linarith : 0 < R + 2 - (a (i j)).re)]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    nlinarith
  have h6 := cross_bound (v := x j - a (i j)) (l := l j) (l' := l k) hs0.le (by
      rw [norm_sub_rev, show (l j : ℂ) * (q j - a (i j)) - (x j - a (i j)) = a (i j)
          + l j * (q j - a (i j)) - x j by ring]
      exact h1.le) (by
      rw [norm_sub_rev, show (l k : ℂ) * (q k - a (i j)) - (x j - a (i j)) = a (i j)
          + l k * (q k - a (i j)) - x j by ring]
      exact h2.le) (hu j hj) hu' hcross
  have h7 := haE (i j) (x j) (hx j hj)
  rw [norm_sub_rev] at h7
  have h8 : s * (4 * M * Λ ^ 2) ≤ ε' := by
    have := min_le_right 1 (ε' / (4 * M * Λ ^ 2)); rwa [← hs, le_div_iff₀ (by positivity)] at this
  have h9 : ε' ≤ M * (2 * s * Λ ^ 2) := by
    calc ε' ≤ ‖x j - a (i j)‖ := h7
      _ = M * (1 / M * ‖x j - a (i j)‖) := by field_simp
      _ ≤ _ := by gcongr
  nlinarith

lemma le_of_pd_half {a b : ℂ} {η : ℝ} (hη : 0 < η) (ha : ‖a‖ ≤ 1 - η) (hb : ‖b‖ < 1)
    (h : pd a b ≤ 1 / 2) :
    ‖b‖ ≤ 1 - 3 / 8 * η ^ 2 := by
  have ha1 : ‖a‖ < 1 := by linarith
  have h1 := one_sub_mob (a := -a) (z := b) (by simpa using ha1) hb
  rw [← pd_eq, norm_neg, map_neg, neg_mul, ← sub_eq_add_neg] at h1
  have h2 : η ≤ ‖1 - conj a * b‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj a * b)
    rw [norm_one, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h3 : 0 < ‖1 - conj a * b‖ := hη.trans_le h2
  have h4 : 3 / 4 ≤ 1 - pd a b ^ 2 := by nlinarith [pd_nonneg a b]
  rw [h1, le_div_iff₀ (by positivity)] at h4
  have h5 : η ^ 2 ≤ ‖1 - conj a * b‖ ^ 2 := by gcongr
  have h6 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h7 : (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) ≤ 1 - ‖b‖ ^ 2 :=
    by nlinarith [mul_nonneg (sq_nonneg ‖a‖) h6]
  nlinarith [norm_nonneg b, sq_nonneg (1 - ‖b‖)]

/-- One disk of the chain. -/
lemma CuspChart.move (h : CuspChart E e p) {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {a b t : ℂ}
    (hcl : ∀ x ∈ E, s ≤ ‖a - x‖) (ht : t ∈ ball (0 : ℂ) 1 \ {0}) (htη : ‖t‖ ≤ 1 - η) (hpt : p t =
        a) (hab : ‖b - a‖ ≤ s / 2) :
    ∃ t' ∈ ball (0 : ℂ) 1 \ {0}, ‖t'‖ ≤ 1 - 3 / 8 * η ^ 2 ∧ p t' = b := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨g, g1, g2, g3, g4⟩ := h.cov.lift isOpen_ball (convex_ball (0 : ℂ) 1) (f :=
      fun u => a + s * u) (by fun_prop)
    (fun u hu hm => by
      have h1 := hcl _ hm
      rw [show a - (a + s * u) = -(s * u) by ring, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.le] at h1
      have := mem_ball_zero_iff.1 hu; nlinarith) h00 ht (by simpa using hpt)
  have hu : ‖(b - a) / s‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]; linarith
  have hu1 : (b - a) / s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  refine ⟨g ((b - a) / s), g2 hu1, ?_, by rw [g3 _ hu1, mul_div_cancel₀ _ hsc]; ring⟩
  have h2 := pd_le g1 (fun x hx => (g2 hx).1) h00 hu1
  rw [g4, pd_zero] at h2
  exact le_of_pd_half hη htη (mem_ball_zero_iff.1 (g2 hu1).1) (h2.trans hu)

/-- The loss along `N` disks. -/
noncomputable def loss (N : ℕ) : ℝ → ℝ := (fun η => 3 / 8 * η ^ 2)^[N]

lemma loss_pos {N : ℕ} {η : ℝ} (hη : 0 < η) : 0 < loss N η := by
  induction N with
  | zero => exact hη
  | succ N ih => rw [loss, Function.iterate_succ_apply']; change 0 < 3 / 8 *
      (loss N η) ^ 2; positivity

/-- A chain of disks along a segment. -/
lemma CuspChart.along (h : CuspChart E e p) {s η : ℝ} (hs : 0 < s) (hη : 0 < η) {a b t : ℂ} (N : ℕ)
    (hN : ‖b - a‖ ≤ N * (s / 2)) (hcl : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ E, s ≤ ‖a + l * (b - a) - x‖)
    (ht : t ∈ ball (0 : ℂ) 1 \ {0}) (htη : ‖t‖ ≤ 1 - η) (hpt : p t = a) :
    ∃ t' ∈ ball (0 : ℂ) 1 \ {0}, ‖t'‖ ≤ 1 - loss N η ∧ p t' = b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have hba : b = a := by
      rw [Nat.cast_zero, zero_mul] at hN; exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hN
          (norm_nonneg _)))
    exact ⟨t, ht, htη, by rw [hpt, hba]⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have key : ∀ j ≤ N, ∃ t' ∈ ball (0 : ℂ) 1 \ {0}, ‖t'‖ ≤ 1 - loss j η ∧ p t' = a + ((j / N : ℝ)
      : ℂ) * (b - a) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨t, ht, htη, by simp [hpt]⟩
    | succ j ih =>
      intro hj
      obtain ⟨t', h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t'', k1, k2, k3⟩ := h.move hs (loss_pos (N := j) hη) (b := a + (((j + 1 : ℕ)
          / N : ℝ) : ℂ) * (b - a))
        (hcl (j / N) ⟨by positivity, by rw [div_le_one hNr]; exact_mod_cast (by omega : j ≤ N)⟩)
            h1 h2 h3 (by
          have e1 : a + (((j + 1 : ℕ) / N : ℝ) : ℂ) * (b - a) - (a + ((j / N : ℝ) : ℂ) * (b - a))
              = (b - a) / N := by
            push_cast; field_simp; ring
          rw [e1, norm_div, Complex.norm_natCast, div_le_iff₀ hNr]; linarith)
      refine ⟨t'', k1, ?_, k3⟩
      rw [loss, Function.iterate_succ_apply']; exact k2
  obtain ⟨t', h1, h2, h3⟩ := key N le_rfl
  exact ⟨t', h1, h2, by rw [h3, div_self hNr.ne']; simp⟩

/-- **The reach of a cusp chart.** If the points of `E` are at mutual distance at least `m`, then
each point `w` with
`|w - e| ≤ R m` and `dist(w, E) ≥ ε m` is `π_e(t)` with `|t| ≤ h`, where `h < 1` depends on `R`
and `ε` only. -/
theorem reach {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ ∀ (E : Set ℂ) (e : ℂ) (p : ℂ → ℂ) (m : ℝ), E.Finite → E.Nontrivial →
        e ∈ E → CuspChart E e p →
      0 < m → (∀ x ∈ E, ∀ y ∈ E, x ≠ y → m ≤ ‖x - y‖) → ∀ w : ℂ, ‖w - e‖ ≤ R * m → (∀ x ∈ E,
          ε * m ≤ ‖w - x‖) →
      ∃ t : ℂ, ‖t‖ ≤ h ∧ p t = w := by
  obtain ⟨s, hs, H⟩ := exists_path hR hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * R + 4) / (s / 2))
  rw [div_le_iff₀ (by positivity)] at hN
  have hη := loss_pos (N := N) (loss_pos (N := N) (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max (1 / 2) (1 - loss N (loss N (1 / 2))), by positivity, max_lt (by norm_num)
      (by linarith),
    fun E e p m hE hE' he h hm hsep w hw hwE => ?_⟩
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmn : ‖(m : ℂ)‖ = m := by rw [Complex.norm_real, Real.norm_of_nonneg hm.le]
  have hscale : ∀ u v : ℂ, ‖(e + m * u) - (e + m * v)‖ = m * ‖u - v‖ := fun u v => by
    rw [show (e + m * u) - (e + m * v) = m * (u - v) by ring, norm_mul, hmn]
  have hback : ∀ x : ℂ, e + m * ((x - e) / m) = x := fun x => by field_simp; ring
  obtain ⟨q, hq, hq1, hq2⟩ := H {u | e + m * u ∈ E} (fun x hx y hy hxy => by
      have h1 := hsep _ hx _ hy fun h => hxy (mul_left_cancel₀ hmc (add_left_cancel h))
      rw [hscale] at h1; nlinarith) (by simpa using he) ((w - e) / m) (by
      rw [norm_div, hmn, div_le_iff₀ hm]; exact hw) (fun x hx => by
      have h1 := hwE _ hx
      rw [← hback w, hscale, mul_comm] at h1
      exact le_of_mul_le_mul_left h1 hm)
  -- the start
  have hsp : m ≤ spacing E e := by
    rw [spacing, le_infDist (diff_nonempty hE' e)]
    rintro x ⟨hx, hxe⟩; rw [dist_eq_norm]; exact hsep e he x hx (Ne.symm hxe)
  obtain ⟨φ, -, hφ0, -, hφ1, -, hφ2⟩ := h.exists_inverse he (hm.trans_le hsp)
  have ha : ‖e + m * (1 / 2) - e‖ = m / 2 := by
    rw [add_sub_cancel_left, norm_mul, hmn]; norm_num; ring
  have ha' : e + m * (1 / 2) ∈ ball e (spacing E e) := by rw [mem_ball, dist_eq_norm, ha]; linarith
  have ht0 : φ (e + m * (1 / 2)) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨hφ0 ha', fun h0 => ?_⟩
    have h1 := hφ1 _ ha'
    rw [mem_singleton_iff.1 h0, h.zero] at h1
    have h2 := congrArg (fun z => ‖z - e‖) h1
    simp only [sub_self, norm_zero, ha] at h2; linarith
  have ht1 : ‖φ (e + m * (1 / 2))‖ ≤ 1 - 1 / 2 := by
    refine (hφ2 _ ha').trans ?_
    rw [ha, div_le_iff₀ (hm.trans_le hsp)]; linarith
  have hseg : ∀ a b : ℂ, ‖a‖ ≤ R + 1 → ‖b‖ ≤ R + 3 → ‖(e + m * b) - (e + m * a)‖ ≤ N * (s * m / 2)
      := fun a b h1 h2 => by
    rw [hscale]
    have := norm_sub_le b a
    calc _ ≤ m * (2 * R + 4) := by gcongr; linarith
      _ ≤ m * (N * (s / 2)) := by gcongr
      _ = _ := by ring
  have hcl : ∀ a b : ℂ, (∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ {u | e + m * u ∈ E}, s ≤ ‖a + l * (b - a)
      - x‖) →
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ E, s * m ≤ ‖(e + m * a) + l * ((e + m * b) - (e + m * a)) - x‖ :=
          fun a b h1 l hl x hx => by
    have h2 := h1 l hl ((x - e) / m) (by rw [mem_ofPred_eq, hback]; exact hx)
    rw [show (e + m * a) + l * ((e + m * b) - (e + m * a)) - x = (e + m * (a + l * (b - a)))
        - (e + m * ((x - e) / m)) by
      rw [hback]; ring, hscale, mul_comm]
    gcongr
  have hwn : ‖(w - e) / m‖ ≤ R := by rw [norm_div, hmn, div_le_iff₀ hm]; exact hw
  obtain ⟨t₁, k1, k2, k3⟩ := h.along (mul_pos hs hm) (by norm_num : (0 : ℝ) < 1 / 2) N
    (hseg (1 / 2) q (by norm_num; linarith) hq) (hcl _ _ hq1) ht0 ht1 (hφ1 _ ha')
  obtain ⟨t₂, j1, j2, j3⟩ := h.along (mul_pos hs hm) (loss_pos (N := N) (by norm_num : (0 : ℝ)
      < 1 / 2)) N
    (b := e + m * ((w - e) / m)) (by rw [norm_sub_rev]; exact hseg _ q (by linarith) hq)
        (fun l hl x hx => by
      have h1 := hcl _ _ hq2 (1 - l) ⟨by linarith [hl.2], by linarith [hl.1]⟩ x hx
      refine h1.trans (le_of_eq ?_)
      congr 1; push_cast; ring) k1 k2 k3
  exact ⟨t₂, j2.trans (le_max_right _ _), by rw [j3, hback]⟩

end PartT

section PartU

open Set Filter Topology Metric
open scoped Real ComplexConjugate

/-! ## 22. Proposition 3.5 -/

lemma lip_of_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {w : ℂ} {M : ℝ} (hM : ∀ u,
    ‖u‖ ≤ ‖w‖ + 1 → ‖F u‖ ≤ M) {z : ℂ}
    (hz : ‖z - w‖ < 1) : ‖F z - F w‖ ≤ 2 * M * ‖z - w‖ := by
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := F) (c := w) (R₁ := 1) (R₂ := 2 * M)
      hF.differentiableOn
    (fun u hu => by
      rw [mem_ball, dist_eq_norm] at hu
      have h1 := hM u (by have := norm_sub_norm_le u w; linarith)
      have h2 := hM w (by linarith)
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)) (mem_ball_iff_norm.2 hz)
  rwa [dist_eq_norm, dist_eq_norm, div_one] at h

/-- A pointwise limit of locally bounded entire functions is a locally uniform limit. -/
lemma tendsto_loc {𝒰 : Filter ℕ} [𝒰.NeBot] {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hF : ∀ k,
    Differentiable ℂ (F k))
    (hb : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ k in 𝒰, ∀ u, ‖u‖ ≤ R → ‖F k u‖ ≤ M) (hG : ∀ u, Tendsto (fun k => F
        k u) 𝒰 (𝓝 (G u))) :
    TendstoLocallyUniformlyOn F G 𝒰 univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε w _
  obtain ⟨M₀, hM₀⟩ := hb (‖w‖ + 1)
  set M := max M₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hL : ∀ᶠ k in 𝒰, ∀ z, ‖z - w‖ < 1 → ‖F k z - F k w‖ ≤ 2 * M * ‖z - w‖ := hM₀.mono fun k hk z
      hz =>
    lip_of_bound (hF k) (fun u hu => (hk u hu).trans (le_max_left _ _)) hz
  have hGL : ∀ z, ‖z - w‖ < 1 → ‖G z - G w‖ ≤ 2 * M * ‖z - w‖ := fun z hz =>
    le_of_tendsto ((hG z).sub (hG w)).norm (hL.mono fun k hk => hk z hz)
  set r := min 1 (ε / (8 * M)) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  refine ⟨ball w r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr0), ?_⟩
  have h1 : ∀ᶠ k in 𝒰, ‖F k w - G w‖ < ε / 4 := by
    have := (hG w).eventually (ball_mem_nhds (G w) (by positivity : 0 < ε / 4))
    filter_upwards [this] with k hk; rw [← dist_eq_norm]; exact hk
  filter_upwards [hL, h1] with k h2 h3 z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hz1 : ‖z - w‖ < 1 := hz.trans_le (min_le_left _ _)
  have hz2 : 2 * M * ‖z - w‖ ≤ ε / 4 := by
    have : ‖z - w‖ ≤ ε / (8 * M) := (hz.trans_le (min_le_right _ _)).le
    calc _ ≤ 2 * M * (ε / (8 * M)) := by gcongr
      _ = _ := by field_simp; norm_num
  have h4 := h2 z hz1
  have h5 := hGL z hz1
  rw [dist_eq_norm, show G z - F k z = (G z - G w) - (F k w - G w) - (F k z - F k w) by ring]
  have h6 := norm_sub_le ((G z - G w) - (F k w - G w)) (F k z - F k w)
  have h7 := norm_sub_le (G z - G w) (F k w - G w)
  linarith

lemma exists_pow_near_one {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ∃ m : ℕ → ℕ, (∀ j, 1 ≤ m j) ∧ Tendsto (fun j =>
    ξ ^ m j) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x :=
      fun k : ℕ => ξ ^ k)
    fun k => by simp [hξ]
  have ha' : Tendsto (fun j => ξ ^ φ j) atTop (𝓝 a) := ha
  refine ⟨fun j => φ (j + 1) - φ j, fun j => by have := hφ (Nat.lt_add_one j); simp only; omega, ?_⟩
  have h1 := ((ha'.comp (tendsto_add_atTop_nat 1)).sub ha').norm
  rw [sub_self, norm_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h1.congr fun j => ?_
  have h2 := hφ (Nat.lt_add_one j)
  have h3 : ξ ^ φ (j + 1) = ξ ^ φ j * ξ ^ (φ (j + 1) - φ j) :=
      by rw [← pow_add]; congr 1; have : φ j < φ (j + 1) := h2; omega
  simp only [Function.comp_apply]
  rw [h3, show ξ ^ φ j * ξ ^ (φ (j + 1) - φ j) - ξ ^ φ j = ξ ^ φ j * (ξ ^ (φ (j + 1) - φ j) - 1)
      by ring, norm_mul, norm_pow,
    hξ, one_pow, one_mul]

/-- The last step of Proposition 3.5: an entire function with `G⁻¹(0) = {0}`, `G⁻¹(1) = {1}` and
`|G' 0| = 1` has
`G' 0 = 1`. (The paper uses the great Picard theorem; here the cusp chart of `ℂ \ {0, 1}` shows
that `G` is
injective, and the growth theorem that it is linear.) -/
lemma entire_rigid (hU : Uniformization) {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h0 : G 0 = 0)
    (h1 : G 1 = 1)
    (hd : ‖deriv G 0‖ = 1) (hz : ∀ w, G w = 0 → w = 0) (ho : ∀ w, G w = 1 → w = 1) : deriv G 0 =
        1 := by
  obtain ⟨p, hp⟩ := hU.chart {0, 1} pair_finite pair_nontrivial 0 (by simp)
  set ξ := deriv G 0
  obtain ⟨Φ, f1, f2, -, f4, f5, -, -, f8⟩ := hp.compare (by simp) (f := fun t => G (p t))
    (hG.comp_differentiableOn hp.diff) (by simp only [hp.zero, h0]) fun t ht ht0 hm => by
      rcases hm with hm | hm
      · exact hp.maps t ht ht0 (Or.inl (hz _ hm))
      · exact hp.maps t ht ht0 (Or.inr (ho _ hm))
  have hdf : deriv (fun t => G (p t)) 0 = ξ * deriv p 0 := by
    have h2 : HasDerivAt G ξ (p 0) := by rw [hp.zero]; exact (hG 0).hasDerivAt
    exact (h2.comp 0 hp.hasDerivAt).deriv
  have hΦd : deriv Φ 0 = ξ := mul_left_cancel₀ hp.deriv_ne (by rw [← f8, hdf, mul_comm])
  obtain ⟨ζ, -, hζ2⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' (R₂ := 1) f1
    (by rw [f5]; exact f2.mono_right ball_subset_closedBall) ⟨0, h00,
        by rw [dslope_same, hΦd, hd]; simp⟩
  have hΦζ : ∀ t ∈ ball (0 : ℂ) 1, Φ t = t * ζ := fun t ht => by
    have := hζ2 ht
    simp only [f5, sub_zero, smul_eq_mul, zero_add] at this; exact this
  have hζ : ζ = ξ := by
    have h2 : HasDerivAt Φ ζ 0 := by
      have h3 : HasDerivAt (fun t : ℂ => t * ζ) ζ 0 :=
        by simpa using (hasDerivAt_id' (0 : ℂ)).mul_const ζ
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using hΦζ t ht
    rw [← hΦd, h2.deriv]
  have hstep : ∀ t ∈ ball (0 : ℂ) 1, G (p t) = p (ξ * t) := fun t ht => by
    rw [← f4 t ht, hΦζ t ht, hζ, mul_comm]
  have hrot : ∀ (m : ℕ), ∀ t ∈ ball (0 : ℂ) 1, ξ ^ m * t ∈ ball (0 : ℂ) 1 := fun m t ht => by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, hd, one_pow, one_mul]; exact mem_ball_zero_iff.1 ht
  have hiter : ∀ (m : ℕ), ∀ t ∈ ball (0 : ℂ) 1, G^[m] (p t) = p (ξ ^ m * t) := fun m => by
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      rw [Function.iterate_succ_apply', ih t ht, hstep _ (hrot m t ht)]; congr 1; ring
  obtain ⟨m, hm1, hm⟩ := exists_pow_near_one hd
  have hlim : ∀ t ∈ ball (0 : ℂ) 1, Tendsto (fun j => G^[m j] (p t)) atTop (𝓝 (p t)) :=
      fun t ht => by
    simp only [hiter _ t ht]
    have h2 : Tendsto (fun j => ξ ^ m j * t) atTop (𝓝 t) := by simpa using hm.mul_const t
    exact (hp.analyticAt ht).continuousAt.tendsto.comp h2
  have hsurj : ∀ w : ℂ, w ≠ 1 → ∃ t ∈ ball (0 : ℂ) 1, p t = w := fun w hw => by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, h00, hp.zero⟩
    · obtain ⟨t, ht, -, h2⟩ := hp.surj (isPathConnected_compl pair_finite) (v := w) (by simp [hw,
        hw0])
      exact ⟨t, ht, h2⟩
  have hinj : Function.Injective G := fun w₁ w₂ hw => by
    by_cases a1 : w₁ = 1
    · rw [a1, h1] at hw; rw [a1, ho _ hw.symm]
    by_cases a2 : w₂ = 1
    · rw [a2, h1] at hw; rw [a2, ho _ hw]
    obtain ⟨t₁, ht₁, rfl⟩ := hsurj w₁ a1
    obtain ⟨t₂, ht₂, rfl⟩ := hsurj w₂ a2
    refine tendsto_nhds_unique (hlim t₁ ht₁) ((hlim t₂ ht₂).congr fun j => ?_)
    obtain ⟨i, hi⟩ : ∃ i, m j = i + 1 := ⟨m j - 1, by have := hm1 j; omega⟩
    rw [hi, Function.iterate_succ_apply, Function.iterate_succ_apply, hw]
  -- linearity
  have hbound : ∀ R : ℝ, 2 < R → ‖1 - ξ‖ ≤ 10 / R := fun R hR => by
    have hR0 : 0 < R := by linarith
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    have hRn : ‖(1 : ℂ) / R‖ = 1 / R := by rw [norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hR0.le]
    have h2 := koebe_second (f := fun u => G (R * u)) (hG.comp (by fun_prop)).differentiableOn
      (fun x _ y _ hxy => mul_left_cancel₀ hRc (hinj hxy)) (u := 1 / R) (by
        rw [hRn, div_lt_div_iff₀ hR0 two_pos]; linarith)
    have h3 : HasDerivAt (fun u => G (R * u)) (ξ * R) 0 := by
      refine HasDerivAt.comp (h₂ := G) 0 (by rw [mul_zero]; exact (hG 0).hasDerivAt) ?_
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ)
    rw [h3.deriv, mul_zero, h0, mul_div_cancel₀ _ hRc, h1, sub_zero, mul_assoc, mul_div_cancel₀ _
        hRc, mul_one, hRn,
      norm_mul, hd, Complex.norm_real, Real.norm_of_nonneg hR0.le] at h2
    refine h2.trans (le_of_eq ?_); field_simp
  have h2 : ‖1 - ξ‖ ≤ 0 := by
    refine ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => 10 / R)
        atTop (𝓝 0)) ?_
    filter_upwards [eventually_gt_atTop 2] with R hR using hbound R hR
  exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h2 (norm_nonneg _)))).symm

/-- The return map, seen from the chart at `b_i`, when the costs are small. The constants depend
on `R` and `ε` only. -/
lemma return_bound (hU : Uniformization) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ C c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (m : ℝ), Cycle c n b → 2 ≤ n → (∀
        i, b i ≠ 0) →
      c ∉ orb n b → ∑ i ∈ Finset.range n, cost (orb n b) (orb n b ∪ {c}) (b i) ≤ δ → |Real.log
          ‖mult n b‖| ≤ δ → 0 < m →
      (∀ x ∈ orb n b, ∀ y ∈ orb n b, x ≠ y → m ≤ ‖x - y‖) → ∀ i i', ‖b i - b i'‖ = m → ∀ w : ℂ,
          ‖w - b i‖ ≤ R * m →
      (∀ x ∈ orb n b, ε * m ≤ ‖w - x‖) →
      ‖(fun z => z ^ 2 + c)^[n] w - b i‖ ≤ C * m ∧ c₀ * m ≤ ‖(fun z => z ^ 2 + c)^[n] w - b i'‖ :=
          by
  obtain ⟨h, hh0, hh1, H⟩ := reach hR hε
  set h₁ := (1 + h) / 2 with hh₁
  have h₁1 : h₁ < 1 := by rw [hh₁]; linarith
  have h₁0 : 0 < h₁ := by positivity
  obtain ⟨δ, hδ, Q⟩ := prop_3_4_quant hU h₁0 h₁1 (ε := (1 - h) / 2) (by linarith)
  obtain ⟨C, c₀, hC, hc₀, L⟩ := lemma_2_3 hU h₁0 h₁1
  refine ⟨C, c₀, δ, hc₀, hδ, fun c n b m hCy hn hb hc hκ hμ hm hsep i i' hii w hw hwE => ?_⟩
  have hAd := added_orb hCy hn hc
  have hchart : ∀ x ∈ (orb n b : Set ℂ), ∃ p, CuspChart (orb n b) x p := fun x hx => hU.chart _
      hAd.fin hAd.nontriv x hx
  choose! pr hpr using hchart
  have hbi := hAd.cycle i
  obtain ⟨t, ht, htw⟩ := H (orb n b) (b i) (pr (b i)) m hAd.fin hAd.nontriv hbi (hpr _ hbi)
      hm hsep w hw hwE
  obtain ⟨-, Q'⟩ := Q c n b (orb n b) {c} pr hCy hb hAd (fun i => hpr _ (hAd.cycle i)) hκ hμ
  obtain ⟨Φ, ζ, z1, -, -, -, z5, z6, -⟩ := Q' i n (by omega) le_rfl
  have hth : t ∈ ball (0 : ℂ) h₁ := mem_ball_zero_iff.2 (by rw [hh₁]; linarith)
  have hret := z5 t hth
  rw [htw, hCy.per] at hret
  have hΦ : ‖Φ t‖ ≤ h₁ := by
    have h1 := z6 t hth
    have h2 := norm_sub_norm_le (Φ t) (ζ * t)
    rw [norm_mul, z1, one_mul] at h2
    have h3 := norm_nonneg (deriv Φ t - ζ)
    rw [hh₁]; linarith
  have hne : b i' ≠ b i := fun h => by rw [h, sub_self, norm_zero] at hii; linarith
  obtain ⟨k1, k2⟩ := L _ hAd.fin hAd.nontriv (b i) hbi _ (hpr _ hbi) _ hΦ
  rw [← hret] at k1 k2
  have h4 := spacing_le (hAd.cycle i') hne
  rw [norm_sub_rev, hii] at h4
  constructor
  · exact k1.trans (by gcongr)
  · have := k2 _ (hAd.cycle i') hne
    rwa [hii] at this
/-- The limit argument in the proof of Proposition 3.5, for the normalized return maps `F k` and
the normalized cycles
`A k`. -/
lemma limit_contradiction (hU : Uniformization) {δ : ℝ} (hδ : 0 < δ) {F : ℕ → ℂ → ℂ}
    {A : ℕ → Set ℂ} {μ : ℕ → ℂ} {θ : ℕ → ℝ}
    (hθt : Tendsto θ atTop (𝓝 0)) (hFd : ∀ k, Differentiable ℂ (F k)) (hFfix : ∀ k, ∀ u ∈ A k,
        F k u = u)
    (hA0 : ∀ k, (0 : ℂ) ∈ A k) (hA1 : ∀ k, (1 : ℂ) ∈ A k) (hFd0 : ∀ k, deriv (F k) 0 = μ k)
    (hμ1 : ∀ k, |‖μ k‖ - 1| < θ k) (hμ2 : ∀ k, δ ≤ ‖μ k - 1‖)
    (hsep1 : ∀ k, ∀ u ∈ A k, ∀ v ∈ A k, u ≠ v → 1 ≤ ‖u - v‖)
    (hK2 : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop, ∀ u : ℂ, ‖u‖ ≤ R →
      (∀ v ∈ A k, ε ≤ ‖u - v‖) → ‖F k u‖ ≤ C ∧ c₀ ≤ ‖F k u‖ ∧ c₀ ≤ ‖F k u - 1‖) : False := by
  have hF0 : ∀ k, F k 0 = 0 := fun k => hFfix k 0 (hA0 k)
  have hF1 : ∀ k, F k 1 = 1 := fun k => hFfix k 1 (hA1 k)
  have hLB : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ u, ‖u‖ ≤ R → ‖F k u‖ ≤ M := by
    intro R
    obtain ⟨C, c₀, -, H⟩ := hK2 (|R| + 1) (by positivity) (1 / 4) (by norm_num)
    refine ⟨C, H.mono fun k hk u hu => ?_⟩
    have huR : ‖u‖ ≤ |R| := hu.trans (le_abs_self R)
    by_cases hcl : ∀ v, v ∈ A k → 1 / 4 ≤ ‖u - v‖
    · exact (hk u (by linarith) hcl).1
    push Not at hcl
    obtain ⟨v, hv, huv⟩ := hcl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball v (1 / 4)) isBounded_ball
      (hFd k).diffContOnCl (fun z hz => ?_) (subset_closure (mem_ball_iff_norm.2 huv))
    rw [frontier_ball v (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hz
    refine (hk z ?_ fun v' hv' => ?_).1
    · have h1 := norm_sub_norm_le z v
      have h2 := norm_sub_norm_le v u
      rw [norm_sub_rev] at h2; linarith
    · rcases eq_or_ne v' v with rfl | hne
      · exact hz.ge
      · have h1 := hsep1 k v' hv' v hv hne
        have h2 := norm_sub_le_norm_sub_add_norm_sub v' z v
        rw [norm_sub_rev v' z] at h2; linarith
  -- the limit along an ultrafilter
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ with h𝒰
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hLB' : ∀ R : ℝ, ∃ M : ℝ, ∀ᶠ k in (𝒰 : Filter ℕ), ∀ u, ‖u‖ ≤ R → ‖F k u‖ ≤ M := fun R => by
    obtain ⟨M, hM⟩ := hLB R; exact ⟨M, h𝒰le hM⟩
  have hlim : ∀ u, ∃ g, Tendsto (fun k => F k u) 𝒰 (𝓝 g) := fun u => by
    obtain ⟨M, hM⟩ := hLB' ‖u‖
    obtain ⟨g, -, hg⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds' (𝒰.map fun k => F k
        u)
      (hM.mono fun k hk => mem_closedBall_zero_iff.2 (hk u le_rfl))
    exact ⟨g, hg⟩
  choose G hG using hlim
  have hloc := tendsto_loc hFd hLB' hG
  have hGd : Differentiable ℂ G := differentiableOn_univ.1
    (hloc.differentiableOn (Eventually.of_forall fun k => (hFd k).differentiableOn) isOpen_univ)
  have hG0 : G 0 = 0 := tendsto_nhds_unique (hG 0) (by simp only [hF0]; exact tendsto_const_nhds)
  have hG1 : G 1 = 1 := tendsto_nhds_unique (hG 1) (by simp only [hF1]; exact tendsto_const_nhds)
  have hder : Tendsto (fun k => μ k) 𝒰 (𝓝 (deriv G 0)) := by
    have h1 := (hloc.deriv (Eventually.of_forall fun k => (hFd k).differentiableOn)
        isOpen_univ).tendsto_at (mem_univ 0)
    refine h1.congr fun k => ?_
    rw [Function.comp_apply, hFd0]
  have hdn1 : ‖deriv G 0‖ = 1 := by
    have h3 : Tendsto (fun k => ‖μ k‖) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hμ1 k).le) hθt
    exact tendsto_nhds_unique hder.norm (h3.mono_left h𝒰le)
  have hdδ : δ ≤ ‖deriv G 0 - 1‖ := ge_of_tendsto (hder.sub_const 1).norm (Eventually.of_forall hμ2)
  -- the dichotomy
  have hdich : ∀ w, G w = w ∨ (G w ≠ 0 ∧ G w ≠ 1) := fun w => by
    by_cases hcl : ∃ ε > 0, ∀ᶠ k in (𝒰 : Filter ℕ), ∀ v, v ∈ A k → ε ≤ ‖w - v‖
    · right
      obtain ⟨ε, hε, h1⟩ := hcl
      obtain ⟨C, c₀, hc₀, h2⟩ := hK2 ‖w‖ (norm_nonneg w) ε hε
      have h3 : ∀ᶠ k in (𝒰 : Filter ℕ), c₀ ≤ ‖F k w‖ ∧ c₀ ≤ ‖F k w - 1‖ := by
        filter_upwards [h1, h𝒰le h2] with k h4 h5 using (h5 w le_rfl h4).2
      have h4 := ge_of_tendsto (hG w).norm (h3.mono fun _ h => h.1)
      have h5 := ge_of_tendsto ((hG w).sub_const 1).norm (h3.mono fun _ h => h.2)
      constructor
      · intro h; rw [h, norm_zero] at h4; linarith
      · intro h; rw [h, sub_self, norm_zero] at h5; linarith
    · left
      push Not at hcl
      obtain ⟨M₀, hM₀⟩ := hLB' (‖w‖ + 1)
      set M := max M₀ 0
      have hM0 : 0 ≤ M := le_max_right _ _
      have key : ∀ ε > 0, ε < 1 → ‖G w - w‖ ≤ (2 * M + 1) * ε := fun ε hε hε1 => by
        have h1 := hcl ε hε
        have h2 : ∀ᶠ k in (𝒰 : Filter ℕ), ∃ v, v ∈ A k ∧ ‖w - v‖ < ε := h1
        refine le_of_tendsto ((hG w).sub_const w).norm ?_
        filter_upwards [h2, hM₀] with k ⟨v, hv, hvw⟩ h4
        rw [norm_sub_rev] at hvw
        have h5 := lip_of_bound (hFd k) (w := w) (fun u hu => (h4 u hu).trans (le_max_left M₀ 0))
            (hvw.trans hε1)
        rw [hFfix k v hv, norm_sub_rev] at h5
        have h6 := norm_sub_le_norm_sub_add_norm_sub (F k w) v w
        have h7 : 2 * M * ‖v - w‖ ≤ 2 * M * ε := by gcongr
        linarith
      have h8 : ‖G w - w‖ ≤ 0 := by
        have h9 : Tendsto (fun ε : ℝ => (2 * M + 1) * ε) (𝓝[>] 0) (𝓝 0) := by
          have : ContinuousAt (fun ε : ℝ => (2 * M + 1) * ε) 0 := by fun_prop
          simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        refine ge_of_tendsto h9 ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
            with ε h1 h2 using key ε h1 h2
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h8 (norm_nonneg _)))
  have hfin := entire_rigid hU hGd hG0 hG1 hdn1 (fun w hw => by
      rcases hdich w with h | h
      · rw [← h, hw]
      · exact absurd hw h.1) fun w hw => by
      rcases hdich w with h | h
      · rw [← h, hw]
      · exact absurd hw h.2
  rw [hfin, sub_self, norm_zero] at hdδ
  linarith

section Normalized

variable {c : ℂ} {n : ℕ} {b : ℕ → ℂ} {i i' : ℕ}

/-- The return map `P^n` with `b_i`, `b_{i'}` placed at `0`, `1`. -/
noncomputable def nret (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (i i' : ℕ) (u : ℂ) : ℂ :=
  ((fun z => z ^ 2 + c)^[n] (b i + (b i' - b i) * u) - b i) / (b i' - b i)

/-- The points of the cycle in the same coordinate. -/
def npts (n : ℕ) (b : ℕ → ℂ) (i i' : ℕ) : Set ℂ := {v | b i + (b i' - b i) * v ∈ orb n b}

lemma nret_diff : Differentiable ℂ (nret c n b i i') := by
  have h1 : Differentiable ℂ (fun z : ℂ => z ^ 2 + c)^[n] := (by fun_prop : Differentiable ℂ fun z
      : ℂ => z ^ 2 + c).iterate _
  exact ((h1.comp (by fun_prop : Differentiable ℂ fun u : ℂ => b i + (b i' - b i)
      * u)).sub_const _).div_const _

lemma nret_fix (hC : Cycle c n b) (hii : b i ≠ b i') : ∀ u ∈ npts n b i i', nret c n b i i' u =
    u := fun u hu => by
  have hu' : b i + (b i' - b i) * u ∈ orb n b := hu
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hu'
  have h1 := (hasDerivAt_iterate_cycle hC j n).2
  rw [hC.per, hj] at h1
  rw [nret, h1, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.2 hii.symm)]

lemma deriv_affine {P : ℂ → ℂ} {x d μ : ℂ} (hd : d ≠ 0) (h : HasDerivAt P μ x) :
    deriv (fun u => (P (x + d * u) - x) / d) 0 = μ := by
  have h1 : HasDerivAt P μ (x + d * 0) := by rwa [mul_zero, add_zero]
  have h0 : HasDerivAt (fun u : ℂ => x + d * u) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul d).const_add x
  have h2 : HasDerivAt (fun u => P (x + d * u)) (μ * d) 0 := HasDerivAt.comp (h₂ := P) 0 h1 h0
  have h3 : HasDerivAt (fun u => (P (x + d * u) - x) / d) (μ * d / d) 0 := (h2.sub_const
      x).div_const d
  rw [h3.deriv, mul_div_cancel_right₀ _ hd]

lemma nret_deriv (hC : Cycle c n b) (hb : ∀ i, b i ≠ 0) (hii : b i ≠ b i') : deriv (nret c n b i
    i') 0 = mult n b := by
  have h1 := (hasDerivAt_iterate_cycle hC i n).1
  rw [prod_period hC hb i] at h1
  exact deriv_affine (sub_ne_zero.2 hii.symm) h1

lemma npts_sep (hii : b i ≠ b i') (hmin : ∀ x ∈ orb n b, ∀ y ∈ orb n b, x ≠ y → ‖b i - b i'‖ ≤ ‖x
    - y‖) :
    ∀ u ∈ npts n b i i', ∀ v ∈ npts n b i i', u ≠ v → 1 ≤ ‖u - v‖ := fun u hu v hv huv => by
  have hd0 : b i' - b i ≠ 0 := sub_ne_zero.2 hii.symm
  have h1 := hmin _ hu _ hv fun h => huv (mul_left_cancel₀ hd0 (add_left_cancel h))
  rw [norm_sub_rev (b i), show b i + (b i' - b i) * u - (b i + (b i' - b i) * v) = (b i' - b i)
      * (u - v) by ring, norm_mul] at h1
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact h1) (norm_pos_iff.2 hd0)

lemma nret_bound (hU : Uniformization) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ C c₀ δ : ℝ, 0 < c₀ ∧ 0 < δ ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (i i' : ℕ),
        Cycle c n b → 2 ≤ n → (∀ i, b i ≠ 0) →
      c ∉ orb n b → ∑ i ∈ Finset.range n, cost (orb n b) (orb n b ∪ {c}) (b i)
          ≤ δ → |Real.log ‖mult n b‖| ≤ δ → b i ≠ b i' →
      (∀ x ∈ orb n b, ∀ y ∈ orb n b, x ≠ y → ‖b i - b i'‖ ≤ ‖x - y‖) → ∀ u : ℂ, ‖u‖ ≤ R →
      (∀ v ∈ npts n b i i', ε ≤ ‖u - v‖) →
      ‖nret c n b i i' u‖ ≤ C ∧ c₀ ≤ ‖nret c n b i i' u‖ ∧ c₀ ≤ ‖nret c n b i i' u - 1‖ := by
  obtain ⟨C, c₀, δ₁, hc₀, hδ₁, H⟩ := return_bound hU (R := R + 1) (by linarith) hε
  refine ⟨C, c₀, δ₁, hc₀, hδ₁, fun c n b i i' hC hn hb hc h1 h2 hii hmin u hu huE => ?_⟩
  have hd0 : b i' - b i ≠ 0 := sub_ne_zero.2 hii.symm
  have hdp : 0 < ‖b i - b i'‖ := norm_pos_iff.2 (sub_ne_zero.2 hii)
  have hdn : ‖b i' - b i‖ = ‖b i - b i'‖ := norm_sub_rev _ _
  have hback : ∀ y, b i + (b i' - b i) * ((y - b i) / (b i' - b i)) = y :=
      fun y => by rw [mul_div_cancel₀ _ hd0]; ring
  have hcl : ∀ y ∈ orb n b, ε * ‖b i - b i'‖ ≤ ‖b i + (b i' - b i) * u - y‖ := fun y hy => by
    have h3 := huE ((y - b i) / (b i' - b i)) (by change _ ∈ orb n b; rw [hback]; exact hy)
    have h4 : b i + (b i' - b i) * u - y = (b i' - b i) * (u - (y - b i) / (b i' - b i)) := by
      rw [mul_sub, mul_div_cancel₀ _ hd0]; ring
    rw [h4, norm_mul, hdn, mul_comm]
    gcongr
  have k1 := H c n b _ hC hn hb hc h1 h2 hdp hmin i i' rfl (b i + (b i' - b i) * u) (by
    rw [add_sub_cancel_left, norm_mul, hdn, mul_comm]; gcongr; linarith) hcl
  have k2 := H c n b _ hC hn hb hc h1 h2 hdp hmin i' i hdn (b i + (b i' - b i) * u) (by
    rw [show b i + (b i' - b i) * u - b i' = (b i' - b i) * (u - 1) by ring, norm_mul,
        hdn, mul_comm]
    gcongr; exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)) hcl
  have e2 : nret c n b i i' u - 1 = ((fun z => z ^ 2 + c)^[n] (b i + (b i' - b i) * u)
      - b i') / (b i' - b i) := by
    rw [nret, div_sub_one hd0]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [nret, norm_div, hdn, div_le_iff₀ hdp]; exact k1.1
  · rw [nret, norm_div, hdn, le_div_iff₀ hdp]; exact k2.2
  · rw [e2, norm_div, hdn, le_div_iff₀ hdp]; exact k1.2

lemma closest_pair (hC : Cycle c n b) (hn : 2 ≤ n) : ∃ i i', b i ≠ b i' ∧ ∀ x ∈ orb n b,
    ∀ y ∈ orb n b, x ≠ y →
    ‖b i - b i'‖ ≤ ‖x - y‖ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := orb_nontrivial hC hn
  obtain ⟨⟨u, v⟩, h1, h2⟩ := (orb n b).offDiag.exists_min_image (fun q => ‖q.1 - q.2‖)
    ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩⟩
  obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.1 h1
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨i, i', huv, fun x hx y hy hxy => h2 (x, y) (Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩)⟩

/-- If `c` is not seen, the costs of adding `c` to the cycle are small. -/
lemma sum_cost_small (hU : Uniformization) {η : ℝ} (hη : 0 < η) : ∃ a < 1, ∀ (c : ℂ) (n : ℕ)
    (b : ℕ → ℂ), Cycle c n b → 2 ≤ n →
    c ∉ orb n b → (∀ j p, CuspChart (orb n b) (b j) p → ∀ t : ℂ, ‖t‖ ≤ a → p t ≠ c) →
    ∑ i ∈ Finset.range n, cost (orb n b) (orb n b ∪ {c}) (b i) ≤ η := by
  obtain ⟨a, -, ha1, ha⟩ := prop_3_2_quant hU hη
  refine ⟨a, ha1, fun c n b hC hn hc hun => ?_⟩
  have h5 := ha (orb n b) (orb n b) (orb_nontrivial hC hn) subset_rfl c hc fun e he p hp t ht hpt
      => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact hun j p hp t (mem_ball_zero_iff.1 ht).le hpt
  rw [union_singleton]
  refine le_trans (le_of_eq ?_) h5
  exact (Finset.sum_image fun x hx y hy hxy => hC.inj (Finset.mem_range.1 hx) (Finset.mem_range.1
      hy) hxy).symm

end Normalized

/-- **Proposition 3.5** (`d = 2`). For every `δ > 0` there are `ε, θ ∈ (0, 1/2)`, independent of
the period, such that for
every cycle of exact period `n ≥ 2` with `||μ| - 1| < ε` and `|μ - 1| ≥ δ` the critical value `c`
is `π_{b_j}(t)` for
some `j` and some `|t| ≤ 1 - θ`. -/
theorem prop_3_5 (hU : Uniformization) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε θ : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < θ ∧ θ < 1 / 2 ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ),
        Cycle c n b → 2 ≤ n →
      |‖mult n b‖ - 1| < ε → δ ≤ ‖mult n b - 1‖ →
      ∃ j p, CuspChart (orb n b) (b j) p ∧ ∃ t : ℂ, ‖t‖ ≤ 1 - θ ∧ p t = c := by
  by_contra hcon
  push Not at hcon
  have hθ0 : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 3) := fun k => by positivity
  have hθ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 3) < 1 / 2 := fun k => by
    rw [div_lt_div_iff₀ (by positivity) two_pos]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hθt : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose c n b hC hn hμ1 hμ2 hun using fun k : ℕ => hcon _ _ (hθ0 k) (hθ1 k) (hθ0 k) (hθ1 k)
  have hμn : ∀ k, mult (n k) (b k) ≠ 0 := fun k h => by
    have h1 := hμ1 k
    rw [h, norm_zero, zero_sub, abs_neg, abs_one] at h1; linarith [hθ1 k]
  have hb : ∀ k i, b k i ≠ 0 := fun k i => by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (mem_orb (hC k) (i := i))
    have := Finset.prod_ne_zero_iff.1 (hμn k) j hj
    rw [← hji]; exact right_ne_zero_of_mul this
  have hc : ∀ k, c k ∉ orb (n k) (b k) := fun k hm => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hm
    obtain ⟨p, hp⟩ := hU.chart _ (Finset.finite_toSet _) (orb_nontrivial (hC k) (hn k))
        _ (mem_orb (hC k) (i := j))
    exact hun k j p hp 0 (by rw [norm_zero]; linarith [hθ1 k]) (by rw [hp.zero, hj])
  have hlog : Tendsto (fun k => |Real.log ‖mult (n k) (b k)‖|) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => ‖mult (n k) (b k)‖) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hμ1 k).le) hθt
    have h4 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h3).abs
    rw [Real.log_one, abs_zero] at h4; exact h4
  choose i i' hii hmin using fun k => closest_pair (hC k) (hn k)
  refine limit_contradiction hU hδ (F := fun k => nret (c k) (n k) (b k) (i k) (i' k))
    (A := fun k => npts (n k) (b k) (i k) (i' k)) hθt (fun k => nret_diff) (fun k => nret_fix (hC
        k) (hii k))
    (fun k => ?_) (fun k => ?_) (fun k => nret_deriv (hC k) (hb k) (hii k)) hμ1 hμ2 (fun k =>
        npts_sep (hii k) (hmin k))
    fun R hR ε hε => ?_
  · change _ ∈ orb (n k) (b k); rw [mul_zero, add_zero]; exact mem_orb (hC k)
  · change _ ∈ orb (n k) (b k); rw [mul_one, add_sub_cancel]; exact mem_orb (hC k)
  · obtain ⟨C, c₀, δ₁, hc₀, hδ₁, H⟩ := nret_bound hU hR hε
    obtain ⟨a, ha1, ha⟩ := sum_cost_small hU hδ₁
    refine ⟨C, c₀, hc₀, ?_⟩
    filter_upwards [hlog.eventually_lt_const hδ₁, hθt.eventually_lt_const (sub_pos.2 ha1)]
        with k h1 h2
    exact H (c k) (n k) (b k) (i k) (i' k) (hC k) (hn k) (hb k) (hc k)
      (ha _ _ _ (hC k) (hn k) (hc k) fun j p hp t ht => hun k j p hp t (by linarith))
          h1.le (hii k) (hmin k)

/-! ## 23. The hypotheses on cycles are satisfiable -/

end PartU

end MLC.Cusp
