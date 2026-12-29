/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.PositiveRayNeighborhood
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Geometry.ParameterOrientedSaddleChart
public import LeanPool.Hilbert16.Proof.Geometry.NormalizedPositiveCurve

/-! # Signed local trajectories at a saddle -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

private theorem signed_opposite_eigenvector {F : Plane → Plane} {a : Plane} {ε lam : ℝ}
    (hε : ε * ε = 1) (hF : DifferentiableAt ℝ F a) (hpositive : 0 < ε * lam)
    (h : ∃ (r : ℝ) (w : Plane), lam * r < 0 ∧ w ≠ 0 ∧ fderiv ℝ F a w = r • w) :
    ∃ (r : ℝ) (w : Plane), r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (fun z ↦ ε • F z) a w = r • w := by
  obtain ⟨r, w, hr, hw, heig⟩ := h
  have hprod : (ε * lam) * (ε * r) < 0 := by
    calc
      (ε * lam) * (ε * r) = (ε * ε) * (lam * r) := by ring
      _ < 0 := by simpa only [hε, one_mul] using hr
  refine ⟨ε * r, w, (by nlinarith), hw, ?_⟩
  rw [fderiv_fun_const_smul hF]
  simp only [smul_apply, heig, smul_smul]

private theorem exists_separating_radii (S : SignedSection) {a : Plane} {R : ℝ} (hR : 0 < R)
    (hSa : S.parametrization 0 ≠ a) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ R ∧ 0 < δ ∧ δ < S.radius ∧
      Disjoint (Metric.ball a r) (S.parametrization '' Icc (-δ) δ) := by
  have hS0 : (0 : ℝ) ∈ Ioo (-S.radius) S.radius :=
    ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  let r := min R (dist (S.parametrization 0) a / 2)
  have hr : 0 < r := lt_min hR (half_pos (dist_pos.mpr hSa))
  have hrSa : r < dist (S.parametrization 0) a :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (dist_pos.mpr hSa))
  have hSc : ContinuousAt S.parametrization 0 :=
    S.parametrization_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hS0)
  obtain ⟨D, hD, hDavoid⟩ := Metric.eventually_nhds_iff.mp
    ((hSc.dist (continuousAt_const (y := a))).eventually (Ioi_mem_nhds hrSa))
  let δ := min D S.radius / 2
  have hδ : 0 < δ := half_pos (lt_min hD S.radius_pos)
  have hδD : δ < D := (half_lt_self (lt_min hD S.radius_pos)).trans_le (min_le_left _ _)
  have hδS : δ < S.radius :=
    (half_lt_self (lt_min hD S.radius_pos)).trans_le (min_le_right _ _)
  refine ⟨r, δ, hr, min_le_left _ _, hδ, hδS, Set.disjoint_left.mpr ?_⟩
  rintro z hz ⟨s, hs, rfl⟩
  have hsD : dist s 0 < D := by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hs).trans_lt hδD
  exact (not_lt_of_ge (hDavoid hsD).le) hz

/-- Smooth local seeds on one signed saddle half-branch, before finite transport.
Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.2 lines 205–213,
§2.3 lines 232–250, §2.4 lines 265–267; PROOF_ROUTE Section 2 items 3–4.
DAG node: G11D_SignedSaddleLocalSeeds. This expands the source's local invariant-manifold
step; it assumes no second saddle, connection, section transversality, or finite passage.

Proof: put X=εV. Opposite-sign eigenvectors are independent, so they diagonalize its
planar derivative, with positive eigenvalue ε*rate. Transfer Q and Plane by continuous
linear equivalences to the spaces in parameter_saddle_charts, and apply that theorem at
a. Shrink to a connected parameter ball with compact closure in its parameter domain.
The unstable tangent belongs to the simple eigenspace spanned by ray. Its orientation
at zero can be reversed; continuity then fixes the positive orientation throughout the
parameter ball. Differentiability of the chart identifies the normalized displacement
limit of that positive half-axis with ray for every such parameter.

The regular point γ(0) differs from a. Choose a small physical ball about a inside the
nearby Ω slices and disjoint from a short closed section patch S([-δ,δ]), with
0<δ<S.radius. Compactness of the parameter ball and continuity of the charts put a
common short axis segment inside this physical ball. Shrink the segment further to
keep its closure inside the open chart square. The reference limit puts a far negative
tail in the chart image; the backward-confinement clause forces its stable coordinate
to vanish. Its normalized limit chooses the positive unstable half. Choose T>0 large
so the entire reference tail t≤-T is in the physical ball and γ(-T) has a nonzero
coordinate v₀ in the common short axis segment. Define b(q)=H(q,(0,v₀)); this is jointly
smooth in q and agrees with γ(-T) at zero. Thus no additional transverse seed section
or implicit intersection theorem is required for this choice of moving seed.

Use the unstable-axis trajectories of parameter_saddle_charts at v₀. Their scalar
estimate |v(t)|≤|v₀|exp(ct), t≤0, keeps them in the chosen segment and hence in the
physical ball. Smooth local ODE uniqueness prevents v(t) from reaching zero at a finite
time and preserves its positive sign. The chart trajectory clause supplies ordinary
derivatives even at time zero and convergence to a; the first-order chart expansion
supplies the normalized-ray limit. Choose one such total trajectory at each parameter
in W; extend it arbitrarily outside W. No smooth dependence of the infinite paths is
claimed. The radius, closed-patch separation and reference tail are uniform. -/
theorem signedSaddleLocalSeeds
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (a : Plane) (hend : ∀ q ∈ U, (q, a) ∈ Ω)
    (hequilibrium : ∀ q ∈ U, V q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (hrate : ContinuousOn rate U)
    (hpositive : ∀ q ∈ U, 0 < ε * rate q)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (V q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      rate q * r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (V q) a w = r • w)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ z ↦ ε • V 0 z))
    (_hγdomain : ∀ t : ℝ, (0, γ t) ∈ Ω)
    (hγregular : ∀ t : ℝ, V 0 (γ t) ≠ 0)
    (hlimit : Tendsto γ atBot (𝓝 a))
    (hray : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 ray))
    (S : SignedSection) (hcenter : S.parametrization 0 = γ 0) :
    ∃ (W : Set Q) (r δ T : ℝ) (b : Q → Plane) (ζ : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧
      0 < r ∧ 0 < δ ∧ δ < S.radius ∧ 0 < T ∧
      (∀ q ∈ W, ∀ z ∈ Metric.ball a r, (q, z) ∈ Ω) ∧
      Disjoint (Metric.ball a r) (S.parametrization '' Icc (-δ) δ) ∧
      (∀ t ≤ -T, γ t ∈ Metric.ball a r) ∧
      ContDiffOn ℝ ∞ b W ∧ b 0 = γ (-T) ∧
      (∀ q ∈ W, ζ q 0 = b q ∧
        (∀ t ≤ 0, HasDerivAt (ζ q) (ε • V q (ζ q t)) t) ∧
        Tendsto (ζ q) atBot (𝓝 a) ∧
        Tendsto (fun t ↦ ‖ζ q t - a‖⁻¹ • (ζ q t - a)) atBot (𝓝 ray) ∧
        ∀ t ≤ 0, ζ q t ∈ Metric.ball a r ∧ ζ q t ≠ a) := by
  classical
  let X : Q → Plane → Plane := fun q z ↦ ε • V q z
  have hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) Ω := hV.const_smul ε
  have hdV (q : Q) (hq : q ∈ U) : DifferentiableAt ℝ (V q) a := by
    have hh := hV.contDiffAt (hΩ.mem_nhds (hend q hq))
    exact (hh.comp a (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hXe (q : Q) (hq : q ∈ U) : X q a = 0 := by
    simp only [X, hequilibrium q hq, smul_zero]
  have hXeigen (q : Q) (hq : q ∈ U) :
      fderiv ℝ (X q) a ray = (ε * rate q) • ray := by
    rw [show X q = fun z ↦ ε • V q z from rfl, fderiv_fun_const_smul (hdV q hq)]
    simp only [smul_apply, heigenvector q hq, smul_smul]
  have hXopposite (q : Q) (hq : q ∈ U) : ∃ (r : ℝ) (w : Plane),
      r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w :=
    signed_opposite_eigenvector hεsq (hdV q hq) (hpositive q hq) (hopposite q hq)
  obtain ⟨W₀, d, c, k, H, hchart⟩ := parameterOrientedSaddleChart U hU hzero Ω hΩ
    X hX a hend hXe ray hunit (fun q ↦ ε * rate q)
    (continuousOn_const.mul hrate) hpositive hXeigen hXopposite
  dsimp only at hchart
  obtain ⟨hW₀, h0W₀, hW₀U, hd, hc, hsource, hH, hder, hpaths, hbackward⟩ := hchart
  let B := Ioo (-d) d ×ˢ Ioo (-d) d
  have hB0 : (0 : ℝ × ℝ) ∈ B := ⟨⟨by simpa using hd, hd⟩, ⟨by simpa using hd, hd⟩⟩
  have hSa : S.parametrization 0 ≠ a := by
    rw [hcenter]
    intro heq
    exact hγregular 0 (heq ▸ hequilibrium 0 hzero)
  -- Openness supplies a common ball in the physical domain. Continuity of the
  -- section separates an entire closed central patch from a smaller ball.
  obtain ⟨R, hR, hRΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds (hend 0 hzero))
  obtain ⟨r, δ, hr, hrR, hδ, hδS, hdisjoint⟩ := exists_separating_radii S hR hSa
  -- A product neighborhood of (0,0) makes a common short axis segment fit in
  -- the physical ball. No uniform bound over an infinite-time parameter path is used.
  have hHcont : ContinuousAt (fun p : Q × (ℝ × ℝ) ↦ H p.1 p.2) (0, 0) :=
    hH.continuousOn.continuousAt
      ((hW₀.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨h0W₀, hB0⟩)
  have hHball : ∀ᶠ p : Q × (ℝ × ℝ) in 𝓝 (0, 0), H p.1 p.2 ∈ Metric.ball a r := by
    apply hHcont.eventually
    change Metric.ball a r ∈ 𝓝 (H 0 0)
    rw [(hsource 0 h0W₀).2]
    exact Metric.ball_mem_nhds a hr
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp hHball
  let W := W₀ ∩ Metric.ball (0 : Q) (min R ρ)
  have hW : IsOpen W := hW₀.inter Metric.isOpen_ball
  have h0W : (0 : Q) ∈ W := ⟨h0W₀, Metric.mem_ball_self (lt_min hR hρ)⟩
  have hWW₀ : W ⊆ W₀ := inter_subset_left
  have hWU : W ⊆ U := hWW₀.trans hW₀U
  have hballΩ (q : Q) (hq : q ∈ W) (z : Plane) (hz : z ∈ Metric.ball a r) :
      (q, z) ∈ Ω := by
    apply hRΩ
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(lt_min_iff.mp (Metric.mem_ball.mp hq.2)).1, hz.trans_le hrR⟩
  have haxisBall (q : Q) (hq : q ∈ W) (v : ℝ) (hv : |v| < ρ) :
      H q (0, v) ∈ Metric.ball a r := by
    apply hρball (y := (q, (0, v)))
    simpa only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
      sub_zero, abs_zero, max_lt_iff] using
      And.intro (lt_min_iff.mp (Metric.mem_ball.mp hq.2)).2 (And.intro hρ hv)
  -- Lift the reference tail through the base inverse chart. Backward confinement
  -- puts every point of that tail on the unstable axis.
  let C := H 0 '' B
  have hC : IsOpen C := (H 0).isOpen_image_of_subset_source
    (isOpen_Ioo.prod isOpen_Ioo) (hsource 0 h0W₀).1
  have haC : a ∈ C := ⟨0, hB0, (hsource 0 h0W₀).2⟩
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hlimit.eventually (hC.mem_nhds haC))
  let v : ℝ → ℝ := fun t ↦ ((H 0).symm (γ t)).2
  have hvaxis (t : ℝ) (ht : t ≤ A) : γ t = H 0 (0, v t) := by
    have hpath : ∀ s ≤ 0, γ (s + t) ∈ C ∧
        HasDerivAt (fun s ↦ γ (s + t)) (X 0 (γ (s + t))) s := by
      intro s hs
      refine ⟨hA _ (by linarith), ?_⟩
      have hshift : HasDerivAt (fun s : ℝ ↦ s + t) 1 s := by
        simpa using (hasDerivAt_id s).add_const t
      simpa only [Function.comp_def, one_smul] using (hγ (s + t)).scomp s hshift
    have hfirst := hbackward 0 h0W₀ (fun s ↦ γ (s + t)) hpath
    simp only [zero_add] at hfirst
    obtain ⟨z, hz, hzeq⟩ := hA t ht
    have hinv : (H 0).symm (γ t) = z := by
      rw [← hzeq, (H 0).left_inv ((hsource 0 h0W₀).1 hz)]
    have hzaxis : z = (0, v t) := Prod.ext (by simpa only [hinv] using hfirst)
      (congrArg Prod.snd hinv).symm
    rw [← hzaxis]
    exact hzeq.symm
  have hvne (t : ℝ) (ht : t ≤ A) : v t ≠ 0 := by
    intro hz
    have heq := hvaxis t ht
    rw [hz, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0W₀).2] at heq
    exact hγregular t (heq ▸ hequilibrium 0 hzero)
  have hatarget : a ∈ (H 0).target := by
    rw [← (hsource 0 h0W₀).2]
    exact (H 0).map_source ((hsource 0 h0W₀).1 hB0)
  have hinv0 : (H 0).symm a = 0 := by
    rw [← (hsource 0 h0W₀).2, (H 0).left_inv ((hsource 0 h0W₀).1 hB0)]
  have hvlim : Tendsto v atBot (𝓝 0) := by
    simpa only [v, Function.comp_def, hinv0, Prod.snd_zero] using
      (continuous_snd.continuousAt.tendsto.comp
        ((H 0).continuousAt_symm hatarget).tendsto).comp hlimit
  -- A scalar projection detects the prescribed orientation without choosing a
  -- sign for each reference time.
  have hray0 : ray ≠ 0 := by intro hz; simp [hz] at hunit
  obtain ⟨π, hπ⟩ := exists_normalized_projection ray hray0
  have hproj : ∀ᶠ t in atBot, 0 < π (γ t - a) := by
    have hh : Tendsto (fun t ↦ π (‖γ t - a‖⁻¹ • (γ t - a))) atBot (𝓝 1) := by
      simpa only [Function.comp_def, hπ] using π.continuous.continuousAt.tendsto.comp hray
    filter_upwards [(tendsto_order.mp hh).1 0 zero_lt_one] with t ht
    rw [map_smul, smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (norm_nonneg _))
  have hvpunct : Tendsto v atBot (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hvlim, (eventually_le_atBot A).mono (fun t ht ↦ hvne t ht)⟩
  have hsl : Tendsto (fun t ↦ (v t)⁻¹ • (γ t - a)) atBot (𝓝 (k 0 • ray)) := by
    have hh := (hder 0 h0W₀).2.tendsto_slope.comp hvpunct
    apply hh.congr'
    filter_upwards [eventually_le_atBot A] with t ht
    simp only [Function.comp_def, slope_def_module, sub_zero]
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0W₀).2]
    rw [← hvaxis t ht]
  have hslπ : Tendsto (fun t ↦ (v t)⁻¹ * π (γ t - a)) atBot (𝓝 (k 0)) := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul, hπ, mul_one] using
      π.continuous.continuousAt.tendsto.comp hsl
  have hvpos : ∀ᶠ t in atBot, 0 < v t := by
    filter_upwards [hproj, (tendsto_order.mp hslπ).1 0 (hder 0 h0W₀).1] with t ht hs
    exact inv_pos.mp (pos_of_mul_pos_left hs ht.le)
  have hsmall : ∀ᶠ t in atBot, v t < min d ρ :=
    (tendsto_order.mp hvlim).2 _ (lt_min hd hρ)
  obtain ⟨A', hA'⟩ := eventually_atBot.mp
    ((eventually_le_atBot A).and (hvpos.and hsmall))
  let T := max 1 (-A')
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htA' : -T ≤ A' := by dsimp only [T]; linarith [le_max_right (1 : ℝ) (-A')]
  have hseed := hA' (-T) htA'
  let x := v (-T)
  have hx : 0 < x := hseed.2.1
  obtain ⟨hxd, hxρ⟩ : x < d ∧ x < ρ := lt_min_iff.mp hseed.2.2
  let b : Q → Plane := fun q ↦ H q (0, x)
  have hb : ContDiffOn ℝ ∞ b W := hH.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦
      ⟨hWW₀ hq, ⟨⟨by linarith, hd⟩, ⟨by linarith, hxd⟩⟩⟩)
  have hb0 : b 0 = γ (-T) := (hvaxis _ hseed.1).symm
  have hrefTail : ∀ t ≤ -T, γ t ∈ Metric.ball a r := by
    intro t ht
    have hh := hA' t (ht.trans htA')
    rw [hvaxis t hh.1]
    exact haxisBall 0 h0W _ (by rw [abs_of_pos hh.2.1]; exact (lt_min_iff.mp hh.2.2).2)
  have pathExists (q : Q) (hq : q ∈ W) : ∃ ζ : ℝ → Plane,
      ζ 0 = b q ∧ (∀ t ≤ 0, HasDerivAt ζ (ε • V q (ζ t)) t) ∧
      Tendsto ζ atBot (𝓝 a) ∧
      Tendsto (fun t ↦ ‖ζ t - a‖⁻¹ • (ζ t - a)) atBot (𝓝 ray) ∧
      ∀ t ≤ 0, ζ t ∈ Metric.ball a r ∧ ζ t ≠ a := by
    obtain ⟨u, hu0, hulim, hu⟩ := hpaths q (hWW₀ hq) x ⟨hx, hxd⟩
    have hubound (t : ℝ) (ht : t ≤ 0) : u t ≤ x := by
      have he : Real.exp (c * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le ht)
      exact (hu t ht).2.1.trans ((mul_le_mul_of_nonneg_left he hx.le).trans_eq (mul_one x))
    have haxiscont : ContinuousAt (fun z : ℝ ↦ H q (0, z)) 0 := (hder q (hWW₀ hq)).2.continuousAt
    refine ⟨fun t ↦ H q (0, u t), by simp only [hu0, b],
      (fun t ht ↦ (hu t ht).2.2), ?_, ?_, ?_⟩
    · simpa only [Function.comp_def, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl,
        (hsource q (hWW₀ hq)).2] using haxiscont.tendsto.comp hulim
    · exact normalizedPositiveCurve (hder q (hWW₀ hq)).2 (hsource q (hWW₀ hq)).2
        (hder q (hWW₀ hq)).1 hunit hulim
        ((eventually_le_atBot 0).mono (fun t ht ↦ (hu t ht).1))
    · intro t ht
      have hupos := (hu t ht).1
      refine ⟨haxisBall q hq _ (by rw [abs_of_pos hupos]; exact (hubound t ht).trans_lt hxρ), ?_⟩
      intro heq
      have hmem : ((0 : ℝ), u t) ∈ B :=
        ⟨⟨by linarith, hd⟩, ⟨by linarith, (hubound t ht).trans_lt hxd⟩⟩
      have hinj := (H q).injOn ((hsource q (hWW₀ hq)).1 hmem)
        ((hsource q (hWW₀ hq)).1 hB0) (heq.trans (hsource q (hWW₀ hq)).2.symm)
      exact (ne_of_gt hupos) (congrArg Prod.snd hinj)
  let ζ : Q → ℝ → Plane := fun q ↦ if hq : q ∈ W then (pathExists q hq).choose else fun _ ↦ a
  refine ⟨W, r, δ, T, b, ζ, hW, h0W, hWU, hr, hδ, hδS, hT,
    hballΩ, hdisjoint, hrefTail, hb, hb0, ?_⟩
  intro q hq
  simpa only [ζ, dite_eq_left hq] using (pathExists q hq).choose_spec

end Hilbert16.SeparatrixGap
