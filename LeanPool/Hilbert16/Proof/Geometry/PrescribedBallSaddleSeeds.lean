/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Proof.Geometry.ParameterOrientedSaddleChart
public import LeanPool.Hilbert16.Proof.Geometry.NormalizedPositiveCurve
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Saddle branch seeds in a prescribed ball

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3 lines 232–250
and §2.4 lines 265–274; `coord/PROOF_ROUTE.md`, Section 2, items 3–4.
This is the local branch continuation adapter needed before finite transport to the
original whole section. The ball radius is supplied by the caller.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

/-- Smooth unstable-branch seeds whose complete backward tails stay in any prescribed ball.
Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3 lines 232–250
and §2.4 lines 265–274; `coord/PROOF_ROUTE.md`, Section 2, items 3–4.
DAG node: `G08_PrescribedBallSaddleSeeds`. This expands the omitted local branch
continuation argument for the unchanged source construction.

Proof: apply `parameterOrientedSaddleChart` with physical domain `U ×ˢ univ`.
It supplies an open parameter neighborhood W₀, a square B = (-d,d)², charts H(q),
a positive contraction constant c, and positive k(q) with H(q,0) = a and
derivative k(q) • ray along the unstable axis. By joint continuity at (0,0),
shrink to an open W containing zero and choose 0 < ρ < d such that
H(q,(0,v)) belongs to the prescribed ball(a,R) whenever q belongs to W and |v| < ρ.

The open image H(0,B) contains a, so the reference limit puts γ(t) in this image
for all sufficiently negative t. Apply backward confinement to s ↦ γ(s+t), s ≤ 0,
to show that γ(t) = H(0,(0,v(t))), where v(t) is the second inverse-chart coordinate.
Inverse-chart continuity gives v(t) → 0. Regularity and X(0,a) = 0 exclude γ(t) = a,
so v(t) is nonzero throughout this tail.

Choose a continuous linear coordinate functional π with π(ray) = 1, using a nonzero
coordinate of the unit ray. The normalized reference limit makes π(γ(t)-a) positive
eventually. Apply `HasDerivAt.tendsto_slope` to v ↦ π(H(0,(0,v))-a) at zero and
compose with the punctured limit of v(t). This gives π(γ(t)-a)/v(t) → k(0) > 0.
Thus v(t) > 0 eventually. Choose L > 0 so that for every t ≤ -L the chart identity
holds and 0 < v(t) < ρ. This also places the entire reference tail in ball(a,R).

Set x = v(-L) and b(q) = H(q,(0,x)). Joint chart smoothness makes b smooth on W,
and b(0) = γ(-L). For each q in W choose the chart's total scalar path w_q with
w_q(0) = x, limit zero at minus infinity, and 0 < w_q(t) ≤ x exp(c t) for t ≤ 0.
Since c > 0, these values are at most x < ρ. Define ζ(q,t) = H(q,(0,w_q(t))).
They stay in ball(a,R); chart injectivity and w_q(t) > 0 keep them different from a.
The chart trajectory clause supplies the ordinary physical derivative at every t ≤ 0,
including t = 0. Chart continuity gives the equilibrium limit. Apply
`normalizedPositiveCurve` to v ↦ H(q,(0,v)), its derivative k(q) • ray, and the
positive scalar path w_q to obtain the normalized-ray limit. Choose these paths
parameterwise by classical choice and assign arbitrary total paths outside W.
Only the seed b, rather than the infinite-time paths, is required smooth in q. -/
theorem prescribedBallSaddleSeeds
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (X : Q → Plane → Plane)
    (hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) (U ×ˢ univ))
    (a : Plane) (hequilibrium : ∀ q ∈ U, X q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (hrate : ContinuousOn rate U)
    (hpositive : ∀ q ∈ U, 0 < rate q)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (X q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (X q) a w = r • w)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ z ↦ X 0 z))
    (hγregular : ∀ t : ℝ, X 0 (γ t) ≠ 0)
    (hlimit : Tendsto γ atBot (𝓝 a))
    (hray : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 ray))
    (R : ℝ) (hR : 0 < R) :
    ∃ (W : Set Q) (L : ℝ) (b : Q → Plane) (ζ : Q → ℝ → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧ 0 < L ∧
      ContDiffOn ℝ ∞ b W ∧ b 0 = γ (-L) ∧
      (∀ t ≤ -L, γ t ∈ Metric.ball a R) ∧
      (∀ q ∈ W, ζ q 0 = b q ∧
        (∀ t ≤ 0, HasDerivAt (ζ q) (X q (ζ q t)) t) ∧
        (∀ t ≤ 0, ζ q t ∈ Metric.ball a R ∧ ζ q t ≠ a) ∧
        Tendsto (ζ q) atBot (𝓝 a) ∧
        Tendsto (fun t ↦ ‖ζ q t - a‖⁻¹ • (ζ q t - a)) atBot (𝓝 ray)) := by
  classical
  obtain ⟨W₀, d, c, k, H, hchart⟩ := parameterOrientedSaddleChart U hU hzero
    (U ×ˢ univ) (hU.prod isOpen_univ) X hX a (fun _ hq ↦ ⟨hq, mem_univ _⟩)
    hequilibrium ray hunit rate hrate hpositive heigenvector hopposite
  dsimp only at hchart
  obtain ⟨hW₀, h0W₀, hW₀U, hd, hc, hsource, hH, hder, hpaths, hbackward⟩ := hchart
  let B := Ioo (-d) d ×ˢ Ioo (-d) d
  have hB0 : (0 : ℝ × ℝ) ∈ B := ⟨⟨by simpa using hd, hd⟩, ⟨by simpa using hd, hd⟩⟩
  -- Joint continuity puts a common short axis segment in the prescribed ball.
  have hHcont : ContinuousAt (fun p : Q × (ℝ × ℝ) ↦ H p.1 p.2) (0, 0) :=
    hH.continuousOn.continuousAt
      ((hW₀.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨h0W₀, hB0⟩)
  have hHball : ∀ᶠ p : Q × (ℝ × ℝ) in 𝓝 (0, 0), H p.1 p.2 ∈ Metric.ball a R := by
    apply hHcont.eventually
    change Metric.ball a R ∈ 𝓝 (H 0 0)
    rw [(hsource 0 h0W₀).2]
    exact Metric.ball_mem_nhds a hR
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp hHball
  let W := W₀ ∩ Metric.ball (0 : Q) ρ
  have hW : IsOpen W := hW₀.inter Metric.isOpen_ball
  have h0W : (0 : Q) ∈ W := ⟨h0W₀, Metric.mem_ball_self hρ⟩
  have hWW₀ : W ⊆ W₀ := inter_subset_left
  have hWU : W ⊆ U := hWW₀.trans hW₀U
  have haxisBall (q : Q) (hq : q ∈ W) (v : ℝ) (hv : |v| < ρ) :
      H q (0, v) ∈ Metric.ball a R := by
    apply hρball (y := (q, (0, v)))
    simpa only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
      sub_zero, abs_zero, max_lt_iff] using
      And.intro (Metric.mem_ball.mp hq.2) (And.intro hρ hv)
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
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ray i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hray0 (funext hn)
  let π : Plane →L[ℝ] ℝ := (ray i)⁻¹ • ContinuousLinearMap.proj i
  have hπ : π ray = 1 := by simp [π, hi]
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
  have hxd : x < d := (lt_min_iff.mp hseed.2.2).1
  have hxρ : x < ρ := (lt_min_iff.mp hseed.2.2).2
  let b : Q → Plane := fun q ↦ H q (0, x)
  have hb : ContDiffOn ℝ ∞ b W := hH.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦
      ⟨hWW₀ hq, ⟨⟨by linarith, hd⟩, ⟨by linarith, hxd⟩⟩⟩)
  have hb0 : b 0 = γ (-T) := (hvaxis _ hseed.1).symm
  have hrefTail : ∀ t ≤ -T, γ t ∈ Metric.ball a R := by
    intro t ht
    have hh := hA' t (ht.trans htA')
    rw [hvaxis t hh.1]
    exact haxisBall 0 h0W _ (by rw [abs_of_pos hh.2.1]; exact (lt_min_iff.mp hh.2.2).2)
  have pathExists (q : Q) (hq : q ∈ W) : ∃ ζ : ℝ → Plane,
      ζ 0 = b q ∧ (∀ t ≤ 0, HasDerivAt ζ (X q (ζ t)) t) ∧
      Tendsto ζ atBot (𝓝 a) ∧
      Tendsto (fun t ↦ ‖ζ t - a‖⁻¹ • (ζ t - a)) atBot (𝓝 ray) ∧
      ∀ t ≤ 0, ζ t ∈ Metric.ball a R ∧ ζ t ≠ a := by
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
  refine ⟨W, T, b, ζ, hW, h0W, hWU, hT, hb, hb0, hrefTail, ?_⟩
  intro q hq
  have hs := (pathExists q hq).choose_spec
  simp only [ζ, dite_eq_left hq]
  exact ⟨hs.1, hs.2.1, hs.2.2.2.2, hs.2.2.1, hs.2.2.2.1⟩

end Hilbert16.SeparatrixGap
