/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173PhysicalStoppedLog
public import LeanPool.C173.C173NativeStoppedLogLimit
public import LeanPool.C173.C173Call30InitialGibbsCandidate
public import LeanPool.C173.C173Call33BridgeAlgebra
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Literal mixed stopped grid log and fixed-radius square integral -/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology Interval

namespace C173.Call33

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The new linear force ΔK x at a site on the original state path. -/
def deltaForce (K₀ K : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, (K i j - K₀ i j)*x j

/-- The actual predictable moving-quadratic plus cubic stopped height. -/
def mixedStoppedHeight (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ t : ℝ) (ht : 0 ≤ t) : Ω → (ι → ℝ) := by
  classical
  exact fun w ↦ if w ∈ Call11.alive path R τ t ht then
    fun i ↦ -(deltaForce K₀ K (path.state t w) i / Real.sqrt (2 * T) +
      (u / Real.sqrt (2 * T))*(path.state t w i)^3)
    else 0

/-- Native adaptedness suffices; the stop and the state are both taken
at the left endpoint. -/
theorem measurable_mixedStoppedHeight (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) {u R τ t : ℝ} (ht : 0 ≤ t) :
    Measurable[path.past t] (mixedStoppedHeight path K u R τ t ht) := by
  classical
  let f (x : ι → ℝ) (i : ι) := -(deltaForce K₀ K x i / Real.sqrt (2 * T) +
    (u / Real.sqrt (2 * T))*x i^3)
  have hf : Measurable f := by unfold f deltaForce; fun_prop
  have hState : Measurable[path.past t] (f ∘ path.state t) := hf.comp (path.adapted t ht)
  exact hState.piecewise (Call11.measurable_alive path (R := R) (τ := τ) ht) measurable_const

/-- Additional quadratic potential, without the quartic part. -/
def quadShift (K₀ K : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  quarticPotential 0 0 K x-quarticPotential 0 0 K₀ x

/-- The real mixed relative log, using the full mixed start and no
normalizer inside the logarithm. -/
def nativeMixedStoppedLog (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  -(quarticPotential (fun _ ↦ u) 0 K (path.state 0 w) -
    quarticPotential 0 0 K₀ (path.state 0 w)) / T +
  ∑ j ∈ range n, gaussianLogFactor (t (j + 1)-t j)
    (mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w)
    (Call01.rawIncrement path (t j) (t (j + 1)) w)

/-- An added-cell contribution. Both force components here are normalized
by the **site** noise. The cross compensation has no 1/2. -/
def extraCell (path : GibbsQuarticPath P K₀ 0 0 T) (K : ι → ι → ℝ)
    (u R τ : ℝ) (t : ℕ → ℝ≥0) (j : ℕ) (w : Ω) : ℝ := by
  classical
  exact if w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg then
    ∑ i,
      let d := deltaForce K₀ K (path.state (t j) w) i / Real.sqrt (2 * T)
      let c := (u / Real.sqrt (2 * T))*(path.state (t j) w i)^3
      let dt := ((t (j + 1)-t j : ℝ≥0) : ℝ)
      show ℝ from -(d * Call01.rawIncrement path (t j) (t (j + 1)) w i) - dt*d^2/2 - dt*d*c
  else 0

/-- The mixed log is the checked homogeneous log plus exactly the quadratic
initial action and the added native Gaussian rows. No law claim is made here. -/
theorem native_mixed_relative_log_diff (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    nativeMixedStoppedLog path K u R τ t n w-nativeStoppedLog path u R τ t n w =
      -quadShift K₀ K (path.state 0 w)/T + ∑ j ∈ range n, extraCell path K u R τ t j w := by
  classical
  have hi : quarticPotential (fun _ ↦ u) 0 K (path.state 0 w) =
      quarticPotential 0 0 K (path.state 0 w) + (u*∑ i,(path.state 0 w i)^4)/4 := by
    simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, zero_div, add_zero,
      Finset.mul_sum]
  have hrow (j : ℕ) :
      gaussianLogFactor (t (j + 1)-t j)
        (mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg w)
        (Call01.rawIncrement path (t j) (t (j + 1)) w) -
      gaussianLogFactor (t (j + 1)-t j)
        (Call11.stoppedHeight path u R τ (t j) (t j).coe_nonneg w)
        (Call01.rawIncrement path (t j) (t (j + 1)) w) =
      extraCell path K u R τ t j w := by
    unfold gaussianLogFactor
    rw [← sum_sub_distrib]
    by_cases ha : w ∈ Call11.alive path R τ (t j) (t j).coe_nonneg
    · simp only [mixedStoppedHeight, Call11.stoppedHeight, extraCell, ite_eq_left ha]
      apply sum_congr rfl
      intro i _
      ring
    · simp [mixedStoppedHeight, Call11.stoppedHeight, extraCell, ha]
  unfold nativeMixedStoppedLog nativeStoppedLog quadShift
  rw [hi]
  have hs := sum_congr (s₁ := range n) rfl (fun j _ ↦ hrow j)
  rw [sum_sub_distrib] at hs
  rw [← hs]
  ring

/-- The literal grid density realizes the mixed relative log exponential with
the exact supervisor-checked time-zero normalizer convention. -/
theorem native_mixed_grid_eq_exp (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    Call01.gridWeight (Call30.nativeInitialWeight path K u) (fun j ↦ t (j + 1)-t j)
      (fun j ↦ mixedStoppedHeight path K u R τ (t j) (t j).coe_nonneg)
      (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n w =
    ENNReal.ofReal ((gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
      Real.exp (nativeMixedStoppedLog path K u R τ t n w)) := by
  rw [gridWeight_eq_exp_log, nativeMixedStoppedLog,
    Real.exp_add, ← mul_assoc, ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  rfl

/-- The exact extra continuum action relative to the homogeneous action.
It contains the quadratic endpoints, trace, reference force, squared
added linear force and its cross term with the cubic force. -/
def nativeQuadraticStoppedAction (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R τ : ℝ) (w : Ω) : ℝ :=
  let ρ := radiusStop path R τ w
  let x := fun s : ℝ ↦ path.state s w
  show ℝ from -((quadShift K₀ K (x 0)+quadShift K₀ K (x ρ))/(2 * T)) +
    ρ*(∑ i, (K i i-K₀ i i))/2 -
    (∫ s in 0..ρ, ∑ i, deltaForce K₀ K (x s) i * quarticForce K₀ 0 0 (x s) i)/(2 * T) -
    (∫ s in 0..ρ, ∑ i, (deltaForce K₀ K (x s) i)^2)/(4*T) -
    u*(∫ s in 0..ρ, ∑ i, deltaForce K₀ K (x s) i * (x s i)^3)/(2 * T)

private theorem tendstoInMeasure_add_seq [IsProbabilityMeasure P]
    {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) P)
    (hg : ∀ j, AEStronglyMeasurable (g j) P)
    (hfl : TendstoInMeasure P f atTop f₀) (hgl : TendstoInMeasure P g atTop g₀) :
    TendstoInMeasure P (fun j ↦ f j + g j) atTop (f₀+g₀) := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun j ↦ (hf j).add (hg j))]
  intro q hq
  obtain ⟨r, hr, hF⟩ := (hfl.comp hq.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v, hv, hG⟩ := (hgl.comp (hq.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r ∘ v, hr.comp hv, ?_⟩
  filter_upwards [hF,hG] with ω hfω hgω
  exact (hfω.comp hv.tendsto_atTop).add hgω

/-- Minimal join to the checked homogeneous log-limit theorem. The single
new analytic limit on the right is the active-prefix quadratic telescope
with the edge-square and integrated-force errors removed. -/
theorem mixed_log_tendsto_of_added_limit [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K₀ 0 0 T) (K : ι → ι → ℝ)
    (hT : 0 < T) (u R : ℝ) (hR : 0 ≤ R)
    {τ : ℝ} (hτ : 0 < τ) {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ j, Monotone (t j)) (h0 : ∀ j, (t j 0 : ℝ) = 0)
    (hend : ∀ j, (t j (n j) : ℝ) = τ) (hδ : ∀ j, 0 ≤ δ j)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0))
    (hmeas : ∀ a, AEStronglyMeasurable (fun w ↦
      -quadShift K₀ K (path.state 0 w) / T +
        ∑ j ∈ range (n a), extraCell path K u R τ (t a) j w) P)
    (hExtra : TendstoInMeasure P (fun a w ↦
      -quadShift K₀ K (path.state 0 w) / T +
        ∑ j ∈ range (n a), extraCell path K u R τ (t a) j w) atTop
        (nativeQuadraticStoppedAction path K u R τ)) :
    TendstoInMeasure P (fun a ↦ nativeMixedStoppedLog path K u R τ (t a) (n a)) atTop
      (nativeStoppedAction path u R τ + nativeQuadraticStoppedAction path K u R τ) := by
  have hbase := native_stopped_log_tendstoInMeasure path hT u R hR hτ ht h0 hend hδ hm hlim
  have hbaseMeas a :=
    (nativeStoppedLog_aemeasurable path u R τ (t a) (n a)).aestronglyMeasurable
  apply TendstoInMeasure.congr_left _ (tendstoInMeasure_add_seq hbaseMeas hmeas hbase hExtra)
  intro a
  exact Filter.Eventually.of_forall fun w ↦ by
    change nativeStoppedLog path u R τ (t a) (n a) w +
      (-quadShift K₀ K (path.state 0 w)/T +
        ∑ j ∈ range (n a), extraCell path K u R τ (t a) j w) =
      nativeMixedStoppedLog path K u R τ (t a) (n a) w
    rw [← native_mixed_relative_log_diff]
    ring

private theorem weight_square (v : ℝ≥0) (a z : ι → ℝ) :
    Call01.weight v a z ^ 2 =
      Call01.weight v (fun i ↦ 2*a i) z *
        ENNReal.ofReal (Real.exp (∑ i, (v : ℝ)*(a i)^2)) := by
  have he :
      gaussianLogFactor v a z + gaussianLogFactor v a z =
        gaussianLogFactor v (fun i ↦ 2*a i) z +
          ∑ i, (v : ℝ)*(a i)^2 := by
    unfold gaussianLogFactor
    simp only [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [weight_eq_exp_log,weight_eq_exp_log,pow_two,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← Real.exp_add, he]

omit [MeasurableSpace Ω] in
/-- The density square joins to the doubled grid with the **normalized
squared** native Gibbs initial multiplier, not the first Gibbs start. -/
theorem grid_square_with_doubled_initial (r r₂ : Ω → ℝ≥0∞) (M : ℝ≥0∞)
    (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → (ι → ℝ)) (n : ℕ) (w : Ω)
    (hr : r w ^ 2 = M * r₂ w) :
    Call01.gridWeight r v a Y n w ^ 2 =
      M*Call01.gridWeight r₂ v (fun j x i ↦ 2*a j x i) Y n w *
        ENNReal.ofReal (Real.exp (∑ j ∈ range n, ∑ i, (v j : ℝ)*(a j w i)^2)) := by
  induction n with
  | zero => simpa [Call01.gridWeight] using hr
  | succ n ih =>
    simp only [Call01.gridWeight,mul_pow,ih,weight_square,Finset.sum_range_succ,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl

/-- Uniform in grids at a **fixed** radius. The caller provides the pointwise
square identity for the checked Call30 weights, doubled-grid normalization
and the bounded stopped height energy; the estimate does not bound r. -/
theorem stopped_grid_moment_of_doubled_initial (r r₂ : Ω → ℝ≥0∞) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (v : ℕ → ℝ≥0) (a Y : ℕ → Ω → (ι → ℝ)) (n : ℕ) (C : ℝ)
    (hr : ∀ᵐ w ∂P, r w ^ 2 = M * r₂ w)
    (hC : ∀ᵐ w ∂P, (∑ j ∈ range n, ∑ i, (v j : ℝ) * (a j w i) ^ 2) ≤ C)
    (h2 : P.withDensity (Call01.gridWeight r₂ v (fun j x i ↦ 2 * a j x i) Y n) univ = 1) :
    (∫⁻ w, Call01.gridWeight r v a Y n w ^ 2 ∂P) ≤ M*ENNReal.ofReal (Real.exp C) := by
  let L := Call01.gridWeight r₂ v (fun j x i ↦ 2*a j x i) Y n
  have hnorm : (∫⁻ w, L w ∂P) = 1 := by
    simpa only [L, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h2
  have hfin : M*ENNReal.ofReal (Real.exp C) ≠ ⊤ := ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ w, (M*ENNReal.ofReal (Real.exp C))*L w ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hr,hC] with w hw he
      rw [grid_square_with_doubled_initial r r₂ M v a Y n w hw]
      have hei := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 he)
      calc
        _ ≤ M*L w*ENNReal.ofReal (Real.exp C) := by gcongr
        _ = _ := by ac_rfl
    _ = _ := by
      rw [lintegral_const_mul' _ _ hfin, hnorm, mul_one]

end C173.Call33
