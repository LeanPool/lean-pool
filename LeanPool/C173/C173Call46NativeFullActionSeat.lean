/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call46NativeCommonExit
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The printed unrestricted mixed action agrees on actual native no-exit paths -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace C173.Call46
open Pathwise
open Call33 (deltaForce quadShift nativeQuadraticStoppedAction)
open Call45 (mixedStoppedWeight)
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The printed unrestricted B5 exponent. The trace part of the
Laplacian integral has been integrated exactly over the full horizon.
Both endpoints use the actual difference of the two Gibbs potentials. -/
def mixedFullAction (K₀ K : ι → ι → ℝ) (T u H : ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  let W (v : ι → ℝ) := quarticPotential (fun _ ↦ u) 0 K v - quarticPotential 0 0 K₀ v
  show ℝ from -(W (x 0) + W (x H))/(2*T) +
    H*(∑ i, (K i i - K₀ i i))/2 +
    (3*u/2)*(∫ s in 0..H, ∑ i, (x s i)^2) -
    (∫ s in 0..H, ∑ i, extraForce K₀ K u (x s) i * quarticForce K₀ 0 0 (x s) i)/(2*T) -
    (∫ s in 0..H, ∑ i, (extraForce K₀ K u (x s) i)^2)/(4*T)

/-- Unrestricted encoded state path density for the literal
physical graph, with its exact normalization ratio (unit mass is not
part of this definition). -/
def mixedFullStatePathDensity {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) (p : StatePath ι H) : ℝ≥0∞ :=
  ENNReal.ofReal ((gibbsNormalizer 0 0 K₀ T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp (mixedFullAction K₀ K T u H (extendPath hH p)))

/-- The canonical measurable no-exit event on the continuous physical
state path (sup norm of the given finite-coordinate path). -/
def noExitStateSet (R H : ℝ) : Set (StatePath ι H) := {p | ‖p‖ < R}

theorem measurableSet_noExitStateSet (R H : ℝ) :
    MeasurableSet (noExitStateSet (ι := ι) R H) :=
  (isOpen_lt continuous_norm continuous_const).measurableSet

/-- The encoded path sup-norm event is precisely strict nonexit on the
closed horizon. -/
theorem mem_noExitStateSet_iff {R H : ℝ} (hR : 0 < R) (hH : 0 ≤ H) (p : StatePath ι H) :
    p ∈ noExitStateSet R H ↔ noExitOn R H (extendPath hH p) := by
  change ‖p‖ < R ↔ _
  rw [p.norm_lt_iff hR]
  constructor
  · intro h t ht
    exact h (projIcc 0 H hH t)
  · intro h t
    simpa only [extendPath, projIcc_val] using h t t.property

private theorem full_action_eq_on {H : ℝ} (hH : 0 ≤ H)
    (K₀ K : ι → ι → ℝ) (T u : ℝ) {x y : ℝ → ι → ℝ} (he : EqOn x y (Icc 0 H)) :
    mixedFullAction K₀ K T u H x = mixedFullAction K₀ K T u H y := by
  have h (f : (ι → ℝ) → ℝ) : (∫ s in 0..H, f (x s)) = ∫ s in 0..H, f (y s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hH]
    exact fun s hs ↦ congrArg f (he hs)
  unfold mixedFullAction
  rw [he ⟨le_rfl,hH⟩, he ⟨hH,le_rfl⟩, h (fun v ↦ ∑ i, (v i)^2),
    h (fun v ↦ ∑ i, extraForce K₀ K u v i * quarticForce K₀ 0 0 v i),
    h (fun v ↦ ∑ i, (extraForce K₀ K u v i)^2)]

private theorem diff_potential (K₀ K : ι → ι → ℝ) (u : ℝ) (x : ι → ℝ) :
    quarticPotential (fun _ ↦ u) 0 K x - quarticPotential 0 0 K₀ x =
      quadShift K₀ K x + u*(∑ i, (x i)^4)/4 := by
  simp only [quadShift, quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero,
    zero_div, add_zero, mul_sum]
  ring

/-- On the exact native no-exit branch, the already identified stopped
homogeneous and quadratic pieces combine to the printed full mixed
action: both endpoints, the positive trace, and all drift cross terms. -/
theorem native_full_action_eq_on_noExit (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u R : ℝ) {H : ℝ} (hH : 0 ≤ H) (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 H))
    (hSafe : noExitOn R H (fun s ↦ path.state s w)) :
    nativeStoppedAction path u R H w + nativeQuadraticStoppedAction path K u R H w =
      mixedFullAction K₀ K T u H (fun s ↦ path.state s w) := by
  let x (s : ℝ) := path.state s w
  let D (i : ι) (s : ℝ) := deltaForce K₀ K (x s) i
  let F (i : ι) (s : ℝ) := quarticForce K₀ 0 0 (x s) i
  let p (i : ι) (s : ℝ) := x s i
  let B (i : ι) (s : ℝ) := p i s ^ 3 * F i s
  let C (i : ι) (s : ℝ) := D i s * p i s ^ 3
  have hStop : radiusStop path R H w = H := stateFirstExit_eq_horizon_of_noExit hSafe
  have hx (i : ι) : ContinuousOn (p i) (Icc 0 H) :=
    (continuous_apply i).comp_continuousOn hc
  have hD (i : ι) : ContinuousOn (D i) (Icc 0 H) := by
    have h : Continuous (fun v : ι → ℝ ↦ deltaForce K₀ K v i) := by
      unfold deltaForce
      fun_prop
    exact h.comp_continuousOn hc
  have hF (i : ι) : ContinuousOn (F i) (Icc 0 H) :=
    ((continuous_apply i).comp (continuous_quarticForce K₀ 0 0)).comp_continuousOn hc
  have hB (i : ι) : ContinuousOn (B i) (Icc 0 H) := ((hx i).pow 3).mul (hF i)
  have hC (i : ι) : ContinuousOn (C i) (Icc 0 H) := (hD i).mul ((hx i).pow 3)
  have int {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 H)) :
      IntervalIntegrable f volume 0 H := hf.intervalIntegrable_of_Icc hH
  have intSum {f : ι → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc 0 H)) :
      IntervalIntegrable (fun s ↦ ∑ i, f i s) volume 0 H :=
    int (continuousOn_finsetSum _ (fun i _ ↦ hf i))
  have hIB : (∫ s in 0..H, ∑ i, B i s) = ∑ i, ∫ s in 0..H, B i s :=
    intervalIntegral.integral_finsetSum (fun i _ ↦ int (hB i))
  have hI2 : (∫ s in 0..H, ∑ i, (p i s)^2) = ∑ i, ∫ s in 0..H, (p i s)^2 :=
    intervalIntegral.integral_finsetSum (fun i _ ↦ int ((hx i).pow 2))
  have hI6 : (∫ s in 0..H, ∑ i, (p i s)^6) = ∑ i, ∫ s in 0..H, (p i s)^6 :=
    intervalIntegral.integral_finsetSum (fun i _ ↦ int ((hx i).pow 6))
  have hforce (s : ℝ) : (∑ i, extraForce K₀ K u (x s) i * F i s) =
      (∑ i, D i s * F i s) + u*(∑ i, B i s) := by
    simp only [extraForce, D, B, p, add_mul, sum_add_distrib, mul_assoc, mul_sum]
  have hsq (s : ℝ) : (∑ i, (extraForce K₀ K u (x s) i)^2) =
      (∑ i, (D i s)^2) + (2*u)*(∑ i, C i s) + u^2*(∑ i, (p i s)^6) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [extraForce, D, C, p]
    ring
  have hiForce :
      (∫ s in 0..H, ∑ i, extraForce K₀ K u (x s) i * F i s) =
      (∫ s in 0..H, ∑ i, D i s * F i s) + u*(∫ s in 0..H, ∑ i, B i s) := by
    simp_rw [hforce]
    have hDF : IntervalIntegrable (fun s ↦ ∑ i, D i s * F i s) volume 0 H :=
      intSum (f := fun i s ↦ D i s * F i s) (fun i ↦ (hD i).mul (hF i))
    have hUB : IntervalIntegrable (fun s ↦ u * ∑ i, B i s) volume 0 H :=
      (intSum hB).const_mul u
    calc
      _ = (∫ s in 0..H, ∑ i, D i s * F i s) +
          (∫ s in 0..H, u * ∑ i, B i s) := intervalIntegral.integral_add hDF hUB
      _ = _ := by rw [intervalIntegral.integral_const_mul u (fun s ↦ ∑ i, B i s)]
  have hiSq :
      (∫ s in 0..H, ∑ i, (extraForce K₀ K u (x s) i)^2) =
      (∫ s in 0..H, ∑ i, (D i s)^2) + (2*u)*(∫ s in 0..H, ∑ i, C i s) +
        u^2*(∫ s in 0..H, ∑ i, (p i s)^6) := by
    simp_rw [hsq]
    have hD2 : IntervalIntegrable (fun s ↦ ∑ i, (D i s)^2) volume 0 H :=
      intSum (f := fun i s ↦ (D i s)^2) (fun i ↦ (hD i).pow 2)
    have hUC : IntervalIntegrable (fun s ↦ (2*u) * ∑ i, C i s) volume 0 H :=
      (intSum hC).const_mul (2*u)
    have hU6 : IntervalIntegrable (fun s ↦ u^2 * ∑ i, (p i s)^6) volume 0 H :=
      (intSum (f := fun i s ↦ (p i s)^6) (fun i ↦ (hx i).pow 6)).const_mul (u^2)
    have hsum : IntervalIntegrable
        (fun s ↦ (∑ i, (D i s)^2) + (2*u)*(∑ i, C i s)) volume 0 H := hD2.add hUC
    calc
      _ = (∫ s in 0..H, (∑ i, (D i s)^2) + (2*u)*(∑ i, C i s)) +
          (∫ s in 0..H, u^2*(∑ i, (p i s)^6)) := intervalIntegral.integral_add hsum hU6
      _ = _ := by
        rw [intervalIntegral.integral_add hD2 hUC,
          intervalIntegral.integral_const_mul (2*u) (fun s ↦ ∑ i, C i s),
          intervalIntegral.integral_const_mul (u^2) (fun s ↦ ∑ i, (p i s)^6)]
  have hhom :
      nativeStoppedAction path u R H w =
        -u*((∑ i, (p i 0)^4) + (∑ i, (p i H)^4))/(8*T) -
        u*(∫ s in 0..H, ∑ i, B i s)/(2*T) +
        (3*u/2)*(∫ s in 0..H, ∑ i, (p i s)^2) -
        u^2*(∫ s in 0..H, ∑ i, (p i s)^6)/(4*T) := by
    rw [hIB, hI2, hI6]
    have hCoord (i : ι) : actionUntilCoord K₀ T u H x i =
        -u * ((p i 0)^4 + (p i H)^4) +
        (-4*u)*(∫ s in 0..H, B i s) +
        (12*u*T)*(∫ s in 0..H, (p i s)^2) -
        (2*u^2)*(∫ s in 0..H, (p i s)^6) := rfl
    simp only [nativeStoppedAction, nativeStoppedActionCoord, hStop, nativeActionUntilCoord]
    change (∑ i, actionUntilCoord K₀ T u H x i)/(8*T) = _
    simp only [hCoord, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    field_simp [hT.ne']
    ring
  rw [hhom]
  change _ =
    -((quarticPotential (fun _ ↦ u) 0 K (x 0) - quarticPotential 0 0 K₀ (x 0)) +
      (quarticPotential (fun _ ↦ u) 0 K (x H) - quarticPotential 0 0 K₀ (x H)))/(2*T) +
      H*(∑ i, (K i i-K₀ i i))/2 + (3*u/2)*(∫ s in 0..H, ∑ i, (p i s)^2) -
      (∫ s in 0..H, ∑ i, extraForce K₀ K u (x s) i * F i s)/(2*T) -
      (∫ s in 0..H, ∑ i, (extraForce K₀ K u (x s) i)^2)/(4*T)
  rw [diff_potential K₀ K u (x 0), diff_potential K₀ K u (x H), hiForce, hiSq]
  simp only [nativeQuadraticStoppedAction, hStop]
  change
    _ = -((quadShift K₀ K (x 0) + u * (∑ i, (p i 0)^4) / 4) +
          (quadShift K₀ K (x H) + u * (∑ i, (p i H)^4) / 4))/(2*T) +
      H*(∑ i, (K i i-K₀ i i))/2 + (3*u/2)*(∫ s in 0..H, ∑ i, (p i s)^2) -
      ((∫ s in 0..H, ∑ i, D i s * F i s) + u*(∫ s in 0..H, ∑ i, B i s))/(2*T) -
      ((∫ s in 0..H, ∑ i, (D i s)^2) + (2*u)*(∫ s in 0..H, ∑ i, C i s) +
        u^2*(∫ s in 0..H, ∑ i, (p i s)^6))/(4*T)
  field_simp [hT.ne']
  ring

/-- On the physical continuous path segment's no-exit event, the actual
stopped mixed likelihood equals the printed unrestricted encoded weight. -/
theorem native_mixed_weight_eq_full_ae_on_noExit (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (hT : 0 < T) (u : ℝ) {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    ∀ᵐ w ∂P, path.stateSegment H w ∈ noExitStateSet R H →
      ENNReal.ofReal (mixedStoppedWeight path K u R H w) =
        mixedFullStatePathDensity hH.le K₀ K T u (path.stateSegment H w) := by
  filter_upwards [path.pathwise H hH, path.stateSegment_ae_extend hH] with w hw he
  intro hSafe
  have hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 H) :=
    (continuousOn_pi.2 fun i s hs ↦ (hw.2 s hs i).continuousAt.continuousWithinAt).add hw.1
  have hn := (mem_noExitStateSet_iff hR hH.le (path.stateSegment H w)).mp hSafe
  have hn' : noExitOn R H (fun s ↦ path.state s w) := by
    intro s hs
    simpa only [he s hs] using hn s hs
  have ha := native_full_action_eq_on_noExit path K hT u R hH.le w hc hn'
  have hcon := full_action_eq_on hH.le K₀ K T u (x := extendPath hH.le (path.stateSegment H w))
    (y := fun s ↦ path.state s w) he
  unfold mixedStoppedWeight mixedFullStatePathDensity
  rw [hcon, ha]

end C173.Call46
