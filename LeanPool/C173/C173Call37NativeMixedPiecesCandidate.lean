/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call33MixedNativeGrid
public import LeanPool.C173.C173Call33EdgeQVNative
public import LeanPool.C173.C173Call37ProjectedGridCandidate
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Native predictable QV and exact-integrated-force bulk for hExtra -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set Finset
open scoped BigOperators NNReal Topology Interval

namespace C173.Call37

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K₀ : ι → ι → ℝ} {T : ℝ}

/-- The unit indicator of the actual strict left-alive event. -/
def unitAlive (path : GibbsQuarticPath P K₀ 0 0 T)
    (R τ : ℝ) (s : ℝ≥0) (w : Ω) : ℝ := by
  classical
  exact if w ∈ Call11.alive path R τ s s.coe_nonneg then 1 else 0

/-- The bare left-alive weight, without the homogeneous quartic factor x²,
is measurable at the same accepted physical past. -/
theorem unitAlive_measurable (path : GibbsQuarticPath P K₀ 0 0 T)
    (R τ : ℝ) (s : ℝ≥0) :
    Measurable[path.past (s : ℝ)] (unitAlive path R τ s) := by
  classical
  exact measurable_const.piecewise (Call11.measurable_alive path (R := R) (τ := τ) s.coe_nonneg)
    measurable_const

/-- Centered site squares for the mixed stopped log use the bare unit
indicator on the actual native increments. -/
theorem bare_site_qv_tendsto (path : GibbsQuarticPath P K₀ 0 0 T)
    (hT : 0 < T) (R τ : ℝ) (i : ι)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun a ↦ Call12.rawQV path i (t a)
      (fun j ↦ unitAlive path R τ (t a j)) (n a)) atTop (fun _ ↦ 0) := by
  classical
  apply Call12.native_weighted_qv_tendsto path hT i
    (C := 1) (τ := τ) (by norm_num) (fun a ↦ (ht a).monotoneOn _)
    (fun a j _ ↦ unitAlive_measurable path R τ (t a j)) _ _ hδ hm hlim
  · intro a j _
    exact Eventually.of_forall fun w ↦ by unfold unitAlive; split <;> norm_num
  · intro a
    rw [hend, h0, sub_zero]

/-- Centered edge squares on the same bare indicator. This only invokes
the checked edge QV theorem; it does not rebuild the edge Brownian law. -/
theorem bare_edge_qv_tendsto [IsProbabilityMeasure P]
    (path : GibbsQuarticPath P K₀ 0 0 T)
    (hT : 0 < T) (R τ : ℝ) {i l : ι} (hil : i ≠ l)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun a ↦ Call33.rawEdgeQV path i l (t a)
      (fun j ↦ unitAlive path R τ (t a j)) (n a)) atTop (fun _ ↦ 0) := by
  classical
  apply Call33.native_edge_qv_tendsto path hT hil
    (τ := τ) (fun a ↦ (ht a).monotoneOn _)
    (fun a j _ ↦ unitAlive_measurable path R τ (t a j)) _ _ hδ hm hlim
  · intro a j _
    exact Eventually.of_forall fun w ↦ by unfold unitAlive; split <;> norm_num
  · intro a
    rw [hend, h0, sub_zero]

/-- The deterministic mixed added-log bulk on the active prefix. It uses
the actual reference force integral, not an Euler-force product. -/
def addedBulk (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u : ℝ) (t : ℕ → ℝ≥0) (k : ℕ) (w : Ω) : ℝ :=
  let x (s : ℝ) := path.state s w
  show ℝ from -((Call33.quadShift K₀ K (x 0) + Call33.quadShift K₀ K (x (t k)))/(2 * T)) +
    (t k : ℝ) * (∑ i, (K i i-K₀ i i))/2 -
    (∑ i, ∑ j ∈ range k, Call33.deltaForce K₀ K (x (t j)) i *
      (∫ s in (t j : ℝ)..(t (j + 1) : ℝ), quarticForce K₀ 0 0 (x s) i))/(2 * T) -
    (∑ i, ∑ j ∈ range k, (Call33.deltaForce K₀ K (x (t j)) i) ^ 2 *
      ((t (j + 1) : ℝ)-t j))/(4 * T) -
    u * (∑ i, ∑ j ∈ range k, (Call33.deltaForce K₀ K (x (t j)) i * (x (t j) i) ^ 3) *
      ((t (j + 1) : ℝ)-t j))/(2 * T)

/-- All deterministic terms in the literal mixed added log tend to the
exact extra continuum action on every continuous physical reference path. -/
theorem addedBulk_tendsto (path : GibbsQuarticPath P K₀ 0 0 T)
    (K : ι → ι → ℝ) (u R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ))
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun a ↦ addedBulk path K u (t a)
      (nativeStopPrefix path R τ (t a) (n a) w) w)
      atTop (𝓝 (Call33.nativeQuadraticStoppedAction path K u R τ w)) := by
  let k (a : ℕ) := nativeStopPrefix path R τ (t a) (n a) w
  let p (a : ℕ) (j : ℕ) : ℝ := t a j
  let ρ := radiusStop path R τ w
  have hρ := radiusStop_mem_Icc path hτ (R := R) w
  have hp (a : ℕ) : Monotone (p a) := fun _ _ h ↦ by exact_mod_cast ht a h
  have hcut (a : ℕ) : k a ≤ n a ∧ p a (k a) ∈ Icc ρ τ ∧ p a (k a) - ρ ≤ δ a := by
    obtain ⟨j, hj, hact, hlo, hclose⟩ := radius_stop_grid_prefix path hτ (hδ a) w hc
      (ht a) (h0 a) (hend a) (hm a)
    have hEq : k a = j := nativeStopPrefix_eq path hj hact
    rw [hEq]
    exact ⟨hj, ⟨hlo, (hp a hj).trans_eq (hend a)⟩, hclose⟩
  have hmesh (a j : ℕ) (hj : j < k a) : p a (j + 1)-p a j ≤ δ a :=
    hm a j (hj.trans_le (hcut a).1)
  have htend : Tendsto (fun a ↦ p a (k a)) atTop (𝓝 ρ) := by
    have hUpper : Tendsto (fun a ↦ ρ + δ a) atTop (𝓝 ρ) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ρ)).add hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun a ↦ (hcut a).2.1.1) ?_
    intro a
    linarith only [(hcut a).2.2]
  have hrim {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 τ))
      (hg : ContinuousOn g (Icc 0 τ)) :
      Tendsto (fun a ↦ ∑ j ∈ range (k a), f (p a j) *
        (∫ s in p a j..p a (j + 1), g s)) atTop
        (𝓝 (∫ s in 0..ρ, f s * g s)) :=
    stopped_left_integral_tendsto hρ hf hg p k δ hp h0
      (fun a ↦ (hcut a).2.1) hmesh (fun a ↦ (hcut a).2.2) hlim
  have hleft {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 τ)) :
      Tendsto (fun a ↦ ∑ j ∈ range (k a), f (p a j) * (p a (j + 1)-p a j))
        atTop (𝓝 (∫ s in 0..ρ, f s)) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      hrim hf (continuousOn_const (c := (1 : ℝ)))
  let x (s : ℝ) := path.state s w
  let F (i : ι) (s : ℝ) := Call33.deltaForce K₀ K (x s) i
  let G (i : ι) (s : ℝ) := quarticForce K₀ 0 0 (x s) i
  let V (s : ℝ) := Call33.quadShift K₀ K (x s)
  have hF (i : ι) : ContinuousOn (F i) (Icc 0 τ) := by
    have h : Continuous (fun y : ι → ℝ ↦ Call33.deltaForce K₀ K y i) := by
      unfold Call33.deltaForce
      fun_prop
    exact h.comp_continuousOn hc
  have hG (i : ι) : ContinuousOn (G i) (Icc 0 τ) :=
    ((continuous_apply i).comp (continuous_quarticForce K₀ 0 0)).comp_continuousOn hc
  have hx (i : ι) : ContinuousOn (fun s ↦ x s i) (Icc 0 τ) :=
    (continuous_apply i).comp_continuousOn hc
  have hV : ContinuousOn V (Icc 0 τ) := by
    have h : Continuous (fun y : ι → ℝ ↦ Call33.quadShift K₀ K y) := by
      unfold Call33.quadShift quarticPotential
      fun_prop
    exact h.comp_continuousOn hc
  have hVlim : Tendsto (fun a ↦ V (p a (k a))) atTop (𝓝 (V ρ)) :=
    (hV ρ hρ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htend,
      Eventually.of_forall fun a ↦ ⟨hρ.1.trans (hcut a).2.1.1, (hcut a).2.1.2⟩⟩)
  have hFG := tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset ι)) ↦ hrim (hF i) (hG i))
  have hFF := tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset ι)) ↦ hleft ((hF i).pow 2))
  have hFX := tendsto_finsetSum univ
    (fun i (_ : i ∈ (univ : Finset ι)) ↦ hleft ((hF i).mul ((hx i).pow 3)))
  let tr := ∑ i, (K i i-K₀ i i)
  have hend' := ((tendsto_const_nhds (x := V 0)).add hVlim).div_const (2 * T)
  have ht' := (htend.mul (tendsto_const_nhds (x := tr))).div_const 2
  have hjoin := ((((hend'.neg.add ht').sub (hFG.div_const (2 * T))).sub
    (hFF.div_const (4 * T))).sub (((tendsto_const_nhds (x := u)).mul hFX).div_const (2 * T)))
  -- Only the interval integral of a finite spatial sum remains to identify.
  convert hjoin using 1
  · rfl
  · simp only [Call33.nativeQuadraticStoppedAction]
    have hIntFG (i : ι) (_ : i ∈ (univ : Finset ι)) :
        IntervalIntegrable (fun s ↦ F i s * G i s) volume 0 ρ :=
      (((hF i).mul (hG i)).mono (Icc_subset_Icc_right hρ.2)).intervalIntegrable_of_Icc hρ.1
    have hIntFF (i : ι) (_ : i ∈ (univ : Finset ι)) :
        IntervalIntegrable (fun s ↦ (F i s) ^ 2) volume 0 ρ :=
      (((hF i).pow 2).mono (Icc_subset_Icc_right hρ.2)).intervalIntegrable_of_Icc hρ.1
    have hIntFX (i : ι) (_ : i ∈ (univ : Finset ι)) :
        IntervalIntegrable (fun s ↦ F i s * (x s i) ^ 3) volume 0 ρ :=
      (((hF i).mul ((hx i).pow 3)).mono (Icc_subset_Icc_right hρ.2)).intervalIntegrable_of_Icc hρ.1
    rw [intervalIntegral.integral_finsetSum hIntFG, intervalIntegral.integral_finsetSum hIntFF,
      intervalIntegral.integral_finsetSum hIntFX]
    rfl

/-- Actual projected row replacement, for either a site (weight δ_i)
or an edge (weight δ_i−δ_l), along the literal active prefix.
This uses the native integrated-force equations for both selected sites. -/
theorem native_projected_replacement_tendsto (path : GibbsQuarticPath P K₀ 0 0 T)
    (R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (w : Ω)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ))
    (i l : ι) (c : ℝ)
    {n : ℕ → ℕ} {t : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ atTop (𝓝 0))
    (hdx : ∀ a j, j < n a → ∀ r : ι,
      Call02.dx (nativeHarmonicCell path (t a) w r j) (Real.sqrt (2 * T)) =
        path.state (t a (j + 1)) w r - path.state (t a j) w r) :
    Tendsto (fun a ↦ ∑ j ∈ range (nativeStopPrefix path R τ (t a) (n a) w),
      (((path.state (t a (j + 1)) w i-c * path.state (t a (j + 1)) w l) -
        (path.state (t a j) w i-c * path.state (t a j) w l)) ^ 2 -
      (Real.sqrt (2 * T) *
        ((nativeHarmonicCell path (t a) w i j).dw-c * (nativeHarmonicCell path (t a) w l
          j).dw)) ^ 2))
      atTop (𝓝 0) := by
  let k (a : ℕ) := nativeStopPrefix path R τ (t a) (n a) w
  have hk (a : ℕ) : k a ≤ n a := by
    classical
    unfold k nativeStopPrefix
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hx (r : ι) : ContinuousOn (fun s ↦ path.state s w r) (Icc 0 τ) :=
    (continuous_apply r).comp_continuousOn hc
  have hf (r : ι) : ContinuousOn (fun s ↦ quarticForce K₀ 0 0 (path.state s w) r) (Icc 0 τ) :=
    ((continuous_apply r).comp (continuous_quarticForce K₀ 0 0)).comp_continuousOn hc
  apply projected_grid_square_error_tendsto hτ ((hx i).sub ((hx l).const_mul c))
    ((hf i).sub ((hf l).const_mul c)) hk ht h0 hend hδ hm hlim
  intro a j hj
  have hjn := hj.trans_le (hk a)
  have hlo : (t a j : ℝ) ≤ t a (j + 1) := by exact_mod_cast ht a (Nat.le_succ j)
  have hEnd : (t a (j + 1) : ℝ) ≤ τ := by rw [← hend a]; exact_mod_cast ht a hjn
  have hint (r : ι) :
      IntervalIntegrable (fun s ↦ quarticForce K₀ 0 0 (path.state s w) r) volume
        (t a j : ℝ) (t a (j + 1) : ℝ) :=
    ((hf r).mono (Icc_subset_Icc (t a j).coe_nonneg hEnd)).intervalIntegrable_of_Icc hlo
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hint i) ((hint l).const_mul c),
    intervalIntegral.integral_const_mul]
  have hi := hdx a j hjn i
  have hl := hdx a j hjn l
  simp only [Call02.dx, nativeHarmonicCell] at hi hl ⊢
  have hcl := congrArg (fun z : ℝ ↦ c * z) hl
  nlinarith only [hi, hcl]

end C173.Call37
