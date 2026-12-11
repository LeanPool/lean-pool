/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StoppedGridBounds
public import LeanPool.C173.C173StoppedRemainder

/-! # Native stopped-path residual convergence -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped NNReal Topology

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The predictable weighted square is exactly its stopped-prefix sum
when the native state is continuous. -/
theorem stopped_rawQV_eq_prefix (path : GibbsQuarticPath P K 0 0 T)
    {R τ : ℝ} (hτ : 0 ≤ τ) (w : Ω) (i : ι)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ))
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0)
    (hend : (t n : ℝ) = τ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ j < n, (t (j + 1) : ℝ) - t j ≤ δ) :
    Call12.rawQV path i t (fun j ↦ stoppedQuadraticWeight path R τ (t j) (t j).coe_nonneg i) n w =
      ∑ j ∈ range (nativeStopPrefix path R τ t n w), (path.state (t j) w i)^2 *
        ((nativeHarmonicCell path t w i j).dw ^ 2-(nativeHarmonicCell path t w i j).dt) := by
  classical
  obtain ⟨k, hk, hakt, _, _⟩ := radius_stop_grid_prefix path hτ hδ w hc ht h0 hend hm
  rw [nativeStopPrefix_eq path hk hakt]
  unfold Call12.rawQV
  rw [← Finset.sum_subset (Finset.range_mono hk)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjk := Finset.mem_range.mp hj
    simp only [stoppedQuadraticWeight,
      ite_eq_left ((hakt j (hjk.le.trans hk)).2 hjk), nativeHarmonicCell]
  · intro j hj hjk
    have hn : w ∉ Call11.alive path R τ (t j) (t j).coe_nonneg := fun h ↦
      hjk (Finset.mem_range.mpr ((hakt j (Finset.mem_range.mp hj).le).1 h))
    simp [stoppedQuadraticWeight, hn]

/-- On a continuous physical trajectory, a bounded Brownian grid energy
suffices to make the native stopped residual vanish along the grid family. -/
theorem native_stopped_remainder_tendsto (path : GibbsQuarticPath P K 0 0 T)
    {A : Type*} {l : Filter A} (u R : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (w : Ω) (i : ι)
    (hc : ContinuousOn (fun s ↦ path.state s w) (Icc 0 τ))
    {n : A → ℕ} {t : A → ℕ → ℝ≥0} {δ : A → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0))
    (hdx : ∀ a j, j < n a →
      Call02.dx (nativeHarmonicCell path (t a) w i j) (Real.sqrt (2 * T)) =
        path.state (t a (j + 1)) w i - path.state (t a j) w i)
    (henergy : ∀ᶠ a in l,
      (∑ j ∈ range (n a), (nativeHarmonicCell path (t a) w i j).dw ^ 2) ≤ τ + 1) :
    Tendsto (fun a ↦ ∑ j ∈ range (nativeStopPrefix path R τ (t a) (n a) w),
      gridRemainderRow u (Real.sqrt (2 * T)) (path.state (t a j) w i)
        (nativeHarmonicCell path (t a) w i j))
      l (𝓝 0) := by
  let x (s : ℝ) := path.state s w i
  let f (s : ℝ) := quarticForce K 0 0 (path.state s w) i
  let σ := Real.sqrt (2 * T)
  let k (a : A) := nativeStopPrefix path R τ (t a) (n a) w
  let cell (a : A) := nativeHarmonicCell path (t a) w i
  have hx : ContinuousOn x (Icc 0 τ) := (continuous_apply i).comp_continuousOn hc
  have hf : ContinuousOn f (Icc 0 τ) :=
    ((continuous_apply i).comp (continuous_quarticForce K 0 0)).comp_continuousOn hc
  obtain ⟨M, hXM⟩ := isCompact_Icc.bddAbove_image hx.abs
  obtain ⟨C, hFC⟩ := isCompact_Icc.bddAbove_image hf.norm
  let D (a : A) := (gridMaxIncrement x (t a) (n a) : ℝ)
  let E (a : A) := C^2 * δ a * τ
  let B := τ+1
  have hD : Tendsto D l (𝓝 0) := gridMax_increment_tendsto hx ht hend hm hlim
  have hE : Tendsto E l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := C^2)).mul hlim).mul (tendsto_const_nhds (x := τ))
  have hsE := (Real.continuous_sqrt.tendsto 0).comp hE
  have hBnd : Tendsto (fun a ↦
    6*|u| * (max M 1)^2 * (E a + 2*|σ| * Real.sqrt B * Real.sqrt (E a)) +
    (4*|u| * max M 1 * D a + |u| * (D a)^2) * (2*σ^2 * B + 2*E a)) l (𝓝 0) := by
    have h1 := hE.add ((tendsto_const_nhds (x := 2*|σ| * Real.sqrt B)).mul hsE)
    have h2 := ((tendsto_const_nhds (x := 4*|u| * max M 1)).mul hD).add
      ((tendsto_const_nhds (x := |u|)).mul (hD.pow 2))
    have h3 := (tendsto_const_nhds (x := 2*σ^2 * B)).add
      ((tendsto_const_nhds (x := (2:ℝ))).mul hE)
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul, zero_add,
      zero_pow (by decide : 2 ≠ 0)] using
      (((tendsto_const_nhds (x := 6*|u| * (max M 1)^2)).mul h1).add (h2.mul h3))
  apply squeeze_zero_norm' _ hBnd
  filter_upwards [henergy] with a hba
  have hk : k a ≤ n a := by
    classical
    unfold k nativeStopPrefix
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hxM (j : ℕ) (hj : j ∈ range (k a)) : |x (t a j)| ≤ max M 1 := by
    have htj : (t a j : ℝ) ≤ τ := by
      rw [← hend a]
      exact_mod_cast ht a ((Finset.mem_range.mp hj).le.trans hk)
    exact (hXM ⟨_, ⟨(t a j).coe_nonneg, htj⟩, rfl⟩).trans (le_max_left _ _)
  have hD' (j : ℕ) (hj : j ∈ range (k a)) : |Call02.dx (cell a j) σ| ≤ D a := by
    have hj' := (Finset.mem_range.mp hj).trans_le hk
    rw [hdx a j hj']
    have hle := Finset.le_sup (f := fun j ↦ Real.toNNReal |x (t a (j + 1)) - x (t a j)|)
      (Finset.mem_range.mpr hj')
    have hle' := NNReal.coe_le_coe.mpr hle
    rw [Real.coe_toNNReal _ (abs_nonneg _)] at hle'
    exact hle'
  have hforce : (∑ j ∈ range (k a), (cell a j).forceIntegral^2) ≤ E a :=
    gridForce_energy_bound (ht a) (h0 a) (hend a) hk (hδ a)
      (fun s hs ↦ hFC ⟨s, hs, rfl⟩) (hm a)
  have hnoise : (∑ j ∈ range (k a), (cell a j).dw ^ 2) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun j _ _ ↦ sq_nonneg ((cell a j).dw))).trans hba
  refine (grid_remainder_bound (range (k a)) (cell a) (fun j ↦ x (t a j)) u σ (max M 1) (D a)
    (zero_le_one.trans (le_max_right _ _)) (NNReal.coe_nonneg _) hxM hD').trans ?_
  have hA0 : 0 ≤ ∑ j ∈ range (k a), (cell a j).forceIntegral^2 :=
    Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hE0 := hA0.trans hforce
  have hD0 : 0 ≤ D a := NNReal.coe_nonneg _
  gcongr

end
end C173
