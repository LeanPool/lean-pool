/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAirySpectralSum
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryOccupiedEnvelope
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryFreeLimit
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Hermite airy extended kernel -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PathLaws

private noncomputable def spectralMeshStep (h : ℝ) (m : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h)).indicator
    (fun _ => a j) x
private theorem spectralMeshStep_eq (h : ℝ) (hh : 0 < h) (m : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    spectralMeshStep h m a x =
      if 0 ≤ x ∧ ⌊x / h⌋₊ < m then a ⌊x / h⌋₊ else 0 := by
  classical
  -- A nonnegative point lies in the unique cell indexed by its natural floor.
  have hinterval (j : ℕ) :
      x ∈ Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h) ↔ 0 ≤ x ∧ ⌊x / h⌋₊ = j := by
    constructor
    · intro hx
      have hx0 : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg j) hh.le).trans hx.1
      exact ⟨hx0, (Nat.floor_eq_iff (div_nonneg hx0 hh.le)).2
        ⟨(le_div_iff₀ hh).2 hx.1, (div_lt_iff₀ hh).2 hx.2⟩⟩
    · rintro ⟨hx0, hj⟩
      have hx := (Nat.floor_eq_iff (div_nonneg hx0 hh.le)).1 hj
      exact ⟨(le_div_iff₀ hh).1 hx.1, (div_lt_iff₀ hh).1 hx.2⟩
  unfold spectralMeshStep
  split_ifs with hx
  · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hx.2)]
    · exact indicator_of_mem ((hinterval _).2 ⟨hx.1, rfl⟩) _
    · intro j _ hne
      exact indicator_of_notMem (fun hjx => hne ((hinterval j).mp hjx).2.symm) _
  · apply Finset.sum_eq_zero
    intro j hj
    exact indicator_of_notMem
      (fun hjx => hx ⟨((hinterval j).mp hjx).1, ((hinterval j).mp hjx).2 ▸ Finset.mem_range.1 hj⟩) _
-- Each mesh step is a finite sum of integrable constants on bounded cells.
private theorem integrable_spectralMeshStep (h : ℝ) (m : ℕ) (a : ℕ → ℝ) :
    Integrable (spectralMeshStep h m a) := by
  classical
  -- Each bounded cell carries an integrable constant.
  unfold spectralMeshStep
  apply integrable_finsetSum
  intro j _
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact integrableOn_const (by simp [Real.volume_Ico])

private theorem integral_spectralMeshStep (h : ℝ) (hh : 0 < h) (m : ℕ) (a : ℕ → ℝ) :
    Integrable (spectralMeshStep h m a) ∧
      ∫ x, spectralMeshStep h m a x = h * ∑ j ∈ Finset.range m, a j := by
  classical
  refine ⟨integrable_spectralMeshStep h m a, ?_⟩
  -- Integrate each constant cell and use its length h.
  unfold spectralMeshStep
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ measurableSet_Ico, measureReal_def, Real.volume_Ico]
    have hv : ((j : ℝ) + 1) * h - (j : ℝ) * h = h := by ring
    simp [hv, hh.le, smul_eq_mul]
  · intro j _
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by simp [Real.volume_Ico])

-- Compare each left endpoint to its cell using h ≤ 1.
private theorem spectralMesh_exp_sum_bound (h k : ℝ) (m : ℕ)
    (hh : 0 < h) (hh1 : h ≤ 1) (hk : 0 < k) :
    IntegrableOn (fun x : ℝ => Real.exp (-k*x)) (Ici (0 : ℝ)) ∧
    h * ∑ j ∈ Finset.range m, Real.exp (-k * ((j : ℝ)*h)) ≤
      Real.exp k * ∫ x in Ici (0 : ℝ), Real.exp (-k*x) := by
  let g : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun x => Real.exp k * Real.exp (-k*x))
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-k*x)) (Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 (exp_neg_integrableOn_Ioi 0 hk)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ici).2 (hi.const_mul _)
  -- Compare each cell value with the exponential majorant pointwise.
  have hb : ∀ x, spectralMeshStep h m (fun j => Real.exp (-k * ((j : ℝ)*h))) x ≤ g x := by
    intro x
    rw [spectralMeshStep_eq h hh]
    by_cases hx : 0 ≤ x
    · rw [show g x = Real.exp k * Real.exp (-k*x) from indicator_of_mem hx _]
      by_cases hj : ⌊x / h⌋₊ < m
      · rw [ite_eq_left ⟨hx, hj⟩, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hcell : x < ((⌊x / h⌋₊ : ℕ) + 1 : ℝ) * h :=
          (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (x / h))
        have hgap : x - (⌊x / h⌋₊ : ℝ)*h ≤ 1 := by linarith
        nlinarith only [mul_le_mul_of_nonneg_left hgap hk.le]
      · rw [ite_eq_right (fun H => hj H.2)]
        positivity
    · rw [ite_eq_right (fun H => hx H.1), show g x = 0 from indicator_of_notMem hx _]
  refine ⟨hi, ?_⟩
  -- Integrate the comparison and identify the mesh sum.
  have hsum := integral_mono (integral_spectralMeshStep h hh m _).1 hg hb
  rw [(integral_spectralMeshStep h hh m _).2] at hsum
  simpa only [g, integral_indicator measurableSet_Ici, integral_const_mul] using hsum
/-- Convert finitely many weighted samples to a cell integral. An exponential
sample bound gives one integrable envelope on the complete positive half-line. -/
private theorem tendsto_spectralMesh_sum {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hm : ∀ᶠ n in atTop, h n ≤ 1) (m : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ᶠ n in atTop, ∀ j < m n, |a n j| ≤ C * Real.exp (-c * ((j : ℝ) * h n)))
    (hpoint : ∀ᵐ x ∂volume.restrict (Ici (0 : ℝ)),
      Tendsto (fun n => if ⌊x / h n⌋₊ < m n then a n ⌊x / h n⌋₊ else 0) atTop (𝓝 (f x))) :
    IntegrableOn f (Ici (0 : ℝ)) ∧ Tendsto (fun n => h n * ∑ j ∈ Finset.range (m n), a n j) atTop
      (𝓝 (∫ x in Ici (0 : ℝ), f x)) := by
  let b := (Ici (0 : ℝ)).indicator (fun x => C * Real.exp c * Real.exp (-c * x))
  have hb : Integrable b volume := by
    apply (integrable_indicator_iff measurableSet_Ici).2
    apply Integrable.const_mul
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (exp_neg_integrableOn_Ioi 0 hc)
  -- The cell bound produces an integrable exponential majorant.
  have hdom : ∀ᶠ n in atTop, ∀ x, ‖spectralMeshStep (h n) (m n) (a n) x‖ ≤ b x := by
      filter_upwards [hm, hbound] with n hhn ha
      intro x
      rw [spectralMeshStep_eq _ (hh n)]
      by_cases hx : 0 ≤ x
      · rw [show b x = C * Real.exp c * Real.exp (-c * x) from indicator_of_mem hx _]
        by_cases hj : ⌊x / h n⌋₊ < m n
        · rw [ite_eq_left ⟨hx, hj⟩, Real.norm_eq_abs]
          have hcell : x < ((⌊x / h n⌋₊ : ℕ) + 1 : ℝ) * h n :=
            (div_lt_iff₀ (hh n)).1 (Nat.lt_floor_add_one (x / h n))
          calc
            _ ≤ C * Real.exp (-c * ((⌊x / h n⌋₊ : ℕ) * h n)) := ha _ hj
            _ ≤ C * Real.exp (c + -c * x) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
              have hx' : x - (⌊x / h n⌋₊ : ℕ) * h n ≤ 1 := by linarith
              nlinarith only [mul_le_mul_of_nonneg_left hx' hc.le]
            _ = _ := by rw [Real.exp_add]; ring
        · rw [ite_eq_right (fun H => hj H.2), norm_zero]
          positivity
      · rw [ite_eq_right (fun H => hx H.1), norm_zero, show b x = 0 from indicator_of_notMem hx _]
  have hlim : ∀ᵐ x, Tendsto (fun n => spectralMeshStep (h n) (m n) (a n) x) atTop
      (𝓝 ((Ici (0 : ℝ)).indicator f x)) := by
      rw [ae_restrict_iff' measurableSet_Ici] at hpoint
      filter_upwards [hpoint] with x hfx
      by_cases hx : 0 ≤ x
      · have hf := hfx hx
        rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx)]
        simpa only [spectralMeshStep_eq _ (hh _), hx, true_and] using hf
      · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx)]
        simp only [spectralMeshStep_eq _ (hh _), hx, false_and, ite_false,
          tendsto_const_nhds]
  -- Pass the majorant to the limit and retain integrability of the limit.
  have hfin : Integrable ((Ici (0 : ℝ)).indicator f) := by
    apply hb.mono' (hf.measurable.indicator measurableSet_Ici).aestronglyMeasurable
    filter_upwards [hlim] with x hx
    apply le_of_tendsto hx.norm
    filter_upwards [hdom] with n hn
    exact hn x
  refine ⟨(integrable_indicator_iff measurableSet_Ici).1 hfin, ?_⟩
  have hl := tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun n => (integral_spectralMeshStep _ (hh n) _ _).1.aestronglyMeasurable)
    (hdom.mono fun _ hn => ae_of_all _ hn) hb hlim
  simpa only [(integral_spectralMeshStep _ (hh _) _ _).2, integral_indicator measurableSet_Ici]
    using hl
/-- An assumed outward per-mode estimate yields an exponential mesh bound with
a separable spatial factor, in Adler–van Moerbeke (2005), Proposition 7.1.
This auxiliary estimate is to be instantiated by the uniform mode envelope. -/
theorem hermite_occupied_mesh_bound_of_mode_bound
    (N : ℕ) (hN : 0 < N) (j : ℕ) (hj : j < N)
    (d u v M C A c D : ℝ) (hC : 0 ≤ C)
    (hD : |d| ≤ D) (hdecay : D < 2 * A)
    (hu : -M ≤ u) (hv : -M ≤ v)
    (hmode : ∀ (m : ℕ), m < N → ∀ x : ℝ, -M ≤ x →
      (N : ℝ)^((1 : ℝ)/12) * |hermiteMode m
        (2 * Real.sqrt N + Real.sqrt ((N : ℝ)^(-(1 : ℝ)/3)) * x)| ≤
      C * Real.exp (-A * ((N : ℝ)^(-(1 : ℝ)/3) * ((N : ℝ) - m)) - c*x)) :
    let h := (N : ℝ)^(-(1 : ℝ)/3)
    let m := N - 1 - j
    |Real.exp (d * (h * ((N : ℝ) - m))) *
      ((N : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt N + Real.sqrt h * u)) *
      ((N : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt N + Real.sqrt h * v))| ≤
      C^2 * Real.exp (-(2*A-D) * ((j : ℝ)*h) - c*(u+v)) := by
  intro h m
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := Real.rpow_pos_of_pos hNr _
  have hm : m < N := by dsimp [m]; omega
  have hgap : ((j : ℝ) + 1) = (N : ℝ) - m := by
    dsimp [m]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [Nat.cast_one]
    ring
  have hg : 0 ≤ h * ((N : ℝ) - m) := by rw [← hgap]; positivity
  have hjgap : (j : ℝ)*h ≤ h * ((N : ℝ) - m) := by rw [← hgap]; nlinarith
  have hd' : d ≤ D := (le_abs_self d).trans hD
  have he : d * (h * ((N : ℝ) - m)) ≤ D * (h * ((N : ℝ) - m)) :=
    mul_le_mul_of_nonneg_right hd' hg
  have hu' := hmode m hm u hu
  have hv' := hmode m hm v hv
  have hp : 0 ≤ (N : ℝ)^((1 : ℝ)/12) := (Real.rpow_pos_of_pos hNr _).le
  -- Multiply the two outward mode estimates and the clock weight.
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
    abs_of_nonneg hp]
  calc
    _ ≤ Real.exp (d * (h * ((N : ℝ) - m))) *
        (C * Real.exp (-A * (h * ((N : ℝ) - m)) - c*u)) *
        (C * Real.exp (-A * (h * ((N : ℝ) - m)) - c*v)) := by
      gcongr
    _ = C^2 * Real.exp (d * (h * ((N : ℝ) - m)) -
        2*A*(h * ((N : ℝ) - m)) - c*(u+v)) := by
      rw [show d * (h * ((N : ℝ) - m)) - 2*A*(h * ((N : ℝ) - m)) - c*(u+v) =
        (d * (h * ((N : ℝ) - m)) + (-A * (h * ((N : ℝ) - m)) - c*u)) +
          (-A * (h * ((N : ℝ) - m)) - c*v) by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg C)
      have hdec := mul_le_mul_of_nonneg_left hjgap (show 0 ≤ 2*A-D by linarith)
      nlinarith only [he, hdec]
/-- The uniform per-mode envelope implies a uniform separable bound on the
actual conjugated occupied kernel, as in Adler–van Moerbeke (2005),
Proposition 7.1. The per-mode estimate is supplied separately. -/
theorem hermiteOccupied_edge_bound_of_mode_bound (M C A c D : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c) (hdecay : D < 2 * A)
    (hmode : ∀ᶠ n : ℕ in atTop, ∀ m < n, ∀ x : ℝ, -M ≤ x →
      (n : ℝ)^((1 : ℝ)/12) * |hermiteMode m
        (2 * Real.sqrt n + Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * x)| ≤
      C * Real.exp (-A * ((n : ℝ)^(-(1 : ℝ)/3) * ((n : ℝ) - m)) - c*x)) :
    let k := 2*A-D
    0 < c ∧ IntegrableOn (fun z : ℝ => Real.exp (-k*z)) (Ici (0 : ℝ)) ∧
    IntegrableOn (fun x : ℝ => Real.exp (-c*x)) (Ici (-M)) ∧
    ∀ᶠ n : ℕ in atTop, ∀ d u v : ℝ, |d| ≤ D → -M ≤ u → -M ≤ v →
      let h := (n : ℝ)^(-(1 : ℝ)/3)
      |Real.sqrt h * Real.exp ((n : ℝ) * (d*h)) *
        hermiteOccupied n (d*h)
          (2 * Real.sqrt n + Real.sqrt h * u)
          (2 * Real.sqrt n + Real.sqrt h * v)| ≤
      (C^2 * Real.exp k * ∫ z in Ici (0 : ℝ), Real.exp (-k*z)) *
        Real.exp (-c*(u+v)) := by
  intro k
  have hk : 0 < k := by dsimp [k]; linarith
  have hi : IntegrableOn (fun z : ℝ => Real.exp (-k*z)) (Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 (exp_neg_integrableOn_Ioi 0 hk)
  have hsp : IntegrableOn (fun x : ℝ => Real.exp (-c*x)) (Ici (-M)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 (exp_neg_integrableOn_Ioi (-M) hc)
  refine ⟨hc, hi, hsp, ?_⟩
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hh0 : Tendsto (fun n : ℕ => (n : ℝ)^(-(1 : ℝ)/3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hh1 : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-(1 : ℝ)/3) ≤ 1 :=
    (hh0.eventually_lt_const zero_lt_one).mono fun _ ht => ht.le
  -- Use the same eventual rank for all clocks and spatial points.
  filter_upwards [hn, hh1, hmode] with n hn' hh' hm'
  intro d u v hd hu hv
  let h := (n : ℝ)^(-(1 : ℝ)/3)
  let a : ℕ → ℝ := fun j =>
    let m := n - 1 - j
    Real.exp (d * (h * ((n : ℝ) - m))) *
      ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt n + Real.sqrt h * u)) *
      ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt n + Real.sqrt h * v))
  have hpos : 0 < h := Real.rpow_pos_of_pos (by exact_mod_cast hn') _
  have hsample : ∀ j ∈ Finset.range n,
      |a j| ≤ C^2 * Real.exp (-k*((j : ℝ)*h)) * Real.exp (-c*(u+v)) := by
    intro j hj
    have ht := hermite_occupied_mesh_bound_of_mode_bound n hn' j (Finset.mem_range.mp hj)
      d u v M C A c D hC hd hdecay hu hv hm'
    simpa only [a, h, k, Real.exp_sub, div_eq_mul_inv, Real.exp_neg, neg_mul, mul_assoc] using ht
  have hsum : h * ∑ j ∈ Finset.range n, |a j| ≤
      (C^2 * Real.exp k * ∫ z in Ici (0 : ℝ), Real.exp (-k*z)) *
        Real.exp (-c*(u+v)) := by
    have hmesh := (spectralMesh_exp_sum_bound h k n hpos hh' hk).2
    have hnonneg : 0 ≤ C^2 * Real.exp (-c*(u+v)) := by positivity
    calc
      _ ≤ h * ∑ j ∈ Finset.range n,
          C^2 * Real.exp (-k*((j : ℝ)*h)) * Real.exp (-c*(u+v)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsample) hpos.le
      _ = (C^2 * Real.exp (-c*(u+v))) *
          (h * ∑ j ∈ Finset.range n, Real.exp (-k*((j : ℝ)*h))) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ ≤ _ := by
        have hhbound := mul_le_mul_of_nonneg_left hmesh hnonneg
        nlinarith only [hhbound]
  -- Reindex the shared kernel, then sum the absolute sample bounds.
  change |Real.sqrt h * Real.exp ((n : ℝ) * (d*h)) *
    hermiteOccupied n (d*h) (2 * Real.sqrt n + Real.sqrt h * u)
      (2 * Real.sqrt n + Real.sqrt h * v)| ≤ _
  rw [hermiteOccupied_edge_mesh n hn' d u v]
  change |h * ∑ j ∈ Finset.range n, a j| ≤ _
  rw [abs_mul, abs_of_pos hpos]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpos.le).trans hsum
/-- Conditional occupied-kernel convergence from the uniform outward mode
estimate, using `tendsto_hermite_occupied_mesh` and Adler–van Moerbeke (2005),
Proposition 7.1. The mode estimate is discharged by the separate envelope. -/
theorem tendsto_hermiteOccupied_edge_of_mode_bound
    (u v d M C A c : ℝ) (us vs ds : ℕ → ℝ)
    (hu : Tendsto us atTop (𝓝 u)) (hv : Tendsto vs atTop (𝓝 v))
    (hd : Tendsto ds atTop (𝓝 d)) (huM : -M < u) (hvM : -M < v)
    (hC : 0 ≤ C) (hc : 0 < c) (hdecay : |d| + 1 < 2 * A)
    (hmode : ∀ᶠ n : ℕ in atTop, ∀ m < n, ∀ x : ℝ, -M ≤ x →
      (n : ℝ)^((1 : ℝ)/12) * |hermiteMode m
        (2 * Real.sqrt n + Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * x)| ≤
      C * Real.exp (-A * ((n : ℝ)^(-(1 : ℝ)/3) * ((n : ℝ) - m)) - c*x)) :
    let f := fun z : ℝ => Real.exp (d*z) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)
    (∀ z : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
      Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ici (0 : ℝ)) ∧
    Tendsto (fun n : ℕ =>
      let h := (n : ℝ)^(-(1 : ℝ)/3)
      Real.sqrt h * Real.exp ((n : ℝ) * (ds n*h)) *
        hermiteOccupied n (ds n*h)
          (2 * Real.sqrt n + Real.sqrt h * us n)
          (2 * Real.sqrt n + Real.sqrt h * vs n)) atTop
      (𝓝 (∫ z in Ici (0 : ℝ), f z)) := by
  intro f
  let h : ℕ → ℝ := fun n => if n = 0 then 1 else (n : ℝ)^(-(1 : ℝ)/3)
  let a : ℕ → ℕ → ℝ := fun n j =>
    let m := n - 1 - j
    Real.exp (ds n * (h n * ((n : ℝ) - m))) *
      ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt n + Real.sqrt (h n) * us n)) *
      ((n : ℝ)^((1 : ℝ)/12) * hermiteMode m (2 * Real.sqrt n + Real.sqrt (h n) * vs n))
  let k := 2*A - (|d| + 1)
  let K := C^2 * Real.exp (2*c*M)
  have hk : 0 < k := by dsimp [k]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  -- The one exceptional mesh width is set to one; all positive ranks use N^(-1/3).
  have hh : ∀ n, 0 < h n := by
    intro n
    by_cases hn : n = 0
    · simp [h, hn]
    · simp only [h, hn, ↓reduceIte]
      exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have heq : ∀ᶠ n in atTop, h n = (n : ℝ)^(-(1 : ℝ)/3) := by
    filter_upwards [hn] with n hn'
    simp [h, hn'.ne']
  have hzero : Tendsto h atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ)/3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    apply ht.congr'
    filter_upwards [heq] with n hn'
    simpa only [Function.comp_def, neg_div] using hn'.symm
  have hsmall : ∀ᶠ n in atTop, h n ≤ 1 :=
    (hzero.eventually_lt_const zero_lt_one).mono fun _ hx => hx.le
  -- Bound the varying clocks and positions on one eventual tail.
  have hclock : ∀ᶠ n in atTop, |ds n| ≤ |d| + 1 :=
    (hd.abs.eventually_lt_const (by linarith : |d| < |d| + 1)).mono fun _ x => x.le
  have huu : ∀ᶠ n in atTop, -M ≤ us n := (hu.eventually_const_lt huM).mono fun _ x => x.le
  have hvv : ∀ᶠ n in atTop, -M ≤ vs n := (hv.eventually_const_lt hvM).mono fun _ x => x.le
  have hbound : ∀ᶠ n in atTop, ∀ j < n, |a n j| ≤ K * Real.exp (-k * ((j : ℝ) * h n)) := by
    filter_upwards [hn, heq, hmode, hclock, huu, hvv] with n hn' hn_eq hm' hd' hu' hv'
    intro j hj
    have hb := hermite_occupied_mesh_bound_of_mode_bound n hn' j hj (ds n) (us n) (vs n)
      M C A c (|d| + 1) hC hd' hdecay hu' hv' hm'
    change |a n j| ≤ _
    have hb' : |a n j| ≤ C^2 * Real.exp (-k * ((j : ℝ)*h n) - c*(us n+vs n)) := by
      simpa only [a, hn_eq, k] using hb
    calc
      _ ≤ _ := hb'
      _ ≤ C^2 * Real.exp (-k * ((j : ℝ)*h n) + 2*c*M) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg C)
        have hsp := mul_le_mul_of_nonneg_left (show -2*M ≤ us n + vs n by linarith) hc.le
        nlinarith only [hsp]
      _ = _ := by dsimp [K]; rw [Real.exp_add]; ring
  -- The limiting Airy product is continuous and the cell values converge pointwise.
  have hf : Continuous f := by
    dsimp [f]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_airyContour.2.comp (continuous_const.add continuous_id))).mul
      (continuous_airyContour.2.comp (continuous_const.add continuous_id))
  have hpoint : ∀ᵐ z ∂volume.restrict (Ici (0 : ℝ)),
      Tendsto (fun n => if ⌊z / h n⌋₊ < n then a n ⌊z / h n⌋₊ else 0) atTop (𝓝 (f z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    have ht := (tendsto_hermite_occupied_mesh z u v d hz us vs ds hu hv hd).2.2
    apply ht.congr'
    filter_upwards [heq] with n hn'
    simp only [a, hn']
  obtain ⟨hfi, hsum⟩ := tendsto_spectralMesh_sum hh hsmall id a f hf hK hk hbound hpoint
  refine ⟨fun z => ⟨airyContour_integrable (u+z), airyContour_integrable (v+z)⟩, hfi, ?_⟩
  -- Identify each positive-rank mesh sum with the actual conjugated kernel.
  apply hsum.congr'
  filter_upwards [hn, heq] with n hn' hn_eq
  simpa only [id_eq, a, hn_eq] using (hermiteOccupied_edge_mesh n hn' (ds n) (us n) (vs n)).symm

/-- The accepted occupied-mode estimate in the mesh normalization, by
`hermiteMode_occupied_bound`. -/
theorem hermiteMode_occupied_mesh_bound (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m < n, ∀ x : ℝ, -M ≤ x →
      (n : ℝ)^((1 : ℝ)/12) * |hermiteMode m
        (2 * Real.sqrt n + Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) * x)| ≤
      C * Real.exp (-A * ((n : ℝ)^(-(1 : ℝ)/3) * ((n : ℝ) - m)) - (1/8 : ℝ)*x) := by
  obtain ⟨C, hC, hm⟩ := hermiteMode_occupied_bound A M hA hM
  refine ⟨C, hC, ?_⟩
  -- Identify the square root of the cubic mesh with the sixth-root scale.
  filter_upwards [hm, eventually_gt_atTop 0] with n hn hnpos
  intro m hmn x hx
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hs : Real.sqrt ((n : ℝ)^(-(1 : ℝ)/3)) = (n : ℝ)^(-(1 : ℝ)/6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnreal.le]
    congr 1; norm_num
  rw [hs]
  convert hn m hmn x hx using 1; ring_nf
/-- The occupied kernel converges for varying clocks and edge positions, with
integrable Airy spectral integral, by `tendsto_hermiteOccupied_edge_of_mode_bound`
and `hermiteMode_occupied_bound` (Adler–van Moerbeke, Proposition 7.1). -/
theorem tendsto_hermiteOccupied_edge (u v d : ℝ) (us vs ds : ℕ → ℝ)
    (hu : Tendsto us atTop (𝓝 u)) (hv : Tendsto vs atTop (𝓝 v))
    (hd : Tendsto ds atTop (𝓝 d)) :
    let f := fun z : ℝ => Real.exp (d*z) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)
    (∀ z : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
      Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ici (0 : ℝ)) ∧
    Tendsto (fun n : ℕ =>
      let h := (n : ℝ)^(-(1 : ℝ)/3)
      Real.sqrt h * Real.exp ((n : ℝ) * (ds n*h)) *
        hermiteOccupied n (ds n*h)
          (2 * Real.sqrt n + Real.sqrt h * us n)
          (2 * Real.sqrt n + Real.sqrt h * vs n)) atTop
      (𝓝 (∫ z in Ici (0 : ℝ), f z)) := by
  -- Choose a spatial cutoff and a mode decay rate strictly beyond the clock.
  let M := max |u| |v| + 1
  let A := |d| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have huM : -M < u := by dsimp [M]; have := le_max_left |u| |v|; have := neg_abs_le u; linarith
  have hvM : -M < v := by dsimp [M]; have := le_max_right |u| |v|; have := neg_abs_le v; linarith
  obtain ⟨C, hC, hm⟩ := hermiteMode_occupied_mesh_bound A M hA hM
  -- Apply dominated convergence with the accepted mode estimate.
  exact tendsto_hermiteOccupied_edge_of_mode_bound u v d M C A (1/8) us vs ds
    hu hv hd huM hvM hC.le (by norm_num) (by dsimp [A]; linarith [abs_nonneg d]) hm
/-- A uniform integrable separable envelope for the occupied kernel on a fixed
lower half-line and bounded clocks, by `hermiteOccupied_edge_bound_of_mode_bound`
and `hermiteMode_occupied_bound` (Adler–van Moerbeke, Proposition 7.1). -/
theorem hermiteOccupied_edge_uniform_bound (M D : ℝ) (hM : 0 ≤ M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      IntegrableOn (fun x : ℝ => Real.exp (-c*x)) (Ici (-M)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ d u v : ℝ, |d| ≤ D → -M ≤ u → -M ≤ v →
        let h := (n : ℝ)^(-(1 : ℝ)/3)
        |Real.sqrt h * Real.exp ((n : ℝ) * (d*h)) *
          hermiteOccupied n (d*h) (2 * Real.sqrt n + Real.sqrt h*u)
            (2 * Real.sqrt n + Real.sqrt h*v)| ≤ C * Real.exp (-c*(u+v)) := by
  -- Pick a rate large enough to absorb every clock in the interval.
  let A := |D| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hdec : D < 2 * A := by dsimp [A]; have := le_abs_self D; linarith
  obtain ⟨C, hC, hm⟩ := hermiteMode_occupied_mesh_bound A M hA hM
  obtain ⟨hc, hi, hs, hb⟩ := hermiteOccupied_edge_bound_of_mode_bound M C A (1/8) D
    hC.le (by norm_num) hdec hm
  -- Add one to the bound constant to make its positivity immediate.
  refine ⟨C^2 * Real.exp (2*A-D) * (∫ z in Ici (0 : ℝ), Real.exp (-(2*A-D)*z)) + 1,
    1/8, ?_, hc, hs, ?_⟩
  · have hint : 0 ≤ ∫ z in Ici (0 : ℝ), Real.exp (-(2*A-D)*z) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    positivity
  · filter_upwards [hb] with n hn
    intro d u v hd hu hv
    exact (hn d u v hd hu hv).trans (by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith)
/-- At a negative limiting separation, or at exactly equal clocks, the finite
extended kernel has the occupied limit, by `hermiteExtendedFiniteKernel_nonpos`
and `tendsto_hermiteOccupied_edge` (Adler–van Moerbeke, Proposition 7.1). -/
theorem tendsto_hermiteExtendedFiniteKernel_edge_nonpos (u v d : ℝ) (us vs ds : ℕ → ℝ)
    (hu : Tendsto us atTop (𝓝 u)) (hv : Tendsto vs atTop (𝓝 v))
    (hd : Tendsto ds atTop (𝓝 d))
    (hbranch : d < 0 ∨ (d = 0 ∧ ∀ n, ds n = 0)) :
    let f := fun z : ℝ => Real.exp (d*z) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) *
      ((2*Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)
    (∀ z : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(u+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re) ∧
      Integrable (fun s : ℝ => (Complex.exp
      ((1+(s : ℂ)*Complex.I)^3/3 - (↑(v+z) : ℂ)*(1+(s : ℂ)*Complex.I))).re)) ∧
    IntegrableOn f (Ici (0 : ℝ)) ∧
    Tendsto (fun n : ℕ =>
      let h := (n : ℝ)^(-(1 : ℝ)/3)
      Real.sqrt h * Real.exp ((n : ℝ) * (ds n*h)) *
        hermiteExtendedFiniteKernel n (ds n*h)
          (2 * Real.sqrt n + Real.sqrt h * us n)
          (2 * Real.sqrt n + Real.sqrt h * vs n)) atTop
      (𝓝 (∫ z in Ici (0 : ℝ), f z)) := by
  obtain ⟨hc, hi, ht⟩ := tendsto_hermiteOccupied_edge u v d us vs ds hu hv hd
  refine ⟨hc, hi, ?_⟩
  -- Negative limits eventually select the occupied branch; equality is exact.
  have hnonpos : ∀ᶠ n in atTop, ds n ≤ 0 := by
    rcases hbranch with hneg | ⟨_, heq⟩
    · exact (hd.eventually_lt_const hneg).mono fun _ h => h.le
    · exact Eventually.of_forall fun n => (heq n).le
  have hmesh : ∀ n : ℕ, 0 ≤ (n : ℝ)^(-(1 : ℝ)/3) := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  apply ht.congr'
  filter_upwards [hnonpos] with n hn
  dsimp only
  rw [hermiteExtendedFiniteKernel_nonpos _ _ _ _ (mul_nonpos_of_nonpos_of_nonneg hn (hmesh n))]
/-- On a compact positive clock interval, the extended kernel has an integrable
separable envelope, by `hermiteOccupied_edge_uniform_bound` and
`gaussian_free_edge_rank_uniform_bound` (Adler–van Moerbeke, Proposition 7.1). -/
theorem hermiteExtendedFiniteKernel_edge_uniform_bound (a b M : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      IntegrableOn (fun x : ℝ => Real.exp (-c*x) + Real.exp (-(a/4)*x)) (Ici (-M)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ d u v : ℝ, a ≤ d → d ≤ b → -M ≤ u → -M ≤ v →
        let h := (n : ℝ)^(-(1 : ℝ)/3)
        |Real.sqrt h * Real.exp ((n : ℝ)*(d*h)) *
          hermiteExtendedFiniteKernel n (d*h)
            (2*Real.sqrt n + Real.sqrt h*u) (2*Real.sqrt n + Real.sqrt h*v)| ≤
        C * (Real.exp (-c*u) + Real.exp (-(a/4)*u)) *
          (Real.exp (-c*v) + Real.exp (-(a/4)*v)) := by
  obtain ⟨C, c, hC, hc, hi, ho⟩ := hermiteOccupied_edge_uniform_bound M b hM
  obtain ⟨F, hF, hf⟩ := gaussian_free_edge_rank_uniform_bound a b M ha hab hM
  have hi' : IntegrableOn (fun x : ℝ => Real.exp (-(a/4)*x)) (Ici (-M)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2
      (exp_neg_integrableOn_Ioi (-M) (by positivity))
  refine ⟨C+F, c, by positivity, hc, hi.add hi', ?_⟩
  -- Use a common eventual rank for the occupied and Gaussian estimates.
  filter_upwards [ho, hf, eventually_gt_atTop 0] with n ho hf hn
  intro d u v had hdb hu hv
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < (n : ℝ)^(-(1 : ℝ)/3) := Real.rpow_pos_of_pos hn' _
  have hd : 0 < d := lt_of_lt_of_le ha had
  have hp : 0 < d * (n : ℝ)^(-(1 : ℝ)/3) := mul_pos hd hh
  have hoc := ho d u v (by simpa only [abs_of_pos hd] using hdb) hu hv
  have hfree := hf d u v hn had hdb hu hv
  dsimp only at hoc hfree ⊢
  rw [hermiteExtendedFiniteKernel_pos _ _ _ _ hp, mul_sub]
  rw [← hermite_edge_clock_exponent (n : ℝ) d hn'] at hfree
  simp only [neg_mul]
  -- Expand the two exponentials into a product; all cross terms are nonnegative.
  have htri (x y : ℝ) : |x-y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le x 0 y)
  have hsum := (htri _ _).trans (add_le_add hoc hfree)
  rw [show -c*(u+v) = -c*u + -c*v by ring, Real.exp_add,
    show -(a/4)*(u+v) = -(a/4)*u + -(a/4)*v by ring, Real.exp_add] at hsum
  have h₁ := (Real.exp_pos (-c*u)).le
  have h₂ := (Real.exp_pos (-c*v)).le
  have h₃ := (Real.exp_pos (-(a/4)*u)).le
  have h₄ := (Real.exp_pos (-(a/4)*v)).le
  simp only [neg_mul] at hsum h₁ h₂ h₃ h₄
  nlinarith [mul_nonneg hC.le (mul_nonneg h₁ h₄),
    mul_nonneg hC.le (mul_nonneg h₃ h₂), mul_nonneg hC.le (mul_nonneg h₃ h₄),
    mul_nonneg hF.le (mul_nonneg h₁ h₂), mul_nonneg hF.le (mul_nonneg h₁ h₄),
    mul_nonneg hF.le (mul_nonneg h₃ h₂)]

end PathLaws
