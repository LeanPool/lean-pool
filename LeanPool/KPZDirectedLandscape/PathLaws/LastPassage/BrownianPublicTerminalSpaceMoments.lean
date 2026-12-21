/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicGridMoments

/-! # Brownian public terminal space moments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathLaws.DL

-- The prefix has exactly the grid's rows and the same physical endpoints.
private theorem grid_readout_prefix {Ω : Type*} (B : ℤ → Ω → C(ℝ, ℝ))
    (b n x y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hu : s - t ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s) (ω : Ω) :
    brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω =
      n ^ ((1 : ℝ) / 6) *
        (prefixSliceValue B ⟨(ℓ-k).toNat + 1, by omega⟩ ℓ
          (t + 2 * x * n ^ (-(1 : ℝ) / 3))
          ((s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3)).toNNReal ω -
          Real.sqrt n * ((s-t) + ((s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3)))) := by
  have hord := grid_physical_endpoints_ordered b n x y t s hb hn hgap hu hx hy hscale
  have hd : 0 ≤ (s-t) + 2 * (y-x) * n ^ (-(1 : ℝ) / 3) := by linarith
  -- Rewrite the nonnegative duration as the literal endpoint difference.
  simp only [brownianPublicGridReadout, prefixSliceValue,
    Real.coe_toNNReal _ hd]
  congr 2 <;> congr 1 <;> ring_nf


/-- The fixed-time terminal-space grid increment has a stretched-exponential
three-halves tail, by `brownian_public_long_slice_local_modulus`. -/
theorem brownian_public_terminal_space_grid_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n x y y' t s : ℝ) (ℓ k : ℤ) (hn : 1 ≤ n)
      (ht : |t| ≤ b) (hs : |s| ≤ b) (hgap : 1 / b ≤ s - t)
      (hx : |x| ≤ b) (hy : |y| ≤ b) (hy' : |y'| ≤ b) (_hd : |y-y'| ≤ 1)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (m : ℝ) (_hmpos : 0 < m),
    let hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x y' t s ℓ k hb hn hgap hu hx hy' hscale hℓ hk
    μ.real {ω | m * Real.sqrt |y-y'| < |X ω - Y ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ)/2)) := by
  -- Choose the modulus constants uniformly over all grid parameters.
  obtain ⟨K, c, hK, hc, hmod⟩ := brownian_public_long_slice_local_modulus b hb
  refine ⟨K, c, hK, hc, ?_⟩
  intro n x y y' t s ℓ k hn ht hs hgap hx hy hy' hd hscale hℓ hk Ω _ μ _ B hB hind m hmpos
  have hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
  let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
  let Y := brownianPublicGridReadout B b n x y' t s ℓ k hb hn hgap hu hx hy' hscale hℓ hk
  by_cases he : y = y'
  · -- At equal endpoints the strict event is empty.
    subst y'
    simp only [sub_self, abs_zero, Real.sqrt_zero, mul_zero,
      lt_self_iff_false, Set.ofPred_false, measureReal_empty]
    positivity
  · have hε : 0 < |y-y'| := abs_pos.mpr (sub_ne_zero.mpr he)
    have hsqrt : 0 < Real.sqrt |y-y'| := Real.sqrt_pos.2 hε
    have hgap0 : 0 < s - t := lt_of_lt_of_le (one_div_pos.mpr hb) hgap
    have hcast : ((ℓ-k : ℤ) : ℝ) = n * (s-t) := by push_cast; rw [hℓ, hk]; ring
    have hnonneg : 0 ≤ ℓ-k := by
      exact_mod_cast (show (0 : ℝ) ≤ ((ℓ-k : ℤ) : ℝ) by rw [hcast]; positivity)
    let rows : ℕ+ := ⟨(ℓ-k).toNat+1, by omega⟩
    have hrows : (rows.val : ℝ) = n * (s-t) + 1 := by
      dsimp [rows]
      have hc : (((ℓ-k).toNat : ℕ) : ℝ) = ((ℓ-k : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      push_cast
      rw [hc, hcast]
    -- Supply a reference law for the exact number of physical rows.
    obtain ⟨P, hP0, hP, hPi⟩ := brownian_public_reference_model_law μ B hB hind rows.val
    let : IsProbabilityMeasure P := hP0
    obtain ⟨E, _, hE, hgood⟩ := hmod n (s-t) x y' rows hn hgap hu hx hy' hscale hrows
      μ B hB hind ℓ (t + 2*x*n ^ (-(1 : ℝ)/3)) P hP hPi |y-y'|
      (m * Real.sqrt |y-y'|) hε hd (mul_pos hmpos hsqrt)
    -- Normalize the modulus exponent by the square-root spatial scale.
    have hexp : (m * Real.sqrt |y-y'|) ^ ((3 : ℝ)/2) *
        |y-y'| ^ (-(3 : ℝ)/4) = m ^ ((3 : ℝ)/2) := by
      rw [Real.mul_rpow hmpos.le hsqrt.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hε.le, mul_assoc, ← Real.rpow_add hε]
      norm_num
    have hexp' : -c * (m * Real.sqrt |y-y'|) ^ ((3 : ℝ)/2) *
        |y-y'| ^ (-(3 : ℝ)/4) = -c * m ^ ((3 : ℝ)/2) := by
      rw [mul_assoc, hexp]
    rw [hexp'] at hE
    -- The exact prefix readout transfers the modulus event to the grid.
    have hcover : {ω | m * Real.sqrt |y-y'| < |X ω - Y ω|} ⊆ E := by
      intro ω hω
      by_contra hωE
      have hg := hgood ω hωE y (le_of_eq rfl)
      dsimp only [Set.mem_ofPred_eq, X, Y] at hω
      rw [grid_readout_prefix B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk ω,
        grid_readout_prefix B b n x y' t s ℓ k hb hn hgap hu hx hy' hscale hℓ hk ω] at hω
      exact (not_lt_of_ge hg) hω
    have htail : μ.real {ω | m * Real.sqrt |y-y'| < |X ω - Y ω|} ≤
        K * Real.exp (-c * m ^ ((3 : ℝ)/2)) :=
      (measureReal_mono hcover (measure_ne_top μ _)).trans hE
    exact htail

/-- The fixed-time terminal-space increment of the literal grid readout has
all finite moments, by `brownian_public_long_slice_local_modulus` and
`stretched_exponential_scaled_eLpNorm_bound`. -/
theorem brownian_public_terminal_space_grid_increment_memLp (b : ℝ) (hb : 0 < b)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (n x y y' t s : ℝ) (ℓ k : ℤ) (hn : 1 ≤ n)
      (ht : |t| ≤ b) (hs : |s| ≤ b) (hgap : 1 / b ≤ s - t)
      (hx : |x| ≤ b) (hy : |y| ≤ b) (hy' : |y'| ≤ b) (_hd : |y-y'| ≤ 1)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ),
    let hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x y' t s ℓ k hb hn hgap hu hx hy' hscale hℓ hk
    MemLp (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ∧
      eLpNorm (fun ω => X ω - Y ω) (ENNReal.ofReal p) μ ≤
        C * ENNReal.ofReal (Real.sqrt |y-y'|) := by
  -- Select the modulus and moment constants before the grid and samples.
  obtain ⟨K, c, hK, hc, hmod⟩ := brownian_public_terminal_space_grid_increment_tail b hb
  obtain ⟨C, hC, hscaled⟩ := stretched_exponential_scaled_eLpNorm_bound
    (max K (Real.exp c)) c p (le_trans hK.le (le_max_left _ _)) hc (by linarith)
  refine ⟨C, hC, ?_⟩
  intro n x y y' t s ℓ k hn ht hs hgap hx hy hy' hd hscale hℓ hk Ω _ μ _ B hB hind
  have hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
  let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
  let Y := brownianPublicGridReadout B b n x y' t s ℓ k hb hn hgap hu hx hy' hscale hℓ hk
  have hm : AEMeasurable (fun ω => X ω - Y ω) μ :=
    (brownian_public_grid_readout_aemeasurable μ B hB b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ
      hk).sub
    (brownian_public_grid_readout_aemeasurable μ B hB b n x y' t s ℓ k hb hn hgap hu hx hy' hscale
      hℓ hk)
  apply hscaled μ (fun ω => X ω - Y ω) hm (Real.sqrt |y-y'|) (Real.sqrt_nonneg _)
  · -- At zero scale the two guarded readouts coincide by proof irrelevance.
    intro hz
    have he : y = y' := by
      by_contra hne
      have hpos : 0 < Real.sqrt |y-y'| := Real.sqrt_pos.2 (abs_pos.mpr (sub_ne_zero.mpr hne))
      linarith
    subst y'
    exact Filter.Eventually.of_forall fun ω => by simp only [X, Y, sub_self]
  · intro m hmpos
    have htail := hmod n x y y' t s ℓ k hn ht hs hgap hx hy hy' hd hscale hℓ hk μ B hB hind m hmpos
    by_cases hm1 : 1 ≤ m
    · -- Large thresholds inherit the stronger three-halves exponent.
      have hpow := Real.rpow_le_rpow_of_exponent_le hm1 (show (3 : ℝ)/4 ≤ 3/2 by norm_num)
      have hex : Real.exp (-c * m ^ ((3 : ℝ)/2)) ≤ Real.exp (-c * m ^ ((3 : ℝ)/4)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hpow, hc]
      exact htail.trans ((mul_le_mul_of_nonneg_left hex hK.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · -- Small thresholds are bounded by total probability one.
      have hpw : m ^ ((3 : ℝ)/4) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hmpos.le (le_of_not_ge hm1)
          (show (0 : ℝ) ≤ 3/4 by norm_num)
      have he1 : 1 ≤ Real.exp c * Real.exp (-c * m ^ ((3 : ℝ)/4)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpw, hc]
      exact measureReal_le_one.trans (he1.trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.exp_pos _).le))

end PathLaws.DL
end
