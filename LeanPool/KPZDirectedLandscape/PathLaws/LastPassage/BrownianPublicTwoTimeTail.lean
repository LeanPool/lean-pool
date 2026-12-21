/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicStartTail

/-! # Brownian public two time tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

-- Distinct integer labels put nonzero grid displacements at least one mesh apart.
private theorem grid_displacement_lower_bound (n u v : ℝ) (i j : ℤ)
    (hn : 0 < n) (hi : (i : ℝ) = -n * u) (hj : (j : ℝ) = -n * v)
    (huv : u ≠ v) : 1 / n ≤ |u - v| := by
  have hij : i ≠ j := by
    intro h
    have he : -n * u = -n * v := by rw [← hi, ← hj, h]
    apply huv
    nlinarith only [he, hn]
  -- Convert distinct labels into a positive integer gap.
  have hz : (1 : ℤ) ≤ |i - j| := by
    have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
    have hp : (0 : ℤ) < |i - j| := abs_pos.mpr hne
    omega
  have hr : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    exact_mod_cast hz
  have heq : (i : ℝ) - (j : ℝ) = -n * (u - v) := by rw [hi, hj]; ring
  rw [heq, abs_mul, abs_neg, abs_of_pos hn] at hr
  exact (div_le_iff₀ hn).2 (by nlinarith only [hr])


-- Grid label differences give the exact natural row count for a nonnegative gap.
private theorem grid_gap_toNat (n u v : ℝ) (a b : ℤ)
    (hn : 0 ≤ n) (huv : u ≤ v)
    (ha : (a : ℝ) = -n * u) (hb : (b : ℝ) = -n * v) :
    0 ≤ a - b ∧ (((a - b).toNat : ℕ) : ℝ) = n * (v - u) := by
  have hcast : ((a - b : ℤ) : ℝ) = n * (v - u) := by
    push_cast
    rw [ha, hb]
    ring
  -- The physical ordering makes the integer gap nonnegative.
  have hnonneg : 0 ≤ a - b := by
    exact_mod_cast (show (0 : ℝ) ≤ ((a - b : ℤ) : ℝ) by
      rw [hcast]
      exact mul_nonneg hn (sub_nonneg.mpr huv))
  refine ⟨hnonneg, ?_⟩
  rw [← hcast]
  exact_mod_cast Int.toNat_of_nonneg hnonneg

-- A positive grid displacement has at least one row and can be written d + 1.
private theorem grid_gap_toNat_succ (n u v : ℝ) (a b : ℤ)
    (hn : 0 < n) (huv : u < v)
    (ha : (a : ℝ) = -n * u) (hb : (b : ℝ) = -n * v) :
    ∃ d : ℕ, d + 1 = (a - b).toNat ∧ ((d + 1 : ℕ) : ℝ) = n * (v - u) := by
  obtain ⟨h, hc⟩ := grid_gap_toNat n u v a b hn.le huv.le ha hb
  have hp : 0 < (a - b).toNat := by
    have hr : 0 < (((a - b).toNat : ℕ) : ℝ) := by
      rw [hc]
      exact mul_pos hn (sub_pos.mpr huv)
    exact_mod_cast hr
  -- Remove one row and reconstruct the positive count as a successor.
  refine ⟨(a - b).toNat - 1, ?_, ?_⟩
  · omega
  · simpa only [Nat.sub_add_cancel hp] using hc

/-- The strict difference event for two finite centered Brownian readouts is
null measurable, using `measurable_lastPassage_profiles` and
`IsTwoSidedBrownianReal.aemeasurable_and_zero_provider`. -/
theorem brownian_finite_readout_difference_nullMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (a a' : ℕ) (ℓ ℓ' : ℤ) (I I' : TimeInterval) (q c c' z : ℝ) :
    NullMeasurableSet {ω | z < |q * (lastPassage
      (fun i : Fin (a + 1) => B (ℓ - i.val) ω) I - c) -
      q * (lastPassage (fun i : Fin (a' + 1) => B (ℓ' - i.val) ω) I' - c')|} μ := by
  -- Restrict the original Brownian family to each finite row block.
  have hrows : ∀ i, AEMeasurable (B i) μ :=
    fun i => (hB i).aemeasurable_and_zero_provider.1
  have hfirst : AEMeasurable (fun ω => lastPassage
      (fun i : Fin (a + 1) => B (ℓ - i.val) ω) I) μ :=
    (measurable_lastPassage_profiles _).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hrows _)
  have hsecond : AEMeasurable (fun ω => lastPassage
      (fun i : Fin (a' + 1) => B (ℓ' - i.val) ω) I') μ :=
    (measurable_lastPassage_profiles _).comp_aemeasurable
      (AEMeasurable.of_eval fun i => hrows _)
  -- Algebra and a strict inequality preserve null measurability.
  exact nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_const.mul (hfirst.sub aemeasurable_const)).sub
        (aemeasurable_const.mul (hsecond.sub aemeasurable_const))))


-- A route through a common enclosure splits the strict event between its legs.
private theorem two_leg_mass_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ)
    (u v w : ℝ) (huv : u + v ≤ w) :
    μ.real {ω | w < |X ω - Y ω|} ≤
      μ.real {ω | u < |X ω - Z ω|} + μ.real {ω | v < |Y ω - Z ω|} := by
  have hcover : {ω | w < |X ω - Y ω|} ⊆
      {ω | u < |X ω - Z ω|} ∪ {ω | v < |Y ω - Z ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra h
    push Not at h
    have ht := abs_add_le (X ω - Z ω) (Z ω - Y ω)
    have heq : X ω - Z ω + (Z ω - Y ω) = X ω - Y ω := by ring
    rw [heq, abs_sub_comm (Z ω) (Y ω)] at ht
    linarith only [hω, h.1, h.2, huv, ht]
  -- Apply monotonicity and the real-valued union bound on a probability space.
  exact (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_union_le _ _)


/-- The terminal increment bound with both terms written as physical finite
last-passage readouts, by `brownian_public_terminal_time_increment_tail` and
`prefixSliceValue`. -/
theorem brownian_public_terminal_time_literal_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H r x y A : ℝ) (hn : 1 ≤ n) (hH : 1 / b ≤ H) (hr : 1 / n ≤ r)
      (hHr : H + r ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ (ℓ j : ℤ), ℓ = j + (a + d + 1 : ℕ) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ m : ℝ, 0 < m →
    let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
    let C := Y + r
    let hAY : A ≤ Y := by
      have hn0 : 0 < n := by linarith
      have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
      have hg := brownian_public_terminal_time_geometry b n H r x y hb hn hH hr0.le hHr hx hy hscale
      dsimp [Y]
      linarith [hg.1]
    let hAC : A ≤ C := by
      have hn0 : 0 < n := by linarith
      have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
      dsimp [C]
      linarith
    let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ - i.val) ω)
        ⟨(A, C), hAC⟩ - Real.sqrt n * (H + r + C - A)) -
      n ^ ((1 : ℝ) / 6) *
        (lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω)
          ⟨(A, Y), hAY⟩ - Real.sqrt n * (H + Y - A))
    NullMeasurableSet {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} μ ∧
    μ.real {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_public_terminal_time_increment_tail b hb
  refine ⟨K, c, hK, hc, ?_⟩
  intro n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ Ω _ μ _ B hB hind m hm
  let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hn0) hr
  have hg := brownian_public_terminal_time_geometry b n H r x y hb hn hH hr0.le hHr hx hy hscale
  have hAY : A ≤ Y := by dsimp [Y]; linarith [hg.1]
  -- Replace the nonnegative duration by the actual endpoint on the same rows.
  have ht := htail n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ μ B hB hind m hm
  dsimp only [Y] at hAY
  simp only [prefixSliceValue, Real.coe_toNNReal _ (sub_nonneg.mpr hAY)] at ht
  have hendpoint : A + (A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) - A) =
      A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) := by ring
  have hcenter : H + (A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3) - A) =
      H + (A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)) - A := by ring
  simp only [hendpoint, hcenter] at ht
  exact ht

/-- Grid physical endpoints are ordered in the compact regime, by
`brownian_public_terminal_time_geometry` with zero terminal extension. -/
theorem grid_physical_endpoints_ordered (b n x y t s : ℝ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hupper : s - t ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)) :
    t + 2 * x * n ^ (-(1 : ℝ) / 3) ≤ s + 2 * y * n ^ (-(1 : ℝ) / 3) := by
  -- Use the positive physical duration without adding a grid move.
  have hg := brownian_public_terminal_time_geometry b n (s - t) 0 x y
    hb hn hgap (le_refl 0) (by linarith only [hupper]) hx hy hscale
  linarith only [hg.1]

/-- The literal grid event is null measurable on the original Brownian
environment, by `IsTwoSidedBrownianReal.aemeasurable_and_zero_provider` and
`measurable_lastPassage_profiles`. Physical interval validity follows from
`brownian_public_terminal_time_geometry`; no union inclusion is used. -/
theorem brownian_public_grid_difference_nullMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
    (b n x y t s t' s' : ℝ) (ℓ k ℓ' k' : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n)
    (hgap : 1 / b ≤ s - t) (hgap' : 1 / b ≤ s' - t')
    (hupper : s - t ≤ 2 * b) (hupper' : s' - t' ≤ 2 * b)
    (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (z : ℝ) :
    let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
    let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
    let A' := t' + 2 * x * n ^ (-(1 : ℝ) / 3)
    let Y' := s' + 2 * y * n ^ (-(1 : ℝ) / 3)
    let I : TimeInterval := ⟨(A, Y),
      grid_physical_endpoints_ordered b n x y t s hb hn hgap hupper hx hy hscale⟩
    let I' : TimeInterval := ⟨(A', Y'),
      grid_physical_endpoints_ordered b n x y t' s' hb hn hgap' hupper' hx hy hscale⟩
    NullMeasurableSet {ω | z < |n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin ((ℓ - k).toNat + 1) => B (ℓ - i.val) ω) I -
        Real.sqrt n * ((s - t) + (Y - A))) -
      n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin ((ℓ' - k').toNat + 1) => B (ℓ' - i.val) ω) I' -
        Real.sqrt n * ((s' - t') + (Y' - A')))|} μ := by
  -- Apply profile measurability directly to the two actual descending blocks.
  dsimp only
  exact brownian_finite_readout_difference_nullMeasurable μ B hB
    (ℓ - k).toNat (ℓ' - k').toNat ℓ ℓ' _ _ _ _ _ z

/-- The union-bound step in the Both regimes argument, for the two route
increments bounded by `brownian_public_start_time_increment_tail` and
`brownian_public_terminal_time_increment_tail`. The input bounds are at half
the requested height and at the individual coordinate displacements. -/
theorem two_leg_temporal_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ)
    (d r₁ r₂ m K₁ K₂ c₁ c₂ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₁d : r₁ ≤ d) (hr₂d : r₂ ≤ d)
    (hm : 0 < m) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hfirst : μ.real {ω | (m / 2) * r₁ ^ ((1 : ℝ) / 6) < |X ω - Z ω|} ≤
      K₁ * Real.exp (-c₁ * (m / 2) ^ ((3 : ℝ) / 4)))
    (hsecond : μ.real {ω | (m / 2) * r₂ ^ ((1 : ℝ) / 6) < |Y ω - Z ω|} ≤
      K₂ * Real.exp (-c₂ * (m / 2) ^ ((3 : ℝ) / 4))) :
    μ.real {ω | m * d ^ ((1 : ℝ) / 6) < |X ω - Y ω|} ≤
      (K₁ + K₂) * Real.exp
        (-(min c₁ c₂ / (2 : ℝ) ^ ((3 : ℝ) / 4)) * m ^ ((3 : ℝ) / 4)) := by
  -- Each coordinate scale is bounded by the maximum displacement scale.
  have hscale₁ := Real.rpow_le_rpow hr₁ hr₁d (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hscale₂ := Real.rpow_le_rpow hr₂ hr₂d (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hhalf : 0 ≤ m / 2 := by positivity
  have hthreshold : (m / 2) * r₁ ^ ((1 : ℝ) / 6) +
      (m / 2) * r₂ ^ ((1 : ℝ) / 6) ≤ m * d ^ ((1 : ℝ) / 6) := by
    have h₁ := mul_le_mul_of_nonneg_left hscale₁ hhalf
    have h₂ := mul_le_mul_of_nonneg_left hscale₂ hhalf
    linarith only [h₁, h₂]
  have hmass := two_leg_mass_bound μ X Y Z _ _ _ hthreshold
  -- The smaller rate bounds both tails, with the half-height factor explicit.
  have hpower : (m / 2) ^ ((3 : ℝ) / 4) =
      m ^ ((3 : ℝ) / 4) / (2 : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.div_rpow hm.le (by norm_num) _
  have hrate (c : ℝ) (hc : min c₁ c₂ ≤ c) :
      Real.exp (-c * (m / 2) ^ ((3 : ℝ) / 4)) ≤
        Real.exp (-(min c₁ c₂ / (2 : ℝ) ^ ((3 : ℝ) / 4)) *
          m ^ ((3 : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ (m / 2) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hhalf _
    calc
      -c * (m / 2) ^ ((3 : ℝ) / 4) ≤
          -(min c₁ c₂) * (m / 2) ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hc) hp
      _ = _ := by rw [hpower]; ring
  -- Sum the two estimates on the original measure.
  calc
    μ.real {ω | m * d ^ ((1 : ℝ) / 6) < |X ω - Y ω|} ≤
        μ.real {ω | (m / 2) * r₁ ^ ((1 : ℝ) / 6) < |X ω - Z ω|} +
        μ.real {ω | (m / 2) * r₂ ^ ((1 : ℝ) / 6) < |Y ω - Z ω|} := hmass
    _ ≤ K₁ * Real.exp (-c₁ * (m / 2) ^ ((3 : ℝ) / 4)) +
        K₂ * Real.exp (-c₂ * (m / 2) ^ ((3 : ℝ) / 4)) := add_le_add hfirst hsecond
    _ ≤ K₁ * Real.exp (-(min c₁ c₂ / (2 : ℝ) ^ ((3 : ℝ) / 4)) *
          m ^ ((3 : ℝ) / 4)) +
        K₂ * Real.exp (-(min c₁ c₂ / (2 : ℝ) ^ ((3 : ℝ) / 4)) *
          m ^ ((3 : ℝ) / 4)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hrate c₁ (min_le_left _ _)) hK₁)
        (mul_le_mul_of_nonneg_left (hrate c₂ (min_le_right _ _)) hK₂)
    _ = _ := by rw [add_mul]

/-- The finite centered grid readout of DOV `E:last-pass`, with its physical
interval ordered by `grid_physical_endpoints_ordered`. -/
noncomputable def brownianPublicGridReadout {Ω : Type*}
    (B : ℤ → Ω → C(ℝ, ℝ)) (b n x y t s : ℝ) (ℓ k : ℤ)
    (hb : 0 < b) (hn : 1 ≤ n) (hgap : 1 / b ≤ s - t)
    (hupper : s - t ≤ 2 * b) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
    (_hℓ : (ℓ : ℝ) = -n * t) (_hk : (k : ℝ) = -n * s)
    (ω : Ω) : ℝ :=
  let A := t + 2 * x * n ^ (-(1 : ℝ) / 3)
  let Y := s + 2 * y * n ^ (-(1 : ℝ) / 3)
  n ^ ((1 : ℝ) / 6) *
    (lastPassage (fun i : Fin ((ℓ - k).toNat + 1) => B (ℓ - i.val) ω)
      ⟨(A, Y), grid_physical_endpoints_ordered b n x y t s hb hn hgap hupper hx hy hscale⟩ -
      Real.sqrt n * ((s - t) + (Y - A)))

/-- The literal grid start increment, from the accepted
`brownian_public_start_time_increment_tail` interface. -/
theorem brownian_public_grid_start_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n x y t₀ t₁ s : ℝ) (ℓ₀ ℓ₁ k : ℤ) (hn : 1 ≤ n)
      (ht : t₀ < t₁) (hgap : 1 / b ≤ s - t₁) (hupper : s - t₀ ≤ 2 * b)
      (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (_hℓ₀ : (ℓ₀ : ℝ) = -n * t₀) (_hℓ₁ : (ℓ₁ : ℝ) = -n * t₁)
      (_hk : (k : ℝ) = -n * s)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (m : ℝ) (_hm : 0 < m),
    let hgap₀ : 1 / b ≤ s - t₀ := by linarith
    let hupper₁ : s - t₁ ≤ 2 * b := by linarith
    let X := brownianPublicGridReadout B b n x y t₀ s ℓ₀ k hb hn hgap₀ hupper hx hy hscale _hℓ₀ _hk
    let Y := brownianPublicGridReadout B b n x y t₁ s ℓ₁ k hb hn hgap hupper₁ hx hy hscale _hℓ₁ _hk
    NullMeasurableSet {ω | m * (t₁ - t₀) ^ ((1 : ℝ) / 6) < |X ω - Y ω|} μ ∧
    μ.real {ω | m * (t₁ - t₀) ^ ((1 : ℝ) / 6) < |X ω - Y ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_public_start_time_increment_tail b hb
  refine ⟨K, c, hK, hc, ?_⟩
  intro n x y t₀ t₁ s ℓ₀ ℓ₁ k hn ht hgap hupper hx hy hscale hℓ₀ hℓ₁ hk Ω _ μ _ B hB hind m hm
  have hn0 : 0 < n := by linarith
  have hts : t₁ ≤ s := by have := one_div_pos.mpr hb; linarith
  -- Express the short block and the positive grid displacement as row counts.
  obtain ⟨ha0, ha⟩ := grid_gap_toNat n t₁ s ℓ₁ k hn0.le hts hℓ₁ hk
  obtain ⟨d, hd, hdc⟩ := grid_gap_toNat_succ n t₀ t₁ ℓ₀ ℓ₁ hn0 ht hℓ₀ hℓ₁
  let a := (ℓ₁ - k).toNat
  have hlabel : ℓ₁ = k + (a : ℤ) := by
    dsimp [a]
    have := Int.toNat_of_nonneg ha0
    omega
  have hlabel₀ : ℓ₀ = ℓ₁ + (d + 1 : ℕ) := by
    have hpos : 0 ≤ ℓ₀ - ℓ₁ := by
      have := Int.toNat_of_nonneg (show 0 ≤ ℓ₀ - ℓ₁ by
        have h := grid_gap_toNat n t₀ t₁ ℓ₀ ℓ₁ hn0.le ht.le hℓ₀ hℓ₁
        exact h.1)
      omega
    have hcast := Int.toNat_of_nonneg hpos
    omega
  have hcount : (ℓ₀ - k).toNat = a + d + 1 := by
    have hcast := Int.toNat_of_nonneg ha0
    dsimp [a] at *
    omega
  -- Distinct labels give the mesh lower bound needed by the accepted tail.
  have hr : 1 / n ≤ t₁ - t₀ := by
    have h := grid_displacement_lower_bound n t₁ t₀ ℓ₁ ℓ₀ hn0 hℓ₁ hℓ₀ (ne_of_gt ht)
    rwa [abs_of_pos (sub_pos.mpr ht)] at h
  have htbound := htail n (s - t₁) (t₁ - t₀) x y
    (t₁ + 2 * x * n ^ (-(1 : ℝ) / 3)) hn hgap hr (by linarith) hx hy hscale
    a d ha hdc ℓ₁ k hlabel μ B hB hind m hm
  -- Align the physical endpoints and centers before transferring the event.
  have hA : t₁ + 2 * x * n ^ (-(1 : ℝ) / 3) - (t₁ - t₀) =
      t₀ + 2 * x * n ^ (-(1 : ℝ) / 3) := by ring
  have hY : t₁ + 2 * x * n ^ (-(1 : ℝ) / 3) + (s - t₁) +
      2 * (y - x) * n ^ (-(1 : ℝ) / 3) =
      s + 2 * y * n ^ (-(1 : ℝ) / 3) := by ring
  have hc₀ : s - t₁ + (t₁ - t₀) = s - t₀ := by ring
  dsimp only at htbound ⊢
  simp only [hA, hY, hc₀, ← hlabel₀] at htbound
  simp only [brownianPublicGridReadout] at ⊢
  rw [hcount]
  simp only [sub_eq_add_neg, add_assoc] at ⊢ htbound
  exact htbound


/-- The literal grid terminal increment, from the accepted
`brownian_public_terminal_time_increment_tail` interface. -/
theorem brownian_public_grid_terminal_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n x y t s₀ s₁ : ℝ) (ℓ k₀ k₁ : ℤ) (hn : 1 ≤ n)
      (hs : s₀ < s₁) (hgap : 1 / b ≤ s₀ - t) (hupper : s₁ - t ≤ 2 * b)
      (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (_hℓ : (ℓ : ℝ) = -n * t) (_hk₀ : (k₀ : ℝ) = -n * s₀)
      (_hk₁ : (k₁ : ℝ) = -n * s₁)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (m : ℝ) (_hm : 0 < m),
    let hgap₁ : 1 / b ≤ s₁ - t := by linarith
    let hupper₀ : s₀ - t ≤ 2 * b := by linarith
    let X := brownianPublicGridReadout B b n x y t s₁ ℓ k₁ hb hn hgap₁ hupper hx hy hscale _hℓ _hk₁
    let Y := brownianPublicGridReadout B b n x y t s₀ ℓ k₀ hb hn hgap hupper₀ hx hy hscale _hℓ _hk₀
    NullMeasurableSet {ω | m * (s₁ - s₀) ^ ((1 : ℝ) / 6) < |X ω - Y ω|} μ ∧
    μ.real {ω | m * (s₁ - s₀) ^ ((1 : ℝ) / 6) < |X ω - Y ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_public_terminal_time_literal_tail b hb
  refine ⟨K, c, hK, hc, ?_⟩
  intro n x y t s₀ s₁ ℓ k₀ k₁ hn hs hgap hupper hx hy hscale hℓ hk₀ hk₁ Ω _ μ _ B hB hind m hm
  have hn0 : 0 < n := by linarith
  have hts : t ≤ s₀ := by have := one_div_pos.mpr hb; linarith
  -- Express the short block and the positive grid displacement as row counts.
  obtain ⟨ha0, ha⟩ := grid_gap_toNat n t s₀ ℓ k₀ hn0.le hts hℓ hk₀
  obtain ⟨d, hd, hdc⟩ := grid_gap_toNat_succ n s₀ s₁ k₀ k₁ hn0 hs hk₀ hk₁
  let a := (ℓ - k₀).toNat
  have hkpos := (grid_gap_toNat n s₀ s₁ k₀ k₁ hn0.le hs.le hk₀ hk₁).1
  have hlabel : ℓ = k₁ + (a + d + 1 : ℕ) := by
    have ha' := Int.toNat_of_nonneg ha0
    have hd' := Int.toNat_of_nonneg hkpos
    dsimp [a] at *
    omega
  have hcount : (ℓ - k₁).toNat = a + d + 1 := by
    have ha' := Int.toNat_of_nonneg ha0
    have hd' := Int.toNat_of_nonneg hkpos
    dsimp [a] at *
    omega
  -- Distinct labels give the mesh lower bound needed by the accepted tail.
  have hr : 1 / n ≤ s₁ - s₀ := by
    have h := grid_displacement_lower_bound n s₁ s₀ k₁ k₀ hn0 hk₁ hk₀ (ne_of_gt hs)
    rwa [abs_of_pos (sub_pos.mpr hs)] at h
  have htbound := htail n (s₀ - t) (s₁ - s₀) x y
    (t + 2 * x * n ^ (-(1 : ℝ) / 3)) hn hgap hr (by linarith) hx hy hscale
    a d ha hdc ℓ k₁ hlabel μ B hB hind m hm
  -- Identify both physical endpoints and the elapsed-time center.
  have hY : t + 2 * x * n ^ (-(1 : ℝ) / 3) + (s₀ - t) +
      2 * (y - x) * n ^ (-(1 : ℝ) / 3) =
      s₀ + 2 * y * n ^ (-(1 : ℝ) / 3) := by ring
  have hC : s₀ + 2 * y * n ^ (-(1 : ℝ) / 3) + (s₁ - s₀) =
      s₁ + 2 * y * n ^ (-(1 : ℝ) / 3) := by ring
  have hc₁ : s₀ - t + (s₁ - s₀) = s₁ - t := by ring
  dsimp only at htbound ⊢
  simp only [hY, hC, hc₁] at htbound
  simp only [brownianPublicGridReadout] at ⊢
  rw [hcount]
  simp only [sub_eq_add_neg, add_assoc] at ⊢ htbound
  exact htbound


/-- The two-coordinate Brownian grid increment bound combines the grid forms of
`brownian_public_start_time_increment_tail` and
`brownian_public_terminal_time_increment_tail`. -/
theorem brownian_public_two_time_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n x y t s t' s' : ℝ) (ℓ k ℓ' k' : ℤ) (hn : 1 ≤ n)
      (ht : |t| ≤ b) (hs : |s| ≤ b) (ht' : |t'| ≤ b) (hs' : |s'| ≤ b)
      (hgap : 1 / b ≤ s - t) (hgap' : 1 / b ≤ s' - t')
      (hx : |x| ≤ b) (hy : |y| ≤ b)
      (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b))
      (hℓ : (ℓ : ℝ) = -n * t) (hk : (k : ℝ) = -n * s)
      (hℓ' : (ℓ' : ℝ) = -n * t') (hk' : (k' : ℝ) = -n * s')
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)) (_hB : ∀ i, IsTwoSidedBrownianReal (B i) μ)
      (_hind : iIndepFun B μ) (m : ℝ) (_hm : 0 < m),
    let hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
    let hu' : s' - t' ≤ 2 * b := by have := (abs_le.mp ht').1; have := (abs_le.mp hs').2; linarith
    let X := brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale hℓ hk
    let Y := brownianPublicGridReadout B b n x y t' s' ℓ' k' hb hn hgap' hu' hx hy hscale hℓ' hk'
    let d := max |t - t'| |s - s'|
    NullMeasurableSet {ω | m * d ^ ((1 : ℝ) / 6) < |X ω - Y ω|} μ ∧
    μ.real {ω | m * d ^ ((1 : ℝ) / 6) < |X ω - Y ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  obtain ⟨K₁, c₁, hK₁, hc₁, hstart⟩ := brownian_public_grid_start_tail b hb
  obtain ⟨K₂, c₂, hK₂, hc₂, hend⟩ := brownian_public_grid_terminal_tail b hb
  refine ⟨K₁ + K₂, min c₁ c₂ / (2 : ℝ) ^ ((3 : ℝ) / 4), by positivity, by positivity, ?_⟩
  intro n x y t s t' s' ℓ k ℓ' k' hn ht hs ht' hs' hgap hgap' hx hy hscale hℓ hk hℓ' hk' Ω _ μ _ B
    hB hind m hm
  have hu : s - t ≤ 2 * b := by have := (abs_le.mp ht).1; have := (abs_le.mp hs).2; linarith
  have hu' : s' - t' ≤ 2 * b := by have := (abs_le.mp ht').1; have := (abs_le.mp hs').2; linarith
  constructor
  · -- Measurability comes from the two literal finite readouts.
    exact brownian_public_grid_difference_nullMeasurable μ B hB b n x y t s t' s' ℓ k ℓ' k'
      hb hn hgap hgap' hu hu' hx hy hscale _
  · -- The earlier start and the first terminal point form the intermediate interval.
    have ordered (t₀ s₀ t₁ s₁ : ℝ) (l₀ k₀ l₁ k₁ : ℤ)
        (ht₀ : |t₀| ≤ b) (hs₀ : |s₀| ≤ b) (ht₁ : |t₁| ≤ b) (hs₁ : |s₁| ≤ b)
        (hg₀ : 1 / b ≤ s₀ - t₀) (hg₁ : 1 / b ≤ s₁ - t₁)
        (hl₀ : (l₀ : ℝ) = -n * t₀) (hk₀ : (k₀ : ℝ) = -n * s₀)
        (hl₁ : (l₁ : ℝ) = -n * t₁) (hk₁ : (k₁ : ℝ) = -n * s₁)
        (htorder : t₁ ≤ t₀) :
        let hu₀ : s₀ - t₀ ≤ 2 * b := by have := (abs_le.mp ht₀).1; have := (abs_le.mp hs₀).2;
          linarith
        let hu₁ : s₁ - t₁ ≤ 2 * b := by have := (abs_le.mp ht₁).1; have := (abs_le.mp hs₁).2;
          linarith
        let X := brownianPublicGridReadout B b n x y t₀ s₀ l₀ k₀ hb hn hg₀ hu₀ hx hy hscale hl₀ hk₀
        let Y := brownianPublicGridReadout B b n x y t₁ s₁ l₁ k₁ hb hn hg₁ hu₁ hx hy hscale hl₁ hk₁
        μ.real {ω | m * (max |t₀ - t₁| |s₀ - s₁|) ^ ((1 : ℝ) / 6) < |X ω - Y ω|} ≤
          (K₁ + K₂) * Real.exp (-(min c₁ c₂ / (2 : ℝ) ^ ((3 : ℝ) / 4)) * m ^ ((3 : ℝ) / 4)) := by
      have hu₀ : s₀ - t₀ ≤ 2 * b := by have := (abs_le.mp ht₀).1; have := (abs_le.mp hs₀).2;
        linarith
      have hu₁ : s₁ - t₁ ≤ 2 * b := by have := (abs_le.mp ht₁).1; have := (abs_le.mp hs₁).2;
        linarith
      have hgZ : 1 / b ≤ s₀ - t₁ := by linarith
      have huZ : s₀ - t₁ ≤ 2 * b := by have := (abs_le.mp ht₁).1; have := (abs_le.mp hs₀).2;
        linarith
      let X := brownianPublicGridReadout B b n x y t₀ s₀ l₀ k₀ hb hn hg₀ hu₀ hx hy hscale hl₀ hk₀
      let Y := brownianPublicGridReadout B b n x y t₁ s₁ l₁ k₁ hb hn hg₁ hu₁ hx hy hscale hl₁ hk₁
      let Z := brownianPublicGridReadout B b n x y t₁ s₀ l₁ k₀ hb hn hgZ huZ hx hy hscale hl₁ hk₀
      have hm2 : 0 < m / 2 := by positivity
      -- A strict start move uses the start adapter; equality has an empty event.
      have hfirst : μ.real {ω | (m / 2) * |t₀ - t₁| ^ ((1 : ℝ) / 6) < |X ω - Z ω|} ≤
          K₁ * Real.exp (-c₁ * (m / 2) ^ ((3 : ℝ) / 4)) := by
        rcases lt_or_eq_of_le htorder with hlt | heq
        · have h := (hstart n x y t₁ t₀ s₀ l₁ l₀ k₀ hn hlt hg₀ huZ hx hy hscale hl₁ hl₀ hk₀ μ B hB
          hind (m / 2) hm2).2
          have hevent : {ω | (m / 2) * (t₀ - t₁) ^ ((1 : ℝ) / 6) < |X ω - Z ω|} =
              {ω | (m / 2) * (t₀ - t₁) ^ ((1 : ℝ) / 6) < |Z ω - X ω|} := by
            ext ω
            simp only [Set.mem_ofPred_eq, abs_sub_comm (X ω) (Z ω)]
          rw [abs_of_nonneg (sub_nonneg.mpr htorder), hevent]
          exact h
        · have hl : l₁ = l₀ := by apply Int.cast_injective (α := ℝ); rw [hl₁, hl₀, heq]
          subst t₁
          subst l₁
          have hXZ : X = Z := rfl
          rw [hXZ]
          have hempty : {ω | (m / 2) * |t₀ - t₀| ^ ((1 : ℝ) / 6) < |Z ω - Z ω|} = ∅ := by
            ext ω
            simp only [sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact not_lt_of_ge (mul_nonneg hm2.le (Real.rpow_nonneg (le_refl 0) _))
          rw [hempty, measureReal_empty]
          positivity
      -- Orient the terminal adapter according to the order of the end times.
      have hsecond : μ.real {ω | (m / 2) * |s₀ - s₁| ^ ((1 : ℝ) / 6) < |Y ω - Z ω|} ≤
          K₂ * Real.exp (-c₂ * (m / 2) ^ ((3 : ℝ) / 4)) := by
        rcases lt_trichotomy s₀ s₁ with hlt | heq | hgt
        · have h := (hend n x y t₁ s₀ s₁ l₁ k₀ k₁ hn hlt hgZ hu₁ hx hy hscale hl₁ hk₀ hk₁ μ B hB
          hind (m / 2) hm2).2
          simpa only [Y, Z, abs_sub_comm s₀ s₁, abs_of_pos (sub_pos.mpr hlt)] using h
        · have hk : k₀ = k₁ := by apply Int.cast_injective (α := ℝ); rw [hk₀, hk₁, heq]
          subst s₀
          subst k₀
          have hYZ : Y = Z := rfl
          rw [hYZ]
          have hempty : {ω | (m / 2) * |s₁ - s₁| ^ ((1 : ℝ) / 6) < |Z ω - Z ω|} = ∅ := by
            ext ω
            simp only [sub_self, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact not_lt_of_ge (mul_nonneg hm2.le (Real.rpow_nonneg (le_refl 0) _))
          rw [hempty, measureReal_empty]
          positivity
        · have h := (hend n x y t₁ s₁ s₀ l₁ k₁ k₀ hn hgt hg₁ huZ hx hy hscale hl₁ hk₁ hk₀ μ B hB
          hind (m / 2) hm2).2
          simpa only [Y, Z, abs_of_pos (sub_pos.mpr hgt), abs_sub_comm] using h
      -- Both coordinate displacements are bounded by their maximum.
      exact two_leg_temporal_tail_bound μ X Y Z _ _ _ m K₁ K₂ c₁ c₂
        (abs_nonneg _) (abs_nonneg _) (le_max_left _ _) (le_max_right _ _)
        hm hK₁.le hK₂.le hfirst hsecond
    -- Swap the two pairs if their starts are in the opposite order.
    by_cases horder : t' ≤ t
    · exact ordered t s t' s' ℓ k ℓ' k' ht hs ht' hs' hgap hgap' hℓ hk hℓ' hk' horder
    · have h := ordered t' s' t s ℓ' k' ℓ k ht' hs' ht hs hgap' hgap hℓ' hk' hℓ hk (le_of_lt
      (lt_of_not_ge horder))
      dsimp only at h ⊢
      rw [abs_sub_comm t' t, abs_sub_comm s' s] at h
      simpa only [abs_sub_comm (brownianPublicGridReadout B b n x y t' s' ℓ' k' hb hn hgap' hu' hx
        hy hscale hℓ' hk' _) (brownianPublicGridReadout B b n x y t s ℓ k hb hn hgap hu hx hy hscale
        hℓ hk _)] using h

end PathLaws.DL
