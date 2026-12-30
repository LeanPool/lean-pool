/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.IntervalEquicontinuity
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Uniform free bridge modulus -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PathLaws.BrownianBridgeGibbs

/-- Corwin–Hammond, Proposition 3.6, equations (8)–(13): the actual unit
zero-to-zero bridge has a small-increment modulus in probability. The compact
modulus is `PathLaws.exists_uniform_modulus_of_isCompact`. -/
theorem unit_bridge_modulus (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (brownianBridgeLaw (show (0 : ℝ) < 1 by norm_num) 0 0 W :
        Measure C(Icc (0 : ℝ) 1, ℝ))
        {f | ∃ u v : Icc (0 : ℝ) 1, dist u v ≤ δ ∧ ρ < dist (f u) (f v)} <
          ENNReal.ofReal ε := by
  -- Tightness supplies one compact set of paths with a small complement.
  let μ : Measure C(Icc (0 : ℝ) 1, ℝ) :=
    brownianBridgeLaw (show (0 : ℝ) < 1 by norm_num) 0 0 W
  have ht : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
  obtain ⟨K, hK, hmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  -- Compactness supplies a common modulus for all paths in that set.
  obtain ⟨δ, hδ, hdisj⟩ := exists_uniform_modulus_of_isCompact 0 1 K hK ρ hρ
  refine ⟨δ, hδ, ?_⟩
  have hsub : {f : C(Icc (0 : ℝ) 1, ℝ) |
      ∃ u v : Icc (0 : ℝ) 1, dist u v ≤ δ ∧ ρ < dist (f u) (f v)} ⊆ Kᶜ := by
    intro f hf hk
    exact (Set.disjoint_left.mp hdisj hk) hf
  calc
    μ _ ≤ μ Kᶜ := measure_mono hsub
    _ ≤ ENNReal.ofReal (ε / 2) := hmass μ (Set.mem_singleton μ)
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)

/-- Corwin–Hammond, Proposition 3.6, equations (8)–(13): the normalized
bridge inherits the unit bridge modulus via `map_affineBridgeRescale_brownianBridgeLaw`. -/
theorem normalized_bridge_modulus
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℝ≥0) (hc : 0 < c) (e x y : ℝ),
      (brownianBridgeLaw
        (show e + (c : ℝ) * 0 < e + (c : ℝ) * 1 by
          simpa using (show (0 : ℝ) < c by exact_mod_cast hc)) x y W :
        Measure C(Icc (e + c * 0) (e + c * 1), ℝ))
        {p | ∃ u v : Icc (0 : ℝ) 1, dist u v ≤ δ ∧
          ρ < dist (affineBridgeRescale c e (-(Real.sqrt c)⁻¹ * x)
            ((Real.sqrt c)⁻¹ * (x - y)) p u)
            (affineBridgeRescale c e (-(Real.sqrt c)⁻¹ * x)
              ((Real.sqrt c)⁻¹ * (x - y)) p v)} < ENNReal.ofReal ε := by
  -- Choose the unit modulus before the interval and endpoints.
  obtain ⟨δ, hδ, hbad⟩ := unit_bridge_modulus W ρ ε hρ hε
  refine ⟨δ, hδ, ?_⟩
  intro c hc e x y
  -- The affine rescaling centers both endpoints of the bridge.
  have hmap := map_affineBridgeRescale_brownianBridgeLaw
    (show (0 : ℝ) < 1 by norm_num) c hc e (-(Real.sqrt c)⁻¹ * x)
    ((Real.sqrt c)⁻¹ * (x - y)) x y W W hW hW
  have hzero : (Real.sqrt c)⁻¹ * y + -(Real.sqrt c)⁻¹ * x +
      (Real.sqrt c)⁻¹ * (x - y) = 0 := by ring
  simp only [mul_zero, add_zero, mul_one] at hmap
  have hfirst : (Real.sqrt c)⁻¹ * x + -(Real.sqrt c)⁻¹ * x = 0 := by ring
  rw [hfirst, hzero] at hmap
  -- Pull back the unit bad event using the measurable rescaling map.
  have hle := Measure.le_map_apply (μ := (brownianBridgeLaw
    (show e + (c : ℝ) * 0 < e + (c : ℝ) * 1 by
      simpa using (show (0 : ℝ) < c by exact_mod_cast hc)) x y W :
    Measure C(Icc (e + c * 0) (e + c * 1), ℝ)))
    (continuous_affineBridgeRescale (a := 0) (b := 1) c e
      (-(Real.sqrt c)⁻¹ * x) ((Real.sqrt c)⁻¹ * (x - y))).measurable.aemeasurable
    {f | ∃ u v : Icc (0 : ℝ) 1, dist u v ≤ δ ∧ ρ < dist (f u) (f v)}
  rw [hmap] at hle
  exact lt_of_le_of_lt hle hbad

private theorem affine_increment_bound (s a b z t d k β : ℝ) (hs : 0 < s)
    (hk : 0 ≤ k) (hz : |z| ≤ k) (ht : |t| ≤ d)
    (hn : |s⁻¹ * (a - b) + s⁻¹ * z * t| ≤ β) :
    |a - b| ≤ s * β + k * d := by
  -- Undo the normalization and bound the two resulting terms.
  have hs0 : s ≠ 0 := ne_of_gt hs
  have heq : a - b = s * (s⁻¹ * (a - b) + s⁻¹ * z * t) - z * t := by
    field_simp
    ring
  calc
    |a - b| = |s * (s⁻¹ * (a - b) + s⁻¹ * z * t) - z * t| := congrArg abs heq
    _ ≤ |s * (s⁻¹ * (a - b) + s⁻¹ * z * t)| + |z * t| := abs_sub _ _
    _ = s * |s⁻¹ * (a - b) + s⁻¹ * z * t| + |z| * |t| := by
      rw [abs_mul, abs_mul, abs_of_pos hs]
    _ ≤ s * β + k * d := by gcongr

/-- Corwin–Hammond, Proposition 3.6, equations (8)–(13): free bridge
increments have a common original-time modulus for bounded endpoints and
lengths bounded above and away from zero. The law is transported using
`normalized_bridge_modulus`. -/
theorem uniform_free_bridge_modulus
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (L U M ρ ε : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (c : ℝ≥0) (hc : 0 < c) (e x y : ℝ),
      L ≤ c → (c : ℝ) ≤ U → |x| ≤ M → |y| ≤ M →
      (brownianBridgeLaw
        (show e + (c : ℝ) * 0 < e + (c : ℝ) * 1 by
          simpa using (show (0 : ℝ) < c by exact_mod_cast hc)) x y W :
        Measure C(Icc (e + c * 0) (e + c * 1), ℝ))
        {p | ∃ u v : Icc (e + c * 0) (e + c * 1),
          dist u v ≤ δ ∧ ρ < dist (p u) (p v)} < ENNReal.ofReal ε := by
  -- First select a normalized spatial tolerance and clock modulus.
  let A := Real.sqrt U + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let β := ρ / (2 * A)
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨d, hd, hnorm⟩ := normalized_bridge_modulus W hW β ε hβ hε
  let τ := min d (ρ / (4 * (M + 1)))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨L * τ, mul_pos hL hτ, ?_⟩
  intro c hc e x y hcL hcU hx hy
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hcpos
  have hsU : Real.sqrt c ≤ Real.sqrt U := Real.sqrt_le_sqrt hcU
  have hM1 : 0 < M + 1 := by linarith
  have hτd : τ ≤ d := min_le_left _ _
  have hτbound : τ ≤ ρ / (4 * (M + 1)) := min_le_right _ _
  have htime : 2 * M * τ ≤ ρ / 2 := by
    have hh : τ * (4 * (M + 1)) ≤ ρ := (le_div_iff₀ (by positivity)).mp hτbound
    nlinarith
  have hspace : Real.sqrt c * β ≤ ρ / 2 := by
    have hh : A * β = ρ / 2 := by dsimp [β]; field_simp
    have : Real.sqrt c ≤ A := by dsimp [A]; linarith
    nlinarith
  -- Every bad original increment gives a bad normalized increment.
  apply lt_of_le_of_lt (measure_mono ?_) (hnorm c hc e x y)
  intro p hp
  obtain ⟨u, v, huv, hbad⟩ := hp
  -- Normalize both clock points and use the positive lower length bound.
  let u' : Icc (0 : ℝ) 1 := ⟨((u : ℝ) - e) / c, by
    constructor
    · apply div_nonneg _ hcpos.le
      have := u.property.1
      simpa using sub_nonneg.mpr this
    · apply (div_le_one hcpos).2
      have := u.property.2
      simpa [add_comm] using (sub_le_iff_le_add).2 this⟩
  let v' : Icc (0 : ℝ) 1 := ⟨((v : ℝ) - e) / c, by
    constructor
    · apply div_nonneg _ hcpos.le
      have := v.property.1
      simpa using sub_nonneg.mpr this
    · apply (div_le_one hcpos).2
      have := v.property.2
      simpa [add_comm] using (sub_le_iff_le_add).2 this⟩
  have hu : affineIntervalTime c e u' = u := by
    apply Subtype.ext
    simp only [affineIntervalTime, ContinuousMap.coe_mk, u']
    field_simp
    ring
  have hv : affineIntervalTime c e v' = v := by
    apply Subtype.ext
    simp only [affineIntervalTime, ContinuousMap.coe_mk, v']
    field_simp
    ring
  have huv' : |(u' : ℝ) - v'| ≤ τ := by
    have hdist : |(u : ℝ) - v| ≤ L * τ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using huv
    have hclock : |(u' : ℝ) - v'| = |(u : ℝ) - v| / c := by
      dsimp [u', v']
      rw [← sub_div, abs_div, abs_of_pos hcpos]
      congr 1; ring_nf
    rw [hclock]
    apply (div_le_iff₀ hcpos).2
    nlinarith
  refine ⟨u', v', ?_, ?_⟩
  · simpa [Subtype.dist_eq, Real.dist_eq] using huv'.trans hτd
  · by_contra hn
    push Not at hn
    -- The endpoint chord and Brownian scaling recover the original increment.
    have hn' : |(Real.sqrt c)⁻¹ * (p u - p v) +
        (Real.sqrt c)⁻¹ * (x - y) * ((u' : ℝ) - v')| ≤ β := by
      have hn'' := hn
      rw [Real.dist_eq] at hn''
      change |((Real.sqrt c)⁻¹ * p (affineIntervalTime c e u') +
        (-(Real.sqrt c)⁻¹ * x) + (Real.sqrt c)⁻¹ * (x - y) * (u' : ℝ)) -
        ((Real.sqrt c)⁻¹ * p (affineIntervalTime c e v') +
        (-(Real.sqrt c)⁻¹ * x) + (Real.sqrt c)⁻¹ * (x - y) * (v' : ℝ))| ≤ β at hn''
      rw [hu, hv] at hn''
      convert hn'' using 1; ring_nf
    have hxy : |x - y| ≤ 2 * M := by
      calc
        |x - y| ≤ |x| + |y| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    have hbound := affine_increment_bound (Real.sqrt c) (p u) (p v) (x - y)
      ((u' : ℝ) - v') τ (2 * M) β hs (by positivity) hxy huv' hn'
    have : dist (p u) (p v) ≤ ρ := by rw [Real.dist_eq]; linarith
    exact (not_lt_of_ge this) hbad

/-- Corwin–Hammond, Proposition 3.6, equations (8)–(13): the original-time
free bridge modulus applies directly to any interval whose length is bounded
above and away from zero. This is `uniform_free_bridge_modulus` with length
`r - ℓ`. -/
theorem uniform_free_bridge_modulus_interval
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (L U M ρ ε : ℝ) (hL : 0 < L) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ℓ r x y : ℝ) (h : ℓ < r),
      L ≤ r - ℓ → r - ℓ ≤ U → |x| ≤ M → |y| ≤ M →
      (brownianBridgeLaw h x y W : Measure C(Icc ℓ r, ℝ))
        {p | ∃ u v : Icc ℓ r, dist u v ≤ δ ∧ ρ < dist (p u) (p v)} <
          ENNReal.ofReal ε := by
  -- Write the positive duration as a nonnegative real and apply the uniform bound.
  obtain ⟨δ, hδ, hbound⟩ := uniform_free_bridge_modulus W hW L U M ρ ε hL hM hρ hε
  refine ⟨δ, hδ, ?_⟩
  intro ℓ r x y h hlow hupp hx hy
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ r = ℓ + t :=
    ⟨r - ℓ, sub_pos.mpr h, by ring⟩
  let c : ℝ≥0 := ⟨t, ht.le⟩
  have hc : 0 < c := by exact_mod_cast ht
  have hh := hbound c hc ℓ x y (by change L ≤ t; linarith) (by change t ≤ U; linarith) hx hy
  have htransfer : ∀ (a b : ℝ) (hab : a < b),
      a = ℓ + (c : ℝ) * 0 → b = ℓ + (c : ℝ) * 1 →
      (brownianBridgeLaw hab x y W : Measure C(Icc a b, ℝ))
        {p | ∃ u v : Icc a b, dist u v ≤ δ ∧ ρ < dist (p u) (p v)} <
          ENNReal.ofReal ε := by
    intro a b hab ha hb
    subst a
    subst b
    exact hh
  apply htransfer ℓ (ℓ + t) h
  · simp
  · change ℓ + t = ℓ + t * 1
    ring

/-- Corwin–Hammond, Proposition 3.6, equations (8)–(13): the common
free bridge modulus applies to endpoints in the two windows around `-T` and
`T`, by `uniform_free_bridge_modulus_interval`. -/
theorem uniform_free_bridge_modulus_windows
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (T M ρ ε : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ℓ r x y : ℝ) (h : ℓ < r),
      ℓ ∈ Icc (-T - 2) (-T) → r ∈ Icc T (T + 2) → |x| ≤ M → |y| ≤ M →
      (brownianBridgeLaw h x y W : Measure C(Icc ℓ r, ℝ))
        {p | ∃ u v : Icc ℓ r, dist u v ≤ δ ∧ ρ < dist (p u) (p v)} <
          ENNReal.ofReal ε := by
  -- The two windows bound the length between 2T and 2T + 4.
  obtain ⟨δ, hδ, hbound⟩ := uniform_free_bridge_modulus_interval W hW
    (2 * T) (2 * T + 4) M ρ ε (by positivity) hM hρ hε
  refine ⟨δ, hδ, ?_⟩
  intro ℓ r x y h hℓ hr hx hy
  exact hbound ℓ r x y h (by rcases hℓ with ⟨_, hℓ⟩; rcases hr with ⟨hr, _⟩; linarith)
    (by rcases hℓ with ⟨hℓ, _⟩; rcases hr with ⟨_, hr⟩; linarith) hx hy

/-- Corwin–Hammond, Proposition 3.6, equation (8) and the claim around
(12)–(13): for a finite independent product of bridges with endpoints in the
two common windows, the probability that some coordinate has a bad
increment is at most the sum of the coordinate bounds. -/
theorem uniform_free_bridge_modulus_windows_product
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (n : ℕ) (T M ρ ε : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ r : ℝ) (h : ℓ < r),
      ℓ ∈ Icc (-T - 2) (-T) → r ∈ Icc T (T + 2) →
      ∀ (x y : Fin n → ℝ), (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      (Measure.pi (fun i : Fin n =>
        (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ))))
        {p | ∃ i : Fin n, ∃ u v : Icc ℓ r,
          dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)} < ENNReal.ofReal ε := by
  -- Choose the scalar window modulus at the per-coordinate error budget once.
  obtain ⟨δ, hδ, hbound⟩ := uniform_free_bridge_modulus_windows W hW T M ρ
    (ε / (n + 1)) hT hM hρ (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro ℓ r h hℓ hr x y hx hy
  -- Strict increment inequalities make the scalar bad event open.
  let B : Set C(Icc ℓ r, ℝ) := {p | ∃ u v : Icc ℓ r,
    dist u v ≤ δ ∧ ρ < dist (p u) (p v)}
  have hB : IsOpen B := by
    have heq : B = ⋃ u : Icc ℓ r, ⋃ v : Icc ℓ r,
        ⋃ (_ : dist u v ≤ δ), {p : C(Icc ℓ r, ℝ) | ρ < dist (p u) (p v)} := by
      ext p
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [heq]
    exact isOpen_iUnion fun u => isOpen_iUnion fun v => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const ((continuous_eval_const u).dist
        (continuous_eval_const v))
  let μ := Measure.pi (fun i : Fin n =>
    (brownianBridgeLaw h (x i) (y i) W : Measure C(Icc ℓ r, ℝ)))
  -- Each cylinder has the scalar bridge law as its evaluation marginal.
  have hcoord (i : Fin n) : μ ((fun p => p i) ⁻¹' B) ≤
      ENNReal.ofReal (ε / (n + 1)) := by
    rw [(measurePreserving_eval (fun j : Fin n =>
      (brownianBridgeLaw h (x j) (y j) W : Measure C(Icc ℓ r, ℝ))) i).measure_preimage
        hB.measurableSet.nullMeasurableSet]
    exact le_of_lt (hbound ℓ r (x i) (y i) h hℓ hr (hx i) (hy i))
  -- The bad product event is the union of these cylinders.
  have hle : μ {p | ∃ i : Fin n, ∃ u v : Icc ℓ r,
      dist u v ≤ δ ∧ ρ < dist (p i u) (p i v)} ≤
      ∑ i : Fin n, μ ((fun p => p i) ⁻¹' B) := by
    calc
      _ ≤ μ (⋃ i : Fin n, (fun p => p i) ⁻¹' B) := by
        apply measure_mono
        intro p hp
        rcases hp with ⟨i, u, v, huv, hbad⟩
        exact Set.mem_iUnion.mpr ⟨i, ⟨u, v, huv, hbad⟩⟩
      _ ≤ _ := measure_iUnion_fintype_le μ _
  -- The extra unit in the denominator leaves a strict total error margin.
  have hreal : (n : ℝ) * (ε / (n + 1)) < ε := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hn).2
    nlinarith
  calc
    _ ≤ ∑ i : Fin n, μ ((fun p => p i) ⁻¹' B) := hle
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (ε / (n + 1)) :=
      Finset.sum_le_sum fun i _ => hcoord i
    _ = ENNReal.ofReal ((n : ℝ) * (ε / (n + 1))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 hreal

end PathLaws.BrownianBridgeGibbs
