/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallStripCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHScaledBridgeTubeMass
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMaximumReflection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHGaussianTailPrefactor

/-! # CH strip bridge upper tail -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped ENNReal
namespace PathLaws.DL

-- The repaired tubes have radius s/2 and full width s, with s = sqrt(T).
private theorem narrow_raised_tubes {n : ℕ} {H s : ℝ} (hs : 0 < s)
    (P : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ))
    (hP : ∀ i t, |P i t - (H + ((i.val : ℝ) + 1 / 2) * s)| < s / 2) :
    (∀ t, StrictMono (fun i => P i t)) ∧
      (∀ i t, H < P i t) ∧
      ∀ t, P (Fin.last n) t < H + ((n + 1 : ℕ) : ℝ) * s := by
  constructor
  · intro t i j hij
    have hi := (abs_lt.mp (hP i t)).2
    have hj := (abs_lt.mp (hP j t)).1
    have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
    have hp := mul_nonneg (show 0 ≤ (j.val : ℝ) - (i.val : ℝ) - 1 by linarith) hs.le
    nlinarith
  constructor
  · intro i t
    have hi := (abs_lt.mp (hP i t)).1
    have hp := mul_nonneg (show 0 ≤ (i.val : ℝ) by positivity) hs.le
    nlinarith
  · intro t
    have hi := (abs_lt.mp (hP (Fin.last n) t)).2
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] at hi ⊢
    nlinarith

-- Time normalization preserves the positive mass of a physical bridge tube.
private theorem unit_bridge_tube_mass :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ (T : NNReal) (hT : (0 : ℝ) < T) (z : ℝ),
        q ≤ (unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (z, z)) :
          Measure C(Icc (0 : ℝ) 1, ℝ))
          {p | ‖p - ContinuousMap.const _ z‖ < (1 / 2 : ℝ) * Real.sqrt T} := by
  obtain ⟨q, hq, hq1, hmass⟩ := ch_equal_endpoint_bridge_scaled_tube_mass (1 / 2) (by norm_num)
  refine ⟨q, hq, hq1, ?_⟩
  intro T hT z
  let S : Set C(Icc (0 : ℝ) 1, ℝ) :=
    {p | ‖p - ContinuousMap.const _ z‖ < (1 / 2 : ℝ) * Real.sqrt T}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hmap := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT z z
  simp only [sub_zero] at hmap
  change q ≤ (unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (z, z)) :
    Measure C(Icc (0 : ℝ) 1, ℝ)) S
  rw [← hmap, Measure.map_apply (continuous_bridgeTimeChange hT).measurable hS, ← hmass T hT z]
  apply measure_mono
  intro p hp
  have hr : 0 < (1 / 2 : ℝ) * Real.sqrt T := mul_pos (by norm_num) (Real.sqrt_pos.mpr hT)
  change ‖p - ContinuousMap.const _ z‖ < (1 / 2 : ℝ) * Real.sqrt T at hp
  change ‖bridgeTimeChange hT p - ContinuousMap.const _ z‖ < (1 / 2 : ℝ) * Real.sqrt T
  rw [ContinuousMap.norm_lt_iff _ hr] at hp ⊢
  intro u
  change ‖p (bridgeUnitTime hT u) - z‖ < (1 / 2 : ℝ) * Real.sqrt T
  simpa only [ContinuousMap.sub_apply, ContinuousMap.const_apply] using hp (bridgeUnitTime hT u)

-- Independent rows retain a uniform positive simultaneous tube probability.
private theorem unit_bridge_product_tube_mass (n : ℕ) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ (T : NNReal) (hT : (0 : ℝ) < T) (z : Fin (n + 1) → ℝ),
        q ^ (n + 1) ≤ (Measure.pi fun i : Fin (n + 1) =>
          (unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (z i, z i)) :
            Measure C(Icc (0 : ℝ) 1, ℝ)))
          {P | ∀ i, ‖P i - ContinuousMap.const _ (z i)‖ <
            (1 / 2 : ℝ) * Real.sqrt T} := by
  classical
  obtain ⟨q, hq, hq1, hmass⟩ := unit_bridge_tube_mass
  refine ⟨q, hq, hq1, ?_⟩
  intro T hT z
  let μ (i : Fin (n + 1)) : Measure C(Icc (0 : ℝ) 1, ℝ) :=
    unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (z i, z i))
  let S (i : Fin (n + 1)) : Set C(Icc (0 : ℝ) 1, ℝ) :=
    {p | ‖p - ContinuousMap.const _ (z i)‖ < (1 / 2 : ℝ) * Real.sqrt T}
  change q ^ (n + 1) ≤ (Measure.pi μ) {P | ∀ i, P i ∈ S i}
  calc
    _ = ∏ _i : Fin (n + 1), q := by simp
    _ ≤ ∏ i, μ i (S i) := Finset.prod_le_prod fun i _ => hmass T hT (z i)
    _ = (Measure.pi μ) (univ.pi S) := (Measure.pi_pi _ _).symm
    _ = (Measure.pi μ) {P | ∀ i, P i ∈ S i} := by
      congr 1
      ext P
      simp only [mem_univ_pi, mem_ofPred_eq]

-- A unit-time exceedance is a physical-time maximum exceedance.
private theorem unit_bridge_upper_tail (T : NNReal) (hT : (0 : ℝ) < T)
    (z a : ℝ) (ha : 0 < a) (u : Icc (0 : ℝ) 1) :
    (unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (z, z)) :
      Measure C(Icc (0 : ℝ) 1, ℝ)) {p | z + a < p u} ≤
      ENNReal.ofReal (Real.exp (-2 * a ^ 2 / T)) := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let ν : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT z z standardWienerPathLaw
  have hshift := ch_bridge_constant_endpoint_shift T hT z
  change μ.map (fun p => p + ContinuousMap.const _ z) = ν at hshift
  have hmap := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT z z
  simp only [sub_zero] at hmap
  have hmeas : MeasurableSet {p : C(Icc (0 : ℝ) 1, ℝ) | z + a < p u} :=
    measurableSet_lt measurable_const (ContinuousMap.measurable_eval u)
  rw [← hmap, Measure.map_apply (continuous_bridgeTimeChange hT).measurable hmeas]
  change ν _ ≤ _
  rw [← hshift, Measure.map_apply (by fun_prop)
    ((continuous_bridgeTimeChange hT).measurable hmeas)]
  rw [← ch_centered_bridge_maximum_tail T hT a ha]
  apply measure_mono
  intro p hp
  refine ⟨bridgeUnitTime hT u, ?_⟩
  change z + a < p (bridgeUnitTime hT u) + z at hp
  linarith

-- The tubes give ordered rows and positive uniform clearance of the literal floor.
private theorem narrow_tubes_clear_floor {n : ℕ} {T H : ℝ} (hT : 0 < T)
    (w : Icc (0 : ℝ) 1 → ℝ) (hw : ∀ t, w t ≤ H)
    (P : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ))
    (hP : ∀ i, ‖P i - ContinuousMap.const _
      (H + ((i.val : ℝ) + 1 / 2) * Real.sqrt T)‖ < (1 / 2 : ℝ) * Real.sqrt T) :
    (∀ t, StrictMono (fun i => P i t)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t, w t + δ ≤ P 0 t) ∧
      ∀ t, P (Fin.last n) t < H + ((n + 1 : ℕ) : ℝ) * Real.sqrt T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hpoint : ∀ i t, |P i t - (H + ((i.val : ℝ) + 1 / 2) * Real.sqrt T)| <
      Real.sqrt T / 2 := by
    intro i t
    have h := (ContinuousMap.norm_lt_iff _ (show 0 < (1 / 2 : ℝ) * Real.sqrt T by positivity)).mp
      (hP i) t
    simpa only [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs,
      one_div, div_eq_mul_inv, mul_comm, one_mul] using h
  obtain ⟨hord, hwall, htop⟩ := narrow_raised_tubes hs P hpoint
  -- The continuous bottom row has a positive minimum gap above the constant H.
  obtain ⟨δ, hδ, hgap⟩ := isCompact_univ.exists_forall_le'
    (((P 0).continuous.sub continuous_const).continuousOn)
    (fun t _ => sub_pos.mpr (hwall 0 t))
  refine ⟨hord, ⟨δ, hδ, fun t => ?_⟩, htop⟩
  have ht : δ ≤ P 0 t - H := hgap t (mem_univ t)
  exact (add_le_add (hw t) le_rfl).trans (add_le_of_le_sub_left ht)

-- The same positive product mass clears the floor and stays below the top threshold.
private theorem raised_bridge_tube_mass (n : ℕ) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ (T : NNReal) (hT : (0 : ℝ) < T) (H : ℝ)
        (w : Icc (0 : ℝ) 1 → ℝ) (_hw : ∀ t, w t ≤ H)
        (u : Icc (0 : ℝ) 1),
        let z (i : Fin (n + 1)) := H + ((i.val : ℝ) + 1 / 2) * Real.sqrt T
        let μ := Measure.pi (fun i =>
          (unitBridgeKernel standardWienerPathLaw (⟨(T : ℝ), hT⟩, (z i, z i)) :
            Measure C(Icc (0 : ℝ) 1, ℝ)))
        q ^ (n + 1) ≤ μ {P |
          (∀ t, StrictMono (fun i => P i t)) ∧
          (∃ δ : ℝ, 0 < δ ∧ ∀ t, w t + δ ≤ P 0 t) ∧
          P (Fin.last n) u < H + ((n + 1 : ℕ) : ℝ) * Real.sqrt T} := by
  obtain ⟨q, hq, hq1, hmass⟩ := unit_bridge_product_tube_mass n
  refine ⟨q, hq, hq1, ?_⟩
  intro T hT H w hw u z μ
  apply le_trans (hmass T hT z)
  apply measure_mono
  intro P hP
  obtain ⟨hord, hwall, htop⟩ := narrow_tubes_clear_floor hT w hw P hP
  exact ⟨hord, hwall, htop u⟩

-- A fixed mass below the threshold survives normalization by a probability.
private theorem conditional_gap {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A E : Set Ω)
    (hE : MeasurableSet E) (p : ℝ) (hp : 0 < p)
    (hmass : ENNReal.ofReal p ≤ μ (A ∩ Eᶜ)) :
    (cond μ A).real E ≤ 1 - p := by
  have hA : μ A ≠ 0 := by
    have hpos : 0 < μ A := lt_of_lt_of_le (lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr hp) hmass) (measure_mono inter_subset_left)
    exact ne_of_gt hpos
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hA
  have hle : ENNReal.ofReal p ≤ (cond μ A) Eᶜ := by
    rw [cond_apply' hE.compl]
    calc
      _ ≤ μ (A ∩ Eᶜ) := hmass
      _ = 1 * μ (A ∩ Eᶜ) := (one_mul _).symm
      _ ≤ (μ A)⁻¹ * μ (A ∩ Eᶜ) := by
        gcongr
        have hμ : μ A ≤ 1 := by
          calc
            μ A ≤ μ univ := measure_mono (subset_univ _)
            _ = 1 := measure_univ
        have h := ENNReal.inv_le_inv.mpr hμ
        simpa using h
  have hr : p ≤ (cond μ A).real Eᶜ := by
    have h := (ENNReal.toReal_le_toReal (by simp) (measure_ne_top (cond μ A) _)).2 hle
    simpa [Measure.real, ENNReal.toReal_ofReal hp.le] using h
  have hsum := measureReal_add_measureReal_compl (μ := cond μ A) hE
  simp [Measure.real] at hsum
  change p ≤ ((cond μ A) Eᶜ).toReal at hr
  change ((cond μ A) E).toReal ≤ 1 - p
  linarith

-- Conditioning divides the free upper-tail bound by the tube mass.
private theorem conditional_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A E : Set Ω)
    (hE : MeasurableSet E) (p e : ℝ) (hp : 0 < p) (he : 0 ≤ e)
    (hmass : ENNReal.ofReal p ≤ μ A) (htail : μ E ≤ ENNReal.ofReal e) :
    (cond μ A).real E ≤ p⁻¹ * e := by
  have hA : μ A ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) hmass)
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hA
  have hbound : (cond μ A) E ≤ (ENNReal.ofReal p)⁻¹ * ENNReal.ofReal e := by
    rw [cond_apply' hE]
    gcongr
    exact le_trans (measure_mono inter_subset_right) htail
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top (cond μ A) E) (by finiteness)).2 hbound
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal he] using hreal

-- The fixed gap and normalized Gaussian tail yield a strict Gaussian tail.
private theorem conditional_gaussian_tail (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (A E : Set Ω)
      (_hE : MeasurableSet E) (R : ℝ), 0 < R →
      ENNReal.ofReal p ≤ μ (A ∩ Eᶜ) →
      μ E ≤ ENNReal.ofReal (Real.exp (-2 * R ^ 2)) →
      (cond μ A) E < ENNReal.ofReal (Real.exp (-c * R ^ 2)) := by
  obtain ⟨c, hc, hgauss⟩ := ch_gaussian_tail_remove_prefactor p hp hp1
  refine ⟨c, hc, ?_⟩
  intro Ω _ μ _ A E hE R hR hmass htail
  have hA : ENNReal.ofReal p ≤ μ A := le_trans hmass (measure_mono inter_subset_left)
  have hgap := conditional_gap μ A E hE p hp hmass
  have hupper := conditional_upper_bound μ A E hE p (Real.exp (-2 * R ^ 2))
    hp (Real.exp_nonneg _) hA htail
  have hlt := hgauss R ((cond μ A).real E) hR hgap hupper
  have hne : μ A ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp) hA)
  let : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure hne
  have hfinite := measure_ne_top (cond μ A) E
  have h := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt
  simpa only [Measure.real, ENNReal.ofReal_toReal hfinite] using h

-- Restore the physical clock independently in each raised row.
private theorem map_unit_equal_endpoint_product {n : ℕ} {T : ℝ} (hT : 0 < T)
    (z : Fin (n + 1) → ℝ) :
    (Measure.pi fun i => (unitBridgeKernel standardWienerPathLaw (⟨T, hT⟩, (z i, z i)) :
      Measure C(Icc (0 : ℝ) 1, ℝ))).map (fun p i => (p i).comp (PathLaws.dvInverseBridgeTime hT)) =
      Measure.pi fun i => (brownianBridgeLaw hT (z i) (z i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) T, ℝ)) := by
  rw [Measure.pi_map_pi (fun _ =>
    (ContinuousMap.continuous_precomp (PathLaws.dvInverseBridgeTime hT)).measurable.aemeasurable)]
  apply congrArg Measure.pi
  funext i
  have hmap := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT (z i) (z i)
  simp only [sub_zero] at hmap
  rw [← hmap, Measure.map_map (ContinuousMap.continuous_precomp _).measurable
    (continuous_bridgeTimeChange hT).measurable]
  have hinv : (fun p : C(Icc (0 : ℝ) 1, ℝ) => p.comp (PathLaws.dvInverseBridgeTime hT)) ∘
      bridgeTimeChange hT = id := by
    funext p
    ext s
    change p (bridgeUnitTime hT (PathLaws.dvInverseBridgeTime hT s)) = p s
    rw [PathLaws.bridgeUnitTime_dvInverseBridgeTime]
  rw [hinv, Measure.map_id]

/-- Corwin–Hammond Lemma 5.9 for the original floor of Definition 5.3.
The duration margin `3 ≤ T` comes from the approved separation in Proposition 5.6.
Lemma 2.7 compares the two laws for the same floor after raising both endpoint vectors.
In the approved repair of (36)–(38), the raised top center is `H + (k - 1/2)√T`.
The tubes have radius `√T/2` and full width `√T`. Their joint mass bounds the
denominator and gives a strict gap for small `R`. The scalar maximum estimate
of Lemma 2.11 at displacement `(R + 1/2)√T` gives `exp(-2(R + 1/2)^2)` for
the free top bridge. These bounds give the strict tail at the printed `k + R`
threshold at both physical cuts for every `R > 0`, with `c` depending only on `k`. -/
theorem ch_strip_bridge_top_upper_tail (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (T : ℝ) (hT : 3 ≤ T) (K : NNReal) (M R : ℝ) (hR : 0 < R)
        (f : ℝ → ℝ)
        (hCM : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) g ∧
          (∀ t ∈ Icc 0 T, f t ≤ g t) ∧
          (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) v →
            (∀ t ∈ Icc 0 T, f t ≤ v t) → ∀ t ∈ Icc 0 T, g t ≤ v t) ∧
          LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
        (x y : Fin (n+1) → ℝ) (hx : StrictMono x) (hy : StrictMono y)
        (hfx : f 0 < x 0) (hfy : f T < y 0)
        (hxM : x (Fin.last n) ≤ M) (hyM : y (Fin.last n) ≤ M)
        (t : Icc (0 : ℝ) T), (t.val = 1 ∨ t.val = T - 1) →
        let hT' : 0 < T := lt_of_lt_of_le (by norm_num) hT
        let L := Fin (n+1) → C(Icc (0 : ℝ) T, ℝ)
        let A := {Z : L |
          (∀ s : Icc (0 : ℝ) T, (s.val ≤ 1 ∨ T - 1 ≤ s.val) →
            StrictMono (fun i => Z i s)) ∧
          ∀ s : Icc (0 : ℝ) T, (s.val ≤ 1 ∨ T - 1 ≤ s.val) → f s < Z 0 s}
        let μ := Measure.pi (fun i =>
          (brownianBridgeLaw hT' (x i) (y i) standardWienerPathLaw :
            Measure C(Icc (0 : ℝ) T, ℝ)))
        (cond μ A) {Z | M + (K : ℝ)*T + (((n+1 : ℕ) : ℝ) + R) * Real.sqrt T <
          Z (Fin.last n) t} < ENNReal.ofReal (Real.exp (-c * R^2)) := by
  classical
  -- Fix the simultaneous tube mass and the resulting exponent before choosing any data.
  obtain ⟨q₀, hq₀, hq₀1, htube⟩ := raised_bridge_tube_mass n
  let q := q₀ ^ (n + 1)
  have hq : 0 < q := pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hq₀))
  have hq1 : q ≤ 1 := pow_le_one₀ zero_le hq₀1
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  let p := q.toReal / 2
  have hqr : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt hq) hqtop
  have hqr1 : q.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq1)
  have hp : 0 < p := half_pos hqr
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hpq : ENNReal.ofReal p ≤ q := by
    rw [← ENNReal.ofReal_toReal hqtop]
    exact ENNReal.ofReal_le_ofReal (half_le_self hqr.le)
  obtain ⟨c, hc, hgauss⟩ := conditional_gaussian_tail p hp hp1
  refine ⟨c, hc, ?_⟩
  intro T hT K M R hR f hCM x y hx hy hfx hfy hxM hyM t _ht hT' L A μ
  -- Use (36) to place the common raised endpoints and fit the narrower tubes.
  obtain ⟨g, hg, hfg, hleast, hLip⟩ := hCM
  let H := max (x (Fin.last n)) (y (Fin.last n)) + (K : ℝ) * T
  have hleft : f 0 ≤ max (x (Fin.last n)) (y (Fin.last n)) :=
    hfx.le.trans ((hx.monotone (Fin.le_last 0)).trans (le_max_left _ _))
  have hwall (s : Icc (0 : ℝ) T) : f s ≤ H := by
    have hslope := ch_leastConcaveMajorant_endpoint_bound hT' f g hg hfg hleast K hLip s s.property
    have helapsed : s.val - 0 ≤ T := by simpa only [sub_zero] using s.property.2
    calc
      f s ≤ f 0 + (K : ℝ) * (s.val - 0) := hslope.trans (min_le_left _ _)
      _ ≤ H := add_le_add hleft (mul_le_mul_of_nonneg_left helapsed K.coe_nonneg)
  have hHM : H ≤ M + (K : ℝ) * T := add_le_add (max_le hxM hyM) le_rfl
  let w (s : Icc (0 : ℝ) 1) := f (bridgeUnitTime hT' s)
  have hw (s : Icc (0 : ℝ) 1) : w s ≤ H := hwall (bridgeUnitTime hT' s)
  let z (i : Fin (n + 1)) := H + ((i.val : ℝ) + 1 / 2) * Real.sqrt T
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT'
  have hz : StrictMono z := by
    intro i j hij
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (add_lt_add_of_lt_of_le hij'
      le_rfl) hs)
  have hHz (i : Fin (n + 1)) : H < z i :=
    lt_add_of_pos_right _ (mul_pos (by positivity) hs)
  have hxx (i : Fin (n + 1)) : x i ≤ z i :=
    (hx.monotone (Fin.le_last i)).trans ((le_max_left _ _).trans
      ((le_add_of_nonneg_right (mul_nonneg K.coe_nonneg hT'.le)).trans (hHz i).le))
  have hyy (i : Fin (n + 1)) : y i ≤ z i :=
    (hy.monotone (Fin.le_last i)).trans ((le_max_right _ _).trans
      ((le_add_of_nonneg_right (mul_nonneg K.coe_nonneg hT'.le)).trans (hHz i).le))
  let V : Measure L := Measure.pi (fun i =>
    (brownianBridgeLaw hT' (z i) (z i) standardWienerPathLaw : Measure C(Icc (0 : ℝ) T, ℝ)))
  let b := M + (K : ℝ) * T + (((n+1 : ℕ) : ℝ) + R) * Real.sqrt T
  let E : Set L := {Z | b < Z (Fin.last n) t}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply (Fin.last n)))
  -- Lemma 2.7 compares the literal floor laws with the same strips and the same floor.
  obtain ⟨Q, hfst, hsnd, hord⟩ := brownian_strip_avoiding_bridge_ordered_coupling_measurable_wall
    T hT n f K ⟨g, hg, hfg, hleast, hLip⟩ x y z z hx hy hz hz hfx hfy hxx hyy
  let ρ : Measure (L × L) := Q
  have hfst' : ρ.map Prod.fst = cond μ A := hfst
  have hsnd' : ρ.map Prod.snd = cond V A := hsnd
  have hae : ∀ᵐ Z ∂ρ, ∀ i s, Z.1 i s ≤ Z.2 i s := by
    apply (ae_iff_measure_eq
      (PathLaws.AvoidingWalk.isClosed_interpolated_order (n + 1)
        T).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using hord
  have hcompare : (cond μ A) E ≤ (cond V A) E := by
    rw [← hfst', ← hsnd', Measure.map_apply measurable_fst hE,
      Measure.map_apply measurable_snd hE]
    apply measure_mono_ae
    filter_upwards [hae] with Z hZ h
    exact (show b < Z.1 (Fin.last n) t from h).trans_le (hZ (Fin.last n) t)
  -- The physical conditional law equals its measurable uniform-clearance representative.
  let Tnn : NNReal := ⟨T, hT'.le⟩
  let S : Set (Icc (0 : ℝ) T) := {s | s.val ≤ 1 ∨ T - 1 ≤ s.val}
  have hS : IsCompact S := ((isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)).isCompact
  let B : Set L := {Z | (∀ s ∈ S, StrictMono (fun i => Z i s)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, f s + δ ≤ Z 0 s}
  obtain ⟨hg₀, hgT⟩ := ch_leastConcaveMajorant_endpoints hT' f g hg hfg hleast
  have hz₀ : g 0 < z 0 := (hg₀.trans_lt hfx).trans_le (hxx 0)
  have hzT : g T < z 0 := (hgT.trans_lt hfy).trans_le (hyy 0)
  obtain ⟨hB, _, _, _, hcond⟩ := ch_bridge_product_measurable_wall_conditioning
    Tnn hT' n z z hz hz S hS (fun s => f s) ⟨fun s => g s, hLip.continuous⟩
    (fun s => hfg s s.property) hz₀ hzT
  change MeasurableSet B at hB
  have hcond' : cond V A = cond V B := hcond
  -- Restore the independent raised rows and pull back the two events.
  let U := Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)
  let ν (i : Fin (n + 1)) : Measure C(Icc (0 : ℝ) 1, ℝ) :=
    unitBridgeKernel standardWienerPathLaw (⟨T, hT'⟩, (z i, z i))
  let restore (P : U) : L := fun i => (P i).comp (PathLaws.dvInverseBridgeTime hT')
  have hrestore : Measurable restore := Measurable.of_eval fun i =>
    (ContinuousMap.continuous_precomp (PathLaws.dvInverseBridgeTime hT')).measurable.comp
      (measurable_pi_apply i)
  have hclock : (Measure.pi ν).map restore = V := map_unit_equal_endpoint_product hT' z
  let u := PathLaws.dvInverseBridgeTime hT' t
  let Bu : Set U := restore ⁻¹' B
  let Eu : Set U := {Z | b < Z (Fin.last n) u}
  have hEu : MeasurableSet Eu := hrestore hE
  have hclock_cond : (cond V A) E = (cond (Measure.pi ν) Bu) Eu := by
    rw [hcond', ← hclock, ← map_cond_preimage _ _ hrestore _ hB, Measure.map_apply hrestore hE]
    rfl
  -- The tube event supplies mass inside the conditioning set and below the threshold.
  have hmass : ENNReal.ofReal p ≤ (Measure.pi ν) (Bu ∩ Euᶜ) := by
    refine hpq.trans ((htube Tnn hT' H w hw u).trans (measure_mono ?_))
    rintro P ⟨horder, ⟨δ, hδ, hclear⟩, htop⟩
    constructor
    · change restore P ∈ B
      refine ⟨fun s _ => horder (PathLaws.dvInverseBridgeTime hT' s), ⟨δ, hδ, fun s _ => ?_⟩⟩
      have h := hclear (PathLaws.dvInverseBridgeTime hT' s)
      dsimp only [w] at h
      rwa [PathLaws.bridgeUnitTime_dvInverseBridgeTime] at h
    · have hb : H + ((n + 1 : ℕ) : ℝ) * Real.sqrt T ≤ b :=
        add_le_add hHM (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR.le) hs.le)
      exact not_lt.mpr (htop.le.trans hb)
  -- Project to the scalar top bridge and apply its maximum tail.
  let a := (R + 1 / 2) * Real.sqrt T
  have ha : 0 < a := mul_pos (by linarith) hs
  have hza : z (Fin.last n) + a ≤ b := by
    dsimp [z, a, b]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hHM]
  have hproj := (MeasureTheory.measurePreserving_eval (μ := ν) (Fin.last n)).map_eq
  have htail : (Measure.pi ν) Eu ≤ ENNReal.ofReal (Real.exp (-2 * R ^ 2)) := by
    calc
      _ ≤ (Measure.pi ν) ((fun Z => Z (Fin.last n)) ⁻¹'
          {p : C(Icc (0 : ℝ) 1, ℝ) | z (Fin.last n) + a < p u}) :=
        measure_mono fun _ h => hza.trans_lt h
      _ = ν (Fin.last n) {p | z (Fin.last n) + a < p u} := by
        rw [← Measure.map_apply (measurable_pi_apply (Fin.last n))
          (measurableSet_lt measurable_const (ContinuousMap.measurable_eval u)), hproj]
      _ ≤ ENNReal.ofReal (Real.exp (-2 * a ^ 2 / T)) :=
        unit_bridge_upper_tail Tnn hT' (z (Fin.last n)) a ha u
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have he : -2 * a ^ 2 / T = -2 * (R + 1 / 2) ^ 2 := by
          dsimp [a]
          rw [mul_pow, Real.sq_sqrt hT'.le]
          field_simp
        rw [he]
        nlinarith only [hR]
  -- The common tube mass removes the prefactor and gives strictness for every R > 0.
  have hraised := hgauss (Measure.pi ν) Bu Eu hEu R hR hmass htail
  exact hcompare.trans_lt (hclock_cond.trans_lt hraised)

end PathLaws.DL
