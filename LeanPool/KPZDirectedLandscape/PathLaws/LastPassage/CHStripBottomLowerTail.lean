/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallStripCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHUniformChordTube
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMaximumReflection

/-! # CH strip bottom lower tail -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs
open scoped ENNReal NNReal
namespace PathLaws.DL

-- Independent fixed-radius tubes around unit-spaced constant chords give a
-- uniform positive mass to the order-only conditioning event.
private theorem reference_order_mass (n : ℕ) (U : ℝ) (hU : 0 < U) :
    ∃ q : ℝ≥0∞, 0 < q ∧ q ≤ 1 ∧
      ∀ (T : ℝ) (hT : 0 < T), T ≤ U → ∀ (c : ℝ),
        let z (i : Fin (n + 1)) := c + (i.val : ℝ)
        let μ := Measure.pi (fun i =>
          (brownianBridgeLaw hT (z i) (z i) standardWienerPathLaw :
            Measure C(Icc (0 : ℝ) T, ℝ)))
        q ^ (n + 1) ≤ μ {P | ∀ t : Icc (0 : ℝ) T,
          (t.val ≤ 1 ∨ T - 1 ≤ t.val) → StrictMono (fun i => P i t)} := by
  classical
  obtain ⟨q, hq, hq1, htube⟩ := ch_bridge_chord_tube_uniform_lower U (1 / 4) hU (by norm_num)
  refine ⟨q, hq, hq1, ?_⟩
  intro T hT hTU c z μ
  -- Each chord tube has mass at least q, and independence multiplies these masses.
  let S (i : Fin (n + 1)) : Set C(Icc (0 : ℝ) T, ℝ) :=
    {p | ‖p - brownianBridgePath hT (z i) (z i) (ContinuousMap.const NNReal 0)‖ < (1 / 4 : ℝ)}
  have hprod : q ^ (n + 1) ≤ μ (univ.pi S) := by
    calc
      _ = ∏ _i : Fin (n + 1), q := by simp
      _ ≤ ∏ i, (brownianBridgeLaw hT (z i) (z i) standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) T, ℝ)) (S i) :=
        Finset.prod_le_prod fun i _ => htube hT (by simpa using hTU) (z i) (z i)
      _ = μ (univ.pi S) := (Measure.pi_pi _ _).symm
  -- Radius one quarter leaves a positive gap between any two rows.
  refine hprod.trans (measure_mono ?_)
  intro P hP t _ i j hij
  have hi := (ContinuousMap.norm_lt_iff _ (show (0 : ℝ) < 1 / 4 by norm_num)).mp
    (hP i (mem_univ i)) t
  have hj := (ContinuousMap.norm_lt_iff _ (show (0 : ℝ) < 1 / 4 by norm_num)).mp
    (hP j (mem_univ j)) t
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs, brownianBridgePath,
    ContinuousMap.coe_mk, ContinuousMap.const, sub_zero, mul_zero] at hi hj
  have hij' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (show i.val < j.val from hij)
  dsimp [z] at hi hj
  have hi' := (abs_lt.mp hi).2
  have hj' := (abs_lt.mp hj).1
  linarith

-- Translation and sign symmetry reduce a free lower tail to the centered maximum.
private theorem reference_lower_tail (T : NNReal) (hT : (0 : ℝ) < T)
    (z a : ℝ) (ha : 0 < a) (t : Icc (0 : ℝ) (T : ℝ)) :
    (brownianBridgeLaw hT z z standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) {p | p t < z - a} ≤
      ENNReal.ofReal (Real.exp (-2 * a ^ 2 / T)) := by
  let μ : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT 0 0 standardWienerPathLaw
  let ν : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ) :=
    brownianBridgeLaw hT z z standardWienerPathLaw
  -- Move the endpoints to zero and reverse the centered path.
  have hshift := ch_bridge_constant_endpoint_shift T hT z
  change μ.map (fun p => p + ContinuousMap.const _ z) = ν at hshift
  have hneg := ch_centered_bridge_negation T hT
  change μ.map (fun p => -p) = μ at hneg
  have hE : MeasurableSet {p : C(Icc (0 : ℝ) (T : ℝ), ℝ) | p t < z - a} :=
    measurableSet_lt (ContinuousMap.measurable_eval t) measurable_const
  change ν _ ≤ _
  rw [← hshift, Measure.map_apply (by fun_prop) hE, ← hneg,
    Measure.map_apply (by fun_prop) ((by fun_prop : Measurable
      (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) => p + ContinuousMap.const _ z)) hE),
    ← ch_centered_bridge_maximum_tail T hT a ha]
  apply measure_mono
  intro p hp
  refine ⟨t, ?_⟩
  change -p t + z < z - a at hp
  linarith


/-- Strip-conditioned input to Corwin–Hammond Proposition 5.6 near (52).
The paper cites Lemma 2.6 for wall monotonicity. Lean uses
`brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_measurable_wall`
for the literal two-strip comparison. `reference_order_mass` and
`reference_lower_tail` derive the omitted uniform no-wall estimate from
tube mass, conditioning and the free scalar bridge tail. Transfer to the
full law uses the central acceptance tilt and its positive normalizer. -/
theorem ch_strip_bridge_bottom_lower_tail (n : ℕ) (U M ε : ℝ) (hU : 0 < U)
    (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ (T : ℝ) (hT : 3 ≤ T) (_ : T ≤ U)
      (K : NNReal) (f : ℝ → ℝ)
      (_ : ∃ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) g ∧
        (∀ t ∈ Icc 0 T, f t ≤ g t) ∧
        (∀ v : ℝ → ℝ, ConcaveOn ℝ (Icc 0 T) v →
          (∀ t ∈ Icc 0 T, f t ≤ v t) → ∀ t ∈ Icc 0 T, g t ≤ v t) ∧
        LipschitzWith K (fun t : Icc (0 : ℝ) T => g t))
      (x y : Fin (n + 1) → ℝ) (_ : StrictMono x) (_ : StrictMono y)
      (_ : f 0 < x 0) (_ : f T < y 0)
      (_ : -M ≤ x 0) (_ : -M ≤ y 0)
      (t : Icc (0 : ℝ) T), (t.val = 1 ∨ t.val = T - 1) →
      let hpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
      let L := Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)
      let A : Set L := {P | (∀ s : Icc (0 : ℝ) T,
        (s.val ≤ 1 ∨ T - 1 ≤ s.val) → StrictMono (fun i => P i s)) ∧
        ∀ s : Icc (0 : ℝ) T, (s.val ≤ 1 ∨ T - 1 ≤ s.val) → f s < P 0 s}
      let μ := Measure.pi (fun i => (brownianBridgeLaw hpos (x i) (y i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) T, ℝ)))
      (cond μ A) {P | P 0 t ≤ -H} < ENNReal.ofReal ε := by
  classical
  -- Choose a denominator bound and then a Gaussian displacement uniformly in T.
  obtain ⟨q, hq, hq1, htube⟩ := reference_order_mass n U hU
  let p := q ^ (n + 1)
  have hp : 0 < p := pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hq))
  have hp1 : p ≤ 1 := pow_le_one₀ zero_le hq1
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpr : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt hp) hptop
  have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (mul_pos hε hpr))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hlim
  let a := max (max R U) 1
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have haU : U ≤ a := (le_max_right R U).trans (le_max_left _ _)
  have haR : R ≤ a := (le_max_left R U).trans (le_max_left _ _)
  have hexp : Real.exp (-a) < ε * p.toReal := hR a haR
  -- The common reference endpoints have unit spacing and lie below both inputs.
  let c := -M - (n : ℝ) - 1
  let H := max 1 (-c + a + 1)
  refine ⟨H, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro T hT hTU K f hCM x y hx hy hfx hfy hxM hyM t _ht hpos L A μ
  let z (i : Fin (n + 1)) := c + i.val
  have hz : StrictMono z := by
    intro i j hij
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    exact add_lt_add_right hij' c |>.trans_eq (by simp [z, add_comm])
  have hzM (i : Fin (n + 1)) : z i ≤ -M := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    dsimp [z, c]
    linarith
  have hxx (i : Fin (n + 1)) : z i ≤ x i :=
    (hzM i).trans (hxM.trans (hx.monotone (Fin.zero_le i)))
  have hyy (i : Fin (n + 1)) : z i ≤ y i :=
    (hzM i).trans (hyM.trans (hy.monotone (Fin.zero_le i)))
  let V : Measure L := Measure.pi (fun i => (brownianBridgeLaw hpos (z i) (z i)
    standardWienerPathLaw : Measure C(Icc (0 : ℝ) T, ℝ)))
  let B : Set L := {P | ∀ s : Icc (0 : ℝ) T,
    (s.val ≤ 1 ∨ T - 1 ≤ s.val) → StrictMono (fun i => P i s)}
  let E : Set L := {P | P 0 t ≤ -H}
  have hE : MeasurableSet E := measurableSet_le
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply 0)) measurable_const
  -- Monotonicity compares the literal wall law to order-only conditioning.
  obtain ⟨Q, hfst, hsnd, hord⟩ :=
    brownian_strip_avoiding_bridge_ordered_coupling_no_wall_to_measurable_wall
      T hT n f K hCM z z x y hz hz hx hy hfx hfy hxx hyy
  let ρ : Measure (L × L) := Q
  have hfst' : ρ.map Prod.fst = cond V B := hfst
  have hsnd' : ρ.map Prod.snd = cond μ A := hsnd
  have hae : ∀ᵐ Z ∂ρ, ∀ i s, Z.1 i s ≤ Z.2 i s := by
    apply (ae_iff_measure_eq
      (PathLaws.AvoidingWalk.isClosed_interpolated_order (n + 1)
        T).measurableSet.nullMeasurableSet).2
    simpa only [measure_univ] using hord
  have hcompare : (cond μ A) E ≤ (cond V B) E := by
    rw [← hfst', ← hsnd', Measure.map_apply measurable_fst hE,
      Measure.map_apply measurable_snd hE]
    apply measure_mono_ae
    filter_upwards [hae] with Z hZ h
    exact (hZ 0 t).trans h
  -- Project to the bottom free bridge and use the uniform tube denominator.
  have hmass : p ≤ V B := htube T hpos hTU c
  have htail : V E ≤ ENNReal.ofReal (Real.exp (-a)) := by
    let F : Set C(Icc (0 : ℝ) T, ℝ) := {p | p t < z 0 - a}
    have hF : MeasurableSet F := measurableSet_lt (ContinuousMap.measurable_eval t) measurable_const
    have hproj := (MeasureTheory.measurePreserving_eval (μ := fun i : Fin (n + 1) =>
      (brownianBridgeLaw hpos (z i) (z i) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) T, ℝ))) 0).map_eq
    have hbound : -H < z 0 - a := by
      have h := le_max_right (1 : ℝ) (-c + a + 1)
      dsimp [H, z] at *
      simp only [Nat.cast_zero, add_zero] at *
      linarith
    calc
      V E ≤ V ((fun P => P 0) ⁻¹' F) := measure_mono (fun P h => lt_of_le_of_lt h hbound)
      _ = (brownianBridgeLaw hpos (z 0) (z 0) standardWienerPathLaw :
          Measure C(Icc (0 : ℝ) T, ℝ)) F := by
        rw [← Measure.map_apply (measurable_pi_apply 0) hF, hproj]
      _ ≤ ENNReal.ofReal (Real.exp (-2 * a ^ 2 / T)) :=
        reference_lower_tail ⟨T, hpos.le⟩ hpos (z 0) a ha t
      _ ≤ ENNReal.ofReal (Real.exp (-a)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hTa : T ≤ a := hTU.trans haU
        rw [div_le_iff₀ hpos]
        nlinarith
  -- Normalize the free bound and absorb the denominator in the chosen cap.
  have hcond : (cond V B) E ≤ p⁻¹ * ENNReal.ofReal (Real.exp (-a)) := by
    rw [cond_apply' hE]
    gcongr
    exact (measure_mono inter_subset_right).trans htail
  have hsmall : p⁻¹ * ENNReal.ofReal (Real.exp (-a)) < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hptop, ← ENNReal.ofReal_inv_of_pos hpr,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpr.le)]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).2
    rw [inv_mul_lt_iff₀ hpr]
    simpa only [mul_comm] using hexp
  exact hcompare.trans_lt (hcond.trans_lt hsmall)

end PathLaws.DL
