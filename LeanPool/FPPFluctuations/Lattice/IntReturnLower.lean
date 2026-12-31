/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRSpec
import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Measurable
import LeanPool.FPPFluctuations.Lattice.IntHyperspace.Laws
import LeanPool.FPPFluctuations.Lattice.IntLimitPoint.Chord
import LeanPool.FPPFluctuations.Lattice.IntLocalCaps.Window
import LeanPool.FPPFluctuations.Lattice.IntReturnLower.Candidate
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
The lower tail in the intrinsic return pin box from `paper/lattice/intrinsic.tex:539`.
A bound over finitely many start cells controls the exceptional set, and the support inequality
excludes the resulting compact epigraph hit in the limiting law.
-/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

private theorem int_return_scale_le_envelope (μ : PtNorm 1) {s : ℝ} (hs : 1 ≤ s) (t : ℝ) :
    scaleR μ s t ≤ envelopeB μ (1 / 10) 1 s t := by
  simpa only [scaleRA_one] using scaleRA_le_envelopeB μ (by norm_num : (0 : ℝ) < 1 / 10)
    zero_lt_one hs t

private theorem int_return_scale_tendsto (μ : PtNorm 1) {n : ℕ → ℕ} {t : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1) {K : ℝ} (hK : 0 < K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j)) :
    Tendsto (fun j => scaleR μ (n j) (t j)) atTop atTop := by
  obtain ⟨k, _, hk, _, henv⟩ := envelopeB_bounds μ (ρ := 1 / 10) (by norm_num) (by norm_num)
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlower : ∀ᶠ j in atTop, (k / K) * (n j : ℝ) ^ (1 / 10 : ℝ) ≤ scaleR μ (n j) (t j) := by
    filter_upwards [hcmp, hn.eventually_ge_atTop 1] with j hj hn'
    have h := (henv (t j) ((ht j).trans (by norm_num)) 1 (n j) le_rfl (by exact_mod_cast hn')).1
    rw [one_pow, mul_one] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    exact (h.trans hj).trans_eq (mul_comm _ _)
  exact tendsto_atTop_mono' _ hlower
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnR).const_mul_atTop
      (div_pos hk hK))

private theorem int_return_exists_deficit_level {A b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    (m : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : ℝ, 1 ≤ V ∧ (m : ℝ≥0∞) * ENNReal.ofReal (A * Real.exp (-(b * V ^ θ))) < ε := by
  have hlarge := (tendsto_rpow_atTop hθ).const_mul_atTop hb
  have hreal : Tendsto (fun v : ℝ => A * Real.exp (-(b * v ^ θ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlarge).const_mul A
  have htail : Tendsto (fun v : ℝ => (m : ℝ≥0∞) * ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (a := (m : ℝ≥0∞)) (ENNReal.tendsto_ofReal hreal)
        (Or.inr (ENNReal.natCast_ne_top m))
  obtain ⟨V, hV₁, hV⟩ := ((eventually_ge_atTop (1 : ℝ)).and (htail.eventually_lt_const hε)).exists
  exact ⟨V, hV₁, hV⟩

private theorem int_return_hit_tendsto_zero
    (ν : ℕ → ProbabilityMeasure intEpiSpace) (νlim : ProbabilityMeasure intEpiSpace)
    (hν : Tendsto ν atTop (𝓝 νlim)) {I Y : Set ℝ} (hI : IsCompact I) (hY : IsCompact Y)
    (γ r : ℝ) (hr : 0 < r)
    (hs : ∀ᵐ E ∂(νlim : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    Tendsto (fun j => (ν j : Measure intEpiSpace) {E | intEpiHit E I Y γ (-r)}) atTop (𝓝 0) := by
  let C : Set intEpiSpace := {E | intEpiHit E I Y γ (-r)}
  have hC : IsClosed C := int_isClosed_epiHit hI hY γ (-r)
  have hzero : (νlim : Measure intEpiSpace) C = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hs] with E hE
    rintro ⟨x, _, y, _, hxy⟩
    have hh := hE x y _ hxy
    linarith only [hh, hr]
  have hupper := int_limsup_measure_le_of_cluster ν νlim hν (fun _ => C) hC
    (fun _ E E₀ _ hE hlim => hC.mem_of_tendsto hlim (Eventually.of_forall hE))
  rw [hzero] at hupper
  exact tendsto_of_le_liminf_of_limsup_le bot_le hupper

/-- The probability of a negative pin cost anywhere in the box vanishes, given the
uniform free-cell deficit estimate. -/
theorem int_return_pin_lower_tail_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_cell_deficit :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : Adm F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∀ K H : ℝ, 1 ≤ K → 0 < H → ∃ c A b θ : ℝ, 0 < c ∧ 0 < A ∧ 0 < b ∧ 0 < θ ∧
          ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          ∀ q w : ℝ, ∀ hq : 0 < q, ∀ hw : 0 < w,
          scaleR μ n t ≤ q → q ≤ K * envelopeB μ (1 / 10) 1 n t → envelopeB μ (1 / 10) 1 n t ≤ K * q
          →
          (n : ℝ) * secondDiff μ t (w / n) = q →
          ∀ a i : ℤ, ∀ v : ℝ, 1 ≤ v →
            let p := symmSecant μ t (w / n)
            P {ω | ∃ x y : Vertex 1,
              x.1 = a ∧ 0 ≤ (y.1 - a : ℤ) ∧ (y.1 - a : ℝ) ≤ H * n ∧
              intSpace t w hw a (x.2 0) ∈ Icc (i : ℝ) (i + 1) ∧
              intFreeCost μ t p q hq ω x y <
                c * |intSpace t w hw y.1 (y.2 0) - intSpace t w hw a (x.2 0)| - v} ≤
              ENNReal.ofReal (A * Real.exp (-(b * v ^ θ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (Ldisc : ℕ → {h : ℚ // 0 < h} → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j h, (Ldisc j h : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (intDuration h.val (n j))))
    (hlim : ∀ h, Tendsto (fun j => Ldisc j h) atTop (𝓝 (L h)))
    (h : {h : ℚ // 0 < h}) (γ v₀ lam r : ℝ)
    (hγ : |γ| ≤ 1) (hlam : 0 < lam) (hr : 0 < r)
    (hs : ∀ᵐ E ∂(L h : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    Tendsto (fun j =>
      let N := intDuration h.val (n j)
      let q := scaleR μ (n j) (t j)
      let p := symmSecant μ (t j) (q ^ 2 / n j) + γ / q
      P {ω | ∃ i a : ℤ, (i, a) ∈ intPinBox (n j) N μ (t j) r v₀ ∧
        powPinCost μ N (t j) p lam i a ω < ((-r * q : ℝ) : EReal)})
      atTop (𝓝 0) := by
  classical
  let H := (h.val : ℝ) + 1
  have hh : 0 < (h.val : ℝ) := by exact_mod_cast h.property
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨c, A, b, θ, hc, _, hb, hθ, n₀, hn₀, hcell⟩ :=
    h_int_cell_deficit F hexp hatom P hP μ hμ K H hK hH
  let N j := intDuration h.val (n j)
  let q j := scaleR μ (n j) (t j)
  let w j := q j ^ 2
  have hw (j : ℕ) : 0 < w j := sq_pos_of_pos (hq j)
  let p j := symmSecant μ (t j) (w j / n j)
  let epi j := intNaturalEpi μ (n j) (t j) (hq j) (N j)
  let pin (j : ℕ) : Set (Config 1) :=
    {ω | ∃ i a : ℤ, (i, a) ∈ intPinBox (n j) (N j) μ (t j) r v₀ ∧
      powPinCost μ (N j) (t j) (p j + γ / q j) lam i a ω < ((-r * q j : ℝ) : EReal)}
  change Tendsto (fun j => P (pin j)) atTop (𝓝 0)
  have hqT := int_return_scale_tendsto μ hn ht (zero_lt_one.trans_le hK) hcmp
  have hlamq : ∀ᶠ j in atTop, 2 ≤ lam * q j := (hqT.const_mul_atTop hlam).eventually_ge_atTop 2
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hN₂ : ∀ᶠ j in atTop, 2 ≤ N j := by
    filter_upwards [(hnR.const_mul_atTop hh).eventually_ge_atTop 3] with j hj
    have hlow := (intPoint_duration_bounds hh (n j)).2
    have hNreal : (2 : ℝ) ≤ N j := by linarith only [hj, hlow]
    exact_mod_cast hNreal
  refine tendsto_order.2 ⟨fun ε hε => (not_lt_of_ge bot_le hε).elim, fun ε hε => ?_⟩
  let I : Finset ℤ := Finset.Icc ⌊-r⌋ ⌊r⌋
  obtain ⟨V, hV₁, hsmall⟩ := int_return_exists_deficit_level hb hθ I.card hε
  let δ := (I.card : ℝ≥0∞) * ENNReal.ofReal (A * Real.exp (-(b * V ^ θ)))
  let B (j : ℕ) (k : ℤ) : Set (Config 1) :=
    {ω | ∃ x y : Vertex 1, x.1 = 0 ∧
      0 ≤ (y.1 - 0 : ℤ) ∧ (y.1 - (0 : ℤ) : ℝ) ≤ H * n j ∧
      intSpace (t j) (w j) (hw j) 0 (x.2 0) ∈ Icc (k : ℝ) (k + 1) ∧
      intFreeCost μ (t j) (p j) (q j) (hq j) ω x y <
        c * |intSpace (t j) (w j) (hw j) y.1 (y.2 0) -
          intSpace (t j) (w j) (hw j) 0 (x.2 0)| - V}
  let R := V + 2 * |v₀| + 3 * r
  let C : Set intEpiSpace := {E | intEpiHit E (Icc (-r) r) (Icc (-R) R) γ (-r)}
  have hC : IsClosed C := int_isClosed_epiHit isCompact_Icc isCompact_Icc γ (-r)
  have hpreimage : ∀ j, P (epi j ⁻¹' C) = (Ldisc j h : Measure intEpiSpace) C := by
    intro j
    have hmeas : Measurable (epi j) :=
      int_measurable_gridEpi μ (t j) (p j) (q j) (w j) (hq j) (hw j) 0 (N j)
    rw [hmap j h, Measure.map_apply hmeas hC.measurableSet]
  have hhit : Tendsto (fun j => P (epi j ⁻¹' C)) atTop (𝓝 0) :=
    (int_return_hit_tendsto_zero (fun j => Ldisc j h) (L h) (hlim h)
      isCompact_Icc isCompact_Icc γ r hr hs).congr (fun j => (hpreimage j).symm)
  have hsum : Tendsto (fun j => δ + P (epi j ⁻¹' C)) atTop (𝓝 δ) := by
    simpa only [add_zero] using tendsto_const_nhds.add hhit
  filter_upwards [hsum.eventually_lt_const hsmall, hn.eventually_ge_atTop n₀, hcmp, hN₂, hlamq]
    with j hsumj hnj hcmpj hNj hlamqj
  have hn₁ : 1 ≤ (n j : ℝ) := by exact_mod_cast hn₀.trans hnj
  have henvelope := int_return_scale_le_envelope μ hn₁ (t j)
  have hq_envelope : q j ≤ K * envelopeB μ (1 / 10) 1 (n j) (t j) :=
    henvelope.trans (le_mul_of_one_le_left ((hq j).le.trans henvelope) hK)
  have heq := (scaleR_spec μ (zero_lt_one.trans_le hn₁) (t j)).2
  have hbad : P (⋃ k ∈ I, B j k) ≤ δ := by
    apply intCaps_measure_biUnion_le
    intro k _
    exact hcell (t j) (ht j) (n j) hnj (q j) (w j) (hq j) (hw j)
      le_rfl hq_envelope hcmpj heq 0 k V hV₁
  have hNupper : (N j : ℝ) ≤ H * n j :=
    (intPoint_duration_bounds hh (n j)).1.trans
      (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (Nat.cast_nonneg _))
  have hsub : pin j ⊆ (⋃ k ∈ I, B j k) ∪ epi j ⁻¹' C := by
    rintro ω ⟨i, a, hbox, hpin⟩
    by_cases hbadω : ω ∈ ⋃ k ∈ I, B j k
    · exact Or.inl hbadω
    right
    apply int_return_pin_epi_hit μ (n j) (N j) hNj (t j) r v₀ γ lam V hr hγ (hq j)
      hlamqj i a ω hbox _ hpin
    intro v
    let x := intSpace (t j) (w j) (hw j) 0 i
    have hstart : |(i : ℝ)| ≤ r * w j := hbox.1
    have hx : |x| ≤ r := by
      change |((i : ℝ) - t j * (0 : ℤ)) / w j| ≤ r
      rw [Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos (hw j)]
      exact (div_le_iff₀ (hw j)).2 hstart
    let k : ℤ := ⌊x⌋
    have hk : k ∈ I := Finset.mem_Icc.2
      ⟨Int.floor_mono (abs_le.1 hx).1, Int.floor_mono (abs_le.1 hx).2⟩
    have hxcell : x ∈ Icc (k : ℝ) (k + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    apply le_of_not_gt
    intro hlt
    apply hbadω
    refine mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨hk, ?_⟩⟩
    refine ⟨vtx 0 i, vtx (N j) v, rfl, ?_, ?_, hxcell, ?_⟩
    · simp [vtx]
    · simpa only [vtx, Int.cast_natCast, Int.cast_zero, sub_zero] using hNupper
    · apply hlt.trans_le
      simpa only [zero_sub] using sub_le_sub_right (mul_nonneg hc.le (abs_nonneg _)) V
  calc
    P (pin j) ≤ P (⋃ k ∈ I, B j k) + P (epi j ⁻¹' C) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ δ + P (epi j ⁻¹' C) := add_le_add hbad le_rfl
    _ < ε := hsumj

end FPPLattice
