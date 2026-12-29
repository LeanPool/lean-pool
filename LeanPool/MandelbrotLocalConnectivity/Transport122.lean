/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Transport
public import LeanPool.MandelbrotLocalConnectivity.Moving
public import LeanPool.MandelbrotLocalConnectivity.AreaMap
public import LeanPool.MandelbrotLocalConnectivity.Shrink
public import LeanPool.MandelbrotLocalConnectivity.ArcLength
public import LeanPool.MandelbrotLocalConnectivity.Cusps

/-! # Lemma 12.2 and the marks at `μ_*`, [Jas26b, Sections 12.1 and 12.2]

The two hypotheses `h122` and `hmarks` of `Transport.lemma_12_4`.

| paper | here |
|---|---|
| (12.3) | `eq_12_3`, in the coordinate `s = log b` of the punctured basin |
| Disjoint sets, comparable areas, and the area bound for `𝔻_{a/8}` | `packing`, `inv_deriv_lower` |
| Lower bound on internal modulus | `defect_deep` (with `1/e` and a smaller disk) |
| the crossing of the band | `barrier`, `not_in_disk` |
| Lemma 5.1(a) for the critical orbit | `mark_mem` (with the bound `|μ|`) |
| Lemma 12.2 | `lemma_12_2_at`, `lemma_12_2_sat`, with `C₂₀ = C_E + 28` |
| "every mark has distance at least `εₛ^C s` from the vertex" | `marks_dist`, `hmarks_of` |

No hypothesis is assumed besides the data: the scale of Lemma 7.3(c) (proved in `MLC/Moving.lean`
from ACCEPTED facts for a `Sat`), and the coordinates `AMap.Coords`
of Lemma 5.1(a) (proved in `MLC/AreaMap.lean` from the ACCEPTED `BasinFact`).

Differences from the paper. The paper integrates densities; here the inclusion of the punctured
basin is lifted once and for all to a holomorphic map `U` of the
half-plane `Re s < 0`, and (12.3) is `k |U'(s)|² |Re s|² ≤ C (1 - |U(s)|)`. The hyperbolic area is
replaced by a packing estimate. The band is crossed from `∂𝔻_a` to
`∂𝔻_{a/4}`. The internal modulus of `z_j` is bounded by `|μ|` instead of `|μ|/(1 + √(1 - |μ|²))`,
which changes the logarithm in (12.2) by a bounded factor. -/

@[expose] public section

section PartA

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport

/-! ## 1. Packing in the disk -/

lemma lint_aux {R : ℝ} (h0 : 0 < R) (hR1 : R < 1) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal (1 / (1 - t) ^ 2) = ENNReal.ofReal (1 / (1 - R) - 1) :=
  by
  have hderiv : ∀ t ∈ uIcc 0 R, HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (1 / (1 - t) ^ 2) t :=
    fun t ht => by
    rw [uIcc_of_le h0.le] at ht
    have h1 : (1 - t) ≠ 0 := by linarith [ht.2]
    have h2 := ((hasDerivAt_id' t).const_sub 1).inv h1
    rw [neg_neg] at h2
    exact h2
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 - t) ^ 2) (Icc 0 R) :=
    by
    intro t ht
    have h1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h2 : ContinuousAt (fun t : ℝ => (1 - t) ^ 2) t := by fun_prop
    exact
      (ContinuousAt.div (continuousAt_const (y := (1 : ℝ))) h2
          (pow_ne_zero 2 h1)).continuousWithinAt
  have hii : IntervalIntegrable (fun t : ℝ => 1 / (1 - t) ^ 2) volume 0 R :=
    by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le h0.le]
  have hi : ∫ t in (0 : ℝ)..R, 1 / (1 - t) ^ 2 = (1 - R)⁻¹ - (1 - 0)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (1 - t)⁻¹) (f' :=
      fun t : ℝ => 1 / (1 - t) ^ 2) hderiv hii
  rw [←
    ofReal_integral_eq_lintegral_ofReal
      ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun t => by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h0.le, hi]
  simp

/-- The hyperbolic area of `|u| < R` is at most `C / (1 - R)`. -/
lemma lintegral_disk_le {R : ℝ} (hR1 : R < 1) :
    ∫⁻ u in ball (0 : ℂ) R, ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2) ≤
      ENNReal.ofReal (2 * π / (1 - R)) :=
  by
  rcases le_or_gt R 0 with h0 | h0
  · rw [ball_eq_empty.2 h0]; simp
  have hpol :=
    Complex.lintegral_comp_polarCoord_symm
      ((ball (0 : ℂ) R).indicator fun u => ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2))
  rw [lintegral_indicator measurableSet_ball] at hpol
  rw [← hpol, polarCoord_target]
  have hle :
    ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      ENNReal.ofReal p.1 •
          (ball (0 : ℂ) R).indicator (fun u => ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2))
            (Complex.polarCoord.symm p) ≤
        (Ioo (0 : ℝ) R ×ˢ Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal (1 / (1 - p.1) ^ 2)) p :=
    fun p hp => by
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases h : p.1 < R
    · have hm : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := ⟨⟨hp1, h⟩, hp.2⟩
      rw [indicator_of_mem (by rw [mem_ball_zero_iff, hn]; exact h), indicator_of_mem hm,
        hn, smul_eq_mul]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (by linarith))
    · rw [indicator_of_notMem (by rw [mem_ball_zero_iff, hn]; exact h)]; simp
  refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hle).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), sub_neg_eq_add, ← two_mul, lint_aux h0 hR1, ←
    ENNReal.ofReal_mul (by rw [sub_nonneg, le_div_iff₀ (by linarith)]; linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 < 1 - R := by linarith
  have h4 : 2 * π / (1 - R) = 1 / (1 - R) * (2 * π) := by ring
  rw [h4]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/--
**Packing**: `m` disjoint univalent images in `|u| < R` whose hyperbolic size is at least `d`.
-/
theorem packing {R K d : ℝ} (hR1 : R < 1) (hK : 0 < K) (hd : 0 ≤ d) {m : ℕ}
    {g : Fin m → ℂ → ℂ} (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (hi : ∀ j, InjOn (g j) (ball 0 1)) (hR : ∀ j, MapsTo (g j) (ball 0 1) (ball 0 R))
    (hdis : ∀ i j, i ≠ j → Disjoint (g i '' ball 0 1) (g j '' ball 0 1))
    (hcmp : ∀ j, ∀ u ∈ ball (0 : ℂ) 1, 1 - ‖g j u‖ ≤ K * (1 - ‖g j 0‖))
    (hder : ∀ j, d * (1 - ‖g j 0‖) ≤ ‖deriv (g j) 0‖) : m * (d ^ 2 / K ^ 2) ≤ 2 / (1 - R) :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hO : ∀ j, MeasurableSet (g j '' ball 0 1) := fun j =>
    (Unif.mk (hg j) (hi j) rfl rfl).measurable
  have h1 :
    ∀ j,
      ENNReal.ofReal (π * (d ^ 2 / K ^ 2)) ≤
        ∫⁻ u in g j '' ball 0 1, ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2) :=
    fun j =>
    by
    have hw : 0 < 1 - ‖g j 0‖ := by have := mem_ball_zero_iff.1 (hR j h0); linarith
    have a1 := (Unif.mk (hg j) (hi j) rfl rfl : Unif (g j) (g j '' ball 0 1) (g j 0)).area
    calc
      ENNReal.ofReal (π * (d ^ 2 / K ^ 2)) ≤
          ENNReal.ofReal (1 / (K * (1 - ‖g j 0‖)) ^ 2) *
            ENNReal.ofReal (π * ‖deriv (g j) 0‖ ^ 2) :=
        by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : (d * (1 - ‖g j 0‖)) ^ 2 ≤ ‖deriv (g j) 0‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hder j) 2
        calc
          π * (d ^ 2 / K ^ 2) =
              1 / (K * (1 - ‖g j 0‖)) ^ 2 * (π * (d * (1 - ‖g j 0‖)) ^ 2) :=
            by field_simp
          _ ≤ _ := by gcongr
      _ ≤ ENNReal.ofReal (1 / (K * (1 - ‖g j 0‖)) ^ 2) * volume (g j '' ball 0 1) := by
        gcongr
      _ = ∫⁻ _ in g j '' ball 0 1, ENNReal.ofReal (1 / (K * (1 - ‖g j 0‖)) ^ 2) := by
        rw [setLIntegral_const]
      _ ≤ _ := by
        refine setLIntegral_mono' (hO j) ?_
        rintro _ ⟨u, hu, rfl⟩
        have h2 := hcmp j u hu
        have h3 : 0 < 1 - ‖g j u‖ := by have := mem_ball_zero_iff.1 (hR j hu); linarith
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
  have h2 :
    ∑ j, ∫⁻ u in g j '' ball 0 1, ENNReal.ofReal (1 / (1 - ‖u‖) ^ 2) ≤
      ENNReal.ofReal (2 * π / (1 - R)) :=
    by
    rw [← tsum_fintype (L := .unconditional _), ←
      lintegral_iUnion hO (fun i j hij => hdis i j hij)]
    exact
      (lintegral_mono_set (iUnion_subset fun j => (hR j).image_subset)).trans
        (lintegral_disk_le hR1)
  have h3 := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j).trans h2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ←
    ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff
      (by
        have : 0 < 1 - R := by linarith
        positivity)] at h3
  have h4 : π * (m * (d ^ 2 / K ^ 2)) ≤ π * (2 / (1 - R)) := by
    calc
      _ = m * (π * (d ^ 2 / K ^ 2)) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 Real.pi_pos

end MLC.Transport

end PartA

section PartB

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.Moving (InvLift Conf)

/-! ## 2. The complementary inverse lifts -/

/--
"`I_{j n₋}` has hyperbolic derivative bounded below, since `I_{(k-j) n₋} ∘ I_{j n₋} = I`" (proof
of (12.3)).
-/
theorem inv_deriv_lower {k nm : ℕ} {c : ℂ} {W : Set ℂ} {a : ℤ → ℂ} {ϖ : ℤ → ℂ → ℂ} {ε : ℝ}
    (T : Conf k nm c W a ϖ ε) (hN : Conf.Near k nm c ϖ ε) {i : ℤ} {j : ℕ} (hj : j ≤ k)
    {J : ℂ → ℂ} (hJ : InvLift c (ϖ i) (ϖ i) (j * nm) (1 - ε) J) {u : ℂ}
    (hu : 16 * ε ≤ 1 - ‖u‖) :
    1 - ‖J u‖ ≤ 8 * (1 - ‖u‖) * ‖deriv J u‖ ∧
      14 * ε ≤ 1 - ‖J u‖ ∧ 7 / 8 * (1 - ‖u‖) ≤ 1 - ‖J u‖ :=
  by
  have hε := T.ε_pos; have hε' := T.ε_le
  have hu0 := norm_nonneg u
  obtain ⟨I, hI, hId⟩ := hN i
  have hjn : (k - j) * nm ≤ k * nm := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  obtain ⟨G, hG⟩ := T.exists_inv i hjn
  rw [T.π_congr (i := i) (j := i - ((k - j) * nm : ℕ))
      ⟨-((k - j : ℕ) : ℤ), by push_cast; ring⟩] at hG
  have hle : ∀ v ∈ ball (0 : ℂ) (1 - 8 * ε), ‖J v‖ < 1 - ε := fun v hv =>
    by
    have hv' := mem_ball_zero_iff.1 hv
    have h1 := T.inv_le hJ (u := v) (mem_ball_zero_iff.2 (by linarith))
    have h2 : (1 + 2 * ε) * ‖v‖ ≤ ‖v‖ + 2 * ε := by nlinarith [norm_nonneg v]
    linarith
  have hsub : ball (0 : ℂ) (1 - 8 * ε) ⊆ ball 0 (1 - ε) := ball_subset_ball (by linarith)
  have hub : u ∈ ball (0 : ℂ) (1 - 8 * ε) := mem_ball_zero_iff.2 (by linarith)
  have hJu := T.inv_le hJ (hsub hub)
  have hJu2 : ‖J u‖ ≤ ‖u‖ + 2 * ε := hJu.trans (by nlinarith)
  have hcomp :=
    Conf.comp (hJ.mono (ρ' := 1 - 8 * ε) (by linarith)) hG fun v hv =>
      mem_ball_zero_iff.2 (hle v hv)
  have hsum : j * nm + (k - j) * nm = k * nm := by rw [← add_mul]; congr 1; omega
  rw [hsum] at hcomp
  have heq :=
    T.inv_uniq le_rfl (by linarith) hcomp
      (hI.mono (ρ' := 1 - 8 * ε) (by linarith))
        -- the derivative of `I`
  have hx : 0 < 1 - ‖u‖ - ε := by linarith
  have hball : ball u (1 - ‖u‖ - ε) ⊆ ball 0 (1 - ε) := fun v hv =>
    by
    rw [mem_ball, dist_eq_norm] at hv
    have := norm_sub_norm_le v u
    exact mem_ball_zero_iff.2 (by linarith)
  have hdI : ‖deriv (fun v => I v - v) u‖ ≤ 2 * ε / (1 - ‖u‖ - ε) :=
    Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 2 * ε)
      ((hI.diff.mono hball).sub differentiableOn_id)
      (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := norm_sub_le (I v - v) (I u - u)
        have h2 := hId v (hball hv); have h3 := hId u (hsub hub)
        linarith)
      hx
  have hIa : HasDerivAt I (deriv I u) u :=
    (hI.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hub))).hasDerivAt
  have hI2 : 1 / 2 ≤ ‖deriv I u‖ :=
    by
    have e1 : HasDerivAt (fun v => I v - v) (deriv I u - 1) u := hIa.sub (hasDerivAt_id' u)
    rw [e1.deriv] at hdI
    have h1 : 2 * ε / (1 - ‖u‖ - ε) ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
    have h2 := norm_sub_norm_le (1 : ℂ) (deriv I u)
    rw [norm_one, norm_sub_rev] at h2;
    linarith
      -- the chain rule
  have hJa : HasDerivAt J (deriv J u) u :=
    (hJ.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hub))).hasDerivAt
  have hw : J u ∈ ball (0 : ℂ) (1 - ε) := mem_ball_zero_iff.2 (hle u hub)
  have hGa : HasDerivAt G (deriv G (J u)) (J u) :=
    (hG.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hch : deriv I u = deriv G (J u) * deriv J u :=
    hIa.unique
      ((hGa.comp u hJa).congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hub] with v hv using (heq hv).symm))
        -- Schwarz-Pick for `G`
  have hR : 0 < 1 - ε := by linarith
  have hR0 : ((1 - ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hw1 : ‖J u / ((1 - ε : ℝ) : ℂ)‖ = ‖J u‖ / (1 - ε) := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hR.le]
  have hw2 : ‖J u‖ / (1 - ε) < 1 := by rw [div_lt_one hR]; exact hle u hub
  have hsc : ∀ z ∈ ball (0 : ℂ) 1, ((1 - ε : ℝ) : ℂ) * z ∈ ball (0 : ℂ) (1 - ε) :=
    fun z hz =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    have := mem_ball_zero_iff.1 hz; nlinarith
  have hpk :=
    MLC.Arc.pick_deriv (f := fun z => G (((1 - ε : ℝ) : ℂ) * z))
      (hG.diff.comp (by fun_prop) hsc)
      (fun z hz => (mem_ball_zero_iff.1 (hG.maps (hsc z (mem_ball_zero_iff.2 hz)))).le)
      (u := J u / ((1 - ε : ℝ) : ℂ)) (by rw [hw1]; exact hw2)
  have hd1 :
    HasDerivAt (fun z => G (((1 - ε : ℝ) : ℂ) * z)) (deriv G (J u) * ((1 - ε : ℝ) : ℂ))
      (J u / ((1 - ε : ℝ) : ℂ)) :=
    by
    have h1 :
      HasDerivAt (fun z : ℂ => ((1 - ε : ℝ) : ℂ) * z) ((1 - ε : ℝ) : ℂ)
        (J u / ((1 - ε : ℝ) : ℂ)) :=
      by simpa using (hasDerivAt_id' (J u / ((1 - ε : ℝ) : ℂ))).const_mul ((1 - ε : ℝ) : ℂ)
    refine HasDerivAt.comp (h₂ := G) _ ?_ h1
    rwa [mul_div_cancel₀ _ hR0]
  rw [hd1.deriv, hw1] at hpk
  simp only [mul_div_cancel₀ _ hR0] at hpk
  rw [show G (J u) = I u from heq hub, norm_mul, norm_real,
    Real.norm_of_nonneg hR.le] at hpk
  have hIu : 1 - ‖I u‖ ^ 2 ≤ 17 / 8 * (1 - ‖u‖) :=
    by
    have h1 := hId u (hsub hub)
    have h2 := norm_sub_norm_le u (I u)
    rw [norm_sub_rev] at h2
    have h3 := mem_ball_zero_iff.1 (hI.maps (hsub hub))
    nlinarith [norm_nonneg (I u)]
  have hq0 : 0 ≤ ‖J u‖ / (1 - ε) := by positivity
  have h4 : ‖deriv G (J u)‖ * (1 - ε - ‖J u‖) ≤ 17 / 8 * (1 - ‖u‖) :=
    by
    refine le_trans ?_ (hpk.trans hIu)
    have h5 : 1 - ε - ‖J u‖ = (1 - ε) * (1 - ‖J u‖ / (1 - ε)) := by field_simp
    rw [h5, mul_assoc]
    have h6 : 1 - ‖J u‖ / (1 - ε) ≤ 1 - (‖J u‖ / (1 - ε)) ^ 2 := by nlinarith
    gcongr
  have h7 : 1 / 2 ≤ ‖deriv G (J u)‖ * ‖deriv J u‖ := by rw [← norm_mul, ← hch]; exact hI2
  refine ⟨?_, by linarith, by linarith⟩
  have h8 : 0 ≤ 1 - ε - ‖J u‖ := by linarith
  have h9 := mul_le_mul_of_nonneg_right h7 h8
  have h10 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (deriv J u))
  nlinarith

end MLC.Transport

end PartB

section PartC

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.Moving (InvLift Conf)

/-! ## 3. (12.3) -/

/-- near `0` the defects of a self-map of the disk are comparable -/
lemma defect_cmp {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hm : MapsTo h (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    1 - ‖h z‖ ≤ 5 / 2 * (1 - ‖h 0‖) ∧ 1 - ‖h 0‖ ≤ 5 / 2 * (1 - ‖h z‖) :=
  by
  have hm' : ∀ z : ℂ, ‖z‖ < 1 → ‖h z‖ < 1 := fun z hz =>
    mem_ball_zero_iff.1 (hm (mem_ball_zero_iff.2 hz))
  have hz1 : ‖z‖ < 1 := by linarith
  have h0 := norm_nonneg z
  have h1 := MLC.Pick.pick hd hm' hz1 (v := 0) (by simp)
  simp only [norm_zero, sub_zero] at h1
  have p1 := MLC.Pick.pos (hm' z hz1); have p2 := MLC.Pick.pos (hm' 0 (by simp))
  set X := (1 - ‖h z‖ ^ 2) * (1 - ‖h 0‖ ^ 2)
  have hX : 0 < X := mul_pos p1 p2
  have h2 : ‖h z - h 0‖ ^ 2 ≤ 1 / 8 * X :=
    by
    have h3 : ‖z‖ ^ 2 ≤ 1 / 9 := by nlinarith
    have h4 : ‖h z - h 0‖ ^ 2 * (8 / 9) ≤ ‖h z - h 0‖ ^ 2 * ((1 - ‖z‖ ^ 2) * (1 - 0 ^ 2)) :=
      by gcongr; linarith
    have h5 : ‖z‖ ^ 2 * X ≤ 1 / 9 * X := by gcongr
    linarith
  constructor
  · have := MLC.Pick.defect_le (hm' z hz1) (hm' 0 (by simp)) (T := 1 / 8) (by norm_num) h2
    linarith
  · have :=
      MLC.Pick.defect_le (hm' 0 (by simp)) (hm' z hz1) (T := 1 / 8) (by norm_num)
        (by rw [norm_sub_rev, mul_comm (1 - ‖h 0‖ ^ 2)]; exact h2)
    linarith

/-- the left half-plane, the universal cover `s ↦ e^s` of the punctured disk -/
def Lh : Set ℂ := {s | s.re < 0}

lemma isOpen_Lh : IsOpen Lh := isOpen_lt continuous_re continuous_const

lemma exp_mem {s : ℂ} (hs : s ∈ Lh) : exp s ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_exp]; exact Real.exp_lt_one_iff.2 hs

/-- `s + σ z`, `σ = |Re s|`, `|z| < 1`, is in the half-plane -/
lemma add_mem_Lh {s z : ℂ} (hs : s ∈ Lh) (hz : z ∈ ball (0 : ℂ) 1) :
    s + ((-s.re : ℝ) : ℂ) * z ∈ Lh :=
  by
  have h1 : s.re < 0 := hs
  have h2 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  have h3 := (abs_lt.1 h2).2
  change (s + ((-s.re : ℝ) : ℂ) * z).re < 0
  rw [add_re, re_ofReal_mul]; nlinarith

/--
What the area argument of Lemma 12.2 uses about one basin `D = Φ(𝔻)` and one vertex: `U` is the
lift of `s ↦ Φ(e^s)` to the based disk `ϖ`.
-/
structure BasinLift (k nm : ℕ) (c : ℂ) (ϖ : ℂ → ℂ) (Φ U : ℂ → ℂ) : Prop where
  inj : InjOn Φ (ball 0 1)
  diff : DifferentiableOn ℂ U Lh
  maps : MapsTo U Lh (ball 0 1)
  eq : ∀ s ∈ Lh, ϖ (U s) = Φ (exp s)
  /-- the first return to `D` is after `n = k n₋` steps -/
  dyn :
    ∀ b ∈ ball (0 : ℂ) 1,
      ∀ b' ∈ ball (0 : ℂ) 1, ∀ t, 0 < t → t < k → (f c)^[t * nm] (Φ b) ≠ Φ b'

/-- **[Jas26b, (12.3)]**, in the coordinate `s = log b` of the punctured basin: `|U'(s)|² |Re s|²
≤ C (1 - |U(s)|) / k`. In terms of densities this is
`ϱ_X ≤ C (k (1 - |U|))^{-1/2} ϱ_{D_i}`, and `k (1 - |U|) ≥ a / 2` on `𝔻_{a/2}`. -/
theorem eq_12_3 {k nm : ℕ} {c : ℂ} {W : Set ℂ} {a : ℤ → ℂ} {ϖ : ℤ → ℂ → ℂ} {ε : ℝ}
    (T : Conf k nm c W a ϖ ε)
    (hN : Conf.Near k nm c ϖ ε) {i : ℤ} (hinj : InjOn (ϖ i) (ball 0 (1 - ε))) {Φ U : ℂ → ℂ}
        (B : BasinLift k nm c (ϖ i) Φ U)
    {s : ℂ} (hs : s ∈ Lh) (hs1 : -1 ≤ s.re) (hx : 64 * ε ≤ 1 - ‖U s‖) :
    k * (‖deriv U s‖ * (-s.re)) ^ 2 ≤ 200000 * (1 - ‖U s‖) := by
  have hε := T.ε_pos; have hε' := T.ε_le
  have hs0 : s.re < 0 := hs
  set σ : ℝ := -s.re with hσ
  have hσ0 : 0 < σ := by linarith
  set x : ℝ := 1 - ‖U s‖ with hxd
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by rw [hxd]; linarith [norm_nonneg (U s)]
  have hexJ : ∀ j : Fin k, ∃ J, InvLift c (ϖ i) (ϖ i) (j * nm) (1 - ε) J := fun j => by
    obtain ⟨J, hJ⟩ := T.exists_inv i (Nat.mul_le_mul_right nm j.isLt.le)
    exact ⟨J, by rwa [T.π_congr (i := i) (j := i - ((j : ℕ) * nm : ℕ)) ⟨-((j : ℕ) : ℤ),
        by push_cast; ring⟩] at hJ⟩
  choose J hJ using hexJ
  -- the lift on a disk about `s`
  set h : ℂ → ℂ := fun z => U (s + (σ : ℂ) * z) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := B.diff.comp (by fun_prop) fun z hz => add_mem_Lh
      hs hz
  have hhm : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => B.maps (add_mem_Lh hs hz)
  have hh0 : h 0 = U s := by simp [hh]
  have hcm : ∀ z : ℂ, ‖z‖ ≤ 1 / 3 → 16 * ε ≤ 1 - ‖h z‖ ∧ 2 / 5 * x ≤ 1 - ‖h z‖ := fun z hz => by
    have h1 := (defect_cmp hhd hhm hz).2
    rw [hh0] at h1
    constructor <;> linarith
  have hhb : ∀ z : ℂ, ‖z‖ ≤ 1 / 3 → h z ∈ ball (0 : ℂ) (1 - ε) := fun z hz => mem_ball_zero_iff.2
      (by linarith [(hcm z hz).1])
  have h3 : ∀ z ∈ ball (0 : ℂ) 1, ‖z / 3‖ ≤ 1 / 3 := fun z hz => by
    rw [norm_div]; have := mem_ball_zero_iff.1 hz; norm_num; linarith
  have h9 : ∀ z ∈ ball (0 : ℂ) 1, z / 3 ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 (by
      linarith [h3 z hz])
  -- the images
  set G : Fin k → ℂ → ℂ := fun j z => J j (h (z / 3)) with hG
  have hGd : ∀ j, DifferentiableOn ℂ (G j) (ball 0 1) := fun j =>
    (hJ j).diff.comp (hhd.comp (by fun_prop) h9) fun z hz => hhb _ (h3 z hz)
  have hGm : ∀ j, MapsTo (G j) (ball 0 1) (ball 0 1) := fun j z hz => (hJ j).maps (hhb _ (h3 z hz))
  have hlow := fun (j : Fin k) (z : ℂ) (hz : ‖z‖ ≤ 1 / 3) => inv_deriv_lower T hN j.isLt.le (hJ j)
      (hcm z hz).1
  have key := packing (R := 1 - 1 / 3 * x) (K := 5 / 2) (d := ‖deriv U s‖ * σ / (72 * x)) (m := k)
      (g := fun j z => G j (z / 3))
    (by linarith) (by norm_num) (by positivity) (fun j => (hGd j).comp (by fun_prop) h9)
        ?_ ?_ ?_ ?_ ?_
  · have e1 : (k : ℝ) * ((‖deriv U s‖ * σ / (72 * x)) ^ 2 / (5 / 2) ^ 2) = k * (‖deriv U s‖ * σ)
      ^ 2 / (32400 * x ^ 2) := by field_simp; norm_num; ring
    have e2 : 2 / (1 - (1 - 1 / 3 * x)) = 6 / x := by
      rw [div_eq_div_iff (by linarith) hx0.ne']; ring
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)] at key
    have e3 : k * (‖deriv U s‖ * σ) ^ 2 ≤ 6 * (32400 * x) := by
      refine le_of_mul_le_mul_right ?_ hx0
      calc _ ≤ _ := key
        _ = _ := by ring
    linarith
  · -- univalent
    intro j z hz w hw hzw
    have hz3 := h3 _ (h9 z hz); have hw3 := h3 _ (h9 w hw)
    have h1 : h (z / 3 / 3) = h (w / 3 / 3) := by
      have h2 := congrArg (fun u => (f c)^[j * nm] (ϖ i u)) hzw
      simp only [hG] at h2
      rw [(hJ j).eq _ (hhb _ hz3), (hJ j).eq _ (hhb _ hw3)] at h2
      exact hinj (hhb _ hz3) (hhb _ hw3) h2
    have m1 := add_mem_Lh hs (h9 _ (h9 z hz)); have m2 := add_mem_Lh hs (h9 _ (h9 w hw))
    have h2 := congrArg (ϖ i) h1
    simp only [hh] at h2
    rw [B.eq _ m1, B.eq _ m2] at h2
    have h4 := B.inj (exp_mem m1) (exp_mem m2) h2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h4
    have h5 : (σ : ℂ) * ((z - w) / 9) = n * (2 * π * I) := by linear_combination hn
    have h6 : ‖z - w‖ < 2 := by
      have := norm_sub_le z w; have := mem_ball_zero_iff.1 hz; have := mem_ball_zero_iff.1 hw;
          linarith
    have h7 := congrArg norm h5
    rw [norm_mul, norm_real, Real.norm_of_nonneg hσ0.le, norm_div, norm_mul, norm_mul, norm_mul,
        norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      norm_intCast] at h7
    norm_num at h7
    have h8 : |(n : ℝ)| < 1 := by
      have : σ ≤ 1 := by linarith
      have h10 : σ * (‖z - w‖ / 9) ≤ 2 / 9 := by
        calc σ * (‖z - w‖ / 9) ≤ 1 * (2 / 9) := by gcongr
          _ = _ := by ring
      by_contra! hc
      nlinarith [Real.pi_gt_three]
    have h9' : n = 0 := by
      rw [← Int.cast_abs] at h8
      have : |n| < 1 := by exact_mod_cast h8
      exact Int.abs_lt_one_iff.1 this
    rw [h9', Int.cast_zero, zero_mul] at h5
    have h10 := (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hσ0.ne')
    exact sub_eq_zero.1 ((div_eq_zero_iff.1 h10).resolve_right (by norm_num))
  · intro j z hz
    have h1 := (hlow j _ (h3 _ (h9 z hz))).2.2
    have h2 := (hcm _ (h3 _ (h9 z hz))).2
    rw [mem_ball_zero_iff]; change ‖J j (h (z / 3 / 3))‖ < _; linarith
  · -- disjoint
    have hd : ∀ j j' : Fin k, j < j' → ∀ z ∈ ball (0 : ℂ) 1, ∀ w ∈ ball (0 : ℂ) 1, G j (z / 3)
        ≠ G j' (w / 3) := by
      intro j j' hjj z hz w hw e
      have hz3 := h3 _ (h9 z hz); have hw3 := h3 _ (h9 w hw)
      have m1 := add_mem_Lh hs (h9 _ (h9 z hz)); have m2 := add_mem_Lh hs (h9 _ (h9 w hw))
      have e1 := (hJ j).eq _ (hhb _ hz3)
      have e2 := (hJ j').eq _ (hhb _ hw3)
      rw [show ϖ i (h (z / 3 / 3)) = Φ (exp _) from B.eq _ m1] at e1
      rw [show ϖ i (h (w / 3 / 3)) = Φ (exp _) from B.eq _ m2] at e2
      have hlt : (j : ℕ) < j' := hjj
      refine B.dyn _ (exp_mem m1) _ (exp_mem m2) (j' - j) (by omega) (by omega) ?_
      rw [← e1, ← Function.iterate_add_apply, ← add_mul, Nat.sub_add_cancel hlt.le, ← e2]
      exact congrArg (fun u => (f c)^[j' * nm] (ϖ i u)) e
    intro j j' hjj
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rcases lt_or_gt_of_ne hjj with h1 | h1
    · exact hd j j' h1 z hz w hw e.symm
    · exact hd j' j h1 w hw z hz e
  · intro j z hz
    have := (defect_cmp (hGd j) (hGm j) (h3 z hz)).1
    simpa using this
  · -- the derivative at `0`
    intro j
    have hl := (hlow j 0 (by simp)).1
    rw [hh0] at hl
    have hUs : U s ∈ ball (0 : ℂ) (1 - ε) := by have := hhb 0 (by simp); rwa [hh0] at this
    have d1 : HasDerivAt (fun z : ℂ => s + (σ : ℂ) * (z / 3 / 3)) ((σ : ℂ) * (1 / 3 / 3)) 0 :=
      ((((hasDerivAt_id' (0 : ℂ)).div_const 3).div_const 3).const_mul (σ : ℂ)).const_add s
    have e0 : s + (σ : ℂ) * ((0 : ℂ) / 3 / 3) = s := by simp
    have d2 : HasDerivAt U (deriv U s) (s + (σ : ℂ) * ((0 : ℂ) / 3 / 3)) := by
      rw [e0]; exact (B.diff.differentiableAt (isOpen_Lh.mem_nhds hs)).hasDerivAt
    have d3 : HasDerivAt (J j) (deriv (J j) (U s)) (U (s + (σ : ℂ) * ((0 : ℂ) / 3 / 3))) := by
      rw [e0]; exact ((hJ j).diff.differentiableAt (isOpen_ball.mem_nhds hUs)).hasDerivAt
    have d4 : HasDerivAt (fun z : ℂ => G j (z / 3)) (deriv (J j) (U s) * (deriv U s * ((σ : ℂ)
        * (1 / 3 / 3)))) 0 :=
      HasDerivAt.comp (h₂ := J j) (0 : ℂ) d3 (HasDerivAt.comp (h₂ := U) (0 : ℂ) d2 d1)
    rw [d4.deriv, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hσ0.le]
    have e4 : G j (0 / 3) = J j (U s) := by simp only [hG, zero_div]; rw [hh0]
    have e5 : ‖(1 / 3 / 3 : ℂ)‖ = 1 / 9 := by norm_num
    rw [e4, e5]
    calc ‖deriv U s‖ * σ / (72 * x) * (1 - ‖J j (U s)‖) ≤ ‖deriv U s‖ * σ / (72 * x)
        * (8 * x * ‖deriv (J j) (U s)‖) := by gcongr
      _ = _ := by field_simp; ring

end MLC.Transport

end PartC

section PartD

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.Moving (InvLift Conf Based mem_D)

/-! ## 4. No point of `π(𝔻_{a/2})` has small internal modulus -/

/--
The loop about the center of a basin does not lift to a closed curve: otherwise the covering would
extend over the point of `W`.
-/
lemma no_closed_lift {W : Set ℂ} {α : ℂ} {ϖ : ℂ → ℂ} (B : Based Wᶜ α ϖ) {Φ U : ℂ → ℂ}
    (hΦc : ContinuousOn Φ (ball 0 1)) (hΦ0 : Φ 0 ∈ W) (hUd : DifferentiableOn ℂ U Lh)
    (hUm : MapsTo U Lh (ball 0 1)) (hUe : ∀ s ∈ Lh, ϖ (U s) = Φ (exp s)) {s₀ : ℂ}
    (hs₀ : s₀ ∈ Lh) : U (s₀ + 2 * π * I) ≠ U s₀ :=
  by
  intro hcon
  have hPc : Convex ℝ Lh := convex_halfSpace_re_lt _
  have hPper : ∀ z ∈ Lh, z + 2 * π * I ∈ Lh := fun z hz =>
    by
    change (z + 2 * π * I).re < 0
    have : (z + 2 * π * I).re = z.re := by simp
    rw [this]; exact hz
  have hper : ∀ z ∈ Lh, U (z + 2 * π * I) = U z :=
    B.lift_uniq hPc.isPreconnected (hUd.continuousOn.comp (by fun_prop) hPper)
      hUd.continuousOn (fun z hz => hUm (hPper z hz))
      (fun z hz => by rw [hUe _ (hPper _ hz), hUe _ hz, exp_add, exp_two_pi_mul_I, mul_one])
      hs₀ hcon
  have hperN :
    ∀ (n : ℕ), ∀ z ∈ Lh, U (z + n * (2 * π * I)) = U z ∧ z + n * (2 * π * I) ∈ Lh :=
    fun n => by
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      obtain ⟨a1, a2⟩ := ih z hz
      have e1 : z + (n + 1 : ℕ) * (2 * π * I) = z + n * (2 * π * I) + 2 * π * I := by
        push_cast; ring
      rw [e1, hper _ a2, a1]; exact ⟨rfl, hPper _ a2⟩
  have hexpeq : ∀ z ∈ Lh, ∀ z' ∈ Lh, exp z = exp z' → U z = U z' := fun z hz z' hz' h =>
    by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [hn]; push_cast; exact (hperN m z' hz').1
    · have : z' = z + m * (2 * π * I) := by rw [hn]; push_cast; ring
      rw [this]; exact ((hperN m z hz).1).symm
  have hlogP : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, log y ∈ Lh := fun y hy =>
    by
    change (log y).re < 0
    rw [log_re]
    exact Real.log_neg (norm_pos_iff.2 hy.2) (mem_ball_zero_iff.1 hy.1)
  set Ψ : ℂ → ℂ := fun y => U (log y) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 1 \ {0}) := fun y hy =>
    by
    have hy0 : y ≠ 0 := hy.2
    set Lg : ℂ → ℂ := fun x => log (x / y) + log y with hLg
    have hLy : Lg y = log y := by simp [hLg, div_self hy0]
    have hLd : DifferentiableAt ℂ Lg y :=
      by
      refine DifferentiableAt.add_const _ (DifferentiableAt.clog (by fun_prop) ?_)
      rw [div_self hy0]; exact one_mem_slitPlane
    have hΦy : DifferentiableAt ℂ U (Lg y) := by
      rw [hLy]
      exact hUd.differentiableAt (isOpen_Lh.mem_nhds (hlogP y hy))
    refine
      DifferentiableAt.differentiableWithinAt ((hΦy.comp y hLd).congr_of_eventuallyEq ?_)
    have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
    have hlogEvent : ∀ᶠ x in 𝓝 y, Lg x ∈ Lh :=
      hLd.continuousAt.preimage_mem_nhds (by rw [hLy]; exact isOpen_Lh.mem_nhds (hlogP y hy))
    filter_upwards [hopen.mem_nhds hy, hlogEvent] with x hx hx'
    refine hexpeq _ (hlogP x hx) _ hx' ?_
    rw [exp_log hx.2, hLg, exp_add, exp_log hy0, exp_log (div_ne_zero hx.2 hy0),
      div_mul_cancel₀ _ hy0]
  have hΨD : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, Ψ y ∈ ball (0 : ℂ) 1 := fun y hy =>
    hUm (hlogP y hy)
  have hΨπ : ∀ y ∈ ball (0 : ℂ) 1 \ {0}, ϖ (Ψ y) = Φ y := fun y hy => by
    simp only [hΨ]
    rw [hUe _ (hlogP y hy), exp_log hy.2]
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hrem :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) one_pos) hΨd
      ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (mem_D.1 (hΨD y hy)).le⟩
  set Ψ' := Function.update Ψ 0 (limUnder (𝓝[≠] 0) Ψ) with hΨ'
  have hΨ'ne : ∀ y, y ≠ 0 → Ψ' y = Ψ y := fun y hy => Function.update_of_ne hy _ _
  have hcw : ContinuousAt Ψ' 0 := hrem.continuousOn.continuousAt (isOpen_ball.mem_nhds h00)
  have hpun : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ ball (0 : ℂ) 1 \ {0} := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds h00)] with
      y a b using ⟨b, a⟩
  have hw1 : ‖Ψ' 0‖ ≤ 1 :=
    by
    refine le_of_tendsto (hcw.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
    filter_upwards [hpun] with y hy
    rw [hΨ'ne y hy.2]; exact (mem_D.1 (hΨD y hy)).le
  have hle : ∀ y : ℂ, ‖y‖ < 1 → ‖Ψ' y‖ ≤ 1 := fun y hy =>
    by
    by_cases h : y = 0
    · rw [h]; exact hw1
    · rw [hΨ'ne y h]; exact (mem_D.1 (hΨD y ⟨mem_D.2 hy, h⟩)).le
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hw2 : ‖Ψ' 0‖ < 1 :=
    MLC.Pick.lt_of_le hrem hle (v := 1 / 2) (mem_D.1 hhalf)
      (by rw [hΨ'ne _ (by norm_num)]; exact mem_D.1 (hΨD _ ⟨hhalf, by simp⟩)) (by simp)
  have hlim : Tendsto (fun y => ϖ (Ψ' y)) (𝓝[≠] 0) (𝓝 (ϖ (Ψ' 0))) :=
    ((B.hasDerivAt (mem_D.2 hw2)).continuousAt.tendsto.comp hcw.tendsto).mono_left
      nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun y => ϖ (Ψ' y)) (𝓝[≠] 0) (𝓝 (Φ 0)) :=
    by
    refine
      Tendsto.congr' ?_
        ((hΦc.continuousAt (isOpen_ball.mem_nhds h00)).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hpun] with y hy
    rw [hΨ'ne y hy.2, hΨπ y hy]
  have h4 := tendsto_nhds_unique hlim hlim2
  exact B.maps _ (mem_D.2 hw2) (by rw [h4]; exact hΦ0)

/--
along a vertical segment in `Re s ≤ -1` the defect changes at most by a factor `5/2` on each
length `1/3`
-/
lemma defect_chain {U : ℂ → ℂ} (hUd : DifferentiableOn ℂ U Lh)
    (hUm : MapsTo U Lh (ball 0 1)) {s : ℂ} (hs : s.re ≤ -1) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1 / 3) (m : ℕ) : (2 / 5) ^ m * (1 - ‖U s‖) ≤ 1 - ‖U (s + m * (τ * I))‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    set t := s + m * (τ * I) with ht
    have htr : t.re = s.re := by simp [ht]
    have htL : t ∈ Lh := by change t.re < 0; linarith
    have hm : ∀ z ∈ ball (0 : ℂ) 1, t + z ∈ Lh := fun z hz =>
      by
      have h2 := (abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))).2
      change (t + z).re < 0; rw [add_re]; linarith
    have h2 := (defect_cmp (h := fun z => U (t + z)) (hUd.comp (by fun_prop) hm)
      (fun z hz => hUm (hm z hz)) (z := τ * I) (by
        rwa [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h0])).2
    simp only [add_zero] at h2
    have e1 : s + ((m + 1 : ℕ) : ℂ) * (τ * I) = t + τ * I := by rw [ht]; push_cast; ring
    rw [e1, pow_succ]; linarith

/--
"No point of `π(𝔻_{a/2})` has small internal modulus, since through such a point there is a
nontrivial loop of bounded length."
-/
lemma defect_deep {W : Set ℂ} {α : ℂ} {ϖ : ℂ → ℂ} (B : Based Wᶜ α ϖ) {Φ U : ℂ → ℂ}
    (hΦc : ContinuousOn Φ (ball 0 1)) (hΦ0 : Φ 0 ∈ W) (hUd : DifferentiableOn ℂ U Lh)
    (hUm : MapsTo U Lh (ball 0 1)) (hUe : ∀ s ∈ Lh, ϖ (U s) = Φ (exp s)) {ε : ℝ}
    (hε : 0 < ε) (hinj : InjOn ϖ (ball 0 (1 - ε))) {s : ℂ} (hs : s.re ≤ -1) :
    1 - ‖U s‖ ≤ (5 / 2) ^ 19 * ε := by
  by_contra! hc
  have hsL : s ∈ Lh := by change s.re < 0; linarith
  have hπ := Real.pi_lt_d2
  have h1 := defect_chain hUd hUm hs (τ := 2 * π / 19) (by positivity) (by linarith) 19
  have e1 : s + ((19 : ℕ) : ℂ) * (((2 * π / 19 : ℝ) : ℂ) * I) = s + 2 * π * I := by
    push_cast; ring
  rw [e1] at h1
  have h2 : ε < (2 / 5) ^ 19 * (1 - ‖U s‖) := by
    calc
      ε = (2 / 5) ^ 19 * ((5 / 2) ^ 19 * ε) := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ < _ := by gcongr
  have h3 : ε < 1 - ‖U s‖ := by
    refine lt_of_le_of_lt ?_ hc
    exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have hs2 : s + 2 * π * I ∈ Lh := by change (s + 2 * π * I).re < 0; simp; linarith
  refine
    no_closed_lift B hΦc hΦ0 hUd hUm hUe hsL
      (hinj (mem_ball_zero_iff.2 (by linarith)) (mem_ball_zero_iff.2 (by linarith)) ?_)
  rw [hUe _ hs2, hUe _ hsL, exp_add, exp_two_pi_mul_I, mul_one]

/-! ## 5. Lemma 12.2 for one basin -/

/-- the crossing estimate: `|g'(σ)| σ < 2 M √(1 - |g|)` keeps `√(1 - |g|)` above `β₀ / 2` -/
lemma barrier {g g' : ℝ → ℂ} {σ₀ β₀ M : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ < 1) (hβ₀ : 0 < β₀)
    (hM : 0 < M) (hl : M * (-Real.log σ₀) ≤ β₀ / 2)
    (hd : ∀ σ ∈ Icc σ₀ 1, HasDerivAt g (g' σ) σ) (hs : ‖g σ₀‖ ≤ 1 - β₀ ^ 2)
    (hb :
      ∀ σ ∈ Icc σ₀ 1, ∀ β : ℝ, β₀ / 2 ≤ β → 1 - ‖g σ‖ = β ^ 2 → ‖g' σ‖ * σ < 2 * β * M) :
    ‖g 1‖ ≤ 1 - (β₀ / 2) ^ 2 :=
  by
  set β : ℝ → ℝ := fun σ => β₀ - M * (Real.log σ - Real.log σ₀) with hβ
  have hβl : ∀ σ ∈ Icc σ₀ 1, β₀ / 2 ≤ β σ := fun σ hσ =>
    by
    have l1 : Real.log σ ≤ 0 := Real.log_nonpos (by linarith [hσ.1]) hσ.2
    have l2 : M * (Real.log σ - Real.log σ₀) ≤ M * (-Real.log σ₀) := by gcongr; linarith
    simp only [hβ]; linarith
  have hend :=
    image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (a := σ₀) (b := 1) (f := g) (f' :=
      g') (B := fun σ => 1 - β σ ^ 2) (B' := fun σ => 2 * β σ * (M / σ))
      (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
      (fun σ hσ => (hd σ ⟨hσ.1, hσ.2.le⟩).hasDerivWithinAt)
      (by simp only [hβ, sub_self, mul_zero, sub_zero]; exact hs)
      (fun σ hσ => by
        have h0 : σ ≠ 0 := by linarith [hσ.1]
        simp only [hβ]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h0)))
      (fun σ hσ => by
        have h0 : σ ≠ 0 := by linarith [hσ.1]
        have d1 : HasDerivAt β (-(M * σ⁻¹)) σ := by
          simpa using
            (((Real.hasDerivAt_log h0).sub_const (Real.log σ₀)).const_mul M).const_sub β₀
        have d2 := (d1.pow 2).const_sub 1
        refine (d2.congr_deriv ?_).hasDerivWithinAt
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_neg, neg_neg,
          mul_eq_mul_left_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
        left
        ring)
      (fun σ hσ he => by
        have hσ0 : 0 < σ := by linarith [hσ.1]
        have h2 := hb σ ⟨hσ.1, hσ.2.le⟩ (β σ) (hβl σ ⟨hσ.1, hσ.2.le⟩) (by rw [he]; ring)
        rw [← mul_div_assoc, lt_div_iff₀ hσ0]; exact h2)
      (x := 1) ⟨h1.le, le_rfl⟩
  refine hend.trans ?_
  have := hβl 1 ⟨h1.le, le_rfl⟩
  have : (β₀ / 2) ^ 2 ≤ β 1 ^ 2 := by gcongr
  linarith

lemma path_deriv {U : ℂ → ℂ} (hUd : DifferentiableOn ℂ U Lh) {σ θ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun σ : ℝ => U (-(σ : ℂ) + θ * I)) (-deriv U (-(σ : ℂ) + θ * I)) σ :=
  by
  have hL : -(σ : ℂ) + θ * I ∈ Lh := by
    change (-(σ : ℂ) + θ * I).re < 0
    simpa only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, Left.neg_neg_iff] using hσ
  have d1 : HasDerivAt (fun z : ℂ => -z + θ * I) (-1) (σ : ℂ) :=
    (hasDerivAt_id' (σ : ℂ)).neg.add_const (θ * I)
  have d2 : HasDerivAt U (deriv U (-(σ : ℂ) + θ * I)) (-(σ : ℂ) + θ * I) :=
    (hUd.differentiableAt (isOpen_Lh.mem_nhds hL)).hasDerivAt
  have d3 :
    HasDerivAt (fun z : ℂ => U (-z + θ * I)) (deriv U (-(σ : ℂ) + θ * I) * (-1)) (σ : ℂ) :=
    HasDerivAt.comp (h₂ := U) (σ : ℂ) d2 d1
  rw [mul_neg_one] at d3
  exact d3.comp_ofReal

/-- (12.3) in the form used for the crossing -/
lemma cross_step {k nm : ℕ} {c : ℂ} {W : Set ℂ} {a : ℤ → ℂ} {ϖ : ℤ → ℂ → ℂ} {A₀ : ℝ}
    (T : Conf k nm c W a ϖ (A₀ / k)) (hN : Conf.Near k nm c ϖ (A₀ / k)) {i : ℤ}
    (hinj : InjOn (ϖ i) (ball 0 (1 - A₀ / k))) {Φ U : ℂ → ℂ}
    (B : BasinLift k nm c (ϖ i) Φ U) {σ θ x β : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hx0 : 0 < x)
    (hx : 256 * A₀ ≤ x) (hβ : √(x / k) / 2 ≤ β) (hβ0 : 0 < β)
    (hdef : 1 - ‖U (-(σ : ℂ) + θ * I)‖ = β ^ 2) :
    ‖deriv U (-(σ : ℂ) + θ * I)‖ * σ < 2 * β * (224 / √k) :=
  by
  have hk0 : (0 : ℝ) < k := by have := T.two_le; exact_mod_cast (by omega : 0 < k)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hL : -(σ : ℂ) + θ * I ∈ Lh := by
    change (-(σ : ℂ) + θ * I).re < 0
    simpa only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, Left.neg_neg_iff] using hσ0
  have hre : (-(σ : ℂ) + θ * I).re = -σ := by simp
  have hβ2 : √(x / k) ^ 2 = x / k := Real.sq_sqrt (by positivity)
  have h4 : x / k / 4 ≤ β ^ 2 := by
    calc
      x / k / 4 = (√(x / k) / 2) ^ 2 := by rw [div_pow, hβ2]; norm_num
      _ ≤ _ := by gcongr
  have h5 :=
    eq_12_3 T hN hinj B hL (by rw [hre]; linarith)
      (by
        rw [hdef]; refine le_trans ?_ h4
        have e1 : 64 * (A₀ / k) = 64 * A₀ / k := by ring
        have e2 : x / k / 4 = x / 4 / k := by ring
        rw [e1, e2]; gcongr; linarith)
  rw [hdef, hre, neg_neg] at h5
  have h6 : k * (224 / √k) ^ 2 = 224 ^ 2 := by rw [div_pow, Real.sq_sqrt hk0.le]; field_simp
  refine
    lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (lt_of_mul_lt_mul_left (lt_of_le_of_lt h5 ?_) hk0.le)
  have e3 : k * (2 * β * (224 / √k)) ^ 2 = 4 * β ^ 2 * (k * (224 / √k) ^ 2) := by ring
  rw [e3, h6]; nlinarith [pow_pos hβ0 2]

/--
**Lemma 12.2 for one basin**: a point of internal modulus at most `m` is not in `π(𝔻_a)` if `a ≥ C
(1 + log (1/(1 - m)))²` and `a ≥ C A₀`. The crossing of the band
from `∂𝔻_a` to `∂𝔻_{a/4}` along the internal radius contradicts (12.3). -/
theorem not_in_disk {k nm : ℕ} {c : ℂ} {W : Set ℂ} {a : ℤ → ℂ} {ϖ : ℤ → ℂ → ℂ} {A₀ : ℝ}
    (T : Conf k nm c W a ϖ (A₀ / k)) (hN : Conf.Near k nm c ϖ (A₀ / k)) {i : ℤ}
    (hinj : InjOn (ϖ i) (ball 0 (1 - A₀ / k))) {Φ : ℂ → ℂ}
    (hΦd : DifferentiableOn ℂ Φ (ball 0 1)) (hΦi : InjOn Φ (ball 0 1)) (hΦ0 : Φ 0 ∈ W)
    (hΦW : ∀ b ∈ ball (0 : ℂ) 1, b ≠ 0 → Φ b ∉ W)
    (hdyn :
      ∀ b ∈ ball (0 : ℂ) 1,
        ∀ b' ∈ ball (0 : ℂ) 1, ∀ t, 0 < t → t < k → (f c)^[t * nm] (Φ b) ≠ Φ b')
    {b : ℂ} {m : ℝ} (hb : ‖b‖ ≤ m) (hm : m < 1) {x : ℝ} (hx : 200000000 * A₀ ≤ x)
    (hx2 : (448 * Real.log (1 / (1 - m))) ^ 2 ≤ x) {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) (1 - x / k)) : ϖ i v ≠ Φ b :=
  by
  intro heq
  have hk0 : (0 : ℝ) < k := by have := T.two_le; exact_mod_cast (by omega : 0 < k)
  have hA0 : 0 < A₀ := by have := T.ε_pos; rwa [div_pos_iff_of_pos_right hk0] at this
  have hx0 : 0 < x := by linarith
  have hm0 : 0 ≤ m := (norm_nonneg b).trans hb
  have hv1 : ‖v‖ < 1 := by
    have h1 := mem_ball_zero_iff.1 hv
    have : 0 < x / k := by positivity
    linarith
  have hb1 : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hb0 : b ≠ 0 := fun h =>
    T.based i |>.maps v (mem_D.2 hv1)
      (by rw [heq, h]; exact hΦ0)
        -- the lift
  obtain ⟨U, U1, U2, U3, U4⟩ :=
    (T.based i).lift isOpen_Lh (convex_halfSpace_re_lt _) (g := fun s => Φ (exp s))
      (hΦd.continuousOn.comp (by fun_prop) fun s hs => exp_mem hs)
      (fun s hs => hΦW _ (exp_mem hs) (exp_ne_zero s)) (a := log b) (b := v)
      (by change (log b).re < 0; rw [log_re]; exact Real.log_neg (norm_pos_iff.2
        hb0) (mem_ball_zero_iff.1 hb1))
      (mem_D.2 hv1) (by rw [exp_log hb0]; exact heq)
  have hUd : DifferentiableOn ℂ U Lh :=
    MLC.Moving.hol_of_comp isOpen_Lh U1 (g := fun s => Φ (exp s))
      (hΦd.comp (by fun_prop) fun s hs => exp_mem hs)
      (fun s hs => ⟨_, (T.based i).deriv_ne (U2 s hs), (T.based i).hasDerivAt (U2 s hs)⟩) U3
  have BL : BasinLift k nm c (ϖ i) Φ U := ⟨hΦi, hUd, U2, U3, hdyn⟩
  have hdeep : ∀ s : ℂ, s.re ≤ -1 → 1 - ‖U s‖ < x / k / 4 := fun s hs =>
    by
    refine
      (defect_deep (T.based i) hΦd.continuousOn hΦ0 hUd U2 U3 T.ε_pos hinj hs).trans_lt ?_
    have h1 : ((5 : ℝ) / 2) ^ 19 * (A₀ / k) = (5 / 2) ^ 19 * A₀ / k := by ring
    have h2 : x / k / 4 = x / 4 / k := by ring
    rw [h1, h2]; gcongr; norm_num;
    linarith
      -- the path
  set θ := (log b).im with hθ
  set σ₀ := -(log b).re with hσ₀
  have hσ₀l : 1 - m ≤ σ₀ := by
    rw [hσ₀, log_re]
    have := Real.log_le_sub_one_of_pos (norm_pos_iff.2 hb0); linarith
  have hσ₀0 : 0 < σ₀ := by linarith
  have hstart : 1 - ‖U (-(σ₀ : ℂ) + θ * I)‖ > x / k :=
    by
    have : -(σ₀ : ℂ) + θ * I = log b := by
      rw [hσ₀, hθ]; push_cast; rw [neg_neg]
      exact re_add_im _
    rw [this, U4]; have := mem_ball_zero_iff.1 hv; linarith
  rcases le_or_gt 1 σ₀ with h1 | h1
  · have h2 := hdeep (-(σ₀ : ℂ) + θ * I) (by simpa using h1)
    have : 0 < x / k := by positivity
    linarith
  set β₀ := √(x / k) with hβ₀
  have hβ₀0 : 0 < β₀ := Real.sqrt_pos.2 (by positivity)
  have hβ₀2 : β₀ ^ 2 = x / k := Real.sq_sqrt (by positivity)
  set M := 224 / √k with hM
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hM0 : 0 < M := by positivity
  have hlog : M * (-Real.log σ₀) ≤ β₀ / 2 :=
    by
    have l2 : Real.log (1 - m) ≤ Real.log σ₀ := Real.log_le_log (by linarith) hσ₀l
    have l3 : Real.log (1 / (1 - m)) = -Real.log (1 - m) := by rw [one_div, Real.log_inv]
    have l4 : 448 * Real.log (1 / (1 - m)) ≤ √x := Real.le_sqrt_of_sq_le hx2
    have l5 : β₀ = √x / √k := by rw [hβ₀, Real.sqrt_div hx0.le]
    rw [l5, hM]
    have l6 : -Real.log σ₀ ≤ √x / 448 := by linarith
    calc
      224 / √k * (-Real.log σ₀) ≤ 224 / √k * (√x / 448) := by gcongr
      _ = _ := by ring
  have hpL : ∀ σ : ℝ, 0 < σ → -(σ : ℂ) + θ * I ∈ Lh := fun σ hσ => by
    exact (show (-(σ : ℂ) + θ * I).re < 0 from by simpa using hσ)
  have hend :=
    barrier (g := fun σ : ℝ => U (-(σ : ℂ) + θ * I)) (g' := fun σ =>
      -deriv U (-(σ : ℂ) + θ * I)) hσ₀0 h1 hβ₀0 hM0 hlog
      (fun σ hσ => path_deriv hUd (by linarith [hσ.1])) (by rw [hβ₀2]; linarith)
      fun σ hσ β hβ hdef => by
      have hσ0 : 0 < σ := by linarith [hσ.1]
      rw [norm_neg]
      exact
        cross_step T hN hinj BL hσ0 hσ.2 hx0 (by linarith) (by rw [← hβ₀]; exact hβ)
          (by linarith) hdef
  have h2 := hdeep (-((1 : ℝ) : ℂ) + θ * I) (by simp)
  have h4 : (β₀ / 2) ^ 2 = x / k / 4 := by rw [div_pow, hβ₀2]; norm_num
  rw [h4] at hend
  linarith

end MLC.Transport

end PartD

section PartE

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.Moving (InvLift Conf Based mem_D)
open MLC.AMap (Coords Bl Bl_mem Bl_zero norm_Bl_le')

/-! ## 6. The marks in the basins, Lemma 5.1(a) -/

section basins
variable {c μ : ℂ} {n : ℕ} {Φ : ℕ → ℂ → ℂ}

/-- the dynamics between the basins does not increase the internal modulus -/
lemma coords_iter (C : Coords c n μ Φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {i : ℕ} (hi : i < n)
    {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (j : ℕ) :
    ∃ b' ∈ ball (0 : ℂ) 1, ‖b'‖ ≤ ‖b‖ ∧ (f c)^[j] (Φ i b) = Φ ((i + j) % n) b' := by
  induction j with
  | zero => exact ⟨b, hb, le_rfl, by rw [add_zero, Nat.mod_eq_of_lt hi]; rfl⟩
  | succ j ih =>
    obtain ⟨b', h1, h2, h3⟩ := ih
    have hlt := Nat.mod_lt (i + j) hn
    rw [Function.iterate_succ_apply', h3]
    have e : (i + (j + 1)) % n = ((i + j) % n + 1) % n := by
      rw [← add_assoc, Nat.mod_add_mod]
    rcases Nat.eq_zero_or_pos ((i + j) % n) with h0 | h0
    · refine ⟨Bl μ b', Bl_mem hμ h1, (norm_Bl_le' hμ (mem_ball_zero_iff.1 h1)).trans h2, ?_⟩
      rw [e, h0, C.step0 _ h1, zero_add]
    · exact ⟨b', h1, h2, by rw [e, C.step _ h0 hlt _ h1]⟩

/--
**Lemma 5.1(a), the critical orbit**: `z_j` lies in `D_{j mod n}` with internal modulus at most
`|μ|`. (The sharp bound is `|μ| / (1 + √(1 - |μ|²))`.)
-/
lemma mark_mem (C : Coords c n μ Φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) (j : ℕ) :
    ∃ b ∈ ball (0 : ℂ) 1, ‖b‖ ≤ ‖μ‖ ∧ (f c)^[j] 0 = Φ (j % n) b :=
  by
  obtain ⟨p, hp, hp0⟩ := C.zero
  have h1 := ((C.nb hn hμ).crit hn hμ hp hp0).norm_le hμ (mem_ball_zero_iff.1 hp)
  obtain ⟨b, h2, h3, h4⟩ := coords_iter C hn hμ hn hp j
  rw [hp0, zero_add] at h4
  exact ⟨b, h2, h3.trans h1, h4⟩

/-! ## 7. Lemma 12.2 -/

/--
**[Jas26b, Lemma 12.2]** at one parameter: `T`, `hN`, `hinj` is the scale `A₀ ≤ B_δ^{C_E}` of
Lemma 7.3(c), `C` Lemma 5.1(a).
-/
theorem lemma_12_2_at (CE : ℕ) {k nm : ℕ} {c μ : ℂ} {W : Set ℂ} {a : ℤ → ℂ} {ϖ : ℤ → ℂ → ℂ}
    {A₀ : ℝ} (T : Conf k nm c W a ϖ (A₀ / k)) (hN : Conf.Near k nm c ϖ (A₀ / k))
    (hinj : ∀ i, InjOn (ϖ i) (ball 0 (1 - A₀ / k))) (hμ : ‖μ‖ < 1) {Φ : ℕ → ℂ → ℂ}
    (C : Coords c (k * nm) μ Φ) (hW : W = {z | ∃ i < k * nm, z = Φ i 0}) {Bδ x : ℝ}
    (hB : 2 ≤ Bδ) (hA : A₀ ≤ Bδ ^ CE)
    (hx : Bδ ^ (CE + 28) * (1 + Real.log (2 / (1 - ‖μ‖))) ^ 2 ≤ x) {i : ℤ} {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) (1 - x / k)) (j : ℕ) : ϖ i v ≠ (f c)^[j] 0 :=
  by
  have hn := T.n_pos
  have hnm := T.nm_pos
  obtain ⟨b, hb, hbμ, hz⟩ := mark_mem C hn hμ j
  have hi : j % (k * nm) < k * nm := Nat.mod_lt _ hn
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  rw [hz]
  have hd : 0 < 1 - ‖μ‖ := by linarith
  have hlog : 0 ≤ Real.log (2 / (1 - ‖μ‖)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith [norm_nonneg μ])
  have hB1 : 1 ≤ Bδ := by linarith
  have h28 : (268435456 : ℝ) ≤ Bδ ^ 28 := by
    calc
      (268435456 : ℝ) = 2 ^ 28 := by norm_num
      _ ≤ _ := by gcongr
  have hpC : 1 ≤ Bδ ^ CE := one_le_pow₀ hB1
  have hx1 : Bδ ^ CE * Bδ ^ 28 * (1 + Real.log (2 / (1 - ‖μ‖))) ^ 2 ≤ x := by
    rwa [← pow_add]
  have hs1 : 1 ≤ (1 + Real.log (2 / (1 - ‖μ‖))) ^ 2 := one_le_pow₀ (by linarith)
  refine
    not_in_disk T hN (hinj i) (C.diff _ hi) (C.inj _ hi) (by rw [hW]; exact ⟨_, hi, rfl⟩)
      (fun b hb hb0 hbW => ?_) (fun b hb b' hb' t ht htk e => ?_) hbμ hμ ?_ ?_ hv
  · rw [hW] at hbW
    obtain ⟨i', hi', e⟩ := hbW
    by_cases h : j % (k * nm) = i'
    · subst h; exact hb0 (C.inj _ hi hb h0 e)
    · exact Set.disjoint_left.1 (C.disj _ hi _ hi' h) ⟨b, hb, rfl⟩ ⟨0, h0, e.symm⟩
  · obtain ⟨b'', h1, -, h2⟩ := coords_iter C hn hμ hi hb (t * nm)
    have h3 : (j % (k * nm) + t * nm) % (k * nm) ≠ j % (k * nm) := fun h =>
      by
      have h4 : (j % (k * nm) + t * nm) ≡ j % (k * nm) + 0 [MOD k * nm] := by
        rw [Nat.ModEq, h, add_zero, Nat.mod_mod]
      have h5 := (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h4))
      have h6 := Nat.le_of_dvd (Nat.mul_pos ht hnm) h5
      exact absurd (Nat.le_of_mul_le_mul_right h6 hnm) (by omega)
    exact
      Set.disjoint_left.1 (C.disj _ (Nat.mod_lt _ hn) _ hi h3) ⟨b'', h1, rfl⟩
        ⟨b', hb', by rw [← e, h2]⟩
  · refine le_trans ?_ hx1
    calc
      200000000 * A₀ ≤ Bδ ^ CE * Bδ ^ 28 * 1 := by nlinarith
      _ ≤ _ := by gcongr
  · refine le_trans ?_ hx1
    have h4 : Real.log (1 / (1 - ‖μ‖)) ≤ 1 + Real.log (2 / (1 - ‖μ‖)) :=
      by
      have :=
        Real.log_le_log (by positivity : 0 < 1 / (1 - ‖μ‖))
          (show 1 / (1 - ‖μ‖) ≤ 2 / (1 - ‖μ‖) by gcongr; norm_num)
      linarith
    have h5 : 0 ≤ Real.log (1 / (1 - ‖μ‖)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith [norm_nonneg μ])
    rw [mul_pow]
    have h6 : (448 : ℝ) ^ 2 ≤ Bδ ^ CE * Bδ ^ 28 := by nlinarith
    gcongr

/-! ## 8. The distances of the marks from the vertex (proof of Lemma 12.4) -/

/-- Koebe's quarter theorem for a univalent function that omits `α` -/
lemma omit_deriv {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1))
    (hi : InjOn Φ (ball 0 1)) {α : ℂ} (hα : ∀ b ∈ ball (0 : ℂ) 1, Φ b ≠ α) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖deriv (fun z => Φ z - α) z / (Φ z - α)‖ ≤ 4 / (1 - ‖z‖) :=
  by
  have hz1 := mem_ball_zero_iff.1 hz
  have hsub : ball z (1 - ‖z‖) ⊆ ball 0 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have h1 := MLC.Cusp.quarter' (by linarith : 0 < 1 - ‖z‖) (hd.mono hsub) (hi.mono hsub)
  have h2 : (1 - ‖z‖) * ‖deriv Φ z‖ / 4 ≤ ‖Φ z - α‖ :=
    by
    by_contra! hc
    obtain ⟨y, hy, e⟩ := h1 (by rw [mem_ball_iff_norm']; exact hc : α ∈ ball (Φ z) _)
    exact hα y (hsub hy) e
  rw [deriv_sub_const, norm_div,
    div_le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (hα z hz))) (by linarith)];
  linarith

lemma ray_mem {b : ℂ} (hb1 : ‖b‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * b ∈ ball (0 : ℂ) 1 ∧ ‖(t : ℂ) * b‖ = t * ‖b‖ :=
  by
  have e : ‖(t : ℂ) * b‖ = t * ‖b‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  have h1 : t * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg b)
  exact ⟨mem_ball_zero_iff.2 (by rw [e]; linarith), e⟩

lemma ray_deriv {l : ℂ → ℂ} {d b : ℂ} {t : ℝ} (h : HasDerivAt l d ((t : ℂ) * b)) :
    HasDerivAt (fun t : ℝ => l (t * b)) (d * b) t :=
  by
  have d1 : HasDerivAt (fun z : ℂ => z * b) b (t : ℂ) := by
    simpa using (hasDerivAt_id' (t : ℂ)).mul_const b
  exact (HasDerivAt.comp (h₂ := l) (t : ℂ) h d1).comp_ofReal

lemma ray_log {q t : ℝ} (h : 1 - t * q ≠ 0) :
    HasDerivAt (fun t : ℝ => -4 * Real.log (1 - t * q)) (4 * q / (1 - t * q)) t :=
  by
  have d1 : HasDerivAt (fun t : ℝ => 1 - t * q) (-q) t := by
    simpa using ((hasDerivAt_id' t).mul_const q).const_sub 1
  have d2 :
    HasDerivAt (fun t : ℝ => -4 * Real.log (1 - t * q)) (-4 * (-q / (1 - t * q))) t :=
    (d1.log h).const_mul (-4)
  have e : -4 * (-q / (1 - t * q)) = 4 * q / (1 - t * q) := by ring
  rwa [e] at d2

/-- integration of `|l'(z)| ≤ 4/(1 - |z|)` along a radius -/
lemma radial_log {l l' : ℂ → ℂ} (l0 : l 0 = 0)
    (l1 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt l (l' z) z)
    (hder : ∀ z ∈ ball (0 : ℂ) 1, ‖l' z‖ ≤ 4 / (1 - ‖z‖)) {b : ℂ} {r : ℝ} (hb : ‖b‖ ≤ r)
    (hr : r < 1) : ‖l b‖ ≤ 4 * Real.log (1 / (1 - r)) :=
  by
  have hb1 : ‖b‖ < 1 := by linarith
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t * ‖b‖ ≠ 0 := fun t ht =>
    by
    have h1 : t * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg b)
    exact ne_of_gt (by linarith)
  have hdl : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => l (t * b)) (l' (t * b) * b) t :=
    fun t ht => ray_deriv (l1 _ (ray_mem hb1 ht).1)
  have hB :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -4 * Real.log (1 - t * ‖b‖)) (4 * ‖b‖ / (1 - t * ‖b‖)) t :=
    fun t ht => ray_log (hpos t ht)
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖l' (t * b) * b‖ ≤ 4 * ‖b‖ / (1 - t * ‖b‖) := fun t ht =>
    by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have h1 := hder _ (ray_mem hb1 ht').1
    rw [(ray_mem hb1 ht').2] at h1
    rw [norm_mul]
    calc
      _ ≤ 4 / (1 - t * ‖b‖) * ‖b‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
      _ = _ := by ring
  have h0 : ‖l (((0 : ℝ) : ℂ) * b)‖ ≤ -4 * Real.log (1 - 0 * ‖b‖) := by simp [l0]
  have key : ‖l (((1 : ℝ) : ℂ) * b)‖ ≤ -4 * Real.log (1 - 1 * ‖b‖) :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1) (f :=
      fun t : ℝ => l (t * b)) (f' := fun t : ℝ => l' (t * b) * b) (B := fun t : ℝ =>
      -4 * Real.log (1 - t * ‖b‖)) (B' := fun t : ℝ => 4 * ‖b‖ / (1 - t * ‖b‖))
      (fun t ht => (hdl t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdl t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0
      (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hB t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hbd (x := 1)
      ⟨zero_le_one, le_rfl⟩
  rw [ofReal_one, one_mul, one_mul] at key
  have := Real.log_le_log (by linarith : 0 < 1 - r) (by linarith : 1 - r ≤ 1 - ‖b‖)
  rw [one_div, Real.log_inv]; linarith

/--
a univalent function that omits `α`: the logarithm of `|Φ - α|` changes by at most `4 log (1/(1 -
r))` along a radius
-/
lemma omit_log {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1)) (hi : InjOn Φ (ball 0 1))
    {α : ℂ} (hα : ∀ b ∈ ball (0 : ℂ) 1, Φ b ≠ α) {b : ℂ} {r : ℝ} (hb : ‖b‖ ≤ r)
    (hr : r < 1) :
    ‖Φ b - α‖ ≤ (1 / (1 - r)) ^ 4 * ‖Φ 0 - α‖ ∧ ‖Φ 0 - α‖ ≤ (1 / (1 - r)) ^ 4 * ‖Φ b - α‖ :=
  by
  have hq0 : ∀ z ∈ ball (0 : ℂ) 1, Φ z - α ≠ 0 := fun z hz => sub_ne_zero.2 (hα z hz)
  obtain ⟨l, l0, l1, l2⟩ :=
    MLC.Koebe.exists_log (q := fun z => Φ z - α) (hd.sub_const α) hq0
  have hb1 : b ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hr1 : 0 < 1 - r := by linarith
  have h5 := radial_log l0 l1 (fun z hz => omit_deriv hd hi hα hz) hb hr
  have h6 : Real.exp (4 * Real.log (1 / (1 - r))) = (1 / (1 - r)) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
      Real.exp_log (by positivity)]
  have h7 := congrArg norm (l2 b hb1)
  rw [norm_exp, norm_div] at h7
  have h00 : 0 < ‖Φ 0 - α‖ := norm_pos_iff.2 (hq0 0 (by simp))
  have hbb : 0 < ‖Φ b - α‖ := norm_pos_iff.2 (hq0 b hb1)
  have h8 := (abs_le.1 ((abs_re_le_norm (l b)).trans h5))
  constructor
  · rw [← div_le_iff₀ h00, ← h7, ← h6]; exact Real.exp_le_exp.2 h8.2
  · rw [← h6, ← div_le_iff₀ hbb, ← inv_div, ← h7, ← Real.exp_neg];
    exact Real.exp_le_exp.2 (by linarith [h8.1])

/--
**The marks at `μ_*`**: `|z_j - α| ≥ (1 - |μ|)^8 min_{1 ≤ i ≤ n} |z_i - α|` (proof of Lemma 12.4,
from Lemma 5.1(a) and Koebe).
-/
theorem marks_dist (C : Coords c n μ Φ) (hn : 0 < n) (hμ : ‖μ‖ < 1) {α : ℂ}
    (hα : ∀ i < n, ∀ b ∈ ball (0 : ℂ) 1, Φ i b ≠ α) {j : ℕ} (hj : 1 ≤ j) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ (1 - ‖μ‖) ^ 8 * ‖(f c)^[i] 0 - α‖ ≤ ‖(f c)^[j] 0 - α‖ :=
  by
  refine ⟨(j - 1) % n + 1, by omega, Nat.mod_lt _ hn, ?_⟩
  have e : ((j - 1) % n + 1) % n = j % n := by rw [Nat.mod_add_mod, Nat.sub_add_cancel hj]
  obtain ⟨b, h1, h2, h3⟩ := mark_mem C hn hμ j
  obtain ⟨b', h1', h2', h3'⟩ := mark_mem C hn hμ ((j - 1) % n + 1)
  rw [e] at h3'
  have hi := Nat.mod_lt j hn
  have a1 := (omit_log (C.diff _ hi) (C.inj _ hi) (hα _ hi) h2 hμ).2
  have a2 := (omit_log (C.diff _ hi) (C.inj _ hi) (hα _ hi) h2' hμ).1
  rw [h3, h3']
  have hd : 0 < 1 - ‖μ‖ := by linarith
  set q := 1 - ‖μ‖
  have h5 : ‖Φ (j % n) b' - α‖ ≤ (1 / q) ^ 4 * ((1 / q) ^ 4 * ‖Φ (j % n) b - α‖) :=
    a2.trans (by gcongr)
  calc
    q ^ 8 * ‖Φ (j % n) b' - α‖ ≤
        q ^ 8 * ((1 / q) ^ 4 * ((1 / q) ^ 4 * ‖Φ (j % n) b - α‖)) :=
      by gcongr
    _ = _ := by field_simp

end basins

/-- The hypothesis `hmarks` of `lemma_12_4`, with `C_m = 40`, if `εₛ ≤ 1/2`. -/
theorem hmarks_of {O : Obj} (hn : 0 < O.n) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {εₛ : ℝ} (hεₛ : 0 < εₛ)
    (hεₛ1 : εₛ ≤ 1 / 2) {M : ℕ} (hM : O.n ≤ M) {Φ : ℕ → ℂ → ℂ}
    (C : Coords (O.ψ (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)) O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) Φ)
    (hα : ∀ i < O.n, ∀ b ∈ ball (0 : ℂ) 1, Φ i b ≠ O.α (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)) :
    εₛ ^ (40 : ℝ) * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) ≤
      rad O M (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) :=
  by
  have hμ : ‖(((1 - εₛ / 16 : ℝ) : ℂ) * ζ)‖ = 1 - εₛ / 16 := norm_real_mul (by linarith) hζ
  set μs := (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)
  obtain ⟨j, hj1, -, hj⟩ := rad_eq O (by omega : 1 ≤ M) μs
  obtain ⟨i, hi1, hi2, hi⟩ := marks_dist C hn (by rw [hμ]; linarith) hα hj1
  rw [hj]
  refine le_trans ?_ hi
  rw [hμ, sub_sub_cancel, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 := rad_le O O.n μs hi1 hi2
  have h0 : 0 ≤ ‖(f (O.ψ μs))^[i] 0 - O.α μs‖ := norm_nonneg _
  have h2 : εₛ ^ 40 ≤ (εₛ / 16) ^ 8 :=
    by
    have h3 : εₛ ^ 5 ≤ εₛ / 16 :=
      by
      have h4 : εₛ ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
      calc
        εₛ ^ 5 = εₛ ^ 4 * εₛ := by ring
        _ ≤ (1 / 2) ^ 4 * εₛ := by gcongr
        _ = _ := by ring
    calc
      εₛ ^ 40 = (εₛ ^ 5) ^ 8 := by ring
      _ ≤ _ := by gcongr
  calc
    εₛ ^ 40 * rad O O.n μs ≤ εₛ ^ 40 * ‖(f (O.ψ μs))^[i] 0 - O.α μs‖ := by gcongr; exact h1
    _ ≤ _ := by gcongr

end MLC.Transport

end PartE

section PartF

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.Moving (InvLift Conf Based mem_D Sat Consts)
open MLC.AMap (Coords Bl Bl_mem Bl_zero norm_Bl_le')

/--
`W(μ)` consists of the centers of the basins, `|μ| < 1`: there is only one attracting cycle.
-/
lemma sat_W_eq {K : Consts} (H : Sat K) {μ : ℂ} (hμ : ‖μ‖ < 1) {Φ : ℕ → ℂ → ℂ}
    (C : Coords (H.ψ μ) (H.k * H.nm) μ Φ) : H.W μ = {z | ∃ i < H.k * H.nm, z = Φ i 0} :=
  by
  have hn := H.n_pos
  have hμ1 : μ ≠ 1 := fun h => by rw [h, norm_one] at hμ; exact lt_irrefl _ hμ
  obtain ⟨w, -, h2⟩ := H.W_loc μ (by have := K.c₉_pos; linarith) hμ1
  obtain ⟨hc, hW⟩ := h2.self_of_nhds
  have nb := C.nb hn hμ
  have hper := nb.period hn
  have hfix : (f (H.ψ μ))^[H.k * H.nm] (Φ 0 0) = Φ 0 0 := nb.fix
  have hd := MLC.AMap.dich hn hn hper (by rw [nb.mult hμ]; exact hμ) hc.fix
  have hmw : MLC.Vertex.m (H.k * H.nm) (H.ψ μ) (w μ) = μ := hc.mult
  rw [hmw] at hd
  obtain ⟨⟨i, hi⟩, -⟩ := hd.resolve_right (by linarith)
  have hcen : ∀ j, (f (H.ψ μ))^[j] (Φ 0 0) = Φ (j % (H.k * H.nm)) 0 := fun j =>
    by
    rw [C.center hμ (Nat.mod_lt _ hn)]
    have := Function.iterate_mod_minimalPeriod_eq (f := f (H.ψ μ)) (x := Φ 0 0) (n := j)
    rw [hper] at this; exact this.symm
  rw [hW]
  ext z
  simp only [MLC.FinOrb.cyc, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio,
    mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact
      ⟨(j + i) % (H.k * H.nm), Nat.mod_lt _ hn, by
        rw [← hi, ← Function.iterate_add_apply, hcen]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(j + i * (H.k * H.nm - 1)) % (H.k * H.nm), Nat.mod_lt _ hn, ?_⟩
    have h3 :=
      Function.iterate_mod_minimalPeriod_eq (f := f (H.ψ μ)) (x := w μ) (n :=
        j + i * (H.k * H.nm - 1))
    rw [hc.per] at h3
    rw [h3, ← hi, ← Function.iterate_add_apply, hcen]
    congr 1
    obtain ⟨n', hn'⟩ : ∃ n', H.k * H.nm = n' + 1 := ⟨H.k * H.nm - 1, by omega⟩
    rw [hn', Nat.add_sub_cancel, show j + i * n' + i = j + (n' + 1) * i by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/--
**[Jas26b, Lemma 12.2]** for the satellite components of `MLC/Moving.lean`. The scale is Lemma
7.3(c) (`Moving.Sat.lemma_7_3`), the coordinates Lemma 5.1(a)
(`AMap.lemma_5_1a`). Every index `i` of a vertex and every `j ≥ 0` is allowed; `C₂₀ = C_E + 28`.
-/
theorem lemma_12_2_sat (CE : ℕ) {K : Consts} (H : Sat K) {μ : ℂ} (hμ : ‖μ‖ < 1) {Bδ : ℝ}
    (hB : 2 ≤ Bδ) (hsc : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ Bδ ^ CE ∧ H.Scale μ A₀) {Φ : ℕ → ℂ → ℂ}
    (C : Coords (H.ψ μ) (H.k * H.nm) μ Φ) {x : ℝ}
    (hx : Bδ ^ (CE + 28) * (1 + Real.log (2 / (1 - ‖μ‖))) ^ 2 ≤ x) (hxk : x < H.k)
    {ϖ : ℤ → ℂ → ℂ} (hϖ : H.Disks μ ϖ) (i : ℤ) {v : ℂ} (hv : v ∈ ball (0 : ℂ) (1 - x / H.k))
    (j : ℕ) : ϖ i v ≠ (f (H.ψ μ))^[j] 0 :=
  by
  obtain ⟨A₀, h1, h2, h3⟩ := hsc
  have hd : 0 < 1 - ‖μ‖ := by linarith
  have hlog : 0 ≤ Real.log (2 / (1 - ‖μ‖)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith [norm_nonneg μ])
  have hB1 : 1 ≤ Bδ := by linarith
  have h28 : (268435456 : ℝ) ≤ Bδ ^ 28 := by
    calc
      (268435456 : ℝ) = 2 ^ 28 := by norm_num
      _ ≤ _ := by gcongr
  have hpC : 1 ≤ Bδ ^ CE := one_le_pow₀ hB1
  have hs1 : 1 ≤ (1 + Real.log (2 / (1 - ‖μ‖))) ^ 2 := one_le_pow₀ (by linarith)
  have h32 : 32 * A₀ ≤ x := by
    refine le_trans ?_ hx
    rw [pow_add]
    calc
      32 * A₀ ≤ Bδ ^ CE * Bδ ^ 28 * 1 := by nlinarith
      _ ≤ _ := by gcongr
  have hμD : μ ∈ Sat.Dom K :=
    ⟨by have := K.c₉_pos; linarith, fun h => by
      rw [h, norm_one] at hμ
      exact lt_irrefl _ hμ⟩
  have hs := h3 ϖ hϖ.per hϖ.based
  exact
    lemma_12_2_at CE (H.conf hμD h1 (by linarith) h3 hϖ) hs.2.2.2 hs.1 hμ C
      (sat_W_eq H hμ C) hB h2 hx hv j

end MLC.Transport

end PartF
