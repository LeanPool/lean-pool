/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.LocalSobolev.LatticeReversalPointwise
public import LeanPool.CriticalKPZ.LocalSobolev.LatticeReversalTerminalRatio
public import LeanPool.CriticalKPZ.LocalSobolev.LatticeReversalInitialSlice
public import LeanPool.CriticalKPZ.Assembly.LatticeCentring
public import LeanPool.CriticalPolymerMoments.Definitions.TestFn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic


/-! # L¹ control at the exact reflected lattice clock -/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators BoundedContinuousFunction

namespace Critical2DKPZ.LocalSobolev

/-- At a fixed even clock, the exact-clock forward/reversed log-field error is integrable and
has an L¹ bound consisting of the initial slice, the terminal profile ratio, and centering. -/
theorem integral_abs_kpzLattice_sub_exactReverseField_le (ϑ : ℝ) {N m L : ℕ}
    (hN : 0 < N) (hm : 1 ≤ m) (hmEven : Even m) (hLEven : Even L) (hmL : m ≤ L)
    (h₀ : Plane →ᵇ ℝ) (x : Plane)
    (hcenter : |kpzLatticeCentring ϑ N ((m : ℝ) / N) -
      ∫ ζ, Real.log (pointToPlane (criticalBeta ϑ N) 0 m 0 ζ) ∂disorderLaw| ≤
        (criticalBeta ϑ N) ^ 2 / 2) :
    Integrable (fun ω => |kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
      kpzLatticeReversed ϑ N (((L - m : ℕ) : ℝ) / N) ((L : ℝ) / N) h₀ x
        (PolymerCalculus.reversedDisorder L ω)|) disorderLaw ∧
    (∫ ω, |kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
      kpzLatticeReversed ϑ N (((L - m : ℕ) : ℝ) / N) ((L : ℝ) / N) h₀ x
        (PolymerCalculus.reversedDisorder L ω)| ∂disorderLaw) ≤
      |criticalBeta ϑ N| + (criticalBeta ϑ N) ^ 2 +
        Real.sqrt ((criticalBeta ϑ N) ^ 2 + (criticalBeta ϑ N) ^ 4 / 4) := by
  let β : ℝ := criticalBeta ϑ N
  let q : ℕ := L - m
  let x₀ : Site := latticePoint N x
  let f : Site → ℝ := cellAverage N (fun y => Real.exp (h₀ y))
  let ω' : Disorder → Disorder := fun ω =>
    Smoothing.shiftEnvironment q (PolymerCalculus.reversedDisorder L ω)
  let A : Disorder → ℝ := fun ω => β * ω (m, x₀) - β ^ 2 / 2
  let B : Disorder → ℝ := fun ω => Real.log (profileP2Fun β (m - 1) m
    (endpointDist β (m - 1) x₀ (ω' ω)) f (ω' ω)) -
      Real.log (profileP2Fun 0 (m - 1) m
        (endpointDist β (m - 1) x₀ (ω' ω)) f (ω' ω))
  let C : ℝ := (∫ ζ, Real.log (pointToPlane β 0 m 0 ζ) ∂disorderLaw) -
    kpzLatticeCentring ϑ N ((m : ℝ) / N)
  have hxEven : Even (x₀ 0 + x₀ 1) := by
    have hmem := latticePoint_mem_evenLattice N x
    simpa [x₀, evenLattice] using hmem
  have hfEven (z : Site) (hz : Even (z 0 + z 1)) : 0 < f z := by
    exact (Smoothing.cellAverage_exp_bounds_of_even N hN h₀ hz).1
  have hpoint (ω : Disorder) :=
    kpzLattice_sub_exactReverseField_eq ϑ hN hm hmEven hLEven hmL h₀ x ω
  have hpoint' (ω : Disorder) :
      kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
        kpzLatticeReversed ϑ N ((q : ℝ) / N) ((L : ℝ) / N) h₀ x
          (PolymerCalculus.reversedDisorder L ω) = A ω - B ω + C := by
    rw [hpoint ω]
    dsimp [A, B, C, q, β, x₀, f, ω']
    ring
  have hA := integral_abs_exactReverse_initial_slice_le β m x₀
  have hB := integral_abs_exactReverse_terminal_profile_ratio_le β (L := L) hm hmEven x₀
    hxEven f hfEven
  have hC : |C| ≤ β ^ 2 / 2 := by
    dsimp [C, β]
    simpa only [abs_sub_comm] using hcenter
  have hcoordLaw := Gaussian.hasLaw_disorder_eval (m, x₀)
  have hIdInt : Integrable id (gaussianReal 0 1) :=
    (memLp_one_iff_integrable).1 (memLp_id_gaussianReal' 1 (by norm_num))
  have hAInt : Integrable A disorderLaw := by
    dsimp [A, β]
    exact ((hcoordLaw.integrable hIdInt).const_mul (criticalBeta ϑ N)).sub
      (integrable_const _)
  have hω'meas : Measurable ω' :=
    (Smoothing.measurable_shiftEnvironment q).comp
      (PolymerCalculus.measurePreserving_reversedDisorder L).measurable
  have hηmeas (z : Site) : Measurable (fun ω => endpointDist β (m - 1) x₀ (ω' ω) z) :=
    (Polymer.measurable_endpointDist β (m - 1) x₀ z).comp hω'meas
  have hprofileMeas (γ : ℝ) : Measurable (fun ω => profileP2Fun γ (m - 1) m
      (endpointDist β (m - 1) x₀ (ω' ω)) f (ω' ω)) :=
    Smoothing.measurable_profileP2Fun_param γ (m - 1) m f hηmeas hω'meas
  have hBmeas : Measurable B := by
    dsimp [B]
    exact (Real.measurable_log.comp (hprofileMeas β)).sub
      (Real.measurable_log.comp (hprofileMeas 0))
  have hBInt : Integrable B disorderLaw := by
    have hAbsInt : Integrable (fun ω => |B ω|) disorderLaw := by
      simpa [B] using hB.1
    apply (integrable_norm_iff hBmeas.aestronglyMeasurable).mp
    simpa only [Real.norm_eq_abs] using hAbsInt
  have hlinInt : Integrable (fun ω => A ω - B ω + C) disorderLaw := by
    exact (hAInt.sub hBInt).add (integrable_const C)
  have herrorInt : Integrable (fun ω => |kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
      kpzLatticeReversed ϑ N ((q : ℝ) / N) ((L : ℝ) / N) h₀ x
        (PolymerCalculus.reversedDisorder L ω)|) disorderLaw := by
    have heq : (fun ω => kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
        kpzLatticeReversed ϑ N ((q : ℝ) / N) ((L : ℝ) / N) h₀ x
          (PolymerCalculus.reversedDisorder L ω)) = fun ω => A ω - B ω + C := by
      funext ω
      exact hpoint' ω
    apply hlinInt.abs.congr
    filter_upwards [] with ω
    rw [hpoint' ω]
  have hAabs : Integrable (fun ω => |A ω|) disorderLaw := by
    simpa [A] using hA.1
  have hBabs : Integrable (fun ω => |B ω|) disorderLaw := by
    simpa [B] using hB.1
  have hmajorInt : Integrable (fun ω => |A ω| + |B ω| + |C|) disorderLaw := by
    exact (hAabs.add hBabs).add (integrable_const |C|)
  have htri (ω : Disorder) : |A ω - B ω + C| ≤ |A ω| + |B ω| + |C| := by
    calc
      _ ≤ |A ω - B ω| + |C| := abs_add_le _ _
      _ ≤ |A ω| + |B ω| + |C| := by
        exact add_le_add
          (calc
            |A ω - B ω| = |A ω + (-B ω)| := by rw [sub_eq_add_neg]
            _ ≤ |A ω| + |-B ω| := abs_add_le _ _
            _ = |A ω| + |B ω| := by simp) le_rfl
  have hpointwise (ω : Disorder) :
      |kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
        kpzLatticeReversed ϑ N ((q : ℝ) / N) ((L : ℝ) / N) h₀ x
          (PolymerCalculus.reversedDisorder L ω)| ≤ |A ω| + |B ω| + |C| := by
    rw [hpoint' ω]
    exact htri ω
  refine ⟨?_, ?_⟩
  · have heq : (fun ω => kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω -
        kpzLatticeReversed ϑ N ((q : ℝ) / N) ((L : ℝ) / N) h₀ x
          (PolymerCalculus.reversedDisorder L ω)) = fun ω => A ω - B ω + C := by
      funext ω
      exact hpoint' ω
    simpa [q] using herrorInt
  · have hmono := integral_mono_ae herrorInt hmajorInt
      (Filter.Eventually.of_forall hpointwise)
    have hsplit :
        (∫ ω, (|A ω| + |B ω|) + |C| ∂disorderLaw) =
          ((∫ ω, |A ω| ∂disorderLaw) + (∫ ω, |B ω| ∂disorderLaw)) + |C| := by
      let c : ℝ := |C|
      have hab : (∫ ω, |A ω| + |B ω| ∂disorderLaw) =
          (∫ ω, |A ω| ∂disorderLaw) + (∫ ω, |B ω| ∂disorderLaw) :=
        integral_add hAabs hBabs
      have hc : (∫ ω, c ∂disorderLaw) = c := by
        rw [integral_const]
        simp
      change (∫ ω, ((fun ω => |A ω|) + (fun ω => |B ω|)) ω +
          (fun _ : Disorder => c) ω ∂disorderLaw) = _
      calc
        _ = (∫ ω, ((fun ω => |A ω|) + (fun ω => |B ω|)) ω ∂disorderLaw) +
              (∫ ω, (fun _ : Disorder => c) ω ∂disorderLaw) :=
          integral_add (hAabs.add hBabs) (integrable_const c)
        _ = ((∫ ω, |A ω| ∂disorderLaw) + (∫ ω, |B ω| ∂disorderLaw)) + |C| := by
          change (∫ ω, |A ω| + |B ω| ∂disorderLaw) +
              (∫ ω, c ∂disorderLaw) = _
          rw [hab, hc]
    calc
      _ ≤ ∫ ω, |A ω| + |B ω| + |C| ∂disorderLaw := by simpa [q] using hmono
      _ = ((∫ ω, |A ω| ∂disorderLaw) + (∫ ω, |B ω| ∂disorderLaw)) + |C| := hsplit
      _ ≤ (|β| + β ^ 2 / 2) + Real.sqrt (β ^ 2 + β ^ 4 / 4) + β ^ 2 / 2 := by
        exact add_le_add (add_le_add hA.2 hB.2) hC
      _ = _ := by ring

/-- A compact smooth test multiplies a uniform pointwise L¹ bound by its integral norm. -/
theorem tested_eLpNorm_one_le (E : Plane → Disorder → ℝ)
    (φ : TestFn) (B : ℝ) (hm : Measurable (Function.uncurry E))
    (hi : ∀ x, Integrable (E x) disorderLaw)
    (hb : ∀ x, (∫ ω, |E x ω| ∂disorderLaw) ≤ B) :
    eLpNorm (fun ω => ∫ x, φ x * E x ω) 1 disorderLaw ≤
      ENNReal.ofReal ((∫ x, |φ x|) * B) := by
  let F : Plane × Disorder → ℝ := fun p => φ p.1 * E p.1 p.2
  have hF : Measurable F := (φ.continuous.measurable.comp measurable_fst).mul hm
  have hφ : Integrable (fun x => |φ x|) :=
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs
  have hs (x : Plane) : Integrable (fun ω => F (x, ω)) disorderLaw :=
    (hi x).const_mul (φ x)
  have hmean (x : Plane) : (∫ ω, ‖F (x, ω)‖ ∂disorderLaw) =
      |φ x| * ∫ ω, |E x ω| ∂disorderLaw := by
    simp only [F, Real.norm_eq_abs, abs_mul, integral_const_mul]
  have hmajor (x : Plane) : ‖∫ ω, ‖F (x, ω)‖ ∂disorderLaw‖ ≤ |φ x| * B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hmean]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  have hmarg : Integrable (fun x => ∫ ω, ‖F (x, ω)‖ ∂disorderLaw) :=
    (hφ.mul_const B).mono'
      hF.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (Eventually.of_forall hmajor)
  have hprod : Integrable F (volume.prod disorderLaw) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hs, hmarg⟩
  have htested : Integrable (fun ω => ∫ x, φ x * E x ω) disorderLaw :=
    hprod.integral_prod_right
  have habsInt : Integrable (fun ω => ∫ x, ‖F (x, ω)‖) disorderLaw :=
    hprod.norm.integral_prod_right
  have hnorm : (∫ ω, ‖∫ x, φ x * E x ω‖ ∂disorderLaw) ≤
      (∫ x, |φ x|) * B := by
    calc
      _ ≤ ∫ ω, (∫ x, ‖F (x, ω)‖) ∂disorderLaw :=
        integral_mono_ae htested.norm habsInt
          (Eventually.of_forall fun _ => norm_integral_le_integral_norm _)
      _ = ∫ x, ∫ ω, ‖F (x, ω)‖ ∂disorderLaw :=
        (integral_integral_swap hprod.norm).symm
      _ ≤ ∫ x, |φ x| * B := integral_mono_ae hmarg (hφ.mul_const B)
        (Eventually.of_forall fun x => by
          change (∫ ω, ‖F (x, ω)‖ ∂disorderLaw) ≤ |φ x| * B
          rw [hmean]
          exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))
      _ = _ := integral_mul_const _ _
  rw [eLpNorm_one_eq_lintegral_eNorm htested.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm htested]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- The exact reflected-clock error is jointly measurable in position and disorder. -/
theorem measurable_kpzLattice_exactReverse_error (ϑ : ℝ) {N m L : ℕ}
    (hN : 0 < N) (hm : 1 ≤ m) (hmEven : Even m) (hLEven : Even L) (hmL : m ≤ L)
    (h₀ : Plane →ᵇ ℝ) :
    Measurable (fun p : Plane × Disorder =>
      kpzLattice ϑ N ((m : ℝ) / N) h₀ p.1 p.2 -
        kpzLatticeReversed ϑ N (((L - m : ℕ) : ℝ) / N) ((L : ℝ) / N) h₀ p.1
          (PolymerCalculus.reversedDisorder L p.2)) := by
  let β := criticalBeta ϑ N
  let f : Site → ℝ := cellAverage N (fun y => Real.exp (h₀ y))
  let ξ : Disorder → Disorder := fun ω =>
    Smoothing.shiftEnvironment (L - m) (PolymerCalculus.reversedDisorder L ω)
  let A : Site → Disorder → ℝ := fun z ω =>
    β * ω (m, z) - β ^ 2 / 2 +
      (Real.log (profileP2Fun 0 (m - 1) m (endpointDist β (m - 1) z (ξ ω)) f (ξ ω)) -
        Real.log (profileP2Fun β (m - 1) m (endpointDist β (m - 1) z (ξ ω)) f (ξ ω))) +
      ((∫ ζ, Real.log (pointToPlane β 0 m 0 ζ) ∂disorderLaw) -
        kpzLatticeCentring ϑ N ((m : ℝ) / N))
  have hξ : Measurable ξ := (Smoothing.measurable_shiftEnvironment _).comp
    (PolymerCalculus.measurePreserving_reversedDisorder L).measurable
  have hA (z : Site) : Measurable (A z) := by
    have hη (w : Site) : Measurable (fun ω => endpointDist β (m - 1) z (ξ ω) w) :=
      (Polymer.measurable_endpointDist β (m - 1) z w).comp hξ
    have hprof (γ : ℝ) := Smoothing.measurable_profileP2Fun_param γ (m - 1) m f hη hξ
    exact (((measurable_pi_apply (m, z)).const_mul β).sub_const _).add
      ((hprof 0).log.sub (hprof β).log) |>.add_const _
  have hsite : Measurable (fun p : Site × Disorder => A p.1 p.2) :=
    measurable_from_prod_countable_right hA
  have hmap : Measurable (fun p : Plane × Disorder =>
      (latticePoint N p.1, p.2)) :=
    ((measurable_latticePoint N).comp measurable_fst).prodMk measurable_snd
  convert hsite.comp hmap using 1
  funext p
  exact kpzLattice_sub_exactReverseField_eq ϑ hN hm hmEven hLEven hmL h₀ p.1 p.2

end Critical2DKPZ.LocalSobolev

end
