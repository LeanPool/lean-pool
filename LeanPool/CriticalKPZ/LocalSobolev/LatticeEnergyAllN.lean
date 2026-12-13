/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.LocalSobolev.LatticeMoment
public import LeanPool.CriticalKPZ.Analysis.Sobolev.FunctionBound
public import LeanPool.CriticalKPZ.Analysis.Sobolev.LocalizedMoment
import LeanPool.CriticalKPZ.LocalSobolev.DistributionValuedLimits
import LeanPool.CriticalPolymerMoments.Gaussian.DisorderLaws
import Mathlib.Tactic


/-! # Fixed-index and all-index lattice local-energy bounds -/

open EhrhardGaussian


@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction ENNReal

namespace Critical2DKPZ.LocalSobolev

private theorem kpzLattice_uniform_secondMoment_fixed (ϑ : ℝ) (N : ℕ) (t : ℝ)
    (ht : 0 < t) (h₀ : Plane →ᵇ ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : Plane,
      (∫⁻ ω, ENNReal.ofReal (kpzLattice ϑ N t h₀ x ω ^ 2) ∂disorderLaw) ≤ C := by
  by_cases hN : N = 0
  · subst N
    refine ⟨0, by simp, ?_⟩
    intro x
    have hzero (ω : Disorder) : kpzLattice ϑ 0 t h₀ x ω = 0 := by
      simp [kpzLattice, kpzLatticeCentring, rescaledP2P]
    simp [hzero]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have htime : 0 < (N : ℝ) * t := mul_pos (by exact_mod_cast hNpos) ht
    have hnt : 1 ≤ evenCeil ((N : ℝ) * t) := by
      have hceil : 1 ≤ ⌈((N : ℝ) * t) / 2⌉₊ :=
        Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
      unfold evenCeil
      omega
    obtain ⟨Cflat, hCflat, hflat⟩ := kpzLattice_flat_uniform_secondMoment ϑ hNpos hnt
    let c : ℝ := ‖h₀‖
    let C : ℝ≥0∞ := 2 * (Cflat + ENNReal.ofReal (c ^ 2))
    have hC : C < ⊤ := by
      dsimp [C]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr
        ⟨hCflat, ENNReal.ofReal_lt_top⟩)
    refine ⟨C, hC, ?_⟩
    intro x
    have hpoint (ω : Disorder) :
        ENNReal.ofReal (kpzLattice ϑ N t h₀ x ω ^ 2) ≤
          2 * (ENNReal.ofReal (kpzLattice ϑ N t 0 x ω ^ 2) +
            ENNReal.ofReal (c ^ 2)) := by
      have habs : |kpzLattice ϑ N t h₀ x ω| ≤
          |kpzLattice ϑ N t 0 x ω| + c := by
        calc
          |kpzLattice ϑ N t h₀ x ω| =
              |(kpzLattice ϑ N t h₀ x ω - kpzLattice ϑ N t 0 x ω) +
                kpzLattice ϑ N t 0 x ω| := by
                  congr 1
                  ring
          _ ≤ |kpzLattice ϑ N t h₀ x ω - kpzLattice ϑ N t 0 x ω| +
              |kpzLattice ϑ N t 0 x ω| := abs_add_le _ _
          _ ≤ |kpzLattice ϑ N t 0 x ω| + c := by
            have hshift :
                |kpzLattice ϑ N t h₀ x ω - kpzLattice ϑ N t 0 x ω| ≤ c := by
              simpa [c] using kpzLattice_initialShift_bound ϑ hNpos t h₀ x ω
            calc
              _ = |kpzLattice ϑ N t 0 x ω| +
                  |kpzLattice ϑ N t h₀ x ω - kpzLattice ϑ N t 0 x ω| := by ac_rfl
              _ ≤ |kpzLattice ϑ N t 0 x ω| + c := by nlinarith [hshift]
      have hc : 0 ≤ c := norm_nonneg _
      have hsq : kpzLattice ϑ N t h₀ x ω ^ 2 ≤
          2 * (kpzLattice ϑ N t 0 x ω ^ 2 + c ^ 2) := by
        have hupperSq : |kpzLattice ϑ N t h₀ x ω| ^ 2 ≤
            (|kpzLattice ϑ N t 0 x ω| + c) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) hc)).2 habs
        calc
          _ = |kpzLattice ϑ N t h₀ x ω| ^ 2 := (sq_abs _).symm
          _ ≤ (|kpzLattice ϑ N t 0 x ω| + c) ^ 2 := hupperSq
          _ ≤ 2 * (|kpzLattice ϑ N t 0 x ω| ^ 2 + c ^ 2) := by
            nlinarith [sq_nonneg (|kpzLattice ϑ N t 0 x ω| - c)]
          _ = 2 * (kpzLattice ϑ N t 0 x ω ^ 2 + c ^ 2) := by rw [sq_abs]
      calc
        _ ≤ ENNReal.ofReal
            (2 * (kpzLattice ϑ N t 0 x ω ^ 2 + c ^ 2)) := ENNReal.ofReal_le_ofReal hsq
        _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          norm_num
    calc
      _ ≤ ∫⁻ ω, 2 * (ENNReal.ofReal (kpzLattice ϑ N t 0 x ω ^ 2) +
          ENNReal.ofReal (c ^ 2)) ∂disorderLaw := by
            apply lintegral_mono
            intro ω
            exact hpoint ω
      _ = 2 * (∫⁻ ω, ENNReal.ofReal (kpzLattice ϑ N t 0 x ω ^ 2) ∂disorderLaw +
          ENNReal.ofReal (c ^ 2)) := by
            rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
              lintegral_add_right _ (measurable_const :
                Measurable (fun _ : Disorder => ENNReal.ofReal (c ^ 2)))]
            simp
      _ ≤ C := by
        dsimp [C]
        gcongr
        exact hflat x

theorem kpzLattice_expected_localEnergy_lt_top (ϑ : ℝ) (N : ℕ) (t : ℝ)
    (ht : 0 < t) (h₀ : Plane →ᵇ ℝ) {a : ℝ} (ha : 0 ≤ a) (χ : TestFn) :
    (∫⁻ ω, localNegSobolevSq a
      (Distribution.ofFun ⊤ (fun x => kpzLattice ϑ N t h₀ x ω) volume ⊤) χ
        ∂disorderLaw) < ⊤ := by
  obtain ⟨C, hC, hXC⟩ := kpzLattice_uniform_secondMoment_fixed ϑ N t ht h₀
  let X : Disorder → Plane → ℝ := fun ω x => kpzLattice ϑ N t h₀ x ω
  have hX : Measurable (fun q : Disorder × Plane => X q.1 q.2) :=
    measurable_kpzLattice_joint ϑ N t h₀
  let f : Disorder × Plane → ℝ≥0∞ := fun q => ENNReal.ofReal ((χ q.2 * X q.1 q.2) ^ 2)
  have hχmeas : Measurable (fun q : Disorder × Plane => χ q.2) :=
    χ.continuous.measurable.comp measurable_snd
  have hf : Measurable f := by
    apply ENNReal.measurable_ofReal.comp
    exact (hχmeas.mul hX).pow_const 2
  obtain ⟨B, hB0, hBχ, hBint⟩ := testFn_norm_data χ
  let Mχ : ℝ≥0∞ := ∫⁻ x : Plane, ENNReal.ofReal ‖χ x‖
  have hMχtop : Mχ < ⊤ := by
    have heq : Mχ = ENNReal.ofReal (∫ x : Plane, ‖χ x‖) := by
      dsimp [Mχ]
      simpa only [Real.norm_eq_abs] using
        (ofReal_integral_eq_lintegral_ofReal hBint
          (Filter.Eventually.of_forall fun x => norm_nonneg (χ x))).symm
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hχsq :
      (∫⁻ x : Plane, ENNReal.ofReal (χ x ^ 2)) ≤ ENNReal.ofReal B * Mχ := by
    calc
      _ ≤ ∫⁻ x : Plane, ENNReal.ofReal B * ENNReal.ofReal ‖χ x‖ := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal (χ x ^ 2) ≤
          ENNReal.ofReal B * ENNReal.ofReal ‖χ x‖
        rw [← ENNReal.ofReal_mul hB0]
        apply ENNReal.ofReal_le_ofReal
        have habs : |χ x| ≤ B := by simpa only [Real.norm_eq_abs] using hBχ x
        have hbound : χ x ^ 2 ≤ B * |χ x| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (χ x)]
        simpa [Real.norm_eq_abs, mul_comm] using hbound
      _ = ENNReal.ofReal B * Mχ := by
        dsimp [Mχ]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hχsqtop : (∫⁻ x : Plane, ENNReal.ofReal (χ x ^ 2)) < ⊤ := by
    exact lt_of_le_of_lt hχsq
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMχtop)
  have hinner (x : Plane) :
      (∫⁻ ω, f (ω, x) ∂disorderLaw) ≤ ENNReal.ofReal (χ x ^ 2) * C := by
    have hfactor : (fun ω : Disorder => f (ω, x)) = fun ω =>
        ENNReal.ofReal (χ x ^ 2) * ENNReal.ofReal (X ω x ^ 2) := by
      funext ω
      simp [f, mul_pow, ENNReal.ofReal_mul (sq_nonneg (χ x))]
    rw [hfactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ = (∫⁻ ω, ENNReal.ofReal (X ω x ^ 2) ∂disorderLaw) *
          ENNReal.ofReal (χ x ^ 2) := by rw [mul_comm]
      _ ≤ C * ENNReal.ofReal (χ x ^ 2) := mul_le_mul_left (hXC x) _
      _ = _ := by rw [mul_comm]
  have hlocal (ω : Disorder) :
      localNegSobolevSq a (Distribution.ofFun ⊤ (X ω) volume ⊤) χ ≤
        ∫⁻ x : Plane, f (ω, x) := by
    exact localNegSobolevSq_ofFun_le_lintegral ha
      (kpzLattice_locallyIntegrable ϑ N t h₀ ω) χ
  calc
    _ ≤ ∫⁻ ω, ∫⁻ x : Plane, f (ω, x) ∂volume ∂disorderLaw := by
      apply lintegral_mono
      intro ω
      exact hlocal ω
    _ = ∫⁻ x : Plane, ∫⁻ ω, f (ω, x) ∂disorderLaw ∂volume := by
      have hfun : (Function.uncurry (fun ω : Disorder => fun x : Plane => f (ω, x))) = f := by
        funext p
        rfl
      rw [lintegral_lintegral_swap (hfun ▸ hf.aemeasurable)]
    _ ≤ ∫⁻ x : Plane, ENNReal.ofReal (χ x ^ 2) * C := by
      apply lintegral_mono
      intro x
      exact hinner x
    _ < ⊤ := by
      have hEq : (∫⁻ x : Plane, ENNReal.ofReal (χ x ^ 2) * C) =
          C * ∫⁻ x : Plane, ENNReal.ofReal (χ x ^ 2) := by
        calc
          _ = ∫⁻ x : Plane, C * ENNReal.ofReal (χ x ^ 2) := by
            congr 1
            funext x
            exact mul_comm _ _
          _ = _ := lintegral_const_mul' _ _ hC.ne
      rw [hEq]
      exact ENNReal.mul_lt_top hC hχsqtop

/-- The lattice field has a uniform bound on expected local negative Sobolev energy at every index.
-/
theorem kpzLattice_negSobolev_moment_le_allN_of (hVD : Smoothing.PropVDBound) (ϑ : ℝ)
    {t : ℝ} (ht : 0 < t) (h₀ : Plane →ᵇ ℝ) {a : ℝ} (ha : 0 < a) (χ : TestFn) :
    ∃ C : ℝ, ∀ N : ℕ,
      (∫⁻ ω, localNegSobolevSq a
        (Distribution.ofFun ⊤ (fun x => kpzLattice ϑ N t h₀ x ω) volume ⊤) χ
          ∂disorderLaw) ≤ ENNReal.ofReal C := by
  classical
  let E : ℕ → ℝ≥0∞ := fun N =>
    ∫⁻ ω, localNegSobolevSq a
      (Distribution.ofFun ⊤ (fun x => kpzLattice ϑ N t h₀ x ω) volume ⊤) χ
        ∂disorderLaw
  have hEfinite (N : ℕ) : E N < ⊤ := by
    exact kpzLattice_expected_localEnergy_lt_top ϑ N t ht h₀ ha.le χ
  obtain ⟨Ceventual, hCeventual⟩ := kpzLattice_negSobolev_moment_le_of hVD ϑ
    ht h₀ ha χ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hCeventual
  let Cearly : ℝ := ∑ N ∈ Finset.range N₀, (E N).toReal
  let C : ℝ := max Ceventual 0 + Cearly
  have hCearly_nonneg : 0 ≤ Cearly := by
    dsimp [Cearly]
    apply Finset.sum_nonneg
    intro N hN
    exact ENNReal.toReal_nonneg
  refine ⟨C, fun N => ?_⟩
  by_cases hlarge : N₀ ≤ N
  · have heventual : E N ≤ ENNReal.ofReal Ceventual := by
      simpa [E] using hN₀ N hlarge
    exact heventual.trans (ENNReal.ofReal_le_ofReal (by
      dsimp [C]
      linarith [le_max_left Ceventual 0, hCearly_nonneg]))
  · have hsmall : N < N₀ := Nat.lt_of_not_ge hlarge
    have hsum : (E N).toReal ≤ Cearly := by
      dsimp [Cearly]
      exact Finset.single_le_sum (f := fun j => (E j).toReal)
        (fun j hj => ENNReal.toReal_nonneg) (Finset.mem_range.mpr hsmall)
    have hErepr : E N = ENNReal.ofReal (E N).toReal :=
      (ENNReal.ofReal_toReal (ne_of_lt (hEfinite N))).symm
    change E N ≤ ENNReal.ofReal C
    rw [hErepr]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    linarith [hsum, hCearly_nonneg, le_max_right Ceventual 0]

end Critical2DKPZ.LocalSobolev

end
