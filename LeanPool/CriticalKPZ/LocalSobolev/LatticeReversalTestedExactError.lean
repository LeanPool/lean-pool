/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.LocalSobolev.LatticeReversalPointwiseL1
public import LeanPool.CriticalPolymerMoments.PolymerCalculus.Clocks
public import Mathlib.Tactic


/-! # Tested lattice reversal error at the exact reflected clock -/

open EhrhardGaussian


@[expose] public noncomputable section
namespace Critical2DKPZ.LocalSobolev
open MeasureTheory Filter
open scoped BoundedContinuousFunction Topology

private theorem kpzLattice_eq_of_clock_eq (ϑ : ℝ) (N : ℕ) (a b : ℝ)
    (h : evenCeil (N * a) = evenCeil (N * b)) (h₀ : Plane →ᵇ ℝ) (x : Plane) (ω : Disorder) :
    kpzLattice ϑ N a h₀ x ω = kpzLattice ϑ N b h₀ x ω := by
  simp only [kpzLattice, kpzLatticeCentring, rescaledP2P, h]

private theorem eventually_exact_error_control (ϑ t T : ℝ)
    (ht : 0 < t) (htT : t ≤ T) (h₀ : Plane →ᵇ ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let m := evenCeil ((N : ℝ) * t)
      let L := evenCeil ((N : ℝ) * T)
      let E : Plane → Disorder → ℝ := fun x ω => kpzLattice ϑ N t h₀ x ω -
        kpzLatticeReversed ϑ N (((L - m : ℕ) : ℝ) / N) ((L : ℝ) / N) h₀ x
          (PolymerCalculus.reversedDisorder L ω)
      Measurable (Function.uncurry E) ∧ ∀ x,
        Integrable (fun ω => |E x ω|) disorderLaw ∧
        (∫ ω, |E x ω| ∂disorderLaw) ≤
          |criticalBeta ϑ N| + (criticalBeta ϑ N) ^ 2 +
            Real.sqrt ((criticalBeta ϑ N) ^ 2 + (criticalBeta ϑ N) ^ 4 / 4) := by
  have hcent := Critical2DKPZ.Assembly.kpzLatticeCentring_sub_logPointToPlane_le ϑ t ht
  filter_upwards [eventually_ge_atTop 1, hcent] with N hN hcentN
  dsimp only
  let m := evenCeil ((N : ℝ) * t)
  let L := evenCeil ((N : ℝ) * T)
  have hNpos : 0 < N := by omega
  have hmEven : Even m := evenCeil_even _
  have hLEven : Even L := evenCeil_even _
  have hmL : m ≤ L := evenCeil_mono (mul_le_mul_of_nonneg_left htT (Nat.cast_nonneg N))
  have hm : 1 ≤ m := by
    have hpos : 0 < (N : ℝ) * t := mul_pos (by exact_mod_cast hNpos) ht
    have hle := le_evenCeil ((N : ℝ) * t)
    have hcast : (0 : ℝ) < m := lt_of_lt_of_le hpos hle
    exact_mod_cast hcast
  have hclock : evenCeil ((N : ℝ) * ((m : ℝ) / N)) = m :=
    Critical2DKPZ.SHF.Symmetries.evenCeil_scaled_nat_div hNpos hmEven
  have hfield (x : Plane) (ω : Disorder) :
      kpzLattice ϑ N ((m : ℝ) / N) h₀ x ω = kpzLattice ϑ N t h₀ x ω :=
    kpzLattice_eq_of_clock_eq ϑ N _ t hclock h₀ x ω
  have hcenterEq : kpzLatticeCentring ϑ N ((m : ℝ) / N) = kpzLatticeCentring ϑ N t := by
    simp only [kpzLatticeCentring, rescaledP2P, hclock]
    rfl
  have hc : |kpzLatticeCentring ϑ N ((m : ℝ) / N) -
      ∫ ζ, Real.log (pointToPlane (criticalBeta ϑ N) 0 m 0 ζ) ∂disorderLaw| ≤
        (criticalBeta ϑ N) ^ 2 / 2 := by
    rw [hcenterEq]
    exact hcentN
  refine ⟨?_, fun x => ?_⟩
  · convert measurable_kpzLattice_exactReverse_error ϑ hNpos hm hmEven hLEven hmL h₀ using 1
    funext p
    dsimp only [Function.uncurry]
    rw [hfield]
  · simpa only [hfield] using
      integral_abs_kpzLattice_sub_exactReverseField_le ϑ hNpos hm hmEven hLEven hmL h₀ x hc

/-- Testing the exact reflected-clock lattice reversal error against a compact smooth
function gives an L¹ error tending to zero. Integrability is supplied by the
pointwise error bound and the product-integrability argument in `tested_eLpNorm_one_le`. -/
theorem tendsto_eLpNorm_tested_exactReverseField_error (ϑ t T : ℝ)
    (ht : 0 < t) (htT : t ≤ T) (h₀ : Plane →ᵇ ℝ) (φ : TestFn) :
    Tendsto (fun N : ℕ => eLpNorm (fun ω : Disorder =>
      ∫ x, φ x * (kpzLattice ϑ N t h₀ x ω -
        kpzLatticeReversed ϑ N
          (((evenCeil ((N : ℝ) * T) - evenCeil ((N : ℝ) * t) : ℕ) : ℝ) /
            (N : ℝ))
          (((evenCeil ((N : ℝ) * T) : ℕ) : ℝ) / (N : ℝ)) h₀ x
          (PolymerCalculus.reversedDisorder (evenCeil ((N : ℝ) * T)) ω)))
      1 disorderLaw) atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun N => |criticalBeta ϑ N| + (criticalBeta ϑ N) ^ 2 +
    Real.sqrt ((criticalBeta ϑ N) ^ 2 + (criticalBeta ϑ N) ^ 4 / 4)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => |b| + b ^ 2 + Real.sqrt (b ^ 2 + b ^ 4 / 4)) := by
      fun_prop
    have hh := hc.continuousAt.tendsto.comp
      (Critical2DKPZ.SHF.Moments.tendsto_criticalBeta_zero ϑ)
    convert hh using 1
    · rfl
    · norm_num
  have hbound := eventually_exact_error_control ϑ t T ht htT h₀
  have hlim : Tendsto (fun N => ENNReal.ofReal ((∫ x, |φ x|) * R N)) atTop (𝓝 0) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hR.const_mul (∫ x, |φ x|))
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hbound] with N hN
  have hsec (x : Plane) := hN.1.comp
    (show Measurable (fun ω : Disorder => (x, ω)) from measurable_const.prodMk measurable_id)
  exact tested_eLpNorm_one_le _ φ (R N) hN.1
    (fun x => (integrable_norm_iff (hsec x).aestronglyMeasurable).mp (by
      simpa only [Function.comp_def, Function.uncurry, Real.norm_eq_abs] using (hN.2 x).1))
    (fun x => (hN.2 x).2)

end Critical2DKPZ.LocalSobolev
