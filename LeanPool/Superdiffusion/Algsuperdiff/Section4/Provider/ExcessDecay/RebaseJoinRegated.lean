/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

public import LeanPool.Superdiffusion.Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicProviderFinalInterior
public import LeanPool.Superdiffusion.Algsuperdiff.Section4.Provider.ExcessDecay.RebaseEpsilon
public import LeanPool.Superdiffusion.Algsuperdiff.Section4.Provider.ExcessDecay.RebaseWeakening

/-!
# RebaseJoinRegated

Ported from scottnarmstrong/Superdiffusion at 7f20476385d4af418f110303085ad0740c9eba46.
Module imports, support namespace and local option directives adapted for Lean Pool.
-/

@[expose] public section


/-!
# The re-gated provider assembly, the outer join

**This module is a conditional A, not a source-node closure.**  It is
The outer join re-cut at the frozen statement
(`Algsuperdiff/Section4/Provider/ExcessDecay/ProviderEpsFree.lean`, read for
the byte-verification, never imported).  **Exactly two** literals of the
display sit at the statement's own existential `C` rather than at `(1/2)`: the
hoisted funding line's threshold `C⁻¹ s⁴` and the **general** clause's
good-event threshold `C⁻¹ s⁴`.  The **interior** clause's event stays at
`(1/2)`.

## Why this is a re-cut and not a composition

`hgen` is a *hypothesis*, and both of those thresholds sit inside its own
hypotheses: `hgen` is funded less and gated on a smaller event, i.e. it is a
**weaker** caller obligation than the `(1/2)`-gated join's.  A weaker hypothesis
cannot be fed to that theorem, so its script is re-run, and the two
back-ports appear where the constants are chosen:

* the interior clause (`exists_interiorClause_anchorShape`, gated at `(1/2)`)
  is funded from the `C⁻¹ s⁴` line through `clauseEpsilon_le_half`;
* the caller's `hgen` is funded through `clauseEpsilon_anti` at its own constant;
* the conclusion's `C⁻¹ s⁴` event is pushed into `hgen`'s (larger) one by the
  proved `GoodEvents.goodEventAt_mono_ep`.

The joint constant is `max (max C_gen C_int) 2`: the `2` is exactly what makes
`C⁻¹ s⁴ ≤ 1/2` on the anchor's own range `s ≤ 1`.

## What the module discharges, unconditionally

* the **outer join**: the two clauses under one existential constant;
* the **a.e. layer**: the two almost-sure statements intersected;
* the **`ℝ≥0∞` shell** of both clauses;
* the **binder weakening** `n + 3 ≤ m ⟹ n + 2 ≤ m` at the interior-instance
  call;
* the **`ε`-back-ports** at both thresholds.

## The caller obligation `hgen`, in words

On the anchor's own binders, funded at `γ|log γ|² ≤ (s/8)^{3/2} c⋆² · C⁻¹ s⁴`,
and on the good event `𝒢(n+3, z; s/8, C⁻¹ s⁴)`, almost surely,

```text
  ‖u − v‖_{L²(x+□_n)}
      ≤ C ( s^{-4} 𝓔_{s/8}(z+□_{n+3}) ( ‖u − (u)_{W'}‖_{L²(W')}
                                        + s^{-3/2} 3^n |(∇h)_W| )
          + s^{-7}  σ_n^{-1} 3^{(1+s)n} [g]_{H^s(W')}
          + s^{-6}          3^{(1+s)n} [∇h]_{H^s(W')}
          + s^{-6}          3^n        ‖∇h‖_{L²(W')} ) ,
      W = (z + □_{n+2}) ∩ □_m ,   W' = (z + □_{n+3}) ∩ □_m ,
```

with every carrier the frozen statement's own, including its two deliberate
asymmetries: the in-bracket `∇h` average stays at `W` (not `W'`), and the
interior clause's slot, gate, flux index and `(1/2)` event all stay at `n+2`.

## References

* ABK26, `l.harmonic.approximation.good.scales`; the frozen block of
  `Algsuperdiff/Section4/Provider/ExcessDecay/ProviderEpsFree.lean`.
-/

namespace Algsuperdiff.Section4.Provider.ExcessDecay

open Algsuperdiff.Section3
open HCPolySupport MeasureTheory
open scoped ENNReal

noncomputable section

/-- Nonnegative profiles may price the final gradient leg of a comparison estimate. -/
abbrev GradientWeight (d : ℕ) :=
  ABKModel d → ℤ → ℤ → {t : ℝ // 0 < t} → HCPolySupport.Vec d → Cutoff.CutoffSample d → ℝ

/-- The real-valued general clause with a general gradient weight:
hypothesis `hgen` of
`exists_harmonicApproximation_provider_of_generalClauseReal_with_gradientWeight`. -/
abbrev GeneralClauseRealWithGradientWeight
    (d : ℕ) (gradientWeight : GradientWeight d) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (s : ℝ), s ∈ Set.Icc (64 * M.gamma) 1 →
      M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) →
      M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
          Real.rpow (s / 8) (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) * (C⁻¹ * s ^ (4 : ℕ)) →
      ∀ hs : 0 < s,
      ∀ L m n : ℤ, m ≤ L → n + 3 ≤ m →
        ∀ x z : HCPolySupport.Vec d,
          x ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
          z ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
          (fun y => x + y) '' HCPolySupport.openCubeSet (HCPolySupport.originCube d n) ⊆
            ((fun y => z + y) ''
                HCPolySupport.openCubeSet (HCPolySupport.originCube d (n + 1))) ∩
              HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
          ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
            omega ∈ Algsuperdiff.Frozen.Section4.goodEventAt M
                (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 3) z
                ⟨s / 8, by linarith only [hs]⟩ (C⁻¹ * s ^ (4 : ℕ)) →
              ∀ (u h : HCPolySupport.H1Function
                    (HCPolySupport.openCubeSet (HCPolySupport.originCube d m)))
                (g : HCPolySupport.Vec d → HCPolySupport.Vec d),
                Algsuperdiff.Section4.Support.IsDirichletSolutionOn
                    (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                    (HCPolySupport.originCube d m) u h g →
                MeasureTheory.MemLp g 2
                    (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 g) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 h.grad) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                ∀ (v : HCPolySupport.H1Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)))
                  (w : HCPolySupport.H10Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n))),
                  Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)) v →
                  (∀ y, v.toFun y = u.toFun y - w.toH1Function.toFun y) →
                  (∀ y, v.grad y = u.grad y - w.toH1Function.grad y) →
                    (MeasureTheory.eLpNorm (fun y => u.toFun y - v.toFun y) 2
                        (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                          ((fun y => x + y) ''
                            HCPolySupport.openCubeSet
                              (HCPolySupport.originCube d n)))).toReal ≤
                      C *
                        (Real.rpow s (-(4 : ℝ)) *
                              Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative
                                M L (n + 3) ⟨s / 8, by linarith only [hs]⟩
                                (Cutoff.translateCutoffSample z omega) *
                              ((MeasureTheory.eLpNorm
                                  (fun y =>
                                    u.toFun y -
                                      HCPolySupport.volumeAverage
                                        (((fun y' => z + y') ''
                                            HCPolySupport.openCubeSet
                                              (HCPolySupport.originCube d (n + 3))) ∩
                                          HCPolySupport.openCubeSet
                                            (HCPolySupport.originCube d m))
                                        u.toFun)
                                  2
                                  (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                                    (((fun y' => z + y') ''
                                        HCPolySupport.openCubeSet
                                          (HCPolySupport.originCube d (n + 3))) ∩
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d m)))).toReal +
                                Real.rpow s (-(3 / 2 : ℝ)) * Real.rpow (3 : ℝ) (n : ℝ) *
                                  ‖HCPolySupport.volumeAverageVec
                                      (((fun y' => z + y') ''
                                          HCPolySupport.openCubeSet
                                            (HCPolySupport.originCube d (n + 2))) ∩
                                        HCPolySupport.openCubeSet
                                          (HCPolySupport.originCube d m))
                                      h.grad‖) +
                          Real.rpow s (-(7 : ℝ)) * (Annealed.sigmaBar M n : ℝ)⁻¹ *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ)) *
                              (Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                                (((fun y' => z + y') ''
                                    HCPolySupport.openCubeSet
                                      (HCPolySupport.originCube d (n + 3))) ∩
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d m)) s g).toReal +
                          Real.rpow s (-(6 : ℝ)) *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ)) *
                              (Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                                (((fun y' => z + y') ''
                                    HCPolySupport.openCubeSet
                                      (HCPolySupport.originCube d (n + 3))) ∩
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d m)) s h.grad).toReal +
                          Real.rpow s (-(6 : ℝ)) *
                              gradientWeight M L (n + 3) ⟨s / 8, by linarith only [hs]⟩ z omega *
                              Real.rpow (3 : ℝ) (n : ℝ) *
                              (MeasureTheory.eLpNorm h.grad 2
                                (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 3))) ∩
                                    HCPolySupport.openCubeSet
                                      (HCPolySupport.originCube d m)))).toReal)

/-- Join general and interior clauses with an arbitrary nonnegative gradient weight. -/
theorem exists_harmonicApproximation_provider_of_generalClauseReal_with_gradientWeight (d : ℕ)
    (gradientWeight : GradientWeight d)
    (hweight : ∀ M L j t z omega, 0 ≤ gradientWeight M L j t z omega)
    (hgen : GeneralClauseRealWithGradientWeight d gradientWeight) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (s : ℝ), s ∈ Set.Icc (64 * M.gamma) 1 →
        M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) →
        M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
            Real.rpow (s / 8) (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) * (C⁻¹ * s ^ (4 : ℕ)) →
        ∀ hs : 0 < s,
        ∀ L m n : ℤ, m ≤ L → n + 3 ≤ m →
          ∀ x z : HCPolySupport.Vec d,
            x ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
            z ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
            (fun y => x + y) '' HCPolySupport.openCubeSet (HCPolySupport.originCube d n) ⊆
              ((fun y => z + y) ''
                  HCPolySupport.openCubeSet (HCPolySupport.originCube d (n + 1))) ∩
                HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
            ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
              ∀ (u h : HCPolySupport.H1Function
                    (HCPolySupport.openCubeSet (HCPolySupport.originCube d m)))
                (g : HCPolySupport.Vec d → HCPolySupport.Vec d),
                Algsuperdiff.Section4.Support.IsDirichletSolutionOn
                    (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                    (HCPolySupport.originCube d m) u h g →
                MeasureTheory.MemLp g 2
                    (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 g) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 h.grad) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                ∀ (v : HCPolySupport.H1Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)))
                  (w : HCPolySupport.H10Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n))),
                  Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)) v →
                  (∀ y, v.toFun y = u.toFun y - w.toH1Function.toFun y) →
                  (∀ y, v.grad y = u.grad y - w.toH1Function.grad y) →
                  (Set.indicator
                        (Algsuperdiff.Frozen.Section4.goodEventAt M
                          (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 3) z
                          ⟨s / 8, by linarith only [hs]⟩ (C⁻¹ * s ^ (4 : ℕ)))
                        (fun _omega' =>
                          MeasureTheory.eLpNorm (fun y => u.toFun y - v.toFun y) 2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              ((fun y => x + y) ''
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d n))))
                        omega ≤
                      ENNReal.ofReal
                          (C * Real.rpow s (-(4 : ℝ)) *
                            Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative M L
                              (n + 3) ⟨s / 8, by linarith only [hs]⟩
                              (Cutoff.translateCutoffSample z omega)) *
                        (MeasureTheory.eLpNorm
                            (fun y =>
                              u.toFun y -
                                HCPolySupport.volumeAverage
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 3))) ∩
                                    HCPolySupport.openCubeSet (HCPolySupport.originCube d m))
                                  u.toFun)
                            2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 3))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) +
                          ENNReal.ofReal
                            (Real.rpow s (-(3 / 2 : ℝ)) *
                              Real.rpow (3 : ℝ) (n : ℝ) *
                              ‖HCPolySupport.volumeAverageVec
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 2))) ∩
                                    HCPolySupport.openCubeSet (HCPolySupport.originCube d m))
                                  h.grad‖)) +
                        ENNReal.ofReal
                            (C * Real.rpow s (-(7 : ℝ)) *
                              (Annealed.sigmaBar M n : ℝ)⁻¹ *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ))) *
                          Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                            (((fun y' => z + y') ''
                                HCPolySupport.openCubeSet
                                  (HCPolySupport.originCube d (n + 3))) ∩
                              HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) s g +
                        ENNReal.ofReal
                            (C * Real.rpow s (-(6 : ℝ)) *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ))) *
                          Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                            (((fun y' => z + y') ''
                                HCPolySupport.openCubeSet
                                  (HCPolySupport.originCube d (n + 3))) ∩
                              HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) s
                            h.grad +
                        ENNReal.ofReal
                            (C * Real.rpow s (-(6 : ℝ)) *
                              gradientWeight M L (n + 3) ⟨s / 8, by linarith only [hs]⟩ z omega *
                              Real.rpow (3 : ℝ) (n : ℝ)) *
                          MeasureTheory.eLpNorm h.grad 2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 3))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m)))) ∧
                    ((((fun y' => z + y') ''
                            HCPolySupport.openCubeSet
                              (HCPolySupport.originCube d (n + 2))) ∩
                          frontier
                            (HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) =
                        ∅) →
                      Set.indicator
                          (Algsuperdiff.Frozen.Section4.goodEventAt M
                            (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 2) z
                            ⟨s / 8, by linarith only [hs]⟩ (1 / 2))
                          (fun _omega' =>
                            MeasureTheory.eLpNorm (fun y => u.toFun y - v.toFun y) 2
                              (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                                ((fun y => x + y) ''
                                  HCPolySupport.openCubeSet (HCPolySupport.originCube d n))))
                          omega ≤
                        ENNReal.ofReal
                            (C * Real.rpow s (-(4 : ℝ)) *
                              Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative M L
                                (n + 2) ⟨s / 8, by linarith only [hs]⟩
                                (Cutoff.translateCutoffSample z omega)) *
                          MeasureTheory.eLpNorm
                            (fun y =>
                              u.toFun y -
                                HCPolySupport.volumeAverage
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 2))) ∩
                                    HCPolySupport.openCubeSet (HCPolySupport.originCube d m))
                                  u.toFun)
                            2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 2))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) +
                          ENNReal.ofReal
                              (C * Real.rpow s (-(19 / 2 : ℝ)) *
                                (Annealed.sigmaBar M n : ℝ)⁻¹ *
                                Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ))) *
                            Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 2))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) s g)
    := by
  classical
  obtain ⟨CG, hCG, hG⟩ := hgen
  obtain ⟨CI, hCI, hI⟩ := exists_interiorClause_anchorShape d
  have hleG : CG ≤ max (max CG CI) 2 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hleI : CI ≤ max (max CG CI) 2 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hle2 : (2 : ℝ) ≤ max (max CG CI) 2 := le_max_right _ _
  have hCpos : (0 : ℝ) < max (max CG CI) 2 := lt_of_lt_of_le (by norm_num) hle2
  refine ⟨max (max CG CI) 2, hCpos, ?_⟩
  intro M s hsrange hregime hfund hs L m n hmL hnm x z hx hz hgeom
  have hnm2 : n + 2 ≤ m := by omega
  have hs1 : s ≤ 1 := hsrange.2
  have hep0 : (0 : ℝ) ≤ (max (max CG CI) 2)⁻¹ * s ^ (4 : ℕ) :=
    clauseEpsilon_nonneg hCpos hs.le
  have hephalf : (max (max CG CI) 2)⁻¹ * s ^ (4 : ℕ) ≤ 1 / 2 :=
    clauseEpsilon_le_half hle2 hs.le hs1
  have hepG : (max (max CG CI) 2)⁻¹ * s ^ (4 : ℕ) ≤ CG⁻¹ * s ^ (4 : ℕ) :=
    clauseEpsilon_anti hCG hleG hs.le
  filter_upwards [hG M s hsrange (regime_le_of_const_le hCG hleG hregime)
      (funding_le_of_epsilon_le hs hepG hfund) hs L m n hmL hnm x z hx hz hgeom,
    hI M s hsrange (regime_le_of_const_le hCI hleI hregime)
      (funding_le_of_epsilon_le hs hephalf hfund) hs L m n hmL hnm2 x z hx hz hgeom]
    with omega hgen' hint'
  intro u hdat g hsol hgL2 hgW hhW v w hharm hval hgrad
  have hEr : (0 : ℝ) ≤ Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative M L
      (n + 3) ⟨s / 8, by linarith only [hs]⟩ (Cutoff.translateCutoffSample z omega) :=
    Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative_nonneg _ _ _ _ _
  have hweight0 := hweight M L (n + 3) ⟨s / 8, by linarith only [hs]⟩ z omega
  have hEr2 : (0 : ℝ) ≤ Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative M L
      (n + 2) ⟨s / 8, by linarith only [hs]⟩ (Cutoff.translateCutoffSample z omega) :=
    Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative_nonneg _ _ _ _ _
  have hsg : (0 : ℝ) ≤ ((Annealed.sigmaBar M n : ℝ))⁻¹ :=
    inv_nonneg.mpr (Annealed.sigmaBar M n).2.le
  have hne : eLpNorm (fun y => u.toFun y - v.toFun y) 2
      (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
        ((fun y => x + y) '' openCubeSet (originCube d n))) ≠ ⊤ :=
    eLpNorm_ne_top_of_eq_h10 (volume_image_add_openCubeSet_ne_zero x (originCube d n)) w
      (fun y => by rw [hval y]; ring)
  refine ⟨?_, ?_⟩
  · refine indicator_le_of_mem ?_
    intro hmem
    have hmemG := Algsuperdiff.Section4.Provider.GoodEvents.goodEventAt_mono_ep M
      (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 3) z
      ⟨s / 8, by linarith only [hs]⟩ hep0 hepG hmem
    have hreal := hgen' hmemG u hdat g hsol hgL2 hgW hhW v w hharm hval hgrad
    have hb : (0 : ℝ) ≤ Real.rpow s (-(3 / 2 : ℝ)) * Real.rpow (3 : ℝ) (n : ℝ) *
        ‖HCPolySupport.volumeAverageVec
            ((((fun y' => z + y') '' openCubeSet (originCube d (n + 2)))) ∩
              openCubeSet (originCube d m)) hdat.grad‖ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (by norm_num) _))
        (norm_nonneg _)
    refine le_ofReal_mul_bracket_add_three hne
      (mul_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg hs.le _)) hEr) hb
      (mul_nonneg (mul_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg hs.le _)) hsg)
        (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg hs.le _))
        (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg (mul_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg hs.le _)) hweight0)
        (Real.rpow_nonneg (by norm_num) _)) ?_
    refine hreal.trans ?_
    refine le_trans (fourSummandBracket_absorb hleG ?_ ?_ ?_ ?_) (le_of_eq (by ring))
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) hEr)
        (add_nonneg ENNReal.toReal_nonneg hb)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) hsg)
        (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
        (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) hweight0)
        (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
  · intro hgate
    refine le_trans (hint' u hdat g hsol hgL2 hgW hhW v w hharm hval hgrad hgate) ?_
    refine two_summand_coeff_mono ?_ ?_
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hleI (Real.rpow_nonneg hs.le _)) hEr2
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hleI (Real.rpow_nonneg hs.le _)) hsg)
        (Real.rpow_nonneg (by norm_num) _)

/-- The real-valued general clause at the regated threshold:
hypothesis `hgen` of
`exists_harmonicApproximation_provider_of_generalClauseReal_regated`. -/
abbrev GeneralClauseRealRegated
    (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (M : ABKModel d) (s : ℝ), s ∈ Set.Icc (64 * M.gamma) 1 →
      M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) →
      M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
          Real.rpow (s / 8) (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) * (C⁻¹ * s ^ (4 : ℕ)) →
      ∀ hs : 0 < s,
      ∀ L m n : ℤ, m ≤ L → n + 3 ≤ m →
        ∀ x z : HCPolySupport.Vec d,
          x ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
          z ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
          (fun y => x + y) '' HCPolySupport.openCubeSet (HCPolySupport.originCube d n) ⊆
            ((fun y => z + y) ''
                HCPolySupport.openCubeSet (HCPolySupport.originCube d (n + 1))) ∩
              HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
          ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
            omega ∈ Algsuperdiff.Frozen.Section4.goodEventAt M
                (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 3) z
                ⟨s / 8, by linarith only [hs]⟩ (C⁻¹ * s ^ (4 : ℕ)) →
              ∀ (u h : HCPolySupport.H1Function
                    (HCPolySupport.openCubeSet (HCPolySupport.originCube d m)))
                (g : HCPolySupport.Vec d → HCPolySupport.Vec d),
                Algsuperdiff.Section4.Support.IsDirichletSolutionOn
                    (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                    (HCPolySupport.originCube d m) u h g →
                MeasureTheory.MemLp g 2
                    (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 g) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 h.grad) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                ∀ (v : HCPolySupport.H1Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)))
                  (w : HCPolySupport.H10Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n))),
                  Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)) v →
                  (∀ y, v.toFun y = u.toFun y - w.toH1Function.toFun y) →
                  (∀ y, v.grad y = u.grad y - w.toH1Function.grad y) →
                    (MeasureTheory.eLpNorm (fun y => u.toFun y - v.toFun y) 2
                        (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                          ((fun y => x + y) ''
                            HCPolySupport.openCubeSet
                              (HCPolySupport.originCube d n)))).toReal ≤
                      C *
                        (Real.rpow s (-(4 : ℝ)) *
                              Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative
                                M L (n + 3) ⟨s / 8, by linarith only [hs]⟩
                                (Cutoff.translateCutoffSample z omega) *
                              ((MeasureTheory.eLpNorm
                                  (fun y =>
                                    u.toFun y -
                                      HCPolySupport.volumeAverage
                                        (((fun y' => z + y') ''
                                            HCPolySupport.openCubeSet
                                              (HCPolySupport.originCube d (n + 3))) ∩
                                          HCPolySupport.openCubeSet
                                            (HCPolySupport.originCube d m))
                                        u.toFun)
                                  2
                                  (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                                    (((fun y' => z + y') ''
                                        HCPolySupport.openCubeSet
                                          (HCPolySupport.originCube d (n + 3))) ∩
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d m)))).toReal +
                                Real.rpow s (-(3 / 2 : ℝ)) * Real.rpow (3 : ℝ) (n : ℝ) *
                                  ‖HCPolySupport.volumeAverageVec
                                      (((fun y' => z + y') ''
                                          HCPolySupport.openCubeSet
                                            (HCPolySupport.originCube d (n + 2))) ∩
                                        HCPolySupport.openCubeSet
                                          (HCPolySupport.originCube d m))
                                      h.grad‖) +
                          Real.rpow s (-(7 : ℝ)) * (Annealed.sigmaBar M n : ℝ)⁻¹ *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ)) *
                              (Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                                (((fun y' => z + y') ''
                                    HCPolySupport.openCubeSet
                                      (HCPolySupport.originCube d (n + 3))) ∩
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d m)) s g).toReal +
                          Real.rpow s (-(6 : ℝ)) *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ)) *
                              (Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                                (((fun y' => z + y') ''
                                    HCPolySupport.openCubeSet
                                      (HCPolySupport.originCube d (n + 3))) ∩
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d m)) s h.grad).toReal +
                          Real.rpow s (-(6 : ℝ)) * Real.rpow (3 : ℝ) (n : ℝ) *
                              (MeasureTheory.eLpNorm h.grad 2
                                (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 3))) ∩
                                    HCPolySupport.openCubeSet
                                      (HCPolySupport.originCube d m)))).toReal)

/-- **The frozen block, from the proved interior chain and one real-valued
caller obligation.**

The conclusion is the frozen statement byte-for-byte (only the two
indicator binders `omega'` carry a leading underscore, forced by the
repository's zero-warning gate: the frozen file escapes the `unusedVariables`
linter only through its `sorry`).  The hypothesis `hgen` is a conditional A
obligation, not a premise of the pinned source statement. -/
theorem exists_harmonicApproximation_provider_of_generalClauseReal_regated (d : ℕ)
    (hgen : GeneralClauseRealRegated d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (s : ℝ), s ∈ Set.Icc (64 * M.gamma) 1 →
        M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) →
        M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
            Real.rpow (s / 8) (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) * (C⁻¹ * s ^ (4 : ℕ)) →
        ∀ hs : 0 < s,
        ∀ L m n : ℤ, m ≤ L → n + 3 ≤ m →
          ∀ x z : HCPolySupport.Vec d,
            x ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
            z ∈ HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
            (fun y => x + y) '' HCPolySupport.openCubeSet (HCPolySupport.originCube d n) ⊆
              ((fun y => z + y) ''
                  HCPolySupport.openCubeSet (HCPolySupport.originCube d (n + 1))) ∩
                HCPolySupport.openCubeSet (HCPolySupport.originCube d m) →
            ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
              ∀ (u h : HCPolySupport.H1Function
                    (HCPolySupport.openCubeSet (HCPolySupport.originCube d m)))
                (g : HCPolySupport.Vec d → HCPolySupport.Vec d),
                Algsuperdiff.Section4.Support.IsDirichletSolutionOn
                    (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                    (HCPolySupport.originCube d m) u h g →
                MeasureTheory.MemLp g 2
                    (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 g) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                MeasureTheory.MemLp (HCPolySupport.Gagliardo.gagliardoKernel s 2 h.grad) 2
                    (Algsuperdiff.Section4.Support.normalizedGagliardoMeasureOn
                      (HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) →
                ∀ (v : HCPolySupport.H1Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)))
                  (w : HCPolySupport.H10Function
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n))),
                  Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn
                      ((fun y => x + y) ''
                        HCPolySupport.openCubeSet (HCPolySupport.originCube d n)) v →
                  (∀ y, v.toFun y = u.toFun y - w.toH1Function.toFun y) →
                  (∀ y, v.grad y = u.grad y - w.toH1Function.grad y) →
                  (Set.indicator
                        (Algsuperdiff.Frozen.Section4.goodEventAt M
                          (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 3) z
                          ⟨s / 8, by linarith only [hs]⟩ (C⁻¹ * s ^ (4 : ℕ)))
                        (fun _omega' =>
                          MeasureTheory.eLpNorm (fun y => u.toFun y - v.toFun y) 2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              ((fun y => x + y) ''
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d n))))
                        omega ≤
                      ENNReal.ofReal
                          (C * Real.rpow s (-(4 : ℝ)) *
                            Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative M L
                              (n + 3) ⟨s / 8, by linarith only [hs]⟩
                              (Cutoff.translateCutoffSample z omega)) *
                        (MeasureTheory.eLpNorm
                            (fun y =>
                              u.toFun y -
                                HCPolySupport.volumeAverage
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 3))) ∩
                                    HCPolySupport.openCubeSet (HCPolySupport.originCube d m))
                                  u.toFun)
                            2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 3))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) +
                          ENNReal.ofReal
                            (Real.rpow s (-(3 / 2 : ℝ)) *
                              Real.rpow (3 : ℝ) (n : ℝ) *
                              ‖HCPolySupport.volumeAverageVec
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 2))) ∩
                                    HCPolySupport.openCubeSet (HCPolySupport.originCube d m))
                                  h.grad‖)) +
                        ENNReal.ofReal
                            (C * Real.rpow s (-(7 : ℝ)) *
                              (Annealed.sigmaBar M n : ℝ)⁻¹ *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ))) *
                          Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                            (((fun y' => z + y') ''
                                HCPolySupport.openCubeSet
                                  (HCPolySupport.originCube d (n + 3))) ∩
                              HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) s g +
                        ENNReal.ofReal
                            (C * Real.rpow s (-(6 : ℝ)) *
                              Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ))) *
                          Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                            (((fun y' => z + y') ''
                                HCPolySupport.openCubeSet
                                  (HCPolySupport.originCube d (n + 3))) ∩
                              HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) s
                            h.grad +
                        ENNReal.ofReal
                            (C * Real.rpow s (-(6 : ℝ)) * Real.rpow (3 : ℝ) (n : ℝ)) *
                          MeasureTheory.eLpNorm h.grad 2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 3))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m)))) ∧
                    ((((fun y' => z + y') ''
                            HCPolySupport.openCubeSet
                              (HCPolySupport.originCube d (n + 2))) ∩
                          frontier
                            (HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) =
                        ∅) →
                      Set.indicator
                          (Algsuperdiff.Frozen.Section4.goodEventAt M
                            (Algsuperdiff.Section4.Support.cgEllipLowerConstant d) (n + 2) z
                            ⟨s / 8, by linarith only [hs]⟩ (1 / 2))
                          (fun _omega' =>
                            MeasureTheory.eLpNorm (fun y => u.toFun y - v.toFun y) 2
                              (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                                ((fun y => x + y) ''
                                  HCPolySupport.openCubeSet (HCPolySupport.originCube d n))))
                          omega ≤
                        ENNReal.ofReal
                            (C * Real.rpow s (-(4 : ℝ)) *
                              Algsuperdiff.Section4.Support.fluxCorrectedErrorRepresentative M L
                                (n + 2) ⟨s / 8, by linarith only [hs]⟩
                                (Cutoff.translateCutoffSample z omega)) *
                          MeasureTheory.eLpNorm
                            (fun y =>
                              u.toFun y -
                                HCPolySupport.volumeAverage
                                  (((fun y' => z + y') ''
                                      HCPolySupport.openCubeSet
                                        (HCPolySupport.originCube d (n + 2))) ∩
                                    HCPolySupport.openCubeSet (HCPolySupport.originCube d m))
                                  u.toFun)
                            2
                            (Algsuperdiff.Section4.Support.normalizedVolumeMeasureOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 2))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m))) +
                          ENNReal.ofReal
                              (C * Real.rpow s (-(19 / 2 : ℝ)) *
                                (Annealed.sigmaBar M n : ℝ)⁻¹ *
                                Real.rpow (3 : ℝ) ((1 + s) * (n : ℝ))) *
                            Algsuperdiff.Section4.Support.normalizedGagliardoESeminormOn
                              (((fun y' => z + y') ''
                                  HCPolySupport.openCubeSet
                                    (HCPolySupport.originCube d (n + 2))) ∩
                                HCPolySupport.openCubeSet (HCPolySupport.originCube d m)) s g)
    := by
  simpa only [mul_one] using
    exists_harmonicApproximation_provider_of_generalClauseReal_with_gradientWeight d
      (fun _ _ _ _ _ _ => 1) (by intros; norm_num)
      (by simpa only [mul_one] using hgen)

end

end Algsuperdiff.Section4.Provider.ExcessDecay
