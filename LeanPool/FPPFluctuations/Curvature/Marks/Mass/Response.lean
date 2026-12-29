/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Moment
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.InitialEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.ResponseBounds
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Finw09
public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.Finw08
public import LeanPool.FPPFluctuations.Curvature.Marks.Strict.Finw08
public import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Finw08
public import LeanPool.FPPFluctuations.Curvature.Identity.Attain.Finw08
public import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Finw08
public import LeanPool.FPPFluctuations.Curvature.Brownian.Tilts.Finw08
public import LeanPool.FPPFluctuations.Curvature.Brownian.Crude.Finw08
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.SumSampleLaw
import LeanPool.FPPFluctuations.Curvature.Marks.Mass.Localize
import LeanPool.FPPFluctuations.Curvature.Marks.Late.DiscardBounds
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Wop
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Asymptotic
import LeanPool.FPPFluctuations.Curvature.Marks.Repair.Sizes
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Useful
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Curvature.Profile.Root.AngularBounds
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith

/-! The retained site sum approximates the response functional (pl:4371–4380). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem mass_response_tail_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G H : Set Ω} {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hG : MeasurableSet G) (hH : MeasurableSet H)
    (htG : P Gᶜ ≤ ENNReal.ofReal (a * r)) (htH : P Hᶜ ≤ ENNReal.ofReal (b * r)) :
    MeasurableSet (G ∩ H) ∧ P (G ∩ H)ᶜ ≤ ENNReal.ofReal ((a + b) * r) := by
  rw [add_mul]
  exact repair_measurableWitness_inter (mul_nonneg ha hr) (mul_nonneg hb hr) hG hH htG htH

private abbrev massResponseApplyBoundstel
    (F : Measure ℝ≥0)
    (P : Measure (Config 1))
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (Ct : ℝ)
    (kt : ℕ)
    (Ctd : ℝ) : Prop :=
  ∀ (k : ℕ),
    kt ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                ∀ (φ : ℝ → ℝ),
                                  (∀ (c : ℝ), |φ c| ≤ 1) →
                                    LipschitzWith 1 φ →
                                      1 ≤ respShift μ k t ∧
                                        (∀ i ∈ Finset.range pr.m,
                                            Integrable
                                              (fun (ω : RSample) ↦
                                                ∫ (b : ℝ) in
                                                  -((↑k : ℝ) ^ 20) ^
                                                      4..((↑k : ℝ) ^ 20) ^ 4,
                                                  φ
                                                      ((b -
                                                          (pr.q -
                                                              deriv (slopeCost μ) t) *
                                                            (↑(respShift μ k t) : ℝ)) /
                                                        scaleR μ ((↑k : ℝ) ^ 20) t) *
                                                    dStar μ t (k ^ 19)
                                                      (respShift μ k t) (k ^ 20) pr ω i
                                                      b)
                                              (sampleLaw F)) ∧
                                          |responseFunctional P (k ^ 19) pr.m
                                                  (respShift μ k t) pr.q
                                                  (scaleR μ ((↑k : ℝ) ^ 20) t)
                                                  (pr.grp Cls.A) (pr.grp Cls.B)
                                                  (pr.price Cls.A) (pr.price Cls.B) φ -
                                                1 / (↑(respShift μ k t) : ℝ) *
                                                  ∑ i ∈ Finset.range pr.m,
                                                    ∫ (ω : RSample),
                                                      (∫ (b : ℝ) in
                                                        -((↑k : ℝ) ^ 20) ^
                                                            4..((↑k : ℝ) ^ 20) ^ 4,
                                                        φ
                                                            ((b -
                                                                (pr.q -
                                                                    deriv (slopeCost μ)
                                                                      t) *
                                                                  (↑(respShift μ k t) :
                                                                    ℝ)) /
                                                              scaleR μ ((↑k : ℝ) ^ 20)
                                                                t) *
                                                          dStar μ t (k ^ 19)
                                                            (respShift μ k t) (k ^ 20)
                                                            pr ω i b) ∂sampleLaw F| ≤
                                            Ct * (↑(respShift μ k t) : ℝ) /
                                                scaleW μ ((↑k : ℝ) ^ 20) t +
                                              Ctd * ((↑k : ℝ) ^ 20) ^ (-(1 : ℝ))

private abbrev massResponseApplyBoundsout
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (B₀ : ℝ)
    (co : ℝ)
    (Co : ℝ)
    (ko : ℕ) : Prop :=
  ∀ (k : ℕ),
    ko ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                (∀
                                    o ∈
                                      {o ∈
                                            Finset.range pr.m ×ˢ
                                              Finset.Icc (-(↑(k ^ 20) : ℤ) ^ 3)
                                                ((↑(k ^ 20) : ℤ) ^ 3) |
                                          |(↑(o.2 * (↑(respShift μ k t) : ℤ)) : ℝ)| ≤
                                            ((↑k : ℝ) ^ 20) ^ 3 / 2} \
                                        siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
                                          pr.m,
                                    Integrable
                                      (fun (ω : RSample) ↦
                                        siteLambda μ t (k ^ 19) (respShift μ k t)
                                          (k ^ 20) pr
                                          (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o)
                                      (sampleLaw F)) ∧
                                  ∑
                                      o ∈
                                        {o ∈
                                              Finset.range pr.m ×ˢ
                                                Finset.Icc (-(↑(k ^ 20) : ℤ) ^ 3)
                                                  ((↑(k ^ 20) : ℤ) ^ 3) |
                                            |(↑(o.2 * (↑(respShift μ k t) : ℤ)) : ℝ)| ≤
                                              ((↑k : ℝ) ^ 20) ^ 3 / 2} \
                                          siteSet h₀ (k ^ 20) (k ^ 19)
                                            (respShift μ k t) pr.m,
                                      ∫ (ω : RSample),
                                        siteLambda μ t (k ^ 19) (respShift μ k t)
                                          (k ^ 20) pr
                                          (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω
                                          o ∂sampleLaw F ≤
                                    Co * ((↑k : ℝ) ^ 20) ^ (-co)

private abbrev massResponseApplyBoundsmass
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (B₀ : ℝ)
    (Cm : ℝ)
    (km : ℕ) : Prop :=
  ∀ (k : ℕ),
    km ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                (∀
                                    o ∈
                                      siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
                                        pr.m,
                                    Integrable
                                      (fun (ω : RSample) ↦
                                        siteLambda μ t (k ^ 19) (respShift μ k t)
                                          (k ^ 20) pr
                                          (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o)
                                      (sampleLaw F)) ∧
                                  ∑
                                      o ∈
                                        siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t)
                                          pr.m,
                                      ∫ (ω : RSample),
                                        siteLambda μ t (k ^ 19) (respShift μ k t)
                                          (k ^ 20) pr
                                          (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω
                                          o ∂sampleLaw F ≤
                                    Cm * ((↑k : ℝ) ^ 20) ^ (1 / 800 : ℝ)

/-- The conclusion of `mass_response_apply_bounds`. -/
private abbrev MassResponseApplyBoundsConclusion : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
      [IsProbabilityMeasure P],
    (IsIIDWeights P F) →
    ∀ (μ : PtNorm 1) (K : ℝ),
    (0 < K) →
    ∀ (U : ℝ),
    (0 < U) →
    ∀ (ku : ℕ) (ka : ℕ) (klex : ℕ),
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1);
    let H : ℝ := K + |slopeCost μ 0| + 9 / 4 * V;
    (0 < H) →
    let W : ℝ := (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F).toReal;
    (0 ≤ W) →
    (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F ≤ ENNReal.ofReal W) →
    ∀ (kbig : ℕ) (h₀ : ℝ),
    (h₀ < 1 / 10000) →
    ∀ (Bg : ℝ) (Ct : ℝ),
    (0 < Ct) →
    ∀ (kt : ℕ) (Ctd : ℝ),
    (0 < Ctd) →
    (@massResponseApplyBoundstel F P μ h₀ Ct kt Ctd) →
    ∀ (C0 : ℝ),
    (0 < C0) →
    ∀ (k0 : ℕ),
    let M : ℝ := 2 * (C0 + H);
    let ML : ℝ := 8 * M + 2 + 12 * H + 24 * W;
    (0 ≤ M) →
    let D : ℝ := 24;
    ∀ (Ci : ℝ),
    (0 < Ci) →
    ∀ (ki : ℕ) (Cs : ℝ),
    (0 < Cs) →
    ∀ (ks : ℕ) (Cv : ℝ),
    (0 < Cv) →
    ∀ (kv : ℕ) (Cg : ℝ),
    (0 < Cg) →
    ∀ (kg : ℕ),
    let Cg' : ℝ := Ci + (Cs + (Cv + Cg));
    ∀ (B₀ : ℝ) (co : ℝ) (Co : ℝ),
    (0 < Co) →
    ∀ (ko : ℕ),
    (@massResponseApplyBoundsout F μ h₀ B₀ co Co ko) →
    ∀ (Cm : ℝ),
    (0 < Cm) →
    ∀ (km : ℕ),
    (@massResponseApplyBoundsmass F μ h₀ B₀ Cm km) →
    ∀ (kl : ℕ) (kb : ℕ) (kG : ℕ),
    let c : ℝ := min co (1 / 400);
    let C : ℝ := Ct * U + Ctd + (2 * U * Cm + Co + 4 * ML * √Cg' + 2 * (1 + 4 * K ^ 2) * Cg');
    ∀ (k : ℕ),
    (2 + ku + ka + klex + kbig + kt + k0 + ki + ks + kv + kg + ko + km + kl + kb + kG ≤ k) →
    ∀ (t : ℝ),
    (|t| ≤ 1) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (φ : ℝ → ℝ),
    (∀ (c : ℝ), |φ c| ≤ 1) →
    (LipschitzWith 1 φ) →
    let N : ℝ := (↑k : ℝ) ^ 20;
    let L : ℕ := k ^ 19;
    let n : ℕ := k ^ 20;
    let d : ℕ := respShift μ k t;
    let Q : ℝ := scaleR μ N t;
    let δ : ℝ := pr.q - deriv (slopeCost μ) t;
    let T : ℝ := N ^ 4;
    let bL : ℝ := lagWindow μ t B₀ n L;
    let ℓ : ℝ := Real.log N;
    let P' : Measure RSample := sampleLaw F;
    let O : Finset Site := siteSet h₀ n L d pr.m;
    let I : Finset ℕ := Finset.range pr.m;
    let S : Finset ℤ := {j ∈ Finset.Icc (-(↑n : ℤ) ^ 3) ((↑n : ℤ) ^ 3) | |(↑(j * (↑d : ℤ)) : ℝ)| ≤
      N ^ 3 / 2};
    let A : RSample → ℝ := fun (ω : RSample) ↦ levelGap μ t L pr (primaryField ω);
    let Φ : ℝ → ℝ := fun (b : ℝ) ↦ φ ((b - δ * (↑d : ℝ)) / Q);
    let e : ℝ := 2 * U * N ^ (-(3 / 800 : ℝ));
    let r : ℝ := N ^ (-D);
    (2 ≤ k) →
    (1 ≤ N) →
    (0 < N) →
    (2 ≤ L) →
    ((↑L : ℝ) ≤ N) →
    (1 ≤ pr.m) →
    ((↑pr.m : ℝ) ≤ 2 * N) →
    (0 < Q) →
    (0 ≤ T) →
    (0 ≤ bL) →
    (ℓ ^ Bg ≤ N) →
    (2 * K ≤ (↑k : ℝ) ^ 20) →
    (1 ≤ respShift μ k t) →
    (1 ≤ (↑d : ℝ)) →
    (scaleR μ ((↑k : ℝ) ^ 20) t ≤ K * (↑k : ℝ) ^ 20) →
    ((↑d : ℝ) / scaleW μ N t ≤ U * N ^ (-(1 / 100 : ℝ))) →
    (|δ| * (↑d : ℝ) ≤ H * N) →
    (bL ≤ K * N ^ 2) →
    (|dualSlopeCost μ (deriv (slopeCost μ) t)| ≤ H) →
    (Measurable Φ) →
    (∀ (b : ℝ), |Φ b| ≤ 1) →
    (∀ (ω : RSample), ∀ v ∈ Icc (-bL) bL, |Φ (A ω + v) - φ (A ω / Q)| ≤ e) →
    (∀ᵐ (ω : Config 1) ∂P, ∀ (J : Cls), ∃ (r : ℝ), levelMin μ t L pr J ω = (↑r : EReal)) →
    (∀ᵐ (ω : Config 1) ∂P, ∀ j ≤ pr.m, ∀ (w : ℤ), continuation μ t L pr ω j w ≠ ⊥) →
    (∀ᵐ (ω : Config 1) ∂P,
        ∀ j ≤ pr.m,
          ∀ (J : Cls),
            levelMin μ t L pr J ω =
              ⨅ (w : ℤ), arrival μ t L pr J ω j w + continuation μ t L pr ω j w) →
    (∀ᵐ (x : RSample) ∂sampleLaw F,
        ∃! W : FullWalk (k ^ 19) pr.m, IsLexOptimal μ t (k ^ 19) pr Cls.A x W) →
    (∀ (J : Cls),
        eLpNorm (fun (ω : Config 1) ↦ (levelMin μ t L pr J ω).toReal) 2 P ≤
          ENNReal.ofReal (M * N ^ 2)) →
    ∀ (Gin : Set RSample) (Gs : Set RSample) (Gv : Set RSample) (Gg : Set RSample),
    (∀ ω ∈ Gg,
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((↑k : ℝ) ^ 20) ^ Bg * ((↑k : ℝ) ^ 20) ^ (h₀ / 40000) *
            scaleR μ ((↑k : ℝ) ^ 20) t) →
    ∀ (Ga : Set RSample),
    let G : Set RSample := Gin ∩ (Gs ∩ (Gv ∩ Gg)) ∩ Ga;
    (MeasurableSet G) →
    (P'.real Gᶜ ≤ Cg' * r) →
    (√(P'.real Gᶜ) ≤ √Cg' * N ^ (-(12 : ℝ))) →
    (O ⊆ I ×ˢ S) →
    (∀ ω ∈ G,
        ∀ i ∈ I,
          ∀ᵐ (b : ℝ),
            dStar μ t L d n pr ω i b ≠ 0 →
              |b - A ω| ≤ bL ∧ ∃ j ∈ S, ContribOK μ t L d n pr bL ω (i, j) b) →
    |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q
            (scaleR μ ((↑k : ℝ) ^ 20) t) (pr.grp Cls.A) (pr.grp Cls.B) (pr.price Cls.A)
            (pr.price Cls.B) φ -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ (ω : RSample),
              siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
                  (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o *
                φ
                  (levelGap μ t (k ^ 19) pr (primaryField ω) /
                    scaleR μ ((↑k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
      C * ((↑k : ℝ) ^ 20) ^ (-c)

/-- The proof of `mass_response_apply_bounds`, stated with names for its long hypotheses and its
conclusion. -/
private theorem mass_response_apply_bounds_core :
    MassResponseApplyBoundsConclusion := by
  unfold MassResponseApplyBoundsConclusion
  intro F probabilityF P probabilityP hP μ K hK U hUpos ku ka klex V H hH W hW hW' kbig h₀ hh Bg
    Ct hCt kt Ctd hCtd htel C0 hC0 k0 M ML hM₀ D Ci hCi ki Cs hCs ks Cv hCv kv Cg hCg kg Cg' B₀ co
    Co hCo ko hout Cm hCm km hmass kl kb kG c C k hk t ht x hx pr hq hlo hhi hgrp hsize hsep
    hprice hzero φ hφ hLip N L n d Q δ T bL ℓ P' O I S A Φ e r hk₂ hN hNp hL hLR hm hmR hQ hT hbL
    hlogG hNK hd hdreal hQup hdW hδd hwindow₁ hdual hΦm hΦ₁ hweight hFin hCont hCut hLex hLev Gin
    Gs Gv Gg hgGg Ga G hG htGr hsqrt hOsub hcover
  have hwindow (ω : RSample) (hω : ω ∈ G) : |A ω| + bL ≤ T := by
    have hg := hgGg ω hω.1.2.2.2
    have hpow : N ^ (h₀ / 40000) ≤ N := by
      exact (Real.rpow_le_rpow_of_exponent_le hN
        (show h₀ / 40000 ≤ 1 by linarith only [hh])).trans_eq (Real.rpow_one _)
    have hA : |A ω| ≤ K * N ^ 3 := by
      refine hg.trans ?_
      calc
        ℓ ^ Bg * N ^ (h₀ / 40000) * Q ≤ N * N * (K * N) :=
          mul_le_mul (mul_le_mul hlogG hpow (Real.rpow_nonneg hNp.le _) hNp.le)
            hQup hQ.le (by positivity)
        _ = _ := by ring
    have hN₂ : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN (by decide)
    have h := mul_le_mul_of_nonneg_right hNK (pow_nonneg hNp.le 3)
    dsimp only [T]
    nlinarith only [hA, hwindow₁, mul_le_mul_of_nonneg_left hN₂ hK.le, h]
  obtain ⟨_, hfI, htel'⟩ := htel k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep hprice hzero φ
    hφ hLip
  obtain ⟨hΛI, hmom⟩ := hmass k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep hprice hzero
  obtain ⟨hΛO', hout'⟩ := hout k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep hprice hzero
  have hS : I ×ˢ S = ((Finset.range pr.m ×ˢ Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).filter
      fun o : Site => |((o.2 * d : ℤ) : ℝ)| ≤ N ^ 3 / 2) := by
    rw [← Finset.filter_product_right]
  let Λ (o : Site) (ω : RSample) := siteLambda μ t L d n pr bL ω o
  have hΛO (o : Site) (ho : o ∈ (I ×ˢ S) \ O) : Integrable (Λ o) P' := by
    rw [hS] at ho
    exact hΛO' o ho
  let B := 2 * (1 + 4 * K ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdet : ∀ᵐ ω ∂P', ∑ o ∈ O, Λ o ω ≤ B * N ^ 5 := by
    filter_upwards [hLex] with ω hω
    have hh := late_sum_siteLambda_le_layers μ t L d n pr bL hbL ω hω O I
      (fun o ho => (Finset.mem_product.mp (hOsub ho)).1)
    rw [Finset.card_range] at hh
    have hN4 : 1 ≤ N ^ 4 := one_le_pow₀ hN
    have hsquare := pow_le_pow_left₀ hbL hwindow₁ 2
    have hdiv := div_le_self (show 0 ≤ 4 * bL ^ 2 by positivity) hdreal
    have hpoly : 1 + 4 * bL ^ 2 / d ≤ (1 + 4 * K ^ 2) * N ^ 4 := by
      rw [mul_pow, ← pow_mul] at hsquare
      norm_num at hsquare
      nlinarith only [hsquare, hdiv, hN4]
    exact hh.trans ((mul_le_mul hmR hpoly (by positivity) (by positivity)).trans_eq (by
      dsimp [B]
      ring))
  obtain ⟨y, hy, hy0⟩ := hzero .A
  have hM₂ (i : ℕ) (hi : i ∈ I) (b : ℝ) (hb : b ∈ Ioc (-T) T) :
      eLpNorm (fun ω => dStar μ t L d n pr ω i b) 2 P' ≤ ENNReal.ofReal (ML * N ^ 4) :=
    mass_dStar_polynomial_of_bounds (n := n) hP hL hy hy0 hN hH.le hW hM₀ hLR hmR hdual hδd hW'
      hCut hCont hFin hLev (Finset.mem_range.mp hi) (abs_le.mpr ⟨hb.1.le, hb.2⟩)
  have hΦ₀ : Measurable (fun b : ℝ => φ (b / Q)) :=
    hLip.continuous.measurable.comp (measurable_id.div_const _)
  let Jsum := (1 / (d : ℝ)) * ∑ i ∈ I, ∫ ω, (∫ b in (-T)..T, Φ b * dStar μ t L d n pr ω i b) ∂P'
  let Xsum := ∑ o ∈ O, ∫ ω, siteX μ t L d n pr bL ω o * φ (A ω / Q) ∂P'
  have herr := mass_sample_response_difference F μ t L d n pr bL T e (ML * N ^ 4) (B * N ^ 5)
    hbL hT (by dsimp [e]; positivity) (by positivity) I S O hOsub Φ hΦm hΦ₁ _ hΦ₀ (fun b => hφ _)
    G hG hwindow hweight hcover hfI hΛI hΛO hdet hM₂
  have hLint : e * (∑ o ∈ O, ∫ ω, Λ o ω ∂P') + ∑ o ∈ (I ×ˢ S) \ O, ∫ ω, Λ o ω ∂P' ≤
      (2 * U * Cm) * N ^ (-(1 / 400 : ℝ)) + Co * N ^ (-co) := by
    rw [hS]
    refine add_le_add ((mul_le_mul_of_nonneg_left hmom (by dsimp [e]; positivity)).trans_eq ?_)
      hout'
    dsimp only [e]
    rw [mul_mul_mul_comm (2 * U), ← Real.rpow_add hNp]
    congr 2
    norm_num
  have hXbad : B * N ^ 5 * P'.real Gᶜ ≤ (B * Cg') * N ^ (-c) := by
    calc
      _ ≤ B * N ^ 5 * (Cg' * r) := mul_le_mul_of_nonneg_left htGr (by positivity)
      _ = (B * Cg') * N ^ (5 - D) := by
        dsimp only [r]
        rw [← Real.rpow_natCast N 5, mul_mul_mul_comm B, ← Real.rpow_add hNp]
        rfl
      _ ≤ _ := by
        gcongr
        dsimp only [D]
        have hc' : c ≤ 1 / 400 := min_le_right _ _
        linarith only [hc']
  have hFbad : (d : ℝ)⁻¹ * I.card * ((2 * T) * (ML * N ^ 4 * Real.sqrt (P'.real Gᶜ))) ≤
      (4 * ML * Real.sqrt Cg') * N ^ (-c) := by
    have hdinv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdreal
    calc
      _ ≤ (1 : ℝ) * (2 * N) * ((2 * T) * (ML * N ^ 4 * (Real.sqrt Cg' * N ^ (-(12 : ℝ))))) := by
        simp only [I, Finset.card_range]
        gcongr
      _ = (4 * ML * Real.sqrt Cg') * (N ^ 9 * N ^ (-(12 : ℝ))) := by dsimp only [T]; ring
      _ = (4 * ML * Real.sqrt Cg') * N ^ (-(3 : ℝ)) := by
        rw [← Real.rpow_natCast N 9, ← Real.rpow_add hNp]
        congr 2
        norm_num
      _ ≤ _ := by
        gcongr
        have hc' : c ≤ 1 / 400 := min_le_right _ _
        linarith only [hc']
  have hsum : |Jsum - Xsum| ≤ (2 * U * Cm) * N ^ (-(1 / 400 : ℝ)) + Co * N ^ (-co) +
      ((4 * ML * Real.sqrt Cg') * N ^ (-c) + (2 * (1 + 4 * K ^ 2) * Cg') * N ^ (-c)) :=
    herr.trans (add_le_add hLint (add_le_add hFbad hXbad))
  let R := responseFunctional P L pr.m d pr.q Q (pr.grp .A) (pr.grp .B) (pr.price .A) (pr.price .B)
    φ
  change |R - Xsum| ≤ C * N ^ (-c)
  have ht : |R - Jsum| ≤ Ct * (d : ℝ) / scaleW μ N t + Ctd * N ^ (-(1 : ℝ)) := htel'
  have hτ : |R - Jsum| ≤ (Ct * U + Ctd) * N ^ (-c) := by
    refine ht.trans ?_
    rw [mul_div_assoc, add_mul, mul_assoc Ct]
    apply add_le_add
    · have h := Real.rpow_le_rpow_of_exponent_le hN (show -(1 / 100 : ℝ) ≤ -c by
        have := min_le_right co (1 / 400 : ℝ); dsimp [c]; linarith only [this])
      exact mul_le_mul_of_nonneg_left (hdW.trans (mul_le_mul_of_nonneg_left h hUpos.le)) hCt.le
    · have h := Real.rpow_le_rpow_of_exponent_le hN (show -(1 : ℝ) ≤ -c by
        have := min_le_right co (1 / 400 : ℝ); dsimp [c]; linarith only [this])
      exact mul_le_mul_of_nonneg_left h hCtd.le
  have hsum'' : |(Jsum) - Xsum| ≤
      (2 * U * Cm + Co + 4 * ML * Real.sqrt Cg' + 2 * (1 + 4 * K ^ 2) * Cg') * N ^ (-c) := by
    refine hsum.trans ?_
    simp only [add_mul]
    rw [add_assoc (2 * U * Cm * N ^ (-c) + Co * N ^ (-c))]
    have h₁ := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right co (1 / 400 : ℝ)))
    have h₂ := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left co (1 / 400 : ℝ)))
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ hCo.le)) _
  exact (abs_sub_le R Jsum Xsum).trans
    ((add_le_add hτ hsum'').trans_eq (by rw [← add_mul]))

private theorem mass_response_apply_bounds :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (P : Measure (Config 1))
      [IsProbabilityMeasure P],
    (IsIIDWeights P F) →
    ∀ (μ : PtNorm 1) (K : ℝ),
    (0 < K) →
    ∀ (U : ℝ),
    (0 < U) →
    ∀ (ku : ℕ) (ka : ℕ) (klex : ℕ),
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1);
    let H : ℝ := K + |slopeCost μ 0| + 9 / 4 * V;
    (0 < H) →
    let W : ℝ := (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F).toReal;
    (0 ≤ W) →
    (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F ≤ ENNReal.ofReal W) →
    ∀ (kbig : ℕ) (h₀ : ℝ),
    (h₀ < 1 / 10000) →
    ∀ (Bg : ℝ) (Ct : ℝ),
    (0 < Ct) →
    ∀ (kt : ℕ) (Ctd : ℝ),
    (0 < Ctd) →
    (@massResponseApplyBoundstel F P μ h₀ Ct kt Ctd) →
    ∀ (C0 : ℝ),
    (0 < C0) →
    ∀ (k0 : ℕ),
    let M : ℝ := 2 * (C0 + H);
    let ML : ℝ := 8 * M + 2 + 12 * H + 24 * W;
    (0 ≤ M) →
    let D : ℝ := 24;
    ∀ (Ci : ℝ),
    (0 < Ci) →
    ∀ (ki : ℕ) (Cs : ℝ),
    (0 < Cs) →
    ∀ (ks : ℕ) (Cv : ℝ),
    (0 < Cv) →
    ∀ (kv : ℕ) (Cg : ℝ),
    (0 < Cg) →
    ∀ (kg : ℕ),
    let Cg' : ℝ := Ci + (Cs + (Cv + Cg));
    ∀ (B₀ : ℝ) (co : ℝ) (Co : ℝ),
    (0 < Co) →
    ∀ (ko : ℕ),
    (@massResponseApplyBoundsout F μ h₀ B₀ co Co ko) →
    ∀ (Cm : ℝ),
    (0 < Cm) →
    ∀ (km : ℕ),
    (@massResponseApplyBoundsmass F μ h₀ B₀ Cm km) →
    ∀ (kl : ℕ) (kb : ℕ) (kG : ℕ),
    let c : ℝ := min co (1 / 400);
    let C : ℝ := Ct * U + Ctd + (2 * U * Cm + Co + 4 * ML * √Cg' + 2 * (1 + 4 * K ^ 2) * Cg');
    ∀ (k : ℕ),
    (2 + ku + ka + klex + kbig + kt + k0 + ki + ks + kv + kg + ko + km + kl + kb + kG ≤ k) →
    ∀ (t : ℝ),
    (|t| ≤ 1) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (φ : ℝ → ℝ),
    (∀ (c : ℝ), |φ c| ≤ 1) →
    (LipschitzWith 1 φ) →
    let N : ℝ := (↑k : ℝ) ^ 20;
    let L : ℕ := k ^ 19;
    let n : ℕ := k ^ 20;
    let d : ℕ := respShift μ k t;
    let Q : ℝ := scaleR μ N t;
    let δ : ℝ := pr.q - deriv (slopeCost μ) t;
    let T : ℝ := N ^ 4;
    let bL : ℝ := lagWindow μ t B₀ n L;
    let ℓ : ℝ := Real.log N;
    let P' : Measure RSample := sampleLaw F;
    let O : Finset Site := siteSet h₀ n L d pr.m;
    let I : Finset ℕ := Finset.range pr.m;
    let S : Finset ℤ := {j ∈ Finset.Icc (-(↑n : ℤ) ^ 3) ((↑n : ℤ) ^ 3) | |(↑(j * (↑d : ℤ)) : ℝ)| ≤
      N ^ 3 / 2};
    let A : RSample → ℝ := fun (ω : RSample) ↦ levelGap μ t L pr (primaryField ω);
    let Φ : ℝ → ℝ := fun (b : ℝ) ↦ φ ((b - δ * (↑d : ℝ)) / Q);
    let e : ℝ := 2 * U * N ^ (-(3 / 800 : ℝ));
    let r : ℝ := N ^ (-D);
    (2 ≤ k) →
    (1 ≤ N) →
    (0 < N) →
    (2 ≤ L) →
    ((↑L : ℝ) ≤ N) →
    (1 ≤ pr.m) →
    ((↑pr.m : ℝ) ≤ 2 * N) →
    (0 < Q) →
    (0 ≤ T) →
    (0 ≤ bL) →
    (ℓ ^ Bg ≤ N) →
    (2 * K ≤ (↑k : ℝ) ^ 20) →
    (1 ≤ respShift μ k t) →
    (1 ≤ (↑d : ℝ)) →
    (scaleR μ ((↑k : ℝ) ^ 20) t ≤ K * (↑k : ℝ) ^ 20) →
    ((↑d : ℝ) / scaleW μ N t ≤ U * N ^ (-(1 / 100 : ℝ))) →
    (|δ| * (↑d : ℝ) ≤ H * N) →
    (bL ≤ K * N ^ 2) →
    (|dualSlopeCost μ (deriv (slopeCost μ) t)| ≤ H) →
    (Measurable Φ) →
    (∀ (b : ℝ), |Φ b| ≤ 1) →
    (∀ (ω : RSample), ∀ v ∈ Icc (-bL) bL, |Φ (A ω + v) - φ (A ω / Q)| ≤ e) →
    (∀ᵐ (ω : Config 1) ∂P, ∀ (J : Cls), ∃ (r : ℝ), levelMin μ t L pr J ω = (↑r : EReal)) →
    (∀ᵐ (ω : Config 1) ∂P, ∀ j ≤ pr.m, ∀ (w : ℤ), continuation μ t L pr ω j w ≠ ⊥) →
    (∀ᵐ (ω : Config 1) ∂P,
        ∀ j ≤ pr.m,
          ∀ (J : Cls),
            levelMin μ t L pr J ω =
              ⨅ (w : ℤ), arrival μ t L pr J ω j w + continuation μ t L pr ω j w) →
    (∀ᵐ (x : RSample) ∂sampleLaw F,
        ∃! W : FullWalk (k ^ 19) pr.m, IsLexOptimal μ t (k ^ 19) pr Cls.A x W) →
    (∀ (J : Cls),
        eLpNorm (fun (ω : Config 1) ↦ (levelMin μ t L pr J ω).toReal) 2 P ≤
          ENNReal.ofReal (M * N ^ 2)) →
    ∀ (Gin : Set RSample) (Gs : Set RSample) (Gv : Set RSample) (Gg : Set RSample),
    (∀ ω ∈ Gg,
        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
          Real.log ((↑k : ℝ) ^ 20) ^ Bg * ((↑k : ℝ) ^ 20) ^ (h₀ / 40000) *
            scaleR μ ((↑k : ℝ) ^ 20) t) →
    ∀ (Ga : Set RSample),
    let G : Set RSample := Gin ∩ (Gs ∩ (Gv ∩ Gg)) ∩ Ga;
    (MeasurableSet G) →
    (P'.real Gᶜ ≤ Cg' * r) →
    (√(P'.real Gᶜ) ≤ √Cg' * N ^ (-(12 : ℝ))) →
    (O ⊆ I ×ˢ S) →
    (∀ ω ∈ G,
        ∀ i ∈ I,
          ∀ᵐ (b : ℝ),
            dStar μ t L d n pr ω i b ≠ 0 →
              |b - A ω| ≤ bL ∧ ∃ j ∈ S, ContribOK μ t L d n pr bL ω (i, j) b) →
    |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q
            (scaleR μ ((↑k : ℝ) ^ 20) t) (pr.grp Cls.A) (pr.grp Cls.B) (pr.price Cls.A)
            (pr.price Cls.B) φ -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ (ω : RSample),
              siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
                  (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o *
                φ
                  (levelGap μ t (k ^ 19) pr (primaryField ω) /
                    scaleR μ ((↑k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
      C * ((↑k : ℝ) ^ 20) ^ (-c) :=
  mass_response_apply_bounds_core

private abbrev massResponseConstructEventsArr
    (P : Measure (Config 1))
    (μ : PtNorm 1)
    (ka : ℕ) : Prop :=
  ∀ (k : ℕ),
    ka ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  1 ≤ pr.m →
                    (∀ (J : Cls), (pr.grp J).Nonempty) →
                      ∀ᵐ (ω : Config 1) ∂P,
                        (∀ (J : Cls) (i : ℕ),
                            1 ≤ i →
                              i ≤ pr.m →
                                ∀ (y : ℤ),
                                  arrival μ t (k ^ 19) pr J ω i y ≠ ⊥ ∧
                                    arrival μ t (k ^ 19) pr J ω i y ≠ ⊤) ∧
                          (∀ i ≤ pr.m,
                              ∀ (y : ℤ),
                                continuation μ t (k ^ 19) pr ω i y ≠ ⊥ ∧
                                  continuation μ t (k ^ 19) pr ω i y ≠ ⊤) ∧
                            (∀ (J : Cls),
                                ∀ i ≤ pr.m,
                                  levelMin μ t (k ^ 19) pr J ω =
                                    ⨅ (y : ℤ),
                                      arrival μ t (k ^ 19) pr J ω i y +
                                        continuation μ t (k ^ 19) pr ω i y) ∧
                              ∀ (J : Cls),
                                levelMin μ t (k ^ 19) pr J ω =
                                  (↑(groupValue (k ^ 19) pr.m pr.q (pr.grp J)
                                          (pr.price J) 0 ω -
                                        (↑pr.m : ℝ) * (↑(k ^ 19) : ℝ) *
                                          dualSlopeCost μ (deriv (slopeCost μ) t)) :
                                    EReal)

private abbrev massResponseConstructEventscrude
    (P : Measure (Config 1))
    (μ : PtNorm 1)
    (ζ : ℝ)
    (a : ℝ)
    (C0 : ℝ)
    (k0 : ℕ) : Prop :=
  ∀ (k : ℕ),
    k0 ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (m : ℕ),
            respLayers ζ k ≤ m →
              m < 2 * respLayers ζ k →
                ∀ (x : ℝ),
                  |x| ≤ 1 →
                    ∀ (I : Finset ℤ),
                      I.Nonempty →
                        (∀ y ∈ I,
                            |(↑y : ℝ)| ≤
                              ((↑k : ℝ) ^ 20) ^ a * scaleW μ ((↑k : ℝ) ^ 20) t) →
                          ∀ (f : ℤ → ℝ),
                            (∀ y ∈ I, 0 ≤ f y) →
                              (∃ y ∈ I, f y = 0) →
                                ∀ (s : ℤ),
                                  s = 0 ∨ s = (↑(respShift μ k t) : ℤ) →
                                    Integrable
                                        (fun (ω : Config 1) ↦
                                          |groupValue (k ^ 19) m (respTilt μ k t x) I f
                                                s ω| ^ (2 : ℝ))
                                        P ∧
                                      ∫ (ω : Config 1),
                                          |groupValue (k ^ 19) m (respTilt μ k t x) I f
                                                s ω| ^ (2 : ℝ) ∂P ≤
                                        (C0 * ((↑m : ℝ) * (↑k : ℝ) ^ 19)) ^ (2 : ℝ)

private abbrev massResponseConstructEventsinitial
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (D : ℝ)
    (Ci : ℝ)
    (ki : ℕ) : Prop :=
  ∀ (k : ℕ),
    ki ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                ∃ (G : Set RSample),
                                  MeasurableSet G ∧
                                    (sampleLaw F : Set RSample → ℝ≥0∞) Gᶜ ≤
                                        ENNReal.ofReal (Ci * ((↑k : ℝ) ^ 20) ^ (-D)) ∧
                                      ∀ ω ∈ G,
                                        ∀ (b : ℝ),
                                          dStar μ t (k ^ 19) (respShift μ k t) (k ^ 20)
                                              pr ω 0 b =
                                            0

private abbrev massResponseConstructEventsstrict
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (_ : ℝ)
    (Bs : ℝ)
    (D : ℝ)
    (Cs : ℝ)
    (ks : ℕ) : Prop :=
  ∀ (k : ℕ),
    ks ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                ∃ (G : Set RSample),
                                  MeasurableSet G ∧
                                    (sampleLaw F : Set RSample → ℝ≥0∞) Gᶜ ≤
                                        ENNReal.ofReal (Cs * ((↑k : ℝ) ^ 20) ^ (-D)) ∧
                                      ∀ ω ∈ G,
                                        ∀ i < pr.m,
                                          ∀ (b : ℝ),
                                            (∀ (y : ℤ),
                                                arrival μ t (k ^ 19) pr Cls.A
                                                    (primaryField ω) i y ≠
                                                  arrival μ t (k ^ 19) pr Cls.B
                                                      (primaryField ω) i y +
                                                    (↑b : EReal)) →
                                              (∀ (y : ℤ),
                                                  arrival μ t (k ^ 19) pr Cls.A
                                                      (primaryField ω) (i + 1) y ≠
                                                    arrival μ t (k ^ 19) pr Cls.B
                                                        (primaryField ω) (i + 1) y +
                                                      (↑b : EReal)) →
                                                dStar μ t (k ^ 19) (respShift μ k t)
                                                      (k ^ 20) pr ω i b ≠
                                                    0 →
                                                  1 ≤ i ∧
                                                    ∃ (z : ℤ),
                                                      cutoff μ t (k ^ 19) pr
                                                            (primaryField ω) i b =
                                                          (↑(↑z : ℝ) : EReal) ∧
                                                        |(↑z : ℝ)| ≤
                                                            2 * ((↑k : ℝ) ^ 20) ^ 2 ∧
                                                          |b -
                                                                  levelGap μ t (k ^ 19)
                                                                    pr
                                                                    (primaryField ω)| ≤
                                                              Real.log
                                                                    ((↑k : ℝ) ^ 20) ^
                                                                  Bs *
                                                                scaleR μ
                                                                  ((↑k : ℝ) ^ 19) t ∧
                                                            arrival μ t (k ^ 19) pr
                                                                    Cls.A
                                                                    (primaryField ω) i
                                                                    z +
                                                                  continuation μ t
                                                                    (k ^ 19) pr
                                                                    (primaryField ω) i
                                                                    z ≤
                                                                levelMin μ t (k ^ 19)
                                                                    pr Cls.A
                                                                    (primaryField ω) +
                                                                  (↑(Real.log
                                                                            ((↑k : ℝ) ^
                                                                              20) ^
                                                                          Bs *
                                                                        scaleR μ
                                                                          ((↑k : ℝ) ^
                                                                            19)
                                                                          t) :
                                                                    EReal) ∧
                                                              arrival μ t (k ^ 19) pr
                                                                      Cls.B
                                                                      (primaryField ω)
                                                                      i (z + 1) +
                                                                    continuation μ t
                                                                      (k ^ 19) pr
                                                                      (primaryField ω)
                                                                      i (z + 1) ≤
                                                                  levelMin μ t (k ^ 19)
                                                                      pr Cls.B
                                                                      (primaryField
                                                                        ω) +
                                                                    (↑(Real.log
                                                                              ((↑k :
                                                                                  ℝ) ^
                                                                                20) ^
                                                                            Bs *
                                                                          scaleR μ
                                                                            ((↑k : ℝ) ^
                                                                              19)
                                                                            t) :
                                                                      EReal) ∧
                                                                ∀ (a a' : ℤ)
                                                                  (πA :
                                                                    (latticeGraph
                                                                          1).Walk
                                                                      (cutSite (k ^ 19)
                                                                        0 a)
                                                                      (cutSite (k ^ 19)
                                                                        (↑i : ℤ) z))
                                                                  (πB :
                                                                    (latticeGraph
                                                                          1).Walk
                                                                      (cutSite (k ^ 19)
                                                                        0 a')
                                                                      (cutSite (k ^ 19)
                                                                        (↑i : ℤ)
                                                                        (z + 1))),
                                                                  IsLayeredWalk
                                                                      (k ^ 19) 0
                                                                      (↑i : ℤ) πA →
                                                                    IsLayeredWalk
                                                                        (k ^ 19) 0
                                                                        (↑i : ℤ) πB →
                                                                      arrival μ t
                                                                              (k ^ 19)
                                                                              pr Cls.A
                                                                              (primaryField
                                                                                ω)
                                                                              0 a +
                                                                            (↑(kernelCost
                                                                                  μ t
                                                                                  (primaryField
                                                                                    ω)
                                                                                  πA) :
                                                                              EReal) =
                                                                          arrival μ t
                                                                            (k ^ 19) pr
                                                                            Cls.A
                                                                            (primaryField
                                                                              ω)
                                                                            i z →
                                                                        arrival μ t
                                                                                (k ^
                                                                                  19)
                                                                                pr
                                                                                Cls.B
                                                                                (primaryField
                                                                                  ω)
                                                                                0 a' +
                                                                              (↑(kernelCost
                                                                                    μ t
                                                                                    (primaryField
                                                                                      ω)
                                                                                    πB) :
                                                                                EReal) =
                                                                            arrival μ t
                                                                              (k ^ 19)
                                                                              pr Cls.B
                                                                              (primaryField
                                                                                ω)
                                                                              i
                                                                              (z + 1) →
                                                                          ∀
                                                                            e ∈
                                                                              πA.edges,
                                                                            e ∉
                                                                              πB.edges

private abbrev massResponseConstructEventsvals
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (Bv : ℝ)
    (D : ℝ)
    (Cv : ℝ)
    (kv : ℕ) : Prop :=
  ∀ (k : ℕ),
    kv ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                ∃ (G : Set RSample),
                                  MeasurableSet G ∧
                                    (sampleLaw F : Set RSample → ℝ≥0∞) Gᶜ ≤
                                        ENNReal.ofReal (Cv * ((↑k : ℝ) ^ 20) ^ (-D)) ∧
                                      ∀ ω ∈ G,
                                        ∀ i < pr.m,
                                          ∀ (b : ℝ),
                                            ∃ (vp : ℝ) (vm : ℝ) (v : ℝ),
                                              vPlus μ t (k ^ 19) (respShift μ k t) pr ω
                                                    i b =
                                                  (↑vp : EReal) ∧
                                                vMinus μ t (k ^ 19) (respShift μ k t)
                                                      (k ^ 20) pr ω i b =
                                                    (↑vm : EReal) ∧
                                                  lagMin μ t (k ^ 19) pr
                                                        (primaryField ω) b =
                                                      (↑v : EReal) ∧
                                                    |vp - v| ≤
                                                        Real.log ((↑k : ℝ) ^ 20) ^ Bv *
                                                          scaleR μ ((↑k : ℝ) ^ 19) t ∧
                                                      |vm - v| ≤
                                                        Real.log ((↑k : ℝ) ^ 20) ^ Bv *
                                                          scaleR μ ((↑k : ℝ) ^ 19) t

private abbrev massResponseConstructEventsgap
    (F : Measure ℝ≥0)
    (μ : PtNorm 1)
    (h₀ : ℝ)
    (Bg : ℝ)
    (D : ℝ)
    (Cg : ℝ)
    (kg : ℕ) : Prop :=
  ∀ (k : ℕ),
    kg ≤ k →
      ∀ (t : ℝ),
        |t| ≤ 1 →
          ∀ (x : ℝ),
            |x| ≤ 1 →
              ∀ (pr : LayerProblem),
                pr.q = respTilt μ k t x →
                  respLayers (h₀ / 100) k ≤ pr.m →
                    pr.m < 2 * respLayers (h₀ / 100) k →
                      (∀ (J : Cls), (pr.grp J).Nonempty) →
                        (∀ (J : Cls),
                            ∀ y ∈ pr.grp J,
                              |(↑y : ℝ)| ≤
                                ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) *
                                  scaleW μ ((↑k : ℝ) ^ 20) t) →
                          (∀ y ∈ pr.grp Cls.A,
                              ∀ y' ∈ pr.grp Cls.B,
                                ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) *
                                    scaleW μ ((↑k : ℝ) ^ 20) t ≤
                                  (↑y' : ℝ) - (↑y : ℝ)) →
                            (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
                              (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
                                ∃ (G : Set RSample),
                                  MeasurableSet G ∧
                                    (sampleLaw F : Set RSample → ℝ≥0∞) Gᶜ ≤
                                        ENNReal.ofReal (Cg * ((↑k : ℝ) ^ 20) ^ (-D)) ∧
                                      ∀ ω ∈ G,
                                        |levelGap μ t (k ^ 19) pr (primaryField ω)| ≤
                                          Real.log ((↑k : ℝ) ^ 20) ^ Bg *
                                              ((↑k : ℝ) ^ 20) ^ (h₀ / 40000) *
                                            scaleR μ ((↑k : ℝ) ^ 20) t

/-- The conclusion of `mass_response_construct_events`. -/
private abbrev MassResponseConstructEventsConclusion : Prop :=
    ∀ (F : Measure ℝ≥0) [_probabilityF : IsProbabilityMeasure F],
    (UsefulLaw F) →
    ∀ (P : Measure (Config 1)) [_probabilityP : IsProbabilityMeasure P],
    (IsIIDWeights P F) →
    ∀ (μ : PtNorm 1),
    (IsTimeConstant P μ) →
    ∀ (K : ℝ),
    (0 < K) →
    ∀ (cU : ℝ) (U : ℝ),
    (0 < cU) →
    (0 < U) →
    ∀ (ku : ℕ) (ka : ℕ),
    (@massResponseConstructEventsArr P μ ka) →
    ∀ (klex : ℕ),
    (∀ (k : ℕ),
        klex ≤ k →
          ∀ (t : ℝ),
            |t| ≤ 1 →
              ∀ (x : ℝ),
                |x| ≤ 1 →
                  ∀ (pr : LayerProblem),
                    pr.q = respTilt μ k t x →
                      1 ≤ pr.m →
                        (∀ (J : Cls), (pr.grp J).Nonempty) →
                          ∀ᵐ (ω : RSample) ∂sampleLaw F,
                            ∀ (J : Cls),
                              (∃! W : FullWalk (k ^ 19) pr.m,
                                  IsLexOptimal μ t (k ^ 19) pr J ω W) ∧
                                levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊥ ∧
                                  levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊤) →
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1);
    (0 ≤ V) →
    let H : ℝ := K + |slopeCost μ 0| + 9 / 4 * V;
    (0 < H) →
    let W : ℝ := (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F).toReal;
    (0 ≤ W) →
    (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F ≤ ENNReal.ofReal W) →
    ∀ (kbig : ℕ) (h₀ : ℝ),
    (h₀ < 1 / 10000) →
    let ζ : ℝ := h₀ / 100;
    let a : ℝ := h₀ / 20000;
    ∀ (Bo : ℝ) (Bm : ℝ) (Bs : ℝ) (Bv : ℝ) (Bg : ℝ) (Ct : ℝ),
    (0 < Ct) →
    ∀ (kt : ℕ) (Ctd : ℝ),
    (0 < Ctd) →
    (@massResponseApplyBoundstel F P μ h₀ Ct kt Ctd) →
    ∀ (C0 : ℝ),
    (0 < C0) →
    ∀ (k0 : ℕ),
    (@massResponseConstructEventscrude P μ ζ a C0 k0) →
    let M : ℝ := 2 * (C0 + H);
    let ML : ℝ := 8 * M + 2 + 12 * H + 24 * W;
    (0 ≤ M) →
    let D : ℝ := 24;
    ∀ (Ci : ℝ),
    (0 < Ci) →
    ∀ (ki : ℕ),
    (@massResponseConstructEventsinitial F μ h₀ D Ci ki) →
    ∀ (Cs : ℝ),
    (0 < Cs) →
    ∀ (ks : ℕ),
    (@massResponseConstructEventsstrict F μ h₀ a Bs D Cs ks) →
    ∀ (Cv : ℝ),
    (0 < Cv) →
    ∀ (kv : ℕ),
    (@massResponseConstructEventsvals F μ h₀ Bv D Cv kv) →
    ∀ (Cg : ℝ),
    (0 < Cg) →
    ∀ (kg : ℕ),
    (@massResponseConstructEventsgap F μ h₀ Bg D Cg kg) →
    let Cg' : ℝ := Ci + (Cs + (Cv + Cg));
    (0 < Cg') →
    ∀ (B₀ : ℝ),
    (1 ≤ B₀ ∧ Bo ≤ B₀ ∧ Bm ≤ B₀ ∧ Bs ≤ B₀ ∧ Bv ≤ B₀) →
    ∀ (co : ℝ) (Co : ℝ),
    (0 < Co) →
    ∀ (ko : ℕ),
    (@massResponseApplyBoundsout F μ h₀ B₀ co Co ko) →
    ∀ (Cm : ℝ),
    (0 < Cm) →
    ∀ (km : ℕ),
    (@massResponseApplyBoundsmass F μ h₀ B₀ Cm km) →
    ∀ (kl : ℕ) (kb : ℕ) (kG : ℕ),
    let c : ℝ := min co (1 / 400);
    let C : ℝ := Ct * U + Ctd + (2 * U * Cm + Co + 4 * ML * √Cg' + 2 * (1 + 4 * K ^ 2) * Cg');
    ∀ (k : ℕ),
    (2 + ku + ka + klex + kbig + kt + k0 + ki + ks + kv + kg + ko + km + kl + kb + kG ≤ k) →
    ∀ (t : ℝ),
    (|t| ≤ 1) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (φ : ℝ → ℝ),
    (∀ (c : ℝ), |φ c| ≤ 1) →
    (LipschitzWith 1 φ) →
    let N : ℝ := (↑k : ℝ) ^ 20;
    let L : ℕ := k ^ 19;
    let n : ℕ := k ^ 20;
    let d : ℕ := respShift μ k t;
    let Q : ℝ := scaleR μ N t;
    let QL : ℝ := scaleR μ ((↑k : ℝ) ^ 19) t;
    let δ : ℝ := pr.q - deriv (slopeCost μ) t;
    let T : ℝ := N ^ 4;
    let bL : ℝ := lagWindow μ t B₀ n L;
    let ℓ : ℝ := Real.log N;
    let _P' : Measure RSample := sampleLaw F;
    let _O : Finset Site := siteSet h₀ n L d pr.m;
    let _I : Finset ℕ := Finset.range pr.m;
    let _S : Finset ℤ := {j ∈ Finset.Icc (-(↑n : ℤ) ^ 3) ((↑n : ℤ) ^ 3) | |(↑(j * (↑d : ℤ)) : ℝ)| ≤
      N ^ 3 / 2};
    let _A : RSample → ℝ := fun (ω : RSample) ↦ levelGap μ t L pr (primaryField ω);
    let _Φ : ℝ → ℝ := fun (b : ℝ) ↦ φ ((b - δ * (↑d : ℝ)) / Q);
    let _e : ℝ := 2 * U * N ^ (-(3 / 800 : ℝ));
    let _r : ℝ := N ^ (-D);
    (2 ≤ k) →
    (1 ≤ N) →
    (0 < N) →
    ((↑n : ℝ) = N) →
    (2 ≤ L) →
    ((↑L : ℝ) ≤ N) →
    (1 ≤ pr.m) →
    ((↑pr.m : ℝ) ≤ 2 * N) →
    (0 < Q) →
    (0 < QL) →
    (1 ≤ ℓ) →
    (0 ≤ T) →
    (bL = ℓ ^ B₀ * QL) →
    (0 ≤ bL) →
    (ℓ ^ B₀ ≤ N ^ (1 / 800 : ℝ)) →
    (ℓ ^ Bg ≤ N) →
    (2 * K ≤ (↑k : ℝ) ^ 20) →
    (6 ≤ n) →
    (1 ≤ respShift μ k t) →
    (scaleR μ ((↑k : ℝ) ^ 19) t ≤
        U * ((↑k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((↑k : ℝ) ^ 20) t) →
    (|deriv (slopeCost μ) t| + 1 / scaleR μ ((↑k : ℝ) ^ 20) t ≤
        ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - cU) →
    (0 < d) →
    (1 ≤ (↑d : ℝ)) →
    (scaleR μ ((↑k : ℝ) ^ 20) t ≤ K * (↑k : ℝ) ^ 20) →
    (scaleR μ ((↑k : ℝ) ^ 19) t ≤ K * (↑k : ℝ) ^ 20) →
    ((↑d : ℝ) ≤ N ^ 2) →
    (|δ| ≤ 1 / Q) →
    ((↑d : ℝ) / scaleW μ N t ≤ U * N ^ (-(1 / 100 : ℝ))) →
    (|δ| * (↑d : ℝ) ≤ H * N) →
    |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q
            (scaleR μ ((↑k : ℝ) ^ 20) t) (pr.grp Cls.A) (pr.grp Cls.B) (pr.price Cls.A)
            (pr.price Cls.B) φ -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ (ω : RSample),
              siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
                  (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o *
                φ
                  (levelGap μ t (k ^ 19) pr (primaryField ω) /
                    scaleR μ ((↑k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
      C * ((↑k : ℝ) ^ 20) ^ (-c)

/-- The proof of `mass_response_construct_events`, stated with names for its long hypotheses and
its conclusion. -/
private theorem mass_response_construct_events_core :
    MassResponseConstructEventsConclusion := by
  unfold MassResponseConstructEventsConclusion
  intro F probabilityF hU P probabilityP hP μ hμ K hK cU U hcU hUpos ku ka hArr klex hlex V hV H
    hH W hW hW' kbig h₀ hh ζ a Bo Bm Bs Bv Bg Ct hCt kt Ctd hCtd htel C0 hC0 k0 hcrude M ML hM₀ D
    Ci hCi ki hinitial Cs hCs ks hstrict Cv hCv kv hvals Cg hCg kg hgap Cg' hCg' B₀ hB₀ co Co hCo
    ko hout Cm hCm km hmass kl kb kG c C k hk t ht x hx pr hq hlo hhi hgrp hsize hsep hprice hzero
    φ hφ hLip N L n d Q QL δ T bL ℓ P' O I S A Φ e r hk₂ hN hNp hn hL hLR hm hmR hQ hQL hℓ hT hbL'
    hbL hlog hlogG hNK hn6 hd hQLQ hder hdpos hdreal hQup hQLup hdn hδ hdW hδd
  have hwindow₁ : bL ≤ K * N ^ 2 := by
    rw [hbL']
    have hh : ℓ ^ B₀ ≤ N := hlog.trans
      ((Real.rpow_le_rpow_of_exponent_le hN (show (1 / 800 : ℝ) ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one _))
    nlinarith only [mul_le_mul hh hQLup hQL.le hNp.le]
  have hwidth : bL / Q + (d : ℝ) / scaleW μ N t ≤ e := by
    have hqR : QL / Q ≤ U * N ^ (-(1 / 200 : ℝ)) := (div_le_iff₀ hQ).2 hQLQ
    have hlog₀ := Real.rpow_nonneg (zero_le_one.trans hℓ) B₀
    have hb : bL / Q ≤ U * N ^ (-(3 / 800 : ℝ)) := by
      rw [hbL', mul_div_assoc]
      calc
        _ ≤ N ^ (1 / 800 : ℝ) * (U * N ^ (-(1 / 200 : ℝ))) :=
          mul_le_mul hlog hqR (by positivity) (by positivity)
        _ = _ := by rw [mul_left_comm, ← Real.rpow_add hNp]; congr 2; norm_num
    have hd' := Real.rpow_le_rpow_of_exponent_le hN (show -(1 / 100 : ℝ) ≤ -(3 / 800 : ℝ) by
    norm_num)
    have h := hdW.trans (mul_le_mul_of_nonneg_left hd' hUpos.le)
    dsimp [e]
    linarith only [hb, h]
  have hdual : |dualSlopeCost μ (deriv (slopeCost μ) t)| ≤ H := by
    have hh := kernelPrice_eq_tangentLine F hU P hP μ hμ t (ht.trans (by norm_num)) (vtx 1 0)
    have he : dualSlopeCost μ (deriv (slopeCost μ) t) = slopeCost μ t - deriv (slopeCost μ) t * t :=
    by
      simpa [kernelPrice, tangentLine, vtx, sub_eq_add_neg] using hh
    have hdt : |deriv (slopeCost μ) t| ≤ V := by
      have hh := show |deriv (slopeCost μ) t| + 1 / Q ≤ V - cU from hder
      linarith only [hh, show 0 ≤ 1 / Q by positivity, hcU]
    have hdt' := mul_le_mul hdt ht (abs_nonneg _) hV
    have hst := profileRoot_abs_slopeCost_le μ t (ht.trans (by norm_num))
    have h := abs_sub (slopeCost μ t) (deriv (slopeCost μ) t * t)
    rw [abs_mul] at h
    rw [he]
    dsimp [H]
    linarith only [h, hst, hdt', hK]
  have hΦm : Measurable Φ := hLip.continuous.measurable.comp
    ((measurable_id.sub_const _).div_const _)
  have hΦ₁ (b : ℝ) : |Φ b| ≤ 1 := hφ _
  have hweight (ω : RSample) (v : ℝ) (hv : v ∈ Icc (-bL) bL) :
      |Φ (A ω + v) - φ (A ω / Q)| ≤ e := by
    have hLip' := hLip.dist_le_mul ((A ω + v - δ * d) / Q) (A ω / Q)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hLip'
    refine hLip'.trans ?_
    rw [← sub_div, show A ω + v - δ * d - A ω = v - δ * d by ring, abs_div, abs_of_pos hQ]
    have hh := abs_sub v (δ * d)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)] at hh
    have ht' : |v| ≤ bL := abs_le.mpr hv
    calc
      _ ≤ (bL + (1 / Q) * d) / Q := div_le_div_of_nonneg_right
        (hh.trans (add_le_add ht' (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))) hQ.le
      _ = bL / Q + (d : ℝ) / scaleW μ N t := by
        change _ = _ + (d : ℝ) / Q ^ 2
        field_simp
      _ ≤ _ := hwidth
  have hArr' := hArr k (by omega) t ht x hx pr hq hm hgrp
  have hLevel := hArr'.mono fun ω hω => hω.2.2.2
  have hFin : ∀ᵐ ω ∂P, ∀ J, ∃ r : ℝ, levelMin μ t L pr J ω = (r : EReal) :=
    hLevel.mono fun ω hω J => ⟨_, hω J⟩
  have hCont : ∀ᵐ ω ∂P, ∀ j ≤ pr.m, ∀ w, continuation μ t L pr ω j w ≠ ⊥ :=
    hArr'.mono fun ω hω j hj w => (hω.2.1 j hj w).1
  have hCut : ∀ᵐ ω ∂P, ∀ j ≤ pr.m, ∀ J, levelMin μ t L pr J ω =
      ⨅ w : ℤ, arrival μ t L pr J ω j w + continuation μ t L pr ω j w :=
    hArr'.mono fun ω hω j hj J => hω.2.2.1 J j hj
  have hLex := (hlex k (by omega) t ht x hx pr hq hm hgrp).mono fun ω hω => (hω .A).1
  have hLev (J : Cls) :
      eLpNorm (fun ω => (levelMin μ t L pr J ω).toReal) 2 P ≤ ENNReal.ofReal (M * N ^ 2) := by
    let B := groupValue L pr.m pr.q (pr.grp J) (pr.price J) 0
    let h := dualSlopeCost μ (deriv (slopeCost μ) t)
    have hB := hcrude k (by omega) t ht pr.m hlo hhi x hx (pr.grp J) (hgrp J)
      (hsize J) (pr.price J) (hprice J) (hzero J) 0 (Or.inl rfl)
    rw [← hq] at hB
    simp only [Real.rpow_two, sq_abs] at hB
    have hB' := mass_eLpNorm_le_of_sq_integral (measurable_groupValue L pr.m pr.q (pr.grp J)
    (pr.price J) 0)
      (show 0 ≤ C0 * ((pr.m : ℝ) * (k : ℝ) ^ 19) by positivity) hB.1 hB.2
    have heq : (fun ω => (levelMin μ t L pr J ω).toReal) =ᵐ[P]
        B + (fun _ => -((pr.m : ℝ) * (L : ℝ) * h)) := by
      filter_upwards [hLevel] with ω hω
      rw [hω J, EReal.toReal_coe]
      change _ = B ω + _
      ring
    have hconst : eLpNorm (fun _ : Config 1 => -((pr.m : ℝ) * (L : ℝ) * h)) 2 P =
        ENNReal.ofReal ((pr.m : ℝ) * (L : ℝ) * |h|) := by
      rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (pr.m : ℝ) * (L : ℝ))]
    rw [eLpNorm_congr_ae heq]
    refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add hB' hconst.le).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul hmR hLR (Nat.cast_nonneg _) (by positivity : 0 ≤ 2 * N)
    have hh' : (pr.m : ℝ) * (L : ℝ) * |h| ≤ 2 * N ^ 2 * H := by
      nlinarith only [mul_le_mul hh hdual (abs_nonneg h) (by positivity : 0 ≤ 2 * N * N)]
    rw [← Nat.cast_pow]
    dsimp only [M]
    nlinarith only [hh', mul_le_mul_of_nonneg_left hh hC0.le]
  obtain ⟨Gin, hGin, htGin, hgGin⟩ := hinitial k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep
    hprice hzero
  obtain ⟨Gs, hGs, htGs, hgGs⟩ := hstrict k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep
    hprice hzero
  obtain ⟨Gv, hGv, htGv, hgGv⟩ := hvals k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep hprice
    hzero
  obtain ⟨Gg, hGg, htGg, hgGg⟩ := hgap k (by omega) t ht x hx pr hq hlo hhi hgrp hsize hsep hprice
    hzero
  have hArsample := (measurePreserving_primaryField F hP).quasiMeasurePreserving.ae hArr'
  obtain ⟨Ga, hGa, htGa, hgGa⟩ := repair_measurableWitness_of_ae hArsample
  have hr : 0 ≤ r := Real.rpow_nonneg hNp.le _
  obtain ⟨hvg, htvg⟩ := mass_response_tail_inter hr hCv.le hCg.le hGv hGg htGv htGg
  obtain ⟨hsvg, htsvg⟩ := mass_response_tail_inter hr hCs.le (add_nonneg hCv.le hCg.le) hGs hvg htGs
    htvg
  obtain ⟨hisvg, htisvg⟩ := mass_response_tail_inter hr hCi.le (by positivity : 0 ≤ Cs + (Cv + Cg))
    hGin hsvg htGin htsvg
  let G := (Gin ∩ (Gs ∩ (Gv ∩ Gg))) ∩ Ga
  have hG : MeasurableSet G := hisvg.inter hGa
  have htG : P' Gᶜ ≤ ENNReal.ofReal (Cg' * r) := by
    dsimp only [G, P']
    rw [compl_inter]
    exact (measure_union_le _ _).trans (by rw [htGa, add_zero]; exact htisvg)
  have htGr : P'.real Gᶜ ≤ Cg' * r := by
    change (P' Gᶜ).toReal ≤ _
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htG).trans_eq (ENNReal.toReal_ofReal (by
    positivity))
  have hsqrt : Real.sqrt (P'.real Gᶜ) ≤ Real.sqrt Cg' * N ^ (-(12 : ℝ)) := by
    refine (Real.sqrt_le_sqrt htGr).trans_eq ?_
    change Real.sqrt (Cg' * N ^ (-D)) = _
    rw [Real.sqrt_mul hCg'.le, Real.sqrt_eq_rpow (N ^ (-D)), ← Real.rpow_mul hNp.le]
    congr 2
    norm_num [D]
  have hOsub : O ⊆ I ×ˢ S := by
    intro o ho
    have hh := Finset.mem_filter.mp ho
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hh.1
    exact Finset.mem_product.mpr ⟨hi, Finset.mem_filter.mpr ⟨hj, by
      simpa only [Int.cast_mul, Int.cast_natCast, hn] using hh.2.2.2⟩⟩
  have hcover (ω : RSample) (hω : ω ∈ G) (i : ℕ) (hi : i ∈ I) :
      ∀ᵐ b : ℝ ∂volume, dStar μ t L d n pr ω i b ≠ 0 →
        |b - A ω| ≤ bL ∧ ∃ j ∈ S, ContribOK μ t L d n pr bL ω (i, j) b := by
    have hip := Finset.mem_range.mp hi
    rcases hω with ⟨⟨hωi, hωs, hωv, _⟩, hωa⟩
    by_cases hz : i = 0
    · subst i
      exact ae_of_all _ fun b hb => (hb (hgGin ω hωi b)).elim
    have ha := (hgGa ω hωa).1
    have h₁ := mass_strict_lags_ae μ t L pr (primaryField ω) i
      (fun J => ha J i (by omega) hip.le)
    have h₂ := mass_strict_lags_ae μ t L pr (primaryField ω) (i + 1)
      (fun J => ha J (i + 1) (by omega) hip)
    filter_upwards [h₁, h₂] with b ht₁ ht₂ hstar
    obtain ⟨_, z, hz, hzN, hnear, hza, hzb, _⟩ := hgGs ω hωs i hip b ht₁ ht₂ hstar
    have hBs : ℓ ^ Bs * QL ≤ bL := by
      rw [hbL']
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ hB₀.2.2.2.1) hQL.le
    have hBv : ℓ ^ Bv * QL ≤ bL := by
      rw [hbL']
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ hB₀.2.2.2.2) hQL.le
    obtain ⟨j, hj, hjz⟩ := mass_mem_cell_of_cutoff_bound hn6 hdpos (by rw [hn]; exact hdn)
      (by rw [hn]; exact hzN)
    obtain ⟨vp, vm, v, hvp, hvm, hv, hp, hm'⟩ := hgGv ω hωv i hip b
    refine ⟨hnear.trans hBs, j, (by simpa only [S, hn] using hj), ⟨z, hjz, hz, ht₁, ht₂, ?_, ?_⟩,
      v, vp, vm, hv, hvp, hvm, hp.trans hBv, hm'.trans hBv⟩
    · exact hza.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hBs) _)
    · exact hzb.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hBs) _)
  exact @mass_response_apply_bounds F inferInstance P inferInstance hP μ K hK U hUpos ku ka klex
    hH hW hW' kbig h₀ hh Bg Ct hCt kt Ctd hCtd htel C0 hC0 k0 hM₀ Ci hCi ki Cs hCs ks Cv hCv kv Cg
    hCg kg B₀ co Co hCo ko hout Cm hCm km hmass kl kb kG k hk t ht x hx pr hq hlo hhi hgrp hsize
    hsep hprice hzero φ hφ hLip hk₂ hN hNp hL hLR hm hmR hQ hT hbL hlogG hNK hd hdreal hQup hdW
    hδd hwindow₁ hdual hΦm hΦ₁ hweight hFin hCont hCut hLex hLev Gin Gs Gv Gg hgGg Ga hG htGr
    hsqrt hOsub hcover

private theorem mass_response_construct_events :
    ∀ (F : Measure ℝ≥0) [_probabilityF : IsProbabilityMeasure F],
    (UsefulLaw F) →
    ∀ (P : Measure (Config 1)) [_probabilityP : IsProbabilityMeasure P],
    (IsIIDWeights P F) →
    ∀ (μ : PtNorm 1),
    (IsTimeConstant P μ) →
    ∀ (K : ℝ),
    (0 < K) →
    ∀ (cU : ℝ) (U : ℝ),
    (0 < cU) →
    (0 < U) →
    ∀ (ku : ℕ) (ka : ℕ),
    (@massResponseConstructEventsArr P μ ka) →
    ∀ (klex : ℕ),
    (∀ (k : ℕ),
        klex ≤ k →
          ∀ (t : ℝ),
            |t| ≤ 1 →
              ∀ (x : ℝ),
                |x| ≤ 1 →
                  ∀ (pr : LayerProblem),
                    pr.q = respTilt μ k t x →
                      1 ≤ pr.m →
                        (∀ (J : Cls), (pr.grp J).Nonempty) →
                          ∀ᵐ (ω : RSample) ∂sampleLaw F,
                            ∀ (J : Cls),
                              (∃! W : FullWalk (k ^ 19) pr.m,
                                  IsLexOptimal μ t (k ^ 19) pr J ω W) ∧
                                levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊥ ∧
                                  levelMin μ t (k ^ 19) pr J (primaryField ω) ≠ ⊤) →
    let V : ℝ := ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1);
    (0 ≤ V) →
    let H : ℝ := K + |slopeCost μ 0| + 9 / 4 * V;
    (0 < H) →
    let W : ℝ := (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F).toReal;
    (0 ≤ W) →
    (eLpNorm (fun (x : ℝ≥0) ↦ (↑x : ℝ)) 2 F ≤ ENNReal.ofReal W) →
    ∀ (kbig : ℕ) (h₀ : ℝ),
    (h₀ < 1 / 10000) →
    let ζ : ℝ := h₀ / 100;
    let a : ℝ := h₀ / 20000;
    ∀ (Bo : ℝ) (Bm : ℝ) (Bs : ℝ) (Bv : ℝ) (Bg : ℝ) (Ct : ℝ),
    (0 < Ct) →
    ∀ (kt : ℕ) (Ctd : ℝ),
    (0 < Ctd) →
    (@massResponseApplyBoundstel F P μ h₀ Ct kt Ctd) →
    ∀ (C0 : ℝ),
    (0 < C0) →
    ∀ (k0 : ℕ),
    (@massResponseConstructEventscrude P μ ζ a C0 k0) →
    let M : ℝ := 2 * (C0 + H);
    let ML : ℝ := 8 * M + 2 + 12 * H + 24 * W;
    (0 ≤ M) →
    let D : ℝ := 24;
    ∀ (Ci : ℝ),
    (0 < Ci) →
    ∀ (ki : ℕ),
    (@massResponseConstructEventsinitial F μ h₀ D Ci ki) →
    ∀ (Cs : ℝ),
    (0 < Cs) →
    ∀ (ks : ℕ),
    (@massResponseConstructEventsstrict F μ h₀ a Bs D Cs ks) →
    ∀ (Cv : ℝ),
    (0 < Cv) →
    ∀ (kv : ℕ),
    (@massResponseConstructEventsvals F μ h₀ Bv D Cv kv) →
    ∀ (Cg : ℝ),
    (0 < Cg) →
    ∀ (kg : ℕ),
    (@massResponseConstructEventsgap F μ h₀ Bg D Cg kg) →
    let Cg' : ℝ := Ci + (Cs + (Cv + Cg));
    (0 < Cg') →
    ∀ (B₀ : ℝ),
    (1 ≤ B₀ ∧ Bo ≤ B₀ ∧ Bm ≤ B₀ ∧ Bs ≤ B₀ ∧ Bv ≤ B₀) →
    ∀ (co : ℝ) (Co : ℝ),
    (0 < Co) →
    ∀ (ko : ℕ),
    (@massResponseApplyBoundsout F μ h₀ B₀ co Co ko) →
    ∀ (Cm : ℝ),
    (0 < Cm) →
    ∀ (km : ℕ),
    (@massResponseApplyBoundsmass F μ h₀ B₀ Cm km) →
    ∀ (kl : ℕ) (kb : ℕ) (kG : ℕ),
    let c : ℝ := min co (1 / 400);
    let C : ℝ := Ct * U + Ctd + (2 * U * Cm + Co + 4 * ML * √Cg' + 2 * (1 + 4 * K ^ 2) * Cg');
    ∀ (k : ℕ),
    (2 + ku + ka + klex + kbig + kt + k0 + ki + ks + kv + kg + ko + km + kl + kb + kG ≤ k) →
    ∀ (t : ℝ),
    (|t| ≤ 1) →
    ∀ (x : ℝ),
    (|x| ≤ 1) →
    ∀ (pr : LayerProblem),
    (pr.q = respTilt μ k t x) →
    (respLayers (h₀ / 100) k ≤ pr.m) →
    (pr.m < 2 * respLayers (h₀ / 100) k) →
    (∀ (J : Cls), (pr.grp J).Nonempty) →
    (∀ (J : Cls),
        ∀ y ∈ pr.grp J,
          |(↑y : ℝ)| ≤ ((↑k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((↑k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp Cls.A,
        ∀ y' ∈ pr.grp Cls.B,
          ((↑k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((↑k : ℝ) ^ 20) t ≤
            (↑y' : ℝ) - (↑y : ℝ)) →
    (∀ (J : Cls), ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ (J : Cls), ∃ y ∈ pr.grp J, pr.price J y = 0) →
    ∀ (φ : ℝ → ℝ),
    (∀ (c : ℝ), |φ c| ≤ 1) →
    (LipschitzWith 1 φ) →
    let N : ℝ := (↑k : ℝ) ^ 20;
    let L : ℕ := k ^ 19;
    let n : ℕ := k ^ 20;
    let d : ℕ := respShift μ k t;
    let Q : ℝ := scaleR μ N t;
    let QL : ℝ := scaleR μ ((↑k : ℝ) ^ 19) t;
    let δ : ℝ := pr.q - deriv (slopeCost μ) t;
    let T : ℝ := N ^ 4;
    let bL : ℝ := lagWindow μ t B₀ n L;
    let ℓ : ℝ := Real.log N;
    let _P' : Measure RSample := sampleLaw F;
    let _O : Finset Site := siteSet h₀ n L d pr.m;
    let _I : Finset ℕ := Finset.range pr.m;
    let _S : Finset ℤ := {j ∈ Finset.Icc (-(↑n : ℤ) ^ 3) ((↑n : ℤ) ^ 3) | |(↑(j * (↑d : ℤ)) : ℝ)| ≤
      N ^ 3 / 2};
    let _A : RSample → ℝ := fun (ω : RSample) ↦ levelGap μ t L pr (primaryField ω);
    let _Φ : ℝ → ℝ := fun (b : ℝ) ↦ φ ((b - δ * (↑d : ℝ)) / Q);
    let _e : ℝ := 2 * U * N ^ (-(3 / 800 : ℝ));
    let _r : ℝ := N ^ (-D);
    (2 ≤ k) →
    (1 ≤ N) →
    (0 < N) →
    ((↑n : ℝ) = N) →
    (2 ≤ L) →
    ((↑L : ℝ) ≤ N) →
    (1 ≤ pr.m) →
    ((↑pr.m : ℝ) ≤ 2 * N) →
    (0 < Q) →
    (0 < QL) →
    (1 ≤ ℓ) →
    (0 ≤ T) →
    (bL = ℓ ^ B₀ * QL) →
    (0 ≤ bL) →
    (ℓ ^ B₀ ≤ N ^ (1 / 800 : ℝ)) →
    (ℓ ^ Bg ≤ N) →
    (2 * K ≤ (↑k : ℝ) ^ 20) →
    (6 ≤ n) →
    (1 ≤ respShift μ k t) →
    (scaleR μ ((↑k : ℝ) ^ 19) t ≤
        U * ((↑k : ℝ) ^ 20) ^ (-(1 / 200 : ℝ)) * scaleR μ ((↑k : ℝ) ^ 20) t) →
    (|deriv (slopeCost μ) t| + 1 / scaleR μ ((↑k : ℝ) ^ 20) t ≤
        ((↑μ : Seminorm ℝ (Pt 1)) : Pt 1 → ℝ) (pt2 0 1) - cU) →
    (0 < d) →
    (1 ≤ (↑d : ℝ)) →
    (scaleR μ ((↑k : ℝ) ^ 20) t ≤ K * (↑k : ℝ) ^ 20) →
    (scaleR μ ((↑k : ℝ) ^ 19) t ≤ K * (↑k : ℝ) ^ 20) →
    ((↑d : ℝ) ≤ N ^ 2) →
    (|δ| ≤ 1 / Q) →
    ((↑d : ℝ) / scaleW μ N t ≤ U * N ^ (-(1 / 100 : ℝ))) →
    (|δ| * (↑d : ℝ) ≤ H * N) →
    |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q
            (scaleR μ ((↑k : ℝ) ^ 20) t) (pr.grp Cls.A) (pr.grp Cls.B) (pr.price Cls.A)
            (pr.price Cls.B) φ -
          ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
            ∫ (ω : RSample),
              siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr
                  (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o *
                φ
                  (levelGap μ t (k ^ 19) pr (primaryField ω) /
                    scaleR μ ((↑k : ℝ) ^ 20) t) ∂sampleLaw F| ≤
      C * ((↑k : ℝ) ^ 20) ^ (-c) :=
  mass_response_construct_events_core

/-- **i:sumX** (pl:3526, 4371–4380), conditional on the published inputs.
The types of the assembled exports supply the exact propositions for the input binders. -/
theorem sumX_bound_of_useful_of_inputs
    (h_siteLambda_pos_mem_encounterSet : type_of% @siteLambda_pos_mem_encounterSet)
    (h_ae_existsUnique_isLexOptimal : type_of% @ae_existsUnique_isLexOptimal)
    (h_encounterSet_moment_le_of_useful : type_of% @encounterSet_moment_le_of_useful)
    (h_lagValues_near_lagMin : type_of% @lagValues_near_lagMin)
    (h_optionWalk_repair : type_of% @optionWalk_repair)
    (h_continuation_shift_near : type_of% @continuation_shift_near)
    (h_ae_levelMin_eq : type_of% @ae_levelMin_eq)
    (h_resp_units_of_useful : type_of% @resp_units_of_useful) (h_siteLambda_outside_le : ∀
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ), ∃
    h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ : ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ → ∃ c₄ C : ℝ, 0 < c₄
    ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr :
    LayerProblem, pr.q = respTilt μ k t x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers
    (h₀ / 100) k → (∀ J, (pr.grp J).Nonempty) →
    (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20)
    t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → (∀ o ∈
    ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^ 3)).filter
    fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet h₀
    (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, Integrable (fun ω => siteLambda μ t (k ^ 19)
    (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o) (sampleLaw F)) ∧ ∑ o ∈
    ((Finset.range pr.m ×ˢ Finset.Icc (-((k ^ 20 : ℕ) : ℤ) ^ 3) (((k ^ 20 : ℕ) : ℤ) ^ 3)).filter
    fun o : Site => |((o.2 * (respShift μ k t) : ℤ) : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3 / 2) \ siteSet h₀
    (k ^ 20) (k ^ 19) (respShift μ k t) pr.m, ∫ ω, siteLambda μ t (k ^ 19) (respShift μ k t)
    (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19)) ω o ∂sampleLaw F ≤ C * ((k : ℝ) ^ 20) ^
    (-c₄)) (h_strict_labels : type_of% @strict_labels)
    (h_levelGap_le_holdsWOP : type_of% @levelGap_le_holdsWOP)
    (h_response_sub_sum_dStar_le : type_of% @response_sub_sum_dStar_le)
    (h_groupValue_crude_of_useful : type_of% @groupValue_crude_of_useful) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h₀ :
    ℝ, 0 < h₀ → h₀ < h₁ → ∃ B₁ : ℝ, ∀ B₀ : ℝ, B₁ ≤ B₀ → ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∃ k₀ : ℕ, ∀ k
    : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ x : ℝ, |x| ≤ 1 → ∀ pr : LayerProblem, pr.q = respTilt μ k t
    x → respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
    (∀ J, (pr.grp J).Nonempty) →
    (∀ J, ∀ y ∈ pr.grp J, |(y : ℝ)| ≤ ((k : ℝ) ^ 20) ^ (h₀ / 20000) * scaleW μ ((k : ℝ) ^ 20) t) →
    (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, ((k : ℝ) ^ 20) ^ (-(h₀ / 20000)) * scaleW μ ((k : ℝ) ^ 20)
    t ≤ (y' : ℝ) - y) → (∀ J, ∀ y ∈ pr.grp J, 0 ≤ pr.price J y) →
    (∀ J, ∃ y ∈ pr.grp J, pr.price J y = 0) → ∀ φ : ℝ → ℝ, (∀ c, |φ c| ≤ 1) → LipschitzWith 1 φ →
      |responseFunctional P (k ^ 19) pr.m (respShift μ k t) pr.q (scaleR μ ((k : ℝ) ^ 20) t) (pr.grp
      .A) (pr.grp .B) (pr.price .A) (pr.price .B) φ -
        ∑ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
          ∫ ω, siteX μ t (k ^ 19) (respShift μ k t) (k ^ 20) pr (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
          ω o * φ (levelGap μ t (k ^ 19) pr (primaryField ω) / scaleR μ ((k : ℝ) ^ 20) t) ∂sampleLaw
          F| ≤
        C * ((k : ℝ) ^ 20) ^ (-c₁) := by
  classical
  let : IsProbabilityMeasure (sampleLaw F) := by unfold sampleLaw; infer_instance
  obtain ⟨hO, hhO, hout⟩ := h_siteLambda_outside_le F hU P hP μ hμ
  obtain ⟨hM, hhM, hmass⟩ := mass_bound_of_useful_of_inputs h_siteLambda_pos_mem_encounterSet
    h_ae_existsUnique_isLexOptimal h_encounterSet_moment_le_of_useful F hU P hP μ hμ
  obtain ⟨K, hK, hscale⟩ := mass_response_scale_upper μ
  obtain ⟨cU, U, hcU, hUpos, ku, hunits⟩ := h_resp_units_of_useful F hU P hP μ hμ
  obtain ⟨ka, hArr⟩ := h_ae_levelMin_eq F hU P hP μ hμ
  obtain ⟨klex, hlex⟩ := h_ae_existsUnique_isLexOptimal F hU P hP μ hμ
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let H := K + |slopeCost μ 0| + (9 / 4) * V
  have hH : 0 < H := by dsimp [H]; positivity
  let W := (eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F).toReal
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hW' : eLpNorm (fun x : ℝ≥0 => (x : ℝ)) 2 F ≤ ENNReal.ofReal W :=
    (ENNReal.ofReal_toReal (mass_eLpNorm_weight_lt_top F hU).ne).ge
  obtain ⟨kbig, hkbig⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (eventually_ge_atTop (max 6 (max (2 * K) (K ^ 2))))
  refine ⟨min (1 / 10000) (min hO hM), lt_min (by norm_num) (lt_min hhO hhM), ?_⟩
  intro h₀ hh₀ hh₀'
  have hh : h₀ < 1 / 10000 := hh₀'.trans_le (min_le_left _ _)
  have hhO' := hh₀'.trans_le ((min_le_right _ _).trans (min_le_left hO hM))
  have hhM' := hh₀'.trans_le ((min_le_right _ _).trans (min_le_right hO hM))
  let ζ := h₀ / 100
  let a := h₀ / 20000
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ' : ζ < 1 / 100 := by dsimp [ζ]; linarith only [hh]
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨Bo, hout⟩ := hout h₀ hh₀ hhO'
  obtain ⟨Bm, hmass⟩ := hmass h₀ hh₀ hhM'
  obtain ⟨Bs, _, hstrict⟩ := h_strict_labels F hU P hP μ hμ h₀ hh₀ hh
  obtain ⟨Bv, _, hvals⟩ := h_lagValues_near_lagMin F hU P hP μ hμ h₀ hh₀ hh
  obtain ⟨Bg, _, hgap⟩ := h_levelGap_le_holdsWOP F hU P hP μ hμ h₀ hh₀ hh
  obtain ⟨Ct, hCt, kt, htel⟩ := h_response_sub_sum_dStar_le F hU P hP μ hμ h₀ hh₀ hh
  obtain ⟨Ctd, hCtd, htel⟩ := htel 1 (by norm_num)
  obtain ⟨C0, hC0, k0, hcrude⟩ :=
    (h_groupValue_crude_of_useful F hU P hP μ hμ ζ a hζ hζ' ha).1 2 (by norm_num)
  let M := 2 * (C0 + H)
  let ML := 8 * M + 2 + 12 * H + 24 * W
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hML : 0 < ML := by dsimp [ML]; positivity
  let D : ℝ := 24
  have hD : 0 < D := by norm_num [D]
  obtain ⟨Ci, hCi, ki, hinitial⟩ := mass_initial_dStar_zero_of_inputs h_lagValues_near_lagMin
    h_optionWalk_repair h_continuation_shift_near h_ae_levelMin_eq h_resp_units_of_useful F hU P hP
    μ hμ h₀ hh₀ hh D hD
  obtain ⟨Cs, hCs, ks, hstrict⟩ := hstrict D hD
  obtain ⟨Cv, hCv, kv, hvals⟩ := hvals D hD
  obtain ⟨Cg, hCg, kg, hgap⟩ := hgap D hD
  let Cg' := Ci + (Cs + (Cv + Cg))
  have hCg' : 0 < Cg' := by dsimp [Cg']; positivity
  refine ⟨max 1 (max Bo (max Bm (max Bs Bv))), ?_⟩
  intro B₀ hB₀
  simp only [max_le_iff] at hB₀
  obtain ⟨co, Co, hco, hCo, ko, hout⟩ := hout B₀ hB₀.2.1
  obtain ⟨Cm, hCm, km, hmass⟩ := hmass B₀ hB₀.2.2.1 (1 / 800) (by norm_num)
  obtain ⟨kl, hkl⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  obtain ⟨kb, hkb⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le B₀ (by norm_num : (0 : ℝ) < 1 / 800) one_pos)
  obtain ⟨kG, hkG⟩ := repair_eventually_pow_nat (p := 20) (by decide)
    (repair_eventually_log_rpow_le Bg (by norm_num : (0 : ℝ) < 1) one_pos)
  let c := min co (1 / 400)
  have hc : 0 < c := lt_min hco (by norm_num)
  let C := Ct * U + Ctd + (2 * U * Cm + Co + 4 * ML * Real.sqrt Cg' + 2 * (1 + 4 * K ^ 2) * Cg')
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c, C, hc, hC, 2 + ku + ka + klex + kbig + kt + k0 + ki + ks + kv + kg + ko + km + kl + kb
  + kG, ?_⟩
  intro k hk t ht x hx pr hq hlo hhi hgrp hsize hsep hprice hzero φ hφ hLip
  let N := (k : ℝ) ^ 20
  let L : ℕ := k ^ 19
  let n : ℕ := k ^ 20
  let d := respShift μ k t
  let Q := scaleR μ N t
  let QL := scaleR μ ((k : ℝ) ^ 19) t
  let δ := pr.q - deriv (slopeCost μ) t
  let T := N ^ 4
  let bL := lagWindow μ t B₀ n L
  let ℓ := Real.log N
  let P' := sampleLaw F
  let O := siteSet h₀ n L d pr.m
  let I := Finset.range pr.m
  let S := (Finset.Icc (-((n : ℤ) ^ 3)) ((n : ℤ) ^ 3)).filter
    (fun j => |((j * d : ℤ) : ℝ)| ≤ N ^ 3 / 2)
  let A (ω : RSample) := levelGap μ t L pr (primaryField ω)
  let Φ (b : ℝ) := φ ((b - δ * d) / Q)
  let e := 2 * U * N ^ (-(3 / 800 : ℝ))
  let r := N ^ (-D)
  have hk₂ : 2 ≤ k := by omega
  have hk₁ : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hN : 1 ≤ N := one_le_pow₀ hkR
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hn : (n : ℝ) = N := Nat.cast_pow k 20
  have hL : 2 ≤ L := hk₂.trans (Nat.le_self_pow (by decide) k)
  have hLR : (L : ℝ) ≤ N := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hkR (by decide)
  have hm : 1 ≤ pr.m := (repair_one_le_respLayers hk₁ ζ).trans hlo
  have hmR : (pr.m : ℝ) ≤ 2 * N := by
    dsimp only [N]
    exact_mod_cast hhi.le.trans (Nat.mul_le_mul_left 2 (repair_respLayers_le hk₁ hζ'.le))
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hNp t).1
  have hQL : 0 < QL := (FPPLattice.Provider.scaleR_spec μ (pow_pos (zero_lt_one.trans_le hkR) _)
    t).1
  have hℓ : 1 ≤ ℓ := hkl k (by omega)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hbL' : bL = ℓ ^ B₀ * QL := by simp only [bL, lagWindow, hn, L, Nat.cast_pow]; rfl
  have hbL : 0 ≤ bL := by
    rw [hbL']
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hℓ) _) hQL.le
  have hlog : ℓ ^ B₀ ≤ N ^ (1 / 800 : ℝ) := by simpa only [one_mul] using hkb k (by omega)
  have hlogG : ℓ ^ Bg ≤ N := by simpa only [one_mul, Real.rpow_one] using hkG k (by omega)
  have hbig := hkbig k (by omega)
  simp only [max_le_iff] at hbig
  obtain ⟨hN6, hNK, hNd⟩ := hbig
  have hn6 : 6 ≤ n := by exact_mod_cast (show (6 : ℝ) ≤ n by rwa [hn])
  obtain ⟨hd, hdscale, _, hQLQ, hder⟩ := hunits k (by omega) t ht
  have hdpos : 0 < d := hd
  have hdreal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hQup, hQLup, hdup⟩ := hscale k hk₁ t ht
  have hdn : (d : ℝ) ≤ N ^ 2 := hdup.trans (by
    rw [show N ^ 2 = N * N by ring]
    exact mul_le_mul_of_nonneg_right hNd hNp.le)
  have hδeq : δ = x / Q := by simp only [δ, hq, respTilt, Q, N, add_sub_cancel_left]
  have hδ : |δ| ≤ 1 / Q := by
    rw [hδeq, abs_div, abs_of_pos hQ]
    exact div_le_div_of_nonneg_right hx hQ.le
  have hdW : (d : ℝ) / scaleW μ N t ≤ U * N ^ (-(1 / 100 : ℝ)) :=
    (div_le_iff₀ (show 0 < scaleW μ N t from pow_pos hQ 2)).2 hdscale
  have hdQ : (d : ℝ) ≤ Q ^ 2 := (repair_respShift_le μ k t).trans
    (pow_le_pow_left₀ hQL.le (scaleR_mono μ (pow_pos (zero_lt_one.trans_le hkR) 19)
      (pow_le_pow_right₀ hkR (by decide)) t) 2)
  have hδd : |δ| * d ≤ H * N := by
    have hh := mul_le_mul hδ hdQ (Nat.cast_nonneg _) (by positivity : 0 ≤ 1 / Q)
    rw [show (1 / Q) * Q ^ 2 = Q by field_simp] at hh
    have hVH : K ≤ H := by
      dsimp [H]
      linarith only [abs_nonneg (slopeCost μ 0), hV]
    exact (hh.trans hQup).trans (mul_le_mul_of_nonneg_right hVH hNp.le)
  exact @mass_response_construct_events F inferInstance hU P inferInstance hP μ hμ K hK cU U hcU
    hUpos ku ka hArr klex hlex hV hH hW hW' kbig h₀ hh Bo Bm Bs Bv Bg Ct hCt kt Ctd hCtd htel C0
    hC0 k0 hcrude hM₀ Ci hCi ki hinitial Cs hCs ks hstrict Cv hCv kv hvals Cg hCg kg hgap hCg' B₀
    hB₀ co Co hCo ko hout Cm hCm km hmass kl kb kG k hk t ht x hx pr hq hlo hhi hgrp hsize hsep
    hprice hzero φ hφ hLip hk₂ hN hNp hn hL hLR hm hmR hQ hQL hℓ hT hbL' hbL hlog hlogG hNK hn6 hd
    hQLQ hder hdpos hdreal hQup hQLup hdn hδ hdW hδd

end FPPCurvature
