/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.CutoffRigidity.ConvexInteractionTheorem
public import LeanPool.CutoffRigidity.FiberNorm
public import LeanPool.CutoffRigidity.EllipticRegularity.GlobalHigherRegularity
public import LeanPool.CutoffRigidity.EllipticRegularity.WeightedEquation
public import LeanPool.CutoffRigidity.EuclideanGaussianSplitting
public import LeanPool.CutoffRigidity.Friedrichs.ChartCoefficients
public import LeanPool.CutoffRigidity.Friedrichs.ChartEnergy
public import LeanPool.CutoffRigidity.Friedrichs.ChartGradientEstimate
public import LeanPool.CutoffRigidity.Friedrichs.ChartGradientLimit
public import LeanPool.CutoffRigidity.Friedrichs.ChartRepresentatives
public import LeanPool.CutoffRigidity.Friedrichs.ChartTestFunctions
public import LeanPool.CutoffRigidity.Friedrichs.ChartTestPairing
public import LeanPool.CutoffRigidity.Friedrichs.ChartRegularity
public import LeanPool.CutoffRigidity.Friedrichs.ChartWeakEquation
public import LeanPool.CutoffRigidity.Friedrichs.ContinuousRepresentatives
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionConservativity
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionDynkin
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionPositivity
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionResolventLaplace
public import LeanPool.CutoffRigidity.Friedrichs.DiffusionTransitionKernel
public import LeanPool.CutoffRigidity.Friedrichs.FormContraction
public import LeanPool.CutoffRigidity.Friedrichs.FriedrichsKernel
public import LeanPool.CutoffRigidity.Friedrichs.Resolvent
public import LeanPool.CutoffRigidity.Friedrichs.ResolventLaplace
public import LeanPool.CutoffRigidity.Friedrichs.SemigroupSmoothing
public import LeanPool.CutoffRigidity.GaussianTransport.LowerBound
public import LeanPool.CutoffRigidity.GaussianTransport.RiemannianLowerBound
public import LeanPool.CutoffRigidity.RiemannianSplitting.Extra.SplitPotential
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_normalized_convexInteraction_theorem :
    ∀ {d : ℕ} {ρ : ℝ} {W : EuclideanSpace ℝ (Fin d) → ℝ},
      0 < d →
        ContDiff ℝ 2 W →
          ConvexOn ℝ Set.univ W →
            0 < ρ →
             (∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
               W (x + t • CutoffRigidity.diagonalDirection d) = W x) →
              have Z : ℝ :=
               @MeasureTheory.integral _ _ _ _
                MeasureTheory.MeasureSpace.toMeasurableSpace
                MeasureTheory.MeasureSpace.volume fun (x : EuclideanSpace ℝ (Fin d)) ↦
                Real.exp (-(ρ / 2 * ‖x‖ ^ 2 + W x));
              have Wn : EuclideanSpace ℝ (Fin d) → ℝ :=
               fun (x : EuclideanSpace ℝ (Fin d)) ↦ W x + Real.log Z;
              ∃ (hVn :
               ContDiff ℝ (F := ℝ) 2 fun (x : EuclideanSpace ℝ (Fin d)) ↦
                ρ / 2 * ‖x‖ ^ 2 + Wn x)
               (hp :
               MeasureTheory.IsProbabilityMeasure (α := EuclideanSpace ℝ (Fin d)) (m0 :=
                MeasureTheory.MeasureSpace.toMeasurableSpace)
                (CutoffRigidity.gibbsMeasure MeasureTheory.MeasureSpace.volume
                 fun (x : EuclideanSpace ℝ (Fin d)) ↦ ρ / 2 * ‖x‖ ^ 2 + Wn x)),
               CutoffRigidity.ConvexInteractionConclusions ρ Wn hVn hp :=
  _root_.CutoffRigidity.normalized_convexInteraction_theorem

public theorem problem_euclidean_gaussian_splitting :
    ∀ {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ContDiff ℝ 2 V)
      (hp :
        MeasureTheory.IsProbabilityMeasure (m0 :=
          MeasureTheory.MeasureSpace.toMeasurableSpace)
          (CutoffRigidity.gibbsMeasure MeasureTheory.MeasureSpace.volume V)),
      0 < d →
        ∀ (ρ : ℝ),
          0 < ρ →
            (∀ (x z : EuclideanSpace ℝ (Fin d)),
              ρ * ‖z‖ ^ 2 ≤
               (((fderiv ℝ (fderiv ℝ V) x :
                    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
                   z :
                  EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
                 EuclideanSpace ℝ (Fin d) → ℝ)
                z) →
             CutoffRigidity.gibbsSpectralGap hV hp = ρ →
              CutoffRigidity.EuclideanGaussianSplitting V ρ hV hp :=
  _root_.CutoffRigidity.euclidean_gaussian_splitting

public theorem problem_riemannian_gaussian_splitting :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] {V : M → ℝ},
      ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) V →
        ∀ {μ : MeasureTheory.Measure M} [MeasureTheory.IsProbabilityMeasure μ],
          CutCur.IsWeightedVolume F μ V →
            ∀ {ρ : ℝ},
             0 < ρ →
              CutCur.CD F ρ V →
               CutCur.mSpectralGap F μ = ρ →
                have k := CutCur.mFirstEigenDim F μ V;
                ∃ (F' : Type) (_x : NormedAddCommGroup F') (_x_1 : InnerProductSpace ℝ F')
                 (_x_2 : FiniteDimensional ℝ F') (N : Type) (_x_3 : EMetricSpace N) (_x_4
                 : ChartedSpace F' N) (_x_5 :
                 IsManifold (modelWithCornersSelf ℝ F') (↑(⊤ : ℕ∞) : WithTop ℕ∞) N) (_x_6 :
                 Bundle.RiemannianBundle fun (y : N) ↦
                  TangentSpace (modelWithCornersSelf ℝ F') y)
                 (_x_7 :
                 @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F')
                  (↑(⊤ : ℕ∞) : WithTop ℕ∞) _ _ _ F' _ _
                  (fun (y : N) ↦ TangentSpace (modelWithCornersSelf ℝ F') y) _
                  (fun (x_7 : N) ↦
                   CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F')) x_7)
                  (Bundle.instInnerProductSpaceReal (E :=
                   TangentSpace (modelWithCornersSelf ℝ F')))
                  _ _)
                 (_ : IsRiemannianManifold (modelWithCornersSelf ℝ F') N) (_x_9 :
                 MeasurableSpace F') (_x_10 : BorelSpace F') (_x_11 : MeasurableSpace N)
                 (_ : BorelSpace N) (V' : N → ℝ) (μ' : MeasureTheory.Measure N) (Φ :
                 Diffeomorph (E' := CutCur.Rd k × F') (modelWithCornersSelf ℝ F)
                  (ModelWithCorners.prod (modelWithCornersSelf ℝ (CutCur.Rd k))
                   (modelWithCornersSelf ℝ F'))
                  M (CutCur.Rd k × N) (↑(⊤ : ℕ∞) : WithTop ℕ∞)),
                 (ContMDiff (modelWithCornersSelf ℝ F') (modelWithCornersSelf ℝ ℝ)
                    (↑(⊤ : ℕ∞) : WithTop ℕ∞) V' ∧
                   MeasureTheory.IsProbabilityMeasure μ' ∧
                    CutCur.IsWeightedVolume F' μ' V' ∧
                     CutCur.CD F' ρ V' ∧ ConnectedSpace N ∧ CompleteSpace N) ∧
                  (∀ (x_13 y : M),
                    EDist.edist x_13 y ^ 2 =
                     EDist.edist (α := CutCur.Rd k)
                        ((Φ : M → CutCur.Rd k × N) x_13).1
                        ((Φ : M → CutCur.Rd k × N) y).1 ^
                       2 +
                      EDist.edist (α := N) ((Φ : M → CutCur.Rd k × N) x_13).2
                        ((Φ : M → CutCur.Rd k × N) y).2 ^
                       2) ∧
                   (∀ (x_13 : M),
                     V x_13 =
                      ρ *
                          Norm.norm (E := CutCur.Rd k)
                            ((Φ : M → CutCur.Rd k × N) x_13).1 ^
                           2 /
                         2 +
                        V' ((Φ : M → CutCur.Rd k × N) x_13).2 +
                       (↑k : ℝ) / 2 * Real.log (2 * Real.pi / ρ)) ∧
                    MeasureTheory.Measure.map (⇑Φ : M → CutCur.Rd k × N) μ =
                      (ProbabilityTheory.multivariateGaussian 0 (ρ⁻¹ • 1)).prod
                       μ' ∧
                     (∀ (f : M → ℝ),
                       CutCur.IsMEigenfunction F μ V ρ f →
                        ∃ (a : CutCur.Rd k),
                         (∀ (x_13 : M),
                           f x_13 =
                            Inner.inner ℝ a
                             ((Φ : M → CutCur.Rd k × N) x_13).1) ∧
                          ‖a‖ ^ 2 = ρ * ∫ (x : M), f x ^ 2 ∂μ) ∧
                      ∀ (f g : M → ℝ) (a b : CutCur.Rd k),
                       CutCur.IsMEigenfunction F μ V ρ f →
                        CutCur.IsMEigenfunction F μ V ρ g →
                         (∀ (x_13 : M),
                           f x_13 =
                            Inner.inner ℝ a
                             ((Φ : M → CutCur.Rd k × N) x_13).1) →
                          (∀ (x_13 : M),
                            g x_13 =
                             Inner.inner ℝ b
                              ((Φ : M → CutCur.Rd k × N) x_13).1) →
                           ∫ (x : M), f x * g x ∂μ = 0 →
                            Inner.inner ℝ a b = 0 :=
  _root_.CutoffRigidity.Paper.riemannian_gaussian_splitting

public theorem problem_lower_of_gaussian_projection_moments.{u_1} :
    ∀ {M : Type u_1} [PseudoEMetricSpace M] [MeasurableSpace M]
      [OpensMeasurableSpace M] {k : ℕ} {ρ : ℝ} {μ : MeasureTheory.Measure M}
      {p : M → EuclideanSpace ℝ (Fin k)},
      LipschitzWith 1 p →
        MeasureTheory.Measure.map p μ = ProbabilityTheory.multivariateGaussian 0 (ρ⁻¹ • 1) →
          0 < ρ →
            ∀ {t : ℝ},
             0 ≤ t →
              ∀ (x₀ : M) (ν : MeasureTheory.Measure M)
               [MeasureTheory.IsProbabilityMeasure ν],
               (∀ (a : EuclideanSpace ℝ (Fin k)),
                 ∫ (y : M), Inner.inner ℝ a (p y) ∂ν =
                  Real.exp (-ρ * t) * Inner.inner ℝ a (p x₀)) →
                MeasureTheory.Integrable (ε := ℝ) (fun (y : M) ↦ ‖p y‖ ^ 2) ν →
                 ∫ (y : M), ‖p y‖ ^ 2 ∂ν =
                   Real.exp (-2 * ρ * t) * ‖p x₀‖ ^ 2 +
                    (↑k : ℝ) / ρ * (1 - Real.exp (-2 * ρ * t)) →
                  ENNReal.ofReal
                    (ρ * (Real.exp (-2 * ρ * t) * ‖p x₀‖ ^ 2) +
                     (↑k : ℝ) * (1 - √(1 - Real.exp (-2 * ρ * t))) ^ 2) ≤
                   ENNReal.ofReal ρ *
                    TauCeti.transportCost
                     (fun (z : M × M) ↦ EDist.edist z.1 z.2 ^ 2) ν μ :=
  _root_.CutoffRigidity.Riemann.lower_of_gaussian_projection_moments

public theorem problem_riemannian_transport_lower_of_moments :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] {V : M → ℝ},
      ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) V →
        ∀ {μ : MeasureTheory.Measure M} [MeasureTheory.IsProbabilityMeasure μ],
          CutCur.IsWeightedVolume F μ V →
            ∀ {ρ : ℝ},
             0 < ρ →
              CutCur.CD F ρ V →
               CutCur.mSpectralGap F μ = ρ →
                have k := CutCur.mFirstEigenDim F μ V;
                ∃ (p : M → CutCur.Rd k),
                 LipschitzWith 1 p ∧
                  MeasureTheory.Measure.map p μ =
                    ProbabilityTheory.multivariateGaussian 0 (ρ⁻¹ • 1) ∧
                   ∀ (ν : MeasureTheory.Measure M)
                    [MeasureTheory.IsProbabilityMeasure ν] {t : ℝ},
                    0 ≤ t →
                     ∀ (x₀ : M),
                      (∀ (a : CutCur.Rd k),
                        ∫ (y : M), Inner.inner ℝ a (p y) ∂ν =
                         Real.exp (-ρ * t) * Inner.inner ℝ a (p x₀)) →
                       MeasureTheory.Integrable (ε := ℝ)
                         (fun (y : M) ↦ ‖p y‖ ^ 2) ν →
                        ∫ (y : M), ‖p y‖ ^ 2 ∂ν =
                          Real.exp (-2 * ρ * t) * ‖p x₀‖ ^ 2 +
                           (↑k : ℝ) / ρ * (1 - Real.exp (-2 * ρ * t)) →
                         ENNReal.ofReal
                           (ρ * (Real.exp (-2 * ρ * t) * ‖p x₀‖ ^ 2) +
                            (↑k : ℝ) *
                             (1 - √(1 - Real.exp (-2 * ρ * t))) ^ 2) ≤
                          ENNReal.ofReal ρ *
                           TauCeti.transportCost
                            (fun (z : M × M) ↦ EDist.edist z.1 z.2 ^ 2) ν μ :=
  _root_.CutoffRigidity.Paper.riemannian_transport_lower_of_moments

public theorem problem_E_resolvent.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) {lam : ℝ}
      (hlam : 0 < lam) (g : H) (φ : ↥S.Q),
      S.E
            (⟨(S.resolvent lam : H → H) g,
              CutoffRigidity.Riemann.Diff.FormData.resolvent_mem_Q S hlam g⟩ :
             ↥S.Q)
            φ +
          lam * Inner.inner ℝ ((S.resolvent lam : H → H) g) (↑φ : H) =
        Inner.inner ℝ g (↑φ : H) :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.E_resolvent

public theorem problem_eq_resolvent_of_weak.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) {lam : ℝ},
      0 < lam →
        ∀ {u : H} (hu : u ∈ S.Q) (g : H),
          (∀ (φ : ↥S.Q),
             S.E (⟨u, hu⟩ : ↥S.Q) φ + lam * Inner.inner ℝ u (↑φ : H) =
              Inner.inner ℝ g (↑φ : H)) →
            u = (S.resolvent lam : H → H) g :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.eq_resolvent_of_weak

public theorem problem_tendsto_euler.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) {t : NNReal},
      t ≠ 0 →
        Filter.Tendsto
          (fun (n : ℕ) ↦
            ((((↑n : ℝ) + 1) / (↑t : ℝ)) • S.resolvent (((↑n : ℝ) + 1) / (↑t : ℝ))) ^
             (n + 1))
          Filter.atTop (nhds (S.semigroup t)) :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.tendsto_euler

public theorem problem_semigroup_integral_D.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) (f : ↥S.D)
      (t : NNReal),
      HSub.hSub (α := H) ((S.semigroup t : H → H) (↑f : H) : H) (↑f : H) =
        -∫ (s : ℝ) in 0..(↑t : ℝ), (S.semigroup s.toNNReal : H → H) ((S.A : ↥S.D → H) f : H) :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.semigroup_integral_D

public theorem problem_contraction_energy.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) {T : H → H},
      Continuous T →
        (∀ (f : S.Dom),
            ∃ (g : S.Dom),
             (S.emb : S.Dom → H) g = T ((S.emb : S.Dom → H) f) ∧
              Inner.inner ℝ (E := H) ((S.opA : S.Dom → H) g : H)
                ((S.emb : S.Dom → H) g : H) ≤
               Inner.inner ℝ (E := H) ((S.opA : S.Dom → H) f : H)
                ((S.emb : S.Dom → H) f : H)) →
          ∀ (u : ↥S.Q), ∃ (v : ↥S.Q), (↑v : H) = T (↑u : H) ∧ S.E v v ≤ S.E u u :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.contraction_energy

public theorem problem_resolvent_fixed_of_comparison.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) {T : H → H},
      Continuous T →
        (∀ (f : S.Dom),
            ∃ (g : S.Dom),
             (S.emb : S.Dom → H) g = T ((S.emb : S.Dom → H) f) ∧
              Inner.inner ℝ (E := H) ((S.opA : S.Dom → H) g : H)
                ((S.emb : S.Dom → H) g : H) ≤
               Inner.inner ℝ (E := H) ((S.opA : S.Dom → H) f : H)
                ((S.emb : S.Dom → H) f : H)) →
          ∀ {parameter : ℝ},
            0 < parameter →
             ∀ (g : H),
              ‖T ((S.resolvent parameter : H → H) g)‖ ≤
                Norm.norm (E := H) ((S.resolvent parameter : H → H) g : H) →
               0 ≤
                 Inner.inner ℝ g
                  (HSub.hSub (β := H) (T ((S.resolvent parameter : H → H) g))
                   ((S.resolvent parameter : H → H) g : H)) →
                T ((S.resolvent parameter : H → H) g) =
                 (S.resolvent parameter : H → H) g :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.resolvent_fixed_of_comparison

public theorem problem_diffusion_resolvent_nonneg :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] {V : M → ℝ} (hV : CutCur.MSmooth F V)
      (hμ : CutCur.IsWeightedVolume F μ V) {parameter : ℝ},
      0 < parameter →
        ∀ (g : ↥(MeasureTheory.Lp ℝ 2 μ)),
          0 ≤ᵐ[μ] (↑(↑g : M →ₘ[μ] ℝ) : M → ℝ) →
            0 ≤ᵐ[μ]
             (↑(↑(((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).resolvent parameter :
                   ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
                  g) :
                M →ₘ[μ] ℝ) :
              M → ℝ) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_resolvent_nonneg

public theorem problem_diffusion_semigroup_nonneg :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] {V : M → ℝ} (hV : CutCur.MSmooth F V)
      (hμ : CutCur.IsWeightedVolume F μ V) (time : NNReal) (g : ↥(MeasureTheory.Lp ℝ 2 μ)),
      0 ≤ᵐ[μ] (↑(↑g : M →ₘ[μ] ℝ) : M → ℝ) →
        0 ≤ᵐ[μ]
          (↑(↑(((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).semigroup time :
                 ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
                g) :
              M →ₘ[μ] ℝ) :
            M → ℝ) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_semigroup_nonneg

public theorem problem_oneL2_mem_diffusion_form_zero_energy :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M],
      ∃ (u : ↥(CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).Q),
        (↑u : ↥(MeasureTheory.Lp ℝ 2 μ)) = CutoffRigidity.Riemann.Diff.oneL2 μ ∧
          (CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).E u u = 0 :=
  _root_.CutoffRigidity.Riemann.Diff.oneL2_mem_diffusion_form_zero_energy

public theorem problem_diffusion_resolvent_one :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] {parameter : ℝ},
      0 < parameter →
        ((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).resolvent parameter :
             ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
            (CutoffRigidity.Riemann.Diff.oneL2 μ) =
          parameter⁻¹ • CutoffRigidity.Riemann.Diff.oneL2 μ :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_resolvent_one

public theorem problem_diffusion_semigroup_one :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] (time : NNReal),
      ((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).semigroup time :
            ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
          (CutoffRigidity.Riemann.Diff.oneL2 μ) =
        CutoffRigidity.Riemann.Diff.oneL2 μ :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_semigroup_one

public theorem problem_diffusion_semigroup_mapsTo_zero_one :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] (time : NNReal),
      Set.MapsTo
        (⇑((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).semigroup time) :
          ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
        (Set.Icc 0 (CutoffRigidity.Riemann.Diff.oneL2 μ))
        (Set.Icc 0 (CutoffRigidity.Riemann.Diff.oneL2 μ)) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_semigroup_mapsTo_zero_one

public theorem problem_diffusion_semigroup_preserves_integral :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] (time : NNReal) (u : ↥(MeasureTheory.Lp ℝ 2 μ)),
      Eq (α := ℝ)
        (∫ (x : M),
          (↑(↑(((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).semigroup time :
                  ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
                 u) :
               M →ₘ[μ] ℝ) :
             M → ℝ)
            x ∂μ)
        (∫ (x : M), (↑(↑u : M →ₘ[μ] ℝ) : M → ℝ) x ∂μ) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_semigroup_preserves_integral

public theorem problem_locally_bounded.{u_1} :
    ∀ {X : Type u_1} [TopologicalSpace X] [MeasurableSpace X]
      {μ : MeasureTheory.Measure X}
      {T : ↥(MeasureTheory.Lp ℝ 2 μ) →L[ℝ] ↥(MeasureTheory.Lp ℝ 2 μ)} [μ.IsOpenPosMeasure]
      [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
      (h : CutoffRigidity.L2Kernel.HasContinuousRepresentatives T) {K : Set X},
      IsCompact K →
        ∃ (C : ℝ),
          ∀ (u : ↥(MeasureTheory.Lp ℝ 2 μ)),
            ∀ x ∈ K, Norm.norm (E := ℝ) ((h.representative u : X → ℝ) x : ℝ) ≤ C * ‖u‖ :=
  _root_.CutoffRigidity.L2Kernel.HasContinuousRepresentatives.locally_bounded

public theorem problem_diffusionTransitionKernel_integral :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [inst_10 : MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (regular : CutoffRigidity.Riemann.Diff.HasContinuousDiffusion F hV hμ) {t : NNReal}
      (ht : t ≠ 0) (x : M) (u : ↥(MeasureTheory.Lp ℝ 2 μ)),
      @MeasureTheory.Integrable _ _ _ _ inst_10 (↑(↑u : M →ₘ[μ] ℝ) : M → ℝ)
          ((CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular t :
             M → MeasureTheory.Measure M)
            x) ∧
        Eq (α := ℝ)
          (@MeasureTheory.integral _ _ _ _ inst_10
             ((CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular t :
               M → MeasureTheory.Measure M)
              x)
             fun (y : M) ↦ (↑(↑u : M →ₘ[μ] ℝ) : M → ℝ) y :
            ℝ)
          (((regular t ht).representative u : M → ℝ) x : ℝ) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_integral

public theorem problem_diffusionTransitionKernel_add :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (regular : CutoffRigidity.Riemann.Diff.HasContinuousDiffusion F hV hμ) (s t : NNReal),
      CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular (s + t) =
        (CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular t).comp
          (CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular s) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_add

public theorem problem_diffusionTransitionKernel_markov :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (regular : CutoffRigidity.Riemann.Diff.HasContinuousDiffusion F hV hμ)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] (t : NNReal),
      ProbabilityTheory.IsMarkovKernel
        (CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular t) :=
  _root_.CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_markov

public theorem problem_diffusionTransitionKernel_invariant :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (regular : CutoffRigidity.Riemann.Diff.HasContinuousDiffusion F hV hμ)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] (t : NNReal),
      μ.bind
          (⇑(CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular t) :
            M → MeasureTheory.Measure M) =
        μ :=
  _root_.CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_invariant

public theorem problem_diffusionTransitionKernel_dynkin :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [inst_10 : MeasurableSpace M] [BorelSpace M]
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] {V : M → ℝ} (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (regular : CutoffRigidity.Riemann.Diff.HasContinuousDiffusion F hV hμ)
      (f : ↥(CutoffRigidity.Riemann.Diff.testSub F M)) (x : M) (t : NNReal),
      (@MeasureTheory.integral _ _ _ _ inst_10
          ((CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular t :
             M → MeasureTheory.Measure M)
            x)
          fun (y : M) ↦ (↑f : M → ℝ) y) =
        (↑f : M → ℝ) x +
          ∫ (s : ℝ) in 0..(↑t : ℝ),
            @MeasureTheory.integral _ _ _ _ inst_10
             ((CutoffRigidity.Riemann.Diff.diffusionTransitionKernel F hV hμ regular
                s.toNNReal :
               M → MeasureTheory.Measure M)
              x)
             fun (y : M) ↦ CutCur.mgenerator F V (↑f : M → ℝ) y :=
  _root_.CutoffRigidity.Riemann.Diff.diffusionTransitionKernel_dynkin

public theorem problem_resolvent_eq_laplace.{u_1} :
    ∀ {H : Type u_1} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (S : CutoffRigidity.Riemann.Diff.FormData H) {lam : ℝ},
      0 < lam →
        ∀ (g : H),
          Eq (α := H) ((S.resolvent lam : H → H) g : H)
            (@MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
               (Set.Ioi 0))
              fun (s : ℝ) ↦
              HSMul.hSMul (β := H) (Real.exp (-lam * s))
               ((S.semigroup s.toNNReal : H → H) g : H) :
             H) :=
  _root_.CutoffRigidity.Riemann.Diff.FormData.resolvent_eq_laplace

public theorem problem_diffusion_resolvent_laplace :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (regular : CutoffRigidity.Riemann.Diff.HasContinuousDiffusion F hV hμ)
      [IsRiemannianManifold (modelWithCornersSelf ℝ F) M] [ConnectedSpace M]
      [CompleteSpace M] {parameter : ℝ},
      0 < parameter →
        ∀ (f : ↥(CutoffRigidity.Riemann.Diff.testSub F M)),
          have integral : M → ℝ := fun (x : M) ↦
            @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
             (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.Ioi 0))
             fun (t : ℝ) ↦
             Real.exp (-parameter * t) *
              CutoffRigidity.Riemann.Diff.diffusionTestOrbit F hV hμ regular f x
               t.toNNReal;
          Continuous integral ∧
            (↑(↑(((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).resolvent parameter :
                   ↥(MeasureTheory.Lp ℝ 2 μ) → ↥(MeasureTheory.Lp ℝ 2 μ))
                  ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
                    ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                     ↥(MeasureTheory.Lp ℝ 2 μ))
                   f)) :
                M →ₘ[μ] ℝ) :
              M → ℝ) =ᵐ[μ]
             integral :=
  _root_.CutoffRigidity.Riemann.Diff.diffusion_resolvent_laplace

public theorem problem_global_regularity.{u_1, u_2} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {ι : Type u_2} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (θ K : ℝ),
      0 < θ →
        ∀ (m : ℕ),
          ∃ (C : ℝ),
            0 ≤ C ∧
             ∀ (A : ι → ι → E → ℝ),
              CutoffRigidity.Riemann.Diff.Ell A θ K (m + 1) →
               ∀ (w F : E → ℝ) (G : ι → E → ℝ),
                CutoffRigidity.Riemann.Diff.Sob b 1 w →
                 CutoffRigidity.Riemann.Diff.AESupp w →
                  CutoffRigidity.Riemann.Diff.Sob b m F →
                   (∀ (i : ι), CutoffRigidity.Riemann.Diff.Sob b (m + 1) (G i)) →
                    CutoffRigidity.Riemann.Diff.WeakEq b A w F G →
                     CutoffRigidity.Riemann.Diff.Sob b (m + 2) w ∧
                      CutoffRigidity.Riemann.Diff.sobSq b (m + 2) w ≤
                       C *
                        (CutoffRigidity.Riemann.Diff.sobSq b m F +
                          ∑ i : ι,
                           CutoffRigidity.Riemann.Diff.sobSq b (m + 1)
                            (G i) +
                         CutoffRigidity.Riemann.Diff.sobSq b 1 w) :=
  _root_.CutoffRigidity.Riemann.Diff.global_regularity

public theorem problem_weak_solution_smooth.{u_1, u_2} :
    ∀ {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {ι : Type u_2} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {Ω : Set E},
      IsOpen Ω →
        ∀ {A : ι → ι → E → ℝ},
          (∀ (i j : ι), ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (A i j) Ω) →
            (∀ x ∈ Ω,
              ∃ c > 0,
               ∀ (ξ : ι → ℝ),
                c * ∑ i : ι, ξ i ^ 2 ≤ ∑ i : ι, ∑ j : ι, A i j x * ξ j * ξ i) →
             ∀ {ϱ : E → ℝ},
              ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ϱ Ω →
               (∀ x ∈ Ω, 0 < ϱ x) →
                ∀ (lam : ℝ) {g : E → ℝ},
                 ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g Ω →
                  ∀ {u : E → ℝ} {u' : ι → E → ℝ},
                   CutoffRigidity.Riemann.Diff.LocH1 b Ω u u' →
                    CutoffRigidity.Riemann.Diff.WeightedWeakEquation b Ω A ϱ lam g u
                      u' →
                     ∃ (ū : E → ℝ),
                      ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ū Ω ∧
                       u =ᵐ[MeasureTheory.Measure.restrict
                         MeasureTheory.MeasureSpace.volume Ω]
                        ū :=
  _root_.CutoffRigidity.Riemann.Diff.weak_solution_smooth

public theorem problem_locL2_chart :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [@IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) _
          _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      {μ : MeasureTheory.Measure M},
      ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) V →
        CutCur.IsWeightedVolume F μ V →
          ∀ (g : ↥(MeasureTheory.Lp ℝ 2 μ)) (center : M) (K : Set F),
            IsCompact K →
             K ⊆
               (PartialHomeomorph.toPartialEquiv
                 (OpenPartialHomeomorph.toPartialHomeomorph
                  (chartAt F center))).target →
              MeasureTheory.MemLp (m0 := MeasureTheory.MeasureSpace.toMeasurableSpace)
               ((↑(↑g : M →ₘ[μ] ℝ) : M → ℝ) ∘
                (↑(OpenPartialHomeomorph.symm (chartAt F center)) : F → M))
               2 (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume K) :=
  _root_.CutoffRigidity.Riemann.Diff.locL2_chart

public theorem problem_exists_smooth_of_chart_smooth :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [@IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) _
          _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ} {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ],
      ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) V →
        CutCur.IsWeightedVolume F μ V →
          ∀ (u : M → ℝ),
            (∀ (center : M),
              ∃ (localRep : F → ℝ),
               ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) localRep
                 (PartialHomeomorph.toPartialEquiv
                   (OpenPartialHomeomorph.toPartialHomeomorph
                    (chartAt F center))).target ∧
                u ∘
                  (↑(OpenPartialHomeomorph.symm (chartAt F center)) :
                   F →
                    M) =ᵐ[MeasureTheory.Measure.restrict
                  MeasureTheory.MeasureSpace.volume
                  (PartialHomeomorph.toPartialEquiv
                    (OpenPartialHomeomorph.toPartialHomeomorph
                     (chartAt F center))).target]
                 localRep) →
             ∃ (smoothRep : M → ℝ),
              ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ)
                (↑(⊤ : ℕ∞) : WithTop ℕ∞) smoothRep ∧
               u =ᵐ[μ] smoothRep :=
  _root_.CutoffRigidity.Riemann.Diff.exists_smooth_of_chart_smooth

public theorem problem_contDiffOn_chartCoeff.{u_1, u_2} :
    ∀ (F : Type u_1) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] {M : Type u_2} [TopologicalSpace M]
      [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle.{u_2, u_1} fun (x : M) ↦
          TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      (x₀ : M),
      ContDiffOn ℝ (F := F →L[ℝ] F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (CutoffRigidity.Riemann.Diff.chartCoeff F x₀)
        (PartialHomeomorph.toPartialEquiv
            (OpenPartialHomeomorph.toPartialHomeomorph (chartAt F x₀))).target :=
  _root_.CutoffRigidity.Riemann.Diff.contDiffOn_chartCoeff

public theorem problem_carre_chart_formula :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] {M : Type} [EMetricSpace M]
      [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      (center : M) {z : F},
      z ∈ (extChartAt (modelWithCornersSelf ℝ F) center).target →
        ∀ {u v : M → ℝ},
          MDifferentiableAt (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ) u
            ((↑(extChartAt (modelWithCornersSelf ℝ F) center).symm : F → M) z) →
            MDifferentiableAt (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ ℝ) v
              ((↑(extChartAt (modelWithCornersSelf ℝ F) center).symm : F → M) z) →
             CutCur.carre F u v
               ((↑(extChartAt (modelWithCornersSelf ℝ F) center).symm : F → M) z) =
              Inner.inner ℝ
               ((CutoffRigidity.Riemann.Diff.chartCoeff F center z : F → F)
                (gradient
                 (u ∘ (↑(extChartAt (modelWithCornersSelf ℝ F) center).symm : F → M))
                 z))
               (gradient
                (v ∘ (↑(extChartAt (modelWithCornersSelf ℝ F) center).symm : F → M)) z) :=
  _root_.CutoffRigidity.Riemann.Diff.carre_chart_formula

public theorem problem_weightedChartCoeff_uniform_ellipticity :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] {M : Type} [EMetricSpace M]
      [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      {V : M → ℝ},
      Continuous V →
        ∀ (center : M) {K : Set F},
          IsCompact K →
            K ⊆
              (PartialHomeomorph.toPartialEquiv
                (OpenPartialHomeomorph.toPartialHomeomorph (chartAt F center))).target →
             ∃ c > 0,
              ∀ z ∈ K,
               ∀ (v : F),
                c * ‖v‖ ^ 2 ≤
                 Inner.inner ℝ
                  ((CutoffRigidity.Riemann.Diff.weightedChartCoeff F V center z :
                    F → F)
                   v)
                  v :=
  _root_.CutoffRigidity.Riemann.Diff.weightedChartCoeff_uniform_ellipticity

public theorem problem_chartExtend_mem :
    ∀ (F : Type) [NormedAddCommGroup F] {M : Type} [EMetricSpace M]
      [ChartedSpace F M] (center : M) [InnerProductSpace ℝ F]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {test : F → ℝ},
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) test →
        HasCompactSupport test →
          tsupport test ⊆
             (PartialHomeomorph.toPartialEquiv
               (OpenPartialHomeomorph.toPartialHomeomorph (chartAt F center))).target →
            CutoffRigidity.Riemann.Diff.chartExtend F center test ∈
              CutoffRigidity.Riemann.Diff.testSub F M ∧
             tsupport (CutoffRigidity.Riemann.Diff.chartExtend F center test) ⊆
              (PartialHomeomorph.toPartialEquiv
                (OpenPartialHomeomorph.toPartialHomeomorph (chartAt F center))).source :=
  _root_.CutoffRigidity.Riemann.Diff.chartExtend_mem

public theorem problem_inner_lp_chartTestFn :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [@IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) _
          _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      {μ : MeasureTheory.Measure M} (center : M)
      [MeasureTheory.IsFiniteMeasure μ],
      Continuous V →
        CutCur.IsWeightedVolume F μ V →
          ∀ (u : ↥(MeasureTheory.Lp ℝ 2 μ)) (representative : M → ℝ),
            Measurable representative →
             (↑(↑u : M →ₘ[μ] ℝ) : M → ℝ) =ᵐ[μ] representative →
              ∀ {test : F → ℝ} (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) test)
               (hcompact : HasCompactSupport test)
               (hsupport :
                tsupport test ⊆
                 (PartialHomeomorph.toPartialEquiv
                   (OpenPartialHomeomorph.toPartialHomeomorph
                    (chartAt F center))).target),
               Inner.inner ℝ u
                 ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
                   ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                    ↥(MeasureTheory.Lp ℝ 2 μ))
                  (CutoffRigidity.Riemann.Diff.chartTestFn F center hsmooth hcompact
                   hsupport)) =
                @MeasureTheory.integral _ _ _ _
                 MeasureTheory.MeasureSpace.toMeasurableSpace
                 (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                  (PartialHomeomorph.toPartialEquiv
                    (OpenPartialHomeomorph.toPartialHomeomorph
                     (chartAt F center))).target)
                 fun (z : F) ↦
                 CutCur.weightedChartDensity F V center z *
                  (representative
                    ((↑(OpenPartialHomeomorph.symm (chartAt F center)) : F → M) z) *
                   test z) :=
  _root_.CutoffRigidity.Riemann.Diff.inner_lp_chartTestFn

public theorem problem_coreEnergy_chartTestFn :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      {μ : MeasureTheory.Measure M} (center : M) [MeasureTheory.IsFiniteMeasure μ]
      (hV : CutCur.MSmooth F V) (hμ : CutCur.IsWeightedVolume F μ V)
      (a : ↥(CutoffRigidity.Riemann.Diff.testSub F M)) {test : F → ℝ}
      (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) test) (hcompact : HasCompactSupport test)
      (hsupport :
        tsupport test ⊆
          (PartialHomeomorph.toPartialEquiv
             (OpenPartialHomeomorph.toPartialHomeomorph (chartAt F center))).target),
      let S := CutoffRigidity.Riemann.Diff.diffFormData F hV hμ;
      have b := CutoffRigidity.Riemann.Diff.chartTestFn F center hsmooth hcompact hsupport;
      Inner.inner ℝ (E := ↥(MeasureTheory.Lp ℝ 2 μ))
          ((S.opA : S.Dom → ↥(MeasureTheory.Lp ℝ 2 μ))
             (⟨(CutoffRigidity.Riemann.Diff.testToL2 F μ :
                 ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                  ↥(MeasureTheory.Lp ℝ 2 μ))
                a,
               Exists.intro (p := fun (y : ↥(CutoffRigidity.Riemann.Diff.testSub F M)) ↦
                Eq (α := ↥(MeasureTheory.Lp ℝ 2 μ))
                 ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
                    ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                     ↥(MeasureTheory.Lp ℝ 2 μ))
                   y :
                  ↥(MeasureTheory.Lp ℝ 2 μ))
                 ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
                    ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                     ↥(MeasureTheory.Lp ℝ 2 μ))
                   a :
                  ↥(MeasureTheory.Lp ℝ 2 μ)))
                a rfl⟩ :
              ↥S.D) :
            ↥(MeasureTheory.Lp ℝ 2 μ))
          ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
              ↥(CutoffRigidity.Riemann.Diff.testSub F M) → ↥(MeasureTheory.Lp ℝ 2 μ))
             b :
            ↥(MeasureTheory.Lp ℝ 2 μ)) =
        @MeasureTheory.integral _ _ _ _ MeasureTheory.MeasureSpace.toMeasurableSpace
          (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
            (PartialHomeomorph.toPartialEquiv
              (OpenPartialHomeomorph.toPartialHomeomorph (chartAt F center))).target)
          fun (z : F) ↦
          Inner.inner ℝ
            ((CutoffRigidity.Riemann.Diff.weightedChartCoeff F V center z : F → F)
             (gradient
              ((↑a : M → ℝ) ∘ (↑(OpenPartialHomeomorph.symm (chartAt F center)) : F → M))
              z))
            (gradient test z) :=
  _root_.CutoffRigidity.Riemann.Diff.coreEnergy_chartTestFn

public theorem problem_chartGrad_lintegral_le :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] {M : Type}
      [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [FiniteDimensional ℝ F]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace F] [BorelSpace F] [MeasurableSpace M]
      [BorelSpace M] {V : M → ℝ},
      CutCur.MSmooth F V →
        ∀ {μ : MeasureTheory.Measure M} [MeasureTheory.IsFiniteMeasure μ],
          CutCur.IsWeightedVolume F μ V →
            ∀ (x₀ : M) (a : ↥(CutoffRigidity.Riemann.Diff.testSub F M)),
             ∫⁻ (z : F),
               ‖CutoffRigidity.Riemann.Diff.chartGrad F x₀ (↑a : M → ℝ) z‖ₑ ^
                2 ∂CutoffRigidity.Riemann.Diff.chartNu F V x₀ ≤
              ENNReal.ofReal (∫ (x : M), CutCur.carre F (↑a : M → ℝ) (↑a : M → ℝ) x ∂μ) :=
  _root_.CutoffRigidity.Riemann.Diff.chartGrad_lintegral_le

public theorem problem_exists_gradient_limit :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M]
      [IsManifold (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞) M]
      [
        Bundle.RiemannianBundle fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x]
      [
        @IsContMDiffRiemannianBundle _ _ _ _ _ (modelWithCornersSelf ℝ F) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          _ _ _ F _ _ (fun (x : M) ↦ TangentSpace (modelWithCornersSelf ℝ F) x) _
          (fun (x : M) ↦
            CutoffRigidity.fiberNormedAddCommGroup
             (E := TangentSpace (modelWithCornersSelf ℝ F)) x)
          (Bundle.instInnerProductSpaceReal (E := TangentSpace (modelWithCornersSelf ℝ F)))
          _ _]
      [MeasurableSpace M] [BorelSpace M] {V : M → ℝ}
      (hV : CutCur.MSmooth F V) {μ : MeasureTheory.Measure M}
      [MeasureTheory.IsFiniteMeasure μ] (hμ : CutCur.IsWeightedVolume F μ V)
      (x₀ : M) {u : ↥(MeasureTheory.Lp ℝ 2 μ)},
      u ∈ (CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).Q →
        ∃ (a : ℕ → ↥(CutoffRigidity.Riemann.Diff.testSub F M)) (G :
          ↥(MeasureTheory.Lp F 2 (CutoffRigidity.Riemann.Diff.chartNu F V x₀))),
          Filter.Tendsto
             (fun (n : ℕ) ↦
              (CutoffRigidity.Riemann.Diff.testToL2 F μ :
                ↥(CutoffRigidity.Riemann.Diff.testSub F M) → ↥(MeasureTheory.Lp ℝ 2 μ))
               (a n))
             Filter.atTop (nhds u) ∧
            (∃ (x : (CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).K),
              ((CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).ι :
                  (CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).K →
                   ↥(MeasureTheory.Lp ℝ 2 μ))
                 x =
                u ∧
               Filter.Tendsto
                (fun (n : ℕ) ↦
                 have this : (CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).Dom :=
                  ⟨(CutoffRigidity.Riemann.Diff.testToL2 F μ :
                     ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                      ↥(MeasureTheory.Lp ℝ 2 μ))
                    (a n),
                   Exists.intro (p :=
                    fun (y : ↥(CutoffRigidity.Riemann.Diff.testSub F M)) ↦
                    Eq (α := ↥(MeasureTheory.Lp ℝ 2 μ))
                     ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
                        ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                         ↥(MeasureTheory.Lp ℝ 2 μ))
                       y :
                      ↥(MeasureTheory.Lp ℝ 2 μ))
                     ((CutoffRigidity.Riemann.Diff.testToL2 F μ :
                        ↥(CutoffRigidity.Riemann.Diff.testSub F M) →
                         ↥(MeasureTheory.Lp ℝ 2 μ))
                       (a n) :
                      ↥(MeasureTheory.Lp ℝ 2 μ)))
                    (a n) rfl⟩;
                 (↑this :
                  UniformSpace.Completion
                   (CutoffRigidity.Riemann.Diff.diffFormData F hV hμ).Dom))
                Filter.atTop (nhds x)) ∧
             Filter.Tendsto
               (fun (n : ℕ) ↦ CutoffRigidity.Riemann.Diff.gradLp F hV hμ x₀ (a n))
               Filter.atTop (nhds G) ∧
              Filter.Tendsto (β :=
               ↥(MeasureTheory.Lp ℝ 2 (CutoffRigidity.Riemann.Diff.chartNu F V x₀)))
               (fun (n : ℕ) ↦ CutoffRigidity.Riemann.Diff.testPullLp F hV hμ x₀ (a n))
               Filter.atTop (nhds (CutoffRigidity.Riemann.Diff.lpPullLp F hV hμ x₀ u)) :=
  _root_.CutoffRigidity.Riemann.Diff.exists_gradient_limit

open Bundle Filter MeasureTheory ProbabilityTheory Set CutCur CutoffRigidity.Riemann.Diff
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

public theorem problem_exists_chart_weak_gradient :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [MeasurableSpace M] [BorelSpace M]
      {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
      (hμ : IsWeightedVolume F μ V) (center : M) {u : M →₂[μ] ℝ},
      u ∈ (diffFormData F hV hμ).Q →
      ∃ G : Lp F 2 (chartNu F V center),
        ∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ (chartAt F center).target → ∀ w : F,
          ∫ z, (u : M → ℝ) ((chartAt F center).symm z) * fderiv ℝ ψ z w =
            -∫ z, inner ℝ (G z) w * ψ z :=
  _root_.CutoffRigidity.Riemann.Diff.exists_chart_weak_gradient

public theorem problem_chart_weak_equation :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [MeasurableSpace M] [BorelSpace M]
      {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
      (hμ : IsWeightedVolume F μ V) (center : M) {u : M →₂[μ] ℝ}
      (hu : u ∈ (diffFormData F hV hμ).Q) {lam : ℝ} (g : M →₂[μ] ℝ) (representative : M → ℝ),
      Measurable representative →
      (g : M → ℝ) =ᵐ[μ] representative →
      (∀ b : (diffFormData F hV hμ).Q,
        (diffFormData F hV hμ).E ⟨u, hu⟩ b + lam * inner ℝ u (b : M →₂[μ] ℝ) =
          inner ℝ g (b : M →₂[μ] ℝ)) →
      ∃ G : Lp F 2 (chartNu F V center),
        (∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ (chartAt F center).target → ∀ w : F,
          ∫ z, (u : M → ℝ) ((chartAt F center).symm z) * fderiv ℝ ψ z w =
            -∫ z, inner ℝ (G z) w * ψ z) ∧
        ∀ {ψ : F → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ (chartAt F center).target →
          (∫ z in (chartAt F center).target,
            inner ℝ (weightedChartCoeff F V center z (G z)) (gradient ψ z)) +
            lam * (∫ z in (chartAt F center).target,
              weightedChartDensity F V center z * ((u : M → ℝ) ((chartAt F center).symm z) * ψ z)) =
            ∫ z in (chartAt F center).target,
              weightedChartDensity F V center z *
                (representative ((chartAt F center).symm z) * ψ z) :=
  _root_.CutoffRigidity.Riemann.Diff.chart_weak_equation

public theorem problem_memLp_chartNu_restrict :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      {V : M → ℝ} (center : M) {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : F → E},
      MemLp f p (chartNu F V center) → ∀ {K : Set F},
      IsCompact K → K ⊆ (chartAt F center).target → Continuous V → MemLp f p (volume.restrict K) :=
  _root_.CutoffRigidity.Riemann.Diff.memLp_chartNu_restrict

public theorem problem_exists_smooth_of_friedrichs_weak_equation :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [MeasurableSpace M] [BorelSpace M]
      {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
      (hμ : IsWeightedVolume F μ V)
      {u : M →₂[μ] ℝ} (hu : u ∈ (diffFormData F hV hμ).Q)
      {lam : ℝ} (g : M →₂[μ] ℝ) (representative : M → ℝ),
      MSmooth F representative → (g : M → ℝ) =ᵐ[μ] representative →
      (∀ φ : (diffFormData F hV hμ).Q,
        (diffFormData F hV hμ).E ⟨u, hu⟩ φ + lam * inner ℝ u (φ : M →₂[μ] ℝ) =
          inner ℝ g (φ : M →₂[μ] ℝ)) →
      ∃ r : M → ℝ, MSmooth F r ∧ (u : M → ℝ) =ᵐ[μ] r :=
  _root_.CutoffRigidity.Riemann.Diff.exists_smooth_of_friedrichs_weak_equation

public theorem problem_chartLocSob_resolvent :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [MeasurableSpace M] [BorelSpace M]
      {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
      (hμ : IsWeightedVolume F μ V)
      {lam : ℝ} (_ : 0 < lam) (m : ℕ) (g : M →₂[μ] ℝ),
      ChartLocSob F m (g : M → ℝ) →
        ChartLocSob F (m + 2) ((diffFormData F hV hμ).resolvent lam g : M → ℝ) :=
  _root_.CutoffRigidity.Riemann.Diff.chartLocSob_resolvent

public theorem problem_smooth_rep_semigroup :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [MeasurableSpace M] [BorelSpace M]
      {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
      (hμ : IsWeightedVolume F μ V)
      {t : ℝ≥0} (_ : t ≠ 0) (g : M →₂[μ] ℝ),
      ∃ v : M → ℝ, MSmooth F v ∧
        ((diffFormData F hV hμ).semigroup t g : M → ℝ) =ᵐ[μ] v :=
  _root_.CutoffRigidity.Riemann.Diff.smooth_rep_semigroup

public theorem problem_friedrichsKernel_markov_dynkin :
    ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      [MeasurableSpace F] [BorelSpace F]
      {M : Type} [EMetricSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun x : M ↦ TangentSpace 𝓘(ℝ, F) x)]
      [MeasurableSpace M] [BorelSpace M]
      {V : M → ℝ} (hV : MSmooth F V) {μ : Measure M} [IsFiniteMeasure μ]
      (hμ : IsWeightedVolume F μ V)
      [IsRiemannianManifold 𝓘(ℝ, F) M] [ConnectedSpace M] [CompleteSpace M],
      (∀ t, IsMarkovKernel (friedrichsKernel F hV hμ t)) ∧
      (∀ s t, friedrichsKernel F hV hμ (s + t) =
        friedrichsKernel F hV hμ t ∘ₖ friedrichsKernel F hV hμ s) ∧
      (∀ t, μ.bind (friedrichsKernel F hV hμ t) = μ) ∧
      ∀ (f : testSub F M) (x : M) (t : ℝ≥0),
        ∫ y, (f : M → ℝ) y ∂friedrichsKernel F hV hμ t x = (f : M → ℝ) x +
          ∫ s in (0 : ℝ)..(t : ℝ),
            ∫ y, mgenerator F V (f : M → ℝ) y ∂friedrichsKernel F hV hμ s.toNNReal x :=
  _root_.CutoffRigidity.Riemann.Diff.friedrichsKernel_markov_dynkin
