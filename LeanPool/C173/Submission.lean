/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C173.C173TheoremOne
public import LeanPool.C173.C173Theorem4Headline
public import LeanPool.C173.C173RookNativeInitialProjection
public import LeanPool.C173.C173NativeProfileActualTheorem6FromBaseline
public import LeanPool.C173.C173StaticEq30Final
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_complete_law_identification.{u_1, u_2} :
    ∀ {Ω : Type u_1} {Ω' : Type u_2} [MeasurableSpace Ω]
      [MeasurableSpace Ω'] {μ : MeasureTheory.Measure Ω}
      {ν : MeasureTheory.Measure Ω'} [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.IsProbabilityMeasure ν] {n m : ℕ},
      0 < n →
        0 < m →
          ∀ {g h : Fin n → ℝ} {g' h' : Fin m → ℝ} {K : Fin n → Fin n → ℝ}
            {K' : Fin m → Fin m → ℝ} {T T' a b : ℝ},
            (∀ (i : Fin n), 0 < g i) →
              (∀ (i : Fin m), 0 < g' i) →
                (∀ (i j : Fin n), K i j = K j i) →
                  (∀ (i j : Fin m), K' i j = K' j i) →
                    0 < T →
                      0 < T' →
                        0 ≤ a →
                          a < b →
                            ∀ (P : C173.GibbsQuarticPath μ K g h T)
                              (Q : C173.GibbsQuarticPath ν K' g' h' T'),
                              P.InitialNoiseIndependent →
                                Q.InitialNoiseIndependent →
                                  (C173.StationaryObservation μ fun (t : ℝ) (w : Ω) ↦
                                      C173.ObservedWords.scalarReadout (P.state t w)) →
                                    (C173.StationaryObservation ν fun (t : ℝ) (w : Ω') ↦
                                        C173.ObservedWords.scalarReadout (Q.state t w)) →
                                      (C173.ObservedWords.SameFiniteLawsOn μ ν
                                          (fun (t : ℝ) (w : Ω) ↦
                                            C173.ObservedWords.scalarReadout (P.state t w))
                                          (fun (t : ℝ) (w : Ω') ↦
                                            C173.ObservedWords.scalarReadout (Q.state t w))
                                          (Set.Icc a b) ↔
                                        n = m ∧
                                          T = T' ∧
                                            ∃ (e : Fin n ≃ Fin m),
                                              (∀ (i : Fin n),
                                                  g' ((e : Fin n → Fin m) i) = g i) ∧
                                                (∀ (i j : Fin n),
                                                    K' ((e : Fin n → Fin m) i)
                                                        ((e : Fin n → Fin m) j) =
                                                      K i j) ∧
                                                  ∀ (i : Fin n),
                                                    h' ((e : Fin n → Fin m) i) = h i) :=
  _root_.C173.complete_law_identification


open Set Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal InnerProductSpace


open _root_.C173 _root_.C173.Hierarchy
open _root_.C173.Pathwise _root_.C173.RootDensity _root_.C173.Call04

public theorem problem_native_regular_hierarchy_theorem4_joint :
    ∀ {U V Ω Ω' X X' : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      [Nonempty U] [Nonempty V] [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
      [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'} {M : Measure X} {M' : Measure X'}
      [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure M]
        [IsProbabilityMeasure M'],
    ∀ {w : ℕ} (_hw : 2 ≤ w)
    (G : SimpleGraph U) [DecidableRel G.Adj] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {d : ℕ} (_hd : G.IsRegularOfDegree d) (_hd' : G'.IsRegularOfDegree d)
    (_hSize : Fintype.card U = Fintype.card V) (_ha : Agree G.Adj G'.Adj w)
    {α κ T : ℝ} (_hα : 0 < α) (_hκ : 0 ≤ κ) (_hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (S : GibbsQuarticPath P' (harmonicGraphMatrix G' α κ) 0 0 T)
    (_hiR : R.InitialNoiseIndependent) (_hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (_hH : 0 < H),
    let Q := homogeneousObservedLaw (H := H) R
    let J := normalizedObservedPolynomial (H := H) R (w+1)
    Q = homogeneousObservedLaw S ∧
      J = normalizedObservedPolynomial S (w+1) ∧
      ∃ δ A B E C : ℝ, 0 < δ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ E ∧ 0 ≤ C ∧
        ∀ u : ℝ, 0 < u → u ≤ δ →
          ∀ (R' : GibbsQuarticPath M (harmonicGraphMatrix G α κ) (fun _ ↦ u) 0 T)
            (S' : GibbsQuarticPath M' (harmonicGraphMatrix G' α κ) (fun _ ↦ u) 0 T),
          let Q₁ := homogeneousObservedLaw (H := H) R'
          let Q₂ := homogeneousObservedLaw (H := H) S'
          let f := fun y ↦ (Q₁.rnDeriv Q y).toReal
          let g := fun y ↦ (Q₂.rnDeriv Q y).toReal
          (MemLp (fun y ↦ f y - J u y) 2 Q ∧ lpNorm (fun y ↦ f y - J u y) 2 Q ≤ A*u^(w+2)) ∧
          (MemLp (fun y ↦ g y - J u y) 2 Q ∧ lpNorm (fun y ↦ g y - J u y) 2 Q ≤ B*u^(w+2)) ∧
          (MemLp (fun y ↦ f y - g y) 2 Q ∧ lpNorm (fun y ↦ f y - g y) 2 Q ≤ E*u^(w+2)) ∧
          (∫ y, (Real.sqrt (f y) - Real.sqrt (g y))^2 ∂Q) ≤ C*u^(2*w+4) :=
  _root_.C173.Hierarchy.native_regular_hierarchy_theorem4_joint



open _root_.C173 _root_.C173.RookPath
open _root_.C173.Pathwise _root_.C173.Hierarchy _root_.C173.StaticEq30
open _root_.C173.Call38 (PairGraph Site pairStiffness)
open _root_.C173.RootDensity (harmonicGraphMatrix)
open _root_.C173.SpringProfile (staticHermiteContrast)

public theorem problem_actual_rook_shrikhande_theorem5 :
    ∀ {Ω Ω' X X' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
      [MeasurableSpace X] [MeasurableSpace X'] {P : Measure Ω} {P' : Measure Ω'}
      {M : Measure X} {M' : Measure X'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      [IsProbabilityMeasure M] [IsProbabilityMeasure M'],
    ∀ {α κ T : ℝ}
    (_hα : 0 < α) (_hκ : 0 < κ) (_hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (_hiR : R.InitialNoiseIndependent) (_hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (_hH : 0 < H)
    (R' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M (pairStiffness .rook α κ) (fun _ ↦ u) 0 T)
    (S' : ∀ u : ℝ, 0 < u → GibbsQuarticPath M' (pairStiffness .shrikhande α κ) (fun _ ↦ u) 0 T),
    let Q := homogeneousObservedLaw (H := H) R
    let q := nativePathFourth (H := H) R S
    let q₀ (y : Call34.BrightPath H) :=
      (T/α^2)^4 * staticHermiteContrast (κ/α) (standardObservation α T (readInitial H y))
    let c := (∫ y, (q y)^2 ∂Q)/4
    (∃ (hq : MemLp q 2 Q) (hq₀ : MemLp q₀ 2 Q),
      (condExpL2 (μ := Q) ℝ ℝ (measurable_readInitial H).comap_le (hq.toLp q) : Lp ℝ 2 Q) =
        hq₀.toLp q₀ ∧ ‖hq₀.toLp q₀‖ ≤ ‖hq.toLp q‖) ∧
    0 < c ∧ Tendsto (fun u ↦ hierarchySquaredHellinger Q
      (positiveWindowLawFamily Q R' u) (positiveWindowLawFamily Q S' u) / u^8)
      (𝓝[>] 0) (𝓝 c) :=
  _root_.C173.RookPath.actual_rook_shrikhande_theorem5


open _root_.C173 _root_.C173.StaticEq30
open _root_.C173.Call38 (PairGraph Site pairStiffness)
open _root_.C173.SpringProfile (staticH2Weight staticH4Weight staticHermiteContrast)

public theorem problem_actual_static_density_eq30 :
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'],
    ∀ {α κ T : ℝ}
    (_hα : 0 < α) (_hκ : 0 ≤ κ) (_hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (_hiR : R.InitialNoiseIndependent) (_hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (_hH : 0 < H),
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ δ →
      let Q := staticReference α T
      let ε := u*T/α^2
      let f := fun y ↦ ((actualStaticObservedLaw .rook α κ T u).rnDeriv Q y).toReal -
        ((actualStaticObservedLaw .shrikhande α κ T u).rnDeriv Q y).toReal -
        ε^4*staticHermiteContrast (κ/α) (standardObservation α T y)
      MemLp f 2 Q ∧ eLpNorm f 2 Q ≤ ENNReal.ofReal (C*ε^5) :=
  _root_.C173.StaticEq30.actual_static_density_eq30

public theorem problem_actual_static_hellinger_profile_limit :
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'],
    ∀ {α κ T : ℝ}
    (_hα : 0 < α) (_hκ : 0 < κ) (_hT : 0 < T)
    (R : GibbsQuarticPath P (pairStiffness .rook α κ) 0 0 T)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande α κ) 0 0 T)
    (_hiR : R.InitialNoiseIndependent) (_hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (_hH : 0 < H),
    Tendsto (fun u ↦ squaredHellingerAgainst (staticReference α T)
      (actualStaticObservedLaw .rook α κ T u) (actualStaticObservedLaw .shrikhande α κ T u) / u^8)
      (𝓝[Set.Ioi (0:ℝ)] 0)
      (𝓝 (((T/α^2)^8*(2*staticH2Weight (κ/α)^2+24*staticH4Weight (κ/α)^2))/4)) :=
  _root_.C173.StaticEq30.actual_static_hellinger_profile_limit

public theorem problem_actual_static_unit_profile :
    ∀ (y : ℝ),
    nativeCenteredFourth 1 1 1 y =
      (8/307546875:ℝ)*((y/4)^2-1) +
        (1/205031250:ℝ)*((y/4)^4-6*(y/4)^2+3) :=
  _root_.C173.StaticEq30.actual_static_unit_profile

public theorem problem_actual_static_unit_hellinger_eq30 :
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'],
    ∀ (R : GibbsQuarticPath P (pairStiffness .rook 1 1) 0 0 1)
    (S : GibbsQuarticPath P' (pairStiffness .shrikhande 1 1) 0 0 1)
    (_hiR : R.InitialNoiseIndependent) (_hiS : S.InitialNoiseIndependent)
    {H : ℝ≥0} (_hH : 0 < H),
    Tendsto (fun u ↦ squaredHellingerAgainst (staticReference 1 1)
      (actualStaticObservedLaw .rook 1 1 1 u) (actualStaticObservedLaw .shrikhande 1 1 1 u) / u^8)
      (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (91/189170160644531250:ℝ)) :=
  _root_.C173.StaticEq30.actual_static_unit_hellinger_eq30


open _root_.C173 _root_.C173.Call47
open _root_.C173.Pathwise _root_.C173.RootDensity _root_.C173.Hierarchy
open _root_.C173.RookPath _root_.C173.SpringBridge
open _root_.C173.Call38 (PairGraph)
open _root_.C173.StaticEq30 (pairSimpleGraph)

public theorem problem_nativeProfile_actual_theorem6 :
    ∀ {ΩR ΩS Ωh ΩRu ΩSu : Type}
    [MeasurableSpace ΩR] [MeasurableSpace ΩS] [MeasurableSpace Ωh]
    [MeasurableSpace ΩRu] [MeasurableSpace ΩSu]
    {P : Measure ΩR} {Q : Measure ΩS} {L : Measure Ωh} {PR : Measure ΩRu} {QS : Measure ΩSu}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure L]
    [IsProbabilityMeasure PR] [IsProbabilityMeasure QS]
    {α κ T : ℝ} (_hα : 0 < α) (_hκ : 0 < κ) (_hT : 0 < T)
    {H : ℝ≥0} (_hH : 0 < H)
    (R : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph .rook) α κ) 0 0 T)
    (S : GibbsQuarticPath Q (harmonicGraphMatrix (pairSimpleGraph .shrikhande) α κ) 0 0 T)
    (_hR : R.InitialNoiseIndependent) (_hS : S.InitialNoiseIndependent)
    (har : ∀ a k : ℝ, 0 < a → 0 ≤ k →
      GibbsQuarticPath L (harmonicGraphMatrix (pairSimpleGraph .shrikhande) a k) 0 0 T)
    (_hiHar : ∀ a k ha hk, (har a k ha hk).InitialNoiseIndependent)
    (Ru : ∀ g : ℝ, 0 < g → GibbsQuarticPath PR (harmonicGraphMatrix (pairSimpleGraph .rook) α κ)
      (fun _ ↦ g) 0 T)
    (Su : ∀ θ : NativeGraphParams, 0 < θ.1 → 0 ≤ θ.2.1 → 0 ≤ θ.2.2 →
      GibbsQuarticPath QS (harmonicGraphMatrix (pairSimpleGraph .shrikhande) θ.1 θ.2.1)
        (fun _ ↦ θ.2.2) 0 T),
    ∃ amin U alo ahi klo khi : ℝ,
      0 < amin ∧ 0 < U ∧ alo < α ∧ α < ahi ∧ klo < κ ∧ κ < khi ∧
      (∀ θ ∈ nativeGraphRectangle (alo, klo, 0) (ahi, khi, U),
        amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U) ∧
      let Γ := pairSimpleGraph .shrikhande
      let K₀ := harmonicGraphMatrix Γ α κ
      let μ := Q.map (S.stateSegment H)
      let ν := homogeneousObservedLaw (H := H) S
      let master := nativeGraphRectangle (alo,klo,0) (ahi,khi,U)
      let q₄ := nativePathFourth (H := H) R S
      let J (w : List NativeGraphParams) (θ : NativeGraphParams) (y : Call34.BrightPath H) : ℝ :=
        @ite ℝ (θ ∈ master) (Classical.propDecidable _)
          (nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K₀ T w θ y) 0
      ∃ (hJ : ∀ w θ, MemLp (J w θ) 2 ν) (hq : MemLp q₄ 2 ν),
        let x : NativeGraphParams := (α,κ,0)
        let B w θ := (hJ w θ).toLp (J w θ)
        let A := B [nativeGraphBasis 0] x
        let U₀ := B [nativeGraphBasis 2] x
        let K := (1/2:ℝ) • B [nativeGraphBasis 2,nativeGraphBasis 2,nativeGraphBasis 1] x -
          (3*nativeProfileDarkSpringSlope α κ T) • B [nativeGraphBasis 2,nativeGraphBasis 0] x
        let q := (1/2:ℝ) • hq.toLp q₄
        let lawR (g : ℝ) := if hg : 0 < g then homogeneousObservedLaw (H := H) (Ru g hg) else ν
        let lawS (θ : NativeGraphParams) := if ht : 0 < θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 then
          homogeneousObservedLaw (H := H) (Su θ ht.1 ht.2.1 ht.2.2) else ν
        ∃ δ > 0, ∀ (al ah kl kh u : ℝ),
          α-δ ≤ al → al < α → α < ah → ah ≤ α+δ →
          κ-δ ≤ kl → kl < κ → κ < kh → kh ≤ κ+δ → 0 < u → u ≤ δ →
          let s := nativeGraphRectangle (al,kl,0) (ah,kh,u)
          let Cost (g : ℝ) := sInf (Set.range fun θ : s ↦ hierarchySquaredHellinger ν (lawR g)
            (lawS θ.val)/g^8)
          ∃ z : ℝ × ℝ × ℝ,
            let m := ‖q-nativeProfileNuisance A U₀ K z‖
            0 < m ∧ (∀ w, m ≤ ‖q-nativeProfileNuisance A U₀ K w‖) ∧
              Tendsto Cost (𝓝[Ioi (0:ℝ)] 0) (𝓝 (m^2)) ∧
              ∀ᶠ g in 𝓝[Ioi (0:ℝ)] 0, m^2/2 < Cost g :=
  _root_.C173.Call47.nativeProfile_actual_theorem6
