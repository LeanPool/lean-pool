/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19Core.Dynamics
public import LeanPool.C19Core.Incident
public import LeanPool.C19Core.C19Fourier
public import LeanPool.C19Core.V37Substrate
public import LeanPool.C19Core.Extensions.CoarseGraining
public import LeanPool.C19Core.RestoringEnergySelection
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

open scoped BigOperators

challenge_pair

public theorem problem_substrate_action :
    ∀ {Site : Type}, LeanDirac.SubstrateActionCertificate Site :=
  _root_.LeanDirac.substrate_action

public theorem problem_substrate_action_variation :
    ∀ {Site : Type}, LeanDirac.SubstrateActionVariationCertificate Site :=
  _root_.LeanDirac.substrate_action_variation

public theorem problem_native_vector_force :
    ∀ {Site : Type} [Fintype Site] (g : LeanDirac.C19Lattice Site)
      (q : LeanDirac.State Site),
      C19Core.CoarseGraining.vectorLayer (LeanGauge.acceleration q (LeanDirac.c19Bond g)) =
        C19Core.CoarseGraining.vectorForce g (C19Core.CoarseGraining.vectorLayer q) :=
  C19Core.CoarseGraining.native_vector_force

public theorem problem_native_vector_step :
    ∀ {Site : Type} [Fintype Site] (g : LeanDirac.C19Lattice Site) (h : ℝ)
      (old now : LeanDirac.State Site),
      C19Core.CoarseGraining.vectorLayer
          (LeanGauge.advance h (LeanDirac.c19Bond g) old now) =
        2 • C19Core.CoarseGraining.vectorLayer now -
            C19Core.CoarseGraining.vectorLayer old +
          h ^ 2 • C19Core.CoarseGraining.vectorForce g
            (C19Core.CoarseGraining.vectorLayer now) :=
  C19Core.CoarseGraining.native_vector_step

public theorem problem_full_spatial_consistency :
    ∀ {Site : Type} [Fintype Site] (g : LeanDirac.C19Lattice Site)
      (ε Mx M : ℝ) (q : C19Core.CoarseGraining.VectorLayer Site)
      (H : Site → C19Core.CoarseGraining.ChannelHessian),
      0 ≤ M → 0 ≤ Mx → ‖q‖ ≤ M →
      C19Core.CoarseGraining.ChannelTaylor g ε Mx
        (C19Core.CoarseGraining.channels ∘ q) H →
      ‖C19Core.CoarseGraining.vectorForce g q -
          C19Core.CoarseGraining.effectiveVectorForce ε q H‖ ≤
        (1 + 2 * M / 19 ^ 2) * 24 * Mx * ε ^ 4 :=
  C19Core.CoarseGraining.full_spatial_consistency

public theorem problem_full_vector_convergence :
    ∀ {Site : Type} [Fintype Site] (M : ℝ), 1 ≤ M →
      ∃ L ≥ 0, ∀ (g : LeanDirac.C19Lattice Site) (ε h Mx Mt : ℝ) (N : ℕ)
        (native : ℕ → LeanDirac.State Site)
        (ref : ℕ → C19Core.CoarseGraining.VectorLayer Site)
        (H : ℕ → Site → C19Core.CoarseGraining.ChannelHessian),
        0 < h → h ≤ 1 → 0 ≤ Mx → 0 ≤ Mt →
        (∀ n < N, native (n + 2) = LeanGauge.advance h (LeanDirac.c19Bond g)
          (native n) (native (n + 1))) →
        C19Core.CoarseGraining.vectorLayer (native 0) = ref 0 →
        C19Core.CoarseGraining.vectorLayer (native 1) = ref 1 →
        (∀ n ≤ N, ‖ref (n + 1)‖ ≤ M - 1) →
        (∀ n < N, C19Core.CoarseGraining.ChannelTaylor g ε Mx
          (C19Core.CoarseGraining.channels ∘ ref (n + 1)) (H n)) →
        (∀ n < N, ‖C19Core.CoarseGraining.centeredDefect
          (fun _ => C19Core.CoarseGraining.effectiveVectorForce ε (ref (n + 1)) (H n))
          h (ref n) (ref (n + 1)) (ref (n + 2))‖ ≤ Mt * h ^ 2) →
        C19Core.CoarseGraining.centeredError h L 0
          (C19Core.CoarseGraining.vectorResidualBound ε h M Mx Mt) N ≤ 1 →
        ∀ n ≤ N, ‖C19Core.CoarseGraining.centeredPhase h
          (C19Core.CoarseGraining.vectorLayer (native n))
          (C19Core.CoarseGraining.vectorLayer (native (n + 1))) -
          C19Core.CoarseGraining.centeredPhase h (ref n) (ref (n + 1))‖ ≤
          C19Core.CoarseGraining.centeredError h L 0
            (C19Core.CoarseGraining.vectorResidualBound ε h M Mx Mt) n :=
  C19Core.CoarseGraining.full_vector_convergence

public theorem problem_polarized_native_step_derivative :
    ∀ {Site : Type} [Fintype Site] (g : LeanDirac.C19Lattice Site) (h : ℝ)
    {old now : Fin 3 → ℝ → Site → ℂ} {dold dnow : Fin 3 → Site → ℂ} {t : ℝ}
    (_ho : ∀ k i, HasDerivAt (fun x => old k x i) (dold k i) t)
    (_hn : ∀ k i, HasDerivAt (fun x => now k x i) (dnow k i) t) (i : Site),
    let next := fun x => C19Core.CoarseGraining.vectorLayer
      (LeanGauge.advance h (LeanDirac.c19Bond g)
      (C19Core.CoarseGraining.stateOfLayer
        (C19Core.CoarseGraining.polarizedLayer (old 0 x) (old 1 x) (old 2 x)))
      (C19Core.CoarseGraining.stateOfLayer
        (C19Core.CoarseGraining.polarizedLayer (now 0 x) (now 1 x) (now 2 x))))
    HasDerivAt (fun x => (next x i).1 0)
      (C19Core.CoarseGraining.scalarCenteredStep h (dold 0 i) (dnow 0 i)
        (C19Core.CoarseGraining.psiForceVariation g (now 0 t) (now 1 t) (now 2 t)
          (dnow 0) (dnow 1) (dnow 2) i)) t ∧
    HasDerivAt (fun x => (next x i).2 1)
      (C19Core.CoarseGraining.scalarCenteredStep h (dold 1 i) (dnow 1 i)
        (C19Core.CoarseGraining.chiForceVariation g (now 0 t) (now 1 t) (now 2 t)
          (dnow 0) (dnow 1) (dnow 2) i)) t ∧
    HasDerivAt (fun x => (next x i).2 2)
      (C19Core.CoarseGraining.scalarCenteredStep h (dold 2 i) (dnow 2 i)
        (C19Core.CoarseGraining.chiForceVariation g (now 0 t) (now 2 t) (now 1 t)
          (dnow 0) (dnow 2) (dnow 1) i)) t :=
  C19Core.CoarseGraining.polarized_native_step_derivative

public theorem problem_twoChi_vector_force :
    ∀ {Site : Type} (g : LeanDirac.C19Lattice Site) (u : Site → ℂ) (L D : ℝ),
      (∀ i, Complex.normSq (u i) = 1) →
      (∀ i, C19Core.CoarseGraining.spectralRulerForce g u i = -(L : ℂ) * u i) →
      (∀ i, C19Core.CoarseGraining.spectralRulerForce g (fun i => u i ^ 2) i =
        -(D : ℂ) * u i ^ 2) →
      ∀ a b c : ℂ, C19Core.CoarseGraining.vectorForce g
        (C19Core.CoarseGraining.twoChiLayer u a b c) =
        C19Core.CoarseGraining.twoChiLayer u
          (-(C19Core.CoarseGraining.twoChiPsiRate (Complex.normSq a)
            (Complex.normSq b + Complex.normSq c) (Complex.normSq b) D : ℝ) • a)
          (-(C19Core.CoarseGraining.twoChiProbeRate (Complex.normSq a)
            (Complex.normSq b + Complex.normSq c) L D : ℝ) • b)
          (-(C19Core.CoarseGraining.twoChiReferenceRate (Complex.normSq a)
            (Complex.normSq b + Complex.normSq c) L : ℝ) • c) :=
  C19Core.CoarseGraining.twoChi_vector_force

public theorem problem_native_spring_sobolev :
    ∀ (N : ℕ) (u : C19Core.SixthOrderSobolev.Cube N → ℝ),
      (∀ y z, u (0,y,z) = 0) → (∀ x z, u (x,0,z) = 0) →
      (∀ x y, u (x,y,0) = 0) →
      C19Core.SixthOrderSobolev.mass6 u ≤ 512 * (C19Core.SixthOrderNative.cubeNativeSpring N u)^3 :=
  C19Core.SixthOrderNative.native_spring_sobolev

public theorem problem_native_radial6_spring_bound :
    ∀ (N : ℕ) (u : C19Core.SixthOrderSobolev.Cube N → ℝ),
      (∀ y z, u (0,y,z) = 0) → (∀ x z, u (x,0,z) = 0) →
      (∀ x y, u (x,y,0) = 0) → (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
      (∑ x : C19Core.SixthOrderSobolev.Cube N, LeanDirac.substrateRadialWell 19
        (LeanDirac.density ((C19Core.SixthOrderNative.alignedState u).chi x))) ≤
        (8192/361 : ℝ) * (C19Core.SixthOrderNative.cubeNativeSpring N u)^3 :=
  C19Core.SixthOrderNative.native_radial6_spring_bound

public theorem problem_full_tent_obstruction :
    ∀ m : ℕ, 0 < m →
      let R := C19Core.SixthOrderNative.scaleRadius m
      let a := C19Core.SixthOrderNative.scaleAmplitude m
      (∑ edge : LeanDirac.C19Edge (C19Core.SixthOrderNative.TentSite R),
        LeanDirac.substrateChiSpringBond
          (C19Core.SixthOrderNative.transverseState
            (C19Core.SixthOrderNative.tentPerturbation R a))
          (LeanDirac.c19Bond (C19Core.SixthOrderNative.tentGeometry R) edge)) ≤ 24/(m:ℝ)^2 ∧
      (∑ edge : LeanDirac.C19Edge (C19Core.SixthOrderNative.TentSite R),
        LeanDirac.substrateChiSpringBond
          (C19Core.SixthOrderNative.alignedState
            (C19Core.SixthOrderNative.tentPerturbation R a))
          (LeanDirac.c19Bond (C19Core.SixthOrderNative.tentGeometry R) edge)) ≤ 24/(m:ℝ)^2 ∧
      (2/125 : ℝ)*(m:ℝ)^4 ≤
        (∑ x : C19Core.SixthOrderNative.TentSite R, C19Core.SixthOrderNative.wellFamily 2
          (LeanDirac.density ((C19Core.SixthOrderNative.transverseState
            (C19Core.SixthOrderNative.tentPerturbation R a)).chi x))) ∧
      ((37:ℝ)^4/(4*19^4))*(8/125)*(m:ℝ)^4 ≤
        (∑ x : C19Core.SixthOrderNative.TentSite R, C19Core.SixthOrderNative.wellFamily 4
          (LeanDirac.density ((C19Core.SixthOrderNative.alignedState
            (C19Core.SixthOrderNative.tentPerturbation R a)).chi x))) :=
  C19Core.SixthOrderNative.full_tent_obstruction
