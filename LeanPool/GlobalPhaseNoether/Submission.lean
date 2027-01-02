/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.GlobalPhaseNoether
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_phase_potential_contraction
    : ∀ {Site : Type} {Edge : Type*} [Fintype Site] [Fintype Edge]
        (chi0Value : ℝ) (s : LeanDirac.State Site)
        (bond : Edge → LeanDirac.Bond Site),
        LeanDirac.substratePotentialFirstVariation chi0Value s
          (LeanNoether.commonPhaseTangent s) bond = 0 :=
  LeanNoether.substrate_potential_phase_contraction_zero

public theorem problem_phase_lagrangian_derivative
    : ∀ {Site : Type} {Edge : Type*} [Fintype Site] [Fintype Edge]
        (chi0Value B : ℝ) (s : LeanDirac.State Site)
        (v : LeanDirac.Velocity Site)
        (bond : Edge → LeanDirac.Bond Site),
        HasDerivAt
          (fun eps : ℝ =>
            LeanDirac.substrateLagrangian chi0Value B
              (LeanDirac.stateLine s (LeanNoether.commonPhaseTangent s) eps)
              (LeanNoether.velocityLineCanonical v
                (LeanNoether.commonPhaseVelocityTangent v) eps)
              bond)
          0 0 :=
  LeanNoether.substrate_lagrangian_phase_directional_derivative_zero

public theorem problem_canonical_momentum_derivative
    : ∀ {Site : Type} [Fintype Site]
        (B : ℝ) (v direction : LeanDirac.Velocity Site),
        HasDerivAt
          (fun eps : ℝ => LeanDirac.kinetic B
            (LeanNoether.velocityLineCanonical v direction eps))
          (LeanNoether.canonicalKineticMomentum B v direction) 0 :=
  LeanNoether.canonical_momentum_is_kinetic_directional_derivative

public theorem problem_centered_phase_charge_conserved
    : ∀ {Site : Type} {Edge : Type*} [Fintype Site] [Fintype Edge]
        (chi0Value B h : ℝ) (_ : h ≠ 0) (old now next : LeanDirac.State Site)
        (bond : Edge → LeanDirac.Bond Site)
        (_ : LeanNoether.SatisfiesCenteredEquation chi0Value B h old now next bond),
        LeanNoether.phaseLinkCharge B h now next = LeanNoether.phaseLinkCharge B h old now :=
  LeanNoether.phaseLinkCharge_conserved

open LeanDirac LeanNoether LeanNoether.TauCetiComparison

public theorem problem_tauceti_native_euler_lagrange :
    ∀ {Site : Type} [Fintype Site],
      ∀ (g : C19Lattice Site) (q v : ℝ → E Site)
    (a : E Site) (t : ℝ) (_ : HasDerivAt v a t)
    (_ : nativeForceEquation g (q t) a),
      HasDerivAt (fun s => fderiv ℝ (fun u => nativeL g s (q s,u)) (v s))
      (fderiv ℝ (fun y => nativeL g t (y,v t)) (q t)) t :=
  _root_.LeanNoether.TauCetiComparison.native_euler_lagrange

public theorem problem_tauceti_native_lagrangianVariation_zero :
    ∀ {Site : Type} [Fintype Site],
      ∀ (g : C19Lattice Site) (t : ℝ) (q v : E Site),
      TauCeti.lagrangianVariation (nativeL g) phaseGenerator t (q,v) = 0 :=
  _root_.LeanNoether.TauCetiComparison.native_lagrangianVariation_zero

public theorem problem_tauceti_charge_identification :
    ∀ {Site : Type} [Fintype Site],
      ∀ (g : C19Lattice Site) (q v : E Site) (t : ℝ),
      TauCeti.noetherCharge (nativeL g) phaseGenerator (fun _ => 0) t (q,v) =
      nativeCharge q v :=
  _root_.LeanNoether.TauCetiComparison.charge_identification

public theorem problem_tauceti_native_continuous_phase_charge_conserved :
    ∀ {Site : Type} [Fintype Site],
      ∀ (g : C19Lattice Site)
    (q v a : ℝ → E Site) {s : Set ℝ} (_ : IsOpen s) (_ : IsPreconnected s)
    (_ : ∀ t ∈ s, HasDerivAt q (v t) t)
    (_ : ∀ t ∈ s, HasDerivAt v (a t) t)
    (_ : ∀ t ∈ s, nativeForceEquation g (q t) (a t))
    {t₀ t₁ : ℝ} (_ : t₀ ∈ s) (_ : t₁ ∈ s),
      nativeCharge (q t₀) (v t₀) = nativeCharge (q t₁) (v t₁) :=
  _root_.LeanNoether.TauCetiComparison.native_continuous_phase_charge_conserved

public theorem problem_tauceti_uniform_unit_charge :
    ∀ (_ : C19Lattice Unit) (t : ℝ),
      nativeCharge (uniformQ (Site := Unit) t) (uniformV t) = 1 :=
  _root_.LeanNoether.TauCetiComparison.uniform_unit_charge
