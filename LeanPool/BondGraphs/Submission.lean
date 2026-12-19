/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BondGraphs.Dirac
public import LeanPool.BondGraphs.Energy
public import LeanPool.BondGraphs.Examples
public import LeanPool.BondGraphs.Junctions
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_power_eq_zero.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Submodule ℝ (E × E)},
      LeanPool.BondGraphs.IsDirac D →
        ∀ {x : E × E}, x ∈ D → LeanPool.BondGraphs.power x = 0 :=
  _root_.LeanPool.BondGraphs.IsDirac.power_eq_zero

public theorem problem_isDirac_iff_power_eq_zero_and_finrank.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {D : Submodule ℝ (E × E)},
      LeanPool.BondGraphs.IsDirac D ↔
        (∀ x ∈ D, LeanPool.BondGraphs.power x = 0) ∧
          Module.finrank ℝ D = Module.finrank ℝ E :=
  _root_.LeanPool.BondGraphs.isDirac_iff_power_eq_zero_and_finrank

public theorem problem_isDirac_prod_iff.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (K L : Submodule ℝ E),
      LeanPool.BondGraphs.IsDirac (K.prod L) ↔ L = Kᗮ :=
  _root_.LeanPool.BondGraphs.isDirac_prod_iff

public theorem problem_isDirac_flowGraph_iff.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →ₗ[ℝ] E),
      LeanPool.BondGraphs.IsDirac (LeanPool.BondGraphs.flowGraph J) ↔
        ∀ a b : E, inner ℝ (J a) b = -inner ℝ a (J b) :=
  _root_.LeanPool.BondGraphs.isDirac_flowGraph_iff

public theorem problem_isDirac_zeroJunction.{u} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (σ : E),
      LeanPool.BondGraphs.IsDirac (((ℝ ∙ σ)ᗮ).prod (ℝ ∙ σ)) :=
  _root_.LeanPool.BondGraphs.isDirac_zeroJunction

public theorem problem_isDirac_kirchhoffNetwork.{u, v} :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : Type v}
      [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
      [FiniteDimensional ℝ F] (A : E →ₗ[ℝ] F),
      LeanPool.BondGraphs.IsDirac
        ((LinearMap.ker A).prod (LinearMap.range (LinearMap.adjoint A))) :=
  _root_.LeanPool.BondGraphs.isDirac_kirchhoffNetwork

public theorem problem_energy_balance.{u} :
    ∀ {ι : Type u} [Fintype ι] (kind : ι → LeanPool.BondGraphs.ElementKind)
      {f e q H : ι → ℝ → ℝ} {t : ℝ},
      ∑ i, f i t * e i t = 0 →
        (∀ i ∈ LeanPool.BondGraphs.bondsOf kind .storage,
          HasDerivAt (fun s => H i (q i s)) (f i t * e i t) t) →
          HasDerivAt (LeanPool.BondGraphs.storedEnergy kind H q)
            (-(∑ i ∈ LeanPool.BondGraphs.bondsOf kind .resistor, f i t * e i t) -
              ∑ i ∈ LeanPool.BondGraphs.bondsOf kind .source, f i t * e i t) t :=
  _root_.LeanPool.BondGraphs.energy_balance

public theorem problem_dcMotor_energy_balance :
    ∀ {L J R b k : ℝ} {V τ i ω : ℝ → ℝ} {t i' ω' : ℝ},
      HasDerivAt i i' t → HasDerivAt ω ω' t →
        L * i' = V t - R * i t - k * ω t → J * ω' = k * i t - b * ω t - τ t →
          HasDerivAt (fun s => (L * (i s * i s) + J * (ω s * ω s)) / 2)
            (V t * i t - R * (i t * i t) - b * (ω t * ω t) - τ t * ω t) t :=
  _root_.LeanPool.BondGraphs.dcMotor_energy_balance
