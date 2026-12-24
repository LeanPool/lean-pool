/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Maps
public import LeanPool.OrdinaryChowla.Progressions.Lattices.SourceLatticeCover
public import LeanPool.OrdinaryChowla.Progressions.Lattices.ConjugatedLatticeGrids
public import LeanPool.OrdinaryChowla.Progressions.Estimates.ControlledSurjectiveReconstruction
public import LeanPool.OrdinaryChowla.Progressions.Sampling.RealGridRationalLift
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A common lattice for every right factor of one denominator

First shrink the target lattice to lie in every rational conjugate.
Then take a single controlled source cover for that target. Neither
choice uses the coefficients of an individual trajectory.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.Freeze

variable {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  {s d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
  (ι : K →ₗ⁅ℚ⁆ L)

private def stable (q : ℕ) : Subgroup D.filtration.Group :=
  ⨅ z : {z : D.filtration.Group // D.basis.equivFun z.coord ∈ denominatorGrid q},
    D.lattice.map (MulAut.conj z.val).toMonoidHom

private lemma compatible {q : ℕ} (hq : 0 < q)
    (hb : B.lattice ≤ (stable D q).comap
      (mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) ι)) : Compatible B D ι q := by
  intro r hr x hx
  obtain ⟨z, hz, rfl⟩ := (realification_grid_iff
    (hnil := D.filtration.lowerCentralSeries_eq_bot) D.basis q hq r).mp hr
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  let f := mapOfSteps (hL := B.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) ι
  have hm : f y ∈ stable D q := hb hy
  have hz' := Subgroup.mem_iInf.mp hm ⟨z, hz⟩
  obtain ⟨v, hv, he⟩ := Subgroup.mem_map.mp hz'
  have hv' : z⁻¹ * f y * z = v := by
    rw [← he]
    change z⁻¹ * (z * v * z⁻¹) * z = v
    group
  unfold incl
  rw [realificationMap_realificationHom_ofSteps, ← map_inv, ← map_mul, ← map_mul]
  exact Subgroup.mem_map.mpr ⟨v, hv, congrArg realificationHom hv'.symm⟩

theorem exists_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K L : Type*} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
      {d e : ℕ} (B : RationalFilteredNilmanifold K s e) (D : RationalFilteredNilmanifold L s d)
      (ι : K →ₗ⁅ℚ⁆ L) (p : ℝ),
      0 ≤ p → B.GeometryComplexityLE p → D.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (ι (B.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
        ∃ E : RationalFilteredNilmanifold K s e,
          E.filtration = B.filtration ∧ E.basis = B.basis ∧
          E.GeometryComplexityLE ((p + C) ^ C) ∧ Compatible E D ι q := by
  obtain ⟨a, _, hconj⟩ := exists_uniform_conjugated_inner_grid s
  obtain ⟨b, _, hsource⟩ := exists_native_source_cover
  let X : Polynomial ℕ := Polynomial.X
  let U := X + 1 + (X + 1 + Polynomial.C a) ^ a
  let W := U + (U + 2) ^ 2
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget ((W + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro K L _ _ _ _ d e B D ι p hp hB hD hι q hq hqp
  have hpp : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have he1 := Real.exp_le_exp.mpr hpp
  obtain ⟨m, hm, hmb, hmg⟩ := hconj D.basis D.filtration.lowerCentralSeries_eq_bot
    D.lattice D.grid q ⌈Real.exp p⌉₊ (p + 1) D.grid_pos hq D.inner_grid (hp.trans hpp)
    (by simpa only [Fintype.card_fin] using hD.1.trans hpp)
    (ceil_exp_le_exp_add_one hp) (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (hD.2.1.trans he1) (hqp.trans he1)
  have ht : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis (stable D q) := by
    intro x hx
    change (⟨D.basis.equivFun.symm x⟩ : D.filtration.Group) ∈ stable D q
    exact Subgroup.mem_iInf.mpr (fun z => hmg z.val z.property hx)
  let u := p + 1 + (p + 1 + a) ^ a
  have hpu : p ≤ u := hpp.trans (le_add_of_nonneg_right (by positivity))
  have hu := hp.trans hpu
  obtain ⟨Λ, hΛ, _, _, _, _, _, N, hN, hNb, hin, hout⟩ :=
    D.filtration.exists_normal_cover_exp_quadratic D.basis D.lattice (stable D q)
      D.grid m D.grid_pos hm D.inner_grid D.outer_grid ht hu
      (by simpa only [Fintype.card_fin] using hD.1.trans hpu)
      (hD.2.1.trans (Real.exp_le_exp.mpr hpu))
      (hmb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hp.trans hpp))))
  let w := u + (u + 2) ^ 2
  have hpw : p ≤ w := hpu.trans (le_add_of_nonneg_right (sq_nonneg _))
  let D' := D.withLattice Λ N hN hin hout
  have hD' : D'.GeometryComplexityLE w := D.withLattice_geometry Λ N hN hin hout hD hpw
    (hNb.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hu)))
  obtain ⟨Γ, _, _, _, _, _, k, hk, ki, ko, hE, hΓ⟩ :=
    hsource B D' ι (hp.trans hpw) (hB.mono B hpw) hD' (fun i j => (hι i j).trans hpw)
  let E := B.withLattice Γ k hk ki ko
  have htotal : (w + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, W, U, u, w, Polynomial.eval₂_pow] using hbud p hp
  refine ⟨E, rfl, rfl, hE.mono E htotal, compatible E D ι hq ?_⟩
  exact fun _ hx => hΛ (hΓ hx)

end Chowla.Freeze
