/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Line
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.ChosenBCHGrids
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealifiedReconstruction
import Mathlib.Tactic.Choose

/-! # A native quotient by a central line of arbitrary filtration weight

We use the matrix presentation of a rational Lie quotient and push
each layer basis forward separately. No change of the original basis
or of the degree is required.
-/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}

private theorem basis_of_span {V : Type*} [AddCommGroup V] [Module ℚ V]
    {S : Set V} {U : Submodule ℚ V} (h : Submodule.span ℚ S = U)
    [FiniteDimensional ℚ V] :
    ∃ b : Basis (Fin (finrank ℚ U)) ℚ U, ∀ i, (b i : V) ∈ S := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  rw [h] at hex
  obtain ⟨w, hw, hspan, hli⟩ := hex
  refine ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), ?_⟩
  intro i
  simpa only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply] using hw i

/-- The quotient convention fixes the degree even when a whole top
layer is killed. -/
def quotientFiltration (F : NilpotentLieFiltration L s) (I : LieIdeal ℚ L) :=
  F.quotientLie (t := s) I (by rw [F.terminal]; exact bot_le)

/-- Bound on the height of the quotient geometry. -/
def quotientHeight (p : ℝ) : ℝ := ((p + 3) ^ 51 + 2) ^ 9

theorem quotientHeight_ge (hp : 0 ≤ p) : p ≤ quotientHeight p := by
  have h := le_power_budget (by linarith : 0 ≤ p + 1) (by decide : 1 ≤ 51)
  rw [show p + 1 + 2 = p + 3 by ring] at h
  exact ((le_add_of_nonneg_right zero_le_one).trans h).trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 9))

theorem quotient_model (D : RationalFilteredNilmanifold L s d)
    (v : L) (I : LieIdeal ℚ L) (hI : I.toSubmodule = Submodule.span ℚ {v})
    (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p) :
    ∃ n ≤ d, ∃ E : RationalFilteredNilmanifold (L ⧸ I) s n,
      E.filtration = quotientFiltration D.filtration I ∧
      E.lattice = D.lattice.map (NilpotentLieBCHGroup.mapOfSteps
        (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)) ∧
      E.GeometryComplexityLE (quotientHeight p) ∧
      ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤
        quotientHeight p := by
  classical
  let q := (p + 3) ^ 51
  let H := ⌈Real.exp p⌉₊
  let G := quotientFiltration D.filtration I
  let φ := lieQuotientMap I
  have hp₁ : 0 ≤ p + 1 := by positivity
  have hq₀ : 0 ≤ q := by unfold q; positivity
  have hpq : p + 1 ≤ q := by
    simpa only [show p + 1 + 2 = p + 3 by ring, q] using
      le_power_budget hp₁ (by decide : 1 ≤ 51)
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
    rw [Fintype.card_fin]; exact hD.1.trans (by linarith)
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hspan : Submodule.span ℚ (Set.range (fun _ : Unit => v)) = I.toSubmodule := by
    rw [hI]; simp
  obtain ⟨t, ht, n, hn, b, D₀, S, hmat, _, hmat', _, hstr⟩ :=
    exists_bounded_lie_quotient_with_structure D.basis I (fun _ : Unit => v) hspan hH
      (fun i _ => rationalHeightLE_ceil_exp (hv i))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
  have ht' : (t : ℝ) ≤ p + 1 := (Nat.cast_le.mpr ht).trans (by simp [hp])
  have hn' := (Nat.cast_le.mpr hn : (n : ℝ) ≤ Fintype.card (Fin d)).trans hd
  have hproj (i j) :
      RationalHeightLE (LinearMap.toMatrix D.basis b φ.toLinearMap i j) (rationalKernelHeight t
        H) := by
    rw [hmat]; exact hmat' i j
  have hden : (rationalKernelHeight t H : ℝ) ≤ Real.exp q := by
    refine (rationalKernelHeight_le_budget _ _ hp₁ ht' (ceil_exp_le_exp_add_one hp)).trans ?_
    rw [show p + 1 + 2 = p + 3 by ring]
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p + 3) (by decide : 7 ≤ 51))
  have hφ (i j) : rationalLogHeight (b.repr (φ (D.basis i)) j) ≤ q := by
    have h := hproj j i
    rw [LinearMap.toMatrix_apply] at h
    exact rationalLogHeight_le_of_height h hden
  have hp' : p ≤ q := (le_add_of_nonneg_right zero_le_one).trans hpq
  have hqn : (Fintype.card (Fin n) : ℝ) ≤ q := by rw [Fintype.card_fin]; exact hn'.trans hpq
  obtain ⟨l, hl, hlq, hin, hout⟩ := exists_bchSubgroup_map_grid_exp_bound
    (hM := G.lowerCentralSeries_eq_bot) D.basis b φ (lieQuotientMap_surjective I)
    D.lattice (rationalKernelHeight_pos _ hH) D.grid_pos hproj D.inner_grid D.outer_grid
    hq₀ (hd.trans hpq) hqn hden (hD.2.1.trans (Real.exp_le_exp.mpr hp'))
  have hq : q ≤ quotientHeight p := le_power_budget hq₀ (by decide : 1 ≤ 9)
  have : Module.Finite ℚ (L ⧸ I) := Module.Finite.of_basis b
  have layer (i : Fin (s + 1)) :
      ∃ f : Basis (Fin (finrank ℚ (G.layer (i.val + 1)))) ℚ (G.layer (i.val + 1)),
        ∀ j k, rationalLogHeight (b.repr (f j : L ⧸ I) k) ≤ quotientHeight p := by
    let U := D.filtration.layer (i.val + 1)
    let m := φ.toLinearMap.comp U.subtype
    have hs : Submodule.span ℚ (m '' Set.range (D.layerBasis i)) = G.layer (i.val + 1) := by
      rw [← Submodule.map_span, (D.layerBasis i).span_eq]
      rw [show m = _ from (rfl : m = φ.toLinearMap.comp U.subtype),
        Submodule.map_comp, Submodule.map_top, Submodule.range_subtype]
      rfl
    obtain ⟨f, hf⟩ := basis_of_span hs
    refine ⟨f, fun j k => ?_⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hf j
    rw [← ha]
    exact (linearMap_coordinate_logHeight D.basis b φ.toLinearMap hq₀ (hd.trans hpq)
      hφ (D.layerBasis i a) (fun l => (hD.2.2.2 i a l).trans hp') k).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ q + 2) (by decide : 4 ≤ 9))
  choose f hf using layer
  let E : RationalFilteredNilmanifold (L ⧸ I) s n :=
    ⟨G, b, f, D.lattice.map (NilpotentLieBCHGroup.map φ), l, hl, hin, hout⟩
  refine ⟨n, by simpa using hn, E, rfl, rfl,
    ⟨hn'.trans (hpq.trans hq), hlq, ?_, hf⟩, fun i j => (hφ i j).trans hq⟩
  intro i j k
  have hm := rationalLieQuotientStructureHeight_le_exp _ _ _ _ hp₁ hd ht' hn'
    (ceil_exp_le_exp_add_one hp)
  rw [show p + 1 + 2 = p + 3 by ring] at hm
  exact (rationalLogHeight_le_of_height (hstr i j k) hm).trans hq

end Chowla.LocalLift
