/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalKernelBudget
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.ChosenBCHGrids
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-! # Controlled native geometry on any rational Lie subalgebra

Only the generators need bounded heights. Their number can be arbitrary.
The resulting model has the induced filtration and the full inverse image
of the ambient lattice. Its basis has bounded height in the original basis.
-/

@[expose] public section
noncomputable section

/-! ## Quantitatively bounded bases for inverse images

In the source and layer bases the preimage is the kernel of the
concatenated matrix, projected to its first coordinates. The projection
is an isomorphism, so its height estimate costs no further determinant.
-/

section

open Module OAI.Erdos3
open scoped Matrix

namespace Chowla.Freeze
variable {ι κ τ L M : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]

private def firstEquiv (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) :
    LinearMap.ker (F.coprod V.subtype) ≃ₗ[ℚ] V.comap F where
  toFun x := ⟨x.val.1, by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    change F x.val.1 ∈ V
    rw [eq_neg_of_add_eq_zero_left hx]
    exact V.neg_mem x.val.2.property⟩
  invFun x := ⟨(x.val, ⟨-F x.val, V.neg_mem x.property⟩), by
    apply LinearMap.mem_ker.mpr
    exact add_neg_cancel _⟩
  left_inv x := by
    have hx : F x.val.1 + x.val.2.val = 0 := LinearMap.mem_ker.mp x.property
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right hx).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
private theorem exists_kernel [Finite ι] (b : Basis ι ℚ M) (e : Basis κ ℚ L) (T : M →ₗ[ℚ] L)
    {H : ℕ} (hH : 1 ≤ H) (hT : ∀ i j, RationalHeightLE (e.repr (T (b j)) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (LinearMap.ker T))) ℚ (LinearMap.ker T), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs) : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
      (((b.repr (c j : M) i).den) : ℝ) ≤ Real.exp ((p + 2) ^ 7) := by
  let _ := Fintype.ofFinite ι
  classical
  let A := LinearMap.toMatrix b e T
  have he : LinearMap.ker A.mulVecLin = (LinearMap.ker T).comap b.equivFun.symm.toLinearMap := by
    ext x
    have hx : A *ᵥ x = e.equivFun (T (b.equivFun.symm x)) := by
      simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
        LinearMap.toMatrix_mulVec_repr b e T (b.equivFun.symm x)
    simp only [Submodule.mem_comap, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hx]
    exact e.equivFun.map_eq_zero_iff
  let E := (LinearEquiv.ofEq _ _ he).trans (b.equivFun.symm.ofSubmodule' (LinearMap.ker T))
  obtain ⟨c, hc⟩ := exists_rational_kernel_basis_exp_height A hH
    (by simpa only [A, LinearMap.toMatrix_apply] using hT) hp hd hHp
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ, fun j i => ?_⟩
  have hv : b.repr (E (c (σ.symm j)) : M) i = (c (σ.symm j) : ι → ℚ) i := by
    change b.repr (b.equivFun.symm (c (σ.symm j) : ι → ℚ)) i = _
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp only [Basis.reindex_apply, Basis.map_apply, hv]
  exact hc _ _

omit [Fintype ι] [Fintype τ] in
theorem exists_comap_basis [Finite ι] [Finite τ] (F : M →ₗ[ℚ] L) (V : Submodule ℚ L) (b :
    Basis ι ℚ M)
    (e : Basis κ ℚ L) (a : Basis τ ℚ V)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ i j, RationalHeightLE (e.repr (F (b j)) i) H)
    (ha : ∀ i j, RationalHeightLE (e.repr (a j : L) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ c : Basis (Fin (finrank ℚ (V.comap F))) ℚ (V.comap F), ∀ j i,
      (((b.repr (c j : M) i).num.natAbs) : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
      (((b.repr (c j : M) i).den) : ℝ) ≤ Real.exp ((p + 2) ^ 7) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite τ
  have hT : ∀ i j, RationalHeightLE
      (e.repr (F.coprod V.subtype ((b.prod a) j)) i) H := by
    intro i j
    change RationalHeightLE (e.repr (F ((b.prod a) j).1 + (((b.prod a) j).2 : L)) i) H
    cases j with
    | inl j =>
      rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
      exact hb _ _
    | inr j =>
      rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, map_zero, zero_add]
      exact ha _ _
  obtain ⟨c, hc⟩ := exists_kernel (b.prod a) e (F.coprod V.subtype) hH hT hp hd hHp
  let E := firstEquiv F V
  let σ := finCongr E.finrank_eq
  refine ⟨(c.map E).reindex σ, fun j i => ?_⟩
  have hv := hc (σ.symm j) (.inl i)
  rw [Basis.prod_repr_inl] at hv
  simp only [Basis.reindex_apply, Basis.map_apply]
  exact hv

end Chowla.Freeze

end

open Module OAI.Erdos3

namespace Chowla.Freeze

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem restricted_model (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((p + 3) ^ 11) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p + 1 := by
  classical
  let u : ι → K := fun i => ⟨v i, show v i ∈ K.toSubmodule by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective K.toSubmodule.subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hpp : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have hp1 := hp.trans hpp
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
    simpa only [Fintype.card_fin] using hD.1.trans hpp
  obtain ⟨b, N, hN, hNg, hb, hc, hin, hout⟩ :=
    exists_subalgebra_basis_and_grid D.basis K u hu D.lattice hH D.grid_pos
      (fun i k => rationalHeightLE_ceil_exp (hv i k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hd hHp (hD.2.1.trans (Real.exp_le_exp.mpr hpp))
  let F := D.filtration.restrictLieSubalgebra K
  have hlayer (i : Fin (s + 1)) :
      ∃ c : Basis (Fin (finrank ℚ (F.layer (i.val + 1)))) ℚ (F.layer (i.val + 1)),
        ∀ j k, rationalLogHeight (b.repr (c j : K) k) ≤ (p + 1 + 2) ^ 7 := by
    obtain ⟨c, hh⟩ := exists_comap_basis K.incl.toLinearMap (D.filtration.layer (i.val + 1))
      b D.basis (D.layerBasis i) hH (fun k j => hb j k)
      (fun k j => rationalHeightLE_ceil_exp (hD.2.2.2 i j k)) hp1 hd hHp
    exact ⟨c, fun j k => (rationalLogHeight_le_iff _ _).mpr (hh j k)⟩
  choose c hc' using hlayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := c
      lattice := D.lattice.comap
        (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have h3 : 1 ≤ p + 1 + 2 := by linarith
  have hbound : p + 1 ≤ (p + 1 + 2) ^ 11 :=
    le_trans (by linarith : p + 1 ≤ p + 1 + 2) (le_self_pow₀ h3 (by decide))
  have h9 : (p + 1 + 2) ^ 9 ≤ (p + 1 + 2) ^ 11 := pow_le_pow_right₀ h3 (by decide)
  have h7 : (p + 1 + 2) ^ 7 ≤ (p + 1 + 2) ^ 11 := pow_le_pow_right₀ h3 (by decide)
  rw [show p + 3 = p + 1 + 2 by linarith]
  exact ⟨E, rfl, rfl,
    ⟨(Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans (hd.trans hbound),
      hNg.trans (Real.exp_le_exp.mpr h9),
      fun i j k => (rationalLogHeight_le_iff _ _).mpr (hc i j k),
      fun i j k => (hc' i j k).trans h7⟩,
    fun i k => rationalLogHeight_le_of_height (hb i k) hHp⟩

end Chowla.Freeze
