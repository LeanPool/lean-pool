/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHSubgroupGridExistence
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.LieCoordinatePolynomials
public import LeanPool.OrdinaryChowla.Progressions.Linear.RationalKernelBudget
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-! # A bounded central rational direction in a nonzero kernel

The filtration produces a nonzero central vector. For the height
bound, impose the projection equations and centrality equations in
a single rational matrix. This avoids any height loss from iterating
brackets or extracting bases.
-/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e H : ℕ}

theorem central_in_kernel (F : NilpotentLieFiltration L s) (π : L →ₗ⁅ℚ⁆ M)
    (hker : ∃ x ≠ (0 : L), π x = 0) :
    ∃ z ≠ (0 : L), π z = 0 ∧ ∀ y : L, ⁅z, y⁆ = 0 := by
  classical
  by_contra h
  have hx (i : ℕ) : ∃ x ≠ (0 : L), π x = 0 ∧ x ∈ F.layer (i + 1) := by
    induction i with
    | zero =>
      obtain ⟨x, hne, hx⟩ := hker
      exact ⟨x, hne, hx, by simp [F.one_eq_top]⟩
    | succ i ih =>
      obtain ⟨x, hne, hx, hmem⟩ := ih
      have hh : ¬ ∀ y : L, ⁅x, y⁆ = 0 := fun h' => h ⟨x, hne, hx, h'⟩
      obtain ⟨y, hy⟩ := not_forall.mp hh
      have hym : y ∈ F.layer 1 := by simp [F.one_eq_top]
      exact ⟨⁅x, y⁆, hy, by rw [LieHom.map_lie, hx, zero_lie], F.lie_mem hmem hym⟩
  obtain ⟨x, hne, _, hx⟩ := hx s
  exact hne (by simpa [F.terminal] using hx)

section Equations
variable (b : Basis (Fin d) ℚ L) (c : Basis (Fin e) ℚ M) (π : L →ₗ⁅ℚ⁆ M)

private def equations : L →ₗ[ℚ] ((Fin e ⊕ Fin d × Fin d) → ℚ) where
  toFun x := Sum.elim (fun i => c.repr (π x) i) (fun jk => b.repr ⁅x, b jk.1⁆ jk.2)
  map_add' x y := by
    ext i
    cases i <;> simp [add_lie]
  map_smul' a x := by
    ext i
    cases i <;> simp [smul_lie]

private theorem equations_eq (x : L) :
    equations b c π x = 0 ↔ π x = 0 ∧ ∀ y : L, ⁅x, y⁆ = 0 := by
  constructor
  · intro h
    have h₁ : π x = 0 := by
      apply c.repr.injective
      rw [map_zero]
      ext i
      exact congrFun h (.inl i)
    have h₂ (i : Fin d) : ⁅x, b i⁆ = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext j
      exact congrFun h (.inr (i, j))
    refine ⟨h₁, fun y => ?_⟩
    rw [← b.sum_repr y, lie_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [lie_smul, h₂, smul_zero]
  · rintro ⟨hp, hz⟩
    ext i
    cases i <;> simp [equations, hp, hz]

private theorem bounded_equations {H : ℕ}
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∀ i j, RationalHeightLE
      (LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap) i j) H := by
  intro i j
  have h : b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext k
    simp [Pi.single_apply, Basis.equivFun_self, eq_comm]
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
  cases i with
  | inl i => exact hπ _ _
  | inr ik => exact hb j ik.1 ik.2

theorem bounded_central_in_kernel (F : NilpotentLieFiltration L s)
    (hker : ∃ x ≠ (0 : L), π x = 0) (hH : 1 ≤ H)
    (hπ : ∀ i j, RationalHeightLE (c.repr (π (b j)) i) H)
    (hb : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H) :
    ∃ r ≤ e + d * d, ∃ z ≠ (0 : L), π z = 0 ∧ (∀ y : L, ⁅z, y⁆ = 0) ∧
      ∀ i, RationalHeightLE (b.repr z i) (rationalKernelHeight r H) := by
  classical
  let A := LinearMap.toMatrix' ((equations b c π).comp b.equivFun.symm.toLinearMap)
  have he (u : Fin d → ℚ) :
      u ∈ LinearMap.ker A.mulVecLin ↔
        π (b.equivFun.symm u) = 0 ∧ ∀ y : L, ⁅b.equivFun.symm u, y⁆ = 0 := by
    rw [← equations_eq b c π, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simp only [A, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  obtain ⟨x, hx, hπx, hz⟩ := central_in_kernel F π hker
  obtain ⟨r, hr, v, _, hv, hh⟩ := exists_bounded_rational_kernel_family A hH
    (bounded_equations b c π hπ hb)
  have exists_ne : ∃ i, v i ≠ 0 := by
    by_contra hn
    have hzero : Submodule.span ℚ (Set.range v) ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have h : v i = 0 := Classical.byContradiction fun hn' => hn ⟨i, hn'⟩
      simp [h]
    rw [hv] at hzero
    have hmem : b.equivFun x ∈ LinearMap.ker A.mulVecLin :=
      (he _).mpr (by rw [LinearEquiv.symm_apply_apply]; exact ⟨hπx, hz⟩)
    exact hx (b.equivFun.map_eq_zero_iff.mp (by simpa using hzero hmem))
  obtain ⟨i, hi⟩ := exists_ne
  have hm : v i ∈ LinearMap.ker A.mulVecLin := by
    rw [← hv]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨hp, hz'⟩ := (he _).mp hm
  refine ⟨r, by simpa using hr, b.equivFun.symm (v i), ?_, hp, hz', fun j => ?_⟩
  · exact fun h => hi (b.equivFun.symm.map_eq_zero_iff.mp h)
  · rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact hh i j

end Equations
end Chowla.LocalLift
