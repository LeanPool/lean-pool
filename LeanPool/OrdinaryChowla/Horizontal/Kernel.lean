/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Freeze.Model
public import LeanPool.OrdinaryChowla.Subdirect.RealForm
public import LeanPool.OrdinaryChowla.Horizontal.Slow

/-! # One common bounded rational kernel for horizontal elimination -/

@[expose] public noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {χ : L →ₗ[ℚ] ℚ} {p : ℝ}

/-- Lie subalgebra cut out by the horizontal form. -/
def kernel (h : Subdirect.Horizontal χ) : LieSubalgebra ℚ L :=
  { (LinearMap.ker χ) with
    lie_mem' := fun {x y} _ _ => h x y }

theorem kernel_lt (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hn : χ ≠ 0) :
    finrank ℚ (kernel h) < d := by
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  have hv : (LinearMap.ker χ) < ⊤ := lt_top_iff_ne_top.mpr
    (mt LinearMap.ker_eq_top.mp hn)
  have ht := Submodule.finrank_lt_finrank_of_lt hv
  rw [finrank_top, finrank_eq_card_basis D.basis, Fintype.card_fin] at ht
  exact ht

/-- Linear projection onto the kernel along the normalized vector `U`. -/
def project (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1) :
    L →ₗ[ℚ] kernel h :=
  (LinearMap.id - χ.smulRight U : L →ₗ[ℚ] L).codRestrict (LinearMap.ker χ) (by
    intro x
    rw [LinearMap.mem_ker]
    simp [hU])

@[simp] theorem project_apply (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : L) : ((project h U hU x : kernel h) : L) = x - χ x • U := rfl

theorem project_real (h : Subdirect.Horizontal χ) (U : L) (hU : χ U = 1)
    (x : ℝ ⊗[ℚ] L) :
    realificationLieHom (kernel h).incl ((project h U hU).baseChange ℝ x) =
      x - Subdirect.realForm χ x • (1 ⊗ₜ[ℚ] U) := by
  induction x using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.baseChange_tmul, realificationLieHom_tmul, Subdirect.realForm_tmul]
    change r ⊗ₜ[ℚ] (v - χ v • U) = _
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Rat.smul_def, mul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, add_smul]
    abel

theorem project_span (b : Basis (Fin d) ℚ L) (h : Subdirect.Horizontal χ)
    (U : L) (hU : χ U = 1) :
    Submodule.span ℚ (Set.range (fun i => b i - χ (b i) • U)) = (kernel h).toSubmodule := by
  let P := (kernel h).incl.toLinearMap.comp (project h U hU)
  change Submodule.span ℚ (Set.range (P ∘ b)) = _
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (project h U hU x).property
  · intro x hx
    refine ⟨x, ?_⟩
    change x - χ x • U = x
    rw [show χ x = 0 from hx, zero_smul, sub_zero]

theorem pivot (b : Basis (Fin d) ℚ L) (hn : χ ≠ 0)
    (hp : 0 ≤ p) (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p) :
    ∃ (U : L) (m : ℕ), χ U = 1 ∧ 0 < m ∧ (m : ℝ) ≤ Real.exp (p + 1) ∧
      (∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) ∧
      (fun i => b.repr U i) ∈ denominatorGrid m := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, χ (b i) ≠ 0 := by
    by_contra! he
    exact hn (b.ext (fun i => he i))
  let q := (χ (b i))⁻¹
  have hq : RationalHeightLE q ⌈Real.exp p⌉₊ := by
    have h := rationalHeightLE_ceil_exp (hc i)
    have he := Rat.den_inv_of_ne_zero (inv_ne_zero hi)
    rw [inv_inv] at he
    exact ⟨he ▸ h.2, (Rat.den_inv_of_ne_zero hi).trans_le h.1⟩
  refine ⟨q • b i, q.den, ?_, q.den_pos,
    (Nat.cast_le.mpr hq.2).trans (ceil_exp_le_exp_add_one hp), ?_, ?_⟩
  · simp [q, hi]
  · intro k
    by_cases h : i = k
    · simpa [h] using hq
    · simpa [Finsupp.single_apply, h] using rationalHeightLE_zero (one_le_ceil_exp p)
  · apply (mem_denominatorGrid_iff _ q.den_pos _).mpr
    exact ⟨fun k => if i = k then q.num else 0, fun k => by
      by_cases h : i = k <;> simp [h, Rat.num_div_den]⟩

theorem project_height (b : Basis (Fin d) ℚ L) (hp : 0 ≤ p)
    (hc : ∀ i, rationalLogHeight (χ (b i)) ≤ p)
    {U : L} (hu : ∀ i, RationalHeightLE (b.repr U i) ⌈Real.exp p⌉₊) (i k : Fin d) :
    rationalLogHeight (b.repr (b i - χ (b i) • U) k) ≤ 4 * (p + 1) := by
  have h : RationalHeightLE (b.repr (b i) k) ⌈Real.exp p⌉₊ := by
    by_cases he : i = k
    · simpa [he] using rationalHeightLE_one (one_le_ceil_exp p)
    · simpa [Finsupp.single_apply, he] using rationalHeightLE_zero (one_le_ceil_exp p)
  rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  apply rationalLogHeight_le_of_height (h.sub ((rationalHeightLE_ceil_exp (hc i)).mul (hu k)))
  have ht := ceil_exp_le_exp_add_one hp
  have h2 : 2 ≤ Real.exp (p + 1) := by linarith [Real.add_one_le_exp (p + 1)]
  push_cast
  rw [show 4 * (p + 1)=(p + 1 + (p + 1)) + (p + 1 + (p + 1)) by ring, Real.exp_add, Real.exp_add]
  gcongr

/-- Complexity budget for the geometry on the kernel. -/
def kernelCost (p : ℝ) := (4 * (p + 1) + 3) ^ 11

theorem model (D : RationalFilteredNilmanifold L s d)
    (h : Subdirect.Horizontal χ) (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hc : ∀ i, rationalLogHeight (χ (D.basis i)) ≤ p)
    {U : L} (hU : χ U = 1)
    (hu : ∀ i, RationalHeightLE (D.basis.repr U i) ⌈Real.exp p⌉₊) :
    ∃ E : RationalFilteredNilmanifold (kernel h) s (finrank ℚ (kernel h)),
      E.lattice ≤ D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := E.filtration.lowerCentralSeries_eq_bot) (kernel h).incl) ∧
      E.GeometryComplexityLE (kernelCost p) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ 4 * (p + 1) + 1 := by
  obtain ⟨E, _, hl, hg, hb⟩ := Freeze.restricted_model D (kernel h) _
    (project_span D.basis h U hU) (p := 4 * (p + 1)) (by positivity)
    (hD.mono D (by linarith)) (project_height D.basis hp hc hu)
  exact ⟨E, hl.le, hg, hb⟩

end Chowla.Horizontal
