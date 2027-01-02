/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import LeanPool.Gichev.Signed.Nearby
public import LeanPool.Gichev.Signed.Avoid

/-! The exceptional parameters of a quadratic family are contained
in the reciprocals of the spectrum of one fixed block map. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private def block (A B : V →ₗ[ℂ] V) :
    Module.End ℂ (Dual ℂ V × Dual ℂ V) where
  toFun p := (-(p.1.comp A + p.2.comp B), p.1)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp

/-- At each exceptional parameter, evaluation at a bad point
annihilates a quadratic pencil with constant coefficient one. -/
theorem finite_bad {S : Set ℂ} (L : S → Dual ℂ V) (hne : ∀ i, L i ≠ 0)
    (h : ∀ x : V, ∃ a b : V, ∀ i : S, L i x + i.val * L i a + i.val ^ 2 * L i b = 0) :
    S.Finite := by
  let e := Module.finBasis ℂ V
  choose a b hab using fun j => h (e j)
  let A := e.constr ℂ a
  let B := e.constr ℂ b
  apply ((Module.End.finite_hasEigenvalue (block A B)).image (fun z : ℂ => z⁻¹)).subset
  intro t ht
  let i : S := ⟨t, ht⟩
  let l := L i
  have E : l + t • l.comp A + t ^ 2 • l.comp B = 0 := by
    apply e.ext
    intro j
    simpa [A, B, l, i] using hab j i
  have h0 : t ≠ 0 := fun h0 => hne i (by simpa [h0] using E)
  refine ⟨t⁻¹, ?_, inv_inv t⟩
  change Module.End.HasEigenvalue (block A B) t⁻¹
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (l, t • l))
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => hne i (congrArg Prod.fst h)⟩
  refine Prod.ext ?_ ?_
  · ext v
    have he := LinearMap.congr_fun E v
    simp at he
    simp [block]
    field_simp
    linear_combination -he
  · simp [block, inv_smul_smul₀ h0]

/-- The submodule of homogeneous complex ternary forms of degree `m`. -/
abbrev CSlice (m : ℕ) := homogeneousSubmodule (Fin 3) ℂ m
instance finite_cslice (m : ℕ) : FiniteDimensional ℂ (CSlice m) := by
  let b : Module.Basis (Sym (Fin 3) m) ℂ (CSlice m) := by
    unfold CSlice
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact (basisRestrictSupport ℂ {w : Fin 3 →₀ ℕ | w.degree = m}).reindex
      (Sym.equivNatSum (Fin 3) m).symm
  exact Module.Finite.of_basis b

/-- Complex homogeneous coordinates in three variables. -/
abbrev Coord := Fin 3 → ℂ

/-- A homogeneous relation of degree m, at a family of bad points. -/
def Relation (S : Set ℂ) (z : S → Coord) (m : ℕ) (p : CForm) : Prop :=
  ∃ a b : CForm, a.IsHomogeneous m ∧ b.IsHomogeneous m ∧
    ∀ i : S, eval (z i) p + i.val * eval (z i) a + i.val ^ 2 * eval (z i) b = 0

variable {S : Set ℂ} {z : S → Coord} {m k : ℕ}

theorem Relation.mul {p q : CForm} (hp : Relation S z m p) (hq : q.IsHomogeneous k) :
    Relation S z (k + m) (q * p) := by
  obtain ⟨a, b, ha, hb, h⟩ := hp
  refine ⟨q * a, q * b, hq.mul ha, hq.mul hb, fun i => ?_⟩
  simp only [map_mul]
  linear_combination eval (z i) q * h i

theorem Relation.add {p q : CForm} (hp : Relation S z m p) (hq : Relation S z m q) :
    Relation S z m (p + q) := by
  obtain ⟨a, b, ha, hb, h⟩ := hp
  obtain ⟨c, d, hc, hd, h'⟩ := hq
  refine ⟨a + c, b + d, ha.add hc, hb.add hd, fun i => ?_⟩
  simp only [map_add]
  linear_combination h i + h' i

theorem finite_from_powers (hz : ∀ i, z i ≠ 0)
    (h : ∀ j : Fin 3, Relation S z m (X j ^ m)) : S.Finite := by
  let d := 3 * m
  let L : S → Dual ℂ (CSlice d) := fun i =>
    (aeval (R := ℂ) (z i)).toLinearMap.comp (CSlice d).subtype
  have hl (i : S) (p : CSlice d) : L i p = eval (z i) p.val := by
    change aeval (z i) p.val = _
    rw [aeval_eq_eval]
  apply finite_bad L
  · intro i hi
    obtain ⟨j, hj⟩ : ∃ j, z i j ≠ 0 := by
      by_contra! h'
      exact hz i (funext h')
    have eq := LinearMap.congr_fun hi ⟨X j ^ d, isHomogeneous_X_pow _ _⟩
    rw [hl] at eq
    simp [hj] at eq
  · intro p
    have aux (q : CForm) (hq : q.IsHomogeneous d) : Relation S z d q := by
      induction hq using IsWeightedHomogeneous.induction_on with
      | zero => exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp⟩
      | add p q _ _ a b => exact a.add b
      | monomial w c hw =>
        have hw : w.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hw
        obtain ⟨j, hj⟩ : ∃ j, m ≤ w j := by
          by_contra! h'
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hw
          dsimp [d] at hw
          have := h' 0
          have := h' 1
          have := h' 2
          omega
        obtain ⟨u, hu⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj)
        rw [add_comm] at hu
        rw [hu, map_add, Finsupp.degree_single] at hw
        rw [hu, monomial_add_single, ← hw]
        exact (h j).mul (isHomogeneous_monomial _ rfl)
    obtain ⟨a, b, ha, hb, he⟩ := aux p.val p.property
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun i => by simp only [hl]; exact he i⟩

end ForgetDB.Harmonics.Signed.Gichev
