/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Kernel
public import LeanPool.OrdinaryChowla.LocalLift.Data
public import LeanPool.OrdinaryChowla.Progressions.Estimates.QuotientInducedMark
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! # The central line and the two strict decreases in kernel dimension -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

/-- One-dimensional candidate ideal spanned by a central vector. -/
def centralIdeal (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0) : LieIdeal ℚ L :=
  { Submodule.span ℚ {v} with
    lie_mem := by
      intro x y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul, ← lie_skew, hv, neg_zero, smul_zero]
      exact Submodule.zero_mem _ }

theorem central_mem (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0) :
    v ∈ centralIdeal v hv := Submodule.subset_span (Set.mem_singleton _)

theorem central_vanish {v : L} (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (hp : π v = 0) : ∀ x ∈ centralIdeal v hv, π x = 0 := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℚ {v} from hx)
  rw [map_smul, hp, smul_zero]

theorem Data.central (h : Data D B π k p) (hp : 0 ≤ p)
    (hne : ¬ Function.Injective π) :
    ∃ z ≠ (0 : L), π z = 0 ∧ (∀ y : L, ⁅z, y⁆ = 0) ∧
      ∀ i, rationalLogHeight (D.basis.repr z i) ≤ ((p + 1) ^ 2 + 2) ^ 7 := by
  classical
  have hker : ∃ x ≠ (0 : L), π x = 0 := by
    contrapose! hne
    intro a b hab
    by_contra hn
    exact hne (a - b) (sub_ne_zero.mpr hn) (by rw [map_sub, hab, sub_self])
  obtain ⟨r, hr, z, hz, hzπ, hc, hh⟩ :=
    bounded_central_in_kernel D.basis B.basis π D.filtration hker (one_le_ceil_exp p)
      (fun i j => rationalHeightLE_ceil_exp (h.height i j))
      (fun i j k => rationalHeightLE_ceil_exp (h.source.2.2.1 i j k))
  have hrp : (r : ℝ) ≤ (p + 1) ^ 2 := by
    calc
      _ ≤ (e : ℝ) + d * d := by exact_mod_cast hr
      _ ≤ p + p * p := add_le_add h.target.1
        (mul_le_mul h.source.1 h.source.1 (Nat.cast_nonneg _) hp)
      _ ≤ _ := by nlinarith
  have hc' : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp ((p + 1) ^ 2) :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by nlinarith))
  exact ⟨z, hz, hzπ, hc, fun i => rationalLogHeight_le_of_height (hh i)
    (rationalKernelHeight_le_budget _ _ (sq_nonneg _) hrp hc')⟩

theorem Data.quotient_drop (h : Data D B π (k + 1) p)
    (I : LieIdeal ℚ L) (hI : ∀ x ∈ I, π x = 0) {v : L} (hv : v ∈ I) (hne : v ≠ 0) :
    finrank ℚ (LinearMap.ker (lieQuotientDescend I π hI).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let φ := lieQuotientDescend I π hI
  have hq : LinearMap.range φ.toLinearMap = LinearMap.range π.toLinearMap := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨u, rfl⟩ := lieQuotientMap_surjective I u
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨lieQuotientMap I u, rfl⟩
  have hi : 0 < finrank ℚ I.toSubmodule := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro he
    have hm : v ∈ I.toSubmodule := hv
    rw [he] at hm
    exact hne (by simpa using hm)
  have hr := φ.toLinearMap.finrank_range_add_finrank_ker
  rw [hq] at hr
  have hq' : finrank ℚ (L ⧸ I) + finrank ℚ I.toSubmodule = finrank ℚ L :=
    I.toSubmodule.finrank_quotient_add_finrank
  change finrank ℚ (LinearMap.ker φ.toLinearMap) ≤ k
  have hh := π.toLinearMap.finrank_range_add_finrank_ker
  have hb := h.kernel
  omega

theorem Data.restrict_drop (h : Data D B π (k + 1) p)
    (K : LieSubalgebra ℚ L) {v : L} (hv : v ∉ K) (hπ : π v = 0) :
    finrank ℚ (LinearMap.ker (π.comp K.incl).toLinearMap) ≤ k := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  let S : Submodule ℚ K.toSubmodule := LinearMap.ker (π.comp K.incl).toLinearMap
  have hlt : S.map K.toSubmodule.subtype < LinearMap.ker π.toLinearMap := by
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · rintro x ⟨u, hu, rfl⟩
      exact hu
    · intro he
      obtain ⟨u, _, hu⟩ := he (show v ∈ LinearMap.ker π.toLinearMap from hπ)
      exact hv (hu ▸ u.property)
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  rw [Submodule.finrank_map_subtype_eq] at hlt'
  exact Nat.le_of_lt_succ (hlt'.trans_le h.kernel)

end Chowla.LocalLift
