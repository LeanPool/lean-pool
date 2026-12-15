/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA1
public import LeanPool.ExpAlpha.ThmA2

/-!
# Theorem A, part 4: subset sums of the conjugates in the splitting field.
-/

@[expose] public section

open Polynomial NumberField

namespace ExpAlpha

variable (p : ℚ[X])

/-- the conjugates, in the splitting field -/
noncomputable def rootsK : Multiset p.SplittingField := p.aroots p.SplittingField

open Classical in
/-- all subset sums of the conjugates -/
noncomputable def BK : Finset p.SplittingField :=
  ((rootsK p).powerset.map Multiset.sum).toFinset

/-- the sums of the `k`-element subsets, with multiplicity -/
noncomputable def Mk (k : ℕ) : Multiset p.SplittingField :=
  ((rootsK p).powersetCard k).map Multiset.sum

theorem Mk_sub (k : ℕ) : ∀ x ∈ Mk p k, x ∈ BK p := by
  classical
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  have ht' := (Multiset.mem_powersetCard.mp ht).1
  exact Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨t, Multiset.mem_powerset.mpr ht', rfl⟩)

theorem card_Mk (k : ℕ) : Multiset.card (Mk p k) = (Multiset.card (rootsK p)).choose k := by
  classical
  unfold Mk
  rw [Multiset.card_map, Multiset.card_powersetCard]

/-- a common denominator `D` for all subset sums -/
theorem exists_denominator :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ β ∈ BK p, IsIntegral ℤ ((D : p.SplittingField) * β) := by
  classical
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (rootsK p).toFinset
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, ?_⟩
  have hroot : ∀ r ∈ rootsK p, IsIntegral ℤ ((y.natAbs : p.SplittingField) * r) := by
    intro r hr
    have h := hy r (Multiset.mem_toFinset.mpr hr)
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with h1 | h1
    · have e : ((y : ℤ) : p.SplittingField) = ((y.natAbs : ℕ) : p.SplittingField) := by
        have h2 : ((y : ℤ) : p.SplittingField) = (((y.natAbs : ℕ) : ℤ) : p.SplittingField) :=
          congrArg (fun z : ℤ => (z : p.SplittingField)) h1
        rw [h2, Int.cast_natCast]
      rw [← e]
      exact h
    · have e : ((y : ℤ) : p.SplittingField) = -((y.natAbs : ℕ) : p.SplittingField) := by
        have h2 : ((y : ℤ) : p.SplittingField) = ((-((y.natAbs : ℕ) : ℤ) : ℤ) : p.SplittingField) :=
          congrArg (fun z : ℤ => (z : p.SplittingField)) h1
        rw [h2, Int.cast_neg, Int.cast_natCast]
      have e2 : ((y.natAbs : ℕ) : p.SplittingField) * r = -(((y : ℤ) : p.SplittingField) * r) := by
        rw [e]
        ring
      rw [e2]
      exact h.neg
  intro β hβ
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hβ)
  have ht' := Multiset.mem_powerset.mp ht
  have e : ((y.natAbs : ℕ) : p.SplittingField) * Multiset.sum t
      = (t.map (fun r => ((y.natAbs : ℕ) : p.SplittingField) * r)).sum := by
    rw [Multiset.sum_map_mul_left, Multiset.map_id']
  rw [e]
  apply IsIntegral.multiset_sum
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact hroot r (Multiset.mem_of_le ht' hr)

open Classical in
/-- `E_k(1) = ∑_β c_{kβ} exp(τ β)` for every embedding `τ`, with `c_{kβ}` the number of
`k`-element subsets of the conjugates with sum `β` -/
theorem theta_eq (hp : Irreducible p) (τ : p.SplittingField →+* ℂ) (k : ℕ) :
    ∑ β : BK p, ((Multiset.count (β : p.SplittingField) (Mk p k) : ℕ) : ℂ) * Complex.exp (τ β)
      = ((p.aroots ℂ).map Complex.exp).esymm k := by
  classical
  rw [esymm_conj_eq τ p hp (SplittingField.splits p) k]
  have e : (((p.aroots p.SplittingField).powersetCard k).map
        (fun t => Complex.exp (τ t.sum))).sum
      = ((Mk p k).map (fun β => Complex.exp (τ β))).sum := by
    unfold Mk rootsK
    rw [Multiset.map_map]
    rfl
  rw [e, sum_map_eq_sum_count (Mk p k) (BK p) (Mk_sub p k)]

end ExpAlpha
