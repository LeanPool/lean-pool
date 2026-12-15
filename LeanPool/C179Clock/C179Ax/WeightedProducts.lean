/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.IntegerProducts
public import LeanPool.C179Clock.C179Ax.WeightLattice

/-! # Weighted Products

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.WeightedProducts
open Set Finset
variable {C E ι : Type*} [Field C] [Field E] [CharZero C] [Algebra C E] [Fintype ι]
local notation "inj" => algebraMap C E

/-- Integerization of a *universal* exact-logarithmic relation by the genuine
coefficient lattice. Neither a new constant nor a division by a selected
derivative is introduced. -/
theorem integerize (y x : ι → E) (hn : ∀ i, y i ≠ 0) (c : ι → C) (nz : ∃ i, c i ≠ 0)
    (rel : ∀ D : Derivation C E E,∑ i,inj (c i)*(D (y i)/y i-D (x i))=0) :
    ∃ (n : ℕ) (w : Fin n→C) (m : Fin n→ι→ℤ),
      LinearIndependent ℚ w ∧ (∃ s i,m s i≠0) ∧
      ∀ D : Derivation C E E, D (∑ i,inj (c i)*x i)=
        ∑ s,inj (w s)*(D (∏ i,y i^(m s i))/(∏ i,y i^(m s i))) := by
  classical
  obtain ⟨n,w,m,hi,rep,nzr⟩ := WeightLattice.weights c nz
  refine ⟨n,w,m,hi,nzr,?_⟩
  intro D
  have eq' : (∑ i,inj (c i)*D (x i))=∑ i,inj (c i)*(D (y i)/y i) := by
    have h := rel D
    simp only [mul_sub,Finset.sum_sub_distrib] at h
    exact (sub_eq_zero.mp h).symm
  rw [map_sum]
  simp only [D.leibniz,D.map_algebraMap,smul_eq_mul,mul_zero,add_zero]
  rw [eq']
  simp_rw [IntegerProducts.product_log D y _ hn]
  calc
    (∑ i,inj (c i)*(D (y i)/y i)) =
        ∑ i,∑ s,inj (w s)*((m s i:E)*(D (y i)/y i)) := by
      apply sum_congr rfl; intro i _
      rw [rep i,map_sum,sum_mul]
      apply sum_congr rfl;intro s _
      rw [map_mul,map_intCast]
      ring
    _ = ∑ s,inj (w s)*∑ i,(m s i:E)*(D (y i)/y i) := by
      rw [sum_comm]
      simp only [mul_sum]

end C179Ax.WeightedProducts
