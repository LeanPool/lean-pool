/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.ClosedRows
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Minimal Rows

Support for the physical clock synchronization theorem. -/

public section
namespace C179Ax.MinimalRows
open Module Finset
variable {C k F ι J : Type*} [Field C] [Field k] [Field F] [Algebra C k] [Algebra C F]
    [Algebra k F] [Fintype ι] [Fintype J]
local notation "j" => algebraMap k F

/-- A true k-linear differential-form dependence yields a dependence with actual
ambient constants. Minimal support is chosen in k; no implicit assumption that the
ambient derivative takes k into itself. Separating k-linear functionals project
a putative nonzero coefficient derivative from F back to k. -/
theorem minimal_constant_relation (d : Derivation C F F)
    (p : J → Derivation C k k) (v : J → F)
    (expand : ∀ a : k, d (j a)=∑ l,v l*j (p l a))
    (ω : ι → J → k) (hclosed : ∀ i m l,p l (ω i m)=p m (ω i l))
    (hann : ∀ i, ∑ l,v l*j (ω i l)=0)
    (hdep : ∃ a : ι → k, (∃ i, a i≠0) ∧ ∀ m,∑ i,a i*ω i m=0) :
    ∃ c : ι → k, (∃ i,c i=1) ∧ (∀ i,d (j (c i))=0) ∧ ∀ m,∑ i,c i*ω i m=0 := by
  classical
  let supp (a : ι → k) := Finset.univ.filter fun i => a i≠0
  let good (a : ι → k) := (∃ i,a i≠0) ∧ ∀ m,∑ i,a i*ω i m=0
  have hs : ∃ n : ℕ, ∃ a : ι → k, good a ∧ (supp a).card=n := by
    obtain ⟨a,ha⟩ := hdep
    exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,⟨⟨q,hq⟩,hr⟩,hCard⟩ := Nat.find_spec hs
  let c (i : ι) := (a q)⁻¹*a i
  have cq : c q=1 := inv_mul_cancel₀ hq
  have sc : supp c=supp a := by ext i; simp [supp,c,hq]
  have rel (m) : ∑ i,c i*ω i m=0 := by
    simp only [c,mul_assoc,←mul_sum,hr,mul_zero]
  refine ⟨c,⟨q,cq⟩,?_,rel⟩
  intro i
  by_contra hd
  obtain ⟨φ,hφ⟩ := Projective.exists_dual_ne_zero k hd
  let b (l : ι) := φ (d (j (c l)))
  have hb : ∀ m,∑ l,b l*ω l m=0 := by
    intro m
    have h := congrArg φ (ClosedRows.kernel_derivative d p v expand ω hclosed hann c rel m)
    simp only [map_sum,map_zero] at h
    convert h using 1
    apply sum_congr rfl; intro l _
    change φ (d (j (c l))) * ω l m=φ (d (j (c l))*j (ω l m))
    rw [mul_comm (d _),←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have sub : supp b ⊆ supp c := by
    intro l hl
    simp only [supp,mem_filter,mem_univ,true_and] at hl ⊢
    intro hzero
    exact hl (by simp [b,hzero])
  have lt : (supp b).card < (supp c).card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).mpr ⟨q,by simp [supp,cq],by simp [supp,b,cq]⟩)
  have lb := Nat.find_min' hs (show ∃ g : ι → k,good g ∧ (supp g).card=(supp b).card from
    ⟨b,⟨⟨i,hφ⟩,hb⟩,rfl⟩)
  rw [sc,hCard] at lt
  exact (not_lt_of_ge lb) lt

end C179Ax.MinimalRows
