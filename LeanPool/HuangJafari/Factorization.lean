/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

-- Modified for Lean Pool.

module

public import LeanPool.HuangJafari.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Canonical factorizations in rectangular Apéry sets -/

@[expose] public section

open scoped BigOperators NNRat

namespace HuangJafari

/-- Integer-scaled formulation of Huang–Jafari Question 2 over additive submonoids of `ℕ`. -/
def FlatRectangleNonSingularNat : Prop :=
  FlatRectangleNonSingularOn ℕ

/-! ### Machine-Checked Well-Posedness & Scaling Equivalence Theorems -/

/-- Every minimal monomial forces `2 ≤ β_i` in any rectangle structure. -/
theorem two_le_beta_of_isRectangle {M : Type*} [AddCommMonoid M] [IsCancelAdd M] {n : ℕ}
    {S S' : AddSubmonoid M} {s : Fin n → M} {β : Fin n → ℕ}
    (hs : IsMinimalEnumeration S S' s) (hrect : IsRectangle S S' s β) (i : Fin n) :
    2 ≤ β i := by
  have hmem_i : IsMinimalApery S S' (s i) := by
    change s i ∈ minimalAperySet S S'
    rw [← hs.2]
    exact Set.mem_range_self i
  have hs_in_S' : ∀ j : Fin n, s j ∈ S' := fun j ↦ by
    have hj : IsMinimalApery S S' (s j) := by
      change s j ∈ minimalAperySet S S'
      rw [← hs.2]
      exact Set.mem_range_self j
    exact hj.1.1
  rcases hrect.1 (s i) hmem_i.1 with ⟨ℓ, ⟨hℓbox, hℓsum⟩, _⟩
  have hltβ : ℓ i < β i := hℓbox i
  suffices h1 : 1 ≤ ℓ i by omega
  by_contra hlt
  have hℓi : ℓ i = 0 := by omega
  have hex : ∃ j₀ : Fin n, ℓ j₀ ≠ 0 := by
    by_contra hall
    have hall0 : ∀ j : Fin n, ℓ j = 0 := fun j ↦ by
      by_contra hj
      exact hall ⟨j, hj⟩
    have hzero : (∑ j : Fin n, ℓ j • s j) = 0 := by
      simp [hall0]
    exact hmem_i.2.1 (hℓsum ▸ hzero)
  rcases hex with ⟨j₀, hj₀ne⟩
  have hj₀_ne_i : j₀ ≠ i := fun h ↦ hj₀ne (h ▸ hℓi)
  let ℓ' : Fin n → ℕ := Function.update ℓ j₀ (ℓ j₀ - 1)
  have hp₁ : s j₀ ∈ S' := hs_in_S' j₀
  have hp₂ : (∑ j : Fin n, ℓ' j • s j) ∈ S' :=
    S'.sum_mem fun j _ ↦ S'.nsmul_mem (hs_in_S' j) (ℓ' j)
  have hsplit : s j₀ + (∑ j : Fin n, ℓ' j • s j) = s i := by
    rw [← hℓsum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hsum_eq :
        ∑ x ∈ Finset.univ.erase j₀, ℓ' x • s x = ∑ x ∈ Finset.univ.erase j₀, ℓ x • s x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxne : x ≠ j₀ := Finset.ne_of_mem_erase hx
      simp [ℓ', hxne]
    rw [hsum_eq, ← add_assoc]
    congr 1
    simp only [ℓ', Function.update_self]
    have hk : 1 + (ℓ j₀ - 1) = ℓ j₀ := by omega
    calc
      s j₀ + (ℓ j₀ - 1) • s j₀ = 1 • s j₀ + (ℓ j₀ - 1) • s j₀ := by simp
      _ = (1 + (ℓ j₀ - 1)) • s j₀ := (add_nsmul (s j₀) 1 (ℓ j₀ - 1)).symm
      _ = ℓ j₀ • s j₀ := by rw [hk]
  rcases hmem_i.2.2 (s j₀) hp₁ (∑ j : Fin n, ℓ' j • s j) hp₂ hsplit with heq | heq
  · exact hj₀_ne_i (hs.1 heq)
  · have hj₀_min : IsMinimalApery S S' (s j₀) := by
      change s j₀ ∈ minimalAperySet S S'
      rw [← hs.2]
      exact Set.mem_range_self j₀
    have h0 : s j₀ + s i = 0 + s i := by
      calc
        s j₀ + s i = s j₀ + ∑ j : Fin n, ℓ' j • s j := by rw [heq]
        _ = s i := hsplit
        _ = 0 + s i := (zero_add (s i)).symm
    exact hj₀_min.2.1 (add_right_cancel h0)

/-- Existence and uniqueness of the canonical rectangle factorization `(t, B)` (including automatic
vanishing of the diagonal `B i i = 0`) for any flat rectangular numerical semigroup algebra. -/
theorem existsUnique_rectangleFactorization {M : Type*} [AddCommMonoid M] [IsCancelAdd M] {n : ℕ}
    {S S' : AddSubmonoid M} {s : Fin n → M} {β : Fin n → ℕ}
    (hflat : IsFlatAlg S S') (hs : IsMinimalEnumeration S S' s) (hrect : IsRectangle S S' s β) :
    ∃! p : (Fin n → M) × (Fin n → Fin n → ℕ),
      IsRectangleFactorization S s β p.1 p.2 := by
  have hs_in_S' : ∀ j : Fin n, s j ∈ S' := fun j ↦ by
    have hj : IsMinimalApery S S' (s j) := by
      change s j ∈ minimalAperySet S S'
      rw [← hs.2]
      exact Set.mem_range_self j
    exact hj.1.1
  have hβ2 : ∀ j : Fin n, 2 ≤ β j := two_le_beta_of_isRectangle hs hrect
  have hrow : ∀ i : Fin n, ∃! q : M × (Fin n → ℕ),
      q.1 ∈ S ∧ InBox β q.2 ∧ q.2 i = 0 ∧ β i • s i = q.1 + ∑ j : Fin n, q.2 j • s j := by
    intro i
    have hβs : β i • s i ∈ S' := S'.nsmul_mem (hs_in_S' i) (β i)
    rcases hflat.2 (β i • s i) hβs with ⟨⟨ti, wi⟩, ⟨hti, hwi, htiwi⟩, huniq_flat⟩
    rcases hrect.1 wi hwi with ⟨bi, ⟨hbibox, hbisum⟩, huniq_rect⟩
    have hbii : bi i = 0 := by
      by_contra hne
      have hbi_lt : bi i < β i := hbibox i
      let ℓ₁ : Fin n → ℕ := fun j ↦ if j = i then β i - bi i else 0
      have hℓ₁box : InBox β ℓ₁ := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [ℓ₁]; omega
        · have := hβ2 j; simp [ℓ₁, hj]; omega
      have hℓ₁sum : (∑ j : Fin n, ℓ₁ j • s j) = (β i - bi i) • s i := by
        simp [ℓ₁]
      have hap₁ : IsApery S S' ((β i - bi i) • s i) := by
        rw [← hℓ₁sum]
        exact hrect.2 ℓ₁ hℓ₁box
      let ℓ₂ : Fin n → ℕ := fun j ↦ if j = i then 0 else bi j
      have hℓ₂box : InBox β ℓ₂ := fun j ↦ by
        by_cases hj : j = i
        · subst hj; have := hβ2 j; simp [ℓ₂]; omega
        · simp [ℓ₂, hj, hbibox j]
      have hℓ₂_in_S' : (∑ j : Fin n, ℓ₂ j • s j) ∈ S' :=
        S'.sum_mem fun j _ ↦ S'.nsmul_mem (hs_in_S' j) (ℓ₂ j)
      have hsum_split : bi i • s i + (∑ j : Fin n, ℓ₂ j • s j) = wi := by
        have h1 : (∑ j : Fin n, ℓ₂ j • s j) = ∑ j ∈ Finset.univ.erase i, bi j • s j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hi0 : ℓ₂ i • s i = 0 := by simp [ℓ₂]
          rw [hi0, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [ℓ₂, Finset.ne_of_mem_erase hj]
        rw [h1, Finset.add_sum_erase _ (fun j ↦ bi j • s j) (Finset.mem_univ i), hbisum]
      have hcancel :
          bi i • s i + (ti + ∑ j : Fin n, ℓ₂ j • s j) = bi i • s i + (β i - bi i) • s i := by
        calc
          bi i • s i + (ti + ∑ j : Fin n, ℓ₂ j • s j)
              = ti + (bi i • s i + ∑ j : Fin n, ℓ₂ j • s j) := by ac_rfl
          _ = ti + wi := by rw [hsum_split]
          _ = β i • s i := htiwi
          _ = (bi i + (β i - bi i)) • s i := by congr 1; omega
          _ = bi i • s i + (β i - bi i) • s i := add_nsmul (s i) (bi i) (β i - bi i)
      have hrel : ti + (∑ j : Fin n, ℓ₂ j • s j) = (β i - bi i) • s i :=
        add_left_cancel hcancel
      have hti0 : ti = 0 := hap₁.2 ti hti (∑ j : Fin n, ℓ₂ j • s j) hℓ₂_in_S' hrel
      have hℓ₂sum : (∑ j : Fin n, ℓ₂ j • s j) = (β i - bi i) • s i := by
        simpa [hti0] using hrel
      rcases hrect.1 ((β i - bi i) • s i) hap₁ with ⟨_, _, huniq₁⟩
      have hℓ_eq : ℓ₂ = ℓ₁ :=
        (huniq₁ ℓ₂ ⟨hℓ₂box, hℓ₂sum⟩).trans (huniq₁ ℓ₁ ⟨hℓ₁box, hℓ₁sum⟩).symm
      have hi_eq := congr_fun hℓ_eq i
      simp [ℓ₁, ℓ₂] at hi_eq
      omega
    refine ⟨(ti, bi), ⟨hti, hbibox, hbii, ?_⟩, ?_⟩
    · rw [hbisum, htiwi]
    · rintro ⟨t', b'⟩ ⟨ht', hb'box, _, hb'eq⟩
      have hw' : IsApery S S' (∑ j : Fin n, b' j • s j) := hrect.2 b' hb'box
      have hpair_eq : (t', ∑ j : Fin n, b' j • s j) = (ti, wi) :=
        huniq_flat (t', ∑ j : Fin n, b' j • s j) ⟨ht', hw', hb'eq.symm⟩
      have ht_eq : t' = ti := Prod.mk.inj hpair_eq |>.1
      have hw_eq : (∑ j : Fin n, b' j • s j) = wi := Prod.mk.inj hpair_eq |>.2
      have hb_eq : b' = bi := huniq_rect b' ⟨hb'box, hw_eq⟩
      exact Prod.ext ht_eq hb_eq
  refine ⟨(fun i ↦ (Classical.choose (hrow i)).1, fun i ↦ (Classical.choose (hrow i)).2), ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (hrow i)).1
  · rintro ⟨t', B'⟩ hfact
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    · have hspec := (Classical.choose_spec (hrow i)).2 (t' i, B' i) (hfact i)
      exact Prod.mk.inj hspec |>.1
    · have hspec := (Classical.choose_spec (hrow i)).2 (t' i, B' i) (hfact i)
      exact congr_fun (Prod.mk.inj hspec |>.2) j

end HuangJafari
