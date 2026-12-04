/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.TypeStar
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Theorem A, part 1: conjugates, embeddings, and E_k(1) as a sum of exponentials.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha

noncomputable instance instNumberFieldSplittingField (p : ℚ[X]) : NumberField p.SplittingField :=
  ⟨⟩

theorem aeval_ringHom {K : Type*} [Field K] [Algebra ℚ K] (τ : K →+* ℂ) (p : ℚ[X]) (x : K) :
    aeval (τ x) p = τ (aeval x p) := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- an embedding `τ : K → ℂ` maps the roots in `K` of an irreducible `p` that splits in `K`
bijectively onto the complex roots -/
theorem aroots_map_embedding {K : Type*} [Field K] [Algebra ℚ K] (τ : K →+* ℂ) (p : ℚ[X])
    (hp : Irreducible p) (hs : (p.map (algebraMap ℚ K)).Splits) :
    (p.aroots K).map τ = p.aroots ℂ := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hsep : p.Separable := hp.separable
  have hndK : (p.aroots K).Nodup := (nodup_aroots_iff_of_splits hp0 hs).mpr hsep
  have hsC : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hndC : (p.aroots ℂ).Nodup := (nodup_aroots_iff_of_splits hp0 hsC).mpr hsep
  have hcK : (p.aroots K).card = p.natDegree := by
    rw [aroots_def, splits_iff_card_roots.mp hs, natDegree_map]
  have hcC : (p.aroots ℂ).card = p.natDegree := by
    rw [aroots_def, splits_iff_card_roots.mp hsC, natDegree_map]
  have hnd : ((p.aroots K).map τ).Nodup := hndK.map τ.injective
  have hsub : (p.aroots K).map τ ⊆ p.aroots ℂ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [mem_aroots] at hx ⊢
    exact ⟨hp0, by rw [aeval_ringHom, hx.2, map_zero]⟩
  exact Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).mpr hsub)
    (by rw [Multiset.card_map, hcK, hcC])

/-- `e_k(exp(τ a) : a ∈ s) = ∑_{t ⊂ s, |t| = k} exp(τ(∑ t))` -/
theorem esymm_exp_map {K : Type*} [Field K] (τ : K →+* ℂ) (s : Multiset K) (k : ℕ) :
    ((s.map τ).map Complex.exp).esymm k
      = ((s.powersetCard k).map (fun t => Complex.exp (τ t.sum))).sum := by
  rw [Multiset.map_map, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  simp only [Function.comp_apply]
  rw [map_multiset_sum, Complex.exp_multiset_sum, Multiset.map_map]
  rfl

/-- for every embedding, `E_k(1)` (defined from the complex conjugates) is the same sum -/
theorem esymm_conj_eq {K : Type*} [Field K] [Algebra ℚ K] (τ : K →+* ℂ) (p : ℚ[X])
    (hp : Irreducible p) (hs : (p.map (algebraMap ℚ K)).Splits) (k : ℕ) :
    ((p.aroots ℂ).map Complex.exp).esymm k
      = (((p.aroots K).powersetCard k).map (fun t => Complex.exp (τ t.sum))).sum := by
  rw [← aroots_map_embedding τ p hp hs, esymm_exp_map]

end ExpAlpha
