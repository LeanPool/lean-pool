/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import LeanPool.FixedTargetFourierLimits.ExpSpectralMapping
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Spectral mapping for all algebraic multiplicities of a matrix exponential. -/

@[expose] public section

open Matrix Polynomial
open scoped DirectSum

namespace C153.ExpRootMultiset

private theorem maxGenEigenspace_le_exp {q : ℕ} [NeZero q] (A : Matrix (Fin q) (Fin q) ℂ)
    (lam : ℂ) :
    Module.End.maxGenEigenspace (Matrix.toLin' A) lam ≤
      Module.End.maxGenEigenspace (Matrix.toLin' (NormedSpace.exp A)) (Complex.exp lam) := by
  let f : Module.End ℂ (Fin q → ℂ) := Matrix.toLin' A
  let g : Module.End ℂ (Fin q → ℂ) := Matrix.toLin' (NormedSpace.exp A)
  let x := f - lam • 1
  let y := g - Complex.exp lam • 1
  have hfg : Commute f g := by
    change Commute (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' (NormedSpace.exp A))
    exact (Commute.refl A).exp_right.map Matrix.toLinAlgEquiv'
  have hxy : Commute x y := by
    dsimp [x, y]
    have h1a : Commute f (Complex.exp lam • (1 : Module.End ℂ (Fin q → ℂ))) :=
      (Commute.one_right f).smul_right _
    have h1b : Commute (lam • (1 : Module.End ℂ (Fin q → ℂ))) g :=
      (Commute.one_left g).smul_left _
    have h11 : Commute (lam • (1 : Module.End ℂ (Fin q → ℂ)))
        (Complex.exp lam • (1 : Module.End ℂ (Fin q → ℂ))) :=
      ((Commute.refl (1 : Module.End ℂ (Fin q → ℂ))).smul_left _).smul_right _
    exact (hfg.sub_right h1a).sub_left (h1b.sub_right h11)
  have hker : ∀ w, x w = 0 → y w = 0 := by
    intro w hw
    have hAw : A.mulVec w = lam • w := by
      simpa [x, f, Matrix.mulVecLin_apply, sub_eq_zero] using hw
    have hg := C153.ExpSpectralMapping.matrix_exp_mulVec_eigen A w lam hAw
    simpa [y, g, Matrix.mulVecLin_apply, sub_eq_zero] using hg
  have hpow : ∀ n (w : Fin q → ℂ), (x ^ n) w = 0 → (y ^ n) w = 0 := by
    intro n
    induction n with
    | zero =>
      intro w hw
      simpa only [pow_zero] using hw
    | succ n ih =>
      intro w hw
      have hstep : (x ^ n) (y w) = 0 := by
        have hh := congrArg (fun op : Module.End ℂ (Fin q → ℂ) ↦ op w)
          (hxy.pow_left n).eq
        change (x ^ n) (y w) = y ((x ^ n) w) at hh
        rw [hh]
        apply hker
        simpa only [pow_succ', mul_apply_eq_comp] using hw
      simpa only [pow_succ, mul_apply_eq_comp] using ih (y w) hstep
  intro w hw
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace f lam w).mp hw
  exact (Module.End.mem_maxGenEigenspace g (Complex.exp lam) w).mpr ⟨n, hpow n w hn⟩

/-- The roots of the characteristic polynomial of the matrix exponential are
the exponential images of the generator roots with algebraic multiplicity. -/
theorem charpoly_roots_exp {q : ℕ} [NeZero q] (A : Matrix (Fin q) (Fin q) ℂ) :
    (NormedSpace.exp A).charpoly.roots = A.charpoly.roots.map Complex.exp := by
  classical
  let f : Module.End ℂ (Fin q → ℂ) := Matrix.toLin' A
  let g : Module.End ℂ (Fin q → ℂ) := Matrix.toLin' (NormedSpace.exp A)
  have hf : f.charpoly = A.charpoly := by simp [f]
  have hg : g.charpoly = (NormedSpace.exp A).charpoly := by simp [g]
  rw [← hf, ← hg]
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro mu
    let r := f.charpoly.roots.filter (fun lam ↦ mu = Complex.exp lam)
    let s := r.toFinset
    let V : s → Submodule ℂ (Fin q → ℂ) := fun lam ↦ f.maxGenEigenspace lam
    let W := g.maxGenEigenspace mu
    let mapV := DirectSum.coeLinearMap V
    have hV : iSupIndep V := f.independent_maxGenEigenspace.comp Subtype.val_injective
    have hVW : ∀ lam, V lam ≤ W := by
      intro lam
      have hl := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp lam.property)).2
      change f.maxGenEigenspace lam ≤ g.maxGenEigenspace mu
      rw [hl]
      exact maxGenEigenspace_le_exp A _
    have hmap (u : ⨁ lam, V lam) : mapV u ∈ W := by
      rw [show mapV u = _ from DirectSum.coeLinearMap_eq_dfinsuppSum V u]
      unfold DFinsupp.sum
      exact W.sum_mem (fun i _ ↦ hVW i (u i).property)
    let inj := mapV.codRestrict W hmap
    have hinj : Function.Injective inj := by
      intro u v huv
      apply hV.dfinsupp_lsum_injective
      exact congrArg Subtype.val huv
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_directSum, LinearMap.finrank_maxGenEigenspace_eq] at hd
    simp_rw [V, LinearMap.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots] at hd
    rw [Multiset.count_map]
    change r.card ≤ _
    rw [← Multiset.toFinset_sum_count_eq r]
    refine le_trans ?_ hd
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_le_sum
    intro lam _
    have hrle : r ≤ f.charpoly.roots := Multiset.filter_le _ _
    exact Multiset.le_iff_count.mp hrle lam
  · simp only [Multiset.card_map]
    rw [← (IsAlgClosed.splits g.charpoly).natDegree_eq_card_roots,
      ← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots, hg, hf]
    simp

end C153.ExpRootMultiset
