/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Transfer a band eigenbasis to its aperture -/

public section
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace Topology

namespace C181Broader.PhysicalKernelDeterminant

universe u v w
variable {H : Type u} {Y : Type v} {I : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- The squared norm of an aperture image equals its band Gram eigenvalue. -/
theorem eq10_aperture_energy (G : H →L[ℂ] Y) (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i) (i : I) :
    ‖G (b i)‖ ^ 2 = ls i := by
  have h := G.apply_norm_sq_eq_inner_adjoint_right (b i)
  change _ = (inner ℂ (b i) ((G.adjoint ∘L G) (b i))).re at h
  rw [eig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
  simpa using h

/-- Each nonzero band eigenmode maps to its normalized image in an aperture eigenbasis.
The embedding preserves multiplicity, and all extra aperture modes have eigenvalue zero. -/
theorem eq10_spatial_hilbertBasis_of_band (G : H →L[ℂ] Y)
    (b : HilbertBasis I ℂ H) (ls : I → ℝ)
    (eig : ∀ i, (G.adjoint ∘L G) (b i) = (ls i : ℂ) • b i)
    (hn : ∀ i, 0 ≤ ls i) :
    ∃ (B : Type v) (c : HilbertBasis B ℂ Y)
      (e : {i : I // ls i ≠ 0} ↪ B),
      (∀ i, c (e i) = (((Real.sqrt (ls i.val))⁻¹ : ℝ) : ℂ) • G (b i.val)) ∧
      ∀ j, (G ∘L G.adjoint) (c j) =
        ((Function.extend (fun i => e i) (fun i => ls i.val) 0 j : ℝ) : ℂ) • c j := by
  classical
  let S : Set I := {i | ls i ≠ 0}
  let aa (i : S) : ℂ := ((Real.sqrt (ls i.val))⁻¹ : ℝ)
  let p (i : S) : Y := aa i • G (b i.val)
  have hp₀ (i : S) : 0 < ls i.val := lt_of_le_of_ne (hn i.val) (Ne.symm i.property)
  have aa_ne (i : S) : aa i ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 (hp₀ i)).ne')
  have conj_aa (i : S) : conj (aa i) = aa i := Complex.conj_ofReal _
  have orth : Orthonormal ℂ p := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (aa i • G (b i.val)) (aa j • G (b j.val)) = _
    rw [inner_smul_left, inner_smul_right, conj_aa,
      ← adjoint_inner_right G (b i.val) (G (b j.val)),
      show G.adjoint (G (b j.val)) = _ from eig j.val,
      inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte, mul_one]
      have hsq := Real.sq_sqrt (hn i.val)
      have h : (Real.sqrt (ls i.val))⁻¹ * ((Real.sqrt (ls i.val))⁻¹ * ls i.val) = 1 := by
        field_simp [(Real.sqrt_pos.2 (hp₀ i)).ne']
        nlinarith only [hsq]
      dsimp only [aa]
      exact_mod_cast h
    · have hh : i.val ≠ j.val := fun e => hij (Subtype.ext e)
      simp [hij, hh]
  obtain ⟨B, c, hsub, hcoe⟩ := Orthonormal.exists_hilbertBasis_extension orth.toSubtypeRange
  let e (i : S) : B := ⟨p i, hsub ⟨i, rfl⟩⟩
  have he : Injective e := fun i j hij => orth.linearIndependent.injective (congrArg Subtype.val
    hij)
  have ce (i : S) : c (e i) = p i := congrFun hcoe (e i)
  let ms : B → ℝ := Function.extend e (fun i => ls i.val) 0
  have msm (i : S) : ms (e i) = ls i.val := he.extend_apply _ _ i
  have msz (j : B) (hj : ¬ ∃ i, e i = j) : ms j = 0 := Function.extend_apply' _ _ _ hj
  have zeroBasis (i : I) (hi : ls i = 0) : G (b i) = 0 := by
    have hn := eq10_aperture_energy G b ls eig i
    rw [hi] at hn
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn)
  have leftEig (j : B) : (G ∘L G.adjoint) (c j) = (ms j : ℂ) • c j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ce, msm]
      change G (G.adjoint (aa i • G (b i.val))) = (ls i.val : ℂ) • (aa i • G (b i.val))
      rw [map_smul, show G.adjoint (G (b i.val)) = _ from eig i.val, map_smul, map_smul,
        smul_smul, smul_smul, mul_comm (aa i)]
    · have h0 : G.adjoint (c j) = 0 := by
        apply b.repr.injective
        ext i
        simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
          adjoint_inner_right]
        by_cases hi : ls i = 0
        · rw [zeroBasis i hi, inner_zero_left]
        · let k : S := ⟨i, hi⟩
          have hne : e k ≠ j := fun eq => hj ⟨k, eq⟩
          have hh := (orthonormal_iff_ite.mp c.orthonormal) (e k) j
          rw [ite_eq_right hne, ce] at hh
          change inner ℂ (aa k • G (b i)) (c j) = 0 at hh
          rw [inner_smul_left, conj_aa] at hh
          exact (mul_eq_zero.mp hh).resolve_left (aa_ne k)
      rw [msz j hj]
      change G (G.adjoint (c j)) = _
      rw [h0, map_zero, Complex.ofReal_zero, zero_smul]
  let emb : S ↪ B := ⟨e, he⟩
  exact ⟨B, c, emb, ce, leftEig⟩

end C181Broader.PhysicalKernelDeterminant
