/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.RCLike.Lemmas

/-! Transport of definite trial spaces through dense-range operators. -/

@[expose] public section

open ComplexInnerProductSpace
open scoped BigOperators

namespace C112.BandDefinite

variable {H K S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- Strict positivity on a finite-dimensional trial space transfers through a dense-range map. -/
theorem exists_positive_embedding (T : H →L[ℂ] K) (hT : DenseRange T) (Q : K →L[ℂ] K)
    (e : S →L[ℂ] K) (he : ∀ x : S, x ≠ 0 → 0 < (⟪Q (e x), e x⟫).re) :
    ∃ f : S →L[ℂ] H,
      ∀ x : S, x ≠ 0 → 0 < (⟪(T.adjoint ∘L Q ∘L T) (f x), f x⟫).re := by
  classical
  let n := Module.finrank ℂ S
  let b : OrthonormalBasis (Fin n) ℂ S := stdOrthonormalBasis ℂ S
  let v₀ : Fin n → K := fun i => e (b i)
  let d : (Fin n → K) × S → K := fun p => ∑ i, ⟪b i, p.2⟫ • p.1 i
  have hd : Continuous d := by
    dsimp [d]
    fun_prop
  have hd₀ (x : S) : d (v₀, x) = e x := by
    simpa only [d, v₀, map_sum, map_smul] using congrArg e (b.sum_repr' x)
  let U : Set ((Fin n → K) × S) := {p | 0 < (⟪Q (d p), d p⟫).re}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hprod : ({v₀} : Set (Fin n → K)) ×ˢ Metric.sphere (0 : S) 1 ⊆ U := by
    rintro ⟨v, x⟩ ⟨hv, hx⟩
    have hve : v = v₀ := hv
    subst v
    have hn : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx₀ : x ≠ 0 := by
      intro h
      simp [h] at hn
    simpa only [U, Set.mem_ofPred_eq, hd₀] using he x hx₀
  have : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
  obtain ⟨V, W, hV, _, hvV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : S) 1) hU hprod
  have hPi : DenseRange (fun a : Fin n → H => fun i => T (a i)) :=
    DenseRange.piMap (f := fun _ => (T : H → K)) fun _ => hT
  obtain ⟨a, ha⟩ := hPi.exists_mem_open hV ⟨v₀, hvV (Set.mem_singleton v₀)⟩
  let f : S →L[ℂ] H := ∑ i, (innerSL ℂ (b i)).smulRight (a i)
  have hf (x : S) : T (f x) = d ((fun i => T (a i)), x) := by
    simp [f, d]
  have hunit (x : S) (hx : ‖x‖ = 1) : 0 < (⟪Q (T (f x)), T (f x)⟫).re := by
    rw [hf]
    apply hVW
    exact ⟨ha, hW (by simpa [Metric.mem_sphere, dist_zero_right] using hx)⟩
  refine ⟨f, fun x hx => ?_⟩
  change 0 < (⟪T.adjoint (Q (T (f x))), f x⟫).re
  rw [T.adjoint_inner_left]
  have hh : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) hh.symm
  have hxn : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hh]
  have hn := hunit _ hxn
  rw [map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hn
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hpos)).mp
    ((mul_pos_iff_of_pos_left (inv_pos.mpr hpos)).mp hn)


end C112.BandDefinite
