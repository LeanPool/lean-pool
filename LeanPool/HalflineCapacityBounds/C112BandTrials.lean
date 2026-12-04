/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.HalflineCapacityBounds.C112BandDefinite

/-! Definite exchange trials on the time-band Hilbert space. -/

@[expose] public section

open ComplexInnerProductSpace
open MeasureTheory Set
open scoped ENNReal

namespace C112.BandTrials

/-- Disjoint positive-length subintervals give injective finite trial families in the
actual time-band Hilbert space used in Appendix B.1. -/
theorem exists_time_embedding (n : ℕ) :
    ∃ f : EuclideanSpace ℂ (Fin n) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo (-1 : ℝ) 1)),
      Function.Injective f := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let F := Lp ℂ 2 μ
  let lo (i : Fin n) : ℝ := (i.val : ℝ) / ((n : ℝ) + 1)
  let hi (i : Fin n) : ℝ := ((i.val : ℝ) + 1) / ((n : ℝ) + 1)
  let I (i : Fin n) := Ioo (lo i) (hi i)
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hlt (i : Fin n) : lo i < hi i := by
    exact div_lt_div_of_pos_right (by linarith) hden
  have hle (i j : Fin n) (hij : i < j) : hi i ≤ lo j := by
    apply div_le_div_of_nonneg_right _ hden.le
    exact_mod_cast Nat.succ_le_of_lt hij
  have hsub (i : Fin n) : I i ⊆ Ioo (-1 : ℝ) 1 := by
    intro t ht
    have h0 : 0 ≤ lo i := by dsimp [lo]; positivity
    have h1 : hi i ≤ 1 := by
      dsimp [hi]
      rw [div_le_iff₀ hden, one_mul]
      exact_mod_cast Nat.add_le_add_right i.isLt.le 1
    exact ⟨lt_trans (by norm_num) (lt_of_le_of_lt h0 ht.1), lt_of_lt_of_le ht.2 h1⟩
  have hmeasure (i : Fin n) : μ (I i) = ENNReal.ofReal (hi i - lo i) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr (hsub i), Real.volume_Ioo]
  have hfinite (i : Fin n) : μ (I i) ≠ ∞ := by
    rw [hmeasure]
    simp
  let v (i : Fin n) : F := indicatorConstLp 2 (s := I i) measurableSet_Ioo (hfinite i) 1
  have hv₀ (i : Fin n) : v i ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp), Measure.real_def, hmeasure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hlt i).le)]
    exact ne_of_gt (by
      apply mul_pos (by simp : 0 < ‖(1 : ℂ)‖)
      exact Real.rpow_pos_of_pos (sub_pos.mpr (hlt i)) _)
  have hvorth : Pairwise fun i j => ⟪v i, v j⟫ = 0 := by
    intro i j hij
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
      (hμs := hfinite i) (c := (1 : ℂ)), indicatorConstLp_coeFn (p := 2)
      (hs := measurableSet_Ioo) (hμs := hfinite j) (c := (1 : ℂ))] with t hit hjt
    change ⟪v i t, v j t⟫ = 0
    rw [show v i t = (I i).indicator (fun _ => (1 : ℂ)) t from hit,
      show v j t = (I j).indicator (fun _ => (1 : ℂ)) t from hjt]
    by_cases ht : t ∈ I i
    · have ht' : t ∉ I j := by
        intro hh
        rcases lt_or_gt_of_ne hij with h | h
        · exact (not_lt_of_ge ((hle i j h).trans hh.1.le)) ht.2
        · exact (not_lt_of_ge ((hle j i h).trans ht.1.le)) hh.2
      rw [Set.indicator_of_notMem ht', inner_zero_right]
    · rw [Set.indicator_of_notMem ht, inner_zero_left]
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let f : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] F := b.constr ℂ v
  exact ⟨f.toContinuousLinearMap, b.injective_constr_of_linearIndependent
    (linearIndependent_of_ne_zero_of_inner_eq_zero hv₀ hvorth)⟩

variable {H K S : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- The diagonal and antidiagonal of the Hilbert sum give strict trials for the
appropriate sign of a nonzero real multiple of exchange. -/
theorem exists_exchange_trial (J : WithLp 2 (K × K) →L[ℂ] WithLp 2 (K × K))
    (hJ : ∀ p, J p = WithLp.toLp 2 (p.snd, p.fst))
    (T : H →L[ℂ] WithLp 2 (K × K)) (hT : DenseRange T)
    (g : S →L[ℂ] K) (hg : Function.Injective g) {r : ℝ} (hr : r ≠ 0) :
    ∃ f : S →L[ℂ] H, ∀ x, x ≠ 0 →
      0 < (⟪((r : ℂ) • (T.adjoint ∘L J ∘L T)) (f x), f x⟫).re := by
  let s : ℝ := if 0 < r then 1 else - 1
  have hs : s * s = 1 := by
    dsimp [s]
    split <;> norm_num
  have hrs : 0 < r * s := by
    dsimp [s]
    split
    · simpa
    · rename_i h
      simpa using lt_of_le_of_ne (le_of_not_gt h) hr
  let e : S →L[ℂ] WithLp 2 (K × K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ K K).symm.toContinuousLinearMap ∘L
      g.prod ((s : ℂ) • g)
  have he (x : S) : e x = WithLp.toLp 2 (g x, (s : ℂ) • g x) := rfl
  have heig (x : S) : J (e x) = (s : ℂ) • e x := by
    rw [he, hJ]
    have hss : (s : ℂ) * s = 1 := by exact_mod_cast hs
    apply WithLp.ofLp_injective
    change ((s : ℂ) • g x, g x) = ((s : ℂ) • g x, (s : ℂ) • (s : ℂ) • g x)
    rw [smul_smul, hss, one_smul]
  have hep (x : S) (hx : x ≠ 0) : 0 < (⟪((r : ℂ) • J) (e x), e x⟫).re := by
    change 0 < ⟪(r : ℂ) • J (e x), e x⟫.re
    rw [heig, smul_smul, ← Complex.ofReal_mul, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    refine mul_pos hrs ?_
    change 0 < RCLike.re (inner ℂ (e x) (e x))
    apply (re_inner_self_pos (𝕜 := ℂ)).mpr
    intro h
    apply hx
    apply hg
    rw [map_zero]
    exact congrArg (fun p : WithLp 2 (K × K) => p.fst) h
  obtain ⟨f, hf⟩ := BandDefinite.exists_positive_embedding T hT ((r : ℂ) • J) e hep
  refine ⟨f, fun x hx => ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, map_smul] using hf x hx


end C112.BandTrials
