/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaMarkovAux
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Toda intertwining -/

@[expose] public section

/-! # Toda link intertwining

Source: O'Connell 0910.0069, equation `i1`.
The pointwise link identity and compact-support bounds justify the
differential operator identity for the actual link integral.
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace MeasureTheory

/-- A smooth family supported in a fixed compact set has locally integrable
bounds on every parameter derivative. Used for O'Connell, equation `i1`. -/
theorem compact_family_derivatives_locally_dominated {E U : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] (F : E → U → ℝ)
    (hc : ContDiff ℝ ∞ (Function.uncurry F)) (K : Set U) (hK : IsCompact K)
    (hF : ∀ x u, u ∉ K → F x u = 0) :
    (∀ x, Integrable (F x) μ) ∧ ∀ (n : ℕ) (x : E),
      ∃ g : U → ℝ, Integrable g μ ∧ ∀ y ∈ Metric.ball x 1, ∀ u,
        ‖iteratedFDeriv ℝ n (fun z => F z u) y‖ ≤ g u := by
  constructor
  · intro x
    exact (hc.continuous.comp (continuous_const.prodMk
      continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro' hK hK.isClosed (hF x))
  · intro n x
    have hcd := contDiff_iteratedFDeriv_uncurry F hc n
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod hK).exists_bound_of_continuousOn
      hcd.continuous.continuousOn
    refine ⟨K.indicator (fun _ => max C 0),
      (integrableOn_const (μ := μ) hK.measure_ne_top).integrable_indicator hK.measurableSet, ?_⟩
    intro y hy u
    by_cases hu : u ∈ K
    · rw [Set.indicator_of_mem hu]
      exact (hC (y, u) ⟨Metric.ball_subset_closedBall hy, hu⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hu]
      have hz : (fun z => F z u) = fun _ => 0 := funext fun z => hF z u hu
      simp only [hz, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, le_refl]

end MeasureTheory

namespace PathLaws

private theorem diagonal_hessian_eq_iteratedFDeriv {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (x v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd := hf.differentiable_iteratedFDeriv
    (show (1 : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.natCast_lt_top 1) x
  simpa only [iteratedFDeriv_one_apply, Fin.tail] using
    (hd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 => v))

end PathLaws

namespace PathLaws.Polymer.OCY

/-- O'Connell, equation `i1`: the difference of the squared log gradients
telescopes to the drift square and the adjacent edge products. -/
theorem toda_link_square_identity (n : ℕ) (θ : ℝ) (a b : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 2), (θ + (Fin.snoc a 0 : Fin (n + 2) → ℝ) j -
      (Fin.cons 0 b : Fin (n + 2) → ℝ) j) ^ 2) -
      (∑ i : Fin (n + 1), (-θ + b i - a i) ^ 2) =
      θ ^ 2 + 2 * (∑ i, a i * b i) -
        2 * (∑ i : Fin n, a i.succ * b i.castSucc) := by
  have hsum {ι : Type} [Fintype ι] (r : ℝ) (p q : ι → ℝ) :
      (∑ i, (r + p i - q i) ^ 2) =
        (Fintype.card ι : ℝ) * r ^ 2 + (∑ i, p i ^ 2) + (∑ i, q i ^ 2) +
          2 * r * ((∑ i, p i) - (∑ i, q i)) - 2 * (∑ i, p i * q i) := by
    calc
      _ = ∑ i, (r ^ 2 + p i ^ 2 + q i ^ 2 + 2 * r * (p i - q i) -
          2 * (p i * q i)) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hl (f : ℝ → ℝ) : (∑ j : Fin (n + 2), f ((Fin.snoc a 0 : Fin (n + 2) → ℝ) j)) =
      (∑ i, f (a i)) + f 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hr (f : ℝ → ℝ) : (∑ j : Fin (n + 2), f ((Fin.cons 0 b : Fin (n + 2) → ℝ) j)) =
      f 0 + (∑ i, f (b i)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hcross : (∑ j : Fin (n + 2), (Fin.snoc a 0 : Fin (n + 2) → ℝ) j *
      (Fin.cons 0 b : Fin (n + 2) → ℝ) j) =
      ∑ i : Fin n, a i.succ * b i.castSucc := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
      zero_mul, add_zero]
  have hba : (∑ i, b i * a i) = ∑ i, a i * b i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hli : (∑ j : Fin (n + 2), (Fin.snoc a 0 : Fin (n + 2) → ℝ) j) =
      (∑ i, a i) + 0 := by simpa only [id_eq] using hl id
  have hri : (∑ j : Fin (n + 2), (Fin.cons 0 b : Fin (n + 2) → ℝ) j) =
      0 + (∑ i, b i) := by simpa only [id_eq] using hr id
  rw [hsum θ (Fin.snoc a 0 : Fin (n + 2) → ℝ) (Fin.cons 0 b : Fin (n + 2) → ℝ), hsum (-θ) b a]
  rw [hl (fun t => t ^ 2), hr (fun t => t ^ 2), hli, hri, hcross, hba]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, zero_pow (by decide : 2 ≠ 0),
    add_zero, zero_add]
  ring

/-- O'Connell, equation `i1`: for the two exponential edges of the Toda link,
the log-gradient identity gives exactly the two neighboring Toda potentials. -/
theorem toda_link_exponential_square_identity (n : ℕ) (θ : ℝ)
    (x : TodaState (n + 1)) (y : TodaState n) :
    let a : Fin (n + 1) → ℝ := fun i => Real.exp (y i - x i.castSucc)
    let b : Fin (n + 1) → ℝ := fun i => Real.exp (x i.succ - y i)
    (∑ j : Fin (n + 2), (θ + (Fin.snoc a 0 : Fin (n + 2) → ℝ) j -
      (Fin.cons 0 b : Fin (n + 2) → ℝ) j) ^ 2) -
      (∑ i : Fin (n + 1), (-θ + b i - a i) ^ 2) =
      θ ^ 2 + 2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) -
        2 * (∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)) := by
  intro a b
  rw [toda_link_square_identity]
  have hab (i : Fin (n + 1)) : a i * b i = Real.exp (x i.succ - x i.castSucc) := by
    dsimp only [a, b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hcross (i : Fin n) : a i.succ * b i.castSucc = Real.exp (y i.succ - y i.castSucc) := by
    dsimp only [a, b]
    rw [← Real.exp_add, Fin.castSucc_succ]
    congr 1
    ring
  simp_rw [hab, hcross]

/-- O'Connell, equation `i1`: the pointwise Toda differential operators on
the two rows agree on the exponential link, after subtracting the drift square. -/
theorem toda_link_pointwise_intertwining_prod (n : ℕ) (θ : ℝ)
    (x : TodaState (n + 1)) (y : TodaState n) :
    let q : TodaState (n + 1) × TodaState n → ℝ := fun p =>
      Real.exp (θ * ((∑ j, p.1 j) - (∑ i, p.2 i)) -
        ∑ i : Fin (n + 1),
          (Real.exp (p.2 i - p.1 i.castSucc) + Real.exp (p.1 i.succ - p.2 i)))
    (∑ j : Fin (n + 2), fderiv ℝ
      (fun p => fderiv ℝ q p (Pi.single j 1, 0)) (x, y) (Pi.single j 1, 0)) -
        (2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) + θ ^ 2) * q (x, y) =
      (∑ i : Fin (n + 1), fderiv ℝ
        (fun p => fderiv ℝ q p (0, Pi.single i 1)) (x, y) (0, Pi.single i 1)) -
          2 * (∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)) * q (x, y) := by
  classical
  intro q
  -- Evaluation against the coordinate vectors, including both missing boundary edges.
  have hdiag (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
      (∑ i, a i * (Pi.single j 1 : Fin (n + 1) → ℝ) i) = a j := by
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']
  have hcast (a : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
      (∑ i, a i * (Pi.single j 1 : Fin (n + 2) → ℝ) i.castSucc) =
        (Fin.snoc a 0 : Fin (n + 2) → ℝ) j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Pi.single_apply, Fin.castSucc_ne_last, ite_false, mul_zero,
        Finset.sum_const_zero, Fin.snoc_last]
    · simp only [Pi.single_apply, Fin.castSucc_inj, mul_ite, mul_one, mul_zero,
        Fintype.sum_ite_eq', Fin.snoc_castSucc]
  have hsucc (a : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
      (∑ i, a i * (Pi.single j 1 : Fin (n + 2) → ℝ) i.succ) =
        (Fin.cons 0 a : Fin (n + 2) → ℝ) j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Pi.single_apply, Fin.succ_ne_zero, ite_false, mul_zero,
        Finset.sum_const_zero, Fin.cons_zero]
    · simp only [Pi.single_apply, Fin.succ_inj, mul_ite, mul_one, mul_zero,
        Fintype.sum_ite_eq', Fin.cons_succ]
  have hsingle_sq {m : ℕ} (j i : Fin m) :
      ((Pi.single j 1 : Fin m → ℝ) i) ^ 2 = (Pi.single j 1 : Fin m → ℝ) i := by
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  -- Write the link as the exponential of a linear form minus exponential edge forms.
  let E := TodaState (n + 1) × TodaState n
  let Px (j : Fin (n + 2)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
  let Py (i : Fin (n + 1)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let L : E →L[ℝ] ℝ := θ • ((∑ j, Px j) - (∑ i, Py i))
  let M : Fin (n + 1) ⊕ Fin (n + 1) → E →L[ℝ] ℝ :=
    Sum.elim (fun i => Py i - Px i.castSucc) (fun i => Px i.succ - Py i)
  let a : Fin (n + 1) → ℝ := fun i => Real.exp (y i - x i.castSucc)
  let b : Fin (n + 1) → ℝ := fun i => Real.exp (x i.succ - y i)
  let l : Fin (n + 2) → ℝ := Fin.snoc a 0
  let r : Fin (n + 2) → ℝ := Fin.cons 0 b
  let Q : E → ℝ := fun p => Real.exp (L p - ∑ k, Real.exp (M k p))
  have hQ : Q = q := by
    funext p
    dsimp only [Q, L, M, Px, Py, q]
    simp only [smul_apply, smul_eq_mul, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib]
    rfl
  have hL (v : E) : L v = θ * ((∑ j, v.1 j) - (∑ i, v.2 i)) := by
    simp only [L, Px, Py, smul_apply, smul_eq_mul, sub_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  have hm (v : E) : (∑ k, Real.exp (M k (x, y)) * M k v) =
      (∑ i, a i * (v.2 i - v.1 i.castSucc)) +
        (∑ i, b i * (v.1 i.succ - v.2 i)) := by
    simp only [M, Px, Py, a, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  have hm2 (v : E) : (∑ k, Real.exp (M k (x, y)) * (M k v) ^ 2) =
      (∑ i, a i * (v.2 i - v.1 i.castSucc) ^ 2) +
        (∑ i, b i * (v.1 i.succ - v.2 i) ^ 2) := by
    simp only [M, Px, Py, a, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  have hess (v : E) : fderiv ℝ (fun p => fderiv ℝ q p v) (x, y) v =
      q (x, y) * ((L v - ∑ k, Real.exp (M k (x, y)) * M k v) ^ 2 -
        ∑ k, Real.exp (M k (x, y)) * (M k v) ^ 2) := by
    have h := PathLaws.exp_affine_sub_sum_exp_hessian L M 0 (fun _ => 0) (x, y) v
    simp only [add_zero] at h
    change fderiv ℝ (fun p => fderiv ℝ Q p v) (x, y) v =
      Q (x, y) * ((L v - ∑ k, Real.exp (M k (x, y)) * M k v) ^ 2 -
        ∑ k, Real.exp (M k (x, y)) * (M k v) ^ 2) at h
    rw [hQ] at h
    exact h
  -- The two log Hessians have the same total trace; their squared gradients telescope.
  have hx (j : Fin (n + 2)) :
      fderiv ℝ (fun p => fderiv ℝ q p (Pi.single j 1, 0)) (x, y) (Pi.single j 1, 0) =
        q (x, y) * ((θ + l j - r j) ^ 2 - l j - r j) := by
    rw [hess, hL, hm, hm2]
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single', sub_zero,
      zero_sub, mul_neg, Finset.sum_neg_distrib, neg_sq, hsingle_sq, hcast, hsucc, mul_one]
    dsimp only [l, r]
    ring
  have hy (i : Fin (n + 1)) :
      fderiv ℝ (fun p => fderiv ℝ q p (0, Pi.single i 1)) (x, y) (0, Pi.single i 1) =
        q (x, y) * ((-θ + b i - a i) ^ 2 - a i - b i) := by
    rw [hess, hL, hm, hm2]
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single', sub_zero,
      zero_sub, mul_neg, Finset.sum_neg_distrib, neg_sq, hsingle_sq, hdiag]
    ring
  have hl : (∑ j, l j) = ∑ i, a i := by
    dsimp only [l]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
  have hr : (∑ j, r j) = ∑ i, b i := by
    dsimp only [r]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
  have hsq := toda_link_exponential_square_identity n θ x y
  change (∑ j, (θ + l j - r j) ^ 2) - (∑ i, (-θ + b i - a i) ^ 2) =
    θ ^ 2 + 2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) -
      2 * (∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)) at hsq
  simp_rw [hx, hy]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib]
  rw [hl, hr]
  have hmult := congrArg (fun z : ℝ => q (x, y) * z) hsq
  linarith only [hmult]

/-- O'Connell, equation `i1`: the differential Toda operators acting in the
two row variables agree on the exponential link, after subtracting the drift square. -/
theorem toda_link_pointwise_intertwining (n : ℕ) (θ : ℝ)
    (x : TodaState (n + 1)) (y : TodaState n) :
    let q : TodaState (n + 1) → TodaState n → ℝ := fun z w =>
      Real.exp (θ * ((∑ j, z j) - (∑ i, w i)) -
        ∑ i : Fin (n + 1), (Real.exp (w i - z i.castSucc) + Real.exp (z i.succ - w i)))
    (∑ j : Fin (n + 2), fderiv ℝ
      (fun z => fderiv ℝ (fun w => q w y) z (Pi.single j 1)) x (Pi.single j 1)) -
        (2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) + θ ^ 2) * q x y =
      (∑ i : Fin (n + 1), fderiv ℝ
        (fun z => fderiv ℝ (fun w => q x w) z (Pi.single i 1)) y (Pi.single i 1)) -
          2 * (∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)) * q x y := by
  intro q
  have hq : ContDiff ℝ ∞ (Function.uncurry q) := by
    dsimp only [Function.uncurry, q]
    fun_prop
  have hx (j : Fin (n + 2)) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z (Pi.single j 1)) x (Pi.single j 1) =
        fderiv ℝ (fun p => fderiv ℝ (Function.uncurry q) p (Pi.single j 1, 0))
          (x, y) (Pi.single j 1, 0) := by
    have h := PathLaws.hessian_affine_pullback (Function.uncurry q) hq
      (ContinuousLinearMap.inl ℝ _ _) (0, y) x (Pi.single j 1)
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add,
      Function.uncurry] using h
  have hy (i : Fin (n + 1)) :
      fderiv ℝ (fun z => fderiv ℝ (fun w => q x w) z (Pi.single i 1)) y (Pi.single i 1) =
        fderiv ℝ (fun p => fderiv ℝ (Function.uncurry q) p (0, Pi.single i 1))
          (x, y) (0, Pi.single i 1) := by
    have h := PathLaws.hessian_affine_pullback (Function.uncurry q) hq
      (ContinuousLinearMap.inr ℝ _ _) (x, 0) y (Pi.single i 1)
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
      Function.uncurry] using h
  simp_rw [hx, hy]
  exact toda_link_pointwise_intertwining_prod n θ x y

/-- O'Connell, equation `i1`: integrate the pointwise link identity against
a smooth compactly supported test and move its second derivatives by parts.
Both operator integrands carry integrability certificates. -/
theorem toda_link_integral_identity (n : ℕ) (θ : ℝ) (x : TodaState (n + 1))
    (f : TodaState n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let q : TodaState (n + 1) → TodaState n → ℝ := fun z w =>
      Real.exp (θ * ((∑ j, z j) - (∑ i, w i)) -
        ∑ i : Fin (n + 1), (Real.exp (w i - z i.castSucc) + Real.exp (z i.succ - w i)))
    let A : TodaState n → ℝ := fun y =>
      (∑ j : Fin (n + 2), fderiv ℝ
        (fun z => fderiv ℝ (fun w => q w y) z (Pi.single j 1)) x (Pi.single j 1)) -
          (2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) + θ ^ 2) * q x y
    let B : TodaState n → ℝ := fun y =>
      (∑ i : Fin (n + 1), fderiv ℝ
        (fun z => fderiv ℝ f z (Pi.single i 1)) y (Pi.single i 1)) -
          2 * (∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)) * f y
    Integrable (fun y => A y * f y) ∧ Integrable (fun y => q x y * B y) ∧
      (∫ y, A y * f y) = ∫ y, q x y * B y := by
  intro q A B
  have hqx : ContDiff ℝ ∞ (q x) := by
    dsimp only [q]
    fun_prop
  let V : TodaState n → ℝ := fun y => 2 * ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
  have hV : Continuous V := by dsimp only [V]; fun_prop
  let R : TodaState n → ℝ := fun y =>
    (∑ i : Fin (n + 1), fderiv ℝ
      (fun z => fderiv ℝ (q x) z (Pi.single i 1)) y (Pi.single i 1)) - V y * q x y
  -- First use the pointwise differential identity, with the drift square retained.
  have hpoint : A = R := funext fun y => toda_link_pointwise_intertwining n θ x y
  have hB : B = fun y => (∑ i : Fin (n + 1), fderiv ℝ
      (fun z => fderiv ℝ f z (Pi.single i 1)) y (Pi.single i 1)) - V y * f y := rfl
  have hparts (i : Fin (n + 1)) :=
    PathLaws.integral_hessian_mul_eq_of_hasCompactSupport volume (q x) f hqx hf hfc (Pi.single i 1)
  have hleft := integrable_finsetSum Finset.univ (fun i _ => (hparts i).1)
  have hright := integrable_finsetSum Finset.univ (fun i _ => (hparts i).2.1)
  have hpot : Integrable (fun y => (V y * q x y) * f y) :=
    ((hV.mul hqx.continuous).mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hpot' : Integrable (fun y => q x y * (V y * f y)) :=
    hpot.congr (ae_of_all _ fun y => by ring)
  rw [hpoint, hB]
  refine ⟨?_, ?_, ?_⟩
  · apply (hleft.sub hpot).congr
    exact ae_of_all _ fun y => by simp only [Pi.sub_apply, R, sub_mul, Finset.sum_mul]
  · apply (hright.sub hpot').congr
    exact ae_of_all _ fun y => by simp only [Pi.sub_apply, mul_sub, Finset.mul_sum]
  -- Apply integration by parts twice in each coordinate; compact support removes boundary terms.
  · simp only [R, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
    rw [integral_sub hleft hpot, integral_sub hright hpot',
      integral_finsetSum _ (fun i _ => (hparts i).1),
      integral_finsetSum _ (fun i _ => (hparts i).2.1)]
    have hs : (∑ i : Fin (n + 1), ∫ y,
        fderiv ℝ (fun z => fderiv ℝ (q x) z (Pi.single i 1)) y (Pi.single i 1) * f y) =
        ∑ i : Fin (n + 1), ∫ y, q x y *
          fderiv ℝ (fun z => fderiv ℝ f z (Pi.single i 1)) y (Pi.single i 1) :=
      Finset.sum_congr rfl fun i _ => (hparts i).2.2
    rw [hs]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- O'Connell, equation `i1`: on smooth compactly supported lower-row tests,
the differential Toda operator intertwines with the actual link integral.
The link integrals on both sides are integrable, and the forward-row integral
is smooth. -/
theorem toda_link_operator_intertwining (n : ℕ) (θ : ℝ)
    (f : TodaState n → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let q : TodaState (n + 1) → TodaState n → ℝ := fun z w =>
      Real.exp (θ * ((∑ j, z j) - (∑ i, w i)) -
        ∑ i : Fin (n + 1), (Real.exp (w i - z i.castSucc) + Real.exp (z i.succ - w i)))
    let Hf : TodaState n → ℝ := fun y =>
      (∑ i : Fin (n + 1), fderiv ℝ
        (fun z => fderiv ℝ f z (Pi.single i 1)) y (Pi.single i 1)) -
          2 * (∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)) * f y
    (∀ x, Integrable (fun y => q x y * f y)) ∧
      (∀ x, Integrable (fun y => q x y * Hf y)) ∧
      ContDiff ℝ ∞ (fun x => ∫ y, q x y * f y) ∧
      ∀ x, (∑ j : Fin (n + 2), fderiv ℝ
        (fun z => fderiv ℝ (fun w => ∫ y, q w y * f y) z (Pi.single j 1)) x (Pi.single j 1)) -
          (2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) + θ ^ 2) *
            (∫ y, q x y * f y) = ∫ y, q x y * Hf y := by
  intro q Hf
  let F : TodaState (n + 1) → TodaState n → ℝ := fun x y => q x y * f y
  let G : TodaState (n + 1) → ℝ := fun x => ∫ y, F x y
  have hq : ContDiff ℝ ∞ (Function.uncurry q) := by dsimp only [q, Function.uncurry]; fun_prop
  have hc : ContDiff ℝ ∞ (Function.uncurry F) :=
    hq.mul (hf.comp contDiff_snd)
  -- A compact upper-row neighborhood times the fixed test support bounds every derivative.
  obtain ⟨hi, hb⟩ := MeasureTheory.compact_family_derivatives_locally_dominated volume F hc
    (tsupport f) hfc (fun x y hy => by
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
  have hG : ContDiff ℝ ∞ G := MeasureTheory.contDiff_integral_of_locally_dominated volume F hc hi hb
  obtain ⟨hdi, hd⟩ := MeasureTheory.iteratedFDeriv_integral_of_locally_dominated volume F hc hi hb
  have hqx (y) : ContDiff ℝ ∞ (fun x => q x y) := hq.comp (contDiff_id.prodMk contDiff_const)
  have htwo (x) (v : TodaState (n + 1)) :
      Integrable (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z v) x v * f y) ∧
        fderiv ℝ (fun z => fderiv ℝ G z v) x v =
          ∫ y, fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z v) x v * f y := by
    have heval := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 => TodaState (n + 1)) ℝ (fun _ => v)).integrable_comp (hdi 2 x)
    have hmul (y) : iteratedFDeriv ℝ 2 (fun z => F z y) x (fun _ => v) =
        fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z v) x v * f y := by
      have heq : (fun z => F z y) = fun z => f y • q z y := by
        funext z
        exact mul_comm _ _
      rw [heq, iteratedFDeriv_const_smul_apply' ((hqx y).contDiffAt.of_le (by norm_num))]
      simp only [smul_apply, smul_eq_mul]
      rw [PathLaws.diagonal_hessian_eq_iteratedFDeriv _ (hqx y)]
      exact mul_comm _ _
    have heval' : Integrable
        (fun y => fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z v) x v * f y) :=
      heval.congr (ae_of_all _ hmul)
    refine ⟨heval', ?_⟩
    have h := congrArg (fun A => A (fun _ : Fin 2 => v)) (hd 2 x)
    rw [ContinuousMultilinearMap.integral_apply (hdi 2 x)] at h
    rw [PathLaws.diagonal_hessian_eq_iteratedFDeriv _ hG] at h
    exact h.trans (integral_congr_ae (ae_of_all _ hmul))
  refine ⟨hi, fun x => (toda_link_integral_identity n θ x f hf hfc).2.1, hG, ?_⟩
  intro x
  let C : ℝ := 2 * (∑ i : Fin (n + 1), Real.exp (x i.succ - x i.castSucc)) + θ ^ 2
  have hj (j : Fin (n + 2)) := htwo x (Pi.single j 1)
  have hs := integrable_finsetSum Finset.univ (fun j _ => (hj j).1)
  have hconst : Integrable (fun y => C * F x y) := (hi x).const_mul C
  -- Move the forward-row operator under the integral, then apply the checked integral identity.
  calc
    _ = (∑ j : Fin (n + 2), ∫ y,
        fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z (Pi.single j 1)) x (Pi.single j 1) * f y) -
          C * (∫ y, F x y) := by
      change (∑ j : Fin (n + 2),
        fderiv ℝ (fun z => fderiv ℝ G z (Pi.single j 1)) x (Pi.single j 1)) - C * G x = _
      simp_rw [(hj _).2]
      rfl
    _ = ∫ y, (∑ j : Fin (n + 2),
        fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z (Pi.single j 1)) x (Pi.single j 1) * f y) -
          C * F x y := by
      rw [integral_sub hs hconst, integral_finsetSum _ (fun j _ => (hj j).1), integral_const_mul]
    _ = _ := by
      have h : (∫ y, ((∑ j : Fin (n + 2),
          fderiv ℝ (fun z => fderiv ℝ (fun w => q w y) z (Pi.single j 1)) x (Pi.single j 1)) -
            C * q x y) * f y) = ∫ y, q x y * Hf y :=
        (toda_link_integral_identity n θ x f hf hfc).2.2
      refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h
      dsimp only [F, C]
      rw [sub_mul, Finset.sum_mul]
      ring

end PathLaws.Polymer.OCY

end
