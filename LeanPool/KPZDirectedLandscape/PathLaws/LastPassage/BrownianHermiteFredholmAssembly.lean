/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianHermiteFredholmGridLimit

/-! # Brownian hermite fredholm assembly -/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace PathLaws

/-- The positive-gap form of `symmetricGaussianTransition` in the half-log clock. -/
noncomputable def symmetricGaussianTransitionClock (d : ℝ) (hd : 0 < d) (x y : ℝ) : ℝ :=
  symmetricGaussianTransition (Real.exp (-d)) x y (by
    have h₀ := Real.exp_pos (-d)
    have h₁ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
    nlinarith)
private theorem symmetricGaussianTransitionClock_congr {d e : ℝ} (h : d = e) (hd : 0 < d) (he : 0 <
  e)
    (x y : ℝ) : symmetricGaussianTransitionClock d hd x y = symmetricGaussianTransitionClock e he x
      y := by
  subst e
  rfl

/-- Continuity of the positive-gap Gaussian from `symmetricGaussianTransition`
and `gaussianPDFReal`. -/
theorem symmetricGaussianTransitionClock_continuous (d : ℝ) (hd : 0 < d) :
    Continuous (fun z : ℝ × ℝ => symmetricGaussianTransitionClock d hd z.1 z.2) := by
  -- Both stationary factors and the nondegenerate transition density are continuous.
  unfold symmetricGaussianTransitionClock symmetricGaussianTransition gaussianPDFReal
  fun_prop

/-- The clock propagator is nonnegative by `symmetricGaussianTransition_apply`. -/
theorem symmetricGaussianTransitionClock_nonneg (d : ℝ) (hd : 0 < d) (x y : ℝ) :
    0 ≤ symmetricGaussianTransitionClock d hd x y := by
  -- In the symmetric representation the normalizing factor and exponential are positive.
  rw [symmetricGaussianTransitionClock, symmetricGaussianTransition_apply _ _ _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))]
  positivity
private theorem bounded_nonnegative_box_convolution (x y : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (G : ℕ → ℝ) (hm : ∀ n, Measurable (F n)) (hfm : Measurable f) (hfi : Integrable f)
    (hf₀ : ∀ z, 0 ≤ f z)
    (hb : ∀ n z, z ∈ fredholmBox n → y ∈ fredholmBox n → 0 ≤ F n z ∧ F n z ≤ f z)
    (hl : ∀ z, Tendsto (fun n => F n z) atTop (nhds (f z)))
    (hrec : ∀ n, x ∈ fredholmBox n → y ∈ fredholmBox n →
      IntegrableOn (F n) (fredholmBox n) ∧ G n = ∫ z in fredholmBox n, F n z) :
    (∀ n, x ∈ fredholmBox n → y ∈ fredholmBox n → 0 ≤ G n ∧ G n ≤ ∫ z, f z) ∧
    Tendsto G atTop (nhds (∫ z, f z)) := by
  classical
  -- Compare each truncated integral with the full positive convolution.
  refine ⟨?_, ?_⟩
  · intro n hx hy
    obtain ⟨hint, heq⟩ := hrec n hx hy
    rw [heq]
    exact ⟨setIntegral_nonneg measurableSet_Icc fun z hz => (hb n z hz hy).1,
      (setIntegral_mono_on hint hfi.integrableOn measurableSet_Icc
        (fun z hz => (hb n z hz hy).2)).trans (setIntegral_le_integral hfi (ae_of_all _ hf₀))⟩
  · -- Each fixed endpoint is eventually inside the box.
    let H (n : ℕ) (z : ℝ) := if y ∈ fredholmBox n then F n z else 0
    have hHm (n : ℕ) : Measurable (H n) := by
      unfold H
      split_ifs
      · exact hm n
      · exact measurable_const
    have hHb (n z) (hz : z ∈ fredholmBox n) : |H n z| ≤ f z := by
      unfold H
      split_ifs with hy
      · rw [abs_of_nonneg (hb n z hz hy).1]
        exact (hb n z hz hy).2
      · exact abs_zero.trans_le (hf₀ z)
    have hHl (z : ℝ) : Tendsto (fun n => H n z) atTop (nhds (f z)) :=
      (hl z).congr' ((eventually_mem_fredholmBox y).mono fun n hy => (ite_eq_left hy).symm)
    apply (tendsto_fredholmBox_integral H f f hHm hfm hfi hHb hHl).2.2.congr'
    filter_upwards [eventually_mem_fredholmBox x, eventually_mem_fredholmBox y] with n hx hy
    simpa only [H, ite_eq_left hy] using (hrec n hx hy).2.symm
private theorem symmetricGaussianTransitionClock_measurable (d : ℝ) (hd : 0 < d) (x y : ℝ) :
    Measurable (symmetricGaussianTransitionClock d hd x) ∧ Measurable
      (symmetricGaussianTransitionClock d hd · y) := by
  -- Fix either coordinate in the continuous two-endpoint kernel.
  have hleft : Continuous (fun z : ℝ => (x, z)) := continuous_const.prodMk continuous_id
  have hright : Continuous (fun z : ℝ => (z, y)) := continuous_id.prodMk continuous_const
  exact ⟨((symmetricGaussianTransitionClock_continuous d hd).comp hleft).measurable,
    ((symmetricGaussianTransitionClock_continuous d hd).comp hright).measurable⟩

/-- Truncated adjacent Gaussian propagators are bounded by the full-gap Gaussian
and converge to the full propagator by `symmetricGaussianTransition_clock_comp`. -/
theorem compact_gaussian_free_limit (k : ℕ) (s : ℕ → ℝ)
    (hs : ∀ i j, i < j → j ≤ k → s i < s j)
    (R : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ)
    (hm : ∀ n h i, Measurable (fun z : ℝ × ℝ => R n h i z.1 z.2))
    (h₀ : ∀ n i (hi : i + 1 ≤ k) x y, x ∈ fredholmBox n → y ∈ fredholmBox n →
      R n 0 i x y = symmetricGaussianTransitionClock (s (i + 1) - s i) (sub_pos.mpr (hs i (i + 1)
        (by omega) hi)) x y)
    (hstep : ∀ n h i (hi : i + h + 2 ≤ k) x y, x ∈ fredholmBox n → y ∈ fredholmBox n →
      let P := symmetricGaussianTransitionClock (s (i + 1) - s i)
        (sub_pos.mpr (hs i (i + 1) (by omega) (by omega))) x
      IntegrableOn (fun z => P z * R n h (i + 1) z y) (fredholmBox n) ∧
      R n (h + 1) i x y = ∫ z in fredholmBox n, P z * R n h (i + 1) z y) :
    ∀ h i (hi : i + h + 1 ≤ k) x y,
      let P := symmetricGaussianTransitionClock (s (i + h + 1) - s i)
        (sub_pos.mpr (hs i (i + h + 1) (by omega) hi)) x y
      (∀ n, x ∈ fredholmBox n → y ∈ fredholmBox n → 0 ≤ R n h i x y ∧ R n h i x y ≤ P) ∧
      Tendsto (fun n => R n h i x y) atTop (nhds P) := by
  -- Split the positive clock gap into its first adjacent jump and the remaining gap.
  intro h
  induction h with
  | zero =>
    intro i hi x y P
    refine ⟨fun n hx hy => ?_, ?_⟩
    · rw [h₀ n i hi x y hx hy]
      exact ⟨symmetricGaussianTransitionClock_nonneg _ _ _ _, le_rfl⟩
    · exact tendsto_const_nhds.congr' ((eventually_mem_fredholmBox x).mp
        ((eventually_mem_fredholmBox y).mono fun n hy hx => (h₀ n i hi x y hx hy).symm))
  | succ h ih =>
    intro i hi x y P
    let d := s (i + 1) - s i
    let e := s ((i + 1) + h + 1) - s (i + 1)
    have hd : 0 < d := sub_pos.mpr (hs _ _ (by omega) (by omega))
    have he : 0 < e := sub_pos.mpr (hs _ _ (by omega) (by omega))
    let G (z : ℝ) := symmetricGaussianTransitionClock d hd x z
    let H (z : ℝ) := symmetricGaussianTransitionClock e he z y
    have hG (z : ℝ) : 0 ≤ G z := symmetricGaussianTransitionClock_nonneg ..
    have hH (z : ℝ) : 0 ≤ H z := symmetricGaussianTransitionClock_nonneg ..
    have hgap : d + e = s (i + (h + 1) + 1) - s i := by
      have hi' : i + 1 + h + 1 = i + (h + 1) + 1 := by omega
      simp only [d, e, hi']
      ring
    obtain ⟨hInt, hcomp⟩ := symmetricGaussianTransition_clock_comp d e x y hd he
    change Integrable (fun z => G z * H z) at hInt
    change (∫ z, G z * H z) = symmetricGaussianTransitionClock (d + e) (add_pos hd he) x y at hcomp
    have hfull : (∫ z, G z * H z) = P := by
      rw [hcomp]
      exact symmetricGaussianTransitionClock_congr hgap (add_pos hd he) (sub_pos.mpr (hs _ _ (by
        omega) hi)) x y
    have hi' : i + 1 + h + 1 ≤ k := by omega
    have htail (z : ℝ) : (∀ n, z ∈ fredholmBox n → y ∈ fredholmBox n →
        0 ≤ R n h (i + 1) z y ∧ R n h (i + 1) z y ≤ H z) ∧
        Tendsto (fun n => R n h (i + 1) z y) atTop (nhds (H z)) :=
      ih (i + 1) hi' z y
    have hGm : Measurable G := (symmetricGaussianTransitionClock_measurable d hd x y).1
    have hHm : Measurable H := (symmetricGaussianTransitionClock_measurable e he x y).2
    let F (n : ℕ) (z : ℝ) := G z * R n h (i + 1) z y
    have hFm (n : ℕ) : Measurable (F n) :=
      hGm.mul ((hm n h (i + 1)).comp (measurable_id.prodMk measurable_const))
    -- Restrict the semigroup integrand to the box and dominate the iterated tail.
    have hle (n z) (hz : z ∈ fredholmBox n) (hy : y ∈ fredholmBox n) :
        0 ≤ F n z ∧ F n z ≤ G z * H z :=
      ⟨mul_nonneg (hG z) ((htail z).1 n hz hy).1,
        mul_le_mul_of_nonneg_left ((htail z).1 n hz hy).2 (hG z)⟩
    have hrec (n : ℕ) (hx : x ∈ fredholmBox n) (hy : y ∈ fredholmBox n) :
        IntegrableOn (F n) (fredholmBox n) ∧ R n (h + 1) i x y = ∫ z in fredholmBox n, F n z :=
      hstep n h i (by omega) x y hx hy
    rw [← hfull]
    exact bounded_nonnegative_box_convolution x y F (fun z => G z * H z) _ hFm
      (hGm.mul hHm) hInt (fun z => mul_nonneg (hG z) (hH z)) hle
      (fun z => (htail z).2.const_mul (G z)) hrec

/-- The positive-gap Gaussian is symmetric by `symmetricGaussianTransition_apply`. -/
theorem symmetricGaussianTransitionClock_symm (d : ℝ) (hd : 0 < d) (x y : ℝ) :
    symmetricGaussianTransitionClock d hd x y = symmetricGaussianTransitionClock d hd y x := by
  -- The symmetric density depends on the squared sum and squared difference.
  simp only [symmetricGaussianTransitionClock, symmetricGaussianTransition_apply _ _ _ (Real.exp_pos
    _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))]
  rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring, add_comm y x]

/-- A common square-integrable envelope for the modes and positive-gap
Gaussians, from `hermiteExtendedFiniteKernel_family_envelope` at rank zero
and `hermiteMode_orthonormal`. -/
theorem hermite_mode_gaussian_envelope {I : Type*} [Finite I]
    (N : ℕ) (d : I → ℝ) :
    ∃ (W : ℝ → ℝ) (C : ℝ), Measurable W ∧ (∀ x, 0 < W x) ∧
      Integrable (fun x => W x ^ 2) ∧ 0 ≤ C ∧
      (∀ m : Fin N, ∀ x, |hermiteMode m x| ≤ W x) ∧
      ∀ i (hd : 0 < d i) x y, symmetricGaussianTransitionClock (d i) hd x y ≤ C * W x * W y := by
  -- Start with the checked envelope of the rank-zero kernel, which is pure propagation.
  obtain ⟨w, C, hwm, hw₀, hwi, hC, hG, _⟩ := hermiteExtendedFiniteKernel_family_envelope 0 d
  let F (x : ℝ) := w x ^ 2 + ∑ m : Fin N, hermiteMode m x ^ 2
  let W (x : ℝ) := Real.sqrt (F x)
  have hF (x : ℝ) : 0 < F x := by
    dsimp [F]
    exact add_pos_of_pos_of_nonneg (pow_pos (hw₀ x) _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW (x : ℝ) : 0 < W x := Real.sqrt_pos.mpr (hF x)
  have hsq (x : ℝ) : W x ^ 2 = F x := Real.sq_sqrt (hF x).le
  have hwW (x : ℝ) : w x ≤ W x := by
    apply (sq_le_sq₀ (hw₀ x).le (hW x).le).mp
    rw [hsq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Adding the squared modes preserves integrability and bounds every mode.
  refine ⟨W, C, ?_, hW, ?_, hC, ?_, ?_⟩
  · have hm (m : Fin N) : Measurable (hermiteMode m) := by
      unfold hermiteMode gaussianPDFReal
      fun_prop
    exact Real.continuous_sqrt.measurable.comp
      ((hwm.pow_const 2).add (Finset.measurable_sum _ fun m _ => (hm m).pow_const 2))
  · simp_rw [hsq]
    exact hwi.add (integrable_finsetSum _ fun m _ => by
      simpa only [pow_two] using (hermiteMode_orthonormal m m).1)
  · intro m x
    apply (sq_le_sq₀ (abs_nonneg _) (hW x).le).mp
    rw [sq_abs, hsq]
    exact (Finset.single_le_sum (fun j : Fin N => fun _ => sq_nonneg (hermiteMode j x))
      (Finset.mem_univ m)).trans (le_add_of_nonneg_left (sq_nonneg _))
  · intro i hd x y
    have h := hG i x y
    rw [hermiteExtendedFiniteKernel_pos 0 _ _ _ hd] at h
    simp only [hermiteOccupied, Finset.range_zero, Finset.sum_empty, zero_sub, abs_neg] at h
    change |symmetricGaussianTransitionClock (d i) hd x y| ≤ C * w x * w y at h
    rw [abs_of_nonneg (symmetricGaussianTransitionClock_nonneg ..)] at h
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hwW x) hC)
      (hwW y) (hw₀ y).le (mul_nonneg hC (hW x).le))

/-- A weighted Gaussian mode contraction retains the integrable square envelope
and converges through box exhaustion, by `tendsto_integral_of_dominated_convergence`. -/
theorem compact_mode_convolution_limit
    (P : ℝ → ℝ → ℝ) (hP : ∀ x, Measurable (P x))
    (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (hWi : Integrable (fun x => W x ^ 2))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hPbound : ∀ x y, |P x y| ≤ C * W x * W y)
    (q : ℝ → ℝ) (hq : Measurable q) (hq₀ : ∀ x, 0 ≤ q x) (hq₁ : ∀ x, q x ≤ 1)
    (F : ℕ → ℝ → ℝ) (f G : ℝ → ℝ) (Gn : ℕ → ℝ → ℝ)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hFb : ∀ n x, x ∈ fredholmBox n → |F n x| ≤ D * W x)
    (hFl : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x)))
    (hGn : ∀ n x, x ∈ fredholmBox n → Gn n x = ∫ z in fredholmBox n, P x z * q z * F n z)
    (hG : ∀ x, G x = ∫ z, P x z * q z * f z) :
    (∀ x, Integrable (fun z => P x z * q z * f z)) ∧
    (∀ n x, IntegrableOn (fun z => P x z * q z * F n z) (fredholmBox n)) ∧
    (∀ n x, x ∈ fredholmBox n → |Gn n x| ≤ (C * D * ∫ z, W z ^ 2) * W x) ∧
    ∀ x, Tendsto (fun n => Gn n x) atTop (nhds (G x)) := by
  -- Specialize the signed convolution bound to an interval-valued multiplier.
  simpa only [mul_one] using compact_signed_mode_convolution_limit P hP W hW hWi C D 1 hC hD
    zero_le_one hPbound q hq (fun x => by rw [abs_of_nonneg (hq₀ x)]; exact hq₁ x)
    F f G Gn hF hf hFb hFl hGn hG

private theorem exists_uniform_compact_bound {X I : Type*} [TopologicalSpace X] [Finite I]
    {S : Set X} (hS : IsCompact S) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ S → |f i x| ≤ C := by
  let _ := Fintype.ofFinite I
  -- Sum the nonnegative bounds over the finite index.
  choose C hC using fun i => hS.exists_bound_of_continuousOn (hf i).continuousOn
  refine ⟨∑ i, max 0 (C i), Finset.sum_nonneg fun _ _ => le_max_left _ _, ?_⟩
  intro i x hx
  exact ((hC i x hx).trans (le_max_right 0 (C i))).trans
    (Finset.single_le_sum (fun j _ => le_max_left 0 (C j)) (Finset.mem_univ i))

/-- On a closed real interval, projection allows
`compact_propagation_fredholm_expansion` to use the interval cells and
Lebesgue measure restricted to the box. -/
theorem compact_real_hermite_fredholm_expansion (N k n : ℕ)
    (P : ℕ → ℝ → ℝ → ℝ) (U V : Fin N → ℝ → ℝ) (q : ℕ → ℝ → ℝ)
    (hP : ∀ i, Continuous (fun z : ℝ × ℝ => P i z.1 z.2)) (hP₀ : ∀ i ≥ k, P i = 0)
    (hU : ∀ i, Continuous (U i)) (hV : ∀ i, Continuous (V i)) (hq : ∀ i, Measurable (q i))
    (L : ℝ) (hqL : ∀ i x, |q i x| ≤ L) :
    let S := fredholmBox n
    let ν : Measure (Fin (k + 1) × ℝ) := Measure.count.prod (volume.restrict S)
    let w (b : Bool) (i : ℕ) (x : ℝ) := if b then q i x else 1
    ∃ (R : ℕ → ℕ → ℝ → ℝ → ℝ) (A : ℕ → ℕ → ℝ → Fin N → ℝ)
      (B : Bool → ℕ → ℝ → Fin N → ℝ),
      (∀ i x y, x ∈ S → y ∈ S → R 0 i x y = P i x y) ∧
      (∀ i x m, x ∈ S → A 0 i x m = V m x) ∧ (∀ b x m, x ∈ S → B b 0 x m = U m x) ∧
      (∀ h i x y, x ∈ S → y ∈ S → IntegrableOn (fun z => P i x z * R h (i + 1) z y) S ∧
        R (h + 1) i x y = ∫ z in S, P i x z * R h (i + 1) z y) ∧
      (∀ h i x m, x ∈ S → IntegrableOn (fun z => P i x z * A h (i + 1) z m) S ∧
        A (h + 1) i x m = ∫ z in S, P i x z * A h (i + 1) z m) ∧
      (∀ b j, j < k → ∀ x m, x ∈ S → IntegrableOn (fun z => P j z x * w b j z * B b j z m) S ∧
        B b (j + 1) x m = ∫ z in S, P j z x * w b j z * B b j z m) ∧
      (∀ h i, Measurable (fun z : ℝ × ℝ => R h i z.1 z.2)) ∧
      (∀ h i m, Measurable (fun x => A h i x m)) ∧ (∀ b i m, Measurable (fun x => B b i x m)) ∧
      let E b (i j : Fin N) x := B b k x i * w b k x * V j x
      let M (b : Bool) : Matrix (Fin N) (Fin N) ℝ := fun i j => ∫ x in S, E b i j x
      let K (x y : Fin (k + 1) × ℝ) :=
        ((∑ m : Fin N, A (k - x.1.val) x.1.val x.2 m * B false y.1.val y.2 m) -
          if x.1 < y.1 then R (y.1.val - x.1.val - 1) x.1.val x.2 y.2 else 0) *
            (1 - q y.1.val y.2)
      (∀ b i j, IntegrableOn (E b i j) S) ∧
      (∀ m, Integrable (fun x : Fin m → Fin (k + 1) × ℝ =>
        (Matrix.of fun i j => K (x i) (x j)).det) (Measure.pi fun _ => ν)) ∧
      (1 - M false + M true).det = ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → Fin (k + 1) × ℝ, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _
          => ν) := by
  classical
  intro S ν w
  let a := -((n : ℝ) + 1)
  let b := (n : ℝ) + 1
  have hab : a < b := by dsimp [a, b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let c := Set.projIcc a b hab.le
  have hc : ∀ x ∈ S, (c x : ℝ) = x := fun x hx => congrArg Subtype.val (Set.projIcc_of_mem hab.le
    hx)
  have hSm : MeasurableSet S := measurableSet_Icc
  let μ : Measure ℝ := volume.restrict S
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc a b
  have hcin (x : ℝ) : (c x : ℝ) ∈ S := (c x).property
  -- Extend each representative map by projection onto the box.
  obtain ⟨p, r, hp, _, _, hr⟩ := exists_compact_interval_cells a b hab
  obtain ⟨C₀, hC₀, hPb⟩ :=
    exists_uniform_compact_bound (isCompact_Icc.prod isCompact_Icc : IsCompact (S ×ˢ S))
      (fun i : Fin k => fun z => P i.val z.1 z.2) (fun i => hP i.val)
  obtain ⟨C₁, hC₁, hUb⟩ := exists_uniform_compact_bound (isCompact_Icc : IsCompact S) U hU
  obtain ⟨C₂, hC₂, hVb⟩ := exists_uniform_compact_bound (isCompact_Icc : IsCompact S) V hV
  let C := max C₀ (max C₁ C₂)
  have hPbound (i x y) : |P i (c x) (c y)| ≤ C := by
    by_cases hi : i < k
    · exact (hPb ⟨i, hi⟩ ((c x : ℝ), (c y : ℝ)) ⟨hcin x, hcin y⟩).trans (le_max_left _ _)
    · rw [hP₀ i (Nat.le_of_not_gt hi)]
      exact abs_zero.trans_le (hC₀.trans (le_max_left _ _))
  have hcm : Continuous (fun x => (c x : ℝ)) := continuous_subtypeVal.comp continuous_projIcc
  -- Use clamped modes and transitions for the compact theorem.
  obtain ⟨R, A, B, hR₀, hA₀, hB₀, hR, hA, hB, hRm, hAm, hBm, hMi, hFi, _, he⟩ :=
    compact_propagation_fredholm_expansion μ N k (fun m => m + 2)
      (fun m x => p m (c x)) (fun m => (hp m).comp continuous_projIcc.measurable)
      (fun m j => (r m j : ℝ)) (fun x => (c x : ℝ))
      (fun x => continuous_subtypeVal.continuousAt.tendsto.comp (hr (c x)))
      (fun i x y => P i (c x) (c y)) (fun m x => U m (c x)) (fun m x => V m (c x)) q
      (fun i => (hP i).comp ((hcm.comp continuous_fst).prodMk (hcm.comp continuous_snd)))
      (fun m => (hU m).comp hcm) (fun m => (hV m).comp hcm) hq
      (fun i x y => by rw [hc _ (hcin x), hc _ (hcin y)])
      (fun m x => by rw [hc _ (hcin x)]) (fun m x => by rw [hc _ (hcin x)]) L hqL
      C (hC₀.trans (le_max_left _ _)) hPbound
      (fun m x => (hUb m _ (hcin x)).trans (le_max_of_le_right (le_max_left _ _)))
      (fun m x => (hVb m _ (hcin x)).trans (le_max_of_le_right (le_max_right _ _)))
  refine ⟨R, A, B, ?_, ?_, ?_, ?_, ?_, ?_, hRm, hAm, hBm, ?_, hFi, ?_⟩
  · intro i x y hx hy
    simpa only [hc x hx, hc y hy] using congrFun (congrFun (congrFun hR₀ i) x) y
  · intro i x m hx
    simpa only [hc x hx] using hA₀ i x m
  · intro b' x m hx
    simpa only [hc x hx] using hB₀ b' x m
  · intro h i x y hx _
    have hae : ∀ᵐ z ∂μ, P i (c x) (c z) * R h (i + 1) z y = P i x z * R h (i + 1) z y :=
      (ae_restrict_mem hSm).mono fun z hz => by rw [hc x hx, hc z hz]
    exact ⟨(hR h i x y).1.congr hae, (hR h i x y).2.trans (integral_congr_ae hae)⟩
  · intro h i x m hx
    have hae : ∀ᵐ z ∂μ, P i (c x) (c z) * A h (i + 1) z m = P i x z * A h (i + 1) z m :=
      (ae_restrict_mem hSm).mono fun z hz => by rw [hc x hx, hc z hz]
    exact ⟨(hA h i x m).1.congr hae, (hA h i x m).2.trans (integral_congr_ae hae)⟩
  · intro b' j hj x m hx
    have hae : ∀ᵐ z ∂μ, P j (c z) (c x) * w b' j z * B b' j z m = P j z x * w b' j z * B b' j z m :=
      (ae_restrict_mem hSm).mono fun z hz => by rw [hc x hx, hc z hz]
    exact ⟨(hB b' j hj x m).1.congr hae, (hB b' j hj x m).2.trans (integral_congr_ae hae)⟩
  · intro b' i j
    refine (hMi b' i j).congr ((ae_restrict_mem hSm).mono ?_)
    intro x hx
    change B b' k x i * w b' k x * V j (c x) = B b' k x i * w b' k x * V j x
    rw [hc x hx]
  · -- The compact identity uses only values in the box, where the projection is the identity.
    have hM (b' : Bool) :
        (fun i j : Fin N => ∫ x in S, B b' k x i * w b' k x * V j (c x)) =
          (fun i j : Fin N => ∫ x in S, B b' k x i * w b' k x * V j x) := by
      funext i j
      apply integral_congr_ae
      refine (ae_restrict_mem hSm).mono ?_
      intro x hx
      change B b' k x i * w b' k x * V j (c x) = B b' k x i * w b' k x * V j x
      rw [hc x hx]
    change (1 - (show Matrix (Fin N) (Fin N) ℝ from
      fun i j => ∫ x in S, B false k x i * w false k x * V j (c x)) +
      (show Matrix (Fin N) (Fin N) ℝ from
        fun i j => ∫ x in S, B true k x i * w true k x * V j (c x))).det = _ at he
    rw [hM false, hM true] at he
    exact he


/-- The normalized chamber expectation is the terminal overlap with the initial
clock normalization in its rows, by
`brownianChamberEntranceHistoryLaw_symmetric_hermite_multiplier` and
`brownian_hermite_endpoint_clock_factor`. -/
theorem brownianChamberEntranceHistoryLaw_hermite_clock_overlap (N k : ℕ)
    (t : ℕ → ℝ≥0) (ht : 0 < t 0) (hs : StrictMono (fun l : Fin (k + 1) => t l))
    (K : ℝ) (hK : 1 ≤ K)
    (q : Fin (k + 1) → ℝ → ℝ) (hq : ∀ l, Measurable (q l))
    (hqK : ∀ l x, |q l x| ≤ K) :
    let s (i : Fin (k + 1)) := Real.log (t i : ℝ) / 2
    let H := fun Y : Fin (k + 1) → BrownianChamber N =>
      ∏ l : Fin (k + 1), ∏ i : Fin N, q l ((Y l).val i / Real.sqrt (t l : ℝ))
    let u (m : Fin N) := Real.exp ((m.val : ℝ) * (s (Fin.last k) - s 0))
    ∃ B : Fin (k + 1) → Fin N → ℝ → ℝ,
      (∀ m x, B 0 m x = u m * hermiteMode m x) ∧
      (∀ l m, Measurable (B l m)) ∧
      (∀ (l : Fin k) (m : Fin N) (x : ℝ),
        ∃ hd : 0 < s l.succ - s l.castSucc,
          Integrable (fun z => symmetricGaussianTransitionClock (s l.succ - s l.castSucc) hd z x *
            q l.castSucc z * B l.castSucc m z) ∧
          B l.succ m x = ∫ z, symmetricGaussianTransitionClock (s l.succ - s l.castSucc) hd z x *
            q l.castSucc z * B l.castSucc m z) ∧
      (∀ i j : Fin N, Integrable (fun x => B (Fin.last k) i x * q (Fin.last k) x * hermiteMode j x))
        ∧
      Integrable H (brownianChamberEntranceHistoryLaw N t (k + 1)) ∧
      (∫ Y, H Y ∂brownianChamberEntranceHistoryLaw N t (k + 1)) =
        (Matrix.of fun i j : Fin N =>
          ∫ x, B (Fin.last k) i x * q (Fin.last k) x * hermiteMode j x).det := by
  classical
  intro s H u
  obtain ⟨g, hg₀, hgm, hgs, hgI, hHI, hH⟩ :=
    brownianChamberEntranceHistoryLaw_symmetric_hermite_multiplier N k t ht hs K hK q hq hqK
  let B (l : Fin (k + 1)) (m : Fin N) (x : ℝ) := u m * g l m x
  refine ⟨B, fun m x => by simp only [B, hg₀ m], fun l m => (hgm l m).const_mul _, ?_, ?_, hHI, ?_⟩
  · -- Rewrite the actual time ratio as a clock gap and use Gaussian symmetry.
    intro l m x
    have hprev := ht.trans_le (hs.monotone (Fin.zero_le l.castSucc))
    have hnext := hprev.trans (hs Fin.castSucc_lt_succ)
    have hd : 0 < s l.succ - s l.castSucc := sub_pos.mpr
      (div_lt_div_of_pos_right (Real.log_lt_log (NNReal.coe_pos.mpr hprev)
        (NNReal.coe_lt_coe.mpr (hs Fin.castSucc_lt_succ))) (by norm_num))
    have hr := brownian_normalized_correlation_clock hprev hnext
    change Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ) =
      Real.exp (-(s l.succ - s l.castSucc)) at hr
    have hp (z : ℝ) : symmetricGaussianTransition
        (Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) x z
        (brownianClockRatio_sq_lt_one hprev (hs Fin.castSucc_lt_succ)) =
        symmetricGaussianTransitionClock (s l.succ - s l.castSucc) hd z x := by
      rw [symmetricGaussianTransitionClock_symm _ _ z x]
      unfold symmetricGaussianTransitionClock
      have hr' : (⟨_, brownianClockRatio_sq_lt_one hprev (hs Fin.castSucc_lt_succ)⟩ :
          {r : ℝ // r ^ 2 < 1}) =
          ⟨Real.exp (-(s l.succ - s l.castSucc)), by
            have h₀ := Real.exp_pos (-(s l.succ - s l.castSucc))
            have h₁ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
            nlinarith⟩ := Subtype.ext hr
      exact congrArg (fun r : {r : ℝ // r ^ 2 <
          1} => symmetricGaussianTransition r.val x z r.property) hr'
    have he (z : ℝ) : symmetricGaussianTransitionClock (s l.succ - s l.castSucc) hd z x *
        q l.castSucc z * B l.castSucc m z =
        u m * (symmetricGaussianTransition
          (Real.sqrt (t l.castSucc : ℝ) / Real.sqrt (t l.succ : ℝ)) x z
          (brownianClockRatio_sq_lt_one hprev (hs Fin.castSucc_lt_succ)) *
            (g l.castSucc m z * q l.castSucc z)) := by rw [hp]; dsimp only [B]; ring
    -- The constant row normalization passes through each integrable overlap.
    refine ⟨hd, ?_, ?_⟩
    · simpa only [he] using (hgs l m x).1.const_mul (u m)
    · simp_rw [he]
      rw [integral_const_mul, ← (hgs l m x).2]
  · intro i j
    simpa only [B, mul_assoc] using (hgI i j).const_mul (u i)
  · -- Absorb the clock normalization factor into the determinant row by row.
    have hM : (Matrix.of fun i j : Fin N =>
        ∫ x, B (Fin.last k) i x * q (Fin.last k) x * hermiteMode j x) =
        Matrix.diagonal u * (Matrix.of fun i j : Fin N =>
          ∫ x, (g (Fin.last k) i x * q (Fin.last k) x) * hermiteMode j x) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, ← integral_const_mul]
      simp only [B, mul_assoc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, hH]
    rw [brownian_hermite_endpoint_clock_factor N k t ht hs]
    rfl


/-- Iterated weighted mode overlaps converge through box exhaustion by
`compact_mode_convolution_limit`. The common spatial envelope gains one factor
of its squared integral at each step. -/
theorem compact_mode_propagation_limit (k : ℕ)
    (P : ℕ → ℝ → ℝ → ℝ) (hP : ∀ i x, Measurable (P i x))
    (W : ℝ → ℝ) (hW : ∀ x, 0 ≤ W x) (hWi : Integrable (fun x => W x ^ 2))
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hPbound : ∀ i x y, |P i x y| ≤ C * W x * W y)
    (q : ℕ → ℝ → ℝ) (hq : ∀ i, Measurable (q i))
    (hq₀ : ∀ i x, 0 ≤ q i x) (hq₁ : ∀ i x, q i x ≤ 1)
    (Fn : ℕ → ℕ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hFn : ∀ n i, Measurable (Fn n i)) (hF : ∀ i, Measurable (F i))
    (h₀ : ∀ n x, x ∈ fredholmBox n → Fn n 0 x = F 0 x)
    (hbound₀ : ∀ x, |F 0 x| ≤ D * W x)
    (hstep : ∀ j < k, ∀ n x, x ∈ fredholmBox n →
      IntegrableOn (fun z => P j x z * q j z * Fn n j z) (fredholmBox n) ∧
      Fn n (j + 1) x = ∫ z in fredholmBox n, P j x z * q j z * Fn n j z)
    (hfull : ∀ j < k, ∀ x, Integrable (fun z => P j x z * q j z * F j z) ∧
      F (j + 1) x = ∫ z, P j x z * q j z * F j z) :
    ∀ j ≤ k,
      (∀ n x, x ∈ fredholmBox n → |Fn n j x| ≤ (C * ∫ z, W z ^ 2) ^ j * D * W x) ∧
      ∀ x, Tendsto (fun n => Fn n j x) atTop (nhds (F j x)) := by
  intro j
  induction j with
  | zero =>
    -- The initial mode agrees on the box, which eventually contains each fixed point.
    intro _
    exact ⟨fun n x hx => by simpa only [h₀ n x hx, pow_zero, one_mul] using hbound₀ x,
      fun x => tendsto_const_nhds.congr' ((eventually_mem_fredholmBox x).mono
        fun n hx => (h₀ n x hx).symm)⟩
  | succ j ih =>
    intro hj
    let J := C * ∫ z, W z ^ 2
    have hJ : 0 ≤ J := mul_nonneg hC (integral_nonneg fun z => sq_nonneg (W z))
    -- Integrate the first mode bound against the adjacent Gaussian envelope.
    obtain ⟨_, _, hb, hl⟩ := compact_mode_convolution_limit (P j) (hP j) W hW hWi C (J ^ j * D)
      hC (mul_nonneg (pow_nonneg hJ _) hD) (hPbound j) (q j) (hq j) (hq₀ j) (hq₁ j)
      (fun n => Fn n j) (F j) (F (j + 1)) (fun n => Fn n (j + 1))
      (fun n => hFn n j) (hF j) (ih (by omega)).1 (ih (by omega)).2
      (fun n x hx => (hstep j (by omega) n x hx).2) (fun x => (hfull j (by omega) x).2)
    refine ⟨fun n x hx => (hb n x hx).trans_eq ?_, hl⟩
    rw [pow_succ]
    dsimp only [J]
    ring

/-- An adjacent positive half-log gap propagates the scalar-normalized mode,
by `integral_symmetricGaussianTransition_hermiteMode_clock`. -/
theorem integral_hermiteMode_clock_factor (d u x : ℝ) (hd : 0 < d) (m : ℕ) :
    Integrable (fun y => symmetricGaussianTransitionClock d hd x y * (Real.exp u * hermiteMode m y))
      ∧
    (∫ y, symmetricGaussianTransitionClock d hd x y * (Real.exp u * hermiteMode m y)) =
      Real.exp (u - (m : ℝ) * d) * hermiteMode m x := by
  -- Pull out the initial scalar and combine it with the adjacent eigenvalue.
  have he := integral_symmetricGaussianTransition_hermiteMode_clock d x hd m
  change Integrable (fun y => symmetricGaussianTransitionClock d hd x y * hermiteMode m y) ∧
    (∫ y, symmetricGaussianTransitionClock d hd x y * hermiteMode m y) =
      Real.exp (-(m : ℝ) * d) * hermiteMode m x at he
  simp_rw [mul_left_comm (symmetricGaussianTransitionClock d hd x _) (Real.exp u)]
  refine ⟨he.1.const_mul _, ?_⟩
  rw [integral_const_mul, he.2, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring


/-- Box Fredholm series converge under a common separable envelope, by
`integral_box_fredholm_coefficient` and `tendsto_fredholm_expansion`. -/
theorem tendsto_box_fredholm_expansion {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n))
    (Kn : ℕ → X → X → ℝ) (K : X → X → ℝ)
    (hKn : ∀ n, Measurable (fun z : X × X => Kn n z.1 z.2))
    (hK : Measurable (fun z : X × X => K z.1 z.2))
    (w : X → ℝ) (hw : ∀ x, 0 < w x) (hwm : Measurable w) (hwi : Integrable (fun x => w x ^ 2) μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n x y, x ∈ S n → y ∈ S n → |Kn n x y| ≤ C * w x * w y)
    (hSn : ∀ x, ∀ᶠ n in atTop, x ∈ S n) (hl : ∀ x y, Tendsto (fun n => Kn n x y) atTop (nhds (K x
      y)))
    (hi : ∀ n m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => Kn n (x i) (x j)).det)
      (Measure.pi fun _ => μ.restrict (S n))) :
    (∀ m, Integrable (fun x : Fin m → X => (Matrix.of fun i j => K (x i) (x j)).det) (Measure.pi fun
      _ => μ)) ∧
    Summable (fun m : ℕ => |(-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ)|) ∧
    Tendsto (fun n => ∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ x : Fin m → X, (Matrix.of fun i j => Kn n (x i) (x j)).det ∂(Measure.pi fun _ => μ.restrict
        (S n)))
      atTop (nhds (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
        ∫ x : Fin m → X, (Matrix.of fun i j => K (x i) (x j)).det ∂(Measure.pi fun _ => μ))) := by
  -- Extend by zero in each endpoint and apply the full-line series bound.
  let L (n : ℕ) (x y : X) := (S n).indicator (fun y => (S n).indicator (fun x => Kn n x y) x) y
  have hm (n : ℕ) : Measurable (fun z : X × X => L n z.1 z.2) := by
    have he : (fun z : X × X => L n z.1 z.2) =
        ((Prod.fst ⁻¹' S n) ∩ (Prod.snd ⁻¹' S n)).indicator (fun z => Kn n z.1 z.2) := by
      funext z
      by_cases h₁ : z.1 ∈ S n <;> by_cases h₂ : z.2 ∈ S n <;> simp [L, h₁, h₂]
    rw [he]
    exact (hKn n).indicator ((measurable_fst (hS n)).inter (measurable_snd (hS n)))
  have hLb (n x y) : |L n x y| ≤ C * w x * w y := by
    by_cases hx : x ∈ S n <;> by_cases hy : y ∈ S n <;> simp [L, hx, hy, hb, mul_nonneg (mul_nonneg
      hC (hw x).le) (hw y).le]
  have hLl (x y) : Tendsto (fun n => L n x y) atTop (nhds (K x y)) :=
    (hl x y).congr' (by filter_upwards [hSn x, hSn y] with n hx hy; simp [L, hx, hy])
  have h := tendsto_fredholm_expansion μ L K hm hK w hw hwm hwi C hC (Eventually.of_forall hLb) hLl
  -- Every extended coefficient is its corresponding compact integral.
  have he (n m) :
      (∫ x : Fin m → X, (Matrix.of fun i j => L n (x i) (x j)).det ∂(Measure.pi fun _ => μ)) =
      ∫ x : Fin m → X, (Matrix.of fun i j => Kn n (x i) (x j)).det ∂(Measure.pi fun _ => μ.restrict
        (S n)) :=
    (integral_box_fredholm_coefficient μ (S n) (hS n) (Kn n) m (hi n m)).2
  exact ⟨h.1, h.2.2.1, by simpa only [he] using h.2.2.2.2⟩

end PathLaws
