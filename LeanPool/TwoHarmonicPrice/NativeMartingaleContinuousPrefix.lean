/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeMartingaleCountableMax
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # A continuous version with respect to the original filtration -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TopologicalSpace
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

omit [IsFiniteMeasure P] in
private theorem l2_dist_sq {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂P := by
  rw [dist_eq_norm]
  let z := hf.toLp f - hg.toLp g
  have id : ‖z‖ ^ 2 = ∫ ω, (z ω) ^ 2 ∂P := by
    simpa only [L2.inner_def, Real.inner_apply, pow_two] using
      (real_inner_self_eq_norm_sq z).symm
  refine id.trans (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with ω
    h₁ h₂ h₃
  rw [h₁]
  change ((hf.toLp f) ω - (hg.toLp g) ω) ^ 2 = _
  rw [h₂, h₃]

private def stepRadius (n : ℕ) : ℝ≥0 :=
  (1 / 2 : ℝ≥0) ^ n

private theorem stepRadius_pos (n : ℕ) : 0 < stepRadius n :=
  pow_pos (by norm_num) n

omit [IsFiniteMeasure P] in
private theorem choose_terminal_subsequence {J : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (h2 : ∀ n, MemLp (J n T) 2 P) (hc : CauchySeq (fun n => (h2 n).toLp (J n T))) :
    ∃ w : ℕ → ℕ,
      StrictMono w ∧
        ∀ n, (∫ ω, (J (w n) T ω - J (w (n + 1)) T ω) ^ 2 ∂P) ≤ ((stepRadius n : ℝ) ^ 2) ^ 2 := by
  have choice (n : ℕ) :=
    Metric.cauchySeq_iff.mp hc ((stepRadius n : ℝ) ^ 2) (sq_pos_of_pos (stepRadius_pos n))
  choose N hN using choice
  let w : ℕ → ℕ := Nat.rec (N 0) (fun n prev => max (N (n + 1)) (prev + 1))
  have n_w (n : ℕ) : N n ≤ w n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have wm : StrictMono w :=
    strictMono_nat_of_lt_succ
      (fun n => lt_of_lt_of_le (Nat.lt_succ_self (w n)) (le_max_right _ _))
  refine ⟨w, wm, fun n => ?_⟩
  rw [← l2_dist_sq (h2 (w n)) (h2 (w (n + 1)))]
  exact
    (sq_le_sq₀ dist_nonneg (sq_nonneg _)).mpr
      (hN n (w n) (n_w n) (w (n + 1)) ((n_w n).trans (wm.monotone (Nat.le_succ n)))).le

private theorem native_continuous_prefix_via_max {J : ℕ → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ n, Martingale (J n) F P) (h2 : ∀ n t, MemLp (J n t) 2 P) (T : ℝ≥0) (v : Lp ℝ 2 P)
    (hlim :
      ∀ t,
        Tendsto (fun n => (h2 n t).toLp (J n t)) atTop
          (𝓝 (condExpL2 ℝ ℝ (F.le (min t T)) v : Lp ℝ 2 P)))
    (hstopped : ∀ n t, J n (min t T) = J n t)
    (hcontinuous : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => J n t ω)) :
    ∃ (I : ℝ≥0 → Ω → ℝ) (w : ℕ → ℕ),
      StrictMono w ∧
        Martingale I F P ∧
          (∀ t, I t =ᵐ[P] nativeMartingaleL2Prefix F v T t) ∧
            (∀ᵐ ω ∂P,
              Continuous (fun t => I t ω) ∧
                ∀ t, Tendsto (fun n => J (w n) t ω) atTop (𝓝 (I t ω))) := by
  let K := Icc (0 : ℝ≥0) T
  let : Nonempty K := ⟨⟨0, le_rfl, bot_le⟩⟩
  let d (k : ℕ) : ℝ≥0 := (denseSeq K k).val
  obtain ⟨w, wm, energy⟩ := choose_terminal_subsequence (fun n => h2 n T) (hlim T).cauchySeq
  let Jd n := J (w n) - J (w (n + 1))
  let B n := {ω | ∃ k, (stepRadius n : ℝ) < ‖Jd n (d k) ω‖}
  let I (t : ℝ≥0) (ω : Ω) := limsup (fun n => J (w n) t ω) atTop
  have IJ : StronglyAdapted F I := by
    intro t
    exact
      (Measurable.limsup
          (fun n => (hJ (w n)).stronglyMeasurable t |>.measurable)).stronglyMeasurable
  have B_le (n : ℕ) : P (B n) ≤ (stepRadius n : ℝ≥0∞) ^ 2 := by
    have d_mart : Martingale (Jd n) F P := (hJ _).sub (hJ _)
    have d_L2 (t : ℝ≥0) : MemLp (Jd n t) 2 P := (h2 _ _).sub (h2 _ _)
    have e :=
      native_martingale_countable_square_weak_max d_mart d_L2 T d
        (fun k => (denseSeq K k).property.2) (stepRadius n)
    have E : (∫ ω, (Jd n T ω) ^ 2 ∂P) ≤ ((stepRadius n : ℝ) ^ 2) ^ 2 := energy n
    have p0 : (stepRadius n : ℝ≥0∞) ^ 2 ≠ 0 :=
      pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (stepRadius_pos n).ne')
    have ptop : (stepRadius n : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    apply (ENNReal.mul_le_mul_iff_left p0 ptop).mp
    rw [mul_comm (P (B n))]
    refine e.trans ((ENNReal.ofReal_le_ofReal E).trans ?_)
    rw [ENNReal.ofReal_pow (sq_nonneg _) 2, ENNReal.ofReal_pow (stepRadius n).coe_nonneg 2,
      ENNReal.ofReal_coe_nnreal]
    exact le_of_eq (pow_two _)
  have sum_finite : (∑' n, P (B n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum B_le)
    have base (n : ℕ) : (stepRadius n : ℝ≥0∞) ^ 2 = ↑(((1 / 2 : ℝ≥0) ^ 2) ^ n) := by
      rw [stepRadius, ← ENNReal.coe_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
    simp_rw [base]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_geometric (by norm_num))
  have converges :
    ∀ᵐ ω ∂P,
      Continuous (fun t => I t ω) ∧ ∀ t, Tendsto (fun n => J (w n) t ω) atTop (𝓝 (I t ω)) := by
    filter_upwards [hcontinuous, ae_eventually_notMem sum_finite] with ω hc hB
    obtain ⟨N, hN⟩ := eventually_atTop.mp hB
    let g (n : ℕ) : C(K, ℝ) :=
      ⟨fun t => J (w n) t.val ω, (hc (w n)).comp continuous_subtype_val⟩
    have norms (n : ℕ) (hn : N ≤ n) : dist (g n) (g (n + 1)) ≤ (stepRadius n : ℝ) := by
      rw [dist_eq_norm]
      apply (ContinuousMap.norm_le _ (stepRadius n).coe_nonneg).mpr
      intro t
      by_contra! h
      have bad : IsOpen {r : K | (stepRadius n : ℝ) < ‖(g n - g (n + 1)) r‖} :=
        isOpen_lt continuous_const ((g n - g (n + 1)).continuous.norm)
      obtain ⟨k, hk⟩ := (denseRange_denseSeq K).exists_mem_open bad ⟨t, h⟩
      exact hN n hn ⟨k, hk⟩
    have subC : CauchySeq (fun n => g (n + N)) := by
      apply cauchySeq_of_dist_le_of_summable (fun n => (stepRadius (n + N) : ℝ))
      · intro n
        have eq : n.succ + N = n + N + 1 := by omega
        rw [eq]
        exact norms (n + N) (Nat.le_add_left _ _)
      · have sum : Summable (fun n : ℕ => (stepRadius n : ℝ)) := by
          simp only [stepRadius, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
            NNReal.coe_ofNat]
          exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (summable_nat_add_iff N).mpr sum
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete subC
    have full : Tendsto g atTop (𝓝 G) := (tendsto_add_atTop_iff_nat N).mp hG
    let clamp (t : ℝ≥0) : K := ⟨min t T, bot_le, min_le_right _ _⟩
    have ct : Continuous clamp :=
      (continuous_id.min continuous_const).subtype_mk fun _ => ⟨bot_le, min_le_right _ _⟩
    have value (t : ℝ≥0) : Tendsto (fun n => J (w n) t ω) atTop (𝓝 (G (clamp t))) := by
      have ev := ((continuous_eval_const (clamp t)).tendsto G).comp full
      exact ev.congr fun n => congrFun (hstopped (w n) t) ω
    have id (t : ℝ≥0) : I t ω = G (clamp t) := (value t).limsup_eq
    refine ⟨?_, fun t => by rw [id t]; exact value t⟩
    rw [show (fun t => I t ω) = fun t => G (clamp t) by funext t; exact id t]
    exact G.continuous.comp ct
  have read (t : ℝ≥0) : I t =ᵐ[P] nativeMartingaleL2Prefix F v T t := by
    have a := tendstoInMeasure_of_tendsto_Lp ((hlim t).comp wm.tendsto_atTop)
    have b :
      TendstoInMeasure P (fun n => J (w n) t) atTop (nativeMartingaleL2Prefix F v T t) :=
      a.congr (fun n => (h2 (w n) t).coeFn_toLp)
        (native_martingale_L2_prefix_ae_eq_L2 F v T t).symm
    have point : ∀ᵐ ω ∂P, Tendsto (fun n => J (w n) t ω) atTop (𝓝 (I t ω)) :=
      converges.mono fun ω h => h.2 t
    have c :=
      tendstoInMeasure_of_tendsto_ae (fun n => (h2 (w n) t).aestronglyMeasurable) point
    exact tendstoInMeasure_ae_unique c b
  exact
    ⟨I, w, wm,
      (native_martingale_L2_prefix_martingale F v T).congr IJ (fun t => (read t).symm), read,
      converges⟩

variable {ι : Type*} [Fintype ι]

/-- The uniform stochastic integral on a bounded horizon has a continuous
version which is a native martingale for the original filtration. The
version is a pointwise limit of actual truncated uniform sums on one full
measure event for all dates, and each evaluation reads back the native
conditional L² prefix of the exact fixed-window terminal. -/
theorem native_martingale_uniform_continuous_prefix {M : ι → ℝ≥0 → Ω → ℝ}
    {a : ℝ≥0 → Ω → ι → ι → ℝ} (hM : ∀ i, Martingale (M i) F P)
    (hMc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun r => M i r ω))
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ) (hK : 0 ≤ K)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i))
    (Hc : ∀ᵐ ω ∂P, Continuous (fun r => H r ω)) (C : ℝ) (hC : 0 ≤ C)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) :
    let J n := nativeMartingaleTruncatedGrid T H M (n + 1)
    ∃ (I : ℝ≥0 → Ω → ℝ) (v : Lp ℝ 2 P) (w : ℕ → ℕ),
      StrictMono w ∧
        Martingale I F P ∧
          (∀ t, I t =ᵐ[P] nativeMartingaleL2Prefix F v T t) ∧
            I 0 =ᵐ[P] 0 ∧
              I T =ᵐ[P] v ∧
                (∀ᵐ ω ∂P,
                    Continuous (fun t => I t ω) ∧
                      ∀ t, Tendsto (fun n => J (w n) t ω) atTop (𝓝 (I t ω))) ∧
                  (∫ ω, (v ω) ^ 2 ∂P) = ∫ ω, nativeMartingaleEnergy a H T ω ∂P := by
  let J n := nativeMartingaleTruncatedGrid T H M (n + 1)
  obtain ⟨v, h2, hlim, hT, h0, hE⟩ :=
    native_martingale_uniform_L2_prefixes hM hQ am K hK cap T H Hm Hc C hC HC
  have hJ (n : ℕ) : Martingale (J n) F P :=
    native_martingale_truncated_grid_martingale hM H Hm C HC T (n + 1)
  have hc : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => J n t ω) :=
    hMc.mono fun ω c n => native_martingale_truncated_grid_continuous H T (n + 1) ω c
  obtain ⟨I, w, wm, mi, read, cont⟩ :=
    native_continuous_prefix_via_max hJ h2 T v hlim
      (fun n t => native_martingale_truncated_grid_absorbs_horizon T t H M (n + 1)) hc
  exact ⟨I, v, w, wm, mi, read, (read 0).trans h0, (read T).trans hT, cont, hE⟩

end C201.AppendixB.Path
