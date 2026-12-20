/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import LeanPool.TwoHarmonicPrice.NativeMartingaleGridEnergyBound
public import LeanPool.TwoHarmonicPrice.NativeUniformWindowGridLaw

/-! # Completion of uniform left sums on the actual martingale -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace C201.AppendixB.Path

theorem continuous_closedWindowNNReal (T : ℝ≥0) : Continuous (closedWindowNNReal (T := T)) := by
  have eq : closedWindowNNReal (T := T) = (fun r : Icc (0 : ℝ) (T : ℝ) => r.val.toNNReal) := by
    funext r
    apply Subtype.ext
    exact (Real.coe_toNNReal _ r.property.1).symm
  rw [eq]
  exact continuous_real_toNNReal.comp continuous_subtype_val

/-- Uniform physical reading from zero through T with the endpoint repeated
after the final cell. -/
def nativeMartingaleUniformDate (T : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  closedWindowNNReal (nativeUniformWindowTime T.coe_nonneg n k)

theorem native_martingale_uniform_date_val (T : ℝ≥0) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ((nativeMartingaleUniformDate T n k) : ℝ) = nativeUniformPhysicalDate 0 T n k :=
  native_uniform_window_time_val T.coe_nonneg hn hk

theorem native_martingale_uniform_date_mono (T : ℝ≥0) (n : ℕ) :
    Monotone (nativeMartingaleUniformDate T n) := by
  intro i j hij
  change
    ((nativeUniformWindowTime T.coe_nonneg n i : Icc (0 : ℝ) (T : ℝ)) : ℝ) ≤
      ((nativeUniformWindowTime T.coe_nonneg n j : Icc (0 : ℝ) (T : ℝ)) : ℝ)
  simp only [nativeUniformWindowTime, coe_projIcc, nativeUniformPhysicalDate, zero_add,
    sub_zero]
  have count : ((min i n : ℕ) : ℝ) ≤ ((min j n : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right n hij
  exact
    max_le_max_left _
      (min_le_min_left _
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left count T.coe_nonneg)
          (Nat.cast_nonneg n)))

private theorem martingale_coarse_left_le (T : ℝ≥0) {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (k : ℕ) :
    nativeMartingaleUniformDate T n ((min k (n * q)) / q) ≤
      nativeMartingaleUniformDate T (n * q) k := by
  let z := min k (n * q)
  have zq : z / q ≤ n :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using min_le_right k (n * q))
  have zf : q * (z / q) ≤ z := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self z q
  have emb :
    nativeMartingaleUniformDate T (n * q) (q * (z / q)) =
      nativeMartingaleUniformDate T n (z / q) := by
    apply Subtype.ext
    change
      ((nativeMartingaleUniformDate T (n * q) (q * (z / q))) : ℝ) =
        ((nativeMartingaleUniformDate T n (z / q)) : ℝ)
    rw [native_martingale_uniform_date_val T (Nat.mul_pos hn hq)
        (zf.trans (min_le_right k (n * q))),
      native_martingale_uniform_date_val T hn zq, native_uniform_embedded_date _ _ hn hq]
  rw [← emb]
  exact native_martingale_uniform_date_mono T (n * q) (zf.trans (min_le_left k (n * q)))

variable {Ω ι : Type*} [Fintype ι]

/-- Literal bounded-row uniform left sum on the original martingale. -/
def nativeMartingaleUniformSum (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ) (M : ι → ℝ≥0 → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  nativeUniformWindowSum T.coe_nonneg (fun r => H (closedWindowNNReal r)) (fun x => x)
    (fun r ω i => M i (closedWindowNNReal r) ω) n ω

/-- Both coarse sums remain on the same original increments in the
literal product refinement. -/
private theorem martingale_uniform_pair_energy [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ}
    {a : ℝ≥0 → Ω → ι → ι → ℝ} (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i)) (C : ℝ) (hC : 0 ≤ C)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    (∫ ω,
        (nativeMartingaleUniformSum T H M n ω - nativeMartingaleUniformSum T H M q ω) ^
          2 ∂P) ≤
      (Fintype.card ι : ℝ) ^ 2 * K *
        ∑ k ∈ range (n * q),
          ((T : ℝ) / ((n * q : ℕ) : ℝ)) *
            ∫ ω,
              ∑ i,
                (H (nativeMartingaleUniformDate T n (k / q)) ω i -
                    H (nativeMartingaleUniformDate T q (k / n)) ω i) ^
                  2 ∂P := by
  let N := n * q
  let t := nativeMartingaleUniformDate T N
  let s k := nativeMartingaleUniformDate T n ((min k N) / q)
  let r k := nativeMartingaleUniformDate T q ((min k N) / n)
  let A k i ω := H (s k) ω i - H (r k) ω i
  let d k i := M i (t (k + 1)) - M i (t k)
  have sm (k : ℕ) : s k ≤ t k := martingale_coarse_left_le T hn hq k
  have rm (k : ℕ) : r k ≤ t k := by
    simpa only [r, t, N, Nat.mul_comm n q] using martingale_coarse_left_le T hq hn k
  have ma (k : ℕ) (i : ι) : StronglyMeasurable[F (t k)] (A k i) :=
    ((Hm (s k) i).mono (F.mono (sm k))).sub ((Hm (r k) i).mono (F.mono (rm k)))
  have mb (k : ℕ) (i : ι) (ω : Ω) : ‖A k i ω‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (HC _ _ _) (HC _ _ _))
  have up :=
    native_martingale_density_grid_energy_le hM hQ am K cap t
      (native_martingale_uniform_date_mono T N) A (C + C) (add_nonneg hC hC) ma mb N
  have eq (ω : Ω) :
    nativeMartingaleUniformSum T H M n ω - nativeMartingaleUniformSum T H M q ω =
      nativeAdaptedCurrent A d N ω := by
    unfold nativeMartingaleUniformSum
    have en :=
      native_uniform_window_refinement T.coe_nonneg (fun r => H (closedWindowNNReal r))
        (fun x => x) (fun r ω i => M i (closedWindowNNReal r) ω) hn hq ω
    have eq :=
      native_uniform_window_refinement T.coe_nonneg (fun r => H (closedWindowNNReal r))
        (fun x => x) (fun r ω i => M i (closedWindowNNReal r) ω) hq hn ω
    rw [Nat.mul_comm q n] at eq
    rw [en, eq, nativeAdaptedCurrent, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have h := (mem_range.mp hk).le
    rw [nativeAdaptedCell, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [A, d, s, r, t, N, nativeMartingaleUniformDate, Nat.min_eq_left h, Pi.sub_apply,
      sub_mul]
  simp_rw [eq]
  refine up.trans (le_of_eq ?_)
  congr 1
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  have lag : ((t (k + 1) : ℝ) - (t k : ℝ)) = (T : ℝ) / (N : ℝ) := by
    dsimp only [t]
    rw [native_martingale_uniform_date_val T (Nat.mul_pos hn hq) h,
      native_martingale_uniform_date_val T (Nat.mul_pos hn hq) h.le,
      native_uniform_physical_lag, sub_zero]
  simp only [lag, A, s, r, N, Nat.min_eq_left h.le]

/-- Uniform original left sums converge in L² on every bounded window.
The Brownian grid witness is absent. The finite-grid quadratic error uses
the martingale's own compensated products. -/
theorem native_martingale_uniform_L2_integral [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ} {M : ι → ℝ≥0 → Ω → ℝ}
    {a : ℝ≥0 → Ω → ι → ι → ℝ} (hM : ∀ i, Martingale (M i) F P)
    (hQ :
      ∀ i j,
        Martingale (fun t ω => M i t ω * M j t ω - nativeMartingaleCompensator a i j t ω) F P)
    (am : ∀ i j, Measurable (fun x : ℝ≥0 × Ω => a x.1 x.2 i j)) (K : ℝ)
    (cap : ∀ t ω i j, ‖a t ω i j‖ ≤ K) (T : ℝ≥0) (H : ℝ≥0 → Ω → ι → ℝ)
    (Hm : ∀ r i, StronglyMeasurable[F r] (fun ω => H r ω i))
    (Hc : ∀ᵐ ω ∂P, Continuous (fun r => H r ω)) (C : ℝ) (hC : 0 ≤ C)
    (HC : ∀ r ω i, ‖H r ω i‖ ≤ C) :
    let U n := nativeMartingaleUniformSum T H M (n + 1)
    ∃ hU : ∀ n, MemLp (U n) 2 P,
      ∃! v : Lp ℝ 2 P,
        Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 v) ∧
          Tendsto (fun n => ∫ ω, (U n ω - v ω) ^ 2 ∂P) atTop (𝓝 0) := by
  let U n := nativeMartingaleUniformSum T H M (n + 1)
  let N (p : ℕ × ℕ) := (p.1 + 1) * (p.2 + 1)
  let w (p : ℕ × ℕ) (_ : ℕ) := (T : ℝ) / (N p : ℝ)
  let left (p : ℕ × ℕ) (k : ℕ) :=
    nativeUniformWindowTime T.coe_nonneg (p.1 + 1) (k / (p.2 + 1))
  let right (p : ℕ × ℕ) (k : ℕ) :=
    nativeUniformWindowTime T.coe_nonneg (p.2 + 1) (k / (p.1 + 1))
  let mesh (p : ℕ × ℕ) := (T : ℝ) / ((p.1 + 1 : ℕ) : ℝ) + (T : ℝ) / ((p.2 + 1 : ℕ) : ℝ)
  let S := { x : ι → ℝ // ∀ i, ‖x i‖ ≤ C }
  let X (r : Icc (0 : ℝ) (T : ℝ)) (ω : Ω) : S := ⟨H (closedWindowNNReal r) ω, HC _ ω⟩
  let coeff (x : S) (i : ι) := x.val i
  have Xm (r : Icc (0 : ℝ) (T : ℝ)) : Measurable (X r) :=
    (measurable_pi_iff.mpr fun i =>
        ((Hm (closedWindowNNReal r) i).mono (F.le _)).measurable).subtype_mk
  have Xc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω) := by
    filter_upwards [Hc] with ω h
    have base : Continuous (fun r : Icc (0 : ℝ) (T : ℝ) => H (closedWindowNNReal r) ω) :=
      h.comp (continuous_closedWindowNNReal T)
    exact
      base.subtype_mk (p := fun x : ι → ℝ => ∀ i, ‖x i‖ ≤ C)
        (fun r => HC (closedWindowNNReal r) ω)
  have Up (n : ℕ) : MemLp (U n) 2 P :=
    (native_martingale_density_grid_isometry hM hQ am K cap _
        (native_martingale_uniform_date_mono T (n + 1))
        (fun k i ω => H (nativeMartingaleUniformDate T (n + 1) k) ω i) C hC
        (fun k i => Hm _ i) (fun k i ω => HC _ _ _) (n + 1)).1
  have Np (p : ℕ × ℕ) : 0 < N p := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have wn (p : ℕ × ℕ) (k : ℕ) (_ : k < N p) : 0 ≤ w p k := by
    exact div_nonneg T.coe_nonneg (by positivity)
  have wt (p : ℕ × ℕ) : (∑ k ∈ range (N p), w p k) ≤ (T : ℝ) := by
    have pp : (N p : ℝ) ≠ 0 := by exact_mod_cast (Np p).ne'
    simp only [w, sum_const, card_range, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ pp]
  have md (p : ℕ × ℕ) (k : ℕ) (hk : k < N p) : dist (left p k) (right p k) ≤ mesh p := by
    have lk : k / (p.2 + 1) ≤ p.1 + 1 :=
      Nat.div_le_of_le_mul (by simpa only [N, Nat.mul_comm] using hk.le)
    have rk : k / (p.1 + 1) ≤ p.2 + 1 := Nat.div_le_of_le_mul hk.le
    rw [Subtype.dist_eq, native_uniform_window_time_val T.coe_nonneg (Nat.succ_pos p.1) lk,
      native_uniform_window_time_val T.coe_nonneg (Nat.succ_pos p.2) rk]
    simpa only [sub_zero] using
      native_uniform_pair_left_gap 0 (T : ℝ) T.coe_nonneg (Nat.succ_pos p.1)
        (Nat.succ_pos p.2) k
  have mesh0 : Tendsto mesh atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (T : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
    have p1 : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have p2 : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    simpa only [mesh, Function.comp_def, zero_add] using (h.comp p1).add (h.comp p2)
  have small :=
    native_original_coefficient_refinement_energy P (atTop : Filter (ℕ × ℕ)) X coeff Xm
      (fun i => (measurable_pi_apply i).comp measurable_subtype_coe) Xc
      (fun i => (continuous_apply i).comp continuous_subtype_val) C (T : ℝ) hC T.coe_nonneg
      (fun x i => x.property i) N w left right mesh wn wt md mesh0
  have pair0 : Tendsto (fun p : ℕ × ℕ => ∫ ω, (U p.1 ω - U p.2 ω) ^ 2 ∂P) atTop (𝓝 0) := by
    apply
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using small.const_mul ((Fintype.card ι : ℝ) ^ 2 * K))
    · intro p
      exact integral_nonneg (fun _ => sq_nonneg _)
    · intro p
      exact
        martingale_uniform_pair_energy hM hQ am K cap T H Hm C hC HC (Nat.succ_pos p.1)
          (Nat.succ_pos p.2)
  refine ⟨Up, ?_⟩
  exact
    native_original_sum_L2_completion P U (fun n => (Up n).aestronglyMeasurable)
      (fun n => (Up n).integrable_sq) pair0

end C201.AppendixB.Path
