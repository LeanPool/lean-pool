/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUniformPhysicalRefinement
public import LeanPool.TwoHarmonicPrice.NativeAdaptedGridL2
public import LeanPool.TwoHarmonicPrice.NativePhysicalL2Completion

/-! # Actual physical-window grid law for the original driver
The old left dates, time budgets and refined increments all live in the
original horizon. Padding after its end repeats the endpoint, so the
adapted-grid API is total without introducing future data. -/
@[expose] public section

noncomputable section

open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal MeasureTheory InnerProductSpace

namespace C201.AppendixB.Path

/-- Exact native Brownian window readback on the original sample.
These are untested laws of the same coordinate increments, not a
replacement process or any claim about the signed diffusion solution. -/
structure NativeWindowDriverWitness {Ω ι : Type*} [M : MeasurableSpace Ω] {a b : ℝ}
    (P : Measure Ω) (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ) : Prop where
  pastMono : Monotone F
  pastLe : ∀ r, F r ≤ M
  eval : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => W r ω j)
  fresh :
    ∀ s t,
      s ≤ t →
        Indep (F s)
          ((inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω j => W t ω j - W s ω j)) P
  axes : ∀ s t, s ≤ t → iIndepFun (fun j ω => W t ω j - W s ω j) P
  oneInt : ∀ s t, s ≤ t → ∀ j, Integrable (fun ω => W t ω j - W s ω j) P
  mean : ∀ s t, s ≤ t → ∀ j, (∫ ω, (W t ω j - W s ω j) ∂P) = 0
  twoInt : ∀ s t, s ≤ t → ∀ j, Integrable (fun ω => (W t ω j - W s ω j) ^ 2) P
  second : ∀ s t, s ≤ t → ∀ j, (∫ ω, (W t ω j - W s ω j) ^ 2 ∂P) = (t : ℝ) - (s : ℝ)

private theorem date_mem (a b : ℝ) (ab : a ≤ b) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    nativeUniformPhysicalDate a b n k ∈ Icc a b := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have kk : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have kl : 0 ≤ (k : ℝ) := by positivity
  constructor
  · unfold nativeUniformPhysicalDate
    linarith only [div_nonneg (mul_nonneg (sub_nonneg.mpr ab) kl) np.le]
  · unfold nativeUniformPhysicalDate
    have q : (b - a) * (k : ℝ) / (n : ℝ) ≤ b - a :=
      (div_le_iff₀ np).2 (mul_le_mul_of_nonneg_left kk (sub_nonneg.mpr ab))
    linarith only [q]

/-- A physical time index with the exact endpoint repeated after the
last cell. All reads are in the actual original horizon. -/
def nativeUniformWindowTime {a b : ℝ} (ab : a ≤ b) (n k : ℕ) : Icc a b :=
  projIcc a b ab (nativeUniformPhysicalDate a b n (min k n))

theorem native_uniform_window_time_val {a b : ℝ} (ab : a ≤ b) {n k : ℕ} (hn : 0 < n)
    (hk : k ≤ n) : (nativeUniformWindowTime ab n k : ℝ) = nativeUniformPhysicalDate a b n k := by
  rw [nativeUniformWindowTime, Nat.min_eq_left hk, projIcc_of_mem ab (date_mem a b ab hn hk)]

private theorem uniform_window_time_mono {a b : ℝ} (ab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    Monotone (nativeUniformWindowTime ab n) := by
  intro i j ij
  change (nativeUniformWindowTime ab n i : ℝ) ≤ nativeUniformWindowTime ab n j
  unfold nativeUniformWindowTime
  rw [projIcc_of_mem ab (date_mem a b ab hn (min_le_right i n)),
    projIcc_of_mem ab (date_mem a b ab hn (min_le_right j n))]
  change nativeUniformPhysicalDate a b n (min i n) ≤ nativeUniformPhysicalDate a b n (min j n)
  have np : 0 ≤ (n : ℝ) := by positivity
  have ne : ((min i n : ℕ) : ℝ) ≤ ((min j n : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right n ij
  unfold nativeUniformPhysicalDate
  exact
    add_le_add (le_refl a)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ne (sub_nonneg.mpr ab)) np)

private theorem uniform_window_old_before {a b : ℝ} (ab : a ≤ b) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) (k : ℕ) :
    nativeUniformWindowTime ab n ((min k (n * q)) / q) ≤
      nativeUniformWindowTime ab (n * q) k := by
  let z := min k (n * q)
  have zb : z ≤ n * q := min_le_right k (n * q)
  have zq : z / q ≤ n := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm q n])
  have zf : q * (z / q) ≤ z := by simpa [Nat.mul_comm] using Nat.div_mul_le_self z q
  have zk : q * (z / q) ≤ k := zf.trans (min_le_left k (n * q))
  have zN : q * (z / q) ≤ n * q := zf.trans (min_le_right k (n * q))
  have emb :
    nativeUniformWindowTime ab (n * q) (q * (z / q)) = nativeUniformWindowTime ab n (z / q) := by
    apply Subtype.ext
    rw [native_uniform_window_time_val ab (Nat.mul_pos hn hq) zN,
      native_uniform_window_time_val ab hn zq, native_uniform_embedded_date a b hn hq]
  rw [← emb]
  exact uniform_window_time_mono ab (Nat.mul_pos hn hq) zk

/-- Actual uniform stochastic sample, with the original state coefficient
at the literal cell left date and the same physical W at both endpoints. -/
def nativeUniformWindowSum {Ω S ι : Type*} [Fintype ι] {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (σ : S → ι → ℝ) (W : Icc a b → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n,
    ∑ j,
      σ (X (nativeUniformWindowTime ab n k) ω) j *
        (W (nativeUniformWindowTime ab n (k + 1)) ω j -
          W (nativeUniformWindowTime ab n k) ω j)

/-- The bounded adapted coefficient law on the actual clock supplies an
L² isometry using the original driver, with every cell time unchanged. -/
theorem native_uniform_window_isometry {Ω ι : Type*} [M : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b) {n : ℕ}
    (hn : 0 < n) (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (A : ℕ → ι → Ω → ℝ) (C : ℝ) (Cp : 0 ≤ C)
    (am : ∀ k j, @Measurable Ω ℝ (F (nativeUniformWindowTime ab n k)) _ (A k j))
    (cap : ∀ k j ω, ‖A k j ω‖ ≤ C) :
    let t := nativeUniformWindowTime ab n
    let dW := fun k j ω => W (t (k + 1)) ω j - W (t k) ω j
    Integrable (fun ω => (nativeAdaptedCurrent A dW n ω) ^ 2) P ∧
      (∫ ω, (nativeAdaptedCurrent A dW n ω) ^ 2 ∂P) =
        ∑ k ∈ range n, ((b - a) / (n : ℝ)) * ∫ ω, ∑ j, (A k j ω) ^ 2 ∂P := by
  classical
  let t := nativeUniformWindowTime ab n
  let dW := fun k j ω => W (t (k + 1)) ω j - W (t k) ω j
  let h k := (t (k + 1) : ℝ) - (t k : ℝ)
  have mono : Monotone t := uniform_window_time_mono ab hn
  have st (k : ℕ) : t k ≤ t (k + 1) := mono (Nat.le_succ k)
  have dm (k : ℕ) (j : ι) : @Measurable Ω ℝ (F (t (k + 1))) _ (dW k j) :=
    (D.eval (t (k + 1)) j).sub ((D.eval (t k) j).mono (D.pastMono (st k)) le_rfl)
  have L :=
    (native_adapted_grid_isometry P (fun k => F (t k)) (D.pastMono.comp mono)
        (fun k => D.pastLe (t k)) A dW C h Cp am cap dm
        (fun k => D.fresh (t k) (t (k + 1)) (st k)) (fun k => D.axes (t k) (t (k + 1)) (st k))
        (fun k => D.oneInt (t k) (t (k + 1)) (st k))
        (fun k => D.mean (t k) (t (k + 1)) (st k))
        (fun k => D.twoInt (t k) (t (k + 1)) (st k))
        (fun k => D.second (t k) (t (k + 1)) (st k)) n).2
  refine ⟨L.1, L.2.trans ?_⟩
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  have hkN : k + 1 ≤ n := by omega
  have r : h k = (b - a) / (n : ℝ) := by
    dsimp only [h, t]
    rw [native_uniform_window_time_val ab hn hkN, native_uniform_window_time_val ab hn hkn.le,
      native_uniform_physical_lag]
  rw [r]

/-- Literal pointwise seating of the original coarse grid on the common
product refinement, in the actual compact-horizon time representation. -/
theorem native_uniform_window_refinement {Ω S ι : Type*} [Fintype ι] {a b : ℝ} (ab : a ≤ b)
    (X : Icc a b → Ω → S) (σ : S → ι → ℝ) (W : Icc a b → Ω → ι → ℝ) {n q : ℕ} (hn : 0 < n)
    (hq : 0 < q) (ω : Ω) :
    nativeUniformWindowSum ab X σ W n ω =
      ∑ k ∈ range (n * q),
        ∑ j,
          σ (X (nativeUniformWindowTime ab n (k / q)) ω) j *
            (W (nativeUniformWindowTime ab (n * q) (k + 1)) ω j -
              W (nativeUniformWindowTime ab (n * q) k) ω j) := by
  let A' (r : ℝ) := σ (X (projIcc a b ab r) ω)
  let W' (r : ℝ) := W (projIcc a b ab r) ω
  have e := native_uniform_refinement_current a b hn hq W' A'
  rw [Fin.sum_univ_eq_sum_range
      (fun k =>
        ∑ j,
          A' (nativeUniformPhysicalDate a b n k) j *
            (W' (nativeUniformPhysicalDate a b n (k + 1)) j -
              W' (nativeUniformPhysicalDate a b n k) j)),
    Fin.sum_univ_eq_sum_range
      (fun k =>
        ∑ j,
          A' (nativeUniformPhysicalDate a b n (k / q)) j *
            (W' (nativeUniformPhysicalDate a b (n * q) (k + 1)) j -
              W' (nativeUniformPhysicalDate a b (n * q) k) j))] at e
  unfold nativeUniformWindowSum
  calc
    _ = _ := ?l
    _ = _ := e
    _ = _ := ?r
  case l =>
    apply sum_congr rfl
    intro k hk
    have hkn := mem_range.mp hk
    have hsucc : k + 1 ≤ n := by omega
    simp only [A', W', nativeUniformWindowTime, Nat.min_eq_left hkn.le, Nat.min_eq_left hsucc]
  case r =>
    apply sum_congr rfl
    intro k hk
    have hkn := mem_range.mp hk
    have hsucc : k + 1 ≤ n * q := by omega
    have kd : k / q ≤ n := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hkn.le)
    simp only [A', W', nativeUniformWindowTime, Nat.min_eq_left hkn.le, Nat.min_eq_left hsucc,
      Nat.min_eq_left kd]

/-- The actual two coarse stochastic sums on the same physical sample pay
the literal common-grid coefficient discrepancy. This proves the pairEq
input of the original L² completion from actual untested window laws. -/
theorem native_uniform_window_pair_energy {Ω S ι : Type*} [M : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (Cm : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j)) (C : ℝ) (Cp : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    Integrable
        (fun ω =>
          (nativeUniformWindowSum ab X σ W n ω - nativeUniformWindowSum ab X σ W q ω) ^ 2)
        P ∧
      (∫ ω,
          (nativeUniformWindowSum ab X σ W n ω - nativeUniformWindowSum ab X σ W q ω) ^
            2 ∂P) =
        ∑ k ∈ range (n * q),
          ((b - a) / ((n * q : ℕ) : ℝ)) *
            ∫ ω,
              ∑ j,
                (σ (X (nativeUniformWindowTime ab n (k / q)) ω) j -
                    σ (X (nativeUniformWindowTime ab q (k / n)) ω) j) ^
                  2 ∂P := by
  classical
  let N := n * q
  let t := nativeUniformWindowTime ab N
  let s k := nativeUniformWindowTime ab n ((min k N) / q)
  let r k := nativeUniformWindowTime ab q ((min k N) / n)
  let A k j ω := σ (X (s k) ω) j - σ (X (r k) ω) j
  let dW k j ω := W (t (k + 1)) ω j - W (t k) ω j
  have sm (k : ℕ) : s k ≤ t k := uniform_window_old_before ab hn hq k
  have rm (k : ℕ) : r k ≤ t k := by
    simpa only [r, t, N, Nat.mul_comm n q] using uniform_window_old_before ab hq hn k
  have am (k : ℕ) (j : ι) : @Measurable Ω ℝ (F (t k)) _ (A k j) :=
    ((Cm (s k) j).mono (D.pastMono (sm k)) le_rfl).sub
      ((Cm (r k) j).mono (D.pastMono (rm k)) le_rfl)
  have cap (k : ℕ) (j : ι) (ω : Ω) : ‖A k j ω‖ ≤ C + C :=
    (norm_sub_le _ _).trans (add_le_add (Cb _ _) (Cb _ _))
  have iso :=
    native_uniform_window_isometry P ab (Nat.mul_pos hn hq) F W D A (C + C) (add_nonneg Cp Cp)
      am cap
  have eq (ω : Ω) :
    nativeUniformWindowSum ab X σ W n ω - nativeUniformWindowSum ab X σ W q ω =
      nativeAdaptedCurrent A dW N ω := by
    have en := native_uniform_window_refinement ab X σ W hn hq ω
    have eq := native_uniform_window_refinement ab X σ W hq hn ω
    rw [Nat.mul_comm q n] at eq
    rw [en, eq, nativeAdaptedCurrent, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have h := (mem_range.mp hk).le
    rw [nativeAdaptedCell, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [A, dW, s, r, t, N, Nat.min_eq_left h, sub_mul]
  simp_rw [eq]
  refine ⟨iso.1, iso.2.trans ?_⟩
  apply sum_congr rfl
  intro k hk
  have h := (mem_range.mp hk).le
  simp only [A, s, r, N, Nat.min_eq_left h]

/-- The original uniform left-point sums on the given physical interval
converge to a unique real L² reading under the original window law.
The coefficient is the actual σ(X) on the original sample and no abstract
common-refinement error equality is left as a theorem premise. This does
not assert the signed path solves its integral equation. -/
theorem native_uniform_window_L2_integral {Ω S ι : Type*} [M : MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [Fintype ι] (P : Measure Ω)
    [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b) (F : Icc a b → MeasurableSpace Ω)
    (W : Icc a b → Ω → ι → ℝ) (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S)
    (σ : S → ι → ℝ) (Xm : ∀ r, Measurable (X r)) (σm : ∀ j, Measurable (fun x => σ x j))
    (Cm : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j))
    (Xc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω)) (σc : ∀ j, Continuous (fun x => σ x j))
    (C : ℝ) (Cp : 0 ≤ C) (Cb : ∀ x j, ‖σ x j‖ ≤ C) :
    ∃! v : Lp ℝ 2 P,
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - v ω) ^ 2 ∂P) atTop
        (𝓝 0) := by
  classical
  let U n := nativeUniformWindowSum ab X σ W (n + 1)
  have Um (n : ℕ) : AEStronglyMeasurable (U n) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro k _
    apply Finset.measurable_fun_sum
    intro j _
    let t := nativeUniformWindowTime ab (n + 1)
    have a0 : Measurable (fun ω => σ (X (t k) ω) j) :=
      (Cm (t k) j).mono (D.pastLe (t k)) le_rfl
    have w0 : Measurable (fun ω => W (t k) ω j) :=
      (D.eval (t k) j).mono (D.pastLe (t k)) le_rfl
    have w1 : Measurable (fun ω => W (t (k + 1)) ω j) :=
      (D.eval (t (k + 1)) j).mono (D.pastLe (t (k + 1))) le_rfl
    exact a0.mul (w1.sub w0)
  have Ui (n : ℕ) : Integrable (fun ω => (U n ω) ^ 2) P :=
    (native_uniform_window_isometry P ab (Nat.succ_pos n) F W D
        (fun k j ω => σ (X (nativeUniformWindowTime ab (n + 1) k) ω) j) C Cp
        (fun k j => Cm _ j) (fun _ j ω => Cb _ j)).1
  let N (p : ℕ × ℕ) := (p.1 + 1) * (p.2 + 1)
  let w (p : ℕ × ℕ) (_ : ℕ) := (b - a) / (N p : ℝ)
  let left (p : ℕ × ℕ) (k : ℕ) := nativeUniformWindowTime ab (p.1 + 1) (k / (p.2 + 1))
  let right (p : ℕ × ℕ) (k : ℕ) := nativeUniformWindowTime ab (p.2 + 1) (k / (p.1 + 1))
  let mesh (p : ℕ × ℕ) := (b - a) / ((p.1 + 1 : ℕ) : ℝ) + (b - a) / ((p.2 + 1 : ℕ) : ℝ)
  have Np (p : ℕ × ℕ) : 0 < N p := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have wn (p : ℕ × ℕ) (k : ℕ) (_ : k < N p) : 0 ≤ w p k :=
    div_nonneg (sub_nonneg.mpr ab) (by positivity)
  have wt (p : ℕ × ℕ) : (∑ k ∈ range (N p), w p k) ≤ b - a := by
    have pp : (N p : ℝ) ≠ 0 := by exact_mod_cast (Np p).ne'
    simp only [w, sum_const, card_range, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ pp]
  have md (p : ℕ × ℕ) (k : ℕ) (hk : k < N p) : dist (left p k) (right p k) ≤ mesh p := by
    have lk : k / (p.2 + 1) ≤ p.1 + 1 :=
      Nat.div_le_of_le_mul (by simpa only [N, Nat.mul_comm] using hk.le)
    have rk : k / (p.1 + 1) ≤ p.2 + 1 := Nat.div_le_of_le_mul hk.le
    rw [Subtype.dist_eq, native_uniform_window_time_val ab (Nat.succ_pos p.1) lk,
      native_uniform_window_time_val ab (Nat.succ_pos p.2) rk]
    exact native_uniform_pair_left_gap a b ab (Nat.succ_pos p.1) (Nat.succ_pos p.2) k
  have mesh0 : Tendsto mesh atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (b - a) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 1)
    have p1 : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have p2 : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    simpa only [mesh, Function.comp_def, zero_add] using (h.comp p1).add (h.comp p2)
  have pair (p : ℕ × ℕ) :
    (∫ ω, (U p.1 ω - U p.2 ω) ^ 2 ∂P) =
      ∑ k ∈ range (N p),
        w p k * ∫ ω, ∑ j, (σ (X (left p k) ω) j - σ (X (right p k) ω) j) ^ 2 ∂P :=
    (native_uniform_window_pair_energy P ab F W D X σ Cm C Cp Cb (Nat.succ_pos p.1)
        (Nat.succ_pos p.2)).2
  obtain ⟨v, hv, _⟩ :=
    native_original_L2_completion_of_refinement P X σ Xm σm Xc σc C (b - a) Cp
      (sub_nonneg.mpr ab) Cb N w left right mesh wn wt md mesh0 U Um Ui pair
  refine ⟨v, hv.2, ?_⟩
  intro z hz
  let Mlp (n : ℕ) : MemLp (U n) 2 P := (memLp_two_iff_integrable_sq (Um n)).2 (Ui n)
  have hzN : Tendsto (fun n => (Mlp n).toLp (U n)) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have h := Metric.tendsto_nhds.mp hz (ε ^ 2) (sq_pos_of_pos ep)
    filter_upwards [h] with n hn
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) ep.le).mp
    have e : ‖(Mlp n).toLp (U n) - z‖ ^ 2 = ∫ ω, (U n ω - z ω) ^ 2 ∂P := by
      let l := (Mlp n).toLp (U n) - z
      have p : ‖l‖ ^ 2 = ∫ ω, (l ω) ^ 2 ∂P := by
        simpa only [L2.inner_def, Real.inner_apply, pow_two] using
          (real_inner_self_eq_norm_sq l).symm
      refine p.trans (integral_congr_ae ?_)
      filter_upwards [Lp.coeFn_sub ((Mlp n).toLp (U n)) z, (Mlp n).coeFn_toLp] with ω h1 h2
      change (((Mlp n).toLp (U n) - z) ω) ^ 2 = _
      rw [h1]
      change (((Mlp n).toLp (U n)) ω - z ω) ^ 2 = _
      rw [h2]
    rw [e]
    have nonneg : 0 ≤ ∫ ω, (U n ω - z ω) ^ 2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
    change dist (∫ ω, (U n ω - z ω) ^ 2 ∂P) 0 < ε ^ 2 at hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg nonneg] at hn
  exact tendsto_nhds_unique hzN hv.1

end C201.AppendixB.Path
