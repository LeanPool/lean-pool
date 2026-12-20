/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeWeakWindowSolution

/-! # Expected-square comparison of actual same-driver weak solutions -/
@[expose] public section
noncomputable section
open Filter Finset MeasureTheory Set
open scoped MeasureTheory Topology

namespace C201.AppendixB.Path

private theorem mean_square_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : ℕ → Ω → ℝ) (u v : Ω → ℝ) (am : ∀ n, AEMeasurable (A n) P)
    (bm : ∀ n, AEMeasurable (B n) P) (um : AEMeasurable u P) (vm : AEMeasurable v P)
    (ai : ∀ n, Integrable (fun ω => (A n ω - u ω) ^ 2) P)
    (bi : ∀ n, Integrable (fun ω => (B n ω - v ω) ^ 2) P)
    (al : Tendsto (fun n => ∫ ω, (A n ω - u ω) ^ 2 ∂P) atTop (𝓝 0))
    (bl : Tendsto (fun n => ∫ ω, (B n ω - v ω) ^ 2 ∂P) atTop (𝓝 0)) :
    (∀ n, Integrable (fun ω => (A n ω - B n ω - (u ω - v ω)) ^ 2) P) ∧
      Tendsto (fun n => ∫ ω, (A n ω - B n ω - (u ω - v ω)) ^ 2 ∂P) atTop (𝓝 0) := by
  have dom (n : ℕ) (ω : Ω) :
    (A n ω - B n ω - (u ω - v ω)) ^ 2 ≤ 2 * (A n ω - u ω) ^ 2 + 2 * (B n ω - v ω) ^ 2 := by
    nlinarith only [sq_nonneg ((A n ω - u ω) + (B n ω - v ω))]
  have cap_i (n : ℕ) :
    Integrable (fun ω => 2 * (A n ω - u ω) ^ 2 + 2 * (B n ω - v ω) ^ 2) P :=
    ((ai n).const_mul 2).add ((bi n).const_mul 2)
  have intg (n : ℕ) : Integrable (fun ω => (A n ω - B n ω - (u ω - v ω)) ^ 2) P := by
    apply
      (cap_i n).mono' ((((am n).sub (bm n)).sub (um.sub vm)).pow_const 2).aestronglyMeasurable
    exact
      Eventually.of_forall fun ω => by
        change ‖(A n ω - B n ω - (u ω - v ω)) ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact dom n ω
  refine ⟨intg, ?_⟩
  have c :
    Tendsto (fun n => 2 * (∫ ω, (A n ω - u ω) ^ 2 ∂P) + 2 * (∫ ω, (B n ω - v ω) ^ 2 ∂P)) atTop
      (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (al.const_mul 2).add (bl.const_mul 2)
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ c
  intro n
  calc
    _ ≤ ∫ ω, 2 * (A n ω - u ω) ^ 2 + 2 * (B n ω - v ω) ^ 2 ∂P :=
      integral_mono (intg n) (cap_i n) (dom n)
    _ = _ := by
      rw [integral_add ((ai n).const_mul 2) ((bi n).const_mul 2)]
      simp only [integral_const_mul]

private theorem bounded_mean_square_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (D : ℕ → Ω → ℝ) (D0 : Ω → ℝ) (K : ℝ)
    (K0 : 0 ≤ K) (Dm : ∀ n, Measurable (D n)) (Dcap : ∀ n ω, ‖D n ω‖ ≤ K)
    (Dcv : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 (D0 ω))) :
    (∀ n, Integrable (fun ω => (D n ω) ^ 2) P) ∧
      (∀ n, Integrable (fun ω => (D n ω - D0 ω) ^ 2) P) ∧
      Tendsto (fun n => ∫ ω, (D n ω - D0 ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have D0m : AEMeasurable D0 P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (Dm n).aemeasurable) Dcv
  have D0cap : ∀ᵐ ω ∂P, ‖D0 ω‖ ≤ K := by
    filter_upwards [Dcv] with ω hw
    exact le_of_tendsto hw.norm (Eventually.of_forall (fun n => Dcap n ω))
  have Di (n : ℕ) : Integrable (fun ω => (D n ω) ^ 2) P := by
    apply
      (integrable_const (K ^ 2)).mono' ((Dm n).pow_const 2).aestronglyMeasurable
    exact
      Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) K0).2 (Dcap n ω)
  have dcb (n : ℕ) : ∀ᵐ ω ∂P, ‖(D n ω - D0 ω) ^ 2‖ ≤ (2 * K) ^ 2 := by
    filter_upwards [D0cap] with ω wc
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have k := (norm_sub_le (D n ω) (D0 ω)).trans (add_le_add (Dcap n ω) wc)
    rw [← two_mul] at k
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) K0)).2 k
  have DDm (n : ℕ) : AEStronglyMeasurable (fun ω => (D n ω - D0 ω) ^ 2) P :=
    (((Dm n).aemeasurable.sub D0m).pow_const 2).aestronglyMeasurable
  have Ddi (n : ℕ) : Integrable (fun ω => (D n ω - D0 ω) ^ 2) P :=
    (integrable_const ((2 * K) ^ 2)).mono' (DDm n) (dcb n)
  refine ⟨Di, Ddi, ?_⟩
  have dz : ∀ᵐ ω ∂P, Tendsto (fun n => (D n ω - D0 ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [Dcv] with ω hw
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hw.sub (tendsto_const_nhds (x := D0 ω))).pow 2)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (2 * K) ^ 2)
      DDm (integrable_const _) dcb dz

private theorem mean_square_envelope_of_approximation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G D0 Q0 : Ω → ℝ) (D Q : ℕ → Ω → ℝ)
    (Gm : Measurable G) (Gh : ∀ᵐ ω ∂P, G ω = D0 ω + Real.sqrt 2 * Q0 ω)
    (Di : ∀ n, Integrable (fun ω => (D n ω) ^ 2) P)
    (Qi : ∀ n, Integrable (fun ω => (Q n ω) ^ 2) P)
    (Ddi : ∀ n, Integrable (fun ω => (D n ω - D0 ω) ^ 2) P)
    (Qdi : ∀ n, Integrable (fun ω => (Q n ω - Q0 ω) ^ 2) P)
    (Ddl : Tendsto (fun n => ∫ ω, (D n ω - D0 ω) ^ 2 ∂P) atTop (𝓝 0))
    (Qdl : Tendsto (fun n => ∫ ω, (Q n ω - Q0 ω) ^ 2 ∂P) atTop (𝓝 0))
    (T : ℝ) {B S : ℕ → ℝ} {b s : ℝ}
    (Db : ∀ n, (∫ ω, (D n ω) ^ 2 ∂P) ≤ T * B n)
    (Qb : ∀ n, (∫ ω, (Q n ω) ^ 2 ∂P) ≤ S n)
    (limB : Tendsto B atTop (𝓝 b)) (limS : Tendsto S atTop (𝓝 s)) :
    Integrable (fun ω => (G ω) ^ 2) P ∧
      (∫ ω, (G ω) ^ 2 ∂P) ≤ 4 * T * b + 8 * s := by
  have dom (n : ℕ) :
    ∀ᵐ ω ∂P,
      (G ω) ^ 2 ≤
        4 * (D n ω) ^ 2 + 8 * (Q n ω) ^ 2 + 4 * (D n ω - D0 ω) ^ 2 + 8 * (Q n ω - Q0 ω) ^ 2 := by
    filter_upwards [Gh] with ω hw
    have h1 : (G ω) ^ 2 ≤ 2 * (D0 ω) ^ 2 + 2 * (Real.sqrt 2 * Q0 ω) ^ 2 := by
      rw [hw]
      nlinarith only [sq_nonneg (D0 ω - Real.sqrt 2 * Q0 ω)]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 := sq_nonneg ((D n ω) + (D n ω - D0 ω))
    have h3 := sq_nonneg ((Q n ω) + (Q n ω - Q0 ω))
    exact h1.trans (by nlinarith only [h2, h3])
  have cap_i (n : ℕ) :
    Integrable
      (fun ω =>
        4 * (D n ω) ^ 2 + 8 * (Q n ω) ^ 2 + 4 * (D n ω - D0 ω) ^ 2 + 8 * (Q n ω - Q0 ω) ^ 2)
      P :=
    ((((Di n).const_mul 4).add ((Qi n).const_mul 8)).add
          ((Ddi n).const_mul 4)).add
      ((Qdi n).const_mul 8)
  have Gi : Integrable (fun ω => (G ω) ^ 2) P := by
    apply (cap_i 0).mono' ((Gm.pow_const 2).aestronglyMeasurable)
    exact (dom 0).mono fun ω hω => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hω
  have tail :
    Tendsto
      (fun n =>
        (4 * T) * B n + 8 * S n + 4 * (∫ ω, (D n ω - D0 ω) ^ 2 ∂P) +
          8 * (∫ ω, (Q n ω - Q0 ω) ^ 2 ∂P))
      atTop (𝓝 (4 * T * b + 8 * s)) := by
    simpa only [mul_zero, add_zero] using
      ((((limB.const_mul (4 * T)).add (limS.const_mul 8)).add (Ddl.const_mul 4)).add
        (Qdl.const_mul 8))
  refine ⟨Gi, ge_of_tendsto tail (Eventually.of_forall fun n => ?_)⟩
  calc
    _ ≤
        ∫ ω,
          4 * (D n ω) ^ 2 + 8 * (Q n ω) ^ 2 + 4 * (D n ω - D0 ω) ^ 2 +
            8 * (Q n ω - Q0 ω) ^ 2 ∂P :=
      integral_mono_ae Gi (cap_i n) (dom n)
    _ =
        4 * (∫ ω, (D n ω) ^ 2 ∂P) + 8 * (∫ ω, (Q n ω) ^ 2 ∂P) +
            4 * (∫ ω, (D n ω - D0 ω) ^ 2 ∂P) +
          8 * (∫ ω, (Q n ω - Q0 ω) ^ 2 ∂P) := by
      have dd : Integrable (fun ω => 4 * (D n ω) ^ 2) P := (Di n).const_mul 4
      have nn : Integrable (fun ω => 8 * (Q n ω) ^ 2) P := (Qi n).const_mul 8
      have de : Integrable (fun ω => 4 * (D n ω - D0 ω) ^ 2) P := (Ddi n).const_mul 4
      have ne : Integrable (fun ω => 8 * (Q n ω - Q0 ω) ^ 2) P := (Qdi n).const_mul 8
      have s₁ : Integrable (fun ω => 4 * (D n ω) ^ 2 + 8 * (Q n ω) ^ 2) P := dd.add nn
      have s₂ :
        Integrable (fun ω => 4 * (D n ω) ^ 2 + 8 * (Q n ω) ^ 2 + 4 * (D n ω - D0 ω) ^ 2) P :=
        s₁.add de
      rw [integral_add s₂ ne, integral_add s₁ de, integral_add dd nn]
      simp only [integral_const_mul]
    _ ≤ _ := by
      rw [mul_assoc 4 T]
      gcongr
      · exact Db n
      · exact Qb n

/-- The actual difference of two weak-solution coordinates is square
integrable and controlled by deterministic envelopes for the expected
squared drift and factor-row differences. This statement is on the
original sample, including the same filtration and driver increments. -/
theorem nativeWeakWindow_row_envelope {Ω d m : Type*} [M : MeasurableSpace Ω] [Fintype d]
    [Fintype m] (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → m → ℝ)
    (wd : NativeWindowDriverWitness P F W) (β : (d → ℝ) → d → ℝ) (σ : (d → ℝ) → d → m → ℝ)
    (Y : Ω → d → ℝ) (X Z : Icc a b → Ω → d → ℝ)
    (hX : NativeWindowWeakSolution P ab F W β σ Y X)
    (hZ : NativeWindowWeakSolution P ab F W β σ Y Z) (r : Icc a b) (i : d) (C L : ℝ)
    (C0 : 0 ≤ C) (βc : Continuous fun x => β x i) (βb : ∀ x, ‖β x i‖ ≤ C)
    (βL : ∀ x y, (β x i - β y i) ^ 2 ≤ L ^ 2 * ∑ i, (x i - y i) ^ 2)
    (σm : ∀ j, Measurable fun x => σ x i j) (σb : ∀ x j, ‖σ x i j‖ ≤ C) (B S : ℝ → ℝ)
    (Bc : Continuous B) (Sc : Continuous S)
    (bdom : ∀ t : Icc a b, (∫ ω, (β (X t ω) i - β (Z t ω) i) ^ 2 ∂P) ≤ B t)
    (sdom : ∀ t : Icc a b, (∫ ω, ∑ j, (σ (X t ω) i j - σ (Z t ω) i j) ^ 2 ∂P) ≤ S t) :
    Integrable (fun ω => (X r ω i - Z r ω i) ^ 2) P ∧
      (∫ ω, (X r ω i - Z r ω i) ^ 2 ∂P) ≤
        4 * ((r : ℝ) - a) * (∫ s in a..(r : ℝ), B s) + 8 * (∫ s in a..(r : ℝ), S s) := by
  classical
  let l : Icc a b := ⟨a, left_mem_Icc.2 ab⟩
  let inc := nativeWindowTimeInclusion l r
  let T := (r : ℝ) - a
  have T0 : 0 ≤ T := sub_nonneg.mpr r.2.1
  let τ (n k : ℕ) := inc (nativeUniformWindowTime r.2.1 (n + 1) k)
  let w (n : ℕ) : ℝ := T / ((n + 1 : ℕ) : ℝ)
  have w0 (n : ℕ) : 0 ≤ w n := div_nonneg T0 (by positivity)
  have wsum (n : ℕ) : (∑ _k ∈ range (n + 1), w n) = T := by
    have hz : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [sum_const, card_range, nsmul_eq_mul, w]
    field_simp
  let bd (t : Icc a b) (ω : Ω) := β (X t ω) i - β (Z t ω) i
  let sd (t : Icc a b) (j : m) (ω : Ω) := σ (X t ω) i j - σ (Z t ω) i j
  let D n ω := ∑ k ∈ range (n + 1), w n * bd (τ n k) ω
  let D0 ω :=
    nativePrefixDriftIntegral ab X (fun x => β x i) r ω -
      nativePrefixDriftIntegral ab Z (fun x => β x i) r ω
  let U n := nativePrefixUniformSum ab X (fun x => σ x i) W r (n + 1)
  let V n := nativePrefixUniformSum ab Z (fun x => σ x i) W r (n + 1)
  let Q n ω := U n ω - V n ω
  obtain ⟨u, ⟨ul, ue⟩, _⟩ := hX.equation r i
  obtain ⟨v, ⟨vl, ve⟩, _⟩ := hZ.equation r i
  let Q0 ω := u ω - v ω
  let G ω := X r ω i - Z r ω i
  have Xg (t : Icc a b) : Measurable (X t) := (hX.adapted t).mono (wd.pastLe t) le_rfl
  have Zg (t : Icc a b) : Measurable (Z t) := (hZ.adapted t).mono (wd.pastLe t) le_rfl
  have bg (t : Icc a b) : Measurable (bd t) :=
    (βc.measurable.comp (Xg t)).sub (βc.measurable.comp (Zg t))
  have bcap (t : Icc a b) (ω : Ω) : ‖bd t ω‖ ≤ 2 * C := by
    exact
      (norm_sub_le _ _).trans
        (by
          rw [two_mul]
          exact add_le_add (βb (X t ω)) (βb (Z t ω)))
  have bi (t : Icc a b) : Integrable (fun ω => (bd t ω) ^ 2) P := by
    apply (integrable_const ((2 * C) ^ 2)).mono' ((bg t).pow_const 2).aestronglyMeasurable
    exact
      Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * C)).2 (bcap t ω)
  have Dm (n : ℕ) : Measurable (D n) :=
    measurable_fun_sum _ (fun k _ => measurable_const.mul (bg (τ n k)))
  have Dcap (n : ℕ) (ω : Ω) : ‖D n ω‖ ≤ T * (2 * C) := by
    calc
      _ ≤ ∑ k ∈ range (n + 1), ‖w n * bd (τ n k) ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (n + 1), w n * (2 * C) := by
        apply sum_le_sum
        intro k _
        rw [norm_mul, Real.norm_of_nonneg (w0 n)]
        exact mul_le_mul_of_nonneg_left (bcap (τ n k) ω) (w0 n)
      _ = _ := by rw [← sum_mul, wsum]
  have Dcv : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 (D0 ω)) := by
    filter_upwards [hX.continuous, hZ.continuous] with ω cx cz
    have hx := nativePrefixDriftSum_tendsto ab X (fun x => β x i) βc βL r ω cx
    have hz := nativePrefixDriftSum_tendsto ab Z (fun x => β x i) βc βL r ω cz
    refine (hx.sub hz).congr fun n => ?_
    simp only [nativePrefixDriftSum, nativeUniformDriftSum, nativeWindowRestriction,
      Function.comp_apply, D, w, T, bd, τ, inc, l, mul_sub, sum_sub_distrib]
  obtain ⟨Di, Ddi, Ddl⟩ :=
    bounded_mean_square_tendsto P D D0 (T * (2 * C)) (by positivity) Dm Dcap Dcv
  have sam (t : Icc a b) (j : m) : @Measurable Ω ℝ (F t) _ (sd t j) := by
    have x_at := hX.adapted t
    have z_at := hZ.adapted t
    let : MeasurableSpace Ω := F t
    exact ((σm j).comp x_at).sub ((σm j).comp z_at)
  have scap (t : Icc a b) (j : m) (ω : Ω) : ‖sd t j ω‖ ≤ 2 * C := by
    exact
      (norm_sub_le _ _).trans
        (by
          rw [two_mul]
          exact add_le_add (σb (X t ω) j) (σb (Z t ω) j))
  let FR (t : Icc a (r : ℝ)) := F (inc t)
  let WR := nativeWindowRestriction W l r
  let XR := nativeWindowRestriction X l r
  let ZR := nativeWindowRestriction Z l r
  have cmX (t : Icc a (r : ℝ)) (j : m) : @Measurable Ω ℝ (FR t) _ (fun ω => σ (XR t ω) i j) := by
    have x_at := hX.adapted (inc t)
    let : MeasurableSpace Ω := FR t
    exact (σm j).comp x_at
  have cmZ (t : Icc a (r : ℝ)) (j : m) : @Measurable Ω ℝ (FR t) _ (fun ω => σ (ZR t ω) i j) := by
    have z_at := hZ.adapted (inc t)
    let : MeasurableSpace Ω := FR t
    exact (σm j).comp z_at
  have WRm (s : Icc a (r : ℝ)) (j : m) : Measurable (WR s · j) :=
    (wd.eval (inc s) j).mono (wd.pastLe _) le_rfl
  have Um (n : ℕ) : Measurable (U n) :=
    nativeEuler_window_sum_measurable r.2.1 (n + 1) WR WRm XR (fun x => σ x i)
      (fun s j => (cmX s j).mono (wd.pastLe (inc s)) le_rfl)
  have Vm (n : ℕ) : Measurable (V n) :=
    nativeEuler_window_sum_measurable r.2.1 (n + 1) WR WRm ZR (fun x => σ x i)
      (fun s j => (cmZ s j).mono (wd.pastLe (inc s)) le_rfl)
  have Ui (n : ℕ) : Integrable (fun ω => (U n ω) ^ 2) P :=
    (native_uniform_window_isometry P r.2.1 (Nat.succ_pos n) FR WR (wd.restrict l r)
        (fun k j ω => σ (XR (nativeUniformWindowTime r.2.1 (n + 1) k) ω) i j) C C0
        (fun k j => cmX _ j) (fun k j ω => σb _ j)).1
  have Vi (n : ℕ) : Integrable (fun ω => (V n ω) ^ 2) P :=
    (native_uniform_window_isometry P r.2.1 (Nat.succ_pos n) FR WR (wd.restrict l r)
        (fun k j ω => σ (ZR (nativeUniformWindowTime r.2.1 (n + 1) k) ω) i j) C C0
        (fun k j => cmZ _ j) (fun k j ω => σb _ j)).1
  have row_L2 {f : Ω → ℝ} (fm : Measurable f) (fi : Integrable (fun ω => (f ω) ^ 2) P)
    (g : Lp ℝ 2 P) : Integrable (fun ω => (f ω - g ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq (fm.aestronglyMeasurable.sub (Lp.aestronglyMeasurable g))).1
      (((memLp_two_iff_integrable_sq fm.aestronglyMeasurable).2 fi).sub (Lp.memLp g))
  have u0 := (Lp.aestronglyMeasurable u).aemeasurable
  have v0 := (Lp.aestronglyMeasurable v).aemeasurable
  obtain ⟨Qdi', Qdl'⟩ :=
    mean_square_sub P U V u v (fun n => (Um n).aemeasurable) (fun n => (Vm n).aemeasurable) u0
      v0 (fun n => row_L2 (Um n) (Ui n) u) (fun n => row_L2 (Vm n) (Vi n) v) ul vl
  have Qdi (n : ℕ) : Integrable (fun ω => (Q n ω - Q0 ω) ^ 2) P := Qdi' n
  have Qdl : Tendsto (fun n => ∫ ω, (Q n ω - Q0 ω) ^ 2 ∂P) atTop (𝓝 0) := Qdl'
  have exact_noise (n : ℕ) :
    Integrable (fun ω => (Q n ω) ^ 2) P ∧
      (∫ ω, (Q n ω) ^ 2 ∂P) =
        ∑ k ∈ range (n + 1), w n * ∫ ω, ∑ j, (sd (τ n k) j ω) ^ 2 ∂P := by
    have h :=
      native_uniform_window_isometry P r.2.1 (Nat.succ_pos n) FR WR (wd.restrict l r)
        (fun k j => sd (τ n k) j) (2 * C) (by positivity) (fun k j => sam _ j)
        (fun k j ω => scap _ j ω)
    have e (ω : Ω) :
      nativeAdaptedCurrent (fun k j => sd (τ n k) j)
          (fun k j z =>
            WR (nativeUniformWindowTime r.2.1 (n + 1) (k + 1)) z j -
              WR (nativeUniformWindowTime r.2.1 (n + 1) k) z j)
          (n + 1) ω =
        Q n ω := by
      simp only [nativeAdaptedCurrent, nativeAdaptedCell, nativePrefixUniformSum,
        nativeUniformWindowSum, U, V, Q, WR, τ, inc, l, nativeWindowRestriction,
        Function.comp_apply, sd, sub_mul, sum_sub_distrib]
    refine ⟨?_, ?_⟩
    · simp only [← e]
      exact h.1
    · simp only [← e]
      exact h.2
  let Bsum n := ∑ k ∈ range (n + 1), w n * B (nativeUniformWindowTime r.2.1 (n + 1) k)
  let Ssum n := ∑ k ∈ range (n + 1), w n * S (nativeUniformWindowTime r.2.1 (n + 1) k)
  have Db (n : ℕ) : (∫ ω, (D n ω) ^ 2 ∂P) ≤ T * Bsum n := by
    have ints : Integrable (fun ω => T * ∑ k ∈ range (n + 1), w n * (bd (τ n k) ω) ^ 2) P :=
      (integrable_finsetSum _ (fun k _ => (bi (τ n k)).const_mul (w n))).const_mul T
    have point (ω : Ω) : (D n ω) ^ 2 ≤ T * ∑ k ∈ range (n + 1), w n * (bd (τ n k) ω) ^ 2 :=
      nativeWeakWindow_uniform_drift_square r.2.1 n (fun k => bd (τ n k) ω)
    calc
      _ ≤ ∫ ω, T * ∑ k ∈ range (n + 1), w n * (bd (τ n k) ω) ^ 2 ∂P :=
        integral_mono (Di n) ints point
      _ = T * ∑ k ∈ range (n + 1), w n * ∫ ω, (bd (τ n k) ω) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum]
        · simp only [integral_const_mul]
        · exact fun k _ => (bi (τ n k)).const_mul _
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bdom (τ n k)) (w0 n)) T0
  have Qb (n : ℕ) : (∫ ω, (Q n ω) ^ 2 ∂P) ≤ Ssum n := by
    rw [(exact_noise n).2]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sdom (τ n k)) (w0 n)
  have Gh : ∀ᵐ ω ∂P, G ω = D0 ω + Real.sqrt 2 * Q0 ω := by
    filter_upwards [ue, ve] with ω he1 he2
    change X r ω i - Z r ω i = _
    dsimp only [D0, Q0]
    linarith only [he1, he2]
  have Gm : Measurable G :=
    ((measurable_pi_apply i).comp (Xg r)).sub ((measurable_pi_apply i).comp (Zg r))
  exact mean_square_envelope_of_approximation P G D0 Q0 D Q Gm Gh Di
    (fun n => (exact_noise n).1) Ddi Qdi Ddl Qdl T (B := Bsum) (S := Ssum) Db Qb
    (nativeWeakWindow_envelope_quadrature r.2.1 B Bc)
    (nativeWeakWindow_envelope_quadrature r.2.1 S Sc)

end C201.AppendixB.Path
