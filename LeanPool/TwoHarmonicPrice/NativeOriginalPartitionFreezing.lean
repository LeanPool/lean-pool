/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeUniformWindowFreezing

/-! # Summed same-driver physical freezing and past-test centering
Restriction to each window retains the identical reference sample, the
actual original trajectory and both original driver endpoint evaluations. -/
@[expose] public section

noncomputable section

open Finset Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal MeasureTheory InnerProductSpace

namespace C201.AppendixB.Path

/-- Physical inclusion of a subwindow in the original horizon. -/
def nativeWindowTimeInclusion {a b : ℝ} (l r : Icc a b) (s : Icc (l : ℝ) (r : ℝ)) : Icc a b :=
  ⟨s.val, l.property.1.trans s.property.1, s.property.2.trans r.property.2⟩

theorem native_window_time_inclusion_continuous {a b : ℝ} (l r : Icc a b) :
    Continuous (nativeWindowTimeInclusion l r) :=
  continuous_subtypeVal.subtype_mk _

/-- The actual same-sample window laws restrict, including past and both
exact old dates. The raw variance is not rescaled. -/
theorem NativeWindowDriverWitness.restrict {Ω ι : Type*} [M : MeasurableSpace Ω] {a b : ℝ}
    {P : Measure Ω} {F : Icc a b → MeasurableSpace Ω} {W : Icc a b → Ω → ι → ℝ}
    (D : NativeWindowDriverWitness P F W) (l r : Icc a b) :
    NativeWindowDriverWitness P (fun s => F (nativeWindowTimeInclusion l r s))
      (fun s => W (nativeWindowTimeInclusion l r s)) := by
  have m : Monotone (nativeWindowTimeInclusion l r) := fun _ _ h => h
  exact
    ⟨D.pastMono.comp m, fun s => D.pastLe _, fun s => D.eval _, fun _ _ h =>
      D.fresh _ _ (m h), fun _ _ h => D.axes _ _ (m h), fun _ _ h => D.oneInt _ _ (m h),
      fun _ _ h => D.mean _ _ (m h), fun _ _ h => D.twoInt _ _ (m h), fun _ _ h =>
      D.second _ _ (m h)⟩

private theorem window_test_square_dist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p q : Lp ℝ 2 P) : ‖p - q‖ ^ 2 = ∫ ω, (p ω - q ω) ^ 2 ∂P := by
  have t : ‖p - q‖ ^ 2 = ∫ ω, ((p - q) ω) ^ 2 ∂P := by
    simpa only [L2.inner_def, Real.inner_apply, pow_two] using
      (real_inner_self_eq_norm_sq (p - q)).symm
  exact
    t.trans
      (integral_congr_ae ((Lp.coeFn_sub p q).mono fun ω e => by dsimp only; rw [e]; rfl))

/-- Every original signed L² test measured at the actual left date
centers each sampled integral and its completed original L² reading.
This holds for each cell of a deterministic partition by restriction. -/
theorem native_uniform_window_past_test_center {Ω S ι : Type*} [M : MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (Cm : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j)) (C : ℝ) (Cp : 0 ≤ C)
    (Cb : ∀ x j, ‖σ x j‖ ≤ C) (u : Lp ℝ 2 P)
    (uL2 :
      Tendsto (fun n => ∫ ω, (nativeUniformWindowSum ab X σ W (n + 1) ω - u ω) ^ 2 ∂P) atTop
        (𝓝 0))
    (H : Ω → ℝ) (Hm : @Measurable Ω ℝ (F ⟨a, le_rfl, ab⟩) _ H) (Hi : MemLp H 2 P) :
    (∫ ω, H ω * u ω ∂P) = 0 := by
  classical
  let s : Icc a b := ⟨a, le_rfl, ab⟩
  let U n := nativeUniformWindowSum ab X σ W (n + 1)
  have Um (n : ℕ) : AEStronglyMeasurable (U n) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_fun_sum
    intro k _
    apply Finset.measurable_fun_sum
    intro j _
    let r := nativeUniformWindowTime ab (n + 1)
    exact
      ((Cm (r k) j).mono (D.pastLe (r k)) le_rfl).mul
        (((D.eval (r (k + 1)) j).mono (D.pastLe (r (k + 1))) le_rfl).sub
          ((D.eval (r k) j).mono (D.pastLe (r k)) le_rfl))
  have Ui (n : ℕ) : Integrable (fun ω => (U n ω) ^ 2) P :=
    (native_uniform_window_isometry P ab (Nat.succ_pos n) F W D
        (fun k j ω => σ (X (nativeUniformWindowTime ab (n + 1) k) ω) j) C Cp
        (fun k j => Cm _ j) (fun _ j ω => Cb _ j)).1
  let Mlp (n : ℕ) : MemLp (U n) 2 P := (memLp_two_iff_integrable_sq (Um n)).2 (Ui n)
  have cv : Tendsto (fun n => (Mlp n).toLp (U n)) atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have h := Metric.tendsto_nhds.mp uL2 (ε ^ 2) (sq_pos_of_pos ep)
    filter_upwards [h] with n hn
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) ep.le).mp
    rw [window_test_square_dist]
    have e : (∫ ω, (((Mlp n).toLp (U n)) ω - u ω) ^ 2 ∂P) = ∫ ω, (U n ω - u ω) ^ 2 ∂P :=
      integral_congr_ae ((Mlp n).coeFn_toLp.mono fun ω h => by dsimp only; rw [h])
    rw [e]
    have nonneg : 0 ≤ ∫ ω, (U n ω - u ω) ^ 2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
    change dist (∫ ω, (U n ω - u ω) ^ 2 ∂P) 0 < ε ^ 2 at hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg nonneg] at hn
  apply native_original_test_centered_at_L2_limit P U Mlp u cv H Hi
  intro n
  let t := nativeUniformWindowTime ab (n + 1)
  let A k j ω := σ (X (t k) ω) j
  let dW k j ω := W (t (k + 1)) ω j - W (t k) ω j
  have tm (k : ℕ) : t k ≤ t (k + 1) := by
    change (t k : ℝ) ≤ (t (k + 1) : ℝ)
    have pu (i : ℕ) : (t i : ℝ) = nativeUniformPhysicalDate a b (n + 1) (min i (n + 1)) := by
      calc
        (t i : ℝ) = (nativeUniformWindowTime ab (n + 1) (min i (n + 1)) : ℝ) := by
          simp only [t, nativeUniformWindowTime, min_assoc, min_self]
        _ = _ := native_uniform_window_time_val ab (Nat.succ_pos n) (min_le_right i _)
    rw [pu, pu]
    have q : ((min k (n + 1) : ℕ) : ℝ) ≤ ((min (k + 1) (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast min_le_min_right (n + 1) (Nat.le_succ k)
    unfold nativeUniformPhysicalDate
    exact
      add_le_add (le_refl a)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (sub_nonneg.mpr ab))
          (by positivity))
  have part (k : ℕ) :
    Integrable (fun ω => H ω * nativeAdaptedCell (A k) (dW k) ω) P ∧
      (∫ ω, H ω * nativeAdaptedCell (A k) (dW k) ω ∂P) = 0 := by
    exact
      native_adapted_cell_test_zero P (F (t k)) (D.pastLe (t k)) (A k) (dW k) H C (Cm (t k))
        (Hm.mono (D.pastMono (show s ≤ t k from (t k).property.1)) le_rfl)
        (Hi.integrable (by norm_num)) (fun j ω => Cb _ j)
        (fun j =>
          ((D.eval (t (k + 1)) j).mono (D.pastLe (t (k + 1))) le_rfl).sub
            ((D.eval (t k) j).mono (D.pastLe (t k)) le_rfl))
        (D.fresh _ _ (tm k)) (D.oneInt _ _ (tm k)) (D.mean _ _ (tm k))
  change (∫ ω, H ω * ∑ k ∈ range (n + 1), nativeAdaptedCell (A k) (dW k) ω ∂P) = 0
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun k _ => (part k).1)]
  exact sum_eq_zero (fun k _ => (part k).2)

/-- The expected full coefficient square discrepancy is uniformly small
on short physical windows, for the same original continuous sample paths
and the same actual bounded coefficient. -/
theorem native_original_coefficient_uniform_L2 {Ω S ι : Type*} [MeasurableSpace Ω]
    [TopologicalSpace S] [MeasurableSpace S] [Fintype ι] (P : Measure Ω) [IsFiniteMeasure P]
    {a b : ℝ} (X : Icc a b → Ω → S) (σ : S → ι → ℝ) (Xm : ∀ r, Measurable (X r))
    (σm : ∀ j, Measurable (fun x => σ x j)) (Xc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω))
    (σc : ∀ j, Continuous (fun x => σ x j)) (C : ℝ) (Cp : 0 ≤ C) (Cb : ∀ x j, ‖σ x j‖ ≤ C) :
    ∀ ε > 0,
      ∃ δ > 0,
        ∀ r s : Icc a b, dist r s < δ → (∫ ω, ∑ j, (σ (X r ω) j - σ (X s ω) j) ^ 2 ∂P) < ε := by
  intro ε ep
  by_contra! fail
  let mesh (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  have cases (n : ℕ) := fail (mesh n) (by dsimp [mesh]; positivity)
  choose r s rs er using cases
  have mesh0 : Tendsto mesh atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have lim :=
    native_original_coefficient_refinement_energy P (atTop : Filter ℕ) X σ Xm σm Xc σc C 1 Cp
      (by norm_num) Cb (fun _ => 1) (fun _ _ => 1) (fun n _ => r n) (fun n _ => s n) mesh
      (fun _ _ _ => zero_le_one) (fun _ => by simp) (fun n _ _ => (rs n).le) mesh0
  have c :
    Tendsto (fun n => ∫ ω, ∑ j, (σ (X (r n) ω) j - σ (X (s n) ω) j) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [sum_range_one, one_mul] using lim
  have ev := c.eventually (Iio_mem_nhds ep)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ev
  exact not_lt_of_ge (er n) (hn n le_rfl)

/-- The original trajectory or native driver, restricted to a subwindow
without resampling. -/
def nativeWindowRestriction {V : Type*} {a b : ℝ} (Z : Icc a b → V) (l r : Icc a b) :
    Icc (l : ℝ) (r : ℝ) → V :=
  Z ∘ nativeWindowTimeInclusion l r

private theorem physical_duration_sum (u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (u (k + 1) - u k)) = u n - u 0 := by
  induction n with
  | zero => simp
  | succ n h => rw [sum_range_succ, h]; ring

/-- One and the same family of actual original natural L² subwindow
readings has vanishing summed left-freezing error on partitions whose
physical mesh vanishes, and is centered against every original square
integrable test measurable at each old left date. No continuous-state
SDE equation, weighted cell independence, or path KL is assumed. -/
theorem native_partition_same_driver_freezing_and_center {Ω S ι : Type*}
    [M : MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] {a b : ℝ} (ab : a ≤ b)
    (F : Icc a b → MeasurableSpace Ω) (W : Icc a b → Ω → ι → ℝ)
    (D : NativeWindowDriverWitness P F W) (X : Icc a b → Ω → S) (σ : S → ι → ℝ)
    (Xm : ∀ r, Measurable (X r)) (σm : ∀ j, Measurable (fun x => σ x j))
    (Cm : ∀ r j, @Measurable Ω ℝ (F r) _ (fun ω => σ (X r ω) j))
    (Xc : ∀ᵐ ω ∂P, Continuous (fun r => X r ω)) (σc : ∀ j, Continuous (fun x => σ x j))
    (C : ℝ) (Cp : 0 ≤ C) (Cb : ∀ x j, ‖σ x j‖ ≤ C) (N : ℕ → ℕ) (τ : ℕ → ℕ → Icc a b)
    (mono : ∀ n, Monotone (τ n)) (mesh : ℕ → ℝ) (mesh0 : Tendsto mesh atTop (𝓝 0))
    (meshBound : ∀ n k, k < N n → ((τ n (k + 1) : ℝ) - (τ n k : ℝ)) ≤ mesh n) :
    ∃ u : ℕ → ℕ → Lp ℝ 2 P,
      (∀ n k,
          Tendsto
            (fun q =>
              ∫ ω,
                (nativeUniformWindowSum (mono n (Nat.le_succ k))
                      (nativeWindowRestriction X (τ n k) (τ n (k + 1))) σ
                      (nativeWindowRestriction W (τ n k) (τ n (k + 1))) (q + 1) ω -
                    u n k ω) ^
                  2 ∂P)
            atTop (𝓝 0)) ∧
        (∀ n k (H : Ω → ℝ),
            @Measurable Ω ℝ (F (τ n k)) _ H → MemLp H 2 P → (∫ ω, H ω * u n k ω ∂P) = 0) ∧
          Tendsto
            (fun n =>
              ∑ k ∈ range (N n),
                ∫ ω,
                  (u n k ω - ∑ j, σ (X (τ n k) ω) j * (W (τ n (k + 1)) ω j - W (τ n k) ω j)) ^
                    2 ∂P)
            atTop (𝓝 0) := by
  classical
  let l n k := τ n k
  let r n k := τ n (k + 1)
  let i n k := nativeWindowTimeInclusion (l n k) (r n k)
  let X' n k := nativeWindowRestriction X (l n k) (r n k)
  let W' n k := nativeWindowRestriction W (l n k) (r n k)
  let F' n k := fun s => F (i n k s)
  let ab' (n k : ℕ) : (l n k : ℝ) ≤ (r n k : ℝ) := mono n (Nat.le_succ k)
  have Cm' (n k : ℕ) (s : Icc (l n k : ℝ) (r n k : ℝ)) (j : ι) :
    @Measurable Ω ℝ (F' n k s) _ (fun ω => σ (X' n k s ω) j) := Cm (i n k s) j
  have localL2 (n k : ℕ) :
    ∃ u : Lp ℝ 2 P,
      Tendsto
        (fun q =>
          ∫ ω, (nativeUniformWindowSum (ab' n k) (X' n k) σ (W' n k) (q + 1) ω - u ω) ^ 2 ∂P)
        atTop (𝓝 0) :=
    (native_uniform_window_L2_integral P (ab' n k) (F' n k) (W' n k) (D.restrict _ _) (X' n k)
        σ (fun s => Xm (i n k s)) σm (Cm' n k)
        (Xc.mono fun ω h => h.comp (native_window_time_inclusion_continuous _ _)) σc C Cp
        Cb).exists
  choose u hu using localL2
  refine ⟨u, hu, ?_, ?_⟩
  · intro n k H Hm Hi
    exact
      native_uniform_window_past_test_center P (ab' n k) (F' n k) (W' n k) (D.restrict _ _)
        (X' n k) σ (Cm' n k) C Cp Cb (u n k) (hu n k) H Hm Hi
  · apply Metric.tendsto_nhds.mpr
    intro ε ep
    let T := b - a
    have T0 : 0 ≤ T := sub_nonneg.mpr ab
    let e := ε / (T + 1)
    have e0 : 0 < e := div_pos ep (by positivity)
    obtain ⟨δ, δp, δh⟩ :=
      native_original_coefficient_uniform_L2 P X σ Xm σm Xc σc C Cp Cb e e0
    filter_upwards [mesh0.eventually (Iio_mem_nhds δp)] with n hn
    let h k := (r n k : ℝ) - (l n k : ℝ)
    let Q (k : ℕ) :=
      ∫ ω, (u n k ω - ∑ j, σ (X (l n k) ω) j * (W (r n k) ω j - W (l n k) ω j)) ^ 2 ∂P
    have tq (k : ℕ) (hk : k < N n) : Q k ≤ h k * e := by
      have diff (s : Icc (l n k : ℝ) (r n k : ℝ)) : dist (i n k s) (l n k) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(s : ℝ) - (l n k : ℝ)| < δ
        rw [abs_of_nonneg (sub_nonneg.mpr s.property.1)]
        exact (sub_le_sub_right s.property.2 _).trans_lt ((meshBound n k hk).trans_lt hn)
      have E (s : Icc (l n k : ℝ) (r n k : ℝ)) :
        (∫ ω,
            ∑ j, (σ (X' n k s ω) j - σ (X' n k ⟨(l n k : ℝ), le_rfl, ab' n k⟩ ω) j) ^ 2 ∂P) ≤
          e :=
        (δh (i n k s) (l n k) (diff s)).le
      exact
        native_uniform_window_L2_left_freezing_bound P (ab' n k) (F' n k) (W' n k)
          (D.restrict _ _) (X' n k) σ (Cm' n k) C e Cp Cb E (u n k) (hu n k)
    have dur : (∑ k ∈ range (N n), h k) ≤ T := by
      change (∑ k ∈ range (N n), ((τ n (k + 1) : ℝ) - (τ n k : ℝ))) ≤ b - a
      rw [physical_duration_sum (fun k => (τ n k : ℝ)) (N n)]
      exact sub_le_sub (τ n (N n)).property.2 (τ n 0).property.1
    have bd : (∑ k ∈ range (N n), Q k) ≤ T * e := by
      calc
        _ ≤ ∑ k ∈ range (N n), h k * e := sum_le_sum fun k hk => tq k (mem_range.mp hk)
        _ = _ := by rw [← sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right dur e0.le
    have last : T * e < ε := by
      dsimp only [e]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith only [ep]
    change dist (∑ k ∈ range (N n), Q k) 0 < ε
    have nn : 0 ≤ ∑ k ∈ range (N n), Q k :=
      sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
    exact bd.trans_lt last

end C201.AppendixB.Path
