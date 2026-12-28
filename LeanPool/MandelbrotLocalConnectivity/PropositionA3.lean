/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LemmaA2
public import LeanPool.MandelbrotLocalConnectivity.CriticalOrbit

/-! # Proposition A.3 of [Jas26b]: cycles with multiplier close to `1`

`proposition_A_3`, `proposition_A_3'`. The second of three parts; the overview is in
`MLC/Identity.lean`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Ident
open Quad (Cycle)

/-! ## Proposition A.3. The mass estimate along a chain of forward images

`F_j = P^j ∘ Φ` on an open set `V`, `F_m` injective. In the paper (A.11) is stated for an inverse
branch `I` of `P^{-m}`
on `V`; there `Φ = I`. We also use `Φ` affine: then no inverse branch is needed. -/

section chain
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- the pull-back of Levin's differential under `P^j ∘ Φ` -/
noncomputable def AA (Φ : ℂ → ℂ) (j : ℕ) (x : ℂ) : ℂ :=
  B.Q ((f c)^[j] (Φ x)) * deriv ((f c)^[j] ∘ Φ) x ^ 2

open Quad Quad.Levin MeasureTheory in
theorem chain_defect (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hd : B.dmult = 0) {m : ℕ} {V : Set ℂ}
    (hV : IsOpen V)
    {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ V) (hinj : InjOn ((f c)^[m] ∘ Φ) V)
    (hpole : ∀ x ∈ V, (f c)^[m] (Φ x) ∉ range B.b) {ν : ℕ}
    (hν : ∀ z, ∑ j ∈ Finset.Icc 1 m, (((f c)^[j] ∘ Φ) '' V).indicator (fun _ => (1 : ℝ)) z ≤ ν) :
    ∃ G : ℂ → ℝ, IntegrableOn G V ∧ ∫ x in V, G x ≤ ν * (2 * π * Real.log ‖B.mult‖) ∧
      ∀ x ∈ V, 0 ≤ G x ∧ ∀ i k, i ≤ k → k ≤ m →
        ‖AA B Φ k x - AA B Φ i x‖ + ‖AA B Φ i x‖ - ‖AA B Φ k x‖ ≤ G x := by
  have hd' : (1 : ℂ) * (B.dmult / B.mult) = 0 := by rw [hd]; simp
  set D := B.levin h0 h1 1 hd' with hD
  have hQ : D.Q = B.Q := by rw [hD, B.levin_Q h0 h1 1 hd']; simp
  have hDb : D.b = B.b := rfl
  have hint0 : ∫ z, theta c D.Q z = 2 * π * Real.log ‖B.mult‖ := by
    have := (B.lemma_6_2_single h0 h1 hd').2.2
    rw [hD, B.levin_Q h0 h1 1 hd']; simpa using this
  set F : ℕ → ℂ → ℂ := fun j => (f c)^[j] ∘ Φ with hF
  have hVn : ∀ x ∈ V, V ∈ 𝓝 x := fun x hx => hV.mem_nhds hx
  have dF : ∀ j, ∀ x ∈ V, DifferentiableAt ℂ (F j) x := fun j x hx =>
    (differentiable_iterate c _ _).comp x (hΦ.differentiableAt (hVn x hx))
  have hcomp : ∀ j ≤ m, ∀ x, F m x = (f c)^[m - j] (F j x) := fun j hj x => by
    simp only [F, Function.comp_apply]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  have hstep : ∀ j, F (j + 1) = f c ∘ F j := fun j => by
    funext x; simp only [F, Function.comp_apply]; rw [Function.iterate_succ_apply']
  have finj : ∀ j ≤ m, InjOn (F j) V := fun j hj x hx y hy h => by
    refine hinj hx hy ?_
    change F m x = F m y
    rw [hcomp j hj, hcomp j hj, h]
  have dne : ∀ j ≤ m, ∀ x ∈ V, deriv (F j) x ≠ 0 := fun j hj x hx =>
    Koebe.deriv_ne_zero_of_injOn hV (fun y hy => (dF j y hy).differentiableWithinAt) (finj j hj) hx
  have hd1 : ∀ j, ∀ x ∈ V, deriv (F (j + 1)) x = 2 * F j x * deriv (F j) x := fun j x hx => by
    rw [hstep]; exact ((hasDerivAt_f c _).comp x (dF j x hx).hasDerivAt).deriv
  have hne : ∀ j < m, ∀ x ∈ V, F j x ≠ 0 := fun j hj x hx h => by
    refine dne (j + 1) hj x hx ?_
    rw [hd1 j x hx, h]; simp
  have hp : ∀ j ≤ m, ∀ x ∈ V, F j x ∉ range D.b := by
    rintro j hj x hx ⟨i, hi⟩
    obtain ⟨i', hi'⟩ := D.iterate_b i (m - j)
    refine hpole x hx ⟨i', ?_⟩
    change D.b i' = F m x
    rw [← hi', hi, ← hcomp j hj]
  set T : ℕ → ℂ → ℝ := fun j x => ‖deriv (F j) x‖ ^ 2 * theta c D.Q (F j x) with hT
  have hTn : ∀ j, 1 ≤ j → j ≤ m → ∀ x ∈ V, 0 ≤ T j x := fun j hj hjm x hx => by
    refine mul_nonneg (sq_nonneg _) (D.theta_nonneg ?_ (hp j hjm x hx))
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    intro h
    rw [hstep, Function.comp_apply, f_eq] at h
    exact hne i (by omega) x hx (by simpa using h)
  have hfd : ∀ j, ∀ x ∈ V, HasFDerivWithinAt (F j)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (F j) x)).restrictScalars ℝ) V x :=
    fun j x hx => ((dF j x hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hθ := D.integral_theta.1
  have hVm : MeasurableSet V := hV.measurableSet
  have hint : ∀ j ≤ m, IntegrableOn (T j) V := by
    intro j hj
    have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hVm (hfd j)
      (finj j hj) (theta c D.Q)).1 hθ.integrableOn
    simpa only [abs_det_smul, smul_eq_mul] using this
  have heq : ∀ j ≤ m, ∫ x in V, T j x = ∫ z in F j '' V, theta c D.Q z := by
    intro j hj
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hVm (hfd j) (finj j hj)]
    simp only [abs_det_smul, smul_eq_mul, T]
  have key : ∀ x ∈ V, ∀ k ≤ m, ∀ i ≤ k,
      ‖AA B Φ k x - AA B Φ i x‖ + ‖AA B Φ i x‖ - ‖AA B Φ k x‖ ≤ ∑ j ∈ Finset.Ioc i k, T j x := by
    intro x hx k hk i hik
    induction k, hik using Nat.le_induction with
    | base => simp
    | succ k hik ih =>
      have ih := ih (by omega)
      have st := D.one_step (w := F k x) (e := deriv (F k) x) (d := deriv (F (k + 1)) x)
        (hne k (by omega) x hx) (by have := hp (k + 1) hk x hx; rwa [hstep] at this) (hd1 k x hx)
      have e1 : f c (F k x) = F (k + 1) x := by rw [hstep]; rfl
      rw [e1, hQ] at st
      have st' : ‖AA B Φ (k + 1) x - AA B Φ k x‖ = ‖AA B Φ (k + 1) x‖ - ‖AA B Φ k x‖ + T (k + 1)
          x := by
        rw [hT]; rw [hQ]; exact st
      have tri : ‖AA B Φ (k + 1) x - AA B Φ i x‖ ≤ ‖AA B Φ (k + 1) x - AA B Φ k x‖ + ‖AA B Φ k x -
          AA B Φ i x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [Finset.sum_Ioc_succ_top (by omega)]
      linarith
  refine ⟨fun x => ∑ j ∈ Finset.Icc 1 m, T j x,
    integrable_finsetSum _ fun j hj => hint j (Finset.mem_Icc.1 hj).2, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [integral_finsetSum _ fun j hj => hint j (Finset.mem_Icc.1 hj).2,
      Finset.sum_congr rfl fun j hj => heq j (Finset.mem_Icc.1 hj).2, ← hint0]
    have hm : ∀ j ≤ m, MeasurableSet (F j '' V) := fun j hj =>
      hVm.image_of_continuousOn_injOn (fun x hx => (dF j x hx).continuousAt.continuousWithinAt)
          (finj j hj)
    have := D.sum_theta_le (m := m) (ν := ν) (E := fun j => F (j + 1) '' V)
      (fun j hj => hm _ hj) (fun z => by
        refine le_trans (le_of_eq ?_) (hν z)
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => (F j '' V).indicator (fun _ => (1 :
            ℝ)) z) 0 m 1]
        rfl)
    refine le_trans (le_of_eq ?_) this
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => ∫ z in F j '' V, theta c D.Q z) 0 m 1]
    rfl
  · exact Finset.sum_nonneg fun j hj => hTn j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 x hx
  · intro i k hik hk
    refine (key x hx k hk i hik).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ =>
      hTn j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2 x hx)
    intro j hj
    have := Finset.mem_Ioc.1 hj
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

end chain

/-! ## Limits of Levin's differentials ([Jas26b, Lemma 6.4] in the form used in A.3) -/

section pfrac
open Quad (tau0 tau1 rem cell ctr Cell)

/-- a sum of principal parts with one common double coefficient -/
noncomputable def pfr {κ : Type} [Fintype κ] (e : κ → ℂ) (w : ℂ) (a : κ → ℂ) (x : ℂ) : ℂ :=
  ∑ i, (w / (x - e i) ^ 2 + a i / (x - e i))

lemma pfr_split {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ → ℂ) (w : ℂ) (a : κ → ℂ) (i₀ : κ)
    (x : ℂ) :
    pfr e w a x = w / (x - e i₀) ^ 2 + a i₀ / (x - e i₀) + ∑ i ∈ Finset.univ.erase i₀, rem (e i)
        w (a i) x +
      (∑ i ∈ Finset.univ.erase i₀, tau0 (e i) w (a i) + (∑ i ∈ Finset.univ.erase i₀, tau1 (e i)
          w (a i)) * x) := by
  have : ∑ i ∈ Finset.univ.erase i₀, rem (e i) w (a i) x = ∑ i ∈ Finset.univ.erase i₀,
      (w / (x - e i) ^ 2 + a i / (x - e i))
      - (∑ i ∈ Finset.univ.erase i₀, tau0 (e i) w (a i) + (∑ i ∈ Finset.univ.erase i₀, tau1 (e i)
          w (a i)) * x) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; rfl
  rw [pfr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), this]; ring

/-- separated points: the sum of `|e|^{-3}` is bounded -/
lemma exists_cube {σ : ℝ} (hσ : 0 < σ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (e : κ → ℂ) (i₀ : κ),
    e i₀ = 0 → (∀ i k, i ≠ k → σ ≤ ‖e i - e k‖) → ∑ i ∈ Finset.univ.erase i₀, 1 / ‖e i‖ ^ 3 ≤ K :=
        by
  set h := σ / 4 with hh
  have hh0 : 0 < h := by positivity
  refine ⟨∑' k : Cell, (2 / h) ^ 3 * (1 / ‖k‖ ^ 3), tsum_nonneg fun k => by positivity, ?_⟩
  intro κ _ _ e i₀ h0 hs
  have hge : ∀ i ∈ Finset.univ.erase i₀, 4 * h ≤ ‖e i‖ := fun i hi => by
    have := hs i i₀ (Finset.ne_of_mem_erase hi); rw [h0, sub_zero] at this; linarith
  have hinj : InjOn (fun i => cell h (e i)) (Finset.univ.erase i₀ : Finset κ) := by
    intro i _ k _ hik
    by_contra hne
    have h1 := Quad.dist_ctr_cell hh0 (e i)
    have h2 := Quad.dist_ctr_cell hh0 (e k)
    have hik : cell h (e i) = cell h (e k) := hik
    rw [← hik, norm_sub_rev] at h2
    have h3 := hs i k hne
    have h4 := norm_sub_le_norm_sub_add_norm_sub (e i) (ctr h (cell h (e i))) (e k)
    linarith
  have hsum : Summable fun k : Cell => (2 / h) ^ 3 * (1 / ‖k‖ ^ 3) := Quad.summable_cell.mul_left _
  calc _ ≤ ∑ i ∈ Finset.univ.erase i₀, (2 / h) ^ 3 * (1 / ‖cell h (e i)‖ ^ 3) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := hge i hi
        have h1 := Quad.dist_ctr_cell hh0 (e i)
        have h2 := Quad.norm_ctr_ge hh0 (cell h (e i))
        have h3 : ‖ctr h (cell h (e i))‖ ≤ ‖e i‖ + ‖e i - ctr h (cell h (e i))‖ := by
          have := norm_sub_norm_le (ctr h (cell h (e i))) (e i); rw [norm_sub_rev] at this; linarith
        have h4 : h * ‖cell h (e i)‖ ≤ 2 * ‖e i‖ := by linarith
        have h5 : 0 < ‖cell h (e i)‖ := by
          rw [norm_pos_iff]; intro hz
          rw [hz] at h1
          have : ctr h 0 = 0 := by simp [ctr, Complex.ext_iff]
          rw [this, sub_zero] at h1; linarith
        have h6 : 0 < ‖e i‖ := by linarith
        have h7 : (2 / h) ^ 3 * (1 / ‖cell h (e i)‖ ^ 3) = 1 / (h * ‖cell h (e i)‖ / 2) ^ 3 :=
            by field_simp
        rw [h7]
        refine one_div_le_one_div_of_le (by positivity) ?_
        gcongr; linarith
    _ = ∑ k ∈ (Finset.univ.erase i₀).image fun i => cell h (e i), (2 / h) ^ 3 * (1 / ‖k‖ ^ 3) :=
        (Finset.sum_image (f := fun k : Cell => (2 / h) ^ 3 * (1 / ‖k‖ ^ 3)) hinj).symm
    _ ≤ _ := hsum.sum_le_tsum _ fun k _ => by positivity

/-- the sum of the remainders grows at most like `|x|⁴`, away from the poles -/
lemma exists_core {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (κ : Type) [Fintype κ]
    [DecidableEq κ]
    (e : κ → ℂ) (i₀ : κ) (w : ℂ) (a : κ → ℂ), e i₀ = 0 → (∀ i k, i ≠ k → σ ≤ ‖e i - e k‖)
        → ‖w‖ ≤ 1 → (∀ i, ‖a i‖ ≤ C) →
    ∀ (x : ℂ) (d : ℝ), 0 < d → d ≤ 1 → (∀ i, i ≠ i₀ → d ≤ ‖x - e i‖) →
      ‖∑ i ∈ Finset.univ.erase i₀, rem (e i) w (a i) x‖ ≤ M * (1 + ‖x‖) ^ 4 / d ^ 2 := by
  obtain ⟨K, hK, hKs⟩ := exists_cube hσ
  set D : ℝ := 8 * (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)) + (8 + 2 * C) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * K, by positivity, ?_⟩
  intro κ _ _ e i₀ w a h0 hs hw ha x d hd hd1 hx
  set R := 1 + ‖x‖ with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [norm_nonneg x]
  have hd2 : (1 : ℝ) ≤ 1 / d ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (norm_sum_le _ _).trans ?_
  have term : ∀ i ∈ Finset.univ.erase i₀, ‖rem (e i) w (a i) x‖ ≤ D * R ^ 4 / d ^ 2 * (1 / ‖e i‖ ^
      3) := by
    intro i hi
    have hi' := Finset.ne_of_mem_erase hi
    have hge : σ ≤ ‖e i‖ := by have := hs i i₀ hi'; rwa [h0, sub_zero] at this
    have he0 : 0 < ‖e i‖ := by linarith
    have hxi := hx i hi'
    by_cases h2 : 2 * R ≤ ‖e i‖
    · refine (Quad.norm_rem_le (by linarith : 0 < R) hw (ha i) (by linarith) h2).trans ?_
      rw [div_eq_mul_one_div]
      gcongr
      have h5 : 8 * R + 2 * C * R ^ 2 ≤ (8 + 2 * C) * R ^ 4 := by
        have a1 : R ≤ R ^ 4 := by simpa using pow_le_pow_right₀ hR1 (by norm_num : 1 ≤ 4)
        have a2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
        nlinarith
      calc _ ≤ (8 + 2 * C) * R ^ 4 := h5
        _ ≤ D * R ^ 4 := by gcongr; rw [hD]; have : 0 ≤ 8 * (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^
            3 + C / σ ^ 2)) := by positivity
                            linarith
        _ ≤ D * R ^ 4 / d ^ 2 := by rw [div_eq_mul_one_div]; exact
              le_mul_of_one_le_right (by positivity) hd2
    · push Not at h2
      have b : ‖rem (e i) w (a i) x‖ ≤ (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2))
          * R / d ^ 2 := by
        have t1 : ‖w / (x - e i) ^ 2‖ ≤ 1 / d ^ 2 := by rw [norm_div, norm_pow]; gcongr
        have t2 : ‖a i / (x - e i)‖ ≤ C / d ^ 2 := by
          rw [norm_div]
          have := ha i
          have hd3 : d ^ 2 ≤ ‖x - e i‖ := by nlinarith
          gcongr
        have t3 : ‖tau0 (e i) w (a i)‖ ≤ 1 / σ ^ 2 + C / σ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_div, norm_div, norm_pow]; have := ha i; gcongr
        have t4 : ‖tau1 (e i) w (a i)‖ ≤ 2 / σ ^ 3 + C / σ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat]; have := ha i
          gcongr; linarith
        have t5 : ‖rem (e i) w (a i) x‖ ≤ 1 / d ^ 2 + C / d ^ 2 + ((1 / σ ^ 2 + C / σ)
            + (2 / σ ^ 3 + C / σ ^ 2) * R) := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
            ((norm_add_le _ _).trans (add_le_add t3 ?_)))
          rw [norm_mul]; gcongr; linarith
        refine t5.trans ?_
        have e1 : (1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)) * R / d ^ 2 =
          (1 + C) * R * (1 / d ^ 2) + ((1 / σ ^ 2 + C / σ) * R + (2 / σ ^ 3 + C / σ ^ 2) * R)
              * (1 / d ^ 2) := by ring
        rw [e1]
        refine add_le_add ?_ ?_
        · calc 1 / d ^ 2 + C / d ^ 2 = (1 + C) * 1 * (1 / d ^ 2) := by ring
            _ ≤ _ := by gcongr
        · calc _ ≤ (1 / σ ^ 2 + C / σ) * R + (2 / σ ^ 3 + C / σ ^ 2) * R := by
                gcongr; exact le_mul_of_one_le_right (by positivity) hR1
            _ ≤ _ := le_mul_of_one_le_right (by positivity) hd2
      refine b.trans ?_
      have h3 : 1 ≤ (2 * R) ^ 3 * (1 / ‖e i‖ ^ 3) := by
        rw [mul_one_div, ← div_pow]; exact one_le_pow₀ ((one_le_div he0).2 h2.le)
      set E := 1 + C + (1 / σ ^ 2 + C / σ + 2 / σ ^ 3 + C / σ ^ 2)
      have hE : 0 ≤ E := by positivity
      calc E * R / d ^ 2 ≤ E * R / d ^ 2 * ((2 * R) ^ 3 * (1 / ‖e i‖ ^ 3)) :=
          le_mul_of_one_le_right (by positivity) h3
        _ = 8 * E * R ^ 4 / d ^ 2 * (1 / ‖e i‖ ^ 3) := by ring
        _ ≤ _ := by gcongr; rw [hD]; linarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  calc _ ≤ D * R ^ 4 / d ^ 2 * K := by gcongr; exact hKs κ e i₀ h0 hs
    _ = _ := by ring

end pfrac

section plim
open Quad (tau0 tau1 rem)
variable {ι : Type*} {𝒰 : Ultrafilter ι} {κ : ι → Type} [∀ n, Fintype (κ n)]

lemma diff_term (w a e : ℂ) {x : ℂ} (h : x - e ≠ 0) :
    DifferentiableAt ℂ (fun x => w / (x - e) ^ 2 + a / (x - e)) x := by
  have h1 : DifferentiableAt ℂ (fun x : ℂ => x - e) x := by fun_prop
  exact ((differentiableAt_const w).div (h1.pow 2) (pow_ne_zero 2 h)).add ((differentiableAt_const
      a).div h1 h)

/-- `q` is the limit of the sums `pfr` divided by `N ≥ 1`, off the limit set `S` of the poles. -/
structure PLim (𝒰 : Ultrafilter ι) (e : ∀ n, κ n → ℂ) (w : ι → ℂ) (a : ∀ n, κ n → ℂ) (S : Set ℂ)
    (σ : ℝ)
    (N : ι → ℝ) (q : ℂ → ℂ) : Prop where
  one_le : ∀ n, 1 ≤ N n
  diff : DifferentiableOn ℂ q Sᶜ
  conv : TendstoLocallyUniformlyOn (fun n x => pfr (e n) (w n) (a n) x / N n) q 𝒰 Sᶜ
  growth : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∉ S, ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ s ∈ S, d ≤ ‖x - s‖) →
    ‖q x‖ ≤ M * (1 + ‖x‖) ^ 4 / d ^ 2
  pole : ∀ b ∈ S, ∀ i : ∀ n, κ n, Tendsto (fun n => e n (i n)) 𝒰 (𝓝 b) → ∃ h : ℂ → ℂ,
    DifferentiableOn ℂ h (ball b (σ / 4)) ∧ (∀ x ∈ ball b (σ / 4), x ≠ b → h x = (x - b)
        ^ 2 * q x) ∧
    Tendsto (fun n => w n / N n) 𝒰 (𝓝 (h b)) ∧ Tendsto (fun n => a n (i n) / N n) 𝒰 (𝓝 (deriv h b))
  affine : Tendsto N 𝒰 atTop → ∃ t₀ t₁ : ℂ, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧ ∀ x ∉ S, q x = t₀ + t₁ * x

private lemma extend_limit_at_pole {e : ∀ n, κ n → ℂ} {w : ι → ℂ}
    {a : ∀ n, κ n → ℂ} {S : Set ℂ} {N : ι → ℝ} {q : ℂ → ℂ} {σ M C : ℝ}
    (hσ : 0 < σ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : ∀ n, ∀ i k, i ≠ k → σ ≤ ‖e n i - e n k‖)
    (hSs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖)
    (hb1 : ∀ n x d, 0 < d → d ≤ 1 → (∀ i, d ≤ ‖x - e n i‖) →
      ‖pfr (e n) (w n) (a n) x / N n‖ ≤ (M + C + 2) * (1 + ‖x‖) ^ 4 / d ^ 2)
    (hpt : ∀ x ∉ S, Tendsto (fun n => pfr (e n) (w n) (a n) x / N n) 𝒰 (𝓝 (q x)))
    {b : ℂ} (hb : b ∈ S) (i : ∀ n, κ n) (hi : Tendsto (fun n => e n (i n)) 𝒰 (𝓝 b)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball b (σ / 4)) ∧
      (∀ x ∈ ball b (σ / 4), x ≠ b → h x = (x - b) ^ 2 * q x) ∧
      Tendsto (fun n => w n / N n) 𝒰 (𝓝 (h b)) ∧
      Tendsto (fun n => a n (i n) / N n) 𝒰 (𝓝 (deriv h b)) := by
  classical
  set P : ι → ℂ → ℂ := fun n x => pfr (e n) (w n) (a n) x
  set r := σ / 4 with hr
  have hr0 : 0 < r := by positivity
  set h : ι → ℂ → ℂ := fun n x => (w n + a n (i n) * (x - e n (i n)) + (x - e n (i n)) ^ 2 *
    ∑ k ∈ Finset.univ.erase (i n), (w n / (x - e n k) ^ 2 + a n k / (x - e n k))) / N n with hh
  have heq : ∀ n x, x ≠ e n (i n) → h n x = (x - e n (i n)) ^ 2 * (P n x / N n) := by
    intro n x hx
    have h1 := sub_ne_zero.2 hx
    have : P n x = (w n / (x - e n (i n)) ^ 2 + a n (i n) / (x - e n (i n))) +
        ∑ k ∈ Finset.univ.erase (i n), (w n / (x - e n k) ^ 2 + a n k / (x - e n k)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    simp only [h]
    rw [this]; field_simp
  have hnear : ∀ᶠ n in 𝒰, ‖e n (i n) - b‖ < r / 2 := by
    have := Metric.tendsto_nhds.1 hi (r / 2) (by positivity)
    simpa [dist_eq_norm] using this
  have hfar : ∀ᶠ n in 𝒰, ∀ x, ‖x - b‖ ≤ r → ∀ k, k ≠ i n → r ≤ ‖x - e n k‖ := by
    filter_upwards [hnear] with n hn x hx k hk
    have h1 := hs n k (i n) hk
    have h2 : ‖e n k - e n (i n)‖ ≤ ‖x - e n k‖ + ‖x - b‖ + ‖e n (i n) - b‖ := by
      calc _ = ‖-(x - e n k) + (x - b) - (e n (i n) - b)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw
            [norm_neg])) le_rfl)
    linarith
  have hdh : ∀ᶠ n in 𝒰, ∀ x, ‖x - b‖ ≤ r → DifferentiableAt ℂ (h n) x := by
    filter_upwards [hfar] with n hn x hx
    refine DifferentiableAt.div_const (DifferentiableAt.add (by fun_prop) (DifferentiableAt.mul
        (by fun_prop)
      (DifferentiableAt.fun_sum fun k hk => ?_))) _
    have := hn x hx k (Finset.ne_of_mem_erase hk)
    have : x - e n k ≠ 0 := norm_pos_iff.1 (by linarith)
    exact diff_term _ _ _ this
  set d := min 1 (r / 2)
  have hd : 0 < d := by positivity
  set K := (2 * r) ^ 2 * ((M + C + 2) * (1 + (‖b‖ + r)) ^ 4 / d ^ 2)
  have hbd : ∀ᶠ n in 𝒰, ∀ x ∈ closedBall b r, ‖h n x‖ ≤ K := by
    filter_upwards [hnear, hfar, hdh] with n h1 h2 h3 x hx
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball b r) isBounded_ball ?_ ?_
      (by rw [closure_ball b hr0.ne']; exact hx)
    · refine ⟨fun y hy => (h3 y (by rw [← dist_eq_norm]; exact (mem_ball.1
        hy).le)).differentiableWithinAt, ?_⟩
      rw [closure_ball b hr0.ne']
      exact fun y hy => (h3 y (by rw [← dist_eq_norm]; exact hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [frontier_ball b hr0.ne', mem_sphere, dist_eq_norm] at hy
      have h4 : r / 2 ≤ ‖y - e n (i n)‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub y (e n (i n)) b; linarith
      have h5 : ‖y - e n (i n)‖ ≤ 2 * r := by
        have := norm_sub_le_norm_sub_add_norm_sub y b (e n (i n)); rw [norm_sub_rev b]
            at this; linarith
      rw [heq n y (fun h => by rw [h, sub_self, norm_zero] at h4; linarith), norm_mul, norm_pow]
      have h6 : ‖y‖ ≤ ‖b‖ + r := by have := norm_sub_norm_le y b; linarith
      refine mul_le_mul (by gcongr) ((hb1 n y d hd (min_le_left _ _) fun k => ?_).trans (by
          gcongr))
        (norm_nonneg _) (by positivity)
      by_cases hk : k = i n
      · rw [hk]; exact (min_le_right _ _).trans h4
      · exact (min_le_right _ _).trans (by linarith [h2 y hy.le k hk])
  obtain ⟨g, hg, hgc⟩ := montel (𝒰 := 𝒰) (isOpen_ball (x := b) (ε := r)) (F := h) (by
    intro x hx
    obtain ⟨s, hs0, hs'⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    refine ⟨s, hs0, K, ?_⟩
    filter_upwards [hbd, hdh] with n h1 h2
    refine ⟨fun y hy => (h2 y ?_).differentiableWithinAt, fun y hy => h1 y
        (ball_subset_closedBall (hs' hy))⟩
    have := hs' hy; rw [mem_ball, dist_eq_norm] at this; exact this.le)
  have hbb : b ∈ ball b r := mem_ball_self hr0
  have hib : Tendsto (fun n => e n (i n)) 𝒰 (𝓝[ball b r] b) :=
    tendsto_nhdsWithin_iff.2 ⟨hi, hi.eventually (isOpen_ball.mem_nhds hbb)⟩
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · intro x hx hxb
    have hxS : x ∉ S := fun hxS => by
      have h1 := hSs x hxS b hb hxb
      rw [mem_ball, dist_eq_norm] at hx; linarith
    have h1 : Tendsto (fun n => (x - e n (i n)) ^ 2 * (P n x / N n)) 𝒰 (𝓝 ((x - b) ^ 2 * q x)) :=
      ((tendsto_const_nhds.sub hi).pow 2).mul (hpt x hxS)
    refine tendsto_nhds_unique (hgc.tendsto_at hx) (h1.congr' ?_)
    filter_upwards [hi.eventually (isOpen_ne.mem_nhds (Ne.symm hxb))] with n hn
    exact (heq n x (Ne.symm hn)).symm
  · have := hgc.tendsto_comp (hg.continuousOn b hbb) hbb hib
    refine this.congr fun n => ?_
    simp [h]
  · have h1 : TendstoLocallyUniformlyOn (fun n => deriv (h n)) (deriv g) 𝒰 (ball b r) := by
      refine hgc.deriv ?_ isOpen_ball
      filter_upwards [hdh] with n hn x hx
      rw [mem_ball, dist_eq_norm] at hx
      exact (hn x hx.le).differentiableWithinAt
    have := h1.tendsto_comp ((hg.deriv isOpen_ball).continuousOn b hbb) hbb hib
    refine this.congr' ?_
    filter_upwards [hfar, hnear] with n hn hn'
    have h2 : DifferentiableAt ℂ (fun x => ∑ k ∈ Finset.univ.erase (i n), (w n / (x - e n k)
        ^ 2 + a n k / (x - e n k)))
        (e n (i n)) := by
      refine DifferentiableAt.fun_sum fun k hk => ?_
      have := hn (e n (i n)) (by linarith) k (Finset.ne_of_mem_erase hk)
      have : e n (i n) - e n k ≠ 0 := norm_pos_iff.1 (by linarith)
      exact diff_term _ _ _ this
    have h3 := (hasDerivAt_id (e n (i n))).sub_const (e n (i n))
    have h4 := ((((h3.const_mul (a n (i n))).const_add (w n)).add ((h3.pow 2).mul
        h2.hasDerivAt)).div_const (N n : ℂ))
    have h5 := h4.deriv
    simp only [id, sub_self, Pi.pow_apply] at h5
    rw [show deriv (h n) (e n (i n)) = _ from h5]
    simp

theorem exists_plim {e : ∀ n, κ n → ℂ} {w : ι → ℂ} {a : ∀ n, κ n → ℂ} {S : Set ℂ} {σ C : ℝ}
    (hσ : 0 < σ)
    (hC : 0 ≤ C) (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0) (hs : ∀ n, ∀ i k, i ≠ k → σ ≤ ‖e n i -
        e n k‖)
    (hw : ∀ n, ‖w n‖ ≤ 1) (ha : ∀ n i, ‖a n i‖ ≤ C) (hS : IsClosed S) (hSs : ∀ x ∈ S, ∀ y ∈ S,
        x ≠ y → σ ≤ ‖x - y‖)
    (hc : LocConv (𝒰 : Filter ι) (fun n => range (e n)) S) : ∃ N q, PLim 𝒰 e w a S σ N q := by
  classical
  obtain ⟨M, hM, hcore⟩ := exists_core hσ hC
  set T0 : ι → ℂ := fun n => ∑ i ∈ Finset.univ.erase (i₀ n), tau0 (e n i) (w n) (a n i)
  set T1 : ι → ℂ := fun n => ∑ i ∈ Finset.univ.erase (i₀ n), tau1 (e n i) (w n) (a n i)
  set N : ι → ℝ := fun n => max 1 (max ‖T0 n‖ ‖T1 n‖)
  have hN1 : ∀ n, 1 ≤ N n := fun n => le_max_left _ _
  have hN0 : ∀ n, ‖T0 n‖ ≤ N n := fun n => (le_max_left _ _).trans (le_max_right _ _)
  have hN2 : ∀ n, ‖T1 n‖ ≤ N n := fun n => (le_max_right _ _).trans (le_max_right _ _)
  have hNn : ∀ n, ‖(N n : ℂ)‖ = N n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hN1 n))]
  set P : ι → ℂ → ℂ := fun n x => pfr (e n) (w n) (a n) x
  have hsplit : ∀ n x, P n x = w n / x ^ 2 + a n (i₀ n) / x +
      ∑ i ∈ Finset.univ.erase (i₀ n), rem (e n i) (w n) (a n i) x + (T0 n + T1 n * x) :=
          fun n x => by
    have := pfr_split (e n) (w n) (a n) (i₀ n) x
    rwa [h0 n, sub_zero] at this
  -- the part without the affine term
  have hb0 : ∀ n x d, 0 < d → d ≤ 1 → (∀ i, d ≤ ‖x - e n i‖) →
      ‖P n x - (T0 n + T1 n * x)‖ ≤ (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 := by
    intro n x d hd hd1 hx
    have hx0 : d ≤ ‖x‖ := by simpa [h0 n] using hx (i₀ n)
    have h1 := hcore (κ n) (e n) (i₀ n) (w n) (a n) (h0 n) (hs n) (hw n) (ha n) x d hd hd1 fun i _
        => hx i
    have hR : 1 ≤ (1 + ‖x‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg x])
    have t1 : ‖w n / x ^ 2‖ ≤ 1 / d ^ 2 := by rw [norm_div, norm_pow]; have := hw n; gcongr
    have t2 : ‖a n (i₀ n) / x‖ ≤ C / d ^ 2 := by
      rw [norm_div]; have := ha n (i₀ n); have : d ^ 2 ≤ ‖x‖ := by nlinarith
      gcongr
    rw [hsplit, add_sub_cancel_right]
    calc _ ≤ 1 / d ^ 2 + C / d ^ 2 + M * (1 + ‖x‖) ^ 4 / d ^ 2 :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) h1)
      _ = (1 + C) * 1 / d ^ 2 + M * (1 + ‖x‖) ^ 4 / d ^ 2 := by ring
      _ ≤ (1 + C) * (1 + ‖x‖) ^ 4 / d ^ 2 + M * (1 + ‖x‖) ^ 4 / d ^ 2 := by gcongr
      _ = _ := by ring
  have hb1 : ∀ n x d, 0 < d → d ≤ 1 → (∀ i, d ≤ ‖x - e n i‖) →
      ‖P n x / N n‖ ≤ (M + C + 2) * (1 + ‖x‖) ^ 4 / d ^ 2 := by
    intro n x d hd hd1 hx
    have h1 := hb0 n x d hd hd1 hx
    have hN := hN1 n
    have hN' : 0 < N n := by linarith
    have hR : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hd2 : (1 : ℝ) ≤ 1 / d ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [norm_div, hNn, div_le_iff₀ hN']
    have h2 : ‖T0 n + T1 n * x‖ ≤ (1 + ‖x‖) * N n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]; have := hN0 n; have := mul_le_mul_of_nonneg_right (hN2 n) (norm_nonneg x);
          nlinarith
    have h3 : ‖P n x‖ ≤ ‖P n x - (T0 n + T1 n * x)‖ + ‖T0 n + T1 n * x‖ := by
      simpa using norm_add_le (P n x - (T0 n + T1 n * x)) (T0 n + T1 n * x)
    have h4 : (1 + ‖x‖) ≤ (1 + ‖x‖) ^ 4 / d ^ 2 := by
      calc (1 + ‖x‖) ≤ (1 + ‖x‖) ^ 4 := by simpa using pow_le_pow_right₀ hR (by norm_num : 1 ≤ 4)
        _ ≤ _ := by rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right (by positivity) hd2
    have h5 : (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 ≤ (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 * N n :=
      le_mul_of_one_le_right (by positivity) hN
    calc _ ≤ (M + C + 1) * (1 + ‖x‖) ^ 4 / d ^ 2 * N n + (1 + ‖x‖) ^ 4 / d ^ 2 * N n := by
          refine h3.trans (add_le_add (h1.trans h5) (h2.trans ?_)); gcongr
      _ = _ := by ring
  -- distance to the poles
  have hdist : ∀ x : ℂ, ∀ d ε : ℝ, 0 < d → 0 < ε → ε < d → (∀ s ∈ S, d ≤ ‖x - s‖) → ∀ᶠ n in 𝒰,
      ∀ i, d - ε ≤ ‖x - e n i‖ := by
    intro x d ε hd hε hεd hx
    filter_upwards [hc (‖x‖ + d) ε hε] with n hn i
    by_contra hlt
    push Not at hlt
    have h1 : ‖e n i‖ ≤ ‖x‖ + d := by
      have := norm_sub_norm_le (e n i) x; rw [norm_sub_rev] at this; linarith
    obtain ⟨y, hy, hy'⟩ := hn.1 _ (mem_range_self i) h1
    have h2 := hx y hy
    have h3 := norm_sub_le_norm_sub_add_norm_sub x (e n i) y
    linarith
  have hopen : IsOpen Sᶜ := hS.isOpen_compl
  have hsep : ∀ x ∈ Sᶜ, ∃ δ > 0, δ ≤ 1 ∧ ∀ s ∈ S, 3 * δ ≤ ‖x - s‖ := by
    intro x hx
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hopen x hx
    refine ⟨min 1 (r / 3), by positivity, min_le_left _ _, fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    have : s ∈ ball x r := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith [min_le_right 1 (r
      / 3)]
    exact hr' this hs
  have dP : ∀ n, ∀ x, (∀ i, x ≠ e n i) → DifferentiableAt ℂ (fun x => P n x / N n) x := by
    intro n x hx
    refine DifferentiableAt.div_const (DifferentiableAt.fun_sum fun i _ => ?_) _
    have := sub_ne_zero.2 (hx i)
    exact diff_term _ _ _ this
  obtain ⟨q, hq, hqc⟩ := montel (𝒰 := 𝒰) hopen (F := fun n x => P n x / N n) (by
    intro x hx
    obtain ⟨δ, hδ, hδ1, hδs⟩ := hsep x hx
    refine ⟨δ, hδ, (M + C + 2) * (1 + (‖x‖ + 1)) ^ 4 / δ ^ 2, ?_⟩
    filter_upwards [hdist x (3 * δ) δ (by positivity) hδ (by linarith) hδs] with n hn
    have hy : ∀ y ∈ ball x δ, ∀ i, δ ≤ ‖y - e n i‖ := by
      intro y hy i
      rw [mem_ball, dist_eq_norm] at hy
      have h1 := norm_sub_le_norm_sub_add_norm_sub x y (e n i)
      rw [norm_sub_rev x y] at h1
      linarith [hn i]
    refine ⟨fun y hy' => (dP n y fun i h => ?_).differentiableWithinAt, fun y hy' => ?_⟩
    · have := hy y hy' i; rw [h, sub_self, norm_zero] at this; linarith
    · refine (hb1 n y δ hδ hδ1 (hy y hy')).trans ?_
      rw [mem_ball, dist_eq_norm] at hy'
      have : ‖y‖ ≤ ‖x‖ + 1 := by have := norm_sub_norm_le y x; linarith
      gcongr)
  have hpt : ∀ x ∉ S, Tendsto (fun n => P n x / N n) 𝒰 (𝓝 (q x)) := fun x hx => hqc.tendsto_at hx
  refine ⟨N, q, hN1, hq, hqc, ⟨4 * (M + C + 2), by positivity, ?_⟩, ?_, ?_⟩
  · intro x hx d hd hd1 hds
    refine le_of_tendsto (hpt x hx).norm ?_
    filter_upwards [hdist x d (d / 2) hd (by positivity) (by linarith) hds] with n hn
    refine (hb1 n x (d / 2) (by positivity) (by linarith) fun i => by linarith [hn i]).trans
        (le_of_eq ?_)
    ring
  · intro b hb i hi
    exact extend_limit_at_pole hσ hM hC hs hSs hb1 hpt hb i hi
  · intro hNt
    obtain ⟨t₀, ht₀, -⟩ := exists_lim (𝒰 := 𝒰) (u := fun n => T0 n / N n) (B := 1)
        (Eventually.of_forall fun n => by
      rw [norm_div, hNn]; exact div_le_one_of_le₀ (hN0 n) (zero_le_one.trans (hN1 n)))
    obtain ⟨t₁, ht₁, -⟩ := exists_lim (𝒰 := 𝒰) (u := fun n => T1 n / N n) (B := 1)
        (Eventually.of_forall fun n => by
      rw [norm_div, hNn]; exact div_le_one_of_le₀ (hN2 n) (zero_le_one.trans (hN1 n)))
    refine ⟨t₀, t₁, ?_, fun x hx => ?_⟩
    · by_contra hcon
      push Not at hcon
      rw [hcon.1] at ht₀; rw [hcon.2] at ht₁
      have h1 := Metric.tendsto_nhds.1 ht₀ 1 one_pos
      have h2 := Metric.tendsto_nhds.1 ht₁ 1 one_pos
      obtain ⟨n, h1, h2, h3⟩ := (h1.and (h2.and (hNt.eventually_gt_atTop 1))).exists
      have hN' : 0 < N n := by linarith
      rw [dist_zero_right, norm_div, hNn, div_lt_one hN'] at h1 h2
      have : N n < N n := by
        conv_lhs => rw [show N n = max 1 (max ‖T0 n‖ ‖T1 n‖) from rfl]
        exact max_lt h3 (max_lt h1 h2)
      exact lt_irrefl _ this
    · obtain ⟨δ, hδ, hδ1, hδs⟩ := hsep x hx
      have h1 : Tendsto (fun n => (P n x - (T0 n + T1 n * x)) / N n) 𝒰 (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n => ((M + C + 1) * (1 + ‖x‖) ^ 4 / δ ^ 2) / N n)
            ?_ (hNt.const_div_atTop _)
        filter_upwards [hdist x (3 * δ) δ (by positivity) hδ (by linarith) hδs] with n hn
        rw [norm_div, hNn]
        have := hb0 n x δ hδ hδ1 fun i => by linarith [hn i]
        have := hN1 n
        gcongr
      have h2 : Tendsto (fun n => T0 n / N n + T1 n / N n * x) 𝒰 (𝓝 (t₀ + t₁ * x)) :=
          ht₀.add (ht₁.mul_const x)
      have h3 := h1.add h2
      rw [zero_add] at h3
      refine tendsto_nhds_unique (hpt x hx) (h3.congr fun n => ?_)
      ring

end plim

section locid

/-- locally uniform convergence to a continuous function is continuous convergence -/
lemma tlu_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (h : TendstoLocallyUniformlyOn F f l V) (hf : ContinuousOn f V) {x : ℂ} (hx : x ∈ V) :
    Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h x hx
  rw [hV.nhdsWithin_eq hx] at h1
  have h2 : Tendsto (fun z : ι × ℂ => f z.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (hf.continuousAt (hV.mem_nhds hx)).tendsto.comp tendsto_snd
  rw [tendsto_uniformity_iff_dist_tendsto_zero] at h1
  rw [tendsto_iff_dist_tendsto_zero] at h2 ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => ?_) (by simpa using h1.add h2)
  rw [dist_comm (f z.2)]
  exact dist_triangle _ _ _

lemma tendsto_comp2 {ι : Type*} {l : Filter ι} {F K : ι → ℂ → ℂ} {x k y : ℂ}
    (h1 : Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 k) (𝓝 y)) (h2 : Tendsto (fun z : ι × ℂ => K
        z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 k)) :
    Tendsto (fun z : ι × ℂ => F z.1 (K z.1 z.2)) (l ×ˢ 𝓝 x) (𝓝 y) := by
  have h3 : Tendsto (fun z : ι × ℂ => (z.1, K z.1 z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 k) :=
      tendsto_fst.prodMk h2
  exact h1.comp h3

/-- nonnegative functions with masses tending to `0` have limit `0` -/
lemma zero_of_integral {ι : Type*} {l : Filter ι} [l.NeBot] {V : Set ℂ} (hV : IsOpen V)
    {F G : ι → ℂ → ℝ} {y : ℝ} {x : ℂ}
    {t : ι → ℝ} (hx : x ∈ V) (hF : Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
        (hF0 : ∀ᶠ n in l, ∀ x ∈ V, 0 ≤ F n x)
    (hG : ∀ᶠ n in l, MeasureTheory.IntegrableOn (G n) V ∧ ∫ x in V, G n x ≤ t n ∧ ∀ x ∈ V,
        F n x ≤ G n x)
    (ht : Tendsto t l (𝓝 0)) : y ≤ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (hF.eventually (lt_mem_nhds (show y / 2 <
      y by linarith)))
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem hb (hV.mem_nhds hx))
  have hvol : 0 < MeasureTheory.volume.real (ball x s) := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hs).ne' MeasureTheory.measure_ball_lt_top.ne
  have hsV : ball x s ⊆ V := fun y hy => (hs' hy).2
  have h3 : ∀ᶠ n in l, y / 2 * MeasureTheory.volume.real (ball x s) ≤ t n := by
    filter_upwards [ha, hF0, hG] with n h4 h5 ⟨h6, h7, h8⟩
    refine le_trans ?_ h7
    have hsub : ∫ y in ball x s, G n y ≤ ∫ y in V, G n y := by
      refine MeasureTheory.setIntegral_mono_set h6 ?_ (Eventually.of_forall hsV)
      exact (MeasureTheory.ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall fun y hy =>
          (h5 y hy).trans (h8 y hy))
    refine le_trans ?_ hsub
    have : ∫ _ in ball x s, y / 2 = y / 2 * MeasureTheory.volume.real (ball x s) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [← this]
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const
        MeasureTheory.measure_ball_lt_top.ne)
      (h6.mono_set hsV) measurableSet_ball fun z hz => ?_
    have a2 : y / 2 < F n z := hab h4 (hs' hz).1
    linarith [h8 z (hsV hz)]
  have h9 := ge_of_tendsto ht h3
  have : 0 < y / 2 * MeasureTheory.volume.real (ball x s) := by positivity
  linarith

/-- **The local argument of A.3.** `q` has order at least `-2` at `0` and does not vanish
identically,
`K(x) = x + O(x²)`; if `K^* q / q` is real near `0`, then `K` is the identity. (With `K = x + γ
x^{k+1} + ⋯` and `m` the
order of `q`, `K^* q / q = 1 + (m + 2k + 2) γ x^k + ⋯`, and `m + 2k + 2 > 0`.) -/
theorem local_id {q h K : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x =
    x ^ 2 * q x)
    (hne : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0) (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hK1 : deriv K 0
        = 1)
    (hr : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (q (K x) * deriv K x ^ 2 / q x).im = 0) : ∀ᶠ x in 𝓝 (0 : ℂ), K x =
        x := by
  obtain ⟨k, g, hg, hg0, hhg⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  -- `K x = x κ x`
  obtain ⟨κ, hκ, hKκ⟩ : ∃ κ : ℂ → ℂ, AnalyticAt ℂ κ 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), K x = x * κ x := by
    have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt K 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, hK.analyticOrderAt_eq_zero,
          not_not]; exact hK0
    obtain ⟨κ, hκ, he⟩ := (natCast_le_analyticOrderAt hK).1 h1
    exact ⟨κ, hκ, he.mono fun x hx => by simpa using hx⟩
  have hdK : ∀ᶠ x in 𝓝 (0 : ℂ), deriv K x = κ x + x * deriv κ x := by
    filter_upwards [hKκ.eventually_nhds, hκ.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 : deriv (fun x => x * κ x) x = _ := ((hasDerivAt_id' x).mul
        hx'.differentiableAt.hasDerivAt).deriv
    rw [h1, one_mul]
  have hκ1 : κ 0 = 1 := by have := hdK.self_of_nhds; rw [hK1] at this; simpa using this.symm
  have hKc : Tendsto K (𝓝 0) (𝓝 0) := by simpa [hK0] using hK.continuousAt.tendsto
  have hκne : ∀ᶠ x in 𝓝 (0 : ℂ), κ x ≠ 0 := hκ.continuousAt.eventually_ne (by rw [hκ1]; exact
      one_ne_zero)
  have hKp : Tendsto K (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hKc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hKκ.filter_mono nhdsWithin_le_nhds, hκne.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x h1 h2 h3
    change K x ≠ 0
    rw [h1]; exact mul_ne_zero h3 h2
  -- the quotient
  set ρ : ℂ → ℂ := fun x => κ x ^ k * g (K x) * deriv K x ^ 2 / (κ x ^ 2 * g x) with hρ
  have hgK : AnalyticAt ℂ (fun x => g (K x)) 0 := AnalyticAt.comp (g := g) (by rwa [hK0]) hK
  have hden : κ 0 ^ 2 * g 0 ≠ 0 := by rw [hκ1]; simpa using hg0
  have hρa : AnalyticAt ℂ ρ 0 := (((hκ.pow k).mul hgK).mul (hK.deriv.pow 2)).div ((hκ.pow 2).mul
      hg) hden
  have hρ0 : ρ 0 = 1 := by simp only [hρ]; rw [hκ1, hK0, hK1]; simp [hg0]
  have hgne : ∀ᶠ x in 𝓝 (0 : ℂ), g x ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hqg : ∀ᶠ x in 𝓝[≠] (0 : ℂ), q x = x ^ k * g x / x ^ 2 := by
    filter_upwards [hq, hhg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3
    have h3 : x ≠ 0 := h3
    rw [eq_div_iff (pow_ne_zero 2 h3), mul_comm, ← h1, h2]; simp
  have hρq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ρ x = q (K x) * deriv K x ^ 2 / q x := by
    filter_upwards [hqg, hKp.eventually hqg, hKκ.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin,
      hκne.filter_mono nhdsWithin_le_nhds, hgne.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3 h4
          h5 h6
    have h4 : x ≠ 0 := h4
    rw [h1, h2]
    simp only [hρ]
    have : K x ^ k = x ^ k * κ x ^ k := by rw [h3, mul_pow]
    rw [this]
    have h7 : K x ^ 2 = x ^ 2 * κ x ^ 2 := by rw [h3, mul_pow]
    rw [h7]; field_simp
  have him : ∀ᶠ x in 𝓝 (0 : ℂ), (ρ x).im = 0 := by
    have : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (ρ x).im = 0 := by filter_upwards [hρq, hr] with x h1 h2; rw [h1,
        h2]
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with x hx
    by_cases h : x = 0
    · rw [h, hρ0]; simp
    · exact hx h
  have hρ1 := Quad.eventually_const_of_real hρa him
  rw [hρ0] at hρ1
  -- suppose `K ≠ id`
  by_contra hcon
  have hcon' : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), κ x - 1 = 0 := fun h => hcon <| by
    filter_upwards [h, hKκ] with x h1 h2; rw [h2, sub_eq_zero.1 h1, mul_one]
  obtain ⟨j, γ, hγ, hγ0, he⟩ := (hκ.sub
      analyticAt_const).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hcon'
  have hj : j ≠ 0 := by
    rintro rfl
    have := he.self_of_nhds
    simp [hκ1] at this
    exact hγ0 this.symm
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hκe : ∀ᶠ x in 𝓝 (0 : ℂ), κ x = 1 + x ^ (i + 1) * γ x := by
    filter_upwards [he] with x hx
    simp only [Pi.sub_apply, smul_eq_mul, sub_zero] at hx
    linear_combination hx
  have hdκ : ∀ᶠ x in 𝓝 (0 : ℂ), x * deriv κ x = x ^ (i + 1) * ((i + 1 : ℕ) * γ x + x * deriv γ x)
      := by
    filter_upwards [hκe.eventually_nhds, hγ.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 := ((hasDerivAt_pow (i + 1) x).mul hx'.differentiableAt.hasDerivAt).const_add 1
    have h2 : deriv (fun x => 1 + x ^ (i + 1) * γ x) x = _ := h1.deriv
    rw [h2]; push_cast; ring
  -- `g (K x) - g x = x^{i+2} (⋯)`
  obtain ⟨d, hd, hgd⟩ : ∃ d : ℂ → ℂ, Tendsto d (𝓝[≠] 0) (𝓝 0) ∧ ∀ᶠ x in 𝓝[≠] (0 : ℂ), g (K x)
      - g x = x ^ (i + 1) * d x := by
    have hs : HasStrictDerivAt g (deriv g 0) 0 := hg.hasStrictDerivAt
    have hs2 : Tendsto (fun x => (K x, x)) (𝓝[≠] (0 : ℂ)) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
      (hKc.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    have hO := (hs.isBigO_sub (f := g)).comp_tendsto hs2
    refine ⟨fun x => (g (K x) - g x) / x ^ (i + 1), ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hO.bound
      refine squeeze_zero_norm' (a := fun x => c * (‖x‖ * ‖γ x‖)) ?_ ?_
      · filter_upwards [hc, hKκ.filter_mono nhdsWithin_le_nhds, hκe.filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with x h1 h2 h3 h4
        have h4 : x ≠ 0 := h4
        have h5 : 0 < ‖x ^ (i + 1)‖ := norm_pos_iff.2 (pow_ne_zero _ h4)
        rw [norm_div, div_le_iff₀ h5]
        refine h1.trans (le_of_eq ?_)
        change c * ‖K x - x‖ = _
        rw [h2, h3, show x * (1 + x ^ (i + 1) * γ x) - x = x * γ x * x ^ (i + 1) by ring,
            norm_mul, norm_mul]; ring
      · have h1 : Tendsto (fun x : ℂ => c * (‖x‖ * ‖γ x‖)) (𝓝 0) (𝓝 (c * (‖(0 : ℂ)‖ * ‖γ 0‖))) :=
          ((continuous_norm.tendsto 0).mul hγ.continuousAt.norm).const_mul c
        simp only [norm_zero, zero_mul, mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x h4
      have h4 : x ≠ 0 := h4
      field_simp
  have hcoef : ∀ᶠ x in 𝓝[≠] (0 : ℂ), γ x * (∑ l ∈ Finset.range k, κ x ^ l) * (g (K x)
      * deriv K x ^ 2) + d x * deriv K x ^ 2
      + g x * ((γ x + ((i + 1 : ℕ) * γ x + x * deriv γ x)) * (deriv K x + 1)) - g x * (γ x * (κ x
          + 1)) = 0 := by
    filter_upwards [hρ1.filter_mono nhdsWithin_le_nhds, hκe.filter_mono nhdsWithin_le_nhds,
        hdκ.filter_mono nhdsWithin_le_nhds,
      hdK.filter_mono nhdsWithin_le_nhds, hgd, self_mem_nhdsWithin, hκne.filter_mono
          nhdsWithin_le_nhds,
      hgne.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3 h4 h5 h6 h7 h8
    have h6 : x ≠ 0 := h6
    have e1 : κ x ^ k * g (K x) * deriv K x ^ 2 = κ x ^ 2 * g x := by
      have : ρ x = 1 := h1
      simp only [hρ] at this
      rwa [div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 h7) h8)] at this
    have e2 : κ x ^ k - 1 = x ^ (i + 1) * (γ x * ∑ l ∈ Finset.range k, κ x ^ l) := by
      have := geom_sum_mul (κ x) k
      rw [← this]; rw [show κ x - 1 = x ^ (i + 1) * γ x by rw [h2]; ring]; ring
    have e3 : deriv K x - 1 = x ^ (i + 1) * (γ x + ((i + 1 : ℕ) * γ x + x * deriv γ x)) := by
      rw [h4, h3]; rw [show κ x = 1 + x ^ (i + 1) * γ x from h2]; ring
    have e4 : κ x - 1 = x ^ (i + 1) * γ x := by rw [h2]; ring
    have hx : x ^ (i + 1) ≠ 0 := pow_ne_zero _ h6
    refine (mul_eq_zero.1 ?_).resolve_left hx
    linear_combination e1 - (g (K x) * deriv K x ^ 2) * e2 - deriv K x ^ 2 * h5 - g x * (deriv K x
        + 1) * e3
      + g x * (κ x + 1) * e4
  have hlim : Tendsto (fun x => γ x * (∑ l ∈ Finset.range k, κ x ^ l) * (g (K x) * deriv K x ^ 2)
      + d x * deriv K x ^ 2
      + g x * ((γ x + ((i + 1 : ℕ) * γ x + x * deriv γ x)) * (deriv K x + 1)) - g x * (γ x * (κ x
          + 1))) (𝓝[≠] 0)
      (𝓝 (γ 0 * (∑ l ∈ Finset.range k, κ 0 ^ l) * (g (K 0) * deriv K 0 ^ 2) + 0 * deriv K 0 ^ 2
      + g 0 * ((γ 0 + ((i + 1 : ℕ) * γ 0 + 0 * deriv γ 0)) * (deriv K 0 + 1)) - g 0 * (γ 0 * (κ 0
          + 1)))) := by
    have tγ := hγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tκ := hκ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tg := hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tgK := hgK.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tK := hK.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tdγ := hγ.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have tx : Tendsto (fun x : ℂ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ((((tγ.mul (tendsto_finsetSum _ fun l _ => tκ.pow l)).mul (tgK.mul (tK.pow 2))).add
        (hd.mul (tK.pow 2))).add
      (tg.mul ((tγ.add ((tγ.const_mul _).add (tx.mul tdγ))).mul (tK.add_const 1)))).sub (tg.mul
          (tγ.mul (tκ.add_const 1)))
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hcoef.mono fun x hx => hx.symm)) hlim
  rw [hκ1, hK0, hK1] at h0
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
  have h1 : g 0 * γ 0 * ((k + 2 * (i + 1) : ℕ) : ℂ) = 0 :=
    by push_cast at h0 ⊢; linear_combination -h0
  have h2 : ((k + 2 * (i + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact mul_ne_zero (mul_ne_zero hg0 hγ0) h2 h1

/-- An ultrafilter version of "either bounded or tends to infinity". -/
lemma bdd_or_atTop {ι : Type*} (𝒰 : Ultrafilter ι) (N : ι → ℝ) : (∃ M, ∀ᶠ n in 𝒰, N n ≤ M)
    ∨ Tendsto N 𝒰 atTop := by
  by_cases h : ∃ M, ∀ᶠ n in 𝒰, N n ≤ M
  · exact Or.inl h
  · push Not at h
    refine Or.inr (tendsto_atTop.2 fun M => ?_)
    exact (h M).mono fun n hn => hn.le

/-- the limit near a pole has order at least `-2` and does not vanish identically -/
lemma PLim.germ {ι : Type*} {𝒰 : Ultrafilter ι} {κ : ι → Type} [∀ n, Fintype (κ n)] {e : ∀ n,
    κ n → ℂ} {w : ι → ℂ}
    {a : ∀ n, κ n → ℂ} {S : Set ℂ} {σ : ℝ} {N : ι → ℝ} {q : ℂ → ℂ} (L : PLim 𝒰 e w a S σ N q)
        (hσ : 0 < σ)
    (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0) (h0S : (0 : ℂ) ∈ S) (hSs : ∀ x ∈ S, ∀ y ∈ S,
        x ≠ y → σ ≤ ‖x - y‖)
    (hlow : ∃ k > 0, ∀ᶠ n in 𝒰, k ≤ ‖w n‖ ∨ k ≤ ‖a n (i₀ n)‖) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) ∧ ¬ ∀ᶠ x in 𝓝 (0 :
        ℂ), h x = 0 := by
  obtain ⟨h, h1, h2, h3, h4⟩ := L.pole 0 h0S i₀ (by simp only [h0]; exact tendsto_const_nhds)
  have hr : 0 < σ / 4 := by positivity
  have hb : ball (0 : ℂ) (σ / 4) ∈ 𝓝 0 := ball_mem_nhds _ hr
  have ha : AnalyticAt ℂ h 0 := h1.analyticAt hb
  have hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with x hx hx'
    simpa using h2 x hx hx'
  refine ⟨h, ha, hq, fun hz => ?_⟩
  have hNn : ∀ n, ‖(N n : ℂ)‖ = N n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (L.one_le n))]
  rcases bdd_or_atTop 𝒰 N with ⟨M, hM⟩ | hN
  · obtain ⟨k, hk, hlow⟩ := hlow
    have key : ∀ u : ι → ℂ, (∀ᶠ n in 𝒰, k ≤ ‖u n‖) → ∀ y, Tendsto (fun n => u n / N n) 𝒰 (𝓝 y)
        → y ≠ 0 := by
      intro u hu y hy h0
      rw [h0] at hy
      obtain ⟨n0, hn0⟩ := hM.exists
      have hM1 : 0 < M := by linarith [L.one_le n0]
      obtain ⟨n, h5, h6, h7⟩ := ((Metric.tendsto_nhds.1 hy (k / M) (by positivity)).and (hu.and
          hM)).exists
      have hN := L.one_le n
      rw [dist_zero_right, norm_div, hNn, div_lt_div_iff₀ (by linarith) hM1] at h5
      nlinarith
    rcases Ultrafilter.eventually_or.1 hlow with h5 | h5
    · exact key _ h5 _ h3 hz.self_of_nhds
    · refine key _ h5 _ h4 ?_
      have : h =ᶠ[𝓝 0] fun _ => 0 := hz
      rw [this.deriv_eq]; simp
  · obtain ⟨t₀, t₁, ht, hq'⟩ := L.affine hN
    have hev : ∀ᶠ x in 𝓝[≠] (0 : ℂ), t₀ + t₁ * x = 0 := by
      filter_upwards [hq, hz.filter_mono nhdsWithin_le_nhds, mem_nhdsWithin_of_mem_nhds
          (ball_mem_nhds 0 hσ),
        self_mem_nhdsWithin] with x h5 h6 h7 h8
      have h8 : x ≠ 0 := h8
      rw [← hq' x fun hx => ?_]
      · rw [h6] at h5; exact (mul_eq_zero.1 h5.symm).resolve_left (pow_ne_zero 2 h8)
      · have := hSs x hx 0 h0S h8
        rw [mem_ball, dist_eq_norm] at h7; linarith
    have hc : ContinuousAt (fun x : ℂ => t₀ + t₁ * x) 0 := by fun_prop
    have ht0 : t₀ = 0 := by
      have h5 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun x hx => hx.symm))
        (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      simpa using h5.symm
    obtain ⟨x, h5, h6⟩ := (hev.and self_mem_nhdsWithin).exists
    have h6 : x ≠ 0 := h6
    rw [ht0, zero_add] at h5
    rcases ht with ht | ht
    · exact ht ht0
    · exact ht ((mul_eq_zero.1 h5).resolve_right h6)

/-- the defect of the limit vanishes at a point -/
lemma defect_lim {ι : Type*} {l : Filter ι} [l.NeBot] {V : Set ℂ} (hV : IsOpen V)
    {A P : ι → ℂ → ℂ} {N : ι → ℝ}
    (hN : ∀ n, 1 ≤ N n) {α β x : ℂ} (hx : x ∈ V) {G : ι → ℂ → ℝ} {t : ι → ℝ}
    (tA : Tendsto (fun z : ι × ℂ => A z.1 z.2 / N z.1) (l ×ˢ 𝓝 x) (𝓝 α))
    (tP : Tendsto (fun z : ι × ℂ => P z.1 z.2 / N z.1) (l ×ˢ 𝓝 x) (𝓝 β))
    (hG : ∀ᶠ n in l, MeasureTheory.IntegrableOn (G n) V ∧ ∫ x in V, G n x ≤ t n ∧
      ∀ x ∈ V, ‖A n x - P n x‖ + ‖P n x‖ - ‖A n x‖ ≤ G n x) (ht : Tendsto t l (𝓝 0)) :
    ‖α - β‖ + ‖β‖ - ‖α‖ = 0 := by
  have tri : ∀ A P : ℂ, 0 ≤ ‖A - P‖ + ‖P‖ - ‖A‖ := fun A P => by
    have := norm_sub_norm_le A P; linarith
  have pos : ∀ n, 0 < N n := fun n => one_pos.trans_le (hN n)
  refine le_antisymm ?_ (tri α β)
  refine zero_of_integral hV (F := fun n y => ‖A n y / N n - P n y / N n‖ + ‖P n y / N n‖ - ‖A n y
      / N n‖)
    (G := G) (t := t) hx (((tA.sub tP).norm.add tP.norm).sub tA.norm) (Eventually.of_forall fun n
        y _ => tri _ _) ?_ ht
  filter_upwards [hG] with n ⟨h1, h2, h3⟩
  refine ⟨h1, h2, fun y hy => ?_⟩
  have e : ‖A n y / N n - P n y / N n‖ + ‖P n y / N n‖ - ‖A n y / N n‖ = (‖A n y - P n y‖ + ‖P n
      y‖ - ‖A n y‖) / N n := by
    rw [← sub_div, norm_div, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (pos
        n).le]; ring
  change ‖A n y / N n - P n y / N n‖ + ‖P n y / N n‖ - ‖A n y / N n‖ ≤ _
  rw [e]
  exact (div_le_self (tri _ _) (hN n)).trans (h3 y hy)

/--
**The return is close to the identity near `0`.** `K n` is the return map or its inverse
branch in the coordinate `x`;
the masses `t n` of the defects tend to `0`. -/
theorem near_id {ι : Type*} {𝒰 : Ultrafilter ι} {κ : ι → Type}
    [∀ n, Fintype (κ n)] {e : ∀ n, κ n → ℂ} {w : ι → ℂ} {a : ∀ n, κ n → ℂ}
    {S : Set ℂ} {σ : ℝ} {N : ι → ℝ} {q : ℂ → ℂ} (L : PLim 𝒰 e w a S σ N q)
    (hσ : 0 < σ) (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0) (h0S : (0 : ℂ) ∈ S)
    (hS : IsClosed S) (hSs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖)
    (hlow : ∃ k > 0, ∀ᶠ n in 𝒰, k ≤ ‖w n‖ ∨ k ≤ ‖a n (i₀ n)‖) {r : ℝ}
    (hr : 0 < r) {K : ι → ℂ → ℂ} {R : ℝ}
    (hK :
      ∀ᶠ n in 𝒰,
        DifferentiableOn ℂ (K n) (ball 0 r) ∧ ∀ x ∈ ball (0 : ℂ) r, ‖K n x‖ ≤ R)
    (hK0 : ∀ᶠ n in 𝒰, K n 0 = 0)
    (hK1 : Tendsto (fun n => deriv (K n) 0) 𝒰 (𝓝 1)) {G : ι → ℂ → ℝ} {t : ι → ℝ}
    (hG :
      (∀ᶠ n in 𝒰,
          MeasureTheory.IntegrableOn (G n) (ball 0 r \ {0}) ∧
            ∫ x in ball 0 r \ {0}, G n x ≤ t n ∧
              ∀ x ∈ ball (0 : ℂ) r \ {0},
                ‖pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2 -
                          pfr (e n) (w n) (a n) x‖ +
                      ‖pfr (e n) (w n) (a n) x‖ -
                    ‖pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2‖ ≤
                  G n x) ∨
        ∀ᶠ n in 𝒰,
          MeasureTheory.IntegrableOn (G n) (ball 0 r \ {0}) ∧
            ∫ x in ball 0 r \ {0}, G n x ≤ t n ∧
              ∀ x ∈ ball (0 : ℂ) r \ {0},
                ‖pfr (e n) (w n) (a n) x -
                          pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2‖ +
                      ‖pfr (e n) (w n) (a n) (K n x) * deriv (K n) x ^ 2‖ -
                    ‖pfr (e n) (w n) (a n) x‖ ≤
                  G n x)
    (ht : Tendsto t 𝒰 (𝓝 0)) : IdAt (𝒰 : Filter ι) K 0 :=
  by
  obtain ⟨h, hh, hq, hne⟩ := L.germ hσ i₀ h0 h0S hSs hlow
  obtain ⟨k, hk, hkc⟩ :=
    montel (𝒰 := 𝒰) (isOpen_ball (x := (0 : ℂ)) (ε := r)) (F := K)
      (by
        intro x hx
        obtain ⟨s, hs, hs'⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
        exact
          ⟨s, hs, R,
            hK.mono fun n hn => ⟨hn.1.mono hs', fun y hy => hn.2 y (hs' hy)⟩⟩)
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hdc :
    TendstoLocallyUniformlyOn (fun n => deriv (K n)) (deriv k) 𝒰 (ball 0 r) :=
    hkc.deriv (hK.mono fun n hn => hn.1) isOpen_ball
  have k0 : k 0 = 0 :=
    tendsto_nhds_unique (hkc.tendsto_at h0r)
      (tendsto_const_nhds.congr' (hK0.mono fun n hn => hn.symm))
  have k1 : deriv k 0 = 1 := tendsto_nhds_unique (hdc.tendsto_at h0r) hK1
  have hka : AnalyticAt ℂ k 0 := hk.analyticAt (isOpen_ball.mem_nhds h0r)
  have hkne : ∀ᶠ x in 𝓝[≠] (0 : ℂ), k x ≠ 0 :=
    by
    have :=
      hka.differentiableAt.hasDerivAt.eventually_ne (c := 0)
        (by rw [k1]; exact one_ne_zero)
    exact this
  have hSn : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ S → y = 0 :=
    by
    filter_upwards [ball_mem_nhds (0 : ℂ) hσ] with y hy hyS
    by_contra hy0
    have := hSs y hyS 0 h0S hy0
    rw [mem_ball, dist_eq_norm] at hy; linarith
  have hqc : ContinuousOn q Sᶜ := L.diff.continuousOn
  have hNn : ∀ n, ‖(N n : ℂ)‖ = N n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (L.one_le n))]
      -- the defect of the limit vanishes
  have hreal : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (q (k x) * deriv k x ^ 2 / q x).im = 0 :=
    by
    have hktend : Tendsto k (𝓝[≠] 0) (𝓝 0) := by
      have := hka.continuousAt.tendsto; rw [k0] at this;
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hkne, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h0r),
      self_mem_nhdsWithin, hSn.filter_mono nhdsWithin_le_nhds,
      hktend.eventually hSn] with x hx1 hx2 hx3 hx4 hx5
    have hx3 : x ≠ 0 := hx3
    have hxS : x ∉ S := fun h => hx3 (hx4 h)
    have hkS : k x ∉ S := fun h => hx1 (hx5 h)
    by_cases hqx : q x = 0
    · rw [hqx]; simp
    have tP :
      Tendsto (fun z : ι × ℂ => pfr (e z.1) (w z.1) (a z.1) z.2 / N z.1)
        (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q x)) :=
      tlu_tendsto hS.isOpen_compl L.conv hqc hxS
    have tk : Tendsto (fun z : ι × ℂ => K z.1 z.2) (↑𝒰 ×ˢ 𝓝 x) (𝓝 (k x)) :=
      tlu_tendsto isOpen_ball hkc hk.continuousOn hx2
    have td :
      Tendsto (fun z : ι × ℂ => deriv (K z.1) z.2) (↑𝒰 ×ˢ 𝓝 x)
        (𝓝 (deriv k x)) :=
      tlu_tendsto isOpen_ball hdc (hk.deriv isOpen_ball).continuousOn hx2
    have tP2 :
      Tendsto (fun z : ι × ℂ => pfr (e z.1) (w z.1) (a z.1) (K z.1 z.2) / N z.1)
        (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q (k x))) :=
      tendsto_comp2 (F := fun n y => pfr (e n) (w n) (a n) y / N n)
        (tlu_tendsto hS.isOpen_compl L.conv hqc hkS) tk
    have tA := tP2.mul (td.pow 2)
    set V : Set ℂ := ball 0 r \ {0}
    have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
    have hxV : x ∈ V := ⟨hx2, hx3⟩
    have tA' :
      Tendsto
        (fun z : ι × ℂ =>
          (pfr (e z.1) (w z.1) (a z.1) (K z.1 z.2) * deriv (K z.1) z.2 ^ 2) /
            N z.1)
        (↑𝒰 ×ˢ 𝓝 x) (𝓝 (q (k x) * deriv k x ^ 2)) :=
      tA.congr fun z => by rw [div_mul_eq_mul_div]
    rcases hG with h5 | h5
    · have h7 :=
        defect_lim hV (A := fun n y =>
          pfr (e n) (w n) (a n) (K n y) * deriv (K n) y ^ 2) (P := fun n y =>
          pfr (e n) (w n) (a n) y) L.one_le hxV tA' tP h5 ht
      rw [add_comm ‖_ - _‖] at h7
      by_cases hA : q (k x) * deriv k x ^ 2 = 0
      · rw [hA]; simp
      · have h8 := (Quad.ratio_of_defect hA h7).1
        rw [← inv_div, h8, ← Complex.ofReal_inv, Complex.ofReal_im]
    · have h7 :=
        defect_lim hV (P := fun n y =>
          pfr (e n) (w n) (a n) (K n y) * deriv (K n) y ^ 2) (A := fun n y =>
          pfr (e n) (w n) (a n) y) L.one_le hxV tP tA' h5 ht
      rw [add_comm ‖_ - _‖] at h7
      rw [(Quad.ratio_of_defect hqx h7).1, Complex.ofReal_im]
  have hid := local_id hh hq hne hka k0 k1 hreal
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 hid
  set u := min (s / 2) (r / 2)
  have hu : 0 < u := by positivity
  refine ⟨u, hu, fun ε hε => ?_⟩
  have hcpt : TendstoUniformlyOn K k 𝒰 (closedBall 0 u) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hkc _
      (closedBall_subset_ball
        (by have := min_le_right (s / 2) (r / 2); change u < r; linarith))
      (isCompact_closedBall _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcpt ε hε] with n hn y hy
  have h1 := hn y (ball_subset_closedBall hy)
  have h2 : k y = y :=
    hs'
      (ball_subset_ball
        (by have := min_le_left (s / 2) (r / 2); change u ≤ s; linarith) hy)
  rw [h2, dist_comm, dist_eq_norm] at h1
  exact h1.le

end locid

section coord

/-- Along an ultrafilter every family of sets that contain `0` converges locally. -/
theorem ultra_locConv {ι : Type*} {𝒰 : Ultrafilter ι} (A : ι → Set ℂ) :
    ∃ S : Set ℂ, IsClosed S ∧ LocConv (𝒰 : Filter ι) A S := by
  set S : Set ℂ := {x | ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ y ∈ A n, ‖y - x‖ ≤ ε} with hSdef
  have hcl : IsClosed S := by
    refine isClosed_of_closure_subset fun x hx ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
    filter_upwards [hy (ε / 2) (by positivity)] with n ⟨z, hz, hzy⟩
    refine ⟨z, hz, ?_⟩
    have := norm_sub_le_norm_sub_add_norm_sub z y x
    rw [dist_comm, dist_eq_norm] at hxy; linarith
  refine ⟨S, hcl, fun R ε hε => Filter.Eventually.and ?_ ?_⟩
  · by_contra hcon
    have hcon' := Ultrafilter.eventually_not.2 hcon
    have h1 : ∀ᶠ n in 𝒰, ∃ x, x ∈ A n ∧ ‖x‖ ≤ R ∧ ∀ y ∈ S, ε < ‖x - y‖ := hcon'.mono fun n hn => by
      push Not at hn; exact hn
    classical
    set x : ι → ℂ := fun n => if h : ∃ x, x ∈ A n ∧ ‖x‖ ≤ R ∧ ∀ y ∈ S, ε < ‖x - y‖ then h.choose
        else 0
    have hx : ∀ᶠ n in 𝒰, x n ∈ A n ∧ ‖x n‖ ≤ R ∧ ∀ y ∈ S, ε < ‖x n - y‖ := h1.mono fun n hn => by
      simp only [x, dite_eq_left hn]; exact hn.choose_spec
    obtain ⟨a, ha, -⟩ := exists_lim (hx.mono fun n hn => hn.2.1)
    have haS : a ∈ S := fun ε' hε' => by
      filter_upwards [hx, Metric.tendsto_nhds.1 ha ε' hε'] with n h2 h3
      rw [dist_eq_norm] at h3
      exact ⟨x n, h2.1, h3.le⟩
    obtain ⟨n, h2, h3⟩ := (hx.and (Metric.tendsto_nhds.1 ha ε hε)).exists
    rw [dist_eq_norm] at h3
    exact absurd h3 (not_lt.2 (h2.2.2 a haS).le)
  · have hc : IsCompact (S ∩ closedBall 0 R) := (isCompact_closedBall _ _).inter_left hcl
    obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover (fun x => ball x (ε / 2)) fun x _ =>
        ball_mem_nhds x (by positivity)
    have h1 : ∀ᶠ n in 𝒰, ∀ y ∈ t, ∃ x ∈ A n, ‖x - y‖ ≤ ε / 2 :=
      (Filter.eventually_all_finset t).2 fun y hy => (ht y hy).1 (ε / 2) (by positivity)
    filter_upwards [h1] with n hn y hy hyR
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov ⟨hy, by simpa using hyR⟩)
    obtain ⟨x, hx, hxz⟩ := hn z hz
    refine ⟨x, hx, ?_⟩
    rw [mem_ball, dist_comm, dist_eq_norm] at hyz
    have := norm_sub_le_norm_sub_add_norm_sub x z y
    linarith

/-- limits of separated sets are separated -/
lemma LocConv.sep {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ}
    (h : LocConv l A S) {σ : ℝ}
    (hs : ∀ n, ∀ x ∈ A n, ∀ y ∈ A n, x ≠ y → σ ≤ ‖x - y‖) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → σ ≤ ‖x - y‖
        := by
  intro x hx y hy hxy
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set η := min (ε / 2) (‖x - y‖ / 3)
  have hη : 0 < η := by positivity
  obtain ⟨n, hn⟩ := (h (max ‖x‖ ‖y‖) η hη).exists
  obtain ⟨x', hx', h1⟩ := hn.2 x hx (le_max_left _ _)
  obtain ⟨y', hy', h2⟩ := hn.2 y hy (le_max_right _ _)
  have h3 : ‖x' - y'‖ ≤ ‖x' - x‖ + ‖x - y‖ + ‖y' - y‖ := by
    calc _ = ‖(x' - x) + (x - y) - (y' - y)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h4 : ‖x - y‖ ≤ ‖x' - x‖ + ‖x' - y'‖ + ‖y' - y‖ := by
    calc _ = ‖-(x' - x) + (x' - y') + (y' - y)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg]))
          le_rfl)
  have h5 : η ≤ ε / 2 := min_le_left _ _
  have h6 : η ≤ ‖x - y‖ / 3 := min_le_right _ _
  have h7 := hs n x' hx' y' hy' fun e => by subst e; rw [sub_self, norm_zero] at h4; linarith
  linarith

lemma LocConv.zero_mem {ι : Type*} {l : Filter ι} [l.NeBot] {A : ι → Set ℂ} {S : Set ℂ}
    (h : LocConv l A S)
    (hS : IsClosed S) (h0 : ∀ n, (0 : ℂ) ∈ A n) : (0 : ℂ) ∈ S :=
  h.mem hS (x := fun _ => 0) (Eventually.of_forall h0) tendsto_const_nhds

variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

/-- Levin's differential in an affine coordinate -/
lemma Q_pfr (β : ℂ) {lam : ℂ} (hl : lam ≠ 0) (ω x : ℂ) : ω * (B.Q (β + lam * x) * lam ^ 2) =
    pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) x := by
  rw [Quad.Cycle.Q, pfr, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : β + lam * x - B.b i = lam * (x - (B.b i - β) / lam) := by field_simp; ring
  rw [h1]
  set y := x - (B.b i - β) / lam
  by_cases hy : y = 0
  · rw [hy]; simp
  · field_simp

/-- disjoint nodes have overlap one -/
lemma overlap_one {F : ℕ → ℂ → ℂ} {V : Set ℂ} {m : ℕ} (A : ℕ → Set ℂ) (hA : ∀ j, 1 ≤ j → j ≤ m → F
    j '' V ⊆ A j)
    (hd : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j → Disjoint (A i) (A j)) (z : ℂ) :
    ∑ j ∈ Finset.Icc 1 m, (F j '' V).indicator (fun _ => (1 : ℝ)) z ≤ (1 : ℕ) := by
  by_cases h : ∃ i ∈ Finset.Icc 1 m, z ∈ F i '' V
  · obtain ⟨i, hi, hz⟩ := h
    have hi' := Finset.mem_Icc.1 hi
    rw [Finset.sum_eq_single i]
    · simp [hz]
    · intro j hj hji
      have hj' := Finset.mem_Icc.1 hj
      refine indicator_of_notMem (fun hzj => ?_) _
      exact disjoint_left.1 (hd i j hi'.1 hi'.2 hj'.1 hj'.2 (Ne.symm hji)) (hA i hi'.1 hi'.2 hz)
          (hA j hj'.1 hj'.2 hzj)
    · exact fun h => absurd hi h
  · push Not at h
    rw [Finset.sum_eq_zero fun j hj => indicator_of_notMem (h j hj) _]
    positivity

lemma scale_defect (ω X Y k : ℂ) : ‖ω * X * k - ω * Y‖ + ‖ω * Y‖ - ‖ω * X * k‖ = ‖ω‖ * (‖X * k -
    Y‖ + ‖Y‖ - ‖X * k‖) := by
  rw [mul_assoc ω, ← mul_sub, norm_mul, norm_mul, norm_mul]; ring

lemma scale_defect' (ω X Y k : ℂ) : ‖ω * Y - ω * X * k‖ + ‖ω * X * k‖ - ‖ω * Y‖ =
    ‖ω‖ * (‖Y - X * k‖ + ‖X * k‖ - ‖Y‖) := by
  have e : ω * Y - ω * X * k = ω * (Y - X * k) := by ring
  rw [e, norm_mul, norm_mul (ω * X), norm_mul ω X, norm_mul ω Y, norm_mul X k]; ring

/-- The mass estimate in a coordinate, for the return `K`. -/
theorem defect_ret (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hd : B.dmult = 0) {V : Set ℂ}
    (hV : IsOpen V) (β : ℂ) {lam : ℂ}
    (hl : lam ≠ 0) (ω : ℂ) {K : ℂ → ℂ} (hK : ∀ x, (f c)^[p] (β + lam * x) = β + lam * K x)
        (hinj : InjOn K V)
    (hpole : ∀ x ∈ V, β + lam * K x ∉ range B.b) {ν : ℕ}
    (hν : ∀ z, ∑ j ∈ Finset.Icc 1 p, (((f c)^[j] ∘ fun x => β + lam * x) '' V).indicator (fun _ =>
        (1 : ℝ)) z ≤ ν) :
    ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G V ∧ ∫ x in V, G x ≤ ‖ω‖ * (ν * (2 * π * Real.log
        ‖B.mult‖)) ∧
      ∀ x ∈ V, ‖pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) (K x)
          * deriv K x ^ 2 -
          pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) x‖ +
        ‖pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) x‖ -
        ‖pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) (K x) * deriv K x ^ 2‖ ≤
            G x := by
  have hKe : K = fun x => ((f c)^[p] (β + lam * x) - β) / lam := funext fun x => by
      rw [hK]; field_simp; ring
  have dK : Differentiable ℂ K := by
    rw [hKe]
    have := (Quad.differentiable_f c).iterate p
    exact ((this.comp (by fun_prop : Differentiable ℂ fun x : ℂ => β + lam * x)).sub_const
        β).div_const lam
  have hF : ((f c)^[p] ∘ fun x => β + lam * x) = fun x => β + lam * K x := funext hK
  obtain ⟨G, g1, g2, g3⟩ := chain_defect B h0 h1 hd (m := p) hV (Φ := fun x => β + lam * x)
    (by fun_prop : Differentiable ℂ fun x : ℂ => β + lam * x).differentiableOn
    (by rw [hF]; exact fun x hx y hy h => hinj hx hy (mul_left_cancel₀ hl (add_left_cancel h)))
    (fun x hx => by rw [hK]; exact hpole x hx) hν
  refine ⟨fun x => ‖ω‖ * G x, g1.const_mul _, by rw [MeasureTheory.integral_const_mul]; gcongr,
      fun x hx => ?_⟩
  have h2 := (g3 x hx).2 0 p (Nat.zero_le _) le_rfl
  have e0 : AA B (fun x => β + lam * x) 0 x = B.Q (β + lam * x) * lam ^ 2 := by
    have : deriv (fun x : ℂ => β + lam * x) x = lam := by
      simp
    simp only [AA, Function.iterate_zero, id, Function.id_comp, this]
  have ep : AA B (fun x => β + lam * x) p x = B.Q (β + lam * K x) * lam ^ 2 * deriv K x ^ 2 := by
    have : deriv (fun x : ℂ => β + lam * K x) x = lam * deriv K x :=
      (((dK x).hasDerivAt.const_mul lam).const_add β).deriv
    simp only [AA, hF, hK, this]; ring
  rw [← Q_pfr B β hl, ← Q_pfr B β hl]
  rw [e0, ep] at h2
  rw [scale_defect]
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- The mass estimate in a coordinate, for a branch `K` of the inverse of the return. -/
theorem defect_inv (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hd : B.dmult = 0) {V : Set ℂ}
    (hV : IsOpen V) (β : ℂ) {lam : ℂ}
    (hl : lam ≠ 0) (ω : ℂ) {K : ℂ → ℂ} (dK : DifferentiableOn ℂ K V) (hK : ∀ x ∈ V, (f c)^[p]
        (β + lam * K x) = β + lam * x)
    (hpole : ∀ x ∈ V, β + lam * x ∉ range B.b) {ν : ℕ}
    (hν : ∀ z, ∑ j ∈ Finset.Icc 1 p, (((f c)^[j] ∘ fun x => β + lam * K x) '' V).indicator (fun _
        => (1 : ℝ)) z ≤ ν) :
    ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G V ∧ ∫ x in V, G x ≤ ‖ω‖ * (ν * (2 * π * Real.log
        ‖B.mult‖)) ∧
      ∀ x ∈ V, ‖pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) x -
          pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) (K x) * deriv K x ^ 2‖ +
        ‖pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) (K x) * deriv K x ^ 2‖ -
        ‖pfr (fun i => (B.b i - β) / lam) ω (fun i => ω * (lam * B.a i)) x‖ ≤ G x := by
  obtain ⟨G, g1, g2, g3⟩ := chain_defect B h0 h1 hd (m := p) hV (Φ := fun x => β + lam * K x)
    ((dK.const_mul lam).const_add β)
    (fun x hx y hy h => by
      simp only [Function.comp_apply] at h
      rw [hK x hx, hK y hy] at h
      exact mul_left_cancel₀ hl (add_left_cancel h))
    (fun x hx => by rw [hK x hx]; exact hpole x hx) hν
  refine ⟨fun x => ‖ω‖ * G x, g1.const_mul _, by rw [MeasureTheory.integral_const_mul]; gcongr,
      fun x hx => ?_⟩
  have h2 := (g3 x hx).2 0 p (Nat.zero_le _) le_rfl
  have dx := dK.differentiableAt (hV.mem_nhds hx)
  have e0 : AA B (fun x => β + lam * K x) 0 x = B.Q (β + lam * K x) * lam ^ 2 * deriv K x ^ 2 := by
    have : deriv (fun x : ℂ => β + lam * K x) x = lam * deriv K x :=
      ((dx.hasDerivAt.const_mul lam).const_add β).deriv
    simp only [AA, Function.iterate_zero, id, Function.id_comp, this]; ring
  have ep : AA B (fun x => β + lam * K x) p x = B.Q (β + lam * x) * lam ^ 2 := by
    have h3 : ((f c)^[p] ∘ fun x => β + lam * K x) =ᶠ[𝓝 x] fun x => β + lam * x :=
      eventually_of_mem (hV.mem_nhds hx) hK
    have : deriv (fun x : ℂ => β + lam * x) x = lam := by
      simp
    simp only [AA, h3.deriv_eq, hK x hx, this]
  rw [← Q_pfr B β hl, ← Q_pfr B β hl]
  rw [e0, ep] at h2
  rw [scale_defect']
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- two holomorphic branches of the inverse of `P^k` on a disk that agree at the center are equal -/
lemma branch_eq {k : ℕ} {z₀ : ℂ} {r : ℝ} {J₁ J₂ : ℂ → ℂ} (d1 : DifferentiableOn ℂ J₁ (ball z₀ r))
    (d2 : DifferentiableOn ℂ J₂ (ball z₀ r)) (h1 : ∀ z ∈ ball z₀ r, (f c)^[k] (J₁ z) = z)
    (h2 : ∀ z ∈ ball z₀ r, (f c)^[k] (J₂ z) = z) (h : J₁ z₀ = J₂ z₀) : EqOn J₁ J₂ (ball z₀ r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]; exact eqOn_empty _ _
  have hz : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hn := isOpen_ball.mem_nhds hz
  have dF := (Quad.differentiable_f c).iterate k
  have hne : deriv (f c)^[k] (J₁ z₀) ≠ 0 := by
    intro h0
    have h3 := (dF (J₁ z₀)).hasDerivAt.comp z₀ (d1.differentiableAt hn).hasDerivAt
    have h4 : ((f c)^[k] ∘ J₁) =ᶠ[𝓝 z₀] id := eventually_of_mem hn h1
    have h5 := h3.unique (h4.hasDerivAt_iff.2 (hasDerivAt_id z₀))
    rw [h0, zero_mul] at h5
    exact zero_ne_one h5
  have hs : HasStrictDerivAt (f c)^[k] (deriv (f c)^[k] (J₁ z₀)) (J₁ z₀) := (dF.analyticAt
      _).hasStrictDerivAt
  obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 (J₁ z₀), InjOn (f c)^[k] U := by
    have hs' := hs.hasStrictFDerivAt_equiv hne
    exact ⟨_, (hs'.toOpenPartialHomeomorph _).open_source.mem_nhds
        hs'.mem_toOpenPartialHomeomorph_source,
      (hs'.toOpenPartialHomeomorph _).injOn⟩
  have hev : J₁ =ᶠ[𝓝 z₀] J₂ := by
    filter_upwards [hn, (d1.differentiableAt hn).continuousAt.preimage_mem_nhds hU,
      (d2.differentiableAt hn).continuousAt.preimage_mem_nhds (by rw [← h]; exact hU)]
          with z h3 h4 h5
    exact hinj h4 h5 ((h1 z h3).trans (h2 z h3).symm)
  exact (d1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd
      isOpen_ball)
    (convex_ball _ _).isPreconnected hz hev

end coord

section stepA

lemma quad_second {F : ℂ → ℂ} (hF : Differentiable ℂ F) {μ κ : ℂ} {η : ℝ}
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖F w - (μ * w + κ * w ^ 2)‖ ≤ η) : ‖deriv (deriv F) 0 - 2 * κ‖ ≤ 8 * η
        := by
  have dp : Differentiable ℂ fun w : ℂ => μ * w + κ * w ^ 2 := by fun_prop
  have dp1 : ∀ w, HasDerivAt (fun w : ℂ => μ * w + κ * w ^ 2) (μ + κ * (2 * w)) w := fun w => by
    have a1 := (hasDerivAt_id' w).const_mul μ
    have a2 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
    simpa using a1.fun_add (a2.const_mul κ)
  have h4 := Quad.NT.second_deriv_le (F := fun w => F w - (μ * w + κ * w ^ 2)) (b := 0) (b' := 0)
    one_pos (hF.sub dp).differentiableOn (M := η) fun z hz => by
      rw [sub_zero]; exact h z (by rw [mem_ball_zero_iff] at hz; exact hz.le)
  have h5 : deriv (deriv fun w => F w - (μ * w + κ * w ^ 2)) 0 = deriv (deriv F) 0 - 2 * κ := by
    rw [show (deriv fun w => F w - (μ * w + κ * w ^ 2)) = fun w => deriv F w - (μ + κ * (2 * w))
        from
      funext fun w => ((hF w).hasDerivAt.sub (dp1 w)).deriv]
    have a1 : DifferentiableAt ℂ (deriv F) 0 := (hF.contDiff (n := 2)).differentiable_deriv_two 0
    have a2 : HasDerivAt (fun w : ℂ => μ + κ * (2 * w)) (κ * 2) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).const_mul κ).const_add μ
    rw [(a1.hasDerivAt.fun_sub a2).deriv]; ring
  rw [h5] at h4
  simpa using h4

private lemma cycle_disjoint_unit_disks {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p}
    (hb : ‖B.b 0‖ = B.rad) {T : ℝ} (hT20 : 20 ≤ T)
    (hBig : Crit.Big T c p (Crit.seqc B 0)) {i k : ZMod p} (hik : i ≠ k) :
    Disjoint (ball (B.b i) (1 * B.unit i)) (ball (B.b k) (1 * B.unit k)) := by
  obtain ⟨h1, h2, h3⟩ := Crit.idx_spec i
  obtain ⟨h4, h5, h6⟩ := Crit.idx_spec k
  have h7 := hBig.disjoint le_rfl (by linarith) h1 h2 h4 h5 (fun h => hik (by rw [← h3,
      ← h6, h]))
  rw [Crit.seqc_idx, Crit.seqc_idx, ← Crit.unit_eq B hb, ← Crit.unit_eq B hb]
      at h7
  exact h7

private lemma stepA_mass {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ZMod p}
    {l : ℝ} (hl0 : 0 < l) {ω : ℂ} {K : ℂ → ℂ}
    (hm0 : B.mult ≠ 0) (hμ1 : B.mult ≠ 1) (hd : B.dmult = 0)
    (hsep : ∀ i k, i ≠ k → 2 * l ≤ ‖B.b i - B.b k‖)
    (hdisj : ∀ i k, i ≠ k →
      Disjoint (ball (B.b i) (1 * B.unit i)) (ball (B.b k) (1 * B.unit k)))
    (hKd : DifferentiableOn ℂ K (ball 0 (1 / 2048)))
    (hKr : ∀ x ∈ ball (0 : ℂ) (1 / 2048), (f c)^[p] (B.b j + l * K x) = B.b j + l * x)
    (G : ∀ k : ℕ, k ≤ p → ℂ → ℂ)
    (g1 : ∀ k (hk : k ≤ p), DifferentiableOn ℂ (G k hk) (ball (B.b j) (1 / 2048 * B.unit j)))
    (g2 : ∀ k (hk : k ≤ p), ∀ z ∈ ball (B.b j) (1 / 2048 * B.unit j), (f c)^[k] (G k hk z) = z)
    (g3 : ∀ k (hk : k ≤ p), G k hk (B.b j) = B.b (j - k))
    (g4 : ∀ k (hk : k ≤ p),
      MapsTo (G k hk) (ball (B.b j) (1 / 2048 * B.unit j)) (ball (B.b (j - k)) (B.unit (j - k))))
    (hmem : ∀ x ∈ ball (0 : ℂ) (1 / 2048), B.b j + l * x ∈ ball (B.b j) (1 / 2048 * B.unit j))
    (hKG : ∀ x, B.b j + l * K x = G p le_rfl (B.b j + l * x)) :
    let e : ZMod p → ℂ := fun i => (B.b i - B.b j) / l
    ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G (ball 0 (1 / 2048) \ {0}) ∧
      ∫ x in ball 0 (1 / 2048) \ {0}, G x ≤ ‖ω‖ * ((1 : ℕ) * (2 * π * Real.log ‖B.mult‖)) ∧
      ∀ x ∈ ball (0 : ℂ) (1 / 2048) \ {0}, ‖pfr e ω (fun i => ω * ((l : ℂ)
          * B.a i)) x -
          pfr e ω (fun i => ω * ((l : ℂ) * B.a i)) (K x) * deriv K x ^ 2‖ +
        ‖pfr e ω (fun i => ω * ((l : ℂ) * B.a i)) (K x) * deriv K x ^ 2‖ -
        ‖pfr e ω (fun i => ω * ((l : ℂ) * B.a i)) x‖ ≤ G x := by
  have hlc := Complex.ofReal_ne_zero.2 hl0.ne'
  refine defect_inv B (hm0) (hμ1) (hd) (isOpen_ball.sdiff isClosed_singleton)
      (B.b j) (hlc) ω
    ((hKd).mono sdiff_subset) (fun x hx => hKr x hx.1) ?_ ?_
  · rintro x ⟨hx, hx0⟩ ⟨i, hi⟩
    have hx0 : x ≠ 0 := hx0
    rw [mem_ball_zero_iff] at hx
    by_cases hij : i = j
    · rw [hij] at hi
      have h1 : (l : ℂ) * x = 0 := by linear_combination -hi
      exact (mul_ne_zero (hlc) hx0) h1
    · have h1 := hsep i j hij
      rw [hi, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl0).le]
          at h1
      have := hl0; nlinarith
  · refine overlap_one (F := fun i => (f c)^[i] ∘ fun x => B.b j + l * K x)
      (fun i => ball (B.b (j + i)) (1 * B.unit (j + i))) ?_ ?_
    · rintro i hi1 hi _ ⟨x, hx, rfl⟩
      have h1 := branch_eq (k := p - i) (J₁ := fun z => (f c)^[i] (G p le_rfl z))
          (J₂ := G (p - i) (Nat.sub_le _ _))
        (((Quad.differentiable_f _).iterate i).comp_differentiableOn (g1 _ le_rfl)) (g1 _ _)
        (fun z hz => by
          show (f c)^[p - i] ((f c)^[i] _) = z
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]; exact g2 _ le_rfl z hz)
              (g2 _ _)
        (by
          show (f c)^[i] (G p le_rfl (B.b j)) = _
          rw [g3, g3, B.iterate_b, Nat.cast_sub hi]; congr 1; simp)
      have h2 := h1 (hmem x hx.1)
      have h3 := g4 (p - i) (Nat.sub_le _ _) (hmem x hx.1)
      rw [show j - ((p - i : ℕ) : ZMod p) = j + i by rw [Nat.cast_sub hi]; simp] at h3
      change (f c)^[i] (B.b j + l * K x) ∈ _
      rw [hKG, one_mul]
      have h2 : (f c)^[i] (G p le_rfl (B.b j + l * x)) = _ := h2
      rw [h2]; exact h3
    · intro a b ha1 ha hb1 hb hab
      refine hdisj _ _ fun h => hab ?_
      have h2 := add_left_cancel h
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      rcases eq_or_lt_of_le ha with h3 | h3 <;> rcases eq_or_lt_of_le hb with h4 | h4
      · omega
      · rw [h3, Nat.mod_self, Nat.mod_eq_of_lt h4] at h2; omega
      · rw [h4, Nat.mod_self, Nat.mod_eq_of_lt h3] at h2; omega
      · rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h2

private lemma quadratic_model_not_near_identity {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    {B : ∀ n, Cycle (c n) (p n)} {j : ∀ n, ZMod (p n)} {K : ℕ → ℂ → ℂ}
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hμn : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)) (hId : IdAt (𝒰 : Filter ℕ) K 0)
    {A T₀ : ℝ} (hBig' : ∀ T : ℝ, 1 ≤ T → ∀ᶠ n in atTop,
      Crit.Big T (c n) (p n) (Crit.seqc (B n) 0))
    (hret : ∀ n (T' : ℝ), T₀ ≤ T' → Crit.Big T' (c n) (p n) (Crit.seqc (B n) 0) →
      ∀ i : ZMod (p n), ∃ κ : ℂ,
        (‖κ‖ = ‖(B n).mult‖ / 2 ∨ ‖κ‖ = ‖(B n).mult‖ ^ 2 / 4) ∧
        ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(B n).ret i w - ((B n).mult * w + κ * w ^ 2)‖ ≤ A / T')
    (hκ : ∀ n (κ : ℂ), (‖κ‖ = ‖(B n).mult‖ / 2 ∨ ‖κ‖ = ‖(B n).mult‖ ^ 2 / 4) →
      1 / 16 ≤ ‖κ‖ ∧ ‖κ‖ ≤ 1)
    (hKb : ∀ n, ∀ x ∈ ball (0 : ℂ) (1 / 2048), ‖K n x‖ ≤ 1)
    (hKr : ∀ n, ∀ x ∈ ball (0 : ℂ) (1 / 2048), (B n).ret (j n) (K n x) = x) : False := by
  obtain ⟨s, hs, hsε⟩ := hId
  set t : ℝ := min (s / 2) (1 / 4096) with ht
  have ht0 : 0 < t := by positivity
  have hts : (t : ℂ) ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have := min_le_left (s / 2) (1 / 4096); linarith
  have htr : (t : ℂ) ∈ ball (0 : ℂ) (1 / 2048) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have := min_le_right (s / 2) (1 / 4096); linarith
  have ht1 : t ≤ 1 / 4096 := min_le_right _ _
  set ε := t ^ 2 / 1000
  have hε : 0 < ε := by positivity
  have hωε : ∀ᶠ n in (𝒰 : Filter ℕ), ‖(B n).mult - 1‖ < ε := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hμn ε hε
  obtain ⟨n, h1, h2, h3⟩ := ((hsε ε hε).and (hωε.and ((hBig' (max T₀ (max 1 (A / ε)))
      ((le_max_left _ _).trans (le_max_right _ _))).filter_mono h𝒰))).exists
  obtain ⟨κ, h4, h5⟩ := hret n _ (le_max_left _ _) h3 (j n)
  have h6 := h1 t hts
  have h7 := h5 (K n t) (hKb n t htr)
  have h8 := hKr n t htr
  have h9 : A / max T₀ (max 1 (A / ε)) ≤ ε := by
    rw [div_le_iff₀ (lt_max_of_lt_right (lt_max_of_lt_left one_pos)), ← div_le_iff₀' hε]
    exact (le_max_right _ _).trans (le_max_right _ _)
  set y := K n t
  have hy1 : ‖y‖ ≤ 1 := hKb n t htr
  have hy2 : t / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le (t : ℂ) y
    rw [Complex.norm_real, Real.norm_of_nonneg ht0.le, norm_sub_rev] at this
    have : ε ≤ t / 2 := by simp only [ε]; nlinarith
    linarith
  rw [h8] at h7
  have h10 : ‖κ * y ^ 2‖ ≤ ‖(t : ℂ) - ((B n).mult * y + κ * y ^ 2)‖ + ‖y - t‖ + ‖((B n).mult - 1)
      * y‖ := by
    calc _ = ‖-((t : ℂ) - ((B n).mult * y + κ * y ^ 2)) - (y - t) - ((B n).mult - 1) * y‖ :=
        by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by rw [norm_neg]))
          le_rfl)
  have h11 : ‖((B n).mult - 1) * y‖ ≤ ε := by
    rw [norm_mul]
    calc _ ≤ ε * 1 := by gcongr
      _ = ε := mul_one ε
  have h12 : 1 / 16 * (t / 2) ^ 2 ≤ ‖κ * y ^ 2‖ := by
    rw [norm_mul, norm_pow]; have := (hκ n κ h4).1; gcongr
  have : 1 / 16 * (t / 2) ^ 2 ≤ 3 * ε := by linarith
  simp only [ε] at this
  nlinarith [pow_pos ht0 2]

private lemma cycle_return_derivatives {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)
    {i : ZMod p} (hu : 0 < B.unit i) :
    Differentiable ℂ (B.ret i) ∧
      deriv (deriv (B.ret i)) 0 = B.unit i * deriv (deriv (f c)^[p]) (B.b i) := by
  have hF : Differentiable ℂ (f c)^[p] := (Quad.differentiable_f _).iterate _
  have hF' : Differentiable ℂ (deriv (f c)^[p]) :=
    (hF.contDiff (n := 2)).differentiable_deriv_two
  have dret (w : ℂ) : HasDerivAt (B.ret i)
      (deriv (f c)^[p] (B.b i + B.unit i * w)) w := by
    have h1 : HasDerivAt (fun w : ℂ => B.b i + B.unit i * w) (B.unit i : ℂ) w := by
      simpa using ((hasDerivAt_id' w).const_mul (B.unit i : ℂ)).const_add (B.b i)
    have h2 := (((hF _).hasDerivAt.comp w h1).sub_const (B.b i)).div_const (B.unit i : ℂ)
    have h3 : (B.unit i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
    rw [mul_div_assoc, div_self h3, mul_one] at h2
    exact h2
  refine ⟨fun w => (dret w).differentiableAt, ?_⟩
  have h1 : HasDerivAt (fun w : ℂ => B.b i + B.unit i * w) (B.unit i : ℂ) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (B.unit i : ℂ)).const_add (B.b i)
  rw [show deriv (B.ret i) = fun w => deriv (f c)^[p] (B.b i + B.unit i * w)
      from
    funext fun w => (dret w).deriv]
  have h2 := ((hF' (B.b i + B.unit i * 0)).hasDerivAt.comp (0 : ℂ) h1).deriv
  rw [mul_zero, add_zero] at h2
  rw [mul_comm]; exact h2

/-- **A.3, "The two smallest moduli are comparable".** For stationary cycles with multipliers
tending to `1` the ratio
`L` does not tend to infinity. `T` is a constant that only depends on `A`. -/
theorem stepA (_hU : Cusp.Uniformization) {A T₀ : ℝ} (hA : 0 < A)
    (hmodel : ∀ (T : ℝ) (c : ℂ) (p : ℕ) (b : ℕ → ℂ), T₀ ≤ T →
      Crit.Big T c p b → ∀ i, 1 ≤ i → i ≤ p → ∃ κ : ℂ, (‖κ‖ = ‖Cusp.mult p b‖ / 2 ∨ ‖κ‖ =
          ‖Cusp.mult p b‖ ^ 2 / 4) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖((fun z => z ^ 2 + c)^[p] (b i + Crit.ell c p b i * w) - b i)
          / Crit.ell c p b i -
        (Cusp.mult p b * w + κ * w ^ 2)‖ ≤ A / T)
    {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] (B : ∀ n, Cycle (c n) (p n))
    (hb : ∀ n, ‖(B n).b 0‖ = (B n).rad) (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 1))
        (hμ1 : ∀ n, (B n).mult ≠ 1)
    (hμ' : ∀ n, ‖(B n).mult - 1‖ ≤ 1 / 2)
    (hd : ∀ n, (B n).dmult = 0) {T : ℝ} (hT₀ : T₀ ≤ T) (hT20 : 20 ≤ T) (hTA : 128 * A ≤ T)
    (hBig : ∀ n, Crit.Big T (c n) (p n) (Crit.seqc (B n) 0))
    (hBig' : ∀ T : ℝ, 1 ≤ T → ∀ᶠ n in atTop, Crit.Big T (c n) (p n) (Crit.seqc (B n) 0))
        : False := by
  have hlow : ∀ n, 1 / 2 ≤ ‖(B n).mult‖ := fun n => by
    have := norm_sub_norm_le (1 : ℂ) (B n).mult; rw [norm_one, norm_sub_rev] at this; linarith
        [hμ' n]
  have hup : ∀ n, ‖(B n).mult‖ ≤ 3 / 2 := fun n => by
    have := norm_sub_norm_le (B n).mult 1; rw [norm_one] at this; linarith [hμ' n]
  have hm0 : ∀ n, (B n).mult ≠ 0 := fun n h => by
    have := hlow n
    rw [h, norm_zero] at this
    linarith
  have hu : ∀ n i, 0 < (B n).unit i := fun n i => (B n).unit_pos (hm0 n) i
  choose j hj using fun n => Finite.exists_min (B n).unit
  set l : ℕ → ℝ := fun n => (B n).unit (j n) with hl
  have hl0 : ∀ n, 0 < l n := fun n => hu n _
  have hlc : ∀ n, (l n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hl0 n).ne'
  -- the model of the return
  have hret : ∀ n (T' : ℝ), T₀ ≤ T' → Crit.Big T' (c n) (p n) (Crit.seqc (B n) 0)
      → ∀ i : ZMod (p n), ∃ κ : ℂ,
      (‖κ‖ = ‖(B n).mult‖ / 2 ∨ ‖κ‖ = ‖(B n).mult‖ ^ 2 / 4) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
        ‖(B n).ret i w - ((B n).mult * w + κ * w ^ 2)‖ ≤ A / T' := fun n T' hT' hn i => by
    obtain ⟨h1, h2, -⟩ := Crit.idx_spec i
    obtain ⟨κ, h3, h4⟩ := hmodel _ _ _ _ hT' hn (Crit.idx i) h1 h2
    rw [Crit.mult_seqc] at h3 h4
    rw [Crit.seqc_idx, ← Crit.unit_eq (B n) (hb n)] at h4
    exact ⟨κ, h3, h4⟩
  have hκ : ∀ n (κ : ℂ), (‖κ‖ = ‖(B n).mult‖ / 2 ∨ ‖κ‖ = ‖(B n).mult‖ ^ 2 / 4) → 1 / 16 ≤ ‖κ‖ ∧
      ‖κ‖ ≤ 1 := fun n κ h => by
    have h1 := hlow n; have h2 := hup n
    rcases h with h | h <;> rw [h] <;> constructor <;> nlinarith
  have hdisj (n : ℕ) {i k : ZMod (p n)} (hik : i ≠ k) :=
    cycle_disjoint_unit_disks (hb n) hT20 (hBig n) hik
  have hsep : ∀ n i k, i ≠ k → 2 * l n ≤ ‖(B n).b i - (B n).b k‖ := by
    intro n i k hik
    have h1 := (disjoint_ball_ball_iff (by have := hu n i; positivity)
        (by have := hu n k; positivity)).1 (hdisj n hik)
    rw [dist_eq_norm] at h1
    have := hj n i; have := hj n k
    simp only [hl]; linarith
  have hdiff (n : ℕ) (i : ZMod (p n)) := (cycle_return_derivatives (B n) (hu n i)).1
  have dret2 (n : ℕ) (i : ZMod (p n)) := (cycle_return_derivatives (B n) (hu n i)).2
  have hT1 : 0 < T := by linarith
  have hAT : A / T ≤ 1 / 128 := by rw [div_le_iff₀ hT1]; linarith
  have hret2 : ∀ n i, 1 / 16 ≤ ‖deriv (deriv ((B n).ret i)) 0‖ ∧ ‖deriv (deriv ((B n).ret i))
      0‖ ≤ 3 := by
    intro n i
    obtain ⟨κ, h1, h2⟩ := hret n T hT₀ (hBig n) i
    have h3 := hκ n κ h1
    have h4 := quad_second (hdiff n i) h2
    have h6 := norm_sub_norm_le (2 * κ) (deriv (deriv ((B n).ret i)) 0)
    have h7 := norm_sub_norm_le (deriv (deriv ((B n).ret i)) 0) (2 * κ)
    rw [norm_sub_rev] at h6
    rw [norm_mul, Complex.norm_ofNat] at h6 h7
    constructor <;> linarith [h3.1, h3.2]
  -- the coefficients of `(1 - μ) Λ^* Q`
  set ω : ℕ → ℂ := fun n => 1 - (B n).mult with hω
  have hω0 : ∀ n, 1 - (B n).mult ≠ 0 := fun n => sub_ne_zero.2 (hμ1 n).symm
  have hcoef : ∀ n i, ω n * ((l n : ℂ) * (B n).a i) = (l n / (B n).unit i : ℂ) * (deriv (deriv ((B
      n).ret i)) 0 / (B n).mult) := by
    intro n i
    have h3 : ((B n).unit i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hu n i).ne'
    rw [dret2, Quad.Cycle.a, ((B n).hasDerivAt_return i).deriv]
    have := hω0 n; have := hm0 n
    simp only [hω]; field_simp
  have hcn : ∀ n i, ‖ω n * ((l n : ℂ) * (B n).a i)‖ ≤ 6 := by
    intro n i
    rw [hcoef, norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hl0 n).le,
      Real.norm_of_nonneg (hu n i).le]
    have h1 : l n / (B n).unit i ≤ 1 := (div_le_one (hu n i)).2 (hj n i)
    have h2 : ‖deriv (deriv ((B n).ret i)) 0‖ / ‖(B n).mult‖ ≤ 6 := by
      rw [div_le_iff₀ (by linarith [hlow n])]; linarith [(hret2 n i).2, hlow n]
    have h3 : 0 ≤ l n / (B n).unit i := div_nonneg (hl0 n).le (hu n i).le
    have h4 := mul_le_mul h1 h2 (by positivity) zero_le_one
    linarith
  have hcj : ∀ n, 1 / 32 ≤ ‖ω n * ((l n : ℂ) * (B n).a (j n))‖ := by
    intro n
    rw [hcoef, div_self (hlc n), one_mul, norm_div, le_div_iff₀ (by linarith [hlow n])]
    linarith [(hret2 n (j n)).1, hup n]
  -- branches
  have hbr : ∀ n (i : ZMod (p n)) (k : ℕ), k ≤ p n → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball ((B
      n).b i) (1 / 2048 * (B n).unit i)) ∧
      (∀ z ∈ ball ((B n).b i) (1 / 2048 * (B n).unit i), (f (c n))^[k] (G z) = z) ∧ G ((B n).b i)
          = (B n).b (i - k) ∧
      MapsTo G (ball ((B n).b i) (1 / 2048 * (B n).unit i)) (ball ((B n).b (i - k))
          ((B n).unit (i - k))) := by
    intro n i k hk
    obtain ⟨h1, h2, h3⟩ := Crit.idx_spec i
    obtain ⟨m, hj1, hj, hjk, G, g1, g2, g3, g4, g5⟩ := (hBig n).branch hT20 h1 h2 hk
    have h4 : i - (k : ZMod (p n)) = m := by
      rw [← h3]
      rcases hjk with h | h
      · rw [← h]; push_cast; ring
      · have : ((Crit.idx i + p n : ℕ) : ZMod (p n)) = Crit.idx i := by simp
        rw [← this, ← h]; push_cast; ring
    have h5 : Crit.seqc (B n) 0 m = (B n).b (i - k) := by rw [h4]; simp [Crit.seqc]
    have h6 : (B n).unit (i - k) = Crit.ell (c n) (p n) (Crit.seqc (B n) 0) m := by
      rw [h4, Crit.unit_eq (B n) (hb n), Crit.idx_eq hj1 hj]
    rw [Crit.seqc_idx, ← Crit.unit_eq (B n) (hb n)] at g1 g2 g5
    rw [Crit.seqc_idx, h5] at g3
    rw [h5, ← h6] at g5
    exact ⟨G, g1, g2, g3, g5⟩
  choose G g1 g2 g3 g4 using fun n (k : ℕ) (hk : k ≤ p n) => hbr n (j n) k hk
  set K : ℕ → ℂ → ℂ := fun n x => (G n (p n) le_rfl ((B n).b (j n) + l n * x) - (B n).b (j n))
      / l n with hKdef
  have hmem : ∀ n, ∀ x ∈ ball (0 : ℂ) (1 / 2048), (B n).b (j n) + l n * x ∈ ball ((B n).b (j n))
      (1 / 2048 * (B n).unit (j n)) := by
    intro n x hx
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (hl0 n).le, mul_comm]
    exact mul_lt_mul_of_pos_right hx (hl0 n)
  have hKG : ∀ n x, (B n).b (j n) + l n * K n x = G n (p n) le_rfl ((B n).b (j n) + l n * x) :=
      fun n x => by
    simp only [hKdef]; have := hlc n; field_simp; ring
  have hKr : ∀ n, ∀ x ∈ ball (0 : ℂ) (1 / 2048), (f (c n))^[p n] ((B n).b (j n) + l n * K n x) =
      (B n).b (j n) + l n * x :=
    fun n x hx => by rw [hKG]; exact g2 n _ le_rfl _ (hmem n x hx)
  have hKd : ∀ n, DifferentiableOn ℂ (K n) (ball 0 (1 / 2048)) := fun n =>
    (((g1 n _ le_rfl).comp (by fun_prop : Differentiable ℂ fun x : ℂ => (B n).b (j n)
        + l n * x).differentiableOn
      (hmem n)).sub_const _).div_const _
  have hK0 : ∀ n, K n 0 = 0 := fun n => by
    simp only [hKdef]; rw [mul_zero, add_zero, g3]; simp
  have hKb : ∀ n, ∀ x ∈ ball (0 : ℂ) (1 / 2048), ‖K n x‖ ≤ 1 := fun n x hx => by
    have h1 := g4 n _ le_rfl (hmem n x hx)
    rw [show j n - ((p n : ℕ) : ZMod (p n)) = j n by simp, ← hKG, mem_ball_iff_norm,
        add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hl0 n).le] at h1
    have h2 : l n * ‖K n x‖ < l n * 1 := by rw [mul_one]; exact h1
    exact (lt_of_mul_lt_mul_left h2 (hl0 n).le).le
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2048) := mem_ball_self (by norm_num)
  have hK1 : ∀ n, deriv (K n) 0 = ((B n).mult)⁻¹ := fun n => by
    have h1 := ((hKd n).differentiableAt (isOpen_ball.mem_nhds h0b)).hasDerivAt
    have h2 : HasDerivAt (fun x => (B n).b (j n) + l n * K n x) (l n * deriv (K n) 0) 0 :=
        (h1.const_mul _).const_add _
    have h3 : HasDerivAt (f (c n))^[p n] (B n).mult ((B n).b (j n) + l n * K n 0) := by
      rw [hK0, mul_zero, add_zero]; exact (B n).hasDerivAt_return _
    have h4 := h3.comp (0 : ℂ) h2
    have h5 : ((f (c n))^[p n] ∘ fun x => (B n).b (j n) + l n * K n x) =ᶠ[𝓝 0] fun x => (B n).b (j
        n) + l n * x :=
      eventually_of_mem (isOpen_ball.mem_nhds h0b) (hKr n)
    have h6 : HasDerivAt (fun x : ℂ => (B n).b (j n) + l n * x) (l n : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (l n : ℂ)).const_add ((B n).b (j n))
    have h7 := (h5.hasDerivAt_iff.1 h4).unique h6
    have := hlc n; have := hm0 n
    field_simp
    have h8 : (l n : ℂ) * ((B n).mult * deriv (K n) 0 - 1) = 0 := by linear_combination h7
    have h9 := (mul_eq_zero.1 h8).resolve_left (hlc n)
    linear_combination h9
  -- the limit
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop := ⟨Ultrafilter.of atTop,
      Ultrafilter.of_le _⟩
  set e : ∀ n, ZMod (p n) → ℂ := fun n i => ((B n).b i - (B n).b (j n)) / l n with he
  have he0 : ∀ n, e n (j n) = 0 := fun n => by simp [he]
  have hes : ∀ n, ∀ i k, i ≠ k → (2 : ℝ) ≤ ‖e n i - e n k‖ := fun n i k hik => by
    simp only [he]
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg (hl0
        n).le, le_div_iff₀ (hl0 n)]
    exact hsep n i k hik
  obtain ⟨S, hS, hSc⟩ := ultra_locConv (𝒰 := 𝒰) fun n => range (e n)
  have h0S : (0 : ℂ) ∈ S := hSc.zero_mem hS fun n => ⟨j n, he0 n⟩
  have hSs := hSc.sep (σ := 2) (by
    rintro n _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hik; exact hes n i k fun h => hik (by rw [h]))
  obtain ⟨N, q, L⟩ := exists_plim (𝒰 := 𝒰) (e := e) (w := ω) (a := fun n i => ω n * ((l n : ℂ)
      * (B n).a i)) (S := S)
    (σ := 2) (C := 6) two_pos (by norm_num) j he0 hes (fun n => by
      simp only [hω]; rw [norm_sub_rev]; linarith [hμ' n]) hcn hS hSs hSc
  have hmass (n : ℕ) := stepA_mass (ω := ω n) (hl0 n)
    (hm0 n) (hμ1 n) (hd n) (hsep n) (fun _ _ => hdisj n) (hKd n) (hKr n)
    (G n) (g1 n) (g2 n) (g3 n) (g4 n) (hmem n) (hKG n)
  choose Gm m1 m2 m3 using hmass
  have hμn : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1) := hμ.mono_left h𝒰
  have hlog : Tendsto (fun n => Real.log ‖(B n).mult‖) 𝒰 (𝓝 0) := by
    have := (Real.continuousAt_log (by norm_num : ‖(1 : ℂ)‖ ≠ 0)).tendsto.comp hμn.norm
    simpa [Function.comp_def] using this
  have hωt : Tendsto ω 𝒰 (𝓝 0) := by simpa using hμn.const_sub 1
  have hId : IdAt (𝒰 : Filter ℕ) K 0 := by
    refine near_id L two_pos j he0 h0S hS hSs ⟨1 / 32, by norm_num, Eventually.of_forall fun n =>
        Or.inr (hcj n)⟩
      (r := 1 / 2048) (by norm_num) (R := 1) (Eventually.of_forall fun n => ⟨hKd n, hKb n⟩)
          (Eventually.of_forall hK0)
      ?_ (G := Gm) (t := fun n => ‖ω n‖ * ((1 : ℕ) * (2 * π * Real.log ‖(B n).mult‖)))
      (Or.inr (Eventually.of_forall fun n => ⟨m1 n, m2 n, m3 n⟩)) ?_
    · simp only [hK1]; simpa using hμn.inv₀ one_ne_zero
    · simpa using hωt.norm.mul ((hlog.const_mul (2 * π)).const_mul (((1 : ℕ) : ℝ)))
  refine quadratic_model_not_near_identity h𝒰 hμn hId hBig' hret hκ hKb (j := j) ?_
  intro n t ht
  have := hKr n t ht
  rw [Quad.Cycle.ret]
  change ((f (c n))^[p n] ((B n).b (j n) + l n * K n t) - _) / (l n : ℂ) = t
  rw [this]
  have := hlc n
  field_simp
  ring

end stepA

section stepB

lemma le_deriv_of_expand {F : ℂ → ℂ} {a z₀ : ℂ} (h : HasDerivAt F a z₀) {k : ℝ}
    (hk : ∀ᶠ z in 𝓝 z₀, k * ‖z - z₀‖ ≤ ‖F z - F z₀‖) : k ≤ ‖a‖ := by
  have h1 := h.tendsto_slope.norm
  refine ge_of_tendsto h1 ?_
  filter_upwards [hk.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h2 h3
  have h3 : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h3)
  rw [slope_def_field, norm_div, le_div_iff₀ h3]; exact h2

variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ}

lemma Closest.le_sp (hcl : Closest B j) (hp : 2 ≤ p) (m : ℕ) : ‖ell B j‖ ≤ sp B m := by
  have hne : (pts B \ {pt B m}).Nonempty := by
    refine ⟨pt B (m + 1), pt_mem B _, fun h => ?_⟩
    have := (pt_eq_iff B).1 h
    have h2 : (m + 1) % p = (m + 0) % p := by simpa using this
    have := Nat.ModEq.add_left_cancel' m (show m + 1 ≡ m + 0 [MOD p] from h2)
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this
    exact one_ne_zero this
  refine (le_infDist hne).2 fun z hz => ?_
  rw [dist_eq_norm]
  exact hcl.sep (pt_mem B m) hz.1 fun h => hz.2 h.symm

lemma Closest.sp_zero (hcl : Closest B j) (hp : 2 ≤ p) (hj : ell B j ≠ 0) : sp B 0 = ‖ell B j‖ := by
  refine le_antisymm ?_ (hcl.le_sp hp 0)
  have h1 : pt B j ∈ pts B \ {pt B 0} := ⟨pt_mem B _, fun h => hj (by rw [ell, h, sub_self])⟩
  refine (infDist_le_dist_of_mem h1).trans (le_of_eq ?_)
  rw [dist_comm, dist_eq_norm, ell]

/-- **(A.12)**: `ℓ_m`-free form `(f^m)'(b_0) a_m + (f^m)''(b_0) / (f^m)'(b_0) = a_0`. -/
lemma coef_transport (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (m : ℕ) :
    Dm B m * B.a (m : ZMod p) + deriv (deriv (f c)^[m]) (pt B 0) / Dm B m = B.a 0 := by
  induction m with
  | zero =>
    have : deriv (deriv (f c)^[0]) (pt B 0) = 0 := by
      rw [Function.iterate_zero, show deriv (id : ℂ → ℂ) = fun _ => 1 from funext fun x =>
          deriv_id x]; simp
    rw [this]; simp [Dm_zero]
  | succ m ih =>
    have dF := diff_iter (c := c) m
    have dF' : Differentiable ℂ (deriv (f c)^[m]) := (dF.contDiff (n := 2)).differentiable_deriv_two
    have hb : pt B m ≠ 0 := B.b_ne h0 _
    have hD := Dm_ne B h0 m
    have e1 : deriv (f c)^[m + 1] = fun z => 2 * (f c)^[m] z * deriv (f c)^[m] z := by
      funext z
      rw [Function.iterate_succ']
      exact ((Quad.hasDerivAt_f c _).comp z (dF z).hasDerivAt).deriv
    have e2 : deriv (deriv (f c)^[m + 1]) (pt B 0) =
        2 * Dm B m * Dm B m + 2 * pt B m * deriv (deriv (f c)^[m]) (pt B 0) := by
      rw [e1]
      have h2 := (((dF (pt B 0)).hasDerivAt.const_mul 2).fun_mul (dF' (pt B 0)).hasDerivAt).deriv
      rw [h2, iter_pt, zero_add]; rfl
    have e3 : Dm B (m + 1) = 2 * pt B m * Dm B m := by
      rw [Dm, e1]; simp only []; rw [iter_pt, zero_add]; rfl
    have e4 := B.a_eq h0 h1 (m : ZMod p)
    have e5 : B.b (m : ZMod p) = pt B m := rfl
    rw [e5] at e4
    rw [← ih, e2, e3, e4]
    push_cast
    field_simp
    ring

/-- the simple coefficients in the unit `ℓ`: `|ℓ a_k| ≤ C (1 + |ℓ a_0|)` -/
lemma coef_bound (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hp : 2 ≤ p) (hcl : Closest B j)
    (hj : ell B j ≠ 0) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 1 ≤ C) (hT : Transport B ρ C) (i : ZMod p) :
    ‖ell B j * B.a i‖ ≤ C * (1 + 8 * C ^ 2 / ρ) * (1 + ‖ell B j * B.a 0‖) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m < p, (m : ZMod p) = i := ⟨i.val, ZMod.val_lt i, by simp⟩
  have hs0 := hcl.sp_zero hp hj
  have hs : 0 < sp B 0 := by rw [hs0]; exact norm_pos_iff.2 hj
  have hC0 : 0 < C := by linarith
  have hE : 0 ≤ 8 * C ^ 2 / ρ := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [Nat.cast_zero]
    have : 1 ≤ C * (1 + 8 * C ^ 2 / ρ) := by nlinarith
    calc _ ≤ 1 * (1 + ‖ell B j * B.a 0‖) := by linarith
      _ ≤ _ := by gcongr
  have hsm : sp B 0 ≤ sp B m := by rw [hs0]; exact hcl.le_sp hp m
  have hsm0 : 0 < sp B m := hs.trans_le hsm
  have hb := fun z hz => hT.bound 0 m hm1 hm.le z hz
  simp only [zero_add] at hb
  -- lower bound for the derivative
  have hD : C⁻¹ * (sp B m / sp B 0) ≤ ‖Dm B m‖ := by
    refine le_deriv_of_expand (diff_iter (c := c) m (pt B 0)).hasDerivAt ?_
    filter_upwards [ball_mem_nhds (pt B 0) (by positivity : 0 < ρ * sp B 0)] with z hz
    have h2 := (hb z hz).2.1
    rw [iter_pt, zero_add]
    rw [le_div_iff₀ hsm0] at h2
    refine le_trans (le_of_eq ?_) h2
    field_simp
  have hD1 : C⁻¹ ≤ ‖Dm B m‖ := by
    refine le_trans ?_ hD
    have : 1 ≤ sp B m / sp B 0 := (one_le_div hs).2 hsm
    exact le_mul_of_one_le_right (by positivity) this
  -- upper bound for the second derivative
  have h2 := Quad.NT.second_deriv_le (F := (f c)^[m]) (b := pt B 0) (b' := pt B m)
      (by positivity : 0 < ρ * sp B 0)
    (diff_iter m).differentiableOn (M := C * ρ * sp B m) fun z hz => by
      have h3 := (hb z hz).2.2
      rw [div_le_iff₀ hsm0] at h3
      refine h3.trans ?_
      rw [mem_ball, dist_eq_norm] at hz
      have : ‖z - pt B 0‖ / sp B 0 ≤ ρ := (div_le_iff₀ hs).2 hz.le
      gcongr
  have hDpos : 0 < ‖Dm B m‖ := lt_of_lt_of_le (by positivity) hD1
  have h3 : ‖ell B j * (deriv (deriv (f c)^[m]) (pt B 0) / Dm B m)‖ ≤ 8 * C ^ 2 / ρ := by
    rw [norm_mul, norm_div, ← hs0]
    calc sp B 0 * (‖deriv (deriv (f c)^[m]) (pt B 0)‖ / ‖Dm B m‖)
        ≤ sp B 0 * (8 * (C * ρ * sp B m) / (ρ * sp B 0) ^ 2 / (C⁻¹ * (sp B m / sp B 0))) :=
            by gcongr
      _ = _ := by field_simp
  have h4 : ell B j * B.a (m : ZMod p) = (ell B j * B.a 0 - ell B j * (deriv (deriv (f c)^[m])
      (pt B 0) / Dm B m)) / Dm B m := by
    rw [← coef_transport h0 h1 m]; have := Dm_ne B h0 m; field_simp; ring
  rw [h4, norm_div, div_le_iff₀ hDpos]
  have h5 : ‖ell B j * B.a 0 - ell B j * (deriv (deriv (f c)^[m]) (pt B 0) / Dm B m)‖ ≤ ‖ell B j *
      B.a 0‖ + 8 * C ^ 2 / ρ :=
    (norm_sub_le _ _).trans (by linarith)
  refine h5.trans ?_
  have h6 : 1 ≤ C * ‖Dm B m‖ := by
    calc 1 = C * C⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have h7 : ‖ell B j * B.a 0‖ + 8 * C ^ 2 / ρ ≤ (1 + 8 * C ^ 2 / ρ) * (1 + ‖ell B j * B.a 0‖) := by
    have := mul_nonneg hE (norm_nonneg (ell B j * B.a 0)); nlinarith
  calc _ ≤ 1 * ((1 + 8 * C ^ 2 / ρ) * (1 + ‖ell B j * B.a 0‖)) := by linarith
    _ ≤ (C * ‖Dm B m‖) * ((1 + 8 * C ^ 2 / ρ) * (1 + ‖ell B j * B.a 0‖)) := by gcongr
    _ = _ := by ring

end stepB

section stepB

/-- **A.3, "The return near a closest pair".** For stationary cycles with multipliers tending to
`1` and bounded ratio
`L`, the return `G` tends to the identity on a fixed disk about `0`. -/
theorem stepB (hU : Cusp.Uniformization) {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n,
    Cycle (c n) (p n)}
    {j : ℕ → ℕ} (hp : ∀ n, 2 ≤ p n) (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 1)) (hμ1 : ∀ n,
        (B n).mult ≠ 1)
    (hμ' : ∀ n, ‖(B n).mult - 1‖ ≤ 1 / 2) (hd : ∀ n, (B n).dmult = 0) {K : ℝ} (hK : 1 ≤ K)
        (hL : ∀ n, RatioLe (B n) K)
    (hj : ∀ n, ell (B n) (j n) ≠ 0) (hcl : ∀ n, Closest (B n) (j n)) :
    ∃ r > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ ball (0 : ℂ) r, ‖GG (B n) (j n) x - x‖ ≤ ε := by
  have hlow : ∀ n, 1 / 2 ≤ ‖(B n).mult‖ := fun n => by
    have := norm_sub_norm_le (1 : ℂ) (B n).mult; rw [norm_one, norm_sub_rev] at this; linarith
        [hμ' n]
  have hup : ∀ n, ‖(B n).mult‖ ≤ 2 := fun n => by
    have := norm_sub_norm_le (B n).mult 1; rw [norm_one] at this; linarith [hμ' n]
  have hm0 : ∀ n, (B n).mult ≠ 0 := fun n h => by
    have := hlow n
    rw [h, norm_zero] at this
    linarith
  obtain ⟨ρ, C, hρ, hρ3, hC, hT'⟩ := (cuspLemmas hU).l25 K hK
  have hT : ∀ n, Transport (B n) ρ C := fun n => hT' _ _ (B n) (hp n) (hm0 n) (hup n) (hL n)
  set lam : ℕ → ℂ := fun n => ell (B n) (j n) with hlam
  have hs0 : ∀ n, sp (B n) 0 = ‖lam n‖ := fun n => (hcl n).sp_zero (hp n) (hj n)
  have hl : ∀ n, 0 < ‖lam n‖ := fun n => norm_pos_iff.2 (hj n)
  have hPsi : ∀ n x, pt (B n) 0 + lam n * x = Psi (B n) (j n) 0 x := fun n x => by rw [Psi, lm_zero]
  have hG : ∀ n x, (f (c n))^[p n] (pt (B n) 0 + lam n * x) = pt (B n) 0 + lam n * GG (B n) (j n)
      x := fun n x => by
    rw [hPsi, hPsi, Psi_GG _ (hm0 n) (hj n)]
  have hmem : ∀ n, ∀ x ∈ ball (0 : ℂ) ρ, pt (B n) 0 + lam n * x ∈ ball (pt (B n) 0) (ρ * sp (B n)
      0) := fun n x hx => by
    rw [mem_ball_zero_iff] at hx
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, hs0, mul_comm]
    exact mul_lt_mul_of_pos_right hx (hl n)
  have hinj : ∀ n, InjOn (GG (B n) (j n)) (ball 0 ρ) := fun n x hx y hy h => by
    have h1 := (hT n).inj 0 (p n) (by have := hp n; omega) le_rfl (hmem n x hx) (hmem n y hy)
        (by rw [hG, hG, h])
    exact mul_left_cancel₀ (hj n) (add_left_cancel h1)
  have hGb : ∀ n, ∀ x ∈ ball (0 : ℂ) ρ, ‖GG (B n) (j n) x‖ ≤ 1 / 3 := fun n x hx => by
    have h1 := ((hT n).bound 0 (p n) (by have := hp n; omega) le_rfl _ (hmem n x hx)).1
    rw [zero_add, show pt (B n) (p n) = pt (B n) 0 from pt_p _, hG, mem_ball_iff_norm,
        add_sub_cancel_left, norm_mul] at h1
    have h2 : sp (B n) (p n) = ‖lam n‖ := by rw [← hs0]; simp only [sp, pt_p]
    rw [h2] at h1
    have h3 : ‖lam n‖ * ‖GG (B n) (j n) x‖ < ‖lam n‖ * (1 / 3) := by linarith
    exact (lt_of_mul_lt_mul_left h3 (hl n).le).le
  -- coefficients
  set ω : ℕ → ℂ := fun n => ((max 1 ‖lam n * (B n).a 0‖ : ℝ) : ℂ)⁻¹ with hω
  have hmx : ∀ n, 0 < max 1 ‖lam n * (B n).a 0‖ := fun n => lt_max_of_lt_left one_pos
  have hωn : ∀ n, ‖ω n‖ = (max 1 ‖lam n * (B n).a 0‖)⁻¹ := fun n => by
    simp only [hω]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hmx n).le]
  have hω1 : ∀ n, ‖ω n‖ ≤ 1 := fun n => by rw [hωn]; exact inv_le_one_of_one_le₀ (le_max_left _ _)
  have hC0 : 0 < C := by linarith
  set C₁ := C * (1 + 8 * C ^ 2 / ρ)
  have hC1 : 0 ≤ C₁ := by positivity
  have hcn : ∀ n i, ‖ω n * (lam n * (B n).a i)‖ ≤ 2 * C₁ := by
    intro n i
    have h1 := coef_bound (hm0 n) (hμ1 n) (hp n) (hcl n) (hj n) hρ hC (hT n) i
    rw [norm_mul, hωn, inv_mul_le_iff₀ (hmx n)]
    refine h1.trans ?_
    have h2 : 1 + ‖lam n * (B n).a 0‖ ≤ 2 * max 1 ‖lam n * (B n).a 0‖ := by
      linarith [le_max_left 1 ‖lam n * (B n).a 0‖, le_max_right 1 ‖lam n * (B n).a 0‖]
    calc _ ≤ C₁ * (2 * max 1 ‖lam n * (B n).a 0‖) := by gcongr
      _ = _ := by ring
  have hc0 : ∀ n, 1 ≤ ‖ω n‖ ∨ 1 ≤ ‖ω n * (lam n * (B n).a 0)‖ := by
    intro n
    rcases le_total ‖lam n * (B n).a 0‖ 1 with h | h
    · left; rw [hωn, max_eq_left h, inv_one]
    · right; rw [norm_mul, hωn, max_eq_right h, inv_mul_cancel₀ (by linarith)]
  -- the masses
  set e : ∀ n, ZMod (p n) → ℂ := fun n i => ((B n).b i - pt (B n) 0) / lam n with he
  have he0 : ∀ n, e n 0 = 0 := fun n => by simp [he, pt]
  have hes : ∀ n, ∀ i k, i ≠ k → (1 : ℝ) ≤ ‖e n i - e n k‖ := fun n i k hik => by
    simp only [he]
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, le_div_iff₀ (hl n), one_mul]
    exact hcl n i k hik
  have hdj : ∀ n m k, pt (B n) m ≠ pt (B n) k → Disjoint (ball (pt (B n) m) (sp (B n) m / 3))
      (ball (pt (B n) k) (sp (B n) k / 3)) := by
    intro n m k hmk
    have h1 := sp_le (B := B n) (m := m) (pt_mem _ k) (Ne.symm hmk)
    have h2 := sp_le (B := B n) (m := k) (pt_mem _ m) hmk
    have h3 := sp_pos (B := B n) (hp n) m
    rw [norm_sub_rev] at h1
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith
  have hmass : ∀ n, ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G (ball 0 ρ \ {0}) ∧
      ∫ x in ball 0 ρ \ {0}, G x ≤ ‖ω n‖ * ((1 : ℕ) * (2 * π * Real.log ‖(B n).mult‖)) ∧
      ∀ x ∈ ball (0 : ℂ) ρ \ {0}, ‖pfr (e n) (ω n) (fun i => ω n * (lam n * (B n).a i)) (GG (B n)
          (j n) x) * deriv (GG (B n) (j n)) x ^ 2 -
          pfr (e n) (ω n) (fun i => ω n * (lam n * (B n).a i)) x‖ +
        ‖pfr (e n) (ω n) (fun i => ω n * (lam n * (B n).a i)) x‖ -
        ‖pfr (e n) (ω n) (fun i => ω n * (lam n * (B n).a i)) (GG (B n) (j n) x) * deriv (GG (B n)
            (j n)) x ^ 2‖ ≤ G x := by
    intro n
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
    have hG0 : GG (B n) (j n) 0 = 0 := by
      have := hG n 0
      rw [mul_zero, add_zero, iter_pt, zero_add, pt_p] at this
      have h2 : lam n * GG (B n) (j n) 0 = 0 := by linear_combination -this
      exact (mul_eq_zero.1 h2).resolve_left (hj n)
    refine defect_ret (B n) (hm0 n) (hμ1 n) (hd n) (isOpen_ball.sdiff isClosed_singleton)
        (pt (B n) 0) (hj n) (ω n)
      (hG n) ((hinj n).mono sdiff_subset) ?_ ?_
    · rintro x ⟨hx, hx0⟩ hr
      have hx0 : x ≠ 0 := hx0
      have h1 := ((hT n).bound 0 (p n) (by have := hp n; omega) le_rfl _ (hmem n x hx)).1
      rw [zero_add, show pt (B n) (p n) = pt (B n) 0 from pt_p _, hG] at h1
      have h2 : sp (B n) (p n) = sp (B n) 0 := by simp only [sp, pt_p]
      rw [h2] at h1
      have h3 : pt (B n) 0 + lam n * GG (B n) (j n) x = pt (B n) 0 := by
        by_contra hne
        have h4 := sp_le (B := B n) (m := 0) hr hne
        rw [mem_ball_iff_norm] at h1
        have := sp_pos (B := B n) (hp n) 0
        linarith
      have h5 : lam n * GG (B n) (j n) x = 0 := by linear_combination h3
      have h6 := (mul_eq_zero.1 h5).resolve_left (hj n)
      exact hx0 (hinj n hx h0b (by rw [h6, hG0]))
    · refine overlap_one (F := fun i => (f (c n))^[i] ∘ fun x => pt (B n) 0 + lam n * x)
        (fun i => ball (pt (B n) i) (sp (B n) i / 3)) ?_ ?_
      · rintro i hi1 hi _ ⟨x, hx, rfl⟩
        have := ((hT n).bound 0 i hi1 hi _ (hmem n x hx.1)).1
        rwa [zero_add] at this
      · intro a b ha1 ha hb1 hb hab
        refine hdj n a b fun h => hab ?_
        have h2 := (pt_eq_iff (B n)).1 h
        rcases eq_or_lt_of_le ha with h3 | h3 <;> rcases eq_or_lt_of_le hb with h4 | h4
        · omega
        · rw [h3, Nat.mod_self, Nat.mod_eq_of_lt h4] at h2; omega
        · rw [h4, Nat.mod_self, Nat.mod_eq_of_lt h3] at h2; omega
        · rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h2
  choose Gm m1 m2 m3 using hmass
  -- along every ultrafilter
  have hdG : ∀ n, Differentiable ℂ (GG (B n) (j n)) := fun n => differentiable_GG (B n)
  have main : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → IdAt (𝒰 : Filter ℕ) (fun n => GG (B n)
      (j n)) 0 := by
    intro 𝒰 h𝒰
    obtain ⟨S, hS, hSc⟩ := ultra_locConv (𝒰 := 𝒰) fun n => range (e n)
    have h0S : (0 : ℂ) ∈ S := hSc.zero_mem hS fun n => ⟨0, he0 n⟩
    have hSs := hSc.sep (σ := 1) (by
      rintro n _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hik; exact hes n i k fun h => hik (by rw [h]))
    obtain ⟨N, q, L⟩ := exists_plim (𝒰 := 𝒰) (e := e) (w := ω) (a := fun n i => ω n * (lam n * (B
        n).a i)) (S := S)
      (σ := 1) (C := 2 * C₁) one_pos (by positivity) (fun n => 0) he0 hes hω1 hcn hS hSs hSc
    have hμn : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1) := hμ.mono_left h𝒰
    have hlog : Tendsto (fun n => Real.log ‖(B n).mult‖) 𝒰 (𝓝 0) := by
      have := (Real.continuousAt_log (by norm_num : ‖(1 : ℂ)‖ ≠ 0)).tendsto.comp hμn.norm
      simpa [Function.comp_def] using this
    have hlog1 : ∀ n, 0 ≤ (1 : ℕ) * (2 * π * Real.log ‖(B n).mult‖) := fun n => by
      have h1 := (m1 n); have h2 := m2 n
      by_contra hneg
      push Not at hneg
      have h3 : 0 ≤ ∫ x in ball 0 ρ \ {0}, Gm n x := by
        refine MeasureTheory.setIntegral_nonneg (isOpen_ball.sdiff
            isClosed_singleton).measurableSet fun x hx => ?_
        refine le_trans ?_ (m3 n x hx)
        have := norm_sub_norm_le (pfr (e n) (ω n) (fun i => ω n * (lam n * (B n).a i)) (GG (B n)
            (j n) x) * deriv (GG (B n) (j n)) x ^ 2)
          (pfr (e n) (ω n) (fun i => ω n * (lam n * (B n).a i)) x)
        linarith
      have h4 : 0 < ‖ω n‖ := by rw [hωn]; exact inv_pos.2 (hmx n)
      have := mul_neg_of_pos_of_neg h4 hneg
      linarith
    refine near_id L one_pos (fun n => 0) he0 h0S hS hSs ⟨1, one_pos, Eventually.of_forall hc0⟩
      (r := ρ) hρ (R := 1 / 3) (Eventually.of_forall fun n => ⟨(hdG n).differentiableOn, hGb n⟩)
      (Eventually.of_forall fun n => ?_) ?_ (G := Gm) (t := fun n => (1 : ℕ) * (2 * π * Real.log
          ‖(B n).mult‖))
      (Or.inl (Eventually.of_forall fun n => ⟨m1 n, (m2 n).trans (mul_le_of_le_one_left (hlog1 n)
          (hω1 n)), m3 n⟩)) ?_
    · have := hG n 0
      rw [mul_zero, add_zero, iter_pt, zero_add, pt_p] at this
      have h2 : lam n * GG (B n) (j n) 0 = 0 := by linear_combination -this
      exact (mul_eq_zero.1 h2).resolve_left (hj n)
    · refine hμn.congr fun n => ?_
      have h1 : HasDerivAt (fun x => pt (B n) 0 + lam n * x) (lam n) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (lam n)).const_add (pt (B n) 0)
      have h2 : HasDerivAt (f (c n))^[p n] (B n).mult (pt (B n) 0 + lam n * 0) := by
        rw [mul_zero, add_zero]; exact (B n).hasDerivAt_return _
      have h3 := h2.comp (0 : ℂ) h1
      have h4 : ((f (c n))^[p n] ∘ fun x => pt (B n) 0 + lam n * x) = fun x => pt (B n)
          0 + lam n * GG (B n) (j n) x :=
        funext (hG n)
      rw [h4] at h3
      have h5 := h3.unique (((hdG n 0).hasDerivAt.const_mul (lam n)).const_add (pt (B n) 0))
      rw [mul_comm] at h5
      exact mul_left_cancel₀ (hj n) h5
    · simpa using (hlog.const_mul (2 * π)).const_mul (((1 : ℕ) : ℝ))
  refine ⟨ρ / 4, by positivity, fun ε hε => ?_⟩
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have h1 := IdAt.spread hρ (Eventually.of_forall fun n => (hdG n).differentiableOn)
      (Eventually.of_forall hinj) (main 𝒰 h𝒰)
  filter_upwards [IdAt.compact (isCompact_closedBall (0 : ℂ) (ρ / 4))
    (fun x hx => h1 x (closedBall_subset_ball (by linarith) hx)) hε] with n hn x hx
  exact hn x (ball_subset_closedBall hx)

end stepB

section polar
open MeasureTheory

/-- integration in polar coordinates over an annulus (or a punctured disk) -/
lemma integral_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {x : ℂ}
    {a b : ℝ}
    (ha : 0 ≤ a) (hf : ContinuousOn f {z | a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b}) :
    ∫ z in {z | a < ‖z - x‖ ∧ ‖z - x‖ < b}, f z = ∫ s in Ioo a b, (2 * π * s) • Real.circleAverage
        f x s := by
  set D : Set ℂ := {z | a < ‖z - x‖ ∧ ‖z - x‖ < b}
  have hcn : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
  have hD : MeasurableSet D := ((isOpen_lt continuous_const hcn).inter (isOpen_lt hcn
      continuous_const)).measurableSet
  have e1 : ∫ z in D, f z = ∫ w, D.indicator f (x + w) := by
    rw [← integral_indicator hD, ← integral_add_left_eq_self (D.indicator f) x]
  have e2 := Complex.integral_comp_polarCoord_symm fun w => D.indicator f (x + w)
  have hsymm : ∀ p : ℝ × ℝ, x + Complex.polarCoord.symm p = circleMap x p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
  rw [e1, ← e2]
  have hT : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have e3 : ∫ p in polarCoord.target, p.1 • D.indicator f (x + Complex.polarCoord.symm p) =
      ∫ p in Ioo a b ×ˢ Ioo (-π) π, p.1 • f (circleMap x p.1 p.2) := by
    have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp => ⟨ha.trans_lt hp.1.1, hp.2⟩
    have e4 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun p : ℝ × ℝ => p.1 • D.indicator f (x + Complex.polarCoord.symm p))
      (polarCoord.open_target.measurableSet) hsub (by
        rintro p ⟨hp, hp'⟩
        have hp0 : 0 < p.1 := hp.1
        have : circleMap x p.1 p.2 ∉ D := fun h => hp' ⟨by
          have h : a < ‖_ - x‖ ∧ ‖_ - x‖ < b := h
          rwa [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp0] at h, hp.2⟩
        change p.1 • D.indicator f (x + Complex.polarCoord.symm p) = 0
        rw [hsymm, indicator_of_notMem this, smul_zero])
    rw [e4]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have hp0 : 0 < p.1 := ha.trans_lt hp.1.1
    have : circleMap x p.1 p.2 ∈ D := by
      change a < ‖_ - x‖ ∧ ‖_ - x‖ < b
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp0]; exact hp.1
    change p.1 • D.indicator f (x + Complex.polarCoord.symm p) = _
    rw [hsymm, indicator_of_mem this]
  rw [e3]
  have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 • f (circleMap x p.1 p.2)) (Icc a b ×ˢ Icc (-π)
      π) := by
    refine continuousOn_fst.smul (hf.comp ?_ ?_)
    · have : Continuous fun p : ℝ × ℝ => circleMap x p.1 p.2 := by unfold circleMap; fun_prop
      exact this.continuousOn
    · rintro p ⟨hp, -⟩
      change a ≤ ‖_ - x‖ ∧ ‖_ - x‖ ≤ b
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg (ha.trans hp.1)]; exact hp
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (circleMap x p.1 p.2)) (Ioo a b ×ˢ Ioo (-π)
      π) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono
        Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  simp only []
  rw [integral_smul, Real.circleAverage_eq_integral_add (-π)]
  have : ∫ θ in (0 : ℝ)..2 * π, f (circleMap x s (θ + -π)) = ∫ θ in Ioo (-π) π, f (circleMap x s
      θ) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap x s θ)) (-π),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    congr 2; ring_nf
  rw [this, smul_smul]
  congr 1
  field_simp

/-- **Mean value property over disks.** -/
lemma area_mean {g : ℂ → ℂ} {x : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hg : DifferentiableOn ℂ
    g (ball x R)) :
    ∫ z in ball x r, g z = ((π * r ^ 2 : ℝ) : ℂ) * g x := by
  have hsub : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have e : ball x r =ᵐ[volume] {z | 0 < ‖z - x‖ ∧ ‖z - x‖ < r} := by
    have h1 : {z | 0 < ‖z - x‖ ∧ ‖z - x‖ < r} = ball x r \ {x} := by
      ext z; simp [dist_eq_norm, sub_eq_zero, and_comm]
    rw [h1]
    exact (sdiff_null_ae_eq_self (measure_singleton x)).symm
  rw [setIntegral_congr_set e, integral_annulus le_rfl]
  · have h2 : ∫ s in Ioo 0 r, (2 * π * s) • Real.circleAverage g x s = ∫ s in Ioo 0 r,
      ((2 * π * s : ℝ) : ℂ) * g x := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      show (2 * π * s) • Real.circleAverage g x s = _
      rw [DiffContOnCl.circleAverage, Complex.real_smul]
      rw [abs_of_pos hs.1]
      exact (hg.mono ((closedBall_subset_closedBall hs.2.le).trans hsub)).diffContOnCl_ball
          subset_rfl
    rw [h2, integral_mul_const, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul, integral_id]
    congr 2; ring
  · refine hg.continuousOn.mono fun z hz => hsub ?_
    rw [mem_closedBall, dist_eq_norm]; exact hz.2

lemma volume_real_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = π * r ^ 2 := by
  rw [measureReal_def, Complex.volume_ball]
  simp [hr]; ring

/-- **Harnack's inequality for a holomorphic function with values near `[0, ∞)`**, in the mean. -/
lemma harnack {g : ℂ → ℂ} {x : ℂ} {s t : ℝ} (hs : 0 < s) (hg : DifferentiableOn ℂ g (ball x (3 *
    s)))
    (hg1 : ∀ z ∈ ball x (2 * s), ‖g z‖ ≤ 1 / 4) {G : ℂ → ℝ} (hG : IntegrableOn G (ball x (2 * s)))
    (ht : 0 ≤ t) (hGt : ∫ z in ball x (2 * s), G z ≤ t)
    (hgG : ∀ z ∈ ball x (2 * s), ‖g z‖ - (g z).re - ‖g z‖ ^ 2 ≤ G z) :
    ∀ y ∈ ball x s, ‖g y‖ ≤ 6 * ‖g x‖ + t / s ^ 2 := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hsub : closedBall x (2 * s) ⊆ ball x (3 * s) := closedBall_subset_ball (by linarith)
  have hgi : IntegrableOn g (ball x (2 * s)) :=
    ((hg.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
  have hre : IntegrableOn (fun z => (g z).re) (ball x (2 * s)) := hgi.re
  have h1 := area_mean (by linarith : 0 < 2 * s) (by linarith) hg
  have h2 : ∫ z in ball x (2 * s), (g z).re = π * (2 * s) ^ 2 * (g x).re := by
    have := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul] at this
    rw [← this]
    exact integral_re hgi
  have h3 : ∫ z in ball x (2 * s), ‖g z‖ ≤ 4 / 3 * (π * (2 * s) ^ 2 * ‖g x‖ + t) := by
    have h4 : ∫ z in ball x (2 * s), 3 / 4 * ‖g z‖ ≤ ∫ z in ball x (2 * s), ((g z).re + G z) := by
      refine setIntegral_mono_on (hgi.norm.const_mul _) (hre.add hG) measurableSet_ball fun z hz
          => ?_
      have h5 := hgG z hz; have h6 := hg1 z hz
      have : ‖g z‖ ^ 2 ≤ 1 / 4 * ‖g z‖ := by nlinarith [norm_nonneg (g z)]
      linarith
    rw [integral_const_mul, integral_add hre hG, h2] at h4
    have h5 : π * (2 * s) ^ 2 * (g x).re ≤ π * (2 * s) ^ 2 * ‖g x‖ := by
      gcongr; exact re_le_norm _
    linarith
  have hsub2 : ball y s ⊆ ball x (2 * s) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x; linarith
  have h6 : π * s ^ 2 * ‖g y‖ ≤ ∫ z in ball x (2 * s), ‖g z‖ := by
    have h7 := area_mean (g := g) (x := y) (r := s) (R := 2 * s) hs (by linarith)
        (hg.mono fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have := norm_sub_le_norm_sub_add_norm_sub z y x; linarith)
    calc π * s ^ 2 * ‖g y‖ = ‖∫ z in ball y s, g z‖ := by
          rw [h7, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ z in ball y s, ‖g z‖ := norm_integral_le_integral_norm _
      _ ≤ _ := setIntegral_mono_set hgi.norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall hsub2)
  have hG0 : 0 ≤ t + π * (2 * s) ^ 2 * ‖g x‖ := by
    have : 0 ≤ ∫ z in ball x (2 * s), ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
    linarith
  have hpi := Real.pi_gt_three
  have h8 : π * s ^ 2 * ‖g y‖ ≤ π * s ^ 2 * (6 * ‖g x‖ + t / s ^ 2) := by
    have e : π * s ^ 2 * (6 * ‖g x‖ + t / s ^ 2) = 6 * (π * s ^ 2 * ‖g x‖) + π * t := by field_simp
    rw [e]
    have h9 : 0 ≤ π * s ^ 2 * ‖g x‖ := by positivity
    have h10 : π * (2 * s) ^ 2 * ‖g x‖ = 4 * (π * s ^ 2 * ‖g x‖) := by ring
    rw [h10] at h3 hG0
    set m := π * s ^ 2 * ‖g x‖
    nlinarith
  exact le_of_mul_le_mul_left h8 (by positivity)

end polar

section stat

/-- **The situation in A.3 after "The return on the whole plane"**, along an ultrafilter:
stationary cycles with
multipliers tending to `1` for which the conclusions of the identity lemma hold. The last field is
the bound for the
simple coefficients that follows from (A.12). -/
structure Stat (𝒰 : Ultrafilter ℕ) {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] (B : ∀ n,
    Cycle (c n) (p n)) (j : ℕ → ℕ)
    (S : Set ℂ) (η : ℂ → ℂ) (C₀ : ℝ) : Prop where
  two : ∀ n, 2 ≤ p n
  m0 : ∀ n, (B n).mult ≠ 0
  m1 : ∀ n, (B n).mult ≠ 1
  stat : ∀ n, (B n).dmult = 0
  ell_ne : ∀ n, ell (B n) (j n) ≠ 0
  closest : ∀ n, Closest (B n) (j n)
  lim : Tendsto (fun n => (B n).mult) 𝒰 (𝓝 1)
  good : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in 𝒰, Good (B n) (j n) L ε
  partC : PartC (𝒰 : Filter ℕ) B j S η
  C_nonneg : 0 ≤ C₀
  coef : ∀ n i, ‖ell (B n) (j n) * (B n).a i‖ ≤ C₀ * (1 + ‖ell (B n) (j n) * (B n).a 0‖)

/-- **Lemma A.4, first part.** If `f^m` maps a point of `Ψ(D(0, r))` into this set, then `|ℓ_m| ≈
|ℓ|` and the mark of
`b_m` lies in a disk of radius about `2 r`. -/
lemma Good.return_index {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ} {L ε : ℝ}
    (g : Good B j L ε) (hε : 0 < ε)
    (hcl : Closest B j) (hp : 2 ≤ p) {m : ℕ} (hm : m ≤ p) {r : ℝ} (hr : 0 ≤ r) (hεr : 8 * ε * (r +
        1) ≤ 1) (hL : 6 * r + 20 ≤ L)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (h : (f c)^[m] (Psi B j 0 x) = Psi B j 0 y) :
    ‖lm B j m‖ ≤ (1 + 4 * ε) * ‖ell B j‖ ∧ ‖PsiI B j 0 (pt B m)‖ ≤ 2 * r + 1 := by
  have hj := g.ell_ne
  have hε8 : ε ≤ 1 / 8 := by nlinarith
  have hl : 0 < ‖ell B j‖ := norm_pos_iff.2 hj
  have hlm : 0 < ‖lm B j m‖ := norm_pos_iff.2 (lm_ne B g.mult_ne hj m)
  have h1 := g.spacing hε hcl hm (by linarith)
  have h2 := hcl.le_sp hp m
  have h3 : ‖ell B j‖ ≤ (1 + 2 * ε) * ‖lm B j m‖ := by
    have := (abs_le.1 h1).2
    have : sp B m / ‖lm B j m‖ ≤ 1 + 2 * ε := by linarith
    exact h2.trans ((div_le_iff₀ hlm).1 this)
  have hT := g.T_near m hm x (by linarith)
  have hT' : ‖TT B j m x‖ ≤ r + ε := by
    have := norm_sub_norm_le (TT B j m x) x; linarith
  have e1 : pt B m + lm B j m * TT B j m x = pt B 0 + ell B j * y := by
    have := Psi_TT B g.mult_ne hj m x
    rw [h, Psi, Psi, lm_zero] at this; exact this
  have e2 : ‖pt B 0 - pt B m‖ ≤ ‖lm B j m‖ * (r + ε) + ‖ell B j‖ * r := by
    have : pt B 0 - pt B m = lm B j m * TT B j m x - ell B j * y := by linear_combination -e1
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]; gcongr
  have e3 : ‖PsiI B j m (pt B 0)‖ ≤ 3 * r + 2 := by
    rw [norm_PsiI, div_le_iff₀ hlm]
    have : ‖ell B j‖ * r ≤ (1 + 2 * ε) * ‖lm B j m‖ * r := by gcongr
    have h4 : 0 ≤ ‖lm B j m‖ * r := by positivity
    nlinarith
  have e4 : ‖PsiI B j m (pt B j) - PsiI B j m (pt B 0)‖ ≤ 2 := by
    rw [PsiI_sub, norm_div, div_le_iff₀ hlm]
    have : pt B j - pt B 0 = ell B j := rfl
    rw [this]; nlinarith
  have e5 : ‖PsiI B j m (pt B j)‖ ≤ 3 * r + 4 := by
    have := norm_sub_norm_le (PsiI B j m (pt B j)) (PsiI B j m (pt B 0)); linarith
  have h5 := g.sep hε hcl hm (pt_mem B 0) (pt_mem B j) (fun h => hj (by rw [ell, h, sub_self]))
      (by linarith) (by linarith)
  rw [norm_sub_rev, PsiI_sub, norm_div, le_div_iff₀ hlm, show pt B j - pt B 0 = ell B j from rfl]
      at h5
  have h6 : ‖lm B j m‖ ≤ (1 + 4 * ε) * ‖ell B j‖ := by
    have h7 : ‖lm B j m‖ * 1 ≤ ‖lm B j m‖ * ((1 + 4 * ε) * (1 - 2 * ε)) := by
      gcongr; nlinarith
    have h8 : (1 + 4 * ε) * ((1 - 2 * ε) * ‖lm B j m‖) ≤ (1 + 4 * ε) * ‖ell B j‖ := by gcongr
    linarith
  refine ⟨h6, ?_⟩
  rw [norm_PsiI, lm_zero, div_le_iff₀ hl, norm_sub_rev]
  refine e2.trans ?_
  have h9 : ‖lm B j m‖ * (r + ε) ≤ (1 + 4 * ε) * ‖ell B j‖ * (r + ε) := by gcongr
  refine (add_le_add h9 le_rfl).trans ?_
  have h10 : (1 + 4 * ε) * (r + ε) + r ≤ 2 * r + 1 := by nlinarith
  calc _ = ((1 + 4 * ε) * (r + ε) + r) * ‖ell B j‖ := by ring
    _ ≤ _ := by gcongr

/-- the bound for the overlap in Lemma A.4 -/
noncomputable def cnt (S : Set ℂ) (r : ℝ) : ℕ := (S ∩ closedBall 0 (2 * r + 3)).ncard

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ}

lemma PartC.fin (h : PartC (𝒰 : Filter ℕ) B j S η) (R : ℝ) : (S ∩ closedBall 0 R).Finite :=
  finite_of_sep (fun a ha b hb hab => h.sep a ha.1 b hb.1 hab) (R := R) fun a ha => by simpa using
      ha.2

lemma Stat.locConv (H : Stat 𝒰 B j S η C₀) : LocConv (𝒰 : Filter ℕ) (fun n => marks (B n) (j n) 0)
    S := by
  intro R ε hε
  filter_upwards [H.partC.conv R ε hε] with n hn
  exact hn 0 (by have := H.two n; omega)

/-- **Lemma A.4, second part.** -/
lemma Stat.overlap (H : Stat 𝒰 B j S η C₀) {r : ℝ} (hr : 0 ≤ r) : ∀ᶠ n in 𝒰, ∀ z,
    ∑ k ∈ Finset.Icc 1 (p n), (((f (c n))^[k] ∘ Psi (B n) (j n) 0) '' closedBall 0 r).indicator
        (fun _ => (1 : ℝ)) z ≤ cnt S r := by
  classical
  set ε := 1 / (16 * (r + 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 8 * ε * ((r + 1 / 2) + 1) ≤ 1 := by
    rw [hε, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε]; exact one_div_le_one_div_of_le two_pos (by linarith)
  filter_upwards [H.good (6 * (r + 1 / 2) + 20) ε hε0, H.locConv (2 * r + 2) (1 / 4)
      (by norm_num)] with n g hconv z
  have hj := H.ell_ne n
  have hcl := H.closest n
  set F : ℕ → ℂ → ℂ := fun k => (f (c n))^[k] ∘ Psi (B n) (j n) 0
  set I := (Finset.Icc 1 (p n)).filter fun k => z ∈ F k '' closedBall 0 r
  have e1 : ∑ k ∈ Finset.Icc 1 (p n), (F k '' closedBall 0 r).indicator (fun _ => (1 : ℝ)) z =
      I.card := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun k _ => by simp [indicator]
  rw [e1]
  norm_cast
  rcases I.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  set k₀ := I.min' hne
  have hk₀ : k₀ ∈ I := I.min'_mem hne
  obtain ⟨hk1, y, hy, hyz⟩ := Finset.mem_filter.1 hk₀
  have hk1 := Finset.mem_Icc.1 hk1
  -- the marks
  have hmark : ∀ k ∈ I, ‖PsiI (B n) (j n) 0 (pt (B n) (k - k₀))‖ ≤ 2 * r + 2 := by
    intro k hk
    obtain ⟨hk2, x, hx, hxz⟩ := Finset.mem_filter.1 hk
    have hk2 := Finset.mem_Icc.1 hk2
    have hle : k₀ ≤ k := I.min'_le k hk
    have hGx := g.G_near x (by have := mem_closedBall_zero_iff.1 hx; linarith)
    have hGy := g.G_near y (by have := mem_closedBall_zero_iff.1 hy; linarith)
    have hx' : ‖GG (B n) (j n) x‖ ≤ r + 1 / 2 := by
      have := norm_sub_norm_le (GG (B n) (j n) x) x; have := mem_closedBall_zero_iff.1 hx; linarith
    have hy' : ‖GG (B n) (j n) y‖ ≤ r + 1 / 2 := by
      have := norm_sub_norm_le (GG (B n) (j n) y) y; have := mem_closedBall_zero_iff.1 hy; linarith
    have e2 : (f (c n))^[k - k₀] (Psi (B n) (j n) 0 (GG (B n) (j n) x)) = Psi (B n) (j n)
        0 (GG (B n) (j n) y) := by
      rw [Psi_GG _ g.mult_ne hj, Psi_GG _ g.mult_ne hj, ← Function.iterate_add_apply]
      have h1 : (f (c n))^[p n - k₀] z = (f (c n))^[p n] (Psi (B n) (j n) 0 y) := by
        rw [← hyz]; change (f (c n))^[p n - k₀] ((f (c n))^[k₀] _) = _
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk1.2]
      have h2 : (f (c n))^[p n - k₀] z = (f (c n))^[k - k₀ + p n] (Psi (B n) (j n) 0 x) := by
        rw [← hxz]; change (f (c n))^[p n - k₀] ((f (c n))^[k] _) = _
        rw [← Function.iterate_add_apply, show p n - k₀ + k = k - k₀ + p n by omega]
      rw [← h1, h2]
    have := (g.return_index hε0 hcl (H.two n) (m := k - k₀) (by omega) (r := r + 1 / 2)
        (by linarith) hε1 le_rfl hx' hy' e2).2
    linarith
  -- an injection into `S`
  have hS : ∀ k ∈ I, ∃ a ∈ S, ‖PsiI (B n) (j n) 0 (pt (B n) (k - k₀)) - a‖ ≤ 1 / 4 := fun k hk =>
    hconv.1 _ (pt_mem_marks _ _ _ _) (hmark k hk)
  choose! a ha ha' using hS
  have hsub : (I.image a : Set ℂ) ⊆ S ∩ closedBall 0 (2 * r + 3) := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    refine ⟨ha k hk, mem_closedBall_zero_iff.2 ?_⟩
    have h1 := hmark k hk; have h2 := ha' k hk
    have := norm_sub_norm_le (a k) (PsiI (B n) (j n) 0 (pt (B n) (k - k₀)))
    rw [norm_sub_rev] at this; linarith
  have hinj : InjOn a I := by
    intro k hk l hl hkl
    have hk : k ∈ I := hk
    have hl : l ∈ I := hl
    have h1 := ha' k hk; have h2 := ha' l hl
    rw [← hkl, norm_sub_rev] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (PsiI (B n) (j n) 0 (pt (B n) (k - k₀))) (a k)
      (PsiI (B n) (j n) 0 (pt (B n) (l - k₀)))
    have hkp := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).2
    have hlp := (Finset.mem_Icc.1 (Finset.mem_filter.1 hl).1).2
    have hkl' : k₀ ≤ k := I.min'_le k hk
    have hll' : k₀ ≤ l := I.min'_le l hl
    by_contra hne
    have h4 := hcl.marks hj (pt_mem (B n) (k - k₀)) (pt_mem (B n) (l - k₀)) fun h => hne (by
      have := pt_inj (B n) (by omega) (by omega) h; omega)
    linarith
  calc I.card = (I.image a).card := (Finset.card_image_of_injOn hinj).symm
    _ = (I.image a : Set ℂ).ncard := (ncard_coe_finset _).symm
    _ ≤ _ := ncard_le_ncard hsub (H.partC.fin _)

end stat

section nrm

lemma pfr_mul {κ : Type} [Fintype κ] (e : κ → ℂ) (ω w : ℂ) (a : κ → ℂ) (x : ℂ) :
    pfr e (ω * w) (fun i => ω * a i) x = ω * pfr e w a x := by
  rw [pfr, pfr, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- `Ψ^* Q` -/
noncomputable def PP {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℂ :=
    B.Q (Psi B j 0 x) * ell B j ^ 2

section one
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j : ℕ}

lemma PP_eq (hj : ell B j ≠ 0) (x : ℂ) : PP B j x = pfr (fun i => PsiI B j 0 (B.b i))
    1 (fun i => ell B j * B.a i) x := by
  have h := Q_pfr B (pt B 0) hj 1 x
  simp only [one_mul] at h
  rw [PP, Psi, lm_zero, h]
  simp only [PsiI, lm_zero]

lemma range_marks : (range fun i => PsiI B j 0 (B.b i)) = marks B j 0 := by
  rw [marks, pts, ← range_comp]; rfl

lemma PP_differentiableAt (hj : ell B j ≠ 0) {x : ℂ} (hx : x ∉ marks B j 0) : DifferentiableAt ℂ
    (PP B j) x := by
  rw [show PP B j = fun x => pfr (fun i => PsiI B j 0 (B.b i)) 1 (fun i => ell B j * B.a i)
      x from funext (PP_eq hj)]
  unfold pfr
  refine DifferentiableAt.fun_sum fun i _ => diff_term _ _ _ (sub_ne_zero.2 fun h => hx ?_)
  rw [← range_marks]; exact ⟨i, h.symm⟩

lemma AA_zero (x : ℂ) : AA B (Psi B j 0) 0 x = PP B j x := by
  have : deriv (Psi B j 0) x = ell B j := by
    have h : HasDerivAt (Psi B j 0) (ell B j) x := by
      unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' x).const_mul (ell B j)).const_add (pt
          B 0)
    exact h.deriv
  simp only [AA, Function.iterate_zero, id, Function.id_comp, this, PP]

lemma AA_p (h : B.mult ≠ 0) (hj : ell B j ≠ 0) (x : ℂ) :
    AA B (Psi B j 0) p x = PP B j (GG B j x) * deriv (GG B j) x ^ 2 := by
  have e : (f c)^[p] ∘ Psi B j 0 = fun x => Psi B j 0 (GG B j x) := funext fun x => (Psi_GG B h hj
      x).symm
  have : deriv (fun x => Psi B j 0 (GG B j x)) x = ell B j * deriv (GG B j) x := by
    unfold Psi; rw [lm_zero]
    exact (((differentiable_GG B x).hasDerivAt.const_mul (ell B j)).const_add (pt B 0)).deriv
  simp only [AA, e, this, ← Psi_GG B h hj, PP]; ring

end one

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ}

/-- The limit (A.13) of the normalized differentials `M⁻¹ Ψ^* Q`. -/
structure Nrm (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (S : Set ℂ) (M : ℕ → ℝ)
    (q : ℂ → ℂ) : Prop where
  one_le : ∀ n, 1 ≤ M n
  diff : DifferentiableOn ℂ q Sᶜ
  conv : TendstoLocallyUniformlyOn (fun n x => PP (B n) (j n) x / M n) q 𝒰 Sᶜ
  germ : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x)
      ∧ ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0
  growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∉ S, ∀ d : ℝ, 0 < d → d ≤ 1 → (∀ s ∈ S, d ≤ ‖x - s‖)
      → ‖q x‖ ≤ K * (1 + ‖x‖) ^ 4 / d ^ 2
  pole : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) ∧
    Tendsto (fun n => 1 / (M n : ℂ)) 𝒰 (𝓝 (h 0)) ∧ Tendsto (fun n => ell (B n) (j n)
        * (B n).a 0 / M n) 𝒰 (𝓝 (deriv h 0))
  affine : Tendsto M 𝒰 atTop → (∃ A : ℝ, ∀ᶠ n in 𝒰, ‖ell (B n) (j n) * (B n).a 0‖ ≤ A) →
    ∃ t₀ t₁ : ℂ, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧ ∀ x ∉ S, q x = t₀ + t₁ * x

/-- the marks as an indexed family, and their properties -/
lemma marks_sep (hcl : ∀ n, Closest (B n) (j n)) (hj : ∀ n, ell (B n) (j n) ≠ 0) (n : ℕ)
    (i k : ZMod (p n)) (h : i ≠ k) :
    (1 : ℝ) ≤ ‖PsiI (B n) (j n) 0 ((B n).b i) - PsiI (B n) (j n) 0 ((B n).b k)‖ :=
  (hcl n).marks (hj n) (mem_range_self i) (mem_range_self k) fun e => h ((B n).inj e)

lemma mark_zero (n : ℕ) : PsiI (B n) (j n) 0 ((B n).b 0) = 0 := by
  have : (B n).b 0 = pt (B n) 0 := by simp [pt]
  rw [this, PsiI_pt]

lemma Stat.exists_nrm (H : Stat 𝒰 B j S η C₀) : ∃ M q, Nrm 𝒰 B j S M q := by
  set lam : ℕ → ℂ := fun n => ell (B n) (j n)
  set m : ℕ → ℝ := fun n => max 1 ‖lam n * (B n).a 0‖
  set ω : ℕ → ℂ := fun n => ((m n : ℝ) : ℂ)⁻¹ with hω
  have hmx : ∀ n, 0 < m n := fun n => lt_max_of_lt_left one_pos
  have hm1 : ∀ n, 1 ≤ m n := fun n => le_max_left _ _
  have hωn : ∀ n, ‖ω n‖ = (m n)⁻¹ := fun n => by
    simp only [hω]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hmx n).le]
  have hω1 : ∀ n, ‖ω n‖ ≤ 1 := fun n => by rw [hωn]; exact inv_le_one_of_one_le₀ (hm1 n)
  have hcn : ∀ n i, ‖ω n * (lam n * (B n).a i)‖ ≤ 2 * C₀ := by
    intro n i
    rw [norm_mul, hωn, inv_mul_le_iff₀ (hmx n)]
    refine (H.coef n i).trans ?_
    have h2 : 1 + ‖lam n * (B n).a 0‖ ≤ 2 * m n :=
      by linarith [hm1 n, le_max_right 1 ‖lam n * (B n).a 0‖]
    calc _ ≤ C₀ * (2 * m n) := by gcongr; exact H.C_nonneg
      _ = _ := by ring
  have hc0 : ∀ n, 1 ≤ ‖ω n‖ ∨ 1 ≤ ‖ω n * (lam n * (B n).a 0)‖ := by
    intro n
    rcases le_total ‖lam n * (B n).a 0‖ 1 with h | h
    · left; rw [hωn, show m n = 1 from max_eq_left h, inv_one]
    · right; rw [norm_mul, hωn, show m n = ‖lam n * (B n).a 0‖ from max_eq_right h,
        inv_mul_cancel₀ (by linarith)]
  have hSc : LocConv (𝒰 : Filter ℕ) (fun n => range fun i => PsiI (B n) (j n) 0 ((B n).b i)) S := by
    simp only [range_marks]; exact H.locConv
  obtain ⟨N, q, L⟩ := exists_plim (𝒰 := 𝒰) (e := fun n i => PsiI (B n) (j n) 0 ((B n).b i)) (w := ω)
    (a := fun n i => ω n * (lam n * (B n).a i)) (S := S)
    (σ := 1) (C := 2 * C₀) one_pos (by have := H.C_nonneg; positivity) (fun n => 0)
        (mark_zero (B := B) (j := j))
    (marks_sep H.closest H.ell_ne) hω1 hcn
    H.partC.closed H.partC.sep hSc
  have e1 : ∀ n x, pfr (fun i => PsiI (B n) (j n) 0 ((B n).b i)) (ω n) (fun i => ω n * (lam n * (B
      n).a i)) x / N n =
      PP (B n) (j n) x / ((m n * N n : ℝ) : ℂ) := fun n x => by
    have := pfr_mul (fun i => PsiI (B n) (j n) 0 ((B n).b i)) (ω n) 1 (fun i => lam n * (B n).a i) x
    rw [mul_one] at this
    rw [this, PP_eq (H.ell_ne n)]
    simp only [hω, lam]; push_cast; field_simp
  refine ⟨fun n => m n * N n, q, fun n => one_le_mul_of_one_le_of_one_le (hm1 n) (L.one_le n),
      L.diff, ?_,
    L.germ one_pos (fun n => 0) (mark_zero (B := B) (j := j)) H.partC.zero H.partC.sep ⟨1,
        one_pos, Eventually.of_forall hc0⟩,
    L.growth, ?_, ?_⟩
  · have := L.conv
    simp only [e1] at this
    exact this
  · obtain ⟨h, h1, h2, h3, h4⟩ := L.pole 0 H.partC.zero (fun _ => 0)
      (by simp only [mark_zero]; exact tendsto_const_nhds)
    have hb : ball (0 : ℂ) (1 / 4) ∈ 𝓝 0 := ball_mem_nhds _ (by norm_num)
    refine ⟨h, h1.analyticAt hb, ?_, h3.congr fun n => ?_, h4.congr fun n => ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with x hx hx'
      simpa using h2 x hx hx'
    · simp only [hω]; push_cast; field_simp
    · simp only [hω, lam]; push_cast; field_simp
  · rintro hM ⟨A, hA⟩
    refine L.affine ?_
    have h1 : ∀ᶠ n in 𝒰, m n ≤ max 1 A := hA.mono fun n hn => max_le_max le_rfl hn
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [h1, hM.eventually_ge_atTop (max 1 A * max K 0)] with n h2 h3
    have hpos : 0 < max 1 A := lt_max_of_lt_left one_pos
    have h4 : m n * N n ≤ max 1 A * N n := by
      have := L.one_le n; gcongr
    exact (le_max_left K 0).trans (le_of_mul_le_mul_left (h3.trans h4) hpos)

lemma log_mult_le {μ : ℂ} (h : μ ≠ 0) : Real.log ‖μ‖ ≤ ‖μ - 1‖ := by
  have h1 := Real.log_le_sub_one_of_pos (norm_pos_iff.2 h)
  have h2 := norm_sub_norm_le μ 1
  rw [norm_one] at h2; linarith

/-- a set at positive distance from `S` contains no marks, eventually -/
lemma Stat.far (H : Stat 𝒰 B j S η C₀) {V : Set ℂ} {r d : ℝ} (hd : 0 < d) (hVr : V ⊆ closedBall 0 r)
    (hVS : ∀ x ∈ V, ∀ s ∈ S, d ≤ ‖x - s‖) : ∀ᶠ n in 𝒰, ∀ x ∈ V, ∀ z ∈ marks (B n) (j n) 0,
        d / 2 ≤ ‖x - z‖ := by
  filter_upwards [H.locConv (r + d) (d / 2) (by positivity)] with n hn x hx z hz
  by_contra hlt
  push Not at hlt
  have h1 : ‖z‖ ≤ r + d := by
    have := norm_sub_norm_le z x; rw [norm_sub_rev] at this
    have := mem_closedBall_zero_iff.1 (hVr hx); linarith
  obtain ⟨y, hy, hy'⟩ := hn.1 z hz h1
  have h2 := hVS x hx y hy
  have := norm_sub_le_norm_sub_add_norm_sub x z y
  linarith

/-- **(A.11)** for `Ψ(V)`: all differences along the orbit are controlled by one function `G` of
small mass. -/
lemma Stat.mass (H : Stat 𝒰 B j S η C₀) {V : Set ℂ} {r d : ℝ} (hV : IsOpen V) (hr : 0 ≤ r)
    (hd : 0 < d) (hVr : V ⊆ closedBall 0 r)
    (hVS : ∀ x ∈ V, ∀ s ∈ S, d ≤ ‖x - s‖) : ∀ᶠ n in 𝒰, ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G V ∧
      ∫ x in V, G x ≤ cnt S r * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ V, 0 ≤ G x ∧ ∀ i k,
          i ≤ k → k ≤ p n →
        ‖AA (B n) (Psi (B n) (j n) 0) k x - AA (B n) (Psi (B n) (j n) 0) i x‖ + ‖AA (B n)
            (Psi (B n) (j n) 0) i x‖ -
          ‖AA (B n) (Psi (B n) (j n) 0) k x‖ ≤ G x := by
  filter_upwards [H.overlap hr, H.good (r + 1) (d / 4) (by positivity), H.far hd hVr hVS]
      with n h1 g h3
  have hj := H.ell_ne n
  obtain ⟨G, g1, g2, g3⟩ := chain_defect (B n) (H.m0 n) (H.m1 n) (H.stat n) (m := p n) hV (Φ :=
      Psi (B n) (j n) 0)
    (differentiable_Psi (B n) 0).differentiableOn (by
      intro x hx y hy h
      have h : (f (c n))^[p n] (Psi (B n) (j n) 0 x) = (f (c n))^[p n] (Psi (B n) (j n) 0 y) := h
      rw [← Psi_GG _ (H.m0 n) hj, ← Psi_GG _ (H.m0 n) hj] at h
      have h' := congrArg (PsiI (B n) (j n) 0) h
      rw [PsiI_Psi _ (H.m0 n) hj, PsiI_Psi _ (H.m0 n) hj] at h'
      have hs : ∀ z ∈ V, z ∈ ball (0 : ℂ) (r + 1) := fun z hz => by
        have := mem_closedBall_zero_iff.1 (hVr hz); rw [mem_ball_zero_iff]; linarith
      exact g.inj (hs x hx) (hs y hy) h')
    (by
      intro x hx h
      rw [← Psi_GG _ (H.m0 n) hj] at h
      have h4 := h3 x hx (GG (B n) (j n) x) ⟨_, h, by rw [PsiI_Psi _ (H.m0 n) hj]⟩
      have h5 := g.G_near x (by have := mem_closedBall_zero_iff.1 (hVr hx); linarith)
      rw [norm_sub_rev] at h5; linarith)
    (ν := cnt S r) (fun z => by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h1 z)
      exact indicator_le_indicator_of_subset (image_mono hVr) (fun _ => zero_le_one) z)
  refine ⟨G, g1, g2.trans ?_, g3⟩
  have := log_mult_le (H.m0 n)
  gcongr

end nrm

section disp
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

lemma norm_one_add_le (z : ℂ) : ‖1 + z‖ ≤ 1 + z.re + ‖z‖ ^ 2 := by
  have h1 : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im]; ring
  have h2 : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← sq_abs]; gcongr; exact abs_re_le_norm z
  refine abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (z.re + ‖z‖ ^ 2)])
      (by nlinarith [sq_nonneg (z.re + 1)]) |>.2

/-- the displacement of the return -/
noncomputable def uu {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℂ := GG B j x - x

/-- `G^* Ψ^* Q / Ψ^* Q - 1` -/
noncomputable def xi {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℂ :=
  PP B j (GG B j x) * deriv (GG B j) x ^ 2 / PP B j x - 1

lemma differentiable_uu {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) : Differentiable ℂ (uu
    B j) :=
  (differentiable_GG B).sub differentiable_id

lemma deriv_uu {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : deriv (uu B j) x =
    deriv (GG B j) x - 1 :=
  ((differentiable_GG B x).hasDerivAt.sub (hasDerivAt_id' x)).deriv

/-- `u` and `u'` are small on large disks -/
lemma Stat.small (H : Stat 𝒰 B j S η C₀) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝒰, ∀ x : ℂ, ‖x‖ ≤ r → ‖uu (B n) (j n) x‖ ≤ ε ∧ ‖deriv (uu (B n) (j n)) x‖ ≤ ε := by
  filter_upwards [H.good (r + 1) ε hε] with n g x hx
  refine ⟨g.G_near x (by linarith), ?_⟩
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (f := uu (B n) (j n)) (C := ε) one_pos
    ((differentiable_uu _ _).diffContOnCl) fun z hz => g.G_near z (by
      rw [mem_sphere, dist_eq_norm] at hz
      have := norm_sub_norm_le z x; linarith)
  simpa using this

/-- Uniform data near a point that is not in `S` and not a zero of `q`. -/
structure Loc (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (S : Set ℂ) (M : ℕ → ℝ)
    (q : ℂ → ℂ) (x₀ : ℂ)
    (s m Lam : ℝ) : Prop where
  s_pos : 0 < s
  m_pos : 0 < m
  Lam_nonneg : 0 ≤ Lam
  sLam : s * Lam ≤ 1 / 20
  sub : closedBall x₀ (10 * s) ⊆ Sᶜ ∩ {x | q x ≠ 0}
  dist : ∃ d > 0, ∀ x ∈ ball x₀ (10 * s), ∀ a ∈ S, d ≤ ‖x - a‖
  low : ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (10 * s), x ∉ marks (B n) (j n) 0 ∧ m * M n ≤ ‖PP (B n) (j n) x‖
  lip : ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (10 * s), ∀ y ∈ ball x₀ (10 * s),
    ‖PP (B n) (j n) y / PP (B n) (j n) x - 1‖ ≤ Lam * ‖y - x‖

lemma exists_loc (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {x₀ : ℂ} (hx₀ : x₀ ∉ S)
    (hq : q x₀ ≠ 0) :
    ∃ s m Lam, Loc 𝒰 B j S M q x₀ s m Lam := by
  have hSo : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have hqc : ContinuousOn q Sᶜ := L.diff.continuousOn
  set m := ‖q x₀‖ / 4 with hm
  have hm0 : 0 < m := by have := norm_pos_iff.2 hq; positivity
  have hnh : {x | x ∈ Sᶜ ∧ 2 * m < ‖q x‖ ∧ ‖q x‖ < 8 * m} ∈ 𝓝 x₀ := by
    have h1 := (hqc.continuousAt (hSo.mem_nhds hx₀)).norm
    have hq0 := norm_pos_iff.2 hq
    filter_upwards [hSo.mem_nhds hx₀, h1.eventually (lt_mem_nhds (show 2 * m < ‖q x₀‖ by
        rw [hm]; linarith)),
      h1.eventually (gt_mem_nhds (show ‖q x₀‖ < 8 * m by rw [hm]; linarith))] with x h2 h3 h4
    exact ⟨h2, h3, h4⟩
  obtain ⟨R', hR', hsub'⟩ := Metric.mem_nhds_iff.1 hnh
  set R := R' / 4 with hR
  have hR0 : 0 < R := by positivity
  have hsub : ∀ x ∈ closedBall x₀ (3 * R), x ∈ Sᶜ ∧ 2 * m < ‖q x‖ ∧ ‖q x‖ < 8 * m := fun x hx =>
    hsub' (closedBall_subset_ball (by rw [hR]; linarith) hx)
  have hball : ball x₀ (2 * R) ⊆ closedBall 0 (‖x₀‖ + 2 * R) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x x₀; linarith
  have hdist : ∀ x ∈ ball x₀ (2 * R), ∀ a ∈ S, R ≤ ‖x - a‖ := by
    intro x hx a ha
    by_contra hlt
    push Not at hlt
    rw [mem_ball, dist_eq_norm] at hx
    refine (hsub a ?_).1 ha
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub a x x₀
    rw [norm_sub_rev a x] at this; linarith
  have hfar := H.far hR0 hball hdist
  have hcpt := (tendstoLocallyUniformlyOn_iff_forall_isCompact hSo).1 L.conv (closedBall x₀ (2 * R))
    (fun x hx => (hsub x (closedBall_subset_closedBall (by linarith) hx)).1)
        (isCompact_closedBall _ _)
  have hMn : ∀ n, ‖(M n : ℂ)‖ = M n := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (L.one_le n))]
  have hest : ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (2 * R), m ≤ ‖PP (B n) (j n) x / M n‖ ∧ ‖PP (B n)
      (j n) x / M n‖ ≤ 9 * m := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcpt m hm0] with n hn x hx
    have h1 := hn x (ball_subset_closedBall hx)
    rw [dist_eq_norm] at h1
    have h2 := hsub x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
    have h3 := norm_sub_norm_le (q x) (PP (B n) (j n) x / M n)
    have h4 := norm_sub_norm_le (PP (B n) (j n) x / M n) (q x)
    rw [norm_sub_rev] at h4
    constructor <;> linarith [h2.2.1, h2.2.2]
  set Lam := 18 / R with hLam
  have hLam0 : 0 < Lam := by positivity
  set s := min (R / 20) (1 / (20 * Lam)) with hs
  have hs0 : 0 < s := by positivity
  have hsR : 10 * s ≤ R / 2 := by have := min_le_left (R / 20) (1 / (20 * Lam)); linarith
  have hsub2 : ball x₀ (10 * s) ⊆ ball x₀ (2 * R) := ball_subset_ball (by linarith)
  refine ⟨s, m, Lam, hs0, hm0, hLam0.le, ?_, fun x hx => ?_, ⟨R, hR0, fun x hx => hdist x
      (hsub2 hx)⟩, ?_, ?_⟩
  · calc s * Lam ≤ 1 / (20 * Lam) * Lam := by gcongr; exact min_le_right _ _
      _ = 1 / 20 := by field_simp
  · have := hsub x (closedBall_subset_closedBall (by linarith) hx)
    exact ⟨this.1, norm_pos_iff.1 (by linarith [this.2.1])⟩
  · filter_upwards [hest, hfar] with n h1 h2 x hx
    refine ⟨fun h => ?_, ?_⟩
    · have := h2 x (hsub2 hx) x h
      rw [sub_self, norm_zero] at this; linarith
    · have := (h1 x (hsub2 hx)).1
      rwa [norm_div, hMn, le_div_iff₀ (one_pos.trans_le (L.one_le n))] at this
  · filter_upwards [hest, hfar] with n h1 h2 x hx y hy
    have hMp : (M n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le (L.one_le n)).ne'
    have hxb : ball x R ⊆ ball x₀ (2 * R) := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz hx ⊢
      have := norm_sub_le_norm_sub_add_norm_sub z x x₀; linarith
    have hdif : DifferentiableOn ℂ (fun x => PP (B n) (j n) x / M n) (ball x R) := fun z hz =>
      ((PP_differentiableAt (H.ell_ne n) fun h => by
        have := h2 z (hxb hz) z h; rw [sub_self, norm_zero] at this; linarith).div_const
            _).differentiableWithinAt
    have hyx : y ∈ ball x R := by
      rw [mem_ball, dist_eq_norm] at hx hy ⊢
      have := norm_sub_le_norm_sub_add_norm_sub y x₀ x; rw [norm_sub_rev x₀ x] at this; linarith
    have h3 := Near.osc hdif (fun w hw => (h1 w (hxb hw)).2) hyx
    have h4 := (h1 x (hsub2 hx)).1
    have hP : PP (B n) (j n) x ≠ 0 := fun h => by rw [h, zero_div, norm_zero] at h4; linarith
    have e : PP (B n) (j n) y / PP (B n) (j n) x - 1 =
        (PP (B n) (j n) y / M n - PP (B n) (j n) x / M n) / (PP (B n) (j n) x / M n) :=
            by field_simp
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    refine h3.trans ?_
    calc 2 * (9 * m) / R * ‖y - x‖ = Lam * ‖y - x‖ * m := by rw [hLam]; ring
      _ ≤ _ := by gcongr

/-- the equation for `u'`, with its errors -/
lemma eq_uu {ρ u' ξ : ℂ} {a : ℝ} (h : ρ * (1 + u') ^ 2 = 1 + ξ) (hρ : ‖ρ - 1‖ ≤ a)
    (hu : ‖u'‖ ≤ 1 / 4) :
    ‖u'‖ ≤ ‖ξ‖ + 2 * a ∧ ‖ξ‖ ≤ 3 * ‖u'‖ + 2 * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hρ
  have h1 : ‖(ρ - 1) * (1 + u') ^ 2‖ ≤ a * (5 / 4) ^ 2 := by
    rw [norm_mul, norm_pow]
    have : ‖1 + u'‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    gcongr
  have h2 : ‖u' ^ 2‖ ≤ 1 / 4 * ‖u'‖ := by rw [norm_pow]; nlinarith [norm_nonneg u']
  constructor
  · have e : 2 * u' = ξ - u' ^ 2 - (ρ - 1) * (1 + u') ^ 2 := by linear_combination h
    have h3 : ‖2 * u'‖ ≤ ‖ξ‖ + ‖u' ^ 2‖ + ‖(ρ - 1) * (1 + u') ^ 2‖ := by
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_mul, Complex.norm_ofNat] at h3
    linarith [norm_nonneg u', norm_nonneg ξ]
  · have e : ξ = 2 * u' + u' ^ 2 + (ρ - 1) * (1 + u') ^ 2 := by linear_combination -h
    have h3 : ‖ξ‖ ≤ ‖2 * u'‖ + ‖u' ^ 2‖ + ‖(ρ - 1) * (1 + u') ^ 2‖ := by
      rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_mul, Complex.norm_ofNat] at h3
    linarith [norm_nonneg u']

/-- `u = O(σ)` near `x`, uniformly along the sequence -/
def OO (𝒰 : Ultrafilter ℕ) (σ : ℕ → ℝ) (u : ℕ → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ y ∈ ball x r, ‖u n y‖ ≤ C * σ n

lemma isOpen_OO (σ : ℕ → ℝ) (u : ℕ → ℂ → ℂ) : IsOpen {x | OO 𝒰 σ u x} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨r, hr, C, hC, h⟩
  refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, C, hC, h.mono fun n hn z hz =>
      hn z ?_⟩⟩
  rw [mem_ball, dist_eq_norm] at *
  have := norm_sub_le_norm_sub_add_norm_sub z y x; linarith

/-- on a compact set the bound is uniform -/
lemma OO.compact {σ : ℕ → ℝ} (hσ : ∀ n, 0 ≤ σ n) {u : ℕ → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (h : ∀ x ∈ K, OO 𝒰 σ u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in 𝒰, ∀ y ∈ K, ‖u n y‖ ≤ C * σ n := by
  choose! r hr C hC hrC using h
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (r x)) fun x hx => ball_mem_nhds
      x (hr x hx)
  refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x hx => hC x (ht x hx), ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hrC x (ht x hx)] with n hn y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
  refine (hn x hx y hxy).trans ?_
  have := hσ n
  gcongr
  exact Finset.single_le_sum (f := C) (fun x hx => hC x (ht x hx)) hx

lemma xi_eq {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) :
    PP B j (GG B j x) / PP B j x * (1 + deriv (uu B j) x) ^ 2 = 1 + xi B j x := by
  rw [xi, deriv_uu]; ring

/-- the quantities near `x₀` are under control -/
lemma Loc.basic (H : Stat 𝒰 B j S η C₀) {x₀ : ℂ} {s m Lam : ℝ} (D : Loc 𝒰 B j S M q x₀ s m Lam)
    (hM : ∀ n, 1 ≤ M n) :
    ∀ᶠ n in 𝒰, ∀ x ∈ ball x₀ (9 * s), GG (B n) (j n) x ∈ ball x₀ (10 * s) ∧ PP (B n) (j n) x ≠ 0 ∧
      DifferentiableAt ℂ (xi (B n) (j n)) x ∧ ‖deriv (uu (B n) (j n)) x‖ ≤ 1 / 20 ∧
      ‖PP (B n) (j n) (GG (B n) (j n) x) / PP (B n) (j n) x - 1‖ ≤ Lam * ‖uu (B n) (j n)
          x‖ ∧ ‖xi (B n) (j n) x‖ ≤ 1 / 4 := by
  have hs := D.s_pos
  set ε := min s (1 / 20)
  have hε : 0 < ε := by positivity
  filter_upwards [H.small (‖x₀‖ + 9 * s) hε, D.low, D.lip] with n h1 h2 h3 x hx
  have hxn : ‖x‖ ≤ ‖x₀‖ + 9 * s := by
    rw [mem_ball, dist_eq_norm] at hx; have := norm_sub_norm_le x x₀; linarith
  obtain ⟨h4, h5⟩ := h1 x hxn
  have hu1 : ‖uu (B n) (j n) x‖ ≤ s := h4.trans (min_le_left _ _)
  have hx10 : x ∈ ball x₀ (10 * s) := ball_subset_ball (by linarith) hx
  have hGm : GG (B n) (j n) x ∈ ball x₀ (10 * s) := by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub (GG (B n) (j n) x) x x₀
    have h6 : ‖GG (B n) (j n) x - x‖ ≤ s := hu1
    linarith
  have hP : PP (B n) (j n) x ≠ 0 := fun h => by
    have := (h2 x hx10).2; rw [h, norm_zero] at this
    have := mul_pos D.m_pos (one_pos.trans_le (hM n)); linarith
  have h7 : ‖PP (B n) (j n) (GG (B n) (j n) x) / PP (B n) (j n) x - 1‖ ≤ Lam * ‖uu (B n) (j n)
      x‖ := h3 x hx10 _ hGm
  have h8 : ‖deriv (uu (B n) (j n)) x‖ ≤ 1 / 20 := h5.trans (min_le_right _ _)
  refine ⟨hGm, hP, ?_, h8, h7, ?_⟩
  · have d1 := PP_differentiableAt (H.ell_ne n) (h2 x hx10).1
    have d2 := PP_differentiableAt (H.ell_ne n) (h2 _ hGm).1
    have d3 : DifferentiableAt ℂ (deriv (GG (B n) (j n))) x :=
      ((differentiable_GG (B n) (j := j n)).contDiff (n := 2)).differentiable_deriv_two x
    exact (((DifferentiableAt.comp x d2 (differentiable_GG (B n) x)).mul (d3.pow 2)).div d1
        hP).sub_const 1
  · have h9 := (eq_uu (xi_eq (B n) (j n) x) h7 (h8.trans (by norm_num))).2
    have h10 : Lam * ‖uu (B n) (j n) x‖ ≤ 1 / 20 := by
      calc _ ≤ Lam * s := by have := D.Lam_nonneg; gcongr
        _ = s * Lam := mul_comm _ _
        _ ≤ _ := D.sLam
    linarith

/-- **The displacement is `O(σ)`, local step.** -/
lemma Loc.step (H : Stat 𝒰 B j S η C₀) (hM : ∀ n, 1 ≤ M n) {x₀ : ℂ} {s m Lam : ℝ}
    (D : Loc 𝒰 B j S M q x₀ s m Lam)
    {σ : ℕ → ℝ} (hσ : ∀ n, ‖(B n).mult - 1‖ ≤ σ n) {y : ℂ} (hy : y ∈ ball x₀ s)
    (hO : OO 𝒰 σ (fun n => uu (B n) (j n)) y) : OO 𝒰 σ (fun n => uu (B n) (j n)) x₀ := by
  have hs := D.s_pos
  have hm := D.m_pos
  have hL := D.Lam_nonneg
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (norm_nonneg _).trans (hσ n)
  obtain ⟨r, hr, C, hC, hO⟩ := hO
  obtain ⟨d, hd, hdS⟩ := D.dist
  have hy' : ‖y - x₀‖ < s := by rwa [mem_ball, dist_eq_norm] at hy
  have hsub : ∀ t ≤ 9, ball y ((t - 1) * s) ⊆ ball x₀ (t * s) := fun t _ z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x₀; linarith
  set R := ‖x₀‖ + 10 * s
  have hR : 0 ≤ R := by positivity
  have hVr : ball x₀ (10 * s) ⊆ closedBall 0 R := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x x₀; linarith
  set r' := r / 2
  have hr' : 0 < r' := by positivity
  set C₁ := 3 * (C / r') + 2 * (Lam * C)
  have hC1 : 0 ≤ C₁ := by positivity
  set C₂ := 6 * C₁ + cnt S R * (2 * π) / m / (2 * s) ^ 2
  have hC2 : 0 ≤ C₂ := by positivity
  refine ⟨s / 2, by positivity, 2 * C + 3 * s * C₂, by positivity, ?_⟩
  filter_upwards [hO, D.basic H hM, D.low, H.mass isOpen_ball hR hd hVr hdS] with n h1 h2 h3 ⟨G,
      g1, g2, g3⟩
  have hyb : ∀ t : ℝ, 0 ≤ t → t ≤ 8 → ball y (t * s) ⊆ ball x₀ (9 * s) := fun t ht ht' z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x₀; nlinarith
  have hyy : y ∈ ball x₀ (9 * s) := by rw [mem_ball, dist_eq_norm]; linarith
  have duu := differentiable_uu (B n) (j n)
  -- at `y`
  have hu0 : ‖uu (B n) (j n) y‖ ≤ C * σ n := h1 y (mem_ball_self hr)
  have hu1 : ‖deriv (uu (B n) (j n)) y‖ ≤ C / r' * σ n := by
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := y) (f := uu (B n) (j n)) (C :=
        C * σ n) hr'
      duu.diffContOnCl fun z hz => h1 z (by
        rw [mem_sphere] at hz
        rw [mem_ball, hz]
        simp only [r']
        linarith)
    refine this.trans (le_of_eq (by ring))
  have hxi : ‖xi (B n) (j n) y‖ ≤ C₁ * σ n := by
    obtain ⟨-, -, -, a1, a2, -⟩ := h2 y hyy
    refine (eq_uu (xi_eq (B n) (j n) y) a2 (a1.trans (by norm_num))).2.trans ?_
    have : Lam * ‖uu (B n) (j n) y‖ ≤ Lam * (C * σ n) := by gcongr
    calc _ ≤ 3 * (C / r' * σ n) + 2 * (Lam * (C * σ n)) := by linarith
      _ = _ := by ring
  -- Harnack
  have hM0 : 0 < M n := one_pos.trans_le (hM n)
  have hsub4 : ball y (2 * (2 * s)) ⊆ ball x₀ (10 * s) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have := norm_sub_le_norm_sub_add_norm_sub z y x₀; linarith
  have hH := harnack (g := xi (B n) (j n)) (x := y) (s := 2 * s) (t := cnt S R * (2 * π)
      / m * σ n) (by positivity)
    (fun z hz => (h2 z (hyb 6 (by norm_num) (by norm_num)
      (by convert hz using 2; ring))).2.2.1.differentiableWithinAt)
    (fun z hz => (h2 z (hyb 4 (by norm_num) (by norm_num) (by convert hz using 2; ring))).2.2.2.2.2)
    (G := fun z => G z / m) ((g1.mono_set hsub4).div_const m) (by have := hσ0 n; positivity) (by
      rw [MeasureTheory.integral_div, div_mul_eq_mul_div]
      gcongr
      have a1 : ∫ z in ball y (2 * (2 * s)), G z ≤ ∫ z in ball x₀ (10 * s), G z := by
        refine MeasureTheory.setIntegral_mono_set g1 ?_ (Eventually.of_forall hsub4)
        exact (MeasureTheory.ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz
            => (g3 z hz).1)
      refine a1.trans (g2.trans ?_)
      calc _ = cnt S R * (2 * π) * ‖(B n).mult - 1‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hσ n) (by positivity)) (by
      intro z hz
      have hz9 := hyb 4 (by norm_num) (by norm_num) (by convert hz using 2; ring)
      obtain ⟨-, hP, -⟩ := h2 z hz9
      obtain ⟨hG0, hGz⟩ := g3 z (hsub4 hz)
      have a1 := hGz 0 (p n) (Nat.zero_le _) le_rfl
      rw [AA_zero, AA_p (H.m0 n) (H.ell_ne n)] at a1
      have a2 : PP (B n) (j n) (GG (B n) (j n) z) * deriv (GG (B n) (j n)) z ^ 2 = PP (B n) (j n)
          z * (1 + xi (B n) (j n) z) := by
        rw [xi]; field_simp; ring
      rw [a2, show PP (B n) (j n) z * (1 + xi (B n) (j n) z) - PP (B n) (j n) z = PP (B n) (j n)
          z * xi (B n) (j n) z by ring,
        norm_mul, norm_mul] at a1
      have a3 := norm_one_add_le (xi (B n) (j n) z)
      have a4 := (h3 z (hsub4 hz)).2
      have a5 : m ≤ ‖PP (B n) (j n) z‖ := le_trans (by have := hM n; nlinarith) a4
      have a6 : 0 ≤ ‖xi (B n) (j n) z‖ + 1 - ‖1 + xi (B n) (j n) z‖ := by
        have := norm_add_le 1 (xi (B n) (j n) z); rw [norm_one] at this; linarith
      rw [le_div_iff₀ hm]
      have a7 : (‖xi (B n) (j n) z‖ + 1 - ‖1 + xi (B n) (j n) z‖) * m ≤ G z := by
        calc _ ≤ (‖xi (B n) (j n) z‖ + 1 - ‖1 + xi (B n) (j n) z‖) * ‖PP (B n) (j n) z‖ := by gcongr
          _ ≤ G z := by linarith
      exact (mul_le_mul_of_nonneg_right (by linarith) hm.le).trans a7)
  have hX : ∀ z ∈ ball y (2 * s), ‖xi (B n) (j n) z‖ ≤ C₂ * σ n := fun z hz => by
    refine (hH z hz).trans ?_
    calc _ ≤ 6 * (C₁ * σ n) + cnt S R * (2 * π) / m * σ n / (2 * s) ^ 2 := by gcongr
      _ = _ := by simp only [C₂]; ring
  -- the differential equation
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall y (3 / 2 * s)).exists_isMaxOn ⟨y,
      mem_closedBall_self (by positivity)⟩
    duu.continuous.norm.continuousOn
  set A := ‖uu (B n) (j n) z₁‖
  have hA : ∀ z ∈ closedBall y (3 / 2 * s), ‖uu (B n) (j n) z‖ ≤ A := fun z hz => hmax hz
  have hder : ∀ z ∈ closedBall y (3 / 2 * s), ‖deriv (uu (B n) (j n)) z‖ ≤ C₂ * σ n + 2 * (Lam *
      A) := fun z hz => by
    have hz2 : z ∈ ball y (2 * s) := closedBall_subset_ball (by linarith) hz
    obtain ⟨-, -, -, a1, a2, -⟩ := h2 z (hyb 2 (by norm_num) (by norm_num) hz2)
    have := (eq_uu (xi_eq (B n) (j n) z) a2 (a1.trans (by norm_num))).1
    have b1 := hX z hz2
    have b2 : Lam * ‖uu (B n) (j n) z‖ ≤ Lam * A := by gcongr; exact hA z hz
    linarith
  have hmv := (convex_closedBall y (3 / 2 * s)).norm_image_sub_le_of_norm_deriv_le (f := uu (B n)
      (j n))
    (fun z _ => duu z) hder (mem_closedBall_self (by positivity)) hz₁
  have hA2 : A ≤ 2 * C * σ n + 3 * s * C₂ * σ n := by
    have b1 : ‖z₁ - y‖ ≤ 3 / 2 * s := by rwa [mem_closedBall, dist_eq_norm] at hz₁
    have b2 := norm_sub_norm_le (uu (B n) (j n) z₁) (uu (B n) (j n) y)
    have b3 : 0 ≤ C₂ * σ n + 2 * (Lam * A) :=
      add_nonneg (mul_nonneg hC2 (hσ0 n)) (by positivity)
    have b4 : (C₂ * σ n + 2 * (Lam * A)) * ‖z₁ - y‖ ≤ (C₂ * σ n + 2 * (Lam * A)) * (3 / 2 * s) :=
        by gcongr
    have b5 : s * Lam * A ≤ 1 / 20 * A :=
      mul_le_mul_of_nonneg_right D.sLam (norm_nonneg _)
    have b6 : 0 ≤ C * σ n := mul_nonneg hC (hσ0 n)
    have b7 : 0 ≤ s * C₂ * σ n := mul_nonneg (by positivity) (hσ0 n)
    have b8 : A ≤ C * σ n + (C₂ * σ n + 2 * (Lam * A)) * (3 / 2 * s) := by
      have : ‖uu (B n) (j n) z₁‖ = A := rfl
      rw [this] at b2; linarith [hmv.trans b4]
    have b9 : (C₂ * σ n + 2 * (Lam * A)) * (3 / 2 * s) = 3 / 2 * (s * C₂ * σ n) + 3 * (s * Lam *
        A) := by ring
    have b10 : 2 * C * σ n + 3 * s * C₂ * σ n = 2 * (C * σ n) + 3 * (s * C₂ * σ n) := by ring
    rw [b9] at b8; rw [b10]; linarith
  intro z hz
  refine (hA z ?_).trans (hA2.trans (le_of_eq (by ring)))
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_closedBall, dist_eq_norm]
  have := norm_sub_le_norm_sub_add_norm_sub z x₀ y
  rw [norm_sub_rev x₀ y] at this; linarith

end disp

section glob
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

lemma PartC.countable (h : PartC (𝒰 : Filter ℕ) B j S η) : S.Countable := by
  have : S = ⋃ n : ℕ, S ∩ closedBall 0 n := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [this]
  exact countable_iUnion fun n => (h.fin n).countable

lemma compl_preconnected {T : Set ℂ} (hT : T.Countable) : IsPreconnected Tᶜ :=
  (hT.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected

/-- the zeros of the limit differential, with the limit set, are countable -/
lemma Nrm.countable (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) : (S ∪ {x | x ∉ S ∧ q x =
    0}).Countable := by
  refine H.partC.countable.union ?_
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have han : AnalyticOnNhd ℂ q Sᶜ := L.diff.analyticOnNhd ho
  have hne : ¬ ∀ x ∈ Sᶜ, q x = 0 := by
    intro h0
    obtain ⟨h, h1, h2, h3⟩ := L.germ
    refine h3 ?_
    have hS : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∈ Sᶜ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos),
          self_mem_nhdsWithin] with x hx hx' hxS
      have := H.partC.sep x hxS 0 H.partC.zero hx'
      rw [mem_ball, dist_eq_norm] at hx; linarith
    have h4 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = 0 := by
      filter_upwards [h2, hS] with x a1 a2; rw [a1, h0 x a2, mul_zero]
    exact (h1.frequently_zero_iff_eventually_zero).1 h4.frequently
  refine IsLindelof.countable_of_isDiscrete (HereditarilyLindelofSpace.isLindelof _)
      (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  rcases (han x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (compl_preconnected
      H.partC.countable) hx.1 h) hne
  · rw [← disjoint_iff, disjoint_principal_right]
    filter_upwards [h] with y hy hy'
    exact hy hy'.2

/-- circles of small radius avoid a countable set -/
lemma exists_circle {T : Set ℂ} (hT : T.Countable) (x : ℂ) {r : ℝ} (hr : 0 < r) : ∃ s ∈ Ioo 0 r,
    sphere x s ⊆ Tᶜ := by
  have h1 : ((fun y => dist y x) '' T).Countable := hT.image _
  obtain ⟨s, hs, hs'⟩ := (h1.dense_compl ℝ).inter_open_nonempty (Ioo 0 r) isOpen_Ioo
      (nonempty_Ioo.2 hr)
  exact ⟨s, hs, fun y hy hyT => hs' ⟨y, hyT, hy⟩⟩

lemma exists_not_mem {T : Set ℂ} (hT : T.Countable) (x : ℂ) {r : ℝ} (hr : 0 < r) : ∃ y ∈ ball x r,
    y ∉ T := by
  obtain ⟨s, hs, h⟩ := exists_circle hT x hr
  have : circleMap x s 0 ∈ sphere x s := circleMap_mem_sphere _ hs.1.le _
  exact ⟨_, by rw [mem_ball, mem_sphere.1 this]; exact hs.2, h this⟩

/-- **The displacement is `O(σ)` everywhere**, if this holds near one point. -/
lemma OO.everywhere (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {σ : ℕ → ℝ} (hσ : ∀ n,
    ‖(B n).mult - 1‖ ≤ σ n) {y : ℂ}
    (hO : OO 𝒰 σ (fun n => uu (B n) (j n)) y) (x : ℂ) : OO 𝒰 σ (fun n => uu (B n) (j n)) x := by
  have hσ0 : ∀ n, 0 ≤ σ n := fun n => (norm_nonneg _).trans (hσ n)
  set T := S ∪ {x | x ∉ S ∧ q x = 0}
  have hT := L.countable H
  set W := {x | OO 𝒰 σ (fun n => uu (B n) (j n)) x}
  have hW : IsOpen W := isOpen_OO _ _
  have hTW : Tᶜ ⊆ W := by
    refine (compl_preconnected hT).subset_of_closure_inter_subset hW ?_ ?_
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hW y hO
      obtain ⟨z, hz, hz'⟩ := exists_not_mem hT y hr
      exact ⟨z, hz', h hz⟩
    · rintro x₀ ⟨hx, hx'⟩
      have h1 : x₀ ∉ S := fun h => hx' (Or.inl h)
      obtain ⟨s, m, Lam, D⟩ := exists_loc H L h1 fun h => hx' (Or.inr ⟨h1, h⟩)
      obtain ⟨z, hz, hz'⟩ := Metric.mem_closure_iff.1 hx s D.s_pos
      exact D.step H L.one_le hσ (by rwa [mem_ball, dist_comm]) hz
  obtain ⟨s, hs, hsT⟩ := exists_circle hT x one_pos
  obtain ⟨C, hC, h⟩ := OO.compact hσ0 (isCompact_sphere x s) fun z hz => hTW (hsT hz)
  refine ⟨s, hs.1, C, hC, h.mono fun n hn z hz => ?_⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (differentiable_uu (B n)
      (j n)).diffContOnCl
    (fun w hw => hn w (by rwa [frontier_ball _ hs.1.ne'] at hw)) (subset_closure hz)

/-- **The variation of the differential under the return**, divided by a gauge. -/
lemma lim_diff (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : Tendsto τ 𝒰 (𝓝 0))
    (hτ0 : ∀ᶠ n in 𝒰, τ n ≠ 0)
    {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hu : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ) {a : ℂ}
        (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => (PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1)
        (j z.1)) z.2 ^ 2 -
      PP (B z.1) (j z.1) z.2) / (τ z.1 * M z.1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (2 * deriv v a * q a +
          v a * deriv q a)) := by
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have hM : ∀ n, (M n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (one_pos.trans_le (L.one_le
      n)).ne'
  -- the convergences
  have c1 := tlu_tendsto isOpen_univ hu hv.continuous.continuousOn (mem_univ a)
  have hdu : ∀ n, DifferentiableOn ℂ (fun x => uu (B n) (j n) x / τ n) univ := fun n =>
    ((differentiable_uu _ _).div_const _).differentiableOn
  have c2 := tlu_tendsto isOpen_univ (hu.deriv (Eventually.of_forall hdu) isOpen_univ)
    (hv.contDiff (n := 1)).continuous_deriv_one.continuousOn (mem_univ a)
  have c2' : Tendsto (fun z : ℕ × ℂ => deriv (uu (B z.1) (j z.1)) z.2 / τ z.1) ((𝒰 : Filter ℕ)
      ×ˢ 𝓝 a) (𝓝 (deriv v a)) := by
    refine c2.congr fun z => ?_
    simp only [Function.comp_apply]; exact deriv_div_const _
  have ht : Tendsto (fun z : ℕ × ℂ => τ z.1) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := hτ.comp tendsto_fst
  have ht0 : ∀ᶠ z : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, τ z.1 ≠ 0 := tendsto_fst.eventually hτ0
  have c3 : Tendsto (fun z : ℕ × ℂ => uu (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := c1.mul ht; rw [mul_zero] at this
    exact this.congr' (ht0.mono fun z hz => div_mul_cancel₀ _ hz)
  have c4 : Tendsto (fun z : ℕ × ℂ => deriv (uu (B z.1) (j z.1)) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
      (𝓝 0) := by
    have := c2'.mul ht; rw [mul_zero] at this
    exact this.congr' (ht0.mono fun z hz => div_mul_cancel₀ _ hz)
  have c5 : Tendsto (fun z : ℕ × ℂ => GG (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 a) := by
    have := c3.add tendsto_snd; rw [zero_add] at this
    exact this.congr fun z => by simp [uu]
  have c6 := tlu_tendsto ho L.conv L.diff.continuousOn ha
  -- the difference quotient
  have hdist : ∃ r > 0, ball a r ⊆ Sᶜ := Metric.isOpen_iff.1 ho a ha
  obtain ⟨r, hr, hrS⟩ := hdist
  have hfar := H.far (V := ball a (r / 2)) (r := ‖a‖ + r / 2) (d := r / 2) (by positivity)
      (fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x a; linarith) (fun x hx s hs => by
    by_contra hlt; push Not at hlt
    refine hrS (show s ∈ ball a r from ?_) hs
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := norm_sub_le_norm_sub_add_norm_sub s x a; rw [norm_sub_rev s x] at this; linarith)
  have hdF : ∀ᶠ n in 𝒰, DifferentiableOn ℂ (fun x => PP (B n) (j n) x / M n) (ball a (r / 2)) := by
    filter_upwards [hfar] with n hn x hx
    exact ((PP_differentiableAt (H.ell_ne n) fun h => by
      have := hn x hx x h; rw [sub_self, norm_zero] at this; linarith).div_const
          _).differentiableWithinAt
  have hsub2 : ball a (r / 2) ⊆ Sᶜ := (ball_subset_ball (by linarith)).trans hrS
  have hdc := (L.conv.mono hsub2).deriv hdF isOpen_ball
  have hq' : ContinuousOn (deriv q) (ball a (r / 2)) :=
    ((L.diff.mono hsub2).deriv isOpen_ball).continuousOn
  have c7 := tlu_tendsto isOpen_ball hdc hq' (mem_ball_self (by positivity : 0 < r / 2))
  have c8 : Tendsto (fun z : ℕ × ℂ => (PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2)
      / M z.1 - PP (B z.1) (j z.1) z.2 / M z.1) / τ z.1 -
      deriv q a * (uu (B z.1) (j z.1) z.2 / τ z.1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := ‖v a‖ + 1
    have hK : 0 < K := by positivity
    obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 c7 (ε / (2 * K))
        (by positivity))
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds a (by positivity : 0
        < r / 2)))
    have e1 : ∀ᶠ z : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, z.2 ∈ ball a s := tendsto_snd.eventually
        (ball_mem_nhds a hs)
    have e2 : ∀ᶠ z : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, ‖uu (B z.1) (j z.1) z.2 / τ z.1‖ < K :=
      c1.norm.eventually (gt_mem_nhds (by simp only [K]; linarith))
    filter_upwards [tendsto_fst.eventually h1, tendsto_fst.eventually hdF, e1, c5.eventually
        (ball_mem_nhds a hs), e2, ht0]
      with ⟨n, x⟩ a1 a2 a3 a4 a5 a6
    simp only at a1 a2 a3 a4 a5 a6
    set F : ℂ → ℂ := fun x => PP (B n) (j n) x / M n
    have b1 : ∀ w ∈ ball a s, HasDerivAt (fun w => F w - deriv q a * w) (deriv F w - deriv q a)
        w := fun w hw => by
      have := (a2.differentiableAt (isOpen_ball.mem_nhds (hs' hw).2)).hasDerivAt
      simpa using this.fun_sub ((hasDerivAt_id' w).const_mul (deriv q a))
    have b2 := (convex_ball a s).norm_image_sub_le_of_norm_deriv_le (C := ε / (2 * K))
        (fun w hw => (b1 w hw).differentiableAt)
      (fun w hw => by
        rw [(b1 w hw).deriv, ← dist_eq_norm]
        exact (h12 a1 (hs' hw).1).le) a3 a4
    have e : (F (GG (B n) (j n) x) - F x) / τ n - deriv q a * (uu (B n) (j n) x / τ n) =
        (F (GG (B n) (j n) x) - deriv q a * GG (B n) (j n) x - (F x - deriv q a * x)) / τ n := by
      simp only [uu]; ring
    rw [dist_zero_right]
    change ‖(F (GG (B n) (j n) x) - F x) / τ n - deriv q a * (uu (B n) (j n) x / τ n)‖ < ε
    rw [e, norm_div]
    calc _ ≤ ε / (2 * K) * ‖GG (B n) (j n) x - x‖ / ‖τ n‖ := by gcongr
      _ = ε / (2 * K) * ‖uu (B n) (j n) x / τ n‖ := by rw [norm_div]; simp only [uu]; ring
      _ ≤ ε / (2 * K) * K := by gcongr
      _ < ε := by field_simp; linarith
  have c9 : Tendsto (fun z : ℕ × ℂ => ((PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2)
      / M z.1 - PP (B z.1) (j z.1) z.2 / M z.1) / τ z.1 -
      deriv q a * (uu (B z.1) (j z.1) z.2 / τ z.1) + deriv q a * (uu (B z.1) (j z.1) z.2 / τ z.1))
          * (1 + deriv (uu (B z.1) (j z.1)) z.2) ^ 2 +
      PP (B z.1) (j z.1) z.2 / M z.1 * (deriv (uu (B z.1) (j z.1)) z.2 / τ z.1) * (2 + deriv (uu
          (B z.1) (j z.1)) z.2))
      ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 ((0 + deriv q a * v a) * (1 + 0) ^ 2 + q a * deriv v a * (2 +
          0))) :=
    ((c8.add (c1.const_mul _)).mul ((c4.const_add 1).pow 2)).add ((c6.mul c2').mul (c4.const_add 2))
  have e : 2 * deriv v a * q a + v a * deriv q a = (0 + deriv q a * v a) * (1 + 0)
      ^ 2 + q a * deriv v a * (2 + 0) := by ring
  rw [e]
  refine c9.congr' (ht0.mono fun z hz => ?_)
  rw [deriv_uu]
  have := hM z.1
  field_simp
  ring

/-- a limit of `u / τ` exists as soon as `u = O(τ)` near one point -/
lemma exists_limit (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : ∀ n,
    ‖(B n).mult - 1‖ ≤ ‖τ n‖) {y : ℂ}
    (hO : OO 𝒰 (fun n => ‖τ n‖) (fun n => uu (B n) (j n)) y) :
    ∃ v : ℂ → ℂ, Differentiable ℂ v ∧ TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n)
        x / τ n) v 𝒰 univ := by
  have hτ0 : ∀ n, 0 < ‖τ n‖ := fun n => (norm_pos_iff.2 (sub_ne_zero.2 (H.m1 n))).trans_le (hτ n)
  obtain ⟨v, hv, h⟩ := montel (𝒰 := 𝒰) isOpen_univ (F := fun n x => uu (B n) (j n) x / τ n)
      fun x _ => by
    obtain ⟨r, hr, C, hC, h⟩ := hO.everywhere H L hτ x
    refine ⟨r, hr, C, h.mono fun n hn => ⟨((differentiable_uu _ _).div_const _).differentiableOn,
        fun w hw => ?_⟩⟩
    rw [norm_div, div_le_iff₀ (hτ0 n)]; exact hn w hw
  exact ⟨v, differentiableOn_univ.1 hv, h⟩

end glob

lemma sq_norm_add (a b : ℂ) (r : ℝ) : ‖a + (r : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + 2 * r * (b * conj a).re +
    r ^ 2 * ‖b‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        add_re, add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- `2 v' q + v q'` -/
noncomputable def SS (v q : ℂ → ℂ) (x : ℂ) : ℂ := 2 * deriv v x * q x + v x * deriv q x

/-- The density `E` of A.3 for the value `s` of `S` and the value `q` of the differential. -/
noncomputable def Ed (θ s q : ℂ) : ℝ := ‖s‖ - (θ * s * conj q).re / ‖q‖

lemma Ed_nonneg {θ : ℂ} (hθ : ‖θ‖ = 1) (s q : ℂ) : 0 ≤ Ed θ s q := by
  rw [Ed, sub_nonneg]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [div_le_iff₀ (norm_pos_iff.2 hq)]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, hθ, one_mul, RCLike.norm_conj]

/-- `E = 0` means that `θ s / q` is real -/
lemma real_of_Ed {θ s q : ℂ} (hθ : ‖θ‖ = 1) (hq : q ≠ 0) (h : Ed θ s q ≤ 0) : (θ * (s / q)).im =
    0 := by
  have hq' := norm_pos_iff.2 hq
  have h1 : ‖s‖ * ‖q‖ ≤ (θ * s * conj q).re := by
    rw [Ed, sub_nonpos, le_div_iff₀ hq'] at h; exact h
  have h2 : ‖θ * s * conj q‖ = ‖s‖ * ‖q‖ := by rw [norm_mul, norm_mul, hθ, one_mul,
      RCLike.norm_conj]
  have h3 : (θ * s * conj q).im = 0 := by
    rw [← h2] at h1
    exact ((Complex.abs_re_eq_norm).1 (le_antisymm (abs_re_le_norm _) (h1.trans (le_abs_self _))))
  have e : θ * (s / q) = θ * s * conj q / ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    have : ((‖q‖ ^ 2 : ℝ) : ℂ) = q * conj q := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]
    have hc : conj q ≠ 0 := (map_ne_zero _).2 hq
    field_simp
  rw [e, Complex.div_ofReal_im, h3, zero_div]

/-- the logarithmic derivative times `x` -/
lemma order_lemma {q h v : ℂ → ℂ} {κ : ℂ} (hh : AnalyticAt ℂ h 0) (hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ),
    h x = x ^ 2 * q x)
    (hne : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0) (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0)
    (hS : ∀ᶠ x in 𝓝[≠] (0 : ℂ), SS v q x = κ * q x) : ∃ k : ℕ, κ = k * deriv v 0 := by
  obtain ⟨k, g, hg, hg0, he⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  refine ⟨k, ?_⟩
  have he' : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ^ k * g x = x ^ 2 * q x := by
    filter_upwards [hq, he.filter_mono nhdsWithin_le_nhds] with x h1 h2
    rw [← h1, h2, sub_zero, smul_eq_mul]
  -- the derivative
  have hd : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x * deriv q x * g x = q x * ((k - 2) * g x + x * deriv g x) := by
    have h1 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ᶠ y in 𝓝 x, y ^ k * g y = y ^ 2 * q y := by
      have := eventually_eventually_nhdsWithin.2 he'
      filter_upwards [this, self_mem_nhdsWithin] with x h1 h2
      rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds h2)] at h1
    filter_upwards [h1, he', hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x h1 h2 h3 h4
    have h4 : x ≠ 0 := h4
    have e1 : q =ᶠ[𝓝 x] fun y => y ^ k * g y / y ^ 2 := by
      filter_upwards [h1, isOpen_compl_singleton.mem_nhds h4] with y a1 a2
      have a2 : y ≠ 0 := a2
      rw [a1]; field_simp
    have e2 : HasDerivAt (fun y => y ^ k * g y / y ^ 2) _ x :=
      (((hasDerivAt_pow k x).mul h3.differentiableAt.hasDerivAt).div (hasDerivAt_pow 2 x)
          (pow_ne_zero 2 h4))
    have e3 : q x = x ^ k * g x / x ^ 2 := e1.self_of_nhds
    have e4 : ((fun y : ℂ => y ^ k) * g) x = x ^ k * g x := rfl
    rw [e1.deriv_eq, e2.deriv, e3, e4]
    rcases k with _ | k
    · field_simp; push_cast; ring
    · rw [Nat.add_sub_cancel]; field_simp; push_cast; ring
  have hgne : ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x ≠ 0 := (hg.continuousAt.eventually_ne hg0).filter_mono
      nhdsWithin_le_nhds
  have hslope : Tendsto (fun x => v x / x) (𝓝[≠] 0) (𝓝 (deriv v 0)) := by
    have := hv.differentiableAt.hasDerivAt.tendsto_slope
    refine this.congr fun x => ?_
    rw [slope_def_field, hv0, sub_zero, sub_zero]
  have hlim : Tendsto (fun x => 2 * deriv v x + v x / x * ((k - 2) + x * deriv g x / g x)) (𝓝[≠] 0)
      (𝓝 (2 * deriv v 0 + deriv v 0 * ((k - 2) + 0 * deriv g 0 / g 0))) := by
    refine Tendsto.add ?_ (hslope.mul (tendsto_const_nhds.add ?_))
    · exact (hv.deriv.continuousAt.tendsto.const_mul 2).mono_left nhdsWithin_le_nhds
    · exact ((continuousAt_id.mul hg.deriv.continuousAt).div hg.continuousAt
        hg0).tendsto.mono_left nhdsWithin_le_nhds
  have hκ : ∀ᶠ x in 𝓝[≠] (0 : ℂ), 2 * deriv v x + v x / x * ((k - 2) + x * deriv g x / g x) = κ :=
      by
    filter_upwards [hS, hd, hgne, he', self_mem_nhdsWithin] with x h1 h2 h3 h4 h5
    have h5 : x ≠ 0 := h5
    have h6 : q x ≠ 0 := fun h => by
      rw [h, mul_zero] at h4; exact mul_ne_zero (pow_ne_zero k h5) h3 h4
    rw [SS] at h1
    have h7 : deriv q x = q x * ((k - 2) * g x + x * deriv g x) / (x * g x) := by
      field_simp; linear_combination h2
    rw [h7] at h1
    have h8 : (2 * deriv v x + v x / x * ((k - 2) + x * deriv g x / g x)) * q x = κ * q x := by
      rw [← h1]; field_simp
    exact mul_right_cancel₀ h6 h8
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hκ.mono fun x hx => hx.symm))
  rw [← this]; ring

section glob2
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

/-- the defect of the pullback under the return -/
noncomputable def dfc {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : ℝ :=
  ‖PP B j (GG B j x) * deriv (GG B j) x ^ 2 - PP B j x‖ + ‖PP B j x‖ - ‖PP B j (GG B j x)
      * deriv (GG B j) x ^ 2‖

/-- The defects divided by the gauge converge to the density `E`. -/
lemma defect_tendsto (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ} (hτ : Tendsto τ 𝒰
    (𝓝 0)) (hτ0 : ∀ n, τ n ≠ 0)
    {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hu : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ) {θ : ℂ}
    (hθ : Tendsto (fun n => τ n / ‖τ n‖) 𝒰 (𝓝 θ)) {a : ℂ} (ha : a ∉ S) (hqa : q a ≠ 0) :
    Tendsto (fun z : ℕ × ℂ => dfc (B z.1) (j z.1) z.2 / (‖τ z.1‖ * M z.1)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
        (𝓝 (Ed θ (SS v q a) (q a))) := by
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  have hMp : ∀ n, 0 < M n := fun n => one_pos.trans_le (L.one_le n)
  have c1 := lim_diff H L hτ (Eventually.of_forall hτ0) hv hu ha
  have c2 := tlu_tendsto ho L.conv L.diff.continuousOn ha
  have c3 : Tendsto (fun z : ℕ × ℂ => (‖τ z.1‖ : ℝ)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := hτ.norm.comp (tendsto_fst (g := 𝓝 a)); rw [norm_zero] at this; exact this
  have c4 : Tendsto (fun z : ℕ × ℂ => τ z.1 / ‖τ z.1‖) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 θ) :=
      hθ.comp tendsto_fst
  have c3' : Tendsto (fun z : ℕ × ℂ => ((‖τ z.1‖ : ℝ) : ℂ)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp c3; rw [Complex.ofReal_zero]
        at this; exact this
  -- `(|q + τ s| - |q|) / |τ| = (2 Re (θ s conj q) + |τ| |s|²) / (|q + τ s| + |q|)`
  set s : ℕ × ℂ → ℂ := fun z => (PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1)
      (j z.1)) z.2 ^ 2 -
      PP (B z.1) (j z.1) z.2) / (τ z.1 * M z.1)
  set P : ℕ × ℂ → ℂ := fun z => PP (B z.1) (j z.1) z.2 / M z.1
  set t : ℕ × ℂ → ℂ := fun z => τ z.1 / ‖τ z.1‖
  have c5 : Tendsto (fun z => ‖s z‖ - (2 * (t z * s z * conj (P z)).re + ‖τ z.1‖ * ‖s z‖ ^ 2) /
      (‖P z + (‖τ z.1‖ : ℝ) * (t z * s z)‖ + ‖P z‖)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
      (𝓝 (‖SS v q a‖ - (2 * (θ * SS v q a * conj (q a)).re + 0 * ‖SS v q a‖ ^ 2) / (‖q a + 0 * (θ
          * SS v q a)‖ + ‖q a‖))) := by
    refine c1.norm.sub (Tendsto.div ?_ ?_ ?_)
    · refine Tendsto.add ?_ (c3.mul (c1.norm.pow 2))
      exact ((Complex.continuous_re.tendsto _).comp ((c4.mul c1).mul
          ((Complex.continuous_conj.tendsto _).comp c2))).const_mul 2
    · exact (c2.add (c3'.mul (c4.mul c1))).norm.add c2.norm
    · have := norm_pos_iff.2 hqa
      rw [zero_mul, add_zero]; positivity
  have e : Ed θ (SS v q a) (q a) = ‖SS v q a‖ - (2 * (θ * SS v q a * conj (q a)).re + 0 * ‖SS v q
      a‖ ^ 2) /
      (‖q a + 0 * (θ * SS v q a)‖ + ‖q a‖) := by
    have := norm_pos_iff.2 hqa
    rw [Ed, zero_mul, zero_mul, add_zero, add_zero]
    congr 1; field_simp; ring
  rw [e]
  refine c5.congr' ?_
  filter_upwards [c2.eventually_ne hqa] with z hz
  have hz : P z ≠ 0 := hz
  have hT : 0 < ‖τ z.1‖ := norm_pos_iff.2 (hτ0 _)
  have hT' : ((‖τ z.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have hM' : (M z.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hMp _).ne'
  have hτz := hτ0 z.1
  set A := PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1) (j z.1)) z.2 ^ 2 with hA
  have e1 : PP (B z.1) (j z.1) z.2 = M z.1 * P z := by simp only [P]; field_simp
  have e2 : A - PP (B z.1) (j z.1) z.2 = M z.1 * (τ z.1 * s z) := by simp only [s]; field_simp; rw
      [hA]
  have e3 : τ z.1 * s z = ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z) := by simp only [t]; field_simp
  have e4 : A = M z.1 * (P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)) :=
      by rw [mul_add, ← e3, ← e2, ← e1]; ring
  have nM : ‖(M z.1 : ℂ)‖ = M z.1 := by rw [Complex.norm_real, Real.norm_of_nonneg (hMp _).le]
  have ht1 : ‖t z‖ = 1 := by simp only [t]; rw [norm_div, Complex.norm_real, norm_norm,
      div_self hT.ne']
  have e5 : dfc (B z.1) (j z.1) z.2 / (‖τ z.1‖ * M z.1) = ‖s z‖ - (‖P z + ((‖τ z.1‖ : ℝ) : ℂ)
      * (t z * s z)‖ - ‖P z‖) / ‖τ z.1‖ := by
    rw [dfc, ← hA, e2, e4, e1, norm_mul, norm_mul, norm_mul, norm_mul, nM]
    have := hMp z.1
    field_simp; ring
  rw [e5]
  congr 1
  have hden : 0 < ‖P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)‖ + ‖P z‖ :=
      by have := norm_pos_iff.2 hz; positivity
  rw [div_eq_div_iff hden.ne' hT.ne']
  have e6 : ‖P z + ((‖τ z.1‖ : ℝ) : ℂ) * (t z * s z)‖ ^ 2 = ‖P z‖ ^ 2 + 2 * ‖τ z.1‖ * (t z * s z *
      conj (P z)).re + ‖τ z.1‖ ^ 2 * ‖s z‖ ^ 2 := by
    have : ‖s z‖ = ‖t z * s z‖ := by rw [norm_mul, ht1, one_mul]
    rw [this]; exact sq_norm_add _ _ _
  linear_combination -e6

/-- the masses of the defects -/
lemma Stat.mass_dfc (H : Stat 𝒰 B j S η C₀) {V : Set ℂ} {r d : ℝ} (hV : IsOpen V) (hr : 0 ≤ r)
    (hd : 0 < d) (hVr : V ⊆ closedBall 0 r)
    (hVS : ∀ x ∈ V, ∀ s ∈ S, d ≤ ‖x - s‖) : ∀ᶠ n in 𝒰, ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G V ∧
      ∫ x in V, G x ≤ cnt S r * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ V, dfc (B n) (j n) x ≤ G x := by
  filter_upwards [H.mass hV hr hd hVr hVS] with n ⟨G, g1, g2, g3⟩
  refine ⟨G, g1, g2, fun x hx => ?_⟩
  have := (g3 x hx).2 0 (p n) (Nat.zero_le _) le_rfl
  rwa [AA_zero, AA_p (H.m0 n) (H.ell_ne n)] at this

lemma dfc_nonneg {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) (x : ℂ) : 0 ≤ dfc B j x := by
  rw [dfc]
  have := norm_sub_norm_le (PP B j (GG B j x) * deriv (GG B j) x ^ 2) (PP B j x)
  linarith

/-- a small ball around a point off `S` -/
lemma Stat.nice_ball (H : Stat 𝒰 B j S η C₀) {a : ℂ} (ha : a ∉ S) : ∃ d > 0, ∀ x ∈ ball a d,
    ∀ s ∈ S, d ≤ ‖x - s‖ := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 H.partC.closed.isOpen_compl a ha
  refine ⟨r / 2, by positivity, fun x hx s hs => ?_⟩
  by_contra hlt; push Not at hlt
  refine hrS (show s ∈ ball a r from ?_) hs
  rw [mem_ball, dist_eq_norm] at hx ⊢
  have := norm_sub_le_norm_sub_add_norm_sub s x a; rw [norm_sub_rev s x] at this; linarith

/-- If the masses are negligible against the gauge, then `2 v' q + v q'` is a constant multiple of
`q`. -/
lemma const_of_negligible (H : Stat 𝒰 B j S η C₀) (L : Nrm 𝒰 B j S M q) {τ : ℕ → ℂ}
    (hτ : Tendsto τ 𝒰 (𝓝 0)) (hτ0 : ∀ n, τ n ≠ 0)
    {v : ℂ → ℂ} (hv : Differentiable ℂ v)
    (hu : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / τ n) v 𝒰 univ)
    (hsm : Tendsto (fun n => ‖(B n).mult - 1‖ / (‖τ n‖ * M n)) 𝒰 (𝓝 0)) :
    ∃ κ : ℂ, ∀ x ∉ S, SS v q x = κ * q x := by
  have ho : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  -- the phase
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto (fun n => τ n / ‖τ n‖) 𝒰 (𝓝 θ) := by
    obtain ⟨θ, h1, h2⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map fun n => τ n /
        ‖τ n‖) (by
      rw [Filter.le_principal_iff]
      refine Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun n => ?_
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self
          (norm_ne_zero_iff.2 (hτ0 n))])
    exact ⟨θ, by simpa using h1, h2⟩
  have hE : ∀ a ∉ S, q a ≠ 0 → Ed θ (SS v q a) (q a) ≤ 0 := by
    intro a ha hqa
    obtain ⟨d, hd, hdS⟩ := H.nice_ball ha
    have hVr : ball a d ⊆ closedBall 0 (‖a‖ + d) := fun x hx => by
      rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
      have := norm_sub_norm_le x a; linarith
    have hm := H.mass_dfc isOpen_ball (by positivity) hd hVr hdS
    choose! G hG using fun n (h : ∃ G : ℂ → ℝ, MeasureTheory.IntegrableOn G (ball a d) ∧
      ∫ x in ball a d, G x ≤ cnt S (‖a‖ + d) * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ ball a d,
          dfc (B n) (j n) x ≤ G x) => h
    refine zero_of_integral isOpen_ball (l := (𝒰 : Filter ℕ)) (F := fun n x => dfc (B n) (j n)
        x / (‖τ n‖ * M n)) (G := fun n x => G n x / (‖τ n‖ * M n))
      (t := fun n => cnt S (‖a‖ + d) * (2 * π) * (‖(B n).mult - 1‖ / (‖τ n‖ * M n)))
          (mem_ball_self hd)
      (defect_tendsto H L hτ hτ0 hv hu hθ ha hqa) ?_ ?_ (by simpa using hsm.const_mul (cnt S (‖a‖
          + d) * (2 * π)))
    · refine Eventually.of_forall fun n x _ => div_nonneg (dfc_nonneg _ _ _) ?_
      have := L.one_le n; positivity
    · filter_upwards [hm] with n hn
      obtain ⟨g1, g2, g3⟩ := hG n hn
      have hpos : 0 < ‖τ n‖ * M n := mul_pos (norm_pos_iff.2 (hτ0 n)) (one_pos.trans_le (L.one_le
          n))
      refine ⟨g1.div_const _, ?_, fun x hx => by gcongr; exact g3 x hx⟩
      rw [MeasureTheory.integral_div, ← mul_div_assoc, mul_assoc]
      gcongr
  -- a point
  obtain ⟨a, -, haT⟩ := exists_not_mem (L.countable H) 0 one_pos
  have ha : a ∉ S := fun h => haT (Or.inl h)
  have hqa : q a ≠ 0 := fun h => haT (Or.inr ⟨ha, h⟩)
  have hqan : AnalyticOnNhd ℂ q Sᶜ := L.diff.analyticOnNhd ho
  have hvan : AnalyticOnNhd ℂ v univ := hv.differentiableOn.analyticOnNhd isOpen_univ
  have hSan : AnalyticOnNhd ℂ (SS v q) Sᶜ := fun x hx =>
    ((analyticAt_const.mul (hvan x (mem_univ _)).deriv).mul (hqan x hx)).add ((hvan x (mem_univ
        _)).mul (hqan x hx).deriv)
  have hθ0 : θ ≠ 0 := fun h => by rw [h, norm_zero] at hθ1; exact zero_ne_one hθ1
  have hreal : ∀ᶠ x in 𝓝 a, (θ * (SS v q x / q x)).im = 0 := by
    filter_upwards [ho.mem_nhds ha, (hqan a ha).continuousAt.eventually_ne hqa] with x h1 h2
    exact real_of_Ed hθ1 h2 (hE x h1 h2)
  have hloc := Quad.eventually_const_of_real (analyticAt_const.mul ((hSan a ha).div (hqan a ha)
      hqa)) hreal
  refine ⟨SS v q a / q a, fun x hx => ?_⟩
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hSan (g := fun x => SS v q a / q a *
      q x)
    (fun x hx => analyticAt_const.mul (hqan x hx)) (compl_preconnected H.partC.countable) ha (by
      filter_upwards [hloc, (hqan a ha).continuousAt.eventually_ne hqa] with x h1 h2
      have h3 := mul_left_cancel₀ hθ0 h1
      have h3 : SS v q x / q x = SS v q a / q a := h3
      rw [← h3]; field_simp)
  exact this hx

end glob2

/-- If `2 v' q + v q' = 0`, then `v² q` is constant; the constant is read off at `0`. -/
lemma sq_const {S : Set ℂ} (hS : S.Countable) (hSc : IsClosed S) {q h v : ℂ → ℂ} (hq :
    DifferentiableOn ℂ q Sᶜ)
    (hh : AnalyticAt ℂ h 0) (hqh : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x) (h0 : ∀ᶠ x in 𝓝[≠]
        (0 : ℂ), x ∉ S)
    (hv : Differentiable ℂ v) (hv0 : v 0 = 0) (hSS : ∀ x ∉ S, SS v q x = 0) : ∀ x ∉ S,
        v x ^ 2 * q x = deriv v 0 ^ 2 * h 0 := by
  have ho : IsOpen Sᶜ := hSc.isOpen_compl
  have hd : ∀ x ∈ Sᶜ, HasDerivAt (fun x => v x ^ 2 * q x) 0 x := fun x hx => by
    have h1 := (hq.differentiableAt (ho.mem_nhds hx)).hasDerivAt
    have h2 := ((hv x).hasDerivAt.fun_pow 2).fun_mul h1
    convert h2 using 1
    have := hSS x hx; rw [SS] at this
    push_cast; linear_combination -v x * this
  intro x hx
  have hconst : ∀ y ∈ Sᶜ, v y ^ 2 * q y = v x ^ 2 * q x := fun y hy =>
    ho.is_const_of_deriv_eq_zero (compl_preconnected hS) (fun z hz => (hd z
        hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hy hx
  have hslope : Tendsto (fun x => v x / x) (𝓝[≠] 0) (𝓝 (deriv v 0)) := by
    refine (hv 0).hasDerivAt.tendsto_slope.congr fun x => ?_
    rw [slope_def_field, hv0, sub_zero, sub_zero]
  have h1 : Tendsto (fun y => (v y / y) ^ 2 * h y) (𝓝[≠] 0) (𝓝 (deriv v 0 ^ 2 * h 0)) :=
    (hslope.pow 2).mul (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [hqh, h0, self_mem_nhdsWithin] with y a1 a2 a3
  have a3 : y ≠ 0 := a3
  rw [← hconst y a2, a1]; field_simp

/-- the algebra at the end of the proof that the numbers `N` are bounded -/
lemma no_affine {v : ℂ → ℂ} (hv : Differentiable ℂ v) (h0 : v 0 = 0) (h1 : v 1 = 0)
    (h0' : deriv v 0 = 1) (h1' : deriv v 1 = 1)
    {t₀ t₁ κ : ℂ} (ht : t₀ ≠ 0 ∨ t₁ ≠ 0) (h : ∀ x, 2 * deriv v x * (t₀ + t₁ * x) + v x * t₁ =
        κ * (t₀ + t₁ * x)) : False := by
  have a0 := h 0
  have a1 := h 1
  rw [h0, h0'] at a0; rw [h1, h1'] at a1
  have hκ : κ = 2 := by
    by_contra hκ
    have hκ' : 2 - κ ≠ 0 := sub_ne_zero.2 (Ne.symm hκ)
    have b0 : t₀ = 0 := (mul_eq_zero.1 (show (2 - κ) * t₀ = 0 by
        linear_combination a0)).resolve_left hκ'
    have b1 : t₀ + t₁ = 0 := (mul_eq_zero.1 (show (2 - κ) * (t₀ + t₁) = 0 by
        linear_combination a1)).resolve_left hκ'
    rcases ht with ht | ht
    · exact ht b0
    · exact ht (by rw [b0, zero_add] at b1; exact b1)
  subst hκ
  rcases eq_or_ne t₁ 0 with rfl | ht1
  · have ht0 : t₀ ≠ 0 := ht.resolve_right (fun h => h rfl)
    have hd : ∀ x, HasDerivAt (fun x => v x - x) 0 x := fun x => by
      convert (hv x).hasDerivAt.fun_sub (hasDerivAt_id' x) using 1
      have := h x
      have h3 : 2 * t₀ * (deriv v x - 1) = 0 := by linear_combination this
      exact ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero ht0)).symm
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) 1 0
    simp [h0, h1] at this
  · set x₀ := -t₀ / t₁
    have hy : ∀ x, t₀ + t₁ * x = t₁ * (x - x₀) := fun x => by simp only [x₀]; field_simp; ring
    set g : ℂ → ℂ := fun x => v x - 2 / 3 * (x - x₀)
    have hg : ∀ x, HasDerivAt g (deriv v x - 2 / 3) x := fun x => by
      have := (hv x).hasDerivAt.fun_sub (((hasDerivAt_id' x).sub_const x₀).const_mul (2 / 3 : ℂ))
      rwa [mul_one] at this
    have hd : ∀ x, HasDerivAt (fun x => (x - x₀) * g x ^ 2) 0 x := fun x => by
      convert ((hasDerivAt_id' x).sub_const x₀).fun_mul ((hg x).fun_pow 2) using 1
      have h2 := h x
      rw [hy] at h2
      have h3 : t₁ * (2 * (deriv v x - 2 / 3) * (x - x₀) + g x) = 0 :=
          by simp only [g]; linear_combination h2
      have h4 := (mul_eq_zero.1 h3).resolve_left ht1
      push_cast; linear_combination -g x * h4
    have hc := fun x => is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => (hd x).deriv) x x₀
    have hg0 : ∀ x, x ≠ x₀ → g x = 0 := fun x hx => by
      have := hc x
      simp only [sub_self, zero_mul] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hx))
    have hgc : g = fun _ => 0 := by
      have hc : Continuous g := by have := hv.continuous; fun_prop
      exact hc.ext_on (dense_compl_singleton x₀) continuous_const fun x hx => hg0 x hx
    have := (hg 0).deriv
    rw [hgc, deriv_const, h0'] at this
    norm_num at this

section disp2
variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {M : ℕ → ℝ} {q : ℂ → ℂ}

lemma uu_mark {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {j : ℕ} (h : B.mult ≠ 0)
    (hj : ell B j ≠ 0) {x : ℂ} (hx : x ∈ marks B j 0) :
    uu B j x = 0 ∧ deriv (uu B j) x = B.mult - 1 := by
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
  have e : Psi B j 0 (PsiI B j 0 (B.b i)) = B.b i := Psi_PsiI _ h hj _ _
  constructor
  · rw [uu, GG, e, show (f c)^[p] (B.b i) = B.b i by rw [B.iterate_b, ZMod.natCast_self,
      add_zero], sub_self]
  · rw [deriv_uu]
    congr 1
    have h1 : HasDerivAt (GG B j) (ell B j * B.mult / ell B j) (PsiI B j 0 (B.b i)) := by
      have h2 := B.hasDerivAt_return i
      rw [← e] at h2
      have h3 : HasDerivAt (Psi B j 0) (ell B j) (PsiI B j 0 (B.b i)) := by
        unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' _).const_mul (ell B j)).const_add
            (pt B 0)
      have h4 := ((h2.comp _ h3).sub_const (pt B 0)).div_const (ell B j)
      rw [mul_comm] at h4
      have e2 : GG B j = fun x => ((f c)^[p] (Psi B j 0 x) - pt B 0) / ell B j := by
        funext x; rw [GG, PsiI, lm_zero]
      rw [e2]; exact h4
    rw [h1.deriv, mul_div_cancel_left₀ _ hj]

lemma zero_mem_marks {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j : ℕ) : (0 : ℂ) ∈ marks B j 0 :=
    by
  have := pt_mem_marks B j 0 0; rwa [PsiI_pt] at this

lemma Stat.delta (H : Stat 𝒰 B j S η C₀) : Tendsto (fun n => (B n).mult - 1) 𝒰 (𝓝 0) := by
  have := H.lim.sub_const 1; rwa [sub_self] at this

lemma Stat.zero_nhds (H : Stat 𝒰 B j S η C₀) : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∉ S := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
      with x hx hx' hxS
  have := H.partC.sep x hxS 0 H.partC.zero hx'
  rw [mem_ball, dist_eq_norm] at hx; linarith

/-- **The displacement (A.16).** -/
theorem exists_displacement (H : Stat 𝒰 B j S η C₀) : ∃ v : ℂ → ℂ, Differentiable ℂ v ∧
    TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / ((B n).mult - 1)) v 𝒰 univ := by
  obtain ⟨M, q, L⟩ := H.exists_nrm
  have hδ0 : ∀ n, 0 < ‖(B n).mult - 1‖ := fun n => norm_pos_iff.2 (sub_ne_zero.2 (H.m1 n))
  choose x hx hmax using fun n => (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0,
      mem_closedBall_self zero_le_one⟩
    (differentiable_uu (B n) (j n)).continuous.norm.continuousOn
  set σ : ℕ → ℝ := fun n => max ‖(B n).mult - 1‖ ‖uu (B n) (j n) (x n)‖
  have hσ0 : ∀ n, 0 < σ n := fun n => lt_max_of_lt_left (hδ0 n)
  have hσ1 : ∀ n, ‖(B n).mult - 1‖ ≤ σ n := fun n => le_max_left _ _
  have hbd : ∀ n, ∀ y ∈ ball (0 : ℂ) 1, ‖uu (B n) (j n) y‖ ≤ σ n := fun n y hy =>
    (hmax n (ball_subset_closedBall hy)).trans (le_max_right _ _)
  rcases bdd_or_atTop 𝒰 (fun n => σ n / ‖(B n).mult - 1‖) with ⟨K, hK⟩ | hinf
  · refine exists_limit H L (fun n => le_rfl) (y := 0) ⟨1, one_pos, max K 0, le_max_right _ _,
      hK.mono fun n hn y hy => ?_⟩
    rw [div_le_iff₀ (hδ0 n)] at hn
    refine (hbd n y hy).trans (hn.trans ?_)
    gcongr; exact le_max_left _ _
  exfalso
  set τ : ℕ → ℂ := fun n => (σ n : ℂ)
  have hτn : ∀ n, ‖τ n‖ = σ n := fun n => by simp only [τ]; rw [Complex.norm_real,
      Real.norm_of_nonneg (hσ0 n).le]
  have hτ0 : ∀ n, τ n ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hσ0 n).ne'
  have hτ : Tendsto τ 𝒰 (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [H.small 1 (half_pos hε), (Metric.tendsto_nhds.1 H.delta (ε / 2)
        (half_pos hε))] with n h1 h2
    rw [dist_zero_right] at h2 ⊢
    rw [hτn]
    exact (max_le h2.le (h1 _ (mem_closedBall_zero_iff.1 (hx n))).1).trans_lt (by linarith)
  obtain ⟨v, hv, hu⟩ := exists_limit H L (τ := τ) (fun n => by rw [hτn]; exact hσ1 n) (y := 0)
    ⟨1, one_pos, 1, zero_le_one, Eventually.of_forall fun n y hy => by
      change _ ≤ 1 * ‖τ n‖
      rw [hτn, one_mul]; exact hbd n y hy⟩
  have hr0 : Tendsto (fun n => ‖(B n).mult - 1‖ / σ n) 𝒰 (𝓝 0) :=
    hinf.inv_tendsto_atTop.congr fun n => by simp only [Pi.inv_apply, inv_div]
  obtain ⟨κ, hκ⟩ := const_of_negligible H L hτ hτ0 hv hu (by
    refine squeeze_zero (fun n => by have := L.one_le n; positivity) (fun n => ?_) hr0
    rw [hτn]
    have := L.one_le n; have := hσ0 n
    gcongr; nlinarith)
  have hpt : ∀ y, Tendsto (fun n => uu (B n) (j n) y / τ n) 𝒰 (𝓝 (v y)) := fun y => hu.tendsto_at
      (mem_univ y)
  have hv0 : v 0 = 0 := tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun n => by
    rw [(uu_mark (B n) (H.m0 n) (H.ell_ne n) (zero_mem_marks _ _)).1, zero_div])
  have hv0' : deriv v 0 = 0 := by
    have h1 := (hu.deriv (Eventually.of_forall fun n => ((differentiable_uu _ _).div_const
        _).differentiableOn) isOpen_univ).tendsto_at
      (mem_univ 0)
    refine tendsto_nhds_unique h1 (squeeze_zero_norm (fun n => le_of_eq ?_) hr0)
    simp only [Function.comp_apply]
    rw [deriv_div_const, (uu_mark (B n) (H.m0 n) (H.ell_ne n) (zero_mem_marks _ _)).2, norm_div,
        hτn]
  obtain ⟨h, h1, h2, h3⟩ := L.germ
  obtain ⟨k, hk⟩ := order_lemma h1 h2 h3 (hv.analyticAt 0) hv0 (by
    filter_upwards [H.zero_nhds] with y hy using hκ y hy)
  rw [hv0', mul_zero] at hk
  have hz := sq_const H.partC.countable H.partC.closed L.diff h1 h2 H.zero_nhds hv hv0 (fun x hx
      => by rw [hκ x hx, hk, zero_mul])
  have hvz : v = fun _ => 0 := by
    have hd : Dense (S ∪ {x | x ∉ S ∧ q x = 0})ᶜ := (L.countable H).dense_compl ℝ
    refine hv.continuous.ext_on hd continuous_const fun y hy => ?_
    have a1 : y ∉ S := fun h => hy (Or.inl h)
    have a2 : q y ≠ 0 := fun h => hy (Or.inr ⟨a1, h⟩)
    have := hz y a1
    rw [hv0', zero_pow two_ne_zero, zero_mul] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right a2)
  -- the maximum is `1`
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map x) (by
    rw [Filter.le_principal_iff]; exact Eventually.of_forall (f := (𝒰 : Filter ℕ)) hx)
  have hx₀ : Tendsto x 𝒰 (𝓝 x₀) := hx₀
  have h4 := (tlu_tendsto isOpen_univ hu hv.continuous.continuousOn (mem_univ x₀)).comp
      (tendsto_id.prodMk hx₀)
  rw [hvz] at h4
  have h5 : ∀ᶠ n in 𝒰, ‖uu (B n) (j n) (x n) / τ n‖ = 1 := by
    filter_upwards [hinf.eventually_gt_atTop 1] with n hn
    rw [lt_div_iff₀ (hδ0 n), one_mul] at hn
    have : σ n = ‖uu (B n) (j n) (x n)‖ := by
      rcases max_choice ‖(B n).mult - 1‖ ‖uu (B n) (j n) (x n)‖ with h | h
      · exact absurd h (by exact hn.ne')
      · exact h
    rw [norm_div, hτn, ← this, div_self (hσ0 n).ne']
  have h6 := tendsto_nhds_unique h4.norm (tendsto_const_nhds.congr' (h5.mono fun n hn => hn.symm))
  simp at h6

/-- **The limits `v` and `Q_*` in A.3.** -/
structure Disp (𝒰 : Ultrafilter ℕ) (B : ∀ n, Cycle (c n) (p n)) (j : ℕ → ℕ) (S : Set ℂ)
    (v Q : ℂ → ℂ) : Prop where
  dv : Differentiable ℂ v
  conv : TendstoLocallyUniformlyOn (fun n x => uu (B n) (j n) x / ((B n).mult - 1)) v 𝒰 univ
  zero : ∀ a ∈ S, v a = 0
  one : ∀ a ∈ S, deriv v a = 1
  nrm : Nrm 𝒰 B j S (fun _ => 1) Q
  pole : ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ (∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * Q x) ∧ h 0 =
      1 ∧ deriv h 0 = -deriv (deriv v) 0

/-- **(A.20)** at `0` -/
lemma ell_a0 {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {j : ℕ} (h : B.mult ≠ 0) (h1 : B.mult ≠ 1)
    (hj : ell B j ≠ 0) :
    ell B j * B.a 0 = -(deriv (deriv (uu B j)) 0 / (B.mult - 1)) / B.mult := by
  have h2 := coef_transport (B := B) h h1 p
  have e1 : deriv (uu B j) = fun x => deriv (f c)^[p] (Psi B j 0 x) - 1 := by
    funext x
    rw [deriv_uu]
    have h3 : HasDerivAt (Psi B j 0) (ell B j) x := by
      unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' _).const_mul (ell B j)).const_add (pt
          B 0)
    have h4 := ((((Quad.hasDerivAt_iterate c (Psi B j 0 x) p).differentiableAt.hasDerivAt).comp _
        h3).sub_const (pt B 0)).div_const (ell B j)
    have e2 : GG B j = fun x => ((f c)^[p] (Psi B j 0 x) - pt B 0) / ell B j := by
      funext x; rw [GG, PsiI, lm_zero]
    have h5 := h4.deriv
    simp only [Function.comp_apply] at h5
    rw [e2, h5, mul_div_cancel_right₀ _ hj]
  have e2 : deriv (deriv (uu B j)) 0 = ell B j * deriv (deriv (f c)^[p]) (pt B 0) := by
    rw [e1, deriv_sub_const]
    have h3 : HasDerivAt (Psi B j 0) (ell B j) 0 := by
      unfold Psi; rw [lm_zero]; simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (ell B
          j)).const_add (pt B 0)
    have h4 : Psi B j 0 0 = pt B 0 := by rw [Psi, mul_zero, add_zero]
    have h5 : DifferentiableAt ℂ (deriv (f c)^[p]) (Psi B j 0 0) :=
      ((Differentiable.iterate (Quad.differentiable_f c) p).contDiff (n :=
          2)).differentiable_deriv_two _
    have := (h5.hasDerivAt.comp (0 : ℂ) h3).deriv
    rw [h4] at this
    rw [mul_comm]; exact this
  rw [Dm_p, ZMod.natCast_self] at h2
  have h3 : B.mult - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [e2]
  field_simp at h2 ⊢
  linear_combination h2

theorem exists_disp (H : Stat 𝒰 B j S η C₀) : ∃ v Q, Disp 𝒰 B j S v Q := by
  obtain ⟨v, hv, hu⟩ := exists_displacement H
  obtain ⟨M, q, L⟩ := H.exists_nrm
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  have hud := hu.deriv (Eventually.of_forall fun n => ((differentiable_uu _ _).div_const
      _).differentiableOn) isOpen_univ
  have hv' : Continuous (deriv v) := (hv.contDiff (n := 1)).continuous_deriv_one
  -- the marks near a point of `S`
  have hmk : ∀ a ∈ S, ∃ x : ℕ → ℂ, (∀ᶠ n in 𝒰, x n ∈ marks (B n) (j n) 0) ∧ Tendsto x 𝒰 (𝓝 a) := by
    intro a ha
    have h1 : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ x ∈ marks (B n) (j n) 0, ‖x - a‖ ≤ ε := fun ε hε =>
      (H.locConv ‖a‖ ε hε).mono fun n hn => hn.2 a ha le_rfl
    choose x hx hmin using fun n => (marks_finite (B n) (j n) 0).isCompact.exists_isMinOn ⟨_,
        zero_mem_marks _ _⟩
      (f := fun x => ‖x - a‖) (by fun_prop)
    refine ⟨x, Eventually.of_forall hx, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    filter_upwards [h1 (ε / 2) (by positivity)] with n ⟨y, hy, hy'⟩
    rw [dist_eq_norm]
    exact ((hmin n hy).trans hy').trans_lt (by linarith)
  have hz : ∀ a ∈ S, v a = 0 := fun a ha => by
    obtain ⟨x, h1, h2⟩ := hmk a ha
    have h4 := (tlu_tendsto isOpen_univ hu hv.continuous.continuousOn (mem_univ a)).comp
        (tendsto_id.prodMk h2)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' (h1.mono fun n hn => ?_))
    simp only [Function.comp_apply, id]; rw [(uu_mark (B n) (H.m0 n) (H.ell_ne n) hn).1, zero_div]
  have ho : ∀ a ∈ S, deriv v a = 1 := fun a ha => by
    obtain ⟨x, h1, h2⟩ := hmk a ha
    have h4 := (tlu_tendsto isOpen_univ hud hv'.continuousOn (mem_univ a)).comp (tendsto_id.prodMk
        h2)
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' (h1.mono fun n hn => ?_))
    simp only [Function.comp_apply, id]
    rw [deriv_div_const, (uu_mark (B n) (H.m0 n) (H.ell_ne n) hn).2, div_self (hδ0 n)]
  -- the simple coefficient
  have ha0 : Tendsto (fun n => ell (B n) (j n) * (B n).a 0) 𝒰 (𝓝 (-deriv (deriv v) 0)) := by
    have hudd := (hud.deriv (Eventually.of_forall fun n => by
      have := (((differentiable_uu (B n) (j n)).div_const ((B n).mult - 1)).contDiff (n :=
          2)).differentiable_deriv_two
      exact this.differentiableOn) isOpen_univ).tendsto_at (mem_univ 0)
    have h1 : Tendsto (fun n => -(deriv (deriv (uu (B n) (j n))) 0 / ((B n).mult - 1))
        / (B n).mult) 𝒰 (𝓝 (-deriv (deriv v) 0 / 1)) := by
      refine (Tendsto.neg (hudd.congr fun n => ?_)).div H.lim one_ne_zero
      simp only [Function.comp_apply]
      rw [show deriv (fun x => uu (B n) (j n) x / ((B n).mult - 1)) = fun x => deriv (uu (B n)
          (j n)) x / ((B n).mult - 1) from
        funext fun x => deriv_div_const _, deriv_div_const]
    rw [div_one] at h1
    exact h1.congr fun n => (ell_a0 (B n) (H.m0 n) (H.m1 n) (H.ell_ne n)).symm
  have hMp : ∀ n, 0 < M n := fun n => one_pos.trans_le (L.one_le n)
  -- `M` is bounded
  obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ n in 𝒰, M n ≤ K := by
    refine (bdd_or_atTop 𝒰 M).resolve_right fun hinf => ?_
    obtain ⟨t₀, t₁, ht, hq⟩ := L.affine hinf ⟨‖-deriv (deriv v) 0‖ + 1,
      (ha0.norm.eventually (gt_mem_nhds (by linarith))).mono fun n hn => hn.le⟩
    obtain ⟨κ, hκ⟩ := const_of_negligible H L H.delta hδ0 hv hu (hinf.inv_tendsto_atTop.congr fun
        n => by
      have := norm_ne_zero_iff.2 (hδ0 n); have := (hMp n).ne'
      simp only [Pi.inv_apply]; field_simp)
    refine no_affine hv (hz 0 H.partC.zero) (hz 1 H.partC.one) (ho 0 H.partC.zero)
        (ho 1 H.partC.one) (κ := κ) ht ?_
    have hd : Dense Sᶜ := H.partC.countable.dense_compl ℝ
    have := Continuous.ext_on hd (f := fun x => 2 * deriv v x * (t₀ + t₁ * x) + v x * t₁) (g :=
        fun x => κ * (t₀ + t₁ * x))
      (by have := hv.continuous; fun_prop) (by fun_prop) (fun x hx => by
        have h1 := hκ x hx
        have h2 : q =ᶠ[𝓝 x] fun x => t₀ + t₁ * x := by
          filter_upwards [H.partC.closed.isOpen_compl.mem_nhds hx] with y hy using hq y hy
        have h3 : HasDerivAt (fun x => t₀ + t₁ * x) t₁ x := by
          simpa using ((hasDerivAt_id' x).const_mul t₁).const_add t₀
        rw [SS, h2.deriv_eq, h3.deriv, hq x hx] at h1; exact h1)
    exact fun x => congrFun this x
  obtain ⟨M₀, hM₀, hMl⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := K)).ultrafilter_le_nhds (𝒰.map M) (by
    rw [Filter.le_principal_iff]; exact hK.mono fun n hn => ⟨L.one_le n, hn⟩)
  have hMl : Tendsto M 𝒰 (𝓝 M₀) := hMl
  have hM₀0 : (M₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le hM₀.1).ne'
  have hMlc : Tendsto (fun n => (M n : ℂ)) 𝒰 (𝓝 (M₀ : ℂ)) := (Complex.continuous_ofReal.tendsto
      _).comp hMl
  have hMne : ∀ n, (M n : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (hMp n).ne'
  have hopen : IsOpen Sᶜ := H.partC.closed.isOpen_compl
  obtain ⟨h, h1, h2, h3, h4⟩ := L.pole
  have hh0 : (M₀ : ℂ) * h 0 = 1 := by
    refine tendsto_nhds_unique (hMlc.mul h3) (tendsto_const_nhds.congr fun n => ?_)
    have := hMne n; field_simp
  have hh1 : (M₀ : ℂ) * deriv h 0 = -deriv (deriv v) 0 := by
    refine tendsto_nhds_unique (hMlc.mul h4) (ha0.congr fun n => ?_)
    have := hMne n; field_simp
  have hana : AnalyticAt ℂ (fun x => (M₀ : ℂ) * h x) 0 := analyticAt_const.mul h1
  have hhq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (M₀ : ℂ) * h x = x ^ 2 * (M₀ * q x) := h2.mono fun x hx => by
      rw [hx]; ring
  have hd0 : deriv (fun x => (M₀ : ℂ) * h x) 0 = -deriv (deriv v) 0 := by
    rw [deriv_const_mul _ h1.differentiableAt, hh1]
  refine ⟨v, fun x => M₀ * q x, hv, hu, hz, ho, ⟨fun _ => le_rfl, L.diff.const_mul _, ?_, ⟨_,
      hana, hhq, fun h => ?_⟩, ?_,
    ⟨_, hana, hhq, ?_, ?_⟩, fun h => ?_⟩, ⟨_, hana, hhq, hh0, hd0⟩⟩
  · obtain ⟨Q, hQ, hQc⟩ := montel (𝒰 := 𝒰) hopen (F := fun n x => PP (B n) (j n) x / ((1 : ℝ)
      : ℂ)) fun x hx => by
      obtain ⟨d, hd, hdS⟩ := H.nice_ball hx
      have hsub : ball x d ⊆ Sᶜ := fun y hy hyS => by
        have := hdS y hy y hyS
        rw [sub_self, norm_zero] at this
        linarith
      have c1 := (tlu_tendsto hopen L.conv L.diff.continuousOn hx).norm.eventually (gt_mem_nhds
          (lt_add_one ‖q x‖))
      obtain ⟨pa, a1, pb, a2, a12⟩ := eventually_prod_iff.1 c1
      obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem a2 (ball_mem_nhds x hd))
      have hfar := H.far (V := ball x d) (r := ‖x‖ + d) hd (fun y hy => by
        rw [mem_ball, dist_eq_norm] at hy; rw [mem_closedBall_zero_iff]
        have := norm_sub_norm_le y x; linarith) hdS
      refine ⟨s, hs, K * (‖q x‖ + 1), ?_⟩
      filter_upwards [a1, hK, hfar] with n b1 b2 b3
      constructor
      · intro y hy
        refine ((PP_differentiableAt (H.ell_ne n) fun h => ?_).div_const _).differentiableWithinAt
        have := b3 y (hs' hy).2 y h; rw [sub_self, norm_zero] at this; linarith
      · intro y hy
        have b4 : ‖PP (B n) (j n) y / M n‖ < ‖q x‖ + 1 := a12 b1 (hs' hy).1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hMp n).le, div_lt_iff₀ (hMp n)] at b4
        rw [Complex.ofReal_one, div_one]
        calc _ ≤ (‖q x‖ + 1) * M n := b4.le
          _ ≤ (‖q x‖ + 1) * K := by gcongr
          _ = _ := mul_comm _ _
    refine hQc.congr_right fun x hx => ?_
    refine tendsto_nhds_unique (hQc.tendsto_at hx) ((hMlc.mul (L.conv.tendsto_at hx)).congr fun n
        => ?_)
    have := hMne n; rw [Complex.ofReal_one]; field_simp
  · have := h.self_of_nhds
    rw [hh0] at this; exact one_ne_zero this
  · obtain ⟨K', hK', hg⟩ := L.growth
    refine ⟨M₀ * K', mul_nonneg (zero_le_one.trans hM₀.1) hK', fun x hx d hd hd1 hdS => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hM₀.1)]
    calc _ ≤ M₀ * (K' * (1 + ‖x‖) ^ 4 / d ^ 2) :=
        by gcongr; exacts [zero_le_one.trans hM₀.1, hg x hx d hd hd1 hdS]
      _ = _ := by ring
  · simp only [hh0]; simp
  · rw [hd0]; simpa using ha0
  · obtain ⟨n, hn⟩ := (h.eventually_gt_atTop 1).exists
    exact absurd hn (lt_irrefl _)

end disp2

section transp

lemma ToFun.tlu {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (h : ToFun l F g)
    : TendstoLocallyUniformlyOn F g l univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  refine ⟨ball x 1, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x one_pos), ?_⟩
  filter_upwards [h (‖x‖ + 1) (ε / 2) (by positivity)] with n hn y hy
  rw [mem_ball, dist_eq_norm] at hy
  have h1 := hn y (by have := norm_sub_norm_le y x; linarith)
  rw [dist_eq_norm, norm_sub_rev]; linarith

/-- difference quotients along `x ↦ K_n x` -/
lemma quot_lim {ι : Type*} {l : Filter ι} {F K : ι → ℂ → ℂ} {τ : ι → ℂ} {a w d : ℂ} {r : ℝ}
    (hr : 0 < r)
    (_hτ0 : ∀ n, τ n ≠ 0) (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) (ball a r))
    (hd : Tendsto (fun z : ι × ℂ => deriv (F z.1) z.2) (l ×ˢ 𝓝 a) (𝓝 d))
    (hK : Tendsto (fun z : ι × ℂ => K z.1 z.2) (l ×ˢ 𝓝 a) (𝓝 a))
    (hw : Tendsto (fun z : ι × ℂ => (K z.1 z.2 - z.2) / τ z.1) (l ×ˢ 𝓝 a) (𝓝 w)) :
    Tendsto (fun z : ι × ℂ => (F z.1 (K z.1 z.2) - F z.1 z.2) / τ z.1) (l ×ˢ 𝓝 a) (𝓝 (d * w)) := by
  have key : Tendsto (fun z : ι × ℂ => (F z.1 (K z.1 z.2) - F z.1 z.2) / τ z.1 - d * ((K z.1 z.2 -
      z.2) / τ z.1)) (l ×ˢ 𝓝 a) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set A := ‖w‖ + 1
    have hA : 0 < A := by positivity
    obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hd (ε / (2 * A))
        (by positivity))
    obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds a hr))
    have e1 : ∀ᶠ z : ι × ℂ in l ×ˢ 𝓝 a, z.2 ∈ ball a s := tendsto_snd.eventually (ball_mem_nhds a
        hs)
    have e2 : ∀ᶠ z : ι × ℂ in l ×ˢ 𝓝 a, ‖(K z.1 z.2 - z.2) / τ z.1‖ < A :=
      hw.norm.eventually (gt_mem_nhds (by simp only [A]; linarith))
    filter_upwards [tendsto_fst.eventually h1, tendsto_fst.eventually hF, e1, hK.eventually
        (ball_mem_nhds a hs), e2]
      with ⟨n, x⟩ a1 a2 a3 a4 a5
    simp only at a1 a2 a3 a4 a5
    have b1 : ∀ w ∈ ball a s, HasDerivAt (fun w => F n w - d * w) (deriv (F n) w - d) w :=
        fun w hw => by
      have := (a2.differentiableAt (isOpen_ball.mem_nhds (hs' hw).2)).hasDerivAt
      simpa using this.fun_sub ((hasDerivAt_id' w).const_mul d)
    have b2 := (convex_ball a s).norm_image_sub_le_of_norm_deriv_le (C := ε / (2 * A))
        (fun w hw => (b1 w hw).differentiableAt)
      (fun w hw => by
        rw [(b1 w hw).deriv, ← dist_eq_norm]
        exact (h12 a1 (hs' hw).1).le) a3 a4
    have e : (F n (K n x) - F n x) / τ n - d * ((K n x - x) / τ n) =
        (F n (K n x) - d * K n x - (F n x - d * x)) / τ n := by ring
    rw [dist_zero_right]
    change ‖(F n (K n x) - F n x) / τ n - d * ((K n x - x) / τ n)‖ < ε
    rw [e, norm_div]
    calc _ ≤ ε / (2 * A) * ‖K n x - x‖ / ‖τ n‖ := by gcongr
      _ = ε / (2 * A) * ‖(K n x - x) / τ n‖ := by rw [norm_div]; ring
      _ ≤ ε / (2 * A) * A := by gcongr
      _ < ε := by field_simp; linarith
  have := key.add (hw.const_mul d)
  rw [zero_add] at this
  exact this.congr fun z => by ring

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

lemma Disp.uu_lim (D : Disp 𝒰 B j S v Q) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => (GG (B z.1) (j z.1) z.2 - z.2) / ((B z.1).mult - 1)) ((𝒰 : Filter ℕ)
        ×ˢ 𝓝 a) (𝓝 (v a)) :=
  tlu_tendsto isOpen_univ D.conv D.dv.continuous.continuousOn (mem_univ a)

lemma Stat.GG_lim (H : Stat 𝒰 B j S η C₀) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => GG (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 a) :=
  tlu_tendsto isOpen_univ (ToFun.tlu (g := fun x => x) fun R ε hε => (H.good R ε hε).mono fun _n g
      x hx => g.G_near x hx)
    continuous_id.continuousOn (mem_univ a)

/-- displacements of maps commuting with the return -/
lemma Disp.comp (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hF : ∀ n, Differentiable ℂ (F n))
    (hg : Differentiable ℂ g) (h : ToFun (𝒰 : Filter ℕ) F g) (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => (F z.1 (GG (B z.1) (j z.1) z.2) - F z.1 z.2) / ((B z.1).mult - 1))
        ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
      (𝓝 (deriv g a * v a)) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  refine quot_lim (F := F) (K := fun n x => GG (B n) (j n) x) (τ := fun n => (B n).mult - 1)
      one_pos hδ0 (Eventually.of_forall fun n => (hF n).differentiableOn) ?_ (H.GG_lim a)
      (D.uu_lim a)
  exact tlu_tendsto isOpen_univ (h.tlu.deriv (Eventually.of_forall fun n => (hF
      n).differentiableOn) isOpen_univ)
    (hg.contDiff (n := 1)).continuous_deriv_one.continuousOn (mem_univ a)

lemma iter_comm (c : ℂ) (m k : ℕ) (z : ℂ) : (f c)^[m] ((f c)^[k] z) = (f c)^[k] ((f c)^[m] z) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

/-- **(A.21)** -/
lemma Disp.equivariant (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∈ S) (x : ℂ) :
    v (a + η a * x) = η a * v x := by
  have hidx : ∃ m : ℕ → ℕ, ∀ᶠ n in 𝒰, m n < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) (m n))
      - a‖ < 1 / 2 := by
    have := H.partC.index a ha
    choose! m hm using fun n (h : ∃! m, m < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 2)
        => h.exists
    exact ⟨m, this.mono fun n hn => hm n hn⟩
  obtain ⟨m, hm⟩ := hidx
  have hlim : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hm, H.locConv (‖a‖ + 1) (min (ε / 2) (1 / 4)) (by positivity)] with n h1 h2
    have h3 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n))‖ ≤ ‖a‖ + 1 := by
      have := norm_sub_norm_le (PsiI (B n) (j n) 0 (pt (B n) (m n))) a; linarith [h1.2]
    obtain ⟨y, hy, hy'⟩ := h2.1 _ (pt_mem_marks _ _ _ _) h3
    have : y = a := by
      by_contra hne
      have h4 := H.partC.sep y hy a ha hne
      have h5 := norm_sub_le_norm_sub_add_norm_sub y (PsiI (B n) (j n) 0 (pt (B n) (m n))) a
      rw [norm_sub_rev y (PsiI (B n) (j n) 0 (pt (B n) (m n)))] at h5
      linarith [h1.2, hy'.trans (min_le_right _ _)]
    rw [this] at hy'
    rw [dist_eq_norm]; exact (hy'.trans (min_le_left _ _)).trans_lt (by linarith)
  have hG := H.partC.limit a ha m (hm.mono fun n hn => hn.1) hlim
  have hdg : Differentiable ℂ fun x => a + η a * x := by fun_prop
  have hdF : ∀ n, Differentiable ℂ fun x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n)
      0 x)) := fun n => by
    have := ((Quad.differentiable_f (c n)).iterate (m n)).comp (differentiable_Psi (B n) (j :=
        j n) 0)
    exact (this.sub_const _).div_const _
  have h1 := (D.comp H hdF hdg hG x).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  have h2 := (D.uu_lim (a + η a * x)).comp (tendsto_id.prodMk ((hG.tlu.tendsto_at (mem_univ x))))
  have h3 : deriv (fun x => a + η a * x) x = η a := by
    rw [(((hasDerivAt_id' x).const_mul (η a)).const_add a).deriv, mul_one]
  rw [h3] at h1
  refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
  simp only [Function.comp_apply, id]
  congr 2
  rw [Psi_GG _ (H.m0 n) (H.ell_ne n), iter_comm, GG, Psi_PsiI _ (H.m0 n) (H.ell_ne n)]

/-- the return in the coordinate `Ψ_k` -/
noncomputable def Gk {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j k : ℕ) (x : ℂ) : ℂ :=
    PsiI B j k ((f c)^[p] (Psi B j k x))

/-- `Ψ_k^* Q` -/
noncomputable def Pk {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) (j k : ℕ) (x : ℂ) : ℂ :=
    B.Q (Psi B j k x) * lm B j k ^ 2

lemma Stat.TT_tf (H : Stat 𝒰 B j S η C₀) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) :
    ToFun (𝒰 : Filter ℕ) (fun n => TT (B n) (j n) (k n)) fun x => x :=
  fun R ε hε => (H.good R ε hε).mono fun n g x hx => g.T_near _ (hk n) x hx

/-- transfer from the coordinate of `b_0` to the one of `b_k` -/
lemma Stat.transfer (H : Stat 𝒰 B j S η C₀) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n) {F : ℕ → ℂ → ℂ}
    {a y : ℂ}
    (h : Tendsto (fun z : ℕ × ℂ => F z.1 (TT (B z.1) (j z.1) (k z.1) z.2)) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
        (𝓝 y)) :
    Tendsto (fun z : ℕ × ℂ => F z.1 z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 y) := by
  rw [tendsto_iff_forall_eventually_mem] at h ⊢
  intro U hU
  obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (h U hU)
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 h2
  refine eventually_prod_iff.2 ⟨_, h1.and (H.good (2 * (‖a‖ + s) + 3 * (s / 2)) (s / 2)
      (half_pos hs)), _, ball_mem_nhds a (half_pos hs), ?_⟩
  rintro n ⟨hn, g⟩ x hx
  have hx : dist x a < s / 2 := hx
  rw [dist_eq_norm] at hx
  obtain ⟨w, hw, hwx⟩ := g.surj (half_pos hs) (hk n) (y := x)
    (by have := norm_sub_norm_le x a; linarith)
  have h3 : w ∈ ball a s := by
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub w x a; linarith
  have := h12 hn (hs' h3)
  simp only at this ⊢
  rwa [hw] at this

/-- **(A.26)**, along a sequence of indices -/
lemma Disp.at_k (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n)
    (a : ℂ) :
    Tendsto (fun z : ℕ × ℂ => (Gk (B z.1) (j z.1) (k z.1) z.2 - z.2) / ((B z.1).mult - 1))
        ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (v a)) := by
  refine H.transfer hk (F := fun n x => (Gk (B n) (j n) (k n) x - x) / ((B n).mult - 1)) ?_
  have h1 := D.comp H (fun n => differentiable_TT (B n) (k n)) differentiable_id (H.TT_tf hk) a
  rw [deriv_id, one_mul] at h1
  refine h1.congr fun z => ?_
  congr 2
  rw [Gk, Psi_TT _ (H.m0 _) (H.ell_ne _), TT, Psi_GG _ (H.m0 _) (H.ell_ne _), iter_comm]

lemma differentiableAt_Q {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {z : ℂ} (hz : z ∉ range B.b)
    : DifferentiableAt ℂ B.Q z := by
  unfold Quad.Cycle.Q
  exact DifferentiableAt.fun_sum fun i _ => diff_term _ _ _ (sub_ne_zero.2 fun h => hz ⟨i, h.symm⟩)

lemma differentiableAt_AA {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p) {Φ : ℂ → ℂ} (hΦ :
    Differentiable ℂ Φ) {k : ℕ} {y : ℂ}
    (hy : (f c)^[k] (Φ y) ∉ range B.b) : DifferentiableAt ℂ (AA B Φ k) y := by
  have hF : Differentiable ℂ ((f c)^[k] ∘ Φ) := ((Quad.differentiable_f c).iterate k).comp hΦ
  have b6 : DifferentiableAt ℂ B.Q (((f c)^[k] ∘ Φ) y) := differentiableAt_Q B hy
  have b7 : DifferentiableAt ℂ (deriv ((f c)^[k] ∘ Φ)) y := (hF.contDiff (n :=
      2)).differentiable_deriv_two y
  exact (DifferentiableAt.comp y b6 (hF y)).mul (b7.pow 2)

/-- a small mean gives a small value -/
lemma small_of_mass {g : ℂ → ℂ} {G : ℂ → ℝ} {a x : ℂ} {s ε t : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hdiff : DifferentiableOn ℂ g (ball a s))
    (hx : ‖x - a‖ < s / 4) (g1 : MeasureTheory.IntegrableOn G (ball a s)) (g0 : ∀ y ∈ ball a s,
        0 ≤ G y)
    (g2 : ∫ y in ball a s, G y ≤ t) (ht : t < ε * s ^ 2 / 32) (hb : ∀ y ∈ ball a s,
        ‖g y‖ ≤ ε / 16 + 2 * G y) : ‖g x‖ < ε := by
  have hsub : closedBall x (s / 2) ⊆ ball a s := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy; rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub y x a; linarith
  have hsub' : ball x (s / 2) ⊆ ball a s := ball_subset_closedBall.trans hsub
  have c2 := area_mean (g := g) (x := x) (r := s / 2) (R := 3 / 4 * s) (by positivity) (by linarith)
    (hdiff.mono fun y hy => by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have := norm_sub_le_norm_sub_add_norm_sub y x a; linarith)
  have hint : MeasureTheory.IntegrableOn g (ball x (s / 2)) :=
    ((hdiff.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
  have hci : MeasureTheory.IntegrableOn (fun _ : ℂ => ε / 16) (ball x (s / 2)) :=
    MeasureTheory.integrableOn_const MeasureTheory.measure_ball_lt_top.ne
  have c3 : ∫ y in ball x (s / 2), ‖g y‖ ≤ ∫ y in ball x (s / 2), (ε / 16 + 2 * G y) :=
    MeasureTheory.setIntegral_mono_on hint.norm (hci.add ((g1.mono_set hsub').const_mul 2))
        measurableSet_ball fun y hy => hb y (hsub' hy)
  have c4 : ∫ y in ball x (s / 2), (ε / 16 + 2 * G y) ≤ ε / 16 * (π * (s / 2) ^ 2)
      + 2 * (ε * s ^ 2 / 32) := by
    rw [MeasureTheory.integral_add hci ((g1.mono_set hsub').const_mul 2),
        MeasureTheory.setIntegral_const,
      volume_real_ball _ (by positivity), smul_eq_mul, mul_comm]
    refine add_le_add le_rfl ?_
    rw [MeasureTheory.integral_const_mul]
    have : ∫ y in ball x (s / 2), G y ≤ ∫ y in ball a s, G y := by
      refine MeasureTheory.setIntegral_mono_set g1 ?_ (Eventually.of_forall hsub')
      exact (MeasureTheory.ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz
          => g0 z hz)
    linarith
  have c5 : π * (s / 2) ^ 2 * ‖g x‖ ≤ ε / 16 * (π * (s / 2) ^ 2) + 2 * (ε * s ^ 2 / 32) := by
    refine le_trans ?_ (c3.trans c4)
    refine le_trans (le_of_eq ?_) (MeasureTheory.norm_integral_le_integral_norm _)
    rw [c2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpi := Real.pi_gt_three
  have hs2 : 0 < s ^ 2 := by positivity
  have c6 : ε / 16 * (π * (s / 2) ^ 2) + 2 * (ε * s ^ 2 / 32) < π * (s / 2) ^ 2 * ε := by
    have : 0 < ε * s ^ 2 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_left (c5.trans_lt c6) (by positivity)

lemma Disp.PP_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => PP (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (Q a)) := by
  have h := tlu_tendsto H.partC.closed.isOpen_compl D.nrm.conv D.nrm.diff.continuousOn ha
  exact h.congr fun z => by rw [Complex.ofReal_one, div_one]

lemma Disp.ret_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => PP (B z.1) (j z.1) (GG (B z.1) (j z.1) z.2) * deriv (GG (B z.1)
        (j z.1)) z.2 ^ 2 -
      PP (B z.1) (j z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  have := (lim_diff H D.nrm H.delta (Eventually.of_forall hδ0) D.dv D.conv ha).mul (H.delta.comp
      (tendsto_fst (g := 𝓝 a)))
  rw [mul_zero] at this
  refine this.congr fun z => ?_
  have := hδ0 z.1
  simp only [Function.comp_apply, Complex.ofReal_one, mul_one]
  field_simp

lemma iter_not_mem {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j k : ℕ} (hk : k ≤ p) {y : ℂ}
    (h : GG B j y ∉ marks B j 0) :
    (f c)^[k] (Psi B j 0 y) ∉ range B.b := by
  rintro ⟨i, hi⟩
  refine h ⟨B.b (i + ((p - k : ℕ) : ZMod p)), mem_range_self _, ?_⟩
  have e : (f c)^[p] (Psi B j 0 y) = (f c)^[p - k] ((f c)^[k] (Psi B j 0 y)) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  rw [GG, e, ← hi, B.iterate_b]

/-- one member of the sequence -/
lemma AA_small {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {j k : ℕ} (hk : k ≤ p) (hm : B.mult ≠ 0)
    (hj : ell B j ≠ 0) {a : ℂ}
    {s ε t d : ℝ} (hs : 0 < s) (hε : 0 < ε) (hd : 0 < d) (hnot : ∀ y ∈ ball a s, ∀ z ∈ marks B j
        0, d / 2 ≤ ‖y - z‖)
    (hG : ∀ y ∈ ball a s, ‖GG B j y - y‖ ≤ d / 4) {G : ℂ → ℝ} (g1 : MeasureTheory.IntegrableOn G
        (ball a s))
    (g2 : ∫ y in ball a s, G y ≤ t) (ht : t < ε * s ^ 2 / 32)
    (g3 : ∀ x ∈ ball a s, 0 ≤ G x ∧ ∀ i k, i ≤ k → k ≤ p →
      ‖AA B (Psi B j 0) k x - AA B (Psi B j 0) i x‖ + ‖AA B (Psi B j 0) i x‖ - ‖AA B (Psi B j 0)
          k x‖ ≤ G x)
    (h : ∀ y ∈ ball a s, ‖PP B j (GG B j y) * deriv (GG B j) y ^ 2 - PP B j y‖ ≤ ε / 16) {x : ℂ}
        (hx : ‖x - a‖ < s / 4) :
    ‖AA B (Psi B j 0) k x - PP B j x‖ < ε := by
  have hdiff : DifferentiableOn ℂ (fun y => AA B (Psi B j 0) k y - PP B j y) (ball a s) :=
      fun y hy => by
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.sub ?_ (PP_differentiableAt
        hj fun h => ?_))
    · refine differentiableAt_AA B (differentiable_Psi B 0) (iter_not_mem hk fun b3 => ?_)
      have b4 := hnot y hy _ b3
      have b5 := hG y hy
      rw [norm_sub_rev] at b5; linarith
    · have := hnot y hy y h; rw [sub_self, norm_zero] at this; linarith
  refine small_of_mass (g := fun y => AA B (Psi B j 0) k y - PP B j y) hs hε hdiff hx g1 (fun y hy
      => (g3 y hy).1) g2 ht fun y hy => ?_
  obtain ⟨-, b1⟩ := g3 y hy
  have b2 := b1 0 k (Nat.zero_le _) hk
  have b3 := b1 k p hk le_rfl
  have b4 := h y hy
  have b5 := norm_sub_norm_le (PP B j (GG B j y) * deriv (GG B j) y ^ 2) (PP B j y)
  rw [AA_zero] at b2
  rw [AA_p hm hj] at b3
  have b6 := norm_nonneg (PP B j (GG B j y) * deriv (GG B j) y ^ 2 - AA B (Psi B j 0) k y)
  linarith

/-- the pullbacks along the orbit differ by `o(1)` -/
lemma Disp.AA_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n)
    {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => AA (B z.1) (Psi (B z.1) (j z.1) 0) (k z.1) z.2) ((𝒰 : Filter ℕ)
        ×ˢ 𝓝 a) (𝓝 (Q a)) := by
  suffices h : Tendsto (fun z : ℕ × ℂ => AA (B z.1) (Psi (B z.1) (j z.1) 0) (k z.1)
      z.2 - PP (B z.1) (j z.1) z.2)
      ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 0) by
    have := h.add (D.PP_lim H ha); rw [zero_add] at this
    exact this.congr fun z => by ring
  obtain ⟨d, hd, hdS⟩ := H.nice_ball ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨pa, h1, pb, h2, h12⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 (D.ret_lim H ha)
      (ε / 16) (by positivity))
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (ball_mem_nhds a hd))
  have hVr : ball a s ⊆ closedBall 0 (‖a‖ + s) := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx; rw [mem_closedBall_zero_iff]
    have := norm_sub_norm_le x a; linarith
  have hVS : ∀ x ∈ ball a s, ∀ y ∈ S, d ≤ ‖x - y‖ := fun x hx => hdS x (hs' hx).2
  have hmu : ∀ᶠ n in 𝒰, cnt S (‖a‖ + s) * (2 * π * ‖(B n).mult - 1‖) < ε * s ^ 2 / 32 := by
    have := (H.delta.norm.const_mul (cnt S (‖a‖ + s) * (2 * π)))
    rw [norm_zero, mul_zero] at this
    exact (this.congr fun n => by ring).eventually (gt_mem_nhds (by positivity : (0 : ℝ)
        < ε * s ^ 2 / 32))
  have key : ∀ᶠ n in 𝒰, ∀ x ∈ ball a (s / 4), ‖AA (B n) (Psi (B n) (j n) 0) (k n) x - PP (B n)
      (j n) x‖ < ε := by
    filter_upwards [h1, hmu, H.mass isOpen_ball (by positivity) hd hVr hVS, H.good (‖a‖ + s)
        (d / 4) (by positivity),
      H.far hd hVr hVS] with n a1 a2 ⟨G, g1, g2, g3⟩ g a3 x hx
    rw [mem_ball, dist_eq_norm] at hx
    refine AA_small (hk n) (H.m0 n) (H.ell_ne n) hs hε hd a3 (fun y hy => g.G_near y
        (mem_closedBall_zero_iff.1 (hVr hy)))
      g1 g2 a2 g3 (fun y hy => ?_) hx
    have := h12 a1 (hs' hy).1
    rw [dist_zero_right] at this
    exact this.le
  filter_upwards [tendsto_fst.eventually key, tendsto_snd.eventually (ball_mem_nhds a (by
      positivity : 0 < s / 4))] with z h3 h4
  rw [dist_zero_right]; exact h3 _ h4

/-- **(A.27)**, along a sequence of indices -/
lemma Disp.Pk_lim (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {k : ℕ → ℕ} (hk : ∀ n, k n ≤ p n)
    {a : ℂ} (ha : a ∉ S) :
    Tendsto (fun z : ℕ × ℂ => Pk (B z.1) (j z.1) (k z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 (Q a)) :=
        by
  refine H.transfer hk (F := fun n x => Pk (B n) (j n) (k n) x) ?_
  have h1 : Tendsto (fun z : ℕ × ℂ => deriv (TT (B z.1) (j z.1) (k z.1)) z.2) ((𝒰 : Filter ℕ)
      ×ˢ 𝓝 a) (𝓝 1) := by
    have := tlu_tendsto isOpen_univ ((H.TT_tf hk).tlu.deriv (Eventually.of_forall fun n =>
        (differentiable_TT (B n) (k n)).differentiableOn)
      isOpen_univ) (by rw [show deriv (fun x : ℂ => x) = fun _ => 1 from funext fun x =>
          (hasDerivAt_id' x).deriv]; exact continuousOn_const)
      (mem_univ a)
    rw [show deriv (fun x : ℂ => x) a = 1 from (hasDerivAt_id' a).deriv] at this
    exact this
  have h2 := (D.AA_lim H hk ha).div (h1.pow 2) (by norm_num)
  rw [one_pow, div_one] at h2
  refine h2.congr' ((h1.eventually_ne one_ne_zero).mono fun z hz => ?_)
  have e : (f (c z.1))^[k z.1] ∘ Psi (B z.1) (j z.1) 0 = fun x => Psi (B z.1) (j z.1) (k z.1)
      (TT (B z.1) (j z.1) (k z.1) x) :=
    funext fun x => (Psi_TT _ (H.m0 _) (H.ell_ne _) _ x).symm
  have e2 : deriv (fun x => Psi (B z.1) (j z.1) (k z.1) (TT (B z.1) (j z.1) (k z.1) x)) z.2 =
      lm (B z.1) (j z.1) (k z.1) * deriv (TT (B z.1) (j z.1) (k z.1)) z.2 := by
    unfold Psi
    exact (((differentiable_TT (B z.1) (k z.1) z.2).hasDerivAt.const_mul _).const_add _).deriv
  simp only [AA, e, e2, ← Psi_TT _ (H.m0 _) (H.ell_ne _), Pk, Pi.div_apply]
  field_simp

end transp

section anadata

/-- extension over a discrete set of removable singularities -/
lemma entire_ext {S : Set ℂ} (hSc : IsClosed S) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Sᶜ)
    (h : ∀ b ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧ ∀ᶠ x in 𝓝[≠] b, x ∉ S ∧ F x = g x) :
    ∃ F' : ℂ → ℂ, Differentiable ℂ F' ∧ ∀ x ∉ S, F' x = F x := by
  classical
  refine ⟨fun x => if x ∈ S then limUnder (𝓝[≠] x) F else F x, fun x => ?_, fun x hx =>
      ite_eq_right hx⟩
  by_cases hx : x ∈ S
  · obtain ⟨g, hg, hgF⟩ := h x hx
    have h1 : limUnder (𝓝[≠] x) F = g x := by
      refine Tendsto.limUnder_eq ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [hgF] with y hy using hy.2.symm
    refine hg.differentiableAt.congr_of_eventuallyEq ?_
    rw [eventually_nhdsWithin_iff] at hgF
    filter_upwards [hgF] with y hy
    rcases eq_or_ne y x with rfl | hne
    · simp only [hx, ite_true, h1]
    · obtain ⟨a1, a2⟩ := hy hne
      simp only [a1, ite_false, a2]
  · refine (hF.differentiableAt (hSc.isOpen_compl.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hSc.isOpen_compl.mem_nhds hx] with y hy
    exact ite_eq_right hy

/-- `2 v' Q + v Q'` has a removable singularity at `0` -/
lemma SS_removable {v Q h : ℂ → ℂ} (hv : Differentiable ℂ v) (hv0 : v 0 = 0) (hv1 : deriv v 0 = 1)
    (hh : AnalyticAt ℂ h 0)
    (hhQ : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * Q x) (h0 : h 0 = 1) (h1 : deriv h 0 =
        -deriv (deriv v) 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝[≠] (0 : ℂ), SS v Q x = g x := by
  -- `v = x w`
  obtain ⟨w, hw, hvw⟩ : ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), v x = x * w x := by
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt v 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, (hv.analyticAt
          0).analyticOrderAt_eq_zero, not_not]; exact hv0
    obtain ⟨w, hw, he⟩ := (natCast_le_analyticOrderAt (hv.analyticAt 0)).1 h2
    exact ⟨w, hw, he.mono fun x hx => by simpa using hx⟩
  have hdv : ∀ᶠ x in 𝓝 (0 : ℂ), deriv v x = w x + x * deriv w x := by
    filter_upwards [hvw.eventually_nhds, hw.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 : deriv (fun x => x * w x) x = _ := ((hasDerivAt_id' x).mul
        hx'.differentiableAt.hasDerivAt).deriv
    rw [h1, one_mul]
  have hw0 : w 0 = 1 := by have := hdv.self_of_nhds; rw [hv1] at this; simpa using this.symm
  have hddv : deriv (deriv v) 0 = 2 * deriv w 0 := by
    rw [EventuallyEq.deriv_eq hdv]
    have h1 := (hw.differentiableAt.hasDerivAt).add ((hasDerivAt_id' (0 : ℂ)).mul
        hw.deriv.differentiableAt.hasDerivAt)
    have h2 : deriv (fun x => w x + x * deriv w x) 0 = _ := h1.deriv
    rw [h2]; ring
  -- `x S = 2 h w' + w h'`
  set N : ℂ → ℂ := fun x => 2 * h x * deriv w x + w x * deriv h x
  have hN : AnalyticAt ℂ N 0 := ((analyticAt_const.mul hh).mul hw.deriv).add (hw.mul hh.deriv)
  have hN0 : N 0 = 0 := by simp only [N]; rw [h0, hw0, h1, hddv]; ring
  obtain ⟨g, hg, hNg⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), N x = x * g x := by
    have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt N 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, hN.analyticOrderAt_eq_zero,
          not_not]; exact hN0
    obtain ⟨w, hw, he⟩ := (natCast_le_analyticOrderAt hN).1 h2
    exact ⟨w, hw, he.mono fun x hx => by simpa using hx⟩
  refine ⟨g, hg, ?_⟩
  have h2 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∀ᶠ y in 𝓝 x, h y = y ^ 2 * Q y := by
    have := eventually_eventually_nhdsWithin.2 hhQ
    filter_upwards [this, self_mem_nhdsWithin] with x h1 h2
    rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds h2)] at h1
  filter_upwards [h2, hhQ, hNg.filter_mono nhdsWithin_le_nhds, hvw.filter_mono nhdsWithin_le_nhds,
      hdv.filter_mono nhdsWithin_le_nhds,
    hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with x a1 a2 a3 a4 a5 a6 a7
  have a7 : x ≠ 0 := a7
  have e1 : Q =ᶠ[𝓝 x] fun y => h y / y ^ 2 := by
    filter_upwards [a1, isOpen_compl_singleton.mem_nhds a7] with y b1 b2
    have b2 : y ≠ 0 := b2
    rw [b1]; field_simp
  have e2 : HasDerivAt (fun y => h y / y ^ 2) _ x :=
    a6.differentiableAt.hasDerivAt.div (hasDerivAt_pow 2 x) (pow_ne_zero 2 a7)
  have e3 : x * SS v Q x = x * g x := by
    rw [← a3, SS, a5, a4, e1.deriv_eq, e2.deriv, e1.self_of_nhds]
    simp only [N]
    field_simp
    push_cast; ring
  exact mul_left_cancel₀ a7 e3

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- the index of a point of `S` -/
lemma Stat.exists_index (H : Stat 𝒰 B j S η C₀) {a : ℂ} (ha : a ∈ S) : ∃ m : ℕ → ℕ, (∀ n,
    m n ≤ p n) ∧
    ToFun (𝒰 : Filter ℕ) (fun n x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x)))
        (fun x => a + η a * x) := by
  have hidx : ∃ m : ℕ → ℕ, ∀ᶠ n in 𝒰, m n < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) (m n))
      - a‖ < 1 / 2 := by
    have := H.partC.index a ha
    choose! m hm using fun n (h : ∃! m, m < p n ∧ ‖PsiI (B n) (j n) 0 (pt (B n) m) - a‖ < 1 / 2)
        => h.exists
    exact ⟨m, this.mono fun n hn => hm n hn⟩
  obtain ⟨m, hm⟩ := hidx
  have hlim : Tendsto (fun n => PsiI (B n) (j n) 0 (pt (B n) (m n))) 𝒰 (𝓝 a) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hm, H.locConv (‖a‖ + 1) (min (ε / 2) (1 / 4)) (by positivity)] with n h1 h2
    have h3 : ‖PsiI (B n) (j n) 0 (pt (B n) (m n))‖ ≤ ‖a‖ + 1 := by
      have := norm_sub_norm_le (PsiI (B n) (j n) 0 (pt (B n) (m n))) a; linarith [h1.2]
    obtain ⟨y, hy, hy'⟩ := h2.1 _ (pt_mem_marks _ _ _ _) h3
    have : y = a := by
      by_contra hne
      have h4 := H.partC.sep y hy a ha hne
      have h5 := norm_sub_le_norm_sub_add_norm_sub y (PsiI (B n) (j n) 0 (pt (B n) (m n))) a
      rw [norm_sub_rev y (PsiI (B n) (j n) 0 (pt (B n) (m n)))] at h5
      linarith [h1.2, hy'.trans (min_le_right _ _)]
    rw [this] at hy'
    rw [dist_eq_norm]; exact (hy'.trans (min_le_left _ _)).trans_lt (by linarith)
  have hG := H.partC.limit a ha m (hm.mono fun n hn => hn.1) hlim
  refine ⟨fun n => min (m n) (p n), fun n => min_le_right _ _, fun R ε hε => ?_⟩
  filter_upwards [hG R ε hε, hm] with n h1 h2
  rwa [min_eq_left h2.1.le]

lemma PartC.eta_ne (h : PartC (𝒰 : Filter ℕ) B j S η) {a : ℂ} (ha : a ∈ S) : η a ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm a ha]; exact one_ne_zero)

lemma PartC.not_mem (h : PartC (𝒰 : Filter ℕ) B j S η) {a x : ℂ} (ha : a ∈ S) (hx : x ∉ S)
    : a + η a * x ∉ S := by
  intro h1
  rw [← h.onto a ha] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have : y = x := mul_left_cancel₀ (h.eta_ne ha) (add_left_cancel hyx)
  exact hx (this ▸ hy)

/-- **The differential is invariant under the limits of partial returns.** -/
lemma Disp.invariant (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {a : ℂ} (ha : a ∈ S) {x : ℂ}
    (hx : x ∉ S) :
    Q (a + η a * x) * η a ^ 2 = Q x := by
  obtain ⟨m, hm, hG⟩ := H.exists_index ha
  have hdF : ∀ n, Differentiable ℂ fun x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n)
      0 x)) := fun n => by
    have := ((Quad.differentiable_f (c n)).iterate (m n)).comp (differentiable_Psi (B n) (j :=
        j n) 0)
    exact (this.sub_const _).div_const _
  have h1 := (D.PP_lim H (H.partC.not_mem ha hx)).comp (tendsto_id.prodMk (hG.tlu.tendsto_at
      (mem_univ x)))
  have h2 := (hG.tlu.deriv (Eventually.of_forall fun n => (hdF n).differentiableOn)
      isOpen_univ).tendsto_at (mem_univ x)
  have h3 : deriv (fun x => a + η a * x) x = η a := by
    rw [(((hasDerivAt_id' x).const_mul (η a)).const_add a).deriv, mul_one]
  rw [h3] at h2
  have h4 := (D.AA_lim H hm hx).comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
  refine tendsto_nhds_unique (h1.mul (h2.pow 2)) (h4.congr fun n => ?_)
  simp only [Function.comp_apply, id]
  have e : (f (c n))^[m n] ∘ Psi (B n) (j n) 0 =
      fun x => pt (B n) 0 + ell (B n) (j n) * PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n)
          0 x)) := funext fun x => by
    have := Psi_PsiI (B n) (H.m0 n) (H.ell_ne n) 0 ((f (c n))^[m n] (Psi (B n) (j n) 0 x))
    rw [Psi, lm_zero] at this; exact this.symm
  have e2 : deriv ((f (c n))^[m n] ∘ Psi (B n) (j n) 0) x =
      ell (B n) (j n) * deriv (fun x => PsiI (B n) (j n) 0 ((f (c n))^[m n] (Psi (B n) (j n)
          0 x))) x := by
    rw [e]; exact (((hdF n x).hasDerivAt.const_mul _).const_add _).deriv
  rw [AA, e2, PP, Psi_PsiI (B n) (H.m0 n) (H.ell_ne n)]; ring

lemma SS_equivariant (hS : IsClosed S) (hv : Differentiable ℂ v) (hQ : DifferentiableOn ℂ Q Sᶜ)
    {a e : ℂ} (he : e ≠ 0)
    (h1 : ∀ x, v (a + e * x) = e * v x) (h2 : ∀ x ∉ S, a + e * x ∉ S ∧ Q (a + e * x) * e ^ 2 =
        Q x) {x : ℂ} (hx : x ∉ S) :
    SS v Q (a + e * x) * e ^ 2 = SS v Q x := by
  have hg : HasDerivAt (fun x => a + e * x) e x :=
    by simpa using ((hasDerivAt_id' x).const_mul e).const_add a
  have a1 : deriv v (a + e * x) * e = e * deriv v x := by
    have b1 : HasDerivAt (fun y => v (a + e * y)) (deriv v (a + e * x) * e) x :=
      HasDerivAt.comp (h₂ := v) (h := fun y => a + e * y) x (hv (a + e * x)).hasDerivAt hg
    rw [show (fun y => v (a + e * y)) = fun y => e * v y from funext h1] at b1
    exact b1.unique ((hv x).hasDerivAt.const_mul e)
  have ho := hS.isOpen_compl
  have a2 : deriv Q (a + e * x) * e * e ^ 2 = deriv Q x := by
    have b1 : HasDerivAt (fun y => Q (a + e * y)) (deriv Q (a + e * x) * e) x :=
      HasDerivAt.comp (h₂ := Q) (h := fun y => a + e * y) x (hQ.differentiableAt (ho.mem_nhds (h2
          x hx).1)).hasDerivAt hg
    rw [← (b1.mul_const (e ^ 2)).deriv]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [ho.mem_nhds hx] with y hy using (h2 y hy).2
  have a1' : deriv v (a + e * x) = deriv v x := mul_right_cancel₀ he (by rw [a1, mul_comm])
  rw [SS, SS, a1', h1, ← a2, ← (h2 x hx).2]; ring

/-- `S_0`, the entire extension of `2 v' Q + v Q'` -/
lemma Disp.exists_S0 (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : ∃ s : ℂ → ℂ,
    Differentiable ℂ s ∧ ∀ x ∉ S, s x = SS v Q x := by
  have hSc := H.partC.closed
  have ho := hSc.isOpen_compl
  have hv' : Differentiable ℂ (deriv v) := (D.dv.contDiff (n := 2)).differentiable_deriv_two
  have hd : DifferentiableOn ℂ (SS v Q) Sᶜ :=
    ((hv'.differentiableOn.const_mul 2).mul D.nrm.diff).add (D.dv.differentiableOn.mul
        (D.nrm.diff.deriv ho))
  refine entire_ext hSc hd fun b hb => ?_
  obtain ⟨h, a1, a2, a3, a4⟩ := D.pole
  obtain ⟨g, hg, hgS⟩ := SS_removable D.dv (D.zero 0 H.partC.zero) (D.one 0 H.partC.zero)
      a1 a2 a3 a4
  have he := H.partC.eta_ne hb
  -- transport by `g_b`
  set k : ℂ → ℂ := fun y => (y - b) / η b
  have hk : Tendsto k (𝓝[≠] b) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt k b := by simp only [k]; fun_prop
      have h2 : k b = 0 := by simp [k]
      have := this.tendsto; rw [h2] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_ne_zero (sub_ne_zero.2 hy) he
  refine ⟨fun y => g (k y) / η b ^ 2, ?_, ?_⟩
  · have hk0 : k b = 0 := by simp [k]
    have hka : AnalyticAt ℂ k b := (analyticAt_id.sub analyticAt_const).div_const
    exact (AnalyticAt.comp (g := g) (by rwa [hk0]) hka).div_const
  · filter_upwards [hk.eventually hgS, hk.eventually H.zero_nhds] with y b1 b2
    have e : b + η b * k y = y := by simp only [k]; field_simp; ring
    have b3 := H.partC.not_mem hb b2
    have b4 := SS_equivariant hSc D.dv D.nrm.diff he (fun x => D.equivariant H hb x)
      (fun x hx => ⟨H.partC.not_mem hb hx, D.invariant H hb hx⟩) b2
    rw [e] at b3 b4
    refine ⟨b3, ?_⟩
    rw [← b1, ← b4]; field_simp

end anadata

section area
open MeasureTheory

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- passing to the limit in an integral over a compact set, with uniform bounds -/
lemma integral_le_of_lim {ι : Type*} {l : Filter ι} [l.NeBot] {K V : Set ℂ} (hK : IsCompact K)
    (hV : MeasurableSet V) (hKV : K ⊆ V)
    {E : ℂ → ℝ} {F G : ι → ℂ → ℝ} (hE : ContinuousOn E K)
    (hF : ∀ x ∈ K, Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (E x))) (hF0 : ∀ n x,
        0 ≤ F n x) {t : ℝ}
    (hG : ∀ᶠ n in l, IntegrableOn (G n) V ∧ ∫ x in V, G n x ≤ t ∧ ∀ x ∈ V, F n x ≤ G n x)
        : ∫ x in K, E x ≤ t := by
  have hEi : IntegrableOn E K := hE.integrableOn_compact hK
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set m := volume.real K
  have hm : 0 ≤ m := measureReal_nonneg
  set e := ε / (m + 1)
  have he : 0 < e := by positivity
  -- uniform convergence
  have hu : ∀ᶠ n in l, ∀ x ∈ K, E x ≤ F n x + e := by
    have h1 : {z : ι × ℂ | z.2 ∈ K → E z.2 ≤ F z.1 z.2 + e} ∈ l ×ˢ 𝓝ˢ K := by
      refine hK.mem_prod_nhdsSet_of_forall fun x hx => ?_
      have a1 := (hF x hx).eventually (lt_mem_nhds (show E x - e / 2 < E x by linarith))
      have a2 : ∀ᶠ y in 𝓝 x, y ∈ K → E y < E x + e / 2 :=
        eventually_nhdsWithin_iff.1 ((hE x hx).eventually (gt_mem_nhds (show E x < E x + e / 2 by
            linarith)))
      filter_upwards [a1, tendsto_snd.eventually a2] with z b1 b2 b3
      linarith [b2 b3]
    obtain ⟨pa, a1, pb, a2, a12⟩ := eventually_prod_iff.1 h1
    filter_upwards [a1] with n hn x hx
    exact a12 hn (a2.self_of_nhdsSet x hx) hx
  obtain ⟨n, h1, g1, g2, g3⟩ := (hu.and hG).exists
  have hc : IntegrableOn (fun _ : ℂ => e) K := integrableOn_const hK.measure_lt_top.ne
  calc ∫ x in K, E x ≤ ∫ x in K, (G n x + e) :=
        setIntegral_mono_on hEi ((g1.mono_set hKV).add hc) hK.measurableSet fun x hx => (h1 x
            hx).trans (by gcongr; exact g3 x (hKV hx))
    _ = (∫ x in K, G n x) + m * e := by
        rw [integral_add (g1.mono_set hKV) hc, setIntegral_const, smul_eq_mul]
    _ ≤ t + ε := by
        refine _root_.add_le_add ?_ ?_
        · refine le_trans (setIntegral_mono_set g1 ?_ (Eventually.of_forall hKV)) g2
          exact (ae_restrict_iff' hV).2 (Eventually.of_forall fun x hx => (hF0 n x).trans (g3 x hx))
        · simp only [e]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- (A.22) on a compact set without poles and zeros -/
lemma Disp.area_compact (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {θ : ℂ}
    (hθ : Tendsto (fun n => ((B n).mult - 1) / ‖(B n).mult - 1‖) 𝒰 (𝓝 θ)) {K : Set ℂ} {r d : ℝ}
        (hr : 0 ≤ r) (hd : 0 < d) (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r) (hKS : ∀ x ∈ K, d < infDist x S ∧ Q x ≠ 0) (hc : ContinuousOn (fun x =>
        Ed θ (SS v Q x) (Q x)) K) :
    ∫ x in K, Ed θ (SS v Q x) (Q x) ≤ cnt S r * (2 * π) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  set V : Set ℂ := ball 0 r ∩ {x | d < infDist x S}
  have hV : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const (continuous_infDist_pt S))
  have hm := H.mass_dfc hV hr hd (inter_subset_left.trans ball_subset_closedBall)
      fun x hx s hs => by
    rw [← dist_eq_norm]; exact hx.2.le.trans (infDist_le_dist_of_mem hs)
  choose! G hG using fun n (h : ∃ G : ℂ → ℝ, IntegrableOn G V ∧
    ∫ x in V, G x ≤ cnt S r * (2 * π * ‖(B n).mult - 1‖) ∧ ∀ x ∈ V, dfc (B n) (j n) x ≤ G x) => h
  refine integral_le_of_lim (l := (𝒰 : Filter ℕ)) hK hV.measurableSet (fun x hx => ⟨hKr hx,
      (hKS x hx).1⟩)
    (F := fun n x => dfc (B n) (j n) x / (‖(B n).mult - 1‖ * 1)) (G := fun n x => G n x / (‖(B
        n).mult - 1‖ * 1)) hc (fun x hx => ?_)
    (fun n x => div_nonneg (dfc_nonneg _ _ _) (by positivity)) ?_
  · refine defect_tendsto H D.nrm H.delta hδ0 D.dv D.conv hθ (fun h => ?_) (hKS x hx).2
    have := (hKS x hx).1
    rw [infDist_zero_of_mem h] at this; linarith
  · filter_upwards [hm] with n hn
    obtain ⟨g1, g2, g3⟩ := hG n hn
    have hpos : 0 < ‖(B n).mult - 1‖ := norm_pos_iff.2 (hδ0 n)
    refine ⟨g1.div_const _, ?_, fun x hx => by gcongr; exact g3 x hx⟩
    rw [integral_div, mul_one, div_le_iff₀ hpos]
    refine g2.trans (le_of_eq (by ring))

/-- **(A.22)** -/
theorem Disp.area (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ s : ℂ → ℂ,
    Differentiable ℂ s →
    (∀ x ∉ S, s x = SS v Q x) → ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x))
        (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s x) (Q x) ≤ cnt S r * (2 * π) := by
  have hδ0 : ∀ n, (B n).mult - 1 ≠ 0 := fun n => sub_ne_zero.2 (H.m1 n)
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto (fun n => ((B n).mult - 1) / ‖(B n).mult - 1‖)
      𝒰 (𝓝 θ) := by
    obtain ⟨θ, h1, h2⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map fun n => ((B
        n).mult - 1) / ‖(B n).mult - 1‖) (by
      rw [Filter.le_principal_iff]
      refine Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun n => ?_
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self
          (norm_ne_zero_iff.2 (hδ0 n))])
    exact ⟨θ, by simpa using h1, h2⟩
  refine ⟨θ, hθ1, fun s hs hsS r hr => ?_⟩
  have ho := H.partC.closed.isOpen_compl
  set Z : Set ℂ := S ∪ {x | x ∉ S ∧ Q x = 0}
  have hZc : Z.Countable := D.nrm.countable H
  have hZo : IsOpen Zᶜ := by
    have : Zᶜ = Sᶜ ∩ Q ⁻¹' {0}ᶜ := by
      ext x; simp only [Z, mem_compl_iff, mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage,
          mem_singleton_iff]; tauto
    rw [this]; exact D.nrm.diff.continuousOn.isOpen_inter_preimage ho isOpen_compl_singleton
  have hZcl : IsClosed Z := isOpen_compl_iff.1 hZo
  have hZne : Z.Nonempty := ⟨0, Or.inl H.partC.zero⟩
  set E : ℂ → ℝ := fun x => Ed θ (s x) (Q x)
  have hEc : ContinuousOn E Zᶜ := by
    have hQc : ContinuousOn Q Zᶜ := D.nrm.diff.continuousOn.mono fun x hx h => hx (Or.inl h)
    have hsc := hs.continuous.continuousOn (s := Zᶜ)
    refine hsc.norm.sub (ContinuousOn.div ?_ hQc.norm fun x hx h => hx (Or.inr ⟨fun h => hx
        (Or.inl h), norm_eq_zero.1 h⟩))
    exact Complex.continuous_re.comp_continuousOn ((continuousOn_const.mul hsc).mul
        (Complex.continuous_conj.comp_continuousOn hQc))
  have hZ0 : volume Z = 0 := hZc.measure_zero _
  have hae : (ball 0 r ∩ Zᶜ : Set ℂ) =ᵐ[volume] ball 0 r := by
    rw [← sdiff_eq]; exact sdiff_null_ae_eq_self hZ0
  have hint : IntegrableOn E (ball 0 r ∩ Zᶜ) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
        hs.continuous.continuousOn
    refine Integrable.mono' (g := fun _ => 2 * M) (integrableOn_const ((measure_mono
        inter_subset_left).trans_lt measure_ball_lt_top).ne)
      ((hEc.mono inter_subset_right).aestronglyMeasurable (isOpen_ball.inter hZo).measurableSet)
      ((ae_restrict_iff' (isOpen_ball.inter hZo).measurableSet).2 (Eventually.of_forall fun x hx
          => ?_))
    have h1 := hM x (ball_subset_closedBall hx.1)
    have h2 := Ed_nonneg hθ1 (s x) (Q x)
    have h3 : |(θ * s x * conj (Q x)).re / ‖Q x‖| ≤ ‖s x‖ := by
      rw [abs_div, abs_norm]
      refine div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, hθ1, one_mul, RCLike.norm_conj]
    rw [Real.norm_of_nonneg h2, Ed]
    have := neg_abs_le ((θ * s x * conj (Q x)).re / ‖Q x‖); linarith
  refine ⟨hint.congr_set_ae hae.symm, ?_⟩
  rw [← setIntegral_congr_set hae]
  -- exhaustion
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have hemono : Antitone e := fun a b h => by simp only [e]; gcongr
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set K : ℕ → Set ℂ := fun n => closedBall 0 (r - e n) ∩ {x | e n ≤ infDist x Z}
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt Z))
  have hKm : Monotone K := fun a b h x hx =>
    ⟨closedBall_subset_closedBall (by linarith [hemono h]) hx.1, (hemono h).trans hx.2⟩
  have hKZ : ∀ n, ∀ x ∈ K n, x ∈ ball 0 r ∩ Zᶜ := fun n x hx => by
    refine ⟨closedBall_subset_ball (by linarith [he n]) hx.1, fun h => ?_⟩
    have := hx.2
    simp only [mem_ofPred_eq] at this
    rw [infDist_zero_of_mem h] at this; linarith [he n]
  have hKu : ⋃ n, K n = ball 0 r ∩ Zᶜ := by
    refine Subset.antisymm (iUnion_subset fun n x hx => hKZ n x hx) fun x hx => mem_iUnion.2 ?_
    have h1 : 0 < infDist x Z := (hZcl.notMem_iff_infDist_pos hZne).1 hx.2
    have h2 : ‖x‖ < r := by simpa using hx.1
    obtain ⟨n, h3, h4⟩ := ((hel.eventually (gt_mem_nhds h1)).and (hel.eventually (gt_mem_nhds
        (sub_pos.2 h2)))).exists
    exact ⟨n, mem_closedBall_zero_iff.2 (by linarith), h3.le⟩
  have hlim := tendsto_setIntegral_of_monotone (f := E) (μ := volume) (fun n => (hKc
      n).measurableSet) hKm (by rw [hKu]; exact hint)
  rw [hKu] at hlim
  refine le_of_tendsto' hlim fun n => ?_
  have heq : ∀ x ∈ K n, E x = Ed θ (SS v Q x) (Q x) := fun x hx => by
    simp only [E]; rw [hsS x fun h => (hKZ n x hx).2 (Or.inl h)]
  rw [setIntegral_congr_fun (hKc n).measurableSet heq]
  refine D.area_compact H hθ hr (half_pos (he n)) (hKc n) (fun x hx => (hKZ n x hx).1)
      (fun x hx => ⟨?_, fun h => ?_⟩)
    (ContinuousOn.congr (hEc.mono fun x hx => (hKZ n x hx).2) fun x hx => (heq x hx).symm)
  · have h1 : infDist x Z ≤ infDist x S := infDist_le_infDist_of_subset subset_union_left ⟨0,
      H.partC.zero⟩
    have h2 : e n ≤ infDist x Z := hx.2
    linarith [he n]
  · exact (hKZ n x hx).2 (Or.inr ⟨fun h => (hKZ n x hx).2 (Or.inl h), h⟩)

end area

open Bornology

section finite
open MeasureTheory

lemma Ed_eq (θ s q : ℂ) : Ed θ s q = ‖s‖ - (θ * s * (conj q / ‖q‖)).re := by
  rw [Ed, ← mul_div_assoc, Complex.div_ofReal_re]

/-- the circle averages of `s x^{-m}` do not depend on the radius, and vanish for `m < 0` -/
lemma average_const {s : ℂ → ℂ} (hs : Differentiable ℂ s) (m : ℤ) :
    ∃ γ : ℂ,
      (m < 0 → γ = 0) ∧
        ∀ t : ℝ, 0 < t → Real.circleAverage (fun x => s x * x ^ (-m)) 0 t = γ :=
  by
  have hd : ∀ x : ℂ, x ≠ 0 → DifferentiableAt ℂ (fun x => s x * x ^ (-m)) x := fun x hx =>
    (hs x).mul (differentiableAt_zpow.2 (Or.inl hx))
  have h1 :
    ∀ r R : ℝ,
      0 < r →
        r ≤ R →
          Real.circleAverage (fun x => s x * x ^ (-m)) 0 R =
            Real.circleAverage (fun x => s x * x ^ (-m)) 0 r :=
    by
    intro r R hr hrR
    rw [Real.circleAverage_eq_circleIntegral (hr.trans_le hrR).ne',
      Real.circleAverage_eq_circleIntegral hr.ne']
    have h :=
      circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable (c :=
        0) (f := fun x => s x * x ^ (-m)) hr hrR countable_empty
        (fun z hz =>
          (hd z fun h0 =>
              hz.2 (by rw [h0]; exact mem_ball_self hr)).continuousAt.continuousWithinAt)
        (fun z hz => hd z fun h0 => hz.1.2 (by rw [h0]; exact mem_closedBall_self hr.le))
    rw [h]
  refine ⟨Real.circleAverage (fun x => s x * x ^ (-m)) 0 1, fun hm => ?_, fun t ht => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -m = ((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    rw [hk]; simp only [zpow_natCast]
    have : DiffContOnCl ℂ (fun x => s x * x ^ (k + 1)) (ball 0 |1|) :=
      (hs.mul (differentiable_id.pow _)).diffContOnCl
    rw [this.circleAverage]; simp
  · rcases le_total 1 t with h | h
    · exact h1 1 t one_pos h
    · exact (h1 t 1 ht h).symm

/-- **The estimate of the means of `|S|` at infinity**, integrated over an annulus. -/
lemma end_bound {s Q : ℂ → ℂ} (hs : Differentiable ℂ s) {m : ℤ} {c : ℂ} (hc : c ≠ 0)
    (hQ : Tendsto (fun x => Q x / x ^ m) (cobounded ℂ) (𝓝 c)) {θ : ℂ} (hθ : ‖θ‖ = 1) {C : ℝ}
    (hE : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r) ∧ ∫ x in ball 0 r,
        Ed θ (s x) (Q x) ≤ C) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 0 < ρ₀ ∧ ∀ z : ℂ, ρ₀ ≤ ‖z‖ → ‖s z‖ ≤ K * (1 / ‖z‖ ^ 2 + if m < 0 then 0
        else ‖z‖ ^ m) := by
  obtain ⟨γ, hγ0, hγ⟩ := average_const hs m
  set c' : ℂ := conj c / ‖c‖
  have hc'1 : ‖c'‖ = 1 := by simp only [c']; rw [norm_div, RCLike.norm_conj, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 hc)]
  -- the phase
  have hph : ∀ᶠ x in cobounded ℂ, 1 / 2 * ‖s x‖ ≤ Ed θ (s x) (Q x) + (θ * c' * ((‖x‖ ^ m : ℝ)
      * (s x * x ^ (-m)))).re := by
    have h1 : Tendsto (fun x => conj (Q x / x ^ m) / ‖Q x / x ^ m‖) (cobounded ℂ) (𝓝 c') :=
      ((Complex.continuous_conj.tendsto _).comp hQ).div ((Complex.continuous_ofReal.tendsto
          _).comp hQ.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    filter_upwards [Metric.tendsto_nhds.1 h1 (1 / 2) (by norm_num), hQ.eventually_ne hc,
        eventually_ne_cobounded (0 : ℂ)] with x a1 a2 a3
    have a4 : x ^ m ≠ 0 := zpow_ne_zero m a3
    have a5 : Q x ≠ 0 := fun h => a2 (by rw [h, zero_div])
    set y := Q x / x ^ m
    have hQy : Q x = y * x ^ m := by simp only [y]; field_simp
    have hnm : ‖x ^ m‖ = ‖x‖ ^ m := norm_zpow x m
    have hnp : 0 < ‖x‖ ^ m := zpow_pos (norm_pos_iff.2 a3) m
    have e1 : conj (Q x) / ‖Q x‖ = conj y / ‖y‖ * ((‖x‖ ^ m : ℝ) * x ^ (-m)) := by
      have e2 : conj (x ^ m) * x ^ m = ((‖x‖ ^ m : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnm]; push_cast; ring
      rw [hQy, map_mul, norm_mul, hnm, zpow_neg]
      have h3 : ((‖x‖ ^ m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnp.ne'
      have h4 : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 a2)
      rw [Complex.ofReal_mul]
      field_simp
      linear_combination (conj y) * e2
    rw [Ed_eq, e1]
    rw [dist_eq_norm] at a1
    have e3 : ‖((‖x‖ ^ m : ℝ) : ℂ) * x ^ (-m)‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnp.le, zpow_neg, norm_inv, hnm,
          mul_inv_cancel₀ hnp.ne']
    have e4 : (θ * s x * (conj y / ‖y‖ * ((‖x‖ ^ m : ℝ) * x ^ (-m)))).re - (θ * c' * ((‖x‖ ^ m :
        ℝ) * (s x * x ^ (-m)))).re ≤ 1 / 2 * ‖s x‖ := by
      rw [← Complex.sub_re]
      have : θ * s x * (conj y / ‖y‖ * ((‖x‖ ^ m : ℝ) * x ^ (-m))) - θ * c' * ((‖x‖ ^ m : ℝ)
          * (s x * x ^ (-m))) =
          θ * s x * (conj y / ‖y‖ - c') * ((‖x‖ ^ m : ℝ) * x ^ (-m)) := by ring
      rw [this]
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, e3, hθ, one_mul, mul_one, mul_comm]
      gcongr
    linarith
  obtain ⟨ρ₁, -, hρ₁⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 hph
  set ρ₀ := 2 * max ρ₁ 1
  have hρ₀ : 0 < ρ₀ := by have := le_max_right ρ₁ 1; positivity
  have hC : 0 ≤ C := by
    have := (hE 0 le_rfl).2; rw [ball_zero, setIntegral_empty] at this; exact this
  set Km : ℝ := (1 / 2 : ℝ) ^ m + (3 / 2 : ℝ) ^ m
  have hKm : 0 < Km := by positivity
  refine ⟨8 * C + 24 * Km * ‖γ‖, ρ₀, by positivity, hρ₀, fun z hz => ?_⟩
  set ρ := ‖z‖
  have hρ : 0 < ρ := hρ₀.trans_le hz
  have hρ1 : max ρ₁ 1 ≤ ρ / 2 := by linarith
  set A : Set ℂ := {x | ρ / 2 < ‖x - 0‖ ∧ ‖x - 0‖ < 3 / 2 * ρ}
  have hcn : Continuous fun z : ℂ => ‖z - 0‖ := by fun_prop
  have hAo : IsOpen A := (isOpen_lt continuous_const hcn).inter (isOpen_lt hcn continuous_const)
  have hAb : A ⊆ ball 0 (3 / 2 * ρ) := fun x hx => by rw [mem_ball_zero_iff, ← sub_zero x]; exact
      hx.2
  have hAc : closure A ⊆ closedBall 0 (3 / 2 * ρ) := closure_minimal (hAb.trans
      ball_subset_closedBall) isClosed_closedBall
  have hsA : IntegrableOn s A := (hs.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set
    (hAb.trans ball_subset_closedBall)
  set F : ℂ → ℂ := fun x => ((‖x‖ ^ m : ℝ) : ℂ) * (s x * x ^ (-m))
  have hFc : ContinuousOn F {x | ρ / 2 ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * ρ} := by
    have hne : ∀ x ∈ {x : ℂ | ρ / 2 ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * ρ}, x ≠ 0 := by
      rintro x hx rfl
      have := hx.1
      rw [sub_zero, norm_zero] at this; linarith
    refine ContinuousOn.mul ?_ (hs.continuous.continuousOn.mul (continuousOn_id.zpow₀ _ fun x hx
        => Or.inl (hne x hx)))
    exact Complex.continuous_ofReal.comp_continuousOn (continuous_norm.continuousOn.zpow₀ _ fun x
        hx => Or.inl (norm_ne_zero_iff.2 (hne x hx)))
  have hcomp : IsCompact {x : ℂ | ρ / 2 ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * ρ} :=
    (isCompact_closedBall (0 : ℂ) (3 / 2 * ρ)).of_isClosed_subset ((isClosed_le continuous_const
        hcn).inter (isClosed_le hcn continuous_const))
      fun x hx => by rw [mem_closedBall_zero_iff, ← sub_zero x]; exact hx.2
  have hFi : IntegrableOn F A := (hFc.integrableOn_compact hcomp).mono_set fun x hx => ⟨hx.1.le,
      hx.2.le⟩
  -- the main term
  have hF : ‖∫ x in A, F x‖ ≤ 3 * π * ρ ^ 2 * (Km * ρ ^ m) * ‖γ‖ := by
    rw [integral_annulus (by positivity) hFc]
    have hav : ∀ t ∈ Ioo (ρ / 2) (3 / 2 * ρ), Real.circleAverage F 0 t = ((t ^ m : ℝ) : ℂ) * γ :=
        fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have : EqOn F (fun x => ((t ^ m : ℝ) : ℂ) • (s x * x ^ (-m))) (sphere 0 |t|) := fun x hx => by
        have : ‖x‖ = t := by rw [mem_sphere_zero_iff_norm] at hx; rw [hx, abs_of_pos ht0]
        simp only [F, this, smul_eq_mul]
      rw [Real.circleAverage_congr_sphere this, Real.circleAverage_fun_smul, hγ t ht0, smul_eq_mul]
    have hbd : ∀ t ∈ Ioo (ρ / 2) (3 / 2 * ρ), ‖(2 * π * t) • Real.circleAverage F 0 t‖ ≤ 3 * π * ρ
        * (Km * ρ ^ m) * ‖γ‖ := fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [hav t ht, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * π * t), norm_mul,
          Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ t ^ m), ← mul_assoc]
      have h1 : t ^ m ≤ Km * ρ ^ m := by
        rw [show t = t / ρ * ρ by field_simp, mul_zpow]
        have h2 : 1 / 2 ≤ t / ρ := by rw [le_div_iff₀ hρ]; linarith [ht.1]
        have h3 : t / ρ ≤ 3 / 2 := by rw [div_le_iff₀ hρ]; linarith [ht.2]
        have h4 : (t / ρ) ^ m ≤ Km := by
          have p1 : (0 : ℝ) < (1 / 2) ^ m := by positivity
          have p2 : (0 : ℝ) < (3 / 2) ^ m := by positivity
          rcases le_total 0 m with hm | hm
          · have := zpow_le_zpow_left₀ hm (by positivity) h3; simp only [Km]; linarith
          · have p3 : (t / ρ) ^ m = (1 / 2) ^ m * (2 * (t / ρ)) ^ m :=
              by rw [← mul_zpow]; congr 1; ring
            have p4 := zpow_le_one_of_nonpos₀ (by linarith : 1 ≤ 2 * (t / ρ)) hm
            have p5 : (1 / 2 : ℝ) ^ m * (2 * (t / ρ)) ^ m ≤ (1 / 2) ^ m := mul_le_of_le_one_right
                p1.le p4
            rw [p3]; simp only [Km]; linarith
        gcongr
      have h2 : 2 * π * t ≤ 3 * π * ρ := by nlinarith [Real.pi_pos, ht.2]
      gcongr
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top hbd).trans (le_of_eq ?_)
    rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
  have hEb := hE (3 / 2 * ρ) (by positivity)
  have hEA : ∫ x in A, Ed θ (s x) (Q x) ≤ C := by
    refine le_trans (setIntegral_mono_set hEb.1 ?_ (Eventually.of_forall hAb)) hEb.2
    exact Eventually.of_forall fun x => Ed_nonneg hθ _ _
  have hEAi : IntegrableOn (fun x => Ed θ (s x) (Q x)) A := hEb.1.mono_set hAb
  have h1 : 1 / 2 * ∫ x in A, ‖s x‖ ≤ C + 3 * π * ρ ^ 2 * (Km * ρ ^ m) * ‖γ‖ := by
    have hri : IntegrableOn (fun x => (θ * c' * F x).re) A := (hFi.const_mul (θ * c')).re
    calc 1 / 2 * ∫ x in A, ‖s x‖ = ∫ x in A, 1 / 2 * ‖s x‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ x in A, (Ed θ (s x) (Q x) + (θ * c' * F x).re) := by
          refine setIntegral_mono_on (hsA.norm.const_mul _) (hEAi.add hri) hAo.measurableSet fun x
              hx => hρ₁ ?_
          have h2 : ρ / 2 < ‖x - 0‖ := hx.1
          rw [sub_zero] at h2
          exact ((le_max_left _ _).trans hρ1).trans h2.le
      _ = (∫ x in A, Ed θ (s x) (Q x)) + ∫ x in A, (θ * c' * F x).re := integral_add hEAi hri
      _ ≤ _ := by
          refine _root_.add_le_add hEA ?_
          have h3 : ∫ x in A, (θ * c' * F x).re = (∫ x in A, θ * c' * F x).re := integral_re
              (hFi.const_mul (θ * c'))
          rw [h3, integral_const_mul]
          refine (re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, hθ, hc'1, one_mul, one_mul]; exact hF
  have hball : ball z (ρ / 2) ⊆ A := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have h2 := norm_sub_norm_le x z
    have h3 := norm_sub_norm_le z x
    rw [norm_sub_rev z x] at h3
    change ρ / 2 < ‖x - 0‖ ∧ ‖x - 0‖ < 3 / 2 * ρ
    rw [sub_zero]; constructor <;> linarith
  have h2 : π * (ρ / 2) ^ 2 * ‖s z‖ ≤ ∫ x in A, ‖s x‖ := by
    have h3 := area_mean (g := s) (x := z) (r := ρ / 2) (R := ρ) (by positivity) (by linarith)
        hs.differentiableOn
    calc π * (ρ / 2) ^ 2 * ‖s z‖ = ‖∫ x in ball z (ρ / 2), s x‖ := by
          rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ x in ball z (ρ / 2), ‖s x‖ := norm_integral_le_integral_norm _
      _ ≤ _ := setIntegral_mono_set hsA.norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall hball)
  have hpi := Real.pi_gt_three
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρm : 0 < ρ ^ m := by positivity
  have h3 : ‖s z‖ ≤ 8 * C * (1 / ρ ^ 2) + 24 * Km * ‖γ‖ * ρ ^ m := by
    have h4 : π * ρ ^ 2 * ‖s z‖ ≤ π * ρ ^ 2 * (8 * C * (1 / ρ ^ 2) + 24 * Km * ‖γ‖ * ρ ^ m) := by
      have e : π * ρ ^ 2 * (8 * C * (1 / ρ ^ 2) + 24 * Km * ‖γ‖ * ρ ^ m) = 8 * (π * C)
          + 8 * (3 * π * ρ ^ 2 * (Km * ρ ^ m) * ‖γ‖) := by
        field_simp; ring
      rw [e]
      nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  refine h3.trans ?_
  split_ifs with hm
  · rw [hγ0 hm]; simp
  · have p1 : 0 ≤ 8 * C * ρ ^ m := by positivity
    have p2 : 0 ≤ 24 * Km * ‖γ‖ * (1 / ρ ^ 2) := by positivity
    linarith

end finite

section finite2

lemma removable_bdd {F : ℂ → ℂ} {b : ℂ} {r C : ℝ} (hr : 0 < r) (hF : DifferentiableOn ℂ F (ball b
    r \ {b}))
    (hb : ∀ x ∈ ball b r \ {b}, ‖F x‖ ≤ C) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g b ∧ ∀ᶠ x in 𝓝[≠] b, F x =
        g x := by
  have hn : ball b r ∈ 𝓝 b := ball_mem_nhds b hr
  have h := Complex.differentiableOn_update_limUnder_of_bddAbove hn hF ⟨C,
      by rintro _ ⟨x, hx, rfl⟩; exact hb x hx⟩
  refine ⟨_, h.analyticAt hn, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.update_of_ne hx]

/-- the order at infinity -/
lemma end_order {Q : ℂ → ℂ} {R K : ℝ} (hR : 0 ≤ R) (hQ : DifferentiableOn ℂ Q {x | R < ‖x‖})
    (hg : ∀ x : ℂ, R < ‖x‖ → ‖Q x‖ ≤ K * (1 + ‖x‖) ^ 4) (hne : ¬ ∀ᶠ x in cobounded ℂ, Q x = 0) :
    ∃ (m : ℤ) (c : ℂ), c ≠ 0 ∧ Tendsto (fun x => Q x / x ^ m) (cobounded ℂ) (𝓝 c) := by
  set r := 1 / (R + 1)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by simp only [r]; rw [div_le_one (by positivity)]; linarith
  have hK : 0 ≤ K := by
    have := hg ((R + 1 : ℝ) : ℂ) (by rw [Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this) (by positivity)
  have hinv : ∀ y ∈ ball (0 : ℂ) r \ {0}, R < ‖y⁻¹‖ := fun y hy => by
    have h1 : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have h2 : ‖y‖ < r := by simpa using hy.1
    rw [norm_inv]
    have h3 : r⁻¹ < ‖y‖⁻¹ := (inv_lt_inv₀ hr h1).2 h2
    have h4 : r⁻¹ = R + 1 := by simp only [r]; rw [one_div, inv_inv]
    linarith
  have ho : IsOpen {x : ℂ | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨g, hg1, hgF⟩ := removable_bdd (F := fun y => y ^ 4 * Q y⁻¹) (b := 0) (C := 16 * K)
      hr (fun y hy => by
      have h1 : DifferentiableAt ℂ Q y⁻¹ := hQ.differentiableAt (ho.mem_nhds (hinv y hy))
      have h2 : DifferentiableAt ℂ (fun y : ℂ => Q y⁻¹) y := DifferentiableAt.comp y h1
          (differentiableAt_inv hy.2)
      exact ((differentiableAt_pow 4).mul h2).differentiableWithinAt) fun y hy => by
    have h1 : 0 < ‖y‖ := norm_pos_iff.2 hy.2
    have h2 : ‖y‖ < r := by simpa using hy.1
    rw [norm_mul, norm_pow]
    calc ‖y‖ ^ 4 * ‖Q y⁻¹‖ ≤ ‖y‖ ^ 4 * (K * (1 + ‖y⁻¹‖) ^ 4) := by gcongr; exact hg _ (hinv y hy)
      _ = K * (‖y‖ + 1) ^ 4 := by rw [norm_inv]; field_simp
      _ ≤ K * 2 ^ 4 := by gcongr; linarith
      _ = 16 * K := by ring
  have hinvT : Tendsto (fun x : ℂ => x⁻¹) (cobounded ℂ) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv₀_cobounded, (eventually_ne_cobounded (0 : ℂ)).mono fun x hx => inv_ne_zero hx⟩
  have hgF' := hinvT.eventually hgF
  have hgne : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), g y = 0 := fun h => hne <| by
    filter_upwards [hgF', hinvT.eventually (h.filter_mono nhdsWithin_le_nhds),
        eventually_ne_cobounded (0 : ℂ)] with x h1 h2 h3
    rw [h2, inv_inv] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 4 (inv_ne_zero h3))
  obtain ⟨k, u, hu, hu0, he⟩ := hg1.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hgne
  refine ⟨4 - k, u 0, hu0, ?_⟩
  refine ((hu.continuousAt.tendsto.comp (hinvT.mono_right nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [hgF', hinvT.eventually (he.filter_mono nhdsWithin_le_nhds),
      eventually_ne_cobounded (0 : ℂ)] with x h1 h2 h3
  rw [h2, inv_inv, sub_zero, smul_eq_mul] at h1
  have h4 : Q x = x ^ 4 * ((x⁻¹) ^ k * u x⁻¹) := by rw [← h1]; field_simp
  simp only [Function.comp_apply]
  rw [h4, zpow_sub₀ h3, zpow_natCast]
  rw [show ((4 : ℤ)) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, inv_pow]
  generalize u x⁻¹ = w
  field_simp

/-- an entire function of linear growth is affine -/
lemma affine_of_growth {v : ℂ → ℂ} (hv : Differentiable ℂ v) {C : ℝ} (h : ∀ x, ‖v x‖ ≤ C * (1 +
    ‖x‖)) :
    ∃ a b : ℂ, ∀ x, v x = a + b * x := by
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (h 0); simpa using this
  have hv' : Differentiable ℂ (deriv v) := (hv.contDiff (n := 2)).differentiable_deriv_two
  have hb : ∀ x, ‖deriv v x‖ ≤ 2 * C := fun x => by
    have hR : 0 < 1 + ‖x‖ := by positivity
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (f := v) (C := C * (2 * (1 +
        ‖x‖))) hR hv.diffContOnCl fun z hz => by
      refine (h z).trans ?_
      rw [mem_sphere, dist_eq_norm] at hz
      have := norm_sub_norm_le z x
      gcongr; linarith
    refine this.trans (le_of_eq ?_); field_simp
  have hc : ∀ x, deriv v x = deriv v 0 := fun x => hv'.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨2 * C, by rintro _ ⟨x, rfl⟩; exact hb x⟩) x 0
  refine ⟨v 0, deriv v 0, fun x => ?_⟩
  have hd : ∀ x, HasDerivAt (fun x => v x - deriv v 0 * x) 0 x := fun x => by
    have := (hv x).hasDerivAt.fun_sub ((hasDerivAt_id' x).const_mul (deriv v 0))
    rwa [hc x, mul_one, sub_self] at this
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this

/-- integration along a ray -/
lemma ray {F F' : ℂ → ℂ} {e : ℂ} (he : ‖e‖ = 1) {ρ₁ ρ M : ℝ} (h : ρ₁ ≤ ρ)
    (hd : ∀ t ∈ Icc ρ₁ ρ, HasDerivAt F (F' (t * e)) (t * e)) (hb : ∀ t ∈ Icc ρ₁ ρ,
        ‖F' (t * e)‖ ≤ M) :
    ‖F (ρ * e)‖ ≤ ‖F (ρ₁ * e)‖ + M * (ρ - ρ₁) := by
  have hd' : ∀ t ∈ Icc ρ₁ ρ, HasDerivWithinAt (fun t : ℝ => F (t * e)) (e * F' (t * e)) (Icc ρ₁ ρ)
      t := fun t ht => by
    have a3 : HasDerivAt (fun t : ℝ => (t : ℂ) * e) e t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const e
    exact (HasDerivAt.scomp (h := fun t : ℝ => (t : ℂ) * e) t (hd t ht) a3).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (C := M) hd' (fun t ht => by
    rw [norm_mul, he, one_mul]; exact hb t (Ico_subset_Icc_self ht)) ρ (right_mem_Icc.2 h)
  have := norm_sub_norm_le (F (ρ * e)) (F (ρ₁ * e)); linarith

/-- the derivative of `v² Q` -/
lemma hasDerivAt_sq {v Q s : ℂ → ℂ} {x : ℂ} (hv : DifferentiableAt ℂ v x) (hQ : DifferentiableAt ℂ
    Q x) (hs : s x = SS v Q x) :
    HasDerivAt (fun x => v x ^ 2 * Q x) (v x * s x) x := by
  have a2 := (hv.hasDerivAt.fun_pow 2).fun_mul hQ.hasDerivAt
  convert a2 using 1
  rw [hs, SS]; push_cast; ring

/-- the bound on one circle -/
lemma v_growth_aux {v Q s : ℂ → ℂ} (hv : Differentiable ℂ v) {ρ₁ ρ K a C4 : ℝ} {m : ℕ}
    (ha : 0 < a) (hK : 0 ≤ K) (hC4 : 0 ≤ C4)
    (hρ1 : 1 ≤ ρ₁) (hρ : ρ₁ ≤ ρ) (hQ : ∀ x : ℂ, ρ₁ ≤ ‖x‖ → DifferentiableAt ℂ Q x) (hSS : ∀ x : ℂ,
        ρ₁ ≤ ‖x‖ → s x = SS v Q x)
    (hlow : ∀ x : ℂ, ρ₁ ≤ ‖x‖ → a * ‖x‖ ^ m ≤ ‖Q x‖) (hs : ∀ x : ℂ, ρ₁ ≤ ‖x‖ → ‖s x‖ ≤ K * ‖x‖ ^ m)
    (h4 : ∀ x ∈ sphere (0 : ℂ) ρ₁, ‖v x ^ 2 * Q x‖ ≤ C4) {y : ℂ} (hy : ‖y‖ = ρ) : ‖v y‖ ≤ 1 + (C4
        + K * ρ) / a := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨x, hx, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm (f := v) (isBounded_ball (x :=
      (0 : ℂ)) (r := ρ))
    ⟨0, mem_ball_self hρ0⟩ hv.diffContOnCl
  rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hx
  rw [closure_ball _ hρ0.ne'] at hmax
  have hVm : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖v z‖ ≤ ‖v x‖ := fun z hz => hmax (mem_closedBall_zero_iff.2 hz)
  refine (hVm y hy.le).trans ?_
  generalize hVe : ‖v x‖ = V at hVm
  have hq : 0 ≤ (C4 + K * ρ) / a := by positivity
  rcases le_total V 1 with hV1 | hV1
  · linarith
  obtain ⟨e, he, hxe⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ (ρ : ℂ) * e = x := by
    have : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
    refine ⟨x / ρ, ?_, by field_simp⟩
    rw [norm_div, hx, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_self hρ0.ne']
  have hte : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * e‖ = t := fun t ht => by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg ht]
  have c1 := h4 (ρ₁ * e) (by rw [mem_sphere_zero_iff_norm, hte _ (by positivity)])
  have hmv := ray (F := fun x => v x ^ 2 * Q x) (F' := fun x => v x * s x) (M := V * (K * ρ ^ m))
      he hρ (fun t ht => by
      have a0 : ρ₁ ≤ ‖(t : ℂ) * e‖ := by rw [hte t (by linarith [ht.1])]; exact ht.1
      exact hasDerivAt_sq (hv _) (hQ _ a0) (hSS _ a0)) (fun t ht => by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have b1 := hVm (t * e) (by rw [hte t ht0]; exact ht.2)
    have b2 := hs (t * e) (by rw [hte t ht0]; exact ht.1)
    rw [hte t ht0] at b2
    have b3 : K * t ^ m ≤ K * ρ ^ m := by gcongr; exact ht.2
    rw [norm_mul]
    exact mul_le_mul b1 (b2.trans b3) (norm_nonneg _) (by positivity))
  simp only [hxe] at hmv
  have c3 := hlow x (by rw [hx]; exact hρ)
  rw [hx] at c3
  have hρm : 1 ≤ ρ ^ m := one_le_pow₀ (by linarith)
  have c4 : V ^ 2 * (a * ρ ^ m) ≤ C4 * V * ρ ^ m + V * (K * ρ ^ m) * ρ := by
    have c5 : V ^ 2 * (a * ρ ^ m) ≤ ‖v x ^ 2 * Q x‖ := by rw [norm_mul, norm_pow, hVe]; gcongr
    have d1 : C4 ≤ C4 * V * ρ ^ m := by
      have : 1 ≤ V * ρ ^ m := one_le_mul_of_one_le_of_one_le hV1 hρm
      nlinarith
    have d2 : V * (K * ρ ^ m) * (ρ - ρ₁) ≤ V * (K * ρ ^ m) * ρ := by gcongr; linarith
    linarith
  have c5 : V * a ≤ C4 + K * ρ := by
    have hp : 0 < V * ρ ^ m := by positivity
    refine le_of_mul_le_mul_left ?_ hp
    calc _ = V ^ 2 * (a * ρ ^ m) := by ring
      _ ≤ _ := c4
      _ = _ := by ring
  have c6 : V ≤ (C4 + K * ρ) / a := by rw [le_div_iff₀ ha]; exact c5
  linarith

/-- the growth of `v` in the case `m ≥ 0` -/
lemma v_growth {v Q s : ℂ → ℂ} (hv : Differentiable ℂ v) {R K : ℝ} {m : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hQ : DifferentiableOn ℂ Q {x | R < ‖x‖}) (hSS : ∀ x : ℂ, R < ‖x‖ → s x = SS v Q x)
    (hlim : Tendsto (fun x => Q x / x ^ m) (cobounded ℂ) (𝓝 c)) (hK : 0 ≤ K)
    (hs : ∀ᶠ x in cobounded ℂ, ‖s x‖ ≤ K * ‖x‖ ^ m) : ∃ C, ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖) := by
  have hc0 := norm_pos_iff.2 hc
  have h1 : ∀ᶠ x in cobounded ℂ, ‖c‖ / 2 * ‖x‖ ^ m ≤ ‖Q x‖ := by
    filter_upwards [hlim.norm.eventually (lt_mem_nhds (show ‖c‖ / 2 < ‖c‖ by linarith)),
        eventually_ne_cobounded (0 : ℂ)] with x a1 a2
    have := norm_pos_iff.2 a2
    rw [norm_div, norm_pow, lt_div_iff₀ (by positivity)] at a1
    exact a1.le
  obtain ⟨ρ', -, hρ'⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 (h1.and hs)
  obtain ⟨ρ₁, hρ1, g1, g2⟩ : ∃ ρ₁ : ℝ, 1 ≤ ρ₁ ∧ ρ' ≤ ρ₁ ∧ R < ρ₁ :=
    ⟨max (max ρ' (R + 1)) 1, le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
      (lt_add_one R).trans_le ((le_max_right _ _).trans (le_max_left _ _))⟩
  have ho : IsOpen {x : ℂ | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hQc : ContinuousOn Q (sphere 0 ρ₁) := fun x hx => by
    have hx : ‖x‖ = ρ₁ := mem_sphere_zero_iff_norm.1 hx
    exact (hQ.differentiableAt (ho.mem_nhds (show R < ‖x‖ by rw [hx]; exact
        g2))).continuousAt.continuousWithinAt
  have hvc : ContinuousOn (fun x => v x ^ 2 * Q x) (sphere 0 ρ₁) := (hv.continuous.pow
      2).continuousOn.mul hQc
  obtain ⟨C4, hC4⟩ := (isCompact_sphere (0 : ℂ) ρ₁).exists_bound_of_continuousOn hvc
  obtain ⟨V₀, hV₀⟩ := (isCompact_closedBall (0 : ℂ) ρ₁).exists_bound_of_continuousOn
      hv.continuous.continuousOn
  have hV00 : 0 ≤ V₀ := (norm_nonneg _).trans (hV₀ 0 (mem_closedBall_self (by positivity)))
  have hC5 : 0 ≤ max C4 0 := le_max_right _ _
  refine ⟨V₀ + 1 + (max C4 0 + K) / (‖c‖ / 2), fun y => ?_⟩
  have hA : 0 ≤ (max C4 0 + K) / (‖c‖ / 2) := by positivity
  have h0 := norm_nonneg y
  rcases le_total ‖y‖ ρ₁ with hy | hy
  · have a1 := hV₀ y (mem_closedBall_zero_iff.2 hy)
    have : 0 ≤ (V₀ + 1 + (max C4 0 + K) / (‖c‖ / 2)) * ‖y‖ := by positivity
    linarith
  · have b1 : ∀ x : ℂ, ρ₁ ≤ ‖x‖ → DifferentiableAt ℂ Q x := fun x hx => hQ.differentiableAt
      (ho.mem_nhds (g2.trans_le hx))
    have b2 : ∀ x : ℂ, ρ₁ ≤ ‖x‖ → s x = SS v Q x := fun x hx => hSS x (g2.trans_le hx)
    have b3 : ∀ x : ℂ, ρ₁ ≤ ‖x‖ → ‖c‖ / 2 * ‖x‖ ^ m ≤ ‖Q x‖ ∧ ‖s x‖ ≤ K * ‖x‖ ^ m :=
        fun x hx => hρ' (g1.trans hx)
    have b4 : ∀ x ∈ sphere (0 : ℂ) ρ₁, ‖v x ^ 2 * Q x‖ ≤ max C4 0 := fun x hx => (hC4 x hx).trans
        (le_max_left _ _)
    have a1 : ‖v y‖ ≤ 1 + (max C4 0 + K * ‖y‖) / (‖c‖ / 2) :=
      v_growth_aux (s := s) hv (half_pos hc0) hK hC5 hρ1 hy b1 b2 (fun x hx => (b3 x hx).1)
          (fun x hx => (b3 x hx).2) b4 rfl
    have a2 : (max C4 0 + K * ‖y‖) / (‖c‖ / 2) ≤ (max C4 0 + K) / (‖c‖ / 2) * (1 + ‖y‖) := by
      rw [div_mul_eq_mul_div]; gcongr; nlinarith
    have a3 : 0 ≤ V₀ * (1 + ‖y‖) := by positivity
    linarith

variable {𝒰 : Ultrafilter ℕ} {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n)
    (p n)} {j : ℕ → ℕ}
  {S : Set ℂ} {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

lemma Disp.not_affine (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) {C : ℝ} (h : ∀ x,
    ‖v x‖ ≤ C * (1 + ‖x‖)) : False := by
  obtain ⟨a, b, hab⟩ := affine_of_growth D.dv h
  have h0 := D.zero 0 H.partC.zero
  have h1 := D.zero 1 H.partC.one
  have h2 := D.one 0 H.partC.zero
  rw [hab] at h0 h1
  have ha : a = 0 := by simpa using h0
  have hb : b = 0 := by simpa [ha] using h1
  have : v = fun _ => 0 := funext fun x => by rw [hab, ha, hb]; ring
  rw [this, deriv_const] at h2
  exact zero_ne_one h2

/-- if `S_0 = 0`, then **(A.23)** -/
lemma Disp.sq_eq_one (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) (h : ∀ x ∉ S, SS v Q x = 0)
    : ∀ x ∉ S, v x ^ 2 * Q x = 1 := by
  obtain ⟨k, a1, a2, a3, -⟩ := D.pole
  intro x hx
  rw [sq_const H.partC.countable H.partC.closed D.nrm.diff a1 a2 H.zero_nhds D.dv (D.zero 0
      H.partC.zero) h x hx, a3,
    D.one 0 H.partC.zero]; norm_num

/-- **`S` is infinite.** -/
theorem Disp.infinite (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : S.Infinite := by
  intro hfin
  obtain ⟨s, hs, hsS⟩ := D.exists_S0 H
  obtain ⟨θ, hθ, harea⟩ := D.area H
  -- `S` in a disk
  obtain ⟨R₀, hR₀⟩ := hfin.isBounded.exists_norm_le
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans (hR₀ 0 H.partC.zero)
  set R := R₀ + 1
  have hRS : ∀ x : ℂ, R < ‖x‖ → x ∉ S := fun x hx h => by
    have := hR₀ x h
    simp only [R] at hx
    linarith
  have hQd : DifferentiableOn ℂ Q {x | R < ‖x‖} := D.nrm.diff.mono fun x hx => hRS x hx
  obtain ⟨K, hK, hg⟩ := D.nrm.growth
  have hne : ¬ ∀ᶠ x in cobounded ℂ, Q x = 0 := by
    intro h
    obtain ⟨ρ, -, hρ⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
    have hT := D.nrm.countable H
    obtain ⟨y, hy, hyT⟩ := exists_not_mem hT ((|ρ| + R + 1 + 1 : ℝ) : ℂ) one_pos
    have h1 : |ρ| + R + 1 < ‖y‖ := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
      have := norm_sub_norm_le ((|ρ| + R + 1 + 1 : ℝ) : ℂ) y
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this; linarith
    have h2 := le_abs_self ρ
    have h3 := abs_nonneg ρ
    have hR0 : 0 < R := by simp only [R]; linarith
    exact hyT (Or.inr ⟨hRS y (by linarith), hρ (show ρ ≤ ‖y‖ by linarith)⟩)
  obtain ⟨m, e, he, hlim⟩ := end_order (by simp only [R]; linarith : 0 ≤ R) hQd (K := K)
      (fun x hx => by
    have := hg x (hRS x hx) 1 one_pos le_rfl fun a ha => by
      have := hR₀ a ha; have := norm_sub_norm_le x a; simp only [R] at hx; linarith
    simpa using this) hne
  obtain ⟨K', ρ₀, hK', hρ₀, hbd⟩ := end_bound hs he hlim hθ (C := S.ncard * (2 * π)) fun r hr => by
    obtain ⟨h1, h2⟩ := harea s hs hsS r hr
    refine ⟨h1, h2.trans ?_⟩
    gcongr
    exact ncard_le_ncard inter_subset_left hfin
  rcases lt_or_ge m 0 with hm | hm
  · -- `S_0 = 0`
    have hs0 : ∀ x, s x = 0 := by
      have hlim0 : Tendsto s (cobounded ℂ) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℂ => K' * (1 / ‖x‖ ^ 2)) (cobounded ℂ) (𝓝 0) := by
          have h2 : Tendsto (fun x : ℂ => ‖x‖ ^ 2) (cobounded ℂ) atTop := (tendsto_pow_atTop
              two_ne_zero).comp tendsto_norm_cobounded_atTop
          simpa using (h2.inv_tendsto_atTop).const_mul K'
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).eventually_iff.2 ⟨ρ₀, trivial,
            fun x hx => hx⟩] with x hx
        have := hbd x hx
        rwa [ite_eq_left hm, add_zero] at this
      have hc : Tendsto s (cocompact ℂ) (𝓝 0) := by rwa [← Metric.cobounded_eq_cocompact]
      exact fun x => hs.apply_eq_of_tendsto_cocompact x hc
    have h1 := D.sq_eq_one H fun x hx => by rw [← hsS x hx, hs0]
    obtain ⟨x₀, hx₀, hfix, hSeq⟩ := H.partC.finite hfin
    have hη : η 1 ≠ 1 := fun h => by
      have := hfix 1 H.partC.one
      rw [h, one_mul] at this
      exact one_ne_zero (by linear_combination this : (1 : ℂ) = 0)
    have h2 : v x₀ = 0 := by
      have := D.equivariant H H.partC.one x₀
      rw [hfix 1 H.partC.one] at this
      have h3 : (1 - η 1) * v x₀ = 0 := by linear_combination this
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hη))
    have h3 : x₀ ∉ S := fun h => by
      rw [hSeq] at h
      obtain ⟨ω, hω, h⟩ := h
      have h4 : ω * x₀ = 0 := by linear_combination h
      have h5 : ω = 0 := (mul_eq_zero.1 h4).resolve_right hx₀
      rw [h5, zero_pow] at hω
      · exact zero_ne_one hω
      · exact ((ncard_pos hfin).2 ⟨0, H.partC.zero⟩).ne'
    have := h1 x₀ h3
    rw [h2] at this; norm_num at this
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    obtain ⟨C, hC⟩ := v_growth D.dv he hQd (fun x hx => hsS x (hRS x hx)) (by simpa using hlim)
        (K := 2 * K') (by positivity) (by
      filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).eventually_iff.2 ⟨max ρ₀ 1, trivial,
          fun x hx => hx⟩] with x hx
      have hx : max ρ₀ 1 ≤ ‖x‖ := hx
      have h1 := hbd x ((le_max_left _ _).trans hx)
      have h2 : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
      rw [ite_eq_right (not_lt.2 hm)] at h1
      simp only [zpow_natCast] at h1
      refine h1.trans ?_
      have h3 : 1 ≤ ‖x‖ ^ k := one_le_pow₀ h2
      have h4 : 1 / ‖x‖ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ h2
      nlinarith)
    exact D.not_affine H hC

end finite2

section integers

/-- an entire function of period `1` and polynomial growth is constant -/
lemma const_of_periodic : ∀ (n : ℕ) (T : ℂ → ℂ), Differentiable ℂ T → (∀ x, T (x + 1) = T x)
    → (∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * (1 + ‖x‖) ^ n) →
    ∀ x, T x = T 0 := by
  intro n
  induction n with
  | zero =>
    rintro T hT - ⟨C, hC⟩ x
    exact hT.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C,
        by rintro _ ⟨x, rfl⟩; simpa using hC x⟩) x 0
  | succ n ih =>
    rintro T hT hp ⟨C, hC⟩ x
    have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
    have hT' : Differentiable ℂ (deriv T) := (hT.contDiff (n := 2)).differentiable_deriv_two
    have h1 := ih (deriv T) hT' (fun x => by
      have := deriv_comp_add_const (f := T) 1 x
      rw [← this]; congr 1; exact funext hp) ⟨C * 2 ^ (n + 1), fun x => by
      have hR : 0 < 1 + ‖x‖ := by positivity
      have := norm_deriv_le_of_forall_mem_sphere_norm_le (c := x) (f := T) (C := C * (2 * (1 +
          ‖x‖)) ^ (n + 1)) hR hT.diffContOnCl
        fun z hz => by
          refine (hC z).trans ?_
          rw [mem_sphere, dist_eq_norm] at hz
          have := norm_sub_norm_le z x
          gcongr; linarith
      refine this.trans (le_of_eq ?_)
      rw [mul_pow, pow_succ (1 + ‖x‖)]; field_simp⟩
    have hd : ∀ x, HasDerivAt (fun x => T x - deriv T 0 * x) 0 x := fun x => by
      have := (hT x).hasDerivAt.fun_sub ((hasDerivAt_id' x).const_mul (deriv T 0))
      rwa [h1 x, mul_one, sub_self] at this
    have h2 := fun x => is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
        (fun x => (hd x).deriv) x 0
    have h3 := h2 1
    have h4 := hp 0
    rw [zero_add] at h4
    simp only [mul_zero, sub_zero, mul_one, h4] at h3
    have h5 : deriv T 0 = 0 := by linear_combination -h3
    have h6 := h2 x
    simp only [h5, zero_mul, sub_zero] at h6
    exact h6

/-- `W = e^{2π i x}` -/
noncomputable def WW (x : ℂ) : ℂ := Complex.exp (2 * π * I * x)

lemma hasDerivAt_WW (x : ℂ) : HasDerivAt WW (2 * π * I * WW x) x := by
  have h := (((hasDerivAt_id' x).const_mul (2 * π * I : ℂ))).cexp
  exact h.congr_deriv (by rw [WW]; ring)

lemma differentiable_WW : Differentiable ℂ WW := fun x => (hasDerivAt_WW x).differentiableAt

lemma WW_add_one (x : ℂ) : WW (x + 1) = WW x := by
  rw [WW, mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one, WW]

lemma WW_ne (x : ℂ) : WW x ≠ 0 := Complex.exp_ne_zero _

lemma WW_zero : WW 0 = 1 := by simp [WW]

lemma norm_WW (x : ℂ) : ‖WW x‖ = Real.exp (-(2 * π * x.im)) := by
  rw [WW, Complex.norm_exp]; congr 1
  simp

lemma WW_eq_one {x : ℂ} : WW x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [WW, Complex.exp_eq_one_iff]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ (show (2 * π * I : ℂ) ≠ 0 by simp [hpi]) (by rw [hn]; ring)⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩

lemma WW_surj {w : ℂ} (hw : w ≠ 0) : ∃ x, WW x = w := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨Complex.log w / (2 * π * I), ?_⟩
  rw [WW, mul_div_cancel₀ _ (by simp [hpi]), Complex.exp_log hw]

lemma factor {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0) : ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧
    (∀ᶠ x in 𝓝 (0 : ℂ), F x = x * w x) ∧ w 0 = deriv F 0 := by
  have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 := by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, hF.analyticOrderAt_eq_zero,
        not_not]; exact h0
  obtain ⟨w, hw, he⟩ := (natCast_le_analyticOrderAt hF).1 h2
  have he : ∀ᶠ x in 𝓝 (0 : ℂ), F x = x * w x := he.mono fun x hx => by simpa using hx
  refine ⟨w, hw, he, ?_⟩
  rw [EventuallyEq.deriv_eq he]
  have h1 : deriv (fun x => x * w x) 0 = _ := ((hasDerivAt_id' (0 : ℂ)).mul
      hw.differentiableAt.hasDerivAt).deriv
  rw [h1]; simp

/-- the integers in `ℂ` -/
def ZZ : Set ℂ := range fun n : ℤ => (n : ℂ)

lemma WW_eq_one' {x : ℂ} : WW x = 1 ↔ x ∈ ZZ := by
  rw [WW_eq_one]; exact ⟨fun ⟨n, h⟩ => ⟨n, h.symm⟩, fun ⟨n, h⟩ => ⟨n, h.symm⟩⟩

lemma isClosed_ZZ : IsClosed ZZ := by
  have : ZZ = WW ⁻¹' {1} := by ext x; exact WW_eq_one'.symm
  rw [this]; exact isClosed_singleton.preimage differentiable_WW.continuous

lemma periodic_int {α : Type*} {F : ℂ → α} (h : ∀ x, F (x + 1) = F x) (x : ℂ) (n : ℤ) : F (x + n)
    = F x := by
  have : Function.Periodic F 1 := h
  simpa using this.int_mul n x

lemma add_int_mem {x : ℂ} (n : ℤ) : x + n ∈ ZZ ↔ x ∈ ZZ := by
  rw [← WW_eq_one', ← WW_eq_one', periodic_int WW_add_one]

/-- **The form of `Q_*` when the marks are the integers.** -/
lemma Q_form {Q h : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q ZZᶜ) (hper : ∀ x ∉ ZZ, Q (x + 1) = Q x)
    {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ x : ℂ, 1 ≤ |x.im| → ‖Q x‖ ≤ K * (1 + ‖x‖) ^ 4) (hh : AnalyticAt ℂ h 0)
    (hhQ : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * Q x) (h0 : h 0 = 1) :
    ∃ A₀ A₁ A₂ : ℂ, A₀ + A₁ + A₂ = -(4 * π ^ 2) ∧ ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 =
        A₀ + A₁ * WW x + A₂ * WW x ^ 2 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hWa : AnalyticAt ℂ WW 0 := differentiable_WW.analyticAt 0
  obtain ⟨ω, hω, hWω, hω0⟩ := factor (F := fun x => WW x - 1) (hWa.sub analyticAt_const)
      (by simp [WW_zero])
  have hω0 : ω 0 = 2 * π * I := by
    rw [hω0, ((hasDerivAt_WW 0).sub_const 1).deriv, WW_zero, mul_one]
  have hωne : ω 0 ≠ 0 := by rw [hω0]; simp [hpi]
  -- the double pole
  obtain ⟨N₂, hN₂, hN, -⟩ := factor (F := fun x => h x + 4 * π ^ 2 * WW x / ω x ^ 2)
    (hh.add ((analyticAt_const.mul hWa).div (hω.pow 2) (pow_ne_zero 2 hωne))) (by
      rw [h0, hω0, WW_zero, mul_pow, mul_pow, I_sq]; field_simp; ring)
  set b := N₂ 0
  -- the simple pole
  obtain ⟨g, hg1, hgN, -⟩ := factor (F := fun x => N₂ x - b * π * I * (WW x + 1) / ω x)
    (hN₂.sub ((analyticAt_const.mul (hWa.add analyticAt_const)).div hω hωne)) (by
      rw [hω0, WW_zero]; have := I_ne_zero; field_simp; simp only [b]; ring)
  set T : ℂ → ℂ := fun x => Q x + 4 * π ^ 2 * WW x / (WW x - 1) ^ 2 - b * π * I * (WW x + 1)
      / (WW x - 1)
  have hTper : ∀ x ∉ ZZ, T (x + 1) = T x := fun x hx => by simp only [T]; rw [hper x hx, WW_add_one]
  have hTperZ : ∀ (n : ℤ), ∀ x ∉ ZZ, T (x + n) = T x := by
    classical
    intro n x hx
    have := periodic_int (F := fun x => if x ∈ ZZ then (0 : ℂ) else T x) (fun y => by
      have h1 : y + 1 ∈ ZZ ↔ y ∈ ZZ := by simpa using add_int_mem (x := y) 1
      by_cases hy : y ∈ ZZ
      · simp [h1, hy]
      · simp only [h1, hy, ite_false]; exact hTper y hy) x n
    have h2 : x + n ∉ ZZ := fun h => hx ((add_int_mem n).1 h)
    simpa [hx, h2] using this
  have hT0 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), x ∉ ZZ ∧ T x = g x := by
    have hωe : ∀ᶠ x in 𝓝 (0 : ℂ), ω x ≠ 0 := hω.continuousAt.eventually_ne hωne
    filter_upwards [hhQ, hWω.filter_mono nhdsWithin_le_nhds, hN.filter_mono nhdsWithin_le_nhds,
        hgN.filter_mono nhdsWithin_le_nhds,
      hωe.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x a1 a2 a3 a4 a5 a6
    have a6 : x ≠ 0 := a6
    have a7 : WW x - 1 ≠ 0 := by rw [a2]; exact mul_ne_zero a6 a5
    refine ⟨fun h => a7 (sub_eq_zero.2 (WW_eq_one'.2 h)), ?_⟩
    have e1 : x ^ 2 * T x = x * (x * g x) := by
      have e0 : x ^ 2 * (Q x + 4 * π ^ 2 * WW x / (x * ω x) ^ 2) = x * N₂ x :=
          by rw [← a3, a1]; field_simp
      have e2 : x * (b * π * I * (WW x + 1) / ω x) = x ^ 2 * (b * π * I * (WW x + 1) / (x * ω x))
          := by field_simp
      simp only [T]; rw [a2, ← a4]; linear_combination e0 + e2
    have : x ^ 2 * T x = x ^ 2 * g x := by rw [e1]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 a6) this
  have hTd : DifferentiableOn ℂ T ZZᶜ := by
    have hW := differentiable_WW.differentiableOn (s := ZZᶜ)
    have hne : ∀ x ∈ ZZᶜ, WW x - 1 ≠ 0 := fun x hx h => hx (WW_eq_one'.1 (sub_eq_zero.1 h))
    exact (hQ.add ((hW.const_mul _).div ((hW.sub_const 1).pow 2) fun x hx => pow_ne_zero 2 (hne x
        hx))).sub
      (((hW.add_const 1).const_mul _).div (hW.sub_const 1) hne)
  obtain ⟨F, hF, hFT⟩ := entire_ext isClosed_ZZ hTd (by
    rintro _ ⟨n, rfl⟩
    have ht : Tendsto (fun y : ℂ => y - n) (𝓝[≠] (n : ℂ)) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨by have : ContinuousAt (fun y : ℂ => y - n) n := by fun_prop
          have := this.tendsto; rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with y hy using sub_ne_zero.2 hy⟩
    refine ⟨fun y => g (y - n), AnalyticAt.comp (g := g) (by rwa [sub_self]) (analyticAt_id.sub
        analyticAt_const), ?_⟩
    filter_upwards [ht.eventually hT0] with y hy
    have h1 := hTperZ n (y - n) hy.1
    rw [sub_add_cancel] at h1
    exact ⟨fun h => hy.1 ((add_int_mem n).1 (by rwa [sub_add_cancel])), h1.trans hy.2⟩)
  have hFper : ∀ x, F (x + 1) = F x := by
    have hd : Dense ZZᶜ := (countable_range _).dense_compl ℝ
    have := Continuous.ext_on hd (f := fun x => F (x + 1)) (g := F)
        (by have := hF.continuous; fun_prop) hF.continuous fun x hx => by
      have h1 : x + 1 ∉ ZZ := fun h => hx (by simpa using (add_int_mem (x := x) 1).1 (by simpa
          using h))
      change F (x + 1) = F x
      rw [hFT x hx, hFT _ h1, hTper x hx]
    exact fun x => congrFun this x
  -- the growth
  have hWb : ∀ x : ℂ, 1 ≤ |x.im| → ‖WW x / (WW x - 1) ^ 2‖ ≤ 4 ∧ ‖(WW x + 1) / (WW x - 1)‖ ≤ 4 := by
    intro x hx
    have he : Real.exp (-(2 * π)) ≤ 1 / 2 := by
      have h1 : Real.exp (-(2 * π)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith
          [Real.pi_gt_three])
      have h2 := Real.exp_neg_one_lt_d9; linarith
    rcases le_total 0 x.im with h | h
    · rw [abs_of_nonneg h] at hx
      have h1 : ‖WW x‖ ≤ 1 / 2 := by
        rw [norm_WW]; exact (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans he
      have h2 : 1 / 2 ≤ ‖WW x - 1‖ := by
        have := norm_sub_norm_le 1 (WW x); rw [norm_one, norm_sub_rev] at this; linarith
      have h3 : ‖WW x + 1‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      constructor
      · rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]; nlinarith
      · rw [norm_div, div_le_iff₀ (by positivity)]; linarith
    · rw [abs_of_nonpos h] at hx
      have h1 : 2 ≤ ‖WW x‖ := by
        rw [norm_WW]
        have h3 : Real.exp (2 * π) ≤ Real.exp (-(2 * π * x.im)) := Real.exp_le_exp.2 (by nlinarith
            [Real.pi_pos])
        have h4 : Real.exp (2 * π) * Real.exp (-(2 * π)) = 1 := by rw [← Real.exp_add]; simp
        have h5 := Real.exp_pos (2 * π)
        nlinarith
      have h2 : ‖WW x‖ / 2 ≤ ‖WW x - 1‖ := by
        have := norm_sub_norm_le (WW x) 1; rw [norm_one] at this; linarith
      have h3 : ‖WW x + 1‖ ≤ 3 / 2 * ‖WW x‖ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h6 : 0 < ‖WW x - 1‖ := by linarith
      constructor
      · rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
        have : (‖WW x‖ / 2) ^ 2 ≤ ‖WW x - 1‖ ^ 2 := by gcongr
        nlinarith
      · rw [norm_div, div_le_iff₀ h6]; linarith
  set K₁ := K + 16 * π ^ 2 + 4 * ‖b‖ * π
  have hK1 : 0 ≤ K₁ := by positivity
  have hT1 : ∀ x : ℂ, 1 ≤ |x.im| → ‖F x‖ ≤ K₁ * (1 + ‖x‖) ^ 4 := by
    intro x hx
    have hxZ : x ∉ ZZ := by rintro ⟨n, rfl⟩; simp at hx; norm_num at hx
    obtain ⟨a1, a2⟩ := hWb x hx
    rw [hFT x hxZ]
    have e : T x = Q x + 4 * π ^ 2 * (WW x / (WW x - 1) ^ 2) - b * π * I * ((WW x + 1)
        / (WW x - 1)) := by simp only [T]; ring
    have b1 : ‖(4 * π ^ 2 * (WW x / (WW x - 1) ^ 2) : ℂ)‖ ≤ 16 * π ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_ofNat]
      nlinarith [sq_nonneg π]
    have b2 : ‖b * π * I * ((WW x + 1) / (WW x - 1))‖ ≤ 4 * ‖b‖ * π := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg
          Real.pi_pos.le, mul_one]
      have : 0 ≤ ‖b‖ * π := by positivity
      nlinarith
    have b3 : 1 ≤ (1 + ‖x‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg x])
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have b4 := hg x hx
    have b5 : 0 ≤ (16 * π ^ 2 + 4 * ‖b‖ * π) := by positivity
    simp only [K₁]; nlinarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
      hF.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by norm_num)))
  have hconst := const_of_periodic 4 F hF hFper ⟨K₁ + M, fun x => by
    have b3 : 1 ≤ (1 + ‖x‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg x])
    rcases le_total 1 |x.im| with h | h
    · refine (hT1 x h).trans ?_
      gcongr; linarith
    · have h1 : F (x + (-⌊x.re⌋ : ℤ)) = F x := periodic_int hFper x _
      rw [← h1]
      refine (hM _ (mem_closedBall_zero_iff.2 ?_)).trans (by nlinarith)
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h2 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).re = Int.fract x.re := by
        rw [Complex.add_re, Complex.intCast_re, Int.cast_neg]; exact (sub_eq_add_neg _ _).symm
      have h3 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).im = x.im := by simp
      rw [h2, h3, abs_of_nonneg (Int.fract_nonneg _)]
      linarith [Int.fract_lt_one x.re]⟩
  refine ⟨F 0 - b * π * I, -2 * F 0 - 4 * π ^ 2, F 0 + b * π * I, by ring, fun x hx => ?_⟩
  have hne : WW x - 1 ≠ 0 := fun h => hx (WW_eq_one'.1 (sub_eq_zero.1 h))
  have e1 := hFT x hx
  rw [hconst x] at e1
  have e2 : Q x = F 0 - 4 * π ^ 2 * WW x / (WW x - 1) ^ 2 + b * π * I * (WW x + 1) / (WW x - 1) :=
      by rw [e1]; simp only [T]; ring
  rw [e2]; field_simp; ring

end integers

section squares
open MeasureTheory

/-- the open unit square with center `z` -/
def sq (z : ℂ) : Set ℂ := {x | |x.re - z.re| < 1 / 2 ∧ |x.im - z.im| < 1 / 2}

lemma isOpen_sq (z : ℂ) : IsOpen (sq z) := by
  have h1 : Continuous fun x : ℂ => |x.re - z.re| := (Complex.continuous_re.sub
      continuous_const).abs
  have h2 : Continuous fun x : ℂ => |x.im - z.im| := (Complex.continuous_im.sub
      continuous_const).abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

lemma sq_sub_ball (z : ℂ) : sq z ⊆ ball z 1 := fun x hx => by
  rw [mem_ball, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im]; linarith [hx.1, hx.2]

lemma ball_sub_sq (z : ℂ) : ball z (1 / 2) ⊆ sq z := fun x hx => by
  rw [mem_ball, dist_eq_norm] at hx
  have h1 := Complex.abs_re_le_norm (x - z)
  have h2 := Complex.abs_im_le_norm (x - z)
  rw [Complex.sub_re] at h1; rw [Complex.sub_im] at h2
  exact ⟨by linarith, by linarith⟩

lemma sq_add (z w x : ℂ) : x + w ∈ sq (z + w) ↔ x ∈ sq z := by
  change |(x + w).re - (z + w).re| < _ ∧ |(x + w).im - (z + w).im| < _ ↔ _
  rw [add_re, add_re, add_im, add_im, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]; rfl

lemma countable_ZZ : ZZ.Countable := countable_range _

/-- the integral over a square and a translate by an integer -/
lemma integral_sq_add {E : ℂ → ℝ} (hper : ∀ x ∉ ZZ, E (x + 1) = E x) (z : ℂ) (n : ℕ)
    : ∫ x in sq (z + n), E x = ∫ x in sq z, E x := by
  classical
  rw [← integral_indicator (isOpen_sq _).measurableSet, ← integral_indicator (isOpen_sq
      _).measurableSet,
    ← integral_add_right_eq_self _ (n : ℂ)]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ x : ℂ, x ∉ ZZ := (countable_ZZ.ae_notMem _)
  filter_upwards [h0] with x hx
  have h1 := periodic_int (F := fun x => if x ∈ ZZ then (0 : ℝ) else E x) (fun y => by
    have h1 : y + 1 ∈ ZZ ↔ y ∈ ZZ := by simpa using add_int_mem (x := y) 1
    by_cases hy : y ∈ ZZ
    · simp [h1, hy]
    · simp only [h1, hy, ite_false]; exact hper y hy) x n
  have h2 : x + (n : ℤ) ∉ ZZ := fun h => hx ((add_int_mem n).1 h)
  simp only [hx, h2, ite_false] at h1
  rw [Int.cast_natCast] at h1
  by_cases hs : x ∈ sq z
  · rw [indicator_of_mem ((sq_add _ _ _).2 hs), indicator_of_mem hs, h1]
  · rw [indicator_of_notMem (fun h => hs ((sq_add _ _ _).1 h)), indicator_of_notMem hs]

/-- **The masses of a column of squares are summable**, with a bound independent of the column. -/
lemma sq_sum {E : ℂ → ℝ} (hE0 : ∀ x, 0 ≤ E x) (hper : ∀ x ∉ ZZ, E (x + 1) = E x)
    (hint : ∀ r : ℝ, 0 ≤ r → IntegrableOn E (ball 0 r) ∧ ∫ x in ball 0 r, E x ≤ (4 * r + 7)
        * (2 * π)) (z : ℂ) {e : ℂ} (he : e = I ∨ e = -I) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∫ x in sq (z + k * e), E x ≤ 8 * π := by
  set T := ∑ k ∈ Finset.range K, ∫ x in sq (z + k * e), E x
  have hre : ∀ (n k : ℕ), (z + k * e + n).re = z.re + n := fun n k => by rcases he with rfl | rfl
      <;> simp
  have him : ∀ (n k : ℕ), (z + k * e + n).im = z.im + k ∨ (z + k * e + n).im = z.im - k :=
      fun n k => by
    rcases he with rfl | rfl
    · left; simp
    · right; simp; ring
  have hen : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  have key : ∀ N : ℕ, N * T ≤ (4 * (‖z‖ + N + K + 1) + 7) * (2 * π) := by
    intro N
    set R : ℝ := ‖z‖ + N + K + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨h1, h2⟩ := hint R hR
    set A : ℕ × ℕ → Set ℂ := fun q => sq (z + q.2 * e + q.1)
    set I := Finset.range N ×ˢ Finset.range K
    have hsub : ∀ q ∈ I, A q ⊆ ball 0 R := by
      intro q hq x hx
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      have hq1 : (q.1 : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hq1).le
      have hq2 : (q.2 : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.1 hq2).le
      have h3 := sq_sub_ball _ hx
      rw [mem_ball, dist_eq_norm] at h3
      rw [mem_ball_zero_iff]
      have h4 := norm_sub_norm_le x (z + q.2 * e + q.1)
      have h5 : ‖z + q.2 * e + q.1‖ ≤ ‖z‖ + q.2 + q.1 := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
            ?_)) ?_)
        · rw [norm_mul, hen, mul_one, Complex.norm_natCast]
        · rw [Complex.norm_natCast]
      simp only [R]; linarith
    have hdis : (I : Set (ℕ × ℕ)).Pairwise (Function.onFun Disjoint A) := by
      rintro ⟨n, k⟩ - ⟨n', k'⟩ - hne
      refine Set.disjoint_left.2 fun x hx hx' => hne ?_
      have a1 : |x.re - (z + k * e + n).re| < 1 / 2 := hx.1
      have a2 : |x.re - (z + k' * e + n').re| < 1 / 2 := hx'.1
      have b1 : |x.im - (z + k * e + n).im| < 1 / 2 := hx.2
      have b2 : |x.im - (z + k' * e + n').im| < 1 / 2 := hx'.2
      rw [hre] at a1 a2
      have hn : n = n' := by
        have h3 : |(n : ℝ) - n'| < 1 := by rw [abs_lt] at a1 a2 ⊢; constructor <;> linarith [a1.1,
            a1.2, a2.1, a2.2]
        have h4 : |(n : ℤ) - n'| < 1 := by exact_mod_cast h3
        have := Int.abs_lt_one_iff.1 h4; omega
      have hk : k = k' := by
        have h3 : |(k : ℝ) - k'| < 1 := by
          rw [abs_lt] at b1 b2 ⊢
          rcases he with rfl | rfl
          · simp at b1 b2; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
          · simp at b1 b2; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
        have h4 : |(k : ℤ) - k'| < 1 := by exact_mod_cast h3
        have := Int.abs_lt_one_iff.1 h4; omega
      rw [hn, hk]
    have h3 : ∫ x in ⋃ q ∈ I, A q, E x = ∑ q ∈ I, ∫ x in A q, E x :=
      integral_biUnion_finset I (fun q _ => (isOpen_sq _).measurableSet) hdis fun q hq =>
          h1.mono_set (hsub q hq)
    have h4 : ∑ q ∈ I, ∫ x in A q, E x = N * T := by
      rw [Finset.sum_product]
      simp only [A, integral_sq_add hper]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← h4, ← h3]
    exact (setIntegral_mono_set h1 (Eventually.of_forall hE0) (Eventually.of_forall
        (iUnion₂_subset hsub))).trans h2
  by_contra hlt
  push Not at hlt
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * (‖z‖ + K + 1) + 7) * (2 * π) / (T - 8 * π))
  rw [div_lt_iff₀ (by linarith)] at hN
  have := key N
  nlinarith

/-- Fubini on a square for a function whose integrals over horizontal unit segments are all equal
to `γ` -/
lemma sq_fubini {g G : ℂ → ℂ} (hG : ∀ x, HasDerivAt G (g x) x) (hgc : Continuous g) {γ : ℂ}
    (hγ : ∀ x, G (x + 1) - G x = γ) {w : ℝ → ℝ} (hw : Continuous w)
    {z : ℂ} {M : ℝ} (hM : ∀ t ∈ Ioo (z.im - 1 / 2) (z.im + 1 / 2), |w t| ≤ M) :
    ‖∫ x in sq z, (w x.im : ℂ) * g x‖ ≤ M * ‖γ‖ := by
  have h1 : ∫ x in sq z, (w x.im : ℂ) * g x =
      ∫ q in Ioo (z.re - 1 / 2) (z.re + 1 / 2) ×ˢ Ioo (z.im - 1 / 2) (z.im + 1 / 2), (w q.2 : ℂ)
          * g (q.1 + q.2 * I) := by
    have e := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun x : ℂ => (w x.im : ℂ) * g x) (sq z)
    rw [← e]
    have hs : Complex.measurableEquivRealProd.symm ⁻¹' sq z = Ioo (z.re - 1 / 2) (z.re + 1 / 2)
        ×ˢ Ioo (z.im - 1 / 2) (z.im + 1 / 2) := by
      ext q
      change (|q.1 - z.re| < 1 / 2 ∧ |q.2 - z.im| < 1 / 2) ↔ _
      simp only [mem_prod, mem_Ioo, abs_lt]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hs]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun q _ => ?_
    have e2 : Complex.measurableEquivRealProd.symm q = q.1 + q.2 * I := Complex.ext (by simp)
        (by simp)
    change (w (Complex.measurableEquivRealProd.symm q).im : ℂ) * g
        (Complex.measurableEquivRealProd.symm q) = _
    rw [e2]; simp
  have hcont : Continuous fun q : ℝ × ℝ => (w q.2 : ℂ) * g (q.1 + q.2 * I) :=
    (Complex.continuous_ofReal.comp (hw.comp continuous_snd)).mul (hgc.comp (by fun_prop))
  have hint : IntegrableOn (fun q : ℝ × ℝ => (w q.2 : ℂ) * g (q.1 + q.2 * I)) (Ioo (z.re - 1 / 2)
      (z.re + 1 / 2) ×ˢ Ioo (z.im - 1 / 2) (z.im + 1 / 2)) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [h1, Measure.volume_eq_prod]
  have h2 : ∫ q in Ioo (z.re - 1 / 2) (z.re + 1 / 2) ×ˢ Ioo (z.im - 1 / 2) (z.im + 1 / 2),
      (w q.2 : ℂ) * g (q.1 + q.2 * I) ∂(volume.prod volume) =
      ∫ t in Ioo (z.im - 1 / 2) (z.im + 1 / 2), (w t : ℂ) * γ := by
    rw [← Measure.prod_restrict, integral_prod_symm _ (by rw [Measure.prod_restrict]; exact hint)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    change ∫ u in Ioo (z.re - 1 / 2) (z.re + 1 / 2), (w t : ℂ) * g (u + t * I) = _
    rw [integral_const_mul]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ u ∈ uIcc (z.re - 1 / 2) (z.re + 1 / 2), HasDerivAt (fun u : ℝ => G (u + t * I))
        (g (u + t * I)) u := fun u _ => by
      have a3 : HasDerivAt (fun u : ℝ => (u : ℂ) + t * I) 1 u := (Complex.ofRealCLM.hasDerivAt (x
          := u)).add_const _
      have := HasDerivAt.scomp (h := fun u : ℝ => (u : ℂ) + t * I) u (hG _) a3
      rwa [one_smul] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hgc.comp (by
        fun_prop)).intervalIntegrable _ _), ← hγ (((z.re - 1 / 2 : ℝ) : ℂ) + t * I)]
    congr 2; push_cast; ring
  rw [h2]
  refine (norm_setIntegral_le_of_norm_le_const (C := M * ‖γ‖) measure_Ioo_lt_top fun t ht =>
      ?_).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_real]; gcongr; exact hM t ht
  · rw [Real.volume_real_Ioo_of_le (by linarith)]; ring

/-- **The estimate at the upper end.** -/
lemma upper_end {s Q : ℂ → ℂ} (hs : Differentiable ℂ s) {m : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hQ : Tendsto (fun x => Q x / WW x ^ m) (comap Complex.im atTop) (𝓝 c)) {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hE : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r)) {G : ℂ → ℂ} {γ : ℂ}
    (hG : ∀ x, HasDerivAt G (s x * (WW x ^ m)⁻¹) x) (hγ : ∀ x, G (x + 1) - G x = γ) :
    ∃ y₀ : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖s z‖ ≤ 4 * (∫ x in sq z, Ed θ (s x) (Q x)) + 4 * ‖γ‖ := by
  set c' : ℂ := conj c / ‖c‖
  have hc'1 : ‖c'‖ = 1 := by simp only [c']; rw [norm_div, RCLike.norm_conj, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 hc)]
  have hph : ∀ᶠ x in comap Complex.im atTop, 1 / 2 * ‖s x‖ ≤ Ed θ (s x) (Q x) + (θ * c' * ((‖WW x
      ^ m‖ : ℝ) * (s x * (WW x ^ m)⁻¹))).re := by
    have h1 : Tendsto (fun x => conj (Q x / WW x ^ m) / ‖Q x / WW x ^ m‖) (comap Complex.im atTop)
        (𝓝 c') :=
      ((Complex.continuous_conj.tendsto _).comp hQ).div ((Complex.continuous_ofReal.tendsto
          _).comp hQ.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    filter_upwards [Metric.tendsto_nhds.1 h1 (1 / 2) (by norm_num), hQ.eventually_ne hc]
        with x a1 a2
    have a4 : WW x ^ m ≠ 0 := pow_ne_zero m (WW_ne x)
    generalize WW x ^ m = V at a1 a2 a4 ⊢
    have hnp : 0 < ‖V‖ := norm_pos_iff.2 a4
    generalize hy : Q x / V = y at a1 a2
    have hQy : Q x = y * V := by rw [← hy]; field_simp
    have e1 : conj (Q x) / ‖Q x‖ = conj y / ‖y‖ * ((‖V‖ : ℝ) * V⁻¹) := by
      have e2 : conj V * V = ((‖V‖ : ℝ) : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hQy, map_mul, norm_mul]
      have h3 : ((‖V‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnp.ne'
      have h4 : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 a2)
      rw [Complex.ofReal_mul]
      field_simp
      linear_combination (conj y) * e2
    rw [Ed_eq, e1]
    rw [dist_eq_norm] at a1
    have e3 : ‖((‖V‖ : ℝ) : ℂ) * V⁻¹‖ = 1 := by
      rw [norm_mul, Complex.norm_real, norm_norm, norm_inv, mul_inv_cancel₀ hnp.ne']
    have e4 : (θ * s x * (conj y / ‖y‖ * ((‖V‖ : ℝ) * V⁻¹))).re - (θ * c' * ((‖V‖ : ℝ)
        * (s x * V⁻¹))).re ≤ 1 / 2 * ‖s x‖ := by
      rw [← Complex.sub_re]
      have : θ * s x * (conj y / ‖y‖ * ((‖V‖ : ℝ) * V⁻¹)) - θ * c' * ((‖V‖ : ℝ) * (s x * V⁻¹)) =
          θ * s x * (conj y / ‖y‖ - c') * ((‖V‖ : ℝ) * V⁻¹) := by ring
      rw [this]
      refine (re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, e3, hθ, one_mul, mul_one, mul_comm]
      gcongr
    linarith
  obtain ⟨y₁, hy₁⟩ := eventually_atTop.1 (eventually_comap.1 hph)
  refine ⟨max y₁ 0 + 1 / 2, fun z hz => ?_⟩
  have hsqc : sq z ⊆ closedBall z 1 := (sq_sub_ball z).trans ball_subset_closedBall
  have hci : ∀ {f : ℂ → ℂ}, Continuous f → IntegrableOn f (sq z) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall z 1)).mono_set hsqc
  have hEi : IntegrableOn (fun x => Ed θ (s x) (Q x)) (sq z) := (hE (‖z‖ + 1) (by
      positivity)).mono_set fun x hx => by
    have := sq_sub_ball z hx
    rw [mem_ball, dist_eq_norm] at this
    rw [mem_ball_zero_iff]; have := norm_sub_norm_le x z; linarith
  set w : ℝ → ℝ := fun t => Real.exp (-(2 * π * t)) ^ m
  have hwc : Continuous w := by simp only [w]; fun_prop
  have hww : ∀ x : ℂ, ‖WW x ^ m‖ = w x.im := fun x => by rw [norm_pow, norm_WW]
  have hgc : Continuous fun x => s x * (WW x ^ m)⁻¹ :=
    hs.continuous.mul ((differentiable_WW.continuous.pow m).inv₀ fun x => pow_ne_zero m (WW_ne x))
  have hF := sq_fubini hG hgc hγ hwc (z := z) (M := 1) fun t ht => by
    have h0 : 0 ≤ t := by linarith [ht.1, le_max_right y₁ 0]
    simp only [w]
    rw [abs_of_nonneg (by positivity)]
    refine pow_le_one₀ (by positivity) (Real.exp_le_one_iff.2 ?_)
    have := Real.pi_pos
    have : 0 ≤ 2 * π * t := by positivity
    linarith
  rw [one_mul] at hF
  set F : ℂ → ℂ := fun x => (w x.im : ℂ) * (s x * (WW x ^ m)⁻¹)
  have hFi : IntegrableOn F (sq z) := hci ((Complex.continuous_ofReal.comp (hwc.comp
      Complex.continuous_im)).mul hgc)
  have h1 : 1 / 2 * ∫ x in sq z, ‖s x‖ ≤ (∫ x in sq z, Ed θ (s x) (Q x)) + ‖γ‖ := by
    have hri : IntegrableOn (fun x => (θ * c' * F x).re) (sq z) := (hFi.const_mul (θ * c')).re
    calc 1 / 2 * ∫ x in sq z, ‖s x‖ = ∫ x in sq z, 1 / 2 * ‖s x‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ x in sq z, (Ed θ (s x) (Q x) + (θ * c' * F x).re) := by
          refine setIntegral_mono_on ((hci hs.continuous).norm.const_mul _) (hEi.add hri)
              (isOpen_sq z).measurableSet fun x hx => ?_
          have h2 := (abs_lt.1 hx.2).1
          have := hy₁ x.im (by linarith [le_max_left y₁ 0]) x rfl
          rw [hww] at this; exact this
      _ = (∫ x in sq z, Ed θ (s x) (Q x)) + ∫ x in sq z, (θ * c' * F x).re := integral_add hEi hri
      _ ≤ _ := by
          refine _root_.add_le_add le_rfl ?_
          have h3 : ∫ x in sq z, (θ * c' * F x).re = (∫ x in sq z, θ * c' * F x).re :=
              integral_re (hFi.const_mul (θ * c'))
          rw [h3, integral_const_mul]
          refine (re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, hθ, hc'1, one_mul, one_mul]; exact hF
  have h2 : π * (1 / 2) ^ 2 * ‖s z‖ ≤ ∫ x in sq z, ‖s x‖ := by
    have h3 := area_mean (g := s) (x := z) (r := 1 / 2) (R := 1) (by positivity) (by norm_num)
        hs.differentiableOn
    calc π * (1 / 2) ^ 2 * ‖s z‖ = ‖∫ x in ball z (1 / 2), s x‖ := by
          rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∫ x in ball z (1 / 2), ‖s x‖ := norm_integral_le_integral_norm _
      _ ≤ _ := setIntegral_mono_set (hci hs.continuous).norm (Eventually.of_forall fun _ =>
          norm_nonneg _) (Eventually.of_forall (ball_sub_sq z))
  have hpi := Real.pi_gt_three
  have h3 := norm_nonneg (s z)
  nlinarith

end squares

section intcase
open MeasureTheory

lemma im_ne_ZZ {x : ℂ} (h : x.im ≠ 0) : x ∉ ZZ := by rintro ⟨n, rfl⟩; simp at h

lemma tendsto_WW : Tendsto WW (comap Complex.im atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_WW]
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(2 * π * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  exact h1.comp tendsto_comap

/-- the order of `Q` at the upper end -/
lemma upper_order {Q : ℂ → ℂ} {A₀ A₁ A₂ : ℂ} (hA : A₀ + A₁ + A₂ ≠ 0)
    (hQ : ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 = A₀ + A₁ * WW x + A₂ * WW x ^ 2) :
    ∃ (m : ℕ) (c : ℂ), c ≠ 0 ∧ Tendsto (fun x => Q x / WW x ^ m) (comap Complex.im atTop) (𝓝 c)
        ∧ (A₀ = 0 → 1 ≤ m) ∧ (A₀ ≠ 0 → m = 0) := by
  have hev : ∀ᶠ x in comap Complex.im atTop, x ∉ ZZ ∧ WW x - 1 ≠ 0 := by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    have h1 := im_ne_ZZ hx.ne'
    exact ⟨h1, fun h => h1 (WW_eq_one'.1 (sub_eq_zero.1 h))⟩
  have key : ∀ (m : ℕ) (P : ℂ → ℂ), Continuous P → (∀ W, A₀ + A₁ * W + A₂ * W ^ 2 = W ^ m * P W) →
      Tendsto (fun x => Q x / WW x ^ m) (comap Complex.im atTop) (𝓝 (P 0)) := by
    intro m P hP h
    have h1 : Tendsto (fun x => P (WW x) / (WW x - 1) ^ 2) (comap Complex.im atTop)
        (𝓝 (P 0 / (0 - 1) ^ 2)) :=
      ((hP.tendsto 0).comp tendsto_WW).div ((tendsto_WW.sub_const 1).pow 2) (by norm_num)
    rw [show P 0 / (0 - 1) ^ 2 = P 0 by norm_num] at h1
    refine h1.congr' (hev.mono fun x hx => ?_)
    have h2 := hQ x hx.1
    rw [h] at h2
    have h3 := pow_ne_zero m (WW_ne x)
    have h4 := hx.2
    rw [div_eq_div_iff (pow_ne_zero 2 h4) h3, h2]; ring
  by_cases h0 : A₀ = 0
  · by_cases h1 : A₁ = 0
    · refine ⟨2, A₂, by rw [h0, h1] at hA; simpa using hA, key 2 (fun _ => A₂) continuous_const
        fun W => by rw [h0, h1]; ring, fun _ => by norm_num,
        fun h => absurd h0 h⟩
    · refine ⟨1, A₁, h1, ?_, fun _ => le_rfl, fun h => absurd h0 h⟩
      have := key 1 (fun W => A₁ + A₂ * W) (by fun_prop) fun W => by rw [h0]; ring
      simpa using this
  · refine ⟨0, A₀, h0, ?_, fun h => absurd h h0, fun _ => rfl⟩
    have := key 0 (fun W => A₀ + A₁ * W + A₂ * W ^ 2) (by fun_prop) fun W => by ring
    simpa using this

/-- conclusions at the upper end -/
lemma upper_concl {s Q : ℂ → ℂ} (hs : Differentiable ℂ s) (hsp : ∀ x, s (x + 1) = s x)
    (hQp : ∀ x ∉ ZZ, Q (x + 1) = Q x) {A₀ A₁ A₂ : ℂ}
    (hA : A₀ + A₁ + A₂ ≠ 0) (hQ : ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 = A₀ + A₁ * WW x + A₂ * WW x ^ 2)
        {θ : ℂ} (hθ : ‖θ‖ = 1)
    (hint : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s x) (Q x) ≤ (4 * r + 7) * (2 * π)) :
    (∃ y₀ M : ℝ, ∀ z : ℂ, y₀ ≤ z.im → ‖s z‖ ≤ M) ∧ (A₀ = 0 → ∀ σ : ℂ, (∀ x, s x = σ) → σ = 0) ∧
      (A₀ ≠ 0 → ∃ y₀ a : ℝ, 0 < a ∧ ∀ z : ℂ, y₀ ≤ z.im → a ≤ ‖Q z‖) := by
  obtain ⟨m, c, hc, hlim, hm1, hm0⟩ := upper_order hA hQ
  have hE0 : ∀ x, 0 ≤ Ed θ (s x) (Q x) := fun x => Ed_nonneg hθ _ _
  have hEp : ∀ x ∉ ZZ, Ed θ (s (x + 1)) (Q (x + 1)) = Ed θ (s x) (Q x) := fun x hx => by rw [hsp,
      hQp x hx]
  have hsum := sq_sum (E := fun x => Ed θ (s x) (Q x)) hE0 hEp hint
  refine ⟨?_, ?_, ?_⟩
  · have hgd : Differentiable ℂ fun x => s x * (WW x ^ m)⁻¹ := hs.mul ((differentiable_WW.pow
      m).inv fun x => pow_ne_zero m (WW_ne x))
    obtain ⟨G, hG⟩ := hgd.isExactOn_univ
    have hG : ∀ x, HasDerivAt G (s x * (WW x ^ m)⁻¹) x := fun x => hG x (mem_univ x)
    have hd : ∀ x, HasDerivAt (fun x => G (x + 1) - G x) 0 x := fun x => by
      have h1 := (HasDerivAt.comp_add_const x 1 (hG (x + 1))).fun_sub (hG x)
      rwa [hsp, WW_add_one, sub_self] at h1
    have hγ : ∀ x, G (x + 1) - G x = G (0 + 1) - G 0 := fun x =>
      is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    obtain ⟨y₀, hy₀⟩ := upper_end hs hc hlim hθ (fun r hr => (hint r hr).1) hG hγ
    refine ⟨y₀, 4 * (8 * π) + 4 * ‖G (0 + 1) - G 0‖, fun z hz => (hy₀ z hz).trans ?_⟩
    have := hsum z (Or.inl rfl) 1
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero] at this
    linarith
  · intro h0 σ hσ
    have hm := hm1 h0
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hG : ∀ x, HasDerivAt (fun x => -σ / (2 * π * I * m) * (WW x ^ m)⁻¹) (s x * (WW x ^ m)⁻¹)
        x := fun x => by
      have hW := WW_ne x
      have h1 := (((hasDerivAt_WW x).fun_pow m).fun_inv (pow_ne_zero m hW)).const_mul (-σ / (2 * π
          * I * m))
      refine h1.congr_deriv ?_
      rw [hσ]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have := I_ne_zero
      rw [Nat.add_sub_cancel]
      field_simp
      ring
    obtain ⟨y₀, hy₀⟩ := upper_end hs hc hlim hθ (fun r hr => (hint r hr).1) hG (γ := 0)
        (fun x => by rw [WW_add_one, sub_self])
    by_contra hne
    have hσ0 := norm_pos_iff.2 hne
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * (8 * π) / ‖σ‖)
    rw [div_lt_iff₀ hσ0] at hK
    have h1 := hsum ((y₀ : ℂ) * I) (Or.inl rfl) K
    have h2 : ∑ k ∈ Finset.range K, ‖σ‖ ≤ ∑ k ∈ Finset.range K, 4 * ∫ x in sq ((y₀ : ℂ)
        * I + k * I), Ed θ (s x) (Q x) :=
      Finset.sum_le_sum fun k _ => by
        have := hy₀ ((y₀ : ℂ) * I + k * I) (by simp)
        rwa [hσ, norm_zero, mul_zero, add_zero] at this
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith
  · intro h0
    have hm := hm0 h0
    subst hm
    have hc0 := norm_pos_iff.2 hc
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (eventually_comap.1 (hlim.norm.eventually (lt_mem_nhds
        (show ‖c‖ / 2 < ‖c‖ by linarith))))
    refine ⟨y₀, ‖c‖ / 2, half_pos hc0, fun z hz => ?_⟩
    have := hy₀ z.im hz z rfl
    simp only [pow_zero, div_one] at this
    exact this.le

/-- a continuous function of period `1` is bounded on horizontal strips; the maximum is attained -/
lemma strip_max {F : ℂ → ℝ} (hF : Continuous F) (hp : ∀ x, F (x + 1) = F x) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x₀ : ℂ, |x₀.im| ≤ y ∧ ∀ x : ℂ, |x.im| ≤ y → F x ≤ F x₀ := by
  have hK : IsCompact (closedBall (0 : ℂ) (1 + y) ∩ {x | |x.im| ≤ y}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_im.abs continuous_const)
  obtain ⟨x₀, h1, h2⟩ := hK.exists_isMaxOn ⟨0, mem_closedBall_self (by positivity),
      by simpa using hy⟩ hF.continuousOn
  refine ⟨x₀, h1.2, fun x hx => ?_⟩
  have h3 : F (x + (-⌊x.re⌋ : ℤ)) = F x := periodic_int hp x _
  rw [← h3]
  have h4 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).re = Int.fract x.re := by
    rw [Complex.add_re, Complex.intCast_re, Int.cast_neg]; exact (sub_eq_add_neg _ _).symm
  have h5 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).im = x.im := by simp
  refine h2 ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_),
      by change |_| ≤ y; rw [h5]; exact hx⟩
  rw [h4, h5, abs_of_nonneg (Int.fract_nonneg _)]
  linarith [Int.fract_lt_one x.re]

/-- the growth of `v` if `Q` stays away from `0` at both ends -/
lemma vert_growth {v Q : ℂ → ℂ} {σ : ℂ} (hv : Differentiable ℂ v) (hvp : ∀ x, v (x + 1) = v x)
    (hQ : DifferentiableOn ℂ Q ZZᶜ)
    (hQp : ∀ x ∉ ZZ, Q (x + 1) = Q x) (hSS : ∀ x ∉ ZZ, σ = SS v Q x) {a Y : ℝ} (ha : 0 < a)
        (hY : 1 ≤ Y)
    (hlow : ∀ x : ℂ, Y ≤ |x.im| → a ≤ ‖Q x‖) : ∃ C, ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖) := by
  have hY0 : 0 ≤ Y := by linarith
  have hZ : ∀ x : ℂ, Y ≤ |x.im| → x ∉ ZZ := fun x hx => im_ne_ZZ fun h => by
      rw [h, abs_zero] at hx; linarith
  have hd : ∀ x : ℂ, Y ≤ |x.im| → HasDerivAt (fun x => v x ^ 2 * Q x) (v x * σ) x := fun x hx =>
    hasDerivAt_sq (s := fun _ => σ) (hv x) (hQ.differentiableAt (isClosed_ZZ.isOpen_compl.mem_nhds
        (hZ x hx))) (hSS x (hZ x hx))
  obtain ⟨x₁, -, hV₀⟩ := strip_max hv.continuous.norm (fun x => by rw [hvp]) hY0
  -- the values on `|Im x| = Y`
  obtain ⟨C4, hC4⟩ : ∃ C4, ∀ x : ℂ, |x.im| = Y → ‖v x ^ 2 * Q x‖ ≤ C4 := by
    have hK : IsCompact (closedBall (0 : ℂ) (1 + Y) ∩ {x | |x.im| = Y}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_eq Complex.continuous_im.abs
          continuous_const)
    have hc : ContinuousOn (fun x => v x ^ 2 * Q x) (closedBall (0 : ℂ) (1 + Y) ∩ {x | |x.im| =
        Y}) := fun x hx =>
      (hd x (le_of_eq hx.2.symm)).continuousAt.continuousWithinAt
    obtain ⟨C4, hC4⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨C4, fun x hx => ?_⟩
    classical
    have h3 := periodic_int (F := fun x => if x ∈ ZZ then (0 : ℂ) else v x ^ 2 * Q x) (fun y => by
      have h1 : y + 1 ∈ ZZ ↔ y ∈ ZZ := by simpa using add_int_mem (x := y) 1
      by_cases hy : y ∈ ZZ
      · simp [h1, hy]
      · simp only [h1, hy, ite_false]; rw [hvp, hQp y hy]) x (-⌊x.re⌋)
    have hxZ := hZ x hx.ge
    have hxZ' : x + ((-⌊x.re⌋ : ℤ) : ℂ) ∉ ZZ := fun h => hxZ ((add_int_mem _).1 h)
    simp only [hxZ, hxZ', ite_false] at h3
    rw [← h3]
    have h4 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).re = Int.fract x.re := by
      rw [Complex.add_re, Complex.intCast_re, Int.cast_neg]; exact (sub_eq_add_neg _ _).symm
    have h5 : (x + ((-⌊x.re⌋ : ℤ) : ℂ)).im = x.im := by simp
    refine hC4 _ ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_),
        by change |_| = Y; rw [h5]; exact hx⟩
    rw [h4, h5, hx, abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one x.re]
  have hC40 : 0 ≤ C4 := (norm_nonneg _).trans (hC4 ((Y : ℂ) * I) (by simp [abs_of_nonneg hY0]))
  refine ⟨‖v x₁‖ + 1 + (C4 + ‖σ‖) / a, fun x => ?_⟩
  obtain ⟨w, hw, hmax⟩ := strip_max hv.continuous.norm (fun x => by rw [hvp]) (abs_nonneg x.im)
  have h1 := hmax x le_rfl
  have hxi := Complex.abs_im_le_norm x
  have h0 := norm_nonneg x
  have hq : 0 ≤ (C4 + ‖σ‖) / a := by positivity
  have hv1 := norm_nonneg (v x₁)
  have hgoal : ‖v x₁‖ + 1 + (C4 + ‖σ‖) / a * (1 + ‖x‖) ≤ (‖v x₁‖ + 1 + (C4 + ‖σ‖) / a) * (1 + ‖x‖)
      := by nlinarith
  refine le_trans ?_ hgoal
  have hq2 : 0 ≤ (C4 + ‖σ‖) / a * (1 + ‖x‖) := by positivity
  rcases le_total |w.im| Y with hwY | hwY
  · have := hV₀ w hwY; linarith
  rcases le_total ‖v w‖ 1 with hV1 | hV1
  · linarith
  -- a vertical segment
  set u : ℂ := (w.re : ℂ) + (Y / |w.im| * w.im : ℝ) * I
  have hwp : 0 < |w.im| := by linarith
  have hsegm : ∀ z ∈ segment ℝ u w, Y ≤ |z.im| ∧ |z.im| ≤ |w.im| := by
    rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
    have h2 : (α • u + β • w).im = (α * (Y / |w.im|) + β) * w.im := by simp [u]; ring
    have h3 : 0 ≤ α * (Y / |w.im|) + β := by positivity
    rw [h2, abs_mul, abs_of_nonneg h3]
    have h4 : (α * (Y / |w.im|) + β) * |w.im| = α * Y + β * |w.im| := by field_simp
    rw [h4]
    constructor <;> nlinarith
  have hmv := (convex_segment u w).norm_image_sub_le_of_norm_hasDerivWithin_le (f :=
      fun x => v x ^ 2 * Q x) (C := ‖v w‖ * ‖σ‖)
    (fun z hz => (hd z (hsegm z hz).1).hasDerivWithinAt) (fun z hz => by
      rw [norm_mul]; gcongr; exact hmax z ((hsegm z hz).2.trans hw)) (left_mem_segment ℝ u w)
          (right_mem_segment ℝ u w)
  have hu : |u.im| = Y := by
    simp only [u]
    simp [abs_mul, abs_div, abs_of_nonneg hY0]
    field_simp
  have hwu : ‖w - u‖ ≤ ‖x‖ := by
    have h2 : w - u = ((1 - Y / |w.im|) * w.im : ℝ) * I := Complex.ext (by simp [u])
        (by simp [u]; ring)
    rw [h2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by
      rw [sub_nonneg, div_le_one hwp]; exact hwY)]
    have h3 : (1 - Y / |w.im|) * |w.im| = |w.im| - Y := by field_simp
    rw [h3]; linarith
  have h2 : a * ‖v w‖ ^ 2 ≤ C4 * ‖v w‖ + ‖v w‖ * ‖σ‖ * ‖x‖ := by
    have h3 := hC4 u hu
    have h4 := norm_sub_norm_le (v w ^ 2 * Q w) (v u ^ 2 * Q u)
    have h5 : ‖v w‖ * ‖σ‖ * ‖w - u‖ ≤ ‖v w‖ * ‖σ‖ * ‖x‖ := by gcongr
    have h6 : a * ‖v w‖ ^ 2 ≤ ‖v w ^ 2 * Q w‖ := by
      rw [norm_mul, norm_pow, mul_comm]; gcongr; exact hlow w hwY
    have h7 : C4 ≤ C4 * ‖v w‖ := le_mul_of_one_le_right hC40 hV1
    linarith
  have h3 : a * ‖v w‖ ≤ C4 + ‖σ‖ * ‖x‖ := by
    have hp : 0 < ‖v w‖ := by linarith
    refine le_of_mul_le_mul_left ?_ hp
    linarith [show ‖v w‖ * (a * ‖v w‖) = a * ‖v w‖ ^ 2 by ring, show ‖v w‖ * (C4 + ‖σ‖ * ‖x‖) =
        C4 * ‖v w‖ + ‖v w‖ * ‖σ‖ * ‖x‖ by ring]
  have h4 : ‖v w‖ ≤ (C4 + ‖σ‖ * ‖x‖) / a := by rw [le_div_iff₀ ha]; linarith
  have h5 : (C4 + ‖σ‖ * ‖x‖) / a ≤ (C4 + ‖σ‖) / a * (1 + ‖x‖) := by
    rw [div_mul_eq_mul_div]; gcongr; nlinarith [norm_nonneg σ]
  linarith

end intcase

section intcase2
open MeasureTheory

/-- two entire functions with the same square and the same derivative `≠ 0` at `0` are equal -/
lemma eq_of_sq {v g : ℂ → ℂ} (hv : Differentiable ℂ v) (hg : Differentiable ℂ g) (h : ∀ x ∉ ZZ,
    v x ^ 2 = g x ^ 2)
    (hv1 : deriv v 0 = 1) (hg1 : deriv g 0 = 1) : v = g := by
  have hd : Dense ZZᶜ := countable_ZZ.dense_compl ℝ
  have h1 : (fun x => v x ^ 2) = fun x => g x ^ 2 :=
    Continuous.ext_on hd (hv.continuous.pow 2) (hg.continuous.pow 2) fun x hx => h x hx
  have h2 : ∀ x, (v x - g x) * (v x + g x) = 0 :=
    fun x => by have := congrFun h1 x; linear_combination this
  have ha : AnalyticAt ℂ (fun x => v x - g x) 0 := (hv.sub hg).analyticAt 0
  have hb : AnalyticAt ℂ (fun x => v x + g x) 0 := (hv.add hg).analyticAt 0
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · have h4 := AnalyticOnNhd.eq_of_eventuallyEq (f := v) (g := g) (z₀ := 0) (fun x _ =>
      hv.analyticAt x) (fun x _ => hg.analyticAt x)
      (h3.mono fun x hx => sub_eq_zero.1 hx)
    exact h4
  · exfalso
    have h4 : ∀ᶠ x in 𝓝[≠] (0 : ℂ), v x + g x = 0 := h3.mono fun x hx => (mul_eq_zero.1 (h2
        x)).resolve_left hx
    have h5 : ∀ᶠ x in 𝓝 (0 : ℂ), v x + g x = 0 := hb.frequently_zero_iff_eventually_zero.1
        h4.frequently
    have h6 : deriv (fun x => v x + g x) 0 = 0 := by
      have : (fun x => v x + g x) =ᶠ[𝓝 0] fun _ => 0 := h5
      rw [this.deriv_eq]; simp
    have h7 : deriv (fun x => v x + g x) 0 = deriv v 0 + deriv g 0 := ((hv 0).hasDerivAt.add (hg
        0).hasDerivAt).deriv
    rw [h7, hv1, hg1] at h6; norm_num at h6

/-- the displacement is not `± sin(π x) / π` -/
lemma no_sine {v : ℂ → ℂ} (hv : Differentiable ℂ v) (hv1 : ∀ x ∈ ZZ, deriv v x = 1) {A₁ : ℂ}
    (hA1' : A₁ = -(4 * π ^ 2))
    (key : ∀ x ∉ ZZ, v x ^ 2 * (A₁ * WW x) = (WW x - 1) ^ 2) : False := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h0Z : (0 : ℂ) ∈ ZZ := ⟨0, by simp⟩
  have h1Z : (1 : ℂ) ∈ ZZ := ⟨1, by simp⟩
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  set E : ℂ → ℂ := fun x => Complex.exp (π * I * x)
  have hE : ∀ x, HasDerivAt E (π * I * E x) x := fun x => by
    have h := (((hasDerivAt_id' x).const_mul (π * I : ℂ))).cexp
    exact h.congr_deriv (by simp only [E]; ring)
  have hEne : ∀ x, E x ≠ 0 := fun x => Complex.exp_ne_zero _
  have hEW : ∀ x, WW x = E x ^ 2 := fun x => by
    simp only [E]
    rw [WW, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  set g : ℂ → ℂ := fun x => (E x - (E x)⁻¹) / (2 * π * I)
  have hgd : ∀ x, HasDerivAt g ((E x + (E x)⁻¹) / 2) x := fun x => by
    have hW := hEne x
    refine (((hE x).fun_sub ((hE x).fun_inv hW)).div_const (2 * π * I)).congr_deriv ?_
    field_simp; ring
  have hE0 : E 0 = 1 := by simp [E]
  have hvg : v = g := eq_of_sq hv (fun x => (hgd x).differentiableAt) (fun x hx => by
    have h2 := key x hx
    have hW := hEne x
    rw [hA1', hEW] at h2
    have h3 : (4 * π ^ 2 * E x ^ 2 : ℂ) ≠ 0 := by simp [hpi, hW]
    refine mul_left_cancel₀ h3 ?_
    have : (4 * π ^ 2 * E x ^ 2) * g x ^ 2 = -(E x ^ 2 - 1) ^ 2 := by
      simp only [g]; rw [div_pow, mul_pow, mul_pow, hI2]; field_simp; ring
    rw [this, ← h2]; ring) (hv1 0 h0Z) (by rw [(hgd 0).deriv, hE0]; norm_num)
  have h2 := hv1 1 h1Z
  have hE1 : E 1 = -1 := by simp only [E]; rw [mul_one]; exact Complex.exp_pi_mul_I
  rw [hvg, (hgd 1).deriv, hE1] at h2
  norm_num at h2

/-- the classification (A.24), (A.25) of the displacement -/
lemma classify {v Q : ℂ → ℂ} (hv : Differentiable ℂ v) (hv1 : ∀ x ∈ ZZ, deriv v x = 1)
    {A₀ A₁ A₂ : ℂ} (hA : A₀ + A₁ + A₂ = -(4 * π ^ 2))
    (hQ : ∀ x ∉ ZZ, Q x * (WW x - 1) ^ 2 = A₀ + A₁ * WW x + A₂ * WW x ^ 2) (h1 : ∀ x ∉ ZZ,
        v x ^ 2 * Q x = 1) (h0 : A₀ = 0 ∨ A₂ = 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x, 1 - deriv v x = κ * v x := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [hpi]
  have hAne : A₀ + A₁ + A₂ ≠ 0 := by rw [hA]; simp [hpi]
  have key : ∀ x ∉ ZZ, v x ^ 2 * (A₀ + A₁ * WW x + A₂ * WW x ^ 2) = (WW x - 1) ^ 2 := fun x hx => by
    rw [← hQ x hx, ← mul_assoc, h1 x hx, one_mul]
  have hroot : ∀ W : ℂ, W ≠ 0 → A₀ + A₁ * W + A₂ * W ^ 2 ≠ 0 := fun W hW h => by
    obtain ⟨x, rfl⟩ := WW_surj hW
    by_cases hx : x ∈ ZZ
    · rw [WW_eq_one'.2 hx] at h; exact hAne (by linear_combination h)
    · have h2 := key x hx
      rw [h, mul_zero] at h2
      exact hx (WW_eq_one'.1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2.symm)))
  have h0Z : (0 : ℂ) ∈ ZZ := ⟨0, by simp⟩
  have h1Z : (1 : ℂ) ∈ ZZ := ⟨1, by simp⟩
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  by_cases hA1 : A₁ = 0
  · subst hA1
    rcases h0 with h0 | h0
    · -- `v = (1 - 1/W) / (2 π i)`
      subst h0
      have hA2 : A₂ = -(4 * π ^ 2) := by linear_combination hA
      set g : ℂ → ℂ := fun x => (1 - (WW x)⁻¹) / (2 * π * I)
      have hgd : ∀ x, HasDerivAt g ((WW x)⁻¹) x := fun x => by
        have hW := WW_ne x
        refine ((((hasDerivAt_WW x).fun_inv hW).const_sub 1).div_const (2 * π * I)).congr_deriv ?_
        field_simp
      have hvg : v = g := eq_of_sq hv (fun x => (hgd x).differentiableAt) (fun x hx => by
        have h2 := key x hx
        have hW := WW_ne x
        rw [hA2] at h2
        have h3 : (4 * π ^ 2 * WW x ^ 2 : ℂ) ≠ 0 := by simp [hpi, hW]
        refine mul_left_cancel₀ h3 ?_
        have : (4 * π ^ 2 * WW x ^ 2) * g x ^ 2 = -(WW x - 1) ^ 2 := by
          simp only [g]; rw [div_pow, mul_pow, mul_pow, hI2]; field_simp; ring
        rw [this, ← h2]; ring) (hv1 0 h0Z) (by rw [(hgd 0).deriv, WW_zero, inv_one])
      refine ⟨2 * π * I, h2pi, fun x => ?_⟩
      rw [hvg, (hgd x).deriv]; simp only [g]; field_simp
    · -- `v = (W - 1) / (2 π i)`
      subst h0
      have hA0 : A₀ = -(4 * π ^ 2) := by linear_combination hA
      set g : ℂ → ℂ := fun x => (WW x - 1) / (2 * π * I)
      have hgd : ∀ x, HasDerivAt g (WW x) x := fun x => by
        refine (((hasDerivAt_WW x).sub_const 1).div_const (2 * π * I)).congr_deriv ?_
        field_simp
      have hvg : v = g := eq_of_sq hv (fun x => (hgd x).differentiableAt) (fun x hx => by
        have h2 := key x hx
        rw [hA0] at h2
        have h3 : (4 * π ^ 2 : ℂ) ≠ 0 := by simp [hpi]
        refine mul_left_cancel₀ h3 ?_
        have : (4 * π ^ 2 : ℂ) * g x ^ 2 = -(WW x - 1) ^ 2 := by
          simp only [g]; rw [div_pow, mul_pow, mul_pow, hI2]; field_simp; ring
        rw [this, ← h2]; ring) (hv1 0 h0Z) (by rw [(hgd 0).deriv, WW_zero])
      refine ⟨-(2 * π * I), neg_ne_zero.2 h2pi, fun x => ?_⟩
      rw [hvg, (hgd x).deriv]; simp only [g]; field_simp; ring
  · exfalso
    rcases h0 with h0 | h0
    · subst h0
      by_cases hA2 : A₂ = 0
      · subst hA2
        exact no_sine (A₁ := A₁) hv hv1 (by linear_combination hA)
            fun x hx => by have := key x hx; linear_combination this
      · refine hroot (-A₁ / A₂) (div_ne_zero (neg_ne_zero.2 hA1) hA2) ?_
        field_simp; ring
    · subst h0
      by_cases hA0 : A₀ = 0
      · subst hA0
        exact no_sine (A₁ := A₁) hv hv1 (by linear_combination hA)
            fun x hx => by have := key x hx; linear_combination this
      · refine hroot (-A₀ / A₁) (div_ne_zero (neg_ne_zero.2 hA0) hA1) ?_
        field_simp; ring

end intcase2

section intcase3
open MeasureTheory

lemma cnt_ZZ {r : ℝ} (hr : 0 ≤ r) : (cnt ZZ r : ℝ) ≤ 4 * r + 7 := by
  set N : ℕ := ⌊2 * r + 3⌋₊
  have hN : (N : ℝ) ≤ 2 * r + 3 := Nat.floor_le (by positivity)
  have hsub : ZZ ∩ closedBall 0 (2 * r + 3) ⊆ ((Finset.Icc (-(N : ℤ)) N).image (fun n : ℤ => (n :
      ℂ)) : Finset ℂ) := by
    rintro x ⟨⟨n, rfl⟩, hx⟩
    rw [mem_closedBall_zero_iff, Complex.norm_intCast] at hx
    rw [Finset.coe_image]
    refine ⟨n, ?_, rfl⟩
    have h1 : n.natAbs ≤ N := Nat.le_floor (by rw [Nat.cast_natAbs]; push_cast; exact hx)
    rw [Finset.coe_Icc]; constructor <;> omega
  have h1 : cnt ZZ r ≤ 2 * N + 1 := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]; omega
  have h2 : (cnt ZZ r : ℝ) ≤ 2 * N + 1 := by exact_mod_cast h1
  linarith

variable {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
    {𝒰 : Ultrafilter ℕ} {S : Set ℂ}
  {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- **The marks are the integers.** -/
theorem Disp.eq_ZZ (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) : S = ZZ := by
  have hη := H.partC.infinite (D.infinite H)
  have hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb => by
    rw [← H.partC.onto a ha]; exact ⟨b, hb, by simp only [hη a ha, one_mul]⟩
  have hneg : ∀ a ∈ S, -a ∈ S := fun a ha => by
    have h1 : (0 : ℂ) ∈ (fun x => a + η a * x) '' S := by rw [H.partC.onto a ha]; exact H.partC.zero
    obtain ⟨x, hx, h2⟩ := h1
    simp only [hη a ha, one_mul] at h2
    rwa [← eq_neg_of_add_eq_zero_right h2]
  have hint : ∀ n : ℤ, ∀ a ∈ S, (n : ℂ) * a ∈ S := by
    have hnat : ∀ n : ℕ, ∀ a ∈ S, (n : ℂ) * a ∈ S := fun n a ha => by
      induction n with
      | zero => simpa using H.partC.zero
      | succ n ih => have := hadd _ ih _ ha; push_cast; rwa [add_mul, one_mul]
    intro n a ha
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact_mod_cast hnat m a ha
    · have := hneg _ (hnat m a ha); push_cast; rwa [neg_mul]
  have hper : ∀ a ∈ S, ∀ x, v (x + a) = v x := fun a ha x => by
    have := D.equivariant H ha x
    rwa [hη a ha, one_mul, one_mul, add_comm] at this
  have hreal : ∀ a ∈ S, a.im = 0 := by
    intro a ha
    by_contra him
    obtain ⟨x₀, -, hx₀⟩ := strip_max D.dv.continuous.norm (fun x => by rw [hper 1 H.partC.one])
        (abs_nonneg a.im)
    refine D.not_affine H (C := ‖v x₀‖) fun x => ?_
    have h1 : v (x + ((-⌊x.im / a.im⌋ : ℤ) : ℂ) * a) = v x := hper _ (hint _ a ha) x
    rw [← h1]
    have h2 : |(x + ((-⌊x.im / a.im⌋ : ℤ) : ℂ) * a).im| ≤ |a.im| := by
      have h3 : (x + ((-⌊x.im / a.im⌋ : ℤ) : ℂ) * a).im = Int.fract (x.im / a.im) * a.im := by
        rw [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
            add_zero, Int.fract, sub_mul, div_mul_cancel₀ _ him]
        push_cast; ring
      rw [h3, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
    refine (hx₀ _ h2).trans ?_
    have := norm_nonneg (v x₀); have := norm_nonneg x
    nlinarith
  ext a
  constructor
  · intro ha
    have h1 : a + ((-⌊a.re⌋ : ℤ) : ℂ) * 1 ∈ S := hadd _ ha _ (hint _ 1 H.partC.one)
    have h2 : a + ((-⌊a.re⌋ : ℤ) : ℂ) * 1 = ((Int.fract a.re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [mul_one, Complex.add_re, Complex.intCast_re, Int.cast_neg, Complex.ofReal_re]; exact
          (sub_eq_add_neg _ _).symm
      · simp [hreal a ha]
    by_contra hne
    have h3 : a + ((-⌊a.re⌋ : ℤ) : ℂ) * 1 ≠ 0 := fun h => hne ⟨⌊a.re⌋,
        by push_cast at h; linear_combination -h⟩
    have h4 := H.partC.sep _ h1 0 H.partC.zero h3
    rw [sub_zero, h2, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)] at h4
    linarith [Int.fract_lt_one a.re]
  · rintro ⟨n, rfl⟩
    simpa using hint n 1 H.partC.one

/-- the integral over a ball of the reflected function -/
lemma ball_neg {E : ℂ → ℝ} {r : ℝ} (h : IntegrableOn E (ball 0 r)) :
    IntegrableOn (fun x => E (-x)) (ball 0 r) ∧ ∫ x in ball 0 r, E (-x) = ∫ x in ball 0 r, E x := by
  have hpre : (fun x : ℂ => -x) ⁻¹' ball 0 r = ball 0 r := by ext x; simp
  have hm : MeasurePreserving (fun x : ℂ => -x) volume volume := Measure.measurePreserving_neg
      volume
  have he : MeasurableEmbedding (fun x : ℂ => -x) := (MeasurableEquiv.neg ℂ).measurableEmbedding
  have h1 := (hm.integrableOn_comp_preimage he (f := E) (s := ball 0 r)).2 h
  have h2 := hm.setIntegral_preimage_emb he E (ball 0 r)
  rw [hpre] at h1 h2
  exact ⟨h1, h2⟩

/-- **(A.23) to (A.25)**: the marks are the integers, `v² Q_* = 1`, and `1 - v' = κ v` with a
constant `κ ≠ 0`. -/
theorem Disp.final (H : Stat 𝒰 B j S η C₀) (D : Disp 𝒰 B j S v Q) :
    S = ZZ ∧ (∀ x ∉ ZZ, v x ^ 2 * Q x = 1) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x, 1 - deriv v x = κ * v x := by
  have hSZ := D.eq_ZZ H
  subst hSZ
  have hη : η 1 = 1 := H.partC.infinite (D.infinite H) 1 H.partC.one
  have hvp : ∀ x, v (x + 1) = v x := fun x => by
    have := D.equivariant H H.partC.one x
    rwa [hη, one_mul, one_mul, add_comm] at this
  have hQp : ∀ x ∉ ZZ, Q (x + 1) = Q x := fun x hx => by
    have := D.invariant H H.partC.one hx
    rwa [hη, one_mul, one_pow, mul_one, add_comm] at this
  have hQd := D.nrm.diff
  obtain ⟨K, hK, hgr⟩ := D.nrm.growth
  obtain ⟨h, hh, hhQ, hh0, -⟩ := D.pole
  obtain ⟨A₀, A₁, A₂, hA, hQ⟩ := Q_form hQd hQp hK (fun x hx => by
    have := hgr x (im_ne_ZZ fun h => by rw [h, abs_zero] at hx; linarith) 1 one_pos le_rfl (by
      rintro s ⟨n, rfl⟩
      refine hx.trans ?_
      have := Complex.abs_im_le_norm (x - (n : ℂ))
      simpa using this)
    simpa using this) hh hhQ hh0
  have hAne : A₀ + A₁ + A₂ ≠ 0 := by rw [hA]; simp [Real.pi_ne_zero]
  obtain ⟨s, hs, hsS⟩ := D.exists_S0 H
  obtain ⟨θ, hθ, hare⟩ := D.area H
  have hdens : Dense ZZᶜ := countable_ZZ.dense_compl ℝ
  have hsp : ∀ x, s (x + 1) = s x := by
    have : (fun x => s (x + 1)) = s := Continuous.ext_on hdens (hs.continuous.comp (by fun_prop))
        hs.continuous fun x hx => by
      have hx1 : x + 1 ∉ ZZ := fun h => hx ((add_int_mem 1).1 (by simpa using h))
      have := SS_equivariant (a := 1) (e := 1) isClosed_ZZ D.dv hQd one_ne_zero (fun x => by
          rw [one_mul, one_mul, add_comm]; exact hvp x)
        (fun x hx => ⟨by rw [one_mul, add_comm]; exact fun h => hx ((add_int_mem 1).1 (by simpa
            using h)), by rw [one_mul, one_pow, mul_one, add_comm]; exact hQp x hx⟩) hx
      change s (x + 1) = s x
      rw [hsS _ hx1, hsS _ hx, ← this, one_mul, one_pow, mul_one, add_comm]
    exact congrFun this
  have hint : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s x) (Q x)) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s x) (Q x) ≤ (4 * r + 7) * (2 * π) := fun r hr =>
    ⟨(hare s hs hsS r hr).1, (hare s hs hsS r hr).2.trans (by gcongr; exact cnt_ZZ hr)⟩
  obtain ⟨⟨y₁, M₁, hb₁⟩, hz₁, hl₁⟩ := upper_concl hs hsp hQp hAne hQ hθ hint
  -- the lower end
  have hnZ : ∀ x : ℂ, -x ∈ ZZ ↔ x ∈ ZZ := fun x => ⟨by
    rintro ⟨n, hn⟩; exact ⟨-n, by have hn : (n : ℂ) = -x := hn; push_cast; rw [hn, neg_neg]⟩, by
    rintro ⟨n, hn⟩; exact ⟨-n, by have hn : (n : ℂ) = x := hn; push_cast; rw [hn]⟩⟩
  have hint' : ∀ r : ℝ, 0 ≤ r → IntegrableOn (fun x => Ed θ (s (-x)) (Q (-x))) (ball 0 r) ∧
      ∫ x in ball 0 r, Ed θ (s (-x)) (Q (-x)) ≤ (4 * r + 7) * (2 * π) := fun r hr => by
    obtain ⟨h1, h2⟩ := hint r hr
    obtain ⟨h3, h4⟩ := ball_neg h1
    exact ⟨h3, h4.trans_le h2⟩
  obtain ⟨⟨y₂, M₂, hb₂⟩, hz₂, hl₂⟩ := upper_concl (s := fun x => s (-x)) (Q := fun x => Q (-x))
      (A₀ := A₂) (A₁ := A₁) (A₂ := A₀)
    (hs.comp differentiable_neg) (fun x => by
      show s (-(x + 1)) = s (-x)
      rw [← hsp (-(x + 1))]; congr 1; ring)
    (fun x hx => by
      show Q (-(x + 1)) = Q (-x)
      have h1 : -(x + 1) ∉ ZZ := fun h => hx ((add_int_mem 1).1 (by simpa using (hnZ (x + 1)).1 h))
      rw [← hQp _ h1]; congr 1; ring)
    (by rw [show A₂ + A₁ + A₀ = A₀ + A₁ + A₂ by ring]; exact hAne) (fun x hx => by
      show Q (-x) * _ = _
      have h1 := hQ (-x) (fun h => hx ((hnZ x).1 h))
      have hW := WW_ne x
      have h2 : WW (-x) = (WW x)⁻¹ := by rw [WW, WW, ← Complex.exp_neg]; congr 1; ring
      rw [h2] at h1
      field_simp at h1
      linear_combination h1) hθ hint'
  -- `s` is constant
  have hsc : ∀ x, s x = s 0 := by
    obtain ⟨x₀, -, h0⟩ := strip_max hs.continuous.norm (fun x => by rw [hsp]) (le_max_right (max
        y₁ y₂) 0)
    refine fun x => hs.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨max (max M₁ M₂)
        ‖s x₀‖, ?_⟩) x 0
    rintro _ ⟨x, rfl⟩
    rcases le_total |x.im| (max (max y₁ y₂) 0) with h1 | h1
    · exact (h0 x h1).trans (le_max_right _ _)
    · rcases le_total 0 x.im with h2 | h2
      · rw [abs_of_nonneg h2] at h1
        exact (hb₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans h1)).trans ((le_max_left _
            _).trans (le_max_left _ _))
      · rw [abs_of_nonpos h2] at h1
        have := hb₂ (-x) (by rw [neg_im]; exact ((le_max_right _ _).trans
            (le_max_left _ _)).trans h1)
        simp only [neg_neg] at this
        exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h0 : A₀ = 0 ∨ A₂ = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨u₁, a₁, ha₁, hq₁⟩ := hl₁ hne.1
    obtain ⟨u₂, a₂, ha₂, hq₂⟩ := hl₂ hne.2
    obtain ⟨C, hC⟩ := vert_growth (σ := s 0) (a := min a₁ a₂) (Y := max (max u₁ u₂) 1)
        D.dv hvp hQd hQp
      (fun x hx => by rw [← hsS x hx, hsc x]) (lt_min ha₁ ha₂) (le_max_right _ _) fun x hx => by
        rcases le_total 0 x.im with h2 | h2
        · rw [abs_of_nonneg h2] at hx
          exact (min_le_left _ _).trans (hq₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans
              hx))
        · rw [abs_of_nonpos h2] at hx
          have := hq₂ (-x) (by rw [neg_im]; exact ((le_max_right _ _).trans
              (le_max_left _ _)).trans hx)
          simp only [neg_neg] at this
          exact (min_le_right _ _).trans this
    exact D.not_affine H hC
  have hσ : s 0 = 0 := by
    rcases h0 with h0 | h0
    · exact hz₁ h0 _ hsc
    · exact hz₂ h0 _ fun x => hsc (-x)
  have h1 := D.sq_eq_one H fun x hx => by rw [← hsS x hx, hsc x, hσ]
  exact ⟨rfl, h1, classify D.dv D.one hA hQ h1 h0⟩

end intcase3

section stepF

/-- continuous convergence to a constant is uniform on compact sets -/
lemma uniform_of_compact {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {κ : ℂ} {K : Set ℂ}
    (hK : IsCompact K)
    (h : ∀ a ∈ K, Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 a) (𝓝 κ)) {ε : ℝ} (hε : 0 < ε)
        : ∀ᶠ n in l, ∀ x ∈ K, ‖F n x - κ‖ ≤ ε := by
  refine hK.induction_on (p := fun K => ∀ᶠ n in l, ∀ x ∈ K, ‖F n x - κ‖ ≤ ε) (by simp)
      (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => by filter_upwards [hs, ht] with n h1 h2 x hx using hx.elim (h1 x) (h2 x))
        fun a ha => ?_
  have h1 := Metric.tendsto_nhds.1 (h a ha) ε hε
  obtain ⟨p1, hp1, p2, hp2, h2⟩ := eventually_prod_iff.1 h1
  exact ⟨{x | p2 x}, mem_nhdsWithin_of_mem_nhds hp2, hp1.mono fun n hn x hx => by
      rw [← dist_eq_norm]; exact (h2 hn hx).le⟩

/-- continuous convergence to a continuous function is locally uniform -/
lemma tlu_of_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} (hg : Continuous g)
    (h : ∀ a, Tendsto (fun z : ι × ℂ => F z.1 z.2) (l ×ˢ 𝓝 a) (𝓝 (g a))) :
        TendstoLocallyUniformlyOn F g l univ := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε a _
  obtain ⟨p1, hp1, p2, hp2, h2⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 (h a) (ε / 2)
      (half_pos hε))
  refine ⟨{x | p2 x} ∩ {x | dist (g x) (g a) < ε / 2}, mem_nhdsWithin_of_mem_nhds (inter_mem hp2
      (Metric.tendsto_nhds.1 (hg.tendsto a) _ (half_pos hε))),
    hp1.mono fun n hn x hx => ?_⟩
  have h3 : dist (F n x) (g a) < ε / 2 := h2 hn hx.1
  have h4 : dist (g x) (g a) < ε / 2 := hx.2
  have := dist_triangle_right (g x) (F n x) (g a)
  linarith

section one
variable {c : ℂ} {p : ℕ} [NeZero p]

/-- **The entire function `(f^p(z) - z) Q(z) (μ - (f^p)'(z))`**: the poles of `Q` cancel. -/
lemma exists_H (B : Cycle c p) : ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
    ∀ z ∉ pts B, H z = ((f c)^[p] z - z) * B.Q z * (B.mult - deriv (f c)^[p] z) := by
  have hd : Differentiable ℂ (f c)^[p] := (Quad.differentiable_f c).iterate p
  have hdd : Differentiable ℂ (deriv (f c)^[p]) := (hd.contDiff (n := 2)).differentiable_deriv_two
  have hF : Differentiable ℂ fun z => (f c)^[p] z - z := hd.sub differentiable_id
  have hE : Differentiable ℂ fun z => B.mult - deriv (f c)^[p] z := (differentiable_const _).sub hdd
  refine entire_ext (S := pts B) (pts_finite B).isClosed (F := fun z => ((f c)^[p] z - z)
      * B.Q z * (B.mult - deriv (f c)^[p] z)) (fun z hz =>
    (((hF z).mul (differentiableAt_Q B hz)).mul (hE z)).differentiableWithinAt) ?_
  rintro b ⟨i, rfl⟩
  have an : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → AnalyticAt ℂ (dslope g (B.b i)) (B.b i) := fun hg =>
    Differentiable.analyticAt (differentiableOn_univ.1 ((Complex.differentiableOn_dslope
        univ_mem).2 hg.differentiableOn)) _
  set R : ℂ → ℂ := fun z => ∑ k ∈ Finset.univ.erase i, (1 / (z - B.b k) ^ 2 + B.a k / (z - B.b k))
  have hR : AnalyticAt ℂ R (B.b i) := by
    refine Finset.analyticAt_fun_sum (f := fun k z => 1 / (z - B.b k) ^ 2 + B.a k / (z - B.b k))
        _ fun k hk => ?_
    have h1 : B.b i - B.b k ≠ 0 := sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hk) (B.inj h).symm
    have h2 : AnalyticAt ℂ (fun z => z - B.b k) (B.b i) := by fun_prop
    have h3 : AnalyticAt ℂ (fun z => 1 / (z - B.b k) ^ 2) (B.b i) := AnalyticAt.fun_div
        analyticAt_const (h2.fun_pow 2) (pow_ne_zero 2 h1)
    have h4 : AnalyticAt ℂ (fun z => B.a k / (z - B.b k)) (B.b i) := AnalyticAt.fun_div
        analyticAt_const h2 h1
    exact h3.fun_add h4
  refine ⟨fun z => dslope (fun z => (f c)^[p] z - z) (B.b i) z * (1 + B.a i * (z - B.b i)
      + (z - B.b i) ^ 2 * R z) *
    dslope (fun z => B.mult - deriv (f c)^[p] z) (B.b i) z, ?_, ?_⟩
  · have h2 : AnalyticAt ℂ (fun z => 1 + B.a i * (z - B.b i) + (z - B.b i) ^ 2 * R z) (B.b i) :=
      by fun_prop
    exact ((an hF).fun_mul h2).fun_mul (an hE)
  · have hfin : (pts B \ {B.b i}).Finite := (pts_finite B).subset sdiff_subset
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with z hz hz2
    have hz : z ≠ B.b i := hz
    have hz0 := sub_ne_zero.2 hz
    refine ⟨fun h => hz2 ⟨h, hz⟩, ?_⟩
    have e1 := sub_smul_dslope (fun z => (f c)^[p] z - z) (B.b i) z
    have e2 := sub_smul_dslope (fun z => B.mult - deriv (f c)^[p] z) (B.b i) z
    simp only [B.iterate_period, sub_self, sub_zero, smul_eq_mul, (B.hasDerivAt_return i).deriv]
        at e1 e2
    have e3 : B.Q z = 1 / (z - B.b i) ^ 2 + B.a i / (z - B.b i) + R z := by
      rw [Cycle.Q, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    change ((f c)^[p] z - z) * B.Q z * (B.mult - deriv (f c)^[p] z) = _
    rw [← e1, ← e2, e3]
    field_simp

lemma sum_shift_zero {p : ℕ} (g : ℕ → ℂ) (hg : ∀ k, g (k + p) = g k) (j : ℕ) :
    ∑ k ∈ Finset.range p, (g (k + j) - g k) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun k => g (k + j)) p
    have h2 := Finset.sum_range_succ' (fun k => g (k + j)) p
    have h3 : g (p + j) = g (0 + j) := by rw [zero_add, add_comm]; exact hg j
    rw [h2, h3] at h1
    have h4 := add_right_cancel h1
    rw [← h4]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring

/-- the function `H` in the coordinate `Ψ_k` -/
lemma H_coord {B : Cycle c p} {j : ℕ} (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hj : ell B j ≠ 0)
    (k : ℕ) {H : ℂ → ℂ}
    (hH : ∀ z ∉ pts B, H z = ((f c)^[p] z - z) * B.Q z * (B.mult - deriv (f c)^[p] z)) {x : ℂ}
        (hx : Psi B j k x ∉ pts B) :
    lm B j k * H (Psi B j k x) / (B.mult - 1) ^ 2 =
      (Gk B j k x - x) / (B.mult - 1) * Pk B j k x * (1 - deriv (fun x => (Gk B j k x - x)
          / (B.mult - 1)) x) := by
  have hl := lm_ne B h0 hj k
  have hδ := sub_ne_zero.2 h1
  have e1 : (f c)^[p] (Psi B j k x) - Psi B j k x = lm B j k * (Gk B j k x - x) := by
    have h2 := Psi_PsiI B h0 hj k ((f c)^[p] (Psi B j k x))
    rw [← h2]
    simp only [Gk, Psi]; ring
  have hPsi : HasDerivAt (Psi B j k) (lm B j k) x := by
    have := ((hasDerivAt_id' x).const_mul (lm B j k)).const_add (pt B k)
    rwa [mul_one] at this
  have hG : HasDerivAt (Gk B j k) (deriv (f c)^[p] (Psi B j k x)) x := by
    have h2 : HasDerivAt (fun x => (f c)^[p] (Psi B j k x)) (deriv (f c)^[p] (Psi B j k x)
        * lm B j k) x :=
      HasDerivAt.comp x (((Quad.differentiable_f c).iterate p) _).hasDerivAt hPsi
    have h3 := (h2.sub_const (pt B k)).div_const (lm B j k)
    rwa [mul_div_cancel_right₀ _ hl] at h3
  have e2 : deriv (fun x => (Gk B j k x - x) / (B.mult - 1)) x = (deriv (f c)^[p] (Psi B j k x)
      - 1) / (B.mult - 1) :=
    ((hG.fun_sub (hasDerivAt_id' x)).div_const _).deriv
  rw [hH _ hx, e1, e2, Pk]
  field_simp
  ring

lemma differentiable_Gk (B : Cycle c p) (j k : ℕ) : Differentiable ℂ (Gk B j k) := by
  have h1 : Differentiable ℂ fun x => (f c)^[p] (Psi B j k x) := ((Quad.differentiable_f
      c).iterate p).comp (differentiable_Psi B k)
  exact (h1.sub_const _).div_const _

end one

variable {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)] {B : ∀ n, Cycle (c n) (p n)} {j : ℕ → ℕ}
    {𝒰 : Ultrafilter ℕ} {S : Set ℂ}
  {η : ℂ → ℂ} {C₀ : ℝ} {v Q : ℂ → ℂ}

/-- on a compact set disjoint from the limit of the marks there are eventually no marks -/
lemma Stat.off_marks (H : Stat 𝒰 B j ZZ η C₀) {k : ℕ → ℕ} (hk : ∀ n, k n < p n) {a : ℂ}
    (ha : ‖a‖ = 3 / 2) :
    ∀ᶠ z in (𝒰 : Filter ℕ) ×ˢ 𝓝 a, Psi (B z.1) (j z.1) (k z.1) z.2 ∉ pts (B z.1) := by
  have h1 := (H.partC.conv 2 (1 / 8) (by norm_num)).prod_mk (ball_mem_nhds a (show (0 : ℝ)
      < 1 / 8 by norm_num))
  filter_upwards [h1] with z hz hmem
  obtain ⟨h2, h3⟩ := hz
  have h3 : ‖z.2 - a‖ < 1 / 8 := by rwa [← dist_eq_norm]
  have h4 := norm_sub_norm_le z.2 a
  have h5 := norm_sub_norm_le a z.2
  rw [norm_sub_rev] at h5
  obtain ⟨y, ⟨m, rfl⟩, hy⟩ := (h2 (k z.1) (hk z.1)).1 z.2 ⟨_, hmem, PsiI_Psi (B z.1) (H.m0 z.1)
      (H.ell_ne z.1) (k z.1) z.2⟩ (by linarith)
  have h6 := norm_sub_norm_le z.2 (m : ℂ)
  have h7 := norm_sub_norm_le (m : ℂ) z.2
  rw [norm_sub_rev] at h7
  have hy : ‖z.2 - (m : ℂ)‖ ≤ 1 / 8 := hy
  have h8 : ‖(m : ℂ)‖ = ((|m| : ℤ) : ℝ) := by rw [Complex.norm_intCast]; push_cast; rfl
  have h9 : (1 : ℝ) < ((|m| : ℤ) : ℝ) := by rw [← h8]; linarith
  have h10 : ((|m| : ℤ) : ℝ) < 2 := by rw [← h8]; linarith
  have h11 : (1 : ℤ) < |m| := by exact_mod_cast h9
  have h12 : |m| < 2 := by exact_mod_cast h10
  omega

/-- **The increments of the primitive.** -/
lemma Disp.increment (H : Stat 𝒰 B j ZZ η C₀) (D : Disp 𝒰 B j ZZ v Q) (hvQ : ∀ x ∉ ZZ,
    v x ^ 2 * Q x = 1) {κ : ℂ} (hκ : κ ≠ 0)
    (hκv : ∀ x, 1 - deriv v x = κ * v x) {h P : ℕ → ℂ → ℂ} (hd : ∀ n, Differentiable ℂ (h n))
    (hh : ∀ n, ∀ z ∉ pts (B n), h n z = ((f (c n))^[p n] z - z) * (B n).Q z * ((B n).mult
        - deriv (f (c n))^[p n] z))
    (hP : ∀ n z, HasDerivAt (P n) (h n z) z) {k : ℕ → ℕ} (hk : ∀ n, k n < p n) :
    ∀ᶠ n in 𝒰, ‖(P n (pt (B n) (k n + j n)) - P n (pt (B n) (k n))) / ((B n).mult - 1)
        ^ 2 - κ‖ ≤ ‖κ‖ / 2 := by
  have hκ0 := norm_pos_iff.2 hκ
  set U : ℕ → ℂ → ℂ := fun n x => lm (B n) (j n) (k n) * h n (Psi (B n) (j n) (k n) x)
      / ((B n).mult - 1) ^ 2
  set V : ℕ → ℂ → ℂ := fun n x => (Gk (B n) (j n) (k n) x - x) / ((B n).mult - 1)
  have hV := fun a => D.at_k H (fun n => (hk n).le) a
  have hVd : ∀ n, Differentiable ℂ (V n) := fun n => ((differentiable_Gk _ _ _).sub
      differentiable_id).div_const _
  have hV' : ∀ a, Tendsto (fun z : ℕ × ℂ => deriv (V z.1) z.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 a)
      (𝓝 (deriv v a)) := fun a =>
    tlu_tendsto isOpen_univ ((tlu_of_tendsto (F := V) D.dv.continuous hV).deriv
        (Eventually.of_forall fun n => (hVd n).differentiableOn) isOpen_univ)
      (D.dv.differentiableOn.deriv isOpen_univ).continuousOn (mem_univ a)
  have hUd : ∀ n, Differentiable ℂ (U n) := fun n => (((hd n).comp (differentiable_Psi (B
      n) (k n))).const_mul _).div_const _
  have hU : ∀ a ∈ sphere (0 : ℂ) (3 / 2), Tendsto (fun z : ℕ × ℂ => U z.1 z.2)
      ((𝒰 : Filter ℕ) ×ˢ 𝓝 a) (𝓝 κ) := fun a ha => by
    rw [mem_sphere_zero_iff_norm] at ha
    have haZ : a ∉ ZZ := by
      rintro ⟨m, rfl⟩
      have h1 : ‖(m : ℂ)‖ = 3 / 2 := ha
      rw [Complex.norm_intCast, ← Int.cast_abs] at h1
      have h2 : ((2 * |m| : ℤ) : ℝ) = (3 : ℤ) := by push_cast; push_cast at h1; linarith
      have h3 : 2 * |m| = 3 := by exact_mod_cast h2
      omega
    have h1 := ((hV a).mul (D.Pk_lim H (fun n => (hk n).le) haZ)).mul ((hV' a).const_sub 1)
    have h2 : v a * Q a * (1 - deriv v a) = κ := by rw [hκv]; linear_combination κ * hvQ a haZ
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [H.off_marks hk ha] with z hz
    exact (H_coord (H.m0 z.1) (H.m1 z.1) (H.ell_ne z.1) (k z.1) (hh z.1) hz).symm
  filter_upwards [uniform_of_compact (isCompact_sphere 0 (3 / 2)) hU (show 0 < ‖κ‖ / 4 by
      positivity), H.good 1 (1 / 8) (by norm_num)] with n h1 h2
  have h3 : ∀ x ∈ closedBall (0 : ℂ) (3 / 2), ‖U n x - κ‖ ≤ ‖κ‖ / 4 := fun x hx => by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun x => U n x - κ) (U :=
        ball 0 (3 / 2)) isBounded_ball
      ((hUd n).sub_const κ).diffContOnCl (fun y hy => h1 y ?_) ?_
    · rwa [frontier_ball _ (by norm_num)] at hy
    · rwa [closure_ball _ (by norm_num)]
  set e := PsiI (B n) (j n) (k n) (pt (B n) (k n + j n))
  have he : ‖e - 1‖ ≤ 1 / 8 := by
    have h4 := h2.T_near (k n) (hk n).le 1 (by simp)
    rw [TT, Psi_one, iter_pt, add_comm (j n)] at h4
    exact h4
  have he2 : ‖e‖ ≤ 9 / 8 := by
    have := norm_sub_norm_le e 1
    rw [norm_one] at this; linarith
  have hg : ∀ x, HasDerivAt (fun x => P n (Psi (B n) (j n) (k n) x) / ((B n).mult - 1)
      ^ 2 - κ * x) (U n x - κ) x := fun x => by
    have hPsi : HasDerivAt (Psi (B n) (j n) (k n)) (lm (B n) (j n) (k n)) x := by
      have := ((hasDerivAt_id' x).const_mul (lm (B n) (j n) (k n))).const_add (pt (B n) (k n))
      rwa [mul_one] at this
    have h5 : HasDerivAt (fun x => P n (Psi (B n) (j n) (k n) x)) (h n (Psi (B n) (j n)
        (k n) x) * lm (B n) (j n) (k n)) x :=
      HasDerivAt.comp x (hP n _) hPsi
    refine ((h5.div_const (((B n).mult - 1) ^ 2)).fun_sub ((hasDerivAt_id' x).const_mul
        κ)).congr_deriv ?_
    simp only [U]; rw [mul_one, mul_comm (h n _)]
  have h6 := (convex_closedBall (0 : ℂ) (3 /
      2)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x hx => (hg x).hasDerivWithinAt) h3
    (mem_closedBall_self (by norm_num)) (show e ∈ closedBall (0 : ℂ) (3 / 2)
        by rw [mem_closedBall_zero_iff]; linarith)
  rw [Psi_PsiI (B n) (H.m0 n) (H.ell_ne n), Psi_zero, sub_zero, mul_zero, sub_zero] at h6
  have h7 : (P n (pt (B n) (k n + j n)) - P n (pt (B n) (k n))) / ((B n).mult - 1) ^ 2 - κ =
      (P n (pt (B n) (k n + j n)) / ((B n).mult - 1) ^ 2 - κ * e - P n (pt (B n) (k n))
          / ((B n).mult - 1) ^ 2) + κ * (e - 1) := by ring
  rw [h7]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h8 : ‖κ‖ / 4 * ‖e‖ ≤ ‖κ‖ / 4 * (9 / 8) := by gcongr
  have h9 : ‖κ‖ * ‖e - 1‖ ≤ ‖κ‖ * (1 / 8) := by gcongr
  linarith

/-- **The end of the proof of Proposition A.3**: the situation `Stat` is impossible. -/
theorem Stat.false (H : Stat 𝒰 B j S η C₀) : False := by
  classical
  obtain ⟨v, Q, D⟩ := exists_disp H
  obtain ⟨hS, hvQ, κ, hκ, hκv⟩ := D.final H
  subst hS
  have hκ0 := norm_pos_iff.2 hκ
  choose h hd hh using fun n => exists_H (B n)
  choose P hP using fun n => (hd n).isExactOn_univ
  have hP : ∀ n z, HasDerivAt (P n) (h n z) z := fun n z => hP n z (mem_univ z)
  set W : ℕ → ℕ → ℂ := fun n k => (P n (pt (B n) (k + j n)) - P n (pt (B n) k)) / ((B n).mult - 1)
      ^ 2
  have key : ∀ᶠ n in 𝒰, ∀ k < p n, ‖W n k - κ‖ ≤ ‖κ‖ / 2 := by
    by_contra hne
    rw [← Ultrafilter.eventually_not] at hne
    set k : ℕ → ℕ := fun n => if h : ∃ k < p n, ¬ ‖W n k - κ‖ ≤ ‖κ‖ / 2 then h.choose else 0
    have hk : ∀ n, k n < p n := fun n => by
      simp only [k]
      split_ifs with h1
      · exact h1.choose_spec.1
      · exact Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨n, h1, h2⟩ := (hne.and (D.increment H hvQ hκ hκv hd hh hP hk)).exists
    push Not at h1
    have h3 : ∃ k < p n, ¬ ‖W n k - κ‖ ≤ ‖κ‖ / 2 := by obtain ⟨k, a, b⟩ := h1; exact ⟨k, a,
        not_le.2 b⟩
    have h4 : k n = h3.choose := by simp only [k]; rw [dite_eq_left h3]
    have h5 := h3.choose_spec.2
    rw [← h4] at h5
    exact h5 h2
  obtain ⟨n, hn⟩ := key.exists
  have h1 : ∑ k ∈ Finset.range (p n), W n k = 0 := by
    have h2 := sum_shift_zero (p := p n) (fun k => P n (pt (B n) k)) (fun k => by rw [pt_add_p])
        (j n)
    simp only [W]
    rw [← Finset.sum_div, h2, zero_div]
  have h2 : ‖∑ k ∈ Finset.range (p n), (W n k - κ)‖ ≤ p n * (‖κ‖ / 2) := by
    refine (norm_sum_le_of_le _ fun k hk => hn k (Finset.mem_range.1 hk)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_range, zero_sub, norm_neg,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h2
  have h3 : (0 : ℝ) < p n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (p n))
  nlinarith

end stepF

open Cusp (Uniformization)

section assembly

section one
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Cycle c p)

lemma shift_dmult (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hd : B.dmult = 0) (t : ZMod p)
    : (B.shift t).dmult = 0 := by
  have hm : (B.shift t).mult = B.mult := B.shift_mult t
  have e1 := ((B.shift t).lemma_6_1_b (by rwa [hm]) (by rwa [hm])).1
  have e2 := (B.lemma_6_1_b h0 h1).1
  have e3 : ∑ i, (B.shift t).a i = ∑ i, B.a i := by
    have : ∀ i, (B.shift t).a i = B.a (i + t) := fun i => by rw [Cycle.a, Cycle.a, hm]; rfl
    simp only [this]
    exact Equiv.sum_comp (Equiv.addRight t) B.a
  rw [e3, e2, hd, hm, zero_div, eq_comm, div_eq_zero_iff] at e1
  exact e1.resolve_right h0

lemma ratioLe_of_ratio (hp : 2 ≤ p) (h0 : B.mult ≠ 0) {K : ℝ} (h : B.ratio ≤ K) : RatioLe B K := by
  obtain ⟨i, hi⟩ := B.exists_rad
  have hr := B.rad_pos h0
  have hne : ((fun u : ZMod p × ZMod p => max ‖B.b u.1‖ ‖B.b u.2‖) '' {u | u.1 ≠ u.2}).Nonempty :=
      by
    refine ⟨_, ⟨((0 : ℕ), (1 : ℕ)), fun h => ?_, rfl⟩⟩
    have h1 : ((0 : ℕ) : ZMod p) = (1 : ℕ) := h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h1
    omega
  obtain ⟨u, hu, hu2⟩ := hne.csInf_mem ((Set.toFinite _).image _)
  have hu2 : max ‖B.b u.1‖ ‖B.b u.2‖ = B.rad' := hu2
  have hK : B.rad' ≤ K * B.rad := by rwa [Cycle.ratio, div_le_iff₀ hr] at h
  have hmin : ∀ m, ‖B.b i‖ ≤ ‖B.b m‖ := fun m => by rw [hi]; exact B.rad_le m
  by_cases h1 : i = u.1
  · exact ⟨i, u.2, by rw [h1]; exact hu, hmin,
    by rw [hi]; exact ((le_max_right _ _).trans_eq hu2).trans hK⟩
  · exact ⟨i, u.1, h1, hmin, by rw [hi]; exact ((le_max_left _ _).trans_eq hu2).trans hK⟩

lemma exists_closest (hp : 2 ≤ p) : ∃ (t : ZMod p) (j : ℕ), Closest (B.shift t) j ∧ ell (B.shift
    t) j ≠ 0 := by
  have hne : (Finset.univ.filter fun u : ZMod p × ZMod p => u.1 ≠ u.2).Nonempty := by
    refine ⟨((0 : ℕ), (1 : ℕ)), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩⟩
    have h1 : ((0 : ℕ) : ZMod p) = (1 : ℕ) := h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h1
    omega
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun u : ZMod p × ZMod p => ‖B.b u.1 - B.b
      u.2‖) hne
  have hu : u.1 ≠ u.2 := (Finset.mem_filter.1 hu).2
  have hell : ell (B.shift u.2) (u.1 - u.2).val = B.b u.1 - B.b u.2 := by
    simp [ell, pt, Cycle.shift]
  refine ⟨u.2, (u.1 - u.2).val, fun i k hik => ?_, ?_⟩
  · rw [hell]
    exact hmin (i + u.2, k + u.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hik
        (add_right_cancel h)⟩)
  · rw [hell]; exact sub_ne_zero.2 fun h => hu (B.inj h)

lemma two_le_of_stat (h0 : B.mult ≠ 0) (h1 : B.mult ≠ 1) (hd : B.dmult = 0) : 2 ≤ p := by
  by_contra hlt
  have h5 := NeZero.one_le (n := p)
  have key : ∀ (q : ℕ) (_ : NeZero q) (B' : Cycle c q), q = 1 → B'.mult ≠ 0 → B'.mult ≠ 1 →
      B'.dmult ≠ 0 := by
    rintro q _ B' rfl a b
    exact Quad.dmult_ne_zero_one B' a b
  exact key p inferInstance B (by omega) h0 h1 hd

lemma mult_bounds (h : ‖B.mult - 1‖ ≤ 1 / 2) : 1 / 2 ≤ ‖B.mult‖ ∧ ‖B.mult‖ ≤ 2 ∧ B.mult ≠ 0 := by
  have h1 := norm_sub_norm_le (1 : ℂ) B.mult
  have h2 := norm_sub_norm_le B.mult 1
  rw [norm_one, norm_sub_rev] at h1; rw [norm_one] at h2
  refine ⟨by linarith, by linarith, fun h0 => ?_⟩
  rw [h0, zero_sub, norm_neg, norm_one] at h; linarith

end one

lemma tendsto_of_lt {μ : ℕ → ℂ} (h : ∀ n : ℕ, ‖μ n - 1‖ < 1 / ((n : ℝ) + 2)) : Tendsto μ atTop (𝓝
    1) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    push_cast; ring
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => (h n).le) hε)

lemma one_div_le_half (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le <;> linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **"The two smallest moduli are comparable"**, with constants independent of the period. -/
theorem ratio_bound (hU : Uniformization) : ∃ K η : ℝ, 1 ≤ K ∧ 0 < η ∧ ∀ (c : ℂ) (p : ℕ)
    [NeZero p] (B : Cycle c p),
    B.mult ≠ 1 → ‖B.mult - 1‖ < η → B.dmult = 0 → B.ratio ≤ K := by
  by_contra! H
  obtain ⟨A, T₀, hA, hT₀, hmodel⟩ := Crit.Big.return_model (S := 1) one_pos
  set T := max T₀ (max 20 (128 * A))
  have hT1 : 1 ≤ T := hT₀.trans (le_max_left _ _)
  obtain ⟨L₀, hL₀⟩ := Crit.big_of hU hT1
  have H' : ∀ n : ℕ, ∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B : Cycle c p), ‖B.mult - 1‖ < 1 / ((n : ℝ)
      + 2) ∧
      B.mult ≠ 1 ∧ B.dmult = 0 ∧ ‖B.b 0‖ = B.rad ∧ n + |L₀| ≤ B.ratio := fun n => by
    obtain ⟨c, p, hp, B, h1, h2, h3, h4⟩ := H (n + |L₀| + 1) (1 / ((n : ℝ) + 2))
        (by linarith [abs_nonneg L₀, Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    obtain ⟨t, ht⟩ := B.exists_rad
    have h0 := (mult_bounds B (h2.le.trans (one_div_le_half n))).2.2
    refine ⟨c, p, hp, B.shift t, by rwa [B.shift_mult], by rwa [B.shift_mult], shift_dmult B h0 h1
        h3 t, ?_, ?_⟩
    · rw [B.shift_rad, ← ht]; simp [Cycle.shift]
    · rw [B.shift_ratio]; linarith
  choose c p hp B h1 h2 h3 h4 h5 using H'
  have hb := fun n => mult_bounds (B n) ((h1 n).le.trans (one_div_le_half n))
  have hp2 := fun n => two_le_of_stat (B n) (hb n).2.2 (h2 n) (h3 n)
  refine stepA hU hA hmodel B h4 (tendsto_of_lt h1) h2 (fun n => (h1 n).le.trans (one_div_le_half
      n)) h3 (T := T) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
        (fun n => ?_) fun T' hT' => ?_
  · exact hL₀ _ _ (B n) (hp2 n) (h4 n) (hb n).2.1 (hb n).1 (by
    linarith [h5 n, le_abs_self L₀, Nat.cast_nonneg (α := ℝ) n])
  · obtain ⟨L₁, hL₁⟩ := Crit.big_of hU hT'
    obtain ⟨N, hN⟩ := exists_nat_ge L₁
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact hL₁ _ _ (B n) (hp2 n) (h4 n) (hb n).2.1 (hb n).1 (by linarith [h5 n, abs_nonneg L₀])

/-- **Proposition A.3** (cycles with multiplier close to `1` are not stationary). -/
theorem proposition_A_3 (hU : Uniformization) (hS : Near.Schottky) (RM : RiemannMapping) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p), 0 < ‖B.mult - 1‖ →
        ‖B.mult - 1‖ < η₀ →
      B.dmult ≠ 0 := by
  by_contra! H
  obtain ⟨K, η₁, hK, hη₁, hratio⟩ := ratio_bound hU
  have H' : ∀ n : ℕ, ∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B : Cycle c p) (j : ℕ), ‖B.mult - 1‖ < 1 /
      ((n : ℝ) + 2) ∧
      B.mult ≠ 1 ∧ B.dmult = 0 ∧ 2 ≤ p ∧ RatioLe B K ∧ Closest B j ∧ ell B j ≠ 0 := fun n => by
    have hpos : 0 < min (1 / ((n : ℝ) + 2)) η₁ := lt_min (by positivity) hη₁
    obtain ⟨c, p, hp, B, h1, h2, h3⟩ := H _ hpos ((min_le_left _ _).trans_lt ((one_div_le_half
        n).trans_lt (by norm_num)))
    have h1 : B.mult ≠ 1 := sub_ne_zero.1 (norm_pos_iff.1 h1)
    have h4 := h2.trans_le (min_le_left _ _)
    have h0 := (mult_bounds B (h4.le.trans (one_div_le_half n))).2.2
    have hp2 := two_le_of_stat B h0 h1 h3
    obtain ⟨t, j, h5, h6⟩ := exists_closest B hp2
    exact ⟨c, p, hp, B.shift t, j, by rwa [B.shift_mult], by rwa [B.shift_mult], shift_dmult B h0
        h1 h3 t, hp2,
      ratioLe_of_ratio _ hp2 (by rwa [B.shift_mult])
        (by rw [B.shift_ratio]; exact hratio c p B h1 (h2.trans_le (min_le_right _ _)) h3), h5, h6⟩
  choose c p hp B j h1 h2 h3 hp2 hL hcl hj using H'
  have hhalf := fun n => (h1 n).le.trans (one_div_le_half n)
  have hb := fun n => mult_bounds (B n) (hhalf n)
  have hμ := tendsto_of_lt h1
  have hG := stepB hU hp2 hμ h2 hhalf h3 hK hL hj hcl
  obtain ⟨hId, -, φ, hφ, S, η, hC⟩ := lemma_A_2 hU hS RM hp2 hμ hL hj hcl hG
  obtain ⟨ρ, C, hρ, -, hC1, hT⟩ := (cuspLemmas hU).l25 K hK
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hφ' := hφ.tendsto_atTop.mono_left h𝒰
  have hgood : ∀ L ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Good (B (φ n)) (j (φ n)) L ε := fun L ε hε =>
    hφ.tendsto_atTop.eventually (eventually_good (Eventually.of_forall fun n => ⟨(hb n).2.2,
        hj n⟩) hId L hε)
  have hLim : Lim atTop (fun n => B (φ n)) (fun n => j (φ n)) S :=
    ⟨hgood, fun n => hcl _, hC.closed, fun R ε hε => (hC.conv R ε hε).mono fun n h => h 0
        (Nat.pos_of_ne_zero (NeZero.ne _))⟩
  have hStat : Stat 𝒰 (fun n => B (φ n)) (fun n => j (φ n)) S (etaOf S) (C * (1 + 8 * C ^ 2 / ρ)) :=
    { two := fun n => hp2 _
      m0 := fun n => (hb _).2.2
      m1 := fun n => h2 _
      stat := fun n => h3 _
      ell_ne := fun n => hj _
      closest := fun n => hcl _
      lim := hμ.comp hφ'
      good := fun L ε hε => h𝒰 (hgood L ε hε)
      partC := partC (hLim.mono h𝒰)
      C_nonneg := by positivity
      coef := fun n i => coef_bound (hb _).2.2 (h2 _) (hp2 _) (hcl _) (hj _) hρ hC1
        (hT _ _ (B (φ n)) (hp2 _) (hb _).2.2 (hb _).2.1 (hL _)) i }
  exact hStat.false

/-- **Proposition A.3**, stated with an arbitrary holomorphic continuation `γ` of the cycle. -/
theorem proposition_A_3' (hU : Uniformization) (hS : Near.Schottky) (RM : RiemannMapping) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧ ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p), 0 < ‖B.mult - 1‖ →
        ‖B.mult - 1‖ < η₀ →
      (∃ γ, B.Continuation γ) ∧ ∀ γ, B.Continuation γ → deriv (fun c' => ∏ i, 2 * γ c' i) c ≠ 0 :=
          by
  obtain ⟨η₀, h0, h1, H⟩ := proposition_A_3 hU hS RM
  refine ⟨η₀, h0, h1, fun c p _ B h2 h3 => ?_⟩
  have h4 : B.mult ≠ 1 := sub_ne_zero.1 (norm_pos_iff.1 h2)
  have h5 : B.mult ≠ 0 := fun h => by rw [h, zero_sub, norm_neg, norm_one] at h3; linarith
  obtain ⟨γ, hγ, -⟩ := B.exists_continuation h4
  exact ⟨⟨γ, hγ⟩, fun γ hγ => by rw [← B.dmult_eq h5 h4 hγ]; exact H c p B h2 h3⟩

end assembly

end MLC.Ident
