/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NearRoot

/-! # The first variation of the return, [Jas26b, Proposition 15.6] -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Near

/-! ## Tools -/

/-- Cauchy's estimate and the mean value inequality. -/
lemma lip {h : ℂ → ℂ} {A B : ℝ} (hd : Differentiable ℂ h)
    (hb : ∀ y, ‖y‖ ≤ A + 1 → ‖h y‖ ≤ B) :
    (∀ y, ‖y‖ ≤ A → ‖deriv h y‖ ≤ B) ∧
      ∀ y z, ‖y‖ ≤ A → ‖z‖ ≤ A → ‖h y - h z‖ ≤ B * ‖y - z‖ :=
  by
  have h1 : ∀ y, ‖y‖ ≤ A → ‖deriv h y‖ ≤ B := fun y hy =>
    by
    have :=
      norm_deriv_le_of_forall_mem_sphere_norm_le (c := y) (R := 1) (C := B) one_pos
        hd.diffContOnCl
        (fun z hz =>
          hb z
            (by
              rw [mem_sphere_iff_norm] at hz
              have := norm_add_le (z - y) y; rw [sub_add_cancel] at this; linarith))
    simpa using this
  refine ⟨h1, fun y z hy hz => ?_⟩
  exact
    (convex_closedBall (0 : ℂ) A).norm_image_sub_le_of_norm_deriv_le (fun x _ => hd x)
      (fun x hx => h1 x (by simpa using hx)) (by simpa using hz) (by simpa using hy)

/-- The maximum principle and Schwarz's lemma in the variable `e^{s/k}`. -/
lemma cusp_bound {G : ℂ → ℂ} {Λ σ B : ℝ} {k : ℕ} (hk : 0 < k) (hσ : σ < Λ)
    (hG : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ G s)
    (hper : ∀ s : ℂ, s.re < Λ → G (s + 2 * π * I * k) = G s) {l : ℂ}
    (hl : Tendsto G (comap re atBot) (𝓝 l)) (hB : ∀ s : ℂ, s.re = σ → ‖G s‖ ≤ B) :
    ‖l‖ ≤ B ∧
      (∀ s : ℂ, s.re ≤ σ → ‖G s‖ ≤ B) ∧
        ∀ s : ℂ, s.re < σ → ‖G s - l‖ ≤ 2 * B * Real.exp ((s.re - σ) / k) :=
  by
  obtain ⟨g, hg, hg0, hgs⟩ := exists_cusp hk hG hper hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set R := Real.exp (σ / k)
  have hR : 0 < R := Real.exp_pos _
  have hRΛ : R < Real.exp (Λ / k) := Real.exp_lt_exp.2 (by gcongr)
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (Real.exp (Λ / k)) := closedBall_subset_ball hRΛ
  have hsph : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ B := fun z hz =>
    by
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ hR)
    have h1 : (k * log z : ℂ).re = σ := by
      rw [← ofReal_natCast, re_ofReal_mul, log_re, hz, Real.log_exp]; field_simp
    have h2 := hgs (k * log z) (by rw [h1]; exact hσ)
    rw [mul_div_cancel_left₀ _ hkc, exp_log hz0] at h2
    rw [h2]; exact hB _ h1
  have hcl : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ B := fun z hz =>
    by
    refine
      norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R) isBounded_ball ?_ ?_ ?_
    · exact (hg.mono (by rw [closure_ball _ hR.ne']; exact hsub)).diffContOnCl
    · rwa [frontier_ball _ hR.ne']
    · rwa [closure_ball _ hR.ne']
  have hns : ∀ s : ℂ, ‖exp (s / k)‖ = Real.exp (s.re / k) := fun s => by
    rw [norm_exp, div_natCast_re]
  refine ⟨hg0 ▸ hcl 0 (mem_closedBall_self hR.le), fun s hs => ?_, fun s hs => ?_⟩
  · rw [← hgs s (hs.trans_lt hσ)]
    exact hcl _ (by rw [mem_closedBall_zero_iff, hns]; exact Real.exp_le_exp.2 (by gcongr))
  · have hm : exp (s / k) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, hns]; exact Real.exp_lt_exp.2 (by gcongr)
    have :=
      osc (hg.mono (ball_subset_closedBall.trans hsub))
        (fun z hz => hcl z (ball_subset_closedBall hz)) hm
    rw [hgs s (hs.trans hσ), hg0, sub_zero, hns] at this
    refine this.trans (le_of_eq ?_)
    rw [sub_div, Real.exp_sub]; ring

lemma sum_shift {F : ℤ → ℂ} {n : ℕ} (hF : ∀ j, F (j + n) = F j) (h : ℕ) :
    ∑ j ∈ Finset.range n, F (j + h) = ∑ j ∈ Finset.range n, F j := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun j : ℕ => F (j + h)) n
    have h2 := Finset.sum_range_succ' (fun j : ℕ => F (j + h)) n
    have h3 : F (n + h) = F (((0 : ℕ) : ℤ) + h) := by rw [add_comm, hF]; simp
    rw [h1, h3] at h2
    have h4 := add_right_cancel h2
    rw [h4]; refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; push_cast; ring

/-- the limit `V(x) = (e^{2πix} - 1)/(2πi)` -/
noncomputable def Vinf (x : ℂ) : ℂ := (exp (2 * π * I * x) - 1) / (2 * π * I)

lemma two_pi_I_ne' : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

lemma hasDerivAt_Vinf (x : ℂ) : HasDerivAt Vinf (exp (2 * π * I * x)) x := by
  have h1 : HasDerivAt (fun x : ℂ => 2 * π * I * x) (2 * π * I) x := by
    simpa using (hasDerivAt_id' x).const_mul (2 * π * I : ℂ)
  have := (h1.cexp.sub_const 1).div_const (2 * π * I)
  rwa [mul_div_assoc, div_self two_pi_I_ne', mul_one] at this

lemma one_add_pow_exp {ι : Type*} {F : Filter ι} {k : ι → ℕ} {u : ι → ℂ} {t : ℂ}
    (hk : Tendsto k F atTop) (hu : Tendsto (fun i => k i * u i) F (𝓝 t)) :
    Tendsto (fun i => (1 + u i) ^ k i) F (𝓝 (exp t)) :=
  by
  have hkr : Tendsto (fun i => ((k i : ℂ))⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp hk
  have hu0 : Tendsto u F (𝓝 0) := by
    have := hkr.mul hu
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [hk.eventually_ge_atTop 1] with i hi
    have : (k i : ℂ) ≠ 0 := by exact_mod_cast (by omega : k i ≠ 0)
    field_simp
  have hsm : ∀ᶠ i in F, ‖u i‖ ≤ 1 / 2 :=
    by
    have := hu0.norm; rw [norm_zero] at this
    exact this.eventually_le_const (by norm_num)
  have h1 : Tendsto (fun i => k i * (log (1 + u i) - u i)) F (𝓝 0) :=
    by
    have h2 : Tendsto (fun i => ‖(k i : ℂ) * u i‖ * ‖u i‖) F (𝓝 0) := by
      simpa using hu.norm.mul hu0.norm
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hsm] with i hi
    have h3 := norm_log_one_add_sub_self_le (z := u i) (by linarith)
    have h4 : (1 - ‖u i‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h5 : ‖u i‖ ^ 2 * (1 - ‖u i‖)⁻¹ / 2 ≤ ‖u i‖ ^ 2 := by nlinarith [sq_nonneg ‖u i‖]
    rw [norm_mul, norm_mul, mul_assoc, ← sq]
    gcongr; exact h3.trans h5
  have h6 := (h1.add hu).cexp
  rw [zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [hsm] with i hi
  have h7 : 1 + u i ≠ 0 := fun h0 =>
    by
    have : u i = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hi; norm_num at hi
  rw [show (k i : ℂ) * (log (1 + u i) - u i) + k i * u i = k i * log (1 + u i) by ring,
    exp_natCast_mul, exp_log h7]

lemma zeta_tendsto :
    Tendsto (fun k : ℕ => (k : ℂ) * (exp (2 * π * I / k) - 1)) atTop
      (𝓝 (2 * π * I)) :=
  by
  have hx : Tendsto (fun k : ℕ => (2 * π * I / k : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (2 * π * I)
  have h1 :
    Tendsto (fun k : ℕ => (k : ℂ) * (exp (2 * π * I / k) - 1) - 2 * π * I) atTop
      (𝓝 0) :=
    by
    have h2 :
      Tendsto (fun k : ℕ => ‖(2 * π * I : ℂ)‖ * ‖(2 * π * I / k : ℂ)‖) atTop (𝓝 0) :=
      by simpa using hx.norm.const_mul ‖(2 * π * I : ℂ)‖
    refine squeeze_zero_norm' ?_ h2
    have hs : ∀ᶠ k : ℕ in atTop, ‖(2 * π * I / k : ℂ)‖ ≤ 1 :=
      by
      have := hx.norm; rw [norm_zero] at this
      exact this.eventually_le_const one_pos
    filter_upwards [hs, eventually_ge_atTop 1] with k hk hk1
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have h3 := norm_exp_sub_one_sub_id_le hk
    have h4 :
      (k : ℂ) * (exp (2 * π * I / k) - 1) - 2 * π * I =
        k * (exp (2 * π * I / k) - 1 - 2 * π * I / k) :=
      by field_simp
    have h5 : ‖(2 * π * I : ℂ)‖ = ‖(k : ℂ)‖ * ‖(2 * π * I / k : ℂ)‖ := by
      rw [← norm_mul]; congr 1; field_simp
    calc
      _ = ‖(k : ℂ)‖ * ‖exp (2 * π * I / k) - 1 - 2 * π * I / k‖ := by
        rw [h4, norm_mul]
      _ ≤ ‖(k : ℂ)‖ * ‖(2 * π * I / k : ℂ)‖ ^ 2 := by gcongr
      _ = _ := by rw [h5]; ring
  simpa using h1.add_const (2 * π * I : ℂ)

/-- `P_k → V` uniformly on disks -/
lemma Pk_tendsto {A ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ y : ℂ, ‖y‖ ≤ A → ‖Pk k y - Vinf y‖ ≤ ε :=
  by
  have key : TendstoLocallyUniformly (fun k y => Pk k y) Vinf atTop :=
    by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro y
    have hy : Tendsto (fun p : ℕ × ℂ => p.2) (atTop ×ˢ 𝓝 y) (𝓝 y) := tendsto_snd
    have hz :
      Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ) * (exp (2 * π * I / p.1) - 1)) (atTop ×ˢ 𝓝 y)
        (𝓝 (2 * π * I)) :=
      zeta_tendsto.comp tendsto_fst
    have hki : Tendsto (fun p : ℕ × ℂ => ((p.1 : ℂ))⁻¹) (atTop ×ˢ 𝓝 y) (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat.comp tendsto_fst
    have hu :
      Tendsto (fun p : ℕ × ℂ => (p.1 : ℂ) * ((exp (2 * π * I / p.1) - 1) * p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (2 * π * I * y)) :=
      (hz.mul hy).congr fun p => by ring
    have hpow := one_add_pow_exp tendsto_fst hu
    have hu0 :
      Tendsto (fun p : ℕ × ℂ => (exp (2 * π * I / p.1) - 1) * p.2) (atTop ×ˢ 𝓝 y) (𝓝 0) :=
      by
      have := hki.mul hu
      rw [zero_mul] at this
      refine this.congr' ?_
      filter_upwards [tendsto_fst.eventually_ge_atTop 1] with p hp
      have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
      field_simp
    have hy1 :
      Tendsto (fun p : ℕ × ℂ => 1 + (exp (2 * π * I / p.1) - 1) * p.2) (atTop ×ˢ 𝓝 y)
        (𝓝 1) :=
      by simpa using hu0.const_add 1
    have hP : Tendsto (fun p : ℕ × ℂ => Pk p.1 p.2) (atTop ×ˢ 𝓝 y) (𝓝 (Vinf y)) :=
      by
      have := ((hpow.mul hy1).sub hy1).div hz two_pi_I_ne'
      rw [mul_one] at this
      exact this.congr fun p => by rw [Pi.div_apply, Pk, pow_succ]
    have hV : Tendsto (fun p : ℕ × ℂ => Vinf p.2) (atTop ×ˢ 𝓝 y) (𝓝 (Vinf y)) :=
      (hasDerivAt_Vinf y).continuousAt.tendsto.comp hy
    exact (hV.prodMk_nhds hP).mono_right (nhds_le_uniformity _)
  have h2 :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
          (isCompact_closedBall (0 : ℂ) A)).1
      (key.tendstoLocallyUniformlyOn (s := closedBall 0 A))
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h2 ε hε] with k hk y hy
  have := hk y (by simpa using hy)
  rw [dist_comm, dist_eq_norm_sub] at this; exact this.le

/-- points where `V` is small are near integers -/
lemma Vinf_zero {A ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ y : ℂ, ‖y‖ ≤ A → ‖Vinf y‖ < ε' → ∃ m : ℤ, ‖y - m‖ < ε :=
  by
  let K : Set ℂ := closedBall 0 A ∩ ⋂ m : ℤ, {y | ε ≤ ‖y - m‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop))
  have hc : Continuous fun y => ‖Vinf y‖ :=
    (continuous_iff_continuousAt.2 fun y => (hasDerivAt_Vinf y).continuousAt).norm
  rcases K.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun y hy _ => ?_⟩
    by_contra hcon
    push Not at hcon
    have : y ∈ K := ⟨by simpa using hy, mem_iInter.2 hcon⟩
    rw [h0] at this; exact this
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    refine ⟨‖Vinf y₀‖, norm_pos_iff.2 fun h0 => ?_, fun y hy hlt => ?_⟩
    · rw [Vinf, div_eq_zero_iff, or_iff_left two_pi_I_ne', sub_eq_zero,
        exp_eq_one_iff] at h0
      obtain ⟨m, hm⟩ := h0
      have h1 : y₀ = m := mul_left_cancel₀ two_pi_I_ne' (by rw [hm]; ring)
      have := mem_iInter.1 hy₀.2 m
      rw [mem_ofPred_eq, h1, sub_self, norm_zero] at this; linarith
    · by_contra hcon
      push Not at hcon
      exact
        absurd (hmin (show y ∈ K from ⟨by simpa using hy, mem_iInter.2 hcon⟩))
          (not_le.2 hlt)

namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ}

/-- `V_i(x) = (R_i(x) - x)/(μ - 1)` -/
noncomputable def V (Z : Cyc C Λ) (i : ℤ) (s x : ℂ) : ℂ := (Z.ret i Z.n s x - x) / exp s

lemma V_diff (i : ℤ) (s : ℂ) : Differentiable ℂ (Z.V i s) :=
  ((ret_diff i Z.n s).sub differentiable_id).div_const _

lemma V_congr {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.V j = Z.V i := by
  funext s x; rw [V, V, ret_congr h]

lemma ret_n (i : ℤ) (s x : ℂ) :
    Z.ret i Z.n s x = ((f (Z.c s))^[Z.n] (Z.w i s + Z.δ i s * x) - Z.w i s) / Z.δ i s := by
  rw [ret, Z.per, δ_congr (i := i) (j := i + Z.n) (by simp)]

lemma V_turns (hs : s.re < Λ) (i : ℤ) (t : ℕ) (x : ℂ) :
    Z.V i (s + 2 * π * I * t) x = Z.V (i + t * Z.h) s x :=
  by
  have h1 : exp (s + 2 * π * I * t) = exp s := by
    rw [exp_add, show (2 * π * I * t : ℂ) = (t : ℤ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, mul_one]
  rw [V, V, ret_n, ret_n, c_turns hs, w_turns hs, δ_turns hs, h1]

lemma V_diff_s (hs : s.re < Λ) (i : ℤ) (x : ℂ) :
    DifferentiableAt ℂ (fun s => Z.V i s x) s :=
  by
  have h1 : DifferentiableAt ℂ (fun s => (f (Z.c s))^[Z.n] (Z.w i s + Z.δ i s * x)) s :=
    DifferentiableAt.comp (f := fun s => (Z.c s, Z.w i s + Z.δ i s * x)) s
      ((contDiff_iterate Z.n).differentiable (by simp) (Z.c s, Z.w i s + Z.δ i s * x))
      ((Z.c_diff s hs).prodMk ((Z.w_diff i s hs).fun_add ((δ_diff hs i).mul_const x)))
  have h2 :
    (fun s => Z.V i s x) = fun s =>
      (((f (Z.c s))^[Z.n] (Z.w i s + Z.δ i s * x) - Z.w i s) / Z.δ i s - x) / exp s :=
    by funext s; rw [V, ret_n]
  rw [h2]
  exact
    (((h1.sub (Z.w_diff i s hs)).div (δ_diff hs i) (δ_ne hs i)).sub_const x).div
      differentiableAt_exp (exp_ne_zero _)

lemma V_root (i : ℤ) (x : ℂ) : Tendsto (fun s => Z.V i s x) (comap re atBot) (𝓝 (Pk Z.k x)) := by
  refine (Z.root i x).congr fun s => ?_
  rw [V, ret_n]; rfl

/-- the bound in the proof of Proposition 15.6(a), in explicit form -/
lemma V_bound (hC : 0 < C) (hS : Schottky) {A : ℝ} (hA : 1 ≤ A) :
    ∃ (N : ℕ) (σ B : ℝ),
      σ < Λ ∧
        0 < B ∧
          ∀ (Z : Cyc C Λ) (i : ℤ),
            N ≤ Z.k → ∀ s : ℂ, s.re ≤ σ → ∀ y : ℂ, ‖y‖ ≤ A → ‖Z.V i s y‖ ≤ B :=
  by
  obtain ⟨N, r, H⟩ := eventually_lim.1 (prop_15_5_a (C := C) (Λ := Λ) hC hS hA one_pos)
  refine
    ⟨N, min r Λ - 1, Real.exp (-(min r Λ - 1)), by linarith [min_le_right r Λ],
      Real.exp_pos _, fun Z i hk => ?_⟩
  intro s hs y hy
  have hk0 : 0 < Z.k := by have := Z.two_le; omega
  refine
    (cusp_bound (G := fun s => Z.V i s y) (Λ := Λ) (l := Pk Z.k y) hk0
            (by linarith [min_le_right r Λ]) (fun s hs => V_diff_s hs i y) (fun s hs => ?_)
            (V_root i y) (fun s hs => ?_)).2.1
      s hs
  · rw [V_turns hs, V_congr (i := i) (by simpa using Z.kh)]
  · have h1 := (H Z s i hk (by rw [hs]; linarith [min_le_left r Λ]) Z.n le_rfl).2.2 y hy
    simp only at h1 ⊢
    rw [V, norm_div, norm_exp, hs, Real.exp_neg, ← one_div]
    gcongr

/-- the functions `V_i` are close to each other -/
lemma V_close (hC : 0 < C) (hS : Schottky) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ x in lim C Λ,
      ∀ l ≤ x.1.n,
        ∀ y : ℂ, ‖y‖ ≤ A → ‖x.1.V (x.2.2 + l) x.2.1 y - x.1.V x.2.2 x.2.1 y‖ ≤ ε :=
  by
  obtain ⟨N, σ, B, hσ, hB, HB⟩ := V_bound (C := C) (Λ := Λ) hC hS (A := A + 2) (by linarith)
  set ε₁ := min 1 (ε / (2 * B))
  have hε₁ : 0 < ε₁ := by positivity
  filter_upwards [prop_15_5_a hC hS (A := A + 2) (by linarith) hε₁, lim_k N, lim_s σ] with x
    h1 h2 h3 l hl y hy
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hl ⊢
  have hs : s.re < Λ := h3.trans hσ
  set T := Z.ret i l s
  set R := Z.ret i Z.n s
  have hT : ∀ y : ℂ, ‖y‖ ≤ A + 2 → ‖T y - y‖ ≤ ε₁ := (h1 l hl).2.2
  have hR : ∀ y : ℂ, ‖y‖ ≤ A + 2 → ‖R y - y‖ ≤ ε₁ := (h1 Z.n le_rfl).2.2
  have hε1 : ε₁ ≤ 1 := min_le_left _ _
  have hin : ∀ G : ℂ → ℂ, ‖G y - y‖ ≤ ε₁ → ‖G y‖ ≤ A + 1 := fun G hG => by
    have := norm_add_le (G y - y) y; rw [sub_add_cancel] at this; linarith
  have hTy := hin T (hT y (by linarith))
  have hRy := hin R (hR y (by linarith))
  have hcomm : Z.ret (i + l) Z.n s (T y) = T (R y) := by
    simp only [T, R]; rw [← ret_comp hs, add_comm, ret_comp hs, ret_add_n]
  have hE :=
    (lip (h := fun y => T y - y) (A := A + 1) (B := ε₁)
          ((ret_diff i l s).sub differentiable_id) (fun y hy => hT y (by linarith))).2
      (R y) y hRy (by linarith)
  have h4 : ‖Z.V (i + l) s (T y) - Z.V i s y‖ ≤ ε₁ * B :=
    by
    have h5 : Z.V (i + l) s (T y) - Z.V i s y = (T (R y) - R y - (T y - y)) / exp s := by
      rw [V, V, hcomm, ← sub_div]; congr 1; simp only [R]; ring
    have h6 := HB Z i h2 s h3.le y (by linarith)
    rw [V, norm_div] at h6
    rw [h5, norm_div]
    calc
      _ ≤ ε₁ * ‖R y - y‖ / ‖exp s‖ := by gcongr
      _ = ε₁ * (‖R y - y‖ / ‖exp s‖) := by ring
      _ ≤ _ := by gcongr
  have h7 :=
    (lip (h := Z.V (i + l) s) (A := A + 1) (B := B) (V_diff _ _)
          (fun y hy => HB Z _ h2 s h3.le y (by linarith))).2
      (T y) y hTy (by linarith)
  have h8 : B * ‖T y - y‖ ≤ B * ε₁ := by gcongr; exact hT y (by linarith)
  have h9 : ε₁ * B ≤ ε / 2 := by
    calc
      _ ≤ ε / (2 * B) * B := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  have h10 :=
    norm_sub_le (Z.V (i + l) s (T y) - Z.V i s y) (Z.V (i + l) s (T y) - Z.V (i + l) s y)
  rw [show
      Z.V (i + l) s (T y) - Z.V i s y - (Z.V (i + l) s (T y) - Z.V (i + l) s y) =
        Z.V (i + l) s y - Z.V i s y
      by ring] at h10
  linarith

lemma exists_phase (Z : Cyc C Λ) (i i₀ : ℤ) : ∃ a : ℕ, a < Z.n ∧ (Z.n : ℤ) ∣ i - (i₀ + a) := by
  have hn : (0 : ℤ) < Z.n := by exact_mod_cast Z.n_pos
  have h1 := Int.emod_nonneg (i - i₀) hn.ne'
  have h2 := Int.emod_lt_of_pos (i - i₀) hn
  refine ⟨((i - i₀) % Z.n).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg h1, ← sub_sub]; exact Int.dvd_self_sub_emod

lemma sum_V_turn (hs : s.re < Λ) (y : ℂ) :
    ∑ j ∈ Finset.range Z.n, Z.V j (s + 2 * π * I * (1 : ℕ)) y =
      ∑ j ∈ Finset.range Z.n, Z.V j s y :=
  by
  have h1 :=
    sum_shift (F := fun j => Z.V j s y) (n := Z.n)
      (fun j => congrFun (congrFun (V_congr (i := j) (j := j + Z.n) (by simp)) s) y) Z.h
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
  have h2 := V_turns (Z := Z) hs j 1 y
  rwa [Nat.cast_one (R := ℤ), one_mul] at h2

/-- the average of the `V_i` is a function of `μ` -/
lemma avg_close (hC : 0 < C) (hS : Schottky) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ x in lim C Λ,
      ∀ y : ℂ,
        ‖y‖ ≤ A → ‖(∑ j ∈ Finset.range x.1.n, x.1.V j x.2.1 y) / x.1.n - Pk x.1.k y‖ ≤ ε :=
  by
  obtain ⟨N, σ, B, hσ, hB, HB⟩ := V_bound (C := C) (Λ := Λ) hC hS hA
  have hlim : ∀ᶠ r : ℝ in atBot, 2 * B * Real.exp (r - σ) ≤ ε :=
    by
    have : Tendsto (fun r : ℝ => 2 * B * Real.exp (r - σ)) atBot (𝓝 (2 * B * 0)) :=
      (Real.tendsto_exp_atBot.comp
            (tendsto_atBot_add_const_right _ (-σ) tendsto_id)).const_mul
        _
    rw [mul_zero] at this
    exact this.eventually_le_const hε
  obtain ⟨r₀, hr₀⟩ := eventually_atBot.1 hlim
  filter_upwards [lim_k N, lim_s (min r₀ σ)] with x h1 h2 y hy
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 ⊢
  have hn : (0 : ℝ) < Z.n := by exact_mod_cast Z.n_pos
  have hnc : (Z.n : ℂ) ≠ 0 := by exact_mod_cast Z.n_pos.ne'
  let G : ℂ → ℂ := fun s => (∑ j ∈ Finset.range Z.n, Z.V j s y) / Z.n
  have hGd : ∀ s : ℂ, s.re < Λ → DifferentiableAt ℂ G s := fun s hs =>
    (DifferentiableAt.fun_sum fun (j : ℕ) _ => V_diff_s hs j y).div_const _
  have hGp : ∀ s : ℂ, s.re < Λ → G (s + 2 * π * I * (1 : ℕ)) = G s := fun s hs => by
    exact congrArg (· / (Z.n : ℂ)) (sum_V_turn hs y)
  have hGl : Tendsto G (comap re atBot) (𝓝 (Pk Z.k y)) :=
    by
    have h4 :
      Tendsto (fun s => ∑ j ∈ Finset.range Z.n, Z.V (j : ℤ) s y) (comap re atBot)
        (𝓝 (∑ _j ∈ Finset.range Z.n, Pk Z.k y)) :=
      tendsto_finsetSum _ fun j _ => V_root j y
    have := h4.div_const (Z.n : ℂ)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hnc] at
      this
  have hGb : ∀ s : ℂ, s.re = σ → ‖G s‖ ≤ B := fun s hs =>
    by
    simp only [G]
    rw [norm_div, norm_natCast, div_le_iff₀ hn]
    refine
      (norm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul (Finset.range Z.n) (fun j : ℕ => ‖Z.V (j : ℤ) s y‖) B
              fun j _ => HB Z j h1 s hs.le y hy).trans
          ?_)
    rw [Finset.card_range, nsmul_eq_mul, mul_comm]
  have h3 := (cusp_bound one_pos hσ hGd hGp hGl hGb).2.2 s (h2.trans_le (min_le_right _ _))
  refine h3.trans ?_
  rw [Nat.cast_one, div_one]
  exact hr₀ _ (h2.trans_le (min_le_left _ _)).le

/-- **Proposition 15.6(a)** -/
theorem prop_15_6_a (hC : 0 < C) (hS : Schottky) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∀ᶠ x in lim C Λ,
      ∀ y : ℂ,
        ‖y‖ ≤ A →
          ‖x.1.V x.2.2 x.2.1 y - Vinf y‖ ≤ ε ∧
            ‖deriv (x.1.V x.2.2 x.2.1) y - exp (2 * π * I * y)‖ ≤ ε :=
  by
  have hk : Tendsto (fun x : Cyc C Λ × ℂ × ℤ => x.1.k) (lim C Λ) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hmain : ∀ᶠ x in lim C Λ, ∀ y : ℂ, ‖y‖ ≤ A + 1 → ‖x.1.V x.2.2 x.2.1 y - Vinf y‖ ≤ ε :=
    by
    filter_upwards [V_close hC hS (A := A + 1) (ε := ε / 3) (by linarith) (by positivity),
      avg_close hC hS (A := A + 1) (ε := ε / 3) (by linarith) (by positivity),
      hk.eventually (Pk_tendsto (A := A + 1) (ε := ε / 3) (by positivity))] with x h1 h2 h3
      y hy
    obtain ⟨Z, s, i⟩ := x
    simp only at h1 h2 h3 ⊢
    have hn : (0 : ℝ) < Z.n := by exact_mod_cast Z.n_pos
    have hnc : (Z.n : ℂ) ≠ 0 := by exact_mod_cast Z.n_pos.ne'
    have h4 : ‖Z.V i s y - (∑ j ∈ Finset.range Z.n, Z.V j s y) / Z.n‖ ≤ ε / 3 :=
      by
      have h5 :
        Z.V i s y - (∑ j ∈ Finset.range Z.n, Z.V j s y) / Z.n =
          (∑ j ∈ Finset.range Z.n, (Z.V i s y - Z.V j s y)) / Z.n :=
        by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [h5, norm_div, norm_natCast, div_le_iff₀ hn]
      refine
        (norm_sum_le _ _).trans
          ((Finset.sum_le_card_nsmul _ _ (ε / 3) fun j _ => ?_).trans ?_)
      · obtain ⟨a, ha, had⟩ := exists_phase Z j i
        rw [V_congr had, norm_sub_rev]; exact h1 a ha.le y hy
      · rw [Finset.card_range, nsmul_eq_mul, mul_comm]
    have h6 :=
      norm_add₃_le (a := Z.V i s y - (∑ j ∈ Finset.range Z.n, Z.V j s y) / Z.n) (b :=
        (∑ j ∈ Finset.range Z.n, Z.V j s y) / Z.n - Pk Z.k y) (c := Pk Z.k y - Vinf y)
    rw [sub_add_sub_cancel, sub_add_sub_cancel] at h6
    linarith [h2 y hy, h3 y hy]
  filter_upwards [hmain] with x h y hy
  refine ⟨h y (by linarith), ?_⟩
  have hVd : Differentiable ℂ Vinf := fun y => (hasDerivAt_Vinf y).differentiableAt
  have := (lip (h := fun y => x.1.V x.2.2 x.2.1 y - Vinf y) ((V_diff _ _).sub hVd) h).1 y hy
  rwa [deriv_fun_sub (V_diff _ _ _) (hVd _), (hasDerivAt_Vinf y).deriv] at this

/-! ## Positions of the cycle -/

lemma tendsto_shift (φ : Cyc C Λ → ℤ) :
    Tendsto (fun x : Cyc C Λ × ℂ × ℤ => (x.1, x.2.1, x.2.2 + φ x.1)) (lim C Λ) (lim C Λ) :=
  by
  refine tendsto_inf.2 ⟨?_, ?_⟩
  · exact tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left)
  · exact tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_right)

lemma ratio_nat (hC : 0 < C) (hS : Schottky) (m : ℕ) :
    Tendsto (fun x : Cyc C Λ × ℂ × ℤ => x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1)
      (lim C Λ) (𝓝 1) :=
  by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [lim_s Λ] with x hx
    simp [div_self (δ_ne hx _)]
  | succ m
    ih =>
    have h1 :=
      ((ratio_tendsto (C := C) (Λ := Λ) hC hS).comp (tendsto_shift fun Z => m * Z.h)).mul ih
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [lim_s Λ] with x hx
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (δ_ne hx _)]
    congr 2; push_cast; ring

lemma pos_nat (hC : 0 < C) (hS : Schottky) (m : ℕ) : Tendsto (fun x : Cyc C Λ × ℂ × ℤ =>
    x.1.pos x.2.2 m x.2.1) (lim C Λ) (𝓝 m) := by
  induction m with
  | zero => simpa [pos] using tendsto_const_nhds
  | succ m ih =>
    have := ih.add (ratio_nat hC hS m)
    push_cast
    refine this.congr fun x => ?_
    rw [pos, pos, ← add_div]; congr 1; simp only [δ]
    rw [show x.2.2 + (m : ℤ) * x.1.h + x.1.h = x.2.2 + ((m : ℤ) + 1) * x.1.h by ring]; ring

/-- **Proposition 15.5(b)** -/
theorem pos_tendsto (hC : 0 < C) (hS : Schottky) (m : ℤ) :
    Tendsto (fun x : Cyc C Λ × ℂ × ℤ => x.1.pos x.2.2 m x.2.1) (lim C Λ) (𝓝 m) :=
  by
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using pos_nat hC hS m
  · have hsh := tendsto_shift (C := C) (Λ := Λ) fun Z => -(m * Z.h)
    have h1 :=
      ((pos_nat hC hS m).comp hsh).neg.div ((ratio_nat hC hS m).comp hsh) one_ne_zero
    rw [div_one] at h1
    push_cast
    refine h1.congr' ?_
    filter_upwards [lim_s Λ] with x hx
    simp only [Function.comp_apply, Pi.div_apply]
    have h0 := δ_ne (Z := x.1) hx (x.2.2 + -(m * x.1.h))
    have h2 := δ_ne (Z := x.1) hx x.2.2
    rw [pos, pos, neg_add_cancel_right,
      show x.2.2 + -(m : ℤ) * x.1.h = x.2.2 + -(m * x.1.h) by ring]
    field_simp; ring

/-- **Proposition 15.6(b)**: the fixed points of the return near `w_i` are the points `w_{i+mh}`. -/
theorem fixed_points (hC : 0 < C) (hS : Schottky) {A : ℝ} (hA : 0 < A) (hAn : ∀ m : ℕ, A ≠ m) :
    ∀ᶠ x in lim C Λ, (∀ m : ℤ, (|m| : ℤ) < A → ‖x.1.pos x.2.2 m x.2.1‖ < A) ∧
      ∀ y : ℂ, ‖y‖ < A → x.1.ret x.2.2 x.1.n x.2.1 y = y → ∃ m : ℤ, (|m| : ℤ) < A ∧ y =
          x.1.pos x.2.2 m x.2.1 := by
  -- a gap between `A` and the integers
  obtain ⟨ε, hε, hε40, hgap1, hgap2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 40 ∧ (∀ m : ℤ, (|m| : ℤ)
      < A → ((|m| : ℤ) : ℝ) + ε < A) ∧
      ∀ m : ℤ, ((|m| : ℤ) : ℝ) < A + ε → ((|m| : ℤ) : ℝ) < A := by
    have hfl := Nat.floor_le hA.le
    have h1 : (⌊A⌋₊ : ℝ) < A := lt_of_le_of_ne hfl (hAn _).symm
    have h2 := Nat.lt_floor_add_one A
    refine ⟨min (1 / 40) (min ((A - ⌊A⌋₊) / 2) ((⌊A⌋₊ + 1 - A) / 2)), ?_, min_le_left _ _,
        fun m hm => ?_, fun m hm => ?_⟩
    · have : 0 < A - ⌊A⌋₊ := by linarith
      have : 0 < ⌊A⌋₊ + 1 - A := by linarith
      positivity
    · have h3 := (min_le_right (1 / 40 : ℝ) _).trans (min_le_left ((A - ⌊A⌋₊) / 2) ((⌊A⌋₊ + 1 - A)
        / 2))
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg m)
      rw [hk] at hm ⊢
      have h4 : k ≤ ⌊A⌋₊ := Nat.le_floor (by exact_mod_cast hm.le)
      have h5 : (k : ℝ) ≤ ⌊A⌋₊ := by exact_mod_cast h4
      push_cast; linarith
    · have h3 := (min_le_right (1 / 40 : ℝ) _).trans (min_le_right ((A - ⌊A⌋₊) / 2)
        ((⌊A⌋₊ + 1 - A) / 2))
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (abs_nonneg m)
      rw [hk] at hm ⊢
      push_cast at hm ⊢
      have h4 : (k : ℝ) < ⌊A⌋₊ + 1 := by linarith
      have h5 : k ≤ ⌊A⌋₊ := by have : k < ⌊A⌋₊ + 1 := by exact_mod_cast h4
                               omega
      have h6 : (k : ℝ) ≤ ⌊A⌋₊ := by exact_mod_cast h5
      linarith
  obtain ⟨ε', hε', hzero⟩ := Vinf_zero (A := A) hε
  -- finitely many integers
  have hpos : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(⌈A⌉ : ℤ)) ⌈A⌉, ‖x.1.pos x.2.2 m x.2.1 - (m :
      ℂ)‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro m _
    filter_upwards [Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) ε hε] with x hx
    rwa [dist_eq_norm_sub] at hx
  have hIcc : ∀ m : ℤ, ((|m| : ℤ) : ℝ) < A → m ∈ Finset.Icc (-(⌈A⌉ : ℤ)) ⌈A⌉ := fun m hm => by
    have : |m| < ⌈A⌉ := Int.lt_ceil.2 hm
    rw [abs_lt] at this
    exact Finset.mem_Icc.2 ⟨this.1.le, this.2.le⟩
  have hnm : ∀ m : ℤ, ‖(m : ℂ)‖ = ((|m| : ℤ) : ℝ) := fun m => by rw [norm_intCast, Int.cast_abs]
  filter_upwards [hpos, lim_s Λ, prop_15_6_a hC hS (A := A + 1) (ε := min (1 / 4) (ε' / 2))
      (by linarith)
    (by positivity)] with x h1 h2 h3
  refine ⟨fun m hm => ?_, fun y hy hfix => ?_⟩
  · have h4 := h1 m (hIcc m hm)
    have h5 := norm_add_le (x.1.pos x.2.2 m x.2.1 - (m : ℂ)) m
    rw [sub_add_cancel, hnm] at h5
    linarith [hgap1 m hm]
  · have hVy : x.1.V x.2.2 x.2.1 y = 0 := by rw [V, hfix, sub_self, zero_div]
    have h4 := (h3 y (by linarith)).1
    rw [hVy, zero_sub, norm_neg] at h4
    obtain ⟨m, hm⟩ := hzero y hy.le (by linarith [h4.trans (min_le_right _ _)])
    have hmA : ((|m| : ℤ) : ℝ) < A := hgap2 m (by
      have := norm_sub_le y (y - m)
      rw [sub_sub_cancel, hnm] at this; linarith)
    refine ⟨m, hmA, ?_⟩
    have h5 := h1 m (hIcc m hmA)
    set z := x.1.pos x.2.2 m x.2.1
    have hVz : x.1.V x.2.2 x.2.1 z = 0 := by
      have : x.1.ret x.2.2 x.1.n x.2.1 z = z := by
        simp only [z]
        rw [ret_pos h2, pos, pos, Z_per_aux, δ_congr (i := x.2.2) (j := x.2.2 + x.1.n) (by simp),
            x.1.per]
      rw [V, this, sub_self, zero_div]
    -- `V - id` is a contraction near `m`
    have hcontr : ‖(x.1.V x.2.2 x.2.1 y - y) - (x.1.V x.2.2 x.2.1 z - z)‖ ≤ 3 / 4 * ‖y - z‖ := by
      refine (convex_ball (m : ℂ) ε).norm_image_sub_le_of_norm_deriv_le (f := fun y => x.1.V x.2.2
          x.2.1 y - y)
        (fun u _ => (V_diff _ _ u).sub differentiableAt_id) (fun u hu => ?_) (by rwa
            [mem_ball_iff_norm])
        (by rwa [mem_ball_iff_norm])
      rw [mem_ball_iff_norm] at hu
      have hu' : ‖u‖ ≤ A + 1 := by
        have := norm_add_le (u - m) m
        rw [sub_add_cancel, hnm] at this; linarith
      have h6 := ((h3 u hu').2).trans (min_le_left _ _)
      rw [((V_diff x.2.2 x.2.1 u).hasDerivAt.fun_sub (hasDerivAt_id' u)).deriv]
      have h7 : exp (2 * π * I * u) = exp (2 * π * I * (u - m)) := by
        rw [mul_sub, exp_sub, show (2 * π * I * m : ℂ) = m * (2 * π * I) by ring,
            exp_int_mul_two_pi_mul_I, div_one]
      have h8 : ‖2 * π * I * (u - m)‖ ≤ 1 / 6 := by
        have h9 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
        rw [norm_mul, h9]
        have := Real.pi_lt_d2
        nlinarith [norm_nonneg (u - (m : ℂ)), Real.pi_pos]
      have h9 := norm_exp_sub_one_le (x := 2 * π * I * (u - m)) (by linarith)
      rw [← h7] at h9
      have h10 := norm_add_le (deriv (x.1.V x.2.2 x.2.1) u - exp (2 * π * I * u))
          (exp (2 * π * I * u) - 1)
      rw [sub_add_sub_cancel] at h10
      linarith
    rw [hVy, hVz, show (0 : ℂ) - y - (0 - z) = -(y - z) by ring, norm_neg] at hcontr
    have h11 : ‖y - z‖ = 0 := by linarith [norm_nonneg (y - z)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h11)
where
  Z_per_aux {C Λ : ℝ} {Z : Cyc C Λ} {i m : ℤ} : Z.w (i + Z.n + m * Z.h) = Z.w (i + m * Z.h) := by
    rw [add_right_comm, Z.per]

/-- a point of the cycle in a disk about `w_i` is one of the `w_{i+mh}` -/
theorem mem_disk (hC : 0 < C) (hS : Schottky) {A : ℝ} (hA : 0 < A) (hAn : ∀ m : ℕ, A ≠ m) :
    ∀ᶠ x in lim C Λ, ∀ j : ℤ, ‖x.1.w j x.2.1 - x.1.w x.2.2 x.2.1‖ < A * ‖x.1.δ x.2.2 x.2.1‖ →
      ∃ m : ℤ, (|m| : ℤ) < A ∧ (x.1.n : ℤ) ∣ j - (x.2.2 + m * x.1.h) := by
  filter_upwards [fixed_points hC hS hA hAn, lim_s Λ] with x h1 h2 j hj
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 hj ⊢
  have h0 := δ_ne (Z := Z) h2 i
  obtain ⟨m, hm, he⟩ := h1.2 ((Z.w j s - Z.w i s) / Z.δ i s)
    (by rwa [norm_div, div_lt_iff₀ (norm_pos_iff.2 h0)]) (by
      rw [ret_n, mul_div_cancel₀ _ h0, add_sub_cancel, iter_w h2, Z.per])
  refine ⟨m, hm, ?_⟩
  rw [pos, div_left_inj₀ h0, sub_left_inj] at he
  by_contra hnd
  exact Z.ne _ _ s h2 hnd he

/-- **Proposition 15.6(b)**, last claim: `σ_i / |δ_i| → 1` -/
theorem spacing (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in lim C Λ,
      ∀ j : ℤ,
        ¬(x.1.n : ℤ) ∣ j - x.2.2 →
          (1 - ε) * ‖x.1.δ x.2.2 x.2.1‖ ≤ ‖x.1.w j x.2.1 - x.1.w x.2.2 x.2.1‖ :=
  by
  have hne : ∀ m : ℕ, (3 / 2 : ℝ) ≠ m := fun m h =>
    by
    have h1 : (3 : ℝ) = 2 * m := by linarith
    have : 3 = 2 * m := by exact_mod_cast h1
    omega
  filter_upwards [mem_disk hC hS (A := 3 / 2) (by norm_num) hne, lim_s Λ,
    Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS (-1)) ε hε] with x h1 h2 h3 j
    hj
  obtain ⟨Z, s, i⟩ := x
  simp only at h1 h2 h3 hj ⊢
  have h0 : 0 < ‖Z.δ i s‖ := norm_pos_iff.2 (δ_ne h2 i)
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm, hd⟩ := h1 j (by nlinarith)
  have hm' : |m| < 2 := by
    have : ((|m| : ℤ) : ℝ) < 2 := by linarith
    exact_mod_cast this
  rw [abs_lt] at hm'
  rw [w_congr hd] at hlt
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · have h4 : ‖Z.w (i + -1 * Z.h) s - Z.w i s‖ = ‖Z.pos i (-1) s‖ * ‖Z.δ i s‖ := by
      rw [pos, norm_div, div_mul_cancel₀ _ h0.ne']
    rw [h4] at hlt
    have h5 := lt_of_mul_lt_mul_right hlt h0.le
    rw [dist_eq_norm_sub] at h3
    have h6 := norm_sub_le (Z.pos i (-1) s) (Z.pos i (-1) s - ((-1 : ℤ) : ℂ))
    rw [sub_sub_cancel] at h6
    simp only [Int.cast_neg, Int.cast_one, norm_neg, norm_one] at h6 h3
    linarith
  · exact hj (by simpa using hd)
  · rw [one_mul] at hlt
    have : ‖Z.w (i + Z.h) s - Z.w i s‖ = ‖Z.δ i s‖ := rfl
    rw [this] at hlt
    nlinarith

/-- **Proposition 15.6(c)** -/
theorem prop_15_6_c (hC : 0 < C) (hS : Schottky) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ x in lim C Λ,
      ∀ j : ℤ,
        ‖x.1.w j x.2.1 - x.1.w x.2.2 x.2.1‖ <
            A * ‖x.1.δ x.2.2 x.2.1‖ + A * ‖x.1.δ j x.2.1‖ →
          ∃ m : ℤ, (|m| : ℤ) ≤ 2 * A + 1 ∧ (x.1.n : ℤ) ∣ j - (x.2.2 + m * x.1.h) :=
  by
  obtain ⟨A', h1, h2, h3⟩ : ∃ A' : ℝ, 2 * A < A' ∧ A' < 2 * A + 1 ∧ ∀ m : ℕ, A' ≠ m :=
    by
    have h1 := Nat.lt_floor_add_one (2 * A)
    have h2 := Nat.floor_le (by positivity : 0 ≤ 2 * A)
    refine ⟨(2 * A + (⌊2 * A⌋₊ + 1)) / 2, by linarith, by linarith, fun m hm => ?_⟩
    have h4 : (⌊2 * A⌋₊ : ℝ) < m := by linarith
    have h5 : (m : ℝ) < ⌊2 * A⌋₊ + 1 := by linarith
    have h6 : ⌊2 * A⌋₊ < m := by exact_mod_cast h4
    have h7 : m < ⌊2 * A⌋₊ + 1 := by exact_mod_cast h5
    omega
  filter_upwards [all_index
      (mem_disk (C := C) (Λ := Λ) hC hS (A := A') (by linarith) h3)] with
    x h4 j hj
  obtain ⟨Z, s, i⟩ := x
  simp only at h4 hj ⊢
  rcases le_total ‖Z.δ j s‖ ‖Z.δ i s‖ with hle | hle
  · obtain ⟨m, hm, hd⟩ :=
      h4 i j (by nlinarith [norm_nonneg (Z.δ i s), norm_nonneg (Z.w j s - Z.w i s)])
    exact ⟨m, by linarith, hd⟩
  · obtain ⟨m, hm, hd⟩ := h4 j i (by
      rw [norm_sub_rev];
          nlinarith [norm_nonneg (Z.δ j s), norm_nonneg (Z.w j s - Z.w i s)])
    refine ⟨-m, by rw [abs_neg]; linarith, ?_⟩
    rw [show j - (i + -m * Z.h) = -(i - (j + m * Z.h)) by ring, dvd_neg]; exact hd

end Cyc
end MLC.Near
