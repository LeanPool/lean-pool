/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HypJA
public import LeanPool.MandelbrotLocalConnectivity.RootMap

/-!
# Hölder estimates and continuous extension to the circle

`rad`, `ext_unif`: if `|φ'(z)| ≤ C (1 - |z|)^(α-1)`, then `φ (r u)` converges uniformly for `r →
1`, and the limit is continuous. `basin_ext`: the Riemann map `φ` of the immediate basin has a
continuous extension to
the closed disk. With `B = φ⁻¹ f^n φ`: `|(f^{nk} φ)'(ζ)| ≤ D / (1 - |ζ|)` by the estimate of
Cauchy, so `|φ'(ζ)| ≤ C ϑ^k / (1 - |ζ|)` by `Trap.expand`, if `B^k ζ` is still near the circle;
and `|B z| ≥ |z|^M`
near the circle (`exists_M`), so `1 - |ζ| ≥ a M^{-k}` for the last such `k`.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.HypJ
open MLC.FinOrb MLC.Delay MLC.Centers MLC.CoverFacts

/-! ## 1. Two real estimates -/

/-- geometric decay in `k` is a power of `x`, if `x ≥ a M^{-k}` -/
lemma geo {ϑ : ℝ} (h0 : 0 < ϑ) (h1 : ϑ < 1) (M : ℝ) :
    ∃ α : ℝ,
      0 < α ∧
        α ≤ 1 ∧
          ∀ A x : ℝ,
            0 < A → 0 < x → ∀ k : ℕ, 1 ≤ A * x * M ^ k → 0 ≤ M → ϑ ^ k ≤ A ^ α * x ^ α :=
  by
  set N := max M ϑ⁻¹ with hN
  have hN1 : 1 < N := ((one_lt_inv₀ h0).2 h1).trans_le (le_max_right _ _)
  have hlN := Real.log_pos hN1
  have hlϑ := Real.log_neg h0 h1
  have hle : -Real.log ϑ ≤ Real.log N := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 h0) (le_max_right _ _)
  refine
    ⟨-Real.log ϑ / Real.log N, div_pos (by linarith) hlN, by rwa [div_le_one hlN],
      fun A x hA hx k h hM => ?_⟩
  set α := -Real.log ϑ / Real.log N with hα
  have hα0 : 0 ≤ α := (div_pos (by linarith) hlN).le
  have hNk : 0 < N ^ k := by positivity
  have h2 : (N ^ k)⁻¹ ≤ A * x :=
    by
    rw [inv_le_iff_one_le_mul₀ hNk]
    refine h.trans ?_
    have : M ^ k ≤ N ^ k := pow_le_pow_left₀ hM (le_max_left _ _) k
    gcongr
  have h3 : ϑ = N ^ (-α) :=
    by
    rw [Real.rpow_def_of_pos (by linarith), hα]
    have : Real.log N * -(-Real.log ϑ / Real.log N) = Real.log ϑ := by field_simp
    rw [this, Real.exp_log h0]
  have h4 : ϑ ^ k = ((N ^ k)⁻¹) ^ α :=
    by
    conv_lhs => rw [h3]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.inv_rpow hNk.le, ←
      Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
    congr 1; ring
  rw [h4, ← Real.mul_rpow hA.le hx.le]
  exact Real.rpow_le_rpow (by positivity) h2 hα0

/-- a derivative `≤ C x^(α-1)` has a finite integral near `0` -/
lemma rad {h h' : ℝ → ℂ} {C α a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) (hC : 0 ≤ C)
    (hd : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x)
    (hb : ∀ x ∈ Icc a b, ‖h' x‖ ≤ C * x ^ (α - 1)) : ‖h b - h a‖ ≤ C / α * b ^ α :=
  by
  have hB :
    ∀ x ∈ Icc a b,
      HasDerivAt (fun x : ℝ => C / α * x ^ α - C / α * a ^ α) (C * x ^ (α - 1)) x :=
    fun x hx =>
    by
    have h1 :=
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (ha.trans_le hx.1).ne')).const_mul
            (C / α)).sub_const
        (C / α * a ^ α)
    have h2 : C / α * (α * x ^ (α - 1)) = C * x ^ (α - 1) := by field_simp
    rwa [h2] at h1
  have :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x => h x - h a) (f' :=
      h') (B := fun x : ℝ => C / α * x ^ α - C / α * a ^ α) (B' := fun x => C * x ^ (α - 1))
      (fun x hx => ((hd x hx).sub_const _).continuousAt.continuousWithinAt)
      (fun x hx => ((hd x ⟨hx.1, hx.2.le⟩).sub_const _).hasDerivWithinAt) (by simp)
      (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hB x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt)
      (fun x hx => hb x ⟨hx.1, hx.2.le⟩) (right_mem_Icc.2 hab)
  refine this.trans (sub_le_self _ ?_)
  have := Real.rpow_nonneg ha.le α; positivity

/-! ## 2. Uniform limits -/

lemma ext_unif {A A' : Set ℂ} (hA : A ⊆ A') {φ : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hF : ∀ k, ContinuousOn (F k) A')
    (hC : ∀ k l, k ≤ l → ∀ z ∈ A', ‖F k z - F l z‖ ≤ b k)
    (hl : ∀ z ∈ A, Tendsto (fun k => F k z) atTop (𝓝 (φ z))) :
    ∃ g : ℂ → ℂ, ContinuousOn g A' ∧ EqOn g φ A :=
  by
  have h1 : UniformCauchySeqOn F atTop A' :=
    by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (hb.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have h2 := hC N m hm z hz
    have h3 := hC N n hn z hz
    have h4 := hN N le_rfl
    rw [dist_eq_norm]
    have h5 : F m z - F n z = (F N z - F n z) - (F N z - F m z) := by ring
    rw [h5]; exact (norm_sub_le _ _).trans_lt (by linarith)
  have h2 : ∀ z ∈ A', ∃ y, Tendsto (fun k => F k z) atTop (𝓝 y) := fun z hz =>
    cauchySeq_tendsto_of_complete (h1.cauchySeq hz)
  choose! g hg using h2
  have h3 := h1.tendstoUniformlyOn_of_tendsto hg
  exact
    ⟨g, h3.continuousOn (Frequently.of_forall hF), fun z hz =>
      tendsto_nhds_unique (hg z (hA hz)) (hl z hz)⟩

lemma bd_tendsto {C α : ℝ} (hα : 0 < α) :
    Tendsto (fun k : ℕ => C * (1 / ((k : ℝ) + 2)) ^ α) atTop (𝓝 0) :=
  by
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 := (h1.rpow_const (p := α) (Or.inr hα.le)).const_mul C
  rwa [Real.zero_rpow hα.ne', mul_zero] at h2

/-- **Hardy-Littlewood**: a Hölder estimate gives a continuous extension to the closed disk
-/
theorem hl_ball {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1)) {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (h : ∀ ζ ∈ ball (0 : ℂ) 1, ‖deriv φ ζ‖ ≤ C * (1 - ‖ζ‖) ^ (α - 1)) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ EqOn g φ (ball 0 1) :=
  by
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have r0 : ∀ k, 0 < r k := fun k => by positivity
  have r1 : ∀ k, r k < 1 := fun k => by rw [div_lt_one (by positivity)]; have
        : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hm :
    ∀ x : ℝ, 0 < x → x < 1 → ∀ z ∈ closedBall (0 : ℂ) 1, ‖((1 - x : ℝ) : ℂ) * z‖ ≤ 1 - x :=
    fun x h0 h1 z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)];
    exact mul_le_of_le_one_right (by linarith) hz
  refine
    ext_unif ball_subset_closedBall (F := fun k z => φ (((1 - r k : ℝ) : ℂ) * z))
      (bd_tendsto (C := C / α) hα) (fun k => ?_) (fun k l hkl z hz => ?_) fun z hz => ?_
  · exact
      hd.continuousOn.comp (by fun_prop) fun z hz =>
        mem_ball_zero_iff.2 ((hm _ (r0 k) (r1 k) z hz).trans_lt (by linarith [r0 k]))
  · have hrl : r l ≤ r k :=
      by
      have : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hd' :
      ∀ x ∈ Icc (r l) (r k),
        HasDerivAt (fun x : ℝ => φ (((1 - x : ℝ) : ℂ) * z))
          (deriv φ (((1 - x : ℝ) : ℂ) * z) * (-1 * z)) x :=
      fun x hx => by
      have hx0 := (r0 l).trans_le hx.1
      have hx1 := hx.2.trans_lt (r1 k)
      have h1 :=
        (hd.differentiableAt
            (isOpen_ball.mem_nhds
              (mem_ball_zero_iff.2
                ((hm x hx0 hx1 z hz).trans_lt (by linarith))))).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ) * z) (-1 * z) x :=
        by
        have := (((hasDerivAt_id x).const_sub 1).ofReal_comp).mul_const z
        simpa using this
      exact HasDerivAt.comp x h1 h2
    refine rad (r0 l) hrl hα hC hd' fun x hx => ?_
    have hx0 := (r0 l).trans_le hx.1
    have hx1 := hx.2.trans_lt (r1 k)
    have h3 := hm x hx0 hx1 z hz
    rw [norm_mul, neg_one_mul, norm_neg]
    refine
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)).trans
        ((h _ (mem_ball_zero_iff.2 (h3.trans_lt (by linarith)))).trans ?_)
    have h4 : (1 - ‖((1 - x : ℝ) : ℂ) * z‖) ^ (α - 1) ≤ x ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    gcongr
  · have h1 : Tendsto (fun k : ℕ => ((1 - r k : ℝ) : ℂ) * z) atTop (𝓝 z) :=
      by
      have h2 : Tendsto r atTop (𝓝 0) :=
        by
        change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0)
        simp_rw [one_div];
        exact
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 := ((continuous_ofReal.tendsto _).comp (h2.const_sub 1)).mul_const z
      simpa using h3
    exact (hd.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp h1

/-! ## 3. The return map near the circle -/

variable {c w : ℂ} {n : ℕ} {φ χ B : ℂ → ℂ}

/-- a closed set in the interior of the filled Julia set meets the basin in a compact set -/
lemma cpt (R : RI φ χ (cp c w) w) {T : Set ℂ} (hT : IsClosed T) (hTK : T ⊆ intK c) :
    ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ ∀ ζ ∈ ball (0 : ℂ) 1, φ ζ ∈ T → ‖ζ‖ ≤ ρ :=
  by
  have h1 : IsCompact (T ∩ closure (cp c w)) := cp_closure_compact.inter_left hT
  have h2 : T ∩ closure (cp c w) ⊆ cp c w := fun x hx => cp_closed hx.2 (hTK hx.1)
  have h3 := h1.image_of_continuousOn (R.diff.continuousOn.mono h2)
  obtain ⟨ρ, h4, h5⟩ : ∃ ρ < 1, ∀ x ∈ χ '' (T ∩ closure (cp c w)), ‖x‖ ≤ ρ :=
    by
    rcases (χ '' (T ∩ closure (cp c w))).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨m, hm, hmax⟩ := h3.exists_isMaxOn hne continuous_norm.continuousOn
      obtain ⟨x, hx, rfl⟩ := hm
      exact ⟨_, mem_ball_zero_iff.1 (R.maps (h2 hx)), fun y hy => hmax hy⟩
  refine
    ⟨max ρ (1 / 2), by positivity, max_lt h4 (by norm_num), fun ζ hζ h =>
      (h5 ζ ⟨φ ζ, ⟨h, subset_closure (R.rm.maps hζ)⟩, R.left ζ hζ⟩).trans (le_max_left _ _)⟩

/-- **`|B z| ≥ |z|^M` near the circle**, for a proper map `B` of the disk -/
lemma exists_M (hB : DifferentiableOn ℂ B (ball 0 1))
    (hp : ∀ ε < 1, ∃ ρ < 1, ∀ ζ ∈ ball (0 : ℂ) 1, ‖B ζ‖ ≤ ε → ‖ζ‖ ≤ ρ) :
    ∃ (ρ : ℝ) (M : ℕ),
      0 < ρ ∧ ρ < 1 ∧ 0 < M ∧ ∀ ζ : ℂ, ρ ≤ ‖ζ‖ → ‖ζ‖ < 1 → ‖ζ‖ ^ M ≤ ‖B ζ‖ :=
  by
  obtain ⟨ρ', h1, h2⟩ := hp (1 / 2) (by norm_num)
  set ρ := (1 + max ρ' 0) / 2 with hρ
  have hm : max ρ' 0 < 1 := max_lt h1 one_pos
  have hm0 := le_max_right ρ' 0
  have hm1 := le_max_left ρ' 0
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hB2 : ∀ ζ : ℂ, ρ ≤ ‖ζ‖ → ‖ζ‖ < 1 → 1 / 2 < ‖B ζ‖ := fun ζ h3 h4 => by
    by_contra! h; have := h2 ζ (mem_ball_zero_iff.2 h4) h; linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hρ1
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hM; norm_num at hM
  refine ⟨ρ, M, hρ0, hρ1, hM0, fun ζ hζ hζ1 => ?_⟩
  have key : ∀ ε ∈ Ioo (0 : ℝ) 1, ‖ζ‖ ^ M * (1 - ε) ≤ ‖B ζ‖ := fun ε hε =>
    by
    obtain ⟨r', r1, r2⟩ := hp (1 - ε) (by linarith [hε.1])
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt r1 hζ1)
    have hr2 := (le_max_left _ _).trans_lt hr
    have hr3 := (le_max_right _ _).trans_lt hr
    have hε1 : 0 < 1 - ε := by linarith [hε.2]
    set D := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r} with hD
    have hDo : IsOpen D :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hDc : closure D ⊆ {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ r} :=
      closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    have hne : ∀ z ∈ closure D, B z ≠ 0 := fun z hz =>
      norm_pos_iff.1 (by have := hB2 z (hDc hz).1 ((hDc hz).2.trans_lt hr1); linarith)
    have hG : DiffContOnCl ℂ (fun z => z ^ M / B z) D :=
      by
      refine DifferentiableOn.diffContOnCl ?_
      exact
        (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z ^ M) (closure D)).div
          (hB.mono fun z hz => mem_ball_zero_iff.2 ((hDc hz).2.trans_lt hr1)) hne
    have hf : ∀ z ∈ frontier D, ‖z ^ M / B z‖ ≤ (1 - ε)⁻¹ := fun z hz =>
      by
      rw [hDo.frontier_eq] at hz
      have h3 := hDc hz.1
      have h4 : 0 < ‖B z‖ := norm_pos_iff.2 (hne z hz.1)
      rw [norm_div, norm_pow, div_le_iff₀ h4]
      rcases h3.1.eq_or_lt with h5 | h5
      · rw [← h5]
        have h6 := hB2 z h3.1 (h3.2.trans_lt hr1)
        have h7 : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ hε1).2 (by linarith [hε.1])
        nlinarith
      · have h6 : ‖z‖ = r := le_antisymm h3.2 (not_lt.1 fun h => hz.2 ⟨h5, h⟩)
        have h7 : 1 - ε < ‖B z‖ := by
          by_contra! h
          have := r2 z (mem_ball_zero_iff.2 (h6 ▸ hr1)) h
          linarith
        calc
          ‖z‖ ^ M ≤ 1 := pow_le_one₀ (norm_nonneg _) (h3.2.trans hr1.le)
          _ = (1 - ε)⁻¹ * (1 - ε) := (inv_mul_cancel₀ hε1.ne').symm
          _ ≤ _ := by gcongr
    by_cases h3 : ρ = ‖ζ‖
    · rw [← h3]
      have h4 := hB2 ζ hζ hζ1
      have h5 : 0 ≤ ρ ^ M := by positivity
      nlinarith [hε.1, hε.2]
    · have h4 :=
        norm_le_of_forall_mem_frontier_norm_le
          (isBounded_ball.subset (fun z (hz : z ∈ D) => mem_ball_zero_iff.2 hz.2) :
            Bornology.IsBounded D)
          hG hf (subset_closure ⟨lt_of_le_of_ne hζ h3, hr3⟩ : ζ ∈ closure D)
      have h5 : 0 < ‖B ζ‖ := by have := hB2 ζ hζ hζ1; linarith
      rw [norm_div, norm_pow, div_le_iff₀ h5, inv_mul_eq_div, le_div_iff₀ hε1] at h4
      exact h4
  have h3 : Tendsto (fun ε : ℝ => ‖ζ‖ ^ M * (1 - ε)) (𝓝[>] 0) (𝓝 (‖ζ‖ ^ M * (1 - 0))) :=
    ((by fun_prop : Continuous fun ε : ℝ => ‖ζ‖ ^ M * (1 - ε)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero, mul_one] at h3
  exact
    le_of_tendsto h3
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using key ε hε)

/-! ## 4. The extension -/

/-- **The Riemann map of the immediate basin extends continuously to the closed disk.** -/
theorem basin_ext (hRM : Ident.RiemannMapping) (hn : 0 < n) (hw : (f c)^[n] w = w)
    (hd : ‖deriv (f c)^[n] w‖ < 1) (H : RiemannMap φ (cp c w) w) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall 0 1) ∧ EqOn g φ (ball 0 1) :=
  by
  have hK := attr_intK hn hw hd
  obtain ⟨χ, B, R⟩ := exists_ret hw hK H
  obtain ⟨L, η, hLc, hLK, T⟩ := exists_trap hn hw hd (crit_to hRM hn hw hd)
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, hex⟩ :=
    T.expand
      (1 + ‖c‖)
        -- `ζ` near the circle: `f (φ ζ)` is not in `L`
  obtain ⟨ρ₁, a1, a2, a3⟩ :=
    cpt R.toRI (hLc.isClosed.preimage (f_cont c)) fun z hz => f_intK_iff.1 (hLK hz)
  obtain ⟨ρ₂, M, b1, b2, b3, b4⟩ :=
    exists_M R.B_diff fun ε hε =>
      by
      have h1 : IsCompact (φ '' closedBall 0 ε) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          (H.diff.continuousOn.mono (closedBall_subset_ball hε))
      obtain ⟨ρ, -, h2, h3⟩ :=
        cpt R.toRI (h1.isClosed.preimage (iter_cont c n)) fun z hz =>
          by
          obtain ⟨b, hb, h⟩ := hz
          exact
            RootMap.intK_back n
              (by rw [← h]; exact cp_sub (H.maps (closedBall_subset_ball hε hb)))
      exact
        ⟨ρ, h2, fun ζ hζ h =>
          h3 ζ hζ ⟨B ζ, mem_closedBall_zero_iff.2 h, (R.B_conj ζ hζ).symm⟩⟩
  set ρ := max ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_left a1
  have hρ1 : ρ < 1 := max_lt a2 b2
  have hBk :
    ∀ (j : ℕ),
      ∀ ζ ∈ ball (0 : ℂ) 1, B^[j] ζ ∈ ball (0 : ℂ) 1 ∧ (f c)^[n * j] (φ ζ) = φ (B^[j] ζ) :=
    fun j ζ hζ => by
    induction j with
    | zero => exact ⟨hζ, rfl⟩
    | succ j ih =>
      exact
        ⟨by rw [iterate_succ_apply']; exact R.B_maps ih.1, by
          rw [Nat.mul_succ, add_comm, iterate_add_apply, ih.2, R.B_conj _ ih.1,
            iterate_succ_apply']⟩
  obtain ⟨α, hα, hα1, hgeo⟩ := geo hϑ0 hϑ1 M
  have hzK : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ i, ‖(f c)^[i] (φ ζ)‖ ≤ 1 + ‖c‖ := fun ζ hζ i =>
    norm_le_of_Gr'
      (by
        rw [Gr_iter, show Gr c (φ ζ) = 0 from interior_subset (cp_sub (H.maps hζ)),
          mul_zero])
        -- the estimate near the circle
  set A := (M : ℝ) / (1 - ρ) with hA
  have hA0 : 0 < A := div_pos (by exact_mod_cast b3) (by linarith)
  have hcauchy :
    ∀ ζ ∈ ball (0 : ℂ) 1,
      ∀ i, ‖deriv (fun b => (f c)^[i] (φ b)) ζ‖ ≤ 2 * (1 + ‖c‖) / (1 - ‖ζ‖) :=
    fun ζ hζ i =>
    by
    have hx : 0 < 1 - ‖ζ‖ := by have := mem_ball_zero_iff.1 hζ; linarith
    have hs : ball ζ (1 - ‖ζ‖) ⊆ ball 0 1 := fun y hy =>
      by
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball_zero_iff]; have := norm_le_norm_add_norm_sub' y ζ; linarith
    refine
      Complex.norm_deriv_le_div_of_mapsTo_ball
        (((iter_diff c i).comp_differentiableOn H.diff).mono hs) (fun y hy => ?_) hx
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by have := hzK y (hs hy) i; have := hzK ζ hζ i; linarith)
  have hnear :
    ∀ ζ ∈ ball (0 : ℂ) 1,
      ρ < ‖ζ‖ → ‖deriv φ ζ‖ ≤ 2 * (1 + ‖c‖) * C * A ^ α * (1 - ‖ζ‖) ^ (α - 1) :=
    fun ζ hζ hζρ => by
    have hζ1 := mem_ball_zero_iff.1 hζ
    have hx : 0 < 1 - ‖ζ‖ := by
      linarith
        -- the first time in the ball of radius `ρ`
    have hfin : ∃ j, ‖B^[j] ζ‖ ≤ ρ :=
      by
      obtain ⟨q, q0, q1, q2⟩ :=
        contr R.B_diff R.B_maps R.B_zero (by rw [R.B_deriv]; exact hd) hζ1
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hρ0 q1
      exact
        ⟨k,
          ((contr_iter q0 q1 q2 le_rfl k).trans
                (mul_le_of_le_one_right (pow_nonneg q0 k) hζ1.le)).trans
            hk.le⟩
    classical
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hfin = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => by
        have hf := Nat.find_spec hfin
        rw [h] at hf
        exact absurd hf (not_le.2 hζρ)
    have hk1 : ‖B^[k + 1] ζ‖ ≤ ρ := hk ▸ Nat.find_spec hfin
    have hk2 : ∀ j ≤ k, ρ < ‖B^[j] ζ‖ := fun j hj => not_le.1 (Nat.find_min hfin (by omega))
    have hlow : ∀ j ≤ k + 1, ‖ζ‖ ^ M ^ j ≤ ‖B^[j] ζ‖ := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := hk2 j (by omega)
        rw [iterate_succ_apply', pow_succ, pow_mul]
        exact
          (pow_le_pow_left₀ (by positivity) (ih (by omega)) M).trans
            (b4 _ ((le_max_right _ _).trans h1.le) (mem_ball_zero_iff.1 (hBk j ζ hζ).1))
    have h2 : 1 ≤ A * (1 - ‖ζ‖) * (M : ℝ) ^ k :=
      by
      have h3 :=
        one_add_mul_le_pow (a := ‖ζ‖ - 1) (by linarith [norm_nonneg ζ]) (M ^ (k + 1))
      rw [add_sub_cancel] at h3
      have h4 := h3.trans ((hlow (k + 1) le_rfl).trans hk1)
      push_cast at h4
      rw [hA, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith), one_mul]
      have h5 : (M : ℝ) * (1 - ‖ζ‖) * (M : ℝ) ^ k = (M : ℝ) ^ (k + 1) * (1 - ‖ζ‖) := by ring
      rw [h5]; linarith
    have h3 := hgeo A (1 - ‖ζ‖) hA0 hx k h2 (Nat.cast_nonneg M)
    have h4 :=
      hex (n * k) (φ ζ) (fun i _ => hzK ζ hζ i)
        (by
          rw [iterate_succ_apply', (hBk k ζ hζ).2]
          exact fun h =>
            absurd (a3 _ (hBk k ζ hζ).1 h)
              (not_le.2 ((le_max_left _ _).trans_lt (hk2 k le_rfl))))
    have h5 := hcauchy ζ hζ (n * k)
    have h6 :
      deriv (fun b => (f c)^[n * k] (φ b)) ζ = deriv (f c)^[n * k] (φ ζ) * deriv φ ζ :=
      (((iter_diff c (n * k)) (φ ζ)).hasDerivAt.comp ζ
          (H.diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).deriv
    rw [h6, norm_mul] at h5
    have h7 : ϑ ^ (n * k) ≤ ϑ ^ k :=
      pow_le_pow_of_le_one hϑ0.le hϑ1.le (Nat.le_mul_of_pos_left k hn)
    set E := ‖deriv (f c)^[n * k] (φ ζ)‖ with hE
    calc
      ‖deriv φ ζ‖ = 1 * ‖deriv φ ζ‖ := (one_mul _).symm
      _ ≤ (C * ϑ ^ (n * k) * E) * ‖deriv φ ζ‖ := by gcongr
      _ = C * ϑ ^ (n * k) * (E * ‖deriv φ ζ‖) := by ring
      _ ≤ C * (A ^ α * (1 - ‖ζ‖) ^ α) * (2 * (1 + ‖c‖) / (1 - ‖ζ‖)) := by gcongr; exact h7.trans h3
      _ = _ := by
        rw [Real.rpow_sub hx, Real.rpow_one]
        field_simp
          -- the estimate in the disk
  set C' := 2 * (1 + ‖c‖) * C * A ^ α + 2 * (1 + ‖c‖) / (1 - ρ) with hC'
  have hAα : 0 < A ^ α := Real.rpow_pos_of_pos hA0 α
  have hρ2 : 0 < 1 - ρ := by linarith
  have e1 : 0 ≤ 2 * (1 + ‖c‖) * C * A ^ α := by positivity
  have e2 : 0 ≤ 2 * (1 + ‖c‖) / (1 - ρ) := by positivity
  refine hl_ball H.diff (C := C') (by positivity) hα hα1 fun ζ hζ => ?_
  have hζ1 := mem_ball_zero_iff.1 hζ
  have hx : 0 < 1 - ‖ζ‖ := by linarith
  have h1 : 1 ≤ (1 - ‖ζ‖) ^ (α - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx (by linarith [norm_nonneg ζ])
      (by linarith)
  rcases le_or_gt ‖ζ‖ ρ with h | h
  · have h2 := hcauchy ζ hζ 0
    have h3 : 2 * (1 + ‖c‖) / (1 - ‖ζ‖) ≤ 2 * (1 + ‖c‖) / (1 - ρ) := by gcongr
    calc
      ‖deriv φ ζ‖ ≤ 2 * (1 + ‖c‖) / (1 - ρ) * 1 := by rw [mul_one]; exact h2.trans h3
      _ ≤ _ := by gcongr; linarith
  · refine (hnear ζ hζ h).trans ?_
    gcongr; linarith

end MLC.HypJ
