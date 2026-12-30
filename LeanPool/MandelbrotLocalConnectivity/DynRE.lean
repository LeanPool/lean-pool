/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DynRD

/-!
# Dynamic rays for all parameters, V: stability of the landing at a repelling point

* `imp`: the implicit function theorem for one equation in two complex variables, with the
  analytic local inverse of `(c, z) ↦ (c, F(c, z))`;
* `lower`: a lower Lipschitz bound in `z`, uniform in the parameter;
* `stab_per`: a periodic ray that lands at a repelling point;
* `stab`: **a preperiodic ray that lands at a preimage of a repelling point, away from `0`, exists
  down to the potential `0` and lands at the continuation of this point for all near parameters,
  in `M` or not**; the landing is uniform;
* `stab_cont`: the ray with its landing point is continuous in parameter and potential `t ≥ 0`;
  this is the field `Pseudo.Rays.stab` without the restriction to `M`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.DynR
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire

variable {Y : ℂ → ℂ → ℂ} {c₀ w : ℂ} {θ : ℝ} {n l : ℕ}

/-! ## 1. Local inverses that depend on the parameter -/

section
variable {F : ℂ × ℂ → ℂ} {d : ℂ}

/-- the derivative of `(c, z) ↦ (c, F(c, z))` is invertible if `∂F/∂z ≠ 0` -/
noncomputable def shear (L : ℂ × ℂ →L[ℂ] ℂ) (h : L (0, 1) ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod L)
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      ((L (0, 1))⁻¹ •
        (ContinuousLinearMap.snd ℂ ℂ ℂ -
          (L.comp (ContinuousLinearMap.inl ℂ ℂ ℂ)).comp (ContinuousLinearMap.fst ℂ ℂ ℂ))))
    (ContinuousLinearMap.ext fun x =>
      by
      have e : ∀ a b : ℂ, L (a, b) = L (a, 0) + b * L (0, 1) := fun a b =>
        by
        have : ((a, b) : ℂ × ℂ) = (a, 0) + b • ((0, 1) : ℂ × ℂ) := by ext <;> simp
        conv_lhs => rw [this]
        rw [map_add, map_smul, smul_eq_mul]
      ext
      · simp
      · change L (x.1, (L (0, 1))⁻¹ * (x.2 - L (x.1, 0))) = x.2
        rw [e]; field_simp; ring)
    (ContinuousLinearMap.ext fun x =>
      by
      have e : L x = L (x.1, 0) + x.2 * L (0, 1) :=
        by
        have : x = (x.1, 0) + x.2 • ((0, 1) : ℂ × ℂ) := by ext <;> simp
        conv_lhs => rw [this]
        rw [map_add, map_smul, smul_eq_mul]
      ext
      · simp
      · simp [e]; field_simp)

lemma snd_deriv {L : ℂ × ℂ →L[ℂ] ℂ} (hL : HasFDerivAt F L (c₀, w))
    (hd : HasDerivAt (fun z => F (c₀, z)) d w) : L (0, 1) = d :=
  by
  have h1 : HasDerivAt (fun z => F (c₀, z)) (L (0, 1)) w :=
    by
    have := (hL.comp w (hasFDerivAt_prodMk_right c₀ w)).hasDerivAt
    exact this.congr_deriv (by simp)
  exact h1.unique hd

/--
**The implicit function theorem**: if `∂F/∂z ≠ 0` at `(c₀, w)`, there is an analytic `h` with
`F(c, h(c, y)) = y`, `h(c₀, F(c₀, w)) = w`.
-/
theorem imp (hF : AnalyticAt ℂ F (c₀, w)) (hd : HasDerivAt (fun z => F (c₀, z)) d w)
    (hd0 : d ≠ 0) :
    ∃ h : ℂ × ℂ → ℂ,
      h (c₀, F (c₀, w)) = w ∧
        (∀ᶠ p in 𝓝 (c₀, F (c₀, w)), AnalyticAt ℂ h p ∧ F (p.1, h p) = p.2) :=
  by
  have hL := hF.hasStrictFDerivAt
  have h1 : (fderiv ℂ F (c₀, w)) (0, 1) ≠ 0 := by rw [snd_deriv hL.hasFDerivAt hd]; exact hd0
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, F p)
  have hG : HasStrictFDerivAt G (shear _ h1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (c₀, w) :=
    hasStrictFDerivAt_fst.prodMk hL
  have hGa : ContDiffAt ℂ ⊤ G (c₀, w) := contDiffAt_fst.prodMk hF.contDiffAt
  have hinv := hGa.to_localInverse hG.hasFDerivAt (by simp)
  refine ⟨fun p => (hGa.localInverse hG.hasFDerivAt (by simp) p).2, ?_, ?_⟩
  · have := hGa.localInverse_apply_image hG.hasFDerivAt (by simp)
    exact congrArg Prod.snd this
  · have h2 : AnalyticAt ℂ (hGa.localInverse hG.hasFDerivAt (by simp)) (G (c₀, w)) :=
      hinv.analyticAt
    filter_upwards [h2.eventually_analyticAt,
      (hGa.hasStrictFDerivAt hG.hasFDerivAt (by simp)).eventually_right_inverse] with p h3
      h4
    refine ⟨(ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _ |>.comp h3, ?_⟩
    have h5 := congrArg Prod.fst h4; have h6 := congrArg Prod.snd h4
    simp only [G] at h5 h6
    rw [← h6]; congr 1; exact Prod.ext h5.symm rfl

lemma lower_aux {L : ℂ × ℂ →L[ℂ] ℂ} (hL : HasStrictFDerivAt F L (c₀, w)) (h1 : L (0, 1) = d)
    {m : ℝ} (hm : m < ‖d‖) :
    ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((c₀, w), (c₀, w)),
      p.1.1 = p.2.1 → m * ‖p.1.2 - p.2.2‖ ≤ ‖F p.1 - F p.2‖ :=
  by
  filter_upwards [hL.isLittleO.def (sub_pos.2 hm)] with p h3 e
  have h4 : p.1 - p.2 = (p.1.2 - p.2.2) • ((0, 1) : ℂ × ℂ) := by ext <;> simp [e]
  have h5 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  rw [h4, map_smul, h1, norm_smul, h5, mul_one, smul_eq_mul] at h3
  have h6 := norm_sub_norm_le ((p.1.2 - p.2.2) * d) (F p.1 - F p.2)
  rw [norm_mul, norm_sub_rev ((p.1.2 - p.2.2) * d)] at h6
  linarith

/-- **A lower Lipschitz bound**, uniform for near parameters -/
theorem lower (hF : AnalyticAt ℂ F (c₀, w)) (hd : HasDerivAt (fun z => F (c₀, z)) d w)
    {m : ℝ} (hm : m < ‖d‖) :
    ∃ ρ > 0,
      ∀ c ∈ ball c₀ ρ,
        ∀ z ∈ ball w ρ, ∀ z' ∈ ball w ρ, m * ‖z - z'‖ ≤ ‖F (c, z) - F (c, z')‖ :=
  by
  obtain ⟨L, hL⟩ : ∃ L : ℂ × ℂ →L[ℂ] ℂ, HasStrictFDerivAt F L (c₀, w) :=
    ⟨_, hF.hasStrictFDerivAt⟩
  obtain ⟨ρ, hρ, hb⟩ :=
    Metric.eventually_nhds_iff_ball.1 (lower_aux hL (snd_deriv hL.hasFDerivAt hd) hm)
  refine ⟨ρ, hρ, fun c hc z hz z' hz' => hb ((c, z), (c, z')) ?_ rfl⟩
  rw [← ball_prod_same, ← ball_prod_same]
  exact ⟨⟨hc, hz⟩, ⟨hc, hz'⟩⟩

end

lemma iter_an (N : ℕ) (p : ℂ × ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ => (f p.1)^[N] p.2) p :=
  (contDiff_iter N).contDiffAt.analyticAt

lemma iter_hd (N : ℕ) (c z : ℂ) : HasDerivAt (fun z => (f c)^[N] z) (deriv (f c)^[N] z) z :=
  (iter_diff c N z).hasDerivAt

/-- the derivative of an iterate depends continuously on parameter and point -/
lemma deriv_cont (N : ℕ) : Continuous fun p : ℂ × ℂ => deriv (f p.1)^[N] p.2 :=
  by
  have e :
    (fun p : ℂ × ℂ => deriv (f p.1)^[N] p.2) = fun p =>
      ∏ j ∈ Finset.range N, 2 * (f p.1)^[j] p.2 :=
    funext fun p => (FinOrb.iter_deriv p.1 p.2 N).deriv
  rw [e]
  exact continuous_finsetProd _ fun j _ => continuous_const.mul (contDiff_iter j).continuous

/-! ## 2. Periodic rays -/

section
variable (hY : Boe Y)
include hY

omit hY in
/-- the landing point of a periodic ray is fixed by the return map -/
lemma lands_fix {c : ℂ} (h : Def Y c θ 0) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m)
    (hw : Pseudo.Lands (dyr Y) c θ w) : (f c)^[n] w = w :=
  by
  have h1 : Tendsto (fun t : ℝ => (f c)^[n] (dyr Y c θ t)) (𝓝[>] 0) (𝓝 ((f c)^[n] w)) :=
    (((f_cont c).iterate n).tendsto w).comp hw
  have h2 : Tendsto (fun t : ℝ => (2 : ℝ) ^ n * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => (2 : ℝ) ^ n * t) (𝓝 0) (𝓝 (2 ^ n * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by positivity : (0 : ℝ) < 2 ^ n) ht
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ (Tendsto.comp (g := dyr Y c θ) hw h2))
  filter_upwards [self_mem_nhdsWithin] with t ht using (dyr_per h le_rfl ht hθ).symm

/-- **Stability of a periodic ray that lands at a repelling point**, for all near parameters. -/
theorem stab_per (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ n * θ = θ + m) (h : Def Y c₀ θ 0)
    (hw : Pseudo.Lands (dyr Y) c₀ θ w) (hrep : 1 < ‖deriv (f c₀)^[n] w‖) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v c₀ ∧ v c₀ = w ∧ (∀ᶠ c in 𝓝 c₀, Def Y c θ 0 ∧ (f c)^[n] (v c) =
        v c ∧ 1 < ‖deriv (f c)^[n] (v c)‖ ∧ Pseudo.Lands (dyr Y) c θ (v c)) ∧
      ∀ ε > 0, ∃ τ > 0, ∀ᶠ c in 𝓝 c₀, ∀ t ∈ Ioc 0 τ, ‖dyr Y c θ t - v c‖ < ε := by
  have hfix := lands_fix h hθ hw
  set d := deriv (f c₀)^[n] w with hd
  have hd0 : d ≠ 0 := norm_pos_iff.1 (one_pos.trans hrep)
  obtain ⟨lam, hl1, hl2⟩ := exists_between hrep
  -- the continuation of the point
  obtain ⟨g, hg1, hg2⟩ := imp (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2 - p.2) (c₀ := c₀) (w := w)
      (d := d - 1) ((iter_an n _).sub analyticAt_snd)
    ((iter_hd n c₀ w).sub (hasDerivAt_id w)) (sub_ne_zero.2 fun e =>
      by rw [e, norm_one] at hrep; exact lt_irrefl _ hrep)
  simp only [hfix, sub_self] at hg1 hg2
  let v : ℂ → ℂ := fun c => g (c, 0)
  have hvc : Continuous fun c : ℂ => (c, (0 : ℂ)) := by fun_prop
  have hva : AnalyticAt ℂ v c₀ := AnalyticAt.comp (g := g) (f := fun c : ℂ => (c, (0 : ℂ)))
      hg2.self_of_nhds.1 (analyticAt_id.prod analyticAt_const)
  have hvfix : ∀ᶠ c in 𝓝 c₀, (f c)^[n] (v c) = v c := by
    filter_upwards [hvc.continuousAt.eventually hg2] with c hc using sub_eq_zero.1 hc.2
  -- the inverse branch
  obtain ⟨k, hk1, hk2⟩ := imp (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (iter_an n (c₀, w))
      (iter_hd n c₀ w) hd0
  simp only [hfix] at hk1 hk2
  obtain ⟨ρ, hρ, hlow⟩ := lower (F := fun p : ℂ × ℂ => (f p.1)^[n] p.2) (iter_an n (c₀, w))
      (iter_hd n c₀ w) hl2
  have horb : ∀ j < n, (f c₀)^[j] w ≠ 0 := fun j hj e => by
    refine hd0 ?_
    rw [hd, (FinOrb.iter_deriv c₀ w n).deriv]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hj) (by rw [e, mul_zero])
  have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, w), ∀ j ∈ Finset.range n, (f p.1)^[j] p.2 ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun j hj => (contDiff_iter
        j).continuous.continuousAt.eventually_ne (horb j (Finset.mem_range.1 hj))
  have hkc : ContinuousAt k (c₀, w) := hk2.self_of_nhds.1.continuousAt
  have hkp : ContinuousAt (fun p : ℂ × ℂ => (p.1, k p)) (c₀, w) := continuousAt_fst.prodMk hkc
  have hP : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, w), (AnalyticAt ℂ k p ∧ (f p.1)^[n] (k p) = p.2)
      ∧ k p ∈ ball w ρ ∧ ∀ j ∈ Finset.range n, (f p.1)^[j] (k p) ≠ 0 := by
    have h1 : ∀ᶠ p in 𝓝 (c₀, w), k p ∈ ball w ρ := hkc.preimage_mem_nhds (by
        rw [hk1]; exact ball_mem_nhds w hρ)
    refine hk2.and (h1.and ?_)
    refine hkp.eventually (p := fun p : ℂ × ℂ => ∀ j ∈ Finset.range n, (f p.1)^[j] p.2 ≠ 0) ?_
    change ∀ᶠ y : ℂ × ℂ in 𝓝 (c₀, k (c₀, w)), _
    rw [hk1]; exact hne
  obtain ⟨R₀, hR₀, hP⟩ := Metric.eventually_nhds_iff_ball.1 hP
  -- the radius
  set R := min R₀ ρ with hR
  have hR0 : 0 < R := lt_min hR₀ hρ
  set δ := R * (lam - 1) / (lam + 1) with hδ
  have hlam : 0 < lam := one_pos.trans hl1
  have hδ0 : 0 < δ := div_pos (mul_pos hR0 (by linarith)) (by linarith)
  have hδe : δ * (lam + 1) = R * (lam - 1) := div_mul_cancel₀ _ (by linarith)
  have hδR : δ < R := by nlinarith
  obtain ⟨T, hT, hT1⟩ : ∃ T > 0, Ioc 0 T ⊆ dyr Y c₀ θ ⁻¹' ball w (R / 2) := by
    obtain ⟨T, hT, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hw (ball_mem_nhds w (half_pos hR0)))
    exact ⟨T, hT, h1⟩
  have h2n : (1 : ℝ) < 2 ^ n := one_lt_pow₀ one_lt_two hn.ne'
  have h2n0 : (0 : ℝ) < 2 ^ n := by positivity
  set s' := T / 2 ^ (n + 1) with hs'
  have hs0 : 0 < s' := by positivity
  have hsb : s' < T / 2 ^ n := by
    rw [hs', pow_succ, ← div_div]; exact half_lt_self (by positivity)
  have hbT : T / 2 ^ n < T := div_lt_self hT h2n
  have hrep' : ∀ᶠ c in 𝓝 c₀, 1 < ‖deriv (f c)^[n] (v c)‖ := by
    have h1 : ContinuousAt (fun c => ‖deriv (f c)^[n] (v c)‖) c₀ :=
      (ContinuousAt.comp (g := fun p : ℂ × ℂ => deriv (f p.1)^[n] p.2) (f := fun c => (c, v c))
          (deriv_cont n).continuousAt (continuousAt_id.prodMk hva.continuousAt)).norm
    exact h1.eventually (lt_mem_nhds (by change 1 < ‖deriv (f c₀)^[n] (g (c₀, 0))‖; rw [hg1]; exact
        hrep))
  have hv0 : v c₀ = w := hg1
  have hev : ∀ᶠ c in 𝓝 c₀, Def Y c θ 0 ∧ (f c)^[n] (v c) = v c ∧ 1 < ‖deriv (f c)^[n]
      (v c)‖ ∧ ∀ j : ℕ, ∀ t ∈ Ioc 0 (T / (2 ^ n) ^ j), lam ^ j * ‖dyr Y c θ t - v c‖ ≤ 2 * R := by
    filter_upwards [near hY h le_rfl hs0 T (half_pos hR0), ball_mem_nhds c₀ hR0,
        hva.continuousAt.preimage_mem_nhds (by rw [hv0]; exact ball_mem_nhds w hδ0), hvfix, hrep']
        with c hc hcR hvδ hfx hrp
    have hvδ' : ‖v c - w‖ < δ := mem_ball_iff_norm.1 hvδ
    have hvρ : v c ∈ ball w ρ := mem_ball_iff_norm.2 (hvδ'.trans (hδR.trans_le (min_le_right _ _)))
    have hPc : ∀ y ∈ ball w R, _ := fun y hy => hP (c, y) (by
      rw [← ball_prod_same]; exact ⟨ball_subset_ball (min_le_left _ _) hcR, ball_subset_ball
          (min_le_left _ _) hy⟩)
    have hlowc : ∀ z ∈ ball w ρ, ∀ z' ∈ ball w ρ, lam * ‖z - z'‖ ≤ ‖(f c)^[n] z - (f c)^[n] z'‖ :=
        hlow c (ball_subset_ball (min_le_right _ _) hcR)
    have hball : ∀ y ∈ ball w R, k (c, y) ∈ ball w R := fun y hy => by
      have h1 := hlowc _ (hPc y hy).2.1 _ hvρ
      rw [(hPc y hy).1.2, hfx] at h1
      have h2 := mem_ball_iff_norm.1 hy
      have h3 := norm_sub_le (y - w) (v c - w)
      rw [sub_sub_sub_cancel_right] at h3
      have h4 := norm_add_le (k (c, y) - v c) (v c - w)
      rw [sub_add_sub_cancel] at h4
      rw [mem_ball_iff_norm]
      have h5 : lam * ‖k (c, y) - w‖ < lam * R := by nlinarith
      exact lt_of_mul_lt_mul_left h5 hlam.le
    -- the ray stays in the ball
    have hstay : ∀ j : ℕ, Def Y c θ (s' / (2 ^ n) ^ j) ∧ ∀ t ∈ Ioc (s' / (2 ^ n) ^ j) T,
        dyr Y c θ t ∈ ball w R := fun j => by
      induction j with
      | zero =>
        rw [pow_zero, div_one]
        refine ⟨hc.1, fun t ht => mem_ball_iff_norm.2 ?_⟩
        have h1 := hc.2 t ⟨ht.1.le, ht.2⟩
        have h2 : dyr Y c₀ θ t ∈ ball w (R / 2) := hT1 (⟨hs0.trans ht.1, ht.2⟩ : t ∈ Ioc 0 T)
        rw [mem_ball_iff_norm] at h2
        have h3 := norm_add_le (dyr Y c θ t - dyr Y c₀ θ t) (dyr Y c₀ θ t - w)
        rw [sub_add_sub_cancel] at h3; linarith
      | succ j ih =>
        obtain ⟨hD, hB⟩ := ih
        set σ := s' / (2 ^ n) ^ j with hσ
        have hσ0 : 0 < σ := by positivity
        have hσs : σ ≤ s' := div_le_self hs0.le (one_le_pow₀ h2n.le)
        rw [pow_succ, ← div_div]
        have e1 : (2 : ℝ) ^ n * (σ / 2 ^ n) = σ := mul_div_cancel₀ _ h2n0.ne'
        have hin : ∀ t ∈ Ioo (σ / 2 ^ n) (T / 2 ^ n), 2 ^ n * t ∈ Ioc σ T := fun t ht => by
          have h1 := (div_lt_iff₀ h2n0).1 ht.1; have h2 := (lt_div_iff₀ h2n0).1 ht.2
          exact ⟨by linarith, by linarith⟩
        obtain ⟨m, hm⟩ := hθ
        have hDc : ContinuousOn (fun t : ℝ => k (c, dyr Y c θ (2 ^ n * t))) (Ioo (σ / 2 ^ n)
            (T / 2 ^ n)) := fun t ht => by
          have h1 := hin t ht
          have h2 : ContinuousAt (dyr Y c θ) (2 ^ n * t) := (hD.ray hσ0.le).cont.continuousAt
              (Ioi_mem_nhds h1.1)
          have h3 : ContinuousAt (fun t : ℝ => (c, dyr Y c θ (2 ^ n * t))) t :=
              continuousAt_const.prodMk (ContinuousAt.comp (g := dyr Y c θ) (f :=
              fun t : ℝ => 2 ^ n * t) h2 (by fun_prop))
          exact (ContinuousAt.comp (g := k) (f := fun t : ℝ => (c, dyr Y c θ (2 ^ n * t)))
              (hPc _ (hB _ h1)).1.1.continuousAt h3).continuousWithinAt
        obtain ⟨h1, h2⟩ := extend hY (N := n) (a := σ / 2 ^ n) (b := T / 2 ^ n) (σ := σ) (q :=
            fun t => k (c, dyr Y c θ (2 ^ n * t))) (by positivity) (div_le_self hσ0.le h2n.le)
            (hσs.trans_lt hsb) hD
          (by rw [e1, hm]; exact hD.add m) hDc (fun t ht => by
            rw [hm, dyr_add hD hσ0.le (hin t ht).1]; exact (hPc _ (hB _ (hin t ht))).1.2)
          (fun t ht i hi => (hPc _ (hB _ (hin t ht))).2.2 i (Finset.mem_range.2 hi)) (fun t ht => by
            have ht' : t ∈ Ioo (σ / 2 ^ n) (T / 2 ^ n) := ⟨(div_le_self hσ0.le h2n.le).trans_lt
                ht.1, ht.2⟩
            have h1 := hPc _ (hB _ (hin t ht'))
            have h2 := hlowc _ h1.2.1 _ (ball_subset_ball (min_le_right _ _) (hB t ⟨ht.1,
                (ht.2.trans hbT).le⟩))
            rw [h1.1.2, dyr_per hD hσ0.le ht.1 ⟨m, hm⟩, sub_self, norm_zero] at h2
            have h3 : ‖k (c, dyr Y c θ (2 ^ n * t)) - dyr Y c θ t‖ ≤ 0 := by
              by_contra! h4; linarith [mul_pos hlam h4]
            exact sub_eq_zero.1 (norm_le_zero_iff.1 h3))
        refine ⟨h1, fun t ht => ?_⟩
        by_cases h3 : t < T / 2 ^ n
        · rw [h2 t ⟨ht.1, h3⟩]; exact hball _ (hB _ (hin t ⟨ht.1, h3⟩))
        · exact hB t ⟨(hσs.trans_lt hsb).trans_le (not_lt.1 h3), ht.2⟩
    have hlev : ∀ t : ℝ, 0 < t → ∃ j : ℕ, s' / (2 ^ n) ^ j < t := fun t ht => by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (s' / t) h2n
      exact ⟨j, by rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ ht] at hj; linarith⟩
    have hDef : Def Y c θ 0 := Def.of_forall le_rfl fun t ht => by
      obtain ⟨j, hj⟩ := hlev t ht
      exact (hstay j).1.mono hj.le
    have hin : ∀ t ∈ Ioc 0 T, dyr Y c θ t ∈ ball w R := fun t ht => by
      obtain ⟨j, hj⟩ := hlev t ht.1
      exact (hstay j).2 t ⟨hj, ht.2⟩
    refine ⟨hDef, hfx, hrp, fun j => ?_⟩
    induction j with
    | zero =>
      intro t ht
      rw [pow_zero, div_one] at ht
      have h1 := mem_ball_iff_norm.1 (hin t ht)
      have h2 := norm_sub_le (dyr Y c θ t - w) (v c - w)
      rw [sub_sub_sub_cancel_right] at h2
      rw [pow_zero, one_mul]; linarith
    | succ j ih =>
      intro t ht
      have h1 : 2 ^ n * t ∈ Ioc 0 (T / (2 ^ n) ^ j) := by
        refine ⟨mul_pos h2n0 ht.1, ?_⟩
        have := ht.2
        rw [pow_succ, ← div_div, le_div_iff₀ h2n0] at this; linarith
      have h2 : t ∈ Ioc 0 T := ⟨ht.1, ht.2.trans (div_le_self hT.le (one_le_pow₀ h2n.le))⟩
      have h3 := hlowc _ (ball_subset_ball (min_le_right _ _) (hin t h2)) _ hvρ
      rw [dyr_per hDef le_rfl ht.1 hθ, hfx] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hlam.le j)
      rw [pow_succ, mul_assoc]; exact h4.trans (ih _ h1)
  have hsm : ∀ ε > 0, ∃ τ > 0, ∀ c, (∀ j : ℕ, ∀ t ∈ Ioc 0 (T / (2 ^ n) ^ j), lam ^ j * ‖dyr Y c θ
      t - v c‖ ≤ 2 * R) → ∀ t ∈ Ioc 0 τ, ‖dyr Y c θ t - v c‖ < ε := fun ε hε => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * R / ε) hl1
    refine ⟨T / (2 ^ n) ^ j, by positivity, fun c hc t ht => ?_⟩
    rw [div_lt_iff₀ hε] at hj
    exact lt_of_mul_lt_mul_left ((hc j t ht).trans_lt hj) (by positivity)
  refine ⟨v, hva, hv0, hev.mono fun c hc => ⟨hc.1, hc.2.1, hc.2.2.1, Metric.tendsto_nhds.2 fun ε
      hε => ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨τ, hτ, h1⟩ := hsm ε hε
    filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
    rw [dist_eq_norm]; exact h1 c hc.2.2.2 t ht
  · obtain ⟨τ, hτ, h1⟩ := hsm ε hε
    exact ⟨τ, hτ, hev.mono fun c hc => h1 c hc.2.2.2⟩

/-! ## 3. Preperiodic rays -/

omit hY in
lemma tendsto_two (l : ℕ) :
    Tendsto (fun t : ℝ => (2 : ℝ) ^ l * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ => (2 : ℝ) ^ l * t) (𝓝 0) (𝓝 (2 ^ l * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (by positivity : (0 : ℝ) < 2 ^ l) ht

omit hY in
/-- the image of a ray that lands lands at the image point -/
lemma lands_iter {c : ℂ} (h : Def Y c θ 0) (hw : Pseudo.Lands (dyr Y) c θ w) (l : ℕ) :
    Pseudo.Lands (dyr Y) c (2 ^ l * θ) ((f c)^[l] w) :=
  by
  have h1 :
    Tendsto (fun t : ℝ => (f c)^[l] (dyr Y c θ (((2 : ℝ) ^ l)⁻¹ * t))) (𝓝[>] 0)
      (𝓝 ((f c)^[l] w)) :=
    by
    refine
      (((f_cont c).iterate l).tendsto w).comp
        (Tendsto.comp (g := dyr Y c θ) hw (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have : Tendsto (fun t : ℝ => ((2 : ℝ) ^ l)⁻¹ * t) (𝓝 0) (𝓝 (((2 : ℝ) ^ l)⁻¹ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ l)⁻¹) ht
  refine Tendsto.congr' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [dyr_iter h le_rfl (by positivity), mul_inv_cancel_left₀ (by positivity)]

/-- **Stability of landing at repelling points.** The ray of the preperiodic angle `θ` of `f_{c₀}`
lands at `w`, the orbit of `w` ends on a repelling cycle and does not meet `0` before. Then for
all near `c`, in `M` or not, the ray of
angle `θ` exists down to the potential `0` and lands at `v(c)`, the analytic continuation of `w`;
the landing is uniform. -/
theorem stab (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ (l + n) * θ = 2 ^ l * θ + m) (h : Def Y c₀ θ 0)
    (hw : Pseudo.Lands (dyr Y) c₀ θ w) (hrep : 1 < ‖deriv (f c₀)^[n] ((f c₀)^[l] w)‖)
    (horb : ∀ i < l, (f c₀)^[i] w ≠ 0) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v c₀ ∧ v c₀ = w ∧
      (∀ᶠ c in 𝓝 c₀, Def Y c θ 0 ∧ Pseudo.Lands (dyr Y) c θ (v c) ∧ (f c)^[l + n] (v c) =
          (f c)^[l] (v c) ∧ 1 < ‖deriv (f c)^[n] ((f c)^[l] (v c))‖ ∧ ∀ i < l, (f c)^[i] (v c)
          ≠ 0) ∧
      ∀ ε > 0, ∃ τ > 0, ∀ᶠ c in 𝓝 c₀, ∀ t ∈ Ioc 0 τ, ‖dyr Y c θ t - v c‖ < ε := by
  have h2l : (0 : ℝ) < 2 ^ l := by positivity
  have hφ : ∃ m : ℤ, 2 ^ n * (2 ^ l * θ) = 2 ^ l * θ + m := hθ.imp fun m hm => by
      rw [← hm, pow_add]; ring
  have hDφ : Def Y c₀ (2 ^ l * θ) 0 := by simpa using h.iter l
  obtain ⟨u, hu, hu0, hu1, hu2⟩ := stab_per hY hn hφ hDφ (lands_iter h hw l) hrep
  set y := (f c₀)^[l] w with hy
  -- the inverse branch of `f^l`
  have hd0 : deriv (f c₀)^[l] w ≠ 0 := by
    obtain ⟨d, h1, h2⟩ := iter_deriv_ne horb
    rwa [h2.deriv]
  obtain ⟨k, hk1, hk2⟩ := imp (F := fun p : ℂ × ℂ => (f p.1)^[l] p.2) (iter_an l (c₀, w))
      (iter_hd l c₀ w) hd0
  simp only [← hy] at hk1 hk2
  have hm0 : 0 < ‖deriv (f c₀)^[l] w‖ / 2 := half_pos (norm_pos_iff.2 hd0)
  obtain ⟨ρ, hρ, hlow⟩ := lower (F := fun p : ℂ × ℂ => (f p.1)^[l] p.2) (iter_an l (c₀, w))
      (iter_hd l c₀ w) (half_lt_self (norm_pos_iff.2 hd0))
  set m₀ := ‖deriv (f c₀)^[l] w‖ / 2
  have hne : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, w), ∀ j ∈ Finset.range l, (f p.1)^[j] p.2 ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun j hj => (contDiff_iter
        j).continuous.continuousAt.eventually_ne (horb j (Finset.mem_range.1 hj))
  have hkc : ContinuousAt k (c₀, y) := hk2.self_of_nhds.1.continuousAt
  have hkp : ContinuousAt (fun p : ℂ × ℂ => (p.1, k p)) (c₀, y) := continuousAt_fst.prodMk hkc
  have hP : ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, y), (AnalyticAt ℂ k p ∧ (f p.1)^[l] (k p) = p.2)
      ∧ k p ∈ ball w ρ ∧ ∀ j ∈ Finset.range l, (f p.1)^[j] (k p) ≠ 0 := by
    have h1 : ∀ᶠ p in 𝓝 (c₀, y), k p ∈ ball w ρ := hkc.preimage_mem_nhds (by
        rw [hk1]; exact ball_mem_nhds w hρ)
    refine hk2.and (h1.and ?_)
    refine hkp.eventually (p := fun p : ℂ × ℂ => ∀ j ∈ Finset.range l, (f p.1)^[j] p.2 ≠ 0) ?_
    change ∀ᶠ x : ℂ × ℂ in 𝓝 (c₀, k (c₀, y)), _
    rw [hk1]; exact hne
  obtain ⟨R, hR, hP⟩ := Metric.eventually_nhds_iff_ball.1 hP
  obtain ⟨T, hT, hT1⟩ : ∃ T > 0, Ioc 0 T ⊆ dyr Y c₀ θ ⁻¹' ball w (ρ / 2) := by
    obtain ⟨T, hT, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hw (ball_mem_nhds w (half_pos hρ)))
    exact ⟨T, hT, h1⟩
  obtain ⟨τ, hτ, hτ1⟩ := hu2 (R / 2) (half_pos hR)
  set b := min T (τ / 2 ^ l) with hb
  have hb0 : 0 < b := lt_min hT (by positivity)
  let v : ℂ → ℂ := fun c => k (c, u c)
  have hva : AnalyticAt ℂ v c₀ := AnalyticAt.comp (g := k) (f := fun c => (c, u c))
      (by rw [hu0]; exact hk2.self_of_nhds.1) (analyticAt_id.prod
      hu)
  have hv0 : v c₀ = w := by change k (c₀, u c₀) = w; rw [hu0, hk1]
  have hev : ∀ᶠ c in 𝓝 c₀, Def Y c θ 0 ∧ (f c)^[l + n] (v c) = (f c)^[l] (v c) ∧ 1 < ‖deriv (f
      c)^[n] ((f c)^[l] (v c))‖ ∧ (∀ i < l, (f c)^[i] (v c) ≠ 0) ∧
      ∀ t ∈ Ioo 0 b, m₀ * ‖dyr Y c θ t - v c‖ ≤ ‖dyr Y c (2 ^ l * θ) (2 ^ l * t) - u c‖ := by
    filter_upwards [near hY h le_rfl (half_pos hb0) T (half_pos hρ), hu1, hτ1,
        ball_mem_nhds c₀ (lt_min hR hρ), hu.continuousAt.preimage_mem_nhds (by
        rw [hu0]; exact ball_mem_nhds y (half_pos hR))] with c hc hc1 hc2 hcb hcu
    have hcu' : ‖u c - y‖ < R / 2 := mem_ball_iff_norm.1 hcu
    have hPc : ∀ z ∈ ball y R, _ := fun z hz => hP (c, z) (by
      rw [← ball_prod_same]; exact ⟨ball_subset_ball (min_le_left _ _) hcb, hz⟩)
    have hlowc : ∀ z ∈ ball w ρ, ∀ z' ∈ ball w ρ, m₀ * ‖z - z'‖ ≤ ‖(f c)^[l] z - (f c)^[l] z'‖ :=
        hlow c (ball_subset_ball (min_le_right _ _) hcb)
    have hPu := hPc (u c) (mem_ball_iff_norm.2 (by linarith))
    have hD := hc1.1
    have hin : ∀ t ∈ Ioo 0 b, 2 ^ l * t ∈ Ioc 0 τ := fun t ht => by
      have h1 := (lt_div_iff₀ h2l).1 (ht.2.trans_le (min_le_right _ _))
      exact ⟨mul_pos h2l ht.1, by linarith⟩
    have hb1 : ∀ t ∈ Ioo 0 b, dyr Y c (2 ^ l * θ) (2 ^ l * t) ∈ ball y R := fun t ht => by
      have h1 := hc2 _ (hin t ht)
      have h2 := norm_add_le (dyr Y c (2 ^ l * θ) (2 ^ l * t) - u c) (u c - y)
      rw [sub_add_sub_cancel] at h2
      exact mem_ball_iff_norm.2 (by linarith)
    have hqc : ContinuousOn (fun t : ℝ => k (c, dyr Y c (2 ^ l * θ) (2 ^ l * t))) (Ioo 0 b) :=
        fun t ht => by
      have h2 : ContinuousAt (dyr Y c (2 ^ l * θ)) (2 ^ l * t) := (hD.ray
          le_rfl).cont.continuousAt (Ioi_mem_nhds (hin t ht).1)
      have h3 : ContinuousAt (fun t : ℝ => (c, dyr Y c (2 ^ l * θ) (2 ^ l * t))) t :=
        continuousAt_const.prodMk (ContinuousAt.comp (g := dyr Y c (2 ^ l * θ)) (f :=
            fun t : ℝ => 2 ^ l * t) h2 (by fun_prop))
      exact (ContinuousAt.comp (g := k) (f := fun t : ℝ => (c, dyr Y c (2 ^ l * θ) (2 ^ l * t)))
          (hPc _ (hb1 t ht)).1.1.continuousAt h3).continuousWithinAt
    obtain ⟨h1, h2⟩ := extend hY (N := l) (a := 0) (b := b) (σ := b / 2) (q := fun t => k (c,
        dyr Y c (2 ^ l * θ) (2 ^ l * t))) le_rfl (half_pos hb0).le (half_lt_self hb0)
        hc.1 (by rwa [mul_zero]) hqc
      (fun t ht => (hPc _ (hb1 t ht)).1.2) (fun t ht i hi => (hPc _ (hb1 t ht)).2.2 i
          (Finset.mem_range.2 hi)) (fun t ht => by
        have ht0 : 0 < t := (half_pos hb0).trans ht.1
        have ht' : t ∈ Ioo 0 b := ⟨ht0, ht.2⟩
        have htT : t ≤ T := ht.2.le.trans (min_le_left _ _)
        have h3 := hc.2 t ⟨ht.1.le, htT⟩
        have h4 : dyr Y c₀ θ t ∈ ball w (ρ / 2) := hT1 (⟨ht0, htT⟩ : t ∈ Ioc 0 T)
        rw [mem_ball_iff_norm] at h4
        have h5 := norm_add_le (dyr Y c θ t - dyr Y c₀ θ t) (dyr Y c₀ θ t - w)
        rw [sub_add_sub_cancel] at h5
        have h6 := hlowc _ (hPc _ (hb1 t ht')).2.1 (dyr Y c θ t) (mem_ball_iff_norm.2 (by linarith))
        rw [(hPc _ (hb1 t ht')).1.2, dyr_iter hc.1 (half_pos hb0).le ht.1, sub_self, norm_zero]
            at h6
        have h7 : ‖k (c, dyr Y c (2 ^ l * θ) (2 ^ l * t)) - dyr Y c θ t‖ ≤ 0 := by
          by_contra! h8; linarith [mul_pos hm0 h8]
        exact sub_eq_zero.1 (norm_le_zero_iff.1 h7))
    have hvu : (f c)^[l] (v c) = u c := hPu.1.2
    refine ⟨h1, by rw [add_comm, Function.iterate_add_apply, hvu, hc1.2.1], by rw [hvu]; exact
        hc1.2.2.1, fun i hi => hPu.2.2 i (Finset.mem_range.2 hi), fun t ht => ?_⟩
    rw [h2 t ht]
    have h3 := hlowc _ (hPc _ (hb1 t ht)).2.1 _ hPu.2.1
    rwa [(hPc _ (hb1 t ht)).1.2, hPu.1.2] at h3
  have hunif : ∀ ε > 0, ∃ τ > 0, ∀ᶠ c in 𝓝 c₀, ∀ t ∈ Ioc 0 τ, ‖dyr Y c θ t - v c‖ < ε :=
      fun ε hε => by
    obtain ⟨τ', hτ', h1⟩ := hu2 (m₀ * ε) (by positivity)
    refine ⟨min (b / 2) (τ' / 2 ^ l), by positivity, ?_⟩
    filter_upwards [h1, hev] with c hc hc' t ht
    have h2 : t ∈ Ioo 0 b := ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hb0)⟩
    have h3 := (le_div_iff₀ h2l).1 (ht.2.trans (min_le_right _ _))
    exact lt_of_mul_lt_mul_left ((hc'.2.2.2.2 t h2).trans_lt (hc (2 ^ l * t) ⟨mul_pos h2l ht.1,
        by linarith⟩)) hm0.le
  refine ⟨v, hva, hv0, ?_, hunif⟩
  -- the ray lands
  filter_upwards [hev, hu1] with c hc hc1
  refine ⟨hc.1, ?_, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  have h1 : Tendsto (fun t : ℝ => ‖dyr Y c (2 ^ l * θ) (2 ^ l * t) - u c‖ / m₀) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => dyr Y c (2 ^ l * θ) (2 ^ l * t) - u c) (𝓝[>] 0) (𝓝 0) := by
      have := (Tendsto.comp (g := dyr Y c (2 ^ l * θ)) hc1.2.2.2 (tendsto_two l)).sub_const (u c)
      rwa [sub_self] at this
    simpa using h2.norm.div_const m₀
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ h1)
  filter_upwards [Ioo_mem_nhdsGT hb0] with t ht
  rw [le_div_iff₀ hm0, mul_comm]; exact hc.2.2.2.2 t ht

/--
**The ray with its landing point is continuous in parameter and potential**, near a parameter
where it lands at a preimage of a repelling point, away from `0`. This is `Pseudo.Rays.stab`,
without the restriction to `M`.
-/
theorem stab_cont (hn : 0 < n) (hθ : ∃ m : ℤ, 2 ^ (l + n) * θ = 2 ^ l * θ + m)
    (h : Def Y c₀ θ 0) (hw : Pseudo.Lands (dyr Y) c₀ θ w)
    (hrep : 1 < ‖deriv (f c₀)^[n] ((f c₀)^[l] w)‖) (horb : ∀ i < l, (f c₀)^[i] w ≠ 0) :
    ∃ B ∈ 𝓝 c₀,
      ∃ v : ℂ → ℂ,
        v c₀ = w ∧
          (∀ c ∈ B, Def Y c θ 0 ∧ Pseudo.Lands (dyr Y) c θ (v c)) ∧
            ContinuousOn (fun x : ℂ × ℝ => Pseudo.withEnd (v x.1) (dyr Y x.1 θ) x.2)
              (B ×ˢ Ici 0) :=
  by
  obtain ⟨v, -, hv0, hev, -⟩ := stab hY hn hθ h hw hrep horb
  refine
    ⟨_, eventually_eventually_nhds.2 hev, v, hv0, fun c hc =>
      ⟨hc.self_of_nhds.1, hc.self_of_nhds.2.1⟩, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨c, t⟩ := x
  have hc : ∀ᶠ a in 𝓝 c, _ := hx1
  obtain ⟨h1, h2, -, h4, h5⟩ := hc.self_of_nhds
  have ht0 : (0 : ℝ) ≤ t := hx2
  rcases ht0.eq_or_lt with rfl | ht
  · -- at the landing point
    obtain ⟨v', hv', hv'0, hev', hu⟩ := stab hY hn hθ h1 h2 h4 h5
    have hvv : ∀ᶠ a in 𝓝 c, v' a = v a := by
      filter_upwards [hev', hc] with a h6 h7 using tendsto_nhds_unique h6.2.1 h7.2.1
    refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
    obtain ⟨τ, hτ, h6⟩ := hu (ε / 2) (half_pos hε)
    have h7 : ∀ᶠ a in 𝓝 c, ‖v' a - v' c‖ < ε / 2 :=
      by
      have := hv'.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
      filter_upwards [this] with a ha using mem_ball_iff_norm.1 ha
    have h8 :
      ∀ᶠ p : ℂ × ℝ in 𝓝 (c, (0 : ℝ)),
        ((∀ t ∈ Ioc 0 τ, ‖dyr Y p.1 θ t - v' p.1‖ < ε / 2) ∧
            ‖v' p.1 - v' c‖ < ε / 2 ∧ v' p.1 = v p.1) ∧
          p.2 < τ :=
      by rw [nhds_prod_eq]; exact (h6.and (h7.and hvv)).prod_mk (gt_mem_nhds hτ)
    filter_upwards [nhdsWithin_le_nhds h8, self_mem_nhdsWithin] with p hp hp2
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hp
    have a5 : 0 ≤ p.2 := hp2.2
    rw [dist_eq_norm, Pseudo.withEnd_zero, ← hvv.self_of_nhds]
    rcases a5.eq_or_lt with a6 | a6
    · rw [← a6, Pseudo.withEnd_zero, ← a3]; linarith
    · rw [Pseudo.withEnd_ne _ _ a6.ne']
      have a7 := a1 p.2 ⟨a6, a4.le⟩
      have a8 := norm_add_le (dyr Y p.1 θ p.2 - v' p.1) (v' p.1 - v' c)
      rw [sub_add_sub_cancel] at a8; linarith
  · have h6 : ContinuousAt (fun p : ℂ × ℝ => dyr Y p.1 θ p.2) (c, t) :=
      dyr_joint hY h1 le_rfl ht
    refine (h6.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_snd.eventually
        (Ioi_mem_nhds (show (0 : ℝ) < ((c, t) : ℂ × ℝ).2 from ht))] with
      p hp
    exact (Pseudo.withEnd_ne _ _ (ne_of_gt hp)).symm

end

end MLC.DynR
