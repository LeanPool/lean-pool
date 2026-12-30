/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McLC
public import LeanPool.MandelbrotLocalConnectivity.DynRA
public import TauCeti.Analysis.Convex.SimplyConnected

/-! # Repelling periodic points are landing points [McM94, Theorem 6.8]

The proof is direct, without the linearization of the return map on the plane. `g`: the local
inverse of `F = f^l` at the fixed point `x`; `w_j = g^j(w)` for one point `w` near `x` outside
`K`.
* `Bk`: the ball at `x` with `g`; `Bk.exists_fat`: for infinitely many `j`, the ray through `w_j`
  contains a point `Q_j` of the ball whose distance to `K` is at least `η`. This is a count of the
  time (the logarithm of the potential) between two balls, with Koebe's estimate along rays.
* `lands`: two of the points `Q_j` are near to each other, so a path outside `K` joins `Q` to
  `g^p(Q)`. In the logarithmic coordinate `g^p` is a contraction to a point `2πiθ`, and the
  periodic ray `θ` lands at `x`. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.McL
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.RayL MLC.HypJ MLC.CoverFacts

variable {c : ℂ} {Φ : ℂ → ℂ}

/-- the first time when a continuous function reaches `ρ` -/
lemma first_hit {v : ℝ → ℝ} (hv : Continuous v) {s ρ : ℝ} (hs : s ≤ 0) (h0 : v s < ρ)
    (h1 : ρ < v 0) : ∃ τ, s < τ ∧ τ < 0 ∧ v τ = ρ ∧ ∀ t ∈ Ico s τ, v t < ρ :=
  by
  have hc : IsCompact (Icc s 0 ∩ v ⁻¹' Ici ρ) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hv)
  obtain ⟨τ, hτ, hmin⟩ :=
    hc.exists_isMinOn ⟨0, ⟨hs, le_rfl⟩, h1.le⟩ continuous_id.continuousOn
  have h2 : ∀ t ∈ Ico s τ, v t < ρ := fun t ht =>
    by
    by_contra! h
    exact
      absurd (hmin (⟨⟨ht.1, ht.2.le.trans hτ.1.2⟩, h⟩ : t ∈ Icc s 0 ∩ v ⁻¹' Ici ρ))
        (not_le.2 ht.2)
  have h3 : s < τ := lt_of_le_of_ne hτ.1.1 fun h => absurd hτ.2 (not_le.2 (h ▸ h0))
  have h4 : v τ = ρ := by
    refine le_antisymm ?_ hτ.2
    have h5 : τ ∈ closure (Ico s τ) := by rw [closure_Ico h3.ne]; exact ⟨h3.le, le_rfl⟩
    exact closure_minimal (fun t ht => (h2 t ht).le) (isClosed_le hv continuous_const) h5
  exact ⟨τ, h3, lt_of_le_of_ne hτ.1.2 fun h => by rw [h] at h4; linarith, h4, h2⟩

/-- the length of a ray where the distance to `K` is at most `d` -/
lemma ray_len (hΦ : Boettcher c Φ) (b : ℝ) {s t d : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (h : ∀ v ∈ Icc s t, infDist (psi Φ b v) (KJ c) ≤ d) :
    ‖psi Φ b t - psi Φ b s‖ ≤ 4 * d * (t - s) :=
  by
  let V : Set ℂ := {z | |z.im| ≤ 0} ∩ {z | z.re ∈ Icc s t}
  have hV : Convex ℝ V := str_convex.inter ((convex_Icc _ _).linear_preimage reLm)
  have hVr : ∀ z ∈ V, z = (z.re : ℂ) := fun z hz =>
    Complex.ext (by simp) (by have : |z.im| ≤ 0 := hz.1; simpa using this)
  have h1 :=
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := V) (f := psi Φ b) (C := 4 * d)
      (x := (s : ℂ)) (y := (t : ℂ))
      (fun z hz =>
        (psi_diff hΦ b).differentiableAt
          (str_open.mem_nhds (by rw [hVr z hz]; exact real_str _)))
      (fun z hz =>
        by
        have h2 :=
          koebe_ray hΦ (KJ_nonempty c) b (w := z) one_pos le_rfl
            (by have : |z.im| ≤ 0 := hz.1; linarith [Real.pi_gt_three]) (hz.2.2.trans ht)
        rw [one_mul] at h2
        refine h2.trans ?_
        have h3 := h _ hz.2
        rw [hVr z hz]
        exact mul_le_mul_of_nonneg_left h3 (by norm_num))
      hV ⟨by simp, by simpa only [mem_Icc, mem_ofPred_eq, ofReal_re, le_refl, true_and]
        using hst⟩ ⟨by simp, by simpa only [mem_Icc, mem_ofPred_eq, ofReal_re, le_refl, and_true]
        using hst⟩
  refine h1.trans ?_
  rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]

/-- a ball at the repelling fixed point `x` of `f^l`, with the inverse `g` -/
structure Bk (c x : ℂ) (l : ℕ) (g : ℂ → ℂ) (ρ u : ℝ) : Prop where
  l0 : 0 < l
  ρ0 : 0 < ρ
  u1 : 1 < u
  cont : ContinuousOn g (closedBall x ρ)
  inv : ∀ z ∈ closedBall x ρ, (f c)^[l] (g z) = z
  contr : ∀ z ∈ closedBall x ρ, ‖g z - x‖ ≤ ‖z - x‖ / u
  low : ∀ z ∈ closedBall x ρ, Gr c z < 1

lemma exists_Bk {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l] x = x)
    (hrep : 1 < ‖deriv (f c)^[l] x‖) (hxK : Gr c x = 0) : ∃ g ρ u, Bk c x l g ρ u :=
  by
  set μ := deriv (f c)^[l] x with hμ
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (one_pos.trans hrep)
  have hs : HasStrictDerivAt (f c)^[l] μ x :=
    ((iter_diff c l).analyticAt x).hasStrictDerivAt
  obtain ⟨u, hu, hu'⟩ := exists_between hrep
  let e := (hs.hasStrictFDerivAt_equiv hμ0).toOpenPartialHomeomorph (f c)^[l]
  have he : ∀ z, e z = (f c)^[l] z := fun z => rfl
  have hxs : x ∈ e.source :=
    (hs.hasStrictFDerivAt_equiv hμ0).mem_toOpenPartialHomeomorph_source
  have hxt : x ∈ e.target := by have := e.map_source hxs; rwa [he, hx] at this
  have hgx : e.symm x = x := by have := e.left_inv hxs; rwa [he, hx] at this
  obtain ⟨ρ₁, h1, h2⟩ := rep_ball hs.hasDerivAt hx hu' (lt_add_one ‖μ‖)
  have hcg : ContinuousAt e.symm x := e.symm.continuousAt hxt
  have h3 : ∀ᶠ z in 𝓝 x, z ∈ e.target ∧ ‖e.symm z - x‖ < ρ₁ ∧ Gr c z < 1 :=
    by
    refine
      Filter.Eventually.and (show ∀ᶠ z in 𝓝 x, z ∈ e.target from e.open_target.mem_nhds hxt)
        (Filter.Eventually.and ?_ ?_)
    · have h4 : Tendsto (fun z => ‖e.symm z - x‖) (𝓝 x) (𝓝 0) := by
        have := (hcg.tendsto.sub_const x).norm; rwa [hgx, sub_self, norm_zero] at this
      exact h4.eventually (gt_mem_nhds h1)
    · exact
        (Delay.Gr_continuous c).continuousAt.eventually_lt continuousAt_const
          (by rw [hxK]; exact one_pos)
  obtain ⟨ρ, h4, h5⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have h6 : ∀ z ∈ closedBall x (ρ / 2), z ∈ ball x ρ := fun z hz =>
    closedBall_subset_ball (by linarith) hz
  refine
    ⟨e.symm, ρ / 2, u, hl, by positivity, hu,
      e.symm.continuousOn.mono fun z hz => (h5 z (h6 z hz)).1, fun z hz => ?_, fun z hz =>
      ?_, fun z hz => (h5 z (h6 z hz)).2.2⟩
  · have := e.right_inv (h5 z (h6 z hz)).1; rwa [he] at this
  · have h7 := e.right_inv (h5 z (h6 z hz)).1
    have h8 := (h2 _ (h5 z (h6 z hz)).2.1.le).1
    rw [he] at h7
    rw [h7] at h8
    rw [le_div_iff₀ (one_pos.trans hu)]; linarith

section
variable {x : ℂ} {l : ℕ} {g : ℂ → ℂ} {ρ u : ℝ} (B : Bk c x l g ρ u)
include B

lemma Bk.maps {z : ℂ} (hz : z ∈ closedBall x ρ) : g z ∈ closedBall x ρ := by
  have h1 := B.contr z hz
  rw [mem_closedBall_iff_norm] at hz ⊢
  exact h1.trans ((div_le_self (norm_nonneg _) B.u1.le).trans hz)

lemma Bk.iter {z : ℂ} (hz : z ∈ closedBall x ρ) (j : ℕ) :
    g^[j] z ∈ closedBall x ρ ∧
      ‖g^[j] z - x‖ ≤ ‖z - x‖ / u ^ j ∧ (f c)^[l * j] (g^[j] z) = z :=
  by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨B.maps h1, (B.contr _ h1).trans ?_, ?_⟩
    · rw [pow_succ, ← div_div]; exact div_le_div_of_nonneg_right h2 (by linarith [B.u1])
    · rw [mul_add, mul_one, Function.iterate_add_apply, B.inv _ h1, h3]

lemma Bk.iter_cont (j : ℕ) : ContinuousOn g^[j] (closedBall x ρ) := by
  induction j with
  | zero => exact continuousOn_id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact B.cont.comp ih fun z hz => (B.iter hz j).1

/--
**Fat points.** `s j`, `b j`: logarithm of the potential, and angle, of `w_j = g^j(w)`; the ray `b
j` stays in the ball from the time `s j` to the time `τ j`.
-/
theorem Bk.exists_fat (hΦ : Boettcher c Φ) (h0 : Gr c 0 = 0) {w : ℂ} (hw : ‖w - x‖ < ρ)
    (hwK : 0 < Gr c w) :
    ∃ (b s τ : ℕ → ℝ) (η : ℝ),
      0 < η ∧
        (∀ j, ∃ m : ℤ, 2 ^ l * b (j + 1) = b j + m) ∧
          (∀ j, ∀ t ∈ Icc (s j) (τ j), psi Φ (b j) t ∈ closedBall x ρ) ∧
            (∀ j,
                ∀ t ∈ Icc (s j) (τ j),
                  t - l * Real.log 2 ∈ Icc (s (j + 1)) (τ (j + 1)) ∧
                    psi Φ (b (j + 1)) (t - l * Real.log 2 : ℝ) = g (psi Φ (b j) t)) ∧
              ∀ N, ∃ j ≥ N, ∃ t ∈ Icc (s j) (τ j), η ≤ infDist (psi Φ (b j) t) (KJ c) :=
  by
  set a := l * Real.log 2 with ha
  have ha0 : 0 < a := mul_pos (by exact_mod_cast B.l0) (Real.log_pos one_lt_two)
  have hwB : w ∈ closedBall x ρ := mem_closedBall_iff_norm.2 hw.le
  have hu0 : 0 < u := by
    linarith [B.u1]
      -- potentials
  have hG : ∀ j, 0 < Gr c (g^[j] w) := fun j =>
    by
    have h1 := Gr_iter c (g^[j] w) (l * j)
    rw [(B.iter hwB j).2.2] at h1
    rw [h1] at hwK
    exact (pos_iff_pos_of_mul_pos hwK).1 (by positivity)
  let s : ℕ → ℝ := fun j => Real.log (Gr c (g^[j] w))
  have hs1 : ∀ j, s (j + 1) = s j - a := fun j =>
    by
    have h1 := Gr_iter c (g^[j + 1] w) l
    rw [Function.iterate_succ_apply', B.inv _ (B.iter hwB j).1, ←
      Function.iterate_succ_apply' g] at h1
    simp only [s]
    rw [h1, Real.log_mul (by positivity) (hG _).ne', Real.log_pow, ha]; ring
  choose b hb using fun j => exists_ray hΦ (hG j)
  have hbs : ∀ j, psi Φ (b j) (s j) = g^[j] w := fun j => by
    rw [psi_real, Real.exp_log (hG j)]; exact (hb j).symm
  have hs0 : ∀ j, s j ≤ 0 := fun j => (Real.log_neg (hG j) (B.low _ (B.iter hwB j).1)).le
  have hbb : ∀ j, ∃ m : ℤ, 2 ^ l * b (j + 1) = b j + m := fun j =>
    by
    have h1 := psi_step hΦ l (b (j + 1)) (real_str (s (j + 1)))
    rw [hbs, Function.iterate_succ_apply', B.inv _ (B.iter hwB j).1, ← hbs j, ← ofReal_add,
      hs1 j, ← ha, sub_add_cancel] at h1
    obtain ⟨m, hm⟩ := psi_eq hΦ (real_str _) (real_str _) h1
    refine ⟨-m, ?_⟩
    have h2 :
      (2 * Real.pi * I : ℂ) * (b j) = 2 * Real.pi * I * ((2 ^ l * b (j + 1) : ℝ) + m) := by
      linear_combination hm
    have h3 := mul_left_cancel₀ two_pi_I_ne_zero h2
    have h4 : b j = 2 ^ l * b (j + 1) + m := by exact_mod_cast h3
    push_cast;
    linarith
      -- the exit times
  have hex :
    ∀ j,
      ∃ τ,
        s j < τ ∧
          τ < 0 ∧ ‖psi Φ (b j) τ - x‖ = ρ ∧ ∀ t ∈ Ico (s j) τ, ‖psi Φ (b j) t - x‖ < ρ :=
    fun j =>
    by
    refine
      first_hit (v := fun t : ℝ => ‖psi Φ (b j) t - x‖)
        ((psi_cont hΦ (b j)).sub continuous_const).norm (hs0 j) ?_ ?_
    · show ‖psi Φ (b j) (s j) - x‖ < ρ
      rw [hbs]
      exact
        (B.iter hwB j).2.1.trans_lt
          ((div_le_self (norm_nonneg _) (one_le_pow₀ B.u1.le)).trans_lt hw)
    · by_contra! h
      have h1 := B.low _ (mem_closedBall_iff_norm.2 h)
      rw [psi_Gr hΦ _ (real_str 0)] at h1
      simp at h1
  choose τ t1 t2 t3 t4 using hex
  have hin : ∀ j, ∀ t ∈ Icc (s j) (τ j), psi Φ (b j) t ∈ closedBall x ρ := fun j t ht =>
    mem_closedBall_iff_norm.2 <|
      by
      rcases ht.2.eq_or_lt with h | h
      · rw [h, t3]
      · exact (t4 j t ⟨ht.1, h⟩).le
  have hK0 : ∀ (b' t : ℝ) (i : ℕ), (f c)^[i] (psi Φ b' t) ≠ 0 := fun b' t i h =>
    by
    have h1 := Gr_iter c (psi Φ b' t) i
    rw [h, h0, psi_Gr hΦ _ (real_str t)] at h1
    exact (mul_pos (by positivity) (re_exp_pos (real_str t))).ne h1
  have hstep :
    ∀ j, ∀ t ∈ Icc (s j) (τ j), psi Φ (b (j + 1)) (t - a : ℝ) = g (psi Φ (b j) t) :=
    fun j =>
    by
    have h1 :
      EqOn (fun t : ℝ => psi Φ (b (j + 1)) (t - a : ℝ)) (fun t : ℝ => g (psi Φ (b j) t))
        (Icc (s j) (τ j)) :=
      by
      refine
        DynR.lift_unique (c := c) isPreconnected_Icc
          ((psi_cont hΦ _).comp (continuous_id.sub continuous_const)).continuousOn
          (B.cont.comp (psi_cont hΦ _).continuousOn (hin j))
          (fun t ht => ⟨l, fun i _ => hK0 _ _ _, ?_⟩) (left_mem_Icc.2 (t1 j).le) ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        obtain ⟨m, hm⟩ := hbb j
        rw [B.inv _ (hin j t ht), psi_step hΦ l _ (real_str _), hm, psi_add, ← ofReal_add, ←
          ha, sub_add_cancel]
      · show psi Φ (b (j + 1)) (s j - a : ℝ) = g (psi Φ (b j) (s j))
        rw [← hs1, hbs, hbs, Function.iterate_succ_apply']
    exact h1
  have hτ : ∀ j, τ j - a < τ (j + 1) := fun j =>
    by
    by_contra! h
    have h1 : τ (j + 1) + a ∈ Icc (s j) (τ j) :=
      ⟨by have := t1 (j + 1); rw [hs1] at this; linarith, by linarith⟩
    have h2 := B.contr _ (hin j _ h1)
    rw [← hstep j _ h1, add_sub_cancel_right, t3] at h2
    have h3 := mem_closedBall_iff_norm.1 (hin j _ h1)
    have h4 : ρ / u < ρ := div_lt_self B.ρ0 B.u1
    linarith [div_le_div_of_nonneg_right h3 hu0.le]
  have hκ : 0 < ρ - ρ / u := sub_pos.2 (div_lt_self B.ρ0 B.u1)
  refine
    ⟨b, s, τ, (ρ - ρ / u) / (16 * a), by positivity, hbb, hin, fun j t ht =>
      ⟨⟨by rw [hs1]; linarith [ht.1], by linarith [hτ j, ht.2]⟩, hstep j t ht⟩, fun N => ?_⟩
      -- a short passage
  obtain ⟨j, hj, hjd⟩ : ∃ j ≥ N, τ (j + 1) - (τ j - a) ≤ 2 * a :=
    by
    by_contra! h
    have h1 : ∀ k : ℕ, τ N + k * a ≤ τ (N + k) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := h (N + k) (by omega)
        rw [← add_assoc]; push_cast; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (-τ N / a)
    rw [div_lt_iff₀ ha0] at hk
    linarith [h1 k, t2 (N + k)]
  refine ⟨j + 1, by omega, ?_⟩
  by_contra! hcon
  have h1 : s (j + 1) ≤ τ j - a := by rw [hs1]; linarith [t1 j]
  have h2 :=
    ray_len hΦ (b (j + 1)) (hτ j).le (t2 (j + 1)).le fun v hv =>
      (hcon v ⟨h1.trans hv.1, hv.2⟩).le
  have h3 := B.contr _ (hin j (τ j) ⟨(t1 j).le, le_rfl⟩)
  rw [← hstep j _ ⟨(t1 j).le, le_rfl⟩, t3] at h3
  have h4 :=
    norm_sub_norm_le (psi Φ (b (j + 1)) (τ (j + 1)) - x)
      (psi Φ (b (j + 1)) (τ j - a : ℝ) - x)
  rw [sub_sub_sub_cancel_right, t3] at h4
  have h5 :
    4 * ((ρ - ρ / u) / (16 * a)) * (τ (j + 1) - (τ j - a)) ≤
      4 * ((ρ - ρ / u) / (16 * a)) * (2 * a) :=
    mul_le_mul_of_nonneg_left hjd (by positivity)
  have h6 : 4 * ((ρ - ρ / u) / (16 * a)) * (2 * a) = (ρ - ρ / u) / 2 := by field_simp; ring
  linarith

end

/-- the points of the sequence stay on the ray -/
lemma ray_pow {l : ℕ} {g : ℂ → ℂ} {b s τ : ℕ → ℝ}
    (h :
      ∀ j,
        ∀ t ∈ Icc (s j) (τ j),
          t - l * Real.log 2 ∈ Icc (s (j + 1)) (τ (j + 1)) ∧
            psi Φ (b (j + 1)) (t - l * Real.log 2 : ℝ) = g (psi Φ (b j) t))
    {i : ℕ} {t : ℝ} (ht : t ∈ Icc (s i) (τ i)) (p : ℕ) :
    t - p * (l * Real.log 2) ∈ Icc (s (i + p)) (τ (i + p)) ∧
      psi Φ (b (i + p)) (t - p * (l * Real.log 2) : ℝ) = g^[p] (psi Φ (b i) t) :=
  by
  induction p with
  | zero => simpa using ht
  | succ p ih =>
    obtain ⟨h1, h2⟩ := h (i + p) _ ih.1
    have e :
      t - ((p + 1 : ℕ) : ℝ) * (l * Real.log 2) =
        t - p * (l * Real.log 2) - l * Real.log 2 :=
      by push_cast; ring
    rw [e, ← add_assoc, Function.iterate_succ_apply', ← ih.2]; exact ⟨h1, h2⟩

/-- a repelling fixed point is not in the interior of the filled Julia set -/
lemma rep_notMem {l : ℕ} {x : ℂ} (hx : (f c)^[l] x = x) (hrep : 1 < ‖deriv (f c)^[l] x‖) :
    x ∉ interior {z | Gr c z = 0} := fun h =>
  by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x h
  obtain ⟨R, hR⟩ := (K_cpt c).isBounded.exists_norm_le
  have h1 : ∀ n : ℕ, ‖deriv (f c)^[l] x‖ ^ n ≤ R / (r / 2) := fun n =>
    by
    have h2 : HasDerivAt ((f c)^[l])^[n] (deriv (f c)^[l] x ^ n) x :=
      HasDerivAt.iterate x ((iter_diff c l) x).hasDerivAt hx n
    rw [← norm_pow, ← h2.deriv, ← Function.iterate_mul]
    refine
      norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) (iter_diff c _).diffContOnCl
        fun z hz => hR _ ?_
    have h3 : Gr c z = 0 := interior_subset (hb (sphere_subset_ball (by linarith) hz))
    change Gr c _ = 0
    rw [Gr_iter, h3, mul_zero]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / (r / 2)) hrep
  exact absurd (h1 n) (not_le.2 hn)

/-- the logarithmic coordinate on a disk outside `K` -/
lemma exists_lift (hΦ : Boettcher c Φ) {q : ℂ} {r : ℝ} (h : ∀ z ∈ ball q r, 0 < Gr c z) :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (ball q r) ∧ ∀ z ∈ ball q r, 0 < (L z).re ∧ Φ (exp (L z)) = z :=
  by
  let D : Set ℂ := {w | 1 < ‖w‖}
  let Ψ := Function.invFunOn Φ D
  have hon : ∀ z ∈ ball q r, Ψ z ∈ D ∧ Φ (Ψ z) = z := fun z hz =>
    by
    have h1 := boettcher_onto hΦ (h z hz)
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hd : DifferentiableOn ℂ Ψ (ball q r) := fun z hz =>
    by
    obtain ⟨h1, h2⟩ := hon z hz
    have h3 :=
      (Chart.hasDerivAt_invFunOn isOpen_out hΦ.diff hΦ.inj h1
          (Koebe.deriv_ne_zero_of_injOn isOpen_out hΦ.diff hΦ.inj h1)).differentiableAt
    rw [h2] at h3; exact h3.differentiableWithinAt
  rcases (ball q r).eq_empty_or_nonempty with he | hne
  · exact ⟨id, continuousOn_id, by rw [he]; simp⟩
  obtain ⟨L, hL, hL'⟩ :=
    exists_log isOpen_ball ((convex_ball q r).isSimplyConnected hne) hd fun z hz h1 => by
      have := (hon z hz).1; rw [h1] at this;
      simp only [D, mem_ofPred_eq, norm_zero] at this; linarith
  refine ⟨L, hL.continuousOn, fun z hz => ⟨?_, by rw [hL' z hz]; exact (hon z hz).2⟩⟩
  have h1 := (hon z hz).1
  rw [← hL' z hz] at h1
  have h2 : 1 < ‖exp (L z)‖ := h1
  rw [norm_exp] at h2; exact Real.one_lt_exp_iff.1 h2

/-- **A repelling fixed point of `f^l` in `K` is the landing point of a periodic ray.** -/
theorem lands (hΦ : Boettcher c Φ) (h0 : Gr c 0 = 0) {l : ℕ} (hl : 0 < l) {x : ℂ} (hx : (f c)^[l]
    x = x) (hrep : 1 < ‖deriv (f c)^[l] x‖) : ∃ θ : ℝ, (∃ p : ℕ, 0 < p ∧ ∃ m : ℤ, 2 ^ p * θ =
    θ + m) ∧ Ld (Crossing.rayG Φ) θ x := by
  have hxK : Gr c x = 0 := Gr_zero_of hl (B := ‖x‖) fun j => by rw [Function.iterate_mul,
      Function.iterate_fixed hx]
  obtain ⟨g, ρ, u, B⟩ := exists_Bk hl hx hrep hxK
  -- a point of the basin of infinity near `x`
  obtain ⟨w, hw, hwK⟩ : ∃ w, ‖w - x‖ < ρ ∧ 0 < Gr c w := by
    by_contra! hcon
    exact rep_notMem hx hrep (mem_interior.2 ⟨ball x ρ, fun z hz => le_antisymm (hcon z
        (mem_ball_iff_norm.1 hz)) (Gr_nonneg _ _), isOpen_ball, mem_ball_self B.ρ0⟩)
  obtain ⟨b, s, τ, η, hη, hb, hin, hstep, hfat⟩ := B.exists_fat hΦ h0 hw hwK
  -- two fat points that are near to each other
  obtain ⟨i, p, hp, t, ht, t', ht', hd, hd'⟩ : ∃ (i p : ℕ), 0 < p ∧ ∃ t ∈ Icc (s i) (τ i),
      ∃ t' ∈ Icc (s (i + p)) (τ (i + p)), ‖psi Φ (b i) t - psi Φ (b (i + p)) t'‖ < η ∧ η ≤ infDist
      (psi Φ (b (i + p)) t') (KJ c) := by
    choose j hj T hT hTη using hfat
    obtain ⟨q, -, φ, hφ, hq⟩ := (isCompact_closedBall x ρ).tendsto_subseq (x := fun N => psi Φ (b
        (j N)) (T N)) fun N => hin _ _ (hT N)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hq (η / 2) (by positivity)
    set n := max n₀ (j (φ n₀) + 1) with hn
    have h1 : j (φ n₀) + 1 ≤ j (φ n) := ((le_max_right _ _).trans hφ.le_apply).trans (hj (φ n))
    have h2 := hn₀ n₀ le_rfl
    have h3 := hn₀ n (le_max_left _ _)
    have e : j (φ n₀) + (j (φ n) - j (φ n₀)) = j (φ n) := by omega
    refine ⟨j (φ n₀), j (φ n) - j (φ n₀), by omega, T (φ n₀), hT _, T (φ n),
        by rw [e]; exact hT _, ?_, by rw [e]; exact hTη _⟩
    rw [e, ← dist_eq_norm]
    calc _ ≤ _ := dist_triangle_right _ _ q
      _ < η := by simp only [Function.comp] at h2 h3; linarith
  set a := l * Real.log 2 with ha
  have ha0 : 0 < a := mul_pos (by exact_mod_cast hl) (Real.log_pos one_lt_two)
  set Q := psi Φ (b i) t with hQ
  set Q' := psi Φ (b (i + p)) t' with hQ'
  have hQB : Q ∈ closedBall x ρ := hin i t ht
  obtain ⟨hu1, hu2⟩ := ray_pow hstep ht p
  rw [← ha] at hu1 hu2
  set t₁ := t - p * a with ht₁
  -- the lift of the segment
  have hball : ∀ z ∈ ball Q' η, 0 < Gr c z := fun z hz => lt_of_le_of_ne (Gr_nonneg _ _) fun h => by
    have h1 := infDist_le_dist_of_mem (x := Q') (show z ∈ KJ c from h.symm)
    rw [mem_ball'] at hz; linarith
  obtain ⟨L₀, hL₀, hL₀'⟩ := exists_lift hΦ hball
  let om : ℝ → ℂ := fun v => exp v + 2 * Real.pi * I * b (i + p)
  have hom : ∀ v : ℝ, 0 < (om v).re ∧ Φ (exp (om v)) = psi Φ (b (i + p)) v := fun v => by
    refine ⟨?_, rfl⟩
    have h1 : (om v).re = Real.exp v := by simp [om, exp_re]
    rw [h1]; exact Real.exp_pos v
  have hQ'b : Q' ∈ ball Q' η := mem_ball_self hη
  have hexp : ∀ ζ : ℂ, 0 < ζ.re → exp ζ ∈ {w : ℂ | 1 < ‖w‖} :=
      fun ζ h => by change 1 < ‖exp ζ‖; rw [norm_exp]; exact Real.one_lt_exp_iff.2 h
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℤ, om t' = L₀ Q' + n * (2 * Real.pi * I) := exp_eq_exp_iff_exists_int.1
      (hΦ.inj (hexp _ (hom t').1) (hexp _ (hL₀' Q' hQ'b).1) ((hom t').2.trans (hL₀' Q'
      hQ'b).2.symm))
  let L : ℂ → ℂ := fun z => L₀ z + n₁ * (2 * Real.pi * I)
  have hL : ∀ z ∈ ball Q' η, 0 < (L z).re ∧ Φ (exp (L z)) = z := fun z hz => by
    obtain ⟨h1, h2⟩ := hL₀' z hz
    refine ⟨by simpa [L] using h1, ?_⟩
    rw [show exp (L z) = exp (L₀ z) from exp_eq_exp_iff_exists_int.2 ⟨n₁, rfl⟩]; exact h2
  have hQb : Q ∈ ball Q' η := mem_ball_iff_norm.2 hd
  set ζ := L Q with hζ
  -- the path
  set P : Set ℂ := om '' uIcc t₁ t' ∪ L '' segment ℝ Q' Q with hP
  have hseg : segment ℝ Q' Q ⊆ ball Q' η := (convex_ball Q' η).segment_subset hQ'b hQb
  have hPc : IsPreconnected P := by
    refine IsPreconnected.union (om t') ⟨t', right_mem_uIcc, rfl⟩ ⟨Q', left_mem_segment ℝ _ _,
        hn₁.symm⟩ (isPreconnected_uIcc.image _ (by fun_prop)) ?_
    exact (convex_segment Q' Q).isPreconnected.image _ ((hL₀.mono hseg).add continuousOn_const)
  have hPB : ∀ z ∈ P, 0 < z.re ∧ Φ (exp z) ∈ closedBall x ρ := by
    rintro _ (⟨v, hv, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨(hom v).1, ?_⟩
      rw [(hom v).2]; exact hin _ _ (uIcc_subset_Icc hu1 ht' hv)
    · refine ⟨(hL z (hseg hz)).1, ?_⟩
      rw [(hL z (hseg hz)).2]; exact (convex_closedBall x ρ).segment_subset (hin _ _ ht') hQB hz
  have hζP : ζ ∈ P := Or.inr ⟨Q, right_mem_segment ℝ _ _, rfl⟩
  -- the contraction
  have hNp : (2 : ℝ) ^ (l * p) ≠ 0 := by positivity
  obtain ⟨m₁, hm₁⟩ : ∃ m : ℤ, 2 ^ (l * p) * b (i + p) = b i + m := by
    have := back_iter hb p i
    rwa [← pow_mul] at this
  obtain ⟨m₂, hm₂⟩ : ∃ m : ℤ, ζ = exp t + 2 * Real.pi * I * b i + m * (2 * Real.pi * I) := by
    refine exp_eq_exp_iff_exists_int.1 (hΦ.inj (hexp _ (hL Q hQb).1) (one_lt_arg (b i)
        (real_str t)) ((hL Q hQb).2.trans hQ))
  set κ : ℤ := m₁ - m₂ with hκ
  let T : ℂ → ℂ := fun z => (z + 2 * Real.pi * I * κ) / 2 ^ (l * p)
  have hNc : (2 : ℂ) ^ (l * p) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hTζ : T ζ = om t₁ := by
    have h1 : exp (t : ℂ) = 2 ^ (l * p) * exp (t₁ : ℂ) := by
      have h2 : exp ((p * a : ℝ) : ℂ) = 2 ^ (l * p) := by
        rw [ha, ← ofReal_exp, show (p : ℝ) * (l * Real.log 2) = ((l * p : ℕ) : ℝ)
            * Real.log 2 by push_cast; ring, Real.exp_natCast_mul, Real.exp_log two_pos]; push_cast;
                rfl
      rw [← h2, ← Complex.exp_add, ← ofReal_add, ht₁]; congr 2; ring
    have h3 : (2 : ℂ) ^ (l * p) * b (i + p) = b i + m₁ := by exact_mod_cast hm₁
    change (ζ + 2 * Real.pi * I * κ) / 2 ^ (l * p) = exp (t₁ : ℂ) + 2 * Real.pi * I * b (i + p)
    rw [div_eq_iff hNc, hm₂, h1, hκ]; push_cast; linear_combination (-(2 * Real.pi * I) : ℂ) * h3
  have hTP : T ζ ∈ P := by rw [hTζ]; exact Or.inl ⟨t₁, left_mem_uIcc, rfl⟩
  have hTre : ∀ z : ℂ, 0 < z.re → 0 < (T z).re := fun z hz => by
    have h1 : T z = (((2 : ℝ) ^ (l * p))⁻¹ : ℝ) * (z + 2 * Real.pi * I * κ) :=
        by simp only [T]; push_cast; rw [div_eq_inv_mul]
    rw [h1, re_ofReal_mul]
    refine mul_pos (by positivity) ?_
    simpa using hz
  have hTk : ∀ (k : ℕ) (z : ℂ), 0 < z.re → 0 < (T^[k] z).re := fun k => by
    induction k with
    | zero => exact fun z hz => hz
    | succ k ih => intro z hz; rw [Function.iterate_succ_apply']; exact hTre _ (ih z hz)
  have hTc : Continuous T := by fun_prop
  have hEc : ∀ k, ContinuousOn (fun z => Φ (exp (T^[k] z))) P := fun k =>
    hΦ.diff.continuousOn.comp (f := fun z => exp (T^[k] z)) (continuous_exp.comp (hTc.iterate
        k)).continuousOn fun z hz => hexp _ (hTk k z (hPB z hz).1)
  have hEp : ∀ z : ℂ, 0 < z.re → (f c)^[l * p] (Φ (exp (T z))) = Φ (exp z) := fun z hz => by
    rw [hΦ.iter _ _ (hexp _ (hTre z hz)), ← exp_natCast_mul]
    congr 1
    refine exp_eq_exp_iff_exists_int.2 ⟨κ, ?_⟩
    simp only [T]; push_cast
    rw [mul_div_cancel₀ _ hNc]; ring
  have hKne : ∀ ζ : ℂ, 0 < ζ.re → ∀ j, (f c)^[j] (Φ (exp ζ)) ≠ 0 := fun ζ hζ j h => by
    have h1 := Gr_iter c (Φ (exp ζ)) j
    rw [h, h0, Gr_boettcher hΦ (hexp _ hζ), norm_exp, Real.log_exp] at h1
    exact (mul_pos (by positivity) hζ).ne h1
  -- the iterates of `g^p` are the iterates of `T`
  have key : ∀ k : ℕ, ∀ z ∈ P, Φ (exp (T^[k] z)) = g^[p * k] (Φ (exp z)) := fun k => by
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      have h1 : EqOn (fun z => Φ (exp (T^[k + 1] z))) (fun z => g^[p * (k + 1)] (Φ (exp z))) P := by
        refine DynR.lift_unique (c := c) hPc (hEc _) ((B.iter_cont _).comp (hEc 0)
            fun z hz => (hPB z hz).2) (fun z hz => ⟨l * p, fun j _ => hKne _ (hTk _ z (hPB z
            hz).1) j, ?_⟩) hζP ?_
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have h2 := B.iter (hPB z hz).2 (p * k)
          rw [Function.iterate_succ_apply', hEp _ (hTk k z (hPB z hz).1), ih z hz,
              show p * (k + 1) = p + p * k by ring, Function.iterate_add_apply, (B.iter h2.1 p).2.2]
        · show Φ (exp (T^[k + 1] ζ)) = g^[p * (k + 1)] (Φ (exp ζ))
          rw [Function.iterate_succ_apply, ih _ hTP, hTζ, (hom t₁).2, hu2, mul_add, mul_one,
              Function.iterate_add_apply, (hL Q hQb).2]
      exact h1
  -- the limit
  have hlim : Tendsto (fun k => Φ (exp (T^[k] ζ))) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hu1' : 1 < u ^ p := one_lt_pow₀ B.u1 hp.ne'
    have h1 : Tendsto (fun k : ℕ => ‖Q - x‖ / (u ^ p) ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hu1')
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1
    rw [key k ζ hζP, (hL Q hQb).2, ← pow_mul]
    exact (B.iter hQB _).2.1
  -- the periodic ray
  have hN1 : (1 : ℝ) < 2 ^ (l * p) := one_lt_pow₀ one_lt_two (Nat.mul_pos hl hp).ne'
  set θ : ℝ := κ / (2 ^ (l * p) - 1) with hθ
  have hθ1 : 2 ^ (l * p) * θ = θ + κ := by
    have : (2 : ℝ) ^ (l * p) - 1 ≠ 0 := by linarith
    rw [hθ]; field_simp; ring
  refine ⟨θ, ⟨l * p, Nat.mul_pos hl hp, κ, hθ1⟩, ?_⟩
  obtain ⟨y, -, hy⟩ := ray_lands hΦ (Nat.mul_pos hl hp) ⟨κ, hθ1⟩
  suffices h : y = x by rw [← h]; exact hy
  set W := Complex.log (ζ - 2 * Real.pi * I * θ) with hW
  have hre : 0 < (ζ - 2 * Real.pi * I * θ).re := by simpa using (hL Q hQb).1
  have hWs : |W.im| < Real.pi / 2 := by
    rw [hW, log_im]; exact abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hWe : exp W = ζ - 2 * Real.pi * I * θ := exp_log fun h => by rw [h] at hre; simp at hre
  have hTit : ∀ k : ℕ, T^[k] ζ = exp (W - ((k * (p * a) : ℝ) : ℂ)) + 2 * Real.pi * I * θ :=
      fun k => by
    have h2 : exp ((p * a : ℝ) : ℂ) = 2 ^ (l * p) := by
      rw [ha, ← ofReal_exp, show (p : ℝ) * (l * Real.log 2) = ((l * p : ℕ) : ℝ) * Real.log 2 by
          push_cast; ring, Real.exp_natCast_mul, Real.exp_log two_pos]; push_cast; rfl
    induction k with
    | zero => simp [hWe]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have h3 : exp (W - (((k + 1 : ℕ) * (p * a) : ℝ) : ℂ)) = exp (W - ((k * (p * a) : ℝ) : ℂ))
          / 2 ^ (l * p) := by
        rw [← h2, ← Complex.exp_sub]; congr 1; push_cast; ring
      have h4 : (2 : ℂ) ^ (l * p) * θ = θ + κ := by exact_mod_cast hθ1
      rw [h3]
      change (_ + 2 * Real.pi * I * κ) / 2 ^ (l * p) = _
      rw [div_eq_iff hNc, add_mul, div_mul_cancel₀ _ hNc]; linear_combination (-(2 * Real.pi * I)
          : ℂ) * h4
  have hlim' : Tendsto (fun k => Φ (exp (T^[k] ζ))) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, -, hS⟩ := ld_sector hΦ hy hWs hε
    obtain ⟨n, hn⟩ := exists_nat_ge ((W.re - S) / (p * a))
    have hpa : 0 < p * a := mul_pos (by exact_mod_cast hp) ha0
    refine ⟨n, fun k hk => ?_⟩
    rw [dist_eq_norm, hTit k]
    refine hS _ (by simp) ?_
    rw [div_le_iff₀ hpa] at hn
    have h1 : (n : ℝ) * (p * a) ≤ k * (p * a) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        hpa.le
    rw [sub_re, ofReal_re]; linarith
  exact tendsto_nhds_unique hlim' hlim

/-- **[McM94, Theorem 6.8]**, the field `landing` of `LitRen.McM94P`, with a periodic angle
-/
theorem landing_per :
    ∀ c ∈ M,
      ∀ (z : ℂ) (n : ℕ),
        0 < n →
          (f c)^[n] z = z →
            1 < ‖deriv (f c)^[n] z‖ →
              ∃ θ : ℝ,
                (∃ p : ℕ, 0 < p ∧ ∃ m : ℤ, 2 ^ p * θ = θ + m) ∧ Pseudo.Lands Btt.Rb c θ z :=
  fun _ hc _ _ hn hz hd => lands (Btt.boett hc) (Btt.Gr_M hc) hn hz hd

theorem landing :
    ∀ c ∈ M,
      ∀ (z : ℂ) (n : ℕ),
        0 < n →
          (f c)^[n] z = z → 1 < ‖deriv (f c)^[n] z‖ → ∃ θ, Pseudo.Lands Btt.Rb c θ z :=
  fun c hc z n hn hz hd => (landing_per c hc z n hn hz hd).imp fun _ h => h.2

end MLC.McL
