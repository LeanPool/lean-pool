/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BoettA
public import LeanPool.MandelbrotLocalConnectivity.WakeCA
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB

/-!
# The Böttcher map of `z² + c` in two variables, II: the map `Y`

* `vb s c`: the solution of `v(s)² = v(s²) - c s²`, `v(0) = 1`, on `|s| < exp(-G_c(0))`; `vb_an`:
  it is analytic in `(s, c)`;
* `Yb w c = w vb(1/w, c)`: the point of `f_c` with the Böttcher coordinate `w`;
* **`boe : RecordWire.Boe Yb`** (Böttcher; Douady-Hubbard), without hypotheses. So `Centers.Ext
  Yb` (`ParamFacts.ext_of_boe`).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Btt
open MLC.FinOrb

variable {c s w : ℂ}

/-- the solution on the whole disk -/
noncomputable def vb (s c : ℂ) : ℂ := (exists_sol c).choose s

lemma vb_sol (c : ℂ) : Sol c (rad c) fun s => vb s c := (exists_sol c).choose_spec

/-- the domain of `vb` -/
def Db : Set (ℂ × ℂ) := {p | ‖p.1‖ < rad p.2}

lemma rad_cont : Continuous rad := by
  unfold rad
  exact Real.continuous_exp.comp (LitRen.Gr_joint.comp (continuous_id.prodMk continuous_const)).neg

lemma Db_open : IsOpen Db := isOpen_lt (by fun_prop) (rad_cont.comp continuous_snd)

lemma Db_star {s c : ℂ} (h : (s, c) ∈ Db) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((t : ℂ) * s, c) ∈ Db := by
  have h : ‖s‖ < rad c := h
  change ‖(t : ℂ) * s‖ < rad c
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt h

lemma Db_sq {p : ℂ × ℂ} (h : p ∈ Db) : (p.1 ^ 2, p.2) ∈ Db := sq_lt (r := rad p.2) h (rad_le _)

lemma vb_ne {p : ℂ × ℂ} (h : p ∈ Db) : vb (p.1 ^ 2) p.2 - p.2 * p.1 ^ 2 ≠ 0 :=
  (vb_sol p.2).ne (rad_le _) h (Db_sq h)

lemma vb_sq {p : ℂ × ℂ} (h : p ∈ Db) : vb p.1 p.2 ^ 2 = vb (p.1 ^ 2) p.2 - p.2 * p.1 ^ 2 :=
  (vb_sol p.2).eqn _ h

lemma vb_ne0 {p : ℂ × ℂ} (h : p ∈ Db) : vb p.1 p.2 ≠ 0 := fun h1 =>
  vb_ne h (by rw [← vb_sq h, h1]; norm_num)

/-- **`vb` is analytic in both variables together.** -/
theorem vb_an : ∀ p ∈ Db, AnalyticAt ℂ (fun q : ℂ × ℂ => vb q.1 q.2) p :=
  by
  have key :
    ∀ k : ℕ,
      ∀ p ∈ Db, ‖p.1‖ ^ 2 ^ k < r0 p.2 → AnalyticAt ℂ (fun q : ℂ × ℂ => vb q.1 q.2) p :=
    fun k => by
    induction k with
    | zero =>
      intro p hp h
      have hN : p ∈ Nr := (mem_Nr (s := p.1) (c := p.2)).2 (by simpa using h)
      refine (near_an p hN).congr ?_
      filter_upwards [Nr_open.mem_nhds hN, Db_open.mem_nhds hp] with q h1 h2
      exact (near_sol q.2).unique (vb_sol q.2) (mem_Nr.1 h1) h2
    | succ k ih =>
      intro p hp h
      have hp1 : ‖p.1‖ < 1 :=
        LT.lt.trans_le (b := rad p.2) hp
          (rad_le _)
            -- the square is analytic along the ray
      have h1 :
        ∀ t ∈ Icc (0 : ℝ) 1,
          ((t : ℂ) * p.1, p.2) ∈ Db ∧
            AnalyticAt ℂ (fun q : ℂ × ℂ => vb (q.1 ^ 2) q.2 - q.2 * q.1 ^ 2)
              ((t : ℂ) * p.1, p.2) :=
        fun t ht => by
        have h2 : ((t : ℂ) * p.1, p.2) ∈ Db := Db_star hp ht
        have h3 : ‖((t : ℂ) * p.1) ^ 2‖ ^ 2 ^ k < r0 p.2 :=
          by
          refine lt_of_le_of_lt ?_ h
          rw [norm_pow, ← pow_mul, ← pow_succ', norm_mul, norm_real,
            Real.norm_of_nonneg ht.1]
          exact
            pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg _))
              (mul_le_of_le_one_left (norm_nonneg p.1) ht.2) _
        have h4 := ih _ (Db_sq h2) h3
        have h5 : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.1 ^ 2, q.2)) ((t : ℂ) * p.1, p.2) :=
          (analyticAt_fst.pow 2).prod analyticAt_snd
        exact
          ⟨h2,
            (AnalyticAt.comp (g := fun q : ℂ × ℂ => vb q.1 q.2) (f := fun q : ℂ × ℂ =>
                  (q.1 ^ 2, q.2)) h4 h5).sub
              (analyticAt_snd.mul (analyticAt_fst.pow 2))⟩
      have h6 := (h1 1 (right_mem_Icc.2 zero_le_one)).2
      rw [ofReal_one, one_mul] at h6
      refine
        an_sqrt h6 ?_ (by filter_upwards [Db_open.mem_nhds hp] with q hq using vb_sq hq)
          (vb_ne0 hp)
      refine
        cont_sqrt (h := fun q : ℂ × ℂ => vb q.1 q.2) Db_open (s₀ := p.1) (c₀ := p.2)
          (fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.continuousAt⟩) (fun x hx => vb_sq hx)
          (fun x hx => vb_ne hx) (fun c => (vb_sol c).one) fun s c hs => ?_
      refine
        (vb_sol c).hol.continuousOn.comp (by fun_prop) fun t ht =>
          mem_ball_zero_iff.2 (show ‖(t : ℂ) * s‖ < rad c from hs t ht)
  intro p hp
  have hp1 : ‖p.1‖ < 1 := LT.lt.trans_le (b := rad p.2) hp (rad_le _)
  have h5 : Tendsto (fun n : ℕ => ‖p.1‖ ^ 2 ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (h5.eventually (gt_mem_nhds (r0_pos p.2))).exists
  exact key k p hp hk

/-- **The inverse Böttcher map**: the point of `f_c` with the Böttcher coordinate `w` -/
noncomputable def Yb (w c : ℂ) : ℂ := w * vb w⁻¹ c

lemma inv_mem (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) : ‖w⁻¹‖ < rad c := by
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  rw [lt_rad (inv_ne_zero h0), norm_inv, Real.log_inv, neg_neg]; exact h

lemma Yb_eq (w c : ℂ) : Yb w c = vb w⁻¹ c / w⁻¹ := by rw [Yb, div_inv_eq_mul, mul_comm]

lemma Yb_gr (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) : Gr c (Yb w c) = Real.log ‖w‖ :=
  by
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  rw [Yb_eq, (vb_sol c).Gr (rad_le c) (inv_ne_zero h0) (inv_mem hw h), norm_inv,
    Real.log_inv, neg_neg]

lemma Yb_dyn (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) : f c (Yb w c) = Yb (w ^ 2) c := by
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  have h1 := (vb_sol c).eqn _ (inv_mem hw h)
  beta_reduce at h1
  rw [f, Yb, Yb, mul_pow, h1, inv_pow]; field_simp; ring

lemma Yb_neg (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) : Yb (-w) c = -Yb w c := by
  have h1 := (vb_sol c).even (inv_mem hw h)
  rw [Yb, Yb, inv_neg, h1, neg_mul]

lemma Yb_iter (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) (n : ℕ) :
    1 < ‖w ^ 2 ^ n‖ ∧
      Gr c 0 < Real.log ‖w ^ 2 ^ n‖ ∧ (f c)^[n] (Yb w c) = Yb (w ^ 2 ^ n) c :=
  by
  induction n with
  | zero => simpa using ⟨hw, h⟩
  | succ n
    ih =>
    have e : w ^ 2 ^ (n + 1) = (w ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
    have h1 : 0 < Real.log ‖w ^ 2 ^ n‖ := Real.log_pos ih.1
    refine
      ⟨by rw [e, norm_pow]; exact one_lt_pow₀ ih.1 two_ne_zero, by
        rw [e, norm_pow, Real.log_pow]; push_cast; linarith [ih.2.1], ?_⟩
    rw [iterate_succ_apply', ih.2.2, Yb_dyn ih.1 ih.2.1, e]

lemma Yb_ne0 (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) : Yb w c ≠ 0 := fun h1 => by
  have := Yb_gr hw h; rw [h1] at this; linarith

/-- near `∞` the map is injective -/
lemma Yb_inj_far (c : ℂ) : ∃ δ > 0, ∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ → s ≠ 0 → t ≠ 0 → Yb s⁻¹ c =
    Yb t⁻¹ c → s = t := by
  have h0 : ‖(0 : ℂ)‖ < rad c := by rw [norm_zero]; exact rad_pos c
  have a := (vb_sol c).at h0
  -- `s / v(s)` has the derivative `1` at `0`
  have b : AnalyticAt ℂ (fun s => s / vb s c) 0 := analyticAt_id.div a
    (by rw [(vb_sol c).one]; exact one_ne_zero)
  have d : deriv (fun s => s / vb s c) 0 ≠ 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).div a.differentiableAt.hasDerivAt (by
        rw [(vb_sol c).one]; exact one_ne_zero)
    have h2 : deriv (fun s => s / vb s c) 0 = _ := h1.deriv
    rw [h2, (vb_sol c).one]; simp
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1
      (b.hasStrictDerivAt.eventually_left_inverse d)
  refine ⟨δ, hδ, fun s t hs ht s0 t0 h => ?_⟩
  have h2 : s / vb s c = t / vb t c := by
    rw [Yb_eq, Yb_eq, inv_inv, inv_inv] at h
    rw [← inv_div, h, inv_div]
  rw [← h1 s (mem_ball_zero_iff.2 hs), ← h1 t (mem_ball_zero_iff.2 ht), h2]

theorem Yb_inj {w' : ℂ} (hw : 1 < ‖w‖) (h : Gr c 0 < Real.log ‖w‖) (hw' : 1 < ‖w'‖)
    (h' : Gr c 0 < Real.log ‖w'‖) (he : Yb w c = Yb w' c) : w = w' := by
  have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
  have h0' : w' ≠ 0 := norm_pos_iff.1 (one_pos.trans hw')
  obtain ⟨δ, hδ, hi⟩ := Yb_inj_far c
  have hl : ∀ {w : ℂ}, 1 < ‖w‖ → ∀ᶠ n : ℕ in atTop, ‖(w ^ 2 ^ n)⁻¹‖ < δ := fun {w} hw => by
    have h1 : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).norm
    rw [norm_zero] at h2
    refine (h2.eventually (gt_mem_nhds hδ)).mono fun n hn => ?_
    simpa using hn
  -- some iterates agree
  have hex : ∃ n : ℕ, w ^ 2 ^ n = w' ^ 2 ^ n := by
    obtain ⟨n, h1, h2⟩ := ((hl hw).and (hl hw')).exists
    refine ⟨n, inv_injective (hi _ _ h1 h2 (inv_ne_zero (pow_ne_zero _ h0)) (inv_ne_zero
        (pow_ne_zero _ h0')) ?_)⟩
    rw [inv_inv, inv_inv, ← (Yb_iter hw h n).2.2, he, (Yb_iter hw' h' n).2.2]
  classical
  -- the first one is the `0`-th
  have h3 := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h4 | h4
  · rw [h4] at h3; simpa using h3
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
  have h5 := Nat.find_min hex (m := m) (by omega)
  rw [hm, Nat.succ_eq_add_one, pow_succ, pow_mul, pow_mul] at h3
  have h6 := (sq_eq_sq_iff_eq_or_eq_neg.1 h3).resolve_left h5
  obtain ⟨a, b, d⟩ := Yb_iter hw h m
  obtain ⟨a', b', d'⟩ := Yb_iter hw' h' m
  have h7 : Yb (w ^ 2 ^ m) c = Yb (w' ^ 2 ^ m) c := by rw [← d, he, d']
  rw [h6, Yb_neg a' b'] at h7
  exact absurd (self_eq_neg.1 h7.symm) (Yb_ne0 a' b')

/--
**The inverse Böttcher maps of the family `z² + c`** (Böttcher; Douady-Hubbard): `RecordWire.Boe`
for the explicit map `Yb`.
-/
theorem boe : RecordWire.Boe Yb
    where
  an w c hw
    h := by
    have h0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans hw)
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1⁻¹, p.2)) (w, c) :=
      (analyticAt_fst.inv h0).prod analyticAt_snd
    exact
      analyticAt_fst.mul
        (AnalyticAt.comp (g := fun q : ℂ × ℂ => vb q.1 q.2) (f := fun p : ℂ × ℂ =>
          (p.1⁻¹, p.2)) (vb_an _ (inv_mem hw h)) h1)
  gr _ _ hw h := Yb_gr hw h
  dyn _ _ hw h := Yb_dyn hw h
  inj _ _ _ hw h hw' h' he := Yb_inj hw h hw' h' he

theorem ext : Centers.Ext Yb := ParamFacts.ext_of_boe boe

end MLC.Btt
