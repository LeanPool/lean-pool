/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RecordWire
public import LeanPool.MandelbrotLocalConnectivity.ArmWire
public import LeanPool.MandelbrotLocalConnectivity.Sibling19

/-!
# The class of components of `RecordWire` with its disks, and the record of the actual sibling

`Cl`, `exists_cl`: the variant of `RecordWire.exists_full` that exposes the disks, coverings and
arm centers.
`exists_sb`: the structure `Sib19.Sb` for the members of the class. The word-level inputs are
`hland`, `hw`, `hsh` of `exists_sb`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sib21
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.RecordWire

/-! ## 1. The vertex of the arm of `D_0` and the vertex to which `w_0` converges at the root -/

/--
for real multipliers the return moves the points of the arm by a small hyperbolic distance
-/
lemma Bl_step {r b : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    ‖Bl (r : ℂ) b - b‖ ≤ (1 - r) * (1 - b) :=
  by
  obtain ⟨r0, r1⟩ := hr
  obtain ⟨b0, b1⟩ := hb
  have h1 : (0 : ℝ) < 1 - r := by linarith
  have h2 : (0 : ℝ) < 1 + r * b := by positivity
  have e : Bl (r : ℂ) b - b = ((-(b * (1 - r) * (1 - b) / (1 + r * b)) : ℝ) : ℂ) :=
    by
    have h1' : (1 : ℂ) - r ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : (1 : ℂ) + r * b ≠ 0 := by exact_mod_cast h2.ne'
    have h3 : (1 : ℂ) - r + r * (1 - r) * b ≠ 0 := by
      rw [show (1 : ℂ) - r + r * (1 - r) * b = (1 - r) * (1 + r * b) by ring];
      exact mul_ne_zero h1' h2'
    rw [Bl, conj_ofReal]; push_cast
    rw [div_sub' h3, div_eq_iff h3,
      show (1 : ℂ) - r + r * (1 - r) * b = (1 - r) * (1 + r * b) by ring]
    have h4 :
      (b * (1 - r) * (1 - b) / (1 + r * b) : ℂ) * (1 + r * b) = b * (1 - r) * (1 - b) :=
      div_mul_cancel₀ _ h2'
    linear_combination (1 - (r : ℂ)) * h4
  rw [e, norm_real, norm_neg,
    Real.norm_of_nonneg
      (by
        have : 0 ≤ 1 - b := by linarith
        positivity),
    div_le_iff₀ h2]
  have h4 : 0 ≤ (1 - r) * (1 - b) := mul_nonneg h1.le (by linarith)
  nlinarith [mul_nonneg h4 (mul_nonneg r0.le b0)]

/-- **At the root the attracting point `w_0` and the landing point of the arm of `D_0` have the
same limit.** Otherwise the arm would cross a circle on
which the limit of the return has no fixed point, and the return moves the points of the arm by
`O(1 - μ)`. -/
theorem vertex_collapse {ψ : ℂ → ℂ} {n : ℕ} (hn : 0 < n) (hψ1 : ContinuousAt ψ 1) {φ : ℂ → ℂ → ℂ}
    (h : ∀ μ ∈ ball (0 : ℂ) 1, NB (ψ μ) n μ (φ μ))
    {y : ℂ → ℂ} (hy : ∀ μ ∈ ball (0 : ℂ) 1, Land (φ μ) (y μ)) {l : Filter ℝ} [l.NeBot]
        (hl : Tendsto (fun x : ℝ => (x : ℂ)) l (𝓝 1))
    (hl' : ∀ᶠ x in l, x ∈ Ioo (0 : ℝ) 1) {a b : ℂ} (ha : Tendsto (fun x : ℝ => φ x 0) l (𝓝 a))
        (hb : Tendsto (fun x : ℝ => y x) l (𝓝 b)) : a = b := by
  by_contra hab
  have hd : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hab))
  obtain ⟨r, hr, hrF⟩ : ∃ r ∈ Ioo (0 : ℝ) ‖b - a‖, r ∉ (fun z => ‖z - a‖) '' {z | (f (ψ 1))^[n]
      z = z} := by
    by_contra! hcon
    exact (Ioo_infinite hd) (((finite_fix hn (ψ 1)).image _).subset hcon)
  have hballx : ∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) ∈ ball (0 : ℂ) 1 := fun x hx => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2
  have hcx : ∀ t ∈ Ico (0 : ℝ) 1, (t : ℂ) ∈ ball (0 : ℂ) 1 := fun x hx => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
  have hψl : Tendsto (fun x : ℝ => ψ x) l (𝓝 (ψ 1)) := hψ1.tendsto.comp hl
  -- the point of the arm on the circle
  have hex : ∀ᶠ x : ℝ in l, ∃ t ∈ Ico (0 : ℝ) 1, ‖φ x t - a‖ = r := by
    have e1 : ∀ᶠ x : ℝ in l, ‖φ x 0 - a‖ < r := by
      have := (ha.sub_const a).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually (gt_mem_nhds hr.1)
    have e2 : ∀ᶠ x : ℝ in l, r < ‖y x - a‖ := ((hb.sub_const a).norm).eventually (lt_mem_nhds hr.2)
    filter_upwards [e1, e2, hl'] with x h1 h2 h3
    have hN := h x (hballx x h3)
    have h4 : Tendsto (fun t : ℝ => ‖φ x t - a‖) (𝓝[<] 1) (𝓝 ‖y x - a‖) := ((hy x (hballx x
        h3)).radial.sub_const a).norm
    obtain ⟨t₁, h5, h6⟩ := ((h4.eventually (lt_mem_nhds h2)).and (Ico_mem_nhdsLT (zero_lt_one'
        ℝ))).exists
    have hm : MapsTo (fun t : ℝ => (t : ℂ)) (Icc 0 t₁) (ball 0 1) := fun t ht => hcx t ⟨ht.1,
        ht.2.trans_lt h6.2⟩
    have hc : ContinuousOn (fun t : ℝ => ‖φ x t - a‖) (Icc 0 t₁) :=
      ((hN.diff.continuousOn.comp continuous_ofReal.continuousOn hm).sub continuousOn_const).norm
    obtain ⟨t, h7, h8⟩ := intermediate_value_Icc h6.1 hc ⟨by simpa using h1.le, h5.le⟩
    exact ⟨t, ⟨h7.1, h7.2.trans_lt h6.2⟩, h8⟩
  have hex' : ∀ x : ℝ, ∃ t : ℝ, (∃ t ∈ Ico (0 : ℝ) 1, ‖φ x t - a‖ = r) → t ∈ Ico (0 : ℝ)
      1 ∧ ‖φ x t - a‖ = r := fun x => by
    by_cases hx : ∃ t ∈ Ico (0 : ℝ) 1, ‖φ x t - a‖ = r
    · obtain ⟨t, h1, h2⟩ := hx; exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose T hT using hex'
  set 𝒰 := Ultrafilter.of l
  have h𝒰 : (𝒰 : Filter ℝ) ≤ l := Ultrafilter.of_le _
  obtain ⟨z, hz⟩ := ultra_lim 𝒰 (g := fun x => φ x (T x)) (R := r + ‖a‖) (h𝒰 (by
    filter_upwards [hex] with x hx
    have := norm_add_le (φ x (T x) - a) a
    rw [sub_add_cancel, (hT x hx).2] at this; exact this))
  have hzr : ‖z - a‖ = r := tendsto_nhds_unique (hz.sub_const a).norm (tendsto_const_nhds.congr'
      (h𝒰 (by
    filter_upwards [hex] with x hx using (hT x hx).2.symm)))
  refine hrF ⟨z, ?_, hzr⟩
  have h1 := tendsto_iter' (hψl.mono_left h𝒰) hz n
  have h2 : Tendsto (fun x : ℝ => (f (ψ x))^[n] (φ x (T x)) - φ x (T x)) 𝒰 (𝓝 0) := by
    set B := ‖ψ 1‖ + 1
    have h3 : Tendsto (fun x : ℝ => 2 * (3 + B) * (1 - x)) 𝒰 (𝓝 0) := by
      have h4 : Tendsto (fun x : ℝ => (x : ℂ).re) l (𝓝 (1 : ℂ).re) := (continuous_re.tendsto
          1).comp hl
      simp only [ofReal_re, one_re] at h4
      have := (h4.const_sub 1).const_mul (2 * (3 + B))
      rw [sub_self, mul_zero] at this; exact this.mono_left h𝒰
    refine squeeze_zero_norm' (h𝒰 ?_) h3
    filter_upwards [hex, hl', hψl.norm.eventually (gt_mem_nhds (lt_add_one _))] with x hx hx1 hx2
    obtain ⟨h4, -⟩ := hT x hx
    set t := T x
    have hN := h x (hballx x hx1)
    have hx1' : ‖(x : ℂ)‖ < 1 := mem_ball_zero_iff.1 (hballx x hx1)
    rw [hN.eqn t (hcx t h4)]
    have hs := Bl_step hx1 h4
    have h5 : 0 < 1 - t := by linarith [h4.2]
    have hsub : ball (t : ℂ) (1 - t) ⊆ ball 0 1 := ball_subset_ball' (by
      rw [dist_zero_right, norm_real, Real.norm_of_nonneg h4.1]; linarith)
    have hb : ∀ u ∈ ball (0 : ℂ) 1, ‖φ x u‖ ≤ 2 + B := fun u hu =>
      (Kc_norm_le (interior_subset (hN.toCB.sub_Kc hn hx1' ⟨u, hu, rfl⟩))).trans (by linarith)
    have hB0 : 0 ≤ B := by positivity
    have hm : MapsTo (φ x) (ball (t : ℂ) (1 - t)) (closedBall (φ x t) (2 * (3 + B))) :=
        fun u hu => by
      rw [mem_closedBall_iff_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb u (hsub hu), hb t (hcx t h4)])
    have hlt : dist (Bl (x : ℂ) t) t < 1 - t := by
      rw [dist_eq_norm]; refine hs.trans_lt ?_
      nlinarith [hx1.1]
    have h6 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hN.diff.mono hsub) hm (z := Bl (x : ℂ)
        t) hlt
    rw [dist_eq_norm, dist_eq_norm] at h6
    refine h6.trans ?_
    calc 2 * (3 + B) / (1 - t) * ‖Bl (x : ℂ) t - t‖ ≤ 2 * (3 + B) / (1 - t) * ((1 - x) * (1 - t))
        := by gcongr
      _ = _ := by field_simp
  have h3 := h1.sub hz
  exact sub_eq_zero.1 (tendsto_nhds_unique h3 h2)

end MLC.Sib21


open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sib21
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.RecordWire
open MLC.Near.Cyc (sJ Disks Mid InjDisks OneRay Entry)

lemma sJ_atBot : Tendsto (fun J : ℝ => sJ J) atTop (comap re atBot) := by
  refine tendsto_comap_iff.2 ?_
  have h1 : Tendsto (fun J : ℝ => 1 - Real.exp (-1 / J)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun J : ℝ => -1 / J) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h3 := ((Real.continuous_exp.tendsto 0).comp h2).const_sub 1
      rw [Real.exp_zero, sub_self] at h3; exact h3
    · filter_upwards [eventually_gt_atTop 0] with J hJ using Near.Cyc.kap_pos hJ
  refine (Real.tendsto_log_nhdsGT_zero.comp h1).congr fun J => ?_
  simp [Near.Cyc.sJ_re]

/--
**The based disk with the label `1`.** The labels of the vertices at the center (`K.v i` is the
vertex of the arm of `D_i`) and those of the vertices near the root
(`w_i` converges to `α_i`) agree. In the paper both are "the vertex of `D_i`". -/
theorem vertex_label (hB : BasinFact) (hP : ParabolicFact) {κ εF C₀ Cδ ε : ℝ} (hκ : 0 < κ)
    (hε : 0 < ε) (hε1 : ε < 1) (S : SatComp κ εF) (X : Near.Cyc.Sat Cδ (Real.log ε))
    (D : Disks X) (hn : X.Z.n = S.k * S.nm) (hc : X.Z.c = fun s => S.ψ (1 + exp s))
    (hW0 : D.W 0 0 = 0) {t : ℤ}
    (hBt : ∀ j μ, ‖μ‖ < 1 → D.B j μ = lab (S.ψ μ) S.nm (S.V μ) (j + t)) (K : Config C₀)
    (k1 : K.c = S.ψ 0) (k2 : K.k = S.k) (k3 : K.nm = S.nm) {s : ℤ}
    (k4 : ∀ i, K.v i = lab (S.ψ 0) S.nm (S.V 0) (i + s)) (i : ℤ) : D.B i 0 = K.v i :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have hn0 : 0 < S.k * S.nm := by rw [← hn]; exact X.Z.n_pos
  have hnm := S.core.nm_pos
  have hψ1 : DifferentiableOn ℂ S.ψ (ball 0 1) :=
    S.core.chart.diff.mono (ball_subset_ball (by linarith))
  have hψa : AnalyticAt ℂ S.ψ 1 :=
    S.core.chart.diff.analyticAt
      (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, norm_one]; linarith))
  have hcyc := S.core.cyc
  obtain ⟨Φ, hΦ⟩ := lemma_5_1a hB hn0 hψ1.continuousOn hcyc
  have hNB : ∀ μ ∈ ball (0 : ℂ) 1, NB (S.ψ μ) (S.k * S.nm) μ (Φ μ 0) := fun μ hμ =>
    (hΦ μ hμ).1.nb hn0 (mem_ball_zero_iff.1 hμ)
  obtain ⟨y, hyd, hy⟩ := exists_vertex hn0 hψ1 hNB
  obtain ⟨j, hj⟩ :=
    vertex_eq hP hnm S.core.two_le S.core.prim hψ1 hψa hNB S.core.V_branch S.core.V_lim hyd
      hy
  have hVfix : ∀ μ : ℂ, ‖μ‖ < 1 → (f (S.ψ μ))^[S.nm] (S.V μ) = S.V μ := fun μ hμ =>
    fix_of_period (S.core.V_branch.per μ (mem_ball_zero_iff.2 hμ))
  have hlabj : ∀ μ : ℂ, ‖μ‖ < 1 → y μ = lab (S.ψ μ) S.nm (S.V μ) j := fun μ hμ =>
    by
    have := lab_iter hnm (hVfix μ hμ) 0 j
    rw [lab_zero, zero_add] at this
    rw [hj μ (mem_ball_zero_iff.2 hμ), this]
  have hyB : ∀ μ : ℂ, ‖μ‖ < 1 → y μ = D.B (j - t) μ := fun μ hμ => by
    rw [hlabj μ hμ, hBt _ μ hμ, sub_add_cancel]
      -- the coordinates at the center
  have hKc : Coords (S.ψ 0) (S.k * S.nm) 0 fun i => K.B i :=
    by
    have hd :
      ∀ a b : ℕ,
        a < S.k * S.nm → b < S.k * S.nm → a ≠ b → ¬((K.k * K.nm : ℕ) : ℤ) ∣ (b : ℤ) - a :=
      fun a b ha hb hab h => by
      rw [k2, k3] at h
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
      omega
    have hper : ∀ a : ℕ, K.B ((a % (S.k * S.nm) : ℕ) : ℤ) = K.B a := fun a =>
      by
      refine Center.Data.per_congr (n := K.k * K.nm) K.B_per ?_
      rw [k2, k3, Int.natCast_emod, Int.emod_def]; exact ⟨-(a / (S.k * S.nm : ℕ)), by ring⟩
    refine
      ⟨fun i _ => K.B_diff i, fun i _ => K.B_inj i,
        ⟨0, h0, by rw [Nat.cast_zero, K.B_zero, K.w_zero]⟩, fun b hb => ?_,
        fun i hi hin b hb => ?_, fun a ha b hb hab => K.B_disj a b (hd a b ha hb hab)⟩
    · have := K.B_step 0 b (mem_ball_zero_iff.1 hb)
      rw [ite_eq_left (dvd_zero _), k1] at this
      rw [Nat.cast_zero, this, hper, AMap.Bl_center]; norm_num
    · have := K.B_step i b (mem_ball_zero_iff.1 hb)
      rw [ite_eq_right (by have := hd 0 i hn0 hin hi.ne; simpa using this), k1] at this
      rw [this, hper]; push_cast; rfl
  have hK0 : EqOn (K.B 0) (Φ 0 0) (ball 0 1) := (hΦ 0 h0).2.2.2.2 _ hKc 0 hn0
  have hv0 : y 0 = K.v 0 :=
    by
    refine tendsto_nhds_unique (hy 0 h0).2.1.radial ((K.B_lim 0).congr' ?_)
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    exact
      hK0
        (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx.1]; exact hx.2)
          -- the label near the root
  have hper :
    ∀ r : ℝ,
      1 - ε < r →
        r < 1 →
          (f (S.ψ r))^[S.k * S.nm] (D.W 0 r) = D.W 0 r ∧
            m (S.k * S.nm) (S.ψ r) (D.W 0 r) = r :=
    fun r h1 h2 =>
    by
    obtain ⟨J, hJ, e1, e2⟩ := sJ_real (by linarith : 0 < r) h2
    have hre : (sJ J).re < Real.log ε := by
      rw [Near.Cyc.sJ_re, e1]; exact Real.log_lt_log (by linarith) (by linarith)
    have e3 := D.W_eq 0 J hJ hre
    rw [e1] at e3
    have e4 : (1 : ℂ) + exp (sJ J) = r := by rw [Near.Cyc.exp_sJ hJ, e1]; push_cast; ring
    have e5 : X.Z.c (sJ J) = S.ψ r := by rw [hc]; simp only [e4]
    have h3 := X.Z.mult 0 _ hre
    have h4 : (f (X.Z.c (sJ J)))^[X.Z.n] (X.Z.w 0 (sJ J)) = X.Z.w 0 (sJ J) :=
      by
      have := Near.Cyc.iter_w (Z := X.Z) hre 0 X.Z.n
      rw [this, X.Z.per]
    rw [e5, hn, e4, ← e3] at h3
    rw [e5, hn, ← e3] at h4
    exact ⟨h4, h3.deriv⟩
  have hφ0 : ∀ μ ∈ ball (0 : ℂ) 1, Φ μ 0 0 = D.W 0 μ := fun μ hμ =>
    by
    obtain ⟨φ, h1, h2⟩ :=
      basin_label hB hn0 hψ1 hcyc (D.W_diff 0) hW0 (by linarith : 0 < 1 - ε) (by linarith)
        hper μ hμ
    obtain ⟨Φ', h3, h4⟩ := h1.coords hn0 (mem_ball_zero_iff.1 hμ)
    rw [← h2, ← h4]; exact ((hΦ μ hμ).2.2.2.2 Φ' h3 0 hn0 h0).symm
  have hx1 : Tendsto (fun J : ℝ => Real.exp (-1 / J)) atTop (𝓝 1) :=
    by
    have h2 : Tendsto (fun J : ℝ => -1 / J) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    rw [Real.exp_zero] at h3; exact h3
  have hx2 : ∀ᶠ J : ℝ in atTop, Real.exp (-1 / J) ∈ Ioo (0 : ℝ) 1 :=
    by
    filter_upwards [eventually_gt_atTop 0] with J hJ
    exact ⟨Real.exp_pos _, by have := Near.Cyc.kap_pos hJ; linarith⟩
  have hx3 : ∀ᶠ J : ℝ in atTop, 0 < J ∧ (sJ J).re < Real.log ε :=
    (eventually_gt_atTop 0).and
      ((tendsto_comap.comp sJ_atBot).eventually (eventually_lt_atBot _))
  have key : X.A.α₀ 0 = X.A.α₀ (j - t) :=
    by
    refine
      vertex_collapse (l := map (fun J : ℝ => Real.exp (-1 / J)) atTop) hn0 hψa.continuousAt
        hNB (fun μ hμ => (hy μ hμ).2.1) ?_ (eventually_map.2 hx2) ?_ ?_
    · refine tendsto_map'_iff.2 ?_
      have := (continuous_ofReal.tendsto (1 : ℝ)).comp hx1
      rwa [ofReal_one] at this
    · refine tendsto_map'_iff.2 (((X.A.lim_w 0).comp sJ_atBot).congr' ?_)
      filter_upwards [hx2, hx3] with J h1 h2
      simp only [comp_apply]
      rw [hφ0 _
          (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg h1.1.le]; exact h1.2)]
      exact (D.W_eq 0 J h2.1 h2.2).symm
    · refine tendsto_map'_iff.2 (((X.A.lim_α (j - t)).comp sJ_atBot).congr' ?_)
      filter_upwards [hx2, hx3] with J h1 h2
      simp only [comp_apply]
      rw [hyB _ (by rw [norm_real, Real.norm_of_nonneg h1.1.le]; exact h1.2)]
      exact (D.B_eq _ J h2.1 h2.2).symm
  have hsame : X.Z.Same 0 (j - t) := by by_contra h; exact X.A.ne₀ 0 _ h key
  have h5 : lab (S.ψ 0) S.nm (S.V 0) (0 + t) = lab (S.ψ 0) S.nm (S.V 0) (0 + s) := by
    rw [← hBt 0 0 h00, ← k4, ← hv0, hyB 0 h00, D.B_same 0 _ hsame]
  have h6 : IsCycle (S.ψ 0) S.nm (S.V 0) (m S.nm (S.ψ 0) (S.V 0)) :=
    ⟨hnm, S.core.V_branch.per 0 h0, rfl⟩
  have h7 := lab_inj h6 h5
  rw [hBt i 0 h00, k4]
  exact
    Center.Data.per_congr (n := S.nm) (F := lab (S.ψ 0) S.nm (S.V 0))
      (fun i => lab_per _ _ _ _) (by rwa [show i + t - (i + s) = 0 + t - (0 + s) by ring])

end MLC.Sib21


open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sib21
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.RecordWire
open MLC.Near.Cyc (sJ Disks Mid InjDisks OneRay Entry)
open MLC.Crossing (Up)
open MLC.Cusp (Univ)

/-- a covering of the disk composed with a rotation -/
lemma based_rot {Y : Set ℂ} {α : ℂ} {P Q : ℂ → ℂ} (h : Moving.Based Y α P) {ω : ℂ}
    (hω : ‖ω‖ = 1) (hQ : ∀ z : ℂ, ‖z‖ < 1 → P (ω * z) = Q z) : Moving.Based Y α Q :=
  by
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
  have hm : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ ω * z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, hω, one_mul]
  refine ⟨?_, ?_, fun u hu => ?_, ?_⟩
  · refine
      (h.diff.comp (f := fun z => ω * z) (by fun_prop) fun z hz => (hm z).1 hz).congr
        fun z hz => ?_
    exact (hQ z (mem_ball_zero_iff.1 hz)).symm
  · have h1 :=
      h.cov.comp_homeomorph
        ((Homeomorph.mulLeft₀ ω hω0).subtype (p := fun z => z ∈ ball (0 : ℂ) 1) (q :=
          fun z => z ∈ ball (0 : ℂ) 1) hm)
    refine cast (congrArg (fun g => IsCoveringMapOn g Y) ?_) h1
    funext z
    exact hQ z (mem_ball_zero_iff.1 z.property)
  · rw [← hQ u (mem_ball_zero_iff.1 hu)]; exact h.maps _ ((hm u).1 hu)
  · rw [← hQ 0 (by simp), mul_zero]; exact h.zero

/--
**The class of the actual components, with the center.** As `RecordWire.Cls`, but the coverings
`D.cov j` are those of the configuration at the center up to a rotation, and `D.cov 1` is
the covering of the center `G` of Section 11 (`ArmWire.exists_center113`). -/
def Cl (Y : ℂ → ℂ → ℂ) (κ εF C₁ C Cc a₀ : ℝ) (k₁ : ℕ) {Cδ Λ : ℝ} (X : Near.Cyc.Sat Cδ Λ)
    (D : Disks X) : Prop :=
  Nonempty (Mid X D) ∧
    (k₁ ≤ X.Z.k → ∀ j, InjOn (D.cov j) (ball 0 (1 - a₀ / X.Z.k))) ∧
      ∃ (p : ℕ) (S : SatComp κ εF) (θ : ℤ → ℝ),
        Delay.Chain κ C₁ p S.ψ (S.k * S.nm) ∧
          S.k ≤ p ∧
            Ang Y S.ψ S.nm S.k S.V θ ∧
              X.U = Up p ∧
                X.Z.k = S.k ∧
                  X.Z.n = S.k * S.nm ∧
                    (X.Z.c = fun s => S.ψ (1 + exp s)) ∧
                      (∃ (E : Config C) (M : Config.Models E) (t s : ℤ),
                          E.c = S.ψ 0 ∧
                            E.k = S.k ∧
                              E.nm = S.nm ∧
                                E.ClosedBasins ∧
                                  (∀ i, E.v i = lab (S.ψ 0) S.nm (S.V 0) (i + s)) ∧
                                    (∀ j,
                                        ∃ ω : ℂ,
                                          ‖ω‖ = 1 ∧
                                            ∀ z : ℂ,
                                              ‖z‖ < 1 →
                                                D.cov j (ω * z) = M.P (j + t - s) z) ∧
                                      ∀ j d,
                                        X.R.pt j d 0 = Y (exp (dp (θ (j + t)) d)) (S.ψ 0)) ∧
                        ∃ G : ArmLoop.Rays Cc p,
                          G.Input ∧
                            G.c = S.ψ 0 ∧
                              G.D.k = S.k ∧
                                G.D.nm = S.nm ∧
                                  (∀ u : ℂ, ‖u‖ < 1 → D.cov 1 u = G.pr u) ∧
                                    EqOn G.ψ (fun w => Y w (S.ψ 0)) {w | 1 < ‖w‖}

/-- **Proposition 17.7 (entry) for the class `Cl`**: the proof of `RecordWire.entry_cls` -/
theorem entry_cl (hS : Near.Schottky) (hSl : Moving.Slodkowski) {Y : ℂ → ℂ → ℂ}
    {κ εF C₁ C Cc a₀ : ℝ} {k₁ : ℕ} {Cδ Λ : ℝ} (hCδ : 0 < Cδ) (hC₁ : 1 ≤ C₁) (hC : 1 ≤ C)
    (ha₀ : 1 ≤ a₀) (h113 : Prop113b Y κ εF) :
    Entry {X : Near.Cyc.Sat Cδ Λ | ∃ D : Disks X, Cl Y κ εF C₁ C Cc a₀ k₁ X D} :=
  by
  set 𝓒 := {X : Near.Cyc.Sat Cδ Λ | ∃ D : Disks X, Cl Y κ εF C₁ C Cc a₀ k₁ X D}
  have hD : ∀ X, ∀ hX : X ∈ 𝓒, Cl Y κ εF C₁ C Cc a₀ k₁ X (Classical.choose hX) :=
    fun X hX => Classical.choose_spec hX
  refine
    Near.Cyc.prop_17_7 hCδ hS hSl (D := fun X hX => Classical.choose hX)
      ⟨a₀, ha₀, k₁, fun X hX => (hD X hX).2.1⟩
      (Near.Cyc.lemma_17_4 (fun X hX => (hD X hX).1.some) fun a ha => ?_)
  obtain ⟨K, N, H⟩ := h113 C₁ C hC₁ hC a ha
  refine ⟨K, N, fun X hX hk => ?_⟩
  obtain
    ⟨-, -, p, S, θ, h1, h2, h3, h4, h5, h6, -, ⟨E, M, t, s, e1, e2, e3, e4, e5, e6, e7⟩,
      -⟩ :=
    hD X hX
  obtain ⟨j, L, b1, b2, b3⟩ := H p S θ h1 h2 (h5 ▸ hk) h3 E M s e1 e2 e3 e4 e5
  obtain ⟨ω, hω, hr⟩ := e6 (j - t)
  refine ⟨j - t, fun d => ω * L d, ?_, by simpa using b2.const_mul ω, fun d hd => ?_⟩
  · rw [h6, h4]; exact continuousOn_const.mul b1
  · rw [h6, h4] at hd
    obtain ⟨b4, b5⟩ := b3 d hd
    rw [mem_ball_zero_iff] at b4
    have hk0 : (0 : ℝ) ≤ a / S.k := by positivity
    refine ⟨by rw [h5, mem_ball_zero_iff, norm_mul, hω, one_mul]; exact b4, ?_⟩
    rw [hr _ (by linarith), e7, sub_add_cancel]; exact b5

end MLC.Sib21


open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sib21
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.RecordWire
open MLC.Near.Cyc (sJ Disks Mid InjDisks OneRay Entry)
open MLC.Crossing (Up)
open MLC.Cusp (Univ)

/-- the disks `D` with the covering of the center of Section 11 at the index `1` -/
lemma swap_cov {C Cδ Λ Cc p : ℝ} {X : Near.Cyc.Sat Cδ Λ} (D : Disks X) (hM : Mid X D)
    {E : Config C} {M : Config.Models E} {t s : ℤ} (e6 : ∀ j, D.cov j = M.P (j + t - s))
    (G : ArmLoop.Rays Cc p) (hw : range G.w = range fun i => D.W i 0)
    (hv : D.B 1 0 = G.β 1 1) :
    ∃ D' : Disks X,
      Nonempty (Mid X D') ∧
        D'.W = D.W ∧
          D'.B = D.B ∧
            (∀ j,
                ∃ ω : ℂ,
                  ‖ω‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → D'.cov j (ω * z) = M.P (j + t - s) z) ∧
              (∀ u : ℂ, ‖u‖ < 1 → D'.cov 1 u = G.pr u) ∧
                ∀ j, ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → D.cov j (ω * z) = D'.cov j z :=
  by
  have h1 := D.based 1
  obtain ⟨ω, hω, hr⟩ :=
    ArmWire.exists_rot G.pr_univ (by rw [hw]; exact ArmWire.Based.univ h1)
      (by rw [h1.zero, hv, G.pr_zero])
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
  set cov : ℤ → ℂ → ℂ := fun j => if j = 1 then G.pr else D.cov j with hcov
  have c1 : cov 1 = G.pr := by simp [hcov]
  have c2 : ∀ j, j ≠ 1 → cov j = D.cov j := fun j hj => by simp [hcov, hj]
  let D' : Disks X :=
    { D with
      cov := cov
      based := fun j => by
        by_cases hj : j = 1
        · subst hj; rw [c1]; exact based_rot h1 hω hr
        · rw [c2 j hj]; exact D.based j }
  refine
    ⟨D', ⟨⟨hM.c₀, hM.crit, hM.W_dyn, hM.B_dyn, hM.pt_dyn, hM.land⟩⟩, rfl, rfl, fun j => ?_,
      fun u _ => congrFun c1 u, fun j => ?_⟩
  · by_cases hj : j = 1
    · subst hj
      refine ⟨ω⁻¹, by rw [norm_inv, hω, inv_one], fun z hz => ?_⟩
      change cov 1 (ω⁻¹ * z) = _
      rw [c1, ← hr _ (by rw [norm_mul, norm_inv, hω, inv_one, one_mul]; exact hz),
        mul_inv_cancel_left₀ hω0, e6]
    · exact ⟨1, norm_one, fun z _ => by change cov j (1 * z) = _; rw [c2 j hj, one_mul, e6]⟩
  · by_cases hj : j = 1
    · subst hj; exact ⟨ω, hω, fun z hz => by change _ = cov 1 z; rw [c1]; exact hr z hz⟩
    · exact ⟨1, norm_one, fun z _ => by change _ = cov j z; rw [c2 j hj, one_mul]⟩

/-- **`ParamRays.Full` for the actual components, with the center.** As `RecordWire.exists_full`,
for denominators `p ≥ p₀`; the component also has the disks `D` and the center of Section 11. -/
theorem exists_cl (F : ArmWire.CenterFacts) (hSl : Moving.Slodkowski) (hL : LeauFatou)
    {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    {Y : ℂ → ℂ → ℂ} (hY : Boe Y) (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → ArmWire.Prop107 κ C₁) {C₁ : ℝ}
        (hC₁ : 1 ≤ C₁) :
    ∃ (C Cc : ℝ) (p₀ : ℕ), 1 ≤ C ∧ 1 ≤ Cc ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∃
        (Cδ a₀ : ℝ) (k₁ : ℕ), 0 < Cδ ∧ 1 ≤ a₀ ∧
      Entry {X : Near.Cyc.Sat Cδ (Real.log ε) | ∃ D : Disks X, Cl Y κ εF C₁ C Cc a₀ k₁ X D} ∧
      ∀ p : ℕ, p₀ ≤ p → ∀ (S : SatComp κ εF) (θ : ℤ → ℝ), Delay.Chain κ C₁ p S.ψ (S.k *
          S.nm) → S.k ≤ p → Ang Y S.ψ S.nm S.k S.V θ →
        ∃ X : Full Cδ (Real.log ε), (∃ D : Disks X.sat, Cl Y κ εF C₁ C Cc a₀ k₁ X.sat D)
            ∧ X.Y.ψ = S.ψ ∧ X.n = S.k * S.nm ∧ X.k = S.k ∧ X.U = Up p ∧
          X.B = (fun v ζ => Y (exp ζ) (S.ψ (exp v))) ∧ X.G = (fun v => Gr (S.ψ (exp v))) := by
  have h113 := ArmWire.prop113b F hY hκ hεF hFκ h107
  obtain ⟨C, hC, ε₀, hε₀, H⟩ := exists_collarSat F.schottky F.basin F.parabolic F.jordan
      hL F.cusp F.unif F.gauss hκ hεF hFκ
  obtain ⟨C₀, C₂, Cc, p₀, hCc, HG⟩ := ArmWire.exists_center113 F.schottky F.basin
      F.parabolic F.jordan F.cusp F.unif F.gauss F.blaschke F.centers F.omega F.motion
      F.julia F.rays hκ hεF hFκ
    (by linarith) (h107 C₁ hC₁)
  obtain ⟨εF₄, cs, h40, h41, h42, h43, H4⟩ := section_4 F.cusp F.gauss hκ
  obtain ⟨εA, CA, hA⟩ := lemma_A_6 F.cusp F.gauss
  have hκ0 := hκ.1
  have hκ2 := hκ.2
  refine ⟨C, Cc, p₀, hC, hCc, min ε₀ cs, lt_min hε₀ h42, fun ε hε hεle => ?_⟩
  have hεc : ε ≤ cs := hεle.trans (min_le_right _ _)
  obtain ⟨Cδ, a₀, hCδ, ha₀, k₁, H⟩ := H ε hε (hεle.trans (min_le_left _ _))
  refine ⟨Cδ, a₀, k₁, hCδ, ha₀, entry_cl F.schottky hSl hCδ hC₁ hC ha₀ h113,
      fun p hp S θ hch hkp hθ => ?_⟩
  have hψ1 : DifferentiableOn ℂ S.ψ (ball 0 1) := S.core.chart.diff.mono (ball_subset_ball
      (by linarith))
  have hM : ∀ μ : ℂ, ‖μ‖ < 1 → S.ψ μ ∈ M := fun μ hμ => by
    obtain ⟨z, hz⟩ := S.comp.att μ hμ; exact hz.mem_M hA hμ
  obtain ⟨X, D, ⟨hMid⟩, x1, x2, x3, x4, x5, E, MM, t, s, e1, e2, e3, e4, e5, e6, e7, e8,
      e9⟩ := H { S with portrait := hθ.portrait hY hψ1 hM } (Up p) (one_le_Up p)
  simp only at x2 x3 x4 x5 e1 e2 e3 e5 e6 e8 e9
  have hpt : ∀ j d μ, X.R.pt j d μ = Y (exp (dp (θ (j + t)) d)) (S.ψ μ) :=
      fun j d μ => by rw [e8]; rfl
  have hn2 : 2 ≤ S.k * S.nm := by
    have h1 := S.core.two_le; have h2 := S.core.nm_pos; nlinarith
  have hW0 : D.W 0 0 = 0 := by rw [← e5 0]; exact E.w_zero
  -- the center
  obtain ⟨K, th, DD, ZZ, G, g⟩ := HG p hp S hch hkp
  obtain ⟨s', g4⟩ := g.v
  have hv : D.B 1 0 = G.β 1 1 := by
    rw [g.at_.v]
    exact vertex_label F.basin F.parabolic hκ0 hε (by linarith) S X D x3 x4 hW0 e9 K g.c
        g.k g.nm (s := s') g4 1
  have hw : range G.w = range fun i => D.W i 0 := by
    rw [g.at_.w, ArmWire.range_w, g.c, ← e1, ← ArmWire.range_w]; congr 1; funext i; exact e5 i
  obtain ⟨D', hMid', -, -, d1, d2, d3⟩ := swap_cov D hMid e7 G hw hv
  have h00 : Gr (S.ψ 0) 0 = 0 := Gr_eq_zero (hM 0 (by simp))
  have hG : EqOn G.ψ (fun w => Y w (S.ψ 0)) {w | 1 < ‖w‖} := fun w hw => by
    rw [g.at_.ext hw]
    exact ArmWire.boettcher_unique (c := S.ψ 0) (by rw [← g.c]; exact g.at_.boett)
        (ArmWire.boe_boettcher hY h00) hw
  have hinj : k₁ ≤ X.Z.k → ∀ j, InjOn (D'.cov j) (ball 0 (1 - a₀ / X.Z.k)) :=
      fun hk j z hz z' hz' he => by
    rw [x2] at hk hz hz'
    obtain ⟨ω, hω, hr⟩ := d3 j
    have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; exact one_pos)
    rw [mem_ball_zero_iff] at hz hz'
    have hk0 : (0 : ℝ) ≤ a₀ / S.k := by positivity
    rw [← hr z (by linarith), ← hr z' (by linarith)] at he
    refine mul_left_cancel₀ hω0 (x5 hk j ?_ ?_ he) <;> rw [mem_ball_zero_iff, norm_mul,
        hω, one_mul] <;> assumption
  obtain ⟨f1, -, -, f4, -⟩ := H4 S.ψ _ S.comp
  obtain ⟨Z, z1, z2⟩ := exists_visits F.basin hε (by linarith) (by linarith) (by linarith)
      hεc S (fun j μ hj hμ => (f1 j μ hj hμ).2.2)
    (fun N μ hN hμ => ⟨(f4 hn2 N μ hN (Or.inr hμ)).1, (f4 hn2 N μ hN (Or.inr hμ)).2.1⟩)
        X D x3 x4 hW0
  have hcls : Cl Y κ εF C₁ C Cc a₀ k₁ X D' := ⟨hMid', hinj, p, S, θ, hch, hkp, hθ, x1, x2,
      x3, x4, ⟨E, MM, t, s, e1, e2, e3, e4, e6, d1, fun j d => hpt j d 0⟩,
    G, g.input, by rw [g.at_.c, g.c], by rw [g.at_.k, g.k], by rw [g.at_.nm, g.nm], d2, hG⟩
  obtain ⟨Zc, A, R, U, hU1⟩ := X
  simp only at z1 hpt x1 x2 x3
  subst z1
  refine ⟨{ Y := Z, A := A, R := R, U := U, one_le := hU1, θ := fun j => θ (j + t), B :=
      fun v ζ => Y (exp ζ) (S.ψ (exp v)), G := fun v => Gr (S.ψ (exp v)),
            bot := fun v _ => by rw [z2]; exact hY.bot _
            joint := fun v ζ hv hζ => ?_
            pt_eq := fun j d v _ _ => hpt j d (exp v) }, ⟨D', hcls⟩, z2, x3, x2, x1, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := one_lt_exp hζ
  have h3 := Visits.exp_mem hv
  rw [Real.exp_log hε] at h3
  have h4 : AnalyticAt ℂ S.ψ (exp v) := S.core.chart.diff.analyticAt (isOpen_ball.mem_nhds
      (ball_subset_ball' (by rw [dist_zero_right, norm_one]; linarith) h3))
  have h5 : AnalyticAt ℂ (fun q : ℂ × ℂ => S.ψ (exp q.1)) (v, ζ) :=
    AnalyticAt.comp (g := S.ψ) (f := fun q : ℂ × ℂ => exp q.1) h4 (AnalyticAt.cexp analyticAt_fst)
  have h6 : AnalyticAt ℂ (fun q : ℂ × ℂ => (exp q.2, S.ψ (exp q.1))) (v, ζ) :=
      (AnalyticAt.cexp analyticAt_snd).prod h5
  exact AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun q : ℂ × ℂ => (exp q.2,
      S.ψ (exp q.1))) (hY.an _ _ h1 h2) h6

end MLC.Sib21


open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate

namespace MLC.Sib21
open MLC.Vertex MLC.AMap MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.ParamRays MLC.RecordWire
open MLC.Near.Cyc (sJ Disks Mid InjDisks OneRay Entry)
open MLC.Crossing (Up)
open MLC.Visits (rad)

/-- `p` is determined by `U = 1 + log² (2p)` -/
lemma Up_inj {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (h : Up p = Up p') : p = p' := by
  have h1 : ∀ p : ℕ, 1 ≤ p → 0 < Real.log (2 * p) := fun p hp => Real.log_pos (by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith)
  have h2 : Real.log (2 * p) ^ 2 = Real.log (2 * p') ^ 2 := by unfold Up at h; linarith
  have h3 := (pow_left_inj₀ (h1 p hp).le (h1 p' hp').le two_ne_zero).1 h2
  have h4 := Real.log_injOn_pos (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) h3
  exact_mod_cast mul_left_cancel₀ two_ne_zero h4

/-- an identity for real multipliers near `1` holds on the disk -/
lemma ident {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hh : DifferentiableOn ℂ h (ball 0 1)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (H : ∀ r : ℝ, 1 - ε < r → r < 1 → g r = h r) : EqOn g h (ball 0 1) :=
  by
  set r₁ : ℝ := 1 - ε / 2 with hr₁
  have hr₁b : (r₁ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  refine
    (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hh.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hr₁b ?_
  have h2 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] r₁) (𝓝[≠] (r₁ : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(continuous_ofReal.tendsto r₁).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with r hr h;
        exact hr (mem_singleton_iff.2 (ofReal_injective (mem_singleton_iff.1 h)))⟩
  refine h2.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith) : Ioo (1 - ε) 1 ∈ 𝓝 r₁)] with
    r hr using H r hr.1 hr.2

/-- the points of both cycles of `Disks` are periodic, so they do not escape -/
lemma disks_gr {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) {Cδ ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) {X : Near.Cyc.Sat Cδ (Real.log ε)} (D : Disks X)
    (hc : X.Z.c = fun s => ψ (1 + exp s)) (i : ℤ) {μ : ℂ} (hμ : μ ∈ ball (0 : ℂ) 1) :
    Gr (ψ μ) (D.W i μ) = 0 ∧ Gr (ψ μ) (D.B i μ) = 0 :=
  by
  have hn := X.Z.n_pos
  have key :
    ∀ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball 0 1) →
        (∀ J : ℝ,
            0 < J →
              (sJ J).re < Real.log ε →
                (f (X.Z.c (sJ J)))^[X.Z.n] (g (Real.exp (-1 / J))) =
                  g (Real.exp (-1 / J))) →
          Gr (ψ μ) (g μ) = 0 :=
    fun g hg H =>
    by
    have h1 : (f (ψ μ))^[X.Z.n] (g μ) = g μ :=
      by
      refine ident (differentiableOn_iter hψ hg X.Z.n) hg hε hε1 (fun r h1 h2 => ?_) hμ
      obtain ⟨J, hJ, e1, e2⟩ := sJ_real (by linarith : 0 < r) h2
      have hre : (sJ J).re < Real.log ε := by
        rw [Near.Cyc.sJ_re, e1]; exact Real.log_lt_log (by linarith) (by linarith)
      have e4 : (1 : ℂ) + exp (sJ J) = r := by rw [Near.Cyc.exp_sJ hJ, e1]; push_cast; ring
      have := H J hJ hre
      rw [e1, hc] at this
      simp only [e4] at this
      exact this
    have h2 := Gr_iter (ψ μ) (g μ) X.Z.n
    rw [h1] at h2
    have h3 : (2 : ℝ) ≤ 2 ^ X.Z.n := by
      calc
        (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ one_le_two hn
    have h4 := Gr_nonneg (ψ μ) (g μ)
    nlinarith
  refine ⟨key _ (D.W_diff i) fun J hJ hs => ?_, key _ (D.B_diff i) fun J hJ hs => ?_⟩
  · rw [D.W_eq i J hJ hs, Near.Cyc.iter_w hs, X.Z.per]
  · rw [D.B_eq i J hJ hs, X.A.fixed hs]

/--
The landing points at the center of `S`, for the setting of Section 11: the last assertion of
[Jas26b, Lemma 14.2].
-/
def LandC (Y : ℂ → ℂ → ℂ) {κ εF : ℝ} (S : SatComp κ εF) (A B q : ℕ) : Prop :=
  ∀ {Cc p : ℝ} (G : ArmLoop.Rays Cc p),
    G.c = S.ψ 0 →
      G.D.k = S.k →
        G.D.nm = S.nm →
          EqOn G.ψ (fun w => Y w (S.ψ 0)) {w | 1 < ‖w‖} → Sib19.LandGam G A B q

/--
**`Sib19.Sb` for the actual components**: every `D` as in `Cl` has the center and the Böttcher
maps of `Sb`. The hypotheses on `A`, `B`, `q` are those on the parameter plane (`hw`, from
`RecordWire.Param`), the landing points at the center (`hland`) and the choice of `q`. -/
theorem exists_sb {εA CA : ℝ} (hA : A6 εA CA) {Y : ℂ → ℂ → ℂ} (hY : Boe Y)
    {κ εF C₁ C Cc a₀ Cδ ε : ℝ} {k₁ : ℕ} (hκ : 0 < κ) (hε : 0 < ε) (hε1 : ε < 1)
    (_hεκ : ε ≤ κ) {X : Full Cδ (Real.log ε)} {D : Disks X.sat}
    (hD : Cl Y κ εF C₁ C Cc a₀ k₁ X.sat D) {S : SatComp κ εF} {p : ℕ} (hp : 1 ≤ p)
    (x1 : X.Y.ψ = S.ψ) (x2 : X.n = S.k * S.nm) (x3 : X.k = S.k) (x4 : X.U = Up p)
    (x5 : X.B = fun v ζ => Y (exp ζ) (S.ψ (exp v))) {q A B : ℕ} (hq : 2 ≤ q) (hAB : A < B)
    (hB : B < 2 ^ X.n - 1) (hland : LandC Y S A B q)
    (hw :
      ∃ (Φ : ℂ → ℂ) (a : ℂ),
        Par X Φ (A / ((2 : ℝ) ^ X.n - 1)) (B / ((2 : ℝ) ^ X.n - 1)) ∧
          Wk X Φ (A / ((2 : ℝ) ^ X.n - 1)) (B / ((2 : ℝ) ^ X.n - 1)) a)
    (hkq : q ^ 2 ≤ X.k)
    (hsh :
      ∀ m : ℤ,
        (2 : ℝ) ^ (X.n - 1) * (B / (2 ^ X.n - 1)) - 2 ^ (X.n - 1) * (A / (2 ^ X.n - 1)) ≠
            m →
          ((B : ℝ) - A) / (2 ^ X.n - 1) ≤
            |(2 : ℝ) ^ (X.n - 1) * (B / (2 ^ X.n - 1)) -
                  2 ^ (X.n - 1) * (A / (2 ^ X.n - 1)) -
                m|) :
    ∃ W : Sib19.Sb X D Cc, W.p = p ∧ W.q = q ∧ W.A = A ∧ W.B = B :=
  by
  obtain ⟨-, -, p', S', θ, hch, hkp, hθ, y1, y2, y3, y4, -, G, g1, g2, g3, g4, g5, g6⟩ := hD
  change X.U = Up p' at y1; change X.k = S'.k at y2; change X.n = S'.k * S'.nm at y3;
  change X.Y.c = _ at y4
  have hp' : 1 ≤ p' := by have := S'.core.two_le; omega
  obtain rfl : p = p' := Up_inj hp hp' (x4.symm.trans y1)
  have hk : S'.k = S.k := y2.symm.trans x3
  have hnm : S'.nm = S.nm := by
    have h1 := y3.symm.trans x2
    rw [hk] at h1; exact Nat.eq_of_mul_eq_mul_left (by have := S.core.two_le; omega) h1
  have hψ : DifferentiableOn ℂ S.ψ (ball 0 1) :=
    S.core.chart.diff.mono (ball_subset_ball (by linarith))
  have hψ' : DifferentiableOn ℂ S'.ψ (ball 0 1) :=
    S'.core.chart.diff.mono (ball_subset_ball (by linarith))
  have hcs : ∀ s : ℂ, s.re < Real.log ε → X.Y.c s = S.ψ (1 + exp s) := fun s hs => by
    rw [X.Y.c_eq s hs, x1]
  have hee : EqOn S'.ψ S.ψ (ball 0 1) :=
    ident hψ' hψ hε hε1 fun r h1 h2 =>
      by
      obtain ⟨J, hJ, e1, e2⟩ := sJ_real (by linarith : 0 < r) h2
      have hre : (sJ J).re < Real.log ε := by
        rw [Near.Cyc.sJ_re, e1]
        exact Real.log_lt_log (by linarith) (by linarith)
      have e4 : (1 : ℂ) + exp (sJ J) = r := by rw [Near.Cyc.exp_sJ hJ, e1]; push_cast; ring
      have h3 := hcs _ hre
      rw [y4] at h3; simp only [e4] at h3; exact h3
  have hM : ∀ μ : ℂ, ‖μ‖ < 1 → S.ψ μ ∈ M := fun μ hμ => by
    obtain ⟨z, hz⟩ := S.comp.att μ hμ; exact hz.mem_M hA hμ
  have hg0 : ∀ μ : ℂ, ‖μ‖ < 1 → Gr (S.ψ μ) 0 = 0 := fun μ hμ => Gr_eq_zero (hM μ hμ)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hgr : ∀ ζ : ℂ, 0 < ζ.re → ∀ μ : ℂ, ‖μ‖ < 1 → Gr (S.ψ μ) (Y (exp ζ) (S.ψ μ)) = ζ.re :=
    fun ζ hζ μ hμ =>
    by
    obtain ⟨h1, h2⟩ := one_lt_exp (c := S.ψ μ) (ζ := ζ) (by rw [hg0 μ hμ]; exact hζ)
    rw [hY.gr _ _ h1 h2, norm_exp, Real.log_exp]
  refine
    ⟨{  p := p, q := q, A := A, B := B, q2 := hq, AB := hAB, B_lt := hB, U_eq := x4
        P := fun μ ζ => Y (exp ζ) (S.ψ μ)
        P_diff := fun ζ hζ μ hμ =>
          by
          have hμ' := mem_ball_zero_iff.1 hμ
          obtain ⟨h1, h2⟩ := one_lt_exp (c := S.ψ μ) (ζ := ζ) (by rw [hg0 μ hμ']; exact hζ)
          have h3 : AnalyticAt ℂ S.ψ μ := hψ.analyticAt (isOpen_ball.mem_nhds hμ)
          exact
            (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun μ : ℂ =>
                (exp ζ, S.ψ μ)) (hY.an _ _ h1 h2)
                (AnalyticAt.prod analyticAt_const
                  h3)).differentiableAt.differentiableWithinAt
        P_eq := fun v ζ _ _ _ => by rw [x5]
        P_dyn := fun ζ hζ s hs h1 =>
          by
          obtain ⟨h2, h3⟩ :=
            one_lt_exp (c := S.ψ (1 + exp s)) (ζ := ζ) (by rw [hg0 _ h1]; exact hζ)
          have := hY.dyn _ _ h2 h3
          rw [hcs s hs]
          refine this.trans ?_
          rw [← exp_natCast_mul]; push_cast; rfl
        P_green := fun ζ hζ s hs h1 =>
          by
          have h3 := hasGreen (S.ψ (1 + exp s)) (Y (exp ζ) (S.ψ (1 + exp s)))
          rw [hgr ζ hζ _ h1] at h3
          rw [hcs s hs]; exact h3
        P_esc := fun ζ hζ i μ hμ =>
          by
          obtain ⟨h1, h2⟩ := disks_gr hψ' hε hε1 D y4 i hμ
          rw [hee hμ] at h1 h2
          have h3 := hgr ζ hζ μ (mem_ball_zero_iff.1 hμ)
          constructor <;> intro h <;> rw [h] at h3 <;> linarith
        G := G, inp := g1
        k_eq := by rw [g3, y2]
        n_eq := by rw [ArmLoop.Dyn.n, g3, g4, y3]
        cov_eq := g5
        P_zero := fun ζ hζ =>
          by
          have := g6 (show 1 < ‖exp ζ‖ by rw [norm_exp]; exact Real.one_lt_exp_iff.2 hζ)
          rw [this]; simp only [hee h00]
        land :=
          hland G (by rw [g2, hee h00]) (by rw [g3, hk]) (by rw [g4, hnm])
            (by rw [← hee h00]; exact g6)
        wake := hw, kq := hkq, short := hsh }, rfl, rfl, rfl, rfl⟩

end MLC.Sib21
