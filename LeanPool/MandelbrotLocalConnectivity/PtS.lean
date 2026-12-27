/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtR
public import LeanPool.MandelbrotLocalConnectivity.PtH

/-! # Bushes in the normal form: four estimates for rings

Package B6 of `notes-review/PartB-blueprint.md`, the tools for `big` (`diam X ≥ c`):

* `biLip`: a univalent function on the unit disk is bi-Lipschitz on smaller disks, up to the
  factor `|φ'(0)|`;
* `chart_D`, `distort`: a function that is univalent on a hole `K` with a ring of height `t`
  changes the ratios of distances in `K` by a bounded factor;
* `ring_sep`: if the ring of height `t` separates `K` from `b`, then `t ≤ 52π + 832π dist (a, b) /
  diam K` for `a ∈ K`;
* `ring_log`: a hole in a small disk around `0` has a ring of height `≥ log (1/δ) / 2π` in the
  unit disk. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

theorem biLip (r : ℝ) (r0 : 0 ≤ r) (r1 : r < 1) : ∃ L : ℝ, 1 ≤ L ∧ ∀ φ : ℂ → ℂ, DifferentiableOn ℂ
    φ (ball 0 1) → InjOn φ (ball 0 1) → 0 < ‖deriv φ 0‖ ∧ ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
    ‖φ z - φ w‖ ≤ L * ‖deriv φ 0‖ * ‖z - w‖ ∧ ‖deriv φ 0‖ * ‖z - w‖ ≤ L * ‖φ z - φ w‖ := by
  set R := 1 - r with hR
  have R0 : 0 < R := by linarith
  have R1 : R ≤ 1 := by linarith
  set A := 8 / R ^ 3 with hA
  have A0 : 1 ≤ A := by rw [hA, one_le_div (by positivity)]; have : R
    ^ 3 ≤ 1 := pow_le_one₀ R0.le R1; linarith
  have hK := koebe
  refine ⟨A * (8 / R), one_le_mul_of_one_le_of_one_le A0 (by rw [one_le_div R0]; linarith),
      fun φ hd hi => ⟨hK.deriv_pos hd hi, fun z w hz hw => ?_⟩⟩
  have d0 := hK.deriv_pos hd hi
  have dd : ∀ u, ‖u‖ ≤ r → ‖deriv φ u‖ ≤ A * ‖deriv φ 0‖ ∧ ‖deriv φ 0‖ ≤ A * ‖deriv φ u‖ :=
      fun u hu => hK.dist one_pos hd hi r1 (by simpa using hu)
  constructor
  · have h1 := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le (f := φ) (C :=
      A * ‖deriv φ 0‖) (fun u hu => hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2
      ((mem_closedBall_zero_iff.1 hu).trans_lt r1))))
      (fun u hu => (dd u (mem_closedBall_zero_iff.1 hu)).1) (mem_closedBall_zero_iff.2 hw)
          (mem_closedBall_zero_iff.2 hz)
    refine h1.trans ?_
    have : 1 ≤ 8 / R := by rw [one_le_div R0]; linarith
    have h2 : A * ‖deriv φ 0‖ * 1 ≤ A * ‖deriv φ 0‖ * (8 / R) := by gcongr
    calc _ = A * ‖deriv φ 0‖ * 1 * ‖z - w‖ := by ring
      _ ≤ A * ‖deriv φ 0‖ * (8 / R) * ‖z - w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := by ring
  · have hb : ball w R ⊆ ball 0 1 := fun u hu => by
      rw [mem_ball, dist_eq_norm] at hu
      have := norm_add_le (u - w) w; rw [sub_add_cancel] at this
      exact mem_ball1.2 (by linarith)
    have hd' := hd.mono hb
    have hi' := hi.mono hb
    have dw := (dd w hw).2
    have dw0 : 0 < ‖deriv φ w‖ := hK.deriv_ne R0 hd' hi'
    have q := hK.quarter R0 hd' hi'
    set s := R * ‖deriv φ w‖ / 4 with hs
    have s0 : 0 < s := by positivity
    have key : s * ‖z - w‖ ≤ 2 * ‖φ z - φ w‖ := by
      by_cases h : ‖φ z - φ w‖ < s
      · obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_inv isOpen_ball hd hi
        have hsub : ball (φ w) s ⊆ φ '' ball 0 1 := q.trans (image_mono hb)
        have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := χ) (c := φ w) (R₁ := s)
            (R₂ := R) (z := φ z) (c2.mono hsub) (fun u hu => by
          obtain ⟨x, hx, rfl⟩ := q hu
          rw [c5 x (hb hx), c5 w (hb (mem_ball_self R0))]; exact ball_subset_closedBall hx)
              (by rwa [mem_ball, dist_eq_norm])
        rw [c5 z (mem_ball1.2 (hz.trans_lt r1)), c5 w (hb (mem_ball_self R0)), dist_eq_norm,
            dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ s0] at h1
        have : R * ‖φ z - φ w‖ ≤ 1 * ‖φ z - φ w‖ := by gcongr
        nlinarith [norm_nonneg (φ z - φ w)]
      · push Not at h
        have h1 : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
        calc s * ‖z - w‖ ≤ s * 2 := by gcongr
          _ ≤ _ := by linarith
    calc ‖deriv φ 0‖ * ‖z - w‖ ≤ A * ‖deriv φ w‖ * ‖z - w‖ := by gcongr
      _ = A * (4 / R) * (s * ‖z - w‖) := by rw [hs]; field_simp
      _ ≤ A * (4 / R) * (2 * ‖φ z - φ w‖) := by gcongr
      _ = _ := by ring

/-- the radius of a hole with a ring of height `t` -/
def rad (t : ℝ) : ℝ := 1 / (1 + 1 / 2 * Real.exp (-(2 * π / (t / 2))))

lemma rad_mem (t : ℝ) : 0 ≤ rad t ∧ rad t < 1 := by
  have := Real.exp_pos (-(2 * π / (t / 2)))
  exact ⟨by unfold rad; positivity, by unfold rad; rw [div_lt_one (by positivity)]; linarith⟩

/-- the Riemann map of a hole with its ring -/
theorem chart_D {K : Set ℂ} {ρ : ℂ → ℂ} {H t : ℝ} (C : Collar K ρ H)
    (hd : DifferentiableOn ℂ ρ (S H)) (t0 : 0 < t) (ht : t < H) {a : ℂ} (ha : a ∈ K) :
    ∃ ψ χ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (ball 0 1) ∧
        InjOn ψ (ball 0 1) ∧
          MapsTo ψ (ball 0 1) (D K ρ t) ∧
            DifferentiableOn ℂ χ (D K ρ t) ∧
              MapsTo χ (D K ρ t) (ball 0 1) ∧
                (∀ z ∈ ball (0 : ℂ) 1, χ (ψ z) = z) ∧
                  (∀ x ∈ D K ρ t, ψ (χ x) = x) ∧
                    ψ 0 = a ∧
                      χ a = 0 ∧
                        (∀ x ∈ K, ‖χ x‖ ≤ rad t) ∧ Collar (χ '' K) (fun z => χ (ρ z)) t :=
  by
  have Do := C.nhd t t0 ht
  have Dc := C.isConnected_D t0 ht.le
  have Db : Bornology.IsBounded (D K ρ t) :=
    (C.isCompact_Dc t0 ht).isBounded.subset D_subset_Dc
  have aD : a ∈ D K ρ t := .inl ha
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    Unif.riemannMapping Uz.planeUnif schoenflies (D K ρ t) Do Dc.isPreconnected
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ Db)) (hull_D C t0 ht) a aD
  have h8 : χ a = 0 := by rw [← h7, h5 0 (mem_ball_self one_pos)]
  have hχi : InjOn χ (D K ρ t) := fun x hx y hy e => by rw [← h6 x hx, e, h6 y hy]
  have C' :=
    collar_map (collar_mono C ht.le) Do subset_union_left
      (fun z hz => .inr (mem_image_of_mem _ hz)) h3 hχi
  refine
    ⟨ψ, χ, h1, fun x hx y hy e => by rw [← h5 x hx, e, h5 y hy], h2, h3, h4, h5, h6, h7, h8,
      fun x hx => ?_, C'⟩
  rcases eq_or_ne (χ x) 0 with h0 | h0
  · rw [h0, norm_zero]; exact (rad_mem t).1
  have n0 := norm_pos_iff.2 h0
  have n1 := mem_ball1.1 (h4 (.inl hx : x ∈ D K ρ t))
  set y : ℂ := χ x / ‖χ x‖ with hy
  have hn : ((‖χ x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have ny : ‖y‖ = 1 := by rw [hy, norm_div, norm_real, norm_norm, div_self n0.ne']
  have hyD : y ∉ D (χ '' K) (fun z => χ (ρ z)) (t / 2) :=
    by
    have key : D (χ '' K) (fun z => χ (ρ z)) (t / 2) ⊆ ball 0 1 :=
      by
      rintro _ (⟨u, hu, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact h4 (.inl hu)
      · exact h4 (.inr (mem_image_of_mem _ (S_mono (by linarith) hz)))
    exact fun h => absurd (mem_ball1.1 (key h)) (by rw [ny]; exact lt_irrefl _)
  have h9 :=
    collar_dist C'
      (h3.comp (hd.mono (S_mono ht.le)) fun z hz => .inr (mem_image_of_mem _ hz)) (t :=
      t / 2) (by linarith) (by linarith) (mem_image_of_mem χ hx) hyD
  have h10 : ‖y - χ x‖ = 1 - ‖χ x‖ :=
    by
    have e : y - χ x = ((1 - ‖χ x‖ : ℝ) : ℂ) * y := by rw [hy]; push_cast; field_simp
    rw [e, norm_mul, ny, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  have h11 : ‖χ x‖ ≤ diam (χ '' K) :=
    by
    have :=
      Metric.dist_le_diam_of_mem C'.compact.isBounded (mem_image_of_mem χ hx)
        (mem_image_of_mem χ ha)
    rwa [h8, dist_zero_right] at this
  have e0 := Real.exp_pos (-(2 * π / (t / 2)))
  rw [h10] at h9
  rw [rad, le_div_iff₀ (by positivity)]
  have :
    1 / 2 * Real.exp (-(2 * π / (t / 2))) * ‖χ x‖ ≤
      1 / 2 * Real.exp (-(2 * π / (t / 2))) * diam (χ '' K) :=
    by gcongr
  nlinarith

/-- **bounded distortion** -/
theorem distort (t : ℝ) (t0 : 0 < t) :
    ∃ L : ℝ,
      1 ≤ L ∧
        ∀ (K : Set ℂ) (ρ : ℂ → ℂ) (H : ℝ),
          Collar K ρ H →
            DifferentiableOn ℂ ρ (S H) →
              t < H →
                ∀ g : ℂ → ℂ,
                  DifferentiableOn ℂ g (D K ρ t) →
                    InjOn g (D K ρ t) →
                      ∀ x ∈ K,
                        ∀ y ∈ K,
                          ∀ x' ∈ K,
                            ∀ y' ∈ K,
                              ‖g x - g y‖ * ‖x' - y'‖ ≤ L * (‖x - y‖ * ‖g x' - g y'‖) :=
  by
  obtain ⟨L, L1, hL⟩ := biLip (rad t) (rad_mem t).1 (rad_mem t).2
  refine ⟨L ^ 4, one_le_pow₀ L1, fun K ρ H C hd ht g hg hi x hx y hy x' hx' y' hy' => ?_⟩
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := chart_D C hd t0 ht hx
  have L0 : 0 < L := by linarith
  obtain ⟨d0, a1⟩ := hL ψ h1 h2
  obtain ⟨d0', a2⟩ :=
    hL (fun z => g (ψ z)) (hg.comp h1 h3) fun x hx y hy e => h2 hx hy (hi (h3 hx) (h3 hy) e)
  have e : ∀ {x}, x ∈ K → ψ (χ x) = x := fun hx => h7 _ (.inl hx)
  have b1 := (a1 (χ x) (χ y) (h10 x hx) (h10 y hy)).2
  have b2 := (a2 (χ x) (χ y) (h10 x hx) (h10 y hy)).1
  have b3 := (a1 (χ x') (χ y') (h10 x' hx') (h10 y' hy')).1
  have b4 := (a2 (χ x') (χ y') (h10 x' hx') (h10 y' hy')).2
  simp only [e hx, e hy, e hx', e hy'] at b1 b2 b3 b4
  set A := ‖deriv ψ 0‖
  set B := ‖deriv (fun z => g (ψ z)) 0‖
  calc
    ‖g x - g y‖ * ‖x' - y'‖ ≤ (L * B * ‖χ x - χ y‖) * (L * A * ‖χ x' - χ y'‖) := by gcongr
    _ = L ^ 2 * ((A * ‖χ x - χ y‖) * (B * ‖χ x' - χ y'‖)) := by ring
    _ ≤ L ^ 2 * ((L * ‖x - y‖) * (L * ‖g x' - g y'‖)) := by gcongr
    _ = _ := by ring

/-- **a ring that separates `K` from a near point is low** -/
theorem ring_sep {K Y : Set ℂ} {P : ℂ → ℂ} {h t : ℝ} (A : AC K Y P h) (cK : Cont K)
    (hY : Disjoint K Y) (hYo : IsOpen (K ∪ Y)) (t0 : 0 < t) (ht : t < h / 2) {a b : ℂ}
    (ha : a ∈ K) (hb : b ∉ D K P t) : t ≤ 52 * π ∨ t * diam K ≤ 832 * π * ‖b - a‖ :=
  by
  have hs : S (h / 2) ⊆ S h := S_mono (by linarith [A.h_pos])
  have hst : S t ⊆ S h := S_mono (by linarith [A.h_pos])
  have C := A.collar cK.cpt cK.conn hY
  obtain ⟨φ, Θ, X⟩ := hER K cK.cpt cK.conn cK.full cK.ntr
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, C'⟩ :=
    chart_D C (A.diff.mono hs) t0 ht ha
  have hSD : ∀ z ∈ S t, P z ∈ D K P t := fun z hz => .inr (mem_image_of_mem _ hz)
  have hdq : ∀ z ∈ ball (0 : ℂ) 1, deriv ψ z ≠ 0 := fun z hz =>
    Koebe.deriv_ne_zero_of_injOn isOpen_ball h1 h2 hz
  have wd : ∀ q ∈ K, ∀ y ∈ Ioo 0 t, wind (cv (fun z => χ (P z)) y) (χ q) ≠ 0 :=
    fun q hq y hy =>
    by
    have hyh : y ∈ Ioo 0 h := ⟨hy.1, by linarith [hy.2, A.h_pos]⟩
    have hqb := h5 (.inl hq : q ∈ D K P t)
    have hl : ∀ x : ℝ, (x + y * I : ℂ) ∈ S t := fun x => line_mem hy x
    have hc : ContinuousOn (cv (fun z => χ (P z)) y) (Icc 0 1) :=
      (cv_cont (h4.continuousOn.comp (A.diff.continuousOn.mono hst) hSD) hy).continuousOn
    have e :=
      wind_comp h1 (mem_ball1.1 hqb) (fun x hx e => h2 (mem_ball1.2 hx) hqb e) (hdq _ hqb)
        hc (fun x _ => ⟨mem_ball1.1 (h5 (hSD _ (hl x))), fun e => ?_⟩) ?_
    · have e2 : (fun x => ψ (cv (fun z => χ (P z)) y x)) = cv P y :=
        funext fun x => h7 _ (hSD _ (hl x))
      rw [e2, h7 q (.inl hq), AC_wind A X hY hYo hq hyh] at e
      rw [← e]; norm_num
    · have e' : χ (P (x + y * I)) = χ q := e
      have := congrArg ψ e'
      rw [h7 _ (hSD _ (hl x)), h7 q (.inl hq)] at this
      exact disjoint_left.1 hY hq (this ▸ A.maps (hst (hl x)))
    · change χ (P (((0 : ℝ) : ℂ) + y * I)) = χ (P (((1 : ℝ) : ℂ) + y * I))
      rw [← A.period _ (hst (hl 0))]; congr 2; push_cast; ring
  have r1 : ∀ q ∈ K, ‖χ q‖ ≤ 26 * π / t := fun q hq =>
    by
    rcases eq_or_ne (χ q) 0 with e | e
    · rw [e, norm_zero]; positivity
    have :=
      ring_up t0 (h4.comp (A.diff.mono hst) hSD) (fun z hz => h5 (hSD z hz))
        (fun z hz => congrArg χ (A.period z (hst hz))) (strip_inj C'.inj)
        (mem_ball1.1 (h5 (.inl hq : q ∈ D K P t))) (by simp : ‖(0 : ℂ)‖ < 1) e
        (fun y hy => ⟨wd q hq y hy, by have := wd a ha y hy; rwa [h9] at this⟩)
    rw [sub_zero, le_div_iff₀ (norm_pos_iff.2 e)] at this
    rw [le_div_iff₀ t0]; linarith
  by_cases h52 : t ≤ 52 * π
  · exact .inl h52
  · right
    push Not at h52
    have hr : 26 * π / t < 1 / 2 := by rw [div_lt_div_iff₀ t0 two_pos]; linarith
    set r := 26 * π / t with hrd
    set d := ‖deriv ψ 0‖ with hd
    have hdb : d / 4 ≤ ‖b - a‖ := by
      by_contra! hlt
      obtain ⟨u, hu, e⟩ :=
        koebe.quarter_unit h1 h2
          (show b ∈ ball (ψ 0) (‖deriv ψ 0‖ / 4) by rw [h8, mem_ball, dist_eq_norm]; exact hlt)
      exact hb (e ▸ h3 hu)
    have r0 : 0 ≤ r := by positivity
    have k1 : ∀ q ∈ K, ‖q - a‖ ≤ 4 * d * r := fun q hq =>
      by
      have hq1 := h5 (.inl hq : q ∈ D K P t)
      have := Koebe.growth h1 h2 (mem_ball1.1 hq1)
      rw [h7 q (.inl hq), h8] at this
      have h12 := r1 q hq
      have n0 := norm_nonneg (χ q)
      have h13 : 1 / 4 ≤ (1 - ‖χ q‖) ^ 2 := by nlinarith
      refine this.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ d := norm_nonneg _
      calc
        d * ‖χ q‖ ≤ d * r := by gcongr
        _ = 4 * d * r * (1 / 4) := by ring
        _ ≤ _ := by gcongr
    have k2 : diam K ≤ 8 * d * r :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy =>
        by
        rw [dist_eq_norm, show x - y = (x - a) - (y - a) by ring]
        refine (norm_sub_le _ _).trans ?_; linarith [k1 x hx, k1 y hy]
    calc
      t * diam K ≤ t * (8 * d * r) := by gcongr
      _ = 832 * π * (d / 4) := by rw [hrd]; field_simp; ring
      _ ≤ _ := by gcongr

/-- **a small hole at `0` has a high ring in the unit disk** -/
theorem ring_log {K : Set ℂ} {E : ℂ → ℂ} {h : ℝ} (A : AC K (ball 0 1 \ K) E h) (hi : ∀ z ∈ S h,
    ∀ w ∈ S h, E z = E w → ∃ n : ℤ, w = z + n) (cK : Cont K) (hK : K ⊆ ball 0 1) (h0 : (0 : ℂ)
    ∈ K) {δ : ℝ} (d0 : 0 < δ) (d1 : δ < 1)
    (hδ : ∀ x ∈ K, ‖x‖ ≤ δ) : -Real.log δ / (2 * π) ≤ h := by
  have hp : 0 < 2 * π := by positivity
  set m := -Real.log δ / (2 * π) with hm
  have m0 : 0 < m := div_pos (neg_pos.2 (Real.log_neg d0 d1)) hp
  obtain ⟨φ, Θ, X⟩ := hER K cK.cpt cK.conn cK.full cK.ntr
  have hd : Disjoint K (ball 0 1 \ K) := disjoint_sdiff_right
  have ho : IsOpen (K ∪ ball 0 1 \ K) := by rw [union_sdiff_cancel hK]; exact isOpen_ball
  obtain ⟨M, m1, m2, m3⟩ := FunnelFacts.AC_turn A X hd ho h0
  have hexd : Differentiable ℂ CoverFacts.ex := by unfold CoverFacts.ex; fun_prop
  set Q : ℂ → ℂ := fun z => δ * CoverFacts.ex z with hQ
  have nQ : ∀ z, ‖Q z‖ = δ * Real.exp (2 * π * z.im) := fun z => by rw [hQ]; simp only; rw
      [norm_mul, norm_real, Real.norm_of_nonneg d0.le, CoverFacts.ex_norm]
  have mQ : MapsTo Q (S m) (ball 0 1 \ K) := fun z hz => by
    have h1 : 2 * π * z.im < -Real.log δ := by
      have := hz.2
      rw [hm, lt_div_iff₀ hp] at this
      linarith
    refine ⟨mem_ball1.2 ?_, fun h => ?_⟩
    · rw [nQ]
      calc δ * Real.exp (2 * π * z.im) < δ * Real.exp (-Real.log δ) := by gcongr
        _ = 1 := by rw [Real.exp_neg, Real.exp_log d0, mul_inv_cancel₀ d0.ne']
    · have h2 := hδ _ h
      rw [nQ] at h2
      have h3 : 1 < Real.exp (2 * π * z.im) := Real.one_lt_exp_iff.2 (mul_pos hp hz.1)
      nlinarith
  have hz₁ := mid_mem m0
  obtain ⟨w, hw, hw'⟩ := A.surj _ (mQ hz₁)
  have Qd : DifferentiableOn ℂ Q (S m) := (hexd.const_mul _).differentiableOn
  obtain ⟨T, t1, t2, t3, t4⟩ := A.lift _ (convex_S m) Q Qd.continuousOn mQ _ hz₁ w hw hw'
  have hc := (convex_S m).isPreconnected
  have ex1 : ∀ z, CoverFacts.ex (z + 1) = CoverFacts.ex z := fun z => CoverFacts.ex_eq.2 ⟨1,
      by simp⟩ |>.symm
  -- `M ∘ T` is a translation
  obtain ⟨c, hc'⟩ : ∃ c : ℂ, CoverFacts.ex c = δ := ⟨_, CoverFacts.ex_lo (by exact_mod_cast d0.ne')⟩
  have exadd : ∀ z w, CoverFacts.ex (z + w) = CoverFacts.ex z * CoverFacts.ex w :=
      fun z w => by unfold CoverFacts.ex; rw [← exp_add]; congr 1; ring
  obtain ⟨d, hd'⟩ := CoverFacts.int_diff hc (f := fun z => M (T z)) (g := fun z => c + z)
      (m1.comp t1 t2) (by fun_prop) (fun z hz => by rw [m2 _ (t2 hz), t3 z hz, exadd, hc',
      sub_zero]) ⟨_, hz₁⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ z ∈ S m, T (z + 1) = T z + n := by
    obtain ⟨n, hn⟩ := hi _ (t2 hz₁) _ (t2 (CoverFacts.add_one_mem hz₁))
        (by rw [t3 _ hz₁, t3 _ (CoverFacts.add_one_mem hz₁)]; simp only [hQ, ex1])
    refine ⟨n, fun z hz => A.uniq hc (f := fun z => T (z + 1)) (g := fun z => T z + (n : ℂ))
        (t1.comp (by fun_prop) fun z hz => CoverFacts.add_one_mem hz) (t1.add continuousOn_const)
        (fun z hz => t2 (CoverFacts.add_one_mem hz))
      (fun z hz => ?_) hz₁ hn z hz⟩
    rw [t3 _ (CoverFacts.add_one_mem hz), per_int (f := E) (c := 0) (fun z hz => by rw [A.period z
        hz, add_zero]) (t2 hz), t3 z hz]; simp only [hQ, ex1]; ring
  have hn1 : (n : ℂ) = 1 := by
    have e1 := hd' _ (CoverFacts.add_one_mem hz₁)
    simp only [hn _ hz₁] at e1
    rw [per_int (f := M) (c := 1) m3 (t2 hz₁), hd' _ hz₁] at e1
    linear_combination e1
  exact equi_le m0 A.h_pos (A.lift_diff (isOpen_S m) Qd t1 t2 t3) t2 fun z hz => by rw [hn z hz,
      hn1]

end MLC.Pt
