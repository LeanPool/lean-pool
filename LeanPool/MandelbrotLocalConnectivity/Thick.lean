/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Embed
public import LeanPool.MandelbrotLocalConnectivity.ArmLoop

/-! # The thick part: [Jas26b, Lemma 6.1(a),(d), Lemma 6.9(d)]

At the points of the arm of `D_i` between internal modulus `1/2` and the vertex, and at all points
of internal modulus `1/2`, the injectivity
radius of `X = ℂ ∖ W` is at least an absolute constant; and `σ_i ≤ C r_i`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb
open MLC.ArmLoop (Inj dd)
open _root_.MLC.Cusp (Univ mob spacing)

section
variable {Y : Set ℂ} {p : ℍ → ℂ}

/-- a universal covering by the half-plane, read in the disk -/
noncomputable def disk (p : ℍ → ℂ) (a : ℍ) (u : ℂ) : ℂ := p (UpperHalfPlane.ofComplex (cay a u))

lemma disk_ycay (p : ℍ → ℂ) (a z : ℍ) : disk p a (ycay a z) = p z := by
  rw [disk, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma disk_zero (p : ℍ → ℂ) (a : ℍ) : disk p a 0 = p a := by
  rw [disk, cay_zero, UpperHalfPlane.ofComplex_apply]

lemma hd_disk {q : ℍ → ℂ} (hq : Hol q) (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt (fun u => q (UpperHalfPlane.ofComplex (cay a u)))
      (dh q ⟨cay a u, cay_im a hu⟩ * deriv (cay a) u) u :=
  by
  have e1 := hq.hd ⟨cay a u, cay_im a hu⟩
  have e2 := (diff_cay a hu).hasDerivAt
  exact HasDerivAt.comp (h₂ := q ∘ UpperHalfPlane.ofComplex) (h := cay a) u e1 e2

lemma deriv_cay_ne (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : deriv (cay a) u ≠ 0 := fun h0 =>
  by
  have h1 := hd_ycay a ⟨cay a u, cay_im a hu⟩
  have h2 :=
    HasDerivAt.comp (h₂ := fun w : ℂ => (w - a) / (w - conj (a : ℂ))) (h := cay a) u h1
      (diff_cay a hu).hasDerivAt
  have h3 : ((fun w : ℂ => (w - a) / (w - conj (a : ℂ))) ∘ cay a) =ᶠ[𝓝 u] id :=
    by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu)] with v hv
    obtain ⟨z, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hv)
    simp only [Function.comp_apply, cay_ycay, id]; rfl
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id u)
  rw [h0, mul_zero] at h4; exact zero_ne_one h4

lemma hol_ycay {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (a : ℍ) :
    Hol fun z => g (ycay a z) := fun z =>
  by
  set m : ℂ → ℂ := fun w => (w - a) / (w - conj (a : ℂ)) with hm
  have e : m (z : ℂ) = ycay a z := by rw [hm, ycay]
  have h1 : DifferentiableAt ℂ m z := (hd_ycay a z).differentiableAt
  have h2 : DifferentiableAt ℂ g (m z) := by
    rw [e]
    exact
      hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_ycay_lt a z)))
  have h3 : DifferentiableAt ℂ (g ∘ m) (z : ℂ) := h2.comp (z : ℂ) h1
  have h4 : ((fun z => g (ycay a z)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)] g ∘ m := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show (z : ℂ) ∈ {w : ℂ | (0 : ℝ) < w.im} from z.im_pos)] with
      w hw
    rw [Function.comp_apply, Function.comp_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw, hm, ycay]
  exact h3.congr_of_eventuallyEq h4

lemma diff_disk_map {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) :
    DifferentiableAt ℂ (fun u => ycay a (F (UpperHalfPlane.ofComplex (cay a u)))) u := by
  have e2 := (hd_disk hF a hu).differentiableAt
  have e3 := (hd_ycay a (F (UpperHalfPlane.ofComplex (cay a u)))).differentiableAt
  exact DifferentiableAt.comp (g := fun w : ℂ => (w - a) / (w - conj (a : ℂ))) u e3 e2

lemma Cov.univ (h : Cov Y p) (a : ℍ) : Univ Y (disk p a)
    where
  diff := fun u hu =>
    (hd_disk h.hol a (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt
  maps := fun u _ => h.maps _
  deriv_ne := fun u hu => by
    have hu' := mem_ball_zero_iff.1 hu
    have h1 : deriv (disk p a) u = _ := (hd_disk h.hol a hu').deriv
    rw [h1]; exact mul_ne_zero (h.dh_ne _) (deriv_cay_ne a hu')
  lift := fun f hf hfm x hx b hb hab =>
    by
    obtain ⟨x, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hx)
    obtain ⟨b, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hb)
    rw [disk_ycay] at hab
    obtain ⟨F, h1, h2, h3⟩ :=
      h.lift (hol_ycay hf a) (fun z => hfm (mem_ball_zero_iff.2 (norm_ycay_lt a z))) (a :=
        x) (b := b) hab
    refine
      ⟨fun u => ycay a (F (UpperHalfPlane.ofComplex (cay a u))), fun u hu =>
        (diff_disk_map h1 a (mem_ball_zero_iff.1 hu)).differentiableWithinAt, fun u _ =>
        mem_ball_zero_iff.2 (norm_ycay_lt _ _), fun u hu => ?_, ?_⟩
    · obtain ⟨z, rfl⟩ := ycay_surj a (mem_ball_zero_iff.1 hu)
      simp only [disk_ycay, h2, cay_ycay, UpperHalfPlane.ofComplex_apply]
    · simp only [cay_ycay, UpperHalfPlane.ofComplex_apply, h3]

/-- the distance in the disk is that in the half-plane -/
lemma dd_ycay (a z : ℍ) : dd 0 (ycay a z) = dist z a := by
  have h := MLC.ArmLoop.exp_dd_zero (norm_ycay_lt a z)
  rw [E_ycay] at h; exact Real.exp_injective h

lemma Sep.injOn (h : Cov Y p) {x : ℍ} {ρ : ℝ} (hs : Sep p x ρ) : InjOn p (ball x (ρ / 2)) := by
  intro z hz z' hz' he
  obtain ⟨g, k, -, -, g1, -, g2, -, -, g3, g4⟩ := h.deck he.symm
  have h1 : g x = x := by
    by_contra hne
    have h2 := hs _ (g1 x) hne
    have h3 := dist_triangle4 x z' (g z) (g x)
    rw [g3, g2, dist_self, dist_comm x z'] at h3
    linarith [mem_ball.1 hz, mem_ball.1 hz']
  rw [← g2, g4 ⟨x, h1⟩]

/-- `Inj` may be checked in one covering -/
lemma inj_of (P : ℂ → ℂ) (hP : Univ Y P) {v : ℂ} (hv : ‖v‖ < 1) {ρ : ℝ}
    (hi : InjOn P {u | ‖u‖ < 1 ∧ dd v u < ρ}) : Inj Y (P v) ρ :=
  by
  intro Q hQ hQ0 u hu u' hu' h
  obtain ⟨T, h1, h2, h3, h4, h5⟩ :=
    MLC.ArmLoop.transfer hQ hP (a := 0) (by simp) hv hQ0.symm
  have hT : ∀ u : ℂ, ‖u‖ < 1 ∧ dd 0 u < ρ → T u ∈ {u | ‖u‖ < 1 ∧ dd v u < ρ} := fun u hu =>
    ⟨mem_ball_zero_iff.1 (h2 (mem_ball_zero_iff.2 hu.1)), by
      rw [← h4, h5 _ _ (by simp) hu.1]; exact hu.2⟩
  have h6 := hi (hT u hu) (hT u' hu') (by rw [h3 _ hu.1, h3 _ hu'.1, h])
  have h7 := h5 u u' hu.1 hu'.1
  rw [h6, MLC.ArmLoop.dd_self] at h7
  exact MLC.ArmLoop.dd_eq_zero hu.1 hu'.1 h7.ge

/-- transport of an injectivity radius over a bounded distance -/
theorem Sep.inj_at (h : Cov Y p) {x₁ x : ℍ} {ρ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : Sep p x₁ ρ) (hd : dist x x₁ ≤ d) : Inj Y (p x) (ρ / (64 * Real.exp d)) :=
  by
  set P := disk p x₁ with hPd
  have hP : Univ Y P := h.univ x₁
  have hi : InjOn P (ball 0 (ρ / 8)) :=
    by
    intro u hu u' hu' he
    rw [mem_ball_zero_iff] at hu hu'
    obtain ⟨z, rfl⟩ := ycay_surj x₁ (hu.trans (by linarith))
    obtain ⟨z', rfl⟩ := ycay_surj x₁ (hu'.trans (by linarith))
    rw [hPd, disk_ycay, disk_ycay] at he
    have key : ∀ z : ℍ, ‖ycay x₁ z‖ < ρ / 8 → z ∈ ball x₁ (ρ / 2) := fun z hz =>
      by
      rw [mem_ball, ← Real.exp_lt_exp, ← E_ycay, Pick.E]
      refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
      rw [div_lt_iff₀ (by linarith)]; nlinarith [norm_nonneg (ycay x₁ z)]
    rw [hs.injOn h (key z hu) (key z' hu') he]
  set v := ycay x₁ x
  have hv : ‖v‖ < 1 := norm_ycay_lt _ _
  have hE : Pick.E v ≤ Real.exp d := by rw [E_ycay]; exact Real.exp_le_exp.2 hd
  have hE1 : 1 ≤ Pick.E v := by rw [E_ycay]; exact Real.one_le_exp dist_nonneg
  have h1 := MLC.ArmLoop.inj_at hP (by positivity : 0 < ρ / 8) (by linarith) hi hv
  have h2 : Inj Y (P v) (ρ / (64 * Real.exp d)) :=
    by
    have h3 :=
      inj_of _ (MLC.ArmLoop.univ_mob hP hv) (v := 0) (by simp) (ρ := ρ / (64 * Real.exp d))
        (h1.mono fun u hu => by
          rw [mem_ball_zero_iff]
          have h4 := MLC.ArmLoop.exp_dd_zero hu.1
          have h5 : Pick.E u < Real.exp (ρ / (64 * Real.exp d)) :=
            by rw [← h4]; exact Real.exp_lt_exp.2 hu.2
          have he1 : 1 ≤ Real.exp d := hE1.trans hE
          have h6 : ρ / (64 * Real.exp d) ≤ 1 / 64 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have h7 : Real.exp (ρ / (64 * Real.exp d)) ≤ 1 + 2 * (ρ / (64 * Real.exp d)) :=
            by
            have :=
              Real.exp_bound_div_one_sub_of_interval (x := ρ / (64 * Real.exp d))
                (by positivity) (by linarith)
            refine this.trans ?_
            rw [div_le_iff₀ (by linarith)]
            have : 0 ≤ ρ / (64 * Real.exp d) := by positivity
            nlinarith
          have h8 : 1 + 2 * ‖u‖ ≤ Pick.E u := by
            rw [Pick.E, le_div_iff₀ (by linarith [hu.1])]; nlinarith [norm_nonneg u]
          have h9 : ρ / (64 * Real.exp d) ≤ ρ / 8 / (4 * Pick.E v) :=
            by
            rw [div_div]
            refine div_le_div_of_nonneg_left hρ.le (by positivity) ?_
            nlinarith
          linarith)
    simpa [_root_.MLC.Cusp.mob_zero] using h3
  rwa [hPd, disk_ycay] at h2

end

/-- above an absolute height the covering at a cusp is injective modulo translations -/
lemma inj_high (hU : _root_.MLC.Cusp.Uniformization) :
    ∃ H : ℝ,
      1 ≤ H ∧
        ∀ E : Set ℂ,
          E.Finite →
            E.Nontrivial →
              ∀ w ∈ E,
                ∀ p,
                  Cusp Eᶜ w p →
                    ∀ z z' : ℍ, H < z.im → H < z'.im → p z = p z' → ∃ n : ℤ, z' = tr n z :=
  by
  obtain ⟨H, hH, hs⟩ := small_ee (_root_.MLC.Cusp.u₀_pos hU)
  refine ⟨max 1 H, le_max_left _ _, fun E hE hE' w hw p hp z z' hz hz' heq => ?_⟩
  obtain ⟨q, hq⟩ := hU.chart E hE hE' w hw
  obtain ⟨κ, hκ, h1⟩ := hp.eq_chart hw hq
  have h2 : ∀ z : ℍ, max 1 H < z.im → κ * ee z ∈ ball (0 : ℂ) _root_.MLC.Cusp.u₀ :=
    fun z hz => by
      rw [mem_ball_zero_iff, norm_mul, hκ, one_mul]
      exact hs z ((le_max_right _ _).trans_lt hz)
  have h3 := (hq.lemma_2_1_b hU hE hE' hw).1 (h2 z hz) (h2 z' hz') (by rw [← h1, ← h1, heq])
  have hκ0 : κ ≠ 0 := norm_ne_zero_iff.1 (by rw [hκ]; exact one_ne_zero)
  obtain ⟨n, hn⟩ := ee_eq_iff.1 (mul_left_cancel₀ hκ0 h3).symm
  exact ⟨n, UpperHalfPlane.ext (by rw [coe_tr]; exact hn)⟩

/-- the injectivity radius at the points of bounded cusp height -/
theorem inj_height (hU : _root_.MLC.Cusp.Uniformization) {a b : ℝ} (ha : 0 < a) :
    ∃ ρ : ℝ,
      0 < ρ ∧
        ρ ≤ 1 ∧
          ∀ E : Set ℂ,
            E.Finite →
              E.Nontrivial →
                ∀ w ∈ E, ∀ p, Cusp Eᶜ w p → ∀ z : ℍ, a ≤ z.im → z.im ≤ b → Inj Eᶜ (p z) ρ :=
  by
  obtain ⟨H, hH, hinj⟩ := inj_high hU
  set h₁ := 2 * H with hh₁
  have hh0 : 0 < h₁ := by positivity
  set ρ₁ := min (1 / 2) (Real.log (1 + 1 / h₁)) with hρ₁
  have hlog : 0 < Real.log (1 + 1 / h₁) :=
    Real.log_pos
      (by
        have : 0 < 1 / h₁ := by positivity
        linarith)
  have hρ0 : 0 < ρ₁ := lt_min (by norm_num) hlog
  set d := max |Real.log (a / h₁)| |Real.log (b / h₁)| with hdd
  refine ⟨ρ₁ / (64 * Real.exp d), by positivity, ?_, fun E hE hE' w hw p hp z hz1 hz2 => ?_⟩
  · have h1 : ρ₁ ≤ 1 / 2 := min_le_left _ _
    have h2 : 1 ≤ Real.exp d := Real.one_le_exp ((abs_nonneg _).trans (le_max_left _ _))
    rw [div_le_one (by positivity)]; linarith
  set x₁ : ℍ := ⟨⟨z.re, h₁⟩, hh0⟩ with hx₁
  have hx₁i : x₁.im = h₁ := rfl
  refine
    Sep.inj_at hp.toCov (x₁ := x₁) hρ0 ((min_le_left _ _).trans (by norm_num))
      (fun y hy hne => ?_) ?_
  · by_cases hyH : H < y.im
    · obtain ⟨n, rfl⟩ := hinj E hE hE' w hw p hp x₁ y (by rw [hx₁i]; linarith) hyH hy.symm
      refine (min_le_right _ _).trans ?_
      have hn : n ≠ 0 := by rintro rfl; exact hne (UpperHalfPlane.ext (by simp))
      have h1 := UpperHalfPlane.dist_coe_le (tr n x₁) x₁
      rw [dist_eq_norm, coe_tr, add_sub_cancel_left, hx₁i, dist_comm] at h1
      have h2 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hn
      rw [Real.log_le_iff_le_exp (by positivity)]
      have h3 : 1 / h₁ ≤ Real.exp (dist x₁ (tr n x₁)) - 1 := by
        rw [div_le_iff₀ hh0]
        linarith
      linarith
    · refine (min_le_left _ _).trans ?_
      have h1 := UpperHalfPlane.im_le_im_mul_exp_dist x₁ y
      rw [hx₁i] at h1
      have h2 : 2 ≤ Real.exp (dist x₁ y) :=
        by
        have := y.im_pos
        have h3 : 2 * H ≤ H * Real.exp (dist x₁ y) :=
          h1.trans (by gcongr; exact not_lt.1 hyH)
        nlinarith
      have h3 := (Real.log_le_iff_le_exp (by norm_num)).2 h2
      linarith [Real.log_two_gt_d9]
  · have hre : z.re = x₁.re := rfl
    rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, ←
      Real.log_div z.im_pos.ne' (by rw [hx₁i]; exact hh0.ne'), hx₁i]
    have h1 : Real.log (a / h₁) ≤ Real.log (z.im / h₁) :=
      Real.log_le_log (by positivity) (by gcongr)
    have h2 : Real.log (z.im / h₁) ≤ Real.log (b / h₁) :=
      Real.log_le_log (div_pos z.im_pos hh0) (by gcongr)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (a / h₁)),
        le_max_left |Real.log (a / h₁)| |Real.log (b / h₁)|]
    · linarith [le_abs_self (Real.log (b / h₁)),
        le_max_right |Real.log (a / h₁)| |Real.log (b / h₁)|]

end MLC.FinOrb
