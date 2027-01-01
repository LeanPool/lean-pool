/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootPD
public import LeanPool.MandelbrotLocalConnectivity.WakeDD

/-!
# The parabolic part of [Mil00b, Theorem 1.2]

Paper proof: notes-review/WakeRoot-proof.md, Section 3 (conclusion).
* `fam_of`: a parabolic parameter with a critical value sector has a family `Fam`;
* `iso`: a parameter that is isolated in the complement of `To` is not a limit of parameters `(c,
  z)` of `To` with multiplier tending to `1` (the maximum principle for the reciprocal
  multiplier);
* `root_of`: **a parabolic parameter with a critical value sector `(t, t')` is the landing point
  of the parameter rays `t`, `t'`**, the field `root` of `LitRen.Mil00bU`.
-/

public section

open Set Filter Topology Metric
open scoped Real

namespace MLC.RootP
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.WakeD
open MLC.Crossing (rayG cut)
open MLC.StarRot (Crit)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

variable {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c y : ℂ} {n : ℕ} {t t' : ℝ}

/-- the family at a parabolic parameter -/
theorem fam_of (hY : Boe Y) (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c)
    θ t) (hRL : Centers.RaysLand) (hF : RootMap.Flower)
    (hc : c ∈ M) (C : Crit (R c) (fill c) (f c) n c y t t') (hd : deriv (f c)^[n] y = 1)
        : ∃ (a : ℂ) (q : ℕ) (l : Filter (ℂ × ℂ)), l.NeBot ∧ Fam c y n a q l := by
  have hn := C.hn
  set p := Function.minimalPeriod (f c) y with hp
  have hp0 : 0 < p := Function.IsPeriodicPt.minimalPeriod_pos hn C.fix
  obtain ⟨k, hk⟩ : p ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd C.fix
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  have hfix : (f c)^[p] y = y := Function.iterate_minimalPeriod
  set lam := deriv (f c)^[p] y with hlam
  have h1 : lam ^ k = 1 := by rw [← mult_pow hfix, ← hk, hd]
  set q := orderOf lam with hq
  have hq0 : 0 < q := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk0, h1⟩)
  have hprim : IsPrimitiveRoot lam q := IsPrimitiveRoot.orderOf lam
  obtain ⟨a, ha, hO⟩ := hF.leauFatou.nondeg hp0 hq0 hp.symm hprim (iter_hd p c y)
  have hpq : 0 < p * q := Nat.mul_pos hp0 hq0
  -- the period of the rays
  have hdpq : deriv (f c)^[p * q] y = 1 := by rw [mult_pow hfix, ← hlam, hprim.pow_eq_one]
  have hle : p * q ≤ n := by rw [hk]; exact Nat.mul_le_mul_left p (Nat.le_of_dvd hk0
      (orderOf_dvd_of_pow_eq_one h1))
  have hnpq : p * q = n := by
    by_contra hne
    obtain ⟨m, hm⟩ := RootMap.rays_fixed hF hRL (ParamFacts.ext_of_boe hY) (Gr_eq_zero hc)
        hpq (by rw [Function.iterate_mul]; exact Function.iterate_fixed hfix q)
      (by have := iter_hd (p * q) c y; rwa [hdpq] at this) (StarRot.lands_iff hRY hc C.land)
    exact C.exact (p * q) hpq (by omega) m (by linarith)
  obtain ⟨h2, h3⟩ := fam hp0 hq0 hfix hprim.pow_eq_one (fun j hj hjq =>
      hprim.pow_ne_one_of_pos_of_lt hj.ne' hjq) ha hO
  rw [hnpq] at h3
  exact ⟨a, q, _, h2, h3⟩

/-- **The maximum principle for the reciprocal multiplier.** -/
theorem iso (hY : Boe Y) (hn : 0 < n) (hper : ∃ m : ℤ, 2 ^ n * t = t + m) {ε : ℝ}
    (hε : 0 < ε) (hT : ball c ε \ { c } ⊆ To Y n t t') {l : Filter (ℂ × ℂ)} [l.NeBot]
    (hl : Tendsto Prod.fst l (𝓝[≠] c)) (hland : ∀ᶠ x in l, Lands (dyr Y) x.1 t x.2)
    (hm : Tendsto (fun x : ℂ × ℂ => deriv (f x.1)^[n] x.2) l (𝓝 1)) : False := by
  classical
  let v : ℂ → ℂ := fun b => if h : ∃ w, Lands (dyr Y) b t w then h.choose else 0
  have hv : ∀ {b w}, Lands (dyr Y) b t w → v b = w := fun {b w} h =>
    by
    have h1 : ∃ w, Lands (dyr Y) b t w := ⟨w, h⟩
    simp only [v]; rw [dite_eq_left h1]; exact tendsto_nhds_unique h1.choose_spec h
  let g : ℂ → ℂ := fun b => (deriv (f b)^[n] (v b))⁻¹
  have hg1 : ∀ b ∈ ball c ε \ { c }, ‖g b‖ < 1 := fun b hb =>
    by
    obtain ⟨-, -, w, h1, -, h2⟩ := hT hb
    simp only [g]; rw [hv h1, norm_inv]; exact inv_lt_one_of_one_lt₀ h2
  have hgd : DifferentiableOn ℂ g (ball c ε \ { c }) := fun b hb =>
    by
    obtain ⟨D, -, w, h1, -, h2⟩ := hT hb
    obtain ⟨u, hu, hu0, hev, -⟩ := stab_per hY hn hper D h1 h2
    have h3 : AnalyticAt ℂ (fun x => Ms n (x, u x)) b :=
      (ms_an n (b, u b)).comp₂ (f := fun x => x) analyticAt_id hu
    have h4 : AnalyticAt ℂ (fun x => (Ms n (x, u x) + 1)⁻¹) b :=
      (h3.add analyticAt_const).inv
        (by
          change Ms n (b, u b) + 1 ≠ 0
          rw [Ms, sub_add_cancel, hu0]; exact norm_pos_iff.1 (one_pos.trans h2))
    refine (h4.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hev] with x hx
    simp only [g]; rw [hv hx.2.2.2, Ms, sub_add_cancel]
  have hbd : BddAbove (norm ∘ g '' (ball c ε \ { c })) :=
    ⟨1, by rintro _ ⟨b, hb, rfl⟩; exact (hg1 b hb).le⟩
  let G : ℂ → ℂ := Function.update g c (limUnder (𝓝[≠] c) g)
  have hG : DifferentiableOn ℂ G (ball c ε) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hε) hgd hbd
  have hGe : ∀ b, b ≠ c → G b = g b := fun b hb =>
    Function.update_of_ne hb _
      _
        -- the value at `c`
  have hl0 : Tendsto Prod.fst l (𝓝 c) := hl.mono_right nhdsWithin_le_nhds
  have hGc : G c = 1 :=
    by
    have h1 : Tendsto (fun x : ℂ × ℂ => G x.1) l (𝓝 (G c)) :=
      (hG.continuousOn.continuousAt (ball_mem_nhds c hε)).tendsto.comp hl0
    have h2 : Tendsto (fun x : ℂ × ℂ => (deriv (f x.1)^[n] x.2)⁻¹) l (𝓝 (1 : ℂ)⁻¹) :=
      hm.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hland, hl.eventually self_mem_nhdsWithin] with x hx hx0
    rw [hGe _ hx0]; simp only [g]; rw [hv hx]
  have hmax : IsMaxOn (norm ∘ G) (ball c ε) c := fun b hb =>
    by
    change ‖G b‖ ≤ ‖G c‖
    rw [hGc, norm_one]
    by_cases h : b = c
    · rw [h, hGc, norm_one]
    · rw [hGe b h]; exact (hg1 b ⟨hb, h⟩).le
  have h1 :=
    Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball c ε).isPreconnected
      isOpen_ball hG (mem_ball_self hε) hmax
  have hb : c + (ε / 2 : ℝ) ∈ ball c ε := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)];
    linarith
  have hb0 : c + (ε / 2 : ℝ) ≠ c := fun h =>
    by
    have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    have := Complex.ofReal_eq_zero.1 this; linarith
  have h2 := h1 hb
  simp only [Function.comp, Function.const] at h2
  rw [hGe _ hb0, hGc, norm_one] at h2
  exact (hg1 _ ⟨hb, hb0⟩).ne h2

/-- **[Mil00b, Theorem 1.2] for a parabolic orbit of multiplier `1`**: the field `root` of
`LitRen.Mil00bU`. -/
theorem root_of (hJ : Fib.Janiszewski) (hR : Pseudo.Rays R) (hY : Boe Y) (hRY : ∀ c ∈ M,
    ∀ θ t : ℝ, 0 < t → R c θ t = rayG (fun w => Y w c) θ t) (hRL : Centers.RaysLand)
    (hF : RootMap.Flower) (hΦ : Crossing.ExtMap Φ)
    (dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) : ∀ c ∈ M, ∀ (n : ℕ) (y : ℂ) (t t' : ℝ), Crit (R c)
        (fill c) (f c) n c y t t' → deriv (f c)^[n] y = 1 → Fib.Portrait Φ n t t' c := by
  intro c hc n y t t' C hd
  have P := pair_of hJ hR hY hRY hRL hc C
  obtain ⟨a, q, l, hlN, F⟩ := fam_of hY hRY hRL hF hc C hd
  have D := def_conn hY (Gr_eq_zero hc) t
  have D' := def_conn hY (Gr_eq_zero hc) t'
  have L : Lands (dyr Y) c t y := (lands_M hY hRY hc).2 C.land
  have L' : Lands (dyr Y) c t' y := (lands_M hY hRY hc).2 C.land'
  have hcT : c ∉ To Y n t t' := fun ⟨_, _, w, h1, _, h2⟩ => by
    rw [tendsto_nhds_unique h1 L, hd, norm_one] at h2; exact lt_irrefl _ h2
  -- the parameters of the family are in `To`
  have g1 := gate hY F C.hn C.per D L
  have g2 := gate hY F C.hn C.per' D' L'
  have hTo : ∀ᶠ x in l, x.1 ∈ To Y n t t' := by
    filter_upwards [g1, g2, F.pos] with x h1 h2 h3
    refine ⟨h1.1, h2.1, x.2, h1.2, h2.2, ?_⟩
    have h4 := Complex.re_le_norm (deriv (f x.1)^[n] x.2)
    have h5 : (Ms n x).re = (deriv (f x.1)^[n] x.2).re - 1 := by rw [Ms, Complex.sub_re,
        Complex.one_re]
    linarith [h3.1]
  have hl1 : Tendsto Prod.fst l (𝓝 c) := (continuous_fst.tendsto (c, y)).mono_left F.le
  have hl2 : Tendsto Prod.fst l (𝓝[≠] c) := tendsto_nhdsWithin_iff.2 ⟨hl1, hTo.mono fun x hx h =>
      hcT (by rw [← mem_singleton_iff.1 h]; exact hx)⟩
  have hm : Tendsto (fun x : ℂ × ℂ => deriv (f x.1)^[n] x.2) l (𝓝 1) := by
    have h1 := ((deriv_cont n).tendsto (c, y)).mono_left F.le
    rwa [show deriv (f (c, y).1)^[n] (c, y).2 = 1 from hd] at h1
  obtain ⟨x₁, hx₁⟩ := hTo.exists
  obtain ⟨r, hrM, hr, hr', ⟨w, -, hw⟩, -⟩ := core hY hΦ dh hJ P hx₁
  suffices h : c = r by rw [h]; exact portrait_of P C.exact hrM hr hr' ⟨w, hw⟩
  by_contra hne
  -- a disc that misses the two rays and the finite set
  have hcut : c ∉ cut Φ t t' r := by
    rintro ((⟨u, hu, h⟩ | ⟨u, hu, h⟩) | h)
    · exact Crossing.rayG_notMem hΦ t hu (by rw [h]; exact hc)
    · exact Crossing.rayG_notMem hΦ t' hu (by rw [h]; exact hc)
    · exact hne h
  have hU : (cut Φ t t' r)ᶜ ∩ (Pb Y n t t' \ {c})ᶜ ∈ 𝓝 c := inter_mem ((Crossing.isClosed_cut hΦ
      hr hr').isOpen_compl.mem_nhds hcut)
    (((pb_finite P.hn).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨x, hxT, hxb⟩ := (hTo.and (hl1.eventually (ball_mem_nhds c hε))).exists
  obtain ⟨r₁, -, hr₁, -, -, -, -, hW⟩ := core hY hΦ dh hJ P hxT
  obtain rfl : r₁ = r := tendsto_nhds_unique hr₁ hr
  have hbW : ball c ε ⊆ connectedComponentIn (cut Φ t t' r₁)ᶜ x.1 := (convex_ball c
      ε).isPreconnected.subset_connectedComponentIn hxb fun b hb => (hsub hb).1
  refine iso (c := c) (t' := t') hY P.hn P.per hε (fun b hb => ?_) hl2 (g1.mono fun x hx => hx.2) hm
  exact (hW (hbW hb.1)).resolve_right fun h => (hsub hb.1).2 ⟨h, hb.2⟩

end MLC.RootP
