/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZJ
public import LeanPool.MandelbrotLocalConnectivity.WdA
public import LeanPool.MandelbrotLocalConnectivity.GaC

/-! # The collars of a continuum in its exterior coordinate

`K` = a full continuum, `φ : {|w| > 1} → ℂ ∖ K` its exterior map, `Θ` the inverse (`Annul.Ext`).
`D K (φ ∘ ex) y` = `K` and the points with `|Θ| < e^{2π y}`. For the fields `sib`, `nest`,
`ρ_nest`, `size` of
`Re.Side` (MLC/ReB.lean):

* `ext_coll`: `φ ∘ ex` is a collar of every height, so `ball_in` applies;
* `ext_size`: **`|φ(w) - a| ≤ 4 |w| diam K` for `a ∈ K`** (Koebe's quarter theorem and the maximum
  principle);
* `ext_low`: **the collar in the plane is contained in the collar of an annular cover of `K` in a
  smaller domain, with a loss that depends on the height only** (Schwarz-Pick). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.Funnel MLC.Annul
open MLC.CoverFacts (AC LM convex_S)

noncomputable section
namespace MLC.Pt

/-- the exterior map in the strip -/
def Px (φ : ℂ → ℂ) (z : ℂ) : ℂ := φ (CoverFacts.ex z)

lemma ex_lt {z : ℂ} {y : ℝ} : ‖CoverFacts.ex z‖ < Real.exp (2 * π * y) ↔ z.im < y := by
  rw [CoverFacts.ex_norm, Real.exp_lt_exp, mul_lt_mul_iff_right₀ (by positivity)]
lemma ex_one {z : ℂ} : 1 < ‖CoverFacts.ex z‖ ↔ 0 < z.im := by
  rw [CoverFacts.ex_norm, Real.one_lt_exp_iff, mul_pos_iff_of_pos_left (by positivity)]
lemma ex_per (z : ℂ) : CoverFacts.ex (z + 1) = CoverFacts.ex z :=
  (CoverFacts.ex_eq.2 ⟨1, by simp⟩).symm
lemma ex_diff : Differentiable ℂ CoverFacts.ex := by unfold CoverFacts.ex; fun_prop

variable {K : Set ℂ} {φ Θ : ℂ → ℂ}

lemma px_diff (X : Ext K φ Θ) (H : ℝ) : DifferentiableOn ℂ (Px φ) (S H) :=
  X.φ_diff.comp ex_diff.differentiableOn fun _ hz => ex_one.2 hz.1

/-- the collar in the coordinate `Θ` -/
lemma mem_ext (X : Ext K φ Θ) {y : ℝ} {u : ℂ} :
    u ∈ D K (Px φ) y ↔ u ∉ K → ‖Θ u‖ < Real.exp (2 * π * y) :=
  by
  constructor
  · rintro (h | ⟨z, hz, rfl⟩) hu
    · exact absurd h hu
    · rw [Px, X.Θ_φ _ (ex_one.2 hz.1)]; exact ex_lt.2 hz.2
  · intro h
    by_cases hu : u ∈ K
    · exact .inl hu
    · have h1 := X.Θ_norm u hu
      have h2 : CoverFacts.ex (CoverFacts.lo (Θ u)) = Θ u :=
        CoverFacts.ex_lo (norm_pos_iff.1 (by linarith))
      exact
        .inr
          ⟨CoverFacts.lo (Θ u), ⟨ex_one.1 (by rwa [h2]), ex_lt.1 (by rw [h2]; exact h hu)⟩,
            by rw [Px, h2, X.φ_Θ u hu]⟩

/-- the exterior map as a collar, of any height -/
theorem ext_coll (X : Ext K φ Θ) (hK : IsCompact K) (hc : IsConnected K) (H : ℝ) :
    Collar K (Px φ) H :=
  by
  refine
    ⟨hK, hc, (px_diff X H).continuousOn, fun O hO ho => isOpen_iff_mem_nhds.2 ?_, fun z _ =>
      by rw [Px, Px, ex_per], fun z hz w hw e => ?_, fun z hz =>
      X.φ_notMem _ (ex_one.2 hz.1), fun t ht _ => ?_, fun O hO hKO => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨d, d0, hd⟩ := X.strict (ex_one.2 (hO hz).1)
    have h1 : HasStrictDerivAt CoverFacts.ex (CoverFacts.ex z * (-(2 * π * I))) z :=
      by
      have : HasStrictDerivAt (fun z : ℂ => -(2 * π * I) * z) (-(2 * π * I)) z := by
        simpa using (hasStrictDerivAt_id z).const_mul (-(2 * π * I))
      exact this.cexp
    have h2 : HasStrictDerivAt (Px φ) (d * (CoverFacts.ex z * (-(2 * π * I)))) z :=
      hd.comp z h1
    rw [←
      h2.map_nhds_eq
        (mul_ne_zero d0 (mul_ne_zero (exp_ne_zero _) (neg_ne_zero.2 CoverFacts.tpi)))]
    exact image_mem_map (ho.mem_nhds hz)
  · exact CoverFacts.ex_eq.1 (X.inj' (ex_one.2 hz.1) (ex_one.2 hw.1) e)
  · have h1 : D K (Px φ) t = Wn K Θ (2 * π * t) := by ext u; exact mem_ext X
    change IsOpen (D K (Px φ) t)
    rw [h1]; exact X.isOpen_Wn (by positivity)
  · obtain ⟨r, r0, h⟩ := X.far hO hKO
    exact
      ⟨r / (2 * π), by positivity, fun z hz hz' => h _ (ex_one.2 hz.1) (by
            have := ex_lt.2 hz'
            rwa [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at this)⟩

/-- **the size of the collars** -/
theorem ext_size (X : Ext K φ Θ) (hK : IsCompact K) {a : ℂ} (ha : a ∈ K) {w : ℂ}
    (hw : 1 < ‖w‖) : ‖φ w - a‖ ≤ 4 * ‖w‖ * diam K :=
  by
  have hset : (closedBall (0 : ℂ) 1)ᶜ = {w | 1 < ‖w‖} := by ext w; simp
  obtain ⟨g, g1, g2, g3, g4⟩ :=
    ext_inv (φ := φ) (a := a) (by rw [hset]; exact X.φ_diff) (by rw [hset]; exact X.inj)
      (by rw [← Metric.cobounded_eq_cocompact]; exact X.φ_inf)
      (by rw [hset]; rintro ⟨w, hw, rfl⟩; exact X.φ_notMem w hw ha)
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have d0 : 0 ≤ diam K := diam_nonneg
  have g0 := norm_pos_iff.2 (g2 0 z0)
  have off : ∀ w : ℂ, 1 < ‖w‖ → φ w - a ≠ 0 := fun w hw h =>
    X.φ_notMem w hw
      (sub_eq_zero.1 h ▸ ha)
        -- the capacity
  have cap : ‖(g 0)⁻¹‖ ≤ diam K :=
    le_of_forall_pos_le_add fun ε ε0 =>
      by
      obtain ⟨r, r0, h⟩ :=
        X.far (O := ball a (diam K + ε)) isOpen_ball fun x hx =>
          by
          have := dist_le_diam_of_mem hK.isBounded hx ha
          rw [mem_ball]; linarith
      set s := Real.exp (-r / 2) with hs
      have s0 : 0 < s := Real.exp_pos _
      have s1 : s < 1 := by rw [hs, Real.exp_lt_one_iff]; linarith
      have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball s1
      have hd : DifferentiableOn ℂ (fun z => (g z)⁻¹) (ball 0 1) := g1.inv g2
      refine
        Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) s) isBounded_ball
          (f := fun z => (g z)⁻¹)
          ((hd.mono ((closure_ball_subset_closedBall).trans hsub)).diffContOnCl)
          (fun z hz => ?_) (subset_closure (mem_ball_self s0))
      rw [frontier_ball _ s0.ne', mem_sphere_zero_iff_norm] at hz
      have z1 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact s0)
      have h1 : 1 < ‖z⁻¹‖ := by rw [norm_inv, hz]; exact (one_lt_inv₀ s0).2 s1
      have h2 := g4 z⁻¹ h1
      rw [inv_inv] at h2
      have h3 : (g z)⁻¹ = z * (φ z⁻¹ - a) :=
        by
        have h4 := g2 z (hsub (by rw [mem_closedBall_zero_iff, hz]))
        have h5 := off _ h1
        generalize φ z⁻¹ - a = A at h2 h5 ⊢
        field_simp at h2 ⊢
        linear_combination -h2
      have h4 :=
        h z⁻¹ h1
          (by rw [norm_inv, hz, hs, ← Real.exp_neg]; exact Real.exp_lt_exp.2 (by linarith))
      rw [mem_ball, dist_eq_norm] at h4
      change ‖(g z)⁻¹‖ ≤ _
      rw [h3, norm_mul, hz]
      have := norm_nonneg (φ z⁻¹ - a)
      nlinarith
        -- the quarter theorem
  have w0 : 0 < ‖w‖ := by linarith
  have r0 : 0 < ‖w⁻¹‖ := by rw [norm_inv]; positivity
  have r1 : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hψ : DifferentiableOn ℂ (fun z => z * g z) (ball 0 1) := differentiableOn_id.mul g1
  have hdψ : deriv (fun z => z * g z) 0 = g 0 :=
    by
    have h1 :=
      (hasDerivAt_id (0 : ℂ)).mul (g1.differentiableAt (isOpen_ball.mem_nhds z0)).hasDerivAt
    have h2 : deriv (fun z => z * g z) 0 = 1 * g 0 + id 0 * deriv g 0 := h1.deriv
    rw [h2]; simp
  have hq :=
    koebe.quarter r0 (hψ.mono (ball_subset_ball r1.le)) (g3.mono (ball_subset_ball r1.le))
  rw [hdψ] at hq
  have h1 : ‖w⁻¹‖ * ‖g 0‖ / 4 ≤ ‖w⁻¹ * g w⁻¹‖ :=
    by
    by_contra! h
    obtain ⟨z, hz, e⟩ :=
      hq (show w⁻¹ * g w⁻¹ ∈ _ by rw [mem_ball, dist_eq_norm, zero_mul, sub_zero]; exact h)
    have := g3 (ball_subset_ball r1.le hz) (mem_ball_zero_iff.2 r1) e
    rw [this, mem_ball_zero_iff] at hz; exact lt_irrefl _ hz
  rw [g4 w hw, norm_inv, norm_inv] at h1
  have h2 := norm_pos_iff.2 (off w hw)
  have h3 : ‖φ w - a‖ * ‖g 0‖ ≤ 4 * ‖w‖ :=
    by
    rw [le_inv_comm₀ (by positivity) h2] at h1
    calc
      _ ≤ (‖w‖⁻¹ * ‖g 0‖ / 4)⁻¹ * ‖g 0‖ := by gcongr
      _ = _ := by field_simp
  calc
    ‖φ w - a‖ = ‖φ w - a‖ * ‖g 0‖ * ‖(g 0)⁻¹‖ := by rw [norm_inv]; field_simp
    _ ≤ 4 * ‖w‖ * diam K := by gcongr

/-- a lower bound for a map of degree one from a strip to the half-plane -/
theorem pick_low {h t : ℝ} (t0 : 0 < t) (ht : t < h) :
    ∃ y : ℝ,
      0 < y ∧
        ∀ J : ℂ → ℂ,
          DifferentiableOn ℂ J (S h) →
            (∀ z ∈ S h, 0 < (J z).im) →
              (∀ z ∈ S h, J (z + 1) = J z + 1) → ∀ z : ℂ, z.im = t → y ≤ (J z).im :=
  by
  have h0 : 0 < h := t0.trans ht
  have hp := Real.pi_pos
  set l := Real.exp (π / h) with hl
  set s := Real.sin (π / h * t) with hs
  have l1 : 1 < l := Real.one_lt_exp_iff.2 (by positivity)
  have s0 : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by
        calc
          π / h * t < π / h * h := by gcongr
          _ = π := by field_simp)
  refine ⟨s / (l - 1), div_pos s0 (by linarith), fun J hJ hm hper z hz => ?_⟩
  have hzS : z ∈ S h := ⟨hz ▸ t0, hz ▸ ht⟩
  have hzS' : z + 1 ∈ S h := ⟨by simpa [hz] using t0, by simpa [hz] using ht⟩
  set q : ℂ → ℂ := fun w => J (((h / π : ℝ) : ℂ) * log w) with hq
  have qd : DifferentiableOn ℂ q Two.Hp := fun w hw =>
    by
    have h1 : DifferentiableAt ℂ log w :=
      differentiableAt_log (mem_slitPlane_iff.2 (.inr (ne_of_gt hw)))
    exact
      ((hJ.differentiableAt ((isOpen_S h).mem_nhds (Wd.log_mem_S h0 hw))).comp w
          (h1.const_mul _)).differentiableWithinAt
  have qm : MapsTo q Two.Hp Two.Hp := fun w hw => hm _ (Wd.log_mem_S h0 hw)
  have qe : ∀ u ∈ S h, q (exp ((π / h : ℝ) * u)) = J u := fun u hu =>
    by
    have e1 : (((π / h : ℝ) : ℂ) * u).im = π / h * u.im := by simp
    have h1 : π / h * u.im < π := by
      calc
        π / h * u.im < π / h * h := by gcongr; exact hu.2
        _ = π := by field_simp
    have h2 : 0 < π / h * u.im := by have := hu.1; positivity
    have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have h4 : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [hq]
    rw [log_exp (by rw [e1]; linarith) (by rw [e1]; exact h1.le)]
    congr 1; push_cast; field_simp
  set a : UpperHalfPlane := ⟨exp ((π / h : ℝ) * z), Wd.exp_mem_Hp h0 hzS⟩ with ha
  set b : UpperHalfPlane := ⟨exp ((π / h : ℝ) * (z + 1)), Wd.exp_mem_Hp h0 hzS'⟩ with hb
  have ab : (b : ℂ) = a * (l : ℂ) :=
    by
    change exp _ = exp _ * _
    rw [hl, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have aim : (a : ℂ).im = ‖(a : ℂ)‖ * s :=
    by
    change (exp _).im = ‖exp _‖ * s
    rw [exp_im, norm_exp]; congr 2; simp [hz]
  have na : 0 < ‖(a : ℂ)‖ := norm_pos_iff.2 (exp_ne_zero _)
  have hsp := Two.schwarz_pick qd qm a b
  have hc :=
    Real.cosh_le_cosh.2
      ((abs_of_nonneg dist_nonneg).trans_le (hsp.trans (abs_of_nonneg dist_nonneg).symm.le))
  rw [UpperHalfPlane.cosh_dist, UpperHalfPlane.cosh_dist] at hc
  simp only [← UpperHalfPlane.coe_im] at hc
  have qa : q (a : ℂ) = J z := qe z hzS
  have qb : q (b : ℂ) = J z + 1 := (qe _ hzS').trans (hper z hzS)
  change
    1 + dist (q (a : ℂ)) (q (b : ℂ)) ^ 2 / (2 * (q (a : ℂ)).im * (q (b : ℂ)).im) ≤ _ at hc
  rw [qa, qb, dist_eq_norm, dist_eq_norm, ab, show J z - (J z + 1) = -1 by ring, norm_neg,
    norm_one, show (a : ℂ) - a * l = a * ((1 - l : ℝ) : ℂ) by push_cast; ring, norm_mul,
    norm_real, Real.norm_eq_abs] at hc
  have i1 : (J z + 1).im = (J z).im := by simp
  have i2 : ((a : ℂ) * l).im = (a : ℂ).im * l := by simp
  rw [i1, i2, aim] at hc
  have y0 := hm z hzS
  set y := (J z).im
  set A := ‖(a : ℂ)‖
  have e1 :
    (A * |1 - l|) ^ 2 / (2 * (A * s) * (A * s * l)) = (l - 1) ^ 2 / (2 * s ^ 2 * l) := by
    rw [mul_pow, sq_abs]; field_simp; ring
  rw [e1, one_pow] at hc
  have h5 : 1 / (2 * y * y) ≤ (l - 1) ^ 2 / (2 * s ^ 2 * l) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h5
  rw [div_le_iff₀ (by linarith)]
  have h6 : s ^ 2 ≤ (y * (l - 1)) ^ 2 := by
    nlinarith [mul_pos (pow_pos s0 2) (sub_pos.2 l1)]
  exact (pow_le_pow_iff_left₀ s0.le (mul_nonneg y0.le (by linarith)) two_ne_zero).1 h6

/-- the exterior coordinate of an annular cover -/
theorem ext_lift (X : Ext K φ Θ) (hK : IsCompact K) (hc : IsConnected K) {Y : Set ℂ}
    {P : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) (hd : Disjoint K Y) :
    ∃ J : ℂ → ℂ,
      DifferentiableOn ℂ J (S h) ∧
        (∀ z ∈ S h, 0 < (J z).im) ∧
          (∀ z ∈ S h, J (z + 1) = J z + 1) ∧ ∀ z ∈ S h, CoverFacts.ex (J z) = Θ (P z) :=
  by
  have h0 := A.h_pos
  have off : ∀ z ∈ S h, P z ∉ K := fun z hz h => disjoint_left.1 hd h (A.maps hz)
  have hn : ∀ z ∈ S h, 1 < ‖Θ (P z)‖ := fun z hz => X.Θ_norm _ (off z hz)
  obtain ⟨L, L1, L2⟩ := Lin.exists_log (isOpen_S h) (convex_S h) ⟨_, mid_mem h0⟩ (f :=
      fun z => Θ (P z)) ((X.Θ_diff hK.isClosed).comp A.diff off) fun z hz e => by
    have := hn z hz; rw [e, norm_zero] at this; linarith
  set J : ℂ → ℂ := fun z => L z / (-(2 * π * I)) with hJ
  have tp : (-(2 * π * I) : ℂ) ≠ 0 := neg_ne_zero.2 CoverFacts.tpi
  have J1 : DifferentiableOn ℂ J (S h) := L1.div_const _
  have J2 : ∀ z ∈ S h, CoverFacts.ex (J z) = Θ (P z) := fun z hz => by
    rw [CoverFacts.ex, hJ, mul_div_cancel₀ _ tp, L2 z hz]
  refine ⟨J, J1, fun z hz => ex_one.1 (by rw [J2 z hz]; exact hn z hz), ?_, J2⟩
  have hadd : ∀ {m : ℝ}, ∀ z ∈ S m, z + 1 ∈ S m := fun z hz =>
    ⟨by simpa using hz.1, by simpa using hz.2⟩
      -- the collar in the plane lifts to the cover
  have CP := A.collar hK hc hd
  have CE := ext_coll X hK hc
  obtain ⟨m, m0, hm⟩ :=
    (CE 1).low (D K P (h / 4)) (CP.nhd _ (by positivity) (by linarith)) subset_union_left
  have m1 : 0 < min m 1 := lt_min m0 one_pos
  have mapsE : MapsTo (Px φ) (S (min m 1)) Y := fun z hz =>
    by
    have h1 : z ∈ S 1 := ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
    rcases hm z h1 (hz.2.trans_le (min_le_left _ _)) with h2 | ⟨w, hw, e⟩
    · exact absurd h2 ((CE 1).avoid z h1)
    · rw [← e]; exact A.maps (S_mono (by linarith) hw)
  have Cm := CE (min m 1)
  obtain ⟨J', j1, j2⟩ :=
    A.lift_LM hd m1 (px_diff X _).continuousOn mapsE Cm.period Cm.low
      ⟨1, one_pos, fun z hz w hw _ _ e => Cm.inj z hz w hw e⟩
      (fun t ht =>
        by
        have ht' : 0 < min t (min m 1) / 2 := by have := lt_min ht m1; positivity
        refine
          ⟨D K (Px φ) (min t (min m 1) / 2),
            Cm.nhd _ ht' (by linarith [min_le_right t (min m 1)]), subset_union_left,
            fun u hu hu' => ?_⟩
        obtain ⟨z, hz, e⟩ := hu.resolve_left hu'
        exact
          ⟨z, S_mono (by linarith [min_le_right t (min m 1)]) hz,
            hz.2.trans (by linarith [min_le_left t (min m 1)]), e⟩)
      ⟨1, one_pos, (px_diff X _).mono inter_subset_left⟩
        -- two constants
  have c1 :
    ∀ z ∈ S (min m 1),
      ∀ w ∈ S (min m 1), -(2 * π * I) * (J (J' z) - z) = -(2 * π * I) * (J (J' w) - w) :=
    fun z hz w hw =>
    by
    refine
      Ga.int_const (convex_S _).isPreconnected (f := fun z => -(2 * π * I) * (J (J' z) - z))
        ?_ 1 (fun z hz => ?_) hz hw
    · exact
        continuousOn_const.mul ((J1.continuousOn.comp j1.cont j1.maps).sub continuousOn_id)
    · have e1 : CoverFacts.ex (J (J' z)) = CoverFacts.ex z := by
        rw [J2 _ (j1.maps hz), j2 z hz, Px, X.Θ_φ _ (ex_one.2 hz.1)]
      rw [mul_sub, Complex.exp_sub]
      change CoverFacts.ex (J (J' z)) / CoverFacts.ex z = 1
      rw [e1]; exact div_self (exp_ne_zero _)
  have c2 :
    ∀ z ∈ S h,
      ∀ w ∈ S h, -(2 * π * I) * (J (z + 1) - J z) = -(2 * π * I) * (J (w + 1) - J w) :=
    fun z hz w hw =>
    by
    refine
      Ga.int_const (convex_S _).isPreconnected (f := fun z =>
        -(2 * π * I) * (J (z + 1) - J z)) ?_ 1 (fun z hz => ?_) hz hw
    · exact
        continuousOn_const.mul
          ((J1.continuousOn.comp (by fun_prop) fun z hz => hadd z hz).sub J1.continuousOn)
    · have e1 : CoverFacts.ex (J (z + 1)) = CoverFacts.ex (J z) := by
        rw [J2 _ (hadd z hz), J2 z hz, A.period z hz]
      rw [mul_sub, Complex.exp_sub]
      change CoverFacts.ex (J (z + 1)) / CoverFacts.ex (J z) = 1
      rw [e1]; exact div_self (exp_ne_zero _)
  intro z hz
  have hx := mid_mem m1
  have e1 := mul_left_cancel₀ tp (c1 _ (hadd _ hx) _ hx)
  have e2 := mul_left_cancel₀ tp (c2 z hz _ (j1.maps hx))
  rw [j1.period _ hx] at e1
  linear_combination e2 + e1

/-- **the collar in the plane is in the collar of the cover** -/
theorem ext_low {h₁ t : ℝ} (t0 : 0 < t) (ht : t < h₁ / 2) :
    ∃ y : ℝ,
      0 < y ∧
        ∀ (K : Set ℂ) (φ Θ : ℂ → ℂ),
          Ext K φ Θ →
            IsCompact K →
              IsConnected K →
                ∀ (Y : Set ℂ) (P : ℂ → ℂ) (h : ℝ),
                  AC K Y P h → Disjoint K Y → h₁ ≤ h → D K (Px φ) y ⊆ D K P t :=
  by
  obtain ⟨y, y0, hy⟩ := pick_low t0 (show t < h₁ by linarith)
  refine ⟨y, y0, fun K φ Θ X hK hc Y P h A hd hh => ?_⟩
  obtain ⟨J, J1, J2, J3, J4⟩ := ext_lift X hK hc A hd
  have CP := A.collar hK hc hd
  have CE := ext_coll X hK hc y
  have hS : S h₁ ⊆ S h := S_mono hh
  have pre : IsPreconnected (Px φ '' S y) :=
    (convex_S y).isPreconnected.image _ (px_diff X y).continuousOn
  have dj : Px φ '' S y ⊆ (lvl P t)ᶜ :=
    by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have hw : w.im = t := hw
    have hwS : w ∈ S h := ⟨hw ▸ t0, by rw [hw]; linarith⟩
    have h1 := hy J (J1.mono hS) (fun z hz => J2 z (hS hz)) (fun z hz => J3 z (hS hz)) w hw
    have h2 : CoverFacts.ex (J w) = CoverFacts.ex z := by
      rw [J4 w hwS, e, Px, X.Θ_φ _ (ex_one.2 hz.1)]
    obtain ⟨n, hn⟩ := CoverFacts.ex_eq.1 h2
    have h3 : z.im = (J w).im := by rw [hn]; simp
    linarith [hz.2]
  have o1 : IsOpen (D K P t) := CP.nhd t t0 (by linarith)
  refine
    union_subset subset_union_left
      (pre.subset_left_of_subset_union o1
        (CP.isCompact_Dc t0 (by linarith)).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left D_subset_Dc) (dj.trans Collar.cover_lvl) ?_)
  obtain ⟨ε, ε0, hε⟩ := CE.low _ o1 subset_union_left
  have h1 := lt_min ε0 y0
  have h2 : ((min ε y / 2 : ℝ) : ℂ) * I ∈ S (min ε y) := mid_mem h1
  have h3 := S_mono (min_le_right ε y) h2
  exact ⟨_, ⟨_, h3, rfl⟩, hε _ h3 (h2.2.trans_le (min_le_left _ _))⟩

end MLC.Pt
