/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitSupport

/-! The general manuscript contact, including the singular lower endpoint z_s=d. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open Filter
open scoped Topology
variable (P : C149.GeneralQubitScalar.Params)

/-- The denominator obtained by multiplying the capacity derivative `cp z` by `4 * rad z` on `d <
z`. -/
def slopeDen (z : ℝ) : ℝ := 4*P.alpha*P.rad z+(P.beta-P.alpha)*(2*P.rad z+2*z-P.d)
/-- The slope quotient with its square-root denominator cleared, equal to `slope` for `d < z`. -/
def slopeExt (z : ℝ) : ℝ :=
  (4*P.alpha*P.wp z*P.rad z+(P.beta-P.alpha)*P.a*(2*P.rad z+2*z-P.d))/P.slopeDen z
/-- The excess over `a * beta` of the tangent line at `z` evaluated at budget `beta`. -/
def J (z : ℝ) : ℝ := P.Y z+(P.beta-P.Cap z)*P.slope z-P.a*P.beta
/-- The tangent-line excess at budget `beta` computed using `slopeExt`. -/
def Jext (z : ℝ) : ℝ := P.Y z+(P.beta-P.Cap z)*P.slopeExt z-P.a*P.beta
lemma slopeDen_pos (hab : P.alpha < P.beta) (z : ℝ) (hz : P.d ≤ z) : 0<P.slopeDen z := by
  have hR : 0≤P.rad z := Real.sqrt_nonneg _
  have hn : 0<2*P.rad z+2*z-P.d := by linarith [P.d_pos]
  unfold slopeDen
  exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) P.ha.le) hR)
    (mul_pos (sub_pos.mpr hab) hn)
lemma slopeExt_eq (z : ℝ) (hz : P.d < z) : P.slopeExt z=P.slope z := by
  have hR := P.rad_pos z hz
  have hcp := P.cp_pos z hz
  have hden : P.slopeDen z=4*P.rad z*P.cp z := by
    dsimp only [slopeDen,cp,mp]
    field_simp [ne_of_gt hR]
    ring
  have hnum : 4*P.alpha*P.wp z*P.rad z+(P.beta-P.alpha)*P.a*(2*P.rad z+2*z-P.d)=
      4*P.rad z*P.yp z := by
    dsimp only [yp,mp]
    field_simp [ne_of_gt hR]
    ring
  rw [slopeExt,hnum,hden,slope]
  field_simp [ne_of_gt hR,ne_of_gt hcp]
lemma Jext_eq (z : ℝ) (hz : P.d < z) : P.Jext z=P.J z := by rw [Jext,P.slopeExt_eq z hz,J]
lemma wp_t : P.wp P.t=P.a := by
  rw [wp,P.B_formula,P.den_t,div_pow,P.sqrt_a_sq]
  field_simp [ne_of_gt P.a_pos]
lemma slopeExt_zs (hab : P.alpha < P.beta) : P.slopeExt P.zs=P.a := by
  rcases le_total P.d P.t with h | h
  · have he : P.zs=P.t := max_eq_right h
    rw [he,slopeExt,P.wp_t]
    apply (div_eq_iff (ne_of_gt (P.slopeDen_pos hab P.t h))).2
    dsimp only [slopeDen]; ring
  · have he : P.zs=P.d := max_eq_left h
    have hR : P.rad P.d=0 := by simp [rad]
    rw [he,slopeExt,hR]
    apply (div_eq_iff (ne_of_gt (P.slopeDen_pos hab P.d le_rfl))).2
    dsimp only [slopeDen]; rw [hR]; ring
lemma d_lt_one (hqp : P.q < P.p) : P.d<1 := by
  dsimp only [d]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hqp),P.hpq]
lemma zs_lt_one (hqp : P.q < P.p) : P.zs<1 :=
  max_lt (P.d_lt_one hqp) P.t_lt_one
lemma Cap_one_lt_beta (hab : P.alpha < P.beta) : P.Cap 1<P.beta := by
  rw [P.Cap_one]
  have h := mul_pos (sub_pos.mpr hab) P.hq
  nlinarith [congrArg (fun x : ℝ => P.beta*x) P.hpq]
lemma L_pos (hc : 0 < P.c) (z : ℝ) (hz : z ∈ Set.Ioo 0 1) : 0<P.L z := by
  have hd := P.den_pos z hz.1.le
  have hden : P.a+P.c^2*z<1 := by
    have ha : P.a=1-P.c^2 := rfl
    nlinarith [mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hz.2)]
  have hb : P.a<P.B z := by
    rw [P.B_formula]
    apply (lt_div_iff₀ hd).2
    nlinarith [mul_pos P.a_pos (sub_pos.mpr hden)]
  have h := mul_pos hz.1 (sub_pos.mpr hb)
  dsimp only [L,w]
  nlinarith
lemma Jext_zs_pos (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta) : 0<P.Jext P.zs := by
  rw [Jext,P.slopeExt_zs hab,P.Y_eq]
  have hL := P.L_pos hc P.zs ⟨lt_of_lt_of_le P.d_pos P.zs_mem.1,P.zs_lt_one hqp⟩
  nlinarith [mul_pos P.ha hL]
lemma J_one_neg (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta) : P.J 1<0 := by
  have hs := (P.slope_bounds hc 1 (P.zs_lt_one hqp)).2
  have hb := P.Cap_one_lt_beta hab
  rw [J,P.Y_one]
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hs)]
lemma continuousOn_Jext (hab : P.alpha < P.beta) : ContinuousOn P.Jext (Set.Icc P.zs 1) := by
  have hR : Continuous P.rad := by unfold rad; fun_prop
  have hwp : ContinuousOn P.wp (Set.Icc P.zs 1) := by
    intro z hz
    exact (P.hasDerivAt_wp z (le_trans P.d_pos.le (le_trans P.zs_mem.1
      hz.1))).continuousAt.continuousWithinAt
  have hden : ∀ z∈Set.Icc P.zs 1, P.slopeDen z≠0 := by
    intro z hz; exact ne_of_gt (P.slopeDen_pos hab z (le_trans P.zs_mem.1 hz.1))
  have hs : ContinuousOn P.slopeExt (Set.Icc P.zs 1) := by
    unfold slopeExt
    apply ContinuousOn.div
    · fun_prop
    · unfold slopeDen; fun_prop
    · exact hden
  have hY : ContinuousOn P.Y (Set.Icc P.zs 1) := by
    have h := P.continuousOn_obj 0
    have he : P.obj 0=P.Y := by funext z; simp [obj]
    rw [he] at h
    exact h.mono (by intro z hz; exact ⟨le_trans P.zs_mem.1 hz.1,hz.2⟩)
  unfold Jext
  exact (hY.add ((continuousOn_const.sub P.Cap_continuous.continuousOn).mul hs)).sub
    continuousOn_const
lemma hasDerivAt_J (z : ℝ) (hz : P.d < z) :
    HasDerivAt P.J ((P.beta-P.Cap z)*P.slopep z) z := by
  have h := ((P.hasDerivAt_Y z hz).add
    (((hasDerivAt_const z P.beta).sub (P.hasStrictDerivAt_Cap z hz).hasDerivAt).mul
      (P.hasDerivAt_slope z hz))).sub_const (P.a*P.beta)
  convert h using 1
  · rfl
  · dsimp only [Pi.sub_apply]
    rw [P.yp_eq_slope_mul z hz]
    ring
lemma J_deriv_neg (hc : 0 < P.c) (hab : P.alpha < P.beta) (z : ℝ)
    (hz : z ∈ Set.Ioc P.zs 1) : deriv P.J z<0 := by
  have hzd := lt_of_le_of_lt P.zs_mem.1 hz.1
  rw [(P.hasDerivAt_J z hzd).deriv]
  have hcap := P.Cap_strictMono.monotoneOn hzd.le P.d_le_one hz.2
  have hgap : P.Cap z<P.beta := lt_of_le_of_lt hcap (P.Cap_one_lt_beta hab)
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hgap) (P.slopep_neg hc z hz.1)
lemma J_strictAnti (hc : 0 < P.c) (hab : P.alpha < P.beta) :
    StrictAntiOn P.J (Set.Ioc P.zs 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro z hz
    exact (P.hasDerivAt_J z (lt_of_le_of_lt P.zs_mem.1 hz.1)).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    exact P.J_deriv_neg hc hab z ⟨hz.1,hz.2.le⟩
lemma existsUnique_contact (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta) :
    ∃! z : ℝ, z∈Set.Ioo P.zs 1 ∧ P.J z=0 := by
  have h1 : P.Jext 1<0 := by rw [P.Jext_eq 1 (P.d_lt_one hqp)]; exact P.J_one_neg hqp hc hab
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (P.zs_lt_one hqp).le
    (P.continuousOn_Jext hab) (show (0:ℝ)∈Set.Icc (P.Jext 1) (P.Jext P.zs) from
      ⟨h1.le,(P.Jext_zs_pos hqp hc hab).le⟩)
  have hzl : P.zs<z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [←h] at he; linarith [P.Jext_zs_pos hqp hc hab]
    · exact h
  have hzr : z<1 := by
    rcases hz.2.eq_or_lt with h | h
    · rw [h] at he; linarith
    · exact h
  have hJ : P.J z=0 := by rwa [P.Jext_eq z (lt_of_le_of_lt P.zs_mem.1 hzl)] at he
  refine ⟨z,⟨⟨hzl,hzr⟩,hJ⟩,?_⟩
  intro u hu
  exact (P.J_strictAnti hc hab).injOn ⟨hu.1.1,hu.1.2.le⟩ ⟨hzl,hzr.le⟩ (hu.2.trans hJ.symm)

end C149.GeneralQubitScalar.Params
