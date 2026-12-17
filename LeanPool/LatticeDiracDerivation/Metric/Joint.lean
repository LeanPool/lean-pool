/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Metric.Clock
public import LeanPool.LatticeDiracDerivation.Metric.Reference
public import LeanPool.LatticeDiracDerivation.Metric.Refinement
public import LeanPool.LatticeDiracDerivation.Metric.Scaling

/-! # Joint scaling of phase and time step -/

@[expose] public section
namespace LeanMetric
open Filter Topology
noncomputable section

/-- The modulation phase per update is t L y. This expression is the
continuous extension of shift / (t² L), including both zero axes. -/
def rowZoom (t L M y : ℝ) : ℝ :=
  (1 - t ^ 2 * M / 2) * L * centered (t * L) y +
  2 * Real.sqrt (M * (1 - t ^ 2 * M / 4)) * y * Real.sinc (t * L * y)

/-- Characteristic determinant after jointly rescaling the time step and spatial symbol. -/
def jointChar (t L A B r p y : ℝ) : ℝ :=
  (rowZoom t L A y - m11 p) * (rowZoom t L B y - m22 r) - mix r p ^ 2

theorem rowZoom_exact (t L M y : ℝ) :
    shift (rotor t M) (t * L * y) = t ^ 2 * L * rowZoom t L M y := by
  have hs : Real.sin (t*L*y) = t*L*y*Real.sinc (t*L*y) := by
    by_cases h : t*L*y = 0
    · simp [h]
    rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  simp only [shift,rotor,rowZoom,hs]
  linear_combination -(1-t^2*M/2)*centered_exact (t*L) y

theorem joint_exact (t L A B r p y : ℝ) :
    det (rotor t A) (rotor t B) r p (t ^ 2 * L) (t * L * y) =
      (t ^ 2 * L) ^ 2 * jointChar t L A B r p y := by
  unfold det jointChar
  rw [rowZoom_exact,rowZoom_exact]
  ring

/-- Purely imaginary coefficient of the limiting temporal symbol at load `M`. -/
def limitingRotor (M : ℝ) : ℂ := ⟨0, Real.sqrt M⟩

theorem joint_zero (A B r p y : ℝ) :
    jointChar 0 0 A B r p y = leading (limitingRotor A) (limitingRotor B) r p y := by
  simp [jointChar,rowZoom,leading,limitingRotor]

theorem joint_limit {t L y : ℕ → ℝ} {Y : ℝ} (A B r p : ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 Y)) :
    Tendsto (fun n => jointChar (t n) (L n) A B r p (y n)) atTop
      (𝓝 (leading (limitingRotor A) (limitingRotor B) r p Y)) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => jointChar z.1 z.2.1 A B r p z.2.2) := by
    unfold jointChar rowZoom centered
    fun_prop
  rw [← joint_zero]
  have pair : Tendsto (fun n => (t n,L n,y n)) atTop (𝓝 ((0:ℝ), (0:ℝ), Y)) :=
    ht.prodMk_nhds (hL.prodMk_nhds hy)
  simpa only [Function.comp_def] using (hc.tendsto (0,0,Y)).comp pair

/-- No relative rate of time and space refinement is assumed. -/
theorem joint_root {t L y : ℕ → ℝ} {Y : ℝ} (A B r p : ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hL : Tendsto L atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 Y)) (nz : ∀ n, t n ≠ 0 ∧ L n ≠ 0)
    (shell : ∀ n, det (rotor (t n) A) (rotor (t n) B) r p
      ((t n) ^ 2 * L n) (t n * L n * y n) = 0) :
    leading (limitingRotor A) (limitingRotor B) r p Y = 0 := by
  apply tendsto_nhds_unique (joint_limit A B r p ht hL hy)
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have e := shell n
  rw [joint_exact] at e
  exact ((mul_eq_zero.mp e).resolve_left
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (nz n).1) (nz n).2))).symm

/-- Reuse the previously certified sign windows to establish actual
zeros on every sufficiently fine grid. No assumption of convergent
selected roots is needed for existence. -/
theorem joint_windows {t L : ℕ → ℝ} {A B r p : ℝ} (pa : 0 < A) (pb : 0 < B)
    (hr : r ≠ 0) (hp : p ≠ 0) (ht : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop (𝓝 0)) :
    ∃ l m u : ℝ, 0 < l ∧ l < m ∧ m < u ∧ ∀ᶠ n in atTop, ∃ x z : ℝ,
      l < x ∧ x < m ∧ m < z ∧ z < u ∧
      jointChar (t n) (L n) A B r p x = 0 ∧ jointChar (t n) (L n) A B r p z = 0 := by
  obtain ⟨l,m,u,hl,lm,mu,pl,pm,pu⟩ := windows (limitingRotor A) (limitingRotor B) r p
    hr hp (Real.sqrt_pos.mpr pa) (Real.sqrt_pos.mpr pb)
  have conv := fun v : ℝ => joint_limit A B r p ht hL (tendsto_const_nhds (x:=v))
  refine ⟨l,m,u,hl,lm,mu,?_⟩
  filter_upwards [(conv l).eventually (lt_mem_nhds pl),
    (conv m).eventually (gt_mem_nhds pm), (conv u).eventually (lt_mem_nhds pu)] with n a b c
  let f := jointChar (t n) (L n) A B r p
  have hc : Continuous f := by unfold f jointChar rowZoom centered; fun_prop
  obtain ⟨x,⟨xl,xm⟩,ex⟩ := intermediate_value_Ioo' lm.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f m) (f l) from ⟨b,a⟩)
  obtain ⟨z,⟨mz,zu⟩,ez⟩ := intermediate_value_Ioo mu.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f m) (f u) from ⟨b,c⟩)
  exact ⟨x,z,xl,xm,mz,zu,ex,ez⟩

/-- A lower and an upper coupled root straddle *both* diagonal levels.
The factors are increments above the corresponding rest loads divided
by the native spatial symbol. -/
theorem straddleRows {a b c d r p : ℝ} (hr : 0 < r) (lt : r < 19) (hp : 0 < p)
    (ac : a < c) (bd : b < d)
    (low : (a - m11 p) * (b - m22 r) - mix r p ^ 2 = 0)
    (high : (c - m11 p) * (d - m22 r) - mix r p ^ 2 = 0) :
    b < m22 r ∧ m22 r < 1 ∧ 1 < m11 p ∧ m11 p < c := by
  have pos : 0 < mix r p ^ 2 := by unfold mix; positivity
  have pl : 0 < (a-m11 p)*(b-m22 r) := by linarith
  have ph : 0 < (c-m11 p)*(d-m22 r) := by linarith
  have left : b < m22 r := by
    by_contra! h
    have ha := pos_of_mul_pos_left pl (sub_nonneg.mpr h)
    nlinarith [mul_pos ha (sub_pos.mpr bd),
      mul_pos (sub_pos.mpr ac) (show 0 < d-m22 r by linarith)]
  have right : m11 p < c := by
    by_contra! h
    have hd : d-m22 r < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn)) ph
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ac) hd,
      mul_neg_of_neg_of_pos (show a-m11 p < 0 by linarith) (sub_pos.mpr bd)]
  exact ⟨left, by unfold m22; nlinarith, by unfold m11; nlinarith [sq_pos_of_pos hp],right⟩

theorem limitingSplit {A B r p x z : ℝ} (pa : 0 < A) (pb : 0 < B)
    (hr : 0 < r) (lt : r < 19) (hp : 0 < p) (xz : x < z)
    (low : leading (limitingRotor A) (limitingRotor B) r p x = 0)
    (high : leading (limitingRotor A) (limitingRotor B) r p z = 0) :
    2 * Real.sqrt B * x < m22 r ∧ m22 r < 1 ∧ 1 < m11 p ∧ m11 p < 2 * Real.sqrt A * z :=
  straddleRows hr lt hp (mul_lt_mul_of_pos_left xz (by positivity : 0 < 2 * Real.sqrt A))
    (mul_lt_mul_of_pos_left xz (by positivity : 0 < 2 * Real.sqrt B)) low high

/-- The two *different* readouts retain the clock product, even though
the leading polynomial contains two different carrier frequencies. -/
theorem jointClock {A B r p x z : ℝ} (xz : x ≠ z)
    (low : leading (limitingRotor A) (limitingRotor B) r p x = 0)
    (high : leading (limitingRotor A) (limitingRotor B) r p z = 0) :
    (2 * Real.sqrt B * x) * (2 * Real.sqrt A * z) = clock r ^ 2 := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-x)*((2*Real.sqrt B*x)*(2*Real.sqrt A*z)-clock r^2)
      = 0 from ?_)).resolve_left (sub_ne_zero.mpr xz.symm)
  simp only [leading,limitingRotor,m11,m22,mix] at low high
  unfold clock
  linear_combination x*high-z*low

theorem leadingPair {A B r p : ℝ} (pa : 0 < A) (pb : 0 < B)
    (hr : 0 < r) (hp : 0 < p) :
    ∃ x z : ℝ, 0 < x ∧ x < z ∧
      leading (limitingRotor A) (limitingRotor B) r p x = 0 ∧
      leading (limitingRotor A) (limitingRotor B) r p z = 0 := by
  let f := leading (limitingRotor A) (limitingRotor B) r p
  obtain ⟨l,m,u,hl,lm,mu,pl,pm,pu⟩ := windows (limitingRotor A) (limitingRotor B) r p
    hr.ne' hp.ne' (Real.sqrt_pos.mpr pa) (Real.sqrt_pos.mpr pb)
  have hc : Continuous f := by unfold f leading; fun_prop
  obtain ⟨x,⟨xl,xm⟩,ex⟩ := intermediate_value_Ioo' lm.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f m) (f l) from ⟨pm,pl⟩)
  obtain ⟨z,⟨mz,zu⟩,ez⟩ := intermediate_value_Ioo mu.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f m) (f u) from ⟨pm,pu⟩)
  exact ⟨x,z,hl.trans xl,xm.trans mz,ex,ez⟩

/-- The conditional gap and population hypotheses actually hold on the
populated reference. Both limiting readings are positive. -/
theorem referenceJoint :
    let A := massA radius0 pop0
    let B := massB radius0 pop0
    ∃ x z : ℝ, 0 < x ∧ x < z ∧
      leading (limitingRotor A) (limitingRotor B) radius0 pop0 x = 0 ∧
      leading (limitingRotor A) (limitingRotor B) radius0 pop0 z = 0 ∧
      2 * Real.sqrt B * x < 1 ∧ 1 < 2 * Real.sqrt A * z ∧
      (2 * Real.sqrt B * x) * (2 * Real.sqrt A * z) = clock radius0 ^ 2 := by
  intro A B
  obtain ⟨hr,r,hp,_,ha,_,hb,_⟩ := reference_data
  have a : 0 < A := lt_trans (by norm_num) ha
  have b : 0 < B := lt_trans (by norm_num) hb
  obtain ⟨x,z,hx,xz,low,high⟩ := leadingPair a b hr hp
  obtain ⟨u,v,w,y⟩ := limitingSplit a b hr (by linarith) hp xz low high
  exact ⟨x,z,hx,xz,low,high,u.trans v,w.trans y,jointClock xz.ne low high⟩

/-- Even after calibrating the two readouts independently at zero dent,
a common fractional response would have to have derivative -1. -/
theorem calibratedConstraint {a b : ℝ → ℝ} {x y : ℝ}
    (da : HasDerivAt a x 0) (db : HasDerivAt b y 0)
    (a0 : a 0 = 1) (b0 : b 0 = 1)
    (product : ∀ᶠ d in 𝓝 (0 : ℝ), a d * b d = (1 - d) ^ 2) :
    x + y = -2 ∧ (x = y → x = -1) := by
  have e := slopes a b x y da db a0 b0 product
  exact ⟨e,fun _ => by linarith⟩

end
end LeanMetric
