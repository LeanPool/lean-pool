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
public import LeanPool.LatticeDiracDerivation.Metric.Optical
public import LeanPool.LatticeDiracDerivation.Metric.Ranging
public import LeanPool.LatticeDiracDerivation.Metric.Rays

/-! # Calibrating the spatial interval by a round trip -/

@[expose] public section
namespace LeanMetric.Interval
open Filter Topology Regulation Ranging
noncomputable section

/-- Discriminant of the normalized two-branch characteristic polynomial. -/
def disc (x z : ℝ) := (1 + x + z) ^ 2 - 4 * x

/-- Larger root of the normalized characteristic polynomial. -/
def fast (x z : ℝ) := (1 + x + z + Real.sqrt (disc x z)) / 2

/-- Squared spatial scale calibrated by the fast branch and the local clock coefficient `x`. -/
def spatial (x z : ℝ) := x / fast x z

theorem discriminant {x z : ℝ} (hz : 0 < z) : 0 < disc x z := by
  unfold disc
  nlinarith [sq_nonneg (1-x-z)]

theorem fast_law {x z : ℝ} (hz : 0 < z) :
    1 < fast x z ∧ shell x z (fast x z) = 0 := by
  have v := Real.sq_sqrt (discriminant (x:=x) hz).le
  have c := Real.sqrt_nonneg (disc x z)
  generalize e : Real.sqrt (disc x z) = t at v c
  unfold disc at v
  unfold shell fast
  rw [e]
  constructor
  · nlinarith [sq_nonneg (1-x-z-t)]
  · linear_combination (1/4)*v

theorem local_metric {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    0 < spatial x z ∧ spatial x z < 1 ∧
    shell x z (spatial x z) = 0 ∧
    (∀ b : ℝ, -x + b * fast x z = 0 ↔ b = spatial x z) := by
  obtain ⟨hf,root⟩ := fast_law (x:=x) hz
  have pos : 0 < fast x z := by linarith
  have lt : x < fast x z := by
    unfold shell at root
    by_contra! ge
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hf.le)
      (sub_nonpos.mpr ge), mul_pos hz pos]
  unfold spatial
  refine ⟨div_pos hx pos,(div_lt_one pos).mpr lt,?_,?_⟩
  · unfold shell at *
    field_simp
    linear_combination x*root
  · intro b
    rw [eq_div_iff pos.ne']
    constructor <;> intro h <;> linarith

/-- An internal clock measures a return time N times the coordinate
return time. Two-way radar fixes B even though the grid pitch is arbitrary. -/
theorem radar_metric {x z d : ℝ} (hx : 0 < x) (hz : 0 < z) (hd : 0 < d) :
    rangeRatio (Real.sqrt x * (2 * d / Real.sqrt (fast x z)) / 2) d = spatial x z := by
  have pos : 0 < fast x z := by linarith [(fast_law (x:=x) hz).1]
  rw [Optical.radar (Real.sqrt_pos.mpr pos) hd, Real.sq_sqrt hx.le, Real.sq_sqrt pos.le]
  rfl

theorem prepared_order {x z X Z : ℝ}
    (lx : 225 / 361 ≤ x) (lt : x < X) (ux : X < 1)
    (pz : 0 < z) (pZ : 0 < Z) (st : prepared x z) (st' : prepared X Z) :
    fast X Z < fast x z ∧ spatial x z < spatial X Z ∧
    1 / Real.sqrt (fast x z) < 1 / Real.sqrt (fast X Z) := by
  obtain ⟨pf,old⟩ := fast_law (x:=x) pz
  obtain ⟨pF,new⟩ := fast_law (x:=X) pZ
  have cmp := higher_slower lx lt ux pZ st st' pf pF old new
  have pos : 0 < fast X Z := by linarith
  refine ⟨cmp,?_,?_⟩
  · unfold spatial
    rw [div_lt_div_iff₀ (pos.trans cmp) pos]
    nlinarith [mul_pos (show 0 < X by linarith) (sub_pos.mpr cmp),
      mul_pos (sub_pos.mpr lt) pos]
  · exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr pos)
      (Real.sqrt_lt_sqrt pos.le cmp)

theorem smooth {A x : ℝ} (p : 0 < exterior A x) :
    DifferentiableAt ℝ (fun y => fast y (exterior A y)) x := by
  have nz : disc x (exterior A x) ≠ 0 := (discriminant p).ne'
  unfold fast
  have dd : DifferentiableAt ℝ (fun y => disc y (exterior A y)) x := by
    unfold disc exterior
    fun_prop
  have dh : DifferentiableAt ℝ (fun y => 1+y+exterior A y) x := by
    unfold exterior
    fun_prop
  exact (dh.add (dd.sqrt nz)).div_const 2

/-- The physical spatial factor strictly increases on every positive
occupied exterior interval, with no assumption on the speed slope. -/
theorem exterior_metric {A x : ℝ} (p : 0 < exterior A x) (px : 0 < x) (ux : x < 1) :
    0 < deriv (fun y => spatial y (exterior A y)) x ∧
    ∃ η : ℝ, η < 1 ∧
      HasDerivAt (fun d : ℝ => spatial (x * (1 - d) ^ 2) (exterior A (x * (1 - d) ^ 2)) /
        spatial x (exterior A x)) (2 * (η - 1)) 0 ∧
      (prepared x (exterior A x) → (η < 0 ↔ 0 < test x) ∧ (0 < η ↔ test x < 0)) := by
  let f := fun y => fast y (exterior A y)
  have df : HasDerivAt f (deriv f x) x := (smooth p).hasDerivAt
  have pos : ∀ᶠ y in 𝓝 x, 0 < exterior A y :=
    (show Continuous (exterior A) by unfold exterior; fun_prop).continuousAt.eventually
      (lt_mem_nhds p)
  have eq : ∀ᶠ y in 𝓝 x, shell y (exterior A y) (f y) = 0 :=
    pos.mono (fun _ h => (fast_law h).2)
  have hf : 1 < f x := (fast_law p).1
  have pf : 0 < f x := by linarith
  have dg := derivative df eq
  obtain ⟨_,hb,db⟩ := ruler_derivative ux.le px hf df eq
  refine ⟨?_, x*deriv f x / f x, ?_, ?_, ?_⟩
  · exact db.deriv.symm ▸ hb
  · rw [div_lt_one pf]
    exact sub_pos.mp (distance_sign ux.le px hf (by positivity : 0 ≤ 15*(x-1)^4)
      eq.self_of_nhds dg)
  · apply (metric pf df).congr_of_eventuallyEq
    filter_upwards with d
    change (x*(1-d)^2/f (x*(1-d)^2))/(x/f x) = _
    rw [div_div_div_comm, mul_div_cancel_left₀ _ px.ne']
    rw [div_eq_mul_inv _ (_/_), inv_div, ← mul_div_assoc]
  · intro prep
    have h := exterior_sign ux px hf eq.self_of_nhds prep dg
    constructor
    · rw [div_lt_iff₀ pf,zero_mul, ← neg_pos, ← mul_neg,
        mul_pos_iff_of_pos_left px,neg_pos,h.1]
    · rw [lt_div_iff₀ pf,zero_mul,mul_pos_iff_of_pos_left px,h.2]

/-- Even a massive metric shell of fixed local mass must approach the
same limiting cone. A second principal root cannot be hidden in the mass. -/
theorem massive_limit {x B V M : ℝ} {K E : ℕ → ℝ}
    (kin : Tendsto (fun n => 1 / K n) atTop (𝓝 0))
    (nz : ∀ n, K n ≠ 0)
    (ray : Tendsto (fun n => E n / K n) atTop (𝓝 V))
    (law : ∀ n, E n = x * (M + K n / B)) : V = x / B := by
  apply tendsto_nhds_unique ray
  have lim := (kin.const_mul (x*M)).add_const (x/B)
  rw [mul_zero,zero_add] at lim
  apply lim.congr'
  filter_upwards with n
  rw [mul_one_div, law, mul_add, add_div]
  congr 1
  rw [← mul_div_assoc, mul_comm x (K n), mul_div_assoc, mul_div_cancel_left₀ _ (nz n)]

/-- Weak static geodesic response with this clock and differentiable
spatial ruler. M is squared rest mass and K is the incident kinetic term. -/
theorem raySlope {B : ℝ → ℝ} {η K M : ℝ}
    (rate : HasDerivAt B (2 * (η - 1)) 0) (base : B 0 = 1) (hk : 0 < K) :
    HasDerivAt (fun d : ℝ => Rays.jacobi (K + M) M ((1 - d) ^ 2) (B d) / K)
      (2 * (η + M / K)) 0 := by
  have time : HasDerivAt (fun d : ℝ => (1-d)^2) (-2*1) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2 using 1
    norm_num
  convert Rays.metricSlope (M:=M) time rate (by norm_num) base hk using 1
  ring

theorem no_shared {x z M : ℝ} {K E : ℕ → ℝ} (px : 0 < x) (pz : 0 < z)
    (kin : Tendsto (fun n => 1 / K n) atTop (𝓝 0)) (nz : ∀ n, K n ≠ 0)
    (ray : Tendsto (fun n => E n / K n) atTop (𝓝 (spatial x z))) :
    ¬ ∀ n, E n = x * (M + K n / spatial x z) := by
  intro law
  have h := massive_limit kin nz ray law
  have pf := (fast_law (x:=x) pz).1
  rw [show x/spatial x z = fast x z by
    unfold spatial
    have pos : 0 < fast x z := by linarith
    field_simp [px.ne', pos.ne']] at h
  exact ((local_metric px pz).2.1.trans pf).ne h

end
end LeanMetric.Interval
