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
public import LeanPool.LatticeDiracDerivation.Metric.Joint
public import LeanPool.LatticeDiracDerivation.Metric.Radar

/-! # Persistence of outer roots under refinement -/

@[expose] public section
namespace LeanMetric.Optical
open Filter Topology
noncomputable section

/- T is the time step times √L. The inverse spatial frequency e=1/√L
and T both go to zero. This is distinct from the near-rest scaling. -/
theorem rotor_scale (T e A : ℝ) (he : 0 ≤ e) :
    rotor (T * e) A = rotor T (e ^ 2 * A) := by
  have v : A*(1-(T*e)^2*A/4)*e^2 = e^2*A*(1-T^2*(e^2*A)/4) := by ring
  apply Complex.ext
  · simp only [rotor]; ring
  · simp only [rotor]
    rw [← v, Real.sqrt_mul' _ (sq_nonneg e), Real.sqrt_sq he]
    ring

/-- Rescaled rotating determinant at temporal scale `T` and relative step size `e`. -/
def response (A B r p T e y : ℝ) :=
  jointChar T 1 (e ^ 2 * A) (e ^ 2 * B) r p y

theorem scaled_det (A B r p T e y : ℝ) (he : 0 ≤ e) :
    det (rotor (T * e) A) (rotor (T * e) B) r p (T ^ 2) (T * y) =
      T ^ 4 * response A B r p T e y := by
  rw [rotor_scale T e A he, rotor_scale T e B he]
  simpa [response,show T^4=(T^2)^2 by ring] using
    joint_exact T 1 (e^2*A) (e^2*B) r p y

theorem principal (A B r p y : ℝ) :
    response A B r p 0 0 y = poly r p (y ^ 2) := by
  simp [response,jointChar,rowZoom,centered,poly,m11,m22,mix]
  ring

theorem scaled_limit {T e y : ℕ → ℝ} {Y : ℝ} (A B r p : ℝ)
    (ht : Tendsto T atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 Y)) :
    Tendsto (fun n => response A B r p (T n) (e n) (y n)) atTop
      (𝓝 (poly r p (Y ^ 2))) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => response A B r p z.1 z.2.1 z.2.2) := by
    unfold response jointChar rowZoom centered
    fun_prop
  rw [← principal A B]
  have pair : Tendsto (fun n => (T n,e n,y n)) atTop (𝓝 ((0:ℝ),(0:ℝ),Y)) :=
    ht.prodMk_nhds (he.prodMk_nhds hy)
  simpa only [Function.comp_def] using (hc.tendsto (0,0,Y)).comp pair

theorem cone {T e y : ℕ → ℝ} {Y : ℝ} (A B r p : ℝ)
    (ht : Tendsto T atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 Y)) (nz : ∀ n, T n ≠ 0 ∧ 0 < e n)
    (shell : ∀ n, det (rotor (T n * e n) A) (rotor (T n * e n) B) r p
      ((T n) ^ 2) (T n * y n) = 0) :
    poly r p (Y ^ 2) = 0 := by
  apply tendsto_nhds_unique (scaled_limit A B r p ht he hy)
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have q := shell n
  rw [scaled_det A B r p _ _ _ (nz n).2.le] at q
  exact ((mul_eq_zero.mp q).resolve_left (pow_ne_zero _ (nz n).1)).symm

private theorem bracket_modes {T e : ℕ → ℝ} {r p a b : ℝ} (A B : ℝ)
    (ht : Tendsto T atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (pos : ∀ n, 0 < e n) (pa : 0 < a) (hab : a < b)
    (opposite : (0 : ℝ) ∈ Set.uIoo (poly r p a) (poly r p b)) :
    ∀ᶠ n in atTop, ∃ y : ℝ, a < y ^ 2 ∧ y ^ 2 < b ∧
      det (rotor (T n * e n) A) (rotor (T n * e n) B) r p ((T n) ^ 2) (T n * y) = 0 := by
  have pb := pa.trans hab
  have lower := scaled_limit A B r p ht he (tendsto_const_nhds (x := Real.sqrt a))
  have upper := scaled_limit A B r p ht he (tendsto_const_nhds (x := Real.sqrt b))
  rw [Real.sq_sqrt pa.le] at lower
  rw [Real.sq_sqrt pb.le] at upper
  have signs : ∀ᶠ n in atTop, (0 : ℝ) ∈
      Set.uIoo (response A B r p (T n) (e n) (Real.sqrt a))
        (response A B r p (T n) (e n) (Real.sqrt b)) := by
    exact ((lower.min upper).eventually (gt_mem_nhds opposite.1)).and
      ((lower.max upper).eventually (lt_mem_nhds opposite.2))
  filter_upwards [signs] with n hn
  have h : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab.le
  have cont : Continuous (response A B r p (T n) (e n)) := by
    unfold response jointChar rowZoom centered
    fun_prop
  have zero : (0 : ℝ) ∈ response A B r p (T n) (e n) '' Set.Ioo (Real.sqrt a) (Real.sqrt b) := by
    simp only [Set.uIoo_eq_union, Set.mem_union] at hn
    exact hn.elim (fun forward => intermediate_value_Ioo h cont.continuousOn forward)
      (fun backward => intermediate_value_Ioo' h cont.continuousOn backward)
  obtain ⟨y, ⟨lo, hi⟩, eq⟩ := zero
  have hy := (Real.sqrt_nonneg a).trans lo.le
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [← Real.sq_sqrt pa.le]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg a) hy).2 lo
  · rw [← Real.sq_sqrt pb.le]
    exact (sq_lt_sq₀ hy (Real.sqrt_nonneg b)).2 hi
  · rw [scaled_det A B r p _ _ _ (pos n).le, eq, mul_zero]

/-- A real mode of the actual homogeneous determinant exists inside
each strict bracket around the outer root for sufficiently refined data. -/
theorem outer_modes {T e : ℕ → ℝ} {r p l f a b : ℝ} (A B : ℝ)
    (ht : Tendsto T atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (pos : ∀ n, 0 < e n)
    (fac : ∀ t, poly r p t = (t - l) * (t - f))
    (la : l < a) (pa : 0 < a) (af : a < f) (fb : f < b) :
    ∀ᶠ n in atTop, ∃ y : ℝ, a < y ^ 2 ∧ y ^ 2 < b ∧
      det (rotor (T n * e n) A) (rotor (T n * e n) B) r p ((T n) ^ 2) (T n * y) = 0 := by
  apply bracket_modes A B ht he pos pa (af.trans fb)
  rw [fac a, fac b]
  exact Set.mem_uIoo_of_lt (mul_neg_of_pos_of_neg (sub_pos.mpr la) (sub_neg.mpr af))
    (mul_pos (sub_pos.mpr (la.trans (af.trans fb))) (sub_pos.mpr fb))

/-- A real mode of the actual homogeneous determinant exists inside
each strict bracket around the inner root for sufficiently refined data. -/
theorem inner_modes {T e : ℕ → ℝ} {r p l f a b : ℝ} (A B : ℝ)
    (ht : Tendsto T atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (pos : ∀ n, 0 < e n)
    (fac : ∀ t, poly r p t = (t - l) * (t - f))
    (pa : 0 < a) (al : a < l) (lb : l < b) (bf : b < f) :
    ∀ᶠ n in atTop, ∃ y : ℝ, a < y ^ 2 ∧ y ^ 2 < b ∧
      det (rotor (T n * e n) A) (rotor (T n * e n) B) r p ((T n) ^ 2) (T n * y) = 0 := by
  apply bracket_modes A B ht he pos pa (al.trans lb)
  rw [fac a, fac b]
  exact Set.mem_uIoo_of_gt (mul_neg_of_pos_of_neg (sub_pos.mpr lb) (sub_neg.mpr bf))
    (mul_pos_of_neg_of_neg (sub_neg.mpr al) (sub_neg.mpr (al.trans (lb.trans bf))))

/-- Normalize the local clock and the fastest squared coordinate
characteristic by the same reference. The complementary root gives
the squared local length per coordinate displacement. -/
theorem ruler {l f L F r R : ℝ} (hR : 0 < R)
    (here : l * f = clock r ^ 2) (base : L * F = clock R ^ 2) :
    (r / R) ^ 2 = (l / L) * (f / F) := by
  rw [div_mul_div_comm,here,base]
  unfold clock
  field_simp

/-- The local radar length is half the round-trip proper time in
units with reference signal speed one. The slice must be locally uniform. -/
theorem radar {N v d : ℝ} (hv : 0 < v) (hd : 0 < d) :
    rangeRatio (N * (2 * d / v) / 2) d = N ^ 2 / v ^ 2 := by
  unfold rangeRatio
  field_simp

/-- A unique positive isotropic ruler follows given the clock and
the specified local signal cone. -/
theorem unique {N v B l f L F : ℝ} (hv : 0 < v)
    (prod : N ^ 2 = (l / L) * (f / F)) (speed : v ^ 2 = f / F) :
    (-N ^ 2 + B * v ^ 2 = 0) ↔ B = l / L := by
  rw [← speed] at prod
  rw [prod]
  constructor
  · intro h
    apply mul_right_cancel₀ (sq_pos_of_pos hv).ne'
    linarith
  · intro h; rw [h]; ring

end
end LeanMetric.Optical
