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
public import LeanPool.LatticeDiracDerivation.Metric.OpticalMetric
public import LeanPool.LatticeDiracDerivation.Metric.History
public import LeanPool.LatticeDiracDerivation.Metric.Branches

/-! # Admissible rotating modes and the limit of squared phase speed -/

@[expose] public section
namespace LeanMetric.LocalTensor
open LeanDirac LeanGauge Filter Topology LeanMetric.Interval
noncomputable section

/-- The raw C19 symbol is bounded. Refinement uses the symbol divided by
twelve times the squared mesh, in units with vacuum speed one. -/
def pitch (a e i j k : ℝ) := a * e * Real.sqrt (zoom19 a i j k / 12)

theorem normalizedZoomLimit {a : ℕ → ℝ} {i j k : ℝ}
    (dir : i ^ 2 + j ^ 2 + k ^ 2 = 1) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => zoom19 (a n) i j k) atTop (𝓝 12) := by
  simpa only [dir, mul_one] using (spatial_refinement ha i j k).2

theorem meshLaw {a e i j k : ℝ} (ha : 0 < a) (he : 0 < e)
    (hz : 0 < zoom19 a i j k) :
    0 < pitch a e i j k ∧ raw19 a i j k / (12 * pitch a e i j k ^ 2) = 1 / e ^ 2 := by
  unfold pitch
  constructor
  · positivity
  rw [raw_zoom,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem meshLimit {a e : ℕ → ℝ} {i j k : ℝ} (dir : i ^ 2 + j ^ 2 + k ^ 2 = 1)
    (ha : Tendsto a atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (pos : ∀ n, 0 < a n ∧ 0 < e n) :
    Tendsto (fun n => pitch (a n) (e n) i j k) atTop (𝓝 0) ∧
    Tendsto (fun n => pitch (a n) (e n) i j k / (a n * e n)) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, 0 < pitch (a n) (e n) i j k ∧
      raw19 (a n) i j k / (12 * pitch (a n) (e n) i j k ^ 2) = 1 / (e n) ^ 2 := by
  have z := normalizedZoomLimit dir ha
  have u := (z.div_const 12).sqrt
  rw [show Real.sqrt ((12:ℝ)/12) = 1 by norm_num] at u
  refine ⟨by simpa only [pitch,zero_mul] using (ha.mul he).mul u,?_,?_⟩
  · apply u.congr'
    filter_upwards with n
    obtain ⟨p,q⟩ := pos n
    unfold pitch
    field_simp
  filter_upwards [z.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 12))] with n h
  exact meshLaw (pos n).1 (pos n).2 h

/-- Nonnegativity condition for the rotor radicand at time step `h` and load `A`. -/
def admissible (h A : ℝ) := 0 ≤ A * (1 - h ^ 2 * A / 4)

private theorem smallStep {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    {A : ℝ} (ha : 0 ≤ A) : ∀ᶠ n in atTop, admissible (t n) A := by
  have u := ((ht.pow 2).mul_const A).div_const 4
  norm_num at u
  filter_upwards [u.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact mul_nonneg ha (sub_nonneg.mpr hn.le)

/-- Nonzero amplitudes of both fields, on the actual load-dependent carriers. -/
def Rows (r p h L w : ℝ) :=
  let a := rotor h (massA r p)
  let b := rotor h (massB r p)
  unit a ∧ unit b ∧ ∃ U V : ℂ, U ≠ 0 ∧ V ≠ 0 ∧ CoupledRows a b U V r p w h L

/-- The background is an actual uniform orbit for sufficiently small steps. -/
theorem rotatingBackground {r p : ℝ} (ha : 0 ≤ massA r p) (hb : 0 ≤ massB r p)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {S : Type} [Fintype S] (G : C19Lattice S) :
    ∀ᶠ n in atTop, ∀ m : ℕ,
      let q := orbit (rotor (t n) (massA r p)) (fun _ => rotor (t n) (massB r p))
        (fun _ : S => r) (fun _ => p)
      q (m + 2) = advance (t n) (c19Bond G) (q m) (q (m + 1)) := by
  filter_upwards [smallStep ht ha,smallStep ht hb] with n u v
  exact uniform_orbit G r p (t n) u v

/-- Nonzero amplitudes alone do not guarantee a rotating background. -/
theorem badLoad : massA 1 1 < 0 := by
  norm_num [massA,loadR,radial]

theorem goodLoad : 0 < massA 19 1 ∧ 0 < massB 19 1 := by
  norm_num [massA,massB,loadR,loadP,radial,Complex.normSq_apply]

theorem realized {r p : ℝ} (hr : r ≠ 0) (hp : p ≠ 0)
    (ha : 0 ≤ massA r p) (hb : 0 ≤ massB r p)
    {a e T : ℕ → ℝ} {i j k : ℝ} (dir : i ^ 2 + j ^ 2 + k ^ 2 = 1)
    (ha' : Tendsto a atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (ht : Tendsto T atTop (𝓝 0)) (pos : ∀ n, 0 < a n ∧ 0 < e n ∧ 0 < T n)
    {l b : ℝ} (ll : spatial (r ^ 2 / 361) (p ^ 2 / 361) < l)
    (lf : l < fast (r ^ 2 / 361) (p ^ 2 / 361)) (fb : fast (r ^ 2 / 361) (p ^ 2 / 361) < b) :
    ∀ᶠ n in atTop, ∃ y : ℝ, l < y ^ 2 ∧ y ^ 2 < b ∧ 0 < pitch (a n) (e n) i j k ∧
      Rows r p (T n * e n) (raw19 (a n) i j k / (12 * pitch (a n) (e n) i j k ^ 2)) (T n * y) := by
  have m := (opticalMetric hr hp).modes (massA r p) (massB r p) l b T e ht he
    (fun n => (pos n).2.1) ll lf fb
  have mesh := (meshLimit dir ha' he (fun n => ⟨(pos n).1,(pos n).2.1⟩)).2.2
  have h : Tendsto (fun n => T n*e n) atTop (𝓝 0) := by simpa using ht.mul he
  filter_upwards [m,mesh,smallStep h ha,smallStep h hb] with n q d u v
  obtain ⟨y,left,right,eq⟩ := q
  refine ⟨y,left,right,d.1,?_⟩
  rw [d.2]
  obtain ⟨_,en,tn⟩ := pos n
  have id : (T n*e n)^2*(1/(e n)^2) = (T n)^2 := by field_simp
  rw [← id] at eq
  obtain ⟨ra,ca⟩ := rotor_laws _ _ u
  obtain ⟨rb,cb⟩ := rotor_laws _ _ v
  refine ⟨ra,rb,amplitudes _ _ _ _ _ _ _ ca cb ?_ eq⟩
  rw [id]
  unfold mix
  exact mul_ne_zero (by positivity) (div_ne_zero (mul_ne_zero hp hr) (by norm_num))

/-- Connection to squared coordinate phase speed. Time step = T e,
temporal phase = T y, spatial phase per mesh = a along the unit direction. -/
theorem speedLimit {a e T y : ℕ → ℝ} {i j k f : ℝ} (dir : i ^ 2 + j ^ 2 + k ^ 2 = 1)
    (ha : Tendsto a atTop (𝓝 0)) (nonzero : ∀ᶠ n in atTop, a n ≠ 0 ∧ e n ≠ 0 ∧ T n ≠ 0)
    (hy : Tendsto (fun n => y n ^ 2) atTop (𝓝 f)) :
    Tendsto (fun n => ((T n * y n) / (T n * e n) /
      (a n / pitch (a n) (e n) i j k)) ^ 2) atTop (𝓝 f) := by
  have zoom := ((normalizedZoomLimit dir ha).div_const 12).sqrt
  rw [show Real.sqrt ((12 : ℝ) / 12) = 1 by norm_num] at zoom
  have speed := hy.mul (zoom.pow 2)
  rw [one_pow, mul_one] at speed
  apply speed.congr'
  filter_upwards [nonzero] with n ⟨mesh, scale, step⟩
  rw [← mul_pow, div_div_eq_mul_div]
  unfold pitch
  congr 1
  field_simp

alias speedLimitEventually := speedLimit

end
end LeanMetric.LocalTensor
