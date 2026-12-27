/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.Sampling

/-! # Sampling a smooth periodic wave on the actual C19 sites -/

@[expose] public section

namespace YoungInterference.PeriodicSampling

noncomputable section
open Native Amplitude Refinement Sampling C19Core.CoarseGraining Stage1Native.SharedAction

/-- Cartesian position or displacement in three real coordinates. -/
abbrev Point := Fin 3 → ℝ

/-- Physical coordinate of a periodic site at the specified box size. -/
def position {N : ℕ} (L : ℝ) (x : Torus N) : Point :=
  fun j => (L / N) * (x j).val

/-- Real displacement vector of a native C19 step. -/
def direction (v : LeanDirac.C19Neighbor) : Point := fun j => LeanDirac.c19Coord j v

/-- A line through the given point along the selected displacement. -/
def line (x v : Point) (s : ℝ) : Point := fun j => x j + s * v j

@[simp] theorem line_zero (x v : Point) : line x v 0 = x := by
  funext j
  simp [line]

/-- Integer lifts of a periodic site give the same wave value. -/
def Periodic (L : ℝ) (u : ℝ → Point → ℝ) : Prop :=
  ∀ t x (k : Fin 3 → ℤ), u t (fun j => x j + L * (k j : ℝ)) = u t x


theorem along_displacement {N : ℕ} [NeZero N] (L : ℝ) (u : ℝ → Point → ℝ)
    (hP : Periodic L u) (t : ℝ) (x : Torus N) (d : CubicSite) :
    u t (line (position L x) (fun j => (d j : ℝ)) (L / N)) =
      u t (position L (x + wrap (N := N) d)) := by
  have he (j : Fin 3) :
      (((x + wrap (N := N) d) j).val : ℤ) ≡ ((x j).val : ℤ) + d j [ZMOD (N : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ N).mp
    simp [wrap]
  have hd (j : Fin 3) : ∃ k : ℤ,
      ((x j).val : ℤ) + d j - (((x + wrap (N := N) d) j).val : ℤ) = N * k :=
    Int.modEq_iff_dvd.mp (he j)
  choose k hk using hd
  have hp : line (position L x) (fun j => (d j : ℝ)) (L / N) =
      fun j => position L (x + wrap (N := N) d) j + L * (k j : ℝ) := by
    funext j
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hj : ((x j).val : ℝ) + (d j : ℝ) -
      (((x + wrap (N := N) d) j).val : ℝ) = (N : ℝ) * (k j : ℝ) := by exact_mod_cast hk j
    unfold line position
    calc
      _ = (L / N) * (((x j).val : ℝ) + (d j : ℝ)) := by ring
      _ = _ := by
        rw [show ((x j).val : ℝ) + (d j : ℝ) =
            (((x + wrap (N := N) d) j).val : ℝ) + (N : ℝ) * (k j : ℝ) by linarith]
        field_simp
  rw [hp, hP t]

theorem along_shift {N : ℕ} [NeZero N] (L : ℝ) (u : ℝ → Point → ℝ)
    (hP : Periodic L u) (t : ℝ) (x : Torus N) (v : LeanDirac.C19Neighbor) :
    u t (line (position L x) (direction v) (L / N)) =
      u t (position L (shift x v)) := by
  have hc (j : Fin 3) : LeanDirac.c19Coord j v = Stage1Native.c19Coord j v := by
    fin_cases j <;> fin_cases v <;> rfl
  have hh : shift x v = x + wrap (fun j => LeanDirac.c19Coord j v) := by
    funext j
    simp [shift, wrap, hc]
  rw [hh]
  exact along_displacement L u hP t x (fun j => LeanDirac.c19Coord j v)

/-- Bounds are for directional curves of one physical reference wave. The
curvature data must be the derivatives of those curves, not independently
chosen source or phase data. -/
structure Reference (L T Mx Mt : ℝ) where
  /-- One continuous physical wave supplying the samples at every refinement. -/
  field : ℝ → Point → ℝ
  /-- The spatial second derivatives associated with the reference wave. -/
  hessian : ℝ → Point → Hessian
  periodic : Periodic L field
  spatialSmooth : ∀ t ∈ Set.Icc 0 T, ∀ x v, ContDiff ℝ 4 (fun s => field t (line x (direction v) s))
  spatialCurvature : ∀ t ∈ Set.Icc 0 T, ∀ x v, iteratedDeriv 2 (fun s => field t (line x
    (direction v) s)) 0 =
    directionalCurvature (hessian t x) v
  spatialFourth : ∀ t ∈ Set.Icc 0 T, ∀ x v a, |iteratedDeriv 4 (fun s => field t (line x
    (direction v) s)) a| ≤ Mx
  temporalSmooth : ∀ t x, ContDiff ℝ 4 (fun s => field (t + s) x)
  temporalCurvature : ∀ t ∈ Set.Icc 0 T, ∀ x, iteratedDeriv 2 (fun s => field (t + s) x) 0 = 12
    * trace (hessian t x)
  temporalFourth : ∀ t x a, t + a ∈ Set.Icc 0 T → |iteratedDeriv 4 (fun s => field (t
    + s) x) a| ≤ Mt

theorem line_add (x v z : Point) (a : ℝ) : line x v a + z = line (x + z) v a := by
  funext i
  simp only [line, Pi.add_apply]
  ring

/-- Moving the coordinate origin to the detector leaves the same reference
wave and its error constants in every mesh. -/
def Reference.translate {L T Mx Mt : ℝ} (U : Reference L T Mx Mt) (z : Point) :
    Reference L T Mx Mt where
  field := fun t x => U.field t (x + z)
  hessian := fun t x => U.hessian t (x + z)
  periodic := by
    intro t x k
    have ht : (fun j => x j + L * (k j : ℝ)) + z = fun j => (x + z) j + L * (k j : ℝ) := by
      funext j
      simp only [Pi.add_apply]
      ring
    change U.field t ((fun j => x j + L * (k j : ℝ)) + z) = U.field t (x + z)
    rw [ht, U.periodic]
  spatialSmooth := by
    intro t ht x v
    simp only [line_add]
    exact U.spatialSmooth t ht (x + z) v
  spatialCurvature := by
    intro t ht x v
    simp only [line_add]
    exact U.spatialCurvature t ht (x + z) v
  spatialFourth := by
    intro t ht x v a
    simp only [line_add]
    exact U.spatialFourth t ht (x + z) v a
  temporalSmooth := fun t x => U.temporalSmooth t (x + z)
  temporalCurvature := fun t ht x => U.temporalCurvature t ht (x + z)
  temporalFourth := fun t x a ha => U.temporalFourth t (x + z) a ha

private theorem derivative_pair {f g : ℝ → ℝ} {a : ℝ} (n : ℕ) (b : ℝ)
    (hf : ContDiffAt ℝ n f a) (hg : ContDiffAt ℝ n g a) :
    iteratedDeriv n (fun s => f s + b * g s) a =
      iteratedDeriv n f a + b * iteratedDeriv n g a := by
  rw [iteratedDeriv_fun_add hf (contDiffAt_const.mul hg), iteratedDeriv_const_mul_field]

/-- Superpose two references and add their absolute weighted error bounds. -/
def Reference.pair {L T Mx Mt Nx Nt : ℝ} (U : Reference L T Mx Mt) (V : Reference L T Nx Nt)
    (b : ℝ) : Reference L T (Mx + |b| * Nx) (Mt + |b| * Nt) where
  field := fun t x => U.field t x + b * V.field t x
  hessian := fun t x i j => U.hessian t x i j + b * V.hessian t x i j
  periodic := by
    intro t x k
    dsimp only
    rw [U.periodic, V.periodic]
  spatialSmooth := fun t ht x v =>
    (U.spatialSmooth t ht x v).add (contDiff_const.mul (V.spatialSmooth t ht x v))
  spatialCurvature := by
    intro t ht x v
    rw [derivative_pair 2 b
      ((U.spatialSmooth t ht x v).contDiffAt.of_le (by decide))
      ((V.spatialSmooth t ht x v).contDiffAt.of_le (by decide)),
      U.spatialCurvature t ht x v, V.spatialCurvature t ht x v]
    simp [directionalCurvature, Fin.sum_univ_succ]
    ring
  spatialFourth := by
    intro t ht x v a
    rw [derivative_pair 4 b (U.spatialSmooth t ht x v).contDiffAt
      (V.spatialSmooth t ht x v).contDiffAt]
    exact (abs_add_le _ _).trans
      (add_le_add (U.spatialFourth t ht x v a)
        (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (V.spatialFourth t ht x v a) (abs_nonneg _)))
  temporalSmooth := fun t x =>
    (U.temporalSmooth t x).add (contDiff_const.mul (V.temporalSmooth t x))
  temporalCurvature := by
    intro t ht x
    rw [derivative_pair 2 b
      ((U.temporalSmooth t x).contDiffAt.of_le (by decide))
      ((V.temporalSmooth t x).contDiffAt.of_le (by decide)),
      U.temporalCurvature t ht x, V.temporalCurvature t ht x]
    simp [trace, Fin.sum_univ_succ]
    ring
  temporalFourth := by
    intro t x a ha
    rw [derivative_pair 4 b (U.temporalSmooth t x).contDiffAt (V.temporalSmooth t x).contDiffAt]
    exact (abs_add_le _ _).trans
      (add_le_add (U.temporalFourth t x a ha)
        (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (V.temporalFourth t x a ha) (abs_nonneg _)))

/-- Sample the reference at one native layer and periodic site. -/
def sample {N : ℕ} (h L : ℝ) (F : ℝ → Point → ℝ) (n : ℕ) (x : Torus N) : ℝ :=
  F ((n : ℝ) * (h * (L / N))) (position L x)

private theorem reverse_direction (v : LeanDirac.C19Neighbor) (j : Fin 3) :
    direction (LeanDirac.c19Reverse v) j = -direction v j := by
  unfold direction
  rw [LeanDirac.c19_reverse_coord, Int.cast_neg]

theorem sample_bound {N : ℕ} [NeZero N] (h L T Mx Mt : ℝ) (hx : 0 ≤ Mx) (ht : 0 ≤ Mt)
    (u : Reference L T Mx Mt) (n : ℕ) (x : Torus N)
    (hstep : 0 ≤ h * (L / N)) (hflight : ((n + 2 : ℕ) : ℝ) * (h * (L / N)) ≤ T) :
    |positionResidual h (sample h L u.field) n x| ≤
      ((Mt / 12) * h ^ 4 + 2 * h ^ 2 * Mx) * (L / N) ^ 4 := by
  let H := fun (j : ℕ) (y : Torus N) => u.hessian (((j + 1 : ℕ) : ℝ) * (h * (L / N))) (position L y)
  let t := ((n + 1 : ℕ) : ℝ) * (h * (L / N))
  have htime {a : ℝ} (ha : a ∈ Set.Icc (-(h * (L / N))) (h * (L / N))) :
      t + a ∈ Set.Icc 0 T := by
    have hlo := mul_nonneg (show (0 : ℝ) ≤ n by positivity) hstep
    constructor
    · dsimp [t]
      push_cast
      linarith [ha.1]
    · have hh := ha.2
      push_cast at hflight
      dsimp [t]
      push_cast
      linarith
  have hmid : t ∈ Set.Icc 0 T := by simpa using htime (a := 0) ⟨by linarith, hstep⟩
  apply sampled_residual h (L / N) Mx Mt hx ht (sample h L u.field) H n _ _ x
  · intro y d
    refine ⟨(fun s => u.field t (line (position L y) (direction d) s)),
      u.spatialSmooth t hmid (position L y) d, ?_, ?_, ?_, u.spatialCurvature t hmid
        (position L y) d,
      (fun a _ => u.spatialFourth t hmid (position L y) d a)⟩
    · change u.field t (line (position L y) (direction d) (-(L / N))) =
        u.field t (position L (shift y (LeanDirac.c19Reverse d)))
      rw [← along_shift L u.field u.periodic]
      congr 1
      funext i
      simp only [line, reverse_direction]
      ring
    · simp [sample, t]
    · exact along_shift L u.field u.periodic t y d
  · intro y
    refine ⟨(fun s => u.field (t + s) (position L y)), u.temporalSmooth _ _, ?_, ?_, ?_,
      u.temporalCurvature t hmid (position L y), ?_⟩
    · unfold sample
      congr 1
      dsimp [t]
      push_cast
      ring
    · simp [sample, t]
    · unfold sample
      congr 1
      dsimp [t]
      push_cast
      ring
    · intro a ha
      exact u.temporalFourth t (position L y) a
        (htime (by simpa [Set.uIcc_of_le (by linarith : -(h * (L / N)) ≤ h * (L / N))] using ha))


/-- Two physically translated reference profiles sample to the same two
native launch layers used by the single, equal-sign and reversed controls. -/
theorem translated_launch_samples {N : ℕ} [NeZero N] (h L sign : ℝ)
    (u : ℝ → Point → ℝ) (hu : Periodic L u) (d : CubicSite) (n : ℕ) :
    transverse (sample (N := N) h L (fun t y =>
      u t y + sign * u t (line y (fun k => (d k : ℝ)) (-(L / N)))) n) =
      pair (wrap (N := N) d) sign (transverse (sample (N := N) h L u n)) := by
  funext x j
  have hdis : u ((n : ℝ) * (h * (L / N))) (line (position L x) (fun k => (d k : ℝ)) (-(L / N))) =
      u ((n : ℝ) * (h * (L / N))) (position L (x - wrap (N := N) d)) := by
    have he := along_displacement L u hu ((n : ℝ) * (h * (L / N))) x (-d)
    have h₁ : line (position L x) (fun k => (d k : ℝ)) (-(L / N)) =
        line (position L x) (fun k => ((-d) k : ℝ)) (L / N) := by
      funext k
      simp [line, Pi.neg_apply, Int.cast_neg]
    have h₂ : x + wrap (N := N) (-d) = x - wrap (N := N) d := by
      funext k
      simp [wrap, Pi.neg_apply, sub_eq_add_neg]
    simpa only [← h₁, h₂] using he
  by_cases hj : j = 1
  · simp [transverse, pair, sample, hj, hdis]
  · simp [transverse, pair, hj]


theorem round_down_error (ε x : ℝ) (hε : 0 < ε) :
    let site := ⌊x / ε⌋
    0 ≤ x - ε * (site : ℝ) ∧ x - ε * (site : ℝ) < ε := by
  dsimp only
  have hlo := Int.floor_le (x / ε)
  have hhi := Int.lt_floor_add_one (x / ε)
  constructor
  · have he := (le_div_iff₀ hε).mp hlo
    linarith
  · have he := (div_lt_iff₀ hε).mp hhi
    linarith

end
end YoungInterference.PeriodicSampling
