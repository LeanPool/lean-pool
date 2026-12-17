/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.C19OpticalMetric.OpticalBridge
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_LocalTensor_opticalMetric :
    ∀ {r p : ℝ}, r ≠ 0 → p ≠ 0 →
      LeanMetric.LocalTensor.OpticalResult r p (r ^ 2 / 361)
        (LeanMetric.Interval.spatial (r ^ 2 / 361) (p ^ 2 / 361))
        (LeanMetric.Interval.fast (r ^ 2 / 361) (p ^ 2 / 361)) :=
  _root_.LeanMetric.LocalTensor.opticalMetric

public theorem problem_LocalTensor_rotatingBackground :
    ∀ {r p : ℝ}, 0 ≤ LeanMetric.massA r p → 0 ≤ LeanMetric.massB r p →
      ∀ {t : ℕ → ℝ}, Filter.Tendsto t Filter.atTop (nhds 0) →
        ∀ {S : Type} [Fintype S] (G : LeanDirac.C19Lattice S),
          ∀ᶠ n in Filter.atTop, ∀ m : ℕ,
            let u := LeanMetric.orbit (LeanMetric.rotor (t n) (LeanMetric.massA r p))
              (fun _ => LeanMetric.rotor (t n) (LeanMetric.massB r p))
              (fun _ : S => r) (fun _ => p)
            u (m + 2) = LeanGauge.advance (t n) (LeanDirac.c19Bond G) (u m) (u (m + 1)) :=
  _root_.LeanMetric.LocalTensor.rotatingBackground

public theorem problem_LocalTensor_realized :
    ∀ {r p : ℝ}, r ≠ 0 → p ≠ 0 →
      0 ≤ LeanMetric.massA r p → 0 ≤ LeanMetric.massB r p →
      ∀ {a e T : ℕ → ℝ} {i j k : ℝ}, i ^ 2 + j ^ 2 + k ^ 2 = 1 →
        Filter.Tendsto a Filter.atTop (nhds 0) → Filter.Tendsto e Filter.atTop (nhds 0) →
        Filter.Tendsto T Filter.atTop (nhds 0) →
        (∀ n, 0 < a n ∧ 0 < e n ∧ 0 < T n) →
        ∀ {l b : ℝ}, LeanMetric.Interval.spatial (r ^ 2 / 361) (p ^ 2 / 361) < l →
          l < LeanMetric.Interval.fast (r ^ 2 / 361) (p ^ 2 / 361) →
          LeanMetric.Interval.fast (r ^ 2 / 361) (p ^ 2 / 361) < b →
          ∀ᶠ n in Filter.atTop, ∃ y : ℝ, l < y ^ 2 ∧ y ^ 2 < b ∧
            0 < LeanMetric.LocalTensor.pitch (a n) (e n) i j k ∧
            LeanMetric.LocalTensor.Rows r p (T n * e n)
              (LeanMetric.raw19 (a n) i j k /
                (12 * LeanMetric.LocalTensor.pitch (a n) (e n) i j k ^ 2)) (T n * y) :=
  _root_.LeanMetric.LocalTensor.realized

public theorem problem_LocalTensor_speedLimit :
    ∀ {a e T y : ℕ → ℝ} {i j k f : ℝ}, i ^ 2 + j ^ 2 + k ^ 2 = 1 →
      Filter.Tendsto a Filter.atTop (nhds 0) →
      (∀ᶠ n in Filter.atTop, a n ≠ 0 ∧ e n ≠ 0 ∧ T n ≠ 0) →
      Filter.Tendsto (fun n => y n ^ 2) Filter.atTop (nhds f) →
      Filter.Tendsto (fun n => ((T n * y n) / (T n * e n) /
        (a n / LeanMetric.LocalTensor.pitch (a n) (e n) i j k)) ^ 2)
        Filter.atTop (nhds f) :=
  _root_.LeanMetric.LocalTensor.speedLimit

public theorem problem_LocalTensor_vacuumLimit :
    ∀ {x z : ℕ → ℝ}, Filter.Tendsto x Filter.atTop (nhds 1) →
      Filter.Tendsto z Filter.atTop (nhds 0) → ∀ v : Fin 4 → ℝ,
        Filter.Tendsto (fun n => LeanMetric.LocalTensor.form
          (LeanMetric.LocalTensor.metric (x n) (LeanMetric.Interval.fast (x n) (z n)))
          (v 0) (v 1) (v 2) (v 3))
          Filter.atTop (nhds (-(v 0) ^ 2 + ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2))) :=
  _root_.LeanMetric.LocalTensor.vacuumLimit
