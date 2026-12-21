/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.Chaining
public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.RpowBasic
import Mathlib.Tactic

/-!
# KC-19a: the pointwise chain bound on a finite set

Interface of helper item KC-19a. Deterministic. Link suprema run over pairs of `N k ∪ N (k + 1)`
at distance `≤ 2 Δ / 2^k`; cross suprema over pairs of `N m` at distance `≤ 3 Δ / 2^m`.
-/

@[expose] public section

namespace PathLaws

open scoped ENNReal

/-- The increment ratio on a finite set is bounded by cross and link suprema
along dyadic chains (Krätschmer–Urusov, Theorem 1.1, chaining step). -/
theorem kc_metric_pointwise {Θ S : Type*} [MetricSpace Θ] [DecidableEq Θ] [MetricSpace S]
    (f : Θ → S)
    (J : Finset Θ) {Δ : ℝ} (hΔ : 0 < Δ) (hJ : ∀ u ∈ J, ∀ v ∈ J, dist u v ≤ Δ)
    (N : ℕ → Finset Θ) (φ : ℕ → Θ → Θ)
    (hφ : ∀ n, ∀ u ∈ J, φ n u ∈ N n ∧ dist u (φ n u) ≤ Δ / 2 ^ n)
    (hstat : ∀ u ∈ J, ∃ N₀, ∀ n ≥ N₀, φ n u = u) {ν p : ℝ} (hν : 0 < ν) (hp : 0 < p)
    {u v : Θ} (hu : u ∈ J) (hv : v ∈ J) (huv : u ≠ v) :
    ENNReal.ofReal (dist (f u) (f v) ^ ν / dist u v ^ p) ≤
      ∑' m, ENNReal.ofReal ((Δ / 2 ^ (m + 1)) ^ (-p)) *
        ((⨆ (s : ↥(N m)) (t : {t : ↥(N m) // edist s t ≤ ENNReal.ofReal (3 * (Δ / 2 ^ m))}),
            edist (f s) (f t)) +
          2 * ∑' k, ⨆ (s : ↥(N (m + k) ∪ N (m + k + 1)))
            (t : {t : ↥(N (m + k) ∪ N (m + k + 1)) //
              edist s t ≤ ENNReal.ofReal (2 * (Δ / 2 ^ (m + k)))}), edist (f s) (f t)) ^ ν :=
  by
  let W : ℕ → ℝ≥0∞ := fun n =>
    ⨆ (s : ↥(N n ∪ N (n + 1)))
      (t : {t : ↥(N n ∪ N (n + 1)) //
        edist s t ≤ ENNReal.ofReal (2 * (Δ / 2 ^ n))}), edist (f s) (f t)
  let V : ℕ → ℝ≥0∞ := fun n =>
    ⨆ (s : ↥(N n))
      (t : {t : ↥(N n) // edist s t ≤ ENNReal.ofReal (3 * (Δ / 2 ^ n))}),
      edist (f s) (f t)
  have hε (n : ℕ) : 0 < Δ / (2 : ℝ) ^ n := div_pos hΔ (pow_pos (by norm_num) n)
  have hstep (n : ℕ) : Δ / (2 : ℝ) ^ (n + 1) ≤ Δ / 2 ^ n := by
    rw [pow_succ]
    have hn := hε n
    rw [div_mul_eq_div_div]
    linarith
  have hlink (a : Θ) (ha : a ∈ J) (n : ℕ) :
      edist (f (φ (n + 1) a)) (f (φ n a)) ≤ W n := by
    have hdist : dist (φ (n + 1) a) (φ n a) ≤ 2 * (Δ / 2 ^ n) := by
      have ht := dist_triangle (φ (n + 1) a) a (φ n a)
      rw [dist_comm (φ (n + 1) a) a] at ht
      linarith [(hφ (n + 1) a ha).2, (hφ n a ha).2, hstep n]
    let s : ↥(N n ∪ N (n + 1)) :=
      ⟨φ (n + 1) a, Finset.mem_union_right _ (hφ (n + 1) a ha).1⟩
    let t : {t : ↥(N n ∪ N (n + 1)) //
        edist s t ≤ ENNReal.ofReal (2 * (Δ / 2 ^ n))} :=
      ⟨⟨φ n a, Finset.mem_union_left _ (hφ n a ha).1⟩, by
        change edist (φ (n + 1) a) (φ n a) ≤ _
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist⟩
    exact le_iSup₂_of_le s t le_rfl
  have huvpos : 0 < dist u v := dist_pos.mpr huv
  obtain ⟨m, hmlo, hmhi⟩ := exists_scale_of_pos_of_le huvpos (hJ u hu v hv)
  have hcross : edist (f (φ m u)) (f (φ m v)) ≤ V m := by
    have hdist : dist (φ m u) (φ m v) ≤ 3 * (Δ / 2 ^ m) := by
      have ht := dist_triangle (φ m u) u (φ m v)
      have ht' := dist_triangle u v (φ m v)
      rw [dist_comm (φ m u) u] at ht
      linarith [(hφ m u hu).2, (hφ m v hv).2]
    let s : ↥(N m) := ⟨φ m u, (hφ m u hu).1⟩
    let t : {t : ↥(N m) // edist s t ≤ ENNReal.ofReal (3 * (Δ / 2 ^ m))} :=
      ⟨⟨φ m v, (hφ m v hv).1⟩, by
        change edist (φ m u) (φ m v) ≤ _
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist⟩
    exact le_iSup₂_of_le s t le_rfl
  have hleft := edist_le_tsum_of_chain f φ u W (hlink u hu) (hstat u hu) m
  have hright := edist_le_tsum_of_chain f φ v W (hlink v hv) (hstat v hv) m
  have hbound : edist (f u) (f v) ≤ V m + 2 * ∑' k, W (m + k) := by
    calc
      _ ≤ edist (f u) (f (φ m u)) + edist (f (φ m u)) (f v) := edist_triangle _ _ _
      _ ≤ edist (f u) (f (φ m u)) +
          (edist (f (φ m u)) (f (φ m v)) + edist (f (φ m v)) (f v)) :=
        add_le_add_right (edist_triangle _ _ _) _
      _ ≤ (∑' k, W (m + k)) + (V m + ∑' k, W (m + k)) := by
        rw [edist_comm (f (φ m v)) (f v)]
        exact add_le_add hleft (add_le_add hcross hright)
      _ = _ := by rw [two_mul]; ac_rfl
  have hden : ENNReal.ofReal (Δ / 2 ^ (m + 1)) ^ p ≤ ENNReal.ofReal (dist u v) ^ p :=
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmlo.le) hp.le
  have hratio :
      ENNReal.ofReal (dist (f u) (f v) ^ ν / dist u v ^ p) ≤
        ENNReal.ofReal ((Δ / 2 ^ (m + 1)) ^ (-p)) *
          (V m + 2 * ∑' k, W (m + k)) ^ ν := by
    rw [ofReal_rpow_div_rpow dist_nonneg huvpos hν.le, ← edist_dist]
    have h := ENNReal.div_le_div (ENNReal.rpow_le_rpow hbound hν.le) hden
    convert h using 1
    rw [ENNReal.ofReal_rpow_of_pos (hε (m + 1)),
      ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (hε (m + 1)) p),
      ← Real.rpow_neg (hε (m + 1)).le]
  change _ ≤ ∑' n, ENNReal.ofReal ((Δ / 2 ^ (n + 1)) ^ (-p)) *
    (V n + 2 * ∑' k, W (n + k)) ^ ν
  exact hratio.trans (ENNReal.le_tsum (f := fun n : ℕ =>
    ENNReal.ofReal ((Δ / 2 ^ (n + 1)) ^ (-p)) *
      (V n + 2 * ∑' k, W (n + k)) ^ ν) m)

end PathLaws

end
