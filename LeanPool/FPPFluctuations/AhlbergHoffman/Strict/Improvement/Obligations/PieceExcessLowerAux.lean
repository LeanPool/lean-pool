/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarksOnPathAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowInBoxAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PortionExcessGeAux
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Deterministic geometry and norm gaps for coarse pieces -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.PieceExcessLowerAux

variable {μ : PlaneNorm} {f : FlatFace μ}

theorem normalized_abDist (g : RoadGeometry f) (n : ℕ+) (u v : ℤ × ℤ) :
    ‖abCoord g ((1 / (n : ℝ)) • (toPlane v - toPlane u))‖ = abDist g n u v := by
  congr 1
  ext k
  simp only [smul_sub, MarksOnPathAux.abCoord_sub, abPos, Pi.sub_apply]

theorem inWindow_of_dist (g : RoadGeometry f) (n : ℕ+) (CK : ℕ) (u v : ℤ × ℤ)
    (h : abDist g n u v ≤ (CK : ℝ)) : inWindow g n CK (cellOf g n u) v := by
  intro k
  have hc := cellOf_spec g n u k
  have hd : |abPos g n v k - abPos g n u k| ≤ (CK : ℝ) := by
    exact (show ‖(abPos g n v - abPos g n u) k‖ ≤ _ from
      norm_le_pi_norm (abPos g n v - abPos g n u) k).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  constructor <;> linarith

theorem continuous_abCoord (g : RoadGeometry f) : Continuous (abCoord g) := by
  apply continuous_pi
  intro k
  fin_cases k <;>
    exact ((continuous_apply _ |>.comp g.frame.continuous).sub
      ((continuous_apply _ |>.comp g.frame.continuous).const_mul (g.s : ℝ))).div_const _

theorem norm_le_of_abCoord (g : RoadGeometry f) (z : Plane) {r : ℝ}
    (hr : ‖abCoord g z‖ ≤ r) : ‖z‖ ≤ ‖g.frame.symm.toContinuousLinearMap‖ * (2 * r) := by
  calc
    ‖z‖ = ‖g.frame.symm (g.frame z)‖ := by rw [g.frame.symm_apply_apply]
    _ ≤ ‖g.frame.symm.toContinuousLinearMap‖ * ‖g.frame z‖ :=
      g.frame.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (frame_norm_le_of_abCoord g z hr) (norm_nonneg _)

/-- Undo normalization in microscopic coordinates. -/
theorem unscale (n : ℕ+) (z : Plane) : (n : ℝ) • ((1 / (n : ℝ)) • z) = z := by
  rw [smul_smul, mul_one_div_cancel (show (n : ℝ) ≠ 0 by positivity), one_smul]

theorem norm_unscale (n : ℕ+) (z : Plane) :
    μ.val z = (n : ℝ) * μ.val ((1 / (n : ℝ)) • z) := by
  conv_lhs => rw [← unscale n z]
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < n by positivity)]

theorem form_unscale (n : ℕ+) (z : Plane) :
    f.h z = (n : ℝ) * f.h ((1 / (n : ℝ)) • z) := by
  conv_lhs => rw [← unscale n z]
  exact map_smul f.h (n : ℝ) _

/-- The bounded diameter controls the microscopic norm uniformly in the world. -/
theorem displacement_bound (g : RoadGeometry f) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ+) (u v : ℤ × ℤ), abDist g n u v ≤ 2 * (K : ℝ) →
      μ.val (toPlane v - toPlane u) ≤ C * (n : ℝ) := by
  obtain ⟨A, hA, hbound⟩ := Convex.exists_le_mul_norm μ.val
  refine ⟨A * (‖g.frame.symm.toContinuousLinearMap‖ * (4 * (K : ℝ))), by positivity, ?_⟩
  intro n u v huv
  have hb : ‖abCoord g ((1 / (n : ℝ)) • (toPlane v - toPlane u))‖ ≤ 2 * (K : ℝ) := by
    rw [normalized_abDist]
    exact huv
  have hn := norm_le_of_abCoord g _ hb
  have hm := (hbound ((1 / (n : ℝ)) • (toPlane v - toPlane u))).trans
    (mul_le_mul_of_nonneg_left hn hA)
  rw [norm_unscale n (toPlane v - toPlane u)]
  calc
    (n : ℝ) * μ.val ((1 / (n : ℝ)) • (toPlane v - toPlane u)) ≤
        (n : ℝ) * (A * (‖g.frame.symm.toContinuousLinearMap‖ * (2 * (2 * (K : ℝ))))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

/-- The norm defect has a positive minimum on the normalized bad annulus. -/
theorem annulus_gap (g : RoadGeometry f) (K : ℕ) (hK : 1 ≤ K) (C₁ : Set Plane)
    (hC₁ : ∀ z : Plane, z ≠ 0 → μ.val z = f.h z → z ∈ interior C₁) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : Plane, (K : ℝ) / 2 ≤ ‖abCoord g z‖ →
      ‖abCoord g z‖ ≤ 2 * (K : ℝ) → z ∉ interior C₁ → d ≤ μ.val z - f.h z := by
  let S : Set Plane := {z | (K : ℝ) / 2 ≤ ‖abCoord g z‖ ∧
    ‖abCoord g z‖ ≤ 2 * (K : ℝ) ∧ z ∉ interior C₁}
  have hc : IsClosed S :=
    (isClosed_le continuous_const (continuous_abCoord g).norm).inter
      ((isClosed_le (continuous_abCoord g).norm continuous_const).inter
        isOpen_interior.isClosed_compl)
  have hcompact : IsCompact S := by
    apply (isCompact_closedBall (0 : Plane)
      (‖g.frame.symm.toContinuousLinearMap‖ * (4 * (K : ℝ)))).of_isClosed_subset hc
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [mul_assoc, show (2 : ℝ) * (2 * (K : ℝ)) = 4 * (K : ℝ) by ring] using
      norm_le_of_abCoord g z hz.2.1
  have hpos : ∀ z ∈ S, 0 < μ.val z - f.h z := by
    intro z hz
    have hne : z ≠ 0 := by
      intro he
      have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hab : abCoord g (0 : Plane) = 0 := by
        ext k
        fin_cases k <;> simp [abCoord]
      have hh := hz.1
      rw [he, hab, norm_zero] at hh
      linarith
    exact sub_pos.mpr (lt_of_le_of_ne (f.dominated z)
      (fun he => hz.2.2 (hC₁ z hne he.symm)))
  by_cases hne : S.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn hne
      ((Convex.continuous_seminorm μ.val).sub f.h.continuous).continuousOn
    exact ⟨μ.val z - f.h z, hpos z hz, fun w hl hu hn => hmin ⟨hl, hu, hn⟩⟩
  · exact ⟨1, zero_lt_one, fun z hl hu hn => False.elim (hne ⟨z, hl, hu, hn⟩)⟩

/-- A fixed fraction of the norm defect survives every tilt in the family. -/
theorem half_gap_le (n : ℕ+) (z : Plane) :
    (μ.val z - f.h z) / 2 ≤ μ.val z - tilt n * f.h z := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have ht : (1 / 2 : ℝ) ≤ tilt n := by
    have hden : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn]
    have hd : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
    have hh : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      apply (div_le_iff₀ hd).2
      nlinarith only [hden]
    unfold tilt
    linarith only [hh]
  have ht1 := tilt_le_one n
  have hμ := apply_nonneg μ.val z
  have hh := f.dominated z
  nlinarith only [ht, ht1, hμ, hh]

/-- The error in an unmarked piece is sublinear. -/
theorem error_small {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → (n : ℝ) ^ (9 / 10 : ℝ) ≤ (d / 4) * (n : ℝ) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by positivity : 0 < d / 4)))
  refine ⟨⟨M + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
  have hm : M ≤ (n : ℕ) := by exact (Nat.le_succ M).trans hn
  have hp : (0 : ℝ) < n := by exact_mod_cast n.pos
  have he : (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) ^ (-(1 / 10 : ℝ)) * (n : ℝ) := by
    calc
      (n : ℝ) ^ (9 / 10 : ℝ) = (n : ℝ) ^ (-(1 / 10 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hM n hm).le hp.le

end AhlbergHoffman.Strict.Improvement.PieceExcessLowerAux
