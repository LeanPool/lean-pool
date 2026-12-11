/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.CanonicalConvexHardHoleRate
import all LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneHardLimit
import all LeanPool.FermiWindowDepletion.C181Broader.ArbitraryConvexFermiHole
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Canonical Hard Homothety -/

public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Pointwise Topology
namespace C181Broader

/-- Actual fixed positive plane rate scales by the (d+1)-st power when the
occupied body is dilated about the origin. The proof compares the SAME
fixed mesh, then sends the common mesh to zero; no suspected leading
coefficient or homogeneity of the shapes is assumed. -/
theorem centered_canonical_hard_dilation {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F) (cA : Convex ℝ A) (cF :
      Convex ℝ F)
    (a0 : (0 : PhysicalSpace d) ∈ interior A) (f0 : (0 : PhysicalSpace d) ∈ interior F)
    {β : ℝ} (hb : 0 < β) :
    ∃ J > 0, IsCanonicalHardHoleRate A F J ∧ IsCanonicalHardHoleRate A (β • F) (β^(d + 1) * J) :=
      by
  classical
  have os : (0 : PhysicalSpace d) ∈ interior (β • F) := by
    rw [interior_smul₀ hb.ne']
    exact ⟨0, f0, smul_zero _⟩
  obtain ⟨a, T, S, J, sp, jp, act, tor, rlim, slim⟩ := fixedBody_printed_plane_hard_limit hd A F
    hA hF cA
    cF a0 f0
  obtain ⟨b, U, S', J', sp', _, act', tor', rlim', slim'⟩ :=
    fixedBody_printed_plane_hard_limit hd A (β • F) hA (hF.smul _) cA (cF.smul _) a0 os
  obtain ⟨m, mc⟩ := hA.isBounded.subset_closedBall (0 : PhysicalSpace d)
  let M := max 1 m
  have mpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have bound x (hx : x ∈ A) : ‖x‖ ≤ M :=
    (by simpa only [mem_closedBall, dist_eq_norm, sub_zero] using mc hx : ‖x‖ ≤ m).trans
      (le_max_right _ _)
  have mb : 0 < Real.pi / (4 * M) := div_pos Real.pi_pos (mul_pos (by norm_num) mpos)
  have will (u : ℝ) (h : 0 < u) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < u :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
  have sync : (fun s => β^(d + 1) * T s) =ᶠ[𝓝[>] (0 : ℝ)] U := by
    filter_upwards [self_mem_nhdsWithin, will _ sp, will _ sp', will _ mb] with s hs h1 h2 h3
    have sml : s * M ≤ Real.pi / 4 := by
      have h := (lt_div_iff₀ (mul_pos (by norm_num : 0 < (4 : ℝ)) mpos)).mp h3
      linarith only [h]
    exact (fixedBody_actual_torus_regrade hd A F hA hF cA cF (interior_subset f0) hs hb bound sml
      (tor _ hs h1).2 (tor' _ hs h2).2).symm
  have same : J' = β^(d + 1) * J := tendsto_nhds_unique slim' ((tendsto_const_nhds.mul slim).congr'
    sync)
  refine ⟨J, jp, plane_action_rate_canonical hd A F hA hF act rlim, ?_⟩
  rw [← same]
  exact plane_action_rate_canonical hd A (β • F) hA (hF.smul _) act' rlim'

private theorem scaling_shift {d : ℕ} (a : PhysicalSpace d) (F : Set (PhysicalSpace d)) (β : ℝ) :
    β • physicalTranslate a F = physicalTranslate (β • a) (β • F) := translate_smul a F β

theorem canonical_hard_positive_dilation {d : ℕ} (hd : 0 < d) (A F : Set (PhysicalSpace d))
    (hA : IsCompact A) (hF : IsCompact F) (cA : Convex ℝ A) (cF : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty) {β : ℝ} (hb : 0 < β) :
    ∃ J > 0, IsCanonicalHardHoleRate A F J ∧ IsCanonicalHardHoleRate A (β • F) (β^(d + 1) * J) :=
      by
  obtain ⟨a, ha⟩ := ia
  obtain ⟨p, hp⟩ := ifreq
  obtain ⟨ac, cv, ao⟩ := centered_body hA cA ha
  obtain ⟨fc, fv, fo⟩ := centered_body hF cF hp
  obtain ⟨J, positive, base, scaled⟩ := centered_canonical_hard_dilation hd _ _ ac fc cv fv ao fo
    hb
  refine ⟨J, positive, (canonical_rate_translate _ _ _ _ _).mp base, ?_⟩
  rw [scaling_shift] at scaled
  exact (canonical_rate_translate _ _ _ _ _).mp scaled

private theorem positive_root_degree {d : ℕ} {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J) :
    (b^(d + 1) * J)^((d : ℝ) + 1)⁻¹ = b * J^((d : ℝ) + 1)⁻¹ := by
  rw [Real.mul_rpow (pow_nonneg hb _) hJ]
  congr 1
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, ← Real.rpow_mul hb,
    mul_inv_cancel₀ (by positivity : (d : ℝ) + 1 ≠ 0), Real.rpow_one]

/-- Positive homothety of the occupied bodies really forces equality in
the hard shape law, for the canonical physical rates in arbitrary positions.
Only the converse implication (equality forces homothety) is left to rigidity. -/
theorem canonical_hard_homothetic_equality {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F) (ia : (interior A).Nonempty)
    (ifreq : (interior F).Nonempty) {b : ℝ} (hb : 0 < b) (v : PhysicalSpace d) :
    let G := physicalTranslate v (b • F)
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ IsCanonicalHardHoleRate A F x ∧
      IsCanonicalHardHoleRate A G y ∧ IsCanonicalHardHoleRate A (F + G) z ∧
      x^((d : ℝ) + 1)⁻¹ + y^((d : ℝ) + 1)⁻¹ = z^((d : ℝ) + 1)⁻¹ := by
  dsimp only
  obtain ⟨J, jp, rate, scaled⟩ := canonical_hard_positive_dilation hd A F hA hF cA cF ia ifreq hb
  have p : 0 < 1 + b := by linarith only [hb]
  obtain ⟨L, _, base, extended⟩ := canonical_hard_positive_dilation hd A F hA hF cA cF ia ifreq p
  have eq : L = J := tendsto_nhds_unique base rate
  subst L
  have id0 : physicalTranslate (0 : PhysicalSpace d) A = A := by simp [physicalTranslate]
  have translateR (H) (x) (h : IsCanonicalHardHoleRate A H x) :
      IsCanonicalHardHoleRate A (physicalTranslate v H) x := by
    simpa only [id0] using (canonical_rate_translate 0 v A H x).2 h
  have addr : F + physicalTranslate v (b • F) = physicalTranslate v ((1 + b) • F) := by
    rw [cF.add_smul (p:=1) (q:=b) zero_le_one hb.le, one_smul]
    ext z
    constructor
    · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, add_mem_add hx hy, by change v + (x + y)=x + (v + y); ac_rfl⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, v + y, ⟨y, hy, rfl⟩, by change x + (v + y)=v + (x + y); ac_rfl⟩
  refine ⟨J, b^(d + 1) * J, (1 + b)^(d + 1) * J, jp, mul_pos (pow_pos hb _) jp, mul_pos (pow_pos
    p _) jp,
    rate, translateR _ _ scaled, by rw [addr]; exact translateR _ _ extended, ?_⟩
  rw [positive_root_degree hb.le jp.le, positive_root_degree p.le jp.le, add_mul, one_mul]

end C181Broader
