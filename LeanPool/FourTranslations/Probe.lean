/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Winding

/-! # Four approaches to a boundary point

The first displacement goes along the chosen axis. A transverse
displacement of second order makes the point generic even on a wall.
Only eventual statements at zero from the right are needed.
-/
@[expose] public section

namespace FourTranslations
open Filter Topology Set
noncomputable section

/-- A quadratic perturbation from `x`, with linear motion parallel to `d`. -/
def probe (x d : ℂ) (s u t : ℝ) := x + (t * s) • d + (t * (t * u)) • (Complex.I * d)

theorem probe_lim (x d : ℂ) (s u : ℝ) : Tendsto (probe x d s u) (𝓝[>] 0) (𝓝 x) := by
  classical
  have h : Continuous (probe x d s u) := by unfold probe; fun_prop
  simpa [probe] using h.continuousAt.continuousWithinAt
    (s := Ioi 0) (x := 0) |>.tendsto

theorem probe_translate (x y d : ℂ) (s u t : ℝ) :
    probe (x + y) d s u t = probe x d s u t + y := by unfold probe; abel

private theorem transverse (d z : ℂ) : cross z (Complex.I * d) = proj d z := by
  classical
  simp [cross_def, proj_def]; ring

theorem probe_side (x d a b : ℂ) (s u t : ℝ) :
    turn a b (probe x d s u t) =
    turn a b x + t * (s * cross (b - a) d + t * (u * proj d (b - a))) := by
  classical
  rw [turn, probe, add_sub_right_comm, add_sub_right_comm, cross_add, cross_add,
    cross_smul, cross_smul, transverse, turn]
  ring

theorem probe_proj (x d a : ℂ) (s u t : ℝ) :
    proj d (a - probe x d s u t) = proj d (a - x) + t * (-s * ‖d‖^2) := by
  classical
  have h : proj d (Complex.I * d) = 0 := by simp [proj_def]; ring
  have smul (z : ℂ) (r : ℝ) : proj d (r • z) = r * proj d z := by simp [proj]; ring
  rw [probe, proj_sub, proj_add, proj_add, smul, smul, h, proj_self, proj_sub]
  ring

/-- Positivity of the first nonzero coefficient, in increasing degree order. -/
def lead (a b c : ℝ) : Prop := if a = 0 then (if b = 0 then 0 < c else 0 < b) else 0 < a

private theorem sign_stable {f : ℝ → ℝ} {a : ℝ} (lim : Tendsto f (𝓝[>] 0) (𝓝 a))
    (ne : a ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 ∧ (0 < f t ↔ 0 < a) := by
  classical
  rcases lt_or_gt_of_ne ne with h | h
  · filter_upwards [lim.eventually (eventually_lt_nhds h)] with t e
    exact ⟨e.ne, iff_of_false (not_lt.mpr e.le) (not_lt.mpr h.le)⟩
  filter_upwards [lim.eventually (eventually_gt_nhds h)] with t e
  exact ⟨e.ne', iff_of_true e h⟩

theorem eventually_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin

theorem lead_spec (a b c : ℝ) (h : b ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * (b + t * c) ≠ 0 ∧
      (0 < a + t * (b + t * c) ↔ lead a b c) := by
  classical
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have lin : Tendsto (fun t : ℝ => b + t * c) (𝓝[>] 0) (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).add (ht.mul (tendsto_const_nhds (x := c)))
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc := h.resolve_left (not_not.mpr rfl)
      filter_upwards [eventually_pos] with t p
      simp [lead, p.ne', hc, mul_pos_iff_of_pos_left p]
    filter_upwards [eventually_pos, sign_stable lin hb] with t p e
    simp [lead, hb, p.ne', e.1, mul_pos_iff_of_pos_left p, e.2]
  have quad : Tendsto (fun t : ℝ => a + t * (b + t * c)) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (ht.mul lin)
  simpa [lead, ha] using sign_stable quad ha

variable {d a b x : ℂ} {s u : ℝ}

/-- The probe lies on the left of an oriented line for small positive parameters. -/
def leftOf (a b x d : ℂ) (s u : ℝ) :=
  lead (turn a b x) (s * cross (b - a) d) (u * proj d (b - a))

theorem side_stable (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (ab : a ≠ b) (x : ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), turn a b (probe x d s u t) ≠ 0 ∧
      (0 < turn a b (probe x d s u t) ↔ leftOf a b x d s u) := by
  classical
  simp only [probe_side, leftOf]
  apply lead_spec
  by_contra! h
  have f := (mul_eq_zero.mp h.1).resolve_left hs
  rw [cross_comm, neg_eq_zero] at f
  exact ab (sub_eq_zero.mp (proj_cross_inj hd ((mul_eq_zero.mp h.2).resolve_left hu) f)).symm

theorem proj_stable (hd : d ≠ 0) (hs : s ≠ 0) (a x : ℂ) (u : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), proj d (a - probe x d s u t) ≠ 0 ∧
      (0 < proj d (a - probe x d s u t) ↔
        if proj d (a - x) = 0 then s < 0 else 0 < proj d (a - x)) := by
  classical
  have h : 0 < ‖d‖^2 := pow_pos (norm_pos_iff.mpr hd) _
  have k := mul_ne_zero (neg_ne_zero.mpr hs) h.ne'
  simpa only [probe_proj, lead, ite_eq_right k, mul_zero, add_zero,
    mul_pos_iff_of_pos_right h, neg_pos]
    using lead_spec (proj d (a - x)) (-s * ‖d‖^2) 0 (.inl k)

theorem clear_eventually (hd : d ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) (ab : a ≠ b) (x : ℂ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Clear d (probe x d s u t) a b := by
  classical
  filter_upwards [proj_stable hd hs a x u, proj_stable hd hs b x u,
    side_stable hd hs hu ab x] with t e f g
  exact ⟨e.1, f.1, g.1⟩

end
end FourTranslations
