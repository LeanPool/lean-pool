/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.RaySigns

/-!
# Radial limits and signs of polynomial corrections
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

namespace Prescribe
open MvPolynomial
variable {k l : ℕ} {B : ℝ} {D : ℤ} {s : ℕ → ℝ}

/-- Leading harmonic plus a polynomial multiplied by the radius to the power `2 * l`. -/
def corrected (l : ℕ) (B : ℝ) (P : Bin) (z : ℂ) :=
  piece l B z + Complex.normSq z ^ l * eval (pt z) P

lemma pt_cont : Continuous pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im

lemma corr_cont (l : ℕ) (B : ℝ) (P : Bin) : Continuous (corrected l B P) := by
  exact (show Continuous (piece l B) by unfold piece; fun_prop).add
    ((Complex.continuous_normSq.pow l).mul ((continuous_eval P).comp pt_cont))

lemma expansion (l : ℕ) (B : ℝ) (P : Bin) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    corrected l B P (rayPt r x) =
    r ^ l * (B * sn l x + r ^ l * eval (pt (rayPt r x)) P) := by
  rw [corrected, piece_on_ray, piece_real, Complex.normSq_eq_norm_sq, rayPt_norm hr.le,
    ←pow_mul, Nat.mul_comm, pow_mul]; ring

lemma radial_limit (hl : 0 < l) (B : ℝ) (P : Bin) (x : ℝ) :
    Tendsto (fun r : ℝ => corrected l B P (rayPt r x) / r ^ l)
      (𝓝[>] 0) (𝓝 (B * sn l x)) := by
  have c := ((continuous_eval P).comp pt_cont).continuousAt.tendsto.comp (rayPt_tendsto x)
  have t := (tendsto_const_nhds (x := B * sn l x)).add
    (((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0 : ℝ)))).pow l).mul c)
  simp only [zero_pow hl.ne', zero_mul, add_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [expansion _ _ _ rp, mul_div_cancel_left₀ _ (pow_pos rp _).ne']
  rfl

theorem signs (hk : k > 0) (hl : l > 0) (hs : Fits k l B s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j ∈ range (2 * k),
      0 < corrected l B (select k s) (rayPt r (ray k j)) * s j := by
  apply (eventually_all_finset _).mpr
  intro j hj
  have hj' := mem_range.mp hj
  by_cases e : B * sn l (ray k j) = 0
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have rp : 0 < r := hr
    rw [expansion _ _ _ rp, e, zero_add, mul_assoc, mul_assoc]
    exact mul_pos (pow_pos rp _) (mul_pos (pow_pos rp _) (sample hk hs j hj' rp))
  have p : 0 < (B * sn l (ray k j)) * s j := by
    rw [(hs j hj').2 e]
    rcases lt_or_gt_of_ne e with h|h
    · simp [sgn, h, not_lt.mpr h.le]
    simp [sgn, h]
  have H := (radial_limit hl B (select k s) (ray k j)).mul_const (s j)
  filter_upwards [H.eventually (eventually_gt_nhds p), self_mem_nhdsWithin] with r h hr
  change 0 < _ / r ^ l * s j at h
  rw [div_mul_eq_mul_div] at h
  exact (div_pos_iff_of_pos_right (pow_pos (show 0 < r from hr) _)).mp h

end Prescribe
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
