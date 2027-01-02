/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfBlowup

/-!
# The homogeneous leading form from radial limits
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace
open scoped ContDiff

variable {u p : Plane} {k : ℕ} {C : ℂ}

lemma RayLimits.zero (h : RayLimits u k p) (hk : 0 < k) : u 0 = 0 := by
  have t := h.lower hk (0 : ℂ)
  simp only [smul_zero, pow_zero, div_one, Pi.zero_apply] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

lemma RayLimits.homogeneous (h : RayLimits u k p) (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s)
    (z : ℂ) : p (s • z) = s ^ k * p z := by
  rcases hs.eq_or_lt with he|hs
  · subst s
    have H := h (0 : ℂ)
    simp only [smul_zero, h.zero hk, zero_div] at H
    rw [zero_smul, zero_pow hk.ne', zero_mul]
    exact tendsto_nhds_unique H tendsto_const_nhds
  have T : Tendsto (fun r : ℝ => r * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id'.mul_const s).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hr hs
  apply tendsto_nhds_unique (h (s • z))
  apply (((h z).comp T).const_mul (s ^ k)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  simp only [Function.comp_apply, mul_smul, mul_pow]
  field_simp

lemma RayLimits.self (h : RayLimits u k p) (hk : 0 < k) : RayLimits p k p := by
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [h.homogeneous hk r rp.le z, mul_div_cancel_left₀ _ (by positivity)]

lemma RayLimits.on_circle (h : RayLimits u k p) (x : ℝ) :
    Tendsto (fun r : ℝ => u (rayPt r x) / r ^ k) (𝓝[>] 0) (𝓝 (p (phase x))) := by
  simpa only [rayPt, Complex.real_smul] using h (phase x)

lemma harmonic_ray_limits (a : HarmonicAt u 0) (hk : 0 < k) (h : RayLimits u k p) :
    ∃ C, p = piece k C := by
  have step (i : ℕ) (hi : 1 ≤ i) (e : i ≤ k) :
      ∃ F, AnalyticAt ℂ F 0 ∧ u =ᶠ[𝓝 0] shell i F := by
    induction i, hi using Nat.le_induction with
    | base => exact harmonic_factor_one a (h.zero hk)
    | succ i hi ih =>
      obtain ⟨F, ha, he⟩ := ih (by omega)
      have H : F 0 = 0 := by
        apply piece_inj hi
        intro x
        have L := tendsto_nhds_unique (factor_limit ha he x) ((h.lower e).on_circle x)
        simpa [piece] using L
      refine ⟨dslope F 0, ha.dslope 0, ?_⟩
      filter_upwards [he] with z hz
      have t : z * dslope F 0 z = F z := by simpa [H] using sub_smul_dslope F 0 z
      rw [hz, shell, shell, piece, piece, pow_succ, mul_assoc, t]
  obtain ⟨F, ha, he⟩ := step k hk le_rfl
  refine ⟨F 0, ?_⟩
  funext z
  obtain ⟨t, ht⟩ := point_in_circle z
  suffices z' : ∀ r : ℝ, 0 ≤ r → ∀ x, p (rayPt r x) = piece k (F 0) (rayPt r x) by
    exact (congrArg (fun w => p w = piece k (F 0) w) ht).mp (z' ‖z‖ (norm_nonneg _) (2 * π * t))
  intro r hr x
  have H := h.homogeneous hk r hr (phase x)
  rw [Complex.real_smul] at H
  rw [piece_on_ray, tendsto_nhds_unique (factor_limit ha he x) (h.on_circle x)]
  exact H

theorem frozen_form (hk : 0 < k) (h : RayLimits u k p) (hn : p ≠ 0)
    (a : HarmonicAt p 0) : ∃ C : ℂ, C ≠ 0 ∧ p = piece k C := by
  obtain ⟨C, e⟩ := harmonic_ray_limits a hk (h.self hk)
  refine ⟨C, ?_, e⟩
  intro H
  apply hn
  ext z
  simp [e, H, piece]

lemma rayLimits_leading (a : HarmonicAt u 0) (hk : 0 < k)
    (h : RayLimits u k (piece k C)) : Leading u k C :=
  ⟨a, h.zero hk, h.on_circle⟩

lemma leading_rayLimits (hk : 0 < k) (h : Leading u k C) : RayLimits u k (piece k C) := by
  obtain ⟨F, a, e, he⟩ := factor_germ hk h
  intro z
  have t : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => r • z) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have m : Continuous (fun w : ℂ => piece k w z) := by unfold piece;fun_prop
  rw [← e]
  refine (m.continuousAt.tendsto.comp (a.continuousAt.tendsto.comp t)).congr' ?_
  filter_upwards [t.eventually he, self_mem_nhdsWithin] with r hr hp
  have rp : 0 < r := hp
  have scale (c : ℂ) : piece k c (r • z) = r ^ k * piece k c z := by
    simp [piece, Complex.real_smul, mul_pow, mul_assoc, ← Complex.ofReal_pow, Complex.mul_im]
  rw [hr, shell, scale, mul_div_cancel_left₀ _ (by positivity)]
  rfl

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
