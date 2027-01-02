/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfChart
public import LeanPool.Gichev.Gichev.Loops

/-!
# Reading local degree on small positively oriented loops
-/

@[expose] public section

/-! Local degree can be read on any sufficiently small positive simple turn.
Simplicity of the parametrized loop itself is not needed. -/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real unitInterval

variable {f g : ℂ → ℂ} {D : ℤ}

lemma ray_arg (z : ℂ) {a : ℝ} (h : (a : Real.Angle) = (z.arg : Real.Angle)) :
    rayPt ‖z‖ a = z := by
  have hc : cos a = cos z.arg := by simpa using congrArg Real.Angle.cos h
  have hs : sin a = sin z.arg := by simpa using congrArg Real.Angle.sin h
  apply Complex.ext <;> simp [rayPt, phase, hc, hs, Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg, Complex.mul_re, Complex.mul_im]

lemma positive_loops (c : ContinuousGerm f) (h : LocalDegree f D) :
    ∃ δ > 0, ∀ γ : I → ℂ, Continuous γ → γ 1 = γ 0 → Winds γ 1 →
      (∀ t, ‖γ t‖ < δ) → Winds (f ∘ γ) D := by
  have nn := h.isolated
  rw [eventually_nhdsWithin_iff] at nn
  obtain ⟨δ, hd, H⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and c nn)
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < δ :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, ⟨rp, hs⟩, hw⟩ := (small.and h).exists
  refine ⟨δ, hd, ?_⟩
  rintro γ cg cl ⟨nz, a, ca, ea, ha⟩ small
  have e : a 1 = a 0 + 2 * π := by push_cast at ea; linarith
  let R (s t : I) := (1 - s) * r + s * ‖γ t‖
  let B (s t : I) := (1 - s) * (2 * π * t) + s * a t
  let Z (p : I × I) := rayPt (R p.1 p.2) (B p.1 p.2)
  let L (s t : I) := f (Z (s, t))
  have smallZ (s t : I) : ContinuousAt f (Z (s, t)) ∧ f (Z (s, t)) ≠ 0 := by
    have hg := norm_pos_iff.mpr (nz t)
    have lo := s.property.1
    have hi := s.property.2
    have p : 0 < R s t := by
      unfold R
      rcases lo.eq_or_lt with he|h'
      · rw [← he];simpa
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) rp.le) (mul_pos h' hg)
    have q : R s t < δ := by
      unfold R
      rcases lo.eq_or_lt with he|h'
      · rw [← he];simpa
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (le_of_lt hs)),
        mul_pos h' (sub_pos.mpr (small t))]
    have eq : ‖Z (s, t)‖ = R s t := rayPt_norm p.le _
    have A := H (show dist (Z (s, t)) 0 < δ by rwa [dist_zero_right, eq])
    exact ⟨A.1, A.2 (norm_pos_iff.mp (eq.symm ▸ p))⟩
  have zc : Continuous Z := by unfold Z rayPt phase R B;fun_prop
  have lc : Continuous (Function.uncurry L) := continuous_iff_continuousAt.mpr fun p =>
    (smallZ p.1 p.2).1.comp (f := Z) (x := p) zc.continuousAt
  have le (s : I) : L s 1 = L s 0 := by
    have hb : B s 1 = B s 0 + 2 * π := by simp [B, e]; ring
    simp [L, Z, hb, R, cl, rayPt_periodic _ _]
  have z : L 0 = fun t => f (ringPt r t) := by funext t;simp [L, Z, R, B, ringPt]
  have o : L 1 = f ∘ γ := by funext t;simp [L, Z, R, B, ray_arg _ (ha t)]
  rw [← o, ←winds_homotopy L lc le (fun s t => (smallZ s t).2), z]
  exact hw

theorem degree_comp_signed (c : ContinuousGerm f) (h : LocalDegree f D)
    (b : ContinuousGerm g) (g0 : g 0 = 0) {x : ℝ} (n : x ≠ 0)
    (w : LocalDegree g (sgn x)) : LocalDegree (f ∘ g) (sgn x * D) := by
  obtain ⟨δ, hd, H⟩ := positive_loops c h
  have m : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ < δ :=
    (Filter.Eventually.self_of_nhds b).norm.eventually
      (eventually_lt_nhds (by simpa [g0] using hd))
  filter_upwards [b.circles, w, all_small_circles m] with r cr hw hr
  let γ (t : I) := g (ringPt r t)
  have cl : γ 1 = γ 0 := congrArg g (ring_close r)
  have sm (t : I) : ‖γ t‖ < δ := hr _
  rcases n.lt_or_gt with lo|hi
  · have H' := H (γ ∘ unitInterval.symm) (cr.comp unitInterval.continuous_symm)
      (by simp [cl]) (by simpa [sgn, lo, not_lt.mpr lo.le, γ, Function.comp_def] using hw.reverse)
      (fun t => sm _)
    simpa [sgn, lo, not_lt.mpr lo.le, γ, Function.comp_def] using H'.reverse
  simp only [sgn, hi, ite_true, one_mul] at hw ⊢
  exact H γ cr cl hw sm

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
