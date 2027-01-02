/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfIndex

/-!
# Polar profiles and local degree for smooth germs
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology unitInterval Real InnerProductSpace
open scoped ContDiff

variable {u v p q : Plane} {k l : ℕ} {C E : ℂ} {F : Profile} {D : ℤ}

lemma polar_profile (hk : 0 < k) (s : Smooth u) (h : RayLimits u k p)
    (n : p ≠ 0) (a : HarmonicAt p 0) :
    ∃ U : Signal, Tone U k ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, u (rayPt r x) = r ^ k * U r x := by
  obtain ⟨C, hc, e⟩ := frozen_form hk h n a
  obtain ⟨v, F, near, _, div, p0⟩ := germ_division s h
  let U (r x : ℝ) := F r (phase x)
  refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
  · have c : ContDiff ℝ 1 (fun w : ℝ × ℝ => (w.1, phase w.2)) := by
      have ofr : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      exact contDiff_fst.prodMk (((ofr.comp contDiff_snd).mul contDiff_const).cexp)
    exact (div.smooth.of_le (by simp)).comp c
  · exact Eventually.of_forall fun r => congrArg (F r) (by simp [phase])
  · obtain ⟨b, t, _, ev⟩ := piece_wave k C
    have bn : b ≠ 0 := by
      intro be
      apply hc
      apply piece_inj hk
      intro x
      simp only [piece, mul_zero, Complex.zero_im]
      simpa only [be, zero_mul, piece] using ev x
    exact ⟨b, t, bn, fun x => by unfold U;rw [p0, e];exact ev x⟩
  filter_upwards [all_small_circles near] with r hr x
  rw [hr x, rayPt, ← Complex.real_smul, div.eqn]

lemma scaled_degree {U V : Signal} (hu : Tone U k) (hv : Tone V l)
    (a : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, u (rayPt r x) = r ^ k * U r x)
    (b : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, v (rayPt r x) = r ^ l * V r x)
    (h : LocalDegree (couple u v) D) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (tracePair U V r) D := by
  filter_upwards [h, a, b, hu.2.1, hv.2.1, self_mem_nhdsWithin] with r hw he hf hl hm hr
  have rp : 0 < r := hr
  norm_num at hl hm
  let L (t : I) := (⟨r ^ k * U r (2 * π * t), r ^ l * V r (2 * π * t)⟩ : ℂ)
  have e : (fun t => couple u v (ringPt r t)) = L := by
    funext t
    exact Complex.ext (he _) (hf _)
  rw [e] at hw
  refine hw.close (joined_cont (continuous_const.mul (hu.cont r))
    (continuous_const.mul (hv.cont r))) (joined_cont (hu.cont r) (hv.cont r))
    (by simp [L, hl, hm]) (by simp [tracePair, hl, hm]) ?_
  intro t
  change 0 < U r (2 * π * t) * (r ^ k * U r (2 * π * t)) +
    V r (2 * π * t) * (r ^ l * V r (2 * π * t))
  rw [mul_left_comm, mul_left_comm (V _ _), ← sq, ← sq]
  by_cases z : U r (2 * π * t) = 0
  · have zn : V r (2 * π * t) ≠ 0 := fun zv => hw.1 t (by simp [L, z, zv, Complex.ext_iff])
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Smooth-germ bound in coordinates in which the frozen principal part is Euclidean.
The hypothesis says only that the two homogeneous limits are harmonic. -/
theorem harmonic_limits_gcd (hk : 0 < k) (hl : 0 < l)
    (su : Smooth u) (sv : Smooth v) (hu : RayLimits u k p) (hv : RayLimits v l q)
    (np : p ≠ 0) (nq : q ≠ 0) (ap : HarmonicAt p 0) (aq : HarmonicAt q 0)
    (hd : LocalDegree (couple u v) D) : D.natAbs ≤ Nat.gcd k l := by
  obtain ⟨U, a, b⟩ := polar_profile hk su hu np ap
  obtain ⟨V, c, d⟩ := polar_profile hl sv hv nq aq
  obtain ⟨r, e, h⟩ := ((winding_gcd U V k l a c hk hl).and (scaled_degree a c b d hd)).exists
  exact e D h

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
