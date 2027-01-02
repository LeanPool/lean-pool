/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Phases
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Factoring a harmonic germ at its vanishing order
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

/-- A real harmonic germ specified by its leading trace, in Euclidean coordinates. -/
def Leading (u : ℂ → ℝ) (k : ℕ) (c : ℂ) : Prop :=
  HarmonicAt u 0 ∧ u 0 = 0 ∧
  ∀ x : ℝ, Tendsto (fun r : ℝ => u (rayPt r x) / r ^ k) (𝓝[>] 0) (𝓝 (piece k c (phase x)))

lemma harmonic_factor_one {u : ℂ → ℝ} (h : HarmonicAt u 0) (hz : u 0 = 0) :
    ∃ F, AnalyticAt ℂ F 0 ∧ u =ᶠ[𝓝 0] shell 1 F := by
  obtain ⟨r, hr, H⟩ := Metric.mem_nhds_iff.mp h.eventually
  have H' : HarmonicOnNhd u (Metric.ball 0 r) := fun _ hx => H hx
  obtain ⟨f, ha, hf⟩ := H'.exists_analyticOnNhd_ball_re_eq
  have mem := Metric.mem_ball_self (x:=(0 : ℂ)) hr
  have t : AnalyticAt ℂ f 0 := ha _ mem
  let g (z : ℂ) := f z * Complex.I
  have a : AnalyticAt ℂ g 0 := t.fun_mul analyticAt_const
  refine ⟨dslope g 0, a.dslope 0, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hzr
  have e : z * dslope g 0 z = g z - g 0 := by simpa using sub_smul_dslope g 0 z
  simp only [shell, piece, pow_one, e, g, Complex.sub_im, Complex.mul_I_im,
    hf hzr, hf mem, hz, sub_zero]

lemma piece_inj {i : ℕ} (hi : 0 < i) {c d : ℂ}
    (h : ∀ x, piece i c (phase x) = piece i d (phase x)) : c = d := by
  apply Complex.ext
  · have hn : (i : ℝ) ≠ 0 := by positivity
    have e := h (π / 2 / i)
    rw [piece, piece, phase_pow, mul_div_cancel₀ _ hn] at e
    simp only [phase, Complex.mul_im,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, sin_pi_div_two, cos_pi_div_two,
      zero_mul, zero_add, one_mul] at e
    exact e
  simpa [piece, phase] using h 0

variable {F : ℂ → ℂ} {i k : ℕ} {u : ℂ → ℝ} {c : ℂ}
lemma factor_limit (ha : AnalyticAt ℂ F 0) (he : u =ᶠ[𝓝 0] shell i F) (x : ℝ) :
    Tendsto (fun r : ℝ => u (rayPt r x) / r ^ i) (𝓝[>] 0)
      (𝓝 (piece i (F 0) (phase x))) := by
  have m : Continuous (fun z : ℂ => piece i z (phase x)) := by unfold piece;fun_prop
  refine (m.continuousAt.tendsto.comp (ha.continuousAt.tendsto.comp (rayPt_tendsto x))).congr' ?_
  filter_upwards [(rayPt_tendsto x).eventually he, self_mem_nhdsWithin] with r hr hp
  have rp : 0 < r := hp
  rw [hr, shell, piece_on_ray, mul_div_cancel_left₀ _ (by positivity)]
  rfl

lemma lower_factor (h : Leading u k c) (hi : 0 < i) (hik : i < k)
    (ha : AnalyticAt ℂ F 0) (he : u =ᶠ[𝓝 0] shell i F) : F 0 = 0 := by
  apply piece_inj hi
  intro x
  have L : Tendsto (fun r : ℝ => r ^ (k - i)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.sub_pos_of_lt hik).ne'] using
      ((show Continuous (fun x : ℝ => x ^ (k - i)) by fun_prop).continuousWithinAt
        (x:=(0 : ℝ)) (s:=Set.Ioi 0)).tendsto
  refine tendsto_nhds_unique (factor_limit ha he x) ?_
  simp only [piece, mul_zero, Complex.zero_im]
  have z := (h.2.2 x).mul L
  rw [mul_zero] at z
  refine z.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rp : 0 < r := hr
  rw [show r ^ k = r ^ (k - i) * r ^ i by rw [←pow_add, Nat.sub_add_cancel hik.le]]
  field_simp

lemma factor_germ (hk : k > 0) (h : Leading u k c) :
    ∃ F, AnalyticAt ℂ F 0 ∧ F 0 = c ∧ u =ᶠ[𝓝 0] shell k F := by
  have step (i : ℕ) (hi : 1 ≤ i) (e : i ≤ k) :
      ∃ F, AnalyticAt ℂ F 0 ∧ u =ᶠ[𝓝 0] shell i F := by
    induction i, hi using Nat.le_induction with
    | base => exact harmonic_factor_one h.1 h.2.1
    | succ i hi ih =>
      obtain ⟨F, ha, he⟩ := ih (by omega)
      have H := lower_factor h hi e ha he
      refine ⟨dslope F 0, ha.dslope 0, ?_⟩
      filter_upwards [he] with z hz
      have t : z * dslope F 0 z = F z := by simpa [H] using sub_smul_dslope F 0 z
      rw [hz, shell, shell, piece, piece, pow_succ, mul_assoc, t]
  obtain ⟨F, a, e⟩ := step k hk le_rfl
  exact ⟨F, a, piece_inj hk (fun x => tendsto_nhds_unique (factor_limit a e x) (h.2.2 x)), e⟩

lemma shell_leading (hk : k > 0) (h : AnalyticAt ℂ F 0) :
    Leading (shell k F) k (F 0) := by
  have a : AnalyticAt ℂ (fun z => z ^ k * F z) 0 :=
    (analyticAt_id.pow k).fun_mul h
  exact ⟨a.harmonicAt_im, by simp [shell, piece, zero_pow hk.ne'], factor_limit h .rfl⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
