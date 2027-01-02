/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Around
public import LeanPool.Gichev.Three.Leading
public import LeanPool.Gichev.Three.Straight

/-!
# Reducing the planar index problem to angular waves
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

variable {k l : ℕ} {u v : ℂ → ℝ} {D : ℤ} {B : ℝ} {C : ℂ}

lemma couple_cont (hu : HarmonicAt u 0) (hv : HarmonicAt v 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (couple u v) z := by
  filter_upwards [hu.eventually, hv.eventually] with z h g
  have e : couple u v = fun z => (u z : ℂ) + (v z : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [couple]
  rw [e]
  exact (Complex.continuous_ofReal.continuousAt.comp h.1.continuousAt).add
    ((Complex.continuous_ofReal.continuousAt.comp g.1.continuousAt).mul continuousAt_const)

/-- Remove the first unit and transport the degree through a tangent-to-identity map. -/
lemma reduce_plane (hk : k > 0) (hl : l > 0)
    (hu : Leading u k 1) (hv : Leading v l C) (h : LocalDegree (couple u v) D) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = C ∧
      Index k (fun r x => shell l G (rayPt r x)) D := by
  obtain ⟨F, fa, f0, fu⟩ := factor_germ hk hu
  obtain ⟨J, ja, j0, jv⟩ := factor_germ hl hv
  obtain ⟨H, ha, h0, E⟩ := straighten hk fa f0
  let t (z : ℂ) := z * H z
  have ta : AnalyticAt ℂ t 0 := analyticAt_id.fun_mul ha
  have t0 : t 0 = 0 := by simp [t]
  have tt : Tendsto t (𝓝 0) (𝓝 0) := by simpa [t0] using ta.continuousAt.tendsto
  let G (z : ℂ) := H z ^ l * J (t z)
  have ga : AnalyticAt ℂ G 0 := (ha.pow l).fun_mul
    ((show AnalyticAt ℂ J (t 0) by rwa [t0]).comp ta)
  refine ⟨G, ga, by simp [G, h0, t0, j0], ?_⟩
  have tr : LocalDegree (fun z => couple u v (t z)) D :=
    h.change_coordinates (couple_cont hu.1 hv.1) ha h0
  have re : LocalDegree (couple (piece k 1) (shell l G)) D := by
    apply tr.congr
    filter_upwards [tt.eventually fu, tt.eventually jv, E] with z f j e
    change (t z) ^ k * F (t z) = z ^ k at e
    apply Complex.ext
    · change u (t z) = piece k 1 z
      rw [f, shell, piece, e, piece, mul_one]
    change v (t z) = shell l G z
    rw [j, shell, shell, piece, piece, show t z = z * H z from rfl, mul_pow, mul_assoc]
  filter_upwards [re] with r hr
  have eq (x : ℝ) : piece k 1 (rayPt r x) = r ^ k * sn k x := by
    rw [piece_on_ray]
    simp only [show piece k 1 (phase x) = sn k x by simpa using piece_real x 1 k]
  convert hr using 1
  funext t'
  apply Complex.ext <;> simp [w, couple, ringPt, eq]

theorem plane_restriction (hk : k > 0) (hl : l > 0) (hb : B ≠ 0)
    (hu : Leading u k 1) (hv : Leading v l B) (h : LocalDegree (couple u v) D) :
    D = 0 ∨ D.natAbs ∣ k.gcd l := by
  obtain ⟨G, a, b, d⟩ := reduce_plane hk hl hu hv h
  obtain ⟨M, hm⟩ := ray_series (l:=l) a b
  exact (harmonic_spectrum hk hl hb).mp ⟨_, M, hm, d⟩
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
