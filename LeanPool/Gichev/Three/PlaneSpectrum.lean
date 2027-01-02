/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.PlaneIndex

/-!
# Realizing the planar index spectrum
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

/-- A planar realization, with the two leading real forms fixed. -/
def Planar (k l : ℕ) (B : ℝ) (D : ℤ) :=
  ∃ u v, Leading u k 1 ∧ Leading v l B ∧ LocalDegree (couple u v) D

lemma piece_cos (j : ℕ) (a x : ℝ) :
    piece j ⟨sin a, cos a⟩ (phase x) = rot j a x := by
  rw [piece, phase_pow]
  simp only [phase, rot, cos_sub, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re]

theorem planar_spectrum {k l : ℕ} {B : ℝ} {D : ℤ} (hk : k > 0) (hl : l > 0) (hb : B ≠ 0) :
    Planar k l B D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l := by
  constructor
  · rintro ⟨u, v, hu, hv, hd⟩
    exact plane_restriction hk hl hb hu hv hd
  intro allowed
  obtain ⟨p, q, a, hp, hq, h⟩ := realization hk hb allowed
  let c : ℂ := ⟨sin a, cos a⟩
  let G (z : ℂ) := (B : ℂ) + z ^ (p - l) + z ^ (q - l) * c
  have ga : AnalyticAt ℂ G 0 := (analyticAt_const.fun_add (analyticAt_id.pow (p - l))).fun_add
    ((analyticAt_id.pow (q - l)).fun_mul analyticAt_const)
  have g0 : G 0 = B := by
    simp [G, zero_pow (Nat.sub_pos_of_lt hp).ne', zero_pow (Nat.sub_pos_of_lt (hp.trans hq)).ne']
  have hu : Leading (piece k 1) k 1 := shell_leading (F:=fun _ => 1) hk analyticAt_const
  have hv := shell_leading hl ga
  rw [g0] at hv
  refine ⟨_, _, hu, hv, ?_⟩
  have first (j : ℕ) (r x : ℝ) : piece j 1 (rayPt r x) = r ^ j * sn j x := by
    rw [piece_on_ray, show piece j 1 (phase x) = sn j x by simpa using piece_real x 1 j]
  have eq (z : ℂ) : shell l G z = piece l B z + piece p 1 z + piece q c z := by
    have e (i : ℕ) (he : l < i) : z ^ l * z ^ (i - l) = z ^ i := by
      rw [←pow_add, Nat.add_sub_of_le he.le]
    simp only [shell, piece, G, mul_add, ←mul_assoc, e p hp,
      e q (hp.trans hq), mul_one, Complex.add_im]
  have second (r x : ℝ) : shell l G (rayPt r x) = tri l p q B a r x := by
    rw [eq, first, piece_on_ray r x l, piece_real, piece_on_ray r x q]
    unfold c
    rw [piece_cos, tri]
  filter_upwards [h] with r hr
  convert hr using 1
  funext t
  apply Complex.ext <;> simp [couple, ringPt, w, first, second]
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
