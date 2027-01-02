/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.TripleFrequency

/-!
# An example with vanishing orders twelve and eighteen
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real InnerProductSpace

lemma third_mode {k l p q : ℕ} (hk : k > 0) (hl : l > 0) {B a : ℝ} {D : ℤ}
    (hp : l < p) (hq : p < q) (h : Index k (tri l p q B a) D) :
    let V := fun z => piece l B z + piece p 1 z + piece q ⟨sin a, cos a⟩ z
    Leading (piece k 1) k 1 ∧ Leading V l B ∧ LocalDegree (couple (piece k 1) V) D := by
  let c : ℂ := ⟨sin a, cos a⟩
  let G (z : ℂ) := (B : ℂ) + z ^ (p - l) + z ^ (q - l) * c
  have ga : AnalyticAt ℂ G 0 := (analyticAt_const.fun_add (analyticAt_id.pow (p - l))).fun_add
    ((analyticAt_id.pow (q - l)).fun_mul analyticAt_const)
  have g0 : G 0 = B := by
    simp [G, zero_pow (Nat.sub_pos_of_lt hp).ne', zero_pow (Nat.sub_pos_of_lt (hp.trans hq)).ne']
  have hu : Leading (piece k 1) k 1 := shell_leading (F:=fun _ => 1) hk analyticAt_const
  have hv := shell_leading hl ga
  rw [g0] at hv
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
  have e : (fun z => piece l B z + piece p 1 z + piece q ⟨sin a, cos a⟩ z) = shell l G :=
    (funext eq).symm
  dsimp only
  rw [e]
  refine ⟨hu, hv, ?_⟩
  filter_upwards [h] with r hr
  convert hr using 1
  funext t
  apply Complex.ext <;> simp [couple, ringPt, w, first, second]

theorem gcd_six_example :
    let u : ℂ → ℝ := fun z => (z ^ 12).im
    let v : ℂ → ℝ := fun z => (z ^ 18).im + (z ^ 21).im + (z ^ 24).re
    Leading u 12 1 ∧ Leading v 18 1 ∧ LocalDegree (couple u v) (-3) ∧ ¬ Planar 12 18 1 4 := by
  have x := third_mode (k:=12) (l:=18) (p:=21) (q:=24) (by decide) (by decide)
    (by decide) (by decide) (twice_frequency (d:=3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨2, rfl⟩ rfl)
  have no : ¬ Planar 12 18 1 4 := by
    rw [planar_spectrum (by decide) (by decide) one_ne_zero]; decide
  have U : piece 12 1 = fun z : ℂ => (z ^ 12).im := by
    funext z; simp [piece]
  have V : (fun z => piece 18 (↑(1 : ℝ)) z + piece 21 1 z + piece 24 ⟨sin 0, cos 0⟩ z) =
      fun z : ℂ => (z ^ 18).im + (z ^ 21).im + (z ^ 24).re := by
    funext z; simp [piece]
  dsimp only at x
  rw [U, V, Complex.ofReal_one] at x
  exact ⟨x.1, x.2.1, x.2.2, no⟩

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
