/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfChart

/-!
# Realizing the surface spectrum by harmonic polynomials
-/

@[expose] public section

/-!
For fixed leading Taylor terms, one can realize every allowed index by
imaginary parts of complex polynomials in the given isothermal coordinate.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace Polynomial
open scoped ContDiff

/-- A real function given by the imaginary part of a complex polynomial. -/
def Poly (u : Plane) : Prop := ∃ P : Polynomial ℂ, ∀ z, u z = (P.eval z).im

/-- Polynomial representatives with the prescribed leading terms realize local degree `D`. -/
def PolyPair (k l : ℕ) (c e : ℂ) (D : ℤ) :=
  ∃ u v, Poly u ∧ Poly v ∧ Leading u k c ∧ Leading v l e ∧ LocalDegree (couple u v) D

variable {u v : Plane} {k l : ℕ} {D : ℤ} {c e : ℂ}

lemma Poly.piece (k : ℕ) (c : ℂ) : Poly (Spectrum.piece k c) := by
  refine ⟨X ^ k * Polynomial.C c, fun z => ?_⟩
  simp [Spectrum.piece];ring

lemma Poly.change (h : Poly u) (a x : ℝ) : Poly (Spectrum.change a x u) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Polynomial.C (a : ℂ) * P.comp (X * Polynomial.C (phase x)), fun z => ?_⟩
  simp [Spectrum.change, hP, Polynomial.eval_comp, Complex.mul_im, mul_comm (phase x) z]

lemma PolyPair.turn (hk : k > 0) (hl : l > 0) {a : ℝ} (ha : a ≠ 0) (x : ℝ)
    (h : PolyPair k l c e D) :
    PolyPair k l (a * (phase x ^ k * c)) (phase x ^ l * e) (orient a D) := by
  obtain ⟨u, v, p, q, hu, hv, hd⟩ := h
  have b := hv.transformed hl 1 x
  rw [Complex.ofReal_one, one_mul] at b
  exact ⟨_, _, p.change a x, q.change 1 x, hu.transformed hk a x, b,
    change_index hu.1 hv.1 hd ha x⟩

lemma axis_polynomial {B : ℝ} (hk : k > 0) (hl : l > 0) (hb : B ≠ 0)
    (allowed : D = 0 ∨ D.natAbs ∣ k.gcd l) : PolyPair k l 1 B D := by
  obtain ⟨p, q, a, hp, hq, h⟩ := realization (l := l) hk hb (D := D) allowed
  let c : ℂ := ⟨sin a, cos a⟩
  let G (z : ℂ) := (B : ℂ) + z ^ (p - l) + z ^ (q - l) * c
  have ga : AnalyticAt ℂ G 0 := (analyticAt_const.fun_add (analyticAt_id.pow (p - l))).fun_add
    ((analyticAt_id.pow (q - l)).fun_mul analyticAt_const)
  have g0 : G 0 = B := by
    simp [G, zero_pow (Nat.sub_pos_of_lt hp).ne', zero_pow (Nat.sub_pos_of_lt (hp.trans hq)).ne']
  have hu : Leading (piece k 1) k 1 := shell_leading (F:=fun _ => 1) hk analyticAt_const
  have hv := shell_leading hl ga
  rw [g0] at hv
  have pv : Poly (shell l G) := by
    refine ⟨X ^ l * (Polynomial.C (B : ℂ) + X ^ (p - l) + X ^ (q - l) * Polynomial.C c),
      fun z => ?_⟩
    simp [shell, piece, G];ring
  refine ⟨_, _, Poly.piece k 1, pv, hu, hv, ?_⟩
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

lemma shared_polynomial (hk : k > 0) (hl : l > 0) (n : c ≠ 0) (m : e ≠ 0)
    (ray : SharedRay k l c e) (allowed : D = 0 ∨ D.natAbs ∣ k.gcd l) :
    PolyPair k l c e D := by
  obtain ⟨x, hx, hy⟩ := ray
  obtain ⟨a, ha, ax⟩ := real_on_ray n hx
  obtain ⟨b, hb, bx⟩ := real_on_ray m hy
  have ok : orient a D = 0 ∨ (orient a D).natAbs ∣ k.gcd l := by
    unfold orient;split <;> simpa using allowed
  have R := (axis_polynomial hk hl hb ok).turn hk hl ha (-x)
  have C' : (a : ℂ) * ((phase x)⁻¹ ^ k * 1) = c := by
    rw [mul_one, inv_pow, ←ax, mul_comm, ←mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (phase_nonzero _)), one_mul]
  have o : orient a (orient a D) = D := by unfold orient;split <;> simp
  rwa [phase_neg, C', ← bx, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (phase_nonzero _)),
    one_mul, o] at R

lemma separated_polynomial (hk : k > 0) (hl : l > 0) (n : c ≠ 0)
    (ray : ¬ SharedRay k l c e) (d : PairRange k l c e D) : PolyPair k l c e D := by
  have hu : Leading (piece k c) k c := shell_leading (F:=fun _ => c) hk analyticAt_const
  have hv : Leading (piece l e) l e := shell_leading (F:=fun _ => e) hl analyticAt_const
  have i : Isolated (couple (piece k c) (piece l e)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨t, ht⟩ := point_in_circle z
    intro eq
    apply ray
    refine ⟨2 * π * t, ?_, ?_⟩
    · have a : piece k c z = 0 := congrArg Complex.re eq
      have b : piece k c (rayPt ‖z‖ (2 * π * t)) = 0 := (congrArg (piece k c) ht).trans a
      rw [piece_on_ray] at b
      exact (mul_eq_zero.mp b).resolve_left (by positivity)
    have a : piece l e z = 0 := congrArg Complex.im eq
    have b : piece l e (rayPt ‖z‖ (2 * π * t)) = 0 := (congrArg (piece l e) ht).trans a
    rw [piece_on_ray] at b
    exact (mul_eq_zero.mp b).resolve_left (by positivity)
  obtain ⟨d', h, _⟩ := degree_exists (couple_cont hu.1 hv.1) i
  have eq := (separate_unique hk hl n ray).unique d
    (show PairRange k l c e d' from ⟨_, _, hu, hv, h⟩)
  exact ⟨_, _, Poly.piece _ _, Poly.piece _ _, hu, hv, eq.symm ▸ h⟩

theorem polynomial_range (hk : k > 0) (hl : l > 0) (n : c ≠ 0) (m : e ≠ 0) :
    PolyPair k l c e D ↔ PairRange k l c e D := by
  constructor
  · rintro ⟨u, v, _, _, U, V, d⟩
    exact ⟨_, _, U, V, d⟩
  intro d
  by_cases h : SharedRay k l c e
  · exact shared_polynomial hk hl n m h ((shared_spectrum hk hl n m h).mp d)
  exact separated_polynomial hk hl n h d

namespace Chart
variable {S : Type*} [TopologicalSpace S] {o : S} {a : Chart o}

/-- In this chart the germ agrees with the imaginary part of a complex polynomial. -/
def PolynomialGerm (a : Chart o) (u : S → ℝ) : Prop :=
  ∃ P : Polynomial ℂ, a.pull u =ᶠ[𝓝 0] fun z => (P.eval z).im

lemma extend_poly (a : Chart o) (p : Poly u) : a.PolynomialGerm (a.extend u) := by
  obtain ⟨P, hP⟩ := p
  exact ⟨P, (a.pull_extend u).trans (Eventually.of_forall hP)⟩

theorem polynomial_attainment (h : a.metric.Isothermal) (hk : 0 < k) (hl : 0 < l)
    (n : c ≠ 0) (m : e ≠ 0) (d : a.Occurs k l c e D) :
    ∃ u v : S → ℝ, a.PolynomialGerm u ∧ a.PolynomialGerm v ∧
      a.Prescribed u k c ∧ a.Prescribed v l e ∧
      u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D := by
  obtain ⟨f, g, p, q, U, V, w⟩ := (polynomial_range hk hl n m).mpr ((occurs_iff h hk hl n m).mp d)
  exact ⟨_, _, a.extend_poly p, a.extend_poly q, lift_pair h hk hl n m U V w⟩

end Chart
end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
