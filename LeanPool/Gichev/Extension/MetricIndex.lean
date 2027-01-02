/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.UnequalMetric

/-!
# Two local indices for different elliptic operators
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real
namespace EllipticExample

lemma ray_loop {g : ℂ → ℝ} (h : Continuous g) (r : ℝ) :
    Loop (fun x => g (rayPt r x)) :=
  ⟨h.comp (by unfold rayPt phase;fun_prop),
    by dsimp only; rw [show 2 * π = 0 + 2 * π by ring, rayPt_periodic]⟩

theorem two_indices :
    LocalDegree (couple cubic quintic) 3 ∧ LocalDegree (couple cubic skew) (-3) := by
  have C : Continuous cubic := by unfold cubic;fun_prop
  have V : Continuous quintic := by unfold quintic;fun_prop
  have T : Continuous stretch := by
    have e : stretch = fun z : ℂ => z.re + (↑(√3 * z.im) : ℂ) * Complex.I := by
      funext z;apply Complex.ext <;> simp [stretch]
    rw [e];fun_prop
  have S : Continuous skew := by unfold skew;fun_prop
  have K : Continuous (fun z : ℂ => (z ^ 3).im) := by fun_prop
  have H (r : ℝ) (hr : 0 < r) : Winds (fun t => (ringPt r t) ^ 3) 3 := by
    simpa [roundPath, turn, ringPt, rayPt, phase] using (round_winds hr).pow 3
  have nz (r t : ℝ) (hr : 0 < r) : rayPt r t ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  constructor
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have B (t : ℝ) (ht : cubic (rayPt r t) = 0) :
        0 < quintic (rayPt r t) * (rayPt r t ^ 3).im := by
      let z := rayPt r t
      have m : (z ^ 3).im ≠ 0 := fun e => pow_ne_zero 3 (nz r t hr) (Complex.ext ht e)
      have p : 0 < z.re ^ 2 + z.im ^ 2 := by
        by_cases hy : z.im = 0
        · have hx : z.re ≠ 0 := fun h => nz r t hr (Complex.ext h hy)
          positivity
        positivity
      exact (show 0 < quintic z * (z ^ 3).im by
        unfold quintic;rw [←add_mul, mul_assoc];exact mul_pos p (mul_self_pos.mpr m))
    apply (replaceY (ray_loop C r) (ray_loop V r) (ray_loop K r) B).mpr
    exact H r hr
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply (replaceY (ray_loop C r) (ray_loop S r) (ray_loop K.neg r)
    (fun t ht => sign_skew (nz r t hr) ht)).mpr
  exact (H r hr).conj

end EllipticExample
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
end
