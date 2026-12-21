/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.NativeConnection

/-! # Curvature of the native two-component frame -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

/-- Antisymmetric derivative of the frame connection evaluated on two directions. -/
def bend (a b c d : ℂ) : ℝ := 2 * (star a * c + star b * d).im

/-- Differentiate the complex connection along two paths through the same frame.
The equal mixed derivatives m,n cancel. The unit - path theorem identifies the
complex connection with i times the real connection. -/
theorem curl_frame (f g u v F G U V : ℝ → ℂ) (a b c d m n : ℂ)
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hu : HasDerivAt u m 0) (hv : HasDerivAt v n 0)
    (hF : HasDerivAt F c 0) (hG : HasDerivAt G d 0)
    (hU : HasDerivAt U m 0) (hV : HasDerivAt V n 0)
    (e : F 0 = f 0) (l : G 0 = g 0)
    (hc : u 0 = c) (hd : v 0 = d) (ha : U 0 = a) (hb : V 0 = b) :
    HasDerivAt (fun t => (star (f t) * u t + star (g t) * v t) -
      (star (F t) * U t + star (G t) * V t)) (Complex.I * bend a b c d) 0 := by
  have h := ((hf.star.mul hu).add (hg.star.mul hv)).sub
    ((hF.star.mul hU).add (hG.star.mul hV))
  convert h using 1
  apply Complex.ext <;> simp [bend,e,l,hc,hd,ha,hb,Complex.mul_re,Complex.mul_im] <;> ring

/-- Tangent coefficients orthogonal to the frame form one complex line. -/
def horizontal (p : Q) (a b : ℂ) := readK p * b - second p * a

theorem horizontal_form (p : Q) (hp : UnitQ p) (a b c d : ℂ)
    (h : (frameTangent p a b).re = 0) (k : (frameTangent p c d).re = 0) :
    bend a b c d = 2 * (star (horizontal p a b) * horizontal p c d).im := by
  have eq : star (horizontal p a b) * horizontal p c d +
      star (frameTangent p a b) * frameTangent p c d = star a * c + star b * d := by
    have unit : star (readK p) * readK p + star (second p) * second p = 1 := by
      rw [← overlap_self p hp, overlap_pair]
      rfl
    unfold horizontal frameTangent
    simp only [star_sub, star_add, star_mul, star_star]
    linear_combination (star a * c + star b * d) * unit
  unfold bend
  rw [← eq]
  simp [Complex.mul_im, h, k]

/-- Four - dimensional Pfaffian vanishes for a single normalized complex pair. -/
theorem rank_bound (p : Q) (hp : UnitQ p) (a b : Fin 4 → ℂ)
    (ht : ∀ i, (frameTangent p (a i) (b i)).re = 0) :
    let K := fun i j => bend (a i) (b i) (a j) (b j)
    K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2 = 0 := by
  have form (i j : Fin 4) := horizontal_form p hp _ _ _ _ (ht i) (ht j)
  dsimp only
  simp only [form, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Real profiles, even with three components, have zero imaginary overlap rate. -/
theorem real_rate (x y : Fin 3 → ℝ) :
    (∑ i, star (x i : ℂ) * (y i : ℂ)).im = 0 := by
  simp [Fin.sum_univ_succ]

end
end LeanGauge
