/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Soundness.Pair
public import LeanPool.FigureEight.Soundness.Rows
import LeanPool.FigureEight.Soundness.Calculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# SecantBlock

(section `SecS` of the figure-eight soundness proof)
-/

@[expose] public section


open ComplexConjugate Set Figure8

namespace Fig8C

section
variable {w : Fin 4 → ℝ}

/-- The complex number lies in the image of `w` under the row pair. -/
def PR.mem (z : ℂ) (P : PR) (w : Fin 4 → ℝ) : Prop := Row.mem z.re P.x w ∧ Row.mem z.im P.y w

lemma PR.add_mem {z z' : ℂ} {a b : PR} (h : PR.mem z a w) (h' : PR.mem z' b w) :
    PR.mem (z + z') (a.add b) w := ⟨by simpa [PR.add] using Row.add_mem h.1 h'.1,
        by simpa [PR.add] using Row.add_mem h.2 h'.2⟩
lemma PR.sub_mem {z z' : ℂ} {a b : PR} (h : PR.mem z a w) (h' : PR.mem z' b w) :
    PR.mem (z - z') (a.sub b) w := ⟨by simpa [PR.sub] using Row.sub_mem h.1 h'.1,
        by simpa [PR.sub] using Row.sub_mem h.2 h'.2⟩
lemma PR.neg_mem {z : ℂ} {a : PR} (h : PR.mem z a w) : PR.mem (-z) a.neg w :=
  ⟨by simpa [PR.neg] using Row.neg_mem h.1, by simpa [PR.neg] using Row.neg_mem h.2⟩
lemma PR.smul_mem {c : ℝ} {z : ℂ} {C : IV} {a : PR} (hc : IV.mem c C) (h : PR.mem z a w) :
    PR.mem ((c : ℂ) * z) (a.smul C) w :=
  ⟨by simpa [PR.smul] using Row.smul_mem hc h.1, by simpa [PR.smul] using Row.smul_mem hc h.2⟩

lemma taylor2_exists {f f1 f2 : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    {L U : ℝ} (hb : ∀ s ∈ Ioo 0 h, L ≤ f2 s ∧ f2 s ≤ U) :
    ∃ c, L ≤ c ∧ c ≤ U ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  have hu := taylor2_le hh.le d0 d1 (K := U) fun s hs => (hb s hs).2
  have hl := taylor2_le hh.le (neg_derivs d0) (neg_derivs d1) (K := -L)
    fun s hs => by have := (hb s hs).1; simp; linarith
  have hp : 0 < h ^ 2 / 2 := by positivity
  refine ⟨(f h - f 0 - h * f1 0) / (h ^ 2 / 2), ?_, ?_, by field_simp; ring⟩
  · rw [le_div_iff₀ hp]; simp at hl; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

lemma row_taylor2 {f f1 f2 : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    {J : Row} (hJ : ∀ s ∈ Ioo 0 h, Row.mem (f2 s) J w) :
    ∃ c, Row.mem c J w ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  obtain ⟨c, h1, h2, e⟩ := taylor2_exists hh d0 d1 (L := Lb J w) (U := Ub J w)
    fun s hs => Row.bounds (hJ s hs)
  exact ⟨c, Row.mem_of_bounds (hJ (h / 2) ⟨by linarith, by linarith⟩) h1 h2, e⟩

lemma pr_mvt {z z' : ℝ → ℂ} {s : ℝ} (hs : 0 < s) (hd : ∀ r ∈ Icc 0 s, HasDerivAt z (z' r) r)
    {X G : PR} {H0 : IV} (h0 : PR.mem (z 0) X w) (hG : ∀ r ∈ Ioo 0 s, PR.mem (z' r) G w)
    (hsH : IV.mem s H0) : PR.mem (z s) (X.add (G.smul H0)) w := by
  obtain ⟨c1, hc1, e1⟩ := mvt1 hs (fun r hr => hasDerivAt_re (hd r hr))
  obtain ⟨c2, hc2, e2⟩ := mvt1 hs (fun r hr => hasDerivAt_im (hd r hr))
  constructor
  · change Row.mem (z s).re (X.x.add (G.x.smul H0)) w
    rw [e1]; exact Row.add_mem h0.1 (Row.smul_mem hsH (hG c1 hc1).1)
  · change Row.mem (z s).im (X.y.add (G.y.smul H0)) w
    rw [e2]; exact Row.add_mem h0.2 (Row.smul_mem hsH (hG c2 hc2).2)

lemma pr_taylor2 {z z1 z2 : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt z (z1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt z1 (z2 s) s)
    {X V J : PR} {H H2 : IV} (hJ : ∀ s ∈ Ioo 0 h, PR.mem (z2 s) J w)
    (hX : PR.mem (z 0) X w) (hV : PR.mem (z1 0) V w) (hH : IV.mem h H) (hH2 : IV.mem (h ^ 2 / 2) H2)
        :
    PR.mem (z h) ((X.add (V.smul H)).add (J.smul H2)) w := by
  obtain ⟨c1, hc1, e1⟩ := row_taylor2 hh (fun s hs => hasDerivAt_re (d0 s hs))
    (fun s hs => hasDerivAt_re (d1 s hs)) (J := J.x) (fun s hs => (hJ s hs).1)
  obtain ⟨c2, hc2, e2⟩ := row_taylor2 hh (fun s hs => hasDerivAt_im (d0 s hs))
    (fun s hs => hasDerivAt_im (d1 s hs)) (J := J.y) (fun s hs => (hJ s hs).2)
  constructor
  · change Row.mem (z h).re ((X.x.add (V.x.smul H)).add (J.x.smul H2)) w
    rw [e1]; exact Row.add_mem (Row.add_mem hX.1 (Row.smul_mem hH hV.1)) (Row.smul_mem hH2 hc1)
  · change Row.mem (z h).im ((X.y.add (V.y.smul H)).add (J.y.smul H2)) w
    rw [e2]; exact Row.add_mem (Row.add_mem hX.2 (Row.smul_mem hH hV.2)) (Row.smul_mem hH2 hc2)

/-! ### the force-derivative block -/

/-- Entry `(1, 1)` of the force-derivative block. -/
noncomputable def bb11 (z : ℂ) : ℝ :=
  (‖z‖ ^ 3)⁻¹ - 3 * z.re ^ 2 * ((‖z‖ ^ 3)⁻¹ * (z.re ^ 2 + z.im ^ 2)⁻¹)
/-- Entry `(1, 2)` of the force-derivative block. -/
noncomputable def bb12 (z : ℂ) : ℝ :=
  -(3 * (z.re * z.im) * ((‖z‖ ^ 3)⁻¹ * (z.re ^ 2 + z.im ^ 2)⁻¹))
/-- Entry `(2, 2)` of the force-derivative block. -/
noncomputable def bb22 (z : ℂ) : ℝ :=
  (‖z‖ ^ 3)⁻¹ - 3 * z.im ^ 2 * ((‖z‖ ^ 3)⁻¹ * (z.re ^ 2 + z.im ^ 2)⁻¹)

lemma blk_mem {z : ℂ} {d : P2} (hz : P2.mem z d) (h : pairOK d = true) :
    IV.mem (bb11 z) (blk d).b11 ∧ IV.mem (bb12 z) (blk d).b12 ∧ IV.mem (bb22 z) (blk d).b22 := by
  obtain ⟨-, h3, h2⟩ := pairOK_spec hz h
  have hri := IV.inv_mem (r3_mem hz) h3
  have hr2i := IV.inv_mem (r2_mem hz) h2
  have h5 := IV.mul_mem hri hr2i
  have h3m : IV.mem 3 three := by unfold three IV.mem toR S; norm_num
  exact ⟨IV.sub_mem hri (IV.mul_mem (IV.mul_mem h3m (IV.sq_mem hz.1)) h5),
    IV.neg_mem (IV.mul_mem (IV.mul_mem h3m (IV.mul_mem hz.1 hz.2)) h5),
    IV.sub_mem hri (IV.mul_mem (IV.mul_mem h3m (IV.sq_mem hz.2)) h5)⟩

lemma jf_blk (z e : ℂ) :
    (jf z e).re = bb11 z * e.re + bb12 z * e.im ∧ (jf z e).im = bb12 z * e.re + bb22 z * e.im := by
  have k : (z.re ^ 2 + z.im ^ 2)⁻¹ = (‖z‖ ^ 2)⁻¹ := by rw [norm_sq']
  have hz5 : (‖z‖ ^ 5)⁻¹ = (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
  unfold jf bb11 bb12 bb22
  rw [k]
  constructor
  · rw [Complex.sub_re, Complex.div_ofReal_re, Complex.re_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]; ring
  · rw [Complex.sub_im, Complex.div_ofReal_im, Complex.im_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]; ring

lemma IV.conv_mem {a b u : ℝ} {I : IV} (ha : IV.mem a I) (hb : IV.mem b I) (hu : u ∈ Icc (0 : ℝ) 1)
    :
    IV.mem (a + u * (b - a)) I := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb; obtain ⟨u0, u1⟩ := hu
  constructor <;> nlinarith

/-- secant lemma for one pair: `f d - f d' = Df(ξ)(d - d')` with `Df(ξ)` in the block box -/
theorem pair_sec {d d' : ℂ} {D : P2} {Dr : PR} (hd : P2.mem d D) (hd' : P2.mem d' D)
    (hD : pairOK D = true) (hΔ : PR.mem (d - d') Dr w) :
    PR.mem (d / ((‖d‖ ^ 3 : ℝ) : ℂ) - d' / ((‖d'‖ ^ 3 : ℝ) : ℂ)) (bapp (blk D) Dr) w := by
  set p : ℝ → ℂ := fun u => d' + (u : ℂ) * (d - d')
  have hp : ∀ u, HasDerivAt p (d - d') u := fun u => by
    have := ((hasDerivAt_id u).ofReal_comp.mul_const (d - d')).const_add d'
    simpa [p] using this
  have hpm : ∀ u ∈ Icc (0 : ℝ) 1, P2.mem (p u) D := fun u hu => by
    constructor
    · have := IV.conv_mem hd'.1 hd.1 hu; simpa [p] using this
    · have := IV.conv_mem hd'.2 hd.2 hu; simpa [p] using this
  have hp0 : ∀ u ∈ Icc (0 : ℝ) 1, p u ≠ 0 := fun u hu h0 => by
    have := (pairOK_spec (hpm u hu) hD).1; rw [h0, norm_zero] at this; linarith
  have hg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => p u / ((‖p u‖ ^ 3 : ℝ) : ℂ))
      (jf (p u) (d - d')) u := fun u hu => hasDerivAt_force (hp u) (hp0 u hu)
  obtain ⟨c1, hc1, e1⟩ := mvt1 one_pos (fun u hu => hasDerivAt_re (hg u hu))
  obtain ⟨c2, hc2, e2⟩ := mvt1 one_pos (fun u hu => hasDerivAt_im (hg u hu))
  have p1 : p 1 = d := by simp [p]
  have p0 : p 0 = d' := by simp [p]
  simp only [p1, p0, one_mul] at e1 e2
  obtain ⟨b1, b2, b3⟩ := blk_mem (hpm c1 (Ioo_subset_Icc_self hc1)) hD
  obtain ⟨b1', b2', b3'⟩ := blk_mem (hpm c2 (Ioo_subset_Icc_self hc2)) hD
  constructor
  · change Row.mem _ ((Dr.x.smul (blk D).b11).add (Dr.y.smul (blk D).b12)) w
    rw [Complex.sub_re, e1, (jf_blk _ _).1]
    simp only [add_sub_cancel_left]
    exact Row.add_mem (Row.smul_mem b1 hΔ.1) (Row.smul_mem b2 hΔ.2)
  · change Row.mem _ ((Dr.x.smul (blk D).b12).add (Dr.y.smul (blk D).b22)) w
    rw [Complex.sub_im, e2, (jf_blk _ _).2]
    simp only [add_sub_cancel_left]
    exact Row.add_mem (Row.smul_mem b2' hΔ.1) (Row.smul_mem b3' hΔ.2)

end

end Fig8C
