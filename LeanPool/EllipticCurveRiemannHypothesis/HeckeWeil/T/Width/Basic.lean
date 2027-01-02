/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.T.WidthAPI
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.MeanWidth
public import LeanPool.ExtendedRiemannHypothesis.SpectralBooks.AngularWidth

/-!
# Gaussian widths

Reuse `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate` for basic facts. Also a bound in terms
of radius and dimension via an orthonormal frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open MeasureTheory

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate ProbabilityTheory
open scoped Pointwise RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Classical in
lemma width_W [MeasurableSpace E] [BorelSpace E] (s : Finset E) : width s = W s := by
  rw [BorelSpace.measurable_eq (α := E)]; rfl

open scoped Classical in
lemma width_empty : width (∅ : Finset E) = 0 := dite_eq_right Finset.not_nonempty_empty

namespace Width

open scoped Classical in
lemma nonneg (s : Finset E) : 0 ≤ width s := by
  borelize E
  rw [width_W]; exact W_nonneg _

open scoped Classical in
lemma mono {s t : Finset E} (h : s ⊆ t) : width s ≤ width t := by
  borelize E
  simp_rw [width_W]; exact W_mono h

open scoped Classical in
lemma singleton (x : E) : width {x} = 0 := by
  borelize E
  rw [width_W]; exact W_singleton _

open scoped Classical in
lemma pair [DecidableEq E] (x y : E) : width {x, y} = dist x y := by
  borelize E
  rw [width_W]; exact W_pair _ _

open scoped Classical in
lemma triangle [DecidableEq E] (x y z : E) :
    width {x, y, z} = (dist x y + dist y z + dist z x) / 2 := by
  borelize E
  rw [width_W]; exact W_triangle ..

open scoped Classical in
lemma add [DecidableEq E] {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty) :
    width (s + t) = width s + width t := by
  borelize E
  simp_rw [width_W]; exact W_add hs ht

open scoped Classical in
lemma isometry {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [DecidableEq F] {f : E → F} (hf : Isometry f)
    (s : Finset E) : width (s.image f) = width s := by
  borelize E F
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width_empty]
  rw [width_W, width_W, W_eq (hs.image _), W_eq hs]
  exact OAI.LinearAlgebra.SpectralBooks.meanWidth_affineIsometry
      hf.affineIsometryOfStrictConvexSpace s hs

open scoped Classical in
lemma smul [DecidableEq E] (r : ℝ) (s : Finset E) :
    width (s.image (r • ·)) = |r| * width s := by
  borelize E
  rcases le_total 0 r with h | h
  · rw [width_W, width_W, W_image_smul _ h, abs_of_nonneg h]
  · rw [← isometry (f := Neg.neg) isometry_neg, Finset.image_image,
      show Neg.neg ∘ (r • ·) = ((-r) • · : E → E) by ext; simp]
    rw [width_W, width_W, W_image_smul _ (neg_nonneg.mpr h), abs_of_nonpos h]

open scoped Classical in
lemma insert_le [DecidableEq E] {s : Finset E} {a : E} (ha : a ∈ s) (x : E) :
    width (insert x s) ≤ dist x a + width s := by
  calc
    _ ≤ width ({x - a, 0} + s) := by
      apply mono
      intro y hy
      rw [Finset.mem_add]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨y - a, by simp, a, ha, sub_add_cancel _ _⟩
      · exact ⟨0, by simp, y, hy, zero_add _⟩
    _ = _ := by
      rw [add (Finset.insert_nonempty ..) ⟨_, ha⟩, pair, dist_zero_right, dist_eq_norm]

open scoped Classical in
lemma le_sum (s : Finset E) : width s ≤ ∑ x ∈ s, ‖x‖ := by
  apply (mono (Finset.subset_insert (0 : E) s)).trans
  induction s using Finset.induction_on with
  | empty => simp [singleton]
  | insert x s hx ih =>
    rw [Finset.insert_comm, Finset.sum_insert hx]
    refine (insert_le (Finset.mem_insert_self 0 s) _).trans ?_
    rw [dist_zero_right]; gcongr

open scoped Classical in
lemma rules : WidthRules where
  width_nonneg := nonneg
  width_mono := mono
  width_singleton := singleton
  width_pair := pair
  width_smul := smul
  width_isometry := isometry
  width_le_sum := le_sum

open scoped Classical in
lemma ball {s : Finset E} {R : ℝ} (hr : 0 ≤ R) (h : ∀ x ∈ s, ‖x‖ ≤ R) :
    width s ≤ 2 * Module.finrank ℝ E * R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [width_empty]; positivity
  borelize E
  let b := stdOrthonormalBasis ℝ E
  have nb (i) := b.orthonormal.norm_eq_one i
  have integ i : Integrable (fun g => |⟪g, b i⟫|) (stdGaussian E) := by
    have hj := OAI.LinearAlgebra.SpectralBooks.integrable_support _
        (Finset.singleton_nonempty (b i))
    unfold OAI.LinearAlgebra.SpectralBooks.support at hj
    exact (by simpa using hj.abs)
  rw [width_W, W_eq hs, OAI.LinearAlgebra.SpectralBooks.meanWidth]
  calc
    _ ≤ Real.sqrt (2 * Real.pi) *
        ∫ g, (∑ i, |⟪g, b i⟫|) * R ∂(stdGaussian E) := by
      gcongr 1
      apply integral_mono (OAI.LinearAlgebra.SpectralBooks.integrable_support s hs)
        ((integrable_finsetSum _ fun i _ => integ i).mul_const R)
      intro g
      apply Finset.sup'_le
      intro x hx
      refine ((le_abs_self ⟪g, x⟫).trans (norm_inner_le_norm (𝕜 := ℝ) g x)).trans
        (mul_le_mul ?_ (h _ hx) (norm_nonneg _) (by positivity))
      calc
        ‖g‖ = ‖∑ i, ⟪b i, g⟫ • b i‖ := by rw [b.sum_repr']
        _ ≤ _ := (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs, nb, mul_one, real_inner_comm])
    _ = _ := by
      rw [integral_mul_const, integral_finsetSum _ (fun i _ => integ i),
        ← mul_assoc, Finset.mul_sum]
      simp_rw [OAI.LinearAlgebra.SpectralBooks.normalized_integral_abs_inner, nb]
      simp [mul_comm]

open scoped Classical in
lemma finrank_site : Module.finrank ℝ Site = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
  simp [Plane]

open scoped Classical in
lemma ball_site {s : Finset Site} {R : ℝ} (hr : 0 ≤ R) (h : ∀ x ∈ s, ‖x‖ ≤ R) :
    width s ≤ 10 * R := by
  refine (ball hr h).trans ?_
  rw [finrank_site]
  gcongr; norm_num

open scoped Classical in
lemma insert_ball_site [DecidableEq Site] {s : Finset Site} {R : ℝ}
    (hr : 0 ≤ R) (h : ∀ x ∈ s, ‖x‖ ≤ R) (y : Site) :
    width (insert y s) ≤ ‖y‖ + 10 * R := by
  refine (mono (Finset.insert_subset_insert y
    (Finset.subset_insert (0 : Site) s))).trans
    ((insert_le (Finset.mem_insert_self ..) y).trans ?_)
  rw [dist_zero_right]
  apply add_le_add le_rfl (ball_site hr ?_)
  simpa [hr]

end Width

end OAI.NumberTheory.HeckeWeil.T
