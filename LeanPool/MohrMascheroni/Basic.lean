/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Constructions with the compass alone, and with ruler and compass

The points of the plane are the complex numbers. `CompassConstructible S z` says that `z` can be
constructed from the points of `S` with a compass that closes as soon as it is lifted: a circle is
drawn from its centre through a constructed point, and a new point is an intersection of two such
circles. `RulerCompassConstructible S z` allows the ruler as well, and a compass that carries the
distance of two constructed points to another centre.

The compass that closes can do what the other one does (`CompassConstructible.rigid`): this is the
analogue, without the ruler, of Euclid's proposition I.2.
-/

@[expose] public section

open Complex ComplexConjugate

namespace MohrMascheroni

/-- **Points constructible with the compass alone** from the points of `S`: a new point is an
intersection of two circles with different centres, each drawn from a constructed centre through
another constructed point. -/
inductive CompassConstructible (S : Set ℂ) : ℂ → Prop
  /-- The points of `S` are given. -/
  | given {z : ℂ} : z ∈ S → CompassConstructible S z
  /-- An intersection of the circle about `c` through `d` and the circle about `c'` through `d'`. -/
  | circleCircle {c d c' d' z : ℂ} :
      CompassConstructible S c → CompassConstructible S d →
      CompassConstructible S c' → CompassConstructible S d' →
      c ≠ d → c' ≠ d' → c ≠ c' → dist z c = dist d c → dist z c' = dist d' c' →
      CompassConstructible S z

/-- **Points constructible with ruler and compass** from the points of `S`: a new point is an
intersection of two different lines through constructed points, of such a line and a circle, or of
two circles with different centres. The circles have a constructed centre, and for radius the
distance of two different constructed points. -/
inductive RulerCompassConstructible (S : Set ℂ) : ℂ → Prop
  /-- The points of `S` are given. -/
  | given {z : ℂ} : z ∈ S → RulerCompassConstructible S z
  /-- An intersection of two lines. -/
  | lineLine {a b c d z : ℂ} :
      RulerCompassConstructible S a → RulerCompassConstructible S b →
      RulerCompassConstructible S c → RulerCompassConstructible S d →
      a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
      z ∈ line[ℝ, a, b] → z ∈ line[ℝ, c, d] → RulerCompassConstructible S z
  /-- An intersection of a line and a circle. -/
  | lineCircle {a b c d e z : ℂ} :
      RulerCompassConstructible S a → RulerCompassConstructible S b →
      RulerCompassConstructible S c → RulerCompassConstructible S d →
      RulerCompassConstructible S e → a ≠ b → d ≠ e →
      z ∈ line[ℝ, a, b] → dist z c = dist d e → RulerCompassConstructible S z
  /-- An intersection of two circles. -/
  | circleCircle {c d e c' d' e' z : ℂ} :
      RulerCompassConstructible S c → RulerCompassConstructible S d →
      RulerCompassConstructible S e → RulerCompassConstructible S c' →
      RulerCompassConstructible S d' → RulerCompassConstructible S e' →
      d ≠ e → d' ≠ e' → c ≠ c' → dist z c = dist d e → dist z c' = dist d' e' →
      RulerCompassConstructible S z

variable {S : Set ℂ}

/-- What the compass alone constructs, ruler and compass construct. -/
theorem CompassConstructible.rulerCompassConstructible {z : ℂ} (h : CompassConstructible S z) :
    RulerCompassConstructible S z := by
  induction h with
  | given h => exact .given h
  | circleCircle _ _ _ _ h1 h2 h3 h4 h5 hc hd hc' hd' =>
    exact .circleCircle hc hd hc hc' hd' hc' h1.symm h2.symm h3 h4 h5

/-- What is constructed from constructed points is constructed. -/
theorem CompassConstructible.trans {T : Set ℂ} {z : ℂ} (h : CompassConstructible T z)
    (hT : ∀ t ∈ T, CompassConstructible S t) : CompassConstructible S z := by
  induction h with
  | given h => exact hT _ h
  | circleCircle _ _ _ _ h1 h2 h3 h4 h5 hc hd hc' hd' =>
    exact .circleCircle hc hd hc' hd' h1 h2 h3 h4 h5

/-- The step with two circles, where a circle may shrink to its centre. -/
theorem CompassConstructible.step {c d c' d' z : ℂ} (hc : CompassConstructible S c)
    (hd : CompassConstructible S d) (hc' : CompassConstructible S c')
    (hd' : CompassConstructible S d') (hne : c ≠ c') (h : dist z c = dist d c)
    (h' : dist z c' = dist d' c') : CompassConstructible S z := by
  by_cases h1 : c = d
  · rw [h1, dist_self, dist_eq_zero] at h
    exact h ▸ hd
  by_cases h2 : c' = d'
  · rw [h2, dist_self, dist_eq_zero] at h'
    exact h' ▸ hd'
  exact .circleCircle hc hd hc' hd' h1 h2 hne h h'

/-! ### The third vertex of an equilateral triangle -/

/-- The sixth root of unity `1/2 + (√3/2) i`. -/
noncomputable def sixthRoot : ℂ := ⟨1 / 2, √3 / 2⟩

theorem sixthRoot_add_conj : sixthRoot + conj sixthRoot = 1 := by
  apply Complex.ext <;> simp [sixthRoot]
  norm_num

theorem norm_sixthRoot : ‖sixthRoot‖ = 1 := by
  have h : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, normSq_apply]
  simp only [sixthRoot]
  linear_combination h / 4

theorem norm_one_sub_sixthRoot : ‖1 - sixthRoot‖ = 1 := by
  rw [← sixthRoot_add_conj, add_sub_cancel_left, norm_conj, norm_sixthRoot]

theorem sixthRoot_ne_conj : sixthRoot ≠ conj sixthRoot := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  simp only [sixthRoot, conj_im] at h1
  linarith

/-- The two equilateral triangles on a segment. -/
theorem CompassConstructible.equilateral {a b ω : ℂ} (ha : CompassConstructible S a)
    (hb : CompassConstructible S b) (h1 : ‖ω‖ = 1) (h2 : ‖1 - ω‖ = 1) :
    CompassConstructible S (a + ω * (b - a)) := by
  by_cases hab : a = b
  · simpa [hab] using hb
  refine .step ha hb hb ha hab ?_ ?_
  · rw [dist_eq, dist_eq, add_sub_cancel_left, norm_mul, h1, one_mul]
  · rw [dist_eq, dist_eq, show a + ω * (b - a) - b = (1 - ω) * (a - b) by ring, norm_mul, h2,
      one_mul]

/-! ### Carrying a distance -/

/-- Some constructed point is as far from `c` as `d` is from `e`. It is the image of `d` under the
reflection that exchanges `e` and `c`. -/
theorem CompassConstructible.exists_dist_eq {c d e : ℂ} (hc : CompassConstructible S c)
    (hd : CompassConstructible S d) (he : CompassConstructible S e) :
    ∃ f, CompassConstructible S f ∧ dist f c = dist d e := by
  by_cases hce : c = e
  · exact ⟨d, hd, by rw [hce]⟩
  have hne : c - e ≠ 0 := sub_ne_zero.2 hce
  have hne' : conj (c - e) ≠ 0 := (map_ne_zero _).2 hne
  have key (ω : ℂ) (hω : ω + conj ω = 1) :
      dist (c - (c - e) * conj ((d - e) / (c - e))) (e + ω * (c - e)) =
        dist d (e + ω * (c - e)) := by
    have h1 : c - (c - e) * conj ((d - e) / (c - e)) - (e + ω * (c - e)) =
        -(c - e) * conj ((d - (e + ω * (c - e))) / (c - e)) := by
      have h2 : conj ω = 1 - ω := by linear_combination hω
      simp only [map_div₀, map_sub, map_add, map_mul, h2] at hne' ⊢
      field_simp
      ring
    rw [dist_eq, dist_eq, h1, norm_mul, norm_neg, norm_conj, norm_div,
      mul_div_cancel₀ _ (norm_ne_zero_iff.2 hne)]
  have hs : ‖1 - conj sixthRoot‖ = 1 := by
    rw [← norm_conj, map_sub, map_one, conj_conj, norm_one_sub_sixthRoot]
  refine ⟨c - (c - e) * conj ((d - e) / (c - e)),
    .step (he.equilateral hc norm_sixthRoot norm_one_sub_sixthRoot) hd
      (he.equilateral hc (by rw [norm_conj, norm_sixthRoot]) hs) hd ?_
      (key _ sixthRoot_add_conj) (key _ (by rw [conj_conj, add_comm, sixthRoot_add_conj])), ?_⟩
  · intro h
    exact sixthRoot_ne_conj (mul_right_cancel₀ hne (add_left_cancel h))
  · rw [dist_eq, dist_eq, show c - (c - e) * conj ((d - e) / (c - e)) - c =
      -(c - e) * conj ((d - e) / (c - e)) by ring, norm_mul, norm_neg, norm_conj, norm_div,
      mul_div_cancel₀ _ (norm_ne_zero_iff.2 hne)]

/-- **The compass that closes does the work of the one that keeps its opening**: the step with two
circles whose radii are the distances of constructed points. -/
theorem CompassConstructible.rigid {c d e c' d' e' z : ℂ} (hc : CompassConstructible S c)
    (hd : CompassConstructible S d) (he : CompassConstructible S e)
    (hc' : CompassConstructible S c') (hd' : CompassConstructible S d')
    (he' : CompassConstructible S e') (hne : c ≠ c') (h : dist z c = dist d e)
    (h' : dist z c' = dist d' e') : CompassConstructible S z := by
  obtain ⟨f, hf, hfc⟩ := hc.exists_dist_eq hd he
  obtain ⟨f', hf', hfc'⟩ := hc'.exists_dist_eq hd' he'
  exact .step hc hf hc' hf' hne (h.trans hfc.symm) (h'.trans hfc'.symm)

end MohrMascheroni
