/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.PolarCrossIncidence

/-! # Exact half-open rectangle counts by threshold potentials
This module depends on crossed orthogonality only. The physical unit-potential
construction is logically independent of the counting argument. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators
namespace Theorie.Reseaux

/-- Indicator of a closed lower threshold, viewed as a real potential. -/
noncomputable def thresholdIndicator (s a : ℝ) : ℝ := if a ≤ s then 1 else 0

/-- The difference of ordered threshold indicators detects a half-open interval. -/
theorem thresholdIndicator_sub_of_le {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    thresholdIndicator s a - thresholdIndicator s b =
      (if a ≤ s ∧ s < b then 1 else 0) := by
  by_cases ha : a ≤ s
  · by_cases hb : b ≤ s
    · simp [thresholdIndicator, ha, hb, not_lt_of_ge hb]
    · simp [thresholdIndicator, ha, hb, lt_of_not_ge hb]
  · have hb : ¬ b ≤ s := fun h => ha (hab.trans h)
    simp [thresholdIndicator, ha, hb]

/-- Aligned increasing intervals give a product of two membership indicators. -/
theorem thresholdIndicator_mul_of_le {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (x y : ℝ) :
    (thresholdIndicator y a - thresholdIndicator y b) *
      (thresholdIndicator x c - thresholdIndicator x d) =
      (if a ≤ y ∧ y < b ∧ c ≤ x ∧ x < d then 1 else 0) := by
  rw [thresholdIndicator_sub_of_le hab, thresholdIndicator_sub_of_le hcd]
  by_cases ha : a ≤ y <;> by_cases hb : y < b <;>
    by_cases hc : c ≤ x <;> by_cases hd : x < d <;> simp [ha, hb, hc, hd]

/-- Reversing both pairs of endpoints leaves the threshold product unchanged. -/
theorem thresholdIndicator_mul_reverse (a b c d x y : ℝ) :
    (thresholdIndicator y a - thresholdIndicator y b) *
      (thresholdIndicator x c - thresholdIndicator x d) =
    (thresholdIndicator y b - thresholdIndicator y a) *
      (thresholdIndicator x d - thresholdIndicator x c) := by ring

/-- Equal gradients give a positive indicator even for negative signed currents. -/
theorem thresholdIndicator_mul_of_gradient_eq {a b c d : ℝ} (h : a - b = c - d)
    (x y : ℝ) :
    (thresholdIndicator y a - thresholdIndicator y b) *
      (thresholdIndicator x c - thresholdIndicator x d) =
      (if min a b ≤ y ∧ y < max a b ∧ min c d ≤ x ∧ x < max c d then 1 else 0) := by
  rcases le_total a b with hab | hba
  · have hcd : c ≤ d := by linarith
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd]
    exact thresholdIndicator_mul_of_le hab hcd x y
  · have hdc : d ≤ c := by linarith
    rw [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc,
      thresholdIndicator_mul_reverse a b c d x y]
    exact thresholdIndicator_mul_of_le hba hdc x y

variable {V U E : Type*}

/-- Half-open rectangle associated to one edge, possibly empty. -/
def Network.HalfOpenContains (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (x y : ℝ) (e : E) : Prop :=
    min (p (G.tail e)) (p (G.head e)) ≤ y ∧
      y < max (p (G.tail e)) (p (G.head e)) ∧
    min (q (D.tail e)) (q (D.head e)) ≤ x ∧
      x < max (q (D.tail e)) (q (D.head e))

/-- The side length defined by unordered endpoints is the absolute current. -/
theorem Network.max_sub_min_eq_abs_current (G : Network V E) (p : V → ℝ) (e : E) :
    max (p (G.tail e)) (p (G.head e)) - min (p (G.tail e)) (p (G.head e)) =
      |G.current p e| := by
  unfold Network.current
  rcases le_total (p (G.tail e)) (p (G.head e)) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Zero-current edges contribute no half-open rectangle. -/
theorem Network.not_halfOpenContains_of_current_zero (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (x y : ℝ) (e : E) (h : G.current p e = 0) :
    ¬ G.HalfOpenContains D p q x y e := by
  intro he
  have hz := G.max_sub_min_eq_abs_current p e
  rw [h, abs_zero] at hz
  change min (p (G.tail e)) (p (G.head e)) ≤ y ∧
      y < max (p (G.tail e)) (p (G.head e)) ∧ _ at he
  have hlow := he.1
  have hhigh := he.2.1
  linarith only [hz, hlow, hhigh]

/-- Pointwise threshold product for one edge. -/
theorem Network.threshold_current_product (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p) (x y : ℝ) (e : E) :
    G.current (fun v => thresholdIndicator y (p v)) e *
      D.current (fun z => thresholdIndicator x (q z)) e =
      @ite ℝ (G.HalfOpenContains D p q x y e)
        (Classical.propDecidable _) 1 0 := by
  classical
  have he := (congrFun h e).symm
  unfold Network.current at he ⊢
  have hh := thresholdIndicator_mul_of_gradient_eq he x y
  by_cases hm : G.HalfOpenContains D p q x y e
  · rw [ite_eq_left hm]
    have hm' : min (p (G.tail e)) (p (G.head e)) ≤ y ∧
        y < max (p (G.tail e)) (p (G.head e)) ∧
        min (q (D.tail e)) (q (D.head e)) ≤ x ∧
        x < max (q (D.tail e)) (q (D.head e)) := hm
    simpa only [ite_eq_left hm'] using hh
  · rw [ite_eq_right hm]
    have hm' : ¬ (min (p (G.tail e)) (p (G.head e)) ≤ y ∧
        y < max (p (G.tail e)) (p (G.head e)) ∧
        min (q (D.tail e)) (q (D.head e)) ≤ x ∧
        x < max (q (D.tail e)) (q (D.head e))) := hm
    simpa only [ite_eq_right hm'] using hh

/-- Exact real-valued sum of edge membership indicators. -/
theorem Network.halfOpen_indicator_sum [Finite V] [Finite U] [Fintype E]
    (G : Network V E) (D : Network U E) (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p)
    (H W : ℝ) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0) (x y : ℝ) :
    (∑ e : E, @ite ℝ (G.HalfOpenContains D p q x y e)
      (Classical.propDecidable _) 1 0) =
      (if 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < H then 1 else 0) := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  have hsum : (∑ e : E, @ite ℝ (G.HalfOpenContains D p q x y e)
      (Classical.propDecidable _) 1 0) =
      ∑ e : E, G.current (fun v => thresholdIndicator y (p v)) e *
        D.current (fun z => thresholdIndicator x (q z)) e := by
    apply Finset.sum_congr rfl
    intro e _
    exact (G.threshold_current_product D p q h x y e).symm
  rw [hsum, G.polar_sum_current_mul_current D t b r l ho]
  change (thresholdIndicator y (p t) - thresholdIndicator y (p b)) *
    (thresholdIndicator x (q r) - thresholdIndicator x (q l)) = _
  rw [ht, hb, hr, hl, thresholdIndicator_mul_reverse H 0 W 0 x y,
    thresholdIndicator_mul_of_le hH hW]
  by_cases hx : 0 ≤ x <;> by_cases hx' : x < W <;>
    by_cases hy : 0 ≤ y <;> by_cases hy' : y < H <;> simp [hx, hx', hy, hy']

/-- Natural cardinal of all indexed pieces containing a point. -/
noncomputable def Network.halfOpenCount [Fintype E] (G : Network V E) (D : Network U E)
    (p : V → ℝ) (q : U → ℝ) (x y : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (G.HalfOpenContains D p q x y)).card

/-- Exact cardinal count, including points lying on coordinate thresholds. -/
theorem Network.halfOpenCount_eq [Finite V] [Finite U] [Fintype E]
    (G : Network V E) (D : Network U E) (t b : V) (r l : U)
    (ho : (G.addPolarEdge t b).IncidenceOrthogonal (D.addPolarEdge l r))
    (p : V → ℝ) (q : U → ℝ) (h : D.current q = G.current p)
    (H W : ℝ) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (ht : p t = H) (hb : p b = 0) (hr : q r = W) (hl : q l = 0) (x y : ℝ) :
    G.halfOpenCount D p q x y =
      (if 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < H then 1 else 0) := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite V
  have hs := G.halfOpen_indicator_sum D t b r l ho p q h H W hH hW ht hb hr hl x y
  rw [← Finset.sum_filter] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  unfold Network.halfOpenCount
  by_cases hp : 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < H
  · rw [ite_eq_left hp] at hs ⊢
    exact_mod_cast hs
  · rw [ite_eq_right hp] at hs ⊢
    exact_mod_cast hs

/-- A point covered by a piece cannot be outside when the count has its polar value. -/
theorem Network.halfOpenContains_inside_of_count [Fintype E]
    (G : Network V E) (D : Network U E) (p : V → ℝ) (q : U → ℝ)
    (W H x y : ℝ) (e : E)
    (hc : G.halfOpenCount D p q x y =
      (if 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < H then 1 else 0))
    (he : G.HalfOpenContains D p q x y e) : 0 ≤ x ∧ x < W ∧ 0 ≤ y ∧ y < H := by
  classical
  by_contra hn
  rw [ite_eq_right hn] at hc
  change (Finset.univ.filter (G.HalfOpenContains D p q x y)).card = 0 at hc
  have hm : e ∈ Finset.univ.filter (G.HalfOpenContains D p q x y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  rw [Finset.card_eq_zero.mp hc] at hm
  simp at hm

/-- Cardinal one is precisely unique membership among the indexed edges. -/
theorem Network.existsUnique_halfOpenContains_of_count_one [Fintype E]
    (G : Network V E) (D : Network U E) (p : V → ℝ) (q : U → ℝ)
    (x y : ℝ) (hc : G.halfOpenCount D p q x y = 1) :
    ∃! e : E, G.HalfOpenContains D p q x y e := by
  classical
  change (Finset.univ.filter (G.HalfOpenContains D p q x y)).card = 1 at hc
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
  refine ⟨e, ?_, ?_⟩
  · have hm : e ∈ Finset.univ.filter (G.HalfOpenContains D p q x y) := by rw [he]; simp
    exact (Finset.mem_filter.mp hm).2
  · intro j hj
    have hm : j ∈ Finset.univ.filter (G.HalfOpenContains D p q x y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [he] at hm
    simpa using hm

end Theorie.Reseaux
