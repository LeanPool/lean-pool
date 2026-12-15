/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorCoarse.Regularity
public import LeanPool.FPPFluctuations.Lattice.CorContact.Defs
import LeanPool.FPPFluctuations.Lattice.CorContact.Measurable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The last failed coarse test and the integrated decomposition of contact mass. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corCount_ae_largest_failure {P : Measure (Config 1)}
    {μ : PtNorm 1} {k N : ℤ} {ε C₀ B c : ℝ} {K₀ r₀ : ℕ}
    (hB : 0 ≤ B) (hc : 0 < c)
    (htail : ∀ p : Vertex 1, corInStrip k 0 N p → ∀ r : ℕ, r₀ ≤ r →
      P {ω | ¬corCoarse μ k N ε C₀ K₀ ω p r} ≤ ENNReal.ofReal (B * Real.exp (-(c * r)))) :
    ∀ᵐ ω ∂P, ∀ p : Vertex 1, corInStrip k 0 N p → ∀ j : ℕ,
      corRegularAbove μ k N ε C₀ K₀ ω p (2 ^ j) ∨
      ∃ i : ℕ, ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ (j + i)) ∧
        corRegularAbove μ k N ε C₀ K₀ ω p (2 * 2 ^ (j + i)) := by
  classical
  apply ae_all_iff.mpr
  intro p
  by_cases hp : corInStrip k 0 N p
  · let E (j : ℕ) := {ω | ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ (j + r₀))}
    let g (j : ℕ) := B * Real.exp (-(c * (j : ℝ)))
    have hg : Summable g := by
      have he := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
      simpa only [g, mul_comm _ (-c), neg_mul] using he.mul_left B
    have hsum : (∑' j, P (E j)) ≤ ENNReal.ofReal (∑' j, g j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hB (Real.exp_nonneg _)) hg]
      apply tsum_le_tsum
      intro j
      have hrad : j + r₀ ≤ 2 ^ (j + r₀) := (j + r₀).lt_two_pow_self.le
      refine (htail p hp _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hj : (j : ℝ) ≤ ((2 ^ (j + r₀) : ℕ) : ℝ) := by
        exact_mod_cast (show j ≤ 2 ^ (j + r₀) by omega)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hj hc.le))) hB
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum)]
      with ω hω _ j
    by_cases hreg : corRegularAbove μ k N ε C₀ K₀ ω p (2 ^ j)
    · exact Or.inl hreg
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hω
    have hpass (l : ℕ) (hl : j₀ + r₀ ≤ l) : corCoarse μ k N ε C₀ K₀ ω p (2 ^ l) := by
      have h := hj₀ (l - r₀) (by omega)
      have hshift : l - r₀ + r₀ = l := by omega
      simpa only [E, hshift, mem_ofPred_eq, not_not] using h
    let B₀ := (Finset.range (j₀ + r₀)).filter fun l => ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ l)
    have hB₀ (l : ℕ) (hl : ¬corCoarse μ k N ε C₀ K₀ ω p (2 ^ l)) : l ∈ B₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (not_le.mp fun h => hl (hpass l h)), hl⟩
    change ¬ (∀ l : ℕ, 2 ^ j ≤ 2 ^ l → corCoarse μ k N ε C₀ K₀ ω p (2 ^ l)) at hreg
    push Not at hreg
    obtain ⟨l, hjl, hl⟩ := hreg
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image B₀ id ⟨l, hB₀ l hl⟩
    have hjm : j ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hjl |>.trans
      (hmax l (hB₀ l hl))
    refine Or.inr ⟨m - j, ?_⟩
    rw [show j + (m - j) = m by omega]
    refine ⟨(Finset.mem_filter.mp hm).2, fun t ht => ?_⟩
    have he : 2 * 2 ^ m = (2 : ℕ) ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
    rw [he] at ht
    have hmt := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ht
    by_contra ht'
    exact (not_le.mpr hmt) (hmax t (hB₀ t ht'))
  · exact Eventually.of_forall fun _ h => (hp h).elim

theorem corCount_measurable_contact_region (k N : ℤ) (S T : Finset ℤ) (G H f : ℤ → ℝ)
    (h : ℝ) (p : Vertex 1) {A : Set (Config 1)} (hA : MeasurableSet A) :
    MeasurableSet {z : ℝ × Config 1 | corContact k N S T G H f h z.1 z.2 p ∧ z.2 ∈ A} :=
  (measurable_prodMk_left (measurableSet_corContact k N S T G H f p)).inter
    (measurable_snd hA)

private theorem corCount_measurable_count_kernel {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {E : Vertex 1 → Set (ℝ × Config 1)} (hE : ∀ p, MeasurableSet (E p)) :
    Measurable (fun c : ℝ => ∑' p, P {ω | (c, ω) ∈ E p}) :=
  Measurable.tsum fun p => measurable_measure_prodMk_left (hE p)

/-- Integrate a cover by three regular regions and a countable collection of coarse failures. -/
theorem corCount_lintegral_cover_le {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {k N : ℤ} {S T : Finset ℤ} {G H f : ℤ → ℝ} {h : ℝ}
    (E₁ E₂ E₃ : Vertex 1 → Set (ℝ × Config 1)) (E₄ : ℕ → Vertex 1 → Set (ℝ × Config 1))
    (hE₁ : ∀ p, MeasurableSet (E₁ p)) (hE₂ : ∀ p, MeasurableSet (E₂ p))
    (hE₃ : ∀ p, MeasurableSet (E₃ p)) (hE₄ : ∀ i p, MeasurableSet (E₄ i p))
    (hcover : ∀ᵐ ω ∂P, ∀ (c : ℝ) (p : Vertex 1),
      corContact k N S T G H f h c ω p →
        (c, ω) ∈ E₁ p ∨ (c, ω) ∈ E₂ p ∨ (c, ω) ∈ E₃ p ∨ ∃ i, (c, ω) ∈ E₄ i p) :
    corContactMass P k N S T G H f h ≤
      (∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | (c, ω) ∈ E₁ p}) +
      (∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | (c, ω) ∈ E₂ p}) +
      (∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | (c, ω) ∈ E₃ p}) +
      ∑' i : ℕ, ∫⁻ c : ℝ, ∑' p : Vertex 1, P {ω | (c, ω) ∈ E₄ i p} := by
  let m (E : Vertex 1 → Set (ℝ × Config 1)) (c : ℝ) (p : Vertex 1) := P {ω | (c, ω) ∈ E p}
  have hm (c : ℝ) (p : Vertex 1) :
      P {ω | corContact k N S T G H f h c ω p} ≤
        m E₁ c p + m E₂ c p + m E₃ c p + ∑' i, m (E₄ i) c p := by
    refine (measure_mono_ae (t := ({ω | (c, ω) ∈ E₁ p} ∪ {ω | (c, ω) ∈ E₂ p} ∪
      {ω | (c, ω) ∈ E₃ p}) ∪ ⋃ i, {ω | (c, ω) ∈ E₄ i p}) ?_).trans ?_
    · filter_upwards [hcover] with ω hw hp
      rcases hw c p hp with h₁ | h₂ | h₃ | ⟨i, hi⟩
      · exact Or.inl (Or.inl (Or.inl h₁))
      · exact Or.inl (Or.inl (Or.inr h₂))
      · exact Or.inl (Or.inr h₃)
      · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    · exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
        (measure_iUnion_le _))
  have h₁ := corCount_measurable_count_kernel (P := P) hE₁
  have h₂ := corCount_measurable_count_kernel (P := P) hE₂
  have h₃ := corCount_measurable_count_kernel (P := P) hE₃
  have h₄ i := corCount_measurable_count_kernel (P := P) (hE₄ i)
  calc
    _ ≤ ∫⁻ c : ℝ, (∑' p, m E₁ c p) + (∑' p, m E₂ c p) + (∑' p, m E₃ c p) +
        ∑' i, ∑' p, m (E₄ i) c p := by
      apply lintegral_mono
      intro c
      simp only [← tsum_add]
      rw [tsum_comm (f := fun i p => m (E₄ i) c p), ← tsum_add]
      exact tsum_le_tsum (hm c)
    _ = _ := by
      have hsum₃ := lintegral_add_left (μ := volume) (h₁.add h₂)
        (fun c => ∑' p : Vertex 1, m E₃ c p)
      have hsum₂ := lintegral_add_left (μ := volume) h₁ (fun c => ∑' p : Vertex 1, m E₂ c p)
      refine (lintegral_add_left ((h₁.add h₂).add h₃) (fun c => ∑' i, ∑' p, m (E₄ i) c p)).trans ?_
      congr 1
      · exact hsum₃.trans (congrArg (· + _) hsum₂)
      · exact lintegral_tsum (fun i => (h₄ i).aemeasurable)

end FPPLattice
