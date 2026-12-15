/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.ScalarFiberDerivative
public import LeanPool.Hilbert16.Proof.Analysis.UniformPositiveLinearControl

/-! # Restricting a composition of positive smooth scalar germs
Source: manuscript §2.4, lines 269–280, the two regular incoming factors.
-/

@[expose] public section

open Set
open scoped ContDiff
namespace Hilbert16

/-- Two smooth centered scalar families with positive nominal derivatives compose
on a smaller signed product. Positive inputs enter the positive part of the second
map's domain. Source: manuscript §2.4, lines 269–280. Apply the mean value estimate
`uniformPositiveLinearControl`, then continuity at the origin to restrict the signed
image. The chain rule gives smoothness and the positive product derivative. -/
theorem positiveGermComposition
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (U V : Set Q) (p₀ : Q) (R S : ℝ) (f g : Q → ℝ → ℝ)
    (hU : IsOpen U) (hV : IsOpen V) (hpU : p₀ ∈ U) (hpV : p₀ ∈ V)
    (hR : 0 < R) (hS : 0 < S)
    (hf : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ f z.1 z.2) (U ×ˢ Ioo (-R) R))
    (hg : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 z.2) (V ×ˢ Ioo (-S) S))
    (hf0 : ∀ p ∈ U, f p 0 = 0) (hg0 : ∀ p ∈ V, g p 0 = 0)
    (hfd : 0 < deriv (f p₀) 0) (hgd : 0 < deriv (g p₀) 0) :
    ∃ (W : Set Q) (r : ℝ), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ U ∩ V ∧
      0 < r ∧ r ≤ R ∧
      ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ g z.1 (f z.1 z.2)) (W ×ˢ Ioo (-r) r) ∧
      (∀ p ∈ W, g p (f p 0) = 0) ∧
      0 < deriv (fun x ↦ g p₀ (f p₀ x)) 0 ∧
      (∀ p ∈ W, ∀ x ∈ Ioo (-r) r, f p x ∈ Ioo (-S) S) ∧
      (∀ p ∈ W, ∀ x ∈ Ioo 0 r, 0 < f p x) := by
  have hbase : (p₀, (0 : ℝ)) ∈ U ×ˢ Ioo (-R) R :=
    ⟨hpU, neg_neg_of_pos hR, hR⟩
  obtain ⟨hdf, hcf⟩ := scalarFiberDerivative _ _ (hU.prod isOpen_Ioo) (hf.of_le (by simp))
  obtain ⟨hdg, _⟩ := scalarFiberDerivative _ _ (hV.prod isOpen_Ioo) (hg.of_le (by simp))
  obtain ⟨W₀, r₀, M, hW₀, hpW₀, hW₀U, hr₀, hr₀R, _, hbound⟩ :=
    uniformPositiveLinearControl U p₀ R f (fun p x ↦ deriv (f p) x) hU hpU hR
      (fun p hp x hx ↦ hdf (p, x) ⟨hp, hx⟩) hf0
      (hcf.continuousAt ((hU.prod isOpen_Ioo).mem_nhds hbase)) hfd
  have hnear : {z : Q × ℝ | f z.1 z.2 ∈ Ioo (-S) S} ∈ nhds (p₀, 0) :=
    (hf.continuousOn.continuousAt ((hU.prod isOpen_Ioo).mem_nhds hbase))
      (isOpen_Ioo.mem_nhds (by change f p₀ 0 ∈ Ioo (-S) S; rw [hf0 p₀ hpU]; exact
        ⟨neg_neg_of_pos hS, hS⟩))
  obtain ⟨Wp, J, hWp, hpWp, hJ, h0J, hprod⟩ := mem_nhds_prod_iff'.mp hnear
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds h0J)
  let W := Wp ∩ (W₀ ∩ V)
  let r := min δ r₀
  have hr : 0 < r := lt_min hδ hr₀
  have hrR : r ≤ R := (min_le_right _ _).trans hr₀R
  have hsub : W ×ˢ Ioo (-r) r ⊆ U ×ˢ Ioo (-R) R := by
    intro z hz
    exact ⟨hW₀U hz.1.2.1, lt_of_le_of_lt (neg_le_neg hrR) hz.2.1,
      hz.2.2.trans_le hrR⟩
  have hmap (p : Q) (hp : p ∈ W) (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      f p x ∈ Ioo (-S) S := by
    apply hprod (show (p, x) ∈ Wp ×ˢ J from ⟨hp.1, ?_⟩)
    apply hδJ
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (abs_lt.mpr hx).trans_le (min_le_left δ r₀)
  refine ⟨W, r, hWp.inter (hW₀.inter hV), ⟨hpWp, hpW₀, hpV⟩,
    (fun p hp ↦ ⟨hW₀U hp.2.1, hp.2.2⟩), hr, hrR, ?_, ?_, ?_, hmap, ?_⟩
  · exact hg.comp (contDiffOn_fst.prodMk (hf.mono hsub))
      (fun z hz ↦ ⟨hz.1.2.2, hmap z.1 hz.1 z.2 hz.2⟩)
  · intro p hp
    rw [hf0 p (hW₀U hp.2.1), hg0 p hp.2.2]
  · have hdg0 := hdg (p₀, 0) ⟨hpV, neg_neg_of_pos hS, hS⟩
    have hdg' : HasDerivAt (g p₀) (deriv (g p₀) 0) (f p₀ 0) := by
      simpa only [hf0 p₀ hpU] using hdg0
    change 0 < deriv (g p₀ ∘ f p₀) 0
    rw [(hdg'.comp 0 (hdf (p₀, 0) hbase)).deriv]
    exact mul_pos hgd hfd
  · intro p hp x hx
    exact (hbound p hp.2.1 x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩).1

end Hilbert16
