/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109SubdivisionNativeChart

/-! Each guard using at most two named path labels has a positive
all-length witness if it has an exact witness on the two-edge seed. -/

@[expose] public section

open Matrix Filter C109CycleReduction C109IsolatedIncidence
open C109MarkPositions C109SubdivisionGraph C109SubdivisionTransfer
open C109PhysicalReadout CXS61.SharedRankOneCycles
open scoped Topology BigOperators

namespace C109LocalWitnessLift

noncomputable section

/-- The labels in any local guard consist of the anchors and at most two
independently named path marks. -/
abbrev Scope (t : ℕ) := Edge (Fin t)

/-- The three response matrices `A`, `B`, and `Z` on the local control labels. -/
abbrev Values (t : ℕ) :=
  Matrix (Scope t) (Scope t) ℝ × Matrix (Scope t) (Scope t) ℝ × Matrix (Scope t) (Scope t) ℝ

variable {n t : ℕ}

/-- Embed the local labels by fixing the anchors and selecting the marked path edges. -/
def embed (s : Fin t ↪ Path n) : Scope t ↪ Control n :=
  Function.Embedding.sumMap (Function.Embedding.refl _) s

/-- Restrict the physical response matrices to the anchors and marked path edges. -/
def values (s : Fin t ↪ Path n) (x : Model n (n + 3) (Control n)) : Values t :=
  ((A x).submatrix (embed s) (embed s), (B x).submatrix (embed s) (embed s),
    (Z x).submatrix (embed s) (embed s))

/-- Each guard has its own positive witness. The selected current and
potential brackets may both be used by the local normalized entries. -/
def Witness (s : Fin t ↪ Path n) (P : Values t → ℝ) : Prop :=
  ∃ f r : Control n → ℝ, ∃ (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e),
    let x := isolated n f r hf hr
    (∀ e : Scope t, signal (j x) (h x) (embed s e) ≠ 0) ∧ P (values s x) ≠ 0

private theorem positive_point (g : ℝ → ℝ) (hg : ContinuousAt g 0) (h₀ : g 0 ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ g ε ≠ 0 := by
  have he : {ε | g ε ≠ 0} ∈ 𝓝 (0 : ℝ) := hg.eventually_ne h₀
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d / 2, by positivity, hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

private theorem transported_embed (left : Bool) (i : Path n) (s : Fin t ↪ Path n)
    (e : Scope t) : embed (s.trans (pathMap left i)) e = edgeMap left i (embed s e) := by
  cases e <;> rfl

/-- Any fixed continuous function of the carried entries, nonzero in the
original scope, remains nonzero for some strict positive physical subdivision. -/
theorem step (left : Bool) (i : Path n) (s : Fin t ↪ Path n) (P : Values t → ℝ)
    (hP : Continuous P) (hw : Witness s P) :
    Witness (s.trans (pathMap left i)) P := by
  obtain ⟨f,r,hf,hr,hsig,hval⟩ := hw
  let x := isolated n f r hf hr
  let e : Scope t ↪ Control n := embed s
  let ext : ℝ → Values t := fun ε ↦
    (fun j k ↦ C109SubdivisionNativeChart.A left i f r ε (e j) (e k),
      fun j k ↦ C109SubdivisionNativeChart.B left i f r ε (e j) (e k),
      fun j k ↦ C109SubdivisionNativeChart.Z left i f r ε (e j) (e k))
  let sj : ℝ → Scope t → ℝ := fun ε j ↦ C109SubdivisionNativeChart.j left i f r ε (e j)
  let sh : ℝ → Scope t → ℝ := fun ε j ↦ C109SubdivisionNativeChart.h left i f r ε (e j)
  have h0 : ext 0 = values s x := by
    apply Prod.ext
    · funext j k
      exact (C109SubdivisionNativeChart.values_zero left i f r hf hr (e j) (e k)).1
    · apply Prod.ext
      · funext j k
        exact (C109SubdivisionNativeChart.values_zero left i f r hf hr (e j) (e k)).2.1
      · funext j k
        exact (C109SubdivisionNativeChart.values_zero left i f r hf hr (e j) (e k)).2.2.2.2
  have hs0 (k : Scope t) : sj 0 k * sh 0 k ≠ 0 := by
    have hv := C109SubdivisionNativeChart.values_zero left i f r hf hr (e k) (e k)
    change C109SubdivisionNativeChart.j left i f r 0 (e k) *
      C109SubdivisionNativeChart.h left i f r 0 (e k) ≠ 0
    rw [hv.2.2.1,hv.2.2.2.1]
    exact hsig k
  have hct (j k : Scope t) :=
    C109SubdivisionNativeChart.continuous_at_zero left i f r hf hr (e j) (e k)
  have ext_cont : ContinuousAt ext 0 := by
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro j
      apply continuousAt_pi.mpr
      intro k
      exact (hct j k).1
    · apply ContinuousAt.prodMk
      · apply continuousAt_pi.mpr
        intro j
        apply continuousAt_pi.mpr
        intro k
        exact (hct j k).2.1
      · apply continuousAt_pi.mpr
        intro j
        apply continuousAt_pi.mpr
        intro k
        exact (hct j k).2.2.2.2 (mul_ne_zero_iff.mp (hs0 j)).1 (mul_ne_zero_iff.mp (hs0 k)).2
  let Q (ε : ℝ) := ∏ k : Scope t, sj ε k * sh ε k
  have hQ : ContinuousAt Q 0 := by
    apply tendsto_finsetProd
    intro j _
    exact (hct j j).2.2.1.mul (hct j j).2.2.2.1
  have hQ0 : Q 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hs0 j)
  have hp0 : P (ext 0) ≠ 0 := by rw [h0]; exact hval
  obtain ⟨ε,hε,hn⟩ := positive_point (fun ε ↦ P (ext ε) * Q ε)
    ((hP.continuousAt.comp ext_cont).mul hQ) (mul_ne_zero hp0 hQ0)
  have hnP := (mul_ne_zero_iff.mp hn).1
  have hnQ := (mul_ne_zero_iff.mp hn).2
  let y := enlarged left i x ε hε
  let g := edgeMap left i
  let a := s.trans (pathMap left i)
  have hh (j k : Scope t) := C109SubdivisionNativeChart.values_positive left i x ε hε (e j) (e k)
  have hdata : ext ε = values a y := by
    apply Prod.ext
    · funext j k
      simpa only [ext, values, Matrix.submatrix_apply, a, transported_embed, e, x, y, isolated]
        using (hh j k).1
    · apply Prod.ext
      · funext j k
        simpa only [ext, values, Matrix.submatrix_apply, a, transported_embed, e, x, y, isolated]
          using (hh j k).2.1
      · funext j k
        simpa only [ext, values, Matrix.submatrix_apply, a, transported_embed, e, x, y, isolated]
          using (hh j k).2.2.2.2
  refine ⟨y.f,y.r,y.hf,y.hr,?_,?_⟩
  · intro j
    have hz := Finset.prod_ne_zero_iff.mp hnQ j (Finset.mem_univ j)
    change sj ε j * sh ε j ≠ 0 at hz
    change C109SubdivisionNativeChart.j left i x.f x.r ε (e j) *
      C109SubdivisionNativeChart.h left i x.f x.r ε (e j) ≠ 0 at hz
    rw [(hh j j).2.2.1,(hh j j).2.2.2.1] at hz
    change signal (C109PhysicalReadout.j y) (C109PhysicalReadout.h y)
      (embed (s.trans (pathMap left i)) j) ≠ 0
    rw [transported_embed]
    exact hz
  · rw [hdata] at hnP
    exact hnP

/-- Start from any embedding into the two-edge core. Repeatedly remove an
unmarked half from the target label set to derive the witness for any length. -/
theorem every_length (P : Values t → ℝ) (hP : Continuous P) (ht : t ≤ 2)
    (base : ∀ s : Fin t ↪ Path 0, Witness s P) (n : ℕ) (s : Fin t ↪ Path n) :
    Witness s P := by
  induction n with
  | zero => exact base s
  | succ n ih =>
    let Q : Finset (Path (n + 1)) := Finset.univ.image s
    have hc : Q.card ≤ 2 := by
      have h := Finset.card_image_of_injective (Finset.univ : Finset (Fin t)) s.injective
      simpa [Q,h] using ht
    obtain ⟨i,g, hg,hr⟩ := retain_marks Q hc
    have hex (j : Fin t) : ∃ k : Path n, g k = s j :=
      hr (s j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)
    let pred : Fin t → Path n := fun j ↦ Classical.choose (hex j)
    have hp (j : Fin t) : g (pred j) = s j := Classical.choose_spec (hex j)
    let e : Fin t ↪ Path n := ⟨pred, fun a b h ↦ s.injective (by rw [← hp a,← hp b,h])⟩
    have hs : e.trans g = s := by
      apply Function.Embedding.ext
      exact hp
    have he := ih e
    rcases hg with rfl | rfl
    · rw [← hs]
      exact step true i e P hP he
    · rw [← hs]
      exact step false i e P hP he

end

end C109LocalWitnessLift

end
