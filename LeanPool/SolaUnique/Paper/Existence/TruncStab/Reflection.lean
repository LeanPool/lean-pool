/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Reflection in the Neumann problem

`lem:trunc-stab#reflection`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper.lem_trunc_stab

variable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
  {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
  {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]

private theorem neg_decomposition {μ μd : SignedMeasure ↥(Problem.neumann.carrier Ω)}
    {μp μm : FiniteMeasure ↥(Problem.neumann.carrier Ω)}
    (hd : IsCapacitaryDecomposition p .neumann Ω hΩb μ μd μp μm) :
    IsCapacitaryDecomposition p .neumann Ω hΩb (-μ) (-μd) μm μp := by
  obtain ⟨eq, hd, hs, hpos, hneg⟩ := hd
  refine ⟨?_, ?_, hs.symm, hneg, hpos⟩
  · rw [eq]
    abel
  · intro E hE hpol
    rw [SignedMeasure.totalVariation_neg]
    exact hd E hE hpol

private theorem neg_sobolev {s : ℝ} {hs : 1 ≤ s} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (h : MemSobolev Ω s hs u G) :
    MemSobolev Ω s hs (fun x => -u x) (fun x => -G x) := by
  refine ⟨h.1.neg, h.2.1.neg, ?_⟩
  intro i φ hφ hc hsupp
  obtain ⟨i₁, i₂, eq⟩ := h.2.2 i φ hφ hc hsupp
  refine ⟨?_, ?_, ?_⟩
  · simp only [neg_mul]
    exact i₁.neg
  · simp only [Pi.neg_apply, neg_mul]
    exact i₂.neg
  · simp only [Pi.neg_apply, neg_mul, integral_neg, eq]

private theorem neg_qc {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : IsQuasiContinuousOn p S f) : IsQuasiContinuousOn p S (fun x => -f x) := by
  intro ε hε
  obtain ⟨G, ho, hc, hcont⟩ := h ε hε
  exact ⟨G, ho, hc, hcont.neg⟩

omit [Fact (1 ≤ p)] in
private theorem neg_value (w : SobolevSpace Ω p) :
    (-w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => -w.value x :=
  Lp.coeFn_neg w.value

private theorem neg_rep {w : SobolevSpace Ω p} {f : (Fin n → ℝ) → ℝ}
    (h : IsQuasiRepOn p .neumann Ω hΩb hΩL w f) :
    IsQuasiRepOn p .neumann Ω hΩb hΩL (-w) (fun x => -f x) := by
  refine ⟨neg_qc h.1, ?_, ?_⟩
  · exact h.2.1.neg.trans (neg_value w).symm
  intro W F hW hF
  have he : (-W).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value := by
    filter_upwards [ae_restrict_of_ae (μ := volume) (show
        (-W).value =ᵐ[volume] fun x => -W.value x by simpa using neg_value W),
      hW, neg_value w] with x hx h1 h2
    rw [hx, h1, h2, neg_neg]
  have hr : IsQuasiContinuousRep p (-W) (fun x => -F x) := by
    refine ⟨neg_qc hF.1, hF.2.neg.trans ?_⟩
    change (fun x => -W.value x) =ᵐ[volume] (-W).value
    simpa using (neg_value W).symm
  have hh := h.2.2 (-W) (fun x => -F x) he hr
  simpa only [QuasiEverywhereOn, neg_eq_iff_eq_neg] using hh

private theorem trunc_neg_eq (k : ℝ) (hk : 0 < k) (t : ℝ) :
    trunc k hk (-t) = -trunc k hk t := by
  unfold trunc
  rcases le_total t (-k) with h | h
  · rw [min_eq_right (by linarith : k ≤ -t), max_eq_right (by linarith : -k ≤ k),
      min_eq_left (by linarith : t ≤ k), max_eq_left h, neg_neg]
  rcases le_total t k with h' | h'
  · rw [min_eq_left (by linarith : -t ≤ k), max_eq_right (by linarith : -k ≤ -t),
      min_eq_left h', max_eq_right h]
  · rw [min_eq_left (by linarith : -t ≤ k), max_eq_left (by linarith : -t ≤ -k),
      min_eq_right h', max_eq_right (by linarith : -k ≤ k)]

private theorem reflected_energy (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (x z : Fin n → ℝ) : dot (conjugateField b x (-z)) (-z) = dot (b x z) z := by
  simp [conjugateField, dot]

/-- `lem:trunc-stab#reflection`. For each solution the conjugate
problem has the reflected solution, with the two concentrated measures interchanged. -/
theorem reflection (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_hb : IsCenteredField Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (u : (Fin n → ℝ) → ℝ)
    (hu : IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ ℒ u) :
    IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn
      (conjugateField b) (-μ) (-ℒ) (fun x => -u x) := by
  obtain ⟨hm, G, ut, μd, μp, μm, hd, hs, ht, hq, h4, h5p, h5m⟩ := hu
  refine ⟨hm.neg, fun x => -G x, fun x => -ut x, -μd, μm, μp, neg_decomposition hd,
    fun s h1 h2 => neg_sobolev (hs s h1 h2), ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨w, hw⟩ := ht k hk
    refine ⟨-w, ?_⟩
    filter_upwards [neg_value w, hw] with x hx hy
    rw [hx, hy, trunc_neg_eq]
  · intro k hk w hw
    have hv : (-w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => trunc k hk (u x) := by
      filter_upwards [neg_value w, hw] with x hx hy
      rw [hx, hy, trunc_neg_eq, neg_neg]
    simpa only [neg_neg, trunc_neg_eq] using neg_rep (hq k hk (-w) hv)
  · rintro f ⟨K, hK⟩ hc η hη v hv ηt hηt
    have hl : LipschitzWith K (fun t => f (-t)) := by
      intro x y
      simpa only [edist_neg_neg] using hK (-x) (-y)
    have hcomp : HasCompactSupport (fun t => f (-t)) :=
      hc.comp_homeomorph (Homeomorph.neg ℝ)
    obtain ⟨hi, hj, eq⟩ := h4 (fun t => f (-t)) ⟨K, hl⟩ hcomp η hη v hv ηt hηt
    refine ⟨?_, hj.neg_vectorMeasure, ?_⟩
    · simp only [conjugateField, neg_neg, dot_neg_left]
      exact hi.neg
    · rw [VectorMeasure.integral_neg_vectorMeasure, neg_apply]
      simp only [conjugateField, neg_neg, dot_neg_left, integral_neg, eq, neg_add]
  · simpa only [reflected_energy] using h5m
  · simpa only [reflected_energy, neg_neg] using h5p

end PLaplace.Paper.lem_trunc_stab

end
