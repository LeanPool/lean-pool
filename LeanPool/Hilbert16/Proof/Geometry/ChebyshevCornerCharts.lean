/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevFactorDerivatives
public import LeanPool.Hilbert16.Proof.Geometry.TransverseSector
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# The exact source corners lie on the boundary and admit smooth factor charts

Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193.
DAG node: `G01E_ChebyshevCornerCharts`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData
open scoped ContDiff

/-- Every algebraic corner is an actual boundary corner with the stated smooth chart.
Source: §2.1, Lemma `lem:geom` (3)–(4), lines 186–193.

At an upper corner the gradients are `(q',2y)` and `(q',H')`. Their determinant is
`epsilon*q'*R1(y)`, nonzero by the simple upper abscissa and height estimates, while
`C<0`. At a bottom corner the gradients of B and C have determinant `-q'`, nonzero
by bottom simplicity, and A is negative. Apply `transverseSector` on the whole plane.
The cyclic permutation of the three strict inequalities leaves the domain unchanged.
The theorem gives both frontier membership and the exact local domain/frontier images.
This argument does not require a choice of strip roof or a cyclic enumeration. -/
theorem algebraicCorner_chart (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
    (p : ℝ × ℝ) (hp : (A s p = 0 ∧ B s p = 0) ∨ (B s p = 0 ∧ C p = 0)) :
    let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
    let grad : Fin 3 → (ℝ × ℝ) → ℝ × ℝ := fun i p ↦
      (fderiv ℝ (F i) p (1, 0), fderiv ℝ (F i) p (0, 1))
    p ∈ boundary s ∧
    ∃ (j k : Fin 3) (chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)),
      j ≠ k ∧ F j p = 0 ∧ F k p = 0 ∧
      (∀ l, l ≠ j → l ≠ k → F l p < 0) ∧
      (grad j p).1 * (grad k p).2 - (grad j p).2 * (grad k p).1 ≠ 0 ∧
      p ∈ chart.source ∧
      (∀ z ∈ chart.source, chart z = (F j z, F k z)) ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ z ∈ chart.source, ∀ l, l ≠ j → l ≠ k → F l z < 0) ∧
      chart '' (chart.source ∩ domain s) =
        chart.target ∩ {z | z.1 < 0 ∧ z.2 < 0} ∧
      chart '' (chart.source ∩ boundary s) =
        chart.target ∩ {z | (z.1 = 0 ∧ z.2 ≤ 0) ∨ (z.1 ≤ 0 ∧ z.2 = 0)} := by
  dsimp only
  let F : Fin 3 → (ℝ × ℝ) → ℝ := fun i ↦ ![A s, B s, C] i
  obtain ⟨hA, hB, hC, hd⟩ := factor_derivatives s
  have hsm (i : Fin 3) : ContDiff ℝ ∞ (F i) := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  obtain ⟨_, _, _, heps, _, _, hrow, _, _, _, _, hroot, _, hHder, _⟩ :=
    heightControl s hs
  obtain ⟨ha, hb, hc⟩ := hd p
  have ha1 := congrArg Prod.fst ha
  have ha2 := congrArg Prod.snd ha
  have hb1 := congrArg Prod.fst hb
  have hb2 := congrArg Prod.snd hb
  have hc1 := congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc
  dsimp only at ha1 ha2 hb1 hb2 hc1 hc2
  have hdata : ∃ j k l : Fin 3, j ≠ k ∧
      (∀ m : Fin 3, m ≠ j → m ≠ k → m = l) ∧
      F j p = 0 ∧ F k p = 0 ∧ F l p < 0 ∧
      (fderiv ℝ (F j) p (1, 0) * fderiv ℝ (F k) p (0, 1) -
        fderiv ℝ (F j) p (0, 1) * fderiv ℝ (F k) p (1, 0) ≠ 0) ∧
      domain s = {z | F j z < 0 ∧ F k z < 0 ∧ F l z < 0} := by
    rcases hp with hp | hp
    · obtain ⟨j, k, heq⟩ := (c.upper_iff p).mp hp
      have hy : p.2 = level s j := congrArg Prod.snd heq
      have hx : p.1 = c.upperX j k := congrArg Prod.fst heq
      refine ⟨0, 1, 2, by decide, ?_, hp.1, hp.2, ?_, ?_, rfl⟩
      · intro m hm0 hm1
        fin_cases m <;> simp_all
      · change bottomLevel - p.2 < 0
        rw [hy]
        have := (hrow j).1
        norm_num [bottomLevel] at ⊢
        linarith
      · change fderiv ℝ (A s) p (1, 0) * fderiv ℝ (B s) p (0, 1) -
          fderiv ℝ (A s) p (0, 1) * fderiv ℝ (B s) p (1, 0) ≠ 0
        rw [ha1, ha2, hb1, hb2, hHder, hy, hx]
        convert mul_ne_zero (mul_ne_zero heps.ne' (c.upperX_simple j k)) (hroot j) using 1
        ring
    · refine ⟨1, 2, 0, by decide, ?_, hp.1, hp.2, c.bottom_A_negative p hp.1 hp.2,
        ?_, ?_⟩
      · intro m hm1 hm2
        fin_cases m <;> simp_all
      · change fderiv ℝ (B s) p (1, 0) * fderiv ℝ C p (0, 1) -
          fderiv ℝ (B s) p (0, 1) * fderiv ℝ C p (1, 0) ≠ 0
        rw [hb1, hb2, hc1, hc2]
        simp only [mul_neg_one, mul_zero, sub_zero, neg_ne_zero]
        rcases (c.bottom_iff p).mp hp with h | h
        · simpa only [h] using c.bottom_simple.1
        · simpa only [h] using c.bottom_simple.2
      · ext z
        change (A s z < 0 ∧ B s z < 0 ∧ C z < 0) ↔
          (B s z < 0 ∧ C z < 0 ∧ A s z < 0)
        tauto
  obtain ⟨j, k, l, hjk, hremain, hj, hk, hl, hdet, hdom⟩ := hdata
  obtain ⟨ρ, chart, L, _, hsource, _, _, _, hcoord, hchart, hinv, hnegative, _,
    hdomain, hfrontier, _, hboundary, _⟩ :=
    transverseSector (F j) (F k) (F l) univ p isOpen_univ (mem_univ p)
      (hsm j).contDiffOn (hsm k).contDiffOn (hsm l).contDiffOn hj hk hl hdet
  have hboundary' : p ∈ boundary s := by
    simpa only [boundary, hdom] using hboundary
  refine ⟨hboundary', j, k, chart, hjk, hj, hk, ?_, hdet, hsource, hcoord,
    hchart, hinv, ?_, ?_, ?_⟩
  · intro m hmj hmk
    change F m p < 0
    rw [hremain m hmj hmk]
    exact hl
  · intro z hz m hmj hmk
    change F m z < 0
    rw [hremain m hmj hmk]
    exact hnegative z hz
  · simpa only [hdom] using hdomain
  · simpa only [boundary, hdom] using hfrontier

end Hilbert16.ChebyshevGeometry
