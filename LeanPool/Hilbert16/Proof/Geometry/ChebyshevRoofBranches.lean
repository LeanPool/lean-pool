/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import LeanPool.Hilbert16.Proof.Analysis.SmoothClosedIntervalExtension
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth positive factor graphs of the Chebyshev host

Source: §2.1, Lemma `lem:geom` (3)–(4), lines 178–193.
DAG node: `G01E_ChebyshevRoofBranches`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set Filter ChebyshevData
open scoped Topology ContDiff

/-- The two positive factor graphs admit ambient smooth extensions over the entire
closed width interval, and their minimum is any roof describing the source domain.
Source: §2.1, lines 178–193. The square-root graph solves A=0. Extend the inverse
of H using its endpoint germs, then compose with 1-q to solve B=0. The sublevel
identity bounds the argument in the inverse interval. Strict monotonicity identifies
the vertical domain sections; comparison of their upper endpoints identifies the roof. -/
theorem exists_roofBranches (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s)
    (r : ℝ → ℝ) (hl : r (-c.halfWidth) = bottomLevel) (hu : r c.halfWidth = bottomLevel)
    (hpos : ∀ x ∈ Ioo (-c.halfWidth) c.halfWidth, bottomLevel < r x)
    (hdom : domain s = {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧
      bottomLevel < p.2 ∧ p.2 < r p.1}) :
    ∃ g h : ℝ → ℝ,
      (∀ z ∈ Icc (-c.halfWidth) c.halfWidth, ContDiffAt ℝ ∞ g z) ∧
      (∀ z ∈ Icc (-c.halfWidth) c.halfWidth, ContDiffAt ℝ ∞ h z) ∧
      (∀ z ∈ Icc (-c.halfWidth) c.halfWidth, bottomLevel ≤ g z ∧ bottomLevel ≤ h z) ∧
      (∀ z ∈ Icc (-c.halfWidth) c.halfWidth, A s (z, g z) = 0) ∧
      (∀ z ∈ Icc (-c.halfWidth) c.halfWidth, B s (z, h z) = 0) ∧
      (∀ z ∈ Icc (-c.halfWidth) c.halfWidth, r z = min (g z) (h z)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmono,
    hHlo, hHhi, _, _, _, hHone, e, he, _, _, hinv, hext⟩ := heightControl s hs
  have hc0 : (0 : ℝ) < bottomLevel := by norm_num [bottomLevel]
  have h01 : H s bottomLevel < H s 1 := by linarith
  let k : ℝ → ℝ := fun u ↦ (e.symm (projIcc _ _ h01.le u) : ℝ)
  have hkbound (u : ℝ) : k u ∈ Icc bottomLevel 1 := (e.symm _).property
  have hkeq (u : Icc (H s bottomLevel) (H s 1)) : k u = (e.symm u : ℝ) := by
    simp only [k, projIcc_val]
  have hk (u : ℝ) (hu : u ∈ Icc (H s bottomLevel) (H s 1)) : H s (k u) = u := by
    rw [hkeq ⟨u, hu⟩]
    exact hinv ⟨u, hu⟩
  obtain ⟨K, hK, hKs⟩ := Hilbert16.exists_smoothClosedIntervalExtension h01 k (by
    intro u hu
    obtain ⟨a, b, hab, g, hg, hge, _⟩ := hext ⟨u, hu⟩
    refine ⟨g, hg.contDiffAt (Ioo_mem_nhds hab.1 hab.2), ?_⟩
    filter_upwards [Ioo_mem_nhds hab.1 hab.2] with v hv hvc
    exact (hge ⟨v, hvc⟩ hv).trans (hkeq ⟨v, hvc⟩).symm)
  have hw (z : ℝ) (hz : z ∈ Icc (-c.halfWidth) c.halfWidth) :
      1 - q s z ∈ Icc (H s bottomLevel) (H s 1) := by
    have hq : q s z ≤ 1 - H s bottomLevel := by
      change z ∈ {x | q s x ≤ 1 - H s bottomLevel}
      rwa [c.closed_sublevel]
    have hn : 0 ≤ q s z := sq_nonneg _
    constructor <;> linarith
  have hws : ContDiff ℝ ∞ (fun z ↦ 1 - q s z) := by
    have hp : ContDiff ℝ ∞ (fun z : ℝ ↦ (T s).eval z) := by
      simpa only [Polynomial.coe_aeval_eq_eval] using (T s).contDiff_aeval (𝕜 := ℝ) ∞
    exact contDiff_const.sub ((hp.div_const 2).pow 2)
  let g := fun z ↦ Real.sqrt (1 - q s z)
  let h := fun z ↦ K (1 - q s z)
  have hhb (z : ℝ) (hz : z ∈ Icc (-c.halfWidth) c.halfWidth) :
      h z ∈ Icc bottomLevel 1 := by
    dsimp [h]
    rw [hK (hw z hz)]
    exact hkbound _
  have hh (z : ℝ) (hz : z ∈ Icc (-c.halfWidth) c.halfWidth) :
      H s (h z) = 1 - q s z := by
    dsimp [h]
    rw [hK (hw z hz)]
    exact hk _ (hw z hz)
  have hgb (z : ℝ) (hz : z ∈ Icc (-c.halfWidth) c.halfWidth) : bottomLevel < g z := by
    apply (Real.lt_sqrt hc0.le).mpr
    linarith [(hw z hz).1]
  have hg (z : ℝ) (hz : z ∈ Icc (-c.halfWidth) c.halfWidth) :
      g z ^ 2 = 1 - q s z := by
    exact Real.sq_sqrt (by linarith [(hw z hz).1, sq_nonneg bottomLevel])
  refine ⟨g, h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hws.contDiffAt.sqrt (ne_of_gt (by linarith [(hw z hz).1, sq_nonneg bottomLevel]))
  · intro z hz
    exact (hKs _ (hw z hz)).comp z hws.contDiffAt
  · intro z hz
    exact ⟨(hgb z hz).le, (hhb z hz).1⟩
  · intro z hz
    dsimp [A]
    linarith [hg z hz]
  · intro z hz
    dsimp [B]
    linarith [hh z hz]
  · intro z hz
    have hm : bottomLevel ≤ min (g z) (h z) := le_min (hgb z hz).le (hhb z hz).1
    have hequiv (y : ℝ) (hy : bottomLevel < y) :
        (z, y) ∈ domain s ↔ y < min (g z) (h z) := by
      change (A s (z, y) < 0 ∧ B s (z, y) < 0 ∧ C (z, y) < 0) ↔ _
      have hy0 : 0 < y := hc0.trans hy
      have hsq : y < g z ↔ y ^ 2 < 1 - q s z := Real.lt_sqrt hy0.le
      have hH : H s y < H s (h z) ↔ y < h z :=
        hmono.lt_iff_lt hy.le (hhb z hz).1
      rw [hh z hz] at hH
      simp only [lt_min_iff]
      dsimp [A, B, C]
      constructor
      · rintro ⟨ha, hb, _⟩
        exact ⟨hsq.mpr (by linarith), hH.mp (by linarith)⟩
      · rintro ⟨ha, hb⟩
        exact ⟨by linarith [hsq.mp ha], by linarith [hH.mpr hb], by linarith⟩
    by_cases hi : z ∈ Ioo (-c.halfWidth) c.halfWidth
    · apply le_antisymm
      · by_contra! hlt
        let y := (r z + min (g z) (h z)) / 2
        have hy : bottomLevel < y := by dsimp [y]; linarith
        have hmem : (z, y) ∈ domain s := by rw [hdom]; exact ⟨hi, hy, by dsimp [y]; linarith⟩
        have := (hequiv y hy).mp hmem
        dsimp [y] at this
        linarith
      · by_contra! hlt
        let y := (r z + min (g z) (h z)) / 2
        have hy : bottomLevel < y := by dsimp [y]; linarith [hpos z hi]
        have hmem := (hequiv y hy).mpr (by dsimp [y]; linarith)
        rw [hdom] at hmem
        have := hmem.2.2
        dsimp [y] at this
        linarith
    · have htip : z = -c.halfWidth ∨ z = c.halfWidth := by
        simp only [mem_Ioo, not_and_or, not_lt] at hi
        rcases hi with h | h
        · exact Or.inl (le_antisymm h hz.1)
        · exact Or.inr (le_antisymm hz.2 h)
      have hb : B s (z, bottomLevel) = 0 := by
        apply ((c.bottom_iff (z, bottomLevel)).mpr ?_).1
        rcases htip with h | h
        · exact Or.inl (Prod.ext h rfl)
        · exact Or.inr (Prod.ext h rfl)
      have hy : h z = bottomLevel := by
        apply hmono.injOn (hhb z hz).1 self_mem_Ici
        dsimp [B] at hb
        linarith [hh z hz]
      rw [hy, min_eq_right (hgb z hz).le]
      rcases htip with rfl | rfl
      · exact hl
      · exact hu

end Hilbert16.ChebyshevGeometry
