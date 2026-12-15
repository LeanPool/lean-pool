/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevIntersections
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact graph-strip roof of the Chebyshev host

Source: §2.1, Lemma `lem:geom` (3), lines 186–191.
DAG node: `G01S_ChebyshevStripRoof`. The roof is the minimum of the positive
square-root roof and the inverse-height roof; no change to the domain is made.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.ChebyshevGeometry
open Set ChebyshevData

/-- The exact domain is a strip with a continuous roof meeting the bottom only at its tips.
Source: §2.1, Lemma `lem:geom` (3), lines 186–191.

Proof: Extend the closed-interval inverse of H continuously by clamping its argument to
[H(c₀),H(1)]. For |x|≤b, the argument 1-q(x) is in this interval, so clamping has no
effect. Take r(x)=min(sqrt(1-q(x)),H⁻¹(1-q(x))). Both functions are continuous.
At ±b the inverse roof is c₀ and the square-root roof is strictly higher since
H(c₀)>c₀². In the interior q(x)<1-H(c₀), making both roofs strictly higher than c₀.
For a domain point, y>c₀ and strict increase of H imply q(x)<1-H(c₀); the two other
inequalities then give y below both roofs. Conversely these two roof inequalities,
y>c₀>0, and strict increase of H recover A<0 and B<0 exactly. -/
theorem exists_stripRoof (s : ℕ) (hs : 2 ≤ s) (c : AlgebraicCorners s) :
    ∃ r : ℝ → ℝ,
      ContinuousOn r (Icc (-c.halfWidth) c.halfWidth) ∧
      r (-c.halfWidth) = bottomLevel ∧ r c.halfWidth = bottomLevel ∧
      (∀ x ∈ Ioo (-c.halfWidth) c.halfWidth, bottomLevel < r x) ∧
      domain s = {p | p.1 ∈ Ioo (-c.halfWidth) c.halfWidth ∧
        bottomLevel < p.2 ∧ p.2 < r p.1} := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmono,
    hHlo, hHhi, _, _, _, hHone, e, he, _, _, hinv, _⟩ := heightControl s hs
  have hc0 : (0 : ℝ) < bottomLevel := by norm_num [bottomLevel]
  have h01 : H s bottomLevel ≤ H s 1 := by linarith
  let k : ℝ → ℝ := fun u ↦ (e.symm (projIcc _ _ h01 u) : ℝ)
  have hkcont : Continuous k :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hkbound (u : ℝ) : k u ∈ Icc bottomLevel 1 := (e.symm _).property
  have hk (u : ℝ) (hu : u ∈ Icc (H s bottomLevel) (H s 1)) : H s (k u) = u := by
    have h := hinv (projIcc _ _ h01 u)
    simpa only [k, coe_projIcc, min_eq_right hu.2, max_eq_right hu.1] using h
  have hk0 : k (H s bottomLevel) = bottomLevel := by
    apply hmono.injOn (hkbound _).1 self_mem_Ici
    exact hk _ ⟨le_rfl, h01⟩
  have hqcont : Continuous (q s) := by unfold q f; fun_prop
  let r : ℝ → ℝ := fun x ↦ min (Real.sqrt (1 - q s x)) (k (1 - q s x))
  have hrcont : Continuous r :=
    (Real.continuous_sqrt.comp (continuous_const.sub hqcont)).min
      (hkcont.comp (continuous_const.sub hqcont))
  have hu (x : ℝ) (hx : x ∈ Icc (-c.halfWidth) c.halfWidth) :
      1 - q s x ∈ Icc (H s bottomLevel) (H s 1) := by
    have hq : q s x ≤ 1 - H s bottomLevel := by
      change x ∈ {x | q s x ≤ 1 - H s bottomLevel}
      rwa [c.closed_sublevel]
    have hn : 0 ≤ q s x := sq_nonneg _
    constructor <;> linarith
  have htip (x : ℝ) (hx : q s x = 1 - H s bottomLevel) : r x = bottomLevel := by
    dsimp [r]
    rw [hx, sub_sub_cancel, hk0]
    exact min_eq_right ((Real.lt_sqrt hc0.le).mpr hHlo).le
  have hnegwidth : q s (-c.halfWidth) = 1 - H s bottomLevel := by
    have h := (c.bottom_iff (-c.halfWidth, bottomLevel)).mpr (Or.inl rfl)
    have hb := h.1
    dsimp [B] at hb
    linarith
  have hrpos (x : ℝ) (hx : x ∈ Ioo (-c.halfWidth) c.halfWidth) : bottomLevel < r x := by
    have hq : q s x < 1 - H s bottomLevel := by
      change x ∈ {x | q s x < 1 - H s bottomLevel}
      rwa [c.sublevel]
    have hxu := hu x (Ioo_subset_Icc_self hx)
    apply lt_min
    · exact (Real.lt_sqrt hc0.le).mpr (by linarith)
    · by_contra! hle
      have h := hmono.monotoneOn (hkbound _).1 self_mem_Ici hle
      rw [hk _ hxu] at h
      linarith
  refine ⟨r, hrcont.continuousOn, htip _ hnegwidth, htip _ c.width_level, hrpos, ?_⟩
  ext p
  constructor
  · rintro ⟨hA, hB, hC⟩
    have hy : bottomLevel < p.2 := by dsimp [C] at hC; linarith
    have hHy := hmono self_mem_Ici hy.le hy
    have hx : p.1 ∈ Ioo (-c.halfWidth) c.halfWidth := by
      rw [← c.sublevel]
      change q s p.1 < 1 - H s bottomLevel
      dsimp [B] at hB
      linarith
    have hxu := hu _ (Ioo_subset_Icc_self hx)
    refine ⟨hx, hy, lt_min ?_ ?_⟩
    · apply (Real.lt_sqrt (hc0.le.trans hy.le)).mpr
      dsimp [A] at hA
      linarith
    · by_contra! hle
      have h := hmono.monotoneOn (hkbound _).1 hy.le hle
      rw [hk _ hxu] at h
      dsimp [B] at hB
      linarith
  · rintro ⟨hx, hy, hr⟩
    have hxu := hu _ (Ioo_subset_Icc_self hx)
    have hr' : p.2 < Real.sqrt (1 - q s p.1) ∧ p.2 < k (1 - q s p.1) :=
      lt_min_iff.mp hr
    have hsq := (Real.lt_sqrt (hc0.le.trans hy.le)).mp hr'.1
    have hHy := hmono hy.le (hkbound _).1 hr'.2
    rw [hk _ hxu] at hHy
    change A s p < 0 ∧ B s p < 0 ∧ C p < 0
    dsimp [A, B, C]
    exact ⟨by linarith, by linarith, by linarith⟩

end Hilbert16.ChebyshevGeometry
