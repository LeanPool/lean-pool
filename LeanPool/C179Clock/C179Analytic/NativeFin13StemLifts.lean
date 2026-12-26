/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeHeightCosh
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Topology.Path
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import LeanPool.C179Clock.C179Analytic.NativePrivateStemPathLift
import Mathlib.Tactic.Ring

/-! # Native Fin13 Stem Lifts

Support for the physical clock synchronization theorem. -/

open Complex Matrix Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

private theorem two_factors (c a : ℝ) (z : ℂ) :
    (z - (⟨c, |a|⟩ : ℂ)) * (z - (⟨c, -|a|⟩ : ℂ)) =
      (z - (c : ℂ))^2 + (a : ℂ)^2 := by
  have h₁ : (⟨c, |a|⟩ : ℂ) = (c : ℂ) + (|a| : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have h₂ : (⟨c, -|a|⟩ : ℂ) = (c : ℂ) - (|a| : ℝ) * Complex.I := by
    apply Complex.ext <;> simp [mul_re, mul_im]
  have h₃ : ((|a| : ℝ) : ℂ)^2 = (a : ℂ)^2 := by
    rw [← ofReal_pow, ← ofReal_pow, sq_abs]
  rw [h₁, h₂]
  calc
    _ = (z - (c : ℂ))^2 - ((|a| : ℝ) : ℂ)^2 * Complex.I^2 := by ring
    _ = _ := by rw [I_sq, h₃]; ring

/-- The common finite excluded set gives simultaneous stem transport from
the actual receiver height to any endpoint away from zero and the same
signed roots. No based circle loop is asserted. -/
public theorem native_B1_fin13_forbidden_and_stem_lifts
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    (∀ j, v.re ≠ (p j).re) →
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ := Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
    let F : Set ℂ := insert 0 (range hi ∪ range lo)
    let R (j : Fin 13) (z : ℂ) := (b1NativeHeightCosh v.re (p j) z) ^ 2 - 1
    let t₀ : ℂ := (v.im : ℂ)
    F.Finite ∧ (∀ z : ℂ, z ∉ F ↔ z ≠ 0 ∧ ∀ j, R j z ≠ 0) ∧ t₀ ∉ F ∧
    (∀ w : ℂ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → circleMap w r 0 ∉ F) ∧
    ∀ b : ℂ, b ∉ F → ∃ P : Path t₀ b, (∀ t : I, P t ∉ F) ∧
      ∀ s : Fin 13 → ℂ, (∀ j, s j ^ 2 = R j t₀) →
        ∃ W : Fin 13 → C(I, ℂ), (∀ j, W j 0 = s j) ∧
          ∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) := by
  intro p ha site center hi lo F R t₀
  have him (j : Fin 13) : ((p j).im : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (p j).im_ne_zero
  have hfact (j : Fin 13) (z : ℂ) (hz : z ≠ 0) :
      R j z = ((z - hi (.inl j)) * (z - lo (.inl j))) *
        ((z - hi (.inr j)) * (z - lo (.inr j))) / (2 * z * ((p j).im : ℂ)) ^ 2 := by
    rw [two_factors (center (.inl j)) (v.re - (site (.inl j)).re),
      two_factors (center (.inr j)) (v.re - (site (.inr j)).re)]
    change _ = ((z - ((-(p j).im : ℝ) : ℂ))^2 + ((v.re - (p j).re : ℝ) : ℂ)^2) *
      ((z - ((p j).im : ℂ))^2 + ((v.re - (p j).re : ℝ) : ℂ)^2) / _
    rw [ofReal_neg, sub_neg_eq_add]
    unfold R b1NativeHeightCosh
    field_simp [hz, him j]
    ring
  have hF : F.Finite := (finite_range hi |>.union (finite_range lo)).insert 0
  have hFexact (z : ℂ) : z ∉ F ↔ z ≠ 0 ∧ ∀ j, R j z ≠ 0 := by
    change z ∉ insert 0 (range hi ∪ range lo) ↔ _
    rw [mem_insert_iff, not_or]
    constructor
    · rintro ⟨hz, hn⟩
      rw [mem_union, not_or] at hn
      refine ⟨hz, fun j => ?_⟩
      rw [hfact j z hz]
      have hh (s : Fin 13 ⊕ Fin 13) : z - hi s ≠ 0 :=
        sub_ne_zero.mpr fun h => hn.1 ⟨s, h.symm⟩
      have hl (s : Fin 13 ⊕ Fin 13) : z - lo s ≠ 0 :=
        sub_ne_zero.mpr fun h => hn.2 ⟨s, h.symm⟩
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (hh _) (hl _)) (mul_ne_zero (hh _) (hl _)))
        (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hz) (him j)))
    · rintro ⟨hz, hn⟩
      refine ⟨hz, ?_⟩
      rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      all_goals
        cases j with
        | inl j => apply hn j; rw [hfact j z hz, hj]; simp
        | inr j => apply hn j; rw [hfact j z hz, hj]; simp
  have hBase : t₀ ∉ F := by
    change (v.im : ℂ) ∉ insert 0 (range hi ∪ range lo)
    rw [mem_insert_iff, not_or]
    refine ⟨ofReal_ne_zero.mpr v.im_ne_zero, ?_⟩
    rintro (⟨j, h⟩ | ⟨j, h⟩)
    all_goals
      have hn : v.re ≠ (site j).re := by cases j with | inl l => exact ha l | inr l => exact ha l
      have hi0 := congrArg Complex.im h
      exact (abs_pos.mpr (sub_ne_zero.mpr hn)).ne' (by
        simpa only [hi, lo, Complex.ofReal_im, neg_eq_zero] using hi0)
  have hStarts (w : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → circleMap w r 0 ∉ F := by
    have hc : IsClosed (F \ {w}) := (hF.subset sdiff_subset).isClosed
    have hw : w ∈ (F \ {w})ᶜ := by simp
    obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hw)
    refine ⟨ρ, hρ, fun r hr hrρ hbad => ?_⟩
    have hcir : circleMap w r 0 ∈ Metric.ball w ρ := by
      rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
      exact hrρ
    exact (hBall hcir) ⟨hbad, fun he =>
      circleMap_ne_center hr.ne' (Set.mem_singleton_iff.mp he)⟩
  refine ⟨hF, hFexact, hBase, hStarts, ?_⟩
  intro b hb
  have hpath : IsPathConnected Fᶜ :=
    hF.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨P, hP⟩ := hpath.joinedIn t₀ hBase b hb
  refine ⟨P, hP, ?_⟩
  intro s hs
  have hRnz (j : Fin 13) (t : I) : R j (P t) ≠ 0 :=
    ((hFexact (P t)).mp (hP t)).2 j
  have hsnz (j : Fin 13) : s j ≠ 0 := by
    intro h
    apply ((hFexact t₀).mp hBase).2 j
    simpa [h] using (hs j).symm
  have hPc (t : I) : P t ≠ 0 := ((hFexact (P t)).mp (hP t)).1
  have hcont (j : Fin 13) : Continuous (fun t : I => R j (P t)) := by
    have hP₁ : Continuous (fun t : I => P t) := P.continuous
    have hP₂ : Continuous (fun t : I =>
        2 * P t * ((p j).im : ℂ)) := (continuous_const.mul hP₁).mul continuous_const
    have hP₃ : Continuous (fun t : I =>
        (((v.re - (p j).re : ℝ) : ℂ)^2 + (P t)^2 + ((p j).im : ℂ)^2)) :=
      (continuous_const.add (hP₁.pow 2)).add continuous_const
    have hC : Continuous (fun t : I => b1NativeHeightCosh v.re (p j) (P t)) :=
      hP₃.div hP₂ (fun t => mul_ne_zero (mul_ne_zero (by norm_num) (hPc t)) (him j))
    exact (hC.pow 2).sub continuous_const
  let N := {z : ℂ // z ≠ 0}
  let d (j : Fin 13) : C(I, N) :=
    ⟨fun t => ⟨R j (P t), hRnz j t⟩, (hcont j).subtype_mk _⟩
  let e (j : Fin 13) : N := ⟨s j, hsnz j⟩
  let f (z : N) : N := ⟨z.val ^ 2, pow_ne_zero 2 z.property⟩
  have hcov : IsCoveringMap f := isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)
  have hfit (j : Fin 13) : d j 0 = f (e j) := by
    apply Subtype.ext
    change R j (P 0) = s j ^ 2
    rw [P.source, hs]
  choose l hLift hAt using fun j => StemReplay.exists_path_lifts hcov (d j) (e j) (hfit j)
  let W (j : Fin 13) : C(I, ℂ) :=
    ⟨fun t => (l j t).val, continuous_subtypeVal.comp (l j).continuous⟩
  refine ⟨W, ?_, ?_⟩
  · intro j
    exact congrArg Subtype.val (hAt j)
  · intro j t
    refine ⟨(l j t).property, ?_⟩
    exact congrArg Subtype.val (congrFun (hLift j) t)

end C179Analytic
