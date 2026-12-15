/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ArcAttachmentMaps

/-!
# Short plane segments avoiding a finite family of lines

A finite family of affine lines has only finitely many forbidden slopes.
Choose another slope. Lines through the starting point then meet the chosen
ray only there, while the other lines miss a sufficiently small neighborhood
of that point. Restricting the ray gives an actual short injective interval
map whose new segment lies in one affine line.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Metric unitInterval

namespace TopologyByExample.DendriteTheory.PlaneGeometry

/-- A genuine affine line specified by a nonzero normal vector. -/
structure Line where
  /-- The first coefficient of the normal vector. -/
  first : ℝ
  /-- The second coefficient of the normal vector. -/
  second : ℝ
  /-- The constant term in the affine equation. -/
  offset : ℝ
  /-- The normal vector is nonzero. -/
  normal_ne : first ≠ 0 ∨ second ≠ 0

/-- The continuous affine expression defining a line. -/
def Line.expression (L : Line) : C(ℝ × ℝ, ℝ) :=
  ⟨fun z ↦ L.first * z.1 + L.second * z.2 + L.offset, by fun_prop⟩

/-- The zero set of the affine equation. -/
def Line.carrier (L : Line) : Set (ℝ × ℝ) := L.expression ⁻¹' {0}

/-- Affine lines are closed. -/
theorem Line.isClosed_carrier (L : Line) : IsClosed L.carrier :=
  isClosed_singleton.preimage L.expression.continuous

/-- A finite family of lines admits a direction parallel to none of them. -/
theorem exists_admissible_slope (F : Finset Line) :
    ∃ s : ℝ, ∀ L ∈ F, L.first + L.second * s ≠ 0 := by
  obtain ⟨s, hs⟩ := (F.finite_toSet.image (fun L ↦ -L.first / L.second)).exists_notMem
  refine ⟨s, ?_⟩
  intro L hL he
  by_cases hzero : L.second = 0
  · have hfirst : L.first = 0 := by simpa only [hzero, zero_mul, add_zero] using he
    exact L.normal_ne.elim (fun h ↦ h hfirst) (fun h ↦ h hzero)
  · apply hs
    refine ⟨L, hL, ?_⟩
    apply Eq.symm
    apply (eq_div_iff hzero).mpr
    nlinarith

/-- The straight ray with prescribed starting point and finite slope. -/
def ray (p : ℝ × ℝ) (s : ℝ) : C(ℝ, ℝ × ℝ) :=
  ⟨fun u ↦ (p.1 + u, p.2 + u * s), by fun_prop⟩

/-- The ray begins at its prescribed point. -/
theorem ray_zero (p : ℝ × ℝ) (s : ℝ) : ray p s 0 = p := by
  ext <;> simp [ray]

/-- The affine expression along a ray has its expected linear increment. -/
theorem Line.expression_ray (L : Line) (p : ℝ × ℝ) (s u : ℝ) :
    L.expression (ray p s u) = L.expression p + u * (L.first + L.second * s) := by
  dsimp [Line.expression, ray]
  ring

/-- The line containing a ray of finite slope. -/
def rayLine (p : ℝ × ℝ) (s : ℝ) : Line :=
  ⟨-s, 1, s * p.1 - p.2, Or.inr one_ne_zero⟩

/-- The whole ray lies in its actual affine line. -/
theorem ray_mem_rayLine (p : ℝ × ℝ) (s u : ℝ) : ray p s u ∈ (rayLine p s).carrier := by
  change -s * (p.1 + u) + 1 * (p.2 + u * s) + (s * p.1 - p.2) = 0
  ring

/-- A short actual segment leaves a finite union of lines only at its starting point. -/
theorem exists_short_segment (F : Finset Line) (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(I, ℝ × ℝ), Function.Injective g ∧ g 0 = p ∧
      (∀ t, dist (g t) p < ε) ∧
      range g ∩ (⋃ L ∈ F, L.carrier) ⊆ {p} ∧
      ∃ L : Line, range g ⊆ L.carrier := by
  classical
  obtain ⟨s, hs⟩ := exists_admissible_slope F
  let U : Set (ℝ × ℝ) := ⋂ L ∈ F, if L.expression p = 0 then univ else L.carrierᶜ
  have hUo : IsOpen U := by
    apply isOpen_biInter_finset
    intro L _
    split_ifs
    · exact isOpen_univ
    · exact L.isClosed_carrier.isOpen_compl
  have hpU : p ∈ U := by
    apply mem_iInter₂.mpr
    intro L _
    split_ifs with h
    · trivial
    · exact h
  have hpre : IsOpen (ray p s ⁻¹' (U ∩ ball p ε)) :=
    (hUo.inter isOpen_ball).preimage (ray p s).continuous
  have hzero : (0 : ℝ) ∈ ray p s ⁻¹' (U ∩ ball p ε) := by
    rw [mem_preimage, ray_zero]
    exact ⟨hpU, mem_ball_self hε⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let g : C(I, ℝ × ℝ) := (ray p s).comp
    ⟨fun t ↦ (t : ℝ) * (δ / 2), continuous_subtype_val.mul_const _⟩
  have hgmem (t : I) : g t ∈ U ∩ ball p ε := by
    apply hball
    change dist ((t : ℝ) * (δ / 2)) 0 < δ
    have ht0 := t.property.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have ht := t.property.2
    nlinarith
  have hg0 : g 0 = p := by
    change ray p s ((0 : ℝ) * (δ / 2)) = p
    rw [zero_mul, ray_zero]
  refine ⟨g, ?_, hg0, (fun t ↦ (hgmem t).2), ?_, rayLine p s, ?_⟩
  · intro u v he
    have hfirst := congrArg Prod.fst he
    change p.1 + (u : ℝ) * (δ / 2) = p.1 + (v : ℝ) * (δ / 2) at hfirst
    apply Subtype.ext
    nlinarith
  · rintro z ⟨⟨t, rfl⟩, hz⟩
    obtain ⟨L, hLF, hzL⟩ := mem_iUnion₂.mp hz
    by_cases hLp : L.expression p = 0
    · have he : (t : ℝ) * (δ / 2) * (L.first + L.second * s) = 0 := by
        have hz0 : L.expression (g t) = 0 := hzL
        change L.expression (ray p s ((t : ℝ) * (δ / 2))) = 0 at hz0
        rw [L.expression_ray, hLp, zero_add] at hz0
        exact hz0
      have ht : (t : ℝ) = 0 := by
        have hδ0 : δ / 2 ≠ 0 := ne_of_gt (by positivity)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hs L hLF))).resolve_right hδ0
      have ht0 : t = 0 := Subtype.ext ht
      rw [ht0, hg0]
      rfl
    · have hnot := mem_iInter₂.mp (hgmem t).1 L hLF
      rw [ite_eq_right hLp] at hnot
      exact False.elim (hnot hzL)
  · rintro z ⟨t, rfl⟩
    exact ray_mem_rayLine p s ((t : ℝ) * (δ / 2))

end TopologyByExample.DendriteTheory.PlaneGeometry
