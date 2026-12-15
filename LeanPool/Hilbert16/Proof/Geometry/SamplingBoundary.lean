/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SamplingSigns
public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeFactors
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry

/-!
# Every prescribed sample belongs to the actual boundary minus its vertices

Source: §2.1 and §2.3, lines 179–193 and 219–221.
DAG node `G04B_SamplingBoundary`. The full real row counts locate the abscissas
inside (-1,1). Monotonicity of both defining functions in the vertical coordinate
then identifies the sample with the roof of the original domain.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- Above the bottom, a point with one active upper factor and the correct signs
lies on the source roof. This is a consequence of the existing graph-strip geometry,
not a restriction added to the definition of samples. -/
theorem upper_signs_mem_boundary (s : ℕ) (hs : 2 ≤ s) (p : ℝ × ℝ)
    (hx : p.1 ∈ Ioo (-1 : ℝ) 1) (hy : bottomLevel < p.2)
    (ha : A s p ≤ 0) (hb : B s p ≤ 0) (hz : A s p = 0 ∨ B s p = 0) :
    p ∈ boundary s := by
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  have hx' : p.1 ∈ Ioo (-g.halfWidth) g.halfWidth :=
    ⟨by linarith [hx.1, g.halfWidth_gt_one], by linarith [hx.2, g.halfWidth_gt_one]⟩
  have hr := g.roof_above p.1 hx'
  have heq : p.2 = g.roof p.1 := by
    rcases lt_trichotomy p.2 (g.roof p.1) with hlt | heq | hgt
    · have hd : p ∈ domain s := g.domain_eq.symm ▸ ⟨hx', hy, hlt⟩
      rcases hz with hz | hz
      · exact False.elim ((ne_of_lt hd.1) hz)
      · exact False.elim ((ne_of_lt hd.2.1) hz)
    · exact heq
    · have hm := (heightControl s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hH := hm hr.le hy.le hgt
      have hroof0 : 0 < g.roof p.1 := by dsimp [bottomLevel] at hr; linarith
      have hA : A s (p.1, g.roof p.1) < 0 := by
        dsimp [A] at ha ⊢
        nlinarith
      have hB : B s (p.1, g.roof p.1) < 0 := by
        dsimp [B] at hb ⊢
        linarith
      have hd : (p.1, g.roof p.1) ∈ domain s :=
        ⟨hA, hB, by dsimp [C]; linarith⟩
      rw [g.domain_eq] at hd
      exact False.elim ((lt_irrefl _) hd.2.2)
  rw [g.boundary_eq]
  exact ⟨⟨hx'.1.le, hx'.2.le⟩, Or.inr heq⟩

/-- All real samples lie on the source boundary and avoid its vertices.

Proof: row simplicity locates A and B sample abscissas in (-1,1). Their designated
factor is zero and the inactive factors are strictly negative. The upper-sign lemma
places them on the roof. The bottom sample lies in the open bottom segment because
its half-width exceeds one. In all three cases, two simultaneous zero factors are
excluded by the strict inactive signs.
-/
theorem samples_on_boundary (s : ℕ) (hs : 2 ≤ s) :
    samples s ⊆ boundary s \ vertices s := by
  obtain ⟨hA, hB, hC⟩ := sampling_signs s hs
  intro p hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨ha, hb, hc⟩ := hA p hp
    obtain ⟨⟨i, hi⟩, _⟩ := hp
    have hx := (sampling_a_rows s hs i).2.2 p.1 (by simpa [← hi] using ha)
    have hy : bottomLevel < p.2 := by dsimp [C] at hc; linarith
    refine ⟨upper_signs_mem_boundary s hs p hx.1 hy ha.le hb.le (Or.inl ha), ?_⟩
    intro hv
    rcases hv.2 with ⟨_, hz⟩ | ⟨_, hz⟩ | ⟨hz, _⟩
    · exact (ne_of_lt hb) hz
    · exact (ne_of_lt hc) hz
    · exact (ne_of_lt hb) hz
  · obtain ⟨hb, ha, hc⟩ := hB p hp
    obtain ⟨⟨i, hi⟩, _⟩ := hp
    have hx := (sampling_b_rows s hs i).2.2 p.1 (by simpa [← hi] using hb)
    have hy : bottomLevel < p.2 := by dsimp [C] at hc; linarith
    refine ⟨upper_signs_mem_boundary s hs p hx.1 hy ha.le hb.le (Or.inr hb), ?_⟩
    intro hv
    rcases hv.2 with ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨_, hz⟩
    · exact (ne_of_lt ha) hz
    · exact (ne_of_lt ha) hz
    · exact (ne_of_lt hc) hz
  · obtain ⟨hc, ha, hb⟩ := hC p hp
    have heq : p = (0, bottomLevel) := hp
    refine ⟨?_, ?_⟩
    · obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
      rw [g.boundary_eq, heq]
      exact ⟨⟨by linarith [g.halfWidth_gt_one], by linarith [g.halfWidth_gt_one]⟩,
        Or.inl rfl⟩
    · intro hv
      rcases hv.2 with ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩
      · exact (ne_of_lt ha) hz
      · exact (ne_of_lt ha) hz
      · exact (ne_of_lt hb) hz

/-- Once a nonempty sample set is a single row, that row is the unique prescribed
height attained anywhere on the edge. At an A edge a B sampling height would make
B positive; at a B edge an A sampling height would make A positive. A C edge has
constant height. Thus the conclusion concerns all row intersections, not just samples. -/
theorem edge_sample_height_unique (s : ℕ) (hs : 2 ≤ s) (E : Set (ℝ × ℝ))
    (hE : E ∈ openEdges s) (y : ℝ)
    (hy : y ∈ range (d s) ∪ range (e s) ∪ {bottomLevel})
    (hrow : edgeSamples s E = E ∩ {p | p.2 = y})
    (hne : (edgeSamples s E).Nonempty) :
    ∃! z : ℝ, z ∈ range (d s) ∪ range (e s) ∪ {bottomLevel} ∧ ∃ p ∈ E, p.2 = z := by
  obtain ⟨p, hp⟩ := hne
  have hpy : p.2 = y := (hrow ▸ hp).2
  have hpE := (hrow ▸ hp).1
  refine ⟨y, ⟨hy, p, hpE, hpy⟩, ?_⟩
  rintro z ⟨hz, q, hq, hqz⟩
  obtain ⟨F, hF, _⟩ := edge_unique_component s E hE
  have hpF := hF.2.2 hpE
  have hqF := hF.2.2 hq
  have hqneg := edge_inactive_negative s F E hF q hq
  have heps := (heightControl s hs).2.2.2.1
  have hsample : F ≠ .C → q ∈ edgeSamples s E := by
    intro hFC
    refine ⟨hq, ?_⟩
    cases F with
    | C => exact False.elim (hFC rfl)
    | A =>
      rcases hz with (⟨i, hi⟩ | ⟨i, hi⟩) | hz
      · exact Or.inl (Or.inl ⟨⟨i, hqz.trans hi.symm⟩, hqF⟩)
      · have hR := mul_pos heps (R_at_e_positive s hs i)
        have hn := hqneg .B (by decide)
        change A s q = 0 at hqF
        change B s q < 0 at hn
        dsimp [A] at hqF
        dsimp [B, H] at hn
        rw [hqz, ← hi] at hqF hn
        linarith
      · have hn := hqneg .C (by decide)
        change z = bottomLevel at hz
        change bottomLevel - q.2 < 0 at hn
        rw [hqz, hz] at hn
        simp at hn
    | B =>
      rcases hz with (⟨i, hi⟩ | ⟨i, hi⟩) | hz
      · have hR := mul_neg_of_pos_of_neg heps (R_at_d_negative s hs i)
        have hn := hqneg .A (by decide)
        change B s q = 0 at hqF
        change A s q < 0 at hn
        dsimp [B, H] at hqF
        dsimp [A] at hn
        rw [hqz, ← hi] at hqF hn
        linarith
      · exact Or.inl (Or.inr ⟨⟨i, hqz.trans hi.symm⟩, hqF⟩)
      · have hn := hqneg .C (by decide)
        change z = bottomLevel at hz
        change bottomLevel - q.2 < 0 at hn
        rw [hqz, hz] at hn
        simp at hn
  by_cases hFC : F = .C
  · subst F
    change bottomLevel - p.2 = 0 at hpF
    change bottomLevel - q.2 = 0 at hqF
    linarith
  · exact hqz.symm.trans ((hrow ▸ hsample hFC).2)

end Hilbert16.SamplingData
