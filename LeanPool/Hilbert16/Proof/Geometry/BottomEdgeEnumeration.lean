/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.BoundaryEdgeFactors
public import LeanPool.Hilbert16.Proof.Geometry.SamplingRows

/-! The bottom edge of the source host, §2.3, line 221. -/

@[expose] public section

noncomputable section
namespace Hilbert16.SamplingData
open ChebyshevData Set

/-- The only C edge is the open bottom segment, with its two bottom vertices and
the single sample `(0,c₀)`.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 185–193,
and §2.3, line 221. DAG node `G04B_BottomEdgeEnumeration`.

Proof: the geometry identifies the boundary on C=0 with the closed bottom segment.
Its endpoints are precisely the B=C corners. The unused A=C intersections are
outside the boundary, so deleting vertices gives the open segment E. This segment
is connected. The component of its midpoint has active factor C, since its midpoint
has C=0 and no vertex has survived. The unique-factor theorem therefore confines
that component to E, while connectedness gives the reverse inclusion. Every C edge
is similarly E. Taking the closure of the product of the open interval and {c₀}
gives exactly the two removed endpoints. All A and B sampling heights exceed c₀;
the midpoint is consequently the only sample in E.
-/
theorem bottomEdgeEnumeration_of_geometry (s : ℕ) (g : ChebyshevGeometry.Geometry s) :
    ∃ b : ℝ, 1 < b ∧
    let E : Set (ℝ × ℝ) := {p | -b < p.1 ∧ p.1 < b ∧ p.2 = bottomLevel}
    {E' | IsComponentEdge s .C E'} = {E} ∧
      closure E \ E = {(-b, bottomLevel), (b, bottomLevel)} ∧
      (-b, bottomLevel) ∈ vertices s ∧ (b, bottomLevel) ∈ vertices s ∧
      (0, bottomLevel) ∈ E ∧ edgeSamples s E = samplesC := by
  let b := g.halfWidth
  have hb : 1 < b := g.halfWidth_gt_one
  have hbb : -b < b := by linarith
  let E : Set (ℝ × ℝ) := {p | -b < p.1 ∧ p.1 < b ∧ p.2 = bottomLevel}
  let D := boundary s \ vertices s
  have htip (x : ℝ) (hx : x = -b ∨ x = b) : (x, bottomLevel) ∈ vertices s := by
    refine ⟨?_, Or.inr (Or.inr ((g.bottom_iff _).mpr ?_))⟩
    · rw [g.boundary_eq]
      refine ⟨?_, Or.inl rfl⟩
      rcases hx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hleft := htip (-b) (Or.inl rfl)
  have hright := htip b (Or.inr rfl)
  have hchar (p : ℝ × ℝ) : p ∈ E ↔ p ∈ D ∧ C p = 0 := by
    constructor
    · rintro ⟨hl, hr, hy⟩
      have hp : p ∈ boundary s := by
        rw [g.boundary_eq]
        exact ⟨⟨hl.le, hr.le⟩, Or.inl hy⟩
      have hc : C p = 0 := by simp [C, hy]
      refine ⟨⟨hp, ?_⟩, hc⟩
      rintro ⟨_, hab | hac | hbc⟩
      · exact (g.unused_bottom_outside p hab.1 hc).2 hp
      · exact (g.unused_bottom_outside p hac.1 hac.2).2 hp
      · rcases (g.bottom_iff p).mp hbc with h | h
        · have := congrArg Prod.fst h
          dsimp at this
          linarith
        · have := congrArg Prod.fst h
          dsimp at this
          linarith
    · rintro ⟨⟨hp, hnv⟩, hc⟩
      have hy : p.2 = bottomLevel := by simpa [C, sub_eq_zero, eq_comm] using hc
      rw [g.boundary_eq] at hp
      refine ⟨lt_of_le_of_ne hp.1.1 ?_, lt_of_le_of_ne hp.1.2 ?_, hy⟩
      · intro heq
        apply hnv
        have : p = (-b, bottomLevel) := Prod.ext heq.symm hy
        simpa [this] using hleft
      · intro heq
        apply hnv
        have : p = (b, bottomLevel) := Prod.ext heq hy
        simpa [this] using hright
  have hEsub : E ⊆ D := fun p hp ↦ ((hchar p).mp hp).1
  have hzero : (0, bottomLevel) ∈ E := ⟨by dsimp; linarith, by dsimp; linarith, rfl⟩
  have hprod : E = Ioo (-b) b ×ˢ {bottomLevel} := by
    ext p
    simp only [E, mem_ofPred_eq, mem_prod, mem_Ioo, mem_singleton_iff]
    tauto
  have hconn : IsPreconnected E := by
    rw [hprod]
    exact isPreconnected_Ioo.prod isPreconnected_singleton
  have hcomponent (p : ℝ × ℝ) (hp : p ∈ E) : connectedComponentIn D p = E := by
    have hpD := hEsub hp
    have hmem : connectedComponentIn D p ∈ openEdges s := ⟨⟨p, hpD⟩, rfl⟩
    obtain ⟨F, hF, _⟩ := edge_unique_component s _ hmem
    have hpcomp := mem_connectedComponentIn hpD
    have hFC : F = .C := by
      by_contra hne
      have hneg := edge_inactive_negative s F _ hF p hpcomp .C (Ne.symm hne)
      exact (ne_of_lt hneg) ((hchar p).mp hp).2
    subst F
    apply Subset.antisymm
    · intro z hz
      exact (hchar z).mpr ⟨connectedComponentIn_subset D p hz, hF.2.2 hz⟩
    · exact hconn.subset_connectedComponentIn hp hEsub
  have hEC : IsComponentEdge s .C E := by
    refine ⟨?_, ⟨_, hzero⟩, fun p hp ↦ ((hchar p).mp hp).2⟩
    exact ⟨⟨(0, bottomLevel), hEsub hzero⟩, hcomponent _ hzero⟩
  have hclass : {E' | IsComponentEdge s .C E'} = {E} := by
    ext E'
    constructor
    · intro hE'
      obtain ⟨p, hp⟩ := hE'.2.1
      obtain ⟨z, hz⟩ := hE'.1
      have hpD := (openEdge_connected s hE'.1).1 hp
      have hpE := (hchar p).mpr ⟨hpD, hE'.2.2 hp⟩
      have hpc : connectedComponentIn D p = E' := by
        change connectedComponentIn D z.val = E' at hz
        rw [← hz] at hp
        exact (connectedComponentIn_eq hp).symm.trans hz
      exact hpc.symm.trans (hcomponent p hpE)
    · intro h
      exact (mem_singleton_iff.mp h) ▸ hEC
  have hclosure : closure E = Icc (-b) b ×ˢ {bottomLevel} := by
    rw [hprod, closure_prod_eq, closure_Ioo hbb.ne, closure_singleton]
  have hend : closure E \ E = {(-b, bottomLevel), (b, bottomLevel)} := by
    ext p
    rw [hclosure]
    simp only [mem_sdiff, mem_prod, mem_Icc, mem_singleton_iff,
      E, mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨⟨⟨hl, hr⟩, hy⟩, hn⟩
      by_cases hx : p.1 = -b
      · exact Or.inl (Prod.ext hx hy)
      · have : p.1 = b := by
          by_contra hh
          exact hn ⟨lt_of_le_of_ne hl (Ne.symm hx), lt_of_le_of_ne hr hh, hy⟩
        exact Or.inr (Prod.ext this hy)
    · rintro (rfl | rfl) <;> simp <;> linarith
  have hsamples : edgeSamples s E = samplesC := by
    ext p
    constructor
    · rintro ⟨hp, (ha | hb') | hc⟩
      · obtain ⟨i, hi⟩ := ha.1
        have hd := (d_bounds s i).1
        have hy := hp.2.2
        dsimp [bottomLevel] at hy
        linarith
      · obtain ⟨i, hi⟩ := hb'.1
        have he := (e_bounds s i).1
        have hy := hp.2.2
        dsimp [bottomLevel] at hy
        linarith
      · exact hc
    · intro hp
      have heq : p = (0, bottomLevel) := hp
      subst p
      exact ⟨hzero, Or.inr rfl⟩
  exact ⟨b, hb, hclass, hend, hleft, hright, hzero, hsamples⟩

/-- The unconditional source bottom-edge enumeration, §2.3, line 221.
Apply `bottomEdgeEnumeration_of_geometry` to the source geometry for `s ≥ 2`.
DAG node `G04B_BottomEdgeEnumeration`. -/
theorem bottomEdgeEnumeration (s : ℕ) (hs : 2 ≤ s) :
    ∃ b : ℝ, 1 < b ∧
    let E : Set (ℝ × ℝ) := {p | -b < p.1 ∧ p.1 < b ∧ p.2 = bottomLevel}
    {E' | IsComponentEdge s .C E'} = {E} ∧
      closure E \ E = {(-b, bottomLevel), (b, bottomLevel)} ∧
      (-b, bottomLevel) ∈ vertices s ∧ (b, bottomLevel) ∈ vertices s ∧
      (0, bottomLevel) ∈ E ∧ edgeSamples s E = samplesC := by
  obtain ⟨g⟩ := ChebyshevGeometry.exists_geometry s hs
  exact bottomEdgeEnumeration_of_geometry s g

end Hilbert16.SamplingData
