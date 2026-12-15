/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.IntHyperspace
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Int

/-!
The finite grid epigraph of the reduced strip cost and its compactification
(intrinsic.tex, lines 220 and 389–399). The finite endpoint coordinates are
the image of a closed embedding of two discrete integer coordinates.
-/

public section

open CurvatureVariance Set TopologicalSpace Topology
open scoped ENNReal

namespace FPPLattice

/-- A finite point of the compactified epigraph. -/
@[expose] def intEpiReach (K : intEpiSpace) (x y z : ℝ) : Prop :=
  (((x, y, z) : ℝ × ℝ × ℝ) : OnePoint (ℝ × ℝ × ℝ)) ∈ (K : Set (OnePoint (ℝ × ℝ × ℝ)))

/-- A hit at the given tilted level with endpoints in the prescribed sets. -/
@[expose] def intEpiHit (K : intEpiSpace) (I Y : Set ℝ) (γ a : ℝ) : Prop :=
  ∃ x ∈ I, ∃ y ∈ Y, intEpiReach K x y (a + γ * (y - x))

/-- The finite grid epigraph, with the sign checked before converting a threshold to ENNReal. -/
@[expose] noncomputable def intGridEpiSet (μ : PtNorm 1) (t b q w : ℝ)
    (_hq : 0 < q) (hw : 0 < w) (a c : ℤ) (ω : Config 1) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ i j : ℤ, z.1 = intSpace t w hw a i ∧ z.2.1 = intSpace t w hw c j ∧
    let l := scLinear μ t b (vtx c j - vtx a i)
    0 ≤ q * z.2.2 + l ∧
      stripTime a c ω (vtx a i) (vtx c j) ≤ ENNReal.ofReal (q * z.2.2 + l)}

/-- The grid epigraph as a nonempty compact set including the point at infinity. -/
@[expose] noncomputable def intGridEpi (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ) (ω : Config 1) : intEpiSpace where
  carrier := closure (insert OnePoint.infty
    ((fun x : ℝ × ℝ × ℝ => (x : OnePoint (ℝ × ℝ × ℝ))) ''
      intGridEpiSet μ t b q w hq hw a c ω))
  isCompact' := isClosed_closure.isCompact
  nonempty' := ⟨OnePoint.infty, subset_closure (mem_insert _ _)⟩

private theorem int_isClosedEmbedding_space (t w : ℝ) (hw : 0 < w) (a : ℤ) :
    IsClosedEmbedding (intSpace t w hw a) := by
  let e : ℝ ≃ₜ ℝ :=
    (Homeomorph.addRight (-(t * (a : ℝ)))).trans
      (Homeomorph.mulRight₀ w⁻¹ (inv_ne_zero hw.ne'))
  have he : intSpace t w hw a = e ∘ ((↑) : ℤ → ℝ) := by
    funext i
    change ((i : ℝ) - t * a) / w = ((i : ℝ) + -(t * a)) * w⁻¹
    rw [sub_eq_add_neg, div_eq_mul_inv]
  rw [he]
  exact e.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real

private theorem int_isClosed_gridEpiSet (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ) (ω : Config 1) :
    IsClosed (intGridEpiSet μ t b q w hq hw a c ω) := by
  let f : ℤ × ℤ × ℝ → ℝ × ℝ × ℝ :=
    Prod.map (intSpace t w hw a) (Prod.map (intSpace t w hw c) id)
  have hf : IsClosedEmbedding f :=
    (int_isClosedEmbedding_space t w hw a).prodMap
      ((int_isClosedEmbedding_space t w hw c).prodMap (Homeomorph.refl ℝ).isClosedEmbedding)
  let l : ℤ × ℤ → ℝ := fun ij => scLinear μ t b (vtx c ij.2 - vtx a ij.1)
  let d : ℤ × ℤ → ℝ≥0∞ := fun ij => stripTime a c ω (vtx a ij.1) (vtx c ij.2)
  let ends : ℤ × ℤ × ℝ → ℤ × ℤ := fun p => (p.1, p.2.1)
  have hends : Continuous ends := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  let threshold : ℤ × ℤ × ℝ → ℝ := fun p => q * p.2.2 + l (ends p)
  have hthreshold : Continuous threshold :=
    (continuous_const.mul (continuous_snd.comp continuous_snd)).add
      ((continuous_of_discreteTopology : Continuous l).comp hends)
  let s : Set (ℤ × ℤ × ℝ) := {p | 0 ≤ threshold p ∧ d (ends p) ≤ ENNReal.ofReal (threshold p)}
  have hs : IsClosed s :=
    (isClosed_le continuous_const hthreshold).inter
      (isClosed_le ((continuous_of_discreteTopology : Continuous d).comp hends)
        (ENNReal.continuous_ofReal.comp hthreshold))
  have hImage : f '' s = intGridEpiSet μ t b q w hq hw a c ω := by
    ext p
    constructor
    · rintro ⟨⟨i, j, z⟩, hz, rfl⟩
      exact ⟨i, j, rfl, rfl, hz⟩
    · rintro ⟨i, j, hi, hj, hz⟩
      refine ⟨(i, j, p.2.2), hz, Prod.ext hi.symm (Prod.ext hj.symm rfl)⟩
  rw [← hImage]
  exact hf.isClosedMap s hs

/-- The carrier before taking closure is already closed in the compactification. -/
theorem int_gridEpi_carrier (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
    (a c : ℤ) (ω : Config 1) :
    (intGridEpi μ t b q w hq hw a c ω : Set (OnePoint (ℝ × ℝ × ℝ))) =
      insert OnePoint.infty (((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) ''
        intGridEpiSet μ t b q w hq hw a c ω) := by
  unfold intGridEpi
  change closure (insert OnePoint.infty _) = _
  apply IsClosed.closure_eq
  apply (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).mpr
  have heq : ((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) ⁻¹'
      insert OnePoint.infty (((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) ''
        intGridEpiSet μ t b q w hq hw a c ω) = intGridEpiSet μ t b q w hq hw a c ω := by
    ext x
    simp only [mem_preimage, mem_insert_iff, OnePoint.coe_ne_infty, false_or,
      OnePoint.coe_injective.mem_set_image]
  rw [heq]
  exact int_isClosed_gridEpiSet μ t b q w hq hw a c ω

theorem int_gridEpi_reach_iff (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
    (a c : ℤ) (ω : Config 1) (x y z : ℝ) :
    intEpiReach (intGridEpi μ t b q w hq hw a c ω) x y z ↔
      (x, y, z) ∈ intGridEpiSet μ t b q w hq hw a c ω := by
  rw [intEpiReach, int_gridEpi_carrier]
  simp only [mem_insert_iff, OnePoint.coe_ne_infty, false_or,
    OnePoint.coe_injective.mem_set_image]

theorem int_isClosed_epiHit {I Y : Set ℝ} (hI : IsCompact I) (hY : IsCompact Y) (γ a : ℝ) :
    IsClosed {K : intEpiSpace | intEpiHit K I Y γ a} := by
  let f : ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ) := fun p =>
    ((p.1, p.2, a + γ * (p.2 - p.1)) : ℝ × ℝ × ℝ)
  have hf : Continuous f := OnePoint.continuous_coe.comp
    (continuous_fst.prodMk (continuous_snd.prodMk
      (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_fst)))))
  have hG : IsClosed (f '' (I ×ˢ Y)) := ((hI.prod hY).image hf).isClosed
  have heq : {K : intEpiSpace | intEpiHit K I Y γ a} =
      {K : intEpiSpace | ((K : Set (OnePoint (ℝ × ℝ × ℝ))) ∩ f '' (I ×ˢ Y)).Nonempty} := by
    ext K
    constructor
    · rintro ⟨x, hx, y, hy, hz⟩
      exact ⟨f (x, y), hz, ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
    · rintro ⟨_, hz, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩⟩
      exact ⟨x, hx, y, hy, hz⟩
  rw [heq]
  exact NonemptyCompacts.isClosed_inter_nonempty_of_isClosed hG

/-- A hit strictly below the tilted level with endpoints in open sets is an open event. -/
theorem int_isOpen_epiHit_below {I Y : Set ℝ} (hI : IsOpen I) (hY : IsOpen Y) (γ a : ℝ) :
    IsOpen {K : intEpiSpace | ∃ x ∈ I, ∃ y ∈ Y, ∃ z,
      z < a + γ * (y - x) ∧ intEpiReach K x y z} := by
  let U : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ I ∧ p.2.1 ∈ Y ∧ p.2.2 < a + γ * (p.2.1 - p.1)}
  have hU : IsOpen U :=
    (hI.preimage continuous_fst).inter ((hY.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd)
        (continuous_const.add
          (continuous_const.mul ((continuous_fst.comp continuous_snd).sub continuous_fst)))))
  let V := ((↑) : ℝ × ℝ × ℝ → OnePoint (ℝ × ℝ × ℝ)) '' U
  have heq : {K : intEpiSpace | ∃ x ∈ I, ∃ y ∈ Y, ∃ z,
      z < a + γ * (y - x) ∧ intEpiReach K x y z} =
      {K : intEpiSpace | ((K : Set (OnePoint (ℝ × ℝ × ℝ))) ∩ V).Nonempty} := by
    ext K
    constructor
    · rintro ⟨x, hx, y, hy, z, hlt, hz⟩
      exact ⟨↑((x, y, z) : ℝ × ℝ × ℝ), hz, ⟨(x, y, z), ⟨hx, hy, hlt⟩, rfl⟩⟩
    · rintro ⟨_, hz, ⟨⟨x, y, z⟩, ⟨hx, hy, hlt⟩, rfl⟩⟩
      exact ⟨x, hx, y, hy, z, hlt, hz⟩
  rw [heq]
  exact NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (OnePoint.isOpen_image_coe.mpr hU)

end FPPLattice
