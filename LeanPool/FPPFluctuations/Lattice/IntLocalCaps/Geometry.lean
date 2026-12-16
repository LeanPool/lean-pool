/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntWindow
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.FKG
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Geometry and finite intersections for the two parts of a windowed cap. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set SimpleGraph
open scoped NNReal ENNReal

theorem intCaps_coord (t w : ℝ) (hw : 0 < w) (x : Vertex 1) :
    intSpace t w hw x.1 (x.2 0) = scCoordY t w x := by
  rw [intSpace, scCell_vtx_self]

theorem intCaps_space (t w : ℝ) (hw : 0 < w) (a i : ℤ) :
    intSpace t w hw a i = ((i : ℝ) - t * a) / w := rfl

theorem intCaps_space_sub (t w : ℝ) (hw : 0 < w) (a c i j : ℤ) :
    intSpace t w hw c j - intSpace t w hw a i =
      ((j - i : ℝ) - t * (c - a)) / w := by
  simp only [intCaps_space, ← sub_div]
  ring

theorem intCaps_round (t w : ℝ) (hw : 0 < w) (a : ℤ) (s : ℝ) :
    |intSpace t w hw a (round (s * w + t * a)) - s| ≤ (1 / 2) / w := by
  rw [intCaps_space, show (((round (s * w + t * a) : ℤ) : ℝ) - t * a) / w - s =
      (((round (s * w + t * a) : ℤ) : ℝ) - (s * w + t * a)) / w by
        field_simp
        ring, abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact abs_sub_round _) hw.le

theorem intCaps_cover (s x D ε : ℝ) (hε : 0 < ε) (hx : |x - s| ≤ D) :
    ∃ k ∈ Finset.Icc ⌊-D / ε⌋ ⌊D / ε⌋, |x - (s + ε * (k : ℤ))| ≤ ε := by
  let k := ⌊(x - s) / ε⌋
  have hlo := Int.floor_le ((x - s) / ε)
  have hhi := Int.lt_floor_add_one ((x - s) / ε)
  refine ⟨k, Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right
    (abs_le.mp hx).1 hε.le), Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hx).2 hε.le)⟩,
      ?_⟩
  have hl := (le_div_iff₀ hε).mp hlo
  have hh := (div_lt_iff₀ hε).mp hhi
  apply abs_le.mpr
  constructor <;> linarith only [hl, hh, hε]

theorem intCaps_strip_support {a c : ℤ} {x y : Vertex 1}
    {p : (latticeGraph 1).Walk x y} (hp : IsStripWalk a c p) (hx : InStrip a c x)
    {z : Vertex 1} (hz : z ∈ p.support) : InStrip a c z := by
  rw [← Walk.cons_map_snd_darts, List.mem_cons, List.mem_map] at hz
  rcases hz with rfl | ⟨d, hd, rfl⟩
  · exact hx
  · exact (hp d hd).1 _ (Sym2.mem_mk_right _ _)

private theorem intCaps_strip_mono {a b c d : ℤ} (ha : a ≤ b) (hc : c ≤ d)
    {x y : Vertex 1} {p : (latticeGraph 1).Walk x y} (hp : IsStripWalk b c p) :
    IsStripWalk a d p := by
  intro e he
  have hh := hp e he
  refine ⟨fun z hz => ⟨ha.trans (hh.1 z hz).1, (hh.1 z hz).2.trans hc⟩, ?_⟩
  rintro ⟨j, hj, hj'⟩
  have hb := hh.1 e.fst (Sym2.mem_mk_left _ _)
  have heq := hj' e.fst (Sym2.mem_mk_left _ _)
  apply hh.2
  refine ⟨j, ?_, hj'⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hj ⊢
  omega

theorem intCaps_join {μ : PtNorm 1} {t b w s R H₁ H₂ H : ℝ} {hw : 0 < w}
    {a c d i j k : ℤ} (hac : a ≤ c) (hcd : c ≤ d) (hH : H₁ + H₂ ≤ H)
    {ω : Config 1}
    (h₁ : ω ∈ intWindowLinks μ t b w hw a c s R H₁ {i} {j})
    (h₂ : ω ∈ intWindowLinks μ t b w hw c d s R H₂ {j} {k}) :
    ω ∈ intWindowLinks μ t b w hw a d s R H {i} {k} := by
  classical
  intro u hu v hv
  rw [mem_singleton_iff.mp hu, mem_singleton_iff.mp hv]
  obtain ⟨p, _, hp, hpc⟩ := h₁ i rfl j rfl
  obtain ⟨q, _, hq, hqc⟩ := h₂ j rfl k rfl
  let γ := p.append q
  have hg := (intCaps_strip_mono le_rfl hcd hp.1).append (intCaps_strip_mono hac le_rfl hq.1)
  refine ⟨γ.bypass, γ.bypass_isPath, ⟨hg.bypass, ?_⟩, ?_⟩
  · intro z hz
    have hz' := γ.support_bypass_subset_support hz
    have hz'' : z ∈ p.support ∨ z ∈ q.support.tail := by
      simpa only [γ, Walk.support_append, List.mem_append] using hz'
    exact hz''.elim (hp.2 z) (fun h => hq.2 z (List.mem_of_mem_tail h))
  · have hlin : scLinear μ t b (vtx c j - vtx a i) + scLinear μ t b (vtx d k - vtx c j) =
        scLinear μ t b (vtx d k - vtx a i) := by
      simp only [scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      ring
    have hloop : (walkCost ω γ.bypass : ℝ) ≤ walkCost ω γ :=
      NNReal.coe_le_coe.mpr (walkCost_bypass_le ω γ)
    have hcost : (walkCost ω γ : ℝ) = walkCost ω p + walkCost ω q := by
      simp only [γ, walkCost_append, NNReal.coe_add]
    linarith only [hlin, hloop, hcost, hpc, hqc, hH]

theorem intCaps_measure_iInter_ge {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {ι : Type*} (I : Finset ι) (E : ι → Set (Config 1)) (r : ℝ≥0∞)
    (hm : ∀ i ∈ I, MeasurableSet (E i)) (hl : ∀ i ∈ I, IsLowerSet (E i))
    (hr : ∀ i ∈ I, r ≤ P (E i)) :
    r ^ I.card ≤ P (⋂ i ∈ I, E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.set_biInter_insert]
    have hmem : ∀ j ∈ I, j ∈ insert i I := fun j hj => Finset.mem_insert_of_mem hj
    have hmeas : MeasurableSet (⋂ j ∈ I, E j) :=
      I.measurableSet_biInter fun j hj => hm j (hmem j hj)
    have hlow : IsLowerSet (⋂ j ∈ I, E j) := by
      intro x y hxy hy
      simp only [mem_iInter] at hy ⊢
      exact fun j hj => hl j (hmem j hj) hxy (hy j hj)
    exact (mul_le_mul' (hr i (Finset.mem_insert_self i I))
      (ih (fun j hj => hm j (hmem j hj)) (fun j hj => hl j (hmem j hj))
        (fun j hj => hr j (hmem j hj)))).trans
      (measure_mul_measure_le_measure_inter_of_isLowerSet hP
        (hl i (Finset.mem_insert_self i I)) hlow (hm i (Finset.mem_insert_self i I)) hmeas)

end FPPLattice

end
