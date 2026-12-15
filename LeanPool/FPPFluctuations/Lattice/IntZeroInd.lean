/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Values
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.BK
import LeanPool.FPPFluctuations.Lattice.IntLimitAssoc
import LeanPool.FPPFluctuations.Lattice.IntZeroLocal.Miss
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.ConcentrationRestricted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Metrizable.Urysohn

/-!
Zero-hit independence for separated compact windows, following
`intrinsic.tex`, lines 421–443.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

section Discrete

variable (μ : PtNorm 1) (t b q w M η δ : ℝ)
  (hq : 0 < q) (hw : 0 < w) (N A : ℕ) (I Y : Set ℝ)
  (hI : I.Nonempty) (hY : Y.Nonempty)

/-- The finite-edge tests of simple strip walks, in physical weight units. -/
private noncomputable def zeroIndWalkTests : Set (Finset (Edge 1) × ℝ) :=
  {u | ∃ (i j : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)),
    |i| ≤ (A : ℤ) ∧ p.IsPath ∧ IsStripWalk 0 N p ∧
    u = (walkEdgeFinset p, δ * q + scLinear μ t b (vtx N (j - i)) -
      q * M * (Metric.infDist (intSpace t w hw 0 i) I +
        Metric.infDist (intSpace t w hw N j) Y) - η * i)}

private theorem zeroInd_walkTests_countable :
    (zeroIndWalkTests μ t b q w M η δ hw N A I Y).Countable := by
  let f (z : Σ ij : ℤ × ℤ, (latticeGraph 1).Walk (vtx 0 ij.1) (vtx N ij.2)) :=
    (walkEdgeFinset z.2, δ * q + scLinear μ t b (vtx N (z.1.2 - z.1.1)) -
      q * M * (Metric.infDist (intSpace t w hw 0 z.1.1) I +
        Metric.infDist (intSpace t w hw N z.1.2) Y) - η * z.1.1)
  apply (countable_range f).mono
  rintro _ ⟨i, j, p, _, _, _, rfl⟩
  exact ⟨⟨(i, j), p⟩, rfl⟩

private theorem zeroInd_sum_lt_iff (ω : Config 1) {i j : ℤ}
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) (hp : p.IsPath) :
    (∑ e ∈ walkEdgeFinset p, (ω e : ℝ)) <
      δ * q + scLinear μ t b (vtx N (j - i)) -
        q * M * (Metric.infDist (intSpace t w hw 0 i) I +
          Metric.infDist (intSpace t w hw N j) Y) - η * i ↔
    (intSoftPathCost μ t b q w M η hq hw N I Y hI hY ω p : EReal) < (δ : EReal) := by
  rw [← walkCost_eq_sum_walkEdgeFinset ω p hp, EReal.coe_lt_coe_iff, intSoftPathCost,
    div_lt_iff₀ hq]
  constructor <;> intro hx <;> linarith only [hx]

private theorem zeroInd_witness_subset :
    witnessEvent (zeroIndWalkTests μ t b q w M η δ hw N A I Y) ⊆
      {ω | intSoftMinimum μ t b q w M η hq hw N A I Y hI hY ω < (δ : EReal)} := by
  rintro ω ⟨_, ⟨i, j, p, hi, hp, hs, rfl⟩, hcost⟩
  change intSoftMinimum μ t b q w M η hq hw N A I Y hI hY ω < (δ : EReal)
  rw [intSoftMinimum_eq_iInf_intSoftPathCost]
  refine lt_of_le_of_lt ?_
    ((zeroInd_sum_lt_iff μ t b q w M η δ hq hw N I Y hI hY ω p hp).mp hcost)
  exact (iInf_le _ i).trans ((iInf_le _ hi).trans ((iInf_le _ j).trans
    ((iInf_le _ p).trans (iInf_le _ hs))))

private theorem zeroInd_edge_mem {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) {e : Edge 1} (he : e ∈ walkEdgeFinset p) :
    e.val ∈ p.edges := by
  classical
  rw [walkEdgeFinset, List.mem_toFinset, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  rw [SimpleGraph.Walk.edges]
  exact List.mem_map.mpr ⟨d, hd, rfl⟩

private theorem zeroInd_edges_disjoint {u v u' v' : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (p' : (latticeGraph 1).Walk u' v')
    (h : ¬ ∃ z, z ∈ p.support ∧ z ∈ p'.support) :
    Disjoint (walkEdgeFinset p) (walkEdgeFinset p') := by
  classical
  refine Finset.disjoint_left.mpr fun e he he' => h ?_
  obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective e.val
  have hx : x ∈ e.val := hxy ▸ Sym2.mem_mk_left x y
  exact ⟨x, p.mem_support_of_mem_edges (zeroInd_edge_mem p he) hx,
    p'.mem_support_of_mem_edges (zeroInd_edge_mem p' he') hx⟩

end Discrete

/-- An outcome with two cheap localized optimizers is either a meeting outcome
or has disjoint strict finite-edge certificates. -/
private theorem zeroInd_discrete_bound
    {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w M η δ gap : ℝ) (hq : 0 < q) (hw : 0 < w)
    (N A : ℕ) (I J Y : Set ℝ) (hI : I.Nonempty) (hJ : J.Nonempty) (hY : Y.Nonempty) :
    let f := intSoftMinimum μ t b q w M η hq hw N A I Y hI hY
    let g := intSoftMinimum μ t b q w M (-η) hq hw N A J Y hJ hY
    let bad (s : Config 1 → EReal) (I : Set ℝ) (hI : I.Nonempty) (η : ℝ) :=
      {ω | s ω < (δ : EReal) ∧ (s ω < ((-δ : ℝ) : EReal) ∨
        ¬ ∃ (i y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)),
          |i| ≤ (A : ℤ) ∧ Metric.infDist (intSpace t w hw 0 i) I < gap / 8 ∧
          p.IsPath ∧ IsStripWalk 0 N p ∧
          (intSoftPathCost μ t b q w M η hq hw N I Y hI hY ω p : EReal) = s ω)}
    P {ω | f ω < (δ : EReal) ∧ g ω < (δ : EReal)} ≤
      P {ω | f ω < (δ : EReal)} * P {ω | g ω < (δ : EReal)} +
        (P (intSoftMeet μ t b q w M η δ gap hq hw N A I J Y hI hJ hY) +
          (P (bad f I hI η) + P (bad g J hJ (-η)))) := by
  intro f g bad
  let W : Fin 2 → Set (Finset (Edge 1) × ℝ) :=
    ![zeroIndWalkTests μ t b q w M η δ hw N A I Y,
      zeroIndWalkTests μ t b q w M (-η) δ hw N A J Y]
  let meet := intSoftMeet μ t b q w M η δ gap hq hw N A I J Y hI hJ hY
  have hsub : {ω | f ω < (δ : EReal) ∧ g ω < (δ : EReal)} ⊆
      disjointWitnessEvent W ∪ (meet ∪ (bad f I hI η ∪ bad g J hJ (-η))) := by
    intro ω ⟨hf, hg⟩
    by_cases hbf : ω ∈ bad f I hI η
    · exact Or.inr (Or.inr (Or.inl hbf))
    by_cases hbg : ω ∈ bad g J hJ (-η)
    · exact Or.inr (Or.inr (Or.inr hbg))
    have hloF : ((-δ : ℝ) : EReal) ≤ f ω :=
      le_of_not_gt fun h => hbf ⟨hf, Or.inl h⟩
    have hloG : ((-δ : ℝ) : EReal) ≤ g ω :=
      le_of_not_gt fun h => hbg ⟨hg, Or.inl h⟩
    have hopF : _ := not_not.mp fun h => hbf ⟨hf, Or.inr h⟩
    have hopG : _ := not_not.mp fun h => hbg ⟨hg, Or.inr h⟩
    obtain ⟨i, j, p, hi, hnear, hp, hs, hval⟩ := hopF
    obtain ⟨i', j', p', hi', hnear', hp', hs', hval'⟩ := hopG
    by_cases hm : ∃ z, z ∈ p.support ∧ z ∈ p'.support
    · exact Or.inr (Or.inl ⟨⟨hloF, hf.le⟩, ⟨hloG, hg.le⟩,
        i, j, i', j', hi, hi', hnear, hnear', p, p', hp, hp', hs, hs', hval, hval', hm⟩)
    left
    let edgeTest (I : Set ℝ) (η : ℝ) (i j : ℤ)
        (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) : Finset (Edge 1) × ℝ :=
      (walkEdgeFinset p, δ * q + scLinear μ t b (vtx N (j - i)) -
        q * M * (Metric.infDist (intSpace t w hw 0 i) I +
          Metric.infDist (intSpace t w hw N j) Y) - η * i)
    let tests : Fin 2 → Finset (Edge 1) × ℝ :=
      ![edgeTest I η i j p, edgeTest J (-η) i' j' p']
    refine ⟨tests, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨i, j, p, hi, hp, hs, rfl⟩
      · exact ⟨i', j', p', hi', hp', hs', rfl⟩
    · have hd := zeroInd_edges_disjoint p p' hm
      intro k l hkl
      fin_cases k <;> fin_cases l
      · exact (hkl rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hkl rfl).elim
    · intro k
      fin_cases k
      · exact (zeroInd_sum_lt_iff μ t b q w M η δ hq hw N I Y hI hY ω p hp).mpr
          (hval ▸ hf)
      · exact (zeroInd_sum_lt_iff μ t b q w M (-η) δ hq hw N J Y hJ hY ω p' hp').mpr
          (hval' ▸ hg)
  have hbk := measure_disjointWitnessEvent_le hP W
  rw [Fin.prod_univ_two] at hbk
  have hfg : P (witnessEvent (W 0)) * P (witnessEvent (W 1)) ≤
      P {ω | f ω < (δ : EReal)} * P {ω | g ω < (δ : EReal)} :=
    mul_le_mul' (measure_mono (zeroInd_witness_subset μ t b q w M η δ hq hw N A I Y hI hY))
      (measure_mono (zeroInd_witness_subset μ t b q w M (-η) δ hq hw N A J Y hJ hY))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (hbk.trans hfg) ((measure_union_le _ _).trans
      (add_le_add_right (measure_union_le _ _) _))))

/-- If every direction assignment is eventually good, then at all sufficiently
large lengths every admissible direction is good. -/
private theorem zeroInd_eventually_all_directions (good : ℕ+ → ℝ → Prop)
    (h : ∀ t : ℕ+ → ℝ, (∀ m, |t m| ≤ 1) → ∀ᶠ m in atTop, good m (t m)) :
    ∀ᶠ m in atTop, ∀ t : ℝ, |t| ≤ 1 → good m t := by
  classical
  let t (m : ℕ+) :=
    if e : ∃ t : ℝ, |t| ≤ 1 ∧ ¬ good m t then e.choose else 0
  have ht (m : ℕ+) : |t m| ≤ 1 := by
    unfold t
    split
    · exact (Classical.choose_spec ‹∃ t : ℝ, |t| ≤ 1 ∧ ¬ good m t›).1
    · simp
  filter_upwards [h t ht] with m hm u hu
  by_contra hbad
  have he : ∃ t : ℝ, |t| ≤ 1 ∧ ¬ good m t := ⟨u, hu, hbad⟩
  rw [show t m = he.choose from dite_eq_left he] at hm
  exact he.choose_spec.2 hm

private theorem zeroInd_pnat_tendsto {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hnpos : ∀ j, 0 < n j) :
    Tendsto (fun j => (⟨n j, hnpos j⟩ : ℕ+)) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  exact hn.eventually (eventually_ge_atTop (m : ℕ))

/-- The length exponent in the meeting estimate leaves a positive power in the
ratio of the entrance cutoff to the squared fluctuation scale. -/
private theorem zeroInd_cutoff_tendsto (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (hnpos : ∀ j, 0 < n j)
    (ht : ∀ j, |t j| ≤ 1) (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    {C ξ : ℝ} (hC : 0 < C) (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 6)
    (hpow : ∀ m : ℕ+, ∀ u : ℝ, |u| ≤ 1 →
      scaleR μ (m : ℕ) u ≤ C * ((m : ℕ) : ℝ) ^ (1 / 2 - ξ)) :
    Tendsto (fun j => (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) /
      scaleR μ (n j) (t j) ^ 2) atTop atTop := by
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hfloor : ∀ᶠ j in atTop, 2 ≤ (n j : ℝ) ^ (1 - ξ / 2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - ξ / 2)).comp hnR).eventually
      (eventually_ge_atTop 2)
  have hlow : Tendsto (fun j => (2 * C ^ 2)⁻¹ * (n j : ℝ) ^ (3 * ξ / 2)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity)).mpr
      ((tendsto_rpow_atTop (by positivity : 0 < 3 * ξ / 2)).comp hnR)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [hfloor] with j hj
  let x : ℝ := n j
  have hx : 0 < x := Nat.cast_pos.mpr (hnpos j)
  have hmul : x ^ (3 * ξ / 2) * x ^ (1 - 2 * ξ) = x ^ (1 - ξ / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hq2 : scaleR μ (n j) (t j) ^ 2 ≤ C ^ 2 * x ^ (1 - 2 * ξ) := by
    calc
      _ ≤ (C * x ^ (1 / 2 - ξ)) ^ 2 :=
        pow_le_pow_left₀ (hq j).le (hpow ⟨n j, hnpos j⟩ (t j) (ht j)) 2
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
        congr 2
        norm_num
        ring
  have hfl : x ^ (1 - ξ / 2) / 2 ≤ (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) := by
    unfold intNomeetCutoff
    change x ^ (1 - ξ / 2) / 2 ≤ (⌊x ^ (1 - ξ / 2)⌋₊ : ℝ)
    exact le_of_lt (by linarith only [hj, Nat.lt_floor_add_one (x ^ (1 - ξ / 2))])
  apply (le_div_iff₀ (sq_pos_of_pos (hq j))).mpr
  change (2 * C ^ 2)⁻¹ * x ^ (3 * ξ / 2) * scaleR μ (n j) (t j) ^ 2 ≤ _
  calc
    _ ≤ (2 * C ^ 2)⁻¹ * x ^ (3 * ξ / 2) * (C ^ 2 * x ^ (1 - 2 * ξ)) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    _ = x ^ (1 - ξ / 2) / 2 := by
      rw [show (2 * C ^ 2)⁻¹ * x ^ (3 * ξ / 2) * (C ^ 2 * x ^ (1 - 2 * ξ)) =
        (2 * C ^ 2)⁻¹ * C ^ 2 * (x ^ (3 * ξ / 2) * x ^ (1 - 2 * ξ)) by ring, hmul]
      field_simp
    _ ≤ _ := hfl

private theorem zeroInd_eventually_prob_lt {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (D : ι → Set Ω) {ε ε' : ℝ}
    (hε : 0 ≤ ε) (hee : ε < ε')
    (h : Filter.limsup (fun i => P (D i)) l ≤ ENNReal.ofReal ε) :
    ∀ᶠ i in l, P (D i) < ENNReal.ofReal ε' :=
  eventually_lt_of_limsup_lt (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (hε.trans_lt hee)).mpr hee)) (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)

private theorem zeroInd_pos_continuity_level (V : ProbabilityMeasure (EReal × EReal))
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧
      (V : Measure (EReal × EReal)) {p | p.1 = (δ : EReal)} = 0 ∧
      (V : Measure (EReal × EReal)) {p | p.2 = (δ : EReal)} = 0 := by
  let U := (V : Measure (EReal × EReal))
  have h₁ := Measure.countable_meas_level_set_pos (μ := U) measurable_fst
  have h₂ := Measure.countable_meas_level_set_pos (μ := U) measurable_snd
  have hd := ((h₁.union h₂).preimage EReal.coe_injective).dense_compl ℝ
  obtain ⟨δ, hδ, hbad⟩ := hd.inter_open_nonempty (Ioo 0 r) isOpen_Ioo (nonempty_Ioo.mpr hr)
  exact ⟨δ, hδ.1, hδ.2, nonpos_iff_eq_zero.mp (not_lt.mp fun h => hbad (Or.inl h)),
    nonpos_iff_eq_zero.mp (not_lt.mp fun h => hbad (Or.inr h))⟩

private theorem zeroInd_frontier_sublevel {Ω : Type*} [TopologicalSpace Ω]
    {f : Ω → EReal} (hf : Continuous f) (δ : ℝ) :
    frontier {p | f p < δ} ⊆ {p | f p = δ} := by
  have h := hf.frontier_preimage_subset (Iio (δ : EReal))
  rwa [frontier_Iio' ⟨⊥, EReal.bot_lt_coe δ⟩] at h

private theorem zeroInd_tendsto_measure_sublevel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V : ProbabilityMeasure (EReal × EReal))
    (Vdisc : ℕ → ProbabilityMeasure (EReal × EReal))
    {f g : ℕ → Ω → EReal} (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hd : ∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (fun ω => (f j ω, g j ω)))
    (hl : Tendsto Vdisc atTop (𝓝 V)) (δ : ℝ)
    (h₁ : (V : Measure (EReal × EReal)) {p | p.1 = (δ : EReal)} = 0)
    (h₂ : (V : Measure (EReal × EReal)) {p | p.2 = (δ : EReal)} = 0) :
    let U := (V : Measure (EReal × EReal))
    Tendsto (fun j => P {ω | f j ω < (δ : EReal)}) atTop
      (𝓝 (U {p | p.1 < (δ : EReal)})) ∧
    Tendsto (fun j => P {ω | g j ω < (δ : EReal)}) atTop
      (𝓝 (U {p | p.2 < (δ : EReal)})) ∧
    Tendsto (fun j => P {ω | f j ω < (δ : EReal) ∧ g j ω < (δ : EReal)}) atTop
      (𝓝 (U {p | p.1 < (δ : EReal) ∧ p.2 < (δ : EReal)})) := by
  intro U
  let S : Set (EReal × EReal) := {p | p.1 < (δ : EReal)}
  let T : Set (EReal × EReal) := {p | p.2 < (δ : EReal)}
  have hS : IsOpen S := isOpen_lt continuous_fst continuous_const
  have hT : IsOpen T := isOpen_lt continuous_snd continuous_const
  have hSf : U (frontier S) = 0 :=
    measure_mono_null (zeroInd_frontier_sublevel continuous_fst δ) h₁
  have hTf : U (frontier T) = 0 :=
    measure_mono_null (zeroInd_frontier_sublevel continuous_snd δ) h₂
  have hSTf : U (frontier (S ∩ T)) = 0 :=
    measure_mono_null (frontier_inter_subset S T) (measure_union_null
      (measure_mono_null inter_subset_left hSf) (measure_mono_null inter_subset_right hTf))
  have conv (D : Set (EReal × EReal)) (hm : MeasurableSet D) (hn : U (frontier D) = 0) :
      Tendsto (fun j => P ((fun ω => (f j ω, g j ω)) ⁻¹' D)) atTop (𝓝 (U D)) := by
    refine (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl hn).congr fun j => ?_
    rw [hd j, Measure.map_apply ((hf j).prodMk (hg j)) hm]
  exact ⟨conv S hS.measurableSet hSf, conv T hT.measurableSet hTf,
    conv (S ∩ T) (hS.inter hT).measurableSet hSTf⟩

private theorem zeroInd_softValue_nonneg (E : intEpiSpace) (I Y : Set ℝ)
    (hI : I.Nonempty) (hY : Y.Nonempty) (γ M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ x y z, intEpiReach E x y z → γ * (y - x) ≤ z) :
    0 ≤ intZeroSoftValue E I Y hI hY γ M := by
  apply le_sInf
  rintro _ ⟨x, y, z, hr, rfl⟩
  apply EReal.coe_nonneg.mpr
  exact add_nonneg (sub_nonneg.mpr (hs x y z hr))
    (mul_nonneg hM (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg))

private theorem zeroInd_measure_sublevels_at_zero {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] {x : Ω → EReal} (hx : Measurable x)
    (hn : ∀ᵐ ω ∂Q, 0 ≤ x ω) :
    Tendsto (fun k : ℕ => Q {ω | x ω ≤ ((1 / ((k : ℝ) + 1) : ℝ) : EReal)}) atTop
      (𝓝 (Q {ω | x ω = 0})) := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  let U (k : ℕ) : Set Ω := {ω | x ω ≤ (r k : EReal)}
  have hU : Antitone U := by
    intro k l hkl ω hω
    change x ω ≤ (r l : EReal) at hω
    change x ω ≤ (r k : EReal)
    exact hω.trans (EReal.coe_le_coe_iff.mpr (one_div_le_one_div_of_le
      (by positivity) (add_le_add_left (Nat.cast_le.mpr hkl) 1)))
  have heq : (⋂ k, U k) = {ω | x ω ≤ 0} := by
    ext ω
    rw [Set.mem_iInter]
    constructor
    · intro hω
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (EReal.tendsto_coe.mpr hr)
        (Eventually.of_forall hω)
    · intro hω k
      exact hω.trans (EReal.coe_nonneg.mpr (by positivity : 0 ≤ r k))
  have hzero : Q {ω | x ω ≤ 0} = Q {ω | x ω = 0} := by
    apply measure_congr
    filter_upwards [hn] with ω hω
    exact ⟨fun h => le_antisymm h hω, fun h => h.le⟩
  rw [← hzero, ← heq]
  exact tendsto_measure_iInter_atTop
    (fun _ => (hx measurableSet_Iic).nullMeasurableSet) hU ⟨0, measure_ne_top Q _⟩

/-- Upper bounds at arbitrarily small positive levels imply the upper bound at
the joint zero event, using continuity of the two marginal measures from above. -/
private theorem zeroInd_measure_joint_zero_le {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsFiniteMeasure Q] {x y : Ω → EReal} (hx : Measurable x) (hy : Measurable y)
    (hxn : ∀ᵐ ω ∂Q, 0 ≤ x ω) (hyn : ∀ᵐ ω ∂Q, 0 ≤ y ω)
    (h : ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      Q {ω | x ω < (δ : EReal) ∧ y ω < (δ : EReal)} ≤
        Q {ω | x ω < (δ : EReal)} * Q {ω | y ω < (δ : EReal)} + ENNReal.ofReal r) :
    Q {ω | x ω = 0 ∧ y ω = 0} ≤ Q {ω | x ω = 0} * Q {ω | y ω = 0} := by
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hxlim := zeroInd_measure_sublevels_at_zero Q hx hxn
  have hylim := zeroInd_measure_sublevels_at_zero Q hy hyn
  have herr : Tendsto (fun k => ENNReal.ofReal (r k)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr
  have hprod := ENNReal.Tendsto.mul hxlim (Or.inr (measure_ne_top Q _)) hylim
    (Or.inr (measure_ne_top Q _))
  have hlim := hprod.add herr
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun k => ?_)
  obtain ⟨δ, hδ, hdr, hle⟩ := h (r k) (by positivity)
  have hd : (0 : EReal) < (δ : EReal) := EReal.coe_pos.mpr hδ
  have hδr : (δ : EReal) ≤ (r k : EReal) := EReal.coe_le_coe_iff.mpr hdr
  have hjoint : {ω | x ω = 0 ∧ y ω = 0} ⊆ {ω | x ω < (δ : EReal) ∧ y ω < (δ : EReal)} := by
    rintro ω ⟨he, he'⟩
    exact ⟨he ▸ hd, he' ▸ hd⟩
  have hxsub : {ω | x ω < (δ : EReal)} ⊆ {ω | x ω ≤ (r k : EReal)} :=
    fun _ hω => hω.le.trans hδr
  have hysub : {ω | y ω < (δ : EReal)} ⊆ {ω | y ω ≤ (r k : EReal)} :=
    fun _ hω => hω.le.trans hδr
  exact (measure_mono hjoint).trans (hle.trans
    (add_le_add_left (mul_le_mul' (measure_mono hxsub) (measure_mono hysub)) _))

/-- The small-sublevel BK argument gives independence of the two zero-hit events
under the published meeting, optimizer-localization, and joint-convergence estimates. -/
theorem int_zero_hits_indep_of_inputs
    {Adm : (F : Measure ℝ≥0) → [IsProbabilityMeasure F] → Prop}
    (h_int_nomeet_of_atom_lt_half : ∀
          (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ β : ℝ, 0 < β ∧ Integrable (fun x : ℝ≥0 => Real.exp (β * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
          ∃ C ξ : ℝ, 0 < C ∧ 0 < ξ ∧ ξ ≤ 1 / 6 ∧
            (∀ n : ℕ+, ∀ t : ℝ, |t| ≤ 1 →
              scaleR μ (n : ℕ) t ≤ C * ((n : ℕ) : ℝ) ^ (1 / 2 - ξ)) ∧
            ∀ (h M a b d e u v : ℝ), 0 < h → 10 ≤ M →
              ∀ (hab : a ≤ b) (hde : d ≤ e) (huv : u ≤ v), b < d →
              ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
                ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
                ∀ (t γ : ℕ+ → ℝ), (∀ n, |t n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
                Filter.limsup
                  (fun n => P (intNomeetMeet μ n (t n) (γ n) h ξ M δ a b d e u v hab hde huv))
                  atTop ≤ ENNReal.ofReal ε)
    (h_int_zero_soft_optimizer_error : ∀
          (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
          (hq : ∀ j, 0 < scaleR μ (n j) (t j))
          (K : ℝ) (_hK : 1 ≤ K)
          (_hcmp : ∀ᶠ j in atTop,
            envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
          (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
          (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
            P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
          (_hlim : Tendsto Ldisc atTop (𝓝 L))
          (γ : ℝ) (_hγ : |γ| ≤ 1)
          (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
            ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
          (M ξ : ℝ) (_hM : 10 ≤ M) (_hξ : 0 < ξ) (_hξ' : ξ ≤ 1 / 6)
          (hnpos : ∀ j, 0 < n j)
          (_hcutoff : Tendsto (fun j =>
            (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
            atTop atTop)
          (I Y : Set ℝ) (_hI : IsCompact I) (_hY : IsCompact Y)
          (hneI : I.Nonempty) (hneY : Y.Nonempty) (positive : Bool)
          (g : ℝ) (_hg : 0 < g) (ε : ℝ) (_hε : 0 < ε),
          ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
            Filter.limsup (fun j =>
              let m : ℕ+ := ⟨n j, hnpos j⟩
              let q := scaleR μ (n j) (t j)
              let w := q ^ 2
              let hw := sq_pos_of_pos (hq j)
              let b := intNomeetTilt μ m (t j) γ
              let N := intNomeetLength m 1
              let e := if positive then intNomeetPerturbation m else -intNomeetPerturbation m
              P {ω |
                let f := intZeroSoftSample μ m (t j) γ ξ M positive I Y hneI hneY (hq j) ω
                f < (δ : EReal) ∧ (f < ((-δ : ℝ) : EReal) ∨
                  ¬ ∃ (i y : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N y)),
                    |i| ≤ (intNomeetCutoff m ξ : ℤ) ∧
                    Metric.infDist (intSpace (t j) w hw 0 i) I < g / 8 ∧
                    p.IsPath ∧ IsStripWalk 0 N p ∧
                    (intSoftPathCost μ (t j) b q w M e (hq j) hw N I Y hneI hneY ω p : EReal) = f)})
              atTop ≤ ENNReal.ofReal ε)
    (h_int_zero_soft_samples_converge : ∀
          (F : Measure ℝ≥0) [IsProbabilityMeasure F]
          (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
          (_hatom : Adm F)
          (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
          (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
          (n : ℕ → ℕ) (t : ℕ → ℝ) (_hn : Tendsto n atTop atTop) (_ht : ∀ j, |t j| ≤ 1)
          (hq : ∀ j, 0 < scaleR μ (n j) (t j))
          (K : ℝ) (_hK : 1 ≤ K)
          (_hcmp : ∀ᶠ j in atTop,
            envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
          (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
          (_hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
            P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
          (_hlim : Tendsto Ldisc atTop (𝓝 L))
          (γ : ℝ) (_hγ : |γ| ≤ 1)
          (_hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
            ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
          (M ξ : ℝ) (_hM : 10 ≤ M) (_hξ : 0 < ξ) (_hξ' : ξ ≤ 1 / 6)
          (hnpos : ∀ j, 0 < n j)
          (_hcutoff : Tendsto (fun j =>
            (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2)
            atTop atTop)
          (I J Y : Set ℝ) (_hI : IsCompact I) (_hJ : IsCompact J) (_hY : IsCompact Y)
          (hneI : I.Nonempty) (hneJ : J.Nonempty) (hneY : Y.Nonempty),
          ∃ (V : ProbabilityMeasure (EReal × EReal)) (Vdisc : ℕ → ProbabilityMeasure (EReal ×
          EReal)),
            (V : Measure (EReal × EReal)) = (L : Measure intEpiSpace).map
              (fun E => (intZeroSoftValue E I Y hneI hneY γ M, intZeroSoftValue E J Y hneJ hneY γ
              M)) ∧
            (∀ j, (Vdisc j : Measure (EReal × EReal)) = P.map (fun ω =>
              (intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M true I Y hneI hneY (hq j) ω,
               intZeroSoftSample μ ⟨n j, hnpos j⟩ (t j) γ ξ M false J Y hneJ hneY (hq j) ω))) ∧
            Tendsto Vdisc atTop (𝓝 V))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : Adm F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (K : ℝ) (hK : 1 ≤ K)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hcmp : ∀ᶠ j in atTop,
      envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (n j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) (γ : ℝ) (hγ : |γ| ≤ 1)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z) :
    ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure intEpiSpace) B
      := by
  intro a b c d e f hab hbc hcd hef A B
  wlog hnpos : ∀ j, 0 < n j generalizing n t Ldisc
  · obtain ⟨J, hJ⟩ := eventually_atTop.1 (hn.eventually (eventually_ge_atTop 1))
    let sh (j : ℕ) := j + J
    have hsh : Tendsto sh atTop atTop := tendsto_add_atTop_nat J
    exact this (n ∘ sh) (t ∘ sh) (hn.comp hsh) (fun j => ht (sh j))
      (fun j => hq (sh j)) (hsh.eventually hcmp) (Ldisc ∘ sh)
      (fun j => hmap (sh j)) (hlim.comp hsh) (fun j => hJ (sh j) (Nat.le_add_left J j))
  let I := Icc a b
  let J := Icc c d
  let Y := Icc e f
  have hI : IsCompact I := isCompact_Icc
  have hJ : IsCompact J := isCompact_Icc
  have hY : IsCompact Y := isCompact_Icc
  have hi : I.Nonempty := nonempty_Icc.mpr hab
  have hj : J.Nonempty := nonempty_Icc.mpr hcd
  have hy : Y.Nonempty := nonempty_Icc.mpr hef
  apply le_antisymm ?_
  · have hassoc := int_limit_zero_window_hits_pos_assoc F P hP μ n n t hq L Ldisc hmap hlim
      I J Y Y hI hJ hY hY γ
    dsimp only at hassoc
    rw [int_zero_projection_window_eq_hit, int_zero_projection_window_eq_hit] at hassoc
    exact hassoc
  obtain ⟨C, ξ, hC, hξ, hξ', hpow, hmeet⟩ := h_int_nomeet_of_atom_lt_half F hexp hatom P hP μ hμ
  have hcutoff := zeroInd_cutoff_tendsto μ n t hn hnpos ht hq hC hξ hξ' hpow
  let M : ℝ := 10
  have hM : 10 ≤ M := le_rfl
  have hMp : 0 < M := by norm_num [M]
  let m (j : ℕ) : ℕ+ := ⟨n j, hnpos j⟩
  let x (E : intEpiSpace) := intZeroSoftValue E I Y hi hy γ M
  let y (E : intEpiSpace) := intZeroSoftValue E J Y hj hy γ M
  let X (j : ℕ) := intZeroSoftSample μ (m j) (t j) γ ξ M true I Y hi hy (hq j)
  let Z (j : ℕ) := intZeroSoftSample μ (m j) (t j) γ ξ M false J Y hj hy (hq j)
  let Q := (L : Measure intEpiSpace)
  have hx : Measurable x := int_zero_softValue_measurable I Y hi hy γ M
  have hy' : Measurable y := int_zero_softValue_measurable J Y hj hy γ M
  have hX (j : ℕ) : Measurable (X j) :=
    int_zero_softSample_measurable μ (m j) (t j) γ ξ M true I Y hi hy (hq j)
  have hZ (j : ℕ) : Measurable (Z j) :=
    int_zero_softSample_measurable μ (m j) (t j) γ ξ M false J Y hj hy (hq j)
  have hA : A =ᵐ[Q] {E | x E = 0} := by
    filter_upwards [hsupport] with E hs
    exact (int_zero_softValue_eq_zero_iff E I Y γ M hI hY hi hy hMp hs).symm
  have hB : B =ᵐ[Q] {E | y E = 0} := by
    filter_upwards [hsupport] with E hs
    exact (int_zero_softValue_eq_zero_iff E J Y γ M hJ hY hj hy hMp hs).symm
  change Q (A ∩ B) ≤ Q A * Q B
  rw [measure_congr (hA.inter hB), measure_congr hA, measure_congr hB]
  apply zeroInd_measure_joint_zero_le Q hx hy'
  · filter_upwards [hsupport] with E hs
    exact zeroInd_softValue_nonneg E I Y hi hy γ M hMp.le hs
  · filter_upwards [hsupport] with E hs
    exact zeroInd_softValue_nonneg E J Y hj hy γ M hMp.le hs
  intro r hr
  obtain ⟨V, Vdisc, hV, hVdisc, hVl⟩ :=
    h_int_zero_soft_samples_converge F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp
      L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ' hnpos hcutoff I J Y hI hJ hY hi hj hy
  have hr₆ : 0 < r / 6 := by positivity
  have hgap : 0 < c - b := sub_pos.mpr hbc
  obtain ⟨δm, hδm, hm⟩ := hmeet 1 M a b c d e f zero_lt_one hM hab hcd hef hbc (r / 6) hr₆
  obtain ⟨δx, hδx, hox⟩ :=
    h_int_zero_soft_optimizer_error F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp
      L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ' hnpos hcutoff I Y hI hY hi hy
      true (c - b) hgap (r / 6) hr₆
  obtain ⟨δy, hδy, hoy⟩ :=
    h_int_zero_soft_optimizer_error F hexp hatom P hP μ hμ n t hn ht hq K hK hcmp
      L Ldisc hmap hlim γ hγ hsupport M ξ hM hξ hξ' hnpos hcutoff J Y hJ hY hj hy
      false (c - b) hgap (r / 6) hr₆
  obtain ⟨δ, hδ, hδlt, hV₁, hV₂⟩ :=
    zeroInd_pos_continuity_level V
      (lt_min hr (lt_min hδm (lt_min hδx hδy)) : 0 < min r (min δm (min δx δy)))
  have hδr := hδlt.le.trans (min_le_left _ _)
  have hδm' := (hδlt.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδxy := (hδlt.le.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hlx, hly, hljoint⟩ :=
    zeroInd_tendsto_measure_sublevel P V Vdisc hX hZ hVdisc hVl δ hV₁ hV₂
  let U := (V : Measure (EReal × EReal))
  have hmap_test (D : Set (EReal × EReal)) (hD : MeasurableSet D) :
      U D = Q ((fun E => (x E, y E)) ⁻¹' D) := by
    exact (congrArg (fun Q' : Measure (EReal × EReal) => Q' D) hV).trans
      (Measure.map_apply (hx.prodMk hy') hD)
  rw [hmap_test _ (isOpen_lt continuous_fst continuous_const).measurableSet] at hlx
  rw [hmap_test _ (isOpen_lt continuous_snd continuous_const).measurableSet] at hly
  have htest : MeasurableSet {p : EReal × EReal | p.1 < (δ : EReal) ∧ p.2 < (δ : EReal)} :=
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).measurableSet
  rw [hmap_test _ htest] at hljoint
  refine ⟨δ, hδ, hδr, ?_⟩
  have hbudget : r / 6 < r / 3 := by linarith only [hr]
  have hevmeet := zeroInd_eventually_all_directions
    (fun m u => P (intNomeetMeet μ m u γ 1 ξ M δ a b c d e f hab hcd hef) < ENNReal.ofReal (r / 3))
    (fun u hu => zeroInd_eventually_prob_lt P atTop _ hr₆.le hbudget
      (hm δ hδ hδm' u (fun _ => γ) hu (fun _ => hγ)))
  have hmeet' := (zeroInd_pnat_tendsto hn hnpos).eventually hevmeet
  have hxerr := zeroInd_eventually_prob_lt P atTop _ hr₆.le hbudget
    (hox δ hδ (hδxy.trans (min_le_left _ _)))
  have hyerr := zeroInd_eventually_prob_lt P atTop _ hr₆.le hbudget
    (hoy δ hδ (hδxy.trans (min_le_right _ _)))
  have hadd : ENNReal.ofReal (r / 3) + (ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) =
      ENNReal.ofReal r := by
    have hp : 0 ≤ r / 3 := by positivity
    rw [← ENNReal.ofReal_add hp hp, ← ENNReal.ofReal_add hp (add_nonneg hp hp)]
    congr 1
    ring
  have hprod := ENNReal.Tendsto.mul hlx (Or.inr (measure_ne_top Q _)) hly (Or.inr (measure_ne_top Q
  _))
  apply le_of_tendsto_of_tendsto hljoint (hprod.add tendsto_const_nhds)
  filter_upwards [hmeet', hxerr, hyerr] with j hme hxe hye
  have hdis := zeroInd_discrete_bound hP μ (t j) (intNomeetTilt μ (m j) (t j) γ)
    (scaleR μ (n j) (t j)) (scaleR μ (n j) (t j) ^ 2) M (intNomeetPerturbation (m j))
    δ (c - b) (hq j) (sq_pos_of_pos (hq j)) (intNomeetLength (m j) 1)
    (intNomeetCutoff (m j) ξ) I J Y hi hj hy
  exact hdis.trans (add_le_add_right ((add_le_add (hme (t j) (ht j)).le (add_le_add hxe.le
  hye.le)).trans_eq hadd) _)

end FPPLattice
