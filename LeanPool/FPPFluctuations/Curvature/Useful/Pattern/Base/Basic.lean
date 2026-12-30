/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.PtNorm
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.Erase.RefillLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.ProductMeasure

/-!
Boxes, typicality and a one-edge success event for the pattern argument
(J1:677–739, J1:1246–1256), with the fixed-set resampling bound (J1:584–597).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice

/-- The box `B_{r,s,N}` of [Jacquet 2204.02021, §3.2]: the `ℓ¹` ball of radius `r N` around `N s`.
-/
def patBox (N r : ℕ) (s : Vertex 1) : Set (Vertex 1) :=
  {u | l1Dist u (N • s) ≤ r * N}

/-- The edges with both endpoints in `B`. -/
def edgesIn (B : Set (Vertex 1)) : Set (Edge 1) :=
  {e | ∀ x ∈ (e : Sym2 (Vertex 1)), x ∈ B}

/-- The configuration `ω` with the coordinates in `r` replaced by those of `ξ`. -/
noncomputable def replaceOn (r : Finset (Edge 1)) (ξ ω : Config 1) : Config 1 := by
  classical
  exact fun e => if e ∈ r then ξ e else ω e

/-- A walk stays in `B`. -/
def WalkIn {x y : Vertex 1} (B : Set (Vertex 1)) (γ : (latticeGraph 1).Walk x y) : Prop :=
  ∀ u ∈ γ.support, u ∈ B

/-- Typical box (bounded case of [Jacquet 2204.02021, §3.2], items (ii), (iii), with box-restricted
times so that the property is local): `τ = τ_*`, `δ` from (1.21), `μ` the time constant. -/
def IsTypicalBox (μ : PtNorm 1) (τ δ ε : ℝ) (N r₃ r₄ : ℕ) (s : Vertex 1) (ω : Config 1) : Prop :=
  (∀ u ∈ patBox N r₄ s, ∀ w ∈ patBox N r₄ s, N ≤ l1Dist u w →
      ∀ γ : (latticeGraph 1).Walk u w, WalkIn (patBox N r₄ s) γ →
        (τ + δ) * (l1Dist u w : ℝ) ≤ walkCost ω γ) ∧
  (∀ u ∈ patBox N r₃ s, ∀ w ∈ patBox N r₃ s,
      (∀ γ : (latticeGraph 1).Walk u w, WalkIn (patBox N r₄ s) γ →
        (1 - ε) * μ.val (point w - point u) - N ≤ walkCost ω γ) ∧
      ∃ γ : (latticeGraph 1).Walk u w, WalkIn (patBox N r₄ s) γ ∧
        (walkCost ω γ : ℝ) ≤ (1 + ε) * μ.val (point w - point u) + N)

/-- Typical box, unbounded case of [Jacquet 2204.02021, §2.1] (items (i)–(iii)), with box-restricted
times: from the centre every vertex of `B₂` is reached inside `B₃` within `a N`, no vertex of `∂B₃`
within `4 a N`; long paths in `B₃` cost at least `(τ+δ)`·distance; the total weight in `B₂` is `<
  Θ`. -/
def IsTypicalBoxU (τ δ : ℝ) (a Θ : ℝ) (N r₁ r₂ r₃ : ℕ) (s : Vertex 1) (ω : Config 1) : Prop :=
  (∀ w ∈ patBox N r₂ s, ∃ γ : (latticeGraph 1).Walk (N • s) w, WalkIn (patBox N r₃ s) γ ∧
      (walkCost ω γ : ℝ) ≤ a * N) ∧
  (∀ w : Vertex 1, l1Dist w (N • s) = r₃ * N → ∀ γ : (latticeGraph 1).Walk (N • s) w,
      WalkIn (patBox N r₃ s) γ → 4 * a * N ≤ walkCost ω γ) ∧
  (∀ u ∈ patBox N r₃ s, ∀ w ∈ patBox N r₃ s, (r₂ - r₁) * N ≤ l1Dist u w →
      ∀ γ : (latticeGraph 1).Walk u w, WalkIn (patBox N r₃ s) γ →
        (τ + δ) * (l1Dist u w : ℝ) ≤ walkCost ω γ) ∧
  (∑ᶠ e ∈ edgesIn (patBox N r₂ s), (ω e : ℝ)) < Θ

/-- Every geodesic from `0` to `z` crosses an edge of weight `≥ M` inside `B`. -/
def AllGeodesicsHeavyIn (M : ℝ≥0) (B : Set (Vertex 1)) (z : Vertex 1) (ω : Config 1) : Prop :=
  ∀ γ : (latticeGraph 1).Walk 0 z, walkCost ω γ = passageTime ω 0 z →
    ∃ d ∈ γ.darts, (∀ x ∈ d.edge, x ∈ B) ∧ M ≤ ω ⟨d.edge, d.edge_mem⟩

private theorem replaceOn_eq_apertureRefill (r : Finset (Edge 1)) (ξ ω : Config 1) :
    replaceOn r ξ ω = apertureRefill (r : Set (Edge 1)) ω ξ := by
  classical
  ext e
  by_cases he : e ∈ r
  · rw [apertureRefill_apply_mem _ _ _ (Finset.mem_coe.mpr he)]
    simp only [replaceOn, ite_eq_left he]
  · rw [apertureRefill_apply_notMem _ _ _ (fun h => he (Finset.mem_coe.mp h))]
    simp only [replaceOn, ite_eq_right he]

/-- Sum the success probabilities over the fixed resampling masks in the powerset of `K`. -/
theorem measure_mul_le_two_pow_card_mul_of_exists_replaceOn (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (K : Finset (Edge 1)) (A Good : Set (Config 1))
    (hA : MeasurableSet A) (hGood : MeasurableSet Good) (η : ℝ≥0∞)
    (h : ∀ ω ∈ Good, ∃ r ⊆ K, η ≤ P {ξ | replaceOn r ξ ω ∈ A}) :
    η * P Good ≤ 2 ^ K.card * P A := by
  classical
  let fiber (r : Finset (Edge 1)) (ω : Config 1) := P {ξ | replaceOn r ξ ω ∈ A}
  have hlaw (r : Finset (Edge 1)) :
      MeasurePreserving (fun q : Config 1 × Config 1 => replaceOn r q.2 q.1)
        (P.prod P) P := by
    simpa only [replaceOn_eq_apertureRefill] using
      measurePreserving_apertureRefill (r : Set (Edge 1)) hP
  have hm (r : Finset (Edge 1)) : Measurable (fiber r) :=
    measurable_measure_prodMk_left ((hlaw r).measurable hA)
  have hi (r : Finset (Edge 1)) : ∫⁻ ω, fiber r ω ∂P = P A := by
    have hr := congrArg (fun μ : Measure (Config 1) => μ A) (hlaw r).map_eq
    rw [Measure.map_apply (hlaw r).measurable hA,
      Measure.prod_apply ((hlaw r).measurable hA)] at hr
    exact hr
  have hsum (ω : Config 1) : Good.indicator (fun _ => η) ω ≤
      ∑ r ∈ K.powerset, fiber r ω := by
    by_cases hω : ω ∈ Good
    · obtain ⟨r, hr, hη⟩ := h ω hω
      rw [Set.indicator_of_mem hω]
      exact hη.trans (Finset.single_le_sum (f := fun q => fiber q ω)
        (fun _ _ => zero_le) (Finset.mem_powerset.mpr hr))
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  calc
    η * P Good = ∫⁻ ω, Good.indicator (fun _ => η) ω ∂P :=
      (lintegral_indicator_const hGood η).symm
    _ ≤ ∫⁻ ω, ∑ r ∈ K.powerset, fiber r ω ∂P := lintegral_mono hsum
    _ = 2 ^ K.card * P A := by
      rw [lintegral_finsetSum _ (fun r _ => hm r)]
      simp only [hi, Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow,
        Nat.cast_ofNat]

theorem measure_forall_mem_Icc_eq_prod (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (r : Finset (Edge 1)) (a b : Edge 1 → ℝ≥0) :
    P {ξ | ∀ e ∈ r, ξ e ∈ Icc (a e) (b e)} = ∏ e ∈ r, F (Icc (a e) (b e)) := by
  rw [IsIIDWeights.eq_infinitePi hP]
  exact Measure.infinitePi_pi (fun _ : Edge 1 => F) (s := r) (fun _ _ => measurableSet_Icc)

private theorem finite_patBox (N r : ℕ) (s : Vertex 1) : (patBox N r s).Finite := by
  let c : Vertex 1 := N • s
  let R : ℤ := (r * N : ℕ)
  let f (u : Vertex 1) : ℤ × ℤ := (u.1 - c.1, u.2 0 - c.2 0)
  have hf : Function.Injective f := by
    intro u v huv
    have h₁ := congrArg Prod.fst huv
    have h₂ := congrArg Prod.snd huv
    change u.1 - c.1 = v.1 - c.1 at h₁
    change u.2 0 - c.2 0 = v.2 0 - c.2 0 at h₂
    apply Prod.ext (sub_left_injective h₁)
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact sub_left_injective h₂
  have hfin : (Icc (-R) R ×ˢ Icc (-R) R).Finite :=
    (finite_Icc (-R) R).prod (finite_Icc (-R) R)
  refine (hfin.preimage hf.injOn).subset ?_
  intro u hu
  change l1Dist u c ≤ r * N at hu
  simp only [l1Dist, Fin.sum_univ_one] at hu
  change (u.1 - c.1 ∈ Icc (-R) R) ∧ (u.2 0 - c.2 0 ∈ Icc (-R) R)
  have h₁ : (u.1 - c.1).natAbs ≤ r * N := (Nat.le_add_right ..).trans hu
  have h₂ : (u.2 0 - c.2 0).natAbs ≤ r * N := (Nat.le_add_left ..).trans hu
  constructor
  · change -R ≤ u.1 - c.1 ∧ u.1 - c.1 ≤ R
    dsimp [R]
    omega
  · change -R ≤ u.2 0 - c.2 0 ∧ u.2 0 - c.2 0 ≤ R
    dsimp [R]
    omega

theorem finite_edgesIn_patBox (N r : ℕ) (s : Vertex 1) : (edgesIn (patBox N r s)).Finite := by
  have h := finite_patBox N r s
  have hp : (patBox N r s).sym2.Finite := by
    rw [Set.sym2_eq_mk_image]
    exact (h.prod h).image _
  exact (hp.preimage Subtype.val_injective.injOn).subset
    (fun _ he => Set.mem_sym2_iff_subset.mpr he)

private theorem pattern_walkCost_congr {B : Set (Vertex 1)} {ω ω' : Config 1}
    (h : ∀ e ∈ edgesIn B, ω e = ω' e)
    {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y) (hγ : WalkIn B γ) :
    walkCost ω γ = walkCost ω' γ := by
  apply walkCost_congr
  intro e he
  exact h e (fun u hu => hγ u (SimpleGraph.Walk.mem_support_of_mem_edges he hu))

theorem isTypicalBox_congr (μ : PtNorm 1) (τ δ ε : ℝ) (N r₃ r₄ : ℕ) (s : Vertex 1)
    {ω ω' : Config 1} (h : ∀ e ∈ edgesIn (patBox N r₄ s), ω e = ω' e) :
    IsTypicalBox μ τ δ ε N r₃ r₄ s ω ↔ IsTypicalBox μ τ δ ε N r₃ r₄ s ω' := by
  have transfer {α β : Config 1} (he : ∀ e ∈ edgesIn (patBox N r₄ s), α e = β e)
      (ht : IsTypicalBox μ τ δ ε N r₃ r₄ s α) :
      IsTypicalBox μ τ δ ε N r₃ r₄ s β := by
    refine ⟨?_, ?_⟩
    · intro u hu w hw hdist γ hγ
      rw [← pattern_walkCost_congr he γ hγ]
      exact ht.1 u hu w hw hdist γ hγ
    · intro u hu w hw
      obtain ⟨hl, γ, hγ, hcost⟩ := ht.2 u hu w hw
      refine ⟨fun p hp => ?_, γ, hγ, ?_⟩
      · rw [← pattern_walkCost_congr he p hp]
        exact hl p hp
      · rwa [← pattern_walkCost_congr he γ hγ]
  exact ⟨transfer h, transfer (fun e he => (h e he).symm)⟩

theorem isTypicalBoxU_congr (τ δ a Θ : ℝ) (N r₁ r₂ r₃ : ℕ) (s : Vertex 1)
    {ω ω' : Config 1} (h : ∀ e ∈ edgesIn (patBox N r₃ s), ω e = ω' e) :
    IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s ω ↔ IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s ω' := by
  have transfer {α β : Config 1} (he : ∀ e ∈ edgesIn (patBox N r₃ s), α e = β e)
      (ht : IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s α) :
      IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s β := by
    -- The reachability clause puts every endpoint of the inner box in the outer box.
    have hsub : patBox N r₂ s ⊆ patBox N r₃ s := by
      intro w hw
      obtain ⟨γ, hγ, _⟩ := ht.1 w hw
      exact hγ w γ.end_mem_support
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨γ, hγ, hc⟩ := ht.1 w hw
      exact ⟨γ, hγ, by rwa [← pattern_walkCost_congr he γ hγ]⟩
    · intro w hw γ hγ
      rw [← pattern_walkCost_congr he γ hγ]
      exact ht.2.1 w hw γ hγ
    · intro u hu w hw hd γ hγ
      rw [← pattern_walkCost_congr he γ hγ]
      exact ht.2.2.1 u hu w hw hd γ hγ
    · have hfin := finite_edgesIn_patBox N r₂ s
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      convert ht.2.2.2 using 1
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      apply Finset.sum_congr rfl
      intro e hem
      have hei : e ∈ edgesIn (patBox N r₂ s) := hfin.mem_toFinset.mp hem
      rw [he e (fun u hu => hsub (hei u hu))]
  exact ⟨transfer h, transfer (fun e he => (h e he).symm)⟩

private theorem measurable_pattern_longWalks (B : Set (Vertex 1)) (k : ℕ) (c : ℝ) :
    Measurable (fun ω : Config 1 =>
      ∀ u ∈ B, ∀ w ∈ B, k ≤ l1Dist u w →
        ∀ γ : (latticeGraph 1).Walk u w, WalkIn B γ →
          c * (l1Dist u w : ℝ) ≤ walkCost ω γ) := by
  refine Measurable.forall fun u => measurable_const.imp (Measurable.forall fun w => ?_)
  refine measurable_const.imp (measurable_const.imp (Measurable.forall fun γ => ?_))
  exact measurable_const.imp (measurableSet_le measurable_const (measurable_walkCost_real γ)).mem

theorem measurableSet_isTypicalBox (μ : PtNorm 1) (τ δ ε : ℝ) (N r₃ r₄ : ℕ) (s : Vertex 1) :
    MeasurableSet {ω | IsTypicalBox μ τ δ ε N r₃ r₄ s ω} := by
  apply Measurable.setOf
  refine (measurable_pattern_longWalks _ N (τ + δ)).and ?_
  refine Measurable.forall fun u => measurable_const.imp (Measurable.forall fun w => ?_)
  refine measurable_const.imp ((Measurable.forall fun γ => ?_).and (Measurable.exists fun γ => ?_))
  · exact measurable_const.imp
      (measurableSet_le measurable_const (measurable_walkCost_real γ)).mem
  · exact measurable_const.and
      (measurableSet_le (measurable_walkCost_real γ) measurable_const).mem

theorem measurableSet_isTypicalBoxU (τ δ a Θ : ℝ) (N r₁ r₂ r₃ : ℕ) (s : Vertex 1) :
    MeasurableSet {ω | IsTypicalBoxU τ δ a Θ N r₁ r₂ r₃ s ω} := by
  apply Measurable.setOf
  unfold IsTypicalBoxU
  refine Measurable.and ?_ (Measurable.and ?_
    ((measurable_pattern_longWalks _ ((r₂ - r₁) * N) (τ + δ)).and ?_))
  · refine Measurable.forall fun w => measurable_const.imp (Measurable.exists fun γ => ?_)
    exact measurable_const.and
      (measurableSet_le (measurable_walkCost_real γ) measurable_const).mem
  · refine Measurable.forall fun w => measurable_const.imp (Measurable.forall fun γ => ?_)
    exact measurable_const.imp
      (measurableSet_le measurable_const (measurable_walkCost_real γ)).mem
  · have hfin := finite_edgesIn_patBox N r₂ s
    simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact (measurableSet_lt
      (Finset.measurable_sum _ fun e _ => (measurable_pi_apply e).coe_nnreal_real)
      measurable_const).mem

theorem measurableSet_allGeodesicsHeavyIn (M : ℝ≥0) (B : Set (Vertex 1)) (z : Vertex 1) :
    MeasurableSet {ω | AllGeodesicsHeavyIn M B z ω} := by
  apply Measurable.setOf
  unfold AllGeodesicsHeavyIn
  let _ : Countable (latticeGraph 1).Dart :=
    SimpleGraph.Dart.toProd_injective.countable
  refine Measurable.forall fun γ =>
    (measurableSet_eq_fun (measurable_walkCost γ) (measurable_passageTime 0 z)).mem.imp
      (Measurable.exists fun (d : (latticeGraph 1).Dart) => ?_)
  exact measurable_const.and (measurable_const.and
    (measurableSet_le measurable_const (measurable_pi_apply (⟨d.edge, d.edge_mem⟩ : Edge 1))).mem)

end FPPCurvature
