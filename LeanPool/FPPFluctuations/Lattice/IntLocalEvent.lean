/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Tactic.Linarith

/-! Finite-window cheap crossing tests for the variance argument in
`intrinsic.tex`, lines 590–611. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- A strip walk whose vertices stay within the transverse window. -/
@[expose] def intWindowWalk {x y : Vertex 1} (a b : ℤ) (t w R c : ℝ)
    (hw : 0 < w) (p : (latticeGraph 1).Walk x y) : Prop :=
  IsStripWalk a b p ∧ ∀ v ∈ p.support,
    |intSpace t w hw v.1 (v.2 0) - c| ≤ R

/-- Every admissible pair has a simple cheap crossing inside the window of cell `i`. -/
@[expose] noncomputable def intLocalTest (μ : PtNorm 1) (t b q w M R : ℝ)
    (hw : 0 < w) (a c i : ℤ) : Set (Config 1) :=
  {ω | ∀ u v : ℤ,
    intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1) →
    |intSpace t w hw c v - intSpace t w hw a u| ≤ M →
    ∃ p : (latticeGraph 1).Walk (vtx a u) (vtx c v),
      p.IsPath ∧ intWindowWalk a c t w R (i + 1 / 2 : ℝ) hw p ∧
      (walkCost ω p : ℝ) ≤ scLinear μ t b (vtx c v - vtx a u) - (M + 2) * q}

private theorem intLocal_walkCost_mono {ω ω' : Config 1} (h : ω ≤ ω') {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) : walkCost ω p ≤ walkCost ω' p := by
  induction p with
  | nil => exact le_rfl
  | cons _ _ ih =>
    rw [walkCost_cons, walkCost_cons]
    exact add_le_add (h _) ih

theorem int_measurableSet_localTest (μ : PtNorm 1) (t b q w M R : ℝ)
    (hw : 0 < w) (a c i : ℤ) :
    MeasurableSet (intLocalTest μ t b q w M R hw a c i) ∧
      IsLowerSet (intLocalTest μ t b q w M R hw a c i) := by
  constructor
  · have heq : intLocalTest μ t b q w M R hw a c i =
        ⋂ u : ℤ, ⋂ v : ℤ, ⋂ (_ : intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1)),
          ⋂ (_ : |intSpace t w hw c v - intSpace t w hw a u| ≤ M),
          ⋃ (p : (latticeGraph 1).Walk (vtx a u) (vtx c v)), ⋃ (_ : p.IsPath),
          ⋃ (_ : intWindowWalk a c t w R (i + 1 / 2 : ℝ) hw p),
          {ω | (walkCost ω p : ℝ) ≤ scLinear μ t b (vtx c v - vtx a u) - (M + 2) * q} := by
      ext ω
      simp only [intLocalTest, mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [heq]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      measurableSet_le (measurable_walkCost_real p) measurable_const
  · intro ω ω' h hω' u v hu hv
    obtain ⟨p, hp, hwindow, hcost⟩ := hω' u v hu hv
    exact ⟨p, hp, hwindow, (NNReal.coe_le_coe.mpr (intLocal_walkCost_mono h p)).trans hcost⟩

private theorem intLocal_round_height (t w : ℝ) (hw : 0 < w) (a : ℤ) (z : ℝ) :
    ∃ u : ℤ, z ≤ intSpace t w hw a u ∧ intSpace t w hw a u < z + 1 / w := by
  let y := z * w + t * a
  refine ⟨⌈y⌉, ?_, ?_⟩
  · change z ≤ ((⌈y⌉ : ℝ) - t * a) / w
    apply (le_div_iff₀ hw).2
    have hy := Int.le_ceil y
    dsimp only [y] at hy
    linarith only [hy]
  · change ((⌈y⌉ : ℝ) - t * a) / w < z + 1 / w
    apply (div_lt_iff₀ hw).2
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    have hy := Int.ceil_lt_add_one y
    dsimp only [y] at hy
    linarith only [hy]

/-- Every cell has an admissible pair when both transverse tolerances contain one
lattice spacing. -/
theorem intLocalTest_exists_admissible_pair (t w M : ℝ) (hw : 0 < w) (a c i : ℤ)
    (hcell : 1 / w ≤ 1) (hM : 1 / w ≤ M) :
    ∃ u v : ℤ, intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1) ∧
      |intSpace t w hw c v - intSpace t w hw a u| ≤ M := by
  obtain ⟨u, hlu, huu⟩ := intLocal_round_height t w hw a i
  obtain ⟨v, hlv, huv⟩ := intLocal_round_height t w hw c (intSpace t w hw a u)
  refine ⟨u, v, ⟨hlu, ?_⟩, ?_⟩
  · linarith only [huu, hcell]
  · rw [abs_of_nonneg (sub_nonneg.mpr hlv)]
    linarith only [huv, hM]

/-- Strip edges with both endpoints in the transverse window of center `s`. -/
@[expose] def intWindowEdgeSet (a c : ℤ) (t w R s : ℝ) (hw : 0 < w) : Set (Edge 1) :=
  {e ∈ stripEdgeSet a c | ∀ v ∈ (e : Sym2 (Vertex 1)),
    |intSpace t w hw v.1 (v.2 0) - s| ≤ R}

theorem intWindowWalk_mem_edgeSet {x y : Vertex 1} {a c : ℤ} {t w R s : ℝ} {hw : 0 < w}
    {p : (latticeGraph 1).Walk x y} (hp : intWindowWalk a c t w R s hw p)
    {e : Edge 1} (he : e.val ∈ p.edges) : e ∈ intWindowEdgeSet a c t w R s hw := by
  refine ⟨?_, fun v hv => hp.2 v (Walk.mem_support_of_mem_edges he hv)⟩
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
  exact (Subtype.ext hde : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e) ▸ hp.1 d hd

theorem intWindowEdgeSet_finite (a c : ℤ) (t w R s : ℝ) (hw : 0 < w) :
    (intWindowEdgeSet a c t w R s hw).Finite := by
  let V : Set (Vertex 1) := ⋃ k ∈ Icc a c, vtx k ''
    Icc ⌈(s - R) * w + t * k⌉ ⌊(s + R) * w + t * k⌋
  have hV : V.Finite := (finite_Icc a c).biUnion fun k _ => (finite_Icc _ _).image (vtx k)
  have hmem {e : Edge 1} (he : e ∈ intWindowEdgeSet a c t w R s hw)
      {v : Vertex 1} (hv : v ∈ e.val) : v ∈ V := by
    refine mem_iUnion.mpr ⟨v.1, mem_iUnion.mpr ⟨he.1.1 v hv, ?_⟩⟩
    refine ⟨v.2 0, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, ?_⟩
    · have h := (abs_le.mp (he.2 v hv)).1
      simp only [intSpace, scCoordY, vtx] at h
      have hlo : s - R ≤ ((v.2 0 : ℝ) - t * v.1) / w := by
        simpa only [sub_eq_add_neg, add_comm] using le_sub_iff_add_le.mp h
      exact le_sub_iff_add_le.mp ((le_div_iff₀ hw).mp hlo)
    · have h := (abs_le.mp (he.2 v hv)).2
      simp only [intSpace, scCoordY, vtx] at h
      have hhi : ((v.2 0 : ℝ) - t * v.1) / w ≤ s + R := by
        simpa only [add_comm] using sub_le_iff_le_add.mp h
      exact sub_le_iff_le_add.mp ((div_le_iff₀ hw).mp hhi)
    · exact Prod.ext rfl (funext fun j => congrArg v.2 (Subsingleton.elim 0 j))
  let pairEdge (z : Vertex 1 × Vertex 1) : Sym2 (Vertex 1) := s(z.1, z.2)
  refine (((hV.prod hV).image pairEdge).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨e, he⟩ h
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact ⟨(x, y), ⟨hmem h (Sym2.mem_mk_left x y), hmem h (Sym2.mem_mk_right x y)⟩, rfl⟩

/-- The window weights determine the result of the cheap crossing test. -/
theorem intLocalTest_mem_congr (μ : PtNorm 1) (t b q w M R : ℝ) (hw : 0 < w) (a c i : ℤ)
    {ω ω' : Config 1}
    (h : ∀ e ∈ intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw, ω e = ω' e) :
    ω ∈ intLocalTest μ t b q w M R hw a c i ↔ ω' ∈ intLocalTest μ t b q w M R hw a c i := by
  have forward (η η' : Config 1)
      (hη : ∀ e ∈ intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw, η e = η' e)
      (htest : η ∈ intLocalTest μ t b q w M R hw a c i) :
      η' ∈ intLocalTest μ t b q w M R hw a c i := by
    intro u v hu hv
    obtain ⟨p, hp, hwindow, hcost⟩ := htest u v hu hv
    have hcostEq := walkCost_congr η p (fun e he => hη e (intWindowWalk_mem_edgeSet hwindow he))
    exact ⟨p, hp, hwindow, hcostEq ▸ hcost⟩
  exact ⟨forward ω ω' h, forward ω' ω (fun e he => (h e he).symm)⟩

private noncomputable def intLocal_extendWeights (S : Set (Edge 1)) (f : S → ℝ≥0) :
    Config 1 := by
  classical
  exact fun e => if he : e ∈ S then f ⟨e, he⟩ else 0

private theorem intLocal_measurable_extendWeights (S : Set (Edge 1)) :
    Measurable (intLocal_extendWeights S) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ S
  · simpa only [intLocal_extendWeights, dite_eq_left he] using measurable_pi_apply (⟨e, he⟩ : S)
  · simpa only [intLocal_extendWeights, dite_eq_right he] using
      (measurable_const (a := (0 : ℝ≥0)))

/-- The event is a measurable cylinder on any set of edges containing its window. -/
theorem intLocalTest_eq_preimage (μ : PtNorm 1) (t b q w M R : ℝ) (hw : 0 < w) (a c i : ℤ)
    {S : Set (Edge 1)} (hS : intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw ⊆ S) :
    ∃ E : Set (S → ℝ≥0), MeasurableSet E ∧
      intLocalTest μ t b q w M R hw a c i = (fun (ω : Config 1) (e : S) => ω e) ⁻¹' E := by
  refine ⟨intLocal_extendWeights S ⁻¹' intLocalTest μ t b q w M R hw a c i,
    (int_measurableSet_localTest μ t b q w M R hw a c i).1.preimage
      (intLocal_measurable_extendWeights S), ?_⟩
  ext ω
  apply intLocalTest_mem_congr
  intro e he
  classical
  simp only [intLocal_extendWeights, dite_eq_left (hS he)]

/-- Tests in strips with disjoint interiors are independent, with any one cell per strip. -/
theorem iIndepSet_intLocalTest (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {ι : Type*} (a c i : ι → ℤ) (t b q w M R : ι → ℝ)
    (hw : ∀ j, 0 < w j) (hdisj : Pairwise fun j k => c j ≤ a k ∨ c k ≤ a j) :
    iIndepSet (fun j => intLocalTest μ (t j) (b j) (q j) (w j) (M j) (R j)
      (hw j) (a j) (c j) (i j)) P := by
  classical
  choose E hE heq using fun j => intLocalTest_eq_preimage μ (t j) (b j) (q j) (w j) (M j)
    (R j) (hw j) (a j) (c j) (i j) (S := stripEdgeSet (a j) (c j)) (fun _ he => he.1)
  have hevents : (fun j => intLocalTest μ (t j) (b j) (q j) (w j) (M j) (R j)
        (hw j) (a j) (c j) (i j)) = fun j => stripRestrict (a j) (c j) ⁻¹' E j :=
    funext heq
  rw [hevents]
  refine (iIndepSet_iff_meas_biInter fun j => (hE j).preimage
    (measurable_pi_iff.mpr fun e => measurable_pi_apply e.val)).mpr fun S => ?_
  exact (iIndepFun_stripRestrict F P hP a c hdisj).measure_inter_preimage_eq_mul S
    (fun j _ => hE j)

private theorem intLocal_cell_distance_le {i j : ℤ} {r z : ℝ}
    (hi : |z - (i + 1 / 2 : ℝ)| ≤ r) (hj : |z - (j + 1 / 2 : ℝ)| ≤ r) :
    |(j : ℝ) - i| ≤ 2 * r := by
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  exact abs_le.mpr ⟨by linarith only [hi₁, hj₂], by linarith only [hi₂, hj₁]⟩

/-- A window can share edges only with cells at index distance at most `2 * R`. -/
theorem intWindowEdgeSet_disjoint_of_lt {a c i j : ℤ} {t w R : ℝ} {hw : 0 < w}
    (h : 2 * R < |(j : ℝ) - i|) :
    Disjoint (intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw)
      (intWindowEdgeSet a c t w R (j + 1 / 2 : ℝ) hw) := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨e, he⟩ hi hj
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact h.not_ge (intLocal_cell_distance_le
      (hi.2 x (Sym2.mem_mk_left x y)) (hj.2 x (Sym2.mem_mk_left x y)))

/-- Local tests in the same strip are independent when the cell windows are separated. -/
theorem indepSet_intLocalTest_of_separated (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) (μ : PtNorm 1) (t b q w M R : ℝ)
    (hw : 0 < w) (a c i j : ℤ) (h : 2 * R < |(j : ℝ) - i|) :
    IndepSet (intLocalTest μ t b q w M R hw a c i) (intLocalTest μ t b q w M R hw a c j) P := by
  let S := intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw
  let T := intWindowEdgeSet a c t w R (j + 1 / 2 : ℝ) hw
  obtain ⟨E, hE, hi⟩ := intLocalTest_eq_preimage μ t b q w M R hw a c i (S := S) (Subset.rfl)
  obtain ⟨G, hG, hj⟩ := intLocalTest_eq_preimage μ t b q w M R hw a c j (S := T) (Subset.rfl)
  have hST : Disjoint S T := intWindowEdgeSet_disjoint_of_lt h
  have hindep := Infra.EfronStein.indepFun_restrict_infinitePi (fun _ : Edge 1 => F) S T hST
  rw [hi, hj, IsIIDWeights.eq_infinitePi hP]
  exact ((IndepFun_iff_Indep _ _ _).mp hindep).indepSet_of_measurableSet
    ⟨E, hE, rfl⟩ ⟨G, hG, rfl⟩

/-- Each cell has at most `2 * floor (2 * R) + 1` overlapping edge windows for `0 ≤ R`. -/
theorem intWindowEdgeSet_overlap_finite_ncard_le (a c i : ℤ) (t w R : ℝ) (hw : 0 < w) :
    let S := {j : ℤ | ¬ Disjoint (intWindowEdgeSet a c t w R (i + 1 / 2 : ℝ) hw)
      (intWindowEdgeSet a c t w R (j + 1 / 2 : ℝ) hw)}
    S.Finite ∧ S.ncard ≤ (2 * ⌊2 * R⌋ + 1 : ℤ).toNat := by
  intro S
  have hsub : S ⊆ Icc (i - ⌊2 * R⌋) (i + ⌊2 * R⌋) := by
    intro j hj
    have hd : |(j : ℝ) - i| ≤ 2 * R :=
      le_of_not_gt fun h => hj (intWindowEdgeSet_disjoint_of_lt h)
    have hji : j - i ≤ ⌊2 * R⌋ := Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hd).2)
    have hij : i - j ≤ ⌊2 * R⌋ := Int.le_floor.mpr (by
      push_cast
      linarith only [(abs_le.mp hd).1])
    exact ⟨by omega, by omega⟩
  have hfinite := finite_Icc (i - ⌊2 * R⌋) (i + ⌊2 * R⌋)
  refine ⟨hfinite.subset hsub, (Set.ncard_le_ncard hsub hfinite).trans ?_⟩
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have heq : i + ⌊2 * R⌋ + 1 - (i - ⌊2 * R⌋) = 2 * ⌊2 * R⌋ + 1 := by omega
  rw [heq]

end FPPLattice
