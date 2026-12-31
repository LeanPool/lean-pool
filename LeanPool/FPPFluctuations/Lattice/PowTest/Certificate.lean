/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Measurability and dependence on the internal edges of the certificate square. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem pow_mem_box_iff {x z : Vertex 1} {r : ℕ} :
    z ∈ stripCompareBox x r ↔
      |z.1 - x.1| ≤ (r : ℤ) ∧ |z.2 0 - x.2 0| ≤ (r : ℤ) := by
  unfold stripCompareBox
  constructor
  · intro hz
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
    obtain ⟨hal, hau⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hbl, hbu⟩ := Finset.mem_Icc.mp hb
    change |a - x.1| ≤ _ ∧ |b - x.2 0| ≤ _
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨hal, hau⟩ := abs_le.mp ha
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    refine Finset.mem_image.mpr ⟨(z.1, z.2 0), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    exact Prod.ext rfl (funext fun j => congrArg z.2 (Subsingleton.elim 0 j))

theorem pow_mem_box_iff_inTestSquare {x z : Vertex 1} {r : ℕ} :
    z ∈ stripCompareBox x r ↔ InTestSquare 1 x r z := by
  rw [pow_mem_box_iff, InTestSquare, one_mul]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> assumption_mod_cast

private theorem pow_measurableSet_forall {ι : Type*} [Countable ι]
    {f : ι → Config 1 → Prop} (h : ∀ i, MeasurableSet {ω | f i ω}) :
    MeasurableSet {ω | ∀ i, f i ω} := by
  rw [show {ω | ∀ i, f i ω} = ⋂ i, {ω | f i ω} by ext ω; simp]
  exact MeasurableSet.iInter h

theorem measurableSet_powLocalTest (μ : PtNorm 1) (n : ℕ) (x : Vertex 1)
    (r K : ℕ) (A δ : ℝ) : MeasurableSet {ω | PowLocalTest μ n x r K A δ ω} := by
  classical
  have ht (s : Bool) (u v : Vertex 1) :
      Measurable fun ω => squareTime 1 x (K * r + 1) n s ω u v :=
    Measurable.iInf fun p => Measurable.iInf fun _ => (measurable_walkCost p).coe_nnreal_ennreal
  have hm (u v : Vertex 1) : Measurable (fun ω =>
      |(squareTime 1 x (K * r + 1) n false ω u v).toReal - μ.val (point v - point u)|) :=
    continuous_abs.measurable.comp ((ht false u v).ennreal_toReal.sub_const _)
  have imp {a : Prop} {f : Config 1 → Prop} (hf : MeasurableSet {ω | f ω}) :
      MeasurableSet {ω | a → f ω} := by
    by_cases ha : a
    · simpa only [ha, true_implies] using hf
    · simp [ha]
  have conj {a : Prop} {f : Config 1 → Prop} (hf : MeasurableSet {ω | f ω}) :
      MeasurableSet {ω | a ∧ f ω} := by
    by_cases ha : a
    · simpa only [ha, true_and] using hf
    · simp [ha]
  simp only [PowLocalTest, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine pow_measurableSet_forall fun u => imp (pow_measurableSet_forall fun v => imp ?_)
    exact (measurableSet_lt (ht false u v) measurable_const).inter
      ((measurableSet_le (ht false u v) measurable_const).inter
        (measurableSet_le (hm u v) measurable_const))
  · exact pow_measurableSet_forall fun u => imp (pow_measurableSet_forall fun v =>
      imp (imp (measurableSet_le measurable_const (ht false u v))))
  · refine pow_measurableSet_forall fun u => imp (pow_measurableSet_forall fun v =>
      imp (imp (imp ?_)))
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ (imp (measurableSet_le (ht true u v) measurable_const))
    let E (p : (latticeGraph 1).Walk u v) : Set (Config 1) :=
      {ω | IsStripWalk 0 n p ∧ (∀ w ∈ p.support, w ∈ stripCompareBox x (K * r + 1)) ∧
        (p.length : ℝ) ≤ A * (‖point v - point u‖ + 1) ∧
        (walkCost ω p : ℝ) ≤ A * (‖point v - point u‖ + δ * r)}
    change MeasurableSet {ω | ∃ p, ω ∈ E p}
    rw [show {ω | ∃ p, ω ∈ E p} = ⋃ p, E p by ext ω; simp]
    exact MeasurableSet.iUnion fun p =>
      conj (conj (conj (measurableSet_le (measurable_walkCost p).coe_nnreal_real measurable_const)))

/-- The power test is determined by the weights of edges with both endpoints in its outer square. -/
theorem powLocalTest_congr (μ : PtNorm 1) (n : ℕ) (x : Vertex 1) (r K : ℕ) (A δ : ℝ)
    {ω ξ : Config 1}
    (h : ∀ e : Edge 1, (∀ z ∈ (e : Sym2 (Vertex 1)), z ∈ stripCompareBox x (K * r + 1)) →
      ω e = ξ e) : PowLocalTest μ n x r K A δ ω ↔ PowLocalTest μ n x r K A δ ξ := by
  have hw {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : ∀ z ∈ p.support, z ∈ stripCompareBox x (K * r + 1)) :
      walkCost ω p = walkCost ξ p := by
    apply walkCost_congr
    intro e he
    rw [Walk.edges, List.mem_map] at he
    obtain ⟨d, hd, heq⟩ := he
    apply h e
    rw [← heq]
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hp _ (p.dart_fst_mem_support_of_mem_darts hd)
    · exact hp _ (p.dart_snd_mem_support_of_mem_darts hd)
  have ht (s : Bool) (u v : Vertex 1) :
      squareTime 1 x (K * r + 1) n s ω u v = squareTime 1 x (K * r + 1) n s ξ u v := by
    exact iInf_congr fun p => iInf_congr fun hp => congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
      (hw p fun z hz => pow_mem_box_iff_inTestSquare.mpr (by push_cast; exact hp.1 z hz))
  have transfer {α β : Config 1}
      (ht' : ∀ s u v, squareTime 1 x (K * r + 1) n s α u v =
        squareTime 1 x (K * r + 1) n s β u v)
      (hw' : ∀ {u v : Vertex 1} (p : (latticeGraph 1).Walk u v),
        (∀ z ∈ p.support, z ∈ stripCompareBox x (K * r + 1)) → walkCost α p = walkCost β p)
      (hg : PowLocalTest μ n x r K A δ α) : PowLocalTest μ n x r K A δ β := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv
      simpa only [← ht'] using hg.1 u hu v hv
    · intro u hu v hv hvs
      rw [← ht']
      exact hg.2.1 u hu v hv hvs
    · intro u hu v hv hus hvs
      obtain ⟨⟨p, hp, hs, hl, hc⟩, hupper⟩ := hg.2.2 u hu v hv hus hvs
      exact ⟨⟨p, hp, hs, hl, by rwa [← hw' p hs]⟩, by simpa only [← ht'] using hupper⟩
  exact ⟨transfer ht hw, transfer (fun s u v => (ht s u v).symm) (fun p hp => (hw p hp).symm)⟩

end FPPLattice
