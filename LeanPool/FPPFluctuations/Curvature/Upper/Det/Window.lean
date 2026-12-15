/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Det.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Curvature.Upper.Det.Rotation
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Algebra.Order.Floor.Ring

/-! Independence of two disjoint transverse windows in the adapted chart (pl:1172–1174). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open CurvatureVariance.Infra.Percolation (latticeShift)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem upper_det_measurable_windowCost (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) :
    Measurable (b.windowCost μ φ z L) := by
  refine Measurable.iInf fun i => Measurable.iInf fun k => ?_
  exact ((((measurable_corTimeIn _ _ _).coe_ereal_ennreal.sub_const _).mul_const _).add_const _)

theorem upper_det_windowCost_eq (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) (ω : Config 1) (i k : ℤ)
    (hQ : 0 < b.Q)
    (hmin : b.penaltyPair μ φ ω z i k = b.penalized μ φ ω z)
    (p : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart b.length k))
    (hp : corWalkIn (b.windowEdges L) p)
    (hgeo : (walkCost ω p : ℝ≥0∞) = corTime b.chart 0 b.length ω
      (corVtx b.chart 0 i) (corVtx b.chart b.length k)) :
    b.windowCost μ φ z L ω = b.penalized μ φ ω z := by
  have hmono (a d : ℤ) := corTimeIn_anti
    (show b.windowEdges L ⊆ corStripEdges b.chart 0 b.length from inter_subset_left) ω
      (corVtx b.chart 0 a) (corVtx b.chart b.length d)
  have heq : corTimeIn (b.windowEdges L) ω (corVtx b.chart 0 i) (corVtx b.chart b.length k) =
      corTime b.chart 0 b.length ω (corVtx b.chart 0 i) (corVtx b.chart b.length k) :=
    le_antisymm ((corTimeIn_le_walkCost ω hp).trans_eq hgeo) (hmono i k)
  apply le_antisymm
  · rw [← hmin]
    refine (iInf₂_le i k).trans_eq ?_
    simp only [UpperZeroFrame.penaltyPair, UpperZeroFrame.kernel, upperStripKernel, zero_add,
      corColumn, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, heq]
  · refine le_iInf₂ fun a d => (iInf₂_le a d).trans ?_
    simp only [UpperZeroFrame.penaltyPair, UpperZeroFrame.kernel, upperStripKernel, zero_add,
      corColumn, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero]
    gcongr
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmono a d)) le_rfl

private theorem upper_det_column_translate (k : ℤ) (q : Vertex 1) (m : ℤ) :
    corColumn k (q + corVtx k 0 m) = corColumn k q := by
  simp only [corColumn, corVtx, vtx, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

private theorem upper_det_transverse_translate (b : UpperZeroFrame) (q : Vertex 1) (m : ℤ) :
    b.transverse (q + corVtx b.chart 0 m) = b.transverse q + (m : ℝ) / b.gridWidth := by
  unfold UpperZeroFrame.transverse
  rw [upper_det_column_translate]
  simp only [Prod.snd_add, Pi.add_apply, corVtx_height, Int.cast_add, ← add_div]
  congr 1
  ring

private theorem upper_det_vtx_add (k l j m : ℤ) :
    corVtx k l j + corVtx k 0 m = corVtx k l (j + m) := by
  apply corVertex_ext
  · simp only [corVtx, vtx, Prod.fst_add]
    ring
  · simp only [Prod.snd_add, Pi.add_apply, corVtx_height]

private theorem upper_det_corTime_translate (k : ℤ) (N : ℕ) (m : ℤ)
    (ω : Config 1) (u v : Vertex 1) :
    corTime k 0 N (translate (corVtx k 0 m) ω) u v =
      corTime k 0 N ω (u + corVtx k 0 m) (v + corVtx k 0 m) := by
  let Φ := latticeShift (corVtx k 0 m)
  change corTimeIn _ (transport Φ ω) u v = corTimeIn _ ω (Φ u) (Φ v)
  apply upper_det_corTimeIn_transport
  intro d
  have hd : ((⟨(Φ.toHom.mapDart d).edge, (Φ.toHom.mapDart d).edge_mem⟩ : Edge 1) :
      Sym2 (Vertex 1)) = Sym2.map (fun q => q + corVtx k 0 m) d.edge := rfl
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hd]
  have h (P : ℤ → Prop) :
      (∀ q ∈ Sym2.map (fun q => q + corVtx k 0 m) d.edge, P (corColumn k q)) ↔
      (∀ q ∈ d.edge, P (corColumn k q)) := by
    constructor
    · intro h q hq
      simpa only [upper_det_column_translate] using h _ (Sym2.mem_map.mpr ⟨q, hq, rfl⟩)
    · intro h q hq
      obtain ⟨q', hq', rfl⟩ := Sym2.mem_map.mp hq
      simpa only [upper_det_column_translate] using h q' hq'
  simp only [corInStrip]
  rw [h (fun l => 0 ≤ l ∧ l ≤ N)]
  exact and_congr Iff.rfl (not_congr (exists_congr fun l => and_congr Iff.rfl (h (· = l))))

private noncomputable def upperDetExtend (S : Set (Edge 1)) (ξ : S → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if he : e ∈ S then ξ ⟨e, he⟩ else 0

private theorem upper_det_measurable_extend (S : Set (Edge 1)) :
    Measurable (upperDetExtend S) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ S
  · simpa only [upperDetExtend, dite_eq_left he] using measurable_pi_apply (⟨e, he⟩ : S)
  · simpa only [upperDetExtend, dite_eq_right he] using (measurable_const (a := (0 : ℝ≥0)))

private theorem upper_det_window_congr (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) {ω η : Config 1}
    (h : ∀ e ∈ b.windowEdges L, ω e = η e) :
    b.windowCost μ φ z L ω = b.windowCost μ φ z L η := by
  unfold UpperZeroFrame.windowCost
  refine iInf_congr fun i => iInf_congr fun k => ?_
  rw [corTimeIn_congr h]

theorem upper_det_indep_windowCost (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (b : UpperZeroFrame) (μ : PtNorm 1) (φ : Fin 2 → ℝ → ℝ)
    (z : Plane) (L : ℝ) (m : ℤ) (hm : 2 * L < (m : ℝ) / b.gridWidth) :
    IndepFun (b.windowCost μ φ z L)
      (b.windowCost μ φ z L ∘ translate (corVtx b.chart 0 m)) P := by
  classical
  let S := b.windowEdges L
  let eShift := (CurvatureVariance.Infra.Percolation.latticeShift (corVtx b.chart 0 m)).mapEdgeSet
  let T := eShift '' S
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr ?_
    rintro e he ⟨e', he', rfl⟩
    have hne : ∃ q, q ∈ e'.val := by
      induction e'.val using Sym2.inductionOn with
      | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
    obtain ⟨q, hq⟩ := hne
    have hq' : q + corVtx b.chart 0 m ∈ (eShift e').val := by
      rw [coe_latticeShift_mapEdgeSet]
      exact Sym2.mem_map.mpr ⟨q, hq, rfl⟩
    have hl := (abs_le.mp (show |b.transverse q| ≤ L from he'.2 q hq)).1
    have hr := (abs_le.mp (show |b.transverse (q + corVtx b.chart 0 m)| ≤ L from
      he.2 (q + corVtx b.chart 0 m) hq')).2
    rw [upper_det_transverse_translate] at hr
    linarith only [hm, hl, hr]
  let r (ξ : T → ℝ≥0) (e : S) := ξ ⟨eShift e, ⟨e, e.property, rfl⟩⟩
  have hr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let f := b.windowCost μ φ z L ∘ upperDetExtend S
  have hf : Measurable f := (upper_det_measurable_windowCost b μ φ z L).comp
    (upper_det_measurable_extend S)
  have heq : b.windowCost μ φ z L = fun ω => f (fun e : S => ω e) := by
    funext ω
    apply upper_det_window_congr
    intro e he
    simp only [upperDetExtend, dite_eq_left (show e ∈ S from he)]
  have heq' : b.windowCost μ φ z L ∘ translate (corVtx b.chart 0 m) =
      fun ω => f (r (fun e : T => ω e)) := by
    funext ω
    exact congrFun heq (translate (corVtx b.chart 0 m) ω)
  rw [heq', heq, IsIIDWeights.eq_infinitePi hP]
  exact (Infra.EfronStein.indepFun_restrict_infinitePi (fun _ : Edge 1 => F) S T hdis).comp
    hf (hf.comp hr)

theorem upper_det_penalized_translate (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (ω : Config 1) (m : ℤ) :
    b.penalized μ φ (translate (corVtx b.chart 0 m) ω) z =
      b.penalized μ φ ω
        (z + ((m : ℝ) / b.gridWidth) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) :=
          by
  let s := (m : ℝ) / b.gridWidth
  let z' := z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hz (i : Fin 2) : z' i = z i + s := by
    fin_cases i <;> simp [z', PiLp.add_apply, PiLp.smul_apply]
  have hpair (i k : ℤ) : b.penaltyPair μ φ (translate (corVtx b.chart 0 m) ω) z i k =
      b.penaltyPair μ φ ω z' (i + m) (k + m) := by
    have hs : b.startHeight (i + m) - z' 0 = b.startHeight i - z 0 := by
      rw [hz]
      simp only [UpperZeroFrame.startHeight, Int.cast_add, add_div, s]
      ring
    have he : b.endHeight (k + m) - z' 1 = b.endHeight k - z 1 := by
      rw [hz]
      simp only [UpperZeroFrame.endHeight, Int.cast_add, s]
      rw [show (k : ℝ) + m - b.offset = ((k : ℝ) - b.offset) + m by ring, add_div]
      ring
    simp only [UpperZeroFrame.penaltyPair, UpperZeroFrame.kernel, upperStripKernel, hs, he,
      corColumn, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero, zero_add]
    rw [upper_det_corTime_translate, upper_det_vtx_add, upper_det_vtx_add]
    have hdiff : corVtx b.chart b.length (k + m) - corVtx b.chart 0 (i + m) =
        corVtx b.chart b.length k - corVtx b.chart 0 i := by
      rw [← upper_det_vtx_add, ← upper_det_vtx_add, add_sub_add_right_eq_sub]
    rw [hdiff]
  change (⨅ i : ℤ, ⨅ k : ℤ, _) = ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ φ ω z' i k
  simp_rw [hpair]
  have hsur : Function.Surjective fun i : ℤ => i + m := fun i => ⟨i - m, sub_add_cancel i m⟩
  simp_rw [hsur.iInf_comp]
  exact hsur.iInf_comp (fun i => ⨅ k, b.penaltyPair μ φ ω z' i k)

end FPPCurvature
