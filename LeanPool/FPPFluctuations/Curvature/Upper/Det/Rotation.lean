/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Det.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.Symmetry
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.ReflectionLaw
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation

/-! Half-turn symmetry of the crossing kernel in the adapted chart (pl:1165–1167). -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph
open CurvatureVariance.Infra.Percolation (latticeShift)
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem upper_det_rotate_apply (k : ℤ) (N : ℕ) (m : ℤ) (u : Vertex 1) :
    upperDetRotate k N m u = corVtx k N m - u := by
  have hn : signedPerm (Equiv.refl _) (fun _ => -1) u = -u := by
    ext j <;> simp [signedPerm, vertexOfCoord, vertexCoord]
  change signedPerm (Equiv.refl _) (fun _ => -1) u + corVtx k N m = _
  rw [hn, sub_eq_add_neg, add_comm]

private theorem upper_det_rotate_column (k : ℤ) (N : ℕ) (m : ℤ) (u : Vertex 1) :
    corColumn k (upperDetRotate k N m u) = (N : ℤ) - corColumn k u := by
  rw [upper_det_rotate_apply, corColumn_sub, corColumn_corVtx]

private theorem upper_det_rotated_edge_iff (k : ℤ) (N : ℕ) (m : ℤ) (d : (latticeGraph 1).Dart) :
    (⟨((upperDetRotate k N m).toHom.mapDart d).edge,
      ((upperDetRotate k N m).toHom.mapDart d).edge_mem⟩ : Edge 1) ∈ corStripEdges k 0 N ↔
    (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ corStripEdges k 0 N := by
  have he (e : (latticeGraph 1).Dart) :
      (⟨e.edge, e.edge_mem⟩ : Edge 1) ∈ corStripEdges k 0 N ↔
      (0 ≤ corColumn k e.fst ∧ corColumn k e.fst ≤ (N : ℤ)) ∧ (0 ≤ corColumn k e.snd ∧
        corColumn k e.snd ≤ (N : ℤ)) ∧
      ¬ (corColumn k e.fst = 0 ∧ corColumn k e.snd = 0) ∧ ¬ (corColumn k e.fst = (N : ℤ) ∧
        corColumn k e.snd = (N : ℤ)) := by
    constructor
    · intro h
      have hl := Sym2.mem_mk_left e.fst e.snd
      have hr := Sym2.mem_mk_right e.fst e.snd
      refine ⟨h.1 _ hl, h.1 _ hr, fun ha => h.2 ⟨0, Or.inl rfl, ?_⟩,
        fun hb => h.2 ⟨N, Or.inr rfl, ?_⟩⟩
      · intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ha.1
        · exact ha.2
      · intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hb.1
        · exact hb.2
    · rintro ⟨hl, hr, ha, hb⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hl
        · exact hr
      · rintro ⟨c, hc, h⟩
        have hends := And.intro (h _ (Sym2.mem_mk_left _ _)) (h _ (Sym2.mem_mk_right _ _))
        rcases hc with hc | hc
        · change c = 0 at hc
          exact ha (hc ▸ hends)
        · change c = (N : ℤ) at hc
          exact hb (hc ▸ hends)
  rw [he, he]
  have hf : corColumn k ((upperDetRotate k N m).toHom.mapDart d).fst =
      (N : ℤ) - corColumn k d.fst := upper_det_rotate_column k N m d.fst
  have hs : corColumn k ((upperDetRotate k N m).toHom.mapDart d).snd =
      (N : ℤ) - corColumn k d.snd := upper_det_rotate_column k N m d.snd
  rw [hf, hs]
  omega

theorem upper_det_corTimeIn_transport (Φ : latticeGraph 1 ≃g latticeGraph 1)
    (A : Set (Edge 1))
    (hA : ∀ d : (latticeGraph 1).Dart,
      (⟨(Φ.toHom.mapDart d).edge, (Φ.toHom.mapDart d).edge_mem⟩ : Edge 1) ∈ A ↔
      (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈ A)
    (ω : Config 1) (u v : Vertex 1) :
    corTimeIn A (transport Φ ω) u v = corTimeIn A ω (Φ u) (Φ v) := by
  have hwalk (p : (latticeGraph 1).Walk u v) :
      corWalkIn A (p.map Φ.toHom) ↔ corWalkIn A p := by
    constructor
    · intro hp d hd
      apply (hA d).mp
      apply hp
      rw [Walk.darts_map]
      exact List.mem_map_of_mem hd
    · intro hp d hd
      rw [Walk.darts_map, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      exact (hA d').mpr (hp d' hd')
  unfold corTimeIn
  refine le_antisymm (le_iInf₂ fun q hq => ?_) (le_iInf₂ fun p hp => ?_)
  · obtain ⟨p, hp⟩ := (walkIsoEquiv Φ u v).surjective q
    change p.map Φ.toHom = q at hp
    subst q
    rw [walkCost_map_iso]
    exact corTimeIn_le_walkCost (transport Φ ω) ((hwalk p).mp hq)
  · rw [← walkCost_map_iso]
    exact corTimeIn_le_walkCost ω ((hwalk p).mpr hp)

private theorem upper_det_corTime_rotate (k : ℤ) (N : ℕ) (m : ℤ) (ω : Config 1)
    (u v : Vertex 1) :
    corTime k 0 N (transport (upperDetRotate k N m) ω) u v =
      corTime k 0 N ω (upperDetRotate k N m u) (upperDetRotate k N m v) := by
  exact upper_det_corTimeIn_transport _ _ (upper_det_rotated_edge_iff k N m) ω u v

private theorem upper_det_penalized_rotate (b : UpperZeroFrame) (μ : PtNorm 1)
    (φ : Fin 2 → ℝ → ℝ) (hφ : ∀ s, φ 1 s = φ 0 (-s)) (m : ℤ) (ω : Config 1) (z : Plane) :
    b.penalized μ (φ) (transport (upperDetRotate b.chart b.length m) ω) z =
    b.penalized μ (φ) ω
      (scBalLimitReflect z + (((m : ℝ) - b.offset) / b.gridWidth) •
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) := by
  let s := ((m : ℝ) - b.offset) / b.gridWidth
  let z' := scBalLimitReflect z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hz0 : z' 0 = -z 1 + s := by simp [z', sc_bal_limit_reflect_zero, PiLp.add_apply,
    PiLp.smul_apply]
  have hz1 : z' 1 = -z 0 + s := by simp [z', sc_bal_limit_reflect_one, PiLp.add_apply,
    PiLp.smul_apply]
  have hpair (i k : ℤ) :
      b.penaltyPair μ φ (transport (upperDetRotate b.chart b.length m) ω) z i k =
        b.penaltyPair μ φ ω z' (m - k) (m - i) := by
    have hs : b.startHeight (m - k) - z' 0 = -(b.endHeight k - z 1) := by
      rw [hz0]
      simp only [UpperZeroFrame.startHeight, UpperZeroFrame.endHeight, Int.cast_sub, s, sub_div]
      ring
    have he : b.endHeight (m - i) - z' 1 = -(b.startHeight i - z 0) := by
      rw [hz1]
      simp only [UpperZeroFrame.startHeight, UpperZeroFrame.endHeight, Int.cast_sub, s, sub_div]
      ring
    have hk : b.kernel μ (transport (upperDetRotate b.chart b.length m) ω) i k =
        b.kernel μ ω (m - k) (m - i) := by
      have hv (l j : ℤ) :
          corVtx b.chart b.length m - corVtx b.chart l j =
            corVtx b.chart ((b.length : ℤ) - l) (m - j) := by
        apply corVertex_ext
        · simp only [corVtx, vtx, Prod.fst_sub]
          ring
        · simp only [Prod.snd_sub, Pi.sub_apply, corVtx_height]
      simp only [UpperZeroFrame.kernel, upperStripKernel, corColumn, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply, mul_zero, add_zero, zero_add]
      rw [upper_det_corTime_rotate, upper_det_rotate_apply, upper_det_rotate_apply, hv, hv,
        sub_zero, sub_self]
      unfold corTime
      rw [corTimeIn_symm _ _ (corVtx b.chart b.length (m - i))]
      have heq : corVtx b.chart b.length (m - i) - corVtx b.chart 0 (m - k) =
          corVtx b.chart b.length k - corVtx b.chart 0 i := by
        apply corVertex_ext
        · simp only [corVtx, vtx, Prod.fst_sub]
          ring
        · simp only [Prod.snd_sub, Pi.sub_apply, corVtx_height]
          ring
      rw [heq]
    simp only [UpperZeroFrame.penaltyPair, hk, hs, he]
    rw [hφ (-(b.startHeight i - z 0)), neg_neg, ← hφ (b.endHeight k - z 1)]
    congr 2
    exact add_comm _ _
  change (⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ φ
    (transport (upperDetRotate b.chart b.length m) ω) z i k) =
      ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ φ ω z' i k
  simp_rw [hpair]
  have hsur : Function.Surjective fun i : ℤ => m - i := fun i => ⟨m - i, sub_sub_cancel m i⟩
  calc
    (⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ φ ω z' (m - k) (m - i)) =
        ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ φ ω z' k (m - i) :=
      iInf_congr fun i => hsur.iInf_comp (fun k => b.penaltyPair μ φ ω z' k (m - i))
    _ = ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ φ ω z' k i :=
      hsur.iInf_comp (fun i => ⨅ k, b.penaltyPair μ φ ω z' k i)
    _ = _ := iInf_comm

theorem upper_det_reflected_law
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (c : ℕ → UpperZeroFrame) (μ : PtNorm 1) (φ : ℕ → Fin 2 → ℝ → ℝ)
    (hφ : ∀ j s, φ j 1 s = φ j 0 (-s))
    (m : ℕ → ℤ) (s : ℕ → ℝ)
    (hs : ∀ j, s j = ((m j : ℝ) - (c j).offset) / (c j).gridWidth)
    (hs₀ : Tendsto s atTop (𝓝 0))
    (U : ℕ → Config 1 → Field) (hU : ∀ j, Measurable (U j))
    (hrep : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ z,
      (c j).penalized μ (φ j) ω z = (U j ω z : EReal))
    (Λ : ProbabilityMeasure Field)
    (hlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 Λ)) :
    Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (U j)) atTop (𝓝 (Λ.map (scBalLimitReflectField 0))) := by
  let V (j : ℕ) (ω : Config 1) := scBalLimitReflectField (s j) (U j ω)
  let law (j : ℕ) := ProbabilityMeasure.map (⟨P, inferInstance⟩ :
    ProbabilityMeasure (Config 1)) (U j)
  let A (p : Field × ℝ) := scBalLimitReflectField p.2 p.1
  have hA : Continuous A := sc_bal_limit_reflectField_continuous
  have hcont (r : ℝ) : Continuous (scBalLimitReflectField r) :=
    hA.comp (continuous_id.prodMk continuous_const)
  have hVlaw : ∀ᶠ j in atTop, ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (V j) = law j := by
    filter_upwards [hrep] with j hj
    let τ := transport (upperDetRotate (c j).chart (c j).length (m j))
    have hτ : MeasurePreserving τ P P := IsIIDWeights.measurePreserving_transport hP _
    have hV : ∀ᵐ ω ∂P, ∀ z,
        (c j).penalized μ (φ j) (τ ω) z = (V j ω z : EReal) := by
      filter_upwards [hj] with ω hω z
      rw [upper_det_penalized_rotate _ _ _ (hφ j), ← hs, hω]
      rfl
    have htransport : V j =ᵐ[P] U j ∘ τ := by
      filter_upwards [hV, hτ.quasiMeasurePreserving.ae hj] with ω h₁ h₂
      ext z
      exact EReal.coe_eq_coe_iff.mp ((h₁ z).symm.trans (h₂ z))
    apply Subtype.ext
    change Measure.map (V j) P = Measure.map (U j) P
    rw [Measure.map_congr htransport, ← Measure.map_map (hU j) hτ.measurable, hτ.map_eq]
  have hVlim : Tendsto (fun j => ProbabilityMeasure.map (⟨P, inferInstance⟩ :
      ProbabilityMeasure (Config 1)) (V j)) atTop (𝓝 (Λ.map (scBalLimitReflectField 0))) := by
    have hh := (ProbabilityMeasure.continuous_prod.tendsto (Λ, diracProba (0 : ℝ))).comp
      (hlim.prodMk_nhds ((continuous_diracProba.tendsto (0 : ℝ)).comp hs₀))
    have he (ν : ProbabilityMeasure Field) (r : ℝ) :
        (ν.prod (diracProba r)).map A = ν.map (scBalLimitReflectField r) := by
      apply Subtype.ext
      change Measure.map A ((ν : Measure Field).prod (Measure.dirac r)) =
        Measure.map (scBalLimitReflectField r) (ν : Measure Field)
      rw [Measure.prod_dirac, Measure.map_map hA.measurable measurable_prodMk_right]
      rfl
    have hm := ((ProbabilityMeasure.continuous_map hA).tendsto _).comp hh
    change Tendsto (fun j => ((law j).prod (diracProba (s j))).map A) atTop
      (𝓝 ((Λ.prod (diracProba 0)).map A)) at hm
    simp_rw [he] at hm
    refine hm.congr' (.of_forall fun j => ?_)
    apply Subtype.ext
    exact Measure.map_map (hcont _).measurable (hU j)
  exact hVlim.congr' hVlaw

end FPPCurvature
