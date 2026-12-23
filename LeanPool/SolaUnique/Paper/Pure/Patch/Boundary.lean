/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Flux.L1
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

public import LeanPool.SolaUnique.Paper.Pure.Compact
public import LeanPool.SolaUnique.Paper.Pure.Foldlem
public import LeanPool.SolaUnique.Paper.Pure.Patch.WholeWeak
public import LeanPool.SolaUnique.Paper.Pure.Patch.BoundarySobolev
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Local structure on folded boundary patches (`lem:patch#boundary`)

Clause (ii) of Lemma `lem:patch`: "If
`O_β ⊂ 𝒰_a` is a boundary patch, assumptions (L) hold with `Q := (O_β)_{Ψ_a}`, the field
`b_{Ψ_a}`, `v_{ι,j} := (Û_j^ι)_{Ψ_a}`, `m_{ι,j} := (f̂_j^ι dx)_{Ψ_a}`, `v_ι := (û^ι)_{Ψ_a}`,
`m := λ̂_{Ψ_a}` … In both cases: if `O_β` is of type `i`, then `σᵢ m_{ι,j} ≥ 0` in `Q` for all `j`,
and `σᵢ m ≥ 0` does not charge polar sets if `i ∈ {1, 2}` and is carried by a polar set if
`i ∈ {3, 4}`; if `O_β` is source-free, then `m = 0` and `m_{ι,j} = 0` in `Q` for all large `j`."

The clause (ii) of `lem_patch`, word for word, with the hypotheses of `lem_patch` (the setting of
Subsection `ssec:separated` and of the lemma) and the local definitions it uses (`distK`, `δ₁`,
`Represents`, `VagueTo`, `TypeClaims`, `lamHatBar`), written as there; see `lem_patch` for the
readings. Boundary patches exist only in the Neumann problem, so the clause starts with
`P = Problem.neumann →`. The statement does not include the recession-rate structure of the folded
field `b_Ψ = A_Ψ + E_Ψ`, which the manuscript's statement does not assert (the proof uses (fo2)
for the structure of the field).
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped CompactlySupported ENNReal Function

namespace PLaplace.Paper
private theorem frontier_null {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) :
    volume (frontier (Ω : Set (Fin (k + 1) → ℝ))) = 0 := by
  obtain ⟨m, Ψ, A, hcov, hΨ⟩ := exists_boundary_charts Ω hΩb hΩL
  refine measure_mono_null (t := ⋃ j : Fin m, (Ψ j).target ∩ frontier (Ω : Set _)) ?_
    (measure_iUnion_null fun j => ?_)
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨j, hj, hx⟩
  · have hface : ⇑(Ψ j) '' ((Ψ j).source ∩ {y | y (Fin.last k) = 0}) =
        (Ψ j).target ∩ frontier (Ω : Set _) := by
      rw [(hΨ j).1]
      exact (hΨ j).2.2.2.1
    exact X8_geom_frontier (hΨ j).2.1 hface
private theorem centered_on {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hQ : Q ≤ Ω) {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredField Ω p hp hpn b) : IsCenteredField Q p hp hpn b := by
  obtain ⟨ν, Λ, ⟨hbM, hbC⟩, hν, hν1, hΛ, hstr⟩ := hb
  have hμ : volume.restrict (Q : Set (Fin n → ℝ)) ≤ volume.restrict (Ω : Set (Fin n → ℝ)) :=
    Measure.restrict_mono hQ le_rfl
  exact ⟨ν, Λ, ⟨fun z => (hbM z).mono_measure hμ, ae_mono hμ hbC⟩, hν, hν1, hΛ,
    ae_mono hμ hstr⟩
private theorem sobolev_on {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {s : ℝ} {hs : 1 ≤ s} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : MemSobolev Ω s hs v G) (hQ : Q ≤ Ω) : MemSobolevLoc Q s hs v G := by
  refine ⟨fun V _ hV => hv.1.mono_measure ?_, fun V _ hV => hv.2.1.mono_measure ?_,
    hasWeakGradient_restrict hQ hv.2.2 EventuallyEq.rfl (Eventually.of_forall fun _ _ => rfl)⟩
  all_goals exact Measure.restrict_mono (subset_closure.trans (hV.trans hQ)) le_rfl
private theorem carrier_density_energy {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ζ : SignedMeasure ↥(P.carrier Ω)) (U : SobolevSpace Ω p)
    (hU : SatisfiesEnergyEquation P Ω hΩb hΩL p b ζ 0 U) :
    IsEnergyMeasure P Ω hΩb p ζ := by
  obtain ⟨L, hL, _⟩ := hU
  let ns : NormedSpace ℝ ↥(P.testSubmodule Ω p) := SubmoduleClass.toNormedSpace (P.testSubmodule
      Ω p)
  obtain ⟨C, _, hC⟩ := @ContinuousLinearMap.bound _ _ _ _ _ _ _ _ ns _ _ _ L
  refine ⟨C, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hi, hEq⟩ := hL φ hφ
  refine ⟨w, hw, hi, ?_⟩
  rw [← hEq, ← Real.norm_eq_abs]
  exact hC w
private theorem signed_integral_parts {X : Type*} [MeasurableSpace X] (ζ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ᵛ x, φ x ∂<•ζ) =
      (∫ x, φ x ∂ζ.toJordanDecomposition.posPart) -
        ∫ x, φ x ∂ζ.toJordanDecomposition.negPart := by
  let j := ζ.toJordanDecomposition
  have hp : j.posPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  have hn : j.negPart.toSignedMeasure.Integrable φ := by
    rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  calc
    _ = ∫ᵛ x, φ x ∂<•(j.posPart.toSignedMeasure - j.negPart.toSignedMeasure) := by
      exact congrArg (fun z : SignedMeasure X => ∫ᵛ x, φ x ∂<•z)
        (SignedMeasure.toSignedMeasure_toJordanDecomposition ζ).symm
    _ = _ := by
      rw [VectorMeasure.integral_sub_vectorMeasure hp hn, VectorMeasure.integral_toSignedMeasure,
        VectorMeasure.integral_toSignedMeasure]
private theorem local_integral_parts {X : Type*} [MeasurableSpace X]
    {O : Set X} (hO : MeasurableSet O) (ζ : SignedMeasure X)
    {φ : X → ℝ} (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (hφ0 : ∀ x ∉ O, φ x = 0) :
    (∫ᵛ x, φ x ∂<•ζ) =
      (∫ x : O, φ x ∂ζ.toJordanDecomposition.posPart.comap Subtype.val) -
        ∫ x : O, φ x ∂ζ.toJordanDecomposition.negPart.comap Subtype.val := by
  rw [signed_integral_parts ζ hφ C hC, integral_subtype_comap hO φ,
    integral_subtype_comap hO φ, setIntegral_eq_integral_of_forall_compl_eq_zero hφ0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hφ0]
private theorem negative_unit_smul {X : Type*} [MeasurableSpace X] (a : SignedMeasure X) :
    (-1 : ℝ) • a = -a := by
  ext1 E _
  rw [_root_.smul_apply, _root_.neg_apply]
  exact neg_one_mul _
private theorem toJordan_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] :
    μ.toSignedMeasure.toJordanDecomposition.posPart = μ ∧
      μ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let J : JordanDecomposition X := ⟨μ, 0, Measure.MutuallySingular.zero_right⟩
  have hJ : μ.toSignedMeasure.toJordanDecomposition = J :=
    SignedMeasure.toJordanDecomposition_eq (by simp [J, JordanDecomposition.toSignedMeasure])
  exact ⟨congrArg JordanDecomposition.posPart hJ, congrArg JordanDecomposition.negPart hJ⟩
private theorem density_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) {O : Set X} (hO : MeasurableSet O) :
    (μ.withDensityᵥ f).restrict O = (μ.restrict O).withDensityᵥ f := by
  ext1 A hA
  rw [VectorMeasure.restrict_apply _ hO hA, withDensityᵥ_apply hf (hA.inter hO),
    withDensityᵥ_apply hf.restrict hA, Measure.restrict_restrict hA]
private theorem intersect_source_neighborhood {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K)) (l : Fin 4) :
    K l ⊆ separationNbhd P Ω K hK hdisj l := by
  intro x hx
  have hp := (separationNbhd_spec P Ω K hK hdisj).1
  change (⨅ y ∈ K l, ENNReal.ofReal (len ((x : Fin n → ℝ) - (y : Fin n → ℝ)))) <
    separationGap P Ω K hK hdisj / 3
  calc
    _ ≤ ENNReal.ofReal (len ((x : Fin n → ℝ) - (x : Fin n → ℝ))) := iInf₂_le x hx
    _ = 0 := by rw [sub_self, ← norm_toLp_eq_len, WithLp.toLp_zero, norm_zero, ENNReal.ofReal_zero]
    _ < _ := ENNReal.div_pos hp.ne' (by norm_num)
private theorem folded_in_cube {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) :
    foldedPatch Ω Ψ O hO ⊆ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set _) := by
  rw [← hO.1.1]
  have hsymm : Ψ.symm '' O ⊆ Ψ.source := by
    rintro y ⟨x, hx, rfl⟩
    exact Ψ.map_target (hO.2.1 hx).1
  apply union_subset hsymm
  rintro y ⟨z, hz, rfl⟩
  have hz' := hsymm hz
  rw [hO.1.1] at hz' ⊢
  exact (Set.ext_iff.mp X8_reflect_box z).2 hz'
private theorem unsigned_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {a : X → Y} (ha : Measurable a) :
    μ.toSignedMeasure.map a = (μ.map a).toSignedMeasure := by
  ext1 E hE
  rw [VectorMeasure.map_apply _ ha hE, Measure.toSignedMeasure_apply_measurable (ha hE),
    Measure.toSignedMeasure_apply_measurable hE, Measure.real_def, Measure.real_def,
    Measure.map_apply ha hE]

open Classical in
private theorem fold_map_measurable {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) :
    Measurable (fun x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) =>
      if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0) := by
  classical
  let A : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' O
  have hA : MeasurableSet A := by
    obtain ⟨W, hW, rfl⟩ := hO.2.2
    exact measurable_subtype_coe (hW.measurableSet.inter isClosed_closure.measurableSet)
  have hc : Continuous fun x : A => Ψ.symm (x.1 : Fin (k + 1) → ℝ) :=
    Ψ.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun x => (hO.2.1 x.2).1
  apply measurable_of_restrict_of_restrict_compl hA
  · convert hc.measurable using 1
    funext x
    exact ite_eq_left x.2
  · convert measurable_const (a := (0 : Fin (k + 1) → ℝ)) using 1
    funext x
    exact ite_eq_right x.2

private theorem fold_restricted {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {α β : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    (h : α.restrict (Subtype.val ⁻¹' O) = β.restrict (Subtype.val ⁻¹' O)) :
    foldMeasure Ω Ψ O hO α = foldMeasure Ω Ψ O hO β := by
  unfold foldMeasure
  rw [h]
private theorem fold_zero {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))}
    (h : α.restrict (Subtype.val ⁻¹' O) = 0) : foldMeasure Ω Ψ O hO α = 0 := by
  simp [foldMeasure, h, VectorMeasure.map_zero]
private theorem fold_neg {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) :
    foldMeasure Ω Ψ O hO (-α) = -foldMeasure Ω Ψ O hO α := by
  classical
  unfold foldMeasure
  rw [VectorMeasure.restrict_neg]
  let a := fun x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) =>
    if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0
  let β := α.restrict (Subtype.val ⁻¹' O)
  change (-β).map a + ((-β).map a).map reflectLast = -(β.map a + (β.map a).map reflectLast)
  change (VectorMeasure.mapₗ (R := ℝ) a) (-β) +
    (VectorMeasure.mapₗ (R := ℝ) reflectLast) ((VectorMeasure.mapₗ (R := ℝ) a) (-β)) =
    -((VectorMeasure.mapₗ (R := ℝ) a) β +
      (VectorMeasure.mapₗ (R := ℝ) reflectLast) ((VectorMeasure.mapₗ (R := ℝ) a) β))
  rw [map_neg, map_neg, neg_add]
private theorem fold_unsigned {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (μ : Measure ↥(closure (Ω : Set (Fin (k + 1) → ℝ)))) [IsFiniteMeasure μ] :
    ∃ (m : Measure (Fin (k + 1) → ℝ)) (_ : IsFiniteMeasure m),
      foldMeasure Ω Ψ O hO μ.toSignedMeasure = m.toSignedMeasure := by
  classical
  let Z := closure (Ω : Set (Fin (k + 1) → ℝ))
  have hA : MeasurableSet ((Subtype.val : Z → _) ⁻¹' O) := by
    obtain ⟨W, hW, rfl⟩ := hO.2.2
    exact measurable_subtype_coe (hW.measurableSet.inter isClosed_closure.measurableSet)
  let a := fun x : Z => if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0
  have ha : Measurable a := fold_map_measurable hO
  let ν := (μ.restrict (Subtype.val ⁻¹' O)).map a
  refine ⟨ν + ν.map reflectLast, inferInstance, ?_⟩
  change (μ.toSignedMeasure.restrict (Subtype.val ⁻¹' O)).map a +
    ((μ.toSignedMeasure.restrict (Subtype.val ⁻¹' O)).map a).map reflectLast = _
  rw [Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure μ _ hA]
  rw [unsigned_map _ ha, unsigned_map _ X4_continuous_reflectLast.measurable,
      Measure.toSignedMeasure_add]
private theorem density_is_unsigned {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hI : Integrable g μ) (hpos : 0 ≤ᵐ[μ] g) :
    ∃ (ν : Measure X) (_ : IsFiniteMeasure ν), μ.withDensityᵥ g = ν.toSignedMeasure := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (g x)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hI.2
  have hfin : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top ν _
  refine ⟨ν, inferInstance, ?_⟩
  calc
    _ = μ.withDensityᵥ (fun x => (ENNReal.ofReal (g x)).toReal) :=
      WithDensityᵥEq.congr_ae (hpos.mono fun _ hx => (ENNReal.toReal_ofReal hx).symm)
    _ = _ := withDensityᵥ_toReal hI.1.aemeasurable.ennreal_ofReal hfin
private theorem restricted_piece {X : Type*} [MeasurableSpace X]
    (lam : Fin 4 → FiniteMeasure X) {A : Set X} (hA : MeasurableSet A) :
    (∑ i, separationSign i • (lam i : Measure X).toSignedMeasure : SignedMeasure X).restrict A =
      ∑ i, separationSign i • ((lam i : Measure X).restrict A).toSignedMeasure := by
  change (VectorMeasure.restrictₗ (R := ℝ) A)
      (∑ i, separationSign i • (lam i : Measure X).toSignedMeasure) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1
  change (lam i : Measure X).toSignedMeasure.restrict A = _
  exact Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure (lam i : Measure X) A hA
private theorem comap_ball_parts {n : ℕ} {Q B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBQ : B ≤ Q) (μ : Measure (Fin n → ℝ)) :
    (μ.comap (Subtype.val : Q → Fin n → ℝ)).comap (Set.inclusion hBQ : B → Q) =
       μ.comap (Subtype.val : B → Fin n → ℝ) := by
  have hQ : MeasurableEmbedding (Subtype.val : Q → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
  have hB : MeasurableEmbedding (Subtype.val : B → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
  let e : B → Q := Set.inclusion hBQ
  have he : MeasurableEmbedding e :=
    (TopologicalSpace.Opens.isOpenEmbedding_of_le hBQ).measurableEmbedding
  ext1 A hA
  rw [he.comap_apply, hQ.comap_apply, hB.comap_apply]
  congr 1
  rw [← image_comp]
  rfl
private theorem comap_ball_test {n : ℕ} {Q B : TopologicalSpace.Opens (Fin n → ℝ)}
    (hBQ : B ≤ Q) (α : SignedMeasure (Fin n → ℝ)) (m : Radon.LocalSigned Q)
    (hm : m.pos = α.toJordanDecomposition.posPart.comap (Subtype.val : Q → Fin n → ℝ) ∧
      m.neg = α.toJordanDecomposition.negPart.comap (Subtype.val : Q → Fin n → ℝ))
    [IsFiniteMeasure (m.pos.comap (Set.inclusion hBQ : B → Q))]
    [IsFiniteMeasure (m.neg.comap (Set.inclusion hBQ : B → Q))]
    {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C)
    (hφ0 : ∀ x ∉ (B : Set (Fin n → ℝ)), φ x = 0) :
    let a : SignedMeasure B := (m.pos.comap (Set.inclusion hBQ : B → Q)).toSignedMeasure -
      (m.neg.comap (Set.inclusion hBQ : B → Q)).toSignedMeasure
    a.Integrable (fun x => φ x) ∧ (∫ᵛ x, φ x ∂<•a) = ∫ᵛ x, φ x ∂<•α := by
  dsimp only
  let e : B → Q := Set.inclusion hBQ
  let a := (m.pos.comap e).toSignedMeasure
  let b := (m.neg.comap e).toSignedMeasure
  have ha : a.Integrable (fun x => φ x) := by
    change Integrable (fun x : B => φ x) a.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (hφ.comp continuous_subtype_val).aestronglyMeasurable C
      (Eventually.of_forall fun x : B => hC x)
  have hb : b.Integrable (fun x => φ x) := by
    change Integrable (fun x : B => φ x) b.variation
    rw [Measure.variation_toSignedMeasure]
    exact Integrable.of_bound (hφ.comp continuous_subtype_val).aestronglyMeasurable C
      (Eventually.of_forall fun x : B => hC x)
  refine ⟨ha.sub_vectorMeasure hb, ?_⟩
  rw [VectorMeasure.integral_sub_vectorMeasure ha hb, local_integral_parts B.isOpen.measurableSet
    α hφ.measurable C hC hφ0, VectorMeasure.integral_toSignedMeasure,
        VectorMeasure.integral_toSignedMeasure]
  change (∫ x : B, φ x ∂m.pos.comap e) - ∫ x : B, φ x ∂m.neg.comap e = _
  rw [hm.1, hm.2, comap_ball_parts hBQ, comap_ball_parts hBQ]
  rfl

private theorem folded_source_types {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin (k +
        1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (lam : Fin 4 → FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hsep : IsSeparatedMeasure p hp Problem.neumann Ω hΩb K lam)
    (I : ℕ) (f : Fin I → ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn Problem.neumann Ω hΩb b hb K lam hsep (f ι))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (OΩ Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hOΩ : (OΩ : Set (Fin (k + 1) → ℝ)) = O ∩ Ω)
    (hQ : (Q : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q) :
    let X := Fin (k + 1) → ℝ
    let Z := closure (Ω : Set X)
    let e : Z → X := Subtype.val
    let μ : Measure X := volume.restrict (Ω : Set X)
    let μZ : Measure Z := μ.comap e
    let α : Fin I → ℕ → SignedMeasure Z := fun ι j => μZ.withDensityᵥ (fun x => f ι j x)
    let α₀ := separatedCombination Problem.neumann Ω lam
    let ζ := fun ι j => foldMeasure Ω Ψ O hO (α ι j)
    let ζ₀ := foldMeasure Ω Ψ O hO α₀
    (∀ ι j, Integrable (fun x : Z => f ι j (x : X)) μZ) →
    (∀ ι j, (mSeq ι j).pos = (ζ ι j).toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
      (mSeq ι j).neg = (ζ ι j).toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) →
    (m.pos = ζ₀.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
      m.neg = ζ₀.toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) →
    let δ := (min (separationGap Problem.neumann Ω K hsep.compact hsep.disjoint)
      (min 1 (⊤ : ENNReal))).toReal / 6
    (∀ i : Fin 4, O ⊆ Subtype.val '' separationNbhd Problem.neumann Ω K hsep.compact
        hsep.disjoint i →
      (∀ ι j, (if i = 0 ∨ i = 2 then (mSeq ι j).neg else (mSeq ι j).pos) = 0) ∧
      (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
      ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
        IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
      ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
        IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∧
    (Disjoint O {x | (⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : X)))) ≤
        ENNReal.ofReal δ} → m.pos = 0 ∧ m.neg = 0 ∧
      ∀ᶠ j in atTop, ∀ ι, (mSeq ι j).pos = 0 ∧ (mSeq ι j).neg = 0) := by
  classical
  intro X Z e μ μZ α α₀ ζ ζ₀ hfi hSeq' hm' δ
  obtain ⟨_, _, _, _, _, _, _, _, hF5d, hF5p, _, _⟩ :=
    foldlem Ω hΩb hΩc hΩL p hp hpn Ψ O hO OΩ hOΩ Q hQ
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet
  have hmap : μZ.map e = μ := by
    change (μ.comap e).map e = μ
    rw [he.map_comap, show range e = Z from Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun _ hx => subset_closure hx)
  let A₀ : Set Z := e ⁻¹' O
  have hA₀ : MeasurableSet A₀ := he.measurable
    (by obtain ⟨W, hW, rfl⟩ := hO.2.2; exact hW.measurableSet.inter isClosed_closure.measurableSet)
  have hFoldR (a : SignedMeasure Z) : foldMeasure Ω Ψ O hO (a.restrict A₀) =
      foldMeasure Ω Ψ O hO a := fold_restricted hO (by
    change (a.restrict A₀).restrict A₀ = a.restrict A₀
    rw [VectorMeasure.restrict_restrict _ hA₀ hA₀, inter_self])
  have hLift {q : X → Prop} (hq : ∀ᵐ x ∂μ, q x) : ∀ᵐ x ∂μZ, q (e x) :=
    he.ae_map_iff.mp (by rw [hmap]; exact hq)
  have hαR (ι : Fin I) (j : ℕ) :
      (α ι j).restrict A₀ = (μZ.restrict A₀).withDensityᵥ (fun x : Z => f ι j x) :=
    density_restrict (hfi ι j) hA₀
  have hZero (a : SignedMeasure X) (z : Radon.LocalSigned Q)
      (hz : z.pos = a.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
        z.neg = a.toJordanDecomposition.negPart.comap (Subtype.val : Q → X))
      (ha : a = 0) : z.pos = 0 ∧ z.neg = 0 := by
    subst a
    simpa only [SignedMeasure.toJordanDecomposition_zero, JordanDecomposition.zero_posPart,
      JordanDecomposition.zero_negPart, Measure.comap_zero] using hz
  have hOff (l : Fin 4) (hl : Disjoint O (Subtype.val '' K l)) :
      (lam l : Measure Z).restrict A₀ = 0 := by
    apply Measure.restrict_eq_zero.mpr
    apply measure_mono_null _ (hsep.carried l)
    intro x hx hk
    exact Set.disjoint_left.mp hl hx ⟨x, hk, rfl⟩
  refine ⟨fun i hi => ?_, fun hfree => ?_⟩
  · have hDis (l : Fin 4) (hl : l ≠ i) : Disjoint O (Subtype.val '' K l) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := hx'
      obtain ⟨z, hz, hzy⟩ := hi hx
      have hN := (separationNbhd_spec Problem.neumann Ω K hsep.compact hsep.disjoint).2.2
      exact Set.disjoint_left.mp (hN hl)
        (intersect_source_neighborhood Problem.neumann Ω K hsep.compact hsep.disjoint l hy)
        ((Subtype.ext hzy : z = y) ▸ hz)
    have hSep : α₀.restrict A₀ =
        separationSign i • ((lam i : Measure Z).restrict A₀).toSignedMeasure := by
      change (∑ l, separationSign l • (lam l : Measure Z).toSignedMeasure :
        SignedMeasure Z).restrict A₀ = _
      rw [restricted_piece lam hA₀]
      refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
      rw [Measure.toSignedMeasure_congr (hOff l (hDis l hl))]
      simp
    obtain ⟨m₀, hfin, hm₀⟩ := fold_unsigned hO (lam i : Measure Z)
    let _ : IsFiniteMeasure m₀ := hfin
    have hposneg := toJordan_nonnegative m₀
    have hsign (ι : Fin I) (j : ℕ) :
        0 ≤ᵐ[μZ.restrict A₀] (fun x : Z => separationSign i * f ι j (x : X)) := by
      filter_upwards [ae_restrict_of_ae (hLift ((hf ι).sign i j)), ae_restrict_mem hA₀] with x
          hx hxO
      exact hx (hi hxO)
    have hdata (ι : Fin I) (j : ℕ) :
        ∃ (d : Measure X) (_ : IsFiniteMeasure d), ζ ι j =
          if i = 0 ∨ i = 2 then d.toSignedMeasure else -d.toSignedMeasure := by
      have hI := (hfi ι j).restrict (s := A₀)
      have hαFold := hFoldR (α ι j)
      by_cases hs : i = 0 ∨ i = 2
      · obtain ⟨a, ha, haeq⟩ := density_is_unsigned hI
          (by simpa only [separationSign, ite_eq_left hs, one_mul] using hsign ι j)
        obtain ⟨d, hd, hdeq⟩ := fold_unsigned hO a
        exact ⟨d, hd, (hαFold.symm.trans (congrArg (foldMeasure Ω Ψ O hO)
          ((hαR ι j).trans haeq))).trans (hdeq.trans (ite_eq_left hs).symm)⟩
      · have hnn : (0 : Z → ℝ) ≤ᵐ[μZ.restrict A₀] -(fun x : Z => f ι j (x : X)) := by
          filter_upwards [hsign ι j] with x hx
          simpa only [separationSign, ite_eq_right hs, neg_one_mul, Pi.neg_apply] using hx
        obtain ⟨a, ha, haeq⟩ := density_is_unsigned hI.neg hnn
        obtain ⟨d, hd, hdeq⟩ := fold_unsigned hO a
        have ha' : (α ι j).restrict A₀ = -a.toSignedMeasure := by
          rw [← haeq, withDensityᵥ_neg, neg_neg]
          exact hαR ι j
        exact ⟨d, hd, (hαFold.symm.trans (congrArg (foldMeasure Ω Ψ O hO) ha')).trans
          ((fold_neg hO _).trans ((congrArg Neg.neg hdeq).trans (ite_eq_right hs).symm))⟩
    have hmSign : ζ₀ = if i = 0 ∨ i = 2 then m₀.toSignedMeasure else -m₀.toSignedMeasure := by
      by_cases hs : i = 0 ∨ i = 2
      · rw [ite_eq_left hs, ← hm₀]
        apply fold_restricted hO
        have hsignR : separationSign i = (1 : ℝ) := ite_eq_left hs
        exact (hSep.trans (congrArg (fun c : ℝ => c • ((lam i : Measure Z).restrict
            A₀).toSignedMeasure)
          hsignR)).trans ((one_smul ℝ _).trans
          (Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure (lam i : Measure Z) A₀
              hA₀).symm)
      · rw [ite_eq_right hs, ← hm₀, ← fold_neg hO]
        apply fold_restricted hO
        have hsignR : separationSign i = (-1 : ℝ) := ite_eq_right hs
        change α₀.restrict A₀ = (-(lam i : Measure Z).toSignedMeasure).restrict A₀
        rw [hSep, hsignR, negative_unit_smul, VectorMeasure.restrict_neg,
          Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure (lam i : Measure Z) A₀ hA₀]
    have hM : (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
        (if i = 0 ∨ i = 2 then m.pos else m.neg) = m₀.comap (Subtype.val : Q → X) := by
      obtain ⟨hpos, hneg⟩ := hm'
      change m.pos = ζ₀.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) at hpos
      change m.neg = ζ₀.toJordanDecomposition.negPart.comap (Subtype.val : Q → X) at hneg
      by_cases hs : i = 0 ∨ i = 2
      · simp [hmSign, hs, hposneg.2] at hneg
        simp [hmSign, hs, hposneg.1] at hpos
        simpa [hs] using And.intro hneg hpos
      · simp [hmSign, hs, SignedMeasure.toJordanDecomposition_neg, hposneg.2] at hpos
        simp [hmSign, hs, SignedMeasure.toJordanDecomposition_neg, hposneg.1] at hneg
        simpa [hs] using And.intro hpos hneg
    refine ⟨fun ι j => ?_, hM.1, ?_, ?_⟩
    · obtain ⟨d, hd, hdeq⟩ := hdata ι j
      let _ : IsFiniteMeasure d := hd
      have hn := (toJordan_nonnegative d).2
      obtain ⟨hpos, hneg⟩ := hSeq' ι j
      by_cases hs : i = 0 ∨ i = 2
      · simpa [hdeq, hs, hn] using hneg
      · simpa [hdeq, hs, hn, SignedMeasure.toJordanDecomposition_neg] using hpos
    · intro hd F hF hpol
      have hFT : (foldMeasure Ω Ψ O hO (lam i : Measure Z).toSignedMeasure).totalVariation
          (Subtype.val '' F : Set X) = 0 := by
        refine hF5d _ (fun S hS hSpos => ?_) _ (MeasurableSet.subtype_image
            Q.isOpen.measurableSet hF) hpol
        rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
        exact measure_mono_null inter_subset_left (hsep.diffuse i hd S hS hSpos)
      rw [hm₀, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at hFT
      have hEmb : MeasurableEmbedding (Subtype.val : Q → X) :=
        MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
      rw [hM.2, hEmb.comap_apply]
      exact hFT
    · intro hp'
      obtain ⟨S, hS, hSp, hS0⟩ := hsep.concentrated i hp'
      obtain ⟨F, hF, hFp, hF0⟩ := hF5p (lam i : Measure Z).toSignedMeasure
        ⟨S, hS, hSp, by
          rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
          exact measure_mono_null inter_subset_left hS0⟩
      let Y : Set Q := Subtype.val ⁻¹' F
      refine ⟨Y, measurable_subtype_coe hF, isPolar_mono (image_preimage_subset _ _) hFp, ?_⟩
      rw [hm₀, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure] at hF0
      have hEmb : MeasurableEmbedding (Subtype.val : Q → X) :=
        MeasurableEmbedding.subtype_coe Q.isOpen.measurableSet
      rw [hM.2, hEmb.comap_apply]
      exact measure_mono_null (by rintro x ⟨y, hy, rfl⟩; exact hy) hF0
  · have hDis (l : Fin 4) : Disjoint O (Subtype.val '' K l) := by
      refine Set.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨y, hy, rfl⟩ := hx'
      apply Set.disjoint_left.mp hfree hx
      have hy0 : len ((y : X) - (y : X)) = 0 := by
        rw [sub_self, ← norm_toLp_eq_len, WithLp.toLp_zero, norm_zero]
      change (⨅ (i : Fin 4) (z ∈ K i), ENNReal.ofReal (len ((y : X) - (z : X)))) ≤ _
      exact (iInf_le _ l).trans ((iInf₂_le y hy).trans
        (((congrArg ENNReal.ofReal hy0).trans ENNReal.ofReal_zero).le.trans bot_le))
    have h0 : α₀.restrict A₀ = 0 := by
      change (∑ l, separationSign l • (lam l : Measure Z).toSignedMeasure :
        SignedMeasure Z).restrict A₀ = _
      rw [restricted_piece lam hA₀]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Measure.toSignedMeasure_congr (hOff l (hDis l))]
      simp
    obtain ⟨hpos, hneg⟩ := hZero ζ₀ m hm' (fold_zero hO h0)
    refine ⟨hpos, hneg, Filter.eventually_all.mpr fun ι => ?_⟩
    have hδ : 0 < δ := by
      dsimp only [δ]
      rw [min_eq_left (show (1 : ENNReal) ≤ ⊤ from le_top)]
      have hg := (separationNbhd_spec Problem.neumann Ω K hsep.compact hsep.disjoint).1
      exact div_pos (ENNReal.toReal_pos (lt_min hg zero_lt_one).ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))) (by norm_num)
    obtain ⟨J, hJ⟩ := (hf ι).support δ hδ
    filter_upwards [eventually_ge_atTop J] with j hj
    apply hZero (ζ ι j) (mSeq ι j) (hSeq' ι j)
    apply fold_zero hO
    rw [hαR]
    have hzero : (fun x : Z => f ι j (x : X)) =ᵐ[μZ.restrict A₀] 0 := by
      filter_upwards [ae_restrict_of_ae (hLift (hJ j hj)), ae_restrict_mem hA₀] with x hx hxO
      have hh := Set.disjoint_left.mp hfree hxO
      have hh' : ENNReal.ofReal δ < ⨅ (i : Fin 4) (z ∈ K i),
          ENNReal.ofReal (len ((x : X) - (z : X))) := lt_of_not_ge hh
      exact hx fun l => (hh'.trans_le (iInf_le _ l)).le
    rw [WithDensityᵥEq.congr_ae hzero, withDensityᵥ_zero]

private theorem folded_flux {k : ℕ} (Ω OΩ Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin (k +
        1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (hOΩ : (OΩ : Set (Fin (k + 1) → ℝ)) = O ∩ Ω)
    (hQ : (Q : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (I : ℕ) (hI : 1 ≤ I) (U : Fin I → ℕ → SobolevSpace Ω p)
    (u : Fin I → (Fin (k + 1) → ℝ) → ℝ)
    (G : Fin I → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hconv : ∀ ι (s : ℝ) (hs : 1 ≤ s), s < sStar (k + 1) p hp hpn →
      MemSobolev Ω s hs (u ι) (G ι) ∧
      Tendsto (fun j => eLpNorm (fun x => (U ι j).value x - u ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U ι j).grad x) - G ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0))
    (hT : ∀ ι, ∃ C : ℝ, ∀ j t, 0 < t → (∫⁻ x in (Ω : Set (Fin (k + 1) → ℝ)),
      ENNReal.ofReal (len (if |(U ι j).value x| < t then WithLp.ofLp ((U ι j).grad x) else 0) ^ p))
        ≤ ENNReal.ofReal (C * (1 + t)))
    (α : Fin I → ℕ → SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (α₀ : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (henergy : ∀ ι j, IsEnergyMeasure Problem.neumann Ω hΩb p (α ι j))
    (hU' : ∀ ι j, SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b (α ι j) 0 (U ι j))
    (hWeak : ∀ ι (φ : C(↥(closure (Ω : Set (Fin (k + 1) → ℝ))), ℝ)),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(α ι j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•α₀)))
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q) :
    let X := Fin (k + 1) → ℝ
    let ζ := fun ι j => foldMeasure Ω Ψ O hO (α ι j)
    let ζ₀ := foldMeasure Ω Ψ O hO α₀
    (∀ ι j, (mSeq ι j).pos = (ζ ι j).toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
      (mSeq ι j).neg = (ζ ι j).toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) →
    (m.pos = ζ₀.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
      m.neg = ζ₀.toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) →
    let v := fun ι j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x)
    SatisfiesLocalFluxAssumptions Q p hp hpn (foldField Ω Ψ hO.1 b) I hI mSeq v ∧
      (∀ ι (φ : C_c(Q, ℝ)), Tendsto (fun j => (∫ x, φ x ∂(mSeq ι j).pos) -
        ∫ x, φ x ∂(mSeq ι j).neg) atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) ∧
      (∀ ι, ∃ H, IsLocalFluxLimit Q p hp hpn (v ι) (foldFunction Ω Ψ O hO (u ι)) H) := by
  classical
  intro X ζ ζ₀ hSeq' hm' v
  obtain ⟨ν, Λ, hν, hνΛ, hbS, A, E, rate, hbAE, hA, hE, hAh, hrB, hrA, hrate, herror, hDini⟩ := hb
  have hB : ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ z, len (b x z) ≤ Λ * (1 + len z ^ (p - 1)) := by
    filter_upwards [hbS.2.2.2.2] with x hx z
    exact (hx z 0 0).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hbS.2.2.2.1))
  have hsub : OΩ ≤ Ω := by
    change (OΩ : Set X) ⊆ Ω
    rw [hOΩ]
    exact inter_subset_right
  obtain ⟨hF1, hF1c, _, _, hF2, _, hF4, _, _, _, _, hF6⟩ :=
    foldlem Ω hΩb hΩc hΩL p hp hpn Ψ O hO OΩ hOΩ Q hQ
  let bΨ := foldField Ω Ψ hO.1 b
  let vΨ := fun ι j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x)
  let uΨ := fun ι => foldFunction Ω Ψ O hO (u ι)
  have hCube : Q ≤ openBox (n := k + 1) (fun _ => -1) (fun _ => 1) := by
    change (Q : Set X) ⊆ _
    rw [hQ]
    exact folded_in_cube hO
  have hbΨ : IsCenteredField Q p hp hpn bΨ := by
    obtain ⟨L, M, hLip⟩ := hO.1.2.1
    obtain ⟨ν', Λ', _, _, rate', hRates⟩ := hF2 ν Λ hν hνΛ rate (max L M)
    have hData := hRates Ω Ψ hO.1 (X5_LipPair_mono hLip (le_max_left _ _) (le_max_right _ _)) b A E
      ⟨hbS, hbAE, hA, hE, hAh, hrB, hrA, hrate, herror, hDini⟩
    exact centered_on hCube ⟨ν', Λ', hData.1⟩
  have hQb : Bornology.IsBounded (Q : Set X) := by
    refine (Metric.isBounded_ball (x := (0 : X)) (r := 2)).subset ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) (by norm_num)
    exact (X8_mem_box.mp (hCube hx) i).le
  have hFold (ι : Fin I) :=
    lem_patch.boundary_sobolev hΩb hsub hO hQb p hp hpn (U ι) (u ι) (G ι)
      (hconv ι) (hT ι)
      (fun s hs => by
        obtain ⟨C, hC⟩ := hF1 s hs
        exact ⟨C, fun w Dw h => (hC O hO OΩ Q hOΩ hQ w Dw h).imp
          (fun _ hJ => ⟨hJ.1, hJ.2.1⟩)⟩)
      (fun t ht w y hy => hF1c (trunc t ht) 1 (T4_lipschitzWith_trunc t ht) w y (hQ ▸ hy))
  choose D H hD hConv hTrunc using hFold
  have hVague (ι : Fin I) (φ : C_c(Q, ℝ)) :
      Tendsto (fun j => (∫ x, φ x ∂(mSeq ι j).pos) - ∫ x, φ x ∂(mSeq ι j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg)) := by
    let ψ : X → ℝ := Function.extend (Subtype.val : Q → X) φ 0
    have hc : Continuous ψ :=
      HasCompactSupport.continuous_extend_zero Q.isOpen φ.continuous φ.hasCompactSupport
    have hs : HasCompactSupport ψ := φ.hasCompactSupport.extend_zero continuous_subtype_val
    have hψ (x : Q) : ψ x = φ x := Subtype.val_injective.extend_apply _ _ x
    have hz : ∀ x ∉ (Q : Set X), ψ x = 0 := fun x hx =>
      Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.2)
    have hsQ : tsupport ψ ⊆ (Q : Set X) := by
      have hclosed : IsClosed ((Subtype.val : Q → X) '' tsupport φ) :=
        (φ.hasCompactSupport.image continuous_subtype_val).isClosed
      refine (closure_minimal (fun x hx => ?_) hclosed).trans (fun x ⟨y, _, hxy⟩ => hxy ▸ y.2)
      have hxQ : x ∈ (Q : Set X) := by by_contra h; exact hx (hz x h)
      exact ⟨⟨x, hxQ⟩, subset_closure (fun h => hx ((hψ ⟨x, hxQ⟩).trans h)), rfl⟩
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    have h := hF6 (α ι) α₀ (hWeak ι) ψ hc hs hsQ
    have hlocal (a : SignedMeasure X) (z : Radon.LocalSigned Q)
        (hz' : z.pos = a.toJordanDecomposition.posPart.comap (Subtype.val : Q → X) ∧
          z.neg = a.toJordanDecomposition.negPart.comap (Subtype.val : Q → X)) :
        (∫ᵛ x, ψ x ∂<•a) = (∫ x, φ x ∂z.pos) - ∫ x, φ x ∂z.neg := by
      rw [local_integral_parts Q.isOpen.measurableSet a hc.measurable C hC hz, hz'.1, hz'.2]
      simp_rw [hψ]
      rfl
    rwa [show _ = _ from funext (fun j => hlocal (ζ ι j) (mSeq ι j) (hSeq' ι j)),
      hlocal ζ₀ m hm'] at h
  refine ⟨?_, hVague, fun ι => ⟨H ι, D ι, fun j => sobolev_on (hD ι j) le_rfl,
    hConv ι, hTrunc ι⟩⟩
  · refine ⟨hbΨ, D, (fun ι j => sobolev_on (hD ι j) le_rfl), ?_, ⟨m, hVague⟩, uΨ, H,
      fun ι => ⟨hConv ι, hTrunc ι⟩⟩
    intro ι j
    have hF := hF4 b Λ hbS.1 hB (α ι j) (henergy ι j) (U ι j) (hU' ι j)
    refine ⟨?_, ?_⟩
    · intro y ρ hρ hB
      let B := euclidBall y ρ
      have hBQ : B ≤ Q := subset_closure.trans hB
      let incl : B → Q := Set.inclusion hBQ
      have hfin (a : Measure X) [IsFiniteMeasure a] :
          IsFiniteMeasure ((a.comap (Subtype.val : Q → X)).comap incl) := by
        rw [comap_ball_parts hBQ]
        refine ⟨?_⟩
        have hEmb : MeasurableEmbedding (Subtype.val : B → X) :=
          MeasurableEmbedding.subtype_coe B.isOpen.measurableSet
        rw [hEmb.comap_apply]
        exact measure_lt_top _ _
      let _ : IsFiniteMeasure ((mSeq ι j).pos.comap incl) := by rw [(hSeq' ι j).1]; exact hfin _
      let _ : IsFiniteMeasure ((mSeq ι j).neg.comap incl) := by rw [(hSeq' ι j).2]; exact hfin _
      change IsBallEnergyMeasure y ρ hρ p
        (((mSeq ι j).pos.comap incl).toSignedMeasure - ((mSeq ι j).neg.comap incl).toSignedMeasure)
      obtain ⟨c, hc⟩ := hF.1 y ρ hρ hB
      refine ⟨c, fun φ hφ => ?_⟩
      obtain ⟨w, hw, _, hbound⟩ := hc φ hφ.1 hφ.2.1 hφ.2.2
      obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
      obtain ⟨hi, hI⟩ := comap_ball_test hBQ (ζ ι j) (mSeq ι j) (hSeq' ι j) hφ.1.continuous C hC
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)))
      exact ⟨w, hw, hi, (congrArg abs hI).le.trans hbound⟩
    · intro φ hφ
      obtain ⟨hI, heqI⟩ := hF.2 (D ι j) (hD ι j).2.2 φ hφ.1 hφ.2.1 hφ.2.2
      simp only [ofLp_smoothGradient]
      refine ⟨hI, heqI.trans ?_⟩
      obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
      change (∫ᵛ x, φ x ∂<•ζ ι j) = _
      rw [local_integral_parts Q.isOpen.measurableSet (ζ ι j) hφ.1.continuous.measurable C hC
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))),
        (hSeq' ι j).1, (hSeq' ι j).2]
      rfl

private theorem neumann_patch_data {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin (k +
        1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (lam : Fin 4 → FiniteMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    (hsep : IsSeparatedMeasure p hp Problem.neumann Ω hΩb K lam)
    (I : ℕ) (f : Fin I → ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn Problem.neumann Ω hΩb b hb K lam hsep (f ι))
    (U : Fin I → ℕ → SobolevSpace Ω p)
    (hU : ∀ ι j, SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) → _)).withDensityᵥ
        (fun x => f ι j (x : Fin (k + 1) → ℝ))) 0 (U ι j))
    (hbdry : ∀ ι j, ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), (U ι j).value x = 0) :
    let X := Fin (k + 1) → ℝ
    let W := (Ω : Set X)
    let Z := closure W
    let μ := volume.restrict W
    let e : Z → X := Subtype.val
    let μZ : Measure Z := μ.comap e
    let α : Fin I → ℕ → SignedMeasure Z := fun ι j =>
      μZ.withDensityᵥ (fun x => f ι j (x : X))
    (∀ ι j, Integrable (fun x : Z => f ι j (x : X)) μZ) ∧
    (∀ ι j, IsEnergyMeasure Problem.neumann Ω hΩb p (α ι j)) ∧
    (∀ ι j, SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b (α ι j) 0 (U ι j)) ∧
    (∀ ι, ∃ C : ℝ, ∀ j t, 0 < t → (∫⁻ x in W,
      ENNReal.ofReal (len (if |(U ι j).value x| < t then WithLp.ofLp ((U ι j).grad x) else 0) ^ p))
        ≤ ENNReal.ofReal (C * (1 + t))) := by
  intro X W Z μ e μZ α
  have hμclosure : (volume : Measure X).restrict Z = μ := by
    have hd : Disjoint W (frontier W) := by
      rw [frontier, Ω.isOpen.interior_eq]
      exact disjoint_sdiff_right
    dsimp only [Z, μ]
    rw [closure_eq_self_union_frontier, Measure.restrict_union hd isClosed_frontier.measurableSet,
      Measure.restrict_zero_set (frontier_null Ω hΩb hΩL), add_zero]
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet
  have hmap : μZ.map e = μ := by
    change (μ.comap e).map e = μ
    rw [he.map_comap, show range e = Z from Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem ((ae_restrict_mem Ω.isOpen.measurableSet).mono
      fun _ hx => subset_closure hx)
  have heq : volume.comap e = μZ := by
    apply he.map_injective
    rw [hmap, he.map_comap, show range e = Z from Subtype.range_coe]
    exact hμclosure
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hfi (ι : Fin I) (j : ℕ) : Integrable (fun x : Z => f ι j (x : X)) μZ :=
    he.integrable_map_iff.mp (by rw [hmap]; exact MemLp.integrable le_top ((hf ι).memLp j))
  have hU' (ι : Fin I) (j : ℕ) : SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b
      (α ι j) 0 (U ι j) := by
    have h := hU ι j
    change SatisfiesEnergyEquation Problem.neumann Ω hΩb hΩL p b
      ((volume.comap e).withDensityᵥ (fun x : Z => f ι j (x : X))) 0 (U ι j) at h
    rw [heq] at h
    exact h
  have henergy (ι : Fin I) (j : ℕ) : IsEnergyMeasure Problem.neumann Ω hΩb p (α ι j) :=
    carrier_density_energy Problem.neumann Ω hΩb hΩL p b (α ι j) (U ι j) (hU' ι j)
  obtain ⟨ν, Λ, hν, hνΛ, hbS, A, E, rate, hbAE, hA, hE, hAh, hrB, hrA, hrate, herror, hDini⟩ := hb
  have hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ b := by
    filter_upwards [hbS.2.2.2.2] with x hx z z₁ z₂
    exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (zero_le_one.trans hbS.2.2.2.1)), (hx z z₁ z₂).2⟩
  have hTV (ι : Fin I) : (⨆ j, (α ι j).totalVariation univ) < ⊤ := by
    apply lt_of_le_of_lt (iSup_le fun j => ?_) (hf ι).bounded
    refine le_iSup_of_le j ?_
    change (SignedMeasure.totalVariation (μZ.withDensityᵥ _)) univ ≤ _
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ (hfi ι j),
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      eLpNorm_one_eq_lintegral_eNorm ((hf ι).memLp j).aestronglyMeasurable]
    calc
      _ = ∫⁻ x : X, ‖f ι j x‖ₑ ∂μZ.map e := (he.lintegral_map _).symm
      _ ≤ _ := by rw [hmap]
  have hBalanced (ι : Fin I) (j : ℕ) : IsNeumannBalanced Ω hΩb p (α ι j) 0 := by
    have hdensity : α ι j univ = ∫ x : Z, f ι j x ∂μZ :=
      (withDensityᵥ_apply (hfi ι j) MeasurableSet.univ).trans setIntegral_univ
    have hμmean : ∫ x : Z, f ι j x ∂μZ = 0 := by
      rw [← he.integral_map (f ι j), hmap]
      exact (hf ι).zeroMean rfl j
    exact (congrArg₂ (· + ·) (hdensity.trans hμmean) (zero_apply _)).trans (zero_add _)
  have hT (ι : Fin I) : ∃ C : ℝ, ∀ j t, 0 < t → (∫⁻ x in W,
      ENNReal.ofReal (len (if |(U ι j).value x| < t then WithLp.ofLp ((U ι j).grad x) else 0) ^ p))
        ≤ ENNReal.ofReal (C * (1 + t)) := by
    obtain ⟨C, hC, _⟩ :=
      (lem_compact Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ Problem.neumann b hbS.1 hgrowth
        0 (fun _ => 0) (α ι) (henergy ι) (U ι) (hU' ι) (hTV ι) tendsto_const_nhds
        ⟨hBalanced ι, hbdry ι⟩).2.2.1 Z hΩb.isCompact_closure (Or.inr ⟨rfl, rfl⟩)
    have hZW : Z ∩ (Ω : Set X) = W := inter_eq_right.mpr subset_closure
    exact ⟨C, fun j t ht => by rw [← hZW]; exact hC j t ht⟩
  exact ⟨hfi, henergy, hU', hT⟩

/-- `lem:patch#boundary` (clause (ii) of `lem_patch`): on a folded boundary
patch the folded tuple satisfies (L), the folded data converge vaguely to the folded `λ̂`, the
folded
limits are the (L3) limits, and the sign / source-free structure holds. -/
theorem lem_patch.boundary {k : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (I : ℕ) (hI : 1 ≤ I)
    (f : Fin I → ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (U : Fin I → ℕ → SobolevSpace Ω p)
    (hU : ∀ ι j, SatisfiesEnergyEquation P Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin (k + 1) → ℝ))).withDensityᵥ
        (fun x => f ι j (x : Fin (k + 1) → ℝ))) 0 (U ι j))
    (hbdry : match P with
      | .dirichlet => ∀ ι, Bornology.IsBounded (Set.range fun j =>
          (Submodule.Quotient.mk (U ι j) : TraceSpace Ω hΩb hΩL p))
      | .neumann => ∀ ι j, ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), (U ι j).value x = 0)
    (u : Fin I → (Fin (k + 1) → ℝ) → ℝ) (G : Fin I → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hconv : ∀ ι, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar (k + 1) p hp hpn →
      MemSobolev Ω s hs (u ι) (G ι) ∧
      Tendsto (fun j => eLpNorm (fun x => (U ι j).value x - u ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U ι j).grad x) - G ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0)) :
    -- `δ₁` and `dist(·, ⋃ᵢ Kⁱ)`, as in `lem_cover`
    let distK : (Fin (k + 1) → ℝ) → ENNReal := fun x =>
      ⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : Fin (k + 1) → ℝ)))
    let δ₁ : ℝ :=
      (min (separationGap P Ω K hsep.compact hsep.disjoint)
        (min 1 (match P with
          | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i) (z ∈ frontier (Ω : Set (Fin (k + 1) → ℝ))),
              ENNReal.ofReal (len ((y : Fin (k + 1) → ℝ) - z))
          | .neumann => ⊤))).toReal
    -- the Jordan pair `μ` on `Q` is the restriction to `Q` of the Jordan parts of `ζ`
    let Represents : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        SignedMeasure (Fin (k + 1) → ℝ) → Radon.LocalSigned Q → Prop := fun Q ζ μ =>
      μ.pos = (ζ.toJordanDecomposition.posPart : Measure (Fin (k + 1) → ℝ)).comap
          (Subtype.val : Q → (Fin (k + 1) → ℝ)) ∧
        μ.neg = (ζ.toJordanDecomposition.negPart : Measure (Fin (k + 1) → ℝ)).comap
          (Subtype.val : Q → (Fin (k + 1) → ℝ))
    -- (L2) with the named limit `m`
    let VagueTo : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        (Fin I → ℕ → Radon.LocalSigned Q) → Radon.LocalSigned Q → Prop := fun Q mSeq m =>
      ∀ (ι : Fin I) (φ : C_c(Q, ℝ)),
        Tendsto (fun j => (∫ x, φ x ∂(mSeq ι j).pos) - ∫ x, φ x ∂(mSeq ι j).neg)
          atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))
    -- the sign structure on a patch `O` of type `i`, and on a source-free patch
    let TypeClaims : Set (Fin (k + 1) → ℝ) → (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        (Fin I → ℕ → Radon.LocalSigned Q) → Radon.LocalSigned Q → Prop := fun O Q mSeq m =>
      (∀ i : Fin 4, O ⊆ Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i →
        (∀ ι j, (if i = 0 ∨ i = 2 then (mSeq ι j).neg else (mSeq ι j).pos) = 0) ∧
        (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
        ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
          IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
        ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
          IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∧
      (Disjoint O {x | distK x ≤ ENNReal.ofReal (δ₁ / 6)} →
        m.pos = 0 ∧ m.neg = 0 ∧
        ∀ᶠ j in atTop, ∀ ι, (mSeq ι j).pos = 0 ∧ (mSeq ι j).neg = 0)
    -- the separated measure `λ̂` on `Ω̄`
    let lamHatBar : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) :=
      (separatedCombination P Ω lam).map (Set.inclusion (carrier_subset_closure P Ω))
    -- (ii) boundary patches (Neumann problem)
    P = Problem.neumann →
      ∀ (x₀ : Fin (k + 1) → ℝ) (r : ℝ), 0 < r → x₀ ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) →
      ∀ Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
        IsBoundaryChart Ω Ψ →
        closure (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.target →
        let O := (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ∩ closure (Ω : Set (Fin (k + 1) → ℝ))
        ∀ (hO : IsFoldPatch Ω Ψ O) (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)),
          (Q : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO →
        ∀ (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q),
          (∀ ι j, Represents Q (foldMeasure Ω Ψ O hO
            (((volume.restrict (Ω : Set (Fin (k + 1) → ℝ))).comap
              (Subtype.val : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) → (Fin (k + 1) →
                  ℝ))).withDensityᵥ
                (fun x => f ι j (x : Fin (k + 1) → ℝ)))) (mSeq ι j)) →
          Represents Q (foldMeasure Ω Ψ O hO lamHatBar) m →
          SatisfiesLocalFluxAssumptions Q p hp hpn (foldField Ω Ψ hO.1 b) I hI mSeq
              (fun ι j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x)) ∧
            VagueTo Q mSeq m ∧
            -- `v_ι := (û^ι)_Ψ`, with its weak gradient
            (∀ ι, ∃ GΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
              IsLocalFluxLimit Q p hp hpn
                (fun j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x))
                (foldFunction Ω Ψ O hO (u ι)) GΨ) ∧
            TypeClaims O Q mSeq m := by
  classical
  intro distK δ₁ Represents VagueTo TypeClaims lamHatBar hP
  subst P
  intro x₀ r _ _ Ψ _ _ O hO Q hQ mSeq m hSeq hm
  let X := Fin (k + 1) → ℝ
  let W := (Ω : Set X)
  let Z := closure W
  let OΩ := euclidBall x₀ r ⊓ Ω
  have hOΩ : (OΩ : Set X) = O ∩ W := by
    change (euclidBall x₀ r : Set X) ∩ W = ((euclidBall x₀ r : Set X) ∩ Z) ∩ W
    rw [inter_assoc, inter_eq_right.mpr subset_closure]
  let μ : Measure X := volume.restrict W
  let e : Z → X := Subtype.val
  let μZ : Measure Z := μ.comap e
  let α : Fin I → ℕ → SignedMeasure Z := fun ι j =>
    μZ.withDensityᵥ (fun x => f ι j (x : X))
  let α₀ : SignedMeasure Z := separatedCombination Problem.neumann Ω lam
  have hα₀ : α₀.map (Set.inclusion (carrier_subset_closure Problem.neumann Ω)) = α₀ := by
    exact VectorMeasure.map_id _
  have hm' : m.pos = (foldMeasure Ω Ψ O hO α₀).toJordanDecomposition.posPart.comap
      (Subtype.val : Q → X) ∧ m.neg = (foldMeasure Ω Ψ O hO α₀).toJordanDecomposition.negPart.comap
      (Subtype.val : Q → X) := by
    change m.pos = (foldMeasure Ω Ψ O hO (α₀.map
      (Set.inclusion (carrier_subset_closure Problem.neumann
          Ω)))).toJordanDecomposition.posPart.comap
      (Subtype.val : Q → X) ∧ m.neg = (foldMeasure Ω Ψ O hO (α₀.map
      (Set.inclusion (carrier_subset_closure Problem.neumann
          Ω)))).toJordanDecomposition.negPart.comap
      (Subtype.val : Q → X) at hm
    rwa [hα₀] at hm
  obtain ⟨hfi, henergy, hU', hT⟩ :=
    neumann_patch_data Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep I f hf U hU hbdry
  let ζ := fun ι j => foldMeasure Ω Ψ O hO (α ι j)
  let ζ₀ := foldMeasure Ω Ψ O hO α₀
  have hSeq' (ι : Fin I) (j : ℕ) : (mSeq ι j).pos = (ζ ι j).toJordanDecomposition.posPart.comap
      (Subtype.val : Q → X) ∧ (mSeq ι j).neg = (ζ ι j).toJordanDecomposition.negPart.comap
      (Subtype.val : Q → X) := hSeq ι j
  have hw (ι : Fin I) (φ : C(Z, ℝ)) : Tendsto (fun j => ∫ᵛ x, φ x ∂<•(α ι j))
      atTop (𝓝 (∫ᵛ x, φ x ∂<•α₀)) := by
    have hh := lem_patch.whole_weak p hp hpn Problem.neumann Ω hΩb b hb K lam hsep I f hf ι φ
    change Tendsto _ atTop (𝓝 (∫ᵛ x, φ x ∂<•(α₀.map
      (Set.inclusion (carrier_subset_closure Problem.neumann Ω))))) at hh
    rwa [hα₀] at hh
  obtain ⟨hL, hV, hLim⟩ := folded_flux Ω OΩ Q hΩb hΩc hΩL p hp hpn Ψ O hO hOΩ hQ b hb
    I hI U u G hconv hT α α₀ henergy hU' hw mSeq m hSeq' hm'
  refine ⟨hL, hV, hLim, ?_⟩
  · exact folded_source_types Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep I f hf Ψ O hO OΩ Q
      hOΩ hQ mSeq m hfi hSeq' hm'

end PLaplace.Paper

end
