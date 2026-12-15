/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.White.Translate

/-!
# Grouping half-cubes into unit squares

Euclidean division by two puts every half-cube in one unit square, with
two offset bits. Reindexing the independent Gaussian coordinates preserves
the product law, and the good-set condition factors over these groups.
-/

@[expose] public section

open IsotropicVariance Infra.WhiteNoise MeasureTheory ProbabilityTheory Set

namespace FPPFluctuations.Array

/-- Spatial frequency coordinates and the binary component tag of a white-noise cell. -/
abbrev WhiteFrequency := (Coord (Pt 1) → ℤ) × Bool
/-- One of the four offsets in a two-by-two grid cell. -/
abbrev WhiteOffset := Fin 2 × Fin 2
/-- Real coefficients indexed by the white-noise offset and frequency data. -/
abbrev WhiteCell := WhiteOffset → WhiteFrequency → ℝ

theorem white_finrank_plane : Module.finrank ℝ (Pt 1) = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 1))).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

/-- Number the chosen orthonormal coordinates in longitudinal, transverse order. -/
noncomputable def whiteCoordEquiv : Coord (Pt 1) ≃ Fin 2 := finCongr white_finrank_plane

/-- Longitudinal and transverse components of a half-cube index. -/
noncomputable def whiteIndexPair : (Coord (Pt 1) → ℤ) ≃ ℤ × ℤ :=
  (Equiv.arrowCongr whiteCoordEquiv (Equiv.refl ℤ)).trans (finTwoArrowEquiv ℤ)

theorem whiteIndexPair_apply (z : Coord (Pt 1) → ℤ) :
    whiteIndexPair z = (z (whiteCoordEquiv.symm 0), z (whiteCoordEquiv.symm 1)) := rfl

/-- Decompose a half-cube into its unit-square index and offset inside the square. -/
noncomputable def whiteCubeEquiv : (Coord (Pt 1) → ℤ) ≃ (ℤ × ℤ) × WhiteOffset :=
  whiteIndexPair.trans <|
    ((Int.divModEquiv 2).prodCongr (Int.divModEquiv 2)).trans (Equiv.prodProdProdComm ..)

theorem whiteIndexPair_cube_symm (i : ℤ × ℤ) (r : WhiteOffset) :
    whiteIndexPair (whiteCubeEquiv.symm (i, r)) =
      (i.1 * 2 + (r.1 : ℤ), i.2 * 2 + (r.2 : ℤ)) := by
  simp [whiteCubeEquiv, Equiv.prodProdProdComm]

theorem whiteCubeEquiv_add (z : Coord (Pt 1) → ℤ) (v : ℤ × ℤ) :
    whiteCubeEquiv (z + (whiteIndexPair.symm v + whiteIndexPair.symm v)) =
      ((whiteCubeEquiv z).1 + v, (whiteCubeEquiv z).2) := by
  apply whiteCubeEquiv.symm.injective
  simp only [Equiv.symm_apply_apply]
  apply whiteIndexPair.injective
  rw [whiteIndexPair_cube_symm]
  have hz := whiteIndexPair_cube_symm (whiteCubeEquiv z).1 (whiteCubeEquiv z).2
  have hv := whiteIndexPair.apply_symm_apply v
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at hz
  have hv₁ := congrArg Prod.fst hv
  have hv₂ := congrArg Prod.snd hv
  simp only [whiteIndexPair_apply] at hv₁ hv₂
  simp only [whiteIndexPair_apply, Prod.mk.injEq, Pi.add_apply] at hz ⊢
  constructor
  · rw [hz.1, hv₁, Prod.fst_add]
    ring
  · rw [hz.2, hv₂, Prod.snd_add]
    ring

/-- Flatten the square, offset, and frequency indices. -/
noncomputable def whiteRegroupIndex : ((ℤ × ℤ) × WhiteOffset × WhiteFrequency) ≃ NoiseIndex (Pt 1)
  :=
  (Equiv.prodAssoc ..).symm.trans (whiteCubeEquiv.symm.prodCongr (Equiv.refl _))

/-- Read the original half-cube coefficient family from the array. -/
noncomputable def whiteRegroup : (ℤ × ℤ → WhiteCell) ≃ᵐ (NoiseIndex (Pt 1) → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ =>
    (MeasurableEquiv.curry WhiteOffset WhiteFrequency ℝ).symm).trans <|
    (MeasurableEquiv.curry (ℤ × ℤ) (WhiteOffset × WhiteFrequency) ℝ).symm.trans <|
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) whiteRegroupIndex

theorem whiteRegroup_apply (ξ : ℤ × ℤ → WhiteCell) (j : NoiseIndex (Pt 1)) :
    whiteRegroup ξ j = ξ (whiteCubeEquiv j.1).1 (whiteCubeEquiv j.1).2 j.2 := by
  obtain ⟨j, rfl⟩ := whiteRegroupIndex.surjective j
  rcases j with ⟨i, r, q⟩
  simp only [whiteRegroup, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piCongrLeft_apply_apply]
  change ξ i r q = ξ (whiteCubeEquiv (whiteCubeEquiv.symm (i, r))).1
    (whiteCubeEquiv (whiteCubeEquiv.symm (i, r))).2 q
  rw [Equiv.apply_symm_apply]

theorem whiteRegroup_shift (v : ℤ × ℤ) (ξ : ℤ × ℤ → WhiteCell) (j : NoiseIndex (Pt 1)) :
    whiteRegroup (fun i => ξ (i - v)) (whiteIndexShift (whiteIndexPair.symm v) j) =
      whiteRegroup ξ j := by
  simp only [whiteRegroup_apply, whiteIndexShift_apply, whiteCubeEquiv_add, add_sub_cancel_right]

/-- The independent standard-Gaussian law of the four half-cubes in a cell. -/
noncomputable def whiteCellLaw : Measure WhiteCell :=
  Measure.infinitePi fun _ : WhiteOffset => Measure.infinitePi fun _ : WhiteFrequency =>
    gaussianReal 0 1

instance : IsProbabilityMeasure whiteCellLaw := by
  unfold whiteCellLaw
  infer_instance

theorem whiteRegroup_map :
    (Measure.infinitePi fun _ : ℤ × ℤ => whiteCellLaw).map whiteRegroup =
      noiseMeasure (Pt 1) := by
  unfold whiteRegroup whiteCellLaw
  rw [MeasurableEquiv.coe_trans, MeasurableEquiv.coe_trans,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hpoint :
      (MeasurableEquiv.piCongrRight (fun _ : ℤ × ℤ =>
        (MeasurableEquiv.curry WhiteOffset WhiteFrequency ℝ).symm) : _ → _) =
      (fun (x : ℤ × ℤ → WhiteCell) i =>
        (MeasurableEquiv.curry WhiteOffset WhiteFrequency ℝ).symm (x i)) := rfl
  rw [hpoint, Measure.infinitePi_map_pi _ (fun _ => MeasurableEquiv.measurable _)]
  simp_rw [Measure.infinitePi_map_curry_symm]
  exact Measure.infinitePi_map_piCongrLeft
    (fun _ : NoiseIndex (Pt 1) => gaussianReal 0 1) whiteRegroupIndex

/-- All four half-cubes have summable frequency-weighted coefficients. -/
def whiteGoodCell : Set WhiteCell :=
  {w | ∀ r : WhiteOffset, Summable fun q : WhiteFrequency => |w r q| * freqWeight q.1}

theorem measurableSet_whiteGoodCell : MeasurableSet whiteGoodCell := by
  rw [whiteGoodCell, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro r
  let S : Set (WhiteFrequency → ℝ) :=
    {f | Summable fun q => |f q| * freqWeight q.1}
  have hS : MeasurableSet S :=
    measurableSet_setOf_summable_abs_mul (fun q : WhiteFrequency => freqWeight_nonneg q.1)
  exact hS.preimage (measurable_pi_apply r)

theorem ae_mem_whiteGoodCell : ∀ᵐ w ∂whiteCellLaw, w ∈ whiteGoodCell := by
  simp only [whiteGoodCell, Set.mem_ofPred_eq]
  apply ae_all_iff.2
  intro r
  have hs : Summable (fun q : WhiteFrequency => freqWeight q.1) :=
    (summable_prod_of_nonneg fun q : WhiteFrequency => freqWeight_nonneg q.1).2
      ⟨fun _ => Summable.of_finite, by
        simpa [tsum_fintype] using (summable_freqWeight (E := Pt 1)).mul_left 2⟩
  have ha := ae_summable_abs_mul (fun q : WhiteFrequency => freqWeight_nonneg q.1) hs
  exact (measurePreserving_eval_infinitePi
    (fun _ : WhiteOffset => Measure.infinitePi fun _ : WhiteFrequency => gaussianReal 0 1)
    r).quasiMeasurePreserving.ae ha

private theorem summable_whiteCubeWeight_iff {ω : NoiseIndex (Pt 1) → ℝ}
    (z : Coord (Pt 1) → ℤ) :
    (Summable fun j => |ω j| * cubeWeight z j) ↔
      (Summable fun q : WhiteFrequency => |ω (z, q)| * freqWeight q.1) := by
  have hinj : Function.Injective fun q : WhiteFrequency => ((z, q) : NoiseIndex (Pt 1)) :=
    fun _ _ h => (Prod.ext_iff.1 h).2
  have hoff : ∀ j ∉ Set.range (fun q : WhiteFrequency => ((z, q) : NoiseIndex (Pt 1))),
      |ω j| * cubeWeight z j = 0 := by
    intro j hj
    have hz : j.1 ≠ z := fun h => hj ⟨j.2, Prod.ext h.symm rfl⟩
    simp [cubeWeight, hz]
  simpa only [Function.comp_def, cubeWeight, ite_true] using (hinj.summable_iff hoff).symm

theorem whiteRegroup_mem_goodSet {ξ : ℤ × ℤ → WhiteCell} (hξ : ∀ i, ξ i ∈ whiteGoodCell) :
    whiteRegroup ξ ∈ goodSet := by
  intro z
  apply (summable_whiteCubeWeight_iff z).2
  simpa only [whiteRegroup_apply] using hξ (whiteCubeEquiv z).1 (whiteCubeEquiv z).2

end FPPFluctuations.Array
