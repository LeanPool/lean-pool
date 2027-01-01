/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.Moments
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.UnfoldingStages
public import LeanPool.GeneralizedRiemannHypothesis.New.Filling.RowDimension

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Translates of the columns fill the rows. For every subspace F of the rows, some level
translate of the projected Poincaré series keeps, modulo F, ramified columns of dimension at least
nearly ½(1 − dim F/dim rows) times that of all columns. Thus rows exist and few translates span
almost all rows, giving the basis for the Gram determinant. Spanning by Poincaré series and the
link between least second moment and tight frames are known. Related work: Petersson, Über die
Entwicklungskoeffizienten der automorphen Formen, 1932; Benedetto–Fickus, Finite normalized tight
frames, 2003; Muić, Compactly supported Poincaré series and existence of cusp forms, 2010. -/

@[expose] public section

namespace GRH

open Filling Module Submodule

variable {P} (D : Data P) (c : ℂˣ)

/-- The Poincaré series 𝒫 as a linear map from columns on X₀ to forms of parameter ς and level g
on Y₀, chosen to realise `Filling.Fits.poincare`. -/
noncomputable def Data.poincare : D.Column →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.filling_fits.poincareMap.val ∘ₗ D.columnCoords

private noncomputable def localReductionReindex : D.filling.GRes →* D.G :=
  .mk' (fun x j ↦ x j.1 j.2) (by tauto)

private noncomputable abbrev localProjection :=
    Representation.asAlgebraHom ((D.principalRep (D.spaceY 0)).comp (localReductionReindex D))
      (piTensorElem fun _ ↦
        ∑ c ∈ goodTuples (P.Mω D.s) (Fintype.card D.shape.BesselIndex),
          tupleIdem D.shape.BesselIndex c)

private lemma reindexedProjection :
    localProjection D = (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ := by
  open Fint in simp_rw [localProjection, asAlgebraHom_eq_sum, reindex_equiv (Equiv.piCurry _)]
  simp [Data.e₀, Data.goodTupleFamilies, tupleIdem, Finset.prod_univ_sum, Fintype.prod_sigma,
    localReductionReindex]
  rfl

private lemma localProjection_spread :
    finrank ℂ (localProjection D).range ≤
      Nat.card D.filling.GRes * D.filling.besselDegree * mass D.E D.shape.r →
    IsSpread (fun g : D.filling.GRes ↦
      (localProjection D).rangeRestrict ∘ₗ (D.principalRep (D.spaceY 0))
        (localReductionReindex D g) ∘ₗ D.filling_fits.poincareMap.val)
      (19 / 2 * (D.filling.b ^ 4)⁻¹) := by
  have := D.hasLogLower_of_le (le_sub_iff_add_le.2 D.le_of_hasLogBound : D.b ^ 9 ≤ D.N - 1)
  exact Fits.exists_translate_finrank_comap_le (ρ :=
    .comp (D.principalRep _) (localReductionReindex D)) (fun _ _ _ ↦ Space.inner_formRep ..)
    (fun _ ↦ (D.filling_fits.petersson_poincare · · (@reduceFamily_liftResidue ..))) (fun _ ↦
    isCentralProj_sum_tupleIdem) (fun i ↦ (bad_share_le (M := P.Mω D.s) (q := D.g i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl (card_chosenPlaces _ i) D.nat_lt_of_hasLogBound
    D.nat_lt_of_hasLogBound D.le_of_hasLogBound le_rfl D.le_of_hasLogBound).trans
    (Data.filling.eq_1 D ▸ D.le_of_hasLogBound)) (measureReal_pos_of_isLevel (K := D.chosenLevel))

private lemma reindexedProjection_spread :
    IsSpread (fun g : D.filling.GRes ↦
      ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        (D.principalRep (D.spaceY 0)) (localReductionReindex D g) ∘ₗ
        D.filling_fits.poincareMap.val) (19 / 2 * (D.filling.b ^ 4)⁻¹) := by
  have h := localProjection_spread D
  rw [reindexedProjection D, Shape.r, D.card_rowIndex, ← Nat.card_congr (.piCurry _)] at h
  exact h D.finrank_rows_le_mass

/-- Filling theorem: for c ≠ 0 and each space F of rows, with φ = dim F / dim(rows), some s in the
finite level group 𝐆 = `Data.G` (e₀ = `Data.e₀` projects to rows) has dim
(|𝐆|e₀s𝒫cE)⁻¹F ≤ ((1 + φ)/2 + b⁻²) dim Col. Here 𝒫 is the Poincaré series and E = `Data.ramifyingOp`
univ maps columns onto ramified columns.

Translates of the columns fill the rows. -/
lemma Data.ramifiedColumns_fill_rows :
  IsSpread (D.goodProjTranslate · ∘ₗ D.poincare ∘ₗ (c.val • D.ramifyingOp .univ)) (D.b ^ 2)⁻¹ := by
  have := D.hasLogLower_of_le (le_sub_iff_add_le.2 D.le_of_hasLogBound : D.b ^ 9 ≤ D.N - 1)
  have h := reindexedProjection_spread D
  simp_rw [IsSpread, ← D.columnCoords.finrank_eq, ← (D.columnCoords.ofSubmodule' _).finrank_eq] at h
  refine fun F ↦ (h F).imp' Sigma.uncurry fun _ h ↦
    .trans (mod_cast finrank_mono fun _ ↦ by simpa using!
    id) (((D.ramifyingOp_finrank_comap_and_short .univ _).1.trans (add_le_add h le_rfl)).trans ?_)
  conv => simp [← add_mul, add_assoc, card_piPlaces, filling]
  gcongr
  use D.le_of_hasLogBound

/-- For admissible data D, the space of rows has nonzero finite dimension over ℂ.

Translates of the columns fill the rows. -/
lemma Data.finrank_rows_ne_zero : finrank ℂ D.rows ≠ 0 := fun e ↦ (D.ramifiedColumns_fill_rows 1
  ⊤).rec fun _ ↦ by erw [finrank_top, e]; norm_num [finrank_pos_iff.2 D.columnCoords.nontrivial,
  ← lt_tsub_iff_left]; use D.lt_of_hasLogBound

end GRH
