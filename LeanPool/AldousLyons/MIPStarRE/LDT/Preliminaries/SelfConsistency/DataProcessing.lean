/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.CauchySchwarz
public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.Triangles.SimEq
public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.SwitchSandwichMain.Completeness
public import LeanPool.AldousLyons.MIPStarRE.LDT.Preliminaries.SelfConsistency.Extensions

/-!
# Self-consistency: data processing

`prop:self-consistency-implies-data-processing`: self-consistency implies that
postprocessing a measurement cannot substantially decrease consistency.

## References

- `references/ldt-paper/preliminaries.tex`
- `blueprint/src/chapter/ch03_preliminaries.tex`
-/

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.LDT.Preliminaries

open MIPStarRE.LDT

private lemma postprocess_leftMass_eq {Question α β ι : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (ψ : QuantumState (ι × ι)) (𝒟 : Distribution Question)
    (P : IdxProjSubMeas Question α ι) (f : Question → α → β) :
    idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft (fun q => postprocess (P q).toSubMeas (f q))) =
      idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas P)) := by
  unfold idxSubMeasMass subMeasMass avgOver
  refine Finset.sum_congr rfl ?_
  intro q _
  change
    𝒟.weight q * ev ψ (((postprocess ((P q).toSubMeas) (f q)).liftLeft).total) =
      𝒟.weight q * ev ψ ((((P q).toSubMeas).liftLeft).total)
  simp [SubMeas.liftLeft, postprocess_total]

private lemma postprocess_rightMass_eq_left
    {Question α β ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (ψ : QuantumState (ι × ι)) (hperm : PermInvState ψ) (𝒟 : Distribution Question)
    (A : IdxSubMeas Question α ι) (f : Question → α → β) :
    idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q))) =
      idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) := by
  unfold idxSubMeasMass subMeasMass avgOver
  refine Finset.sum_congr rfl ?_
  intro q hq
  change
    𝒟.weight q *
        ev ψ (rightTensor (ι₁ := ι) ((postprocess (A q) (f q)).total)) =
    𝒟.weight q * ev ψ (leftTensor (ι₂ := ι) ((A q).total))
  rw [postprocess_total, ← hperm.swap_ev ((A q).total)]

private lemma postprocess_averageMatchMass_mono
    {Question α β ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (ψ : QuantumState (ι × ι)) (𝒟 : Distribution Question)
    (A : IdxSubMeas Question α ι) (P : IdxProjSubMeas Question α ι)
    (f : Question → α → β) :
    avgOver 𝒟 (fun q => qMatchMass ψ
        ((postprocess (P q).toSubMeas (f q)).liftLeft)
        ((postprocess (A q) (f q)).liftRight)) ≥
      avgOver 𝒟 (fun q => qMatchMass ψ ((P q).toSubMeas.liftLeft) ((A q).liftRight)) := by
  unfold avgOver
  refine Finset.sum_le_sum ?_
  intro q hq
  exact mul_le_mul_of_nonneg_left
    (qMatchMass_leftRight_postprocess_ge ψ ((P q).toSubMeas) (A q) (f q))
    (𝒟.nonnegative q)

private lemma qSDD_le_mass_sub_twice_matchMass
    {β ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (ψ : QuantumState ι) (M N : SubMeas β ι) :
    qSDD ψ M N ≤ subMeasMass ψ M + subMeasMass ψ N - 2 * qMatchMass ψ M N := by
  let diagP : Error := ∑ b : β, ev ψ (M.outcome b * M.outcome b)
  let diagA : Error := ∑ b : β, ev ψ (N.outcome b * N.outcome b)
  have hdiagP_le :
      diagP ≤ subMeasMass ψ M := by
    simpa [diagP, subMeasMass] using subMeas_diagMass_le_mass ψ M
  have hdiagA_le :
      diagA ≤ subMeasMass ψ N := by
    simpa [diagA, subMeasMass] using subMeas_diagMass_le_mass ψ N
  have h_expand : qSDD ψ M N = diagP + diagA - 2 * qMatchMass ψ M N := by
    have hterm :
        ∀ b : β,
          ev ψ ((M.outcome b - N.outcome b)ᴴ *
              (M.outcome b - N.outcome b)) =
            ev ψ (M.outcome b * M.outcome b) +
              ev ψ (N.outcome b * N.outcome b) -
              2 * ev ψ (M.outcome b * N.outcome b) := by
      intro b
      have hcomm :
          ev ψ (N.outcome b * M.outcome b) =
            ev ψ (M.outcome b * N.outcome b) := by
        exact
          ev_mul_comm_of_psd ψ _ _
            (N.outcome_pos b)
            (M.outcome_pos b)
      calc
        ev ψ ((M.outcome b - N.outcome b)ᴴ *
            (M.outcome b - N.outcome b))
          =
            ev ψ
              (((M.outcome b * M.outcome b) -
                  M.outcome b * N.outcome b) -
                (N.outcome b * M.outcome b -
                  N.outcome b * N.outcome b)) := by
                congr 1
                simp [sub_mul, mul_sub, SubMeas.outcome_hermitian]
                abel
        _ =
            ev ψ (M.outcome b * M.outcome b) -
              ev ψ (M.outcome b * N.outcome b) -
              (ev ψ (N.outcome b * M.outcome b) -
                ev ψ (N.outcome b * N.outcome b)) := by
                  rw [ev_sub, ev_sub, ev_sub]
        _ =
            ev ψ (M.outcome b * M.outcome b) +
              ev ψ (N.outcome b * N.outcome b) -
              2 * ev ψ (M.outcome b * N.outcome b) := by
                rw [hcomm]
                ring
    unfold qSDD qSDDCore
    calc
      ∑ b : β,
          ev ψ ((M.outcome b - N.outcome b)ᴴ *
            (M.outcome b - N.outcome b))
        =
          ∑ b : β,
            (ev ψ (M.outcome b * M.outcome b) +
              ev ψ (N.outcome b * N.outcome b) -
              2 * ev ψ (M.outcome b * N.outcome b)) := by
                refine Finset.sum_congr rfl ?_
                intro b hb
                exact hterm b
      _ = diagP + diagA - 2 * qMatchMass ψ M N := by
            unfold diagP diagA qMatchMass
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h_expand]
  linarith

/-- `prop:self-consistency-implies-data-processing`.

Proof:
1. First prove the “wrong-side” estimate
   `P_[f_q] ⊗ I ≈_{2δ + 4√ε} I ⊗ A_[f_q]` by:
   - expanding the `qSDD` square,
   - bounding the mass of `P` via `completenessTransferProjectiveP`,
   - comparing the mixed overlap with the diagonal overlap of `A`,
   - and using SSC plus question-dependent postprocessing monotonicity.
2. Apply `twoNotionsOfSelfConsistencyAfterEvaluation` to obtain
   `A_[f_q] ⊗ I ≈_{2δ} I ⊗ A_[f_q]`.
3. Use the `SDDRel` triangle inequality to conclude
   `P_[f_q] ⊗ I ≈_{8δ + 8√ε} A_[f_q] ⊗ I`. -/
private lemma wrongSideEstimate
    {Question α β : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (ψ : QuantumState (ι × ι))
    (hperm : PermInvState ψ)
    (hψ : ψ.IsNormalized)
    (𝒟 : Distribution Question)
    (h𝒟 : ∑ q ∈ 𝒟.support, 𝒟.weight q ≤ 1)
    (A : IdxSubMeas Question α ι)
    (P : IdxProjSubMeas Question α ι)
    (δ ε : Error) (f : Question → α → β) :
    BipartiteSSCRel ψ 𝒟 A δ →
    SDDRel ψ 𝒟
      (IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas P))
      (IdxSubMeas.liftLeft A) ε →
      SDDRel ψ 𝒟
        (IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q)))
        (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q)))
        (2 * δ + 4 * Real.sqrt ε) := by
  intro hssc ⟨hε⟩
  let PL : IdxProjSubMeas Question α (ι × ι) := fun q =>
    { toSubMeas := ((P q).toSubMeas).liftLeft
      proj := fun a => by simp [SubMeas.liftLeft, leftTensor_mul_leftTensor, (P q).proj a] }
  let LPf : IdxSubMeas Question β (ι × ι) :=
    IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q))
  let RAf : IdxSubMeas Question β (ι × ι) :=
    IdxSubMeas.liftRight (fun q => postprocess (A q) (f q))
  let crossPost : Question → Error := fun q =>
    qMatchMass ψ (LPf q) (RAf q)
  let crossOrig : Question → Error := fun q =>
    qMatchMass ψ
      ((IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas P)) q)
      ((IdxSubMeas.liftRight A) q)
  let overlapA : Question → Error := fun q =>
    qMatchMass ψ ((IdxSubMeas.liftLeft A) q) ((IdxSubMeas.liftRight A) q)
  have hcomp :
      CompTransferStmt ψ 𝒟 (IdxSubMeas.liftLeft A) PL ε := by
    apply completenessTransferProjectiveP ψ 𝒟 hψ h𝒟 (IdxSubMeas.liftLeft A) PL ε
    exact
      sddRel_symm ψ 𝒟
        (IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas P))
        (IdxSubMeas.liftLeft A) ε
        ⟨hε⟩
  have hmassP :
      idxSubMeasMass ψ 𝒟 LPf ≤
        idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) + 2 * Real.sqrt ε := by
    have hpost : idxSubMeasMass ψ 𝒟 LPf =
        idxSubMeasMass ψ 𝒟 (IdxProjSubMeas.toIdxSubMeas PL) :=
      postprocess_leftMass_eq ψ 𝒟 P f
    have hbase := hcomp.completenessTransfer
    rw [hpost]
    linarith
  have hmassA : idxSubMeasMass ψ 𝒟 RAf = idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) :=
    postprocess_rightMass_eq_left ψ hperm 𝒟 A f
  have hcross_post_ge : avgOver 𝒟 crossOrig ≤ avgOver 𝒟 crossPost :=
    postprocess_averageMatchMass_mono ψ 𝒟 A P f
  have hcross_close :
      |avgOver 𝒟 crossOrig - avgOver 𝒟 overlapA| ≤ Real.sqrt ε := by
    simpa [crossOrig, overlapA, qMatchMass, IdxProjSubMeas.toIdxSubMeas,
      IdxSubMeas.liftLeft, IdxSubMeas.liftRight] using
      easyApproxFromApproxDelta ψ hψ 𝒟 h𝒟
        (IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas P))
        (IdxSubMeas.liftLeft A)
        (IdxSubMeas.liftRight A)
        ε
        ⟨hε⟩
  have hcross_ge : avgOver 𝒟 crossPost ≥ avgOver 𝒟 overlapA - Real.sqrt ε := by
    linarith [(abs_le.mp hcross_close).1]
  have hssc_gap :
      idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) - avgOver 𝒟 overlapA ≤ δ := by
    rcases hssc with ⟨hssc⟩
    calc
      idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) - avgOver 𝒟 overlapA
        = avgOver 𝒟
            (fun q =>
              subMeasMass ψ ((IdxSubMeas.liftLeft A) q) - overlapA q) := by
              unfold idxSubMeasMass subMeasMass avgOver overlapA
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro q hq
              ring
      _ ≤ avgOver 𝒟 (fun q => qBipartiteSSCDefect ψ (A q)) := by
            apply avgOver_mono
            intro q
            have hdef :
                qBipartiteSSCDefect ψ (A q) =
                  max 0 (subMeasMass ψ ((IdxSubMeas.liftLeft A) q) - overlapA q) := by
              simp [qBipartiteSSCDefect, overlapA, qMatchMass, subMeasMass,
                IdxSubMeas.liftLeft, IdxSubMeas.liftRight,
                leftTensor_mul_rightTensor_eq_opTensor]
            rw [hdef]
            exact le_max_right 0 _
      _ ≤ δ := by
            simpa [bipartiteSSCError, overlapA, qMatchMass, IdxSubMeas.liftLeft,
              IdxSubMeas.liftRight] using hssc
  constructor
  calc
    sddError ψ 𝒟 LPf RAf
      ≤ avgOver 𝒟
          (fun q =>
            subMeasMass ψ (LPf q) + subMeasMass ψ (RAf q) - 2 * crossPost q) := by
              unfold sddError
              apply avgOver_mono
              intro q
              exact qSDD_le_mass_sub_twice_matchMass ψ (LPf q) (RAf q)
    _ = idxSubMeasMass ψ 𝒟 LPf +
          idxSubMeasMass ψ 𝒟 RAf -
            2 * avgOver 𝒟 crossPost := by
              unfold idxSubMeasMass subMeasMass avgOver
              calc
                ∑ q ∈ 𝒟.support,
                    𝒟.weight q *
                      (ev ψ (LPf q).total + ev ψ (RAf q).total -
                        2 * crossPost q)
                  =
                    ∑ q ∈ 𝒟.support,
                      (𝒟.weight q * ev ψ (LPf q).total +
                        (𝒟.weight q * ev ψ (RAf q).total -
                          2 * (𝒟.weight q * crossPost q))) := by
                          refine Finset.sum_congr rfl ?_
                          intro q hq
                          ring
                _ =
                    (∑ q ∈ 𝒟.support, 𝒟.weight q * ev ψ (LPf q).total) +
                      ((∑ q ∈ 𝒟.support, 𝒟.weight q * ev ψ (RAf q).total) -
                        2 * ∑ q ∈ 𝒟.support, 𝒟.weight q * crossPost q) := by
                          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
                _ = idxSubMeasMass ψ 𝒟 LPf +
                    idxSubMeasMass ψ 𝒟 RAf -
                      2 * avgOver 𝒟 crossPost := by
                          simp [idxSubMeasMass, avgOver, subMeasMass]
                          ring
    _ ≤
        (idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) + 2 * Real.sqrt ε) +
          idxSubMeasMass ψ 𝒟 (IdxSubMeas.liftLeft A) -
            2 * (avgOver 𝒟 overlapA - Real.sqrt ε) := by
              rw [hmassA]
              linarith
    _ ≤ 2 * δ + 4 * Real.sqrt ε := by
          linarith

/-- `prop:self-consistency-implies-data-processing`.

A projective approximation to a strongly self-consistent family remains close
after postprocessing on the left register. The proof combines the wrong-side
estimate, self-consistency after evaluation, and the `SDDRel` triangle
inequality. -/
theorem selfConsistencyImpliesDataProcessing
    {Question α β : Type*} {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (ψ : QuantumState (ι × ι))
    (hperm : PermInvState ψ)
    (hψ : ψ.IsNormalized)
    (𝒟 : Distribution Question)
    (h𝒟 : ∑ q ∈ 𝒟.support, 𝒟.weight q ≤ 1)
    (A : IdxSubMeas Question α ι)
    (P : IdxProjSubMeas Question α ι)
    (δ ε : Error) (f : Question → α → β) :
    BipartiteSSCRel ψ 𝒟 A δ →
    SDDRel ψ 𝒟
      (IdxSubMeas.liftLeft (IdxProjSubMeas.toIdxSubMeas P))
      (IdxSubMeas.liftLeft A) ε →
      SDDRel ψ 𝒟
        (IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q)))
        (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
        (8 * δ + 8 * Real.sqrt ε) := by
  intro hssc hsdd
  have hwrong :
      SDDRel ψ 𝒟
        (IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q)))
        (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q)))
        (2 * δ + 4 * Real.sqrt ε) :=
    wrongSideEstimate ψ hperm hψ 𝒟 h𝒟 A P δ ε f hssc hsdd
  have hself :
      SDDRel ψ 𝒟
        (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
        (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q)))
        (2 * δ) :=
    twoNotionsOfSelfConsistencyAfterEvaluation ψ hperm 𝒟 A δ f hssc
  have hself_symm :
      SDDRel ψ 𝒟
        (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q)))
        (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
        (2 * δ) :=
    sddRel_symm ψ 𝒟
      (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
      (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q)))
      (2 * δ)
      hself
  have htri :
      SDDRel ψ 𝒟
        (IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q)))
        (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
        (2 * ((2 * δ + 4 * Real.sqrt ε) + (2 * δ))) := by
    exact
      stateDependentDistanceRel_triangle ψ 𝒟
        (IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q)))
        (IdxSubMeas.liftRight (fun q => postprocess (A q) (f q)))
        (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
        (2 * δ + 4 * Real.sqrt ε) (2 * δ)
        hwrong hself_symm
  exact
    stateDependentDistanceRel_mono ψ 𝒟
      (IdxSubMeas.liftLeft (fun q => postprocess ((P q).toSubMeas) (f q)))
      (IdxSubMeas.liftLeft (fun q => postprocess (A q) (f q)))
      (2 * ((2 * δ + 4 * Real.sqrt ε) + (2 * δ)))
      (8 * δ + 8 * Real.sqrt ε)
      (by linarith)
      htri

end MIPStarRE.LDT.Preliminaries
