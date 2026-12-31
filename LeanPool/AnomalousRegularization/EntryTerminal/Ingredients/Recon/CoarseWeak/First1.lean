/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.EntryTerminal.Ingredients.Recon.CoarseWeak.FirstInput
import LeanPool.AnomalousRegularization.Construction.Preservation.Residual.FluxCancellation.ProofSourceMeanDirect
import LeanPool.AnomalousRegularization.Construction.Preservation.Residual.FluxCancellation.ProofTransferCollapseMain
import LeanPool.AnomalousRegularization.Construction.StrainPhysical.Context
import LeanPool.AnomalousRegularization.EntryWeak.NormalizedPulseTransverse
import LeanPool.AnomalousRegularization.Proofs.GenSem.SuccessorGeneration.GermCov
public import LeanPool.AnomalousRegularization.Construction.Preservation.Residual.FluxCancellation.ProofSourceMeanEdges
import LeanPool.AnomalousDiffusion.AVenhance.Infra.Construction.StreamAdmissible

/-! Terminal first-source proof: the generic proof with the degree cutoff omitted only from its
input. -/
@[expose] public noncomputable section
open MeasureTheory Homogenization AVRegularity.Sobolev AVenhance

namespace AVRegularity.Construction.Preservation.Residual.FluxCancellation
open CovarianceTransport

variable {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
  [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}

open scoped Classical in
/-- The label array of the first source of the piece `p` of `G'` at the time `t` and the point `x`:
`fluxCoeff (firstSourceFlux …) d I 0` at the recentred actual context of `p` (recentred at
`Y = Φ_p(t,·)⁻¹ x`) and the fast variable `ε_{m-1}⁻¹ Y`; zero when that context is not admissible
(the formula of the flux of the first-source identity, `IsActualSuccessor`). -/
def fsPieceArray' (Mn : SuccMenu) (G G' : GenStage D hr Dm b j₀)
    (Cc0 : ℤ → RealChain → ℕ → ℕ → LiftCoeff (Fin 1) (fun _ => ℝ)) (p : OddSlot) (t : ℝ)
    (x : Vec 2) : ∀ d : ℕ, DerivativeWord2 (d - 1) → Vec 2 :=
  fun d I =>
    if IsAdmissibleChain D b j₀ G'.level p.val
        ((G'.actual p).val.recenter D (((G'.fam.piece p).material t).symm x))
    then fluxCoeff (firstSourceFlux D b j₀ Dm G.level (Mn.lenFactor * liftLength D G.level)
        Mn.N Mn.p Mn.anchor Cc0 t ((G'.actual p).val.recenter D (((G'.fam.piece p).material t).symm
          x))
        ((D.eps G'.level)⁻¹ • ((G'.fam.piece p).material t).symm x)) d I 0
    else 0

/-- The physical flux of the first source through the piece `p`: the Piola transport
(`transportedCoeff`, order `N + 1 + 4p`) of `fsPieceArray'`, contracted with the ordered derivatives
of `g` at `x` (the shape of `constituentPhysical` for the identity map). -/
def fsPiecePhys' (Mn : SuccMenu) (G G' : GenStage D hr Dm b j₀)
    (Cc0 : ℤ → RealChain → ℕ → ℕ → LiftCoeff (Fin 1) (fun _ => ℝ))
    (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root) (v : CompIn G.comps) (p : OddSlot)
    (t : ℝ) (x : Vec 2) : PiLp 2 (fun _ : Fin 2 => hr v.val.root) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => hr v.val.root)).symm
    (fun k : Fin 2 => ∑ d ∈ Finset.Icc 2 Dm, ∑ A : DerivativeWord2 (d - 1),
      transportedCoeff (chartInvJacobian ⇑((G'.fam.piece p).material t).symm)
        (Mn.N + 1 + 4 * Mn.p) (fsPieceArray' Mn G G' Cc0 p t x) (d - 1) A x k •
        orderedDerivative A (fun y => g t y v) x)

/-- The hypotheses on the field of the first-source flux identity: class `C^K`, `K ≥ N + Dm + 4p`,
periodic, on the
window. -/
def FSField' (Mn : SuccMenu) (G : GenStage D hr Dm b j₀) (K : ℕ) (ta tb : ℝ)
    (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root) : Prop :=
  Mn.N + Dm + 4 * Mn.p ≤ K ∧ ∀ v, ∀ t ∈ Set.Icc ta tb,
    ContDiff ℝ (K : ℕ) (fun x => g t x v) ∧ IsZ2Periodic (fun x => g t x v)

/-- **Step 1.** The diagonal readout is the glue over the pieces of
`G'` of the physical flux of the first source: the only first-source identity out of the root `v`
into a child of `v` is `letterDiag [] v` (provenance `letter m diag []`, unit total weight
`E^{η₀·1}·lam = 1`), its flux is the formula of `IsActualSuccessor` (the factor
`lam (κ ε^{d-2})⁻¹` cancels the readout weight and `ν e^{d-2}` of `dimFlux`), and orders above its
`maxOrder = N + 1 + 4p ≤ Dm` carry the zero array. -/
def FirstSourceReadoutStatement' : Prop :=
  ∀ {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
    [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
    [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}
    (P : ProvParams) (Mn : SuccMenu) (G G' : GenStage D hr Dm b j₀) (depth : ℕ)
    (CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)),
    FirstSourceInput P Mn G G' depth CcT →
    ∀ (W : SplitWitness P Mn G G') (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root)
      (v : CompIn G.comps) (t : ℝ) (x : Vec 2),
    diagReadout G G' G.level (D.eps (G.level - 1)) Mn.η0 g v t x =
      ∑ᶠ p : OddSlot, G'.fam.weight p t • fsPiecePhys' Mn G G' W.Cc0 g v p t x

/-- **Step 2 (one piece is `-Q_p 𝒟`).** For a piece of nonzero weight at a time of the window
(so `t` is in its output window and every active finer slot is scheduled in it), the Piola
transport of the first-source arrays of the piece is `-Q_p 𝒟 g`: `piecePiolaFiniteOrder`
and `arrOp_eq_sum_fluxCoeff`/`firstSourceFlux_applyArr` turn it into the Eulerian operator
`K · firstSourceFlux`; the context strain at the actual context is `D𝐛_{m-1}`
(`context_strain_physical`, `m - 1 ≥ 1`); `diagFluxCtx = diagFluxPhys` at the actual context
(`hilbertLiftGradeZero` on each component, the appended children as for the other pieces); the `C^K`
field is
handled in the same way. -/
def FirstSourcePieceStatement' : Prop :=
  RootSourceBookkeepingStatement → PiecePiolaFiniteOrderStatement →
    HilbertLiftGradeZeroStatement →
  ∀ {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
    [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
    [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}
    (P : ProvParams) (Mn : SuccMenu) (G G' : GenStage D hr Dm b j₀) (depth : ℕ)
    (CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)),
    FirstSourceInput P Mn G G' depth CcT →
    ∀ (W : SplitWitness P Mn G G') (K : ℕ) (ta tb : ℝ)
      (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root), FSField' Mn G K ta tb g →
    ∀ v : CompIn G.comps, ∀ t ∈ Set.Icc ta tb, ∀ x : Vec 2, ∀ p : OddSlot,
      G'.fam.weight p t ≠ 0 →
      fsPiecePhys' Mn G G' W.Cc0 g v p t x =
        -covTemporalAt Mn G G.level Mn.N Mn.p CcT g v t x

/-- **The first-source flux identity, assembled from the two named steps.** -/
theorem firstSourceIdentity_of_steps' (S1 : FirstSourceReadoutStatement')
    (S2 : FirstSourcePieceStatement') :
    RootSourceBookkeepingStatement → PiecePiolaFiniteOrderStatement →
      HilbertLiftGradeZeroStatement → FirstSourceIdentityStatement' := by
  intro h1 h2 h5 hr _ _ _ _ _ _ D Dm b j₀ P Mn G G' depth CcT hin K hK ta tb g hg v t ht x
  obtain ⟨W⟩ := splitWitness_nonempty hin.successor
  rw [S1 P Mn G G' depth CcT hin W g v t x]
  have hnat : G'.IsNatural Mn.M := hin.successor.2.2.2.1
  have key : ∀ p : OddSlot, G'.fam.weight p t • fsPiecePhys' Mn G G' W.Cc0 g v p t x =
      G'.fam.weight p t • (-covTemporalAt Mn G G.level Mn.N Mn.p CcT g v t x) := by
    intro p
    by_cases hp : G'.fam.weight p t = 0
    · simp [hp]
    · rw [S2 h1 h2 h5 P Mn G G' depth CcT hin W K ta tb g ⟨hK, hg⟩ v t ht x p hp]
  rw [finsum_congr key, ← finsum_smul, fs_weight_finsum hnat, one_smul]

end AVRegularity.Construction.Preservation.Residual.FluxCancellation

namespace AVRegularity.Construction.Preservation.Residual.FluxCancellation
open CovarianceTransport

variable {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
  [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}

/-- The inner sum of `rootDiagFlux` at one identity. -/
def fsDiagInner' (G G' : GenStage D hr Dm b j₀)
    (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root) (v1 u1 : CompIn G'.comps)
    (γ0 : G'.fam.Γ v1 u1) (hu : u1.val ∈ G.comps) (t : ℝ) (x : Vec 2) :
    PiLp 2 (fun _ : Fin 2 => hr v1.val.root) :=
  ∑ d : Finset.Icc 2 Dm,
    G'.physCoeff v1 u1 γ0 d.val t x (WithLp.toLp 2 fun word : DerivativeWord2 (d.val - 1) =>
      orderedDerivative word (fun y => g t y ⟨u1.val, hu⟩) x)

omit [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] in
theorem fs_rootDiag_collapse' {G G' : GenStage D hr Dm b j₀}
    (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root)
    (v1 u1 : CompIn G'.comps) (γ0 : G'.fam.Γ v1 u1) (hu : u1.val ∈ G.comps)
    (hprov0 : G'.prov v1 u1 γ0 = Prov.letter G.level WordLetter.diag [])
    (huniq : ∀ (u' : CompIn G'.comps) (γ' : G'.fam.Γ v1 u'), u'.val ∈ G.comps →
        G'.prov v1 u' γ' = Prov.letter G.level WordLetter.diag [] →
        ∃ h : u' = u1, h ▸ γ' = γ0)
    (t : ℝ) (x : Vec 2) :
    rootDiagFlux G G' g v1 t x = fsDiagInner' G G' g v1 u1 γ0 hu t x := by
  classical
  unfold rootDiagFlux
  rw [Finset.sum_eq_single u1]
  · simp only [hu, ↓reduceDIte]
    rw [Finset.sum_eq_single γ0]
    · simp only [hprov0, ↓reduceIte]; rfl
    · intro γ _ hne
      simp only [ite_eq_right_iff]
      intro hp
      obtain ⟨_, h⟩ := huniq u1 γ hu hp
      exact absurd h hne
    · simp
  · intro u' _ hne
    by_cases hu' : u'.val ∈ G.comps
    · simp only [hu', ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro γ _
      simp only [ite_eq_right_iff]
      intro hp
      obtain ⟨h, _⟩ := huniq u' γ hu' hp
      exact absurd h hne
    · simp only [hu', ↓reduceDIte]
  · simp

end AVRegularity.Construction.Preservation.Residual.FluxCancellation

namespace AVRegularity.Construction.Preservation.Residual.FluxCancellation
open CovarianceTransport

variable {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
  [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}

omit [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)] [∀ r, CompleteSpace (hr r)] [∀ (r :
  ℕ), FiniteDimensional ℝ (hr r)] in
/-- The dimensional flux of the first-source identity at a piece. -/
theorem fs_dimFlux_eq' {P : ProvParams} {Mn : SuccMenu} {G G' : GenStage D hr Dm b j₀}
    {depth : ℕ} {CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)}
    (hin : FirstSourceInput P Mn G G' depth CcT) (W : SplitWitness P Mn G G')
    (v1 u1 : CompIn G'.comps) (γ0 : G'.fam.Γ v1 u1) (hdiag : (W.e v1 u1 γ0).val.IsDiag)
    (p : OddSlot) (t : ℝ) (x : Vec 2) {d : ℕ} (hd : 2 ≤ d) (I : DerivativeWord2 (d - 1)) :
    G'.fam.dimFlux (D.kap G'.level) (D.eps G'.level) (D.eps (G'.level - 1)) p (G'.actual p)
        v1 u1 γ0 d I t (((G'.fam.piece p).material t).symm x)
        ((D.eps G'.level)⁻¹ • ((G'.fam.piece p).material t).symm x) =
      (W.e v1 u1 γ0).val.lam G.level Mn.η0 • fsPieceArray' Mn G G' W.Cc0 p t x d I := by
  have hsucc := hin.successor
  have hΛ := hin.stage.base
  have hε : D.eps G'.level ≠ 0 := (Construction.Stream.ocEpsilon_pos hΛ).ne'
  have hεc : D.eps (G'.level - 1) ≠ 0 := (Construction.Stream.ocEpsilon_pos hΛ).ne'
  have hκ : D.kap G'.level ≠ 0 :=
    (EntryWeakProofs.weakData_kap_pos D hΛ hin.stage.profile hin.stage.band G'.level).ne'
  have hkk : D.kap G'.level = D.κ G'.level := by
    have h1 := hsucc.1
    have h2 := hsucc.2.1
    have h3 := hin.stage.top
    unfold OCData.kap
    rw [min_eq_left (by omega)]
  simp only [ChartedFamily.dimFlux, ChartedFamily.slowFlux]
  rw [(W.spec v1 u1 γ0).2.2.2 hdiag p (G'.actual p) d I t _ _ hd, smul_inv_smul₀ hεc]
  unfold fsPieceArray'
  by_cases hadm : IsAdmissibleChain D b j₀ G'.level p.val
      ((G'.actual p).val.recenter D (((G'.fam.piece p).material t).symm x))
  · simp only [hadm, ↓reduceIte, smul_smul, hkk]
    rw [← hkk]
    congr 1
    field_simp
  · simp [hadm]

end AVRegularity.Construction.Preservation.Residual.FluxCancellation

namespace AVRegularity.Construction.Preservation.Residual.FluxCancellation
open CovarianceTransport

variable {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
  [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}

/-- The first-source identity out of `v`: existence, weight, and uniqueness. -/
theorem fs_diag_data' {P : ProvParams} {Mn : SuccMenu} {G G' : GenStage D hr Dm b j₀} {depth : ℕ}
    {CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)}
    (hin : FirstSourceInput P Mn G G' depth CcT) (W : SplitWitness P Mn G G') (v : CompIn G.comps) :
    ∃ (v1 u1 : CompIn G'.comps) (γ0 : G'.fam.Γ v1 u1), u1.val = v.val ∧
      compParent G.level v1.val = v.val ∧
      G'.prov v1 u1 γ0 = Prov.letter G.level WordLetter.diag [] ∧
      D.eps (G.level - 1) ^ (Mn.η0 * ((compWord G.level v1.val).length : ℝ)) *
        (W.e v1 u1 γ0).val.lam G.level Mn.η0 = 1 ∧
      ∀ (v' u' : CompIn G'.comps) (γ' : G'.fam.Γ v' u'), u'.val ∈ G.comps →
        compParent G.level v'.val = v.val →
        G'.prov v' u' γ' = Prov.letter G.level WordLetter.diag [] →
        v' = v1 ∧ u' = u1 ∧ (W.e v' u' γ').val = (W.e v1 u1 γ0).val := by
  have bk := rootSourceBookkeeping P Mn G G' hin.stage hin.successor W
  have hdiagA : WordLetter.diag ∈ Mn.A := by
    obtain ⟨Dord, nMax, hMax, npad, hA, -⟩ := hin.range
    rw [hA]; simp [succAlphabet]
  have hval : (SuccSource.letterDiag ([] : List WordLetter) v).Valid Mn.A Mn.J := by
    refine ⟨by simp [SuccSource.word], ?_, trivial⟩
    intro l hl
    simp only [SuccSource.letter?, Option.some.injEq] at hl
    subst hl
    exact ⟨by simp [SuccSource.word], hdiagA⟩
  obtain ⟨v1, u1, γ0, he0, hu1⟩ := bk.2.2 _ hval rfl
  obtain ⟨hw0, hos0, hot0, hpar0, hcw0, hwt0, hdiag0⟩ := bk.2.1 v1 u1 γ0 hu1
  have hsrc0 : (W.e v1 u1 γ0).val.oldSrc = v.val := by rw [he0]; rfl
  have hprov0 : G'.prov v1 u1 γ0 = Prov.letter G.level WordLetter.diag [] :=
    hdiag0.1 (by rw [he0]; trivial)
  refine ⟨v1, u1, γ0, ?_, ?_, hprov0, hwt0, ?_⟩
  · rw [← hos0, hsrc0]
  · rw [hpar0, he0]; rfl
  · intro v' u' γ' hu' hpar hprov
    obtain ⟨hw, hos, hot, hpar', hcw, hwt, hdiag⟩ := bk.2.1 v' u' γ' hu'
    have hD : (W.e v' u' γ').val.IsDiag := hdiag.2 hprov
    have hprovS := (rsb_isDiag_iff G.level _).1 hD
    obtain ⟨t, w, hs⟩ := fs_isDiag_cases G.level _ hprovS
    have hold : (W.e v' u' γ').val.oldTgt = v.val := by rw [← hpar', hpar]
    have hwv : w = v := by
      apply Subtype.ext
      have : (W.e v' u' γ').val.oldTgt = w.val := by rw [hs]; rfl
      rw [← this, hold]
    have ht : t = [] := by rw [← hw, hs]; rfl
    have hs' : (W.e v' u' γ').val = (W.e v1 u1 γ0).val := by rw [hs, he0, ht, hwv]
    refine ⟨?_, ?_, hs'⟩
    · apply Subtype.ext
      rw [← (W.e v' u' γ').property.2.2, ← (W.e v1 u1 γ0).property.2.2, hs']
    · apply Subtype.ext
      rw [← (W.e v' u' γ').property.2.1, ← (W.e v1 u1 γ0).property.2.1, hs']

end AVRegularity.Construction.Preservation.Residual.FluxCancellation

namespace AVRegularity.Construction.Preservation.Residual.FluxCancellation
open CovarianceTransport

variable {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
  [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}

omit [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] in
/-- The readout collapses to the single first-source identity. -/
theorem fs_readout_collapse' {P : ProvParams} {Mn : SuccMenu} {G G' : GenStage D hr Dm b j₀}
    (W : SplitWitness P Mn G G')
    (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root) (v : CompIn G.comps)
    (v1 u1 : CompIn G'.comps) (γ0 : G'.fam.Γ v1 u1) (hu : u1.val ∈ G.comps)
    (hpar : compParent G.level v1.val = v.val)
    (hprov0 : G'.prov v1 u1 γ0 = Prov.letter G.level WordLetter.diag [])
    (huniq : ∀ (v' u' : CompIn G'.comps) (γ' : G'.fam.Γ v' u'), u'.val ∈ G.comps →
        compParent G.level v'.val = v.val →
        G'.prov v' u' γ' = Prov.letter G.level WordLetter.diag [] →
        v' = v1 ∧ u' = u1 ∧ (W.e v' u' γ').val = (W.e v1 u1 γ0).val)
    (t : ℝ) (x : Vec 2) :
    diagReadout G G' G.level (D.eps (G.level - 1)) Mn.η0 g v t x =
      (D.eps (G.level - 1)) ^ (Mn.η0 * ((compWord G.level v1.val).length : ℝ)) •
        cast (congrArg (fun r => PiLp 2 (fun _ : Fin 2 => hr r))
          ((compParent_root G.level v1.val).symm.trans (congrArg Comp.root hpar)))
          (fsDiagInner' G G' g v1 u1 γ0 hu t x) := by
  classical
  unfold diagReadout readoutFlux
  rw [Finset.sum_eq_single v1]
  · simp only [hpar, and_self, ↓reduceDIte]
    congr 2
    refine fs_rootDiag_collapse' g v1 u1 γ0 hu hprov0 ?_ t x
    intro u' γ' hu' hp
    obtain ⟨-, rfl, hs⟩ := huniq v1 u' γ' hu' hpar hp
    exact ⟨rfl, (W.e v1 u').injective (Subtype.ext hs)⟩
  · intro v' _ hne
    by_cases hc : compParent G.level v'.val = v.val
    · simp only [hc, and_self, ↓reduceDIte]
      rw [fs_rootDiag_zero g v' ?_ t x]
      · simp only [smul_eq_zero]
        exact Or.inr (fs_cast_zero ((compParent_root G.level v'.val).symm.trans
          (congrArg Comp.root hc)) _)
      · intro u' γ' hu' hp
        exact hne (huniq v' u' γ' hu' hc hp).1
    · simp [hc]
  · simp

omit [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)] [∀ r, CompleteSpace (hr r)] [∀ (r :
  ℕ), FiniteDimensional ℝ (hr r)] in
/-- The component of the single-identity term as the sum over the pieces. -/
theorem fs_inner_apply' {P : ProvParams} {Mn : SuccMenu} {G G' : GenStage D hr Dm b j₀}
    {depth : ℕ} {CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)}
    (hin : FirstSourceInput P Mn G G' depth CcT) (W : SplitWitness P Mn G G')
    (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root)
    (v1 u1 : CompIn G'.comps) (γ0 : G'.fam.Γ v1 u1) (hu : u1.val ∈ G.comps)
    (hprov0 : G'.prov v1 u1 γ0 = Prov.letter G.level WordLetter.diag [])
    (hdiag : (W.e v1 u1 γ0).val.IsDiag)
    (h0 : u1.val.root = v1.val.root) (hmaps : (W.e v1 u1 γ0).val.maps = [])
    (t : ℝ) (x : Vec 2) (κ : Fin 2) :
    fsDiagInner' G G' g v1 u1 γ0 hu t x κ =
      h0 ▸ ∑ d ∈ Finset.Icc 2 Dm, ∑ p ∈ (G'.fam.locally_finite t t).toFinset,
        G'.fam.weight p t • ∑ A : DerivativeWord2 (d - 1),
          ((W.e v1 u1 γ0).val.lam G.level Mn.η0 *
            transportedCoeff (chartInvJacobian ⇑((G'.fam.piece p).material t).symm)
              (Mn.N + 1 + 4 * Mn.p) (fsPieceArray' Mn G G' W.Cc0 p t x) (d - 1) A x κ) •
            orderedDerivative A (fun y => g t y ⟨u1.val, hu⟩) x := by
  have htags : G'.HasTags P := hin.successor.2.2.2.2.1
  have hmax : (G'.fam.identity v1 u1 γ0).maxOrder = Mn.N + 1 + 4 * Mn.p := by
    rw [(htags v1 u1 γ0).2, hprov0]
    simp only [Prov.tags, letterOrder]
    rw [hin.stage.cutoff_eq, hin.stage.covariance_eq]
  have hmap : (G'.fam.identity v1 u1 γ0).map = rootPathMap hr u1.val.root [] v1.val.root := by
    rw [(W.spec v1 u1 γ0).2.1, hmaps]
  unfold fsDiagInner'
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [tc_physCoeff_apply]
  rw [Finset.sum_coe_sort (Finset.Icc 2 Dm) fun d : ℕ =>
    ∑ p ∈ (G'.fam.locally_finite t t).toFinset, G'.fam.weight p t •
      ∑ A : DerivativeWord2 (d - 1),
        transportedCoeff (chartInvJacobian ⇑((G'.fam.piece p).material t).symm)
          (G'.fam.identity v1 u1 γ0).maxOrder
          (fun d' I => G'.fam.dimFlux (D.kap G'.level) (D.eps G'.level) (D.eps (G'.level - 1)) p
            (G'.actual p) v1 u1 γ0 d' I t (((G'.fam.piece p).material t).symm x)
            ((D.eps G'.level)⁻¹ • ((G'.fam.piece p).material t).symm x))
          (d - 1) A x κ • (G'.fam.identity v1 u1 γ0).map
            (orderedDerivative A (fun y => g t y ⟨u1.val, hu⟩) x)]
  obtain ⟨φ, hφ⟩ := fs_eqrec_linear (hr := hr) h0
  have happly : ∀ y : hr u1.val.root, (G'.fam.identity v1 u1 γ0).map y = φ y := by
    intro y
    rw [hmap, fs_rootPathMap_nil_apply h0, hφ]
  simp only [happly, ← hφ, map_sum, map_smul]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun p _ => ?_
  have hd2 := (Finset.mem_Icc.mp hd).1
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [hmax]
  congr 1
  rw [Providers.QuietAtlas.transportedCoeff_congr _ _ (B' := fun d' I => (W.e v1 u1 γ0).val.lam
    G.level Mn.η0 •
      fsPieceArray' Mn G G' W.Cc0 p t x d' I) (fun d' hd' _ I =>
    fs_dimFlux_eq' hin W v1 u1 γ0 hdiag p t x (by omega) I) A x,
    fs_transportedCoeff_smul]

/-- **Step 1 of the first-source flux identity**: the diagonal readout is the glue over the pieces
of the physical
flux of the first source. -/
theorem firstSourceReadout' : FirstSourceReadoutStatement' := by
  classical
  intro hr _ _ _ _ _ _ D Dm b j₀ P Mn G G' depth CcT hin W g v t x
  obtain ⟨v1, u1, γ0, hu1v, hpar, hprov0, hwt, huniq⟩ := fs_diag_data' hin W v
  have hu : u1.val ∈ G.comps := hu1v ▸ v.property
  have hprovS := ((W.spec v1 u1 γ0).1).symm.trans hprov0
  have hdiag : (W.e v1 u1 γ0).val.IsDiag := (rsb_isDiag_iff _ _).2 hprovS
  obtain ⟨t', w', hs⟩ := fs_isDiag_cases G.level _ hprovS
  have hmaps : (W.e v1 u1 γ0).val.maps = [] := by rw [hs]; rfl
  have h0 : u1.val.root = v1.val.root := by rw [hu1v, ← hpar, compParent_root]
  rw [fs_readout_collapse' W g v v1 u1 γ0 hu hpar hprov0 huniq t x]
  have hinner := fs_inner_apply' hin W g v1 u1 γ0 hu hprov0 hdiag h0 hmaps t x
  rcases v with ⟨c, hc⟩
  rcases u1 with ⟨c', hc'⟩
  simp only at hu1v hu h0 hinner
  subst hu1v
  have hsupp : (Function.support fun p : OddSlot =>
      G'.fam.weight p t • fsPiecePhys' Mn G G' W.Cc0 g ⟨c', hc⟩ p t x) ⊆
      ↑(G'.fam.locally_finite t t).toFinset := by
    intro p hp
    simp only [Function.mem_support] at hp
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    refine ⟨t, ?_, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    by_contra hnot
    exact hp (by rw [G'.fam.weight_zero p t hnot, zero_smul])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [fs_cast_of_eqrec h0 ((compParent_root G.level v1.val).symm.trans (congrArg Comp.root hpar)) _
    (fun κ => ∑ d ∈ Finset.Icc 2 Dm,
      ∑ p ∈ (G'.fam.locally_finite t t).toFinset, G'.fam.weight p t • ∑ A : DerivativeWord2 (d - 1),
        ((W.e v1 ⟨c', hc'⟩ γ0).val.lam G.level Mn.η0 *
          transportedCoeff (chartInvJacobian ⇑((G'.fam.piece p).material t).symm)
            (Mn.N + 1 + 4 * Mn.p) (fsPieceArray' Mn G G' W.Cc0 p t x) (d - 1) A x κ) •
          orderedDerivative A (fun y => g t y ⟨c', hc⟩) x) hinner]
  ext κ
  simp only [fsPiecePhys', WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    PiLp.smul_apply, PiLp.continuousLinearEquiv_symm_apply]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun A _ => ?_
  rw [smul_comm, smul_smul, smul_smul]
  rw [smul_smul]
  congr 1
  linear_combination (G'.fam.weight p t * transportedCoeff
    (chartInvJacobian ⇑((G'.fam.piece p).material t).symm) (Mn.N + 1 + 4 * Mn.p)
    (fsPieceArray' Mn G G' W.Cc0 p t x) (d - 1) A x κ) * hwt

end AVRegularity.Construction.Preservation.Residual.FluxCancellation

namespace AVRegularity.Construction.Preservation.Residual.FluxCancellation
open CovarianceTransport

variable {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
  [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
  [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}

/-- **Sub-step Piola.** -/
def FSStepPiola' : Prop :=
  ∀ {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
    [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
    [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}
    (P : ProvParams) (Mn : SuccMenu) (G G' : GenStage D hr Dm b j₀) (depth : ℕ)
    (CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)),
    FirstSourceInput P Mn G G' depth CcT →
    ∀ (W : SplitWitness P Mn G G') (K : ℕ) (ta tb : ℝ)
      (g : ℝ → Vec 2 → ∀ v : CompIn G.comps, hr v.val.root), FSField' Mn G K ta tb g →
    ∀ v : CompIn G.comps, ∀ t ∈ Set.Icc ta tb, ∀ x : Vec 2, ∀ p : OddSlot,
      G'.fam.weight p t ≠ 0 → ∀ (ℓ : hr v.val.root →L[ℝ] ℝ) (κ : Fin 2),
      ℓ (fsPiecePhys' Mn G G' W.Cc0 g v p t x κ) =
        fsEulerRead Mn G G' W.Cc0 p t x (fun y => ℓ (g t y v)) κ

/-- **Sub-step Strain.** ROUTINE. At a time of nonzero weight the context strain at the actual
context recentred at any `Y` is `D𝐛_{m-1}` (the statement of `context_strain_physical`). -/
def FSStepStrain' : Prop :=
  ∀ {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
    [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
    [∀ r, CompleteSpace (hr r)] {D : OCData} {Dm : ℕ} {b : ℝ} {j₀ : ℕ}
    (P : ProvParams) (Mn : SuccMenu) (G G' : GenStage D hr Dm b j₀) (depth : ℕ)
    (CcT : ℤ → ℕ → ℕ → LiftCoeff (CompIn G.comps) (fun v => hr v.val.root)),
    FirstSourceInput P Mn G G' depth CcT →
    ∀ (p : OddSlot) (t : ℝ), G'.fam.weight p t ≠ 0 → ∀ Y : Vec 2,
      contextStrain D (G.level - 1) p.val t ((G'.actual p).val.recenter D Y)
          ((D.eps (G.level - 1))⁻¹ • Y) =
        jacMatrix (streamVel (D.Φ (G.level - 1)) t)
          (((((G'.actual p).val.recenter D Y).geom D).1 t Y
            (((G'.actual p).val.recenter D Y).geom D).2.2))

end AVRegularity.Construction.Preservation.Residual.FluxCancellation
