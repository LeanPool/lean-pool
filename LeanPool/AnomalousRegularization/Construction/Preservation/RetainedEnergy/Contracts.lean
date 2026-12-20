/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Construction.Preservation.Buffer.OrderZeroPhysicalWeakIdentity
public import LeanPool.AnomalousRegularization.Definitions.Construction.Preparation
public import LeanPool.AnomalousRegularization.Definitions.Families.MarkedLedger
public import LeanPool.AnomalousRegularization.KernelEnergy.PlaneFluxTerm

/-! Uniform retained-energy contracts for the producers and the preparation assembly. -/

@[expose] public noncomputable section

open MeasureTheory Homogenization AVenhance AVRegularity.Sobolev

namespace AVRegularity.Construction.Preservation.RetainedEnergy

/-- The retained solution estimates and certificates at all admissible levels above the threshold.
-/
def RetainedCertificatesAt (α s q : ℝ) (ζ : ℝ → ℝ) (Λ : ℕ) (φ₀ : Vec 2 → ℝ) (hφ₀ : Integrable φ₀)
    (bw Ce τe : ℝ) (kS : InvConsts) (r₀ D₀ H J N p nk npad sX sZ : ℕ) (σ₀ : ℝ)
    (kI : InvConsts) (CI Cw : ℝ) (j₀ : ℕ) (mStar : ℕ) : Prop :=
  ∀ (D : OCData), D.α = α → D.q = q → D.Λ = Λ → D.ζ = ζ → IsOCStreamSeq α q Λ ζ D.Φ →
    ∀ (M : ℕ), IsOCBandChain α q Λ ζ M D.κ → D.term = M → ∀ Mnat : ℕ, M ≤ Mnat →
    ∀ (law : BirthLaw),
      IsSuccessorLaw α q s (wordsUpTo (succAlphabetOf r₀ D₀ H J N p npad) (J + 1)).card law →
    ∀ {hr : ℕ → Type} [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
      [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)] [∀ r, BorelSpace (hr r)]
      [∀ r, CompleteSpace (hr r)] [∀ r, Nontrivial (hr r)]
      (seedK freshK : ℕ → KernelSpec),
      (∀ b', 1 ≤ b' → b' < M → IsFreshKernel D kI.cr σ₀ nk.toPNat' b' (freshK b')) →
    ∀ (seed : GenStage D hr (succSchedD D₀ N p (H + 1)) bw j₀) (n : ℕ) (tS tf : ℝ),
      IsGeneratedSeed law (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p) seedK freshK φ₀ hφ₀
        Mnat kS seed n tS tf Ce τe r₀ D₀ →
    ∀ (m : ℕ), mStar ≤ m → m ≤ n → n < M →
    ∀ tA : ℝ, tS ≤ tA →
    ∀ (G G' : GenStage D hr (succSchedD D₀ N p (H + 1)) bw j₀),
      IsCascadeStage D (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p)
        (succMenu Mnat r₀ D₀ H J N p npad sX sZ (succEta0 α q s)) seed G →
      G.level = m →
      IsStageInvariant law (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p) seedK freshK φ₀
        hφ₀ Mnat kI tA tf (CI * D.eps m ^ min (ocDelta α q / 4) τe)
        (CI * D.eps (m - 1) ^ (q * min (ocDelta α q / 4) τe)) G →
      IsActualSuccessor D (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p)
        (succMenu Mnat r₀ D₀ H J N p npad sX sZ (succEta0 α q s)) G G' →
      let Gr := G'.retained m H J
      Gr.IsNatural Mnat ∧ Gr.IsShiftInvariant ∧ Gr.IsSlotTransverse ∧
        Gr.IsContextCertified kI ∧
        markedLedger (Gr.mass law) (Gr.marker law) Gr.fam ≤
          CI * D.eps (m - 1) ^ min (ocDelta α q / 4) τe ∧
        (∀ v u (γ : Gr.fam.Γ v u),
          (Gr.kernelOf (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p) seedK freshK
            v u γ).width = (Gr.fam.identity v u γ).record.width ∧
          ∀ ρ : ℝ, 0 < ρ → IsSpatialRegularizerTorus ρ 0
            (succSchedD D₀ N p (H + 1)) (tA + 3 * ocTau α q Λ m) tf kI.cker
            (Gr.kernelOf (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p) seedK freshK
              v u γ).width
            (Gr.sysS (succProvParams D Cw kI.cr σ₀ (succEta0 α q s) N p) seedK freshK
              φ₀ hφ₀ v u γ))


/-- Uniform length bounds for generated records across all admissible root carriers. -/
def UniformRecordLengths (α q : ℝ) (ζ : ℝ → ℝ) (Λ₀ : ℕ) : Prop :=
  ∀ (hr : ℕ → Type) [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)],
    ∀ D : OCData, D.α = α → D.q = q → D.ζ = ζ → Λ₀ ≤ D.Λ →
    IsOCBandChain D.α D.q D.Λ D.ζ D.term D.κ →
    ∀ (Dm : ℕ) (bw : ℝ) (j₀ : ℕ) (Mn : SuccMenu)
      (Cw cr σ₀ η₀ : ℝ) (N p : ℕ), cr ≤ 1 →
    ∀ seed G : GenStage D hr Dm bw j₀,
    seed.HasTags (succProvParams D Cw cr σ₀ η₀ N p) →
    (∀ v u (γ : seed.fam.Γ v u), 1 ≤ (seed.fam.identity v u γ).record.birthExcess →
      (seed.fam.identity v u γ).record.length ≤ D.eps seed.level) →
    seed.level ≤ D.term →
    IsCascadeStage D (succProvParams D Cw cr σ₀ η₀ N p) Mn seed G → 1 ≤ G.level →
    ∀ v u (γ : G.fam.Γ v u), 1 ≤ (G.fam.identity v u γ).record.birthExcess →
      (G.fam.identity v u γ).record.length ≤ D.eps G.level

/-- The radius, diffusivity, and scale inequalities above the selected level floor. -/
def EnhancedRadiusAt (α q : ℝ) (ζ : ℝ → ℝ) (Λ : ℕ) (c₀ cr : ℝ) (m₀ : ℕ) : Prop :=
  ∀ D : OCData,
      D.α = α → D.q = q → D.Λ = Λ → D.ζ = ζ →
      IsOCBandChain D.α D.q D.Λ D.ζ D.term D.κ →
    ∀ m : ℕ, m₀ ≤ m → m ≤ D.term → rhoEnh D cr m ≤ rhoStar D c₀ (m - 1)

/-- The uniform bound on the constructed drift on enhanced scales above the level floor. -/
def EnhancedDriftAt (α q : ℝ) (ζ : ℝ → ℝ) (Λ : ℕ) (cr : ℝ) (m₀ : ℕ) : Prop :=
  ∀ Φ : ℕ → ℝ → Vec 2 → ℝ,
        IsOCStreamSeq α q Λ ζ Φ → ∀ M : ℕ, ∀ κ : ℕ → ℝ,
        IsOCBandChain α q Λ ζ M κ → ∀ m : ℕ, m₀ ≤ m → m ≤ M →
        let ρ := cr * Real.sqrt (κ (m - 1) * ocTauPP α q Λ m)
        0 < κ (m - 1) ∧ 0 < ρ ∧
        1024 * ρ / ocEpsilon q Λ (m - 1) ≤ 1 / 2 ∧
        (Buffer.actualDriftJetConstant * ocA α q Λ (m - 1)) * 1024 * ρ ^ 2 ≤
          κ (m - 1) / 8 ∧
        ∀ t : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ x : Vec 2,
          ‖coefficientDerivativeArray (driftCoefficient (streamVel (Φ (m - 1)) t)) j x‖ ≤
            (Buffer.actualDriftJetConstant * ocA α q Λ (m - 1)) *
              1024 ^ j * (j.factorial : ℝ) *
                (ocEpsilon q Λ (m - 1)) ^ ((1 : ℤ) - j)

/-- The uniform native kernel operators on the retained windows above the level floor. -/
def NativeKernelOperatorsAt (α q : ℝ) (ζ : ℝ → ℝ) (Λ : ℕ) (bw : ℝ) (n Dm : ℕ)
    (c : ℕ → ℝ) (A : ℝ) (m₀ : ℕ) : Prop :=
  ∀ (hr : ℕ → Type) [∀ r, NormedAddCommGroup (hr r)] [∀ r, InnerProductSpace ℝ (hr r)]
        [∀ r, FiniteDimensional ℝ (hr r)] [∀ r, MeasurableSpace (hr r)]
        [∀ r, BorelSpace (hr r)] [∀ r, CompleteSpace (hr r)],
      ∀ D : OCData, D.α = α → D.q = q → D.Λ = Λ → D.ζ = ζ →
      IsOCStreamSeq α q Λ ζ D.Φ → ∀ (j₀ M : ℕ) (G : GenStage D hr Dm bw j₀) (k : InvConsts),
      G.IsContextCertified k → G.IsNatural M → G.IsShiftInvariant → m₀ + 1 ≤ G.level →
      ∀ (_hi : 1 ≤ G.level) (_hj : j₀ ≤ G.level),
      0 < D.eps (G.level - 1) → 0 < D.eps G.level → 0 < D.kap G.level →
      G.IsSlotTransverse → (∀ v : CompIn G.comps, 0 ≤ compReserve k v.val) →
      (∀ v : CompIn G.comps, compReserve k v.val ≤ 2) →
      ∀ (P : ProvParams) (seedK freshK : ℕ → KernelSpec),
      (∀ v u γ, (G.kernelOf P seedK freshK v u γ).width = (G.fam.identity v u γ).record.width) →
      ∀ (φ₀ : Vec 2 → ℝ) (hφ₀ : Integrable φ₀) (a b ρ Sbound : ℝ) (π marker : CompIn G.comps → ℝ),
      a ≤ b → 0 < ρ → ρ ≤ D.eps (G.level - 1) → ρ ≤ D.eps G.level →
      (∀ v u (γ : G.fam.Γ v u), 3 ≤ (G.fam.identity v u γ).maxOrder →
        (G.fam.identity v u γ).record.length ≤ D.eps (G.level - 1)) →
      (∀ v, 0 < π v) → (∀ v, 0 < marker v) → markedLedger π marker G.fam ≤ Sbound →
      A * Sbound ≤ 1 / 8 →
      (∀ v u γ, IsSpatialRegularizerTorus ρ 0 Dm a b c
        (G.kernelOf P seedK freshK v u γ).width (G.sysS P seedK freshK φ₀ hφ₀ v u γ)) →
      ∀ w : CompIn G.comps → ℝ, (w = fun _ => 1) ∨ w = marker →
      ∃ R : KernelEnergy.TorusKernelOperator (h := fun v : CompIn G.comps => hr v.val.root)
          (Γ := G.fam.Γ) (G := fun _ u _ => hr u.val.root) a b ρ (D.kap G.level) n Dm,
        R.B = (fun (v u : CompIn G.comps) (γ : G.fam.Γ v u)
          (d : ↥(Finset.Icc 2 Dm)) => G.physCoeff v u γ d.val) ∧
        R.C = (fun (v u : CompIn G.comps) (_ : G.fam.Γ v u) =>
          ContinuousLinearMap.id ℝ (hr u.val.root)) ∧
        R.S = G.sysS P seedK freshK φ₀ hφ₀ ∧ R.π = (fun v => π v / w v ^ 2) ∧
        R.r = (fun v u γ => (G.kernelOf P seedK freshK v u γ).width) ∧ R.c = c ∧ R.θ = A * Sbound

end AVRegularity.Construction.Preservation.RetainedEnergy
