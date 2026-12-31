/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Definitions.EntryWeak.WeakReduction
public import LeanPool.AnomalousRegularization.Statements.Construction.IsAdmissibleQ
public import LeanPool.AnomalousRegularization.Statements.Construction.IsFastProfile
public import LeanPool.AnomalousRegularization.Statements.Construction.IsOCStreamSeq
public import LeanPool.AnomalousRegularization.Statements.Intermediate.CycleReference.OcBandChain

/-! The weak-entry contract used by the producer and the terminal assembly. -/

@[expose] public noncomputable section

open MeasureTheory Homogenization AVRegularity.Sobolev AVenhance

namespace AVRegularity.WeakEntryProofs.Assembly

/-- Exact `entry_weak` type, including the lift-order floors. -/
def EntryWeakStatement : Prop :=
  ∀ (α s : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1 / 3)
    (hs₀ : 0 < s) (hs₁ : s < (1 - α) / 2) (q : ℝ) (hq : IsAdmissibleQ α s q)
    (ζ : ℝ → ℝ) (hζ : IsFastProfile ζ),
    ∃ Λ₀ : ℕ, 128 ≤ Λ₀ ∧ ∀ Λ : ℕ, Λ₀ ≤ Λ →
    ∀ (φ₀ : Vec 2 → ℝ) (hφ₀ : Integrable φ₀), ContDiff ℝ (⊤ : ℕ∞) φ₀ → (∀ z, 0 ≤ φ₀ z) →
      ∫ z, φ₀ z = 1 → Function.support φ₀ ⊆ Analysis.Convolution.closedEuclideanUnitBall →
    ∀ (bw : ℝ), 0 < bw → bw ≤ 1 / 10000 →
    ∀ (Jw : ℕ) (τ T₀ Pw η₀ : ℝ), 1 ≤ Jw → 0 < τ → τ < T₀ → 0 < Pw → 0 < η₀ →
      η₀ ≤ ocDelta α q / 8 →
    ∃ (Nw Rw Lw : ℕ), 1 ≤ Nw ∧ Lw = Jw * Nw ∧
      Pw + 2 * q ^ Jw + 1 + 2 < Nw * (q - 1) ∧
      Pw + 2 * q ^ Jw + 1 + q ^ Jw + 1 < 2 * weakAStar α q * (Rw + 1) ∧
    ∀ σw : ℝ, 0 < σw → σw < min (ocC α q) (q - 1) → ∃ L₀ SX SZ : ℕ,
    ∀ (L Kw sX sZ : ℕ) (nW : ℕ+) (kReq : InvConsts), 1 ≤ kReq.G0 → L₀ ≤ L → SX ≤ sX → SZ ≤ sZ →
      L + 1 ≤ 2 * (nW : ℕ) → Lw + 5 ≤ Kw →
    ∃ (cK CK CL Cχ Cread Cid : ℝ) (kW : InvConsts),
      0 < cK ∧ kW.c₀ = cK ∧ IsWeakAllocation kW kReq L ∧
    ∃ (CHw Υw : ℝ), 1 ≤ CHw ∧ 0 < Υw ∧
    ∀ j₀ : ℕ, IsCarrierStart α q Λ bw CHw Υw j₀ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ (D : OCData), D.α = α → D.q = q → D.Λ = Λ → D.ζ = ζ → IsOCStreamSeq α q Λ ζ D.Φ →
      IsOCBandChain α q Λ ζ M D.κ → D.term = M →
    ∀ (Dm : ℕ), 1 + Jw * Nw ≤ Dm →
    ∀ (P : ProvParams) (a : ℝ),
    ∃ (stage : ℕ → GenStage D ScalarH Dm bw j₀) (Gw : GenStage D ScalarH Dm bw j₀) (rootM rootR : ℕ
      → ℝ)
      (ι : CompIn (stage M).comps ≃ CompIn Gw.comps) (aM : ℝ)
      (CcR : (i : ℕ) → ℤ → ℕ → ℕ → LiftCoeff (CompIn (stage i).comps) (fun v => ScalarH v.val.root))
      (W : (i : ℕ) → ℝ → (CompIn (stage i).comps → Vec 2 → ℝ) → Vec 2 → ℝ),
      IsWeakConstruction D P (⟨Nw, Rw, sX, sZ, η₀, M + Jw⟩ : WeakMenu) M Jw (D.termRW σw M) 0 stage
        ∧
      IsWeakEncoding Nw Jw η₀ rootM rootR (stage M) Gw ι ∧
      (∀ r, 0 < rootM r) ∧ (∀ r, 0 < rootR r) ∧
      (∀ i, M < i → i ≤ M + Jw → IsWeakReadoutLifts i Nw (Jw * Rw) sX sZ (stage i) (CcR i)) ∧
      IsWeakReadoutChain M Jw Nw 0 η₀ (fun _ => (Jw * Rw)) stage CcR W ∧
      ∀ law : BirthLaw, law.rootMass = rootM → law.rootReadout = rootR →
        IsWeakStage law P φ₀ hφ₀ M (M + Jw) Jw (Jw * Rw) (1 + Jw * Nw) nW kW a T₀ σw CL Cχ (weakChi
          α q η₀)
          Gw aM ∧
        ∀ (f : Vec 2 → ℝ) (θ : ℝ → Vec 2 → ℝ),
          IsWeakSolutionOn (streamVel (D.Φ (M + Jw))) (D.κ M) a (a + T₀) f θ →
        ∃ (tq : ℕ → ℝ)
          (Ur : (i : ℕ) → ∀ v : CompIn (stage i).comps, ℝ → TorusHk Kw (ScalarH v.val.root))
          (Urw : (i : ℕ) → ∀ v : CompIn (stage i).comps, ℝ → TorusHk (Kw + 1) (ScalarH v.val.root))
          (Urk : (i : ℕ) → ∀ v u (_ : (stage i).fam.Γ v u), ℝ → TorusHk (Kw + Dm - 1) (ScalarH
            u.val.root))
          (U₀ : ∀ v : CompIn Gw.comps, TorusHk Kw (ScalarH v.val.root))
          (U V : ∀ v : CompIn Gw.comps, ℝ → TorusHk Kw (ScalarH v.val.root))
          (Uw Vw : ∀ v : CompIn Gw.comps, ℝ → TorusHk (Kw + 1) (ScalarH v.val.root))
          (Uk Vk : ∀ v u (_ : Gw.fam.Γ v u), ℝ → TorusHk (Kw + Dm - 1) (ScalarH u.val.root)),
          IsWeakReduction P φ₀ hφ₀ nW M Jw Kw 0 a (a + T₀) θ stage tq Ur Urw Urk ∧
          tq (M + 1) = aM ∧ (U₀ = fun v => rerootFamily ι (Ur M) v aM) ∧ U = rerootFamily ι (Ur M) ∧
          IsWeakPaired P φ₀ hφ₀ law M Kw L nW a T₀ σw (weakChi α q η₀) cK CK f Gw aM
            U₀ U V Uw Vw Uk Vk ∧
          IsWeakReadout law M Jw Lw Kw (D.κ M) a τ T₀ s Pw cK Cread Cid f θ Gw
            (fun t g x => W M t (fun v x' => g (ι v) x') x) V

end AVRegularity.WeakEntryProofs.Assembly
