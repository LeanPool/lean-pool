/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditiveHeadline
public import LeanPool.C187.C187NonadditiveHeadline
public import LeanPool.C187.C187LiteralAdditivity

/-! # Theorem one -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

/-- Additivity in the two fixed printed trap axes, in the almost-everywhere sense. -/
def TrapAxisAdditive (w : KatoPlane → ℝ) : Prop :=
  ∃ F H : ℝ → ℝ, ∀ᵐ z ∂volume, w z = F z.1 + H z.2

/-- Pass B Theorem 1, on the literal physical form and the full labeled
configuration space, with one coupling neighborhood for the ground ray and
the additive-versus-two-domains classification. -/
theorem theoremOne_additive_or_two_domains {N M : ℕ} {ωx ωy : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy)
    {w : KatoPlane → ℝ} (hw : AEMeasurable w volume) (heven : ∀ᵐ z ∂volume, w (-z) = w z)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ rep : ℝ → Configuration N M → ℝ,
      rep 0 = zeroCouplingWavefunction ωx ωy ∧
      Nat.card (NodalDomains (rep 0)) = N.factorial * M.factorial ∧
      ∃ gStar : ℝ, 0 < gStar ∧ ∀ g : ℝ, |g| < gStar →
        (∃ (E : ℝ) (ψ : ConfigurationL2 N M), Continuous (rep g) ∧
          rep g =ᵐ[volume] (⇑ψ) ∧ IsGappedPhysicalGroundState ωx ωy g w E ψ) ∧
        (g ≠ 0 →
          (TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = N.factorial * M.factorial) ∧
          (¬ TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = 2)) := by
  cases N with
  | zero => omega
  | succ n =>
    cases M with
    | zero => omega
    | succ m =>
      let N := n + 1
      let M := m + 1
      have hExists :
          ∃ rep : ℝ → Configuration N M → ℝ,
            rep 0 = zeroCouplingWavefunction ωx ωy ∧
            Nat.card (NodalDomains (rep 0)) = N.factorial * M.factorial ∧
            IsContinuousPhysicalGroundBranch ωx ωy w rep ∧
            ∀ᶠ g in 𝓝 (0 : ℝ), g ≠ 0 →
              (TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = N.factorial * M.factorial) ∧
              (¬ TrapAxisAdditive w → Nat.card (NodalDomains (rep g)) = 2) := by
        by_cases ha : TrapAxisAdditive w
        · obtain ⟨F,H,hFH⟩ := ha
          have hloc := (locallyIntegrable_and_uniformUnitMass_of_aeMeasurable_planarKato hw hKato).1
          have hg := additiveWitnesses_locallyIntegrable hloc hFH
          obtain ⟨rep, h0, hcount0, hground, hcount⟩ :=
            additive_headline_with_zeroCoupling hN hM hx hy hw heven hKato ⟨F,H,hg.1,hg.2,hFH⟩
          refine ⟨rep, h0, hcount0, hground, hcount.mono fun g hg _ ↦ ⟨fun _ ↦ hg, ?_⟩⟩
          exact fun hn ↦ (hn ⟨F,H,hFH⟩).elim
        · have hnon : ¬ ∃ F H : ℝ → ℝ, LocallyIntegrable F volume ∧ LocallyIntegrable H volume ∧
              ∀ᵐ z ∂volume, w z = F z.1 + H z.2 := by
            rintro ⟨F,H,_,_,h⟩
            exact ha ⟨F,H,h⟩
          obtain ⟨rep, h0, hcount0, hground, hcount⟩ :=
            @nonadditive_headline_with_zeroCoupling n m ωx ωy hN hM hx hy w hw heven hKato hnon
          refine ⟨rep, h0, hcount0, hground, hcount.mono fun g hg hnz ↦ ⟨fun he ↦ (ha he).elim, ?_⟩⟩
          intro _
          obtain ⟨e⟩ := hg hnz
          simpa using Nat.card_congr e
      obtain ⟨rep, h0, hcount0, hground, hcount⟩ := hExists
      obtain ⟨gStar, hpos, hlocal⟩ := Metric.eventually_nhds_iff.mp (hground.and hcount)
      refine ⟨rep, h0, hcount0, gStar, hpos, fun g hg ↦ hlocal ?_⟩
      simpa [Real.dist_eq] using hg

end C187.PassB
