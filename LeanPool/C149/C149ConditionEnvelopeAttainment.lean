/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredEnvelopePhysical
public import LeanPool.C149.C149ConditionEnvelopePhysical

/-! Public finite-helper attainment of the condition envelope, using the
ordinary maximum/minimum eigenvalue ratio. The helper is selected before
all admissible preparation noise and requested input paths. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.ConditionEnvelopeAttainment
open C149.GeneralQubitScalar C149.HelperConditionNumber
open C149.DRE41.FixedOutputUmegaki C149.GeneralPhysicalProfileUpper
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain

/-- Every nonnegative envelope point has a finite faithful trace-one helper
with ordinary condition number at most p/q. Its literal native profile equals
the envelope, and the same helper attains all four original physical limits
for every source-admissible noise and eventual nonnegative input-ratio path.
The successor dimension makes nonemptiness part of the public index type. -/
theorem exists_conditionNumber_physical_attainment
    (P : Params) (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ k : ℕ, ∃ tau : Matrix (Fin (k+1)) (Fin (k+1)) ℂ,
    ∃ hTau : tau.PosDef,
      trace tau=1 ∧ conditionNumber hTau.isHermitian≤P.p/P.q ∧
      C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi=P.envelope hqp hc hab xi ∧
      ∀ (kappa noiseK : ℝ), 0<kappa → 0<noiseK →
      ∀ (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      SourceNoise P.c P.alpha P.beta kappa noiseK sigma0 sigma1 →
      ∀ (x : ℝ → ℝ), (∀ᶠ T : ℝ in atTop, 0≤x T) →
      Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi) →
      ∀ mode : InputMode,
        Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
          atTop (𝓝 (P.envelope hqp hc hab xi)) ∧
        Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
          atTop (𝓝 (P.envelope hqp hc hab xi)) := by
  obtain ⟨n,hn,tau,hTau,htrace,scale,hscale,hlo,hhi,he,hphysical⟩ :=
    C149.TailoredEnvelopePhysical.exists_universal_physical_attainment P hqp hc hab xi hxi
  cases n with
  | zero => omega
  | succ k =>
    exact ⟨k,tau,hTau,htrace,
      (conditionNumber_le_iff_exists_scale hTau P.p P.q P.hp P.hq).mpr
        ⟨scale,hscale,hlo,hhi⟩,he,hphysical⟩

/-- Literal manuscript K-form: for every K>1 and nonnegative requested point,
one finite faithful trace-one helper with ordinary condition number ≤K
attains the envelope and all supported/faithful exact/budget physical limits.
The arbitrary finite-helper upper is `Params.profile_le_envelope_fromK`. -/
theorem exists_conditionNumber_physical_attainment_fromK
    (K c alpha beta : ℝ) (hK : 1 < K) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha < beta) (xi : ℝ) (hxi : 0 ≤ xi) :
    let Q := Params.fromK K c alpha beta hK hc.le hc1 ha hab.le
    let hqp := Params.fromK_q_lt_p K c alpha beta hK hc.le hc1 ha hab.le
    ∃ k : ℕ, ∃ tau : Matrix (Fin (k+1)) (Fin (k+1)) ℂ,
    ∃ hTau : tau.PosDef,
      trace tau=1 ∧ conditionNumber hTau.isHermitian≤K ∧
      C149.GeneralRateProfile.profile tau c alpha beta xi=Q.envelope hqp hc hab xi ∧
      ∀ (kappa noiseK : ℝ), 0<kappa → 0<noiseK →
      ∀ (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      SourceNoise c alpha beta kappa noiseK sigma0 sigma1 →
      ∀ (x : ℝ → ℝ), (∀ᶠ T : ℝ in atTop, 0≤x T) →
      Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi) →
      ∀ mode : InputMode,
        Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
          atTop (𝓝 (Q.envelope hqp hc hab xi)) ∧
        Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
          atTop (𝓝 (Q.envelope hqp hc hab xi)) := by
  dsimp only
  have h := exists_conditionNumber_physical_attainment
    (Params.fromK K c alpha beta hK hc.le hc1 ha hab.le)
    (Params.fromK_q_lt_p K c alpha beta hK hc.le hc1 ha hab.le) hc hab xi hxi
  simp only [Params.fromK_p_div_q] at h
  simpa only [Params.fromK] using h

end C149.ConditionEnvelopeAttainment
