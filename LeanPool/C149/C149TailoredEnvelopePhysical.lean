/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149TailoredEnvelopeAttainment
public import LeanPool.C149.C149GeneralPhysicalProfileLimit
public import LeanPool.C149.C149ConditionEnvelopeUpper

/-! Literal rate equality and the four original physical profile limits for a
point-dependent finite helper.  No arbitrary fixed-spectrum attainment is claimed. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.TailoredEnvelopePhysical
open C003B.BlockGap C149.GeneralRateProfile C149.GeneralQubitScalar
open C149.TailoredEnvelopeAttainment C149.GeneralPhysicalProfileLimit
open C149.DRE41.FixedOutputUmegaki C149.GeneralPhysicalProfileUpper
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain

/-- Every nonnegative envelope point is exactly the literal rate profile of
some finite faithful trace-one helper with the actual spectral interval. -/
theorem exists_profile_attainment (P : Params) (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ n : ℕ, 0<n ∧ ∃ tau : Matrix (Fin n) (Fin n) ℂ,
      tau.PosDef ∧ trace tau=1 ∧ ∃ scale : ℝ, 0<scale ∧
      (P.q*scale) • (1 : Matrix (Fin n) (Fin n) ℂ)≤tau ∧
      tau≤(P.p*scale) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      profile tau P.c P.alpha P.beta xi=P.envelope hqp hc hab xi := by
  obtain ⟨n,hn,tau,htau,htrace,scale,hs,hlo,hhi,hy⟩ := exists_attainment P hqp hc hab xi hxi
  refine ⟨n,hn,tau,htau,htrace,scale,hs,hlo,hhi,le_antisymm ?_ ?_⟩
  · exact P.profile_le_envelope_of_order hqp hc hab tau htau.isHermitian htrace
      scale hs hlo hhi xi hxi
  · exact le_csSup (rateValues_bddAbove tau P.c P.alpha P.beta xi P.hc P.hc1 P.beta_pos.le) hy

/-- The helper is selected using only the scalar point and controls. For
that same helper, every admissible source preparation and every eventual
nonnegative requested input path x(T)/T -> xi has all four original coherent
physical-profile limits equal to the actual envelope point. -/
theorem exists_universal_physical_attainment (P : Params) (hqp : P.q < P.p) (hc : 0 < P.c)
    (hab : P.alpha < P.beta) (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ n : ℕ, 0<n ∧ ∃ tau : Matrix (Fin n) (Fin n) ℂ,
      tau.PosDef ∧ trace tau=1 ∧ ∃ scale : ℝ, 0<scale ∧
      (P.q*scale) • (1 : Matrix (Fin n) (Fin n) ℂ)≤tau ∧
      tau≤(P.p*scale) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
      profile tau P.c P.alpha P.beta xi=P.envelope hqp hc hab xi ∧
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
  obtain ⟨n,hn,tau,htau,htrace,scale,hs,hlo,hhi,he⟩ := exists_profile_attainment P hqp hc hab xi hxi
  refine ⟨n,hn,tau,htau,htrace,scale,hs,hlo,hhi,he,?_⟩
  intro kappa noiseK hk hK sigma0 sigma1 hnoise x hxnonneg hx mode
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hh := four_physical_profiles_tendsto tau htau htrace P.alpha P.beta P.ha P.hab
    P.c hc P.hc1 kappa noiseK hk hK sigma0 sigma1 hnoise x xi hxi hxnonneg hx mode
  rwa [he] at hh

end C149.TailoredEnvelopePhysical
