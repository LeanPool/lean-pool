/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149ConditionEnvelopeUpper
public import LeanPool.C149.C149HelperConditionNumber
public import LeanPool.C149.C149GeneralPhysicalProfileLimit

/-! Source condition-number bound, all finite faithful helpers, and the four
original physical profiles. The helper is fixed before the physical noise
limit. SourceNoise and eventual input-ratio hypotheses are inherited literally. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology
namespace C149.GeneralQubitScalar.Params
open C149.HelperConditionNumber
open C149.DRE41.FixedOutputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
variable (P : C149.GeneralQubitScalar.Params)
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- Native all-rank envelope theorem with the ordinary spectral condition
number as its only spectral restriction. -/
theorem profile_le_envelope_of_conditionNumber
    (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau = 1)
    (hcond : conditionNumber hTau.isHermitian ≤ P.p / P.q)
    (xi : ℝ) (hxi : 0 ≤ xi) :
    C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi≤P.envelope hqp hc hab xi := by
  obtain ⟨scale,hscale,hlo,hhi⟩ :=
    (conditionNumber_le_iff_exists_scale hTau P.p P.q P.hp P.hq).mp hcond
  exact P.profile_le_envelope_of_order hqp hc hab tau hTau.isHermitian hNorm
    scale hscale hlo hhi xi hxi

/-- The full scalar support formula also controls every condition-bounded
helper, uniformly over all nonnegative support slopes. -/
theorem profile_le_Phi_of_conditionNumber
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau = 1)
    (hcond : conditionNumber hTau.isHermitian ≤ P.p / P.q)
    (hab : P.alpha < P.beta) (xi lam : ℝ) (hxi : 0 ≤ xi) (hlam : 0 ≤ lam) :
    C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi≤P.Phi lam+lam*xi := by
  obtain ⟨scale,hscale,hlo,hhi⟩ :=
    (conditionNumber_le_iff_exists_scale hTau P.p P.q P.hp P.hq).mp hcond
  exact P.profile_le_Phi_of_order tau hTau.isHermitian hNorm scale hscale hlo hhi
    hab xi lam hxi hlam

/-- All four original full coherent physical profiles obey the envelope
limsup upper. `mode` ranges over exact input and input budget; the two
components cover supported and faithful physical domains. No existence of a
limit, optimizer, or tail nonemptiness is assumed. -/
theorem four_physical_profiles_limsup_le_envelope
    (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau = 1)
    (hcond : conditionNumber hTau.isHermitian ≤ P.p / P.q)
    (kappa Knoise : ℝ) (hkappa : 0 < kappa) (hKnoise : 0 < Knoise)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise P.c P.alpha P.beta kappa Knoise sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∀ mode : InputMode,
      Filter.limsup (fun T => (noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop≤
        (P.envelope hqp hc hab xi:EReal) ∧
      Filter.limsup (fun T => (faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode
        (x T)/T:EReal)) atTop≤
        (P.envelope hqp hc hab xi:EReal) := by
  have hu := P.profile_le_envelope_of_conditionNumber hqp hc hab tau hTau hNorm hcond xi hxi
  have hue : (C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi:EReal)≤
      (P.envelope hqp hc hab xi:EReal) := by exact_mod_cast hu
  intro mode
  exact ⟨(C149.GeneralPhysicalProfileUpper.physical_profile_limsup tau hTau hNorm
      P.alpha P.beta P.ha hab.le P.c hc P.hc1 kappa Knoise hkappa hKnoise
      sigma0 sigma1 hnoise x xi hxi hx mode).trans hue,
    (C149.GeneralPhysicalProfileUpper.faithful_profile_limsup tau hTau hNorm
      P.alpha P.beta P.ha hab.le P.c hc P.hc1 kappa Knoise hkappa hKnoise
      sigma0 sigma1 hnoise x xi hxi hx mode).trans hue⟩

/-- With the source's eventual nonnegative input path all four finite limits
actually exist, equal their same fixed-helper native profile, and that limit
is at most the envelope. This is a conclusion, not an assumed limit bridge. -/
theorem four_physical_profiles_limit_bounded_by_envelope
    (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau = 1)
    (hcond : conditionNumber hTau.isHermitian ≤ P.p / P.q)
    (kappa Knoise : ℝ) (hkappa : 0 < kappa) (hKnoise : 0 < Knoise)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise P.c P.alpha P.beta kappa Knoise sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hxnonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ x T)
    (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi≤P.envelope hqp hc hab xi ∧
    ∀ mode : InputMode,
      Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
        atTop (𝓝 (C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi)) ∧
      Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
        atTop (𝓝 (C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi)) := by
  exact ⟨P.profile_le_envelope_of_conditionNumber hqp hc hab tau hTau hNorm hcond xi hxi,
    C149.GeneralPhysicalProfileLimit.four_physical_profiles_tendsto tau hTau hNorm
      P.alpha P.beta P.ha hab.le P.c hc P.hc1 kappa Knoise hkappa hKnoise
      sigma0 sigma1 hnoise x xi hxi hxnonneg hx⟩

/-- The literal source parametrization p=K/(K+1), q=1/(K+1). -/
def fromK (K c alpha beta : ℝ) (hK : 1 < K) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) : C149.GeneralQubitScalar.Params where
  p := K/(K+1)
  q := 1/(K+1)
  c := c
  alpha := alpha
  beta := beta
  hp := div_pos (by linarith) (by linarith)
  hq := div_pos (by norm_num) (by linarith)
  hqp := (div_le_div_iff_of_pos_right (by linarith : 0<K+1)).2 (by linarith)
  hpq := by field_simp
  hc := hc
  hc1 := hc1
  ha := ha
  hab := hab

lemma fromK_q_lt_p (K c alpha beta : ℝ) (hK : 1 < K) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) :
    (fromK K c alpha beta hK hc hc1 ha hab).q<
      (fromK K c alpha beta hK hc hc1 ha hab).p :=
  (div_lt_div_iff_of_pos_right (by linarith : 0<K+1)).2 hK

@[simp] lemma fromK_p_div_q (K c alpha beta : ℝ) (hK : 1 < K) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha ≤ beta) :
    (fromK K c alpha beta hK hc hc1 ha hab).p/
      (fromK K c alpha beta hK hc hc1 ha hab).q=K := by
  dsimp [fromK]
  field_simp

/-- Public K-form of the source all-rank upper, for every fixed finite
faithful trace-one complex helper with ordinary condition number at most K. -/
theorem profile_le_envelope_fromK
    (K c alpha beta : ℝ) (hK : 1 < K) (hc : 0 < c) (hc1 : c < 1)
    (ha : 0 < alpha) (hab : alpha < beta)
    (tau : Matrix H H ℂ) (hTau : tau.PosDef) (hNorm : trace tau = 1)
    (hcond : conditionNumber hTau.isHermitian ≤ K) (xi : ℝ) (hxi : 0 ≤ xi) :
    let Q := fromK K c alpha beta hK hc.le hc1 ha hab.le
    C149.GeneralRateProfile.profile tau c alpha beta xi≤
      Q.envelope (fromK_q_lt_p K c alpha beta hK hc.le hc1 ha hab.le) hc hab xi := by
  dsimp only
  let Q := fromK K c alpha beta hK hc.le hc1 ha hab.le
  have hk : conditionNumber hTau.isHermitian≤Q.p/Q.q := by
    simpa only [Q,fromK_p_div_q] using hcond
  exact Q.profile_le_envelope_of_conditionNumber
    (fromK_q_lt_p K c alpha beta hK hc.le hc1 ha hab.le) hc hab tau hTau hNorm hk xi hxi

end C149.GeneralQubitScalar.Params
