/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitPhysicalProfileLower

/-! Faithful-only physical profile domain for the same full coherent pair,
helper, exact/budget extended input cost and noisy channel as the supported
profile. Faithfulness is the sole additional restriction. This module gives
finite-time insertion and subset bounds, noise-derived boundedness, and
conditional limit-transfer interfaces; it assumes no final physical equality. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.DRE44.FaithfulProfileDomain
open C149.DRE44.PhysicalProfileSupremum
open C149.DRE44.QubitPhysicalProfileLower
open C149.DRE41.FixedOutputUmegaki C149.DRE41.PhysicalWitness
open C003B.QuantumEntropy
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Both full coherent matrices are strictly positive, with exactly the
same common-helper and ordinary extended input-cost constraint as before. -/
def faithfulAdmissiblePairs (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) :
    Set (PSDPair H) :=
  {P | P ∈ admissiblePairs tau mode x ∧ P.comparison.PosDef ∧ P.reference.PosDef}

/-- Actual output values from faithful physical inputs; the output function
is unchanged and no commutation, pinching or block restriction is imposed. -/
def faithfulNoisyOutputValues (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : Set ℝ :=
  {y | ∃ P ∈ faithfulAdmissiblePairs tau mode x,
    noisyOutputValue sigma0 sigma1 P = y}

/-- Finite-time supremum over the faithful physical domain. -/
def faithfulNoisyProfile (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : ℝ :=
  sSup (faithfulNoisyOutputValues sigma0 sigma1 tau mode x)

lemma faithfulAdmissiblePairs_subset (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) :
    faithfulAdmissiblePairs tau mode x ⊆ admissiblePairs tau mode x := by
  intro P hP
  exact hP.1

lemma faithfulNoisyOutputValues_subset (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) :
    faithfulNoisyOutputValues sigma0 sigma1 tau mode x ⊆
      noisyOutputValues sigma0 sigma1 tau mode x := by
  rintro y ⟨P,hP,rfl⟩
  exact ⟨P,hP.1,rfl⟩

lemma faithfulNoisyOutputValues_nonempty_iff
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) :
    (faithfulNoisyOutputValues sigma0 sigma1 tau mode x).Nonempty ↔
      (faithfulAdmissiblePairs tau mode x).Nonempty := by
  constructor
  · rintro ⟨y,P,hP,_⟩
    exact ⟨P,hP⟩
  · rintro ⟨P,hP⟩
    exact ⟨_,P,hP,rfl⟩

lemma faithfulNoisyOutputValues_bddAbove_of_supported
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (hb : BddAbove (noisyOutputValues sigma0 sigma1 tau mode x)) :
    BddAbove (faithfulNoisyOutputValues sigma0 sigma1 tau mode x) :=
  hb.mono (faithfulNoisyOutputValues_subset sigma0 sigma1 tau mode x)

/-- The faithful profile is at most the supported profile whenever its domain
is nonempty and the larger actual output set has an upper bound. -/
theorem faithfulProfile_le_supported
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (hne : (faithfulAdmissiblePairs tau mode x).Nonempty)
    (hb : BddAbove (noisyOutputValues sigma0 sigma1 tau mode x)) :
    faithfulNoisyProfile sigma0 sigma1 tau mode x ≤
      noisyProfile sigma0 sigma1 tau mode x := by
  exact csSup_le_csSup hb
    ((faithfulNoisyOutputValues_nonempty_iff sigma0 sigma1 tau mode x).mpr hne)
    (faithfulNoisyOutputValues_subset sigma0 sigma1 tau mode x)

/-- Any actual faithful admissible input inserts its unchanged channel output
into the faithful supremum. No maximizing input or density theorem is used. -/
theorem faithfulWitness_le_profile
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (P : PSDPair H) (hP : P ∈ faithfulAdmissiblePairs tau mode x)
    (hb : BddAbove (faithfulNoisyOutputValues sigma0 sigma1 tau mode x)) :
    noisyOutputValue sigma0 sigma1 P ≤ faithfulNoisyProfile sigma0 sigma1 tau mode x :=
  le_csSup hb ⟨P,hP,rfl⟩

/-- A convenient witness-to-profile sandwich using one upper bound for the
larger supported set; its lower insertion also certifies nonemptiness. -/
theorem faithfulWitness_profile_sandwich
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (P : PSDPair H) (hP : P ∈ faithfulAdmissiblePairs tau mode x)
    (hb : BddAbove (noisyOutputValues sigma0 sigma1 tau mode x)) :
    noisyOutputValue sigma0 sigma1 P ≤ faithfulNoisyProfile sigma0 sigma1 tau mode x ∧
      faithfulNoisyProfile sigma0 sigma1 tau mode x ≤ noisyProfile sigma0 sigma1 tau mode x :=
  ⟨faithfulWitness_le_profile sigma0 sigma1 tau mode x P hP
      (faithfulNoisyOutputValues_bddAbove_of_supported sigma0 sigma1 tau mode x hb),
    faithfulProfile_le_supported sigma0 sigma1 tau mode x ⟨P,hP⟩ hb⟩

/-- Sum-index faithful physical witnesses retain both strict positive
definiteness conditions after the literal coordinate permutation. -/
theorem faithful_exact_admissible
    (tau : Matrix H H ℂ) (mode : InputMode)
    (A B : Matrix (H ⊕ H) (H ⊕ H) ℂ)
    (hA : FaithfulWithMarginal A tau) (hB : FaithfulWithMarginal B tau)
    (x : ℝ) (hx : quantumRelEntropy A B = x) :
    ∃ P : PSDPair H, P ∈ faithfulAdmissiblePairs tau mode x ∧
      P.comparison=toProfileMatrix A ∧ P.reference=toProfileMatrix B := by
  obtain ⟨P,hP,hPA,hPB⟩ :=
    QubitPhysicalProfileLower.faithful_exact_admissible tau mode A B hA hB x hx
  refine ⟨P,⟨hP,?_,?_⟩,hPA,hPB⟩
  · rw [hPA]
    exact toProfileMatrix_posDef hA.1
  · rw [hPB]
    exact toProfileMatrix_posDef hB.1

/-- Every faithful output set has a finite source-noise bound inherited from
the bound proved for arbitrary coherent supported inputs. -/
theorem faithfulNoisyOutputValues_bddAbove
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ)
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (hs0 : sigma0.PosSemidef) (hs1 : sigma1.PosSemidef)
    (ht0 : trace sigma0 = 1) (ht1 : trace sigma1 = 1)
    (delta0 delta1 : ℝ) (hd0 : 0 < delta0) (hd1 : 0 < delta1)
    (hf0 : delta0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma0)
    (hf1 : delta1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ sigma1) :
    BddAbove (faithfulNoisyOutputValues sigma0 sigma1 tau mode x) :=
  faithfulNoisyOutputValues_bddAbove_of_supported sigma0 sigma1 tau mode x
    (noisyOutputValues_bddAbove tau htau htauTrace mode x sigma0 sigma1
      hs0 hs1 ht0 ht1 delta0 delta1 hd0 hd1 hf0 hf1)

/-- On the source-noise tail, both output sets are genuinely bounded for
arbitrary requested input values; no asymptotic profile bound is assumed. -/
theorem sourceNoise_outputValues_bddAbove
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta kappa K : ℝ) (hkappa : 0 < kappa)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (mode : InputMode) (x : ℝ → ℝ) :
    ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)) ∧
      BddAbove (faithfulNoisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)) := by
  filter_upwards [hnoise] with T hn
  have hb := noisyOutputValues_bddAbove tau htau htauTrace mode (x T)
    (sigma0 T) (sigma1 T) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
    (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
    hn.2.2.2.2.1 hn.2.2.2.2.2.1
  exact ⟨hb,faithfulNoisyOutputValues_bddAbove_of_supported _ _ _ _ _ hb⟩

/-- Finite-time normalized sandwich. Positivity of the common time is
explicit; witness and supported upper statements retain the same helper,
noise matrices, input mode and requested finite input. -/
theorem faithfulWitness_normalized_sandwich
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x T : ℝ) (hT : 0 < T)
    (P : PSDPair H) (hP : P ∈ faithfulAdmissiblePairs tau mode x)
    (hb : BddAbove (noisyOutputValues sigma0 sigma1 tau mode x)) :
    noisyOutputValue sigma0 sigma1 P/T ≤ faithfulNoisyProfile sigma0 sigma1 tau mode x/T ∧
      faithfulNoisyProfile sigma0 sigma1 tau mode x / T ≤
        noisyProfile sigma0 sigma1 tau mode x / T := by
  obtain ⟨hl,hu⟩ := faithfulWitness_profile_sandwich sigma0 sigma1 tau mode x P hP hb
  exact ⟨div_le_div_of_nonneg_right hl hT.le,div_le_div_of_nonneg_right hu hT.le⟩

/-- A convergent actual faithful witness and convergent supported upper
profile transfer their common real limit to the faithful profile. The premise
on the witness is its actual output, rather than a desired profile limit. -/
theorem faithfulProfile_tendsto_of_witness_and_supported
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ → ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (P : ℝ → PSDPair H)
    (hP : ∀ᶠ T : ℝ in atTop, P T ∈ faithfulAdmissiblePairs tau mode (x T))
    (hb : ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)))
    (L : ℝ)
    (hl : Tendsto (fun T => noisyOutputValue (sigma0 T) (sigma1 T) (P T) / T) atTop (𝓝 L))
    (hu : Tendsto (fun T => noisyProfile (sigma0 T) (sigma1 T) tau mode (x T) / T)
      atTop (𝓝 L)) :
    Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
      atTop (𝓝 L) := by
  have hs : ∀ᶠ T : ℝ in atTop,
      noisyOutputValue (sigma0 T) (sigma1 T) (P T)/T ≤
        faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T ∧
      faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T ≤
        noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T := by
    filter_upwards [hP,hb,eventually_gt_atTop (0:ℝ)] with T hPT hbT hT
    exact faithfulWitness_normalized_sandwich _ _ _ _ _ _ hT _ hPT hbT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hs.mono (fun _ h => h.1)) (hs.mono (fun _ h => h.2))

/-- Positive epsilon lower bounds supplied by actual faithful witnesses pass
to the faithful profile, using genuine boundedness of the supported outputs. -/
theorem faithfulProfile_eventual_eps_lower_of_witnesses
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ → ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hb : ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)))
    (L : ℝ)
    (hl : ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      ∃ P ∈ faithfulAdmissiblePairs tau mode (x T),
        L-eps≤noisyOutputValue (sigma0 T) (sigma1 T) P/T) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      L-eps≤faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T := by
  intro eps heps
  filter_upwards [hl eps heps,hb,eventually_gt_atTop (0:ℝ)] with T hlow hbound hT
  obtain ⟨P,hP,hPL⟩ := hlow
  exact hPL.trans (faithfulWitness_normalized_sandwich _ _ _ _ _ _ hT P hP hbound).1

/-- The corresponding extended-real lower interface requires no separate
boundedness of the normalized profile and no exact maximizing pair. -/
theorem faithfulProfile_liminf_of_witnesses
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ → ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hb : ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)))
    (L : ℝ)
    (hl : ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      ∃ P ∈ faithfulAdmissiblePairs tau mode (x T),
        L-eps≤noisyOutputValue (sigma0 T) (sigma1 T) P/T) :
    (L:EReal)≤Filter.liminf
      (fun T => (faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop :=
  ereal_le_liminf_of_eventual_eps_lower _ L
    (faithfulProfile_eventual_eps_lower_of_witnesses tau mode x sigma0 sigma1 hb L hl)

/-- The faithful normalized limsup is bounded by the supported normalized
limsup. Complete extended reals avoid imposing extra normalized boundedness. -/
theorem faithfulProfile_limsup_le_supported
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ → ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hne : ∀ᶠ T : ℝ in atTop, (faithfulAdmissiblePairs tau mode (x T)).Nonempty)
    (hb : ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T))) :
    Filter.limsup
      (fun T => (faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop ≤
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop := by
  have hle : ∀ᶠ T : ℝ in atTop,
      (faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal) ≤
      (noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal) := by
    filter_upwards [hne,hb,eventually_gt_atTop (0:ℝ)] with T hn hbT hT
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (faithfulProfile_le_supported _ _ _ _ _ hn hbT) hT.le)
  exact limsup_le_limsup hle

/-- Actual faithful epsilon witnesses and an independently proved supported
limsup at the same finite value determine the faithful real profile limit.
The eventual nonempty domain is derived from the witnesses themselves. -/
theorem faithfulProfile_tendsto_of_witnesses_and_supported_limsup
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ → ℝ)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hb : ∀ᶠ T : ℝ in atTop,
      BddAbove (noisyOutputValues (sigma0 T) (sigma1 T) tau mode (x T)))
    (L : ℝ)
    (hl : ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      ∃ P ∈ faithfulAdmissiblePairs tau mode (x T),
        L-eps≤noisyOutputValue (sigma0 T) (sigma1 T) P/T)
    (hu : Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T:EReal)) atTop ≤
      (L:EReal)) :
    Tendsto (fun T => faithfulNoisyProfile (sigma0 T) (sigma1 T) tau mode (x T)/T)
      atTop (𝓝 L) := by
  have hne : ∀ᶠ T : ℝ in atTop, (faithfulAdmissiblePairs tau mode (x T)).Nonempty := by
    filter_upwards [hl 1 (by norm_num)] with T hT
    obtain ⟨P,hP,_⟩ := hT
    exact ⟨P,hP⟩
  have hlo := faithfulProfile_liminf_of_witnesses tau mode x sigma0 sigma1 hb L hl
  have hup := (faithfulProfile_limsup_le_supported tau mode x sigma0 sigma1 hne hb).trans hu
  exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hlo hup)

end C149.DRE44.FaithfulProfileDomain
