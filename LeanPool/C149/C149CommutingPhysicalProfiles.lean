/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149CommutingProductWitness
public import LeanPool.C149.C149GeneralZeroProfile

/-!
Physical profiles under the four printed pinched-helper commutators, for supported and
faithful inputs.
-/

@[expose] public section


noncomputable section
open Matrix Filter Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.CommutingPhysicalProfiles
open C003B.QuantumEntropy C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE41.FixedOutputUmegaki C149.DRE41.InputUmegaki
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.DRE44.QubitPhysicalProfileLower C149.DRE44.ProductPhysicalLower
open C149.CommutingPhysicalUpper C149.CommutingProductWitness
open C149.GeneralPhysicalProfileUpper
variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty H]

/-- The original coherent physical domain with exactly the printed four
pinched-helper commutators. The Boolean selects supported or faithful inputs. -/
def physicalPairs (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (faithful : Bool) : Set (PSDPair H) :=
  {P | P∈admissiblePairs tau mode x ∧ HelperCommuting tau P.comparison P.reference ∧
    (faithful=true → P.comparison.PosDef ∧ P.reference.PosDef)}

/-- The noisy output values attained by helper-commuting pairs in the chosen input mode and
supported or faithful domain. -/
def physicalValues (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) (faithful : Bool) : Set ℝ :=
  {y | ∃ P∈physicalPairs tau mode x faithful, noisyOutputValue sigma0 sigma1 P=y}

/-- The supremum of noisy output values over the selected helper-commuting physical domain. -/
def physicalProfile (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) (faithful : Bool) : ℝ :=
  sSup (physicalValues sigma0 sigma1 tau mode x faithful)

omit [Nonempty H] in
theorem physicalValues_subset (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (tau : Matrix H H ℂ) (mode : InputMode) (x : ℝ) (faithful : Bool) :
    physicalValues sigma0 sigma1 tau mode x faithful ⊆
      noisyOutputValues sigma0 sigma1 tau mode x := by
  rintro y ⟨P,hP,rfl⟩
  exact ⟨P,hP.1,rfl⟩

/-- Real-time uniform all-pairs upper, derived by selecting hypothetical bad
pairs on a divergent time sequence. No maximizing pair, physical output limit,
or nonemptiness of the physical domain is assumed. -/
theorem physical_uniform_upper
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) (faithful : Bool) :
    ∀ eps : ℝ, 0 < eps → ∀ᶠ T : ℝ in atTop,
      ∀ P ∈ physicalPairs tau mode (x T) faithful,
        noisyOutputValue (sigma0 T) (sigma1 T) P/T ≤ (1-c^2)*min xi beta+eps := by
  classical
  intro eps heps
  by_contra hn
  have hf : ∃ᶠ T : ℝ in atTop,
      ∃ P ∈ physicalPairs tau mode (x T) faithful,
        (1-c^2)*min xi beta+eps < noisyOutputValue (sigma0 T) (sigma1 T) P/T := by
    simpa only [Filter.not_eventually,not_forall,not_imp,not_le,exists_prop] using hn
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n:ℝ) ≤ T ∧
      ∃ P ∈ physicalPairs tau mode (x T) faithful,
        (1-c^2)*min xi beta+eps < noisyOutputValue (sigma0 T) (sigma1 T) P/T :=
    frequently_atTop.mp hf (max 1 (n:ℝ))
  choose time htimege P hP hbad using hex
  have ht : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right 1 (n:ℝ)).trans (htimege n))
      tendsto_natCast_atTop_atTop
  have ht1 (n : ℕ) : 1 ≤ time n := (le_max_left 1 (n:ℝ)).trans (htimege n)
  have hu := physical_moving_profile_upper
    (fun n => (P n).comparison) (fun n => (P n).reference) tau
    (fun n => (P n).comparison_psd) (fun n => (P n).reference_psd)
    (fun n => (hP n).1.1) (fun n => (hP n).1.2.1)
    (fun n => (hP n).2.1) htau htauTrace
    time (x ∘ time) xi hxi ht ht1 (hx.comp ht)
    (Eventually.of_forall (fun n => admissible_support_budget tau mode (x (time n)) (P n) (hP n).1))
    alpha beta ha hab c hc hc1 kappa K hkappa hK
    (sigma0 ∘ time) (sigma1 ∘ time) (ht.eventually hnoise) eps heps
  obtain ⟨n,hn⟩ := hu.exists
  exact (not_lt_of_ge hn) (hbad n)

/-- The uniform physical bound controls the actual restricted suprema,
including empty finite-time domains. -/
theorem physical_profile_upper
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) (faithful : Bool) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      BddAbove (physicalValues (sigma0 T) (sigma1 T) tau mode (x T) faithful) ∧
      physicalProfile (sigma0 T) (sigma1 T) tau mode (x T) faithful/T≤
        (1-c^2)*min xi beta+eps := by
  have hp : 0≤(1-c^2)*min xi beta := mul_nonneg (by nlinarith) (le_min hxi (ha.le.trans hab))
  intro eps heps
  filter_upwards [physical_uniform_upper tau htau htauTrace alpha beta ha hab
    c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx mode faithful eps heps,
    eventually_gt_atTop (0:ℝ)] with T hT htime
  let b := ((1-c^2)*min xi beta+eps)*T
  have hb : 0≤b := mul_nonneg (by linarith) htime.le
  have hbound : ∀ y∈physicalValues (sigma0 T) (sigma1 T) tau mode (x T) faithful,y≤b := by
    rintro y ⟨P,hP,rfl⟩
    exact (div_le_iff₀ htime).mp (hT P hP)
  exact ⟨⟨b,hbound⟩,(div_le_iff₀ htime).mpr
    (sSup_le_nonnegative_upper _ b hb hbound)⟩

/-- One calibrated faithful source product path gives the lower bound in
both supported/faithful restricted domains, with every commutator proved. -/
theorem physical_profile_lower_positive
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 < xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) (mode : InputMode) (faithful : Bool) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      (1-c^2)*min xi beta-eps≤
        physicalProfile (sigma0 T) (sigma1 T) tau mode (x T) faithful/T := by
  obtain ⟨h,hh,hev,hlim⟩ := exists_product_faithful_exact tau htau htauTrace
    c alpha beta xi hc hc1 ha hab hxi sigma0 sigma1 hkappa hK hnoise x hx
  have hb := sourceNoise_outputValues_bddAbove tau htau htauTrace c alpha beta kappa K
    hkappa sigma0 sigma1 hnoise mode x
  intro eps heps
  have hl := (tendsto_order.mp hlim).1
    ((1-c^2)*min xi beta-eps) (sub_lt_self _ heps)
  filter_upwards [hev,hb,hl,eventually_gt_atTop (0:ℝ)] with T hevT hbT hlT htime
  obtain ⟨P,hP,hPA,hPB⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
    tau mode _ _ hevT.2.1 hevT.2.2.1 (x T) hevT.2.2.2.1
  have hpcomm : HelperCommuting tau P.comparison P.reference := by
    rw [hPA,hPB]
    exact (product_path_commuting tau htau xi alpha (h T) T).1
  have hp : P∈physicalPairs tau mode (x T) faithful :=
    ⟨hP.1,hpcomm,fun _ => ⟨hP.2.1,hP.2.2⟩⟩
  have hvalue : noisyOutputValue (sigma0 T) (sigma1 T) P=
      quantumRelEntropy (comparisonOutput tau tau sigma0 sigma1 T)
        (productNoisyReference tau xi alpha sigma0 sigma1 (h T) T) := by
    rw [noisyOutputValue,hPA,hPB]
    rfl
  have hsup := div_le_div_of_nonneg_right
    (le_csSup (hbT.1.mono (physicalValues_subset _ _ _ _ _ faithful))
      (show noisyOutputValue (sigma0 T) (sigma1 T) P∈
        physicalValues (sigma0 T) (sigma1 T) tau mode (x T) faithful from ⟨P,hp,rfl⟩)) htime.le
  rw [hvalue] at hsup
  exact hlT.le.trans hsup

omit [Nonempty H] in
/-- At zero rate no nonemptiness convention is assumed: the real supremum
of the empty set is zero, and every actual noisy output value is nonnegative. -/
theorem physical_profile_nonnegative
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (c alpha beta kappa K : ℝ) (hkappa : 0 < kappa)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (mode : InputMode) (faithful : Bool) :
    ∀ᶠ T : ℝ in atTop, 0≤physicalProfile (sigma0 T) (sigma1 T) tau mode (x T) faithful := by
  classical
  filter_upwards [hnoise,sourceNoise_outputValues_bddAbove tau htau htauTrace c alpha beta
    kappa K hkappa sigma0 sigma1 hnoise mode x] with T hn hb
  let V := physicalValues (sigma0 T) (sigma1 T) tau mode (x T) faithful
  by_cases hne : V.Nonempty
  · obtain ⟨y,P,hP,rfl⟩ := hne
    have hy := C149.GeneralZeroProfile.noisyOutputValue_nonneg tau htau htauTrace
      mode (x T) P hP.1 (sigma0 T) (sigma1 T) hn.2.2.1 hn.2.2.2.1
      (kappa*Real.exp (-T*alpha)) (kappa*Real.exp (-T*beta))
      (mul_pos hkappa (Real.exp_pos _)) (mul_pos hkappa (Real.exp_pos _))
      hn.2.2.2.2.1 hn.2.2.2.2.2.1
    exact hy.trans (le_csSup (hb.1.mono (physicalValues_subset _ _ _ _ _ faithful)) ⟨P,hP,rfl⟩)
  · have hv : V=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    change 0 ≤ sSup V
    simp [hv,Real.sSup_empty]

/-- Literal commuting-helper benchmark for all four actual physical profiles.
Both input modes and both faithfulness choices retain the original full
coherent matrices and ordinary finite supported input divergence. -/
theorem four_physical_profiles_tendsto_product
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha ≤ beta)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (kappa K : ℝ) (hkappa : 0 < kappa) (hK : 0 < K)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : SourceNoise c alpha beta kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (xi : ℝ) (hxi : 0 ≤ xi)
    (hx : Tendsto (fun T => x T / T) atTop (𝓝 xi)) :
    ∀ (mode : InputMode) (faithful : Bool),
      Tendsto (fun T => physicalProfile (sigma0 T) (sigma1 T) tau mode (x T) faithful/T)
        atTop (𝓝 ((1-c^2)*min xi beta)) := by
  intro mode faithful
  have hu := physical_profile_upper tau htau htauTrace alpha beta ha hab
    c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxi hx mode faithful
  apply tendsto_order.2
  constructor
  · intro l hl
    by_cases hz : xi=0
    · subst xi
      have hzero : (1-c^2)*min 0 beta=0 := by rw [min_eq_left (ha.le.trans hab)]; ring
      rw [hzero] at hl
      filter_upwards [physical_profile_nonnegative tau htau htauTrace c alpha beta kappa K
        hkappa sigma0 sigma1 hnoise x mode faithful,eventually_gt_atTop (0:ℝ)] with T hn hT
      exact hl.trans_le (div_nonneg hn hT.le)
    · have hxipos : 0<xi := lt_of_le_of_ne hxi (Ne.symm hz)
      filter_upwards [physical_profile_lower_positive tau htau htauTrace alpha beta ha hab
        c hc hc1 kappa K hkappa hK sigma0 sigma1 hnoise x xi hxipos hx mode faithful
        (((1-c^2)*min xi beta-l)/2) (by linarith)] with T hT
      linarith
  · intro u hu'
    filter_upwards [hu ((u-(1-c^2)*min xi beta)/2) (by linarith)] with T hT
    linarith [hT.2]

end C149.CommutingPhysicalProfiles
