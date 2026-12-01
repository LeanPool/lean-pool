/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149MovingAllPairsRankUpper
public import Mathlib.Data.EReal.Basic

/-! C149/C003-B DRE41 §2.3 and DRE44 §3: finite-time profile supremum.
The profile domain consists of all full coherent PSD physical input pairs with
one fixed helper. The ordinary extended input divergence is +infinity exactly
when reference kernel support fails; a finite exact/budget constraint excludes
those pairs. Domain nonemptiness is explicit. The universal moving-sequence
upper theorem yields eventual uniform output bounds, genuine bounded suprema,
and approximate maximizers, without profile continuity or optimizer existence.
This proves only the repeated-helper upper support bound, not an equality,
scalar H/contact identity, rank-class curve, lower bound, or minimax exchange. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE44.PhysicalProfileSupremum
open C003B.QuantumEntropy C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE44.MovingAllPairsRankUpper C149.ScalarSupportMax
open C149.TwoEigenvalueGeometricWrapper C149.DRE41.FixedOutputUmegaki

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Both matrices are arbitrary full coherent PSD physical inputs. -/
structure PSDPair (H : Type*) [Fintype H] [DecidableEq H] where
  /-- The full coherent comparison matrix on the joint label and helper space. -/
  comparison : Matrix (Fin 2 × H) (Fin 2 × H) ℂ
  /-- The full coherent reference matrix on the joint label and helper space. -/
  reference : Matrix (Fin 2 × H) (Fin 2 × H) ℂ
  comparison_psd : comparison.PosSemidef
  reference_psd : reference.PosSemidef

/-- Ordinary extended Umegaki input cost on the PSD domain. The CFC-log real
formula is used only on kernel-supported pairs; all other pairs cost +infinity. -/
def extendedInputCost (P : PSDPair H) : EReal := by
  classical
  exact if KernelSupported P.comparison P.reference P.reference_psd then
    (quantumRelEntropy P.comparison P.reference : EReal) else ⊤

lemma extendedInputCost_unsupported (P : PSDPair H)
    (h : ¬ KernelSupported P.comparison P.reference P.reference_psd) :
    extendedInputCost P = ⊤ := by
  classical
  simp [extendedInputCost,h]

lemma extendedInputCost_le_finite_iff (P : PSDPair H) (x : ℝ) :
    extendedInputCost P ≤ (x : EReal) ↔
      KernelSupported P.comparison P.reference P.reference_psd ∧
      quantumRelEntropy P.comparison P.reference ≤ x := by
  classical
  by_cases h : KernelSupported P.comparison P.reference P.reference_psd
  · simp [extendedInputCost,h]
  · simp [extendedInputCost,h]

lemma extendedInputCost_eq_finite_iff (P : PSDPair H) (x : ℝ) :
    extendedInputCost P = (x : EReal) ↔
      KernelSupported P.comparison P.reference P.reference_psd ∧
      quantumRelEntropy P.comparison P.reference = x := by
  classical
  by_cases h : KernelSupported P.comparison P.reference P.reference_psd
  · simp [extendedInputCost,h]
  · simp [extendedInputCost,h]

/-- Source exact-input and input-budget domains are kept distinct. -/
inductive InputMode | exact | budget

/-- No label pinching, faithfulness, commutation, or block-diagonal restriction
is imposed on the inputs. Normalization is already implied by the trace-one
common helper in the physical theorem. -/
def admissiblePairs (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : Set (PSDPair H) :=
  {P | helperMarginal P.comparison = τ ∧ helperMarginal P.reference = τ ∧
    match mode with
    | .exact => extendedInputCost P = (x : EReal)
    | .budget => extendedInputCost P ≤ (x : EReal)}

lemma admissible_support_budget (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ)
    (P : PSDPair H) (hP : P ∈ admissiblePairs τ mode x) :
    KernelSupported P.comparison P.reference P.reference_psd ∧
      quantumRelEntropy P.comparison P.reference ≤ x := by
  apply (extendedInputCost_le_finite_iff P x).mp
  cases mode with
  | exact => exact hP.2.2.le
  | budget => exact hP.2.2

/-- Exact helper marginals with trace one force both full coherent inputs
also to have trace one; it is unnecessary to impose this twice on the domain. -/
lemma admissible_inputs_trace_one (τ : Matrix H H ℂ) (hτ : trace τ = 1)
    (mode : InputMode) (x : ℝ) (P : PSDPair H)
    (hP : P ∈ admissiblePairs τ mode x) :
    trace P.comparison = 1 ∧ trace P.reference = 1 := by
  have htrace (R : Matrix (Fin 2 × H) (Fin 2 × H) ℂ) :
      trace (helperMarginal R) = trace R := by
    simp only [C003B.TracialBinaryCQ.helperMarginal,trace,diag,Fintype.sum_prod_type]
    exact Finset.sum_comm
  exact ⟨(htrace P.comparison).symm.trans ((congrArg trace hP.1).trans hτ),
    (htrace P.reference).symm.trans ((congrArg trace hP.2.1).trans hτ)⟩

/-- Under positive noise floors the actual noisy outputs of every domain
pair are faithful trace-one matrices. Thus the profile's real CFC-log output
formula is ordinary finite Umegaki divergence on the entire valid noise tail. -/
lemma admissible_noisy_outputs_faithful
    (τ : Matrix H H ℂ) (hτ : τ.PosDef) (hτtrace : trace τ = 1)
    (mode : InputMode) (x : ℝ) (P : PSDPair H)
    (hP : P ∈ admissiblePairs τ mode x)
    (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (ht₀ : trace σ₀ = 1) (ht₁ : trace σ₁ = 1)
    (δ₀ δ₁ : ℝ) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hf₀ : δ₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀)
    (hf₁ : δ₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁) :
    (preparedOutput σ₀ σ₁ (physicalLabelBlock P.comparison 0)
      (physicalLabelBlock P.comparison 1)).PosDef ∧
    trace (preparedOutput σ₀ σ₁ (physicalLabelBlock P.comparison 0)
      (physicalLabelBlock P.comparison 1)) = 1 ∧
    (preparedOutput σ₀ σ₁ (physicalLabelBlock P.reference 0)
      (physicalLabelBlock P.reference 1)).PosDef ∧
    trace (preparedOutput σ₀ σ₁ (physicalLabelBlock P.reference 0)
      (physicalLabelBlock P.reference 1)) = 1 := by
  have hRsum := (physicalLabelBlock_sum P.comparison).trans hP.1
  have hSsum := (physicalLabelBlock_sum P.reference).trans hP.2.1
  refine ⟨preparedOutput_posDef hτ (P.comparison_psd.submatrix _)
    (P.comparison_psd.submatrix _) hRsum hδ₀ hδ₁ hf₀ hf₁,?_,
    preparedOutput_posDef hτ (P.reference_psd.submatrix _)
      (P.reference_psd.submatrix _) hSsum hδ₀ hδ₁ hf₀ hf₁,?_⟩
  · rw [preparedOutput_trace _ _ _ _ ht₀ ht₁,hRsum,hτtrace]
  · rw [preparedOutput_trace _ _ _ _ ht₀ ht₁,hSsum,hτtrace]

/-- The actual noisy channel's output Umegaki value. Native noise floors make
both physical outputs faithful eventually, including singular input references. -/
def noisyOutputValue (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (P : PSDPair H) : ℝ :=
  quantumRelEntropy
    (preparedOutput σ₀ σ₁ (physicalLabelBlock P.comparison 0)
      (physicalLabelBlock P.comparison 1))
    (preparedOutput σ₀ σ₁ (physicalLabelBlock P.reference 0)
      (physicalLabelBlock P.reference 1))

/-- Actual finite-time unnormalized output values over the complete supported
exact/budget physical pair domain. -/
def noisyOutputValues (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : Set ℝ :=
  {y | ∃ P ∈ admissiblePairs τ mode x, noisyOutputValue σ₀ σ₁ P = y}

/-- The finite-time supremum, not an abstract limiting compact optimization.
The theorem below proves nonemptiness and boundedness on its relevant tail. -/
def noisyProfile (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (τ : Matrix H H ℂ) (mode : InputMode) (x : ℝ) : ℝ :=
  sSup (noisyOutputValues σ₀ σ₁ τ mode x)

/-- A genuine approximate maximizer is derived from the nonempty bounded
physical output set. No exact maximizing pair is assumed. -/
theorem noisyProfile_approximate_maximizer
    (σ₀ σ₁ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Matrix H H ℂ)
    (mode : InputMode) (x : ℝ) (hne : (admissiblePairs τ mode x).Nonempty)
    (hb : BddAbove (noisyOutputValues σ₀ σ₁ τ mode x))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P ∈ admissiblePairs τ mode x,
      noisyProfile σ₀ σ₁ τ mode x - δ < noisyOutputValue σ₀ σ₁ P ∧
      noisyOutputValue σ₀ σ₁ P ≤ noisyProfile σ₀ σ₁ τ mode x := by
  have hne' : (noisyOutputValues σ₀ σ₁ τ mode x).Nonempty := by
    obtain ⟨P,hP⟩ := hne
    exact ⟨_,P,hP,rfl⟩
  obtain ⟨y,hy,hlt⟩ := exists_lt_of_lt_csSup hne'
    (show noisyProfile σ₀ σ₁ τ mode x - δ <
      sSup (noisyOutputValues σ₀ σ₁ τ mode x) by dsimp [noisyProfile]; linarith)
  obtain ⟨P,hP,rfl⟩ := hy
  exact ⟨P,hP,hlt,le_csSup hb ⟨P,hP,rfl⟩⟩

/-- If every selection from nonempty varying domains has the asymptotic upper
bound, then the whole domain has it uniformly eventually. Bad-pair choices
suffice; boundedness, continuity and approximate maximizers are not premises. -/
theorem eventual_uniform_upper_of_all_selections
    {A : Type*} (D : ℕ → Set A) (f : ℕ → A → ℝ) (B : ℝ)
    (hne : ∀ k, (D k).Nonempty)
    (h : ∀ a : ℕ → A, (∀ k, a k ∈ D k) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k (a k) ≤ B+ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∀ a ∈ D k, f k a ≤ B+ε := by
  classical
  intro ε hε
  let bad (k : ℕ) := ∃ a ∈ D k, B+ε < f k a
  let a (k : ℕ) : A := if hk : bad k then hk.choose else (hne k).choose
  have ha (k : ℕ) : a k ∈ D k := by
    dsimp only [a]
    split_ifs with hk
    · exact hk.choose_spec.1
    · exact (hne k).choose_spec
  have hbad (k : ℕ) (hk : bad k) : B+ε < f k (a k) := by
    simpa only [a,dite_eq_left hk] using hk.choose_spec.2
  have hbound := h a ha ε hε
  filter_upwards [hbound] with k hk a' ha'
  by_contra hn
  have hb : bad k := ⟨a',ha',lt_of_not_ge hn⟩
  exact (not_lt_of_ge hk) (hbad k hb)

/-- Source finite-time exact/budget profile upper support for the fixed
repeated helper. Every positive tolerance eventually bounds the actual physical
supremum/time; the same tail has nonempty bounded output domains and arbitrary
approximate maximizers. No profile continuity, equality or input/output limit
for selected pairs is assumed. -/
theorem physical_profile_supremum_rank_upper
    (N : ℕ) (hN : 0 < N) (p q : ℝ)
    (hq : 0 < q) (hqp : q < p) (hpq1 : p + q = 1)
    (mode : InputMode) (time budget : ℕ → ℝ) (ξ : ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 ξ))
    (hdom : ∀ k, (admissiblePairs (repeatedHelper N p q) mode (budget k)).Nonempty)
    (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ * Real.exp (-time k * α)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ * Real.exp (-time k * β)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k - purePreparation (canonicalQubitFrame c) 0‖ ≤ K * Real.exp (-time k * α) ∧
      ‖σ₁ k - purePreparation (canonicalQubitFrame c) 1‖ ≤ K * Real.exp (-time k * β))
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hmargin : lambda ≤ 1 - c ^ 2 - C149.DRE43TraceScalar.chi (p / q) *
      ((1 - c ^ 2) / (1 - c ^ 2 * ((p - q) / (p + q)) ^ 2) - (1 - c ^ 2))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (noisyOutputValues (σ₀ k) (σ₁ k) (repeatedHelper N p q) mode (budget k)).Nonempty ∧
      BddAbove (noisyOutputValues (σ₀ k) (σ₁ k)
        (repeatedHelper N p q) mode (budget k)) ∧
      noisyProfile (σ₀ k) (σ₁ k) (repeatedHelper N p q) mode (budget k) / time k ≤
        lambda*ξ + allRankSupport N α β (1-c^2-lambda)
          (supportMax p q c α β lambda (hq.trans hqp) hq hpq1 hc.le hc1) + ε := by
  classical
  let D (k : ℕ) := admissiblePairs (repeatedHelper N p q) mode (budget k)
  let f (k : ℕ) (P : PSDPair (Fin N ⊕ Fin N)) :=
    noisyOutputValue (σ₀ k) (σ₁ k) P / time k
  let B := lambda*ξ + allRankSupport N α β (1-c^2-lambda)
    (supportMax p q c α β lambda (hq.trans hqp) hq hpq1 hc.le hc1)
  have hselected (P : ℕ → PSDPair (Fin N ⊕ Fin N)) (hP : ∀ k, P k ∈ D k) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k (P k) ≤ B+ε := by
    exact physical_moving_all_pairs_rank_upper N hN p q hq hqp hpq1
      (fun k => (P k).comparison) (fun k => (P k).reference)
      (fun k => (P k).comparison_psd) (fun k => (P k).reference_psd)
      (fun k => (hP k).1) (fun k => (hP k).2.1)
      time budget ξ htime htime1 hbudgetlim
      (Eventually.of_forall (fun k =>
        admissible_support_budget _ mode (budget k) (P k) (hP k)))
      α β hα hαβ c hc hc1 κ K hκ hK σ₀ σ₁ hnoise lambda hlambda hmargin
  have hu := eventual_uniform_upper_of_all_selections D f B hdom hselected
  intro ε hε
  filter_upwards [hu ε hε] with k hk
  have ht : 0 < time k := by linarith [htime1 k]
  have hne : (noisyOutputValues (σ₀ k) (σ₁ k)
      (repeatedHelper N p q) mode (budget k)).Nonempty := by
    obtain ⟨P,hP⟩ := hdom k
    exact ⟨_,P,hP,rfl⟩
  have hbound : ∀ y ∈ noisyOutputValues (σ₀ k) (σ₁ k)
      (repeatedHelper N p q) mode (budget k), y ≤ (B+ε)*time k := by
    intro y hy
    obtain ⟨P,hP,rfl⟩ := hy
    exact (div_le_iff₀ ht).mp (hk P hP)
  refine ⟨hne,⟨(B+ε)*time k,hbound⟩,?_⟩
  apply (div_le_iff₀ ht).mpr
  exact csSup_le hne hbound

end C149.DRE44.PhysicalProfileSupremum
