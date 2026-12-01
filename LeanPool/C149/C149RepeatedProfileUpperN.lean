/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitRankUpper

/-! General repeated-helper moving/profile upper interface. A scalar bound for
one retained rank's whole admissible support family is supplied internally;
this is not an unconditional allocation theorem. Public concrete applications
must discharge the scalar premise for literal H and the finite candidate max.
Arbitrary coherent supported physical pairs and the same source noise are retained. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
namespace C149.RepeatedProfileUpperN
open C003B.QuantumEntropy C003B.PositiveTrace C003B.TracialBinaryCQ
open C149.PhysicalHS C149.DRE41.NoisyOutputOrder C149.DRE41.PhysicalWitness
open C149.DRE43ThresholdSupport C149.TwoEigenvalueGeometricWrapper
open C149.ScalarSupportMax C149DRE43RankCount C149.DRE43Completion
open C149.DRE44.MovingRankRetainingUpper
open C149DRE43AnchorScalar C149.DRE44.PhysicalProfileSupremum
open C149.QubitRankUpper (sourceMargin S)

private theorem eventual_upper_of_subsequence_limits (f : ℕ → ℝ) (B : ℝ)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ) (y : ℝ), StrictMono φ ∧ y ≤ B ∧
        Tendsto (fun k => f (ψ (φ k))) atTop (𝓝 y)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k ≤ B+ε := by
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ k : ℕ in atTop, B+ε < f k := by
    simpa only [Filter.not_eventually,not_le] using hn
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨φ,y,hφ,hy,hlim⟩ := h ψ hψ
  have hlo : B+ε ≤ y :=
    ge_of_tendsto hlim (Eventually.of_forall (fun k => (hbad (φ k)).le))
  linarith

/-- Actual arbitrary full coherent supported moving pairs, fixed repeated helper
and source noise: normalized noisy Umegaki is eventually ≤V+epsilon at input
budget/time→xi, under the separately stated scalar support and product bounds. No output limit,
generator, rank or H value is a premise. -/
theorem physical_moving_upper
    (N : ℕ) (hN : 0 < N) (xi V : ℝ)
    (hproduct : (3 / 4 : ℝ) * min xi 2 ≤ V)
    (hscalar : ∀ j : ℕ, 1≤j → j≤2*N → ∀ Y : ℝ,
      (∀ l : ℝ, 0≤l → l ≤ sourceMargin →
        Y≤l*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-l) (S l)) → Y≤V)
    (R S : ℕ → Matrix (Fin 2 × (Fin N ⊕ Fin N)) (Fin 2 × (Fin N ⊕ Fin N)) ℂ)
    (hR : ∀ k, (R k).PosSemidef) (hS : ∀ k, (S k).PosSemidef)
    (hRτ : ∀ k, helperMarginal (R k) = repeatedHelper N (4/5) (1/5))
    (hSτ : ∀ k, helperMarginal (S k) = repeatedHelper N (4/5) (1/5))
    (time budget : ℕ → ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 xi))
    (hinput : ∀ᶠ k : ℕ in atTop,
      C003B.SupportedRegularization.KernelSupported (R k) (S k) (hS k) ∧
      quantumRelEntropy (R k) (S k) ≤ budget k)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ*Real.exp (-time k*1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ*Real.exp (-time k*2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k-purePreparation (canonicalQubitFrame (1/2)) 0‖ ≤ K*Real.exp (-time k*1) ∧
      ‖σ₁ k-purePreparation (canonicalQubitFrame (1/2)) 1‖ ≤ K*Real.exp (-time k*2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      quantumRelEntropy
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (R k) 0) (physicalLabelBlock (R k) 1))
        (preparedOutput (σ₀ k) (σ₁ k)
          (physicalLabelBlock (S k) 0) (physicalLabelBlock (S k) 1)) / time k ≤
        V+ε := by
  apply eventual_upper_of_subsequence_limits
  intro ψ hψ
  obtain ⟨φ,C₀,G₀,G₁,F₀,F₁,gamma₀,gamma₁,hφ,hC,hCnonneg,hCcap,hG₀,hG₁,
    hG₀nonneg,hG₀cap,hG₁nonneg,hG₁cap,hcompat,hspec₀,hspec₁,hγ₀,hγ₁,hX,hfaith,hout,
    hj,hextracted,hzero⟩ :=
    physical_moving_rank_retaining_upper N hN (4/5) (1/5)
      (by norm_num) (by norm_num) (by norm_num)
      (R ∘ ψ) (S ∘ ψ) (fun k => hR (ψ k)) (fun k => hS (ψ k))
      (fun k => hRτ (ψ k)) (fun k => hSτ (ψ k))
      (time ∘ ψ) (budget ∘ ψ) xi (htime.comp hψ.tendsto_atTop) (fun k => htime1 (ψ k))
      (hbudgetlim.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hinput)
      1 2 (by norm_num) (by norm_num) (1/2) (by norm_num) (by norm_num)
      κ K hκ hK (σ₀ ∘ ψ) (σ₁ ∘ ψ) (hψ.tendsto_atTop.eventually hnoise)
  refine ⟨φ,physicalRateOutput C₀ (repeatedHelper N (4/5) (1/5)-C₀)
    (1/2) 2 F₀ F₁ gamma₀ gamma₁,hφ,?_,?_⟩
  · by_cases hz : G₁.rank=0
    · have hz' := (hzero hz).2.2
      norm_num at hz'
      exact hz'.trans hproduct
    · apply hscalar G₁.rank (by omega) hj
      intro l hl hm
      have hh := hextracted l hl hm
      norm_num at hh
      exact hh
  · simpa only [Function.comp_apply] using hout

/-- The actual finite-time exact/budget supremum over the complete supported
full coherent pair domain has scalar-certified upper V. Nonemptiness is explicit as in
NEW27; boundedness and the uniform upper are derived from all-pairs selection.
The rank split occurs on each selected physical extraction before any supremum. -/
theorem physical_profile_upper
    (N : ℕ) (hN : 0 < N) (xi V : ℝ)
    (hproduct : (3 / 4 : ℝ) * min xi 2 ≤ V)
    (hscalar : ∀ j : ℕ, 1≤j → j≤2*N → ∀ Y : ℝ,
      (∀ l : ℝ, 0≤l → l ≤ sourceMargin →
        Y≤l*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-l) (S l)) → Y≤V)
    (mode : InputMode) (time budget : ℕ → ℝ)
    (htime : Tendsto time atTop atTop) (htime1 : ∀ k, 1 ≤ time k)
    (hbudgetlim : Tendsto (fun k => budget k / time k) atTop (𝓝 xi))
    (hdom : ∀ k, (admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (budget k)).Nonempty)
    (κ K : ℝ) (hκ : 0 < κ) (hK : 0 < K)
    (σ₀ σ₁ : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hnoise : ∀ᶠ k : ℕ in atTop,
      (σ₀ k).PosSemidef ∧ (σ₁ k).PosSemidef ∧
      Matrix.trace (σ₀ k) = 1 ∧ Matrix.trace (σ₁ k) = 1 ∧
      (κ*Real.exp (-time k*1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₀ k ∧
      (κ*Real.exp (-time k*2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ σ₁ k ∧
      ‖σ₀ k-purePreparation (canonicalQubitFrame (1/2)) 0‖ ≤ K*Real.exp (-time k*1) ∧
      ‖σ₁ k-purePreparation (canonicalQubitFrame (1/2)) 1‖ ≤ K*Real.exp (-time k*2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (noisyOutputValues (σ₀ k) (σ₁ k) (repeatedHelper N (4/5) (1/5)) mode (budget k)).Nonempty ∧
      BddAbove (noisyOutputValues (σ₀ k) (σ₁ k)
        (repeatedHelper N (4/5) (1/5)) mode (budget k)) ∧
      noisyProfile (σ₀ k) (σ₁ k) (repeatedHelper N (4/5) (1/5)) mode (budget k) / time k ≤
        V + ε := by
  classical
  let D (k : ℕ) := admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (budget k)
  let f (k : ℕ) (P : PSDPair (Fin N ⊕ Fin N)) :=
    noisyOutputValue (σ₀ k) (σ₁ k) P / time k
  have hselected (P : ℕ → PSDPair (Fin N ⊕ Fin N)) (hP : ∀ k, P k ∈ D k) :
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, f k (P k) ≤ V+ε := by
    exact physical_moving_upper N hN xi V hproduct hscalar
      (fun k => (P k).comparison) (fun k => (P k).reference)
      (fun k => (P k).comparison_psd) (fun k => (P k).reference_psd)
      (fun k => (hP k).1) (fun k => (hP k).2.1)
      time budget htime htime1 hbudgetlim
      (Eventually.of_forall (fun k =>
        admissible_support_budget _ mode (budget k) (P k) (hP k)))
      κ K hκ hK σ₀ σ₁ hnoise
  have hu := eventual_uniform_upper_of_all_selections D f V hdom hselected
  intro ε hε
  filter_upwards [hu ε hε] with k hk
  have ht : 0 < time k := by linarith [htime1 k]
  have hne : (noisyOutputValues (σ₀ k) (σ₁ k)
      (repeatedHelper N (4/5) (1/5)) mode (budget k)).Nonempty := by
    obtain ⟨P,hP⟩ := hdom k
    exact ⟨_,P,hP,rfl⟩
  have hbound : ∀ y ∈ noisyOutputValues (σ₀ k) (σ₁ k)
      (repeatedHelper N (4/5) (1/5)) mode (budget k), y ≤ (V+ε)*time k := by
    intro y hy
    obtain ⟨P,hP,rfl⟩ := hy
    exact (div_le_iff₀ ht).mp (hk P hP)
  refine ⟨hne,⟨(V+ε)*time k,hbound⟩,?_⟩
  apply (div_le_iff₀ ht).mpr
  exact csSup_le hne hbound

/-- Real-time source wrapper: arbitrary x(T)/T→xi with xi>0, with nonemptiness supplied
by the accepted binary product exact-input construction. No all-times domain
nonemptiness, output boundedness, or desired physical limit is assumed. -/
theorem physical_profile_upper_real
    (N : ℕ) (hN : 0 < N) (xi V : ℝ) (hxi : 0 < xi)
    (hproduct : (3 / 4 : ℝ) * min xi 2 ≤ V)
    (hscalar : ∀ j : ℕ, 1≤j → j≤2*N → ∀ Y : ℝ,
      (∀ l : ℝ, 0≤l → l ≤ sourceMargin →
        Y≤l*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-l) (S l)) → Y≤V)
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0<kappa) (hK : 0<K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1/2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ T : ℝ in atTop,
      noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T ≤
        V+eps := by
  classical
  intro eps heps
  by_contra hn
  have hfrequent : ∃ᶠ T : ℝ in atTop,
      V+eps <
        noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T := by
    simpa only [Filter.not_eventually,not_le] using hn
  have hpositive : ∀ᶠ T : ℝ in atTop, 0≤x T := by
    filter_upwards [eventually_gt_atTop (0:ℝ),
      (tendsto_order.mp hx).1 0 hxi] with T hT hxT
    exact le_of_lt ((div_pos_iff_of_pos_right hT).mp hxT)
  obtain ⟨T0,hT0⟩ := eventually_atTop.mp hpositive
  have hex (n : ℕ) : ∃ T : ℝ, max (max T0 1) (n:ℝ)≤T ∧
      V+eps <
        noisyProfile (sigma0 T) (sigma1 T) (repeatedHelper N (4/5) (1/5)) mode (x T)/T :=
    frequently_atTop.mp hfrequent (max (max T0 1) (n:ℝ))
  choose time htimege hbad using hex
  have ht : Tendsto time atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right (max T0 1) (n:ℝ)).trans (htimege n))
      tendsto_natCast_atTop_atTop
  have ht1 (n : ℕ) : 1≤time n :=
    (le_max_right T0 1).trans ((le_max_left (max T0 1) (n:ℝ)).trans (htimege n))
  have hdom (n : ℕ) :
      (admissiblePairs (repeatedHelper N (4/5) (1/5)) mode (x (time n))).Nonempty := by
    apply C149.DRE44.ExactDomainProduct.repeatedHelper_nonempty N hN
      (4/5) (1/5) (by norm_num) (by norm_num) (by norm_num) mode
    exact hT0 _ ((le_max_left T0 1).trans
      ((le_max_left (max T0 1) (n:ℝ)).trans (htimege n)))
  have hu := physical_profile_upper N hN xi V hproduct hscalar mode time (x ∘ time) ht ht1
    (hx.comp ht) hdom kappa K hkappa hK (sigma0 ∘ time) (sigma1 ∘ time)
    (ht.eventually hnoise) eps heps
  obtain ⟨n,hn⟩ := hu.exists
  exact (not_lt_of_ge hn.2.2) (hbad n)

/-- Extended-real limsup upper for the actual finite-time physical repeated-helper
supremum. The scalar support and product premises must be discharged by a concrete
curve before this gives an unconditional physical value bound. -/
theorem physical_profile_limsup
    (N : ℕ) (hN : 0 < N) (xi V : ℝ) (hxi : 0 < xi)
    (hproduct : (3 / 4 : ℝ) * min xi 2 ≤ V)
    (hscalar : ∀ j : ℕ, 1≤j → j≤2*N → ∀ Y : ℝ,
      (∀ l : ℝ, 0≤l → l ≤ sourceMargin →
        Y≤l*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-l) (S l)) → Y≤V)
    (mode : InputMode)
    (sigma0 sigma1 : ℝ → Matrix (Fin 2) (Fin 2) ℂ) {kappa K : ℝ}
    (hkappa : 0<kappa) (hK : 0<K)
    (hnoise : C149.DRE41.FixedOutputUmegaki.SourceNoise (1/2) 1 2 kappa K sigma0 sigma1)
    (x : ℝ → ℝ) (hx : Tendsto (fun T : ℝ => x T/T) atTop (𝓝 xi)) :
    Filter.limsup
      (fun T => (noisyProfile (sigma0 T) (sigma1 T)
        (repeatedHelper N (4/5) (1/5)) mode (x T)/T:EReal)) atTop ≤ (V:EReal) := by
  apply (limsup_le_iff').mpr
  intro y hy
  by_cases hytop : y=⊤
  · subst y
    exact Eventually.of_forall (fun _ => le_top)
  · lift y to ℝ using ⟨hytop,ne_bot_of_gt hy⟩
    have hy' : V<y := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [physical_profile_upper_real N hN xi V hxi hproduct hscalar mode sigma0 sigma1
      hkappa hK hnoise x hx (y-V) (sub_pos.mpr hy')] with T hT
    change (((noisyProfile (sigma0 T) (sigma1 T)
      (repeatedHelper N (4/5) (1/5)) mode (x T)/T:ℝ):EReal)≤(y:EReal))
    exact EReal.coe_le_coe_iff.mpr (by linarith)

end C149.RepeatedProfileUpperN
