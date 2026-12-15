/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SingularLogLeakage
public import LeanPool.C149.C003B.QuantumEntropy
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Regularized entropy expansion for supported Schur graphs
-/

@[expose] public section


noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace C149.GraphEntropyExpansion
open SingularLogLeakage SchurGraph
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma finite_positive_floor {s : Set ℝ} (hs : s.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, 0 < x → δ ≤ x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert x s hx hs ih =>
    obtain ⟨δ,hδ,hbound⟩ := ih
    by_cases hp : 0 < x
    · refine ⟨min x δ, lt_min hp hδ, ?_⟩
      intro y hy hyp
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbound y hy hyp)
    · refine ⟨δ,hδ,?_⟩
      intro y hy hyp
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact (hp hyp).elim
      · exact hbound y hy hyp

lemma psd_exists_spectral_floor {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ spectrum ℝ A, x ≠ 0 → δ ≤ x := by
  obtain ⟨δ,hδ,hb⟩ := finite_positive_floor A.finite_real_spectrum
  exact ⟨δ,hδ,fun x hx hn => hb x hx
    (lt_of_le_of_ne (spectrum_nonneg_of_nonneg hA.nonneg hx) (Ne.symm hn))⟩

lemma smul_le_square_iff {A : Matrix n n ℂ} (hA : A.IsHermitian) (δ : ℝ) :
    δ • A ≤ A*A ↔ ∀ x ∈ spectrum ℝ A, δ*x ≤ x*x := by
  have h1 : cfc (fun x : ℝ => δ*x) A = δ • A :=
    cfc_smul_id δ A hA.isSelfAdjoint
  have h2 : cfc (fun x : ℝ => x*x) A = A*A := by
    simpa only [← pow_two] using cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint
  rw [← h1, ← h2]
  exact cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint

section Graph
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [DecidableEq b] in
lemma graph_gram (L : Matrix a b ℂ) (h : ℝ) :
    (G L h)ᴴ * G L h = 1 + (h^2) • (L*Lᴴ) := by
  simp [G, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two]

omit [DecidableEq a] [DecidableEq b] in
lemma graph_smul_le_square {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (h δ : ℝ) (hfloor : δ • F ≤ F * F) :
    δ • S F L h ≤ S F L h * S F L h := by
  classical
  have h0 : (F * F - δ • F).PosSemidef := Matrix.le_iff.mp hfloor
  have h1 := ((posSemidef_self_mul_conjTranspose L).smul (sq_nonneg h)).mul_mul_conjTranspose_same F
  rw [hF.isHermitian.eq] at h1
  have h2 : (F * ((G L h)ᴴ * G L h) * F - δ • F).PosSemidef := by
    convert h0.add h1 using 1
    rw [graph_gram, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    abel
  have h3 := h2.mul_mul_conjTranspose_same (G L h)
  apply Matrix.le_iff.mpr
  convert h3 using 1
  rw [graph_factorization]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- The fixed F supplies a uniform strictly positive floor for every graph matrix.
No rank perturbation, eigenvector convergence, or extra floor premise is used. -/
theorem graph_uniform_spectral_floor {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, ∀ x ∈ spectrum ℝ (S F L h), x ≠ 0 → δ ≤ x := by
  obtain ⟨δ,hδ,hgap⟩ := psd_exists_spectral_floor hF
  have hf : δ • F ≤ F * F := (smul_le_square_iff hF.isHermitian δ).mpr (by
    intro x hx
    by_cases hz : x = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (hgap x hx hz)
        (spectrum_nonneg_of_nonneg hF.nonneg hx))
  refine ⟨δ,hδ,?_⟩
  intro h x hx hn
  have hS := S_posSemidef hF L h
  have hx0 : 0 < x := lt_of_le_of_ne (spectrum_nonneg_of_nonneg hS.nonneg hx) (Ne.symm hn)
  have hi := (smul_le_square_iff hS.isHermitian δ).mp
    (graph_smul_le_square hF L h δ hf) x hx
  nlinarith

end Graph

lemma spectrum_subset_interval {A : Matrix n n ℂ} {r : ℝ} (h : ‖A‖ ≤ r) :
    spectrum ℝ A ⊆ Set.Icc (-r) r := by
  cases isEmpty_or_nonempty n
  · simp
  intro x hx
  have hxnorm : |x| ≤ ‖A‖ := by simpa only [Real.norm_eq_abs] using
    spectrum.norm_le_norm_of_mem hx
  have hnorm : |x| ≤ r := hxnorm.trans h
  exact abs_le.mp hnorm

/-- Globally continuous scalar functions give genuine matrix convergence on Hermitian
families, including a singular endpoint. The spectral compact set is proved locally. -/
lemma tendsto_cfc_continuous {ι : Type*} {l : Filter ι}
    {A : ι → Matrix n n ℂ} {A₀ : Matrix n n ℂ} {f : ℝ → ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hH : ∀ i, (A i).IsHermitian)
    (hH₀ : A₀.IsHermitian) (hf : Continuous f) :
    Tendsto (fun i => cfc f (A i)) l (𝓝 (cfc f A₀)) := by
  have hb : ∀ᶠ i in l, ‖A i‖ < ‖A₀‖+1 :=
    hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A₀‖))
  exact hA.cfc isCompact_Icc f
    (hb.mono fun i hi => spectrum_subset_interval hi.le)
    (Eventually.of_forall fun i => (hH i).isSelfAdjoint)
    (spectrum_subset_interval (le_add_of_nonneg_right zero_le_one)) hH₀.isSelfAdjoint
    hf.continuousOn

/-- A continuous scalar interpolation agrees with log on the fixed gapped spectrum
and equals zero at zero. No spectral projectors need to be selected continuously. -/
def gapLog (δ x : ℝ) : ℝ := x / max x δ * Real.log (max x δ)

lemma gapLog_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (gapLog δ) := by
  have hp (x : ℝ) : 0 < max x δ := hδ.trans_le (le_max_right _ _)
  exact (continuous_id.div (continuous_id.max continuous_const) (fun x => (hp x).ne')).mul
    ((continuous_id.max continuous_const).log (fun x => (hp x).ne'))

lemma gapLog_eq_log {δ x : ℝ} (hgap : x ≠ 0 → δ ≤ x) :
    gapLog δ x = Real.log x := by
  by_cases hz : x = 0
  · simp [gapLog, hz]
  · simp [gapLog, max_eq_left (hgap hz), hz]

lemma gapLog_cfc {A : Matrix n n ℂ} {δ : ℝ}
    (hgap : ∀ x ∈ spectrum ℝ A, x ≠ 0 → δ ≤ x) :
    cfc (gapLog δ) A = supportedLog A := by
  exact cfc_congr (fun x hx => gapLog_eq_log (hgap x hx))

theorem tendsto_supportedLog {ι : Type*} {l : Filter ι}
    {A : ι → Matrix n n ℂ} {A₀ : Matrix n n ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hH : ∀ i, (A i).IsHermitian) (hH₀ : A₀.IsHermitian)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i, ∀ x ∈ spectrum ℝ (A i), x ≠ 0 → δ ≤ x)
    (hgap₀ : ∀ x ∈ spectrum ℝ A₀, x ≠ 0 → δ ≤ x) :
    Tendsto (fun i => supportedLog (A i)) l (𝓝 (supportedLog A₀)) := by
  simpa only [gapLog_cfc hgap₀, fun i => gapLog_cfc (hgap i)] using
    tendsto_cfc_continuous hA hH hH₀ (gapLog_continuous hδ)

lemma mul_log_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A*CFC.log A = cfc (fun x : ℝ => x*Real.log x) A := by
  rw [cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  change A * cfc Real.log A = cfc id A * cfc Real.log A
  rw [cfc_id ℝ A hA.isSelfAdjoint]

/-- The actual trace entropy is continuous even at a singular matrix. -/
theorem tendsto_entropy_trace {ι : Type*} {l : Filter ι}
    {A : ι → Matrix n n ℂ} {A₀ : Matrix n n ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hH : ∀ i, (A i).IsHermitian) (hH₀ : A₀.IsHermitian) :
    Tendsto (fun i => (trace (A i * CFC.log (A i))).re) l
      (𝓝 (trace (A₀*CFC.log A₀)).re) := by
  simp_rw [mul_log_cfc (hH _), mul_log_cfc hH₀]
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_id.matrix_trace).tendsto _).comp
      (tendsto_cfc_continuous hA hH hH₀ Real.continuous_mul_log))

omit [DecidableEq n] in
lemma tendsto_real_trace {ι : Type*} {l : Filter ι}
    {A : ι → Matrix n n ℂ} {A₀ : Matrix n n ℂ} (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun i => (trace (A i)).re) l (𝓝 (trace A₀).re) :=
  ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto A₀).comp hA

/-- Bounded trace against an actual kernel projection kills the epsilon log epsilon
noise contribution, without any continuity or commutation assumption for the noise. -/
theorem tendsto_noise_kernel_log {ι : Type*} {l : Filter ι}
    (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    {N : Matrix n n ℂ} (hN : N.PosSemidef) (ε : ι → ℝ)
    (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => (ε i * Real.log (ε i)) *
      (trace (N*K (hA i))).re) l (𝓝 0) := by
  have hκ : 0 ≤ (trace N).re := (Complex.nonneg_iff.mp hN.trace_nonneg).1
  have hq (i : ι) : 0 ≤ (trace (N*K (hA i))).re :=
    trace_pairing_nonneg hN (K_posSemidef _)
  have hqu (i : ι) : (trace (N*K (hA i))).re ≤ (trace N).re := by
    simpa only [Matrix.mul_one] using trace_pairing_mono hN (kernel_le_one (hA i))
  have hs : Tendsto (fun i => ε i * Real.log (ε i)) l (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (Real.continuous_mul_log.tendsto 0).comp hε
  have hu : Tendsto (fun i => |ε i * Real.log (ε i)| * (trace N).re) l (𝓝 0) := by
    simpa using hs.abs.mul_const (trace N).re
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun i => abs_nonneg _) _ hu
  intro i
  rw [abs_mul, abs_of_nonneg (hq i)]
  exact mul_le_mul_of_nonneg_left (hqu i) (abs_nonneg _)

open C003B.QuantumEntropy

/-- Common positive scaling cancels the two scalar logarithms in the literal
CFC Umegaki definition, for arbitrary noncommuting faithful matrices. -/
lemma quantumRelEntropy_smul {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 < c) :
    quantumRelEntropy (c • A) (c • B) = c * quantumRelEntropy A B := by
  change (trace ((c • A) * (CFC.log (c • A)-CFC.log (c • B)))).re =
    c * (trace (A*(CFC.log A-CFC.log B))).re
  rw [CFC.log_smul' A hc hA.isStrictlyPositive, CFC.log_smul' B hc hB.isStrictlyPositive]
  simp only [add_sub_add_left_eq_sub, Matrix.smul_mul, trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Exact finite algebra for the singular-log remainder; no asymptotic is assumed. -/
lemma unnormalized_entropy_remainder (A B N Q J : Matrix n n ℂ) (ε : ℝ) :
    quantumRelEntropy (B+ε • N) (A+ε • N) +
      (trace (B*Q)).re * Real.log ε =
    (trace ((B+ε • N)*CFC.log (B+ε • N))).re -
      (trace ((B+ε • N)*J)).re -
      (ε*Real.log ε)*(trace (N*Q)).re -
      (trace ((B+ε • N)*(CFC.log (A+ε • N)-(J+Real.log ε • Q)))).re := by
  unfold quantumRelEntropy matrixLog C003B.PositiveTrace.rTr CFC.log
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul,
    Matrix.smul_mul, trace_add, trace_sub, trace_smul, Complex.add_re, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

omit [Fintype n] in
lemma common_noise_posDef [Finite n] {A N : Matrix n n ℂ} (hA : A.PosSemidef)
    {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) (hNm : m • (1 : Matrix n n ℂ) ≤ N) :
    (A+ε • N).PosDef := by
  let := Fintype.ofFinite n
  have hp : (A+(ε*m) • (1 : Matrix n n ℂ)).PosDef := by
    simpa only [add_comm] using
      ((Matrix.PosDef.one (n := n)).smul (mul_pos hε hm)).posSemidef_add hA
  apply IsStrictlyPositive.posDef
  apply hp.isStrictlyPositive.of_le
  simpa only [smul_smul, add_comm] using add_le_add_left (smul_le_smul_of_nonneg_left hNm hε.le) A

/-- Equation7 for actual noncommuting finite Hermitian families, along any joint
filter. All analytic continuity and epsilon-log-epsilon conclusions are proved;
the gap and leakage are the explicit structural hypotheses of the source lemma. -/
theorem tendsto_normalized_singular_entropy_expansion {ι : Type*} {l : Filter ι}
    (A B : ι → Matrix n n ℂ) {A₀ N : Matrix n n ℂ} (ε z : ι → ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hA₀ : A₀.PosSemidef) (hAc : Tendsto A l (𝓝 A₀)) (hBc : Tendsto B l (𝓝 A₀))
    {m M δ u : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hδ : 0 < δ) (hu : 0 < u)
    (hNm : m • (1 : Matrix n n ℂ) ≤ N) (hNM : N ≤ M • 1)
    (hgap : ∀ i, ∀ x ∈ spectrum ℝ (A i), x ≠ 0 → δ ≤ x)
    (hgap₀ : ∀ x ∈ spectrum ℝ A₀, x ≠ 0 → δ ≤ x)
    (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0))
    (hzpos : ∀ᶠ i in l, 0 < z i) (hz : Tendsto z l (𝓝 u))
    (hleak : Tendsto (fun i => (trace (B i * K (hA i).isHermitian)).re) l (𝓝 0)) :
    Tendsto (fun i =>
      quantumRelEntropy ((z i)⁻¹ • (B i+ε i • N)) ((z i)⁻¹ • (A i+ε i • N)) -
        ((trace (B i * K (hA i).isHermitian)).re / z i)*Real.log (1/ε i)) l (𝓝 0) := by
  have hN := noise_posSemidef hm hNm
  have hU : Tendsto (fun i => B i+ε i • N) l (𝓝 A₀) := by
    simpa only [zero_smul, add_zero] using hBc.add (hε.smul tendsto_const_nhds)
  have hUH (i : ι) : (B i+ε i • N).IsHermitian :=
    (hB i).isHermitian.add (hN.isHermitian.smul (IsSelfAdjoint.all _))
  have hent := tendsto_entropy_trace hU hUH hA₀.isHermitian
  have hJ := tendsto_supportedLog hAc (fun i => (hA i).isHermitian)
    hA₀.isHermitian hδ hgap hgap₀
  have hpair := tendsto_real_trace (hU.mul hJ)
  have hnoise := tendsto_noise_kernel_log A (fun i => (hA i).isHermitian) hN ε hε
  have herr := tendsto_regularized_trace_remainder A B N ε hA hB hm hmM hδ hNm hNM
    hgap hεpos hε hleak (tendsto_real_trace hBc)
  have hraw : Tendsto (fun i => quantumRelEntropy (B i+ε i • N) (A i+ε i • N) +
      (trace (B i * K (hA i).isHermitian)).re * Real.log (ε i)) l (𝓝 0) := by
    have he := ((hent.sub hpair).sub hnoise).sub herr
    simp only [supportedLog, sub_self] at he
    convert he using 1
    funext i
    exact unnormalized_entropy_remainder (A i) (B i) N (K (hA i).isHermitian)
      (CFC.log (A i)) (ε i)
  have hdiv : Tendsto (fun i =>
      (quantumRelEntropy (B i+ε i • N) (A i+ε i • N) +
        (trace (B i * K (hA i).isHermitian)).re * Real.log (ε i))/z i) l (𝓝 0) := by
    have he := hraw.div hz hu.ne'
    convert he using 1
    simp
  apply hdiv.congr'
  filter_upwards [hεpos,hzpos] with i hi hzi
  rw [quantumRelEntropy_smul (common_noise_posDef (hB i) hi hm hNm)
    (common_noise_posDef (hA i) hi hm hNm) (inv_pos.mpr hzi), one_div, Real.log_inv]
  ring

omit [Fintype n] in
lemma faithful_noise_bounds [Finite n] {N : Matrix n n ℂ} (hN : N.PosDef) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ m • (1 : Matrix n n ℂ) ≤ N ∧ N ≤ M • 1 := by
  let := Fintype.ofFinite n
  cases isEmpty_or_nonempty n
  · refine ⟨1,1,by norm_num,le_rfl,?_,?_⟩ <;>
      exact le_of_eq (Subsingleton.elim _ _)
  obtain ⟨m,hm,hl⟩ := (CFC.exists_pos_algebraMap_le_iff N hN.isHermitian.isSelfAdjoint).mpr
    (fun x hx => hN.isStrictlyPositive.spectrum_pos hx)
  refine ⟨m,max m ‖N‖,hm,le_max_left _ _,?_,?_⟩
  · simpa only [Algebra.algebraMap_eq_smul_one] using hl
  · have hu : N ≤ ‖N‖ • (1 : Matrix n n ℂ) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using
        IsSelfAdjoint.le_algebraMap_norm_self N hN.isHermitian.isSelfAdjoint
    exact hu.trans (smul_le_smul_of_nonneg_right (le_max_right _ _) PosSemidef.one.nonneg)

section ActualGraph
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
lemma continuous_S (F : Matrix a a ℂ) (L : Matrix a b ℂ) : Continuous (S F L) := by
  unfold S
  fun_prop

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
lemma continuous_R (F : Matrix a a ℂ) (L : Matrix a b ℂ) : Continuous (R F L) := by
  unfold R
  fun_prop

omit [DecidableEq a] [Fintype b] [DecidableEq b] in
lemma R_zero_eq_S_zero (F : Matrix a a ℂ) (L : Matrix a b ℂ) : R F L 0 = S F L 0 := by
  simp [R,S]

/-- The actual common scalar normalization Z_h + epsilon kappa. -/
def graphNormalizer (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ℝ) : ℝ :=
  (trace F).re + h^2*(trace (C F L)).re + ε*(trace N).re

omit [DecidableEq a] [DecidableEq b] in
lemma graphNormalizer_pos {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosSemidef)
    (hu : 0 < (trace F).re) (h : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < graphNormalizer F L N h ε := by
  have hv : 0 ≤ (trace (C F L)).re :=
    (Complex.nonneg_iff.mp (C_posSemidef hF L).trace_nonneg).1
  have hκ : 0 ≤ (trace N).re := (Complex.nonneg_iff.mp hN.trace_nonneg).1
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hu
    (mul_nonneg (sq_nonneg h) hv)) (mul_nonneg hε hκ)

/-- Source equation7 for the actual supported graph families and one arbitrary
fixed faithful noise matrix. Every positive-spectrum floor and continuity premise
is discharged from fixed PSD data; h and epsilon converge jointly along any filter. -/
theorem tendsto_graph_entropy_expansion {ι : Type*} {l : Filter ι}
    {F : Matrix a a ℂ} (hF : F.PosSemidef) (L : Matrix a b ℂ)
    (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (h ε : ι → ℝ)
    (hh : Tendsto h l (𝓝 0)) (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i =>
      quantumRelEntropy
        ((graphNormalizer F L N (h i) (ε i))⁻¹ • (R F L (h i)+ε i • N))
        ((graphNormalizer F L N (h i) (ε i))⁻¹ • (S F L (h i)+ε i • N)) -
      ((trace (R F L (h i)*supportedQ hF.isHermitian L (h i))).re /
        graphNormalizer F L N (h i) (ε i)) * Real.log (1/ε i)) l (𝓝 0) := by
  obtain ⟨δ,hδ,hgap⟩ := graph_uniform_spectral_floor hF L
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  have hAc := ((continuous_S F L).tendsto 0).comp hh
  have hBc : Tendsto (fun i => R F L (h i)) l (𝓝 (S F L 0)) := by
    simpa only [R_zero_eq_S_zero,Function.comp_def] using ((continuous_R F L).tendsto 0).comp hh
  have hzc : Tendsto (fun i => graphNormalizer F L N (h i) (ε i)) l (𝓝 (trace F).re) := by
    have hc : Tendsto (fun _ : ι => (trace F).re) l (𝓝 (trace F).re) := tendsto_const_nhds
    have he := ((hc.add ((hh.pow 2).mul_const (trace (C F L)).re)).add
      (hε.mul_const (trace N).re))
    simpa only [graphNormalizer,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using he
  have hzpos : ∀ᶠ i in l, 0 < graphNormalizer F L N (h i) (ε i) :=
    hεpos.mono fun i hi => graphNormalizer_pos hF L hN.posSemidef hu (h i) hi.le
  have hk (i : ι) := graph_spectral_kernel hF L hL (h i)
  have hleak : Tendsto (fun i =>
      (trace (R F L (h i)*K (S_posSemidef hF L (h i)).isHermitian)).re) l (𝓝 0) := by
    have hc : Tendsto (fun _ : ι => (2:ℝ)) l (𝓝 2) := tendsto_const_nhds
    have he := ((hc.mul (hh.pow 2)).mul ((coefficient_tendsto F L).comp hh))
    simpa only [hk,supported_exact_leakage,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,Function.comp_apply,leakageCoefficient] using he
  have he := tendsto_normalized_singular_entropy_expansion
    (fun i => S F L (h i)) (fun i => R F L (h i)) ε
    (fun i => graphNormalizer F L N (h i) (ε i))
    (fun i => S_posSemidef hF L (h i)) (fun i => R_posSemidef hF L (h i))
    (S_posSemidef hF L 0) hAc hBc hm hmM hδ hu hNm hNM
    (fun i => hgap (h i)) (hgap 0) hεpos hε hzpos hzc hleak
  simpa only [hk] using he

end ActualGraph
omit [DecidableEq n] in
lemma normalize_faithful_density {U : Matrix n n ℂ} (hU : U.PosDef)
    {z : ℝ} (hz : 0 < z) (ht : (trace U).re = z) :
    IsFaithfulDensity (z⁻¹ • U) := by
  refine ⟨hU.smul (inv_pos.mpr hz),?_⟩
  have hIm : (trace U).im = 0 := (Complex.nonneg_iff.mp hU.posSemidef.trace_nonneg).2.symm
  have htrace : trace U = (z : ℂ) := Complex.ext ht hIm
  simp only [trace_smul,htrace,Complex.real_smul,← Complex.ofReal_mul,
    inv_mul_cancel₀ hz.ne',Complex.ofReal_one]

section ActualGraphDensity
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

omit [DecidableEq a] [DecidableEq b] in
lemma graphNormalizer_trace_R (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ℝ) :
    (trace (R F L h+ε • N)).re = graphNormalizer F L N h ε := by
  simp only [trace_add,trace_smul,trace_R,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,graphNormalizer]

omit [DecidableEq a] [DecidableEq b] in
lemma graphNormalizer_trace_S (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ℝ) :
    (trace (S F L h+ε • N)).re = graphNormalizer F L N h ε := by
  simp only [trace_add,trace_smul,trace_S,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,graphNormalizer]

omit [DecidableEq a] [DecidableEq b] in
/-- The two matrices in the expansion are actual faithful trace-one states. -/
theorem graph_regularized_faithful_pair {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (h : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsFaithfulDensity ((graphNormalizer F L N h ε)⁻¹ • (R F L h+ε • N)) ∧
    IsFaithfulDensity ((graphNormalizer F L N h ε)⁻¹ • (S F L h+ε • N)) := by
  classical
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  have hz := graphNormalizer_pos hF L hN.posSemidef hu h hε.le
  exact ⟨normalize_faithful_density (common_noise_posDef (R_posSemidef hF L h) hε hm hNm)
      hz (graphNormalizer_trace_R F L N h ε),
    normalize_faithful_density (common_noise_posDef (S_posSemidef hF L h) hε hm hNm)
      hz (graphNormalizer_trace_S F L N h ε)⟩

end ActualGraphDensity
end C149.GraphEntropyExpansion
