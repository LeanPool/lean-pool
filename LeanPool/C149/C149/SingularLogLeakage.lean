/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.SchurLeakage
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Singular logarithm and trace leakage

Bounds for faithful matrix regularization and joint convergence of the
logarithmic trace remainder under a uniform positive-spectrum floor.
-/

@[expose] public section

noncomputable section
open Matrix Unitary Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace C149.SingularLogLeakage
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A total scalar kernel indicator, used only on the finite spectrum. -/
def kernelIndicator (x : ℝ) : ℝ := if x = 0 then 1 else 0

/-- The supported logarithm: `Real.log 0 = 0` supplies its zero extension. -/
def supportedLog (A : Matrix n n ℂ) : Matrix n n ℂ := CFC.log A

/-- The explicit kernel projection already used by the graph modules. -/
lemma kernel_eq_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    SchurGraph.K hA = cfc kernelIndicator A := by
  rw [hA.cfc_eq]
  unfold SchurGraph.K Matrix.IsHermitian.cfc
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : hA.eigenvalues i = 0 <;> simp [kernelIndicator, Function.comp_def, hi]
  · simp [diagonal, hij]

lemma scalar_log_error {x ε t δ c : ℝ} (hx : 0 ≤ x) (hε : 0 < ε)
    (ht : 0 < t) (hδ : 0 < δ) (hgap : x ≠ 0 → δ ≤ x)
    (hlo : -c ≤ Real.log t) (hhi : Real.log t ≤ c) :
    -c * kernelIndicator x ≤
      Real.log (x + ε*t) - (Real.log x + Real.log ε * kernelIndicator x) ∧
    Real.log (x + ε*t) - (Real.log x + Real.log ε * kernelIndicator x) ≤
      c * kernelIndicator x + (ε*t/δ) * (1-kernelIndicator x) := by
  by_cases hz : x = 0
  · subst x
    simp [kernelIndicator, Real.log_mul hε.ne' ht.ne', hlo, hhi]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    have hnum : 0 ≤ ε*t := le_of_lt (mul_pos hε ht)
    have hlog : 0 ≤ Real.log (x + ε*t) - Real.log x := by
      exact sub_nonneg.mpr (Real.log_le_log hxp (le_add_of_nonneg_right hnum))
    have hup : Real.log (x + ε*t) - Real.log x ≤ ε*t/δ := by
      calc
        _ = Real.log ((x+ε*t)/x) := (Real.log_div (by positivity) hxp.ne').symm
        _ ≤ (x+ε*t)/x - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = ε*t/x := by field_simp; ring
        _ ≤ ε*t/δ := div_le_div_of_nonneg_left hnum hδ (hgap hz)
    simpa [kernelIndicator, hz] using And.intro hlog hup

lemma log_scalar_regularized_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (s : ℝ) :
    CFC.log (A + s • 1) = cfc (fun x : ℝ => Real.log (x+s)) A := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have haff : cfc (fun x : ℝ => x+s) A = A + s • 1 := by
    change cfc (fun x : ℝ => id x + (fun _ : ℝ => s) x) A = _
    rw [cfc_add A id (fun _ => s) (hcont _) (hcont _), cfc_id ℝ A hA.isSelfAdjoint,
      cfc_const s A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rw [CFC.log, ← haff, ← cfc_comp' Real.log (fun x : ℝ => x+s) A
    ((A.finite_real_spectrum.image _).continuousOn _) (hcont _) hA.isSelfAdjoint]

/-- Literal operator monotonicity for arbitrary, potentially noncommuting faithful noise. -/
theorem log_noise_sandwich {A K : Matrix n n ℂ} (hA : A.PosSemidef)
    {ε m M : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hKm : m • (1 : Matrix n n ℂ) ≤ K) (hKM : K ≤ M • 1) :
    CFC.log (A + (ε*m) • 1) ≤ CFC.log (A + ε • K) ∧
    CFC.log (A + ε • K) ≤ CFC.log (A + (ε*M) • 1) := by
  have hl : A + (ε*m) • (1 : Matrix n n ℂ) ≤ A + ε • K := by
    simpa [smul_smul] using add_le_add_left (smul_le_smul_of_nonneg_left hKm hε.le) A
  have hu : A + ε • K ≤ A + (ε*M) • (1 : Matrix n n ℂ) := by
    simpa [smul_smul] using add_le_add_left (smul_le_smul_of_nonneg_left hKM hε.le) A
  have hp : (A + (ε*m) • (1 : Matrix n n ℂ)).PosDef :=
    by
      simpa [add_comm] using ((Matrix.PosDef.one (n := n)).smul (mul_pos hε hm)).posSemidef_add hA
  have hp' := IsStrictlyPositive.of_le hp.isStrictlyPositive hl
  exact ⟨CFC.log_le_log hl hp.isStrictlyPositive, CFC.log_le_log hu hp'⟩

lemma cfc_singular_error {A : Matrix n n ℂ} (hA : A.IsHermitian) (ε t : ℝ) :
    cfc (fun x : ℝ => Real.log (x+ε*t) -
      (Real.log x + Real.log ε * kernelIndicator x)) A =
    CFC.log (A+(ε*t) • 1) -
      (supportedLog A + Real.log ε • SchurGraph.K hA) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  rw [cfc_sub _ _ A (hc _) (hc _), cfc_add A _ _ (hc _) (hc _)]
  rw [← log_scalar_regularized_eq hA (ε*t), supportedLog, CFC.log]
  congr 2
  rw [kernel_eq_cfc]
  exact cfc_smul (R := ℝ) (Real.log ε) kernelIndicator A (hc _)

lemma cfc_kernel_lower {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    cfc (fun x : ℝ => -c * kernelIndicator x) A = -c • SchurGraph.K hA := by
  rw [kernel_eq_cfc]
  exact cfc_smul (R := ℝ) (-c) kernelIndicator A (A.finite_real_spectrum.continuousOn _)

lemma cfc_kernel_upper {A : Matrix n n ℂ} (hA : A.IsHermitian) (c r : ℝ) :
    cfc (fun x : ℝ => c * kernelIndicator x + r * (1-kernelIndicator x)) A =
      c • SchurGraph.K hA + r • (1-SchurGraph.K hA) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  change cfc (fun x : ℝ => c • kernelIndicator x + r • (1-kernelIndicator x)) A = _
  rw [cfc_add A _ _ (hc _) (hc _), cfc_smul c kernelIndicator A (hc _),
    cfc_smul r (fun x : ℝ => 1-kernelIndicator x) A (hc _),
    cfc_sub _ _ A (hc _) (hc _), cfc_const_one ℝ A hA.isSelfAdjoint,
    ← kernel_eq_cfc hA]

/-- Scalar identity noise bounds, including the source's positive-spectrum floor. -/
lemma scalar_regularized_bounds {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {ε t δ c : ℝ} (hε : 0 < ε) (ht : 0 < t) (hδ : 0 < δ)
    (hgap : ∀ x ∈ spectrum ℝ A, x ≠ 0 → δ ≤ x)
    (hlo : -c ≤ Real.log t) (hhi : Real.log t ≤ c) :
    -c • SchurGraph.K hA.isHermitian ≤
      CFC.log (A+(ε*t) • 1) -
        (supportedLog A + Real.log ε • SchurGraph.K hA.isHermitian) ∧
    CFC.log (A+(ε*t) • 1) -
        (supportedLog A + Real.log ε • SchurGraph.K hA.isHermitian) ≤
      c • SchurGraph.K hA.isHermitian +
        (ε*t/δ) • (1-SchurGraph.K hA.isHermitian) := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  rw [← cfc_kernel_lower hA.isHermitian c, ← cfc_kernel_upper hA.isHermitian c (ε*t/δ),
    ← cfc_singular_error hA.isHermitian ε t]
  constructor
  · apply (cfc_le_iff _ _ A (hc _) (hc _) hA.isHermitian.isSelfAdjoint).mpr
    intro x hx
    exact (scalar_log_error (spectrum_nonneg_of_nonneg hA.nonneg hx) hε ht hδ (hgap x hx) hlo hhi).1
  · apply (cfc_le_iff _ _ A (hc _) (hc _) hA.isHermitian.isSelfAdjoint).mpr
    intro x hx
    exact (scalar_log_error (spectrum_nonneg_of_nonneg hA.nonneg hx) hε ht hδ (hgap x hx) hlo hhi).2

/-- One fixed constant works for both scalar endpoints and every epsilon. -/
def noiseLogConstant (m M : ℝ) : ℝ := |Real.log m| + |Real.log M|

lemma noiseLogConstant_nonneg (m M : ℝ) : 0 ≤ noiseLogConstant m M :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The source's operator remainder bound, proved without a commuting-noise hypothesis.
The explicit spectral-gap hypothesis is exactly the positive-spectrum floor. -/
theorem log_noise_remainder {A K : Matrix n n ℂ} (hA : A.PosSemidef)
    {ε m M δ : ℝ} (hε : 0 < ε) (hm : 0 < m) (hmM : m ≤ M) (hδ : 0 < δ)
    (hKm : m • (1 : Matrix n n ℂ) ≤ K) (hKM : K ≤ M • 1)
    (hgap : ∀ x ∈ spectrum ℝ A, x ≠ 0 → δ ≤ x) :
    -(noiseLogConstant m M) • SchurGraph.K hA.isHermitian ≤
      CFC.log (A+ε • K) -
        (supportedLog A + Real.log ε • SchurGraph.K hA.isHermitian) ∧
    CFC.log (A+ε • K) -
        (supportedLog A + Real.log ε • SchurGraph.K hA.isHermitian) ≤
      noiseLogConstant m M • SchurGraph.K hA.isHermitian +
        (ε*M/δ) • (1-SchurGraph.K hA.isHermitian) := by
  have hmlo : -noiseLogConstant m M ≤ Real.log m := by
    dsimp [noiseLogConstant]
    linarith [neg_abs_le (Real.log m), abs_nonneg (Real.log M)]
  have hmhi : Real.log m ≤ noiseLogConstant m M := by
    dsimp [noiseLogConstant]
    linarith [le_abs_self (Real.log m), abs_nonneg (Real.log M)]
  have hMlo : -noiseLogConstant m M ≤ Real.log M := by
    dsimp [noiseLogConstant]
    linarith [neg_abs_le (Real.log M), abs_nonneg (Real.log m)]
  have hMhi : Real.log M ≤ noiseLogConstant m M := by
    dsimp [noiseLogConstant]
    linarith [le_abs_self (Real.log M), abs_nonneg (Real.log m)]
  have hmBound := scalar_regularized_bounds hA hε hm hδ hgap hmlo hmhi
  have hMBound := scalar_regularized_bounds hA hε (lt_of_lt_of_le hm hmM) hδ hgap hMlo hMhi
  have hs := log_noise_sandwich hA hε hm hKm hKM
  exact ⟨hmBound.1.trans (sub_le_sub_right hs.1 _),
    (sub_le_sub_right hs.2 _).trans hMBound.2⟩

omit [DecidableEq n] in
/-- The trace of a product of two positive matrices is nonnegative, without commutation. -/
lemma trace_pairing_nonneg {B D : Matrix n n ℂ} (hB : B.PosSemidef) (hD : D.PosSemidef) :
    0 ≤ (trace (B*D)).re := by
  classical
  obtain ⟨Y,hBY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hp := (hD.mul_mul_conjTranspose_same Y).trace_nonneg
  have he : trace (Y*D*Yᴴ) = trace (B*D) := by
    rw [trace_mul_cycle, hBY, star_eq_conjTranspose, trace_mul_comm]
  rw [he] at hp
  exact (Complex.nonneg_iff.mp hp).1

omit [DecidableEq n] in
/-- Actual positive-B trace pairing preserves the Loewner order. -/
lemma trace_pairing_mono {B X Y : Matrix n n ℂ} (hB : B.PosSemidef) (hXY : X ≤ Y) :
    (trace (B*X)).re ≤ (trace (B*Y)).re := by
  have hp := trace_pairing_nonneg hB (Matrix.le_iff.mp hXY)
  simpa only [Matrix.mul_sub, trace_sub, Complex.sub_re, sub_nonneg] using hp

/-- A general quantitative positive trace remainder, ready for B_h + epsilon K. -/
theorem trace_remainder_bound {B E Q : Matrix n n ℂ} (hB : B.PosSemidef)
    (hQ : Q.PosSemidef) {c r : ℝ} (hr : 0 ≤ r)
    (hlo : -c • Q ≤ E) (hhi : E ≤ c • Q + r • (1 - Q)) :
    |(trace (B*E)).re| ≤ c * (trace (B*Q)).re + r * (trace B).re := by
  have hl := trace_pairing_mono hB hlo
  have hu := trace_pairing_mono hB hhi
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    trace_add, trace_sub, trace_smul, Complex.add_re, Complex.sub_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    ] at hl hu
  have hq := trace_pairing_nonneg hB hQ
  have hb := (Complex.nonneg_iff.mp hB.trace_nonneg).1
  apply abs_le.mpr
  constructor <;> nlinarith

lemma kernel_le_one {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    SchurGraph.K hA ≤ (1 : Matrix n n ℂ) := by
  rw [kernel_eq_cfc]
  calc
    cfc kernelIndicator A ≤ cfc (fun _ : ℝ => 1) A := by
      apply (cfc_le_iff _ _ A (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint).mpr
      intro x _
      simp only [kernelIndicator]
      split_ifs <;> norm_num
    _ = 1 := cfc_const_one ℝ A hA.isSelfAdjoint

omit [Fintype n] in
lemma noise_posSemidef {K : Matrix n n ℂ} {m : ℝ} (hm : 0 < m)
    (hKm : m • (1 : Matrix n n ℂ) ≤ K) : K.PosSemidef := by
  exact (le_trans ((Matrix.PosSemidef.one).smul hm.le).nonneg hKm).posSemidef

/-- Source bound (9) for the actual common-noise positive matrix. -/
theorem regularized_trace_remainder {A B K : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {ε m M δ : ℝ} (hε : 0 < ε) (hm : 0 < m) (hmM : m ≤ M) (hδ : 0 < δ)
    (hKm : m • (1 : Matrix n n ℂ) ≤ K) (hKM : K ≤ M • 1)
    (hgap : ∀ x ∈ spectrum ℝ A, x ≠ 0 → δ ≤ x) :
    |(trace ((B+ε • K) * (CFC.log (A+ε • K) -
      (supportedLog A + Real.log ε • SchurGraph.K hA.isHermitian)))).re| ≤
    noiseLogConstant m M * (trace ((B+ε • K) * SchurGraph.K hA.isHermitian)).re +
      (ε*M/δ) * (trace (B+ε • K)).re := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hE := log_noise_remainder hA hε hm hmM hδ hKm hKM hgap
  exact trace_remainder_bound (hB.add ((noise_posSemidef hm hKm).smul hε.le))
    (SchurGraph.K_posSemidef hA.isHermitian) (by positivity) hE.1 hE.2

/-- A uniform scalar majorant eliminates all eigenvectors and all noise/kernel commutators. -/
theorem regularized_trace_remainder_uniform {A B K : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    {ε m M δ : ℝ} (hε : 0 < ε) (hm : 0 < m) (hmM : m ≤ M) (hδ : 0 < δ)
    (hKm : m • (1 : Matrix n n ℂ) ≤ K) (hKM : K ≤ M • 1)
    (hgap : ∀ x ∈ spectrum ℝ A, x ≠ 0 → δ ≤ x) :
    |(trace ((B+ε • K) * (CFC.log (A+ε • K) -
      (supportedLog A + Real.log ε • SchurGraph.K hA.isHermitian)))).re| ≤
    noiseLogConstant m M * ((trace (B * SchurGraph.K hA.isHermitian)).re + ε*(trace K).re) +
      (ε*M/δ) * ((trace B).re + ε*(trace K).re) := by
  have hb := regularized_trace_remainder hA hB hε hm hmM hδ hKm hKM hgap
  have hKQ : (trace (K*SchurGraph.K hA.isHermitian)).re ≤ (trace K).re := by
    simpa only [Matrix.mul_one] using
      trace_pairing_mono (noise_posSemidef hm hKm) (kernel_le_one hA.isHermitian)
  simp only [Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hb ⊢
  exact hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hKQ hε.le))
      (noiseLogConstant_nonneg m M)) le_rfl)

/-- Genuine joint convergence of the actual logarithmic trace error along any filter.
For the source's `(h,epsilon)` product filter, the assumptions are eventual positivity,
one uniform positive-spectrum floor, `Tr(B_h Q_h) → 0` and `Tr B_h → u`.
There is no pointwise-in-h asymptotic hypothesis. -/
theorem tendsto_regularized_trace_remainder {ι : Type*} {l : Filter ι}
    (A B : ι → Matrix n n ℂ) (K : Matrix n n ℂ) (ε : ι → ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    {m M δ u : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hδ : 0 < δ)
    (hKm : m • (1 : Matrix n n ℂ) ≤ K) (hKM : K ≤ M • 1)
    (hgap : ∀ i, ∀ x ∈ spectrum ℝ (A i), x ≠ 0 → δ ≤ x)
    (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0))
    (hleak : Tendsto (fun i => (trace (B i * SchurGraph.K (hA i).isHermitian)).re) l (𝓝 0))
    (htrace : Tendsto (fun i => (trace (B i)).re) l (𝓝 u)) :
    Tendsto (fun i => (trace ((B i+ε i • K) * (CFC.log (A i+ε i • K) -
      (supportedLog (A i) + Real.log (ε i) • SchurGraph.K (hA i).isHermitian)))).re) l (𝓝 0) := by
  have hmajor : Tendsto (fun i =>
      noiseLogConstant m M *
        ((trace (B i * SchurGraph.K (hA i).isHermitian)).re + ε i*(trace K).re) +
      (ε i*M/δ) * ((trace (B i)).re + ε i*(trace K).re)) l (𝓝 0) := by
    convert (tendsto_const_nhds.mul (hleak.add (hε.mul_const (trace K).re))).add
      (((hε.mul_const M).div_const δ).mul (htrace.add (hε.mul_const (trace K).re))) using 1
    simp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hmajor
  filter_upwards [hεpos] with i hi
  exact regularized_trace_remainder_uniform (hA i) (hB i) hi hm hmM hδ hKm hKM (hgap i)

section Graph
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
open SchurGraph

/-- The graph's already-proved kernel projector is the actual spectral kernel projector.
This identifies the analytic CFC estimate with the exact graph leakage formula. -/
theorem graph_spectral_kernel {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (h : ℝ) :
    K (S_posSemidef hF L h).isHermitian = supportedQ hF.isHermitian L h := by
  let hS := (S_posSemidef hF L h).isHermitian
  let Q := supportedQ hF.isHermitian L h
  have hQH : Qᴴ = Q := (supportedQ_posSemidef hF.isHermitian L h).isHermitian.eq
  have hSQ : S F L h * Q = 0 := S_mul_supportedQ hF.isHermitian L h
  have hKQ : K hS * Q = Q := by
    ext i j
    have hz : S F L h *ᵥ Q.col j = 0 := by
      rw [← col_mul_eq_mulVec_col, hSQ]
      rfl
    have he := K_fixes_kernel hS (Q.col j) hz
    exact congrFun he i
  have hQK : Q * K hS = K hS := by
    ext i j
    have hz : S F L h *ᵥ (K hS).col j = 0 := by
      rw [← col_mul_eq_mulVec_col, F_mul_K hS]
      rfl
    have he := supportedQ_fixes_kernel hF.isHermitian L h hL ((K hS).col j) hz
    exact congrFun he i
  have he := congrArg Matrix.conjTranspose hKQ
  simp only [conjTranspose_mul, hQH, K_hermitian] at he
  exact hQK.symm.trans he

/-- Actual graph specialization: joint h/epsilon trace error tends to zero under one
explicit uniform positive-spectrum floor. The graph rank, kernel, trace and leakage
identities are proved; the floor remains a stated premise in this theorem. -/
theorem tendsto_graph_trace_remainder {ι : Type*} {l : Filter ι}
    {F : Matrix a a ℂ} (hF : F.PosSemidef) (L : Matrix a b ℂ)
    (hL : K hF.isHermitian * L = 0)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ι → ℝ)
    {m M δ : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hδ : 0 < δ)
    (hNm : m • (1 : Matrix (a ⊕ b) (a ⊕ b) ℂ) ≤ N) (hNM : N ≤ M • 1)
    (hgap : ∀ i, ∀ x ∈ spectrum ℝ (S F L (h i)), x ≠ 0 → δ ≤ x)
    (hh : Tendsto h l (𝓝 0)) (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => (trace ((R F L (h i)+ε i • N) *
      (CFC.log (S F L (h i)+ε i • N) -
        (supportedLog (S F L (h i)) + Real.log (ε i) • supportedQ hF.isHermitian L (h i))))).re)
      l (𝓝 0) := by
  have hk (i : ι) := graph_spectral_kernel hF L hL (h i)
  have htrace : Tendsto (fun i => (trace (R F L (h i))).re) l (𝓝 (trace F).re) := by
    have hc : Tendsto (fun _ : ι => (trace F).re) l (𝓝 (trace F).re) := tendsto_const_nhds
    have he := hc.add ((hh.pow 2).mul_const (trace (C F L)).re)
    simpa only [trace_R, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using he
  have hleak : Tendsto (fun i =>
      (trace (R F L (h i) * K (S_posSemidef hF L (h i)).isHermitian)).re) l (𝓝 0) := by
    have hc : Tendsto (fun _ : ι => (2:ℝ)) l (𝓝 2) := tendsto_const_nhds
    have he := ((hc.mul (hh.pow 2)).mul ((coefficient_tendsto F L).comp hh))
    simpa only [hk, supported_exact_leakage, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Function.comp_apply, leakageCoefficient] using he
  have he := tendsto_regularized_trace_remainder
    (fun i => S F L (h i)) (fun i => R F L (h i)) N ε
    (fun i => S_posSemidef hF L (h i)) (fun i => R_posSemidef hF L (h i))
    hm hmM hδ hNm hNM hgap hεpos hε hleak htrace
  simpa only [hk] using he

end Graph

end C149.SingularLogLeakage
