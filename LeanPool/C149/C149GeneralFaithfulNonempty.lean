/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149FaithfulExactNonempty
public import LeanPool.C149.C149FaithfulProfileDomain
public import LeanPool.C149.C149DRE41TwoLabelFixedModel

/-! Genuine faithful exact-input witnesses for every finite faithful complex
helper and every finite nonnegative input. The construction uses Bernoulli
label products of the literal helper; a full spectral realization proves the
ordinary Umegaki identity without imposing any diagonal-helper restriction. -/

@[expose] public section


noncomputable section
open Matrix Unitary
open scoped MatrixOrder ComplexOrder

namespace C149.GeneralFaithfulNonempty
open C003B.QuantumEntropy
open C149.DRE41.PhysicalWitness C149.DRE41.TwoLabelFixedModel
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.FaithfulProfileDomain
open C149.DRE44.QubitPhysicalProfileLower C149.DRE44.FaithfulExactNonempty

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A binary product with the actual, possibly nondiagonal complex helper. -/
def bernoulliProduct (tau : Matrix H H ℂ) (r : ℝ) :
    Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  blockState (r • tau) ((1-r) • tau)

lemma spectralState_smul (U : unitary (Matrix H H ℂ)) (w : H → ℝ) (r : ℝ) :
    r • spectralState U w = spectralState U (fun i => r*w i) := by
  have hd : realDiagonal (fun i => r*w i) = r • realDiagonal w := by
    ext i j
    by_cases hij : i=j <;> simp [realDiagonal,hij,Complex.real_smul]
  rw [spectralState,spectralState,hd]
  exact (((conjStarAlgAut ℂ (Matrix H H ℂ) U).toAlgEquiv.toLinearMap).restrictScalars
    ℝ).map_smul r _ |>.symm

lemma bernoulliProduct_spectral (U : unitary (Matrix H H ℂ)) (w : H → ℝ) (r : ℝ) :
    bernoulliProduct (spectralState U w) r =
      spectralState (blockUnitary U U)
        (Sum.elim (fun i => r*w i) (fun i => (1-r)*w i)) := by
  rw [bernoulliProduct,spectralState_smul,spectralState_smul,block_spectral]

omit [DecidableEq H] in
lemma bernoulliProduct_faithful (tau : Matrix H H ℂ) (htau : tau.PosDef)
    (htauTrace : trace tau = 1) (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    FaithfulWithMarginal (bernoulliProduct tau r) tau := by
  classical
  let hH := htau.isHermitian
  have hs : tau = spectralState hH.eigenvectorUnitary hH.eigenvalues :=
    hH.spectral_theorem
  have hp : (bernoulliProduct tau r).PosDef := by
    rw [hs,bernoulliProduct_spectral]
    apply spectralState_posDef
    intro i
    cases i with
    | inl i => exact mul_pos hr (htau.eigenvalues_pos i)
    | inr i => exact mul_pos (sub_pos.mpr hr1) (htau.eigenvalues_pos i)
  have hm : C149.DRE41.PhysicalWitness.helperMarginal (bernoulliProduct tau r)=tau := by
    rw [bernoulliProduct,helperMarginal_blockState,← add_smul]
    simp
  refine ⟨hp,?_,hm⟩
  rw [bernoulliProduct,trace_blockState,← Matrix.trace_add,← add_smul]
  simpa using htauTrace

/-- The actual complex-helper product divergence is exactly the binary
divergence, proved through ordinary full-matrix spectral Umegaki. -/
lemma bernoulliProduct_half_relativeEntropy
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    quantumRelEntropy (bernoulliProduct tau (1/2)) (bernoulliProduct tau s) =
      (1/2:ℝ)*(Real.log (1/2:ℝ)-Real.log s) +
        (1/2:ℝ)*(Real.log (1/2:ℝ)-Real.log (1-s)) := by
  let hH := htau.isHermitian
  let w := hH.eigenvalues
  have hw (i : H) : 0 < w i := htau.eigenvalues_pos i
  have ht : tau = spectralState hH.eigenvectorUnitary w := hH.spectral_theorem
  have hsum : ∑ i, w i=1 := by
    have hh := congrArg Complex.re htauTrace
    rw [ht,trace_spectralState] at hh
    simpa using hh
  rw [ht,bernoulliProduct_spectral,bernoulliProduct_spectral,
    quantumRelEntropy_spectralState]
  · rw [Fintype.sum_sum_type]
    have hhalf : (1-(1/2:ℝ))=1/2 := by norm_num
    rw [hhalf]
    have hterm (i : H) (t : ℝ) (ht : 0<t) :
        (1/2*w i)*Real.log ((1/2*w i)/(t*w i)) =
          ((1/2)*(Real.log (1/2:ℝ)-Real.log t))*w i := by
      rw [Real.log_div (mul_pos (by norm_num) (hw i)).ne' (mul_pos ht (hw i)).ne',
        Real.log_mul (by norm_num : (1/2:ℝ) ≠ 0) (hw i).ne',
        Real.log_mul ht.ne' (hw i).ne']
      ring
    change (∑ i, (1/2*w i)*Real.log ((1/2*w i)/(s*w i))) +
      (∑ i, (1/2*w i)*Real.log ((1/2*w i)/((1-s)*w i))) = _
    simp_rw [hterm _ s hs,hterm _ (1-s) (sub_pos.mpr hs1)]
    rw [← Finset.mul_sum,← Finset.mul_sum,hsum]
    ring
  · intro i
    cases i <;> dsimp <;> exact mul_pos (by norm_num) (hw _)
  · intro i
    cases i with
    | inl i => exact mul_pos hs (hw i)
    | inr i => exact mul_pos (sub_pos.mpr hs1) (hw i)

/-- Every finite nonnegative exact input occurs at faithful physical inputs,
with the literal full complex helper. In particular x=0 is an actual pair. -/
theorem faithful_exact_witness
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ P : PSDPair H, P.comparison.PosDef ∧ P.reference.PosDef ∧
      C003B.TracialBinaryCQ.helperMarginal P.comparison=tau ∧
      C003B.TracialBinaryCQ.helperMarginal P.reference=tau ∧
      extendedInputCost P=(x:EReal) := by
  obtain ⟨hs,_,hs1⟩ := exactParameter_bounds x hx
  have hR := bernoulliProduct_faithful tau htau htauTrace (1/2) (by norm_num) (by norm_num)
  have hS := bernoulliProduct_faithful tau htau htauTrace (exactParameter x) hs hs1
  have he : quantumRelEntropy (bernoulliProduct tau (1/2))
      (bernoulliProduct tau (exactParameter x))=x :=
    (bernoulliProduct_half_relativeEntropy tau htau htauTrace _ hs hs1).trans
      (half_binary_entropy_exact x hx)
  obtain ⟨P,hP,_,_⟩ := C149.DRE44.FaithfulProfileDomain.faithful_exact_admissible
    tau .exact _ _ hR hS x he
  exact ⟨P,hP.2.1,hP.2.2,hP.1.1,hP.1.2.1,hP.1.2.2⟩

/-- Exact and budget faithful domains are genuinely nonempty for any finite
nonnegative requested input, uniformly over all faithful complex helpers. -/
theorem faithful_nonempty
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    (faithfulAdmissiblePairs tau mode x).Nonempty := by
  obtain ⟨P,hR,hS,hmR,hmS,he⟩ := faithful_exact_witness tau htau htauTrace x hx
  refine ⟨P,⟨⟨hmR,hmS,?_⟩,hR,hS⟩⟩
  cases mode with
  | exact => exact he
  | budget => exact he.le

theorem supported_nonempty
    (tau : Matrix H H ℂ) (htau : tau.PosDef) (htauTrace : trace tau = 1)
    (mode : InputMode) (x : ℝ) (hx : 0 ≤ x) :
    (admissiblePairs tau mode x).Nonempty := by
  obtain ⟨P,hP⟩ := faithful_nonempty tau htau htauTrace mode x hx
  exact ⟨P,hP.1⟩

end C149.GeneralFaithfulNonempty
