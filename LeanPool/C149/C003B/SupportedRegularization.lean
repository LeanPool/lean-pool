/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.GraphEntropyExpansion

/-!
# Faithful regularization of supported pairs

For a fixed pair with zero kernel leakage, adding common faithful noise and
then normalizing gives convergence of quantum relative entropy.
-/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace C003B.SupportedRegularization
open QuantumEntropy C149.SingularLogLeakage C149.GraphEntropyExpansion C149.SchurGraph
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The finite-divergence support condition is stated as exactly zero positive
kernel leakage. The value at zero in the literal CFC logarithm is its supported
zero extension; it is used only under this support condition. -/
def KernelSupported (A B : Matrix n n ℂ) (hB : B.PosSemidef) : Prop :=
  (trace (A*K hB.isHermitian)).re = 0

/-- Genuine common faithful-noise regularization of a fixed supported singular
pair. Neither matrix need be faithful and the noise need not commute with either.
The proof uses the proved logarithmic remainder, entropy-trace continuity and
epsilon log epsilon limit, rather than assuming lower semicontinuity or DPI. -/
theorem tendsto_quantumRelEntropy_common_noise {ι : Type*} {l : Filter ι}
    {A B N : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hN : N.PosDef)
    (hsupp : KernelSupported A B hB) (ε : ι → ℝ)
    (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => quantumRelEntropy (A+ε i • N) (B+ε i • N)) l
      (𝓝 (quantumRelEntropy A B)) := by
  change (trace (A*K hB.isHermitian)).re = 0 at hsupp
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  obtain ⟨δ,hδ,hgap⟩ := psd_exists_spectral_floor hB
  have hAe : Tendsto (fun i => A+ε i • N) l (𝓝 A) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x:=A)).add (hε.smul (tendsto_const_nhds (x:=N)))
  have hAH (i : ι) : (A+ε i • N).IsHermitian :=
    hA.isHermitian.add (hN.isHermitian.smul (IsSelfAdjoint.all _))
  have hent := tendsto_entropy_trace hAe hAH hA.isHermitian
  have hpair := tendsto_real_trace (hAe.mul
    (tendsto_const_nhds (x:=supportedLog B)))
  have hnoise := tendsto_noise_kernel_log (fun _ : ι => B)
    (fun _ => hB.isHermitian) hN.posSemidef ε hε
  have hleak : Tendsto (fun _ : ι => (trace (A*K hB.isHermitian)).re) l (𝓝 0) := by
    simpa only [hsupp] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0:ℝ)) l (𝓝 0))
  have herr := tendsto_regularized_trace_remainder (fun _ : ι => B) (fun _ : ι => A)
    N ε (fun _ => hB) (fun _ => hA) hm hmM hδ hNm hNM (fun _ => hgap)
    hεpos hε hleak (tendsto_const_nhds (x:=(trace A).re))
  have he := ((hent.sub hpair).sub hnoise).sub herr
  have hfun (i : ι) :
      quantumRelEntropy (A+ε i • N) (B+ε i • N) =
        (trace ((A+ε i • N)*CFC.log (A+ε i • N))).re -
        (trace ((A+ε i • N)*supportedLog B)).re -
        (ε i*Real.log (ε i))*(trace (N*K hB.isHermitian)).re -
        (trace ((A+ε i • N)*(CFC.log (B+ε i • N)-
          (supportedLog B+Real.log (ε i) • K hB.isHermitian)))).re := by
    simpa only [KernelSupported,hsupp,zero_mul,add_zero] using
      unnormalized_entropy_remainder B A N (K hB.isHermitian) (supportedLog B) (ε i)
  simp only [sub_zero] at he
  have hlim : (trace (A*CFC.log A)).re - (trace (A*supportedLog B)).re =
      quantumRelEntropy A B := by
    simp only [quantumRelEntropy,PositiveTrace.rTr,matrixLog,supportedLog,CFC.log,
      Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [hlim] at he
  exact he.congr' (Eventually.of_forall fun i => (hfun i).symm)


/-- Normalized common faithful regularization. For density endpoints and density
noise these are faithful density pairs with exactly the original shared marginal
whenever the noise has that marginal. The convergence itself needs no trace
normalization premise and retains the precise zero-kernel-leakage hypothesis. -/
theorem tendsto_quantumRelEntropy_normalized_common_noise {ι : Type*} {l : Filter ι}
    {A B N : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hN : N.PosDef)
    (hsupp : KernelSupported A B hB) (ε : ι → ℝ)
    (hεpos : ∀ᶠ i in l, 0 < ε i) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => quantumRelEntropy
      ((1+ε i)⁻¹ • (A+ε i • N)) ((1+ε i)⁻¹ • (B+ε i • N))) l
      (𝓝 (quantumRelEntropy A B)) := by
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  have hc : Tendsto (fun i => (1+ε i)⁻¹) l (𝓝 (1:ℝ)) := by
    simpa only [add_zero,inv_one] using
      ((tendsto_const_nhds (x:=(1:ℝ))).add hε).inv₀ (by norm_num)
  have h := hc.mul (tendsto_quantumRelEntropy_common_noise hA hB hN hsupp ε hεpos hε)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hεpos] with i hi
  exact (quantumRelEntropy_smul (common_noise_posDef hA hi hm hNm)
    (common_noise_posDef hB hi hm hNm) (inv_pos.mpr (by linarith))).symm

omit [Fintype n] [DecidableEq n] in
/-- The actual normalized regularizers are faithful for every positive parameter. -/
lemma normalized_common_noise_posDef {A N : Matrix n n ℂ}
    (hA : A.PosSemidef) (hN : N.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ((1+ε)⁻¹ • (A+ε • N)).PosDef := by
  exact ((hN.smul hε).posSemidef_add hA).smul
    (inv_pos.mpr (by linarith))


end C003B.SupportedRegularization
