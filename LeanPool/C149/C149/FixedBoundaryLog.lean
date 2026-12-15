/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.GraphEntropyExpansion

/-!
The logarithmic kernel-leakage coefficient for a fixed singular reference and faithful common noise.
-/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace C149.FixedBoundaryLog
open C149.SingularLogLeakage C149.GraphEntropyExpansion C149.SchurGraph C003B.QuantumEntropy
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a fixed singular reference and arbitrary faithful, noncommuting common
noise, the actual CFC-log Umegaki divergence has the source's kernel-leakage
coefficient at the logarithmic scale. -/
theorem fixed_common_noise_log_coefficient {A B N : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hN : N.PosDef) :
    Tendsto (fun ε : ℝ =>
      quantumRelEntropy (B+ε • N) (A+ε • N) / Real.log (1/ε))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (trace (B*K hA.isHermitian)).re) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  let Q : Matrix n n ℂ := K hA.isHermitian
  let q : ℝ := (trace (B*Q)).re
  let κ : ℝ := (trace N).re
  let β : ℝ := (trace B).re
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  obtain ⟨δ,hδ,hgap⟩ := psd_exists_spectral_floor hA
  let C : ℝ := noiseLogConstant m M
  let j (ε : ℝ) : ℝ := C*(q+ε*κ)+(ε*M/δ)*(β+ε*κ)
  let E (ε : ℝ) : ℝ :=
    (trace ((B+ε • N)*(CFC.log (A+ε • N)-
      (supportedLog A+Real.log ε • Q)))).re
  let H (ε : ℝ) : ℝ :=
    (trace ((B+ε • N)*CFC.log (B+ε • N))).re -
      (trace ((B+ε • N)*supportedLog A)).re -
      (ε*Real.log ε)*(trace (N*Q)).re
  let L (ε : ℝ) : ℝ := Real.log (1/ε)
  have he : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hep : ∀ᶠ ε in l, 0 < ε := self_mem_nhdsWithin
  have hL : Tendsto L l atTop := by
    simpa only [L, one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hj : Tendsto j l (𝓝 (C*q)) := by
    have h1 : Tendsto (fun ε : ℝ => q+ε*κ) l (𝓝 q) := by
      simpa using (tendsto_const_nhds (x := q)).add (he.mul_const κ)
    have h2 : Tendsto (fun ε : ℝ => β+ε*κ) l (𝓝 β) := by
      simpa using (tendsto_const_nhds (x := β)).add (he.mul_const κ)
    simpa only [zero_mul, zero_div, zero_mul, add_zero] using
      (h1.const_mul C).add (((he.mul_const M).div_const δ).mul h2)
  have hEu : ∀ᶠ ε in l, E ε ≤ C*q+1 := by
    filter_upwards [hep, hj.eventually_le_const (lt_add_one (C*q))] with ε hε hje
    have hb := regularized_trace_remainder_uniform hA hB hε hm hmM hδ hNm hNM hgap
    change |E ε| ≤ j ε at hb
    exact (le_abs_self _).trans (hb.trans hje)
  have hEl : ∀ᶠ ε in l, -(C*q+1) ≤ E ε := by
    filter_upwards [hep, hj.eventually_le_const (lt_add_one (C*q))] with ε hε hje
    have hb := regularized_trace_remainder_uniform hA hB hε hm hmM hδ hNm hNM hgap
    change |E ε| ≤ j ε at hb
    linarith [neg_abs_le (E ε)]
  have hE0 : Tendsto (fun ε => E ε / L ε) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hEl hEu hL
  have hBp : Tendsto (fun ε : ℝ => B+ε • N) l (𝓝 B) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := B)).add (he.smul (tendsto_const_nhds (x := N)))
  have hBH (ε : ℝ) : (B+ε • N).IsHermitian :=
    hB.isHermitian.add (hN.isHermitian.smul (IsSelfAdjoint.all ε))
  have hent := tendsto_entropy_trace hBp hBH hB.isHermitian
  have hpair := tendsto_real_trace (hBp.mul (tendsto_const_nhds (x := supportedLog A)))
  have hnoise := tendsto_noise_kernel_log (fun _ : ℝ => A)
    (fun _ => hA.isHermitian) hN.posSemidef (fun ε => ε) he
  have hH : Tendsto H l (𝓝 ((trace (B*CFC.log B)).re -
      (trace (B*supportedLog A)).re)) := by
    simpa [H, Q] using (hent.sub hpair).sub hnoise
  have hH0 : Tendsto (fun ε => H ε / L ε) l (𝓝 0) := hH.div_atTop hL
  have hlimit : Tendsto (fun ε => H ε / L ε - E ε / L ε + q) l (𝓝 q) := by
    simpa using (hH0.sub hE0).add (tendsto_const_nhds (x := q))
  change Tendsto (fun ε => quantumRelEntropy (B+ε • N) (A+ε • N) / L ε) l (𝓝 q)
  apply hlimit.congr'
  filter_upwards [hep, hL.eventually_gt_atTop (0:ℝ)] with ε hε hLp
  have hid := unnormalized_entropy_remainder A B N Q (supportedLog A) ε
  change quantumRelEntropy (B+ε • N) (A+ε • N) + q*Real.log ε =
    H ε - E ε at hid
  change _ = quantumRelEntropy (B+ε • N) (A+ε • N) / L ε
  have hlog : Real.log ε = -L ε := by simp [L, Real.log_inv]
  rw [hlog] at hid
  field_simp [ne_of_gt hLp]
  linarith


/-- DRE23 Section 2's literal fixed-endpoint convex regularization. The signal,
reference and faithful noise need not commute, and the source coefficient is
the actual kernel leakage of the unregularized reference. -/
theorem fixed_convex_log_coefficient {A B N : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hN : N.PosDef) :
    Tendsto (fun ε : ℝ =>
      quantumRelEntropy ((1-ε) • B+ε • N) ((1-ε) • A+ε • N) /
        Real.log (1/ε))
      (𝓝[Set.Ioi 0] 0)
      (𝓝 (trace (B*K hA.isHermitian)).re) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  let t (ε : ℝ) : ℝ := ε / (1-ε)
  let L (ε : ℝ) : ℝ := Real.log (1/ε)
  let Lt (ε : ℝ) : ℝ := Real.log (1/t ε)
  let q : ℝ := (trace (B*K hA.isHermitian)).re
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  have he : Tendsto (fun ε : ℝ => ε) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hep : ∀ᶠ ε in l, 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε in l, ε < 1 := he.eventually_lt_const (by norm_num)
  have ht : Tendsto t l (𝓝 0) := by
    have hd : Tendsto (fun ε : ℝ => 1-ε) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
    have hh := he.div hd (by norm_num : (1:ℝ) ≠ 0)
    convert hh using 1
    · norm_num
  have htp : ∀ᶠ ε in l, 0 < t ε := by
    filter_upwards [hep, hlt] with ε he hε
    exact div_pos he (sub_pos.mpr hε)
  have htWithin : Tendsto t l (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, htp⟩
  have hbase : Tendsto (fun ε => quantumRelEntropy (B+t ε • N) (A+t ε • N) / Lt ε)
      l (𝓝 q) := (fixed_common_noise_log_coefficient hA hB hN).comp htWithin
  have hL : Tendsto L l atTop := by
    simpa only [L, one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hLp : ∀ᶠ ε in l, 0 < L ε := hL.eventually_gt_atTop 0
  have hLt : Tendsto Lt l atTop := by
    simpa only [Function.comp_def, Lt, L] using hL.comp htWithin
  have hLtp : ∀ᶠ ε in l, 0 < Lt ε := hLt.eventually_gt_atTop 0
  have hone : Tendsto (fun ε : ℝ => 1-ε) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have hlogone : Tendsto (fun ε : ℝ => Real.log (1-ε)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hone
  have hlogratio : Tendsto (fun ε => Lt ε / L ε) l (𝓝 1) := by
    have hsmall := hlogone.div_atTop hL
    have hlim : Tendsto (fun ε => 1 + Real.log (1-ε) / L ε) l (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add hsmall
    apply hlim.congr'
    filter_upwards [hep, hlt, hLp] with ε he hε hle
    have hlogid : Lt ε = L ε + Real.log (1-ε) := by
      have hleft : 1/t ε = (1-ε)/ε := by
        dsimp [t]
        field_simp [ne_of_gt he, ne_of_gt (sub_pos.mpr hε)]
      change Real.log (1/t ε) = L ε + Real.log (1-ε)
      rw [hleft, Real.log_div (ne_of_gt (sub_pos.mpr hε)) (ne_of_gt he)]
      simp only [L, one_div, Real.log_inv]
      abel
    rw [hlogid]
    field_simp [ne_of_gt hle]
  have hfactor : Tendsto (fun ε => (1-ε) *
      (quantumRelEntropy (B+t ε • N) (A+t ε • N) / Lt ε) * (Lt ε / L ε))
      l (𝓝 q) := by
    convert (hone.mul hbase).mul hlogratio using 1
    ring_nf
  apply hfactor.congr'
  filter_upwards [hep, hlt, hLp, hLtp] with ε he hε hle htle
  have hscale (X : Matrix n n ℂ) : (1-ε) • (X+t ε • N) = (1-ε) • X+ε • N := by
    rw [smul_add, smul_smul]
    congr 1
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hε)]
  have hte : 0 < t ε := div_pos he (sub_pos.mpr hε)
  have hfaithB : (B+t ε • N).PosDef := common_noise_posDef hB hte hm hNm
  have hfaithA : (A+t ε • N).PosDef := common_noise_posDef hA hte hm hNm
  rw [← hscale B, ← hscale A,
    quantumRelEntropy_smul hfaithB hfaithA (sub_pos.mpr hε)]
  dsimp only [L]
  field_simp [ne_of_gt hle, ne_of_gt htle]

end C149.FixedBoundaryLog
