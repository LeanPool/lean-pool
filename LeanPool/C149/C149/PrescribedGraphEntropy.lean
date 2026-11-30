/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.GraphEntropyExpansion
public import LeanPool.C149.C149.SchurMarginal
public import LeanPool.C149.C149.KrausGraphNoise
public import Mathlib.Topology.Order.IntermediateValue

/-! Exact tuning of graph-state relative entropy and preservation of the helper marginal. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace C149.PrescribedGraphEntropy
open SchurGraph SingularLogLeakage GraphEntropyExpansion C003B.QuantumEntropy
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma tendsto_log_of_posDef {ι : Type*} {l : Filter ι}
    {A : ι → Matrix n n ℂ} {A₀ : Matrix n n ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hA₀ : A₀.PosDef)
    (hp : ∀ᶠ i in l, (A i).PosDef) :
    Tendsto (fun i => CFC.log (A i)) l (𝓝 (CFC.log A₀)) := by
  exact (CFC.continuousOn_log.continuousWithinAt
    ⟨hA₀.isHermitian.isSelfAdjoint,hA₀.isUnit⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hA,hp.mono fun i hi =>
        ⟨hi.isHermitian.isSelfAdjoint,hi.isUnit⟩⟩)

lemma tendsto_quantumRelEntropy {ι : Type*} {l : Filter ι}
    {A B : ι → Matrix n n ℂ} {A₀ B₀ : Matrix n n ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀))
    (hA₀ : A₀.PosDef) (hB₀ : B₀.PosDef)
    (hpA : ∀ᶠ i in l, (A i).PosDef) (hpB : ∀ᶠ i in l, (B i).PosDef) :
    Tendsto (fun i => quantumRelEntropy (A i) (B i)) l (𝓝 (quantumRelEntropy A₀ B₀)) := by
  exact tendsto_real_trace (hA.mul ((tendsto_log_of_posDef hA hA₀ hpA).sub
    (tendsto_log_of_posDef hB hB₀ hpB)))

/-- Positive kernel leakage forces the actual normalized faithful divergence to
infinity. The noncommuting logarithmic error is bounded, not presumed to vanish. -/
theorem fixed_kernel_leakage_diverges {A B N : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hN : N.PosDef)
    {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hq : 0 < (trace (B * K hA.isHermitian)).re) :
    Tendsto (fun ε : ℝ => quantumRelEntropy
      ((z₀+ε*(trace N).re)⁻¹ • (B+ε • N))
      ((z₀+ε*(trace N).re)⁻¹ • (A+ε • N))) (𝓝[Set.Ioi 0] 0) atTop := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  let q := (trace (B*K hA.isHermitian)).re
  let κ := (trace N).re
  let t (ε : ℝ) := (trace ((B+ε • N)*CFC.log (B+ε • N))).re -
    (trace ((B+ε • N)*supportedLog A)).re -
    (ε*Real.log ε)*(trace (N*K hA.isHermitian)).re
  obtain ⟨m,M,hm,hmM,hNm,hNM⟩ := faithful_noise_bounds hN
  obtain ⟨δ,hδ,hgap⟩ := psd_exists_spectral_floor hA
  let j (ε : ℝ) := noiseLogConstant m M*(q+ε*κ) +
    (ε*M/δ)*((trace B).re+ε*κ)
  have he : Tendsto (fun ε : ℝ => ε) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hep : ∀ᶠ ε in l, 0 < ε := self_mem_nhdsWithin
  have hb : Tendsto (fun ε : ℝ => B+ε • N) l (𝓝 B) := by
    simpa using tendsto_const_nhds.add (he.smul (tendsto_const_nhds (x := N)))
  have ht : Tendsto t l (𝓝 ((trace (B*CFC.log B)).re - (trace (B*supportedLog A)).re)) := by
    have hn := tendsto_noise_kernel_log (fun _ : ℝ => A)
      (fun _ => hA.isHermitian) hN.posSemidef (fun ε => ε) he
    simpa [t] using ((tendsto_entropy_trace hb
      (fun ε => hB.isHermitian.add (hN.isHermitian.smul (IsSelfAdjoint.all ε)))
      hB.isHermitian).sub (tendsto_real_trace (hb.mul tendsto_const_nhds))).sub hn
  have hj : Tendsto j l (𝓝 (noiseLogConstant m M*q)) := by
    have hc : Tendsto (fun _ : ℝ => q) l (𝓝 q) := tendsto_const_nhds
    have hκ : Tendsto (fun _ : ℝ => κ) l (𝓝 κ) := tendsto_const_nhds
    have hβ : Tendsto (fun _ : ℝ => (trace B).re) l (𝓝 (trace B).re) := tendsto_const_nhds
    simpa [j] using (tendsto_const_nhds.mul (hc.add (he.mul hκ))).add
      (((he.mul_const M).div_const δ).mul (hβ.add (he.mul hκ)))
  have hz : Tendsto (fun ε : ℝ => z₀+ε*κ) l (𝓝 z₀) := by
    simpa using (tendsto_const_nhds (x := z₀)).add (he.mul_const κ)
  have hlog : Tendsto (fun ε : ℝ => Real.log (1/ε)) l atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hlead : Tendsto (fun ε : ℝ => q*Real.log (1/ε)) l atTop :=
    hlog.const_mul_atTop hq
  have hlow : Tendsto (fun ε : ℝ => (t ε-j ε+q*Real.log (1/ε))*(z₀+ε*κ)⁻¹) l atTop :=
    ((ht.sub hj).add_atTop hlead).atTop_mul_pos (inv_pos.mpr hz₀) (hz.inv₀ hz₀.ne')
  apply tendsto_atTop_mono' l ?_ hlow
  filter_upwards [hep] with ε hε
  have hκ : 0 ≤ κ := (Complex.nonneg_iff.mp hN.posSemidef.trace_nonneg).1
  have hzpos : 0 < z₀+ε*κ := add_pos_of_pos_of_nonneg hz₀ (mul_nonneg hε.le hκ)
  have herr := regularized_trace_remainder_uniform hA hB hε hm hmM hδ hNm hNM hgap
  have heq := unnormalized_entropy_remainder A B N (K hA.isHermitian) (supportedLog A) ε
  have hraw : t ε-j ε+q*Real.log (1/ε) ≤ quantumRelEntropy (B+ε • N) (A+ε • N) := by
    have hu := (le_abs_self _).trans herr
    rw [one_div, Real.log_inv]
    change quantumRelEntropy (B+ε • N) (A+ε • N) + q*Real.log ε = t ε - _ at heq
    change _ ≤ j ε at hu
    linarith
  rw [quantumRelEntropy_smul (common_noise_posDef hB hε hm hNm)
    (common_noise_posDef hA hε hm hNm) (inv_pos.mpr hzpos)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hraw (inv_nonneg.mpr hzpos.le)

/-- Literal finite-dimensional trace norm Tr sqrt(X*X). -/
def traceNorm (X : Matrix n n ℂ) : ℝ := (trace (cfc Real.sqrt (Xᴴ*X))).re

lemma tendsto_traceNorm_zero {ι : Type*} {l : Filter ι}
    {X : ι → Matrix n n ℂ} (hX : Tendsto X l (𝓝 0)) :
    Tendsto (fun i => traceNorm (X i)) l (𝓝 0) := by
  have hg : Tendsto (fun i => (X i)ᴴ*X i) l (𝓝 0) := by
    simpa using (((continuous_id.matrix_conjTranspose).tendsto (0 : Matrix n n ℂ)).comp hX).mul hX
  have hc := tendsto_cfc_continuous hg
    (fun i => (posSemidef_conjTranspose_mul_self (X i)).isHermitian)
    (isHermitian_zero (n := n)) Real.continuous_sqrt
  simpa [traceNorm] using tendsto_real_trace hc

section Graph
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Relative entropy of the two normalized graph states with common regularization. -/
def graphEntropy (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ℝ) : ℝ :=
  quantumRelEntropy
    ((graphNormalizer F L N h ε)⁻¹ • (R F L h+ε • N))
    ((graphNormalizer F L N h ε)⁻¹ • (S F L h+ε • N))

omit [DecidableEq a] [DecidableEq b] in
lemma graphNormalizer_tendsto {ι : Type*} {l : Filter ι}
    (F : Matrix a a ℂ) (L : Matrix a b ℂ) (N : Matrix (a ⊕ b) (a ⊕ b) ℂ)
    {h ε : ι → ℝ} {h₀ ε₀ : ℝ} (hh : Tendsto h l (𝓝 h₀))
    (hε : Tendsto ε l (𝓝 ε₀)) :
    Tendsto (fun i => graphNormalizer F L N (h i) (ε i)) l
      (𝓝 (graphNormalizer F L N h₀ ε₀)) := by
  exact (tendsto_const_nhds.add ((hh.pow 2).mul_const _)).add (hε.mul_const _)

/-- Literal Umegaki entropy is continuous at each faithful regularization parameter. -/
theorem continuousOn_graphEntropy {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (h : ℝ) :
    ContinuousOn (graphEntropy F L N h) (Set.Ioi 0) := by
  intro ε hε
  have he : Tendsto (fun x : ℝ => x) (𝓝[Set.Ioi 0] ε) (𝓝 ε) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz := graphNormalizer_tendsto F L N (h := fun _ => h) tendsto_const_nhds he
  have hz0 := graphNormalizer_pos hF L hN.posSemidef hu h hε.le
  have hR : Tendsto (fun e : ℝ => R F L h+e • N) (𝓝[Set.Ioi 0] ε) (𝓝 (R F L h+ε • N)) :=
    tendsto_const_nhds.add (he.smul tendsto_const_nhds)
  have hS : Tendsto (fun e : ℝ => S F L h+e • N) (𝓝[Set.Ioi 0] ε) (𝓝 (S F L h+ε • N)) :=
    tendsto_const_nhds.add (he.smul tendsto_const_nhds)
  have hRp := (graph_regularized_faithful_pair hF L hu hN h hε).1.1
  have hSp := (graph_regularized_faithful_pair hF L hu hN h hε).2.1
  have hpos : ∀ᶠ e in 𝓝[Set.Ioi 0] ε, 0 < e := self_mem_nhdsWithin
  apply tendsto_quantumRelEntropy ((hz.inv₀ hz0.ne').smul hR)
    ((hz.inv₀ hz0.ne').smul hS) hRp hSp
  · exact hpos.mono fun e he => (graph_regularized_faithful_pair hF L hu hN h he).1.1
  · exact hpos.mono fun e he => (graph_regularized_faithful_pair hF L hu hN h he).2.1

/-- Fixed nonzero graph signal gives a genuine infinite-divergence endpoint. -/
theorem graphEntropy_tendsto_atTop {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef)
    (h : ℝ) (hh : h ≠ 0) (hC : C F L ≠ 0) :
    Tendsto (graphEntropy F L N h) (𝓝[Set.Ioi 0] 0) atTop := by
  have hq : 0 < (trace (R F L h*K (S_posSemidef hF L h).isHermitian)).re := by
    have hl := leakage_pos hF L h hh hC
    simpa only [graph_spectral_kernel hF L hL, leakage, supported_exact_leakage, exact_leakage]
      using hl
  have hz : 0 < (trace F).re+h^2*(trace (C F L)).re :=
    add_pos_of_pos_of_nonneg hu (mul_nonneg (sq_nonneg h)
      (Complex.nonneg_iff.mp (C_posSemidef hF L).trace_nonneg).1)
  exact fixed_kernel_leakage_diverges (S_posSemidef hF L h) (R_posSemidef hF L h) hN hz hq

/-- The literal diagonal path epsilon=h has vanishing input information. -/
theorem graphEntropy_diagonal_tendsto_zero {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) :
    Tendsto (fun h : ℝ => graphEntropy F L N h h) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hex := tendsto_graph_entropy_expansion hF L hL hu hN (fun h => h) (fun h => h)
    hh self_mem_nhdsWithin hh
  have hmul : Tendsto (fun h : ℝ => h*Real.log h) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using (Real.continuous_mul_log.tendsto 0).comp hh
  have hsq : Tendsto (fun h : ℝ => h^2*Real.log (1/h)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    convert (hh.mul hmul).neg using 1
    · funext h
      simp only [one_div,Real.log_inv]
      ring
    · norm_num
  have hz : Tendsto (fun h : ℝ => graphNormalizer F L N h h)
      (𝓝[Set.Ioi 0] 0) (𝓝 (trace F).re) := by
    simpa [graphNormalizer] using graphNormalizer_tendsto F L N hh hh
  have hc : Tendsto (fun h : ℝ => 2*leakageCoefficient F L h / graphNormalizer F L N h h)
      (𝓝[Set.Ioi 0] 0) (𝓝 (2*(trace (C F L)).re/(trace F).re)) :=
    ((coefficient_tendsto F L).mono_left nhdsWithin_le_nhds).const_mul 2 |>.div hz hu.ne'
  have hlead : Tendsto (fun h : ℝ =>
      ((trace (R F L h*supportedQ hF.isHermitian L h)).re / graphNormalizer F L N h h)*
        Real.log (1/h)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have he := hc.mul hsq
    simp only [mul_zero] at he
    convert he using 1
    funext h
    simp only [supported_exact_leakage,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,leakageCoefficient]
    ring
  simpa only [sub_add_cancel,zero_add,graphEntropy] using hex.add hlead

/-- IVT tunes the actual divergence exactly below the explicit epsilon=h path.
No strict monotonicity, joint convexity or unique-root premise is used. -/
theorem exists_exact_graph_entropy {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (hC : C F L ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    ∀ᶠ h : ℝ in 𝓝[Set.Ioi 0] 0,
      ∃ ε : ℝ, 0 < ε ∧ ε < h ∧ graphEntropy F L N h ε = x := by
  have hsmall := (graphEntropy_diagonal_tendsto_zero hF L hL hu hN).eventually
    (gt_mem_nhds hx)
  filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hsmall
  have hdiv := graphEntropy_tendsto_atTop hF L hL hu hN h hh.ne' hC
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hep : ∀ᶠ ε : ℝ in 𝓝[Set.Ioi 0] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨r,hr0,hrh,hxr⟩ := (hep.and
    ((he.eventually (gt_mem_nhds hh)).and (hdiv.eventually_gt_atTop x))).exists
  have hc := (continuousOn_graphEntropy hF L hu hN h).mono
    (show Set.Icc r h ⊆ Set.Ioi 0 from fun z hz => hr0.trans_le hz.1)
  obtain ⟨ε,hε,hroot⟩ := intermediate_value_Ioo' hrh.le hc ⟨hsmall,hxr⟩
  exact ⟨ε,hr0.trans hε.1,hε.2,hroot⟩

/-- An actual chosen graph tuning, defined everywhere and exact for small positive h. -/
def chosenEpsilon (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (x h : ℝ) : ℝ := by
  classical
  exact if he : ∃ ε : ℝ, 0 < ε ∧ ε < h ∧ graphEntropy F L N h ε = x
  then he.choose else h

theorem chosenEpsilon_spec {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (hC : C F L ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    ∀ᶠ h : ℝ in 𝓝[Set.Ioi 0] 0,
      0 < chosenEpsilon F L N x h ∧ chosenEpsilon F L N x h < h ∧
        graphEntropy F L N h (chosenEpsilon F L N x h) = x := by
  filter_upwards [exists_exact_graph_entropy hF L hL hu hN hC hx] with h hh
  simpa only [chosenEpsilon,dite_eq_left hh] using hh.choose_spec

theorem chosenEpsilon_tendsto_zero {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (hC : C F L ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (chosenEpsilon F L N x) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hs := chosenEpsilon_spec hF L hL hu hN hC hx
  exact squeeze_zero' (hs.mono fun h hh => hh.1.le)
    (hs.mono fun h hh => hh.2.1.le) (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- The normalized regularized graph state built from `R`. -/
def graphRho (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ℝ) : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  (graphNormalizer F L N h ε)⁻¹ • (R F L h+ε • N)

/-- The normalized regularized graph state built from `S`. -/
def graphSigma (F : Matrix a a ℂ) (L : Matrix a b ℂ)
    (N : Matrix (a ⊕ b) (a ⊕ b) ℂ) (h ε : ℝ) : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  (graphNormalizer F L N h ε)⁻¹ • (S F L h+ε • N)

/-- The actual chosen states coalesce as matrices. No singular pair is a sequence member. -/
theorem prescribed_states_coalesce {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (hC : C F L ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun h : ℝ => graphRho F L N h (chosenEpsilon F L N x h) -
      graphSigma F L N h (chosenEpsilon F L N x h)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he := chosenEpsilon_tendsto_zero hF L hL hu hN hC hx
  have hz : Tendsto (fun h : ℝ => graphNormalizer F L N h (chosenEpsilon F L N x h))
      (𝓝[Set.Ioi 0] 0) (𝓝 (trace F).re) := by
    simpa [graphNormalizer] using graphNormalizer_tendsto F L N hh he
  have hR := ((continuous_R F L).tendsto 0).comp hh
  have hS := ((continuous_S F L).tendsto 0).comp hh
  have hdiff := (((hz.inv₀ hu.ne').smul (hR.add (he.smul (tendsto_const_nhds (x := N))))).sub
    ((hz.inv₀ hu.ne').smul (hS.add (he.smul (tendsto_const_nhds (x := N))))))
  simpa only [graphRho, graphSigma, zero_smul, add_zero, R_zero_eq_S_zero, sub_self,
    Function.comp_def] using hdiff

/-- The actual chosen pair converges in the literal trace norm. -/
theorem prescribed_traceNorm_tendsto_zero {F : Matrix a a ℂ} (hF : F.PosSemidef)
    (L : Matrix a b ℂ) (hL : K hF.isHermitian * L = 0) (hu : 0 < (trace F).re)
    {N : Matrix (a ⊕ b) (a ⊕ b) ℂ} (hN : N.PosDef) (hC : C F L ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun h : ℝ => traceNorm (graphRho F L N h (chosenEpsilon F L N x h) -
      graphSigma F L N h (chosenEpsilon F L N x h))) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
  tendsto_traceNorm_zero (prescribed_states_coalesce hF L hL hu hN hC hx)

end Graph

section Helper
variable {a b d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Nonempty d] in
lemma pack_fixed_injective (k : d) : Function.Injective (fun i : a ⊕ b => pack (i,k)) := by
  intro i j hij
  cases i <;> cases j <;> simp_all [pack]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [DecidableEq d] in
/-- Finite system partial trace of a faithful state is faithful on the actual helper. -/
theorem helperMarginal_posDef
    {X : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ} (hX : X.PosDef) :
    (helperMarginal X).PosDef := by
  have hp (k : d) : (X.submatrix (fun i => pack (i,k)) (fun i => pack (i,k))).PosDef :=
    hX.submatrix (pack_fixed_injective k)
  have he : helperMarginal X = ∑ k : d,
      X.submatrix (fun i => pack (i,k)) (fun i => pack (i,k)) := by
    ext i j
    simp only [helperMarginal,Matrix.sum_apply,submatrix_apply]
  rw [he]
  simpa using
    posDef_sum (Finset.univ_nonempty (α := d)) (fun k _ => hp k)

omit [DecidableEq a] [DecidableEq b] [DecidableEq d] [Nonempty d] in
lemma helperMarginal_trace
    (X : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ) :
    trace (helperMarginal X) = trace X := by
  change (∑ i : a ⊕ b, ∑ k : d, X (pack (i,k)) (pack (i,k))) = _
  have hp : (pack : (a ⊕ b) × d → (a × d) ⊕ (b × d)) = Equiv.sumProdDistrib a b d := by
    funext p
    rcases p with ⟨i,k⟩
    cases i <;> rfl
  simpa only [Fintype.sum_prod_type,trace,diag,hp] using
    Equiv.sum_comp (Equiv.sumProdDistrib a b d) (fun i => X i i)

/-- The literal chosen graph pair has exactly prescribed information, actual
faithful trace-one states, and one common faithful trace-one helper marginal. -/
theorem prescribed_equal_helper_states
    {F : Matrix (a × d) (a × d) ℂ} (hF : F.PosSemidef)
    (L : Matrix (a × d) (b × d) ℂ) (hL : K hF.isHermitian * L = 0)
    (hu : 0 < (trace F).re)
    {N : Matrix ((a × d) ⊕ (b × d)) ((a × d) ⊕ (b × d)) ℂ} (hN : N.PosDef)
    (hC : C F L ≠ 0)
    (hnull : ∀ i : a, ∀ j : b, ∑ k : d, (F*L) (i,k) (j,k) = 0)
    {x : ℝ} (hx : 0 < x) :
    ∀ᶠ h : ℝ in 𝓝[Set.Ioi 0] 0,
      let ε := chosenEpsilon F L N x h
      IsFaithfulDensity (graphRho F L N h ε) ∧
      IsFaithfulDensity (graphSigma F L N h ε) ∧
      quantumRelEntropy (graphRho F L N h ε) (graphSigma F L N h ε) = x ∧
      helperMarginal (graphRho F L N h ε) = helperMarginal (graphSigma F L N h ε) ∧
      IsFaithfulDensity (helperMarginal (graphRho F L N h ε)) := by
  filter_upwards [chosenEpsilon_spec hF L hL hu hN hC hx] with h hh
  obtain ⟨hR,hS⟩ := graph_regularized_faithful_pair hF L hu hN h hh.1
  refine ⟨hR,hS,hh.2.2,?_,?_⟩
  · exact (common_regularization_equal_helperMarginal hF.isHermitian L h _ _ N hnull).symm
  · exact ⟨helperMarginal_posDef hR.1, (helperMarginal_trace _).trans hR.2⟩


end Helper
end C149.PrescribedGraphEntropy
