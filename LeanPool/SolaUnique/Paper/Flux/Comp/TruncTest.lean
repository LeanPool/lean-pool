/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Flux.Comp.Homogeneous
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
import LeanPool.SolaUnique.Paper.Flux.LEq2
import LeanPool.SolaUnique.Library.Capacity.Representative.Obstacle
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Common.Sobolev.NormIntegrals
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.ZeroCritical
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.ZeroTrace

/-! # Comp: Trunc Test -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

/-- A zero-trace function has a quasi-continuous representative of its zero extension
that vanishes pointwise on the complement, including the boundary. -/
private theorem zero_trace_qc {n : ℕ} (hn : 0 < n) {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {B : TopologicalSpace.Opens (Fin n → ℝ)} (w : zeroTraceSubspace B p) :
    ∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p Set.univ f ∧
      f =ᵐ[volume] (B : Set (Fin n → ℝ)).indicator ⇑(w : SobolevSpace B p).value ∧
      ∀ x ∉ (B : Set (Fin n → ℝ)), f x = 0 := by
  obtain ⟨Z, hZ⟩ := exists_zeroExtension B p
  obtain ⟨g, -, hg, -⟩ := Capacity.exists_preciseRep hn hp (Z w)
  obtain ⟨φ, z, hz, hzlim⟩ := exists_tendsto_smoothTest B p w
  have hrep (j : ℕ) : IsQuasiContinuousRep p (Z (z j)) (φ j) := by
    refine Capacity.PR5_rep_of_continuous (hz j).1.continuous ?_
    have he := Capacity.PR5_indicator_ae B.isOpen.measurableSet (hz j).2.2.2.1
    rw [Set.indicator_eq_self.2 ((subset_tsupport _).trans (hz j).2.2.1)] at he
    exact ((hZ (z j)).1.trans he).symm
  obtain ⟨k, _, hqe⟩ := Capacity.exists_subseq_qe_tendsto hn hp
    ((Z.continuous.tendsto w).comp hzlim) hg hrep
  let f := (B : Set (Fin n → ℝ)).indicator g
  let E := {x | x ∈ Set.univ ∧ ¬ Tendsto (fun j => φ (k j) x) atTop (𝓝 (g x))}
  refine ⟨f, ?_, ?_, fun x hx => Set.indicator_of_notMem hx _⟩
  · intro ε hε
    obtain ⟨U, hU, hUcap, hgU⟩ := hg.1 (ε / 2) (half_pos hε)
    have hcap : capacity p E < ENNReal.ofReal (ε / 2) := by
      rw [show capacity p E = 0 from hqe]
      exact ENNReal.ofReal_pos.mpr (half_pos hε)
    rw [Capacity.wholeCap_eq_iInf_open hp E] at hcap
    obtain ⟨V, hcap⟩ := iInf_lt_iff.mp hcap
    obtain ⟨hV, hcap⟩ := iInf_lt_iff.mp hcap
    obtain ⟨hEV, hVcap⟩ := iInf_lt_iff.mp hcap
    refine ⟨U ∪ V, hU.union hV, ?_, ?_⟩
    · calc
        _ ≤ capacity p U + capacity p V := capacity_union_le hp U V
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hUcap hVcap
        _ = _ := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    · refine (hgU.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).congr ?_
      intro x hx
      by_cases hB : x ∈ (B : Set (Fin n → ℝ))
      · exact Set.indicator_of_mem hB _
      · have hxE : x ∉ E := fun he => hx.2 (Or.inr (hEV he))
        have hlim : Tendsto (fun j => φ (k j) x) atTop (𝓝 (g x)) := by
          by_contra ht
          exact hxE ⟨Set.mem_univ _, ht⟩
        have hzero (j : ℕ) : φ (k j) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hs => hB ((hz (k j)).2.2.1 hs))
        have hg0 : g x = 0 := tendsto_nhds_unique hlim
          (by simpa only [hzero] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
        rw [show f x = 0 from Set.indicator_of_notMem hB _, hg0]
  · filter_upwards [hg.2.trans (hZ w).1] with x hx
    by_cases hB : x ∈ (B : Set (Fin n → ℝ))
    · rw [show f x = g x from Set.indicator_of_mem hB _, hx]
    · rw [show f x = 0 from Set.indicator_of_notMem hB _, Set.indicator_of_notMem hB]

/-- `lem:comp#trunc-test`: the truncated difference is an admissible
zero-trace test, its gradient energy is at most `t m_j(B_R) / ν`, and the critical Sobolev
estimate uses one constant for all radii. -/
theorem lem_comp.trunc_test (n : ℕ) (p : ℝ) (hp : 2 < p) (hpn : p < n) :
    letI : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (ν Λ : ℝ) (Q : TopologicalSpace.Opens (Fin n → ℝ))
        (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
        (hb : SatisfiesCenteredStructure Q p hp hpn ν Λ b),
      ∀ (I : ℕ) (hI : 1 ≤ I) (mSeq : Fin I → ℕ → Radon.LocalSigned Q)
        (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ),
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq vSeq →
        (∀ i j, (mSeq i j).neg = 0) →
      ∀ (i : Fin I) (x₀ : Fin n → ℝ) (R : ℝ) (_hR : 0 < R)
        (hBQ : {y | len (y - x₀) ≤ R} ⊆ (Q : Set (Fin n → ℝ))) (j : ℕ)
        (Dv : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc Q p (one_lt_two.trans hp).le (vSeq i j) Dv →
      ∀ (h : (Fin n → ℝ) → ℝ) (Dh : (Fin n → ℝ) → (Fin n → ℝ)),
        let B := euclidBall x₀ R
        let μ := volume.restrict (B : Set (Fin n → ℝ))
        let w := fun x => vSeq i j x - h x
        MemSobolev B p (one_lt_two.trans hp).le h Dh →
        (∃ z ∈ zeroTraceSubspace B p, z.value =ᵐ[μ] fun x => h x - vSeq i j x) →
        IsLocalWeakSolution B p hp hpn b
          (IsCenteredField.mono (D := B) (fun y (hy : len (y - x₀) < R) => hBQ hy.le) ⟨ν, Λ,
              hb⟩) h .eq →
      ∀ (t : ℝ) (ht : 0 < t),
        let φ := fun x => trunc t ht (w x)
        ∃ Dφ : (Fin n → ℝ) → (Fin n → ℝ),
          MemSobolev B p (one_lt_two.trans hp).le φ Dφ ∧
          (∃ z ∈ zeroTraceSubspace B p, z.value =ᵐ[μ] φ) ∧
          MemLp φ ⊤ μ ∧
          Integrable (fun x => len (Dφ x) ^ p) μ ∧
          (∃ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p Set.univ f ∧
            f =ᵐ[volume] (B : Set (Fin n → ℝ)).indicator w ∧
            let A : Set Q := Subtype.val ⁻¹' (B : Set (Fin n → ℝ))
            let defect := fun x => dot (b x (Dv x) - b x (Dh x)) (Dφ x)
            let test := fun y : Q => trunc t ht (f y)
            Integrable defect μ ∧ IntegrableOn test A (mSeq i j).pos ∧
            ν * (∫ x, len (Dφ x) ^ p ∂μ) ≤ ∫ x, defect x ∂μ ∧
            (∫ x, defect x ∂μ) = (∫ y in A, test y ∂(mSeq i j).pos) ∧
            (∫ y in A, test y ∂(mSeq i j).pos) ≤ t * (mSeq i j).pos.real A) ∧
          MemLp φ (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) μ ∧
          eLpNorm φ (ENNReal.ofReal ((n : ℝ) * p / ((n : ℝ) - p))) μ ≤
            ENNReal.ofReal C * eLpNorm (fun x => len (Dφ x)) (ENNReal.ofReal p) μ := by
  let : Fact (1 ≤ p) := ⟨(one_lt_two.trans hp).le⟩
  have hp1 : 1 < p := one_lt_two.trans hp
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  obtain ⟨C₀, _, hC₀⟩ := sobolev_zero hn p hpn
  refine ⟨max C₀ 1, le_max_right _ _, ?_⟩
  intro ν Λ Q b hb I hI mSeq vSeq hL hpos i x₀ R hR hBQ j Dv hDv h Dh B μ w hh htr hsol t ht φ
  have hB : (B : Set (Fin n → ℝ)) ⊆ Q := fun y (hy : len (y - x₀) < R) => hBQ hy.le
  have hclB : closure (B : Set (Fin n → ℝ)) ⊆ Q :=
    (closure_minimal (fun y hy => le_of_lt (show len (y - x₀) < R from hy))
      (isClosed_le (continuous_len_sub x₀) continuous_const)).trans hBQ
  have hBb : Bornology.IsBounded (B : Set (Fin n → ℝ)) :=
    Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ R)
  obtain ⟨H, _, _, hHeq, hHuniq⟩ :=
    lem_comp.homogeneous Q p hp hpn b I hI mSeq vSeq hL i x₀ R hR hBQ j
  have hDh := (hHuniq h Dh hh htr hsol).2
  obtain ⟨z, hz, hzv⟩ := htr
  let W : zeroTraceSubspace B p := ⟨-z, Submodule.neg_mem _ hz⟩
  have hW : (W : SobolevSpace B p).value =ᵐ[μ] w := by
    change ⇑(-z.value) =ᵐ[μ] w
    filter_upwards [Lp.coeFn_neg z.value, hzv] with x hx hxz
    simp only [hx, Pi.neg_apply, hxz, w, neg_sub]
  have hv : MemSobolev B p hp1.le (vSeq i j) Dv :=
    ⟨hDv.1 B hBb.isCompact_closure hclB, hDv.2.1 B hBb.isCompact_closure hclB,
      hasWeakGradient_restrict hB hDv.2.2 Filter.EventuallyEq.rfl (ae_of_all _ fun _ _ => rfl)⟩
  have hsub : HasWeakGradient B w (fun x => Dv x - Dh x) := by
    exact (memSobolevLoc_sub hp1.le
      ⟨fun V _ hV => hv.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        fun V _ hV => hv.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        hv.2.2⟩
      ⟨fun V _ hV => hh.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        fun V _ hV => hh.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        hh.2.2⟩).2.2
  have hWgrad : (fun x => WithLp.ofLp ((W : SobolevSpace B p).grad x)) =ᵐ[μ]
      fun x => Dv x - Dh x := by
    have hG := (memSobolevLoc_of_sobolevSpace hp1.le (W : SobolevSpace B p)).2.1
    have e := ae_eq_of_hasWeakGradient
      (hasWeakGradient_congr_ae (W : SobolevSpace B p).2 hW Filter.EventuallyEq.rfl) hsub
      (locallyIntegrableOn_of_memLpLoc hG)
      (locallyIntegrableOn_of_memLpLoc (hr := hp1.le) (fun V _ hV =>
        (hv.2.1.sub hh.2.1).mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl)))
    rwa [inf_idem] at e
  obtain ⟨T, hT⟩ := (exists_truncation t ht (W : SobolevSpace B p)).exists
  have hTzero := truncW_mem_zero t ht W.property hT
  let Z : zeroTraceSubspace B p := ⟨T, hTzero⟩
  let Dφ := fun x => WithLp.ofLp (T.grad x)
  have hTφ : T.value =ᵐ[μ] φ := hT.1.trans (hW.fun_comp (trunc t ht))
  have hφ : MemSobolev B p hp1.le φ Dφ :=
    ⟨(Lp.memLp T.value).ae_eq hTφ, (memSobolev_of_sobolevSpace T).2.1,
      hasWeakGradient_congr_ae T.2 hTφ Filter.EventuallyEq.rfl⟩
  have hφbounded : MemLp φ ⊤ μ :=
    memLp_top_of_bound hφ.1.aestronglyMeasurable t
      (ae_of_all _ fun x => abs_trunc_le_height t ht (w x))
  have hDφ : Dφ =ᵐ[μ] fun x => if |w x| < t then Dv x - Dh x else 0 := by
    filter_upwards [hT.2, hW, hWgrad] with x ht' hw' hwg
    change WithLp.ofLp (T.grad x) = _
    rw [ht', hw']
    split_ifs with hxt
    · exact hwg
    · rfl
  have hener : Integrable (fun x => len (Dφ x) ^ p) μ := by
    simpa only [Dφ, ← norm_ofLp_eq_len] using integrable_norm_rpow T.grad
  have htesth : Integrable (fun x => dot (b x (Dh x)) (Dφ x)) μ ∧
      ∫ x, dot (b x (Dh x)) (Dφ x) ∂μ = 0 := by
    have e : (fun x => dot (b x (Dh x)) (Dφ x)) =ᵐ[μ] fun x =>
        dot (b x (WithLp.ofLp (H.grad x))) (WithLp.ofLp ((Z : SobolevSpace B p).grad x)) :=
      hDh.mono fun x hx => by dsimp [Dφ, Z]; rw [hx]
    exact ⟨(hHeq Z).1.congr e.symm, (integral_congr_ae e).trans (hHeq Z).2⟩
  obtain ⟨f, hfqc, hf, hf0⟩ := zero_trace_qc (by omega : 0 < n) hp1 W
  have ht0 : trunc t ht 0 = 0 := by simp [trunc, ht.le]
  let fφ := fun x => trunc t ht (f x)
  have hfφqc : IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) fφ := by
    intro ε hε
    obtain ⟨U, hU, hcap, hcont⟩ := hfqc ε hε
    exact ⟨U, hU, hcap, (T4_lipschitzWith_trunc t ht).continuous.comp_continuousOn
      (hcont.mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _)))⟩
  have hfext := hf.trans (Capacity.PR5_indicator_ae B.isOpen.measurableSet hW)
  have hfφ : fφ =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] (B : Set (Fin n → ℝ)).indicator φ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hfext] with x hx
    by_cases hBx : x ∈ (B : Set (Fin n → ℝ))
    · simp [fφ, φ, hx, Set.indicator_of_mem hBx]
    · rw [Set.indicator_of_notMem hBx]
      simp [fφ, hx, Set.indicator_of_notMem hBx, ht0]
  obtain ⟨hIv, hIf, _, heqv⟩ := ((eq_L_eq2 Q p hp hpn b I hI mSeq vSeq hL i j Dv hDv).2
    x₀ R hR hBQ φ Dφ hφ ⟨T, hTzero, hTφ⟩ hφbounded fφ hfφqc hfφ)
  rw [hpos i j, integral_zero_measure, sub_zero] at heqv
  let A : Set Q := Subtype.val ⁻¹' (B : Set (Fin n → ℝ))
  have hAm : MeasurableSet A := B.isOpen.measurableSet.preimage measurable_subtype_coe
  have hAmass : (mSeq i j).pos A < ⊤ := by
    let := (mSeq i j).pos_lf
    have hK : IsCompact ((Subtype.val : Q → Fin n → ℝ) ⁻¹' closure (B : Set (Fin n → ℝ))) := by
      rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset
        (fun x hx => ⟨⟨x, hclB hx⟩, rfl⟩)]
      exact hBb.isCompact_closure
    exact (measure_mono (show A ⊆ Subtype.val ⁻¹' closure (B : Set (Fin n → ℝ)) from
      fun _ hx => subset_closure hx)).trans_lt (hK.measure_lt_top (μ := (mSeq i j).pos))
  have htesteq : (∫ y in A, fφ (y : Fin n → ℝ) ∂(mSeq i j).pos) =
      ∫ y : Q, fφ (y : Fin n → ℝ) ∂(mSeq i j).pos :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      change trunc t ht (f y) = 0
      rw [hf0 y hy, ht0]
  have hright : (∫ y in A, fφ (y : Fin n → ℝ) ∂(mSeq i j).pos) ≤ t * (mSeq i j).pos.real A := by
    calc
      _ ≤ ∫ _ in A, t ∂(mSeq i j).pos :=
        setIntegral_mono_on hIf.integrableOn (integrableOn_const hAmass.ne) hAm
          (fun y _ => (le_abs_self _).trans (abs_trunc_le_height t ht (f y)))
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hm : ∀ᵐ x ∂μ, ν * len (Dφ x) ^ p ≤
      dot (b x (Dv x) - b x (Dh x)) (Dφ x) := by
    filter_upwards [hDφ, ae_mono (Measure.restrict_mono hB le_rfl) hb.2.2.2.2] with x hx hbx
    by_cases hxt : |w x| < t
    · rw [hx, ite_eq_left hxt]
      exact (hbx 0 _ _).2
    · rw [hx, ite_eq_right hxt, len_zero, Real.zero_rpow (by linarith : p ≠ 0), mul_zero, dot_zero]
  let defect := fun x => dot (b x (Dv x) - b x (Dh x)) (Dφ x)
  have hdefect : defect = fun x => dot (b x (Dv x)) (Dφ x) - dot (b x (Dh x)) (Dφ x) :=
    funext fun _ => dot_sub_left _ _ _
  have hIi : Integrable defect μ := by
    rw [hdefect]
    exact hIv.sub htesth.1
  have hleft : ν * (∫ x, len (Dφ x) ^ p ∂μ) ≤ ∫ x, defect x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hener.const_mul ν) hIi hm
  have hmid : (∫ x, defect x ∂μ) = ∫ y in A, fφ (y : Fin n → ℝ) ∂(mSeq i j).pos := by
    have hIv' : Integrable (fun x => dot (b x (Dv x)) (Dφ x)) μ := hIv
    have heqv' : (∫ x, dot (b x (Dv x)) (Dφ x) ∂μ) = _ := heqv
    rw [hdefect, integral_sub hIv' htesth.1, htesth.2, sub_zero, heqv', htesteq]
  obtain ⟨hSp, hS⟩ := hC₀ B Z
  have hnorm : eLpNorm (fun x => len (Dφ x)) (ENNReal.ofReal p) μ =
      eLpNorm (⇑T.grad) (ENNReal.ofReal p) μ := by
    simpa only [Dφ, ← norm_ofLp_eq_len] using eLpNorm_norm (⇑T.grad) (Lp.aestronglyMeasurable
        T.grad)
  refine ⟨Dφ, hφ, ⟨T, hTzero, hTφ⟩, hφbounded, hener,
    ⟨f, hfqc, hfext, hIi, hIf.integrableOn, hleft, hmid, hright⟩, hSp.ae_eq hTφ, ?_⟩
  rw [← eLpNorm_congr_ae hTφ, hnorm]
  exact hS.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

end PLaplace.Paper

end
