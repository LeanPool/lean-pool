/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separated.Prelude
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevTests
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.MeanPoincare
public import LeanPool.SolaUnique.Library.Sobolev.DomainEmbedding.ZeroTrace

/-! # Separated: Step4 -/

public section

open Filter MeasureTheory Topology
open scoped ContDiff

namespace PLaplace.Paper.propSeparated

private theorem sum_comparison {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    {ι : Type*} [Fintype ι] (η : ι → (Fin n → ℝ) → ℝ)
    (hη : ∀ i, ContDiff ℝ ∞ (η i)) (hsum : ∀ x ∈ Ω.carrier, ∑ i, η i x = 1)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (k : ℝ) (hk : 0 < k)
    (hpatch : ∀ i,
      IntegrableOn (fun x => η i x * bandIntegrand b u G k x) Ω.carrier ∧
      IntegrableOn (cutoffIntegrand b u G k hk (η i)) Ω.carrier ∧
      (∫ x in Ω.carrier, η i x * bandIntegrand b u G k x) +
        (∫ x in Ω.carrier, cutoffIntegrand b u G k hk (η i) x) ≤ 0) :
    IntegrableOn (bandIntegrand b u G k) Ω.carrier ∧
      (∫ x in Ω.carrier, bandIntegrand b u G k x) ≤ 0 := by
  classical
  let a : ι → (Fin n → ℝ) → ℝ := fun i x => η i x * bandIntegrand b u G k x
  let c : ι → (Fin n → ℝ) → ℝ := fun i => cutoffIntegrand b u G k hk (η i)
  have hA : (fun x => ∑ i, a i x) =ᵐ[volume.restrict Ω.carrier] bandIntegrand b u G k := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    change ∑ i, η i x * bandIntegrand b u G k x = bandIntegrand b u G k x
    rw [← Finset.sum_mul, hsum x hx, one_mul]
  have hC : (fun x => ∑ i, c i x) =ᵐ[volume.restrict Ω.carrier] 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hn : ∀ᶠ y in 𝓝 x, y ∈ Ω.carrier := Ω.isOpen.mem_nhds hx
    have he : (fun y => ∑ i, η i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      hn.mono (fun _ hy => hsum _ hy)
    have hd : fderiv ℝ (fun y => ∑ i, η i y) x = 0 := by
      rw [he.fderiv_eq, fderiv_fun_const]
    have hD : ∑ i, WithLp.ofLp (smoothGradient (η i) x) = 0 := by
      rw [fderiv_fun_sum (fun i _ => (hη i).differentiable (by simp) x)] at hd
      funext j
      change (∑ i, WithLp.ofLp (smoothGradient (η i) x)) j = 0
      simp only [Finset.sum_apply, ofLp_smoothGradient]
      simpa only [sum_apply, zero_apply] using
        congrArg (fun D : (Fin n → ℝ) →L[ℝ] ℝ => D (Pi.single j 1)) hd
    change ∑ i, trunc k hk (u 0 x - u 1 x) *
      dot (fluxDifference b G x) (WithLp.ofLp (smoothGradient (η i) x)) = 0
    rw [← Finset.mul_sum]
    have hdot : ∀ (s : Finset ι),
        dot (fluxDifference b G x) (∑ i ∈ s, WithLp.ofLp (smoothGradient (η i) x)) =
          ∑ i ∈ s, dot (fluxDifference b G x) (WithLp.ofLp (smoothGradient (η i) x)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [dot_zero]
      | insert i s hi ih => simp [Finset.sum_insert, hi, dot_add_right, ih]
    rw [← hdot, hD, dot_zero, mul_zero]
  have hIA : IntegrableOn (fun x => ∑ i, a i x) Ω.carrier :=
    integrable_finsetSum _ (fun i _ => (hpatch i).1)
  refine ⟨hIA.congr hA, ?_⟩
  have heA : (∑ i, ∫ x in Ω.carrier, a i x) = ∫ x in Ω.carrier, bandIntegrand b u G k x := by
    rw [← integral_finsetSum _ (fun i _ => (hpatch i).1)]
    exact integral_congr_ae hA
  have heC : (∑ i, ∫ x in Ω.carrier, c i x) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => (hpatch i).2.1)]
    simpa using integral_congr_ae hC
  have hle : (∑ i, ((∫ x in Ω.carrier, a i x) + ∫ x in Ω.carrier, c i x)) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => (hpatch i).2.2)
  rwa [Finset.sum_add_distrib, heA, heC, add_zero] at hle

private theorem grad_eq_of_comparison {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (u : Fin 2 → (Fin n → ℝ) → ℝ) (G : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ))
    (hcomp : ∀ k : ℝ, 0 < k → IntegrableOn (bandIntegrand b u G k) Ω.carrier ∧
      (∫ x in Ω.carrier, bandIntegrand b u G k x) ≤ 0) :
    G 0 =ᵐ[volume.restrict Ω.carrier] G 1 := by
  obtain ⟨ν, _, hν, _, ⟨_, _, _, _, hmono⟩, -⟩ := hb
  have hz (k : ℕ) : bandIntegrand b u G (k + 1) =ᵐ[volume.restrict Ω.carrier] 0 := by
    obtain ⟨hi, hle⟩ := hcomp (k + 1) (by positivity)
    have hnonneg : 0 ≤ᵐ[volume.restrict Ω.carrier] bandIntegrand b u G (k + 1) := by
      filter_upwards [hmono] with x hx
      change 0 ≤ if |u 0 x - u 1 x| < (k : ℝ) + 1 then _ else 0
      split
      · exact (mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans
          (hx 0 (G 0 x) (G 1 x)).2
      · exact le_rfl
    exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hi).1
      (le_antisymm hle (integral_nonneg_of_ae hnonneg))
  filter_upwards [ae_all_iff.2 hz, hmono] with x hx hm
  obtain ⟨k, hk⟩ := exists_nat_gt |u 0 x - u 1 x|
  have hk' : |u 0 x - u 1 x| < (k : ℝ) + 1 := by linarith
  have hzero : dot (fluxDifference b G x) (G 0 x - G 1 x) = 0 := by
    simpa only [bandIntegrand, ite_eq_left hk', Pi.zero_apply] using hx k
  have hbound := (hm 0 (G 0 x) (G 1 x)).2
  rw [← show fluxDifference b G x = b x (G 0 x) - b x (G 1 x) from rfl, hzero] at hbound
  by_contra hne
  have hpos : 0 < len (G 0 x - G 1 x) := by
    rw [len_eq_euclideanNorm, norm_pos_iff]
    intro h
    apply hne
    apply sub_eq_zero.mp
    simpa using congrArg (WithLp.ofLp (p := 2)) h
  exact (not_lt_of_ge hbound) (mul_pos hν (Real.rpow_pos_of_pos hpos _))

private theorem collar_constant_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded Ω.carrier) (hΩc : IsConnected Ω.carrier)
        (hΩL : IsLipschitzDomain Ω.carrier)
    (p : ℝ) [Fact (1 ≤ p)] (hn : 2 ≤ n) (hpn : p < n)
    (χ : (Fin n → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport (fun x => χ x - 1)) (hχs : tsupport (fun x => χ x - 1) ⊆ Ω.carrier)
    (c : ℝ) (z : zeroTraceSubspace Ω p)
    (hz : (z : SobolevSpace Ω p).value =ᵐ[volume.restrict Ω.carrier] fun x => χ x * c) : c = 0 := by
  obtain ⟨v, hv, hva, -⟩ := exists_zeroTrace_of_smooth_compactSupport Ω p
    (fun x => (χ x - 1) * c) ((hχ.sub contDiff_const).mul contDiff_const) hχc.mul_right
    (tsupport_mul_subset_left.trans hχs)
  let t : zeroTraceSubspace Ω p := z - ⟨v, hv⟩
  have ht : (t : SobolevSpace Ω p).value =ᵐ[volume.restrict Ω.carrier] fun _ => c := by
    filter_upwards [Lp.coeFn_sub (z : SobolevSpace Ω p).value v.value, hz, hva] with x hsub hx hvx
    change ((z : SobolevSpace Ω p).value - v.value) x = c
    rw [hsub, Pi.sub_apply, hx, hvx]
    ring
  obtain ⟨j, hj, hjG⟩ := exists_sobolev_of_memSobolev_fact (memSobolev_const Ω hΩb (r := p)
      Fact.out c)
  have hgrad := (sobolev_ofLp_grad_ae_eq (ht.trans hj.symm)).trans hjG
  have hG : ⇑(t : SobolevSpace Ω p).grad =ᵐ[volume.restrict (Ω : Set _)] 0 :=
    hgrad.mono (fun x hx => by simpa using hx)
  obtain ⟨C, _, hC⟩ := poincare_zero_boundary_domain hn Ω hΩb hΩL p hpn
  have hb := hC t t.property
  rw [eLpNorm_congr_ae hG, eLpNorm_zero, mul_zero] at hb
  have hp1 : 1 ≤ p := Fact.out
  have hq : (ENNReal.ofReal p : ENNReal) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hval0 := (eLpNorm_eq_zero_iff hq).1
    (le_antisymm hb bot_le)
  have he := ht.symm.trans hval0
  have hnonzero : (volume.restrict Ω.carrier) ≠ 0 := fun h =>
    (Ω.isOpen.measure_pos (μ := volume) hΩc.1).ne' (Measure.restrict_eq_zero.1 h)
  have : NeBot (ae (volume.restrict Ω.carrier)) := ae_neBot.2 hnonzero
  obtain ⟨_, hx⟩ := he.exists
  exact hx

/-- `prop:separated#step4`. Sum the patch estimates and, in the
Dirichlet case, the collar identity. The comparison holds at every truncation level, the
gradient of the difference vanishes, and its constant value is zero by the boundary condition. -/
theorem step4 {d : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (hΩb : Bornology.IsBounded Ω.carrier) (hΩc : IsConnected Ω.carrier)
        (hΩL : IsLipschitzDomain Ω.carrier)
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) (cover : AdaptedCover P Ω K hK hdisj)
    (U : Fin 2 → ℕ → SobolevSpace Ω p) (g : PrescribedTrace P Ω hΩb hΩL p)
    (hbdry : BoundaryBehavior P Ω hΩb hΩL p g U)
    (u : Fin 2 → (Fin (d + 1) → ℝ) → ℝ) (G : Fin 2 → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hconv : StrongLimits Ω p hp hpn U u G)
    (hpatch : ∀ β (k : ℝ) (hk : 0 < k),
      IntegrableOn (fun x => cover.cutoff β x * bandIntegrand b u G k x) Ω.carrier ∧
      IntegrableOn (cutoffIntegrand b u G k hk (cover.cutoff β)) Ω.carrier ∧
      (∫ x in Ω.carrier, cover.cutoff β x * bandIntegrand b u G k x) +
        (∫ x in Ω.carrier, cutoffIntegrand b u G k hk (cover.cutoff β) x) ≤ 0)
    (hcollar : let η : (Fin (d + 1) → ℝ) → ℝ := fun x => 1 - ∑ β, cover.cutoff β x
      P = .dirichlet →
        (∃ (χ : (Fin (d + 1) → ℝ) → ℝ), ContDiff ℝ ∞ χ ∧
          HasCompactSupport (fun x => χ x - 1) ∧ tsupport (fun x => χ x - 1) ⊆ Ω.carrier ∧
          ∃ z : zeroTraceSubspace Ω p,
            (z : SobolevSpace Ω p).value =ᵐ[volume.restrict Ω.carrier]
              fun x => χ x * (u 0 x - u 1 x)) ∧
        ∀ (k : ℝ) (hk : 0 < k),
          IntegrableOn (fun x => η x * bandIntegrand b u G k x) Ω.carrier ∧
          IntegrableOn (cutoffIntegrand b u G k hk η) Ω.carrier ∧
          (∫ x in Ω.carrier, η x * bandIntegrand b u G k x) +
            (∫ x in Ω.carrier, cutoffIntegrand b u G k hk η x) = 0) :
    (∀ k : ℝ, 0 < k → IntegrableOn (bandIntegrand b u G k) Ω.carrier ∧
      (∫ x in Ω.carrier, bandIntegrand b u G k x) ≤ 0) ∧
    G 0 =ᵐ[volume.restrict Ω.carrier] G 1 ∧
    (∃ c : ℝ, (fun x => u 0 x - u 1 x) =ᵐ[volume.restrict Ω.carrier] (fun _ => c) ∧ c = 0) ∧
    u 0 =ᵐ[volume.restrict Ω.carrier] u 1 := by
  have : IsFiniteMeasure (volume.restrict Ω.carrier) :=
      isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hglobal : ∀ k : ℝ, 0 < k → IntegrableOn (bandIntegrand b u G k) Ω.carrier ∧
      (∫ x in Ω.carrier, bandIntegrand b u G k x) ≤ 0 := by
    intro k hk
    cases P
    · let η : (Fin (d + 1) → ℝ) → ℝ := fun x => 1 - ∑ β, cover.cutoff β x
      let ηall : Option (Fin cover.count) → (Fin (d + 1) → ℝ) → ℝ :=
        fun β => β.elim η cover.cutoff
      have hη : ContDiff ℝ ∞ η := contDiff_const.sub (ContDiff.sum (fun β _ => (cover.smooth
          β).2.1))
      refine sum_comparison Ω ηall (fun β => ?_) (fun x _ => ?_) b u G k hk (fun β => ?_)
      · cases β with
        | none => exact hη
        | some β => exact (cover.smooth β).2.1
      · simp only [Fintype.sum_option, ηall, Option.elim_none, Option.elim_some, η, sub_add_cancel]
      · cases β with
        | none =>
          obtain ⟨hi, hj, he⟩ := (hcollar rfl).2 k hk
          exact ⟨hi, hj, he.le⟩
        | some β => exact hpatch β k hk
    · exact sum_comparison Ω cover.cutoff (fun β => (cover.smooth β).2.1)
        (fun x hx => cover.partition x (subset_closure hx)) b u G k hk (fun β => hpatch β k hk)
  have hgrad := grad_eq_of_comparison Ω p hp hpn b hb u G hglobal
  have hs : 1 < sStar (d + 1) p hp hpn := by
    have := (sStar_spec (d + 1) p hp hpn).1
    linarith
  have hm ι := (hconv ι 1 le_rfl hs).1
  have hi ι : Integrable (u ι) (volume.restrict Ω.carrier) := by
    have h := (hm ι).1
    rw [ENNReal.ofReal_one] at h
    exact memLp_one_iff_integrable.mp h
  have hW := hasWeakGradient_sub (hm 0).2.2 (hm 1).2.2
  obtain ⟨c, hc⟩ := DC3_ae_const Ω.isOpen hΩc.2 ((hi 0).sub (hi 1)) (fun i φ hφ hφc hφs => by
    change (∫ x in (Ω : Set _), (u 0 x - u 1 x) * fderiv ℝ φ x (Pi.single i 1)) = 0
    rw [(hW i φ hφ hφc hφs).2.2]
    have hz : (fun x => (G 0 x - G 1 x) i * φ x) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      filter_upwards [hgrad] with x hx
      simp [hx]
    rw [integral_congr_ae hz]
    simp)
  have hc0 : c = 0 := by
    cases P
    · obtain ⟨χ, hχ, hχc, hχs, z, hz⟩ := (hcollar rfl).1
      have hn : 2 ≤ d + 1 := by
        have : (2 : ℝ) < ((d + 1 : ℕ) : ℝ) := hp.trans hpn
        exact_mod_cast this.le
      exact collar_constant_zero Ω hΩb hΩc hΩL p hn hpn χ hχ hχc hχs c z
        (hz.trans (hc.mono fun x hx => congrArg (χ x * ·) hx))
    · have hmean (ι : Fin 2) : ∫ x in Ω.carrier, u ι x = 0 := by
        have hiU (j : ℕ) : Integrable (fun x => (U ι j).value x) (volume.restrict Ω.carrier) :=
          (Lp.memLp _).integrable (by simpa using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ p))
        have ht := DC3_tendsto_integral_mul hiU (hi ι)
          (by
            have hv := (hconv ι 1 le_rfl hs).2.1
            rw [ENNReal.ofReal_one] at hv
            exact hv)
          (h := fun _ => 1) aestronglyMeasurable_const (M := 1) (by simp)
        have hzero : (fun j => ∫ x in Ω.carrier, (U ι j).value x) = fun _ => (0 : ℝ) :=
          funext (hbdry ι)
        have htz : Tendsto (fun j => ∫ x in Ω.carrier, (U ι j).value x) atTop (𝓝 (0 : ℝ)) :=
          hzero ▸ tendsto_const_nhds
        exact tendsto_nhds_unique (by simpa only [mul_one] using ht) htz
      have h0 : ∫ x in Ω.carrier, (u 0 x - u 1 x) = 0 := by
        exact (integral_sub (hi 0) (hi 1)).trans (by rw [hmean 0, hmean 1, sub_self])
      have hvol : 0 < (volume : Measure (Fin (d + 1) → ℝ)).real Ω.carrier :=
        ENNReal.toReal_pos (Ω.isOpen.measure_pos (μ := volume) hΩc.1).ne' hΩb.measure_lt_top.ne
      change (∫ x in (Ω : Set _), (u 0 - u 1) x) = 0 at h0
      rw [integral_congr_ae hc, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hvol.ne'
  exact ⟨hglobal, hgrad, ⟨c, hc, hc0⟩, hc.mono fun x hx => sub_eq_zero.mp (hx.trans hc0)⟩

end PLaplace.Paper.propSeparated

end
