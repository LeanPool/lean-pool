/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Pureprop.Step2
public import LeanPool.SolaUnique.Frozen.Solution.Selects
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.DMOP.Existence.Tail.GradientMoments
import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation

/-! # Pureprop: Step3 -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PLaplace.Paper

local notation "m[" Ω "]" => Measure.restrict volume (SetLike.coe Ω)
local notation "D[" U "]" => fun x => WithLp.ofLp (SobolevSpace.grad U x)
local notation "E[" G "]" => fun x => WithLp.toLp 2 (G x)
local notation "Sv[" μ ", " s "](" U ", " u ")" =>
  eLpNorm (fun x => SobolevSpace.value U x - u x) (ENNReal.ofReal s) μ
local notation "Sg[" μ ", " s "](" U ", " G ")" =>
  eLpNorm (fun x => len ((WithLp.ofLp (SobolevSpace.grad U x)) - G x)) (ENNReal.ofReal s) μ

private theorem gradient_eq_of_value_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u G) (hv : MemSobolev Ω 1 le_rfl v H)
    (huv : u =ᵐ[m[Ω]] v) : G =ᵐ[m[Ω]] H := by
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  obtain ⟨U, hU, hDG⟩ := exists_sobolev_of_memSobolev le_rfl hu
  obtain ⟨V, hV, hDH⟩ := exists_sobolev_of_memSobolev le_rfl hv
  exact hDG.symm.trans ((sobolev_ofLp_grad_ae_eq (hU.trans (huv.trans hV.symm))).trans hDH)

private theorem norm_edist_eq {n : ℕ} {m : Measure (Fin n → ℝ)}
    (t : ℝ≥0∞) (G H : (Fin n → ℝ) → (Fin n → ℝ))
    (hG : AEStronglyMeasurable E[G] m) (hH : AEStronglyMeasurable E[H] m) :
    eLpNorm (fun x => len (G x - H x)) t m = eLpNorm (E[G] - E[H]) t m := by
  have he : (fun x => len (G x - H x)) = fun x => ‖(E[G] - E[H]) x‖ := by
    funext x
    rw [Pi.sub_apply, ← WithLp.toLp_sub, norm_toLp_eq_len]
  rw [he, eLpNorm_norm _ (hG.sub hH)]

private theorem grad_edist_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (s : ℝ) (U : SobolevSpace Ω p)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : AEStronglyMeasurable G m[Ω]) :
    Sg[m[Ω], s](U, G) = eLpNorm (⇑U.grad - E[G]) (ENNReal.ofReal s) m[Ω] := by
  have hGe := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable hG
  simpa only [WithLp.toLp_ofLp] using norm_edist_eq (ENNReal.ofReal s) D[U] G
    (Lp.aestronglyMeasurable U.grad) hGe

private theorem tendsto_components {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (s : ℝ) {U : ℕ → SobolevSpace Ω p}
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : AEStronglyMeasurable G m[Ω])
    (h : Tendsto (fun j => Sv[m[Ω], s](U j, u) + Sg[m[Ω], s](U j, G)) atTop (𝓝 0)) :
    Tendsto (fun j => Sv[m[Ω], s](U j, u)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x)
        (ENNReal.ofReal s) m[Ω]) atTop (𝓝 0) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun _ => self_le_add_right _ _), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun j => ?_)
  have hj : AEStronglyMeasurable D[U j] m[Ω] :=
    (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (U j).grad)
  have hle : eLpNorm (fun x => WithLp.ofLp ((U j).grad x) - G x) (ENNReal.ofReal s) m[Ω] ≤
      Sg[m[Ω], s](U j, G) :=
    eLpNorm_mono_ae_real (hj.sub hG) (ae_of_all _ fun _ => norm_le_len _)
  exact hle.trans (self_le_add_left _ _)

private theorem tv_bounded {X : Type*} [MeasurableSpace X] (μs : ℕ → SignedMeasure X)
    (μ : SignedMeasure X)
    (h : Tendsto (fun j => (μs j).totalVariation Set.univ) atTop (𝓝 (μ.totalVariation Set.univ))) :
    (⨆ j, (μs j).totalVariation Set.univ) < ⊤ := by
  let a (j : ℕ) := (μs j).totalVariation Set.univ
  let x := μ.totalVariation Set.univ
  have hx : x < ⊤ := measure_lt_top _ _
  have hs := h.isCompact_insert_range.sSup_mem (insert_nonempty x (range a))
  have hf : sSup (insert x (range a)) < ⊤ := by
    rcases hs with he | ⟨j, hj⟩
    · exact he ▸ hx
    · rw [← hj]
      exact measure_lt_top _ _
  exact lt_of_le_of_lt (iSup_le fun j => le_sSup (mem_insert_of_mem _ (mem_range_self j))) hf

private theorem growth_with_larger_bound {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b) (Λ' : ℝ)
    (hΛ : Λ ≤ Λ') (hνΛ : ν < Λ') :
    SatisfiesGrowth Ω p hp hpn ν Λ' hb.2.1 hνΛ b := by
  filter_upwards [hb.2.2.2.2] with x hx z z₁ z₂
  have hpow := Real.rpow_nonneg (len_nonneg z) (p - 1)
  exact ⟨(hx z z₁ z₂).1.trans (mul_le_mul hΛ (le_add_of_nonneg_left zero_le_one)
    hpow ((zero_le_one.trans hb.2.2.2.1).trans hΛ)), (hx z z₁ z₂).2⟩

private theorem strict_subsequence {n : ℕ} {P : Problem}
    {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {μ : SignedMeasure ↥(P.carrier Ω)} {μs : ℕ → SignedMeasure ↥(P.carrier Ω)}
    (h : IsStrictlyConvergent P Ω hΩb μs μ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    IsStrictlyConvergent P Ω hΩb (μs ∘ σ) μ := by
  cases P <;> exact ⟨fun φ => (h.1 φ).comp hσ.tendsto_atTop, h.2.comp hσ.tendsto_atTop⟩

private theorem mean_of_limit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] {U : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ}
    (hu : MemLp u 1 m[Ω])
    (hmean : ∀ j, ∫ x, (U j).value x ∂m[Ω] = 0)
    (hconv : Tendsto (fun j => Sv[m[Ω], (1 : ℝ)](U j, u)) atTop (𝓝 0)) :
    ∫ x, u x ∂m[Ω] = 0 := by
  have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hlim : Tendsto (fun j => (Sv[m[Ω], (1 : ℝ)](U j, u)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  have hle (j : ℕ) : ‖∫ x, u x ∂m[Ω]‖ ≤ (Sv[m[Ω], (1 : ℝ)](U j, u)).toReal := by
    have huI : Integrable u m[Ω] := memLp_one_iff_integrable.mp hu
    have hUI : Integrable (⇑(U j).value) m[Ω] :=
      (Lp.memLp (U j).value).integrable (ENNReal.one_le_ofReal.2 Fact.out)
    calc
      _ = ‖∫ x, (U j).value x - u x ∂m[Ω]‖ := by
        rw [integral_sub hUI huI, hmean, zero_sub, norm_neg]
      _ ≤ ∫ x, ‖(U j).value x - u x‖ ∂m[Ω] := norm_integral_le_integral_norm _
      _ = _ := by
        change (∫ x, ‖(⇑(U j).value - u) x‖ ∂m[Ω]) =
          (eLpNorm (⇑(U j).value - u) (ENNReal.ofReal 1) m[Ω]).toReal
        rw [integral_norm_eq_lintegral_eNorm (hUI.sub huI).aestronglyMeasurable, ENNReal.ofReal_one,
          eLpNorm_one_eq_lintegral_eNorm (hUI.sub huI).aestronglyMeasurable]
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim hle) (norm_nonneg _))

local instance fact_one_le_one : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

private theorem trace_of_limit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {U : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ} {Du : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u Du)
    (hconv : Tendsto (fun j => Sv[m[Ω], (1 : ℝ)](U j, u) + Sg[m[Ω], (1 : ℝ)](U j, Du))
      atTop (𝓝 0))
    (G : SobolevSpace Ω p) (hG : ∀ j, U j - G ∈ zeroTraceSubspace Ω p) :
    ∃ w : ↥(zeroTraceSubspace Ω 1),
      (w : SobolevSpace Ω 1).value =ᵐ[m[Ω]] fun x => u x - G.value x := by
  have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp : (1 : ℝ) ≤ p := Fact.out
  have hGjet := memSobolev_of_sobolevSpace G
  have hGv := hGjet.1.mono_exponent (ENNReal.ofReal_le_ofReal hp)
  have hGg := hGjet.2.1.mono_exponent (ENNReal.ofReal_le_ofReal hp)
  have hwjet : MemSobolev Ω 1 le_rfl (u - ⇑G.value) (Du - D[G]) :=
    ⟨hu.1.sub hGv, hu.2.1.sub hGg, hasWeakGradient_sub hu.2.2 hGjet.2.2⟩
  obtain ⟨w, hwv, hwg⟩ := exists_sobolev_of_memSobolev le_rfl hwjet
  choose z hz hzv hzg using fun j => DMOP.DE1_zeroTrace_lower hΩb hp (U j - G) (hG j)
  have hv (j : ℕ) : (⇑(z j).value - ⇑w.value) =ᵐ[m[Ω]] fun x => (U j).value x - u x := by
    filter_upwards [hzv j, hwv, Lp.coeFn_sub (U j).value G.value] with x h₁ h₂ h₃
    change (z j).value x - w.value x = _
    rw [h₁, h₂]
    change ((U j).value - G.value) x - (u x - G.value x) = _
    rw [h₃, Pi.sub_apply]
    abel_nf
  have hg (j : ℕ) : (⇑(z j).grad - ⇑w.grad) =ᵐ[m[Ω]] E[D[U j] - Du] := by
    filter_upwards [hzg j, hwg, Lp.coeFn_sub (U j).grad G.grad] with x h₁ h₂ h₃
    apply WithLp.ofLp_injective 2
    change (WithLp.ofLp ((z j).grad x - w.grad x)) = _
    rw [WithLp.ofLp_sub, h₁, h₂]
    change WithLp.ofLp (((U j).grad - G.grad) x) - (Du x - WithLp.ofLp (G.grad x)) =
      WithLp.ofLp (WithLp.toLp 2 (WithLp.ofLp ((U j).grad x) - Du x))
    rw [h₃, Pi.sub_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp]
    abel_nf
  have hvlim : Tendsto (fun j => (z j).value) atTop (𝓝 w.value) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    simp_rw [eLpNorm_congr_ae (hv _)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => zero_le) (fun _ => self_le_add_right _ _)
  have hglim : Tendsto (fun j => (z j).grad) atTop (𝓝 w.grad) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
    have hEq (j : ℕ) :
        eLpNorm (⇑(z j).grad - ⇑w.grad) (ENNReal.ofReal 1) m[Ω] = Sg[m[Ω], (1 : ℝ)](U j, Du) := by
      rw [eLpNorm_congr_ae (hg j), grad_edist_eq 1 (U j) hu.2.1.aestronglyMeasurable]
      congr 1
    simp_rw [hEq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => zero_le) (fun _ => self_le_add_left _ _)
  exact ⟨⟨w, (zeroTraceSubspace_isClosed Ω 1).mem_of_tendsto
    (tendsto_of_sobolev_components hvlim hglim) (Eventually.of_forall hz)⟩, hwv⟩

private theorem truncation_of_finite_energy {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} (hp : 1 ≤ p)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev Ω 1 le_rfl u G) (k : ℝ) (hk : 0 < k)
    (henergy : ∫⁻ x, ENNReal.ofReal (len (if |u x| < k then G x else 0) ^ p) ∂m[Ω] < ⊤) :
    MemSobolev Ω p hp (fun x => trunc k hk (u x)) (fun x => if |u x| < k then G x else 0) := by
  have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hlocal : MemSobolevLoc Ω 1 le_rfl u G :=
    ⟨fun V _ hV => hu.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      fun V _ hV => hu.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
      hu.2.2⟩
  let H (x : Fin n → ℝ) := if |u x| < k then G x else 0
  have hH : AEStronglyMeasurable H m[Ω] := by
    simpa only [H, Pi.neg_apply, neg_lt_neg_iff, Real.norm_eq_abs] using
      aestronglyMeasurable_ite hu.1.aestronglyMeasurable.norm.neg hu.2.1.aestronglyMeasurable (-k)
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hHe : AEStronglyMeasurable E[H] m[Ω] := e.symm.continuous.comp_aestronglyMeasurable hH
  have hpp := zero_lt_one.trans_le hp
  have hHLp : MemLp E[H] (ENNReal.ofReal p) m[Ω] := by
    rw [memLp_iff]
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ne_of_gt (ENNReal.ofReal_pos.mpr hpp)) ENNReal.ofReal_ne_top hHe).2
    rw [ENNReal.toReal_ofReal hpp.le]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (len (H x) ^ p) ∂m[Ω] := by
        apply lintegral_congr
        intro x
        rw [← ofReal_norm, norm_toLp_eq_len,
          ENNReal.ofReal_rpow_of_nonneg (len_nonneg (H x)) hpp.le]
      _ < ⊤ := henergy
  exact ⟨MemLp.of_bound ((T4_lipschitzWith_trunc k hk).continuous.comp_aestronglyMeasurable
      hu.1.aestronglyMeasurable) k
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_trunc_le_height k hk (u x)),
    e.toContinuousLinearMap.comp_memLp' hHLp, (trunc_locJet le_rfl k hk hlocal).2.2⟩

private theorem selects_of_strong {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (ν Λ : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    (U : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hconv : ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G ∧
      Tendsto (fun j => Sv[m[Ω], s](U j, u) + Sg[m[Ω], s](U j, G)) atTop (𝓝 0)) :
    Selects Ω hΩb p hp hpn b U u := by
  refine ⟨G, fun s hs hss => ?_, ?_⟩
  · obtain ⟨hm, hl⟩ := hconv s hs hss
    exact ⟨hm, tendsto_components s hm.2.1.aestronglyMeasurable hl⟩
  · intro q hq hqn
    let r := (p - 1) * q
    have hp₁ : 0 < p - 1 := by linarith
    have hr : p - 1 ≤ r := by
      exact le_mul_of_one_le_right hp₁.le hq
    have hr₁ : 1 ≤ r := (by linarith : 1 ≤ p - 1).trans hr
    have hrs : r < sStar n p hp hpn := by
      calc
        r < (p - 1) * ((n : ℝ) / ((n : ℝ) - 1)) := mul_lt_mul_of_pos_left hqn hp₁
        _ = sStar n p hp hpn := by unfold sStar; ring
    obtain ⟨hm, hstrong⟩ := hconv r hr₁ hrs
    have : IsFiniteMeasure m[Ω] := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
    have hpbound : r ≤ p := (hrs.trans (sStar_spec n p hp hpn).2).le
    have hgrad (j : ℕ) : MemLp (⇑(U j).grad) (ENNReal.ofReal r) m[Ω] :=
      (Lp.memLp (U j).grad).mono_exponent (ENNReal.ofReal_le_ofReal hpbound)
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have hG := e.symm.toContinuousLinearMap.comp_memLp' hm.2.1
    have hlim : Tendsto (fun j => eLpNorm (E[D[U j]] - E[G]) (ENNReal.ofReal r) m[Ω]) atTop (𝓝
        0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstrong (fun _ => zero_le)
        (fun j => ?_)
      have he := grad_edist_eq r (U j) hm.2.1.aestronglyMeasurable
      rw [← he]
      exact self_le_add_left _ _
    have hf := (fieldlem Ω p hp hpn ν Λ b hb).2.2.1 r hr Ω subset_rfl
      Ω.isOpen.measurableSet.nullMeasurableSet (fun j => D[U j]) G ⟨hgrad, hG, hlim⟩
    have hqeq : r / (p - 1) = q := by
      dsimp only [r]
      field_simp
    change (∀ j, MemLp E[fun x => b x (D[U j] x)] (ENNReal.ofReal (r / (p - 1))) m[Ω]) ∧
      MemLp E[fun x => b x (G x)] (ENNReal.ofReal (r / (p - 1))) m[Ω] ∧
      Tendsto (fun j => eLpNorm (E[fun x => b x (D[U j] x)] - E[fun x => b x (G x)])
        (ENNReal.ofReal (r / (p - 1))) m[Ω]) atTop (𝓝 0) at hf
    rw [hqeq] at hf
    have hfj (j : ℕ) := e.toContinuousLinearMap.comp_memLp' (hf.1 j)
    have hfu := e.toContinuousLinearMap.comp_memLp' hf.2.1
    refine ⟨hfj, hfu, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf.2.2 (fun _ => zero_le)
      (fun j => ?_)
    refine eLpNorm_mono_ae ((hfj j).aestronglyMeasurable.sub hfu.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Pi.sub_apply, ← WithLp.toLp_sub, norm_toLp_eq_len]
    exact norm_le_len _

private abbrev PureApprox {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (lam : SignedMeasure ↥(P.carrier Ω)) (g : PrescribedTrace P Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → SobolevSpace Ω p) : Prop :=
  match P, lam, g, μs with
  | .dirichlet, lam, g, μs => ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
    IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g μs 0 gs U
  | .neumann, lam, _, μs =>
    IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 μs 0 U

private abbrev FixedBoundary {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (g : PrescribedTrace P Ω hΩb hΩL p) (U : SobolevSpace Ω p) : Prop :=
  match P, g with
  | .dirichlet, g => Submodule.Quotient.mk U = g
  | .neumann, _ => ∫ x, U.value x ∂m[Ω] = 0

private abbrev StrongSobolev {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (U : ℕ → SobolevSpace Ω p) (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn → MemSobolev Ω s hs u G ∧
    Tendsto (fun j => Sv[m[Ω], s](U j, u) + Sg[m[Ω], s](U j, G)) atTop (𝓝 0)

private abbrev CompactLimit {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (U : ℕ → SobolevSpace Ω p)
    (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  (∀ᵐ x ∂m[Ω], Tendsto (fun j => (U j).value x) atTop (𝓝 (u x))) ∧
  (∀ᵐ x ∂m[Ω], Tendsto (fun j => WithLp.ofLp ((U j).grad x)) atTop (𝓝 (G x))) ∧
  StrongSobolev hp hpn U u G ∧
  ∀ q : ℝ, 1 ≤ q → q < (n : ℝ) / ((n : ℝ) - 1) →
    Tendsto (fun j => eLpNorm (fun x => len (b x (WithLp.ofLp ((U j).grad x)) - b x (G x)))
      (ENNReal.ofReal q) m[Ω]) atTop (𝓝 0)

private noncomputable abbrev truncEnergy {n : ℕ} (p : ℝ) (K : Set (Fin n → ℝ)) (k : ℝ)
    (u : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x in K, ENNReal.ofReal (len (if |u x| < k then D x else 0) ^ p)

private theorem pureApprox_subsequence {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n
    → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : SignedMeasure ↥(P.carrier Ω)} {g : PrescribedTrace P Ω hΩb hΩL p}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {U : ℕ → SobolevSpace Ω p}
    (h : PureApprox P Ω hΩb hΩL p b lam g μs U) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    PureApprox P Ω hΩb hΩL p b lam g (μs ∘ σ) (U ∘ σ) := by
  cases P with
  | dirichlet =>
    obtain ⟨gs, he, heq, hstrict, _, hgs⟩ := h
    exact ⟨gs ∘ σ, fun j => he (σ j), fun j => heq (σ j), strict_subsequence hstrict hσ,
      tendsto_const_nhds, hgs.comp hσ.tendsto_atTop⟩
  | neumann =>
    exact ⟨fun j => h.1 (σ j), fun j => h.2.1 (σ j),
      strict_subsequence h.2.2.1 hσ, tendsto_const_nhds,
      fun j => h.2.2.2.2.1 (σ j), fun j => h.2.2.2.2.2 (σ j)⟩

private theorem discretized_approx {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hbal : P = .neumann → lam Set.univ = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p) :
    ∃ (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
      PureApprox P Ω hΩb hΩL p b lam g μs U ∧ ∀ j, FixedBoundary P Ω hΩb hΩL p g (U j) := by
  classical
  let h (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hh (j : ℕ) : 0 < h j := by dsimp only [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let μs (j : ℕ) : SignedMeasure ↥(P.carrier Ω) :=
    (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
      (fun x => (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).1 P lam (x : Fin n → ℝ))
  obtain ⟨_, hSolve, hStrict⟩ := pureprop.step1 P Ω hΩb hΩc hΩL p hp hpn b hb lam hbal g
  choose U hU using fun j => hSolve (h j) (hh j)
  have hApp := hStrict h hh hlim U hU
  refine ⟨μs, U, ?_⟩
  cases P with
  | dirichlet => exact ⟨⟨fun _ => g, hApp⟩, fun j => (hU j).2⟩
  | neumann => exact ⟨hApp, fun j => (hU j).2⟩

private theorem compact_inputs {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : SignedMeasure ↥(P.carrier Ω)} {g : PrescribedTrace P Ω hΩb hΩL p}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {U : ℕ → SobolevSpace Ω p}
    (h : PureApprox P Ω hΩb hΩL p b lam g μs U) :
    (∀ j, IsEnergyMeasure P Ω hΩb p (μs j)) ∧
    (∀ j, SatisfiesEnergyEquation P Ω hΩb hΩL p b (μs j) 0 (U j)) ∧
    Tendsto (fun j => (μs j).totalVariation Set.univ) atTop (𝓝 (lam.totalVariation Set.univ)) ∧
    match P, μs with
    | .dirichlet, _ =>
      ∃ M : ℝ, ∀ j, ‖(Submodule.Quotient.mk (U j) : TraceSpace Ω hΩb hΩL p)‖ ≤ M
    | .neumann, μs => (∀ j, IsNeumannBalanced Ω hΩb p (μs j) 0) ∧
      ∀ j, ∫ x, (U j).value x ∂m[Ω] = 0 := by
  cases P with
  | dirichlet =>
    obtain ⟨gs, he, heq, hstrict, _, ht⟩ := h
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto gs ht).exists_norm_le
    exact ⟨he, fun j => (heq j).1, hstrict.2, M, fun j => (heq j).2 ▸ hM _ (mem_range_self j)⟩
  | neumann => exact ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2.2⟩

private theorem compact_approx {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ν Λ : ℝ) (hstruct : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {lam : SignedMeasure ↥(P.carrier Ω)} {g : PrescribedTrace P Ω hΩb hΩL p}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {U : ℕ → SobolevSpace Ω p}
    (h : PureApprox P Ω hΩb hΩL p b lam g μs U) :
    (∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        CompactLimit hp hpn b (U ∘ σ ∘ ψ) u G) ∧
    (∀ K : Set (Fin n → ℝ), IsCompact K →
      (K ⊆ Ω ∨ (P = .neumann ∧ K = closure (Ω : Set (Fin n → ℝ)))) →
      ∃ C : ℝ, ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
          CompactLimit hp hpn b (U ∘ ψ) u G →
          ∀ k : ℝ, 0 < k → truncEnergy p (K ∩ Ω) k u G ≤ ENNReal.ofReal (C * k)) ∧
    (P = .neumann → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ (u : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
        CompactLimit hp hpn b (U ∘ ψ) u G →
        ∀ k : ℝ, 0 < k → ENNReal.ofReal ν * truncEnergy p Ω k u G ≤
          ENNReal.ofReal k * lam.totalVariation Set.univ) := by
  obtain ⟨he, heq, htv, hP⟩ := compact_inputs h
  have hνΛ : ν < Λ + 1 :=
    (hstruct.2.2.1.trans hstruct.2.2.2.1).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hc := lem_compact Ω hΩb hΩc hΩL p hp hpn ν (Λ + 1) hstruct.2.1 hνΛ P b hstruct.1
    (growth_with_larger_bound hstruct _ (le_add_of_nonneg_right zero_le_one) hνΛ)
    0 (fun _ => 0) μs he U heq (tv_bounded μs lam htv) tendsto_const_nhds
    (by cases P <;> exact hP)
  have hcent := hc.2.2.2 ⟨ν, Λ, hstruct⟩ (fun _ => rfl)
  refine ⟨hc.2.1, ?_, ?_⟩
  · intro K hK hKΩ
    obtain ⟨C, _, hC⟩ := hcent.1 K hK hKΩ
    exact ⟨C, hC⟩
  · intro hPN ψ hψ u G hlim k hk
    have hbound := (hcent.2 hPN).2 ψ hψ u G hlim k hk
    have hs : atTop.liminf (fun j => (μs (ψ j)).totalVariation Set.univ) =
        lam.totalVariation Set.univ := (htv.comp hψ.tendsto_atTop).liminf_eq
    dsimp only at hbound
    rw [inter_eq_right.mpr subset_closure, hs] at hbound
    exact hbound

private theorem selects_of_common_cluster {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (ν Λ : ℝ) (hνΛ : ν < Λ) (hstruct : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hbal : P = .neumann → lam Set.univ = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p)
    {μ₀ μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {U₀ U : ℕ → SobolevSpace Ω p}
    (hA₀ : PureApprox P Ω hΩb hΩL p b lam g μ₀ U₀)
    (hA : PureApprox P Ω hΩb hΩL p b lam g μs U)
    {τ : ℕ → ℕ} (hτ : StrictMono τ)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : StrongSobolev hp hpn (U₀ ∘ τ) u G) : Selects Ω hΩb p hp hpn b U u := by
  obtain ⟨_, _, hcluster⟩ := pureprop.step2 Ω hΩb hΩc hΩL p hp hpn ν hstruct.2.1
  have huniq := (hcluster P lam hbal).2 Λ hνΛ b hstruct hb g
  have hs₁ := (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have hconvE (V : ℕ → SobolevSpace Ω p) (v : (Fin n → ℝ) → ℝ)
      (F : (Fin n → ℝ) → (Fin n → ℝ)) (hV : StrongSobolev hp hpn V v F) :
      ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolev Ω s hs v F ∧ Tendsto (fun j =>
          eLpNorm ((fun x => (V j).value x) - v) (ENNReal.ofReal s) m[Ω] +
          eLpNorm ((fun x => (V j).grad x) - E[F]) (ENNReal.ofReal s) m[Ω]) atTop (𝓝 0) := by
    intro s hs hss
    obtain ⟨hmem, hl⟩ := hV s hs hss
    refine ⟨hmem, hl.congr fun j => ?_⟩
    exact congrArg₂ (· + ·) rfl (grad_edist_eq s (V j) hmem.2.1.aestronglyMeasurable)
  have hc := (compact_approx P Ω hΩb hΩc hΩL p hp hpn b ν Λ hstruct hA).1
  apply selects_of_strong Ω hΩb p hp hpn ν Λ b hstruct U u G
  intro s hs hss
  refine ⟨(hu s hs hss).1, Filter.tendsto_of_subseq_tendsto fun σ hσ => ?_⟩
  obtain ⟨ρ, _, hσρ⟩ := strictMono_subseq_of_tendsto_atTop hσ
  obtain ⟨ψ, hψ, v, H, hv⟩ := hc (σ ∘ ρ) hσρ
  let M : Fin 2 → ℕ → SignedMeasure ↥(P.carrier Ω) := ![μ₀ ∘ τ, μs ∘ ((σ ∘ ρ) ∘ ψ)]
  let V : Fin 2 → ℕ → SobolevSpace Ω p := ![U₀ ∘ τ, U ∘ ((σ ∘ ρ) ∘ ψ)]
  let vals : Fin 2 → (Fin n → ℝ) → ℝ := ![u, v]
  let grads : Fin 2 → (Fin n → ℝ) → (Fin n → ℝ) := ![G, H]
  have hpair : ∀ i, PureApprox P Ω hΩb hΩL p b lam g (M i) (V i) := by
    intro i
    fin_cases i
    · exact pureApprox_subsequence hA₀ hτ
    · exact pureApprox_subsequence hA (hσρ.comp hψ)
  have huv : u =ᵐ[m[Ω]] v := by
    change vals 0 =ᵐ[m[Ω]] vals 1
    apply huniq M V hpair vals grads
    intro i
    fin_cases i
    · exact hconvE (U₀ ∘ τ) u G hu
    · exact hconvE (U ∘ ((σ ∘ ρ) ∘ ψ)) v H hv.2.2.1
  have he := gradient_eq_of_value_eq (hu 1 le_rfl hs₁).1 (hv.2.2.1 1 le_rfl hs₁).1 huv
  refine ⟨ρ ∘ ψ, (hv.2.2.1 s hs hss).2.congr (fun j => ?_)⟩
  exact congrArg₂ (· + ·)
    (eLpNorm_congr_ae (by filter_upwards [huv] with x hx; simp only [Function.comp_apply, hx]))
    (eLpNorm_congr_ae (by filter_upwards [he] with x hx; simp only [Function.comp_apply, hx]))

private theorem boundary_of_limit {n : ℕ} {P : Problem} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))} {p : ℝ} [Fact (1 ≤ p)]
    {g : PrescribedTrace P Ω hΩb hΩL p} {U : ℕ → SobolevSpace Ω p} {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hu : MemSobolev Ω 1 le_rfl u G)
    (hlim : Tendsto (fun j => Sv[m[Ω], (1 : ℝ)](U j, u) + Sg[m[Ω], (1 : ℝ)](U j, G)) atTop (𝓝 0))
    (hfix : ∀ j, FixedBoundary P Ω hΩb hΩL p g (U j)) :
    match P, g with
    | .dirichlet, g => ∀ V : SobolevSpace Ω p, Submodule.Quotient.mk V = g →
      ∃ w : ↥(zeroTraceSubspace Ω 1),
        (w : SobolevSpace Ω 1).value =ᵐ[m[Ω]] fun x => u x - V.value x
    | .neumann, _ => ∫ x, u x ∂m[Ω] = 0 := by
  cases P with
  | dirichlet =>
    intro V hV
    exact trace_of_limit hΩb hu hlim V
      (fun j => (Submodule.Quotient.eq (zeroTraceSubspace Ω p)).mp ((hfix j).trans hV.symm))
  | neumann =>
    exact mean_of_limit hΩb (by simpa only [ENNReal.ofReal_one] using hu.1)
      hfix (tendsto_components 1 hu.2.1.aestronglyMeasurable hlim).1

private theorem truncation_bounds_of_limit {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ν Λ : ℝ) (hstruct : SatisfiesCenteredStructure Ω p hp hpn ν Λ b)
    {lam : SignedMeasure ↥(P.carrier Ω)} {g : PrescribedTrace P Ω hΩb hΩL p}
    {μs : ℕ → SignedMeasure ↥(P.carrier Ω)} {U : ℕ → SobolevSpace Ω p}
    (hA : PureApprox P Ω hΩb hΩL p b lam g μs U)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {u : (Fin n → ℝ) → ℝ}
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hlim : CompactLimit hp hpn b (U ∘ τ) u G)
    (Du : (Fin n → ℝ) → (Fin n → ℝ)) (hDu : MemSobolev Ω 1 le_rfl u Du) :
    (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Ω : Set (Fin n → ℝ)) →
      ∃ C : ℝ, ∀ (k : ℝ), 0 < k → truncEnergy p K k u Du ≤ ENNReal.ofReal (C * k)) ∧
    (P = .neumann → ∀ (k : ℝ) (hk : 0 < k),
      MemSobolev Ω p (by linarith) (fun x => trunc k hk (u x))
        (fun x => if |u x| < k then Du x else 0) ∧
      ∀ ν' Λ' : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν' Λ' b →
        ENNReal.ofReal ν' * truncEnergy p Ω k u Du ≤ ENNReal.ofReal k * lam.totalVariation
            Set.univ) := by
  have hs₁ := (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have hGD := gradient_eq_of_value_eq (hlim.2.2.1 1 le_rfl hs₁).1 hDu EventuallyEq.rfl
  have hEq (K : Set (Fin n → ℝ)) (hK : K ⊆ (Ω : Set (Fin n → ℝ))) (k : ℝ) :
      truncEnergy p K k u G = truncEnergy p K k u Du := by
    apply lintegral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono hK le_rfl) hGD] with x hx
    rw [hx]
  have hc := (compact_approx P Ω hΩb hΩc hΩL p hp hpn b ν Λ hstruct hA).2.1
  refine ⟨fun K hK hKΩ => ?_, fun hP k hk => ?_⟩
  · obtain ⟨C, hC⟩ := hc K hK (Or.inl hKΩ)
    refine ⟨C, fun k hk => ?_⟩
    rw [← hEq K hKΩ]
    simpa only [inter_eq_left.mpr hKΩ] using hC τ hτ u G hlim k hk
  · obtain ⟨C, hC⟩ := hc (closure (Ω : Set (Fin n → ℝ))) hΩb.isCompact_closure (Or.inr ⟨hP, rfl⟩)
    have hE : truncEnergy p Ω k u Du < ⊤ := by
      rw [← hEq (Ω : Set (Fin n → ℝ)) subset_rfl]
      have hle := hC τ hτ u G hlim k hk
      rw [inter_eq_right.mpr subset_closure] at hle
      exact hle.trans_lt ENNReal.ofReal_lt_top
    refine ⟨truncation_of_finite_energy hΩb (by linarith) hDu k hk hE, ?_⟩
    intro ν' Λ' hb'
    rw [← hEq (Ω : Set (Fin n → ℝ)) subset_rfl]
    exact (compact_approx P Ω hΩb hΩc hΩL p hp hpn b ν' Λ' hb' hA).2.2 hP τ hτ u G hlim k hk

/-- `pureprop#step3`: every strict approximation selects the same
limit along the whole sequence. The limit has the prescribed trace or zero mean and satisfies
the local linear truncation bound and the global Neumann truncation estimate. -/
theorem pureprop.step3 {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hbal : P = .neumann → lam Set.univ = 0)
    (g : PrescribedTrace P Ω hΩb hΩL p) :
    letI : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
    let IsApprox (μs : ℕ → SignedMeasure ↥(P.carrier Ω))
        (U : ℕ → SobolevSpace Ω p) : Prop :=
      match P, lam, g, μs with
      | .dirichlet, lam, g, μs =>
        ∃ gs : ℕ → TraceSpace Ω hΩb hΩL p,
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b lam 0 g μs 0 gs U
      | .neumann, lam, _, μs =>
        IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b lam 0 μs 0 U
    ∃ u : (Fin n → ℝ) → ℝ,
      (∀ (μs : ℕ → SignedMeasure ↥(P.carrier Ω)) (U : ℕ → SobolevSpace Ω p),
        IsApprox μs U → Selects Ω hΩb p hp hpn b U u) ∧
      (match P, g with
        | .dirichlet, g => ∀ G : SobolevSpace Ω p, Submodule.Quotient.mk G = g →
          ∃ w : ↥(zeroTraceSubspace Ω 1),
            (w : SobolevSpace Ω 1).value =ᵐ[m[Ω]] fun x => u x - G.value x
        | .neumann, _ => ∫ x, u x ∂m[Ω] = 0) ∧
      ∀ Du : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl u Du →
        (∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Ω : Set (Fin n → ℝ)) →
          ∃ C : ℝ, ∀ (k : ℝ), 0 < k →
            ∫⁻ x in K, ENNReal.ofReal (len (if |u x| < k then Du x else 0) ^ p) ≤
              ENNReal.ofReal (C * k)) ∧
        (P = .neumann → ∀ (k : ℝ) (hk : 0 < k),
          MemSobolev Ω p (by linarith) (fun x => trunc k hk (u x))
            (fun x => if |u x| < k then Du x else 0) ∧
          ∀ ν Λ : ℝ, SatisfiesCenteredStructure Ω p hp hpn ν Λ b →
            ENNReal.ofReal ν * ∫⁻ x, ENNReal.ofReal
                (len (if |u x| < k then Du x else 0) ^ p) ∂m[Ω] ≤
              ENNReal.ofReal k * lam.totalVariation Set.univ) := by
  intro IsApprox
  let : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hb' := hb
  obtain ⟨ν, Λ, _, hνΛ, hbstruct, _⟩ := hb'
  obtain ⟨μ₀, U₀, hA₀, hFix₀⟩ := discretized_approx P Ω hΩb hΩc hΩL p hp hpn b hb lam hbal g
  obtain ⟨τ, hτ, u, G, hu⟩ := (compact_approx P Ω hΩb hΩc hΩL p hp hpn b ν Λ hbstruct hA₀).1
    id strictMono_id
  have hSub : CompactLimit hp hpn b (U₀ ∘ τ) u G := hu
  have hs₁ := (show 1 < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  obtain ⟨hmem, hstrong⟩ := hSub.2.2.1 1 le_rfl hs₁
  refine ⟨u, fun μs U hA => ?_, ?_, ?_⟩
  · exact selects_of_common_cluster P Ω hΩb hΩc hΩL p hp hpn b hb ν Λ hνΛ hbstruct
      lam hbal g hA₀ (μs := μs) (by cases P <;> exact hA) hτ hSub.2.2.1
  · have hbdry := boundary_of_limit hmem hstrong (fun j => hFix₀ (τ j))
    cases P <;> exact hbdry
  · exact truncation_bounds_of_limit P Ω hΩb hΩc hΩL p hp hpn b ν Λ hbstruct hA₀ hτ hSub

end PLaplace.Paper

end
