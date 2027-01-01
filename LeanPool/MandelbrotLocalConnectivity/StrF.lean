/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StrE
public import LeanPool.MandelbrotLocalConnectivity.LitA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.QC.MRMT.Uniqueness

/-! # Uniqueness of the straightening

`Trans.eq`: hybrid equivalent quadratic polynomials with connected filled Julia sets are equal
[DH85, Chapter I, Corollary 3 of Proposition 6]. The map equal to the hybrid conjugacy `T` on the
filled Julia set and to the conformal conjugacy `B` outside is metrically quasiconformal on `ℂ`,
because `|B - T|` is at most a constant times the distance from the filled Julia set
(`Trans.near`). It is conformal at almost every point; so it is affine. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Str
open MLC.Gehr MLC.Fib MLC.FinOrb MLC.Btt MLC.BersR
open NoWanderingDomains

variable {y y' : ℂ} {Ω : Set ℂ} {T : ℂ → ℂ} {H : ℝ}

/--
two maps that agree on a measurable set and are differentiable almost everywhere have the same
derivative at almost every point of the set
-/
lemma ae_fderiv_eq {F T : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hF : ∀ᵐ z, z ∈ S → DifferentiableAt ℝ F z) (hT : ∀ᵐ z, z ∈ S → DifferentiableAt ℝ T z)
    (h : EqOn F T S) : ∀ᵐ z, z ∈ S → fderiv ℝ F z = fderiv ℝ T z :=
  by
  filter_upwards [hF, hT,
    (ae_restrict_iff' hS).1 (Coarea.ae_uniqueDiffWithinAt_of_measurableSet hS)] with z h1 h2
    h3 hz
  exact
    (h3 hz).eq (h1 hz).hasFDerivAt.hasFDerivWithinAt
      ((h2 hz).hasFDerivAt.hasFDerivWithinAt.congr h (h hz))

/--
**gluing along a closed set**: if `T` is metrically quasiconformal near `K`, `B` is injective and
holomorphic outside `K`, and `|B - T|` is at most a constant times the distance from `T(K)`, then
`T` on `K` with `B` outside is metrically quasiconformal
-/
theorem glue {K U : Set ℂ} {B T F : ℂ → ℂ} {C : ℝ} (hK : IsClosed K) (hT : MQc Ω T H)
    (hKU : K ⊆ U) (hU : IsOpen U) (hUΩ : U ⊆ Ω) (hC : 0 ≤ C) (hB : DifferentiableOn ℂ B Kᶜ)
    (hFK : EqOn F T K) (hFB : EqOn F B Kᶜ) (hF : Function.Injective F)
    (hn :
      ∀ a ∈ U,
        a ∉ K → ∀ z ∈ K, ‖B a - T a‖ ≤ C * ‖T a - T z‖ ∧ ‖B a - T a‖ ≤ C * ‖B a - T z‖) :
    ∃ H', MQc univ F H' :=
  by
  have h1 :
    ∀ z ∈ K,
      ∀ a ∈ U,
        dist (F a) (F z) ≤ (1 + C) * dist (T a) (T z) ∧
          dist (T a) (T z) ≤ (1 + C) * dist (F a) (F z) :=
    fun z hz a ha => by
    rw [hFK hz]
    by_cases haK : a ∈ K
    · rw [hFK haK]; have := dist_nonneg (x := T a) (y := T z); constructor <;> nlinarith
    · obtain ⟨n1, n2⟩ := hn a ha haK z hz
      rw [hFB haK]
      simp only [dist_eq_norm]
      have e1 : ‖B a - T z‖ ≤ ‖B a - T a‖ + ‖T a - T z‖ := by
        have := norm_add_le (B a - T a) (T a - T z); rwa [sub_add_sub_cancel] at this
      have e2 : ‖T a - T z‖ ≤ ‖B a - T a‖ + ‖B a - T z‖ := by
        have := norm_add_le (T a - B a) (B a - T z);
        rwa [sub_add_sub_cancel, norm_sub_rev (T a) (B a)] at this
      constructor <;> linarith
  have hFd : DifferentiableOn ℂ F Kᶜ := hB.congr hFB
  have hM := of_hol hK.isOpen_compl hFd hF.injOn
  refine
    ⟨max 2 ((1 + C) * (H * (1 + C))), isOpen_univ, fun z _ =>
      ContinuousAt.continuousWithinAt ?_, hF.injOn, fun z _ => ?_⟩
  · by_cases hz : z ∈ K
    · have hc : ContinuousAt T z := hT.cont.continuousAt (hT.isOpen.mem_nhds (hUΩ (hKU hz)))
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero] at hc ⊢
      refine
        squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
          (by simpa using hc.const_mul (1 + C))
      filter_upwards [hU.mem_nhds (hKU hz)] with a ha using (h1 z hz a ha).1
    · exact hFd.continuousOn.continuousAt (hK.isOpen_compl.mem_nhds hz)
  · by_cases hz : z ∈ K
    · obtain ⟨R, hR, hRU⟩ := nhds_basis_ball.mem_iff.1 (hU.mem_nhds (hKU hz))
      filter_upwards [hT.met z (hUΩ (hKU hz)), Ioo_mem_nhdsGT hR] with r hr hrR a b ha hb
      have ha' : a ∈ U := hRU (by rw [mem_ball, ha]; exact hrR.2)
      have hb' : b ∈ U := hRU (by rw [mem_ball, hb]; exact hrR.2)
      have h2 := (h1 z hz a ha').1
      have h3 := (h1 z hz b hb').2
      have h4 := hr a b ha hb
      have h4' := hr b a hb ha
      have hd := dist_nonneg (x := F b) (y := F z)
      have hTb := dist_nonneg (x := T b) (y := T z)
      have hTa := dist_nonneg (x := T a) (y := T z)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)
      rcases le_or_gt 0 H with hH | hH
      · calc
          _ ≤ (1 + C) * dist (T a) (T z) := h2
          _ ≤ (1 + C) * (H * dist (T b) (T z)) := by gcongr
          _ ≤ (1 + C) * (H * ((1 + C) * dist (F b) (F z))) := by gcongr
          _ = _ := by ring
      · have h5 : dist (T b) (T z) = 0 := by nlinarith
        have h6 : T b = T z := dist_eq_zero.1 h5
        have h7 := hT.inj (hUΩ hb') (hUΩ (hKU hz)) h6
        rw [h7, dist_self] at hb
        exact absurd hb hrR.1.ne
    · filter_upwards [hM.met z hz] with r hr a b ha hb
      exact (hr a b ha hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

/-- **hybrid equivalent quadratic polynomials with connected filled Julia sets are equal** -/
theorem Trans.eq (A : Trans y y' Ω T H) (hy : y ∈ M) (hy' : y' ∈ M) : y = y' := by
  classical
  obtain ⟨δ, C, hδ, hC, hδΩ, hn⟩ := A.near hy hy'
  have hKc : IsCompact (FJ y) := RootActual.Kf_compact y
  have hKi : ∀ {z}, z ∈ FJ y ↔ Gr y z = 0 := fun {z} => by rw [FJ_eq]; rfl
  have hKp : ∀ {z}, z ∉ FJ y → 0 < Gr y z := fun {z} h => (Gr_nonneg y z).lt_of_ne' fun h0 => h
      (hKi.2 h0)
  set F : ℂ → ℂ := fun z => if z ∈ FJ y then T z else Bc y y' z with hF
  have hFK : EqOn F T (FJ y) := fun z hz => ite_eq_left hz
  have hFB : EqOn F (Bc y y') (FJ y)ᶜ := fun z hz => ite_eq_right hz
  have hGF : ∀ z, Gr y' (F z) = Gr y z := fun z => by
    by_cases hz : z ∈ FJ y
    · rw [hFK hz, hKi.1 hz, A.zero (hKi.1 hz)]
    · obtain ⟨h1, h2⟩ := Bo_spec hy (hKp hz)
      rw [hFB hz, Bc, Yb_gr' hy' h1, ← Yb_gr' hy h1, h2]
  have hFi : Function.Injective F := fun a b e => by
    have h1 : Gr y a = Gr y b := by rw [← hGF, ← hGF, e]
    by_cases ha : a ∈ FJ y
    · have hb : b ∈ FJ y := by rw [hKi, ← h1]; exact hKi.1 ha
      rw [hFK ha, hFK hb] at e
      exact A.mqc.inj (A.sub ha) (A.sub hb) e
    · have hb : b ∉ FJ y := fun hb => ha (by rw [hKi, h1]; exact hKi.1 hb)
      obtain ⟨a1, a2⟩ := Bo_spec hy (hKp ha)
      obtain ⟨b1, b2⟩ := Bo_spec hy (hKp hb)
      rw [hFB ha, hFB hb] at e
      have h3 : Bo y a = Bo y b := (boett hy').inj a1 b1 e
      rw [← a2, ← b2, h3]
  have hBd : DifferentiableOn ℂ (Bc y y') (FJ y)ᶜ := (boett hy').diff.comp ((Bo_hol hy).mono fun z
      hz => hKp hz) fun z hz => (Bo_spec hy (hKp hz)).1
  obtain ⟨H', hM⟩ := glue (U := {z | Gr y z < δ}) hKc.isClosed A.mqc (fun z hz => by
      change Gr y z < δ; rw [hKi.1 hz]; exact hδ) (isOpen_lt (Delay.Gr_continuous y)
      continuous_const) hδΩ hC hBd hFK hFB hFi
    fun a ha haK z hz => hn a (hKp haK) ha (T z) (A.zero (hKi.1 hz))
  -- complex differentiable almost everywhere
  have hae : ∀ᵐ z, DifferentiableAt ℂ F z := by
    filter_upwards [hM.ae_diff, A.hol, ae_fderiv_eq hKc.measurableSet (hM.ae_diff.mono fun z h _
        => h (mem_univ z)) (A.mqc.ae_diff.mono fun z h hz => h (A.sub hz)) hFK] with z h1 h2 h3
    by_cases hz : z ∈ FJ y
    · refine (differentiableAt_iff_restrictScalars ℝ (h1 (mem_univ z))).2 ⟨fderiv ℂ T z, ?_⟩
      rw [h3 hz, (h2 hz).fderiv_restrictScalars ℝ]
    · exact (hBd.congr hFB).differentiableAt (hKc.isClosed.isOpen_compl.mem_nhds hz)
  have hFd : Differentiable ℂ F := differentiableOn_univ.1 (hM.holomorphic' isOpen_univ subset_rfl
      (by rw [Measure.restrict_univ]; exact hae))
  obtain ⟨α, β, hα, hαβ⟩ := eq_affine_of_differentiable_of_injective hFd hFi
  -- the dynamics
  have hdyn : ∀ z, F (f y z) = f y' (F z) := fun z => by
    by_cases hz : z ∈ FJ y
    · have h1 : f y z ∈ FJ y := by rw [hKi, Gr_f, hKi.1 hz, mul_zero]
      rw [hFK hz, hFK h1, A.dyn z (A.sub hz)]
    · have h0 := hKp hz
      have h1 : f y z ∉ FJ y := fun h => by rw [hKi, Gr_f] at h; linarith
      rw [hFB hz, hFB h1, Bc, Bc, Bo_dyn hy h0]
      exact ((boett hy').step _ (Bo_spec hy h0).1).symm
  have e : ∀ z : ℂ, α * (z ^ 2 + y) + β = (α * z + β) ^ 2 + y' :=
      fun z => by have := hdyn z; rw [hαβ] at this; exact this
  have e0 := e 0
  have e1 := e 1
  have e2 := e (-1)
  have h1 : α * β = 0 := by linear_combination (e2 - e1) / 4
  have hβ : β = 0 := (mul_eq_zero.1 h1).resolve_left hα
  have h2 : α * (α - 1) = 0 := by rw [hβ] at e0 e1; linear_combination e0 - e1
  have hα1 : α = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hα)
  rw [hβ, hα1] at e0
  linear_combination e0

open MLC.HC (QL Kf Cls) in
/--
**uniqueness of the straightening** [DH85, Chapter I, Corollary 3 of Proposition 6], proved
-/
theorem strUnique : Lit.StrUnique :=
  by
  intro g U V y y' hQ h₁ h₂
  obtain ⟨ψ₁, k₁⟩ := Fib.hyb_iff.1 h₁.2.2
  obtain ⟨ψ₂, k₂⟩ := Fib.hyb_iff.1 h₂.2.2
  have hg : ∀ z ∈ Kf g U, ContinuousAt g z := fun z hz =>
    (hQ.diff.differentiableAt (hQ.isOpen.mem_nhds (hz 0))).continuousAt
  have hm : MapsTo g (Kf g U) (Kf g U) := fun z hz n => by
    rw [← Function.iterate_succ_apply]; exact hz (n + 1)
  obtain ⟨Ω, T, H, A⟩ := transit hQ.isCompact_Kf hg hm k₁ k₂
  exact Subtype.ext (A.eq y.property y'.property)

end MLC.Str
