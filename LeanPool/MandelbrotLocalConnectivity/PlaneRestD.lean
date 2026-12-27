/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.AreaMap

/-! ## 7. Parabolic cycles -/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.PlaneRest
open MLC.FinOrb MLC.Vertex
open Asymptotics

/-- the order of a zero from an expansion -/
lemma order_of_expansion {G : ℂ → ℂ} {α a : ℂ} {k : ℕ} (hG : AnalyticAt ℂ G α) (ha : a ≠ 0)
    (h : (fun u => G (α + u) - a * u ^ (k + 1)) =O[𝓝 0] fun u => u ^ (k + 2)) :
    analyticOrderAt G α = (k + 1 : ℕ) :=
  by
  set M : ℂ → ℂ := fun z => a * (z - α) ^ (k + 1) with hM
  set R : ℂ → ℂ := fun z => G z - M z with hR
  have hMa : AnalyticAt ℂ M α := by fun_prop
  have hRa : AnalyticAt ℂ R α := hG.sub hMa
  have hMo : analyticOrderAt M α = (k + 1 : ℕ) :=
    hMa.analyticOrderAt_eq_natCast.2
      ⟨fun _ => a, analyticAt_const, ha,
        Eventually.of_forall fun z => by simp only [hM, smul_eq_mul]; ring⟩
  have hRb : R =O[𝓝 α] fun z => (z - α) ^ (k + 2) :=
    by
    have h1 : Tendsto (fun z : ℂ => z - α) (𝓝 α) (𝓝 0) := by
      have := (by fun_prop : Continuous fun z : ℂ => z - α).tendsto α;
      rwa [sub_self] at this
    refine (h.comp_tendsto h1).congr (fun z => ?_) fun z => rfl
    simp only [hR, hM, comp_apply, add_sub_cancel]
  have hRo : ((k + 1 : ℕ) : ℕ∞) < analyticOrderAt R α :=
    by
    by_contra! hle
    have hne : analyticOrderAt R α ≠ ⊤ := fun h => by
      rw [h] at hle
      exact absurd hle (by simp)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hm] at hle
    have hle : m ≤ k + 1 := by exact_mod_cast hle
    obtain ⟨d, hd, hd0⟩ : ∃ d, k + 2 = d + m ∧ d ≠ 0 := ⟨k + 2 - m, by omega, by omega⟩
    obtain ⟨g, g1, g2, g3⟩ := hRa.analyticOrderAt_eq_natCast.1 hm.symm
    obtain ⟨C, hC⟩ := hRb.bound
    have h2 : Tendsto (fun z => C * ‖z - α‖ ^ d) (𝓝[≠] α) (𝓝 0) :=
      by
      have := (by fun_prop : Continuous fun z : ℂ => C * ‖z - α‖ ^ d).tendsto α
      rw [sub_self, norm_zero, zero_pow hd0, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun z => ‖g z‖) (𝓝[≠] α) (𝓝 ‖g α‖) :=
      g1.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h4 :=
      le_of_tendsto_of_tendsto h3 h2
        (by
          filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds g3,
            self_mem_nhdsWithin] with z e1 e2 e3
          have e3 : 0 < ‖z - α‖ := norm_pos_iff.2 (sub_ne_zero.2 e3)
          rw [e2, norm_smul, norm_pow, norm_pow, hd, pow_add] at e1
          exact le_of_mul_le_mul_left (by linarith) (pow_pos e3 m))
    exact g2 (norm_le_zero_iff.1 h4)
  have hs : G = M + R := by funext z; simp [hR]
  rw [hs, analyticOrderAt_add_eq_left_of_lt (by rw [hMo]; exact hRo), hMo]

/-- the critical orbit converges to a parabolic cycle -/
lemma crit_lim (hF : RootMap.Flower) {c α ξ : ℂ} {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hp : minimalPeriod (f c) α = q) (hd : HasDerivAt (f c)^[q] ξ α)
    (hξ : IsPrimitiveRoot ξ k) :
    ∃ j, Tendsto (fun i => (f c)^[q * k * i] 0) atTop (𝓝 ((f c)^[j] α)) :=
  by
  have hn0 : 0 < q * k := Nat.mul_pos hq hk
  obtain ⟨a, ha, hO⟩ := hF.leauFatou.nondeg hq hk hp hξ hd
  obtain ⟨v, hv0, hv⟩ := SatRoot.exists_attr hk ha
  obtain ⟨κ, h1, h2⟩ := hF.leauFatou c α (q * k) k a hn0 hk ha hO v hv
  have h2 : RootMap.Dir c α (q * k) k v κ := h2
  rw [(FinOrb.iter_deriv c κ (q * k)).deriv, Finset.prod_eq_zero_iff] at h1
  obtain ⟨j, -, hj⟩ := h1
  have hj : (f c)^[j] κ = 0 := (mul_eq_zero.1 hj).resolve_left two_ne_zero
  refine
    ⟨j,
      ((((differentiable_f c).iterate j).continuous.tendsto α).comp (h2.lim hk)).congr
        fun i => ?_⟩
  simp only [comp_apply]
  rw [← iterate_add_apply, add_comm, iterate_add_apply, hj]

/-- **`AMap.ParabolicFact`** from the flower theorem -/
theorem parabolicFact (hF : RootMap.Flower) : AMap.ParabolicFact :=
  by
  intro c α q k hq hk hp hξ
  have hdiff : ∀ (n : ℕ) (z : ℂ), HasDerivAt (f c)^[n] (m n c z) z := fun n z =>
    (((differentiable_f c).iterate n).differentiableAt (x := z)).hasDerivAt
  constructor
  · intro z hz h1
    have hN : 0 < k * q := Nat.mul_pos hk hq
    have hzp : IsPeriodicPt (f c) (k * q) z := hz
    set q' := minimalPeriod (f c) z with hq'
    have hq'0 : 0 < q' := hzp.minimalPeriod_pos hN
    obtain ⟨s, hs⟩ : q' ∣ k * q := hzp.minimalPeriod_dvd
    have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hs; omega
    have hfz : (f c)^[q'] z = z := iterate_minimalPeriod
    have h2 : (m q' c z) ^ s = 1 :=
      by
      have h3 := HasDerivAt.iterate z (hdiff q' z) hfz s
      rw [← iterate_mul, ← hs] at h3
      exact h3.unique (by rw [← h1]; exact hdiff _ z)
    set k' := orderOf (m q' c z) with hk'
    have hk'0 : 0 < k' := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨s, hs0, h2⟩)
    obtain ⟨t, ht⟩ : k' ∣ s := orderOf_dvd_of_pow_eq_one h2
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ht; omega
    obtain ⟨j, hj⟩ := crit_lim hF hq hk hp (hdiff q α) hξ
    obtain ⟨j', hj'⟩ :=
      crit_lim hF hq'0 hk'0 hq'.symm (hdiff q' z) (IsPrimitiveRoot.orderOf _)
    have hj'' : Tendsto (fun i => (f c)^[q * k * i] 0) atTop (𝓝 ((f c)^[j'] z)) :=
      by
      refine
        (hj'.comp
              (tendsto_id.const_mul_atTop' ht0 :
                Tendsto (fun i => t * i) atTop atTop)).congr
          fun i => ?_
      simp only [comp_apply]; congr 1
      rw [mul_comm q k, hs, ht]; ring_nf
    have he := tendsto_nhds_unique hj hj''
    refine ⟨(q' * (j' + 1) - j') + j, ?_⟩
    have hle : j' ≤ q' * (j' + 1) := by nlinarith
    rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel hle, iterate_mul]
    exact iterate_fixed hfz _
  · obtain ⟨a, ha, hO⟩ := hF.leauFatou.nondeg hq hk hp hξ (hdiff q α)
    have hA : AnalyticAt ℂ (fun z => (f c)^[k * q] z - z) α :=
      (((differentiable_f c).iterate _).analyticAt α).sub analyticAt_id
    refine order_of_expansion hA ha (hO.congr_left fun u => ?_)
    rw [mul_comm q k]; ring

end MLC.PlaneRest
