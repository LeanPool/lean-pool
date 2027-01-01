/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParaJD
public import LeanPool.MandelbrotLocalConnectivity.ParaJE
public import LeanPool.MandelbrotLocalConnectivity.RootMap
public import LeanPool.MandelbrotLocalConnectivity.AreaMap

/-!
# The bounded Fatou components of a parabolic quadratic polynomial are Jordan domains

* `crit_attr`: the critical values of `f_c^n` are attracted to a parabolic cycle, without meeting
  it (from the flower theorem);
* `boe_ext`: **the Böttcher map extends continuously to the circle** if `f_c` has an attracting or
  parabolic cycle;
* `charts_of_ext`: if the Böttcher map extends continuously, the components of the interior of the
  filled Julia set are Jordan domains;
* `paraJordan`: **`RootMap.ParaJordan`**, from the flower theorem and the Böttcher maps.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.ParaJ
open MLC.FinOrb MLC.ArcOrder MLC.CoverFacts MLC.HypJ MLC.RayL MLC.Centers

variable {c x : ℂ} {Φ : ℂ → ℂ} {n l q : ℕ}

/-- the derivative of an iterate of the return map -/
lemma deriv_one (hx : (f c)^[l] x = x) (hd : deriv (f c)^[l] x ^ q = 1) :
    HasDerivAt (f c)^[l * q] 1 x :=
  by
  have h := HasDerivAt.iterate x (((iter_diff c l) x).hasDerivAt) hx q
  rwa [hd, ← iterate_mul] at h

/-- **The critical values of `f_c^n` are attracted to the points of a parabolic cycle**, and do
not meet them. -/
theorem crit_attr (hF : RootMap.Flower) (hn : 0 < n) (hx : (f c)^[n] x = x) (hd : HasDerivAt (f
    c)^[n] 1 x) : Crt c n ((Finset.range (2 * n + 1)).image fun j => (f c)^[j] x) := by
  obtain ⟨N, g, hN, -, hg0, -, hO⟩ := SatRoot.exists_expansion hn hx hd
  obtain ⟨v, hv0, hv⟩ := SatRoot.exists_attr hN hg0
  obtain ⟨κ, h1, h2⟩ := hF.leauFatou c x n N (g 0) hn hN hg0 hO v hv
  have h2 : RootMap.Dir c x n N v κ := h2
  have hl := h2.lim hN
  -- the orbit does not meet the fixed point
  have hne : ∀ k, (f c)^[n * k] κ ≠ x := fun k hk => by
    refine hv0 (tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop k] with i hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.mul_add, Nat.add_comm (n * k), iterate_add_apply, hk, iterate_mul, iterate_fixed hx,
        sub_self, mul_zero]
  rw [(FinOrb.iter_deriv c κ n).deriv, Finset.prod_eq_zero_iff] at h1
  obtain ⟨j, hj, h1⟩ := h1
  have hj' := Finset.mem_range.1 hj
  have h0 : (f c)^[j] κ = 0 := (mul_eq_zero.1 h1).resolve_left two_ne_zero
  intro i hi
  have hiκ : (f c)^[i] c = (f c)^[i + 1 + j] κ := by
    rw [iterate_add_apply, h0, iterate_add_apply]; simp [f]
  have hcomm : ∀ k, (f c)^[n * k] ((f c)^[i] c) = (f c)^[i + 1 + j] ((f c)^[n * k] κ) := fun k => by
    rw [hiκ, ← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]
  refine ⟨(f c)^[i + 1 + j] x, Finset.mem_image.2 ⟨i + 1 + j, Finset.mem_range.2 (by omega), rfl⟩,
      ?_, fun k hk => ?_⟩
  · exact (((iter_diff c (i + 1 + j)).continuous.tendsto x).comp hl).congr fun k => (hcomm k).symm
  · rw [hcomm] at hk
    have hle : i + 1 + j ≤ n * (i + 1 + j) := Nat.le_mul_of_pos_left _ hn
    have h3 := congrArg (f c)^[n * (i + 1 + j) - (i + 1 + j)] hk
    rw [← iterate_add_apply, ← iterate_add_apply (f c) _ _ x, Nat.sub_add_cancel hle,
        ← iterate_add_apply, ← Nat.mul_add, iterate_mul (f c) n (i + 1 + j), iterate_fixed hx] at h3
    exact hne _ h3

/--
**The Böttcher map extends continuously to the circle** if `f_c` has an attracting or parabolic
cycle.
-/
theorem boe_ext (hF : RootMap.Flower) (hΦ : Boettcher c Φ) (hl : 0 < l)
    (hx : (f c)^[l] x = x)
    (hd : ‖deriv (f c)^[l] x‖ < 1 ∨ ∃ q : ℕ, 0 < q ∧ deriv (f c)^[l] x ^ q = 1) :
    ∃ ψ : ℂ → ℂ,
      ContinuousOn ψ {z | 1 ≤ ‖z‖} ∧
        EqOn ψ Φ {z | 1 < ‖z‖} ∧ frontier {z | Gr c z = 0} ⊆ ψ '' sphere 0 1 :=
  by
  rcases hd with hd | ⟨q, hq, hd⟩
  · exact ext_attr riemann hl hx hd hΦ
  · have hn : 0 < l * q := Nat.mul_pos hl hq
    have h1 := deriv_one hx hd
    have hxn : (f c)^[l * q] x = x := by rw [iterate_mul]; exact iterate_fixed hx q
    refine ext_para hΦ hn (fun a ha => ?_) (crit_attr hF hn hxn h1)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨AMap.iter_fix hxn j, ?_⟩
    have h2 := (((iter_diff c (l * q)) ((f c)^[j] x))).hasDerivAt
    rwa [show deriv (f c)^[l * q] ((f c)^[j] x) = 1 from
        (AMap.m_iter hxn j).trans h1.deriv] at
      h2

/--
**If the Böttcher map extends continuously to the circle, the components of the interior of the
filled Julia set are Jordan domains.**
-/
theorem charts_of_ext (hS : Annul.Schoenflies) (hΦ : Boettcher c Φ) {ψ : ℂ → ℂ}
    (hc : ContinuousOn ψ {z | 1 ≤ ‖z‖}) (he : EqOn ψ Φ {z | 1 < ‖z‖})
    (hf : frontier {z | Gr c z = 0} ⊆ ψ '' sphere 0 1) : RootMap.Charts c := fun z hz =>
  by
  have hcl : IsClosed (KJ c) := KJ_closed c
  have hK : IsCompact (KJ c) :=
    Metric.isCompact_of_isClosed_isBounded hcl
      (isBounded_iff_forall_norm_le.2
        ⟨_, fun z (hz : Gr c z = 0) =>
          (norm_le_exp_Lp z).trans
            (Real.exp_le_exp.2 ((Lp_le c z).trans (add_le_add_left hz.le _)))⟩)
  have hKe : (KJ c)ᶜ = Φ '' {w | 1 < ‖w‖} :=
    by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, h⟩ :=
        boettcher_onto hΦ (lt_of_le_of_ne (Gr_nonneg c y) fun h => hy h.symm)
      exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, rfl⟩ (h : Gr c (Φ w) = 0)
      rw [Gr_boettcher hΦ hw] at h; exact (Real.log_pos hw).ne' h
  have hKc : IsPreconnected (KJ c)ᶜ := by
    rw [hKe]
    exact ArmWire.ext_preconn.image _ hΦ.diff.continuousOn
  have hfe : frontier (KJ c) = ψ '' sphere 0 1 := by
    refine subset_antisymm hf ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have := mem_closure_iff_nhdsWithin_neBot.1 (ArmWire.ext_sub (show 1 ≤ ‖u‖ from hu1.ge))
    have h1 : Tendsto Φ (𝓝[{w | 1 < ‖w‖}] u) (𝓝 (ψ u)) :=
      ((hc u hu1.ge).mono_left (nhdsWithin_mono u ArmWire.ext_sub')).congr'
        (by filter_upwards [self_mem_nhdsWithin] with w hw using he hw)
    have h2 : ψ u ∈ closure (KJ c)ᶜ :=
      mem_closure_of_tendsto h1
        (by filter_upwards [self_mem_nhdsWithin] with w hw; rw [hKe]; exact ⟨w, hw, rfl⟩)
    have h3 : Gr c (ψ u) = 0 :=
      by
      refine tendsto_nhds_unique (((Delay.Gr_continuous c).tendsto _).comp h1) ?_
      have h4 :
        Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[{w | 1 < ‖w‖}] u) (𝓝 (Real.log ‖u‖)) :=
        ((Real.continuousAt_log (by rw [hu1]; exact one_ne_zero)).tendsto.comp
              (continuous_norm.tendsto u)).mono_left
          nhdsWithin_le_nhds
      rw [hu1, Real.log_one] at h4
      exact
        h4.congr'
          (by
            filter_upwards [self_mem_nhdsWithin] with w hw using (Gr_boettcher hΦ hw).symm)
    rw [hcl.frontier_eq]
    exact ⟨h3, by rwa [closure_compl] at h2⟩
  have hlc : LocallyConnectedSpace (frontier (KJ c)) := by
    rw [hfe]
    exact
      TauCeti.locallyConnectedSpace_image_of_isCompact (isCompact_sphere _ _)
        (hc.mono fun w hw => (mem_sphere_zero_iff_norm.1 hw).ge)
  obtain ⟨Ψ, h1, h2, h3, h4, -⟩ :=
    comp_chart hS hK hKc hlc (show z ∈ interior (KJ c) from hz)
  exact ⟨Ψ, ⟨h1, h2, h3⟩, h4⟩

/-- the critical orbit of a polynomial with a parabolic cycle is bounded -/
lemma crit_K (hF : RootMap.Flower) (hn : 0 < n) (hx : (f c)^[n] x = x)
    (hd : HasDerivAt (f c)^[n] 1 x) : Gr c 0 = 0 :=
  by
  obtain ⟨a, -, h1, -⟩ := crit_attr hF hn hx hd 0 hn
  obtain ⟨B, hB⟩ := h1.norm.bddAbove_range
  have h2 : Gr c c = 0 := Gr_zero_of hn (B := B) fun j => hB (mem_range_self j)
  have h3 := Gr_iter c 0 1
  rw [iterate_one, show f c 0 = c by simp [f], h2] at h3
  linarith

/--
**`RootMap.ParaJordan`**: the bounded Fatou components of a parabolic quadratic polynomial are
Jordan domains. From the flower theorem and the Böttcher maps `Y · c`.
-/
theorem paraJordan (hS : Annul.Schoenflies) (hF : RootMap.Flower) {Y : ℂ → ℂ → ℂ}
    (hY : RecordWire.Boe Y) : RootMap.ParaJordan := fun c x l hl hx hq =>
  by
  obtain ⟨q, hq0, hd⟩ := hq
  have hn : 0 < l * q := Nat.mul_pos hl hq0
  have h0 := crit_K hF hn (by rw [iterate_mul]; exact iterate_fixed hx q) (deriv_one hx hd)
  have hΦ := ArmWire.boe_boettcher hY h0
  obtain ⟨ψ, h1, h2, h3⟩ := boe_ext hF hΦ hl hx (Or.inr ⟨q, hq0, hd⟩)
  exact charts_of_ext hS hΦ h1 h2 h3

end MLC.ParaJ
