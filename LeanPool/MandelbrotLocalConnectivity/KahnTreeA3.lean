/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.CoverH

/-! # `BasinJordan` from the theorem on hyperbolic quadratic polynomials

`basinJordan`: the hypothesis `AlignM.BasinJordan` of `MLC/AlignModel.lean` follows from
`CoverFacts.HypJordan`, the Schoenflies theorem and the Riemann mapping theorem.
-/

public section

noncomputable section
open Set Filter Topology Metric Complex

namespace MLC.KahnTree
open MLC.AlignM (BB UU JordanDomain BasinJordan)
open MLC.CoverFacts

/-- a bounded domain bounded by a Jordan curve has a closed Jordan domain as its closure -/
lemma jordan_closure (hS : Annul.Schoenflies) {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    (hJ : JordanBdry U) : JordanDomain (closure U) :=
  by
  obtain ⟨γ, g1, g2, g3⟩ := hJ
  let e : ℝ → ℂ := fun t => exp (2 * Real.pi * t * I)
  have he : ∀ t, e t ∈ sphere (0 : ℂ) 1 := fun t =>
    by
    have : e t = exp ((2 * Real.pi * t : ℝ) * I) := by simp [e]
    rw [mem_sphere_zero_iff_norm, this, norm_exp_ofReal_mul_I]
  have hec : Continuous e := by fun_prop
  let J : ℝ → ℂ := fun t => γ ⟨e t, he t⟩
  have hJc : Continuous J := g1.comp (hec.subtype_mk he)
  have h01 : J 0 = J 1 := by
    have : e 0 = e 1 := by simp [e]
    simp only [J, this]
  have hinj : InjOn J (Ico 0 1) := fun s hs t ht h =>
    by
    have h1 : e s = e t := congrArg Subtype.val (g2 h)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h2 : (s : ℂ) = t + n :=
      by
      have : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      refine mul_left_cancel₀ this ?_; linear_combination hn
    have h3 : s = t + n := by exact_mod_cast h2
    have h4 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h5 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
    have h6 : n = 0 := by
      have h4 : n < 1 := by exact_mod_cast h4
      have h5 : -1 < n := by exact_mod_cast h5
      omega
    rw [h3, h6]; simp
  have him : J '' Icc 0 1 = frontier U := by
    rw [← g3]
    refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact ⟨_, rfl⟩) ?_
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨θ, hθ⟩ := (norm_eq_one_iff w).1 hw
    refine
      ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    simp only [J]; congr 1; refine Subtype.ext ?_
    change e _ = w
    rw [← hθ]
    refine exp_eq_exp_iff_exists_int.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
    have h1 : (θ : ℂ) = (θ / (2 * Real.pi) : ℝ) * (2 * Real.pi) := by push_cast; field_simp
    have h2 :
      ((Int.fract (θ / (2 * Real.pi)) : ℝ) : ℂ) =
        (θ / (2 * Real.pi) : ℝ) - (⌊θ / (2 * Real.pi)⌋ : ℂ) :=
      by rw [Int.fract]; push_cast; ring
    rw [h2]; push_cast at h1 ⊢; linear_combination (-I) * h1
  obtain ⟨h, hh⟩ := hS J hJc.continuousOn h01 hinj
  rw [him] at hh
  set V := h ⁻¹' U with hV
  have v1 : IsOpen V := hU.preimage h.continuous
  have v2 : frontier V = sphere 0 1 := by
    rw [hV, ← h.preimage_frontier, ← hh, preimage_image_eq _ h.injective]
  have v3 : IsPreconnected V := by
    rw [hV, ← h.image_symm]
    exact hc.image _ h.symm.continuous.continuousOn
  have v4 : Bornology.IsBounded V := by
    rw [hV, ← h.image_symm]
    exact
      (hb.isCompact_closure.image h.symm.continuous).isBounded.subset
        (image_mono subset_closure)
  have v5 : V.Nonempty := hne.preimage h.surjective
  have v6 : ∀ w ∈ V, ‖w‖ ≠ 1 := fun w hw h1 =>
    by
    have : w ∈ frontier V := by rw [v2, mem_sphere_zero_iff_norm]; exact h1
    rw [v1.frontier_eq] at this; exact this.2 hw
  have dich :
    ∀ {s : Set ℂ}, IsPreconnected s → (∀ w ∈ s, ‖w‖ ≠ 1) → (s ∩ V).Nonempty → s ⊆ V :=
    fun {s} hs h1 h2 =>
    by
    refine hs.subset_of_closure_inter_subset v1 h2 ?_
    rintro w ⟨hw, hws⟩
    by_contra hwV
    have : w ∈ frontier V := by rw [v1.frontier_eq]; exact ⟨hw, hwV⟩
    rw [v2, mem_sphere_zero_iff_norm] at this; exact h1 w hws this
  have v7 : V ⊆ ball 0 1 := fun w hw =>
    by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (v6 w hw)
    have h2 : {w : ℂ | 1 < ‖w‖} ⊆ V :=
      dich (by have := Annul.ext_conn 0; simpa using this) (fun w (h : 1 < ‖w‖) => h.ne')
        ⟨w, h1, hw⟩
    obtain ⟨R, hR⟩ := v4.exists_norm_le
    have h3 :=
      hR ((|R| + 2 : ℝ) : ℂ)
        (h2
          (by
            rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith [abs_nonneg R]))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    linarith [le_abs_self R]
  have v8 : V = ball 0 1 := by
    obtain ⟨w, hw⟩ := v5
    exact
      Subset.antisymm v7
        (dich (convex_ball _ _).isPreconnected (fun w hw => (mem_ball_zero_iff.1 hw).ne)
          ⟨w, v7 hw, hw⟩)
  have e1 : frontier (closure V) = frontier V := by
    rw [v2, v8, closure_ball _ one_ne_zero, frontier_closedBall _ one_ne_zero]
  have e2 : frontier (closure U) = frontier U :=
    by
    have : h ⁻¹' frontier (closure U) = h ⁻¹' frontier U := by
      rw [h.preimage_frontier, h.preimage_closure, h.preimage_frontier]; exact e1
    exact h.surjective.preimage_injective this
  exact
    ⟨hb.isCompact_closure, hne.mono (interior_maximal subset_closure hU), J,
      hJc.continuousOn, h01, hinj, by rw [e2, him]⟩

/-- the points of an attracting basin tend to the cycle -/
lemma cp_attr (hRM : Ident.RiemannMapping) {c w : ℂ} {n : ℕ} (hn : 0 < n)
    (hw : (f c)^[n] w = w) (hd : ‖deriv (f c)^[n] w‖ < 1) {u : ℂ} (hu : u ∈ cp c w) :
    Tendsto (fun k => (f c)^[n * k] u) atTop (𝓝 w) :=
  by
  have hwK := attr_intK hn hw hd
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨G, H⟩ := exists_cp hRM (mem_cp hwK)
  obtain ⟨χ, B, R⟩ := exists_ret hw hwK H
  have hρ1 : ‖χ u‖ < 1 := mem_ball_zero_iff.1 (R.maps hu)
  obtain ⟨q, q0, q1, q2⟩ :=
    contr R.B_diff R.B_maps R.B_zero (by rw [R.B_deriv]; exact hd) hρ1
  have h2 : ∀ j, (f c)^[n * j] (G (χ u)) = G (B^[j] (χ u)) ∧ B^[j] (χ u) ∈ ball (0 : ℂ) 1 :=
    fun j => by
    induction j with
    | zero => exact ⟨rfl, R.maps hu⟩
    | succ j ih =>
      exact
        ⟨by
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih.1, R.B_conj _ ih.2,
            Function.iterate_succ_apply'],
          by rw [Function.iterate_succ_apply']; exact R.B_maps ih.2⟩
  have h3 : Tendsto (fun j => B^[j] (χ u)) atTop (𝓝 0) :=
    by
    refine squeeze_zero_norm (fun j => contr_iter q0 q1 q2 le_rfl j) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const ‖χ u‖
  have h4 : ContinuousAt G 0 :=
    (H.diff.differentiableAt (isOpen_ball.mem_nhds h00)).continuousAt
  have h5 := h4.tendsto.comp h3
  rw [H.zero] at h5
  refine h5.congr fun j => ?_
  rw [Function.comp_apply, ← (h2 j).1, R.right u hu]

/--
**`BasinJordan` is a consequence of the theorem of Douady and Hubbard on hyperbolic quadratic
polynomials.**
-/
theorem basinJordan (hS : Annul.Schoenflies) (hRM : Ident.RiemannMapping) (hJ : HypJordan) :
    BasinJordan := by
  intro a p hp Mo i hi
  set w := (f a)^[i] 0 with hw
  have hfix : (f a)^[p] w = w := by
    rw [hw, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, Mo.per]
  have hder : deriv (f a)^[p] w = 0 :=
    by
    rw [(hasDerivAt_iterate p a w).deriv]
    rcases Nat.eq_zero_or_pos i with h0 | h3
    · refine Finset.prod_eq_zero (Finset.mem_range.2 hp) ?_
      rw [hw, h0]; simp
    · refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : p - i < p)) ?_
      rw [hw, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, Mo.per, mul_zero]
  have hd : ‖deriv (f a)^[p] w‖ < 1 := by rw [hder, norm_zero]; exact one_pos
  have hwK := attr_intK hp hfix hd
  have e : UU a p i = cp a w := by
    refine Subset.antisymm ?_ ?_
    · refine
        cp_max isPreconnected_connectedComponentIn
          (mem_connectedComponentIn (AlignM.cen_mem Mo.per i)) (mem_cp hwK)
          ((connectedComponentIn_subset _ _).trans
            (interior_maximal ?_ (AlignM.BB_open Mo.per hi)))
      intro u hu
      have hu : Tendsto (fun n => (f a)^[p * n] u) atTop (𝓝 w) := hu
      obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hu).exists_norm_le
      exact Gr_zero_of hp (B := R) fun j => hR _ ⟨j, rfl⟩
    · exact
        cp_conn.subset_connectedComponentIn (mem_cp hwK) fun u hu =>
          cp_attr hRM hp hfix hd hu
  rw [AlignM.basin_eq', e]
  exact
    jordan_closure hS cp_open cp_conn ⟨w, mem_cp hwK⟩ ((intK_bdd a).subset cp_sub)
      (hJ a w p hp hfix hd)

end MLC.KahnTree
