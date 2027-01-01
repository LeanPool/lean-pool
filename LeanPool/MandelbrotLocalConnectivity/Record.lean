/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-! # Section 13 of [Jas26b]: from the multiplier bound to the size of the copy at a record

If the multiplier `μ` stays within `r/2` of its value `ζ` at the root, on the part of the copy `N`
connected to the root while `|μ - ζ| ≤ r/2`, then it does so on all of `N`, and the chart puts `N`
in a
small disk. The inputs (inequality (1.1), Proposition 12.1, Theorem 2.1, Lemma 2.7(a)) are
hypotheses.
-/

public section

open Set Filter Topology Metric

namespace MLC.Record

/-- The open-closed step. `N` is a continuum, `u` a continuous function on it. If the component of
`{u ≤ ρ}` that contains `a` has no point with `u = ρ`, then `u < ρ` on `N`. -/
theorem lt_of_component {N : Set ℂ} (hN : IsCompact N) (hconn : IsPreconnected N) {u : ℂ → ℝ}
    (hu : ContinuousOn u N) {a : ℂ} (ha : a ∈ N) {ρ : ℝ} (hau : u a ≤ ρ)
    (h : ∀ c ∈ connectedComponentIn {c ∈ N | u c ≤ ρ} a, u c ≠ ρ) :
    (∀ c ∈ N, u c < ρ) ∧ connectedComponentIn {c ∈ N | u c ≤ ρ} a = N := by
  have hlt : ∀ c ∈ N, u c < ρ := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 hN
    have : PreconnectedSpace N := Subtype.preconnectedSpace hconn
    set K : Set ℂ := {c ∈ N | u c ≤ ρ}
    have hu' : Continuous fun x : N => u x := continuousOn_iff_continuous_domRestrict.1 hu
    have hK : IsCompact K := by
      have h1 : IsClosed {x : N | u x ≤ ρ} := isClosed_le hu' continuous_const
      have h2 : K = Subtype.val '' {x : N | u x ≤ ρ} := by
        ext c; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨c, h1⟩, h2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x.property, hx⟩
      rw [h2]; exact h1.isCompact.image continuous_subtypeVal
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have haK : a ∈ K := ⟨ha, hau⟩
    have huK : Continuous fun x : K => u x :=
      continuousOn_iff_continuous_domRestrict.1 (hu.mono fun c hc => hc.1)
    let a' : K := ⟨a, haK⟩
    -- the level set misses the component, hence some clopen neighbourhood of it
    have hB : IsCompact {x : K | u x = ρ} := (isClosed_eq huK continuous_const).isCompact
    obtain ⟨F, hF, haF, hFB⟩ : ∃ F : Set K, IsClopen F ∧ a' ∈ F ∧ ∀ x ∈ F, u x ≠ ρ := by
      have hinter : Disjoint {x : K | u x = ρ}
          (⋂ s : {s : Set K // IsClopen s ∧ a' ∈ s}, (s : Set K)) := by
        rw [← connectedComponent_eq_iInter_isClopen, Set.disjoint_left]
        intro x hx hxc
        refine h x ?_ hx
        rw [connectedComponentIn_eq_image haK]
        exact mem_image_of_mem _ hxc
      obtain ⟨t, ht⟩ := hB.elim_finite_subfamily_closed
        (fun s : {s : Set K // IsClopen s ∧ a' ∈ s} => (s : Set K)) (fun s => s.property.1.isClosed)
            hinter
      refine ⟨⋂ s ∈ t, (s : Set K), isClopen_biInter_finset fun s _ => s.property.1,
        mem_iInter₂.2 fun s _ => s.property.2, fun x hx hxB => ?_⟩
      exact Set.disjoint_left.1 ht hxB hx
    -- it is clopen in `N`
    let G : Set N := {x | ∃ y ∈ F, (y : ℂ) = x}
    have hGc : IsClosed G := by
      have h1 : IsCompact (Subtype.val '' F : Set ℂ) :=
        hF.isClosed.isCompact.image continuous_subtypeVal
      have h2 : G = Subtype.val ⁻¹' (Subtype.val '' F : Set ℂ) := by
        ext x; simp [G]
      rw [h2]; exact h1.isClosed.preimage continuous_subtypeVal
    have hGo : IsOpen G := by
      obtain ⟨O, hO, hOF⟩ := isOpen_induced_iff.1 hF.isOpen
      have h2 : G = {x : N | (x : ℂ) ∈ O ∧ u x < ρ} := by
        ext x; constructor
        · rintro ⟨y, hy, hyx⟩
          have hy' : (y : ℂ) ∈ O := by rw [← hOF] at hy; exact hy
          exact ⟨hyx ▸ hy', hyx ▸ lt_of_le_of_ne y.property.2 (hFB y hy)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨x, x.property, h2.le⟩, ?_, rfl⟩
          rw [← hOF]; exact h1
      rw [h2]
      exact (hO.preimage continuous_subtypeVal).inter (isOpen_lt hu' continuous_const)
    have hGu : G = univ := IsClopen.eq_univ ⟨hGc, hGo⟩ ⟨⟨a, ha⟩, a', haF, rfl⟩
    intro c hc
    obtain ⟨y, hy, hyc⟩ : (⟨c, hc⟩ : N) ∈ G := hGu ▸ mem_univ _
    have := lt_of_le_of_ne y.property.2 (hFB y hy)
    rwa [hyc] at this
  refine ⟨hlt, ?_⟩
  have e : {c ∈ N | u c ≤ ρ} = N := by
    ext c; exact ⟨fun h => h.1, fun h => ⟨h, (hlt c h).le⟩⟩
  rw [e]; exact hconn.connectedComponentIn ha

/-- "The whole copy" of Section 13.2. -/
theorem copy_subset {N : Set ℂ} (hN : IsCompact N) (hconn : IsPreconnected N) {μ ψ : ℂ → ℂ}
    (hμ : ContinuousOn μ N) {a ζ : ℂ} (ha : a ∈ N) (hμa : μ a = ζ) {ρ B : ℝ} (hρ : 0 < ρ)
    (hψd : ∀ w ∈ closedBall ζ ρ, DifferentiableAt ℂ ψ w) (hψ : ∀ w ∈ closedBall ζ ρ,
        ‖deriv ψ w‖ ≤ B)
    (hchart : ∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - ζ‖ ≤ ρ} a, c = ψ (μ c))
    (hclaim : ∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - ζ‖ ≤ ρ} a, c ≠ a → ‖μ c - ζ‖ < ρ) :
    N ⊆ closedBall a (B * ρ) := by
  have hu : ContinuousOn (fun c => ‖μ c - ζ‖) N := (hμ.sub continuousOn_const).norm
  have ha0 : ‖μ a - ζ‖ = 0 := by simp [hμa]
  obtain ⟨hlt, hQ⟩ := lt_of_component hN hconn hu ha (ρ := ρ) (by rw [ha0]; exact hρ.le)
    fun c hc => by
      rcases eq_or_ne c a with rfl | hca
      · rw [ha0]; exact hρ.ne
      · exact (hclaim c hc hca).ne
  intro c hc
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hψ ζ (mem_closedBall_self hρ.le))
  have hc1 := hchart c (hQ.symm ▸ hc)
  have ha1 := hchart a (hQ.symm ▸ ha)
  have hmem : μ c ∈ closedBall ζ ρ := by rw [mem_closedBall_iff_norm]; exact (hlt c hc).le
  have h1 := (convex_closedBall ζ ρ).norm_image_sub_le_of_norm_deriv_le hψd hψ
    (mem_closedBall_self hρ.le) hmem
  rw [mem_closedBall_iff_norm]
  calc ‖c - a‖ = ‖ψ (μ c) - ψ ζ‖ := by rw [← hc1, ← hμa, ← ha1]
    _ ≤ B * ‖μ c - ζ‖ := h1
    _ ≤ B * ρ := by gcongr; exact (hlt c hc).le

/-- The numerical part: thresholds for `p`. -/
lemma exists_threshold (A C : ℝ) (hA : 0 ≤ A) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
      Real.exp (A * (p : ℝ) ^ (1 / 10 : ℝ) / p) - 1 < (p : ℝ) ^ (-(1 / 4) : ℝ) / 2 ∧
      C * ((p : ℝ) ^ (-(1 / 4) : ℝ) / 2) ≤ (p : ℝ) ^ (-(1 / 5) : ℝ) := by
  have h1 : Tendsto (fun p : ℕ => A * (p : ℝ) ^ (-(9 / 10) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
      tendsto_natCast_atTop_atTop).const_mul A
  have h2 : Tendsto (fun p : ℕ => A * (p : ℝ) ^ (-(13 / 20) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 20)).comp
      tendsto_natCast_atTop_atTop).const_mul A
  have h3 : Tendsto (fun p : ℕ => C / 2 * (p : ℝ) ^ (-(1 / 20) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
      tendsto_natCast_atTop_atTop).const_mul (C / 2)
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (((h1.eventually (ge_mem_nhds one_pos)).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and
    (h3.eventually (ge_mem_nhds one_pos)))
  refine ⟨max p₀ 1, le_max_right _ _, fun p hp => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := hp₀ p ((le_max_left _ _).trans hp)
  have hp1 : (0 : ℝ) < p := by exact_mod_cast (le_max_right _ _).trans hp
  have hq : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hp1 _
  constructor
  · have hx : A * (p : ℝ) ^ (1 / 10 : ℝ) / p = A * (p : ℝ) ^ (-(9 / 10) : ℝ) := by
      rw [mul_div_assoc]; congr 1
      nth_rewrite 2 [← Real.rpow_one (p : ℝ)]
      rw [← Real.rpow_sub hp1]; norm_num
    set x := A * (p : ℝ) ^ (-(9 / 10) : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have h4 : Real.exp x - 1 ≤ 2 * x := by
      have := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact e1)
      rw [abs_of_nonneg hx0] at this
      exact (le_abs_self _).trans this
    have h5 : x = A * (p : ℝ) ^ (-(13 / 20) : ℝ) * (p : ℝ) ^ (-(1 / 4) : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp1]; norm_num [x]
    rw [hx]
    have h6 : x < 1 / 4 * (p : ℝ) ^ (-(1 / 4) : ℝ) := by rw [h5]; gcongr
    linarith
  · have h7 : C * ((p : ℝ) ^ (-(1 / 4) : ℝ) / 2)
        = C / 2 * (p : ℝ) ^ (-(1 / 20) : ℝ) * (p : ℝ) ^ (-(1 / 5) : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hp1]; norm_num; ring
    rw [h7]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp1.le _) e3

/-- **Theorem 1.2, deduction of Section 13.** `C` is the constant of the chart (Lemma 2.2(a)); `A`
collects (1.1) and Proposition 12.1: in both cases of the paper the exponent in (1.1) is at most
`A p^{1/10} / p` on the part of the copy connected to the root. There is a threshold `p₀`,
depending only
on `A` and `C`, beyond which the copy lies in the disk of radius `p^{-1/5} s` about its root. -/
theorem first_step (A C : ℝ) (hA : 0 ≤ A) : ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p →
    ∀ (N : Set ℂ) (μ ψ : ℂ → ℂ) (a ζ : ℂ) (s : ℝ), 0 ≤ s → IsCompact N → IsPreconnected N →
      ContinuousOn μ N → a ∈ N → μ a = ζ →
      (∀ w ∈ closedBall ζ ((p : ℝ) ^ (-(1 / 4) : ℝ) / 2), DifferentiableAt ℂ ψ w ∧
        ‖deriv ψ w‖ ≤ C * s) →
      (∀ c ∈ connectedComponentIn {c ∈ N | ‖μ c - ζ‖ ≤ (p : ℝ) ^ (-(1 / 4) : ℝ) / 2} a,
        c = ψ (μ c) ∧
        (c ≠ a → ‖μ c - ζ‖ ≤ Real.exp (A * (p : ℝ) ^ (1 / 10 : ℝ) / p) - 1)) →
      N ⊆ closedBall a ((p : ℝ) ^ (-(1 / 5) : ℝ) * s) := by
  obtain ⟨p₀, h1, h⟩ := exists_threshold A C hA
  refine ⟨p₀, h1, fun p hp N μ ψ a ζ s hs hN hconn hμ ha hμa hψ hQ => ?_⟩
  obtain ⟨e1, e2⟩ := h p hp
  have hp1 : (0 : ℝ) < p := by exact_mod_cast h1.trans hp
  have hρ : 0 < (p : ℝ) ^ (-(1 / 4) : ℝ) / 2 := by positivity
  refine (copy_subset hN hconn hμ ha hμa hρ (fun w hw => (hψ w hw).1) (fun w hw => (hψ w hw).2)
    (fun c hc => (hQ c hc).1) fun c hc hca => ((hQ c hc).2 hca).trans_lt e1).trans
    (closedBall_subset_closedBall ?_)
  calc C * s * ((p : ℝ) ^ (-(1 / 4) : ℝ) / 2) = C * ((p : ℝ) ^ (-(1 / 4) : ℝ) / 2) * s := by ring
    _ ≤ _ := by gcongr

end MLC.Record
