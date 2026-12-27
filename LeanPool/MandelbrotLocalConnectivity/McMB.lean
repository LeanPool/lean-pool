/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.McMA
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB

/-!
# Nested quadratic-like restrictions, 2: [McM94, Theorem 5.11] is proved

`frontier_sub`: the boundary of the large filled Julia set `K₂` lies in the small one, `K₁`, by
`two_const` with a pole `a ∉ K₂` near a boundary point. So `K₂ \ K₁` is a bounded open set with
boundary in `K₁`; since `K₁` lies in a closed disk in `V'`,
and the complement of the disk is connected, `K₂ ⊆ V'`. As `K₂` is invariant, `K₂ ⊆ K₁`.
-/

public section

open Set Filter Topology Metric

noncomputable section
namespace MLC.McM
open MLC.HC

variable {g : ℂ → ℂ} {U' U V' V : Set ℂ}

lemma frontier_sub (h : QL g U' U) (h' : QL g V' V) (hs : V' ⊆ U') : frontier (Kf g U')
    ⊆ Kf g V' := by
  intro z hz
  by_contra hcon
  have hK := h.isCompact_Kf
  have hzK : z ∈ Kf g U' := hK.isClosed.frontier_subset hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h'.isCompact_Kf.isClosed.isOpen_compl z hcon
  -- a pole near `z`
  obtain ⟨a, ha, haz⟩ : ∃ a ∉ Kf g U', dist z a < ε / 3 := by
    rw [frontier_eq_closure_inter_closure] at hz
    exact Metric.mem_closure_iff.1 hz.2 _ (by positivity)
  have hne : ∀ w ∈ Kf g U', w - a ≠ 0 := fun w hw => sub_ne_zero.2 fun e => ha (e ▸ hw)
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ (f := fun w => ‖(w - a)⁻¹‖)
      (((continuousOn_id.sub continuousOn_const).inv₀ hne).norm)
  have h1 : 3 / ε < ‖(z₁ - a)⁻¹‖ := by
    refine lt_of_lt_of_le ?_ (isMaxOn_iff.1 hmax z hzK)
    have h2 : 0 < ‖z - a‖ := norm_pos_iff.2 (hne z hzK)
    rw [dist_eq_norm] at haz
    rw [norm_inv, div_eq_inv_mul, ← div_eq_inv_mul, ← one_div, div_lt_div_iff₀ hε h2]; linarith
  refine two_const h h' hs (A := ‖(z₁ - a)⁻¹‖) (B := 2 / ε) (by positivity) (lt_trans (by
      gcongr; norm_num) h1) ha (fun w hw => isMaxOn_iff.1 hmax w hw) hz₁ rfl fun w hw => ?_
  have h3 : ε ≤ dist w z := not_lt.1 fun h4 => hb h4 hw
  have h4 : ε / 2 < ‖w - a‖ := by
    have := dist_triangle w a z
    rw [dist_comm a z, dist_eq_norm w a] at this; linarith
  rw [norm_inv, ← one_div, div_lt_div_iff₀ (by linarith) hε]; linarith

/-- **[McM94, Theorem 5.11]**, for nested quadratic-like maps: PROVED, without hypotheses -/
theorem mcm511 : McM511 := by
  intro g U' U V' V h h' hs
  have hKK : Kf g V' ⊆ Kf g U' := fun z hz k => hs (hz k)
  refine hKK.antisymm ?_
  have hfr := frontier_sub h h' hs
  have hK₂ := h.isCompact_Kf
  have hK₁ := h'.isCompact_Kf
  -- a closed disk in `V'` that contains `K₁`
  obtain ⟨D, hDV, hKD, hDcl, hDb, hDc⟩ : ∃ D : Set ℂ, D ⊆ V' ∧ Kf g V' ⊆ D ∧ IsClosed D ∧
      Bornology.IsBounded D ∧ IsPreconnected Dᶜ := by
    obtain ⟨⟨ψ, φ, h1, -, -⟩, -⟩ := h'
    obtain ⟨χ, hχ, hm, hl, hr⟩ := h1.exists_inv
    obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ z ∈ Kf g V', ‖χ z‖ ≤ c := by
      rcases (Kf g V').eq_empty_or_nonempty with he | hne
      · exact ⟨1 / 2, by norm_num, by norm_num, by simp [he]⟩
      · obtain ⟨z, hz, hmax⟩ := hK₁.exists_isMaxOn hne ((hχ.continuousOn.mono Kf_subset).norm)
        have h2 := mem_ball_zero_iff.1 (hm (Kf_subset hz))
        exact ⟨max (1 / 2) ‖χ z‖, by positivity, max_lt (by norm_num) h2, fun w hw =>
            (isMaxOn_iff.1 hmax w hw).trans (le_max_right _ _)⟩
    have hmaps : MapsTo (fun t : ℂ => (c : ℂ) * t) (closedBall 0 1) (ball 0 1) := fun t ht => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      nlinarith [mem_closedBall_zero_iff.1 ht, norm_nonneg t]
    have hBc : ContinuousOn (fun t : ℂ => ψ (c * t)) (closedBall 0 1) := h1.diff.continuousOn.comp
        (by fun_prop) hmaps
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hcomp := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hBc
    refine ⟨(fun t : ℂ => ψ (c * t)) '' closedBall 0 1, ?_, fun z hz => ⟨χ z / c, ?_, ?_⟩,
        hcomp.isClosed, hcomp.isBounded,
      ParamFacts.disk_compl hBc fun s hs' t ht e => mul_left_cancel₀ hcC (h1.inj (hmaps hs')
          (hmaps ht) e)⟩
    · rintro _ ⟨t, ht, rfl⟩; rw [← h1.image]; exact mem_image_of_mem _ (hmaps ht)
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le,
        div_le_one hc0]; exact hc z hz
    · change ψ (c * (χ z / c)) = z
      rw [mul_div_cancel₀ _ hcC]; exact hr z (Kf_subset hz)
  -- the large set lies in the disk
  have hsub : Kf g U' ⊆ D := by
    by_contra hcon
    obtain ⟨z, hz, hzD⟩ := not_subset.1 hcon
    have hint : ∀ w ∈ Kf g U', w ∉ D → w ∈ interior (Kf g U') := fun w hw hwD => by
      by_contra h1; exact hwD (hKD (hfr ⟨subset_closure hw, h1⟩))
    -- a point outside both sets
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b ∉ Kf g U' ∪ D := by
      by_contra h1; push Not at h1
      exact NormedSpace.unbounded_univ ℂ ℂ ((hK₂.isBounded.union hDb).subset fun x _ => h1 x)
    rw [mem_union, not_or] at hb
    obtain ⟨w, hwD, hw1, hw2⟩ := hDc (interior (Kf g U')) (Kf g U')ᶜ isOpen_interior
        hK₂.isClosed.isOpen_compl (fun w hw => by
      by_cases h1 : w ∈ Kf g U'
      · exact Or.inl (hint w h1 hw)
      · exact Or.inr h1) ⟨z, hzD, hint z hz hzD⟩ ⟨b, hb.2, hb.1⟩
    exact hw2 (interior_subset hw1)
  intro z hz k
  have : ∀ k, g^[k] z ∈ Kf g U' := fun k => by
    induction k with
    | zero => exact hz
    | succ k ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
  exact hDV (hsub (this k))

end MLC.McM
