/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Forbidden
public import LeanPool.OrdinaryChowla.Lift.Spread

/-! # A single central coefficient lift -/

@[expose] public section

namespace Chowla.CentralLift.Marked

open Finset Chowla.Paths Chowla.Clusters Chowla.Lift
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  {F : System α ι} (M : Marked F) {E : Edges α} {σ θ a Y t d β C ε : ℝ}
  {U W : Finset α} {V : ℕ → Finset α}

theorem choice (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (ha : 0 < a)
    (hA : a * F.N ≤ (F.available U σ Y).card) :
    ∃ (r : ℕ) (Ds Dw : Finset (Arc α)) (B : Finset α),
      r ∈ F.available U σ Y ∧ M.forbidden E ⊆ Dw ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Ds) V r θ (F.radii F.initial i)) ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Dw) V r F.weak (F.radii F.initial i)) ∧
      (∀ x ∉ B, F.Regular (F.radii F.initial 11) F.threshold (x, r)) ∧
      2 * (Ds.card : ℝ) ≤ (600 * θ / a) * (Y * F.N ^ 2) ∧
      2 * (Dw.card : ℝ) ≤ (600 * F.weak / a) * (Y * F.N ^ 2) ∧
      2 * (B.card : ℝ) ≤ (600 * F.weak / a) * Y := by
  obtain ⟨Ds, _, hs, hs'⟩ := M.all_gates h he hf h.ready.hθ
  obtain ⟨Dw, hm, hw, hw'⟩ := M.all_gates h he hf le_rfl
  obtain ⟨B, hb, hb'⟩ := h.regular_set
  have ht := h.ready.theta_pos
  have hw0 := h.ready.weak_pos
  have hN := h.ready.pos
  have hA' : F.available U σ Y ⊆ F.P := filter_subset _ _
  have hbb : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ 50 * F.weak * Fintype.card α * F.N := by
    exact hb'.trans (by
      rw [mul_assoc (50 : ℝ), mul_assoc (50 : ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨r, hr, h1, h2, h3⟩ := choose_label Ds Dw B hA' ha hN ht hw0
    (by norm_num : (0 : ℝ) ≤ 50) hY hA
    (hs'.trans (by gcongr; norm_num)) (hw'.trans (by gcongr; norm_num)) hbb
  norm_num only [show (12 : ℝ) * 50=600 by norm_num] at h1 h2 h3
  exact ⟨r, Ds r, Dw r, B r, hr, hm r, hs r, hw r, hb r, h1, h2, h3⟩

/-- Lift at one of the primes. A small exceptional set of irregular vertices
is deleted at the end of the round. Regularity is used only when choosing
the final roots, so the starting set may include irregular vertices. -/
theorem single (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) (hroom : M.Room) (hsym :
    Balanced E)
    (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1 / Y) (kernel Y F.P E) U W V t d σ β)
    (hmaj : Majorant (1 / Y) C ε (kernel Y F.P E))
    (hσ : C * σ ≤ t / 2) (hsmall : 24 * (1 + F.J₀) * σ ≤ t ^ 3) (hlarge : 8 ≤ t ^ 3 * F.N)
    (hs : 600 * θ / (t ^ 3 / 4) < β / 4) (hw : ε ≤ 600 * F.weak / (t ^ 3 / 4)) :
    ∃ (H : Edges α), H ≤ E ∧ Balanced H ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20 * (2 / d) ^ 6) * (600 * F.weak / (t ^ 3 / 4)) * (Y * F.N ^ 2) ∧
      ∃ (r : ℕ), r ∈ F.P ∧ ∃ τ : α → Coeff, Lifted F H r τ := by
  classical
  have hY := hpos.ypos
  have hN := h.ready.pos
  have hP : 0 < F.P.card := Nat.cast_pos.mp hN
  have hY' : (Fintype.card α : ℝ) ≤ 2 * Y := by simpa using hpos.card_bound univ
  have ht := hd.dpos.trans_le hd.small
  have hdeg (u) (hu : u ∈ U) : t * F.N ^ 2 ≤ (row E W u).card := by
    have h' := hd.toRight u hu
    rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at h'
  have hs0 := h.ready.weak_pos.le.trans h.ready.hσ
  have hav := F.many_starts he h.ready.base_le hY' hY hN hs0 ht.le ((mass_ge hY).mp hd.left)
    W hdeg hsmall hlarge
  obtain ⟨r, Ds, Dw, B, hr, hban, hgs, hgw, hreg, h1, h2, h3⟩ := M.choice h he hf hY'
    (by positivity) hav
  obtain ⟨hr, hseed⟩ := mem_filter.mp hr
  have hseed' : σ * Y ≤ (F.seeds U σ r).card := by
    linarith only [hseed, mul_nonneg hs0 hY.le]
  have hsub : F.seeds U σ r ⊆ U := filter_subset _ _
  have h1' := h1.trans_lt (mul_lt_mul_of_pos_right hs (show 0 < Y * F.N ^ 2 by positivity))
  obtain ⟨H, Z, hH, hHb, hZ, hB, hz, hcost, hpath⟩ := spread_labels hpos hsym hP hd hmaj hsub hseed'
    Ds Dw B hw hσ h1' h2 h3
  refine ⟨H, hH.trans (remove_le _ _), hHb, hcost, r, hr, ?_⟩
  apply M.advance h.ready he hr hroom (fun i hi => hgs i (by omega) (V 4))
    (fun i hi => hgw (4 + i) (by omega) (V 4))
    (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
    (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
    (fun _ hy => (mem_filter.mp hy).2) hZ (fun x hx => hreg x (hB x hx)) hpath
  · intro x y p q hp
    have hv := hz hp
    exact ⟨hv.1, hv.2, hH x y hp⟩
  · intro x y p q hp hbad
    obtain ⟨h₁, h₂, -⟩ := mem_remove.mp (hH x y hp)
    exact h₂ (hban (M.mem_forbidden.mpr ⟨h₁, Or.inr hbad⟩))

end
end Chowla.CentralLift.Marked
