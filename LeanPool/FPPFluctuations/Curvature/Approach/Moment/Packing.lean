/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Prod

/-! Rectangle packing for forced intersections and for boxes meeting a changed band. -/

public section

open Set
open scoped BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem approach_card_in_rectangle {α : Type*} (Z Y : Finset α) (hYZ : Y ⊆ Z)
    (X H : α → ℝ) {r W : ℝ} (hr : 0 < r) (hW : 0 < W) (D : ℕ)
    (hpack : ∀ a c : ℝ, (Z.filter fun z =>
      a ≤ X z ∧ X z < a + r ∧ c ≤ H z ∧ H z < c + W).card ≤ D)
    (a c : ℝ) (m n : ℕ)
    (hY : ∀ z ∈ Y, a ≤ X z ∧ X z ≤ a + m * r ∧ c ≤ H z ∧ H z ≤ c + n * W) :
    Y.card ≤ D * ((m + 1) * (n + 1)) := by
  classical
  let bin (z : α) := (⌊(X z - a) / r⌋₊, ⌊(H z - c) / W⌋₊)
  let bins := (Finset.range (m + 1)).product (Finset.range (n + 1))
  have floor_cell (x a s : ℝ) (hs : 0 < s) (hax : a ≤ x) :
      a + ⌊(x - a) / s⌋₊ * s ≤ x ∧ x < a + ⌊(x - a) / s⌋₊ * s + s := by
    have hlo := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) hs.le))
    have hhi := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((x - a) / s))
    constructor
    · linarith only [hlo]
    · linarith only [hhi]
  have hbin (z : α) (hz : z ∈ Y) : bin z ∈ bins := by
    obtain ⟨_, hx, _, hh⟩ := hY z hz
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    · exact Nat.floor_le_of_le ((div_le_iff₀ hr).mpr (by linarith only [hx]))
    · exact Nat.floor_le_of_le ((div_le_iff₀ hW).mpr (by linarith only [hh]))
  have hfiber (ij : ℕ × ℕ) (_hij : ij ∈ bins) :
      (Y.filter fun z => bin z = ij).card ≤ D := by
    refine (Finset.card_le_card ?_).trans (hpack (a + ij.1 * r) (c + ij.2 * W))
    intro z hz
    obtain ⟨hz, heq⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx, _, hh, _⟩ := hY z hz
    have hx' := floor_cell (X z) a r hr hx
    have hh' := floor_cell (H z) c W hW hh
    rw [show ⌊(X z - a) / r⌋₊ = ij.1 from congrArg Prod.fst heq] at hx'
    rw [show ⌊(H z - c) / W⌋₊ = ij.2 from congrArg Prod.snd heq] at hh'
    exact Finset.mem_filter.mpr ⟨hYZ hz, hx'.1, hx'.2, hh'.1, hh'.2⟩
  simpa only [bins, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] using
    Finset.card_le_mul_card_image_of_maps_to hbin D hfiber

private theorem approach_abs_offset_centers (t : ℝ) {u v w : Vertex 1} {A B : ℝ}
    (hu : |lineOffset t 0 (w - u)| ≤ A) (hv : |lineOffset t 0 (w - v)| ≤ B) :
    |lineOffset t 0 u - lineOffset t 0 v| ≤ A + B := by
  rw [← lineOffset_sub t 0 u w] at hu
  rw [← lineOffset_sub t 0 v w] at hv
  rw [show lineOffset t 0 u - lineOffset t 0 v =
    (lineOffset t 0 w - lineOffset t 0 v) - (lineOffset t 0 w - lineOffset t 0 u) by ring]
  have h := abs_sub_le (lineOffset t 0 w - lineOffset t 0 v)
    (0 : ℝ) (lineOffset t 0 w - lineOffset t 0 u)
  rw [sub_zero, zero_sub, abs_neg] at h
  exact (h.trans (add_le_add hv hu)).trans_eq (add_comm _ _)

private theorem approach_forced_pair_ordered {μ : PtNorm 1} {t : ℝ} {L ρ : ℕ}
    (hL : 1 ≤ L) {i₀ i₁ : ℤ} {f g : Fin 2 → ℤ → EReal} {C₀ : ℝ}
    {ω : Config 1} {z z' : ℤ × ℤ} (hzle : z.1 ≤ z'.1)
    (hz : ω ∈ forcedEvent μ t L i₀ i₁ f g ρ C₀ z.1 z.2)
    (hz' : ω ∈ forcedEvent μ t L i₀ i₁ f g ρ C₀ z'.1 z'.2) :
    z'.1 ≤ z.1 + 5 * (ρ : ℤ) ∧
      |lineOffset t 0 (cutSite L z.1 z.2) - lineOffset t 0 (cutSite L z'.1 z'.2)| ≤
        (C₀ + 4) * scaleW μ (ρ * L) t := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨a', b', π', hπ', hpre', _⟩ := hz'.1
  obtain ⟨e, he₀, he₁, heB⟩ := hz.2 a' b' π' hπ'
  have heL : edgeColumn e / (L : ℤ) < z.1 + ρ := heB.2.2.1
  have heCol : edgeColumn e < (z.1 + (ρ : ℤ)) * L :=
    (Int.ediv_lt_iff_lt_mul hL').mp heL
  have htime := hpre' e he₀ he₁
  have hdiff : z'.1 ≤ z.1 + 5 * (ρ : ℤ) := by
    by_contra! h
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right
      (show z.1 + (ρ : ℤ) ≤ z'.1 - 4 * (ρ : ℤ) by omega) hL'.le).trans htime)) heCol
  refine ⟨hdiff, ?_⟩
  obtain ⟨a, b, π, hπ, _, hloc⟩ := hz.1
  obtain ⟨d, hd, _, hdB⟩ := hz'.2 a b π hπ
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (d : Sym2 (Vertex 1)) := by
    induction (d : Sym2 (Vertex 1)) using Sym2.inductionOn with
    | _ v w => exact ⟨v, Sym2.mem_mk_left v w⟩
  have hvB : v ∈ approachBox μ t L ρ z'.1 z'.2 := hdB.2.2.2 v hv
  have hvπ := SimpleGraph.Walk.mem_support_of_mem_edges hd hv
  have hlo : (z.1 - 20 * (ρ : ℤ)) * L ≤ v.1 :=
    (mul_le_mul_of_nonneg_right (by omega) hL'.le).trans hvB.1
  have hhi : v.1 ≤ (z.1 + 20 * (ρ : ℤ)) * L :=
    hvB.2.1.trans (mul_le_mul_of_nonneg_right (by omega) hL'.le)
  rw [add_mul]
  exact approach_abs_offset_centers t (hloc 0 v hvπ hlo hhi) hvB.2.2

open Classical in
/-- (e:mult) (pl:3909–3912): deterministic packing bound for the events `F_z(C₀)`. -/
theorem card_forcedEvent_le : ∀ C₀ : ℝ, 10 ≤ C₀ → ∀ Dstar : ℕ, ∃ C : ℕ,
    ∀ (μ : PtNorm 1) (t : ℝ) (L : ℕ), 1 ≤ L → ∀ (i₀ i₁ : ℤ) (f g : Fin 2 → ℤ → EReal) (ρ : ℕ),
    1 ≤ ρ → 1 ≤ scaleW μ (ρ * L) t → ∀ Z : Finset (ℤ × ℤ),
    (∀ z ∈ Z, i₀ + 20 * ρ ≤ z.1 ∧ z.1 + 20 * ρ ≤ i₁) →
    (∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧ ((z.1 * L : ℤ) : ℝ) < a + ρ * L ∧
        c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧
        lineOffset t 0 (cutSite L z.1 z.2) < c + scaleW μ (ρ * L) t).card ≤ Dstar) →
    ∀ ω : Config 1, (Z.filter fun z => ω ∈ forcedEvent μ t L i₀ i₁ f g ρ C₀ z.1 z.2).card ≤ C := by
  intro C₀ _ Dstar
  let n := ⌈2 * (C₀ + 4)⌉₊
  refine ⟨Dstar * (11 * (n + 1)), ?_⟩
  intro μ t L hL i₀ i₁ f g ρ hρ hW Z _ hpack ω
  let Y := Z.filter fun z => ω ∈ forcedEvent μ t L i₀ i₁ f g ρ C₀ z.1 z.2
  obtain hY | ⟨z, hz⟩ := Y.eq_empty_or_nonempty
  · rw [show (Z.filter _) = Y from rfl, hY]
    exact Nat.zero_le _
  let X (z : ℤ × ℤ) := ((z.1 * L : ℤ) : ℝ)
  let H (z : ℤ × ℤ) := lineOffset t 0 (cutSite L z.1 z.2)
  let r : ℝ := ρ * L
  let W := scaleW μ (ρ * L) t
  have hr : 0 < r := mul_pos (by exact_mod_cast (show 0 < ρ by omega))
    (by exact_mod_cast (show 0 < L by omega))
  have hW' : 0 < W := zero_lt_one.trans_le hW
  refine approach_card_in_rectangle Z Y (Finset.filter_subset _ _) X H hr hW' Dstar hpack
    (X z - 5 * r) (H z - (C₀ + 4) * W) 10 n ?_
  intro w hw
  have hzF := (Finset.mem_filter.mp hz).2
  have hwF := (Finset.mem_filter.mp hw).2
  have hdist : |(w.1 : ℝ) - z.1| ≤ 5 * ρ ∧ |H w - H z| ≤ (C₀ + 4) * W := by
    rcases le_total z.1 w.1 with h | h
    · obtain ⟨hd, hH⟩ := approach_forced_pair_ordered hL h hzF hwF
      have hd' : (w.1 : ℝ) ≤ z.1 + 5 * (ρ : ℝ) := by exact_mod_cast hd
      rw [abs_sub_comm (H w) (H z)]
      exact ⟨abs_le.mpr ⟨by linarith only [show (z.1 : ℝ) ≤ w.1 by exact_mod_cast h,
        show (0 : ℝ) ≤ 5 * ρ by positivity], by linarith only [hd']⟩, hH⟩
    · obtain ⟨hd, hH⟩ := approach_forced_pair_ordered hL h hwF hzF
      have hd' : (z.1 : ℝ) ≤ w.1 + 5 * (ρ : ℝ) := by exact_mod_cast hd
      have h' : (w.1 : ℝ) ≤ z.1 := by exact_mod_cast h
      have hnonneg : (0 : ℝ) ≤ 5 * ρ := by positivity
      exact ⟨abs_le.mpr ⟨by linarith only [hd'], by linarith only [h', hnonneg]⟩, hH⟩
  have hX : |X w - X z| ≤ 5 * r := by
    have heq : X w - X z = ((w.1 : ℝ) - z.1) * L := by
      simp only [X, Int.cast_mul, Int.cast_natCast, sub_mul]
    rw [heq, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ L from Nat.cast_nonneg L), show 5 * r =
      (5 * ρ) * L by
      simp only [r, mul_assoc]]
    exact mul_le_mul_of_nonneg_right hdist.1 (Nat.cast_nonneg L)
  have hN := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * (C₀ + 4))) hW'.le
  exact ⟨by linarith only [(abs_le.mp hX).1], by
    norm_num
    linarith only [(abs_le.mp hX).2], by linarith only [(abs_le.mp hdist.2).1], by
      linarith only [(abs_le.mp hdist.2).2, hN]⟩

open Classical in
/-- At most `51 * Dstar` packed boxes have any edge in common with a given approach box. -/
theorem approach_card_boxes_meeting_box {μ : PtNorm 1} {t : ℝ} {L ρ Dstar : ℕ}
    (hL : 1 ≤ L) (hρ : 1 ≤ ρ) (hW : 0 < scaleW μ (ρ * L) t) (Z : Finset (ℤ × ℤ))
    (hpack : ∀ a c : ℝ, (Z.filter fun z => a ≤ ((z.1 * L : ℤ) : ℝ) ∧ ((z.1 * L : ℤ) : ℝ) < a + ρ *
      L ∧
        c ≤ lineOffset t 0 (cutSite L z.1 z.2) ∧
        lineOffset t 0 (cutSite L z.1 z.2) < c + scaleW μ (ρ * L) t).card ≤ Dstar)
    (z : ℤ × ℤ) :
    (Z.filter fun w => ∃ e ∈ approachBoxEdges μ t L ρ w.1 w.2,
      e ∈ approachBoxEdges μ t L ρ z.1 z.2).card ≤ 51 * Dstar := by
  let X (z : ℤ × ℤ) := ((z.1 * L : ℤ) : ℝ)
  let H (z : ℤ × ℤ) := lineOffset t 0 (cutSite L z.1 z.2)
  let r : ℝ := ρ * L
  let W := scaleW μ (ρ * L) t
  have hr : 0 < r := mul_pos (by exact_mod_cast (show 0 < ρ by omega))
    (by exact_mod_cast (show 0 < L by omega))
  rw [mul_comm 51 Dstar, show (51 : ℕ) = (2 + 1) * (16 + 1) by decide]
  refine approach_card_in_rectangle Z _ (Finset.filter_subset _ _) X H hr hW Dstar hpack
    (X z - r) (H z - 8 * W) 2 16 ?_
  intro w hw
  obtain ⟨e, hew, hez⟩ := (Finset.mem_filter.mp hw).2
  obtain ⟨v, hv⟩ : ∃ v, v ∈ (e : Sym2 (Vertex 1)) := by
    induction (e : Sym2 (Vertex 1)) using Sym2.inductionOn with
    | _ v w => exact ⟨v, Sym2.mem_mk_left v w⟩
  have hvw : v ∈ approachBox μ t L ρ w.1 w.2 := hew.2.2.2 v hv
  have hvz : v ∈ approachBox μ t L ρ z.1 z.2 := hez.2.2.2 v hv
  have hl (u : ℤ × ℤ) (hu : v ∈ approachBox μ t L ρ u.1 u.2) :
      X u ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ X u + r := by
    dsimp only [X, r]
    refine ⟨Int.cast_le.mpr hu.1, ?_⟩
    have hu' := Int.cast_le (R := ℝ) |>.mpr hu.2.1
    simpa only [add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hu'
  have hH : |H w - H z| ≤ 8 * W := by
    rw [show (8 : ℝ) = 4 + 4 by norm_num, add_mul]
    exact approach_abs_offset_centers t hvw.2.2 hvz.2.2
  norm_num
  exact ⟨by linarith only [(hl z hvz).1, (hl w hvw).2],
    by linarith only [(hl w hvw).1, (hl z hvz).2],
    by linarith only [(abs_le.mp hH).1], by linarith only [(abs_le.mp hH).2]⟩

end FPPCurvature
