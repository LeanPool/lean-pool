/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks

/-! A departure from the wide band cannot contribute a saving between narrow-band sites. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

theorem approach_reducedCost_eq_of_no_changed_dart (μ : PtNorm 1) (t : ℝ) {L ρ b : ℕ} {κ y : ℤ}
    {ω ω' : Config 1}
    (hout : ∀ e ∉ bandEdges μ t L ρ b κ y 1, ω' e = ω e)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∉ bandEdges μ t L ρ b κ y 1) :
    reducedCost μ t (deriv (slopeCost μ) t) ω' p =
      reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  apply approach_reducedCost_eq
  intro e he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp (show e.val ∈ p.darts.map Dart.edge from he)
  have hed : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  rw [← hed]
  exact hout _ (hp d hd)

private theorem approach_band_longitudinal {L b : ℕ} (hL : 1 ≤ L) {κ : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L κ (κ + b) p)
    (hu : κ * L ≤ u.1 ∧ u.1 ≤ (κ + b) * L) :
    ∀ z ∈ p.support, κ * L ≤ z.1 ∧ z.1 ≤ (κ + b) * L := by
  apply approach_support_of_darts p (R := {z | κ * L ≤ z.1 ∧ z.1 ≤ (κ + b) * L}) hu
  intro d hd z hz
  obtain ⟨hn, hlo, hhi⟩ := hp.1 d hd
  obtain ⟨hl, hr⟩ := approach_dart_endpoints hL d hn hz
  exact ⟨(mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg L)).trans hl,
    hr.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L))⟩

theorem approach_band_cost_or_excursion (μ : PtNorm 1) (t : ℝ) (ht : |t| ≤ 5 / 4) {L ρ b : ℕ}
    (hL : 1 ≤ L) {κ y : ℤ} {ω ω' : Config 1}
    (hW : 1 ≤ scaleW μ (ρ * L) t) {B H M : ℝ} (hH : 0 ≤ H) (hHM : H ≤ M) (hBM : 4 * B ≤ M)
    (hout : ∀ e ∉ bandEdges μ t L ρ b κ y 1, ω' e = ω e)
    (hold : ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      u ∈ bandRegion μ t L ρ b κ y 3 → v ∈ bandRegion μ t L ρ b κ y 3 →
      IsLayeredWalk L κ (κ + b) p → -4 * B ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p)
    (hmax : ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      u ∈ bandRegion μ t L ρ b κ y 1 → v ∈ bandRegion μ t L ρ b κ y 1 →
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p →
      -H ≤ reducedCost μ t (deriv (slopeCost μ) t) ω' p)
    (hbarrier : ∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p →
      u ∈ bandRegion μ t L ρ b κ y 1 →
      3 * scaleW μ (ρ * L) t - 2 ≤ |lineOffset t 0 (v - cutSite L κ y)| →
      4 * M ≤ reducedCost μ t (deriv (slopeCost μ) t) ω' p)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hu : u ∈ bandRegion μ t L ρ b κ y 1) (hv : v ∈ bandRegion μ t L ρ b κ y 1)
    (hp : IsLayeredWalk L κ (κ + b) p) :
    (IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p ∧
        -H ≤ reducedCost μ t (deriv (slopeCost μ) t) ω' p) ∨
      0 ≤ reducedCost μ t (deriv (slopeCost μ) t) ω' p := by
  let S := bandRegion μ t L ρ b κ y 1
  let R := bandRegion μ t L ρ b κ y 3
  have hSR : S ⊆ R := approach_band_subset (by norm_num) (by linarith)
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    by_cases hstay : ∀ x ∈ p.support, x ∈ R
    · exact Or.inl ⟨⟨hp, hstay⟩, hmax u v p hu hv ⟨hp, hstay⟩⟩
    right
    have hex : ∃ d ∈ p.darts, d.snd ∉ R := by
      by_contra! h
      exact hstay (approach_support_of_dart_snd p (hSR hu) h)
    obtain ⟨x, z, exz, a, q, hpq, hz, ha⟩ := approach_split_first_dart p (fun d => d.snd ∉ R) hex
    have haR : ∀ w ∈ a.support, w ∈ R :=
      approach_support_of_dart_snd a (hSR hu) (fun d hd => not_not.mp (ha d hd))
    have hxR := haR x a.end_mem_support
    have hzwalk : z ∈ p.support := by
      rw [hpq, Walk.mem_support_append_iff]
      exact Or.inr (List.mem_cons_of_mem _ q.start_mem_support)
    obtain ⟨hzl, hzr⟩ := approach_band_longitudinal hL hp ⟨hu.1, hu.2.1⟩ z hzwalk
    have hzwide : 3 * scaleW μ (ρ * L) t < |lineOffset t 0 (z - cutSite L κ y)| :=
      lt_of_not_ge (fun h => hz ⟨hzl, hzr, h⟩)
    have hstep := approach_abs_offset_sub_le ht (cutSite L κ y) exz
    have htri := abs_sub_abs_le_abs_sub (lineOffset t 0 (z - cutSite L κ y))
      (lineOffset t 0 (x - cutSite L κ y))
    have hxside : 3 * scaleW μ (ρ * L) t - 2 ≤ |lineOffset t 0 (x - cutSite L κ y)| := by
      linarith
    have hxS : x ∉ S := by
      intro hx
      have hh := hx.2.2
      rw [one_mul] at hh
      linarith
    have hzS : z ∈ Sᶜ := fun h => hz (hSR h)
    have hreturn : ∃ d ∈ q.darts, d.snd ∈ S := by
      by_contra! h
      exact (approach_support_of_dart_snd q hzS h v q.end_mem_support) hv
    obtain ⟨w, s, ews, c, r, hq, hs, hc⟩ :=
      approach_split_first_dart q (fun d => d.snd ∈ S) hreturn
    have hcS := approach_support_of_dart_snd c hzS hc
    let m : (latticeGraph 1).Walk x s := (c.append (Walk.nil.cons ews)).cons exz
    have hp' : p = a.append (m.append r) := by
      rw [hpq, hq]
      simp only [m, Walk.cons_append]
      rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
    rw [hp'] at hp hn
    have haL : IsLayeredWalk L κ (κ + b) a := approach_layered_sublist hp (by
      rw [Walk.darts_append]; exact List.sublist_append_left _ _)
    have hmL : IsLayeredWalk L κ (κ + b) m := approach_layered_sublist hp (by
      rw [Walk.darts_append, Walk.darts_append]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    have hrL : IsLayeredWalk L κ (κ + b) r := approach_layered_sublist hp (by
      rw [Walk.darts_append, Walk.darts_append]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
    have hmEq := approach_reducedCost_eq_of_no_changed_dart μ t hout m (by
      intro d hd he
      simp only [m, Walk.darts_cons, Walk.darts_append, Walk.darts_nil,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | hd | rfl
      · exact hxS (he.2.2.2 x (Sym2.mem_mk_left _ _))
      · exact (hc d hd) (he.2.2.2 d.snd (Sym2.mem_mk_right _ _))
      · exact (hcS _ c.end_mem_support) (he.2.2.2 w (Sym2.mem_mk_left _ _)))
    have hmOld := hold x s m hxR (hSR hs) hmL
    have haNew := hbarrier u x a ⟨haL, haR⟩ hu hxside
    have hrlen : r.length < n := by
      simp only [m, Walk.length_cons, Walk.length_append, Walk.length_nil] at hn
      omega
    have hrNew : -H ≤ reducedCost μ t (deriv (slopeCost μ) t) ω' r :=
      (ih r.length hrlen r hs hv hrL rfl).elim And.right (fun h => (by linarith : -H ≤ 0).trans h)
    rw [hp', reducedCost_append, reducedCost_append, hmEq]
    linarith

end FPPCurvature
