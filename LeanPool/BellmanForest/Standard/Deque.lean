/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

import Mathlib.Data.List.GetD

public import LeanPool.BellmanForest.Standard.Schedule
public import LeanPool.BellmanForest.Standard.Paused

/-!
# Lemma A.2: shortest plans meet their contacts in deque order

An escaping plan leaves a covering list of contact points, which reduces to a
standard polygon no longer. Walked from the origin with a short pause at each
point, the polygon meets each contact at the point supporting it, during the
pause at a moment rising with its rank: contact times follow the schedule
key, so meeting the contacts in time order, either way, is a deque order.
-/

@[expose] public section


namespace BellmanForest

open Real

/-- Visits met in order come at nondecreasing times. -/
theorem reaches_pairwise {α : Type*} {time : α → ℝ} :
    ∀ {start length : ℝ} {visits : List α},
      Reaches (fun item moment => moment = time item) start length visits →
        (∀ item ∈ visits, start ≤ time item) ∧
          visits.Pairwise fun early late => time early ≤ time late
  | _, _, [], _ => ⟨by simp, List.Pairwise.nil⟩
  | _, _, _ :: _, ⟨_, after, rfl, later⟩ => by
    obtain ⟨bounded, ordered⟩ := reaches_pairwise later
    refine ⟨fun item member => ?_, List.pairwise_cons.mpr ⟨bounded, ordered⟩⟩
    rcases List.mem_cons.mp member with rfl | in_rest
    · exact after
    · exact after.trans (bounded item in_rest)

theorem arrival_mono (points : List ℂ) {early late : ℕ} (order : early ≤ late) :
    arrival points early ≤ arrival points late := by
  have shorter := chordLength_take_le (points.take (late + 1)) (early + 1)
  rwa [List.take_take, min_eq_left (by omega)] at shorter

theorem pairing_sub (vector : ℤ × ℤ) (point shift : ℂ) :
    pairing vector (point - shift) = pairing vector point - pairing vector shift := by
  simp only [pairing, Complex.sub_re, Complex.sub_im]
  ring

namespace RotationTree

variable {tree : RotationTree}

theorem checkContext_of_check (checked : tree.check = true) : tree.checkContext = true :=
  (Bool.and_eq_true _ _ |>.mp checked).1

theorem contactOf_ne_zero (context : tree.checkContext = true) {item : ℕ × ℕ}
    (rotation_valid : item.1 < tree.headings.length) (edge_valid : item.2 < 3) :
    tree.contactOf item ≠ 0 := by
  simp only [checkContext, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at context
  obtain ⟨⟨H_pos, K_pos⟩, all_valid⟩ := context
  have valid : (tree.heading item.1).valid = true := by
    simp only [heading, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rotation_valid,
      Option.getD_some]
    exact all_valid _ (List.getElem_mem rotation_valid)
  simp only [Heading.valid, decide_eq_true_eq] at valid
  obtain ⟨c_pos, norm⟩ := valid
  have second_ne : (edgeVector tree.heightNum tree.heightDen item.2).2 ≠ 0 := by
    rcases item with ⟨rotation, edge⟩
    interval_cases edge <;> simp [edgeVector] <;> omega
  intro zero
  simp only [contactOf, Heading.contact, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at zero
  have scaled : (tree.heading item.1).c * (tree.heading item.1).c *
      (edgeVector tree.heightNum tree.heightDen item.2).2 = 0 := by
    linear_combination (tree.heading item.1).b * zero.1 + (tree.heading item.1).a * zero.2 -
      (edgeVector tree.heightNum tree.heightDen item.2).2 * norm
  have c_ne : ((tree.heading item.1).c : ℤ) ≠ 0 := by exact_mod_cast c_pos.ne'
  exact mul_ne_zero (mul_ne_zero c_ne c_ne) second_ne scaled

/-- Translating every contact point keeps the contacts of a rotation. -/
theorem sum_pairing_sub (rotation : ℕ) (point : ℕ → ℂ) (shift : ℂ) :
    ∑ edge ∈ Finset.range 3, pairing (tree.contactOf (rotation, edge)) (point edge - shift) =
      ∑ edge ∈ Finset.range 3, pairing (tree.contactOf (rotation, edge)) (point edge) := by
  have cancel := contact_sum (tree.heading rotation) tree.heightNum tree.heightDen
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at cancel
  have cancel_x : (((tree.heading rotation).contact tree.heightNum tree.heightDen 0).1 : ℝ) +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 1).1 +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 2).1 = 0 := by
    exact_mod_cast cancel.1
  have cancel_y : (((tree.heading rotation).contact tree.heightNum tree.heightDen 0).2 : ℝ) +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 1).2 +
      ((tree.heading rotation).contact tree.heightNum tree.heightDen 2).2 = 0 := by
    exact_mod_cast cancel.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pairing, contactOf,
    Complex.sub_re, Complex.sub_im]
  linear_combination -(shift.re * cancel_x + shift.im * cancel_y)

/-- Lemma A.2 for a tree whose context checks. -/
theorem dequeHypothesis (context : tree.checkContext = true)
    (below : (tree.heightNum : ℝ) / tree.heightDen ≤ height) : tree.DequeHypothesis := by
  intro γ length lipschitz origin escapes slack positive
  obtain ⟨times, contacted⟩ := tree.contacted_of_escapes context below lipschitz origin escapes
  have length_nonneg : 0 ≤ length := by
    obtain ⟨time, within, -⟩ := escapes 0 (by simp [forest, height_pos.le]) 1 (by simp)
    exact within.1.trans within.2
  obtain ⟨points, -, short, covers⟩ := covers_of_contacted lipschitz origin contacted length_nonneg
  obtain ⟨standard, standard_covers, shorter, extreme, uncrossed⟩ := exists_standard covers
  obtain ⟨vertex, rank, supported, rank_bounds, ordered⟩ :=
    exists_schedule (fun _ rotation_valid edge_valid =>
      contactOf_ne_zero context rotation_valid edge_valid) standard_covers extreme uncrossed
  set count := standard.length
  set pause := slack / (2 * (count + 1))
  have pause_pos : 0 < pause := by positivity
  have pause_total : pause * (2 * (count + 1)) = slack := div_mul_cancel₀ _ (by positivity)
  let fraction : ℕ × ℕ → ℝ := fun item => (rank item + 2 * π) / (2 * π)
  have fraction_pos : ∀ item, 0 < fraction item := fun item =>
    div_pos (by linarith [(rank_bounds item).1]) (by positivity)
  have fraction_le : ∀ item, fraction item ≤ 1 := fun item =>
    (div_le_one (by positivity)).mpr (by linarith [(rank_bounds item).2])
  let meet : ℕ × ℕ → ℝ := fun item =>
    arrival standard (vertex item) + 2 * vertex item * pause + pause * fraction item
  let total := chordLength standard + 2 * count * pause
  let contactTime : ℕ → ℕ → ℝ := fun rotation edge =>
    if rotation < tree.headings.length ∧ edge < 3 then meet (rotation, edge) else 0
  let walk : ℝ → ℂ := fun time => pausedPolyline pause standard time - standard.headD 0
  have total_nonneg : 0 ≤ total := by
    have := chordLength_nonneg standard
    positivity
  have along_within : ∀ item, pause * fraction item ∈ Set.Icc 0 pause := fun item =>
    ⟨(mul_pos pause_pos (fraction_pos item)).le,
      mul_le_of_le_one_right pause_pos.le (fraction_le item)⟩
  have meet_within : ∀ item : ℕ × ℕ, item.1 < tree.headings.length → item.2 < 3 →
      meet item ∈ Set.Icc 0 total := by
    intro item rotation_valid edge_valid
    obtain ⟨vertex_lt, -⟩ := supported item rotation_valid edge_valid
    have reached := arrival_mem standard (vertex item)
    have room : (vertex item : ℝ) + 1 ≤ count := by exact_mod_cast vertex_lt
    have along := along_within item
    have step := mul_le_mul_of_nonneg_right room (by linarith : (0 : ℝ) ≤ 2 * pause)
    have vertex_nonneg : (0 : ℝ) ≤ 2 * vertex item * pause := by positivity
    simp only [meet, total]
    constructor <;> nlinarith [along.1, along.2, reached.1, reached.2]
  have walk_meet : ∀ item : ℕ × ℕ, (inside : vertex item < standard.length) →
      walk (meet item) = standard[vertex item] - standard.headD 0 := fun item inside => by
    simp only [walk, meet]
    rw [pausedPolyline_at pause_pos.le inside (along_within item)]
  have meet_strict : ∀ early late : ℕ × ℕ,
      toLex (vertex early, rank early) < toLex (vertex late, rank late) → meet early < meet late
          := by
    intro early late before
    rcases Prod.Lex.toLex_lt_toLex.mp before with sooner | ⟨same, lower⟩
    · have far := arrival_mono standard sooner.le
      have room : (vertex early : ℝ) + 1 ≤ vertex late := by exact_mod_cast sooner
      have early_along := (along_within early).2
      have late_along := mul_pos pause_pos (fraction_pos late)
      have step := mul_le_mul_of_nonneg_right room (by linarith : (0 : ℝ) ≤ 2 * pause)
      simp only [meet]
      nlinarith
    · have rises : fraction early < fraction late :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have raised := mul_lt_mul_of_pos_left rises pause_pos
      have same_vertex : vertex early = vertex late := same
      simp only [meet, same_vertex]
      linarith
  have keyed : ∀ early late : ℕ × ℕ, meet early ≤ meet late →
      toLex (vertex early, rank early) ≤ toLex (vertex late, rank late) := fun early late order =>
    not_lt.mp fun after => (meet_strict late early after).not_ge order
  have time_valid : ∀ item : ℕ × ℕ, item.1 < tree.headings.length ∧ item.2 < 3 →
      contactTime item.1 item.2 = meet item := fun item valid => by
    simp only [contactTime, valid, and_self, ↓reduceIte]
  refine ⟨walk, total, contactTime, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun early late => ?_
    simp only [walk, dist_sub_right]
    exact (pausedPolyline_lipschitz pause standard).dist_le_mul early late
  · simp [walk, pausedPolyline_zero]
  · have := shorter.trans short
    simp only [total]
    nlinarith
  · intro rotation rotation_valid
    refine ⟨fun edge => ?_, ?_⟩
    · by_cases edge_valid : edge < 3
      · rw [time_valid (rotation, edge) ⟨rotation_valid, edge_valid⟩]
        exact meet_within (rotation, edge) rotation_valid edge_valid
      · simp only [contactTime, edge_valid, and_false, ↓reduceIte]
        exact ⟨le_rfl, total_nonneg⟩
    obtain ⟨chosen, chosen_mem, reached⟩ := standard_covers rotation rotation_valid
    refine reached.trans ?_
    rw [← sum_pairing_sub rotation _ (standard.headD 0)]
    refine (Finset.sum_le_sum (g := fun edge => pairing (tree.contactOf (rotation, edge))
      (standard.getD (vertex (rotation, edge)) 0 - standard.headD 0)) fun edge member =>
          ?_).trans_eq
      (Finset.sum_congr rfl fun edge member => ?_)
    · have edge_valid := Finset.mem_range.mp member
      obtain ⟨inside, largest⟩ := supported (rotation, edge) rotation_valid edge_valid
      rw [pairing_sub, pairing_sub, List.getD_eq_getElem _ _ inside]
      linarith [largest _ (chosen_mem edge edge_valid)]
    · have edge_valid := Finset.mem_range.mp member
      obtain ⟨inside, -⟩ := supported (rotation, edge) rotation_valid edge_valid
      rw [time_valid (rotation, edge) ⟨rotation_valid, edge_valid⟩, walk_meet _ inside,
        List.getD_eq_getElem _ _ inside]
  · intro visits _ valid reaches
    refine ordered visits valid (Or.inl ?_)
    refine (reaches_pairwise (time := fun item => contactTime item.1 item.2) reaches).2.imp_of_mem
      fun early_mem late_mem order => keyed _ _ ?_
    rwa [time_valid _ (valid _ early_mem), time_valid _ (valid _ late_mem)] at order
  · intro visits _ valid reaches
    refine ordered visits valid (Or.inr ?_)
    refine (reaches_pairwise (time := fun item => total - contactTime item.1 item.2)
      reaches).2.imp_of_mem fun early_mem late_mem order => keyed _ _ ?_
    rw [time_valid _ (valid _ early_mem), time_valid _ (valid _ late_mem)] at order
    linarith

end RotationTree

end BellmanForest
