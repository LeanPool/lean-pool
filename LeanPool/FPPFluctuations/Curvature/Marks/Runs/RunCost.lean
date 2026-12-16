/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Marks
import LeanPool.FPPFluctuations.Curvature.Marks.Tubes.Connections
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Cost
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Tactic.Linarith

/-! Lower bound for a single run, obtained by attaching connections to its two neighboring anchors.
-/

public section

namespace FPPCurvature.RunSetup

open CurvatureVariance FPPLattice SimpleGraph

variable {c : ℕ} (T : RunSetup c)

private theorem runs_support_append_inTube {U : TubeSetup} {x y z : Vertex 1}
    {p : ChannelWalk x y} {q : ChannelWalk y z}
    (hp : ∀ a ∈ p.support, U.inTube a) (hq : ∀ a ∈ q.support, U.inTube a) :
    ∀ a ∈ (p.append q).support, U.inTube a := by
  intro a ha
  rw [Walk.support_append, List.mem_append] at ha
  exact ha.elim (hp a) (fun h => hq a (List.mem_of_mem_tail h))

/-- The tube minimum at the final anchor is bounded using any in-tube portion with non-cut
endpoints, together with the item-1 connections and an approximating initial walk. -/
private theorem runs_complete (hfit : ∀ l, (T.tube l).Fits)
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hδ : 0 < T.base.δ₀)
    (hchoice : IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
      T.base.w T.base.R T.base.W T.base.D T.choice)
    (hbelow : T.field ≤ T.base.ω)
    (hold : ChannelOldTests T.base.μ T.base.t T.base.L T.base.i₀ T.base.ℓ T.base.y₀ T.base.K
      T.base.D T.base.c₁ T.base.PK T.base.w T.base.R T.base.Qs T.base.Qm T.base.W T.base.ω)
    {l : Fin c} {a b : ℕ} (hab : a ≤ b) (hb : b < T.base.K)
    {x y : Vertex 1} (hx : x ∈ (T.tube l).sites a) (hy : y ∈ (T.tube l).sites b)
    (hxc : ¬ (T.base.L : ℤ) ∣ x.1) (hyc : ¬ (T.base.L : ℤ) ∣ y.1)
    (q : ChannelWalk x y) (hq : IsLayeredWalk T.base.L (T.base.cut a) (T.base.cut (b + 1)) q)
    (hqt : ∀ z ∈ q.support, (T.tube l).inTube z)
    {ua ub : ℝ} (hua : (T.tube l).value (T.schedule l) a = (ua : EReal))
    (hub : (T.tube l).value (T.schedule l) (b + 1) = (ub : EReal)) :
    ub - ua - 2 * (T.base.PK * T.base.Qs) ≤ T.base.cost T.field q := by
  have ha := hab.trans_lt hb
  obtain ⟨p, hp, hpt, hpc⟩ := (TubeSetup.tubes_connectors (hfit l) ha hold hx).1
  obtain ⟨r, hr, hrt, hrc⟩ := (TubeSetup.tubes_connectors (hfit l) hb hold hy).2
  have h₁ := T.base.tubes_cut_mono (Nat.zero_le a)
  have h₂ := T.base.tubes_cut_mono (Nat.succ_le_succ hab)
  have h₄ := T.base.tubes_cut_mono (Nat.zero_le b)
  have hrc' := (approach_reducedCost_mono T.base.μ T.base.t _ hbelow r).trans hrc
  have hpc' := (approach_reducedCost_mono T.base.μ T.base.t _ hbelow p).trans hpc
  have hpath (e : ℝ) (he : 0 < e) :
      ub ≤ ua + e + T.base.cost T.field q + 2 * (T.base.PK * T.base.Qs) := by
    have hu : (T.tube l).value (T.schedule l) a < ((ua + e : ℝ) : EReal) := by
      rw [hua, EReal.coe_lt_coe_iff]; exact lt_add_of_pos_right _ he
    rw [TubeSetup.tubes_value_eq, iInf_lt_iff] at hu
    obtain ⟨s, hs⟩ := hu
    rw [iInf_lt_iff] at hs
    obtain ⟨⟨hs, hst⟩, hsc⟩ := hs
    rw [EReal.coe_lt_coe_iff] at hsc
    have hsc' := (T.runs_cost_tube hfit hsep hδ hchoice ha.le s hs hst).trans_lt hsc
    have hsp := hs.append h₁ (T.base.tubes_cut_mono (Nat.le_succ a)) hp
    have hspq := runs_append_noncuts (hfit l).layer_pos hxc (hsp.mono le_rfl h₂) (hq.mono h₁ le_rfl)
    have hwhole := runs_append_noncuts (hfit l).layer_pos hyc hspq (hr.mono h₄ le_rfl)
    have hwt := runs_support_append_inTube (runs_support_append_inTube
      (runs_support_append_inTube hst hpt) hqt) hrt
    have hcost := (T.tube l).tubes_value_le (T.schedule l) _ hwhole hwt
    rw [hub, EReal.coe_le_coe_iff, ← T.runs_cost_tube hfit hsep hδ hchoice
      (Nat.succ_le_of_lt hb) _ hwhole hwt, TubeSetup.tubes_cost_append,
      TubeSetup.tubes_cost_append, TubeSetup.tubes_cost_append] at hcost
    change T.base.cost T.field p ≤ T.base.PK * T.base.Qs at hpc'
    change T.base.cost T.field r ≤ T.base.PK * T.base.Qs at hrc'
    linarith only [hcost, hsc', hpc', hrc']
  by_contra! h
  obtain ⟨e, he, hel⟩ := exists_between (sub_pos.mpr h)
  linarith only [hpath e he, hel]

private theorem runs_trim_cost (U : TubeSetup) (ω : Config 1)
    {u v : Vertex 1} (p : ChannelWalk u v) {a b : ℕ} (hab : a ≤ b) (hshort : b ≤ a + 1)
    (hb : b ≤ p.length) {B : ℝ} (hB : 0 ≤ B)
    (hunit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine U.μ U.t (deriv (slopeCost U.μ) U.t) (y - x) ≤ B) :
    -B ≤ U.cost ω (p.segment a b hab) := by
  have he : b = a ∨ b = a + 1 := by omega
  rcases he with he | he
  · subst b
    have hnil : p.segment a a hab = Walk.nil := by
      apply Walk.darts_injective
      simp only [p.runs_segment_darts, Nat.sub_self, List.take_zero, Walk.darts_nil]
    rw [hnil, TubeSetup.tubes_cost_nil]; exact neg_nonpos.mpr hB
  · subst b
    exact p.runs_segment_cost_ge_of_single U ω (by omega) hunit

/-- Run estimate (pl:4565–4570). A boundary dart touching a cut can be trimmed at a loss of at
most one unit tangent-cost bound per end. -/
theorem runs_run_cost (hfit : ∀ l, (T.tube l).Fits)
    (hsep : ∀ l l' : Fin c, l < l' → ∀ a ∈ Set.Icc (0 : ℝ) T.base.α, T.base.δ₀ ≤ T.f l' a - T.f l a)
    (hδ : 0 < T.base.δ₀)
    (hchoice : IsChannelChoice T.base.t T.base.L T.base.i₀ T.base.y₀ T.base.ℓ T.base.K
      T.base.w T.base.R T.base.W T.base.D T.choice)
    (hbelow : T.field ≤ T.base.ω) (hL : 2 ≤ T.base.L) (hPQs : 0 ≤ T.base.PK * T.base.Qs)
    (hunit : ∀ {x y : Vertex 1}, (latticeGraph 1).Adj x y →
      tangentLine T.base.μ T.base.t (deriv (slopeCost T.base.μ) T.base.t) (y - x) ≤ T.base.PK *
      T.base.Qs)
    (hold : ChannelOldTests T.base.μ T.base.t T.base.L T.base.i₀ T.base.ℓ T.base.y₀ T.base.K
      T.base.D T.base.c₁ T.base.PK T.base.w T.base.R T.base.Qs T.base.Qm T.base.W T.base.ω)
    {u v : Vertex 1} (p : ChannelWalk u v)
    (hp : IsLayeredWalk T.base.L (T.base.cut 0) (T.base.cut T.base.K) p)
    {l : Fin c} {i j a b : ℕ} (hij : i ≤ j) (hma : T.markAt p i l a) (hmb : T.markAt p j l b)
    (ht : ∀ k, i ≤ k → k ≤ j + 1 → T.insideAt p l k)
    {ua ub : ℝ}
    (hua : (T.tube l).value (T.schedule l) a = (ua : EReal))
    (hub : (T.tube l).value (T.schedule l) (b + 1) = (ub : EReal)) :
    ub - ua - 4 * (T.base.PK * T.base.Qs) ≤
      T.base.cost T.field (p.segment i (j + 1) (by omega)) := by
  classical
  let x := if (T.base.L : ℤ) ∣ (p.getVert i).1 then i + 1 else i
  let y := if (T.base.L : ℤ) ∣ (p.getVert (j + 1)).1 then j else j + 1
  have hxn : ¬ (T.base.L : ℤ) ∣ (p.getVert x).1 := by
    dsimp only [x]
    split_ifs with h
    · exact fun h' => T.runs_mark_noncuts p hL hma ⟨h, h'⟩
    · exact h
  have hyn : ¬ (T.base.L : ℤ) ∣ (p.getVert y).1 := by
    dsimp only [y]
    split_ifs with h
    · exact fun h' => T.runs_mark_noncuts p hL hmb ⟨h', h⟩
    · exact h
  have hix : i ≤ x := by dsimp only [x]; split_ifs <;> omega
  have hyj : y ≤ j + 1 := by dsimp only [y]; split_ifs <;> omega
  have hxy : x ≤ y := by
    dsimp only [x, y]
    split_ifs with h₁ h₂ h₂
    · by_contra! hn
      have he : i = j := by omega
      exact T.runs_mark_noncuts p hL hma ⟨h₁, he.symm ▸ h₂⟩
    all_goals omega
  obtain ⟨ha₀, ha₁⟩ := T.runs_mark_sites p hma
  obtain ⟨hb₀, hb₁⟩ := T.runs_mark_sites p hmb
  have hx : p.getVert x ∈ (T.tube l).sites a := by dsimp only [x]; split_ifs <;> assumption
  have hy : p.getVert y ∈ (T.tube l).sites b := by dsimp only [y]; split_ifs <;> assumption
  have htrim := T.runs_between_marks_band p hfit hp hij hma hmb hix hxy hyj
  have htube : ∀ z ∈ (p.segment x y hxy).support, (T.tube l).inTube z := by
    intro z hz
    obtain ⟨k, hk, hk', rfl⟩ :=
      (p.runs_segment_support hxy (hyj.trans (Nat.succ_le_of_lt (T.runs_mark_bounds p hmb).1))).mp
      hz
    exact ht k (hix.trans hk) (hk'.trans hyj)
  have hbound := T.runs_complete hfit hsep hδ hchoice hbelow hold
    (T.runs_mark_order p hfit hp hij hma hmb) (T.runs_mark_bounds p hmb).2 hx hy hxn hyn _
    htrim htube hua hub
  have hxshort : x ≤ i + 1 := by dsimp only [x]; split_ifs <;> omega
  have hyshort : j + 1 ≤ y + 1 := by dsimp only [y]; split_ifs <;> omega
  have hjlen := Nat.succ_le_of_lt (T.runs_mark_bounds p hmb).1
  have hs₀ := runs_trim_cost T.base T.field p hix hxshort (hxy.trans (hyj.trans hjlen)) hPQs hunit
  have hs₁ := runs_trim_cost T.base T.field p hyj hyshort hjlen hPQs hunit
  calc
    _ ≤ T.base.cost T.field (p.segment i x hix) + T.base.cost T.field (p.segment x y hxy) +
        T.base.cost T.field (p.segment y (j + 1) hyj) := by
      linarith only [hbound, hs₀, hs₁]
    _ = _ := by
      rw [← p.runs_segment_cost T.base T.field hix hxy,
        ← p.runs_segment_cost T.base T.field (hix.trans hxy) hyj]

end FPPCurvature.RunSetup
