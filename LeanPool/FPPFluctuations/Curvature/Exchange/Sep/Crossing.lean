/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-! Exchange the tails of approaching walks in the first layer where their order changes. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem sep_layer_crossing {L : ℕ} (hL : 0 < L) {i j : ℤ} (hj : i < j)
    {a b c d : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i a) (cutSite L j c))
    (q : (latticeGraph 1).Walk (cutSite L i b) (cutSite L j d))
    (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L i j q)
    (hab : a < b) (hdc : d ≤ c) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support := by
  rcases hdc.eq_or_lt with rfl | hdc
  · exact ⟨_, p.end_mem_support, q.end_mem_support⟩
  have hn {y z : ℤ} (w : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j z)) :
      ¬ w.Nil := by
    intro hn
    have he := congrArg Prod.fst hn.eq
    change i * (L : ℤ) = j * L at he
    exact (mul_lt_mul_of_pos_right hj (by exact_mod_cast hL : 0 < (L : ℤ))).ne he
  exact exists_mem_support_of_crossing hab hdc p q
    (compact_walk_columns hL p hp (hn p)) (compact_walk_columns hL q hq (hn q))

private theorem sep_layer_append {L : ℕ} {i j : ℤ} (hj : i + 1 = j)
    {u x v : Vertex 1} {p : (latticeGraph 1).Walk u x} {q : (latticeGraph 1).Walk x v}
    (hp : IsLayeredWalk L i j p) (hq : IsLayeredWalk L i j q) :
    IsLayeredWalk L i j (p.append q) := by
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim (hp.1 d) (hq.1 d)
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, ?_⟩
    intro a ha b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    have h₁ := (hp.1 d hd).2.2
    have h₂ := (hq.1 e he).2.1
    omega

private theorem sep_walkCutHeight_start {L m : ℕ} (W : FullWalk L m) :
    walkCutHeight L 0 W.walk = W.y₀ := by
  have he := sep_cutIndex_append (Walk.nil : (latticeGraph 1).Walk (cutSite L 0 W.y₀) _)
    W.walk (i := 0) (j := 0) (by simp [IsLayeredWalk]) W.layered
  rw [Walk.nil_append, Walk.length_nil] at he
  change (W.walk.getVert (cutIndex L 0 W.walk)).2 0 = W.y₀
  rw [he, Walk.getVert_zero]
  rfl

theorem sep_exchange_of_reversed_order {L : ℕ} (hL : 1 ≤ L) (μ : PtNorm 1) (t : ℝ)
    (pr : LayerProblem) (ω : Config 1) (A B : FullWalk L pr.m) {a : ℤ}
    (ha : 0 ≤ a) (ham : a ≤ pr.m)
    (hstart : A.y₀ < B.y₀) (hrev : walkCutHeight L a B.walk ≤ walkCutHeight L a A.walk) :
    ∃ A' B' : FullWalk L pr.m, A'.y₀ = A.y₀ ∧ B'.y₀ = B.y₀ ∧
      (∀ c : ℤ, a ≤ c → cutPoint L c A'.walk = cutPoint L c B.walk) ∧
      (∀ d ∈ A'.walk.darts, a ≤ layerOf L ⟨d.edge, d.edge_mem⟩ → d ∈ B.walk.darts) ∧
      sepRealValue μ t pr .A ω A' + sepRealValue μ t pr .B ω B' =
        sepRealValue μ t pr .A ω A + sepRealValue μ t pr .B ω B := by
  classical
  let R (j : ℕ) := walkCutHeight L j B.walk ≤ walkCutHeight L j A.walk
  have hR : ∃ j, R j := ⟨a.toNat, by simpa only [R, Int.toNat_of_nonneg ha] using hrev⟩
  let j := Nat.find hR
  have hj : R j := Nat.find_spec hR
  have hjle : (j : ℤ) ≤ a := by
    have h := Nat.find_min' hR (show R a.toNat by simpa only [R, Int.toNat_of_nonneg ha] using hrev)
    exact (Int.ofNat_le.mpr h).trans_eq (Int.toNat_of_nonneg ha)
  have hjp : 0 < j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he] at hj
    exact hstart.not_ge (by simpa only [R, Nat.cast_zero, sep_walkCutHeight_start] using hj)
  let i : ℤ := (j : ℤ) - 1
  have hi : 0 ≤ i := by dsimp [i]; omega
  have hij : i + 1 = (j : ℤ) := by dsimp [i]; omega
  have hlt : walkCutHeight L i A.walk < walkCutHeight L i B.walk := by
    have h := Nat.find_min hR (show j - 1 < j by omega)
    have he : ((j - 1 : ℕ) : ℤ) = i := by dsimp [i]; omega
    simpa only [R, he, not_le] using h
  have hjm : (j : ℤ) ≤ pr.m := hjle.trans ham
  have hij' : i ≤ (j : ℤ) := by omega
  obtain ⟨pA, qA, rA, heA, hpA, hqA, hrA⟩ := compact_two_cut_split hL hi hij' hjm A.walk A.layered
  obtain ⟨pB, qB, rB, heB, hpB, hqB, hrB⟩ := compact_two_cut_split hL hi hij' hjm B.walk B.layered
  obtain ⟨x, hxA, hxB⟩ := sep_layer_crossing (by omega : 0 < L)
    (by omega : i < (j : ℤ)) qA qB hqA hqB hlt hj
  let sA := qA.takeUntil x hxA
  let tA := qA.dropUntil x hxA
  let sB := qB.takeUntil x hxB
  let tB := qB.dropUntil x hxB
  have hqAB : IsLayeredWalk L i j (sA.append tB) :=
    sep_layer_append hij (hqA.takeUntil hxA) (hqB.dropUntil hxB)
  have hqBA : IsLayeredWalk L i j (sB.append tA) :=
    sep_layer_append hij (hqB.takeUntil hxB) (hqA.dropUntil hxA)
  have hpAB := hpA.append hi hij' hqAB
  have hpBA := hpB.append hi hij' hqBA
  let A' : FullWalk L pr.m := ⟨A.y₀, B.y₁, (pA.append (sA.append tB)).append rB,
    hpAB.append (hi.trans hij') hjm hrB⟩
  let B' : FullWalk L pr.m := ⟨B.y₀, A.y₁, (pB.append (sB.append tA)).append rA,
    hpBA.append (hi.trans hij') hjm hrA⟩
  refine ⟨A', B', rfl, rfl, ?_, ?_, ?_⟩
  · intro c hc
    change cutPoint L c ((pA.append (sA.append tB)).append rB) = _
    rw [sep_cutPoint_append_suffix _ _ hpAB (hjle.trans hc)]
    conv_rhs => rw [heB, sep_cutPoint_append_suffix _ _ (hpB.append hi hij' hqB) (hjle.trans hc)]
  · intro d hd hda
    change d ∈ ((pA.append (sA.append tB)).append rB).darts at hd
    rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd
    · exact ((not_lt_of_ge (hjle.trans hda)) ((hpAB.1 d hd).2.2)).elim
    · rw [heB, Walk.darts_append, List.mem_append]
      exact Or.inr hd
  · have hA := congrArg (kernelCost μ t ω) heA
    have hB := congrArg (kernelCost μ t ω) heB
    have hqAc := congrArg (kernelCost μ t ω) (qA.take_spec hxA)
    have hqBc := congrArg (kernelCost μ t ω) (qB.take_spec hxB)
    simp only [sep_kernelCost_append] at hA hB hqAc hqBc
    change kernelCost μ t ω sA + kernelCost μ t ω tA = kernelCost μ t ω qA at hqAc
    change kernelCost μ t ω sB + kernelCost μ t ω tB = kernelCost μ t ω qB at hqBc
    simp only [sepRealValue, A', B', sep_kernelCost_append]
    linarith only [hA, hB, hqAc, hqBc]

end FPPCurvature
