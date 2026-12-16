/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
public import Mathlib.Topology.Connected.PathConnected
import LeanPool.FPPFluctuations.Planar.UnboundedArms
import LeanPool.FPPFluctuations.Top.Exterior
import LeanPool.FPPFluctuations.Top.Truncate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The obstruction for two left-source paths and one right-terminal path at each disk -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric

namespace FPPFluctuations.Strip

private theorem top_cut_extended {R : ℝ} {p q : Pt 1} {P Q : Set (Pt 1)}
    {side : Pt 1 → Prop}
    (hP : (P ∩ ball p R).Nonempty) (hQ : (Q ∩ ball q R).Nonempty)
    (hext : ∃ B S T : Set (Pt 1), IsPathConnected B ∧ ¬ Bornology.IsBounded B ∧
      B ⊆ S ∧ B ⊆ T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S (closedBall q R) ∧ Disjoint T (closedBall p R) ∧ P ⊆ S ∧ Q ⊆ T ∧
      (∀ x ∈ S, x ∈ P ∨ side x) ∧ (∀ x ∈ T, x ∈ Q ∨ side x)) :
    ∃ K : Set (Pt 1), IsPathConnected K ∧ ¬ Bornology.IsBounded K ∧
      Disjoint K (ball p R ∪ ball q R) ∧ (K ∩ closedBall p R).Nonempty ∧
      (K ∩ closedBall q R).Nonempty ∧ ∀ x ∈ K, x ∈ P ∪ Q ∨ side x := by
  obtain ⟨B, S, T, hB, hBu, hBS, hBT, hS, hT, hSq, hTp, hPS, hQT, hsideS, hsideT⟩ := hext
  obtain ⟨K, hBK, hKST, hK, hKpq, hKp, hKq⟩ := top_truncate_arm hB hBS hBT hS hT hSq hTp
    (hP.mono (inter_subset_inter_left _ hPS)) (hQ.mono (inter_subset_inter_left _ hQT))
  refine ⟨K, hK, fun h => hBu (h.subset hBK), hKpq, hKp, hKq, ?_⟩
  intro x hx
  rcases hKST hx with hxS | hxT
  · exact (hsideS x hxS).imp Or.inl id
  · exact (hsideT x hxT).imp Or.inr id

/-- Two left sources and two terminal endpoints cannot supply three separate connections between
two disjoint disks. Intersections of strip paths in different arms must lie in an open disk. -/
theorem top_not_three_strip_arms {n a b R : ℝ} {p q u v : Pt 1} {P Q : Fin 3 → Set (Pt 1)}
    (hab : a < b) (hn : 0 ≤ n) (hR : 0 < R)
    (hp : p ∈ strip n) (hq : q ∈ strip n) (hdisk : Disjoint (closedBall p R) (closedBall q R))
    (hP : ∀ i, IsPathConnected (P i)) (hQ : ∀ i, IsPathConnected (Q i))
    (hstrip : ∀ i, P i ∪ Q i ⊆ strip n)
    (hPa : pt 0 a ∈ P 0) (hQa : pt 0 a ∈ Q 0) (hPb : pt 0 b ∈ P 1) (hQb : pt 0 b ∈ Q 1)
    (hu : Pt.lon u = n) (hv : Pt.lon v = n) (huP : u ∈ P 2) (hvQ : v ∈ Q 2)
    (hPp : ∀ i, (P i ∩ ball p R).Nonempty) (hQq : ∀ i, (Q i ∩ ball q R).Nonempty)
    (hPq : ∀ i, Disjoint (P i) (closedBall q R)) (hQp : ∀ i, Disjoint (Q i) (closedBall p R))
    (hsep : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃x⦄, x ∈ P i ∪ Q i → x ∈ P j ∪ Q j →
      x ∈ ball p R ∪ ball q R) : False := by
  obtain ⟨A, hA, hAu, hApq, hAp, hAq, hAside⟩ := top_cut_extended (hPp 0) (hQq 0)
    (top_extend_left hp hq (hP 0) (hQ 0) hPa hQa (hPq 0) (hQp 0))
  obtain ⟨B, hB, hBu, hBpq, hBp, hBq, hBside⟩ := top_cut_extended (hPp 1) (hQq 1)
    (top_extend_left hp hq (hP 1) (hQ 1) hPb hQb (hPq 1) (hQp 1))
  obtain ⟨T, hT, hTu, hTpq, hTp, hTq, hTside⟩ := top_cut_extended (hPp 2) (hQq 2)
    (top_extend_right hp hq (hP 2) (hQ 2) hu hv huP hvQ (hPq 2) (hQp 2))
  have hdisjoint {i j : Fin 3} (hij : i ≠ j) {J K : Set (Pt 1)}
      {s t : Pt 1 → Prop} (hJ : Disjoint J (ball p R ∪ ball q R))
      (hs : ∀ x ∈ J, x ∈ P i ∪ Q i ∨ s x) (ht : ∀ x ∈ K, x ∈ P j ∪ Q j ∨ t x)
      (hs' : ∀ x ∈ strip n, ¬ s x) (ht' : ∀ x ∈ strip n, ¬ t x)
      (hst : ∀ x, s x → t x → False) : Disjoint J K := by
    refine Set.disjoint_left.mpr ?_
    intro x hxJ hxK
    rcases hs x hxJ with hxi | hxi <;> rcases ht x hxK with hxj | hxj
    · exact Set.disjoint_left.mp hJ hxJ (hsep hij hxi hxj)
    · exact ht' x (hstrip i hxi) hxj
    · exact hs' x (hstrip j hxj) hxi
    · exact hst x hxi hxj
  have hleft (c : ℝ) (x : Pt 1) (hx : x ∈ strip n) :
      ¬ (Pt.lon x < 0 ∧ Pt.tr x = Pt.tr (pt 0 c)) := fun h => h.1.not_ge hx.1
  have hright (x : Pt 1) (hx : x ∈ strip n) : ¬ n < Pt.lon x := fun h => h.not_ge hx.2
  have hAB : Disjoint A B := hdisjoint (by decide : (0 : Fin 3) ≠ 1) hApq hAside hBside
    (hleft a) (hleft b) (fun _ hx hy => by
      have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) (hx.2.symm.trans hy.2)
      exact hab.ne (by simpa [pt, Pt.tr, Pt.mk] using hh))
  have leftRight (x : Pt 1) (hx : Pt.lon x < 0) (hy : n < Pt.lon x) : False :=
    hx.not_ge (hn.trans hy.le)
  have hAT : Disjoint A T := hdisjoint (by decide : (0 : Fin 3) ≠ 2) hApq hAside hTside
    (hleft a) hright (fun x hx hy => leftRight x hx.1 hy)
  have hBT : Disjoint B T := hdisjoint (by decide : (1 : Fin 3) ≠ 2) hBpq hBside hTside
    (hleft b) hright (fun x hx hy => leftRight x hx.1 hy)
  refine Planar.not_three_unbounded_arms hR hR hdisk (K := ![A, B, T]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hT
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact hAB | exact hAT | exact hBT |
      exact hAB.symm | exact hAT.symm | exact hBT.symm
  · intro i
    fin_cases i
    · exact hApq
    · exact hBpq
    · exact hTpq
  · intro i
    fin_cases i
    · exact hAp
    · exact hBp
    · exact hTp
  · intro i
    fin_cases i
    · exact hAq
    · exact hBq
    · exact hTq
  · intro i
    fin_cases i
    · exact hAu
    · exact hBu
    · exact hTu

end FPPFluctuations.Strip
