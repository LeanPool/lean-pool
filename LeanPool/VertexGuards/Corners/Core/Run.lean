/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Corners.Core.Reg

/-! # A stretch of triangles around a vertex, and its weight

A *strip* consists of triangles `ρ 0, .., ρ (m-1)`, each glued to the next one along a side that
ends at the vertex where all the sides `ρ i` start, with a wall at each end. The fan of a vertex of
`S` is a strip, and so is an interval of a fan inside the component to which it belongs.

`Strip.value` says how much weight goes with a strip that is taken out; this is the computation of
the weights in Lemma 5.1 and equation (5.2). Recall that `val6` is
`6 (w - 1)`, where `w` is the weight of equation (2.3). -/

@[expose] public section

noncomputable section

namespace VertexGuards
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {m : ℕ} {ρ : ℕ → D} {x y : D}

/-- A nonempty ordered strip of distinct triangles, with wall sides at both ends. -/
structure Strip (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Prop where
  mem : ∀ i < m, ρ i ∈ S.A
  dis : ∀ i < m, ∀ j < m, ρ j ∈ S.tri (ρ i) → i = j
  pos : 0 < m
  first : S.Wall (ρ 0)
  last : S.Wall (S.pv (ρ (m - 1)))
  step : ∀ i, i + 1 < m → S.Link (S.pv (ρ i)) ∧ ρ (i + 1) = S.rot (ρ i)

/-- all sides of the triangles of the strip -/
def band (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset D := (range m).biUnion fun i => S.tri (ρ i)

theorem mem_band : x ∈ S.band m ρ ↔ ∃ i < m, x ∈ S.tri (ρ i) := by
  simp only [band, mem_biUnion, mem_range]

namespace Strip

theorem tset (h : S.Glued) (R : S.Strip m ρ) : S.TSet (S.band m ρ) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨i, hi, hxi⟩ := mem_band.1 hx
  · exact h.tri_sub (R.mem i hi) hxi
  · exact mem_band.2 ⟨i, hi, (h.tset_tri (R.mem i hi)).2 x hxi⟩

theorem uniq (h : S.Glued) (R : S.Strip m ρ) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h1 : x ∈ S.tri (ρ i)) (h2 : x ∈ S.tri (ρ j)) : i = j := by
  refine R.dis i hi j hj ?_
  rw [← h.tri_eq (R.mem i hi) h1]
  exact h.mem_tri_symm (R.mem j hj) h2

theorem sum {M : Type*} [AddCommMonoid M] (h : S.Glued) (R : S.Strip m ρ) (f : D → M) :
    ∑ x ∈ S.band m ρ, f x = ∑ i ∈ range m, (f (ρ i) + f (S.nx (ρ i)) + f (S.pv (ρ i))) := by
  rw [band, sum_biUnion]
  · refine sum_congr rfl fun i hi => ?_
    have h1 := R.mem i (mem_range.1 hi)
    have a1 : ρ i ∉ ({S.nx (ρ i), S.pv (ρ i)} : Finset D) := by
      rw [mem_insert, mem_singleton]
      rintro (e | e)
      · exact h.nx1 _ h1 e.symm
      · exact h.pv_ne h1 e.symm
    have a2 : S.nx (ρ i) ∉ ({S.pv (ρ i)} : Finset D) := by
      rw [mem_singleton]
      exact h.nx_ne_pv h1
    rw [tri, sum_insert a1, sum_insert a2, sum_singleton, add_assoc]
  · intro i hi j hj hij
    refine disjoint_left.2 fun x h1 h2 => hij ?_
    exact R.uniq h (mem_range.1 (mem_coe.1 hi)) (mem_range.1 (mem_coe.1 hj)) h1 h2

/-- the last side of a triangle in the strip is glued to the first side of the next one -/
theorem lk_pv (R : S.Strip m ρ) {i : ℕ} (hi : i + 1 < m) : S.lk (S.pv (ρ i)) = ρ (i + 1) :=
  (R.step i hi).2.symm

theorem lk_succ (h : S.Glued) (R : S.Strip m ρ) {i : ℕ} (hi : i + 1 < m) :
    S.lk (ρ (i + 1)) = S.pv (ρ i) := by
  rw [← R.lk_pv hi]
  exact h.lk2 _ (R.step i hi).1.1

theorem link_succ (h : S.Glued) (R : S.Strip m ρ) {i : ℕ} (hi : i + 1 < m) : S.Link (ρ (i + 1)) :=
  by
  rw [← R.lk_pv hi]
  exact (R.step i hi).1.symm h

theorem link_pv (R : S.Strip m ρ) {i : ℕ} (hi : i < m) : S.Link (S.pv (ρ i)) ↔ i + 1 < m := by
  refine ⟨fun hl => ?_, fun h1 => (R.step i h1).1⟩
  by_contra hc
  have e : i = m - 1 := by omega
  exact R.last.2 (e ▸ hl)

theorem link_iff (h : S.Glued) (R : S.Strip m ρ) {i : ℕ} (hi : i < m) : S.Link (ρ i) ↔ 0 < i := by
  constructor
  · intro hl
    by_contra hc
    have e : i = 0 := by omega
    exact R.first.2 (e ▸ hl)
  · intro h1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact R.link_succ h hi

theorem band_card (h : S.Glued) (R : S.Strip m ρ) : (S.band m ρ).card = 3 * m := by
  rw [card_eq_sum_ones, R.sum h, sum_const_nat fun _ _ => rfl, card_range, mul_comm]

theorem wall_card (h : S.Glued) (R : S.Strip m ρ) :
    (S.W ∩ S.band m ρ).card = 2 + ((range m).filter fun i => ¬ S.Link (S.nx (ρ i))).card := by
  have e1 : S.W ∩ S.band m ρ = (S.band m ρ).filter fun x => ¬ S.Link x := by
    ext x
    rw [mem_inter, mem_filter, mem_W]
    exact ⟨fun h1 => ⟨h1.2, h1.1.2⟩, fun h1 => ⟨⟨(R.tset h).1 h1.1, h1.2⟩, h1.1⟩⟩
  have e2 : ∑ i ∈ range m, (if ¬ S.Link (ρ i) then 1 else 0) = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.2 R.pos), ite_eq_left R.first.2]
    intro i hi hne
    rw [ite_eq_right]
    exact fun hc => hc ((R.link_iff h (mem_range.1 hi)).2 (by omega))
  have e3 : ∑ i ∈ range m, (if ¬ S.Link (S.pv (ρ i)) then 1 else 0) = 1 := by
    have := R.pos
    rw [sum_eq_single_of_mem (m - 1) (mem_range.2 (by omega)), ite_eq_left R.last.2]
    intro i hi hne
    rw [mem_range] at hi
    rw [ite_eq_right]
    exact fun hc => hc ((R.link_pv hi).2 (by omega))
  rw [e1, card_filter, R.sum h, sum_add_distrib, sum_add_distrib, e2, e3, ← card_filter]
  omega

theorem exits_card (h : S.Glued) (R : S.Strip m ρ)
    (hopp : ∀ i < m, S.Link (S.nx (ρ i)) → S.lk (S.nx (ρ i)) ∉ S.band m ρ) :
    (S.exits (S.band m ρ)).card + ((range m).filter fun i => ¬ S.Link (S.nx (ρ i))).card = m := by
  have e2 : ∑ i ∈ range m, (if S.Link (ρ i) ∧ S.lk (ρ i) ∉ S.band m ρ then 1 else 0) = 0 := by
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    rw [mem_range] at hi
    rintro ⟨h1, h2⟩
    have h3 := (R.link_iff h hi).1 h1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact h2 (R.lk_succ h hi ▸ mem_band.2 ⟨j, by omega, pv_mem_tri⟩)
  have e3 : ∑ i ∈ range m,
      (if S.Link (S.pv (ρ i)) ∧ S.lk (S.pv (ρ i)) ∉ S.band m ρ then 1 else 0) = 0 := by
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    rw [mem_range] at hi
    rintro ⟨h1, h2⟩
    have h3 := (R.link_pv hi).1 h1
    exact h2 (R.lk_pv h3 ▸ mem_band.2 ⟨i + 1, h3, mem_tri_self⟩)
  have e4 : ∑ i ∈ range m,
      (if S.Link (S.nx (ρ i)) ∧ S.lk (S.nx (ρ i)) ∉ S.band m ρ then 1 else 0) =
      ((range m).filter fun i => S.Link (S.nx (ρ i))).card := by
    rw [card_filter]
    refine sum_congr rfl fun i hi => ?_
    refine if_congr ⟨fun h1 => h1.1, fun h1 => ⟨h1, hopp i (mem_range.1 hi) h1⟩⟩ rfl rfl
  rw [exits, card_filter, R.sum h, sum_add_distrib, sum_add_distrib, e2, e3, e4]
  have e5 := card_filter_add_card_filter_not (s := range m) fun i => S.Link (S.nx (ρ i))
  rw [card_range] at e5
  omega

/-- **The weight of what is left when a strip is taken out**, if no side opposite the common vertex
is glued to a triangle of the strip. The weight goes down by 1, by 1 for every wall opposite the
vertex, and by the demands in the strip. -/
theorem value (h : S.Glued) (R : S.Strip m ρ)
    (hopp : ∀ i < m, S.Link (S.nx (ρ i)) → S.lk (S.nx (ρ i)) ∉ S.band m ρ) :
    (S.res (S.A \ S.band m ρ)).val6 +
      6 * (((range m).filter fun i => ¬ S.Link (S.nx (ρ i))).card + 1) +
      6 * (∑ x ∈ S.band m ρ, S.dm x) + 12 * (∑ x ∈ S.band m ρ, S.am x) = S.val6 := by
  have h1 := h.val6_split (R.tset h)
  have h2 := val6_res (R.tset h).1
  have h3 := R.band_card h
  have h4 := R.wall_card h
  have h5 := R.exits_card h hopp
  omega

end Strip

end Reg
end VertexGuards
