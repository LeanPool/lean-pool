/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Compare.Defs
import LeanPool.FPPFluctuations.Lattice.ScLargeLower.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
import Mathlib.Tactic.Linarith

/-! A finite band cover and the portion of a walk crossing one band. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- Bands at multiples of their width cover the prescribed columns, with both faces
strictly between the quarter columns. -/
theorem separate_band_cover {a i : ℤ} {n M s : ℕ} {j₁ j₂ : ℝ} (hn : 0 < (n : ℝ))
    (hM : 0 < (M : ℝ)) (hs : 0 < s) (hlo : (n : ℝ) / (2 * M) ≤ s)
    (hhi : (s : ℝ) ≤ n / M) (hj₁ : 1 / 4 + 1 / M < j₁) (hj₂ : j₂ < 3 / 4 - 1 / M)
    (hi₁ : j₁ * n ≤ ((i - a : ℤ) : ℝ)) (hi₂ : ((i - a : ℤ) : ℝ) ≤ j₂ * n) :
    ∃ k : Fin (2 * M), let b : ℤ := a + (k.val * s : ℕ)
      b ≤ i ∧ i ≤ b + s ∧ (a : ℝ) + n / 4 < b ∧ ((b + (s : ℤ) : ℤ) : ℝ) < a + 3 * n / 4 := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hmargin₁ := mul_lt_mul_of_pos_right hj₁ hn
  have hmargin₂ := mul_lt_mul_of_pos_right hj₂ hn
  rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul] at hmargin₁
  rw [sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul] at hmargin₂
  have hi : 0 ≤ i - a := by
    exact_mod_cast (show 0 ≤ ((i - a : ℤ) : ℝ) by linarith only [hi₁, hmargin₁, hsR, hhi, hn])
  let k := (i - a).toNat / s
  have hk₁ : k * s ≤ (i - a).toNat := Nat.div_mul_le_self _ _
  have hk₂ : (i - a).toNat < (k + 1) * s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self k)
  have hlo' := (div_le_iff₀ (show 0 < 2 * (M : ℝ) by positivity)).mp hlo
  have hk : k < 2 * M := by
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    have hc : (((i - a).toNat : ℕ) : ℝ) = ((i - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hi
    have hlt : (((i - a).toNat : ℕ) : ℝ) < ((2 * M * s : ℕ) : ℝ) := by
      simp only [hc, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hi₂, hmargin₂, hlo', hhi, hsR, hn]
    exact_mod_cast hlt
  have hc : ((i - a).toNat : ℤ) = i - a := Int.toNat_of_nonneg hi
  have hleft : a + (k * s : ℕ) ≤ i := by
    have hle : ((k * s : ℕ) : ℤ) ≤ ((i - a).toNat : ℤ) := by exact_mod_cast hk₁
    omega
  have hright : i ≤ a + (k * s : ℕ) + (s : ℤ) := by
    rw [add_mul, one_mul] at hk₂
    have hlt : ((i - a).toNat : ℤ) < ((k * s + s : ℕ) : ℤ) := by exact_mod_cast hk₂
    omega
  refine ⟨⟨k, hk⟩, hleft, hright, ?_, ?_⟩
  · have hh : (i : ℝ) ≤ ((a + (k * s : ℕ) : ℤ) : ℝ) + s := by exact_mod_cast hright
    rw [Int.cast_sub] at hi₁
    linarith only [hh, hi₁, hmargin₁, hhi]
  · have hh : ((a + (k * s : ℕ) : ℤ) : ℝ) ≤ i := by exact_mod_cast hleft
    rw [Int.cast_sub] at hi₂
    push_cast
    push_cast at hh
    linarith only [hh, hi₂, hmargin₂, hhi]

/-- Every box strictly between the quarter columns uses middle-half edges. -/
theorem separate_bandBox_subset_midHalf {a b : ℤ} {n s : ℕ} {t h w : ℝ}
    (hb : (a : ℝ) + n / 4 < b) (hbs : ((b + (s : ℤ) : ℤ) : ℝ) < a + 3 * n / 4) :
    bandBox t h b s w ⊆ midHalfEdges a n := by
  have h₁ : 4 * (b - a) > (n : ℤ) := by
    exact_mod_cast (show 4 * ((b : ℝ) - a) > n by linarith only [hb])
  have h₂ : 4 * (b + (s : ℤ) - a) < 3 * (n : ℤ) := by
    exact_mod_cast (show 4 * ((b : ℝ) + s - a) < 3 * n by
      push_cast at hbs
      linarith only [hbs])
  have hl : a + (((n + 3) / 4 : ℕ) : ℤ) ≤ b := by omega
  have hr : b + (s : ℤ) ≤ a + ((3 * n / 4 : ℕ) : ℤ) := by omega
  intro e he
  refine ⟨fun x hx => ⟨hl.trans (he.1.1 x hx).1, (he.1.1 x hx).2.trans hr⟩, ?_⟩
  rintro ⟨c, hc, hface⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 (Vertex 1)) :=
    Sym2.inductionOn e.val fun x y => ⟨x, Sym2.mem_mk_left x y⟩
  have hxb := he.1.1 x hx
  have hxc := hface x hx
  apply he.1.2
  refine ⟨c, ?_, hface⟩
  rcases Set.mem_insert_iff.mp hc with hc | hc
  · left
    omega
  · right
    have hh := Set.mem_singleton_iff.mp hc
    exact Set.mem_singleton_iff.mpr (by omega : c = b + (s : ℤ))

/-- The subwalk from the last visit to the left column before the first visit to the
right column has only interior vertices between those visits. -/
theorem separate_crossing_piece {x y : Vertex 1} (π : (latticeGraph 1).Walk x y)
    {b : ℤ} {s : ℕ} (hs : 0 < s) (hx : x.1 ≤ b) (hy : b + (s : ℤ) ≤ y.1) :
    ∃ (u v : Vertex 1) (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
      (r : (latticeGraph 1).Walk v y), π = p.append (q.append r) ∧ u.1 = b ∧ v.1 = b + s ∧
      ∀ z ∈ q.support, (b < z.1 ∧ z.1 < b + s) ∨ z = u ∨ z = v := by
  classical
  let c : ℤ := b + s
  let col (i : ℕ) := (π.getVert i).1
  have hc₀ : col 0 ≤ b := by simpa [col] using hx
  have hcN : c ≤ col π.length := by simpa [col] using hy
  have hstep (i : ℕ) (hi : i < π.length) : |col (i + 1) - col i| ≤ 1 := by
    rcases Infra.FPP.latticeGraph_adj_iff_sub.mp (π.adj_getVert_succ hi) with
      h | h | ⟨d, h | h⟩
    all_goals
      have hh := congrArg Prod.fst h
      simp [col, show col (i + 1) - col i = _ from hh]
  have hhit : ∃ j, c ≤ col j := ⟨π.length, hcN⟩
  let j := Nat.find hhit
  have hj : c ≤ col j := Nat.find_spec hhit
  have hjN : j ≤ π.length := Nat.find_min' hhit hcN
  have hj₀ : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega] at hj
    dsimp [c] at hj
    omega
  have hjmin (k : ℕ) (hk : k < j) : col k < c := lt_of_not_ge (Nat.find_min hhit hk)
  have hjb : col j = c := by
    have hst := abs_le.mp (hstep (j - 1) (by omega))
    rw [show j - 1 + 1 = j by omega] at hst
    have hp := hjmin (j - 1) (by omega)
    omega
  have hret : ∃ k, col (j - k) ≤ b := ⟨j, by rwa [Nat.sub_self]⟩
  let k := Nat.find hret
  let i := j - k
  have hi : col i ≤ b := Nat.find_spec hret
  have hkj : k ≤ j := Nat.find_min' hret (by rwa [Nat.sub_self])
  have hij : i < j := by
    by_contra! h
    rw [show i = j by dsimp [i]; omega, hjb] at hi
    dsimp [c] at hi
    omega
  have hafter (l : ℕ) (hil : i < l) (hlj : l ≤ j) : b < col l := by
    have hmin := Nat.find_min hret (m := j - l) (show j - l < k by dsimp [i] at hil; omega)
    rwa [show j - (j - l) = l by omega, not_le] at hmin
  have hia : col i = b := by
    have hst := abs_le.mp (hstep i (by omega))
    have hsucc := hafter (i + 1) (by omega) (by omega)
    omega
  let q := scLargeLowerSegment π hij.le
  have hjoin : q.append (π.drop j) = π.drop i := by
    apply Walk.ext_support
    have he := congrArg Walk.support ((π.drop i).append_take_drop_eq (j - i))
    rw [Walk.support_append, Walk.drop_drop] at he
    have heq : i + (j - i) = j := Nat.add_sub_of_le hij.le
    have hh := congrArg (fun n => (π.drop n).support) heq
    simpa only [q, scLargeLowerSegment, Walk.support_append, Walk.support_copy, hh] using he
  refine ⟨π.getVert i, π.getVert j, π.take i, q, π.drop j, ?_, hia, hjb, ?_⟩
  · rw [hjoin, Walk.append_take_drop_eq]
  · intro z hz
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hz
    have hqLen : q.length = j - i := by
      simp [q, scLargeLowerSegment, Nat.min_eq_left (by omega : j - i ≤ π.length - i)]
    have hl' : l ≤ q.length := by simpa only [Walk.length_support, Nat.lt_succ_iff] using hl
    rw [← Walk.getVert_eq_support_getElem _ hl']
    have hv : q.getVert l = π.getVert (i + l) := by
      simp [q, scLargeLowerSegment, Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert,
        min_eq_right (by omega : l ≤ j - i)]
    rw [hv]
    by_cases h₀ : l = 0
    · exact Or.inr (Or.inl (by simp [h₀]))
    by_cases h₁ : i + l = j
    · exact Or.inr (Or.inr (by rw [h₁]))
    exact Or.inl ⟨hafter _ (by omega) (by omega), hjmin _ (by omega)⟩

end FPPCurvature
