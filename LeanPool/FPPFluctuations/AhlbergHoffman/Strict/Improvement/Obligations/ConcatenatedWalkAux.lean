/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.BlockStarts
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Joining finite walks with continuous local clocks

The existing positive block lengths provide occurrence indices. The clock uses
the supplied local parametrizations, including their possible flat portions.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.Strict.Improvement.ConcatenatedWalkAux

open AhlbergHoffman.Strict.Roads

variable (v : ℤ → ℤ × ℤ) (Γ : ∀ m : ℤ, grid.Walk (v m) (v (m + 1)))

theorem length_pos (θ : ℤ → ℝ → ℝ)
    (hpos : ∀ m, θ m 0 < θ m ((Γ m).length : ℝ)) (m : ℤ) : 0 < (Γ m).length := by
  by_contra h
  have he : (Γ m).length = 0 := by omega
  have hh := hpos m
  simp only [he, Nat.cast_zero, lt_self_iff_false] at hh

/-- Positive edge count of each constituent walk in the concatenation. -/
def lengths (θ : ℤ → ℝ → ℝ)
    (hpos : ∀ m, θ m 0 < θ m ((Γ m).length : ℝ)) (m : ℤ) : ℕ+ :=
  ⟨(Γ m).length, length_pos v Γ θ hpos m⟩

theorem starts_eq (l : ℤ → ℕ+) (idx : ℤ → ℤ) (h0 : idx 0 = 0)
    (hs : ∀ m, idx (m + 1) = idx m + (l m : ℤ)) : ∀ m, blockStart l m = idx m := by
  intro m
  induction m using Int.induction_on with
  | zero => exact (blockStart_zero l).trans h0.symm
  | succ m ih => rw [blockStart_add_one, hs, ih]
  | pred m ih =>
    have h1 := blockStart_add_one l (-↑m - 1)
    have h2 := hs (-↑m - 1)
    rw [sub_add_cancel] at h1 h2
    omega

variable (l : ℤ → ℕ+) (hl : ∀ m, (l m : ℕ) = (Γ m).length)

/-- The vertex at an occurrence of the two-sided concatenation. -/
def vertex (i : ℤ) : ℤ × ℤ :=
  (Γ (blockIndex l i)).getVert (i - blockStart l (blockIndex l i)).toNat

theorem vertex_start (m : ℤ) : vertex v Γ l (blockStart l m) = v m := by
  simp only [vertex, blockIndex_start, sub_self, Int.toNat_zero, SimpleGraph.Walk.getVert_zero]

include hl in
theorem vertex_on_interval (m i : ℤ)
    (hi : blockStart l m ≤ i ∧ i ≤ blockStart l (m + 1)) :
    vertex v Γ l i = (Γ m).getVert (i - blockStart l m).toNat := by
  by_cases he : i = blockStart l (m + 1)
  · rw [he, vertex_start, blockStart_add_one, add_sub_cancel_left]
    rw [show (l m : ℤ) = ((Γ m).length : ℤ) by exact_mod_cast hl m]
    rw [Int.toNat_natCast, SimpleGraph.Walk.getVert_length]
  · rw [vertex, (blockIndex_eq_iff l i m).2 ⟨hi.1, lt_of_le_of_ne hi.2 he⟩]

include hl in
theorem vertex_adj (i : ℤ) : grid.Adj (vertex v Γ l i) (vertex v Γ l (i + 1)) := by
  let m := blockIndex l i
  have h0 : blockStart l m ≤ i := blockStart_blockIndex_le l i
  have h1 : i < blockStart l (m + 1) := lt_blockStart_blockIndex_add_one l i
  rw [vertex_on_interval v Γ l hl m i ⟨h0, h1.le⟩,
    vertex_on_interval v Γ l hl m (i + 1) ⟨by omega, by omega⟩]
  have hb := blockOffset_bounds l i
  change 0 ≤ i - blockStart l m ∧ i - blockStart l m < (l m : ℤ) at hb
  have hlen : (l m : ℤ) = ((Γ m).length : ℤ) := by exact_mod_cast hl m
  have ht : (i - blockStart l m).toNat < (Γ m).length := by omega
  rw [show (i + 1 - blockStart l m).toNat = (i - blockStart l m).toNat + 1 by omega]
  exact (Γ m).adj_getVert_succ ht

variable (θ : ℤ → ℝ → ℝ)

/-- Join the local clocks on their consecutive occurrence intervals. -/
def clock (x : ℝ) : ℝ :=
  let m := blockIndex l ⌊x⌋
  θ m (x - (blockStart l m : ℝ))

theorem clock_on_interval
    (hj : ∀ m, θ m (l m : ℝ) = θ (m + 1) 0)
    (m : ℤ) (x : ℝ) (hx : (blockStart l m : ℝ) ≤ x ∧ x ≤ (blockStart l (m + 1) : ℝ)) :
    clock l θ x = θ m (x - (blockStart l m : ℝ)) := by
  by_cases he : x = (blockStart l (m + 1) : ℝ)
  · rw [he, clock, Int.floor_intCast, blockIndex_start]
    change θ (m + 1) ((blockStart l (m + 1) : ℝ) - (blockStart l (m + 1) : ℝ)) = _
    rw [sub_self, ← hj, blockStart_add_one]
    congr 1
    push_cast
    ring
  · have hf : blockStart l m ≤ ⌊x⌋ ∧ ⌊x⌋ < blockStart l (m + 1) := by
      constructor
      · exact Int.le_floor.mpr hx.1
      · exact Int.floor_lt.mpr (lt_of_le_of_ne hx.2 he)
    rw [clock, (blockIndex_eq_iff l ⌊x⌋ m).2 hf]

theorem clock_start (hj : ∀ m, θ m (l m : ℝ) = θ (m + 1) 0) (m : ℤ) :
    clock l θ (blockStart l m) = θ m 0 := by
  rw [clock_on_interval l θ hj m _ ⟨le_rfl, by exact_mod_cast (blockStart_strictMono l (by
    omega)).le⟩,
    sub_self]

theorem cell_subset (i : ℤ) (x : ℝ) (hx : (i : ℝ) ≤ x ∧ x ≤ (i : ℝ) + 1) :
    (blockStart l (blockIndex l i) : ℝ) ≤ x ∧
      x ≤ (blockStart l (blockIndex l i + 1) : ℝ) := by
  have h0 := blockStart_blockIndex_le l i
  have h1 := lt_blockStart_blockIndex_add_one l i
  constructor
  · exact (by exact_mod_cast h0 : (blockStart l (blockIndex l i) : ℝ) ≤ i).trans hx.1
  · have hh : i + 1 ≤ blockStart l (blockIndex l i + 1) := by omega
    have hh' : (i : ℝ) + 1 ≤ blockStart l (blockIndex l i + 1) := by exact_mod_cast hh
    exact hx.2.trans hh'

theorem clock_continuous
    (hc : ∀ m, ContinuousOn (θ m) (Icc (0 : ℝ) (l m : ℝ)))
    (hj : ∀ m, θ m (l m : ℝ) = θ (m + 1) 0) : Continuous (clock l θ) := by
  have hcell (i : ℤ) : ContinuousOn (clock l θ) (Icc (i : ℝ) ((i : ℝ) + 1)) := by
    let m := blockIndex l i
    have hb (x : ℝ) (hx : x ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
        x - (blockStart l m : ℝ) ∈ Icc (0 : ℝ) (l m : ℝ) := by
      have hh := cell_subset l i x hx
      change (blockStart l m : ℝ) ≤ x ∧ x ≤ (blockStart l (m + 1) : ℝ) at hh
      rw [blockStart_add_one] at hh
      push_cast at hh
      constructor <;> linarith only [hh.1, hh.2]
    apply ((hc m).comp (continuous_id.sub continuous_const).continuousOn hb).congr
    intro x hx
    exact clock_on_interval l θ hj m x (cell_subset l i x hx)
  apply continuous_iff_continuousAt.2
  intro x
  let i : ℤ := ⌊x⌋
  have hl : (i : ℝ) - 1 < x := by have hh := Int.floor_le x; dsimp only [i]; linarith only [hh]
  have hr : x < (i : ℝ) + 1 := Int.lt_floor_add_one x
  have hleft : ContinuousOn (clock l θ) (Icc ((i : ℝ) - 1) i) := by
    simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using hcell (i - 1)
  have hboth := hleft.union_of_isClosed (hcell i) isClosed_Icc isClosed_Icc
  have he : Icc ((i : ℝ) - 1) i ∪ Icc (i : ℝ) ((i : ℝ) + 1) =
      Icc ((i : ℝ) - 1) ((i : ℝ) + 1) := by
    ext u
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith only [h1, h2]
    · rintro ⟨h1, h2⟩
      by_cases hu : u ≤ (i : ℝ)
      · exact Or.inl ⟨h1, hu⟩
      · exact Or.inr ⟨le_of_not_ge hu, h2⟩
  rw [he] at hboth
  exact hboth.continuousAt (Icc_mem_nhds hl hr)

theorem blockIndex_mono : Monotone (blockIndex l) := by
  intro i j hij
  have hi := blockStart_blockIndex_le l i
  have hj := lt_blockStart_blockIndex_add_one l j
  have hh : blockStart l (blockIndex l i) < blockStart l (blockIndex l j + 1) :=
    hi.trans_lt (hij.trans_lt hj)
  have := (blockStart_strictMono l).lt_iff_lt.mp hh
  omega

theorem clock_bounds
    (hm : ∀ m, MonotoneOn (θ m) (Icc (0 : ℝ) (l m : ℝ)))
    (hj : ∀ m, θ m (l m : ℝ) = θ (m + 1) 0) (x : ℝ) :
    θ (blockIndex l ⌊x⌋) 0 ≤ clock l θ x ∧
      clock l θ x ≤ θ (blockIndex l ⌊x⌋ + 1) 0 := by
  let m := blockIndex l ⌊x⌋
  have hh := cell_subset l ⌊x⌋ x ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  change (blockStart l m : ℝ) ≤ x ∧ x ≤ (blockStart l (m + 1) : ℝ) at hh
  have hb : x - (blockStart l m : ℝ) ∈ Icc (0 : ℝ) (l m : ℝ) := by
    rw [blockStart_add_one] at hh
    push_cast at hh
    constructor <;> linarith only [hh.1, hh.2]
  have hp : (0 : ℝ) ≤ l m := by positivity
  constructor
  · exact hm m ⟨le_rfl, hp⟩ hb hb.1
  · rw [← hj m]
    exact hm m hb ⟨hp, le_rfl⟩ hb.2

theorem clock_monotone
    (hm : ∀ m, MonotoneOn (θ m) (Icc (0 : ℝ) (l m : ℝ)))
    (hj : ∀ m, θ m (l m : ℝ) = θ (m + 1) 0)
    (hp : ∀ m, θ m 0 < θ m (l m : ℝ)) : Monotone (clock l θ) := by
  have hs : StrictMono (fun m => θ m 0) := by
    apply strictMono_int_of_lt_succ
    intro m
    rw [← hj m]
    exact hp m
  intro x y hxy
  have hi := blockIndex_mono l (Int.floor_mono hxy)
  by_cases he : blockIndex l ⌊x⌋ = blockIndex l ⌊y⌋
  · let m := blockIndex l ⌊y⌋
    have hx := cell_subset l ⌊x⌋ x ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
    rw [he] at hx
    have hy := cell_subset l ⌊y⌋ y ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
    change (blockStart l m : ℝ) ≤ x ∧ x ≤ (blockStart l (m + 1) : ℝ) at hx
    change (blockStart l m : ℝ) ≤ y ∧ y ≤ (blockStart l (m + 1) : ℝ) at hy
    rw [clock_on_interval l θ hj m x hx, clock_on_interval l θ hj m y hy]
    have hb (z : ℝ) (hz : (blockStart l m : ℝ) ≤ z ∧ z ≤ (blockStart l (m + 1) : ℝ)) :
        z - (blockStart l m : ℝ) ∈ Icc (0 : ℝ) (l m : ℝ) := by
      rw [blockStart_add_one] at hz
      push_cast at hz
      constructor <;> linarith only [hz.1, hz.2]
    exact hm m (hb x hx) (hb y hy) (sub_le_sub_right hxy _)
  · exact (clock_bounds l θ hm hj x).2.trans
      ((hs.monotone (show blockIndex l ⌊x⌋ + 1 ≤ blockIndex l ⌊y⌋ by omega)).trans
        (clock_bounds l θ hm hj y).1)

/-- Shift a proper monotone clock to its first nonnegative integer occurrence. -/
theorem normalize (w : ℤ → ℤ × ℤ) (F : C(ℝ, ℝ))
    (hw : ∀ i, grid.Adj (w i) (w (i + 1))) (hm : Monotone F)
    (hlo : ∀ b : ℝ, ∃ i : ℤ, F i < b) (hhi : ∀ b : ℝ, ∃ i : ℤ, b < F i) :
    ∃ (p : ParametrizedWalk) (k : ℤ),
      (∀ i : ℤ, p.val.1 (i + k) = w i) ∧
      ∀ x : ℝ, p.val.2 (x + (k : ℝ)) = F x := by
  let S : Set ℤ := {i | 0 ≤ F i}
  have hn : S.Nonempty := by
    obtain ⟨i, hi⟩ := hhi 0
    exact ⟨i, hi.le⟩
  have hb : BddBelow S := by
    obtain ⟨j, hj⟩ := hlo 0
    refine ⟨j, fun i hi => ?_⟩
    by_contra hh
    have hij : (i : ℝ) ≤ j := by exact_mod_cast (le_of_not_ge hh)
    have hle := hm hij
    exact (not_le_of_gt hj) (hi.trans hle)
  let n : ℤ := sInf S
  have hn0 : 0 ≤ F (n : ℝ) := Int.csInf_mem hn hb
  have hn1 : F ((n - 1 : ℤ) : ℝ) < 0 := by
    by_contra hh
    have hmem : n - 1 ∈ S := le_of_not_gt hh
    have hh' : n ≤ n - 1 := csInf_le hb hmem
    omega
  let G : C(ℝ, ℝ) := ⟨fun x => F (x + (n : ℝ)), F.continuous.comp (continuous_id.add
    continuous_const)⟩
  have hg : Monotone G := by
    intro x y hxy
    change F (x + (n : ℝ)) ≤ F (y + (n : ℝ))
    exact hm (add_le_add hxy le_rfl)
  have hglo (b : ℝ) : ∃ i : ℤ, G i < b := by
    obtain ⟨j, hj⟩ := hlo b
    refine ⟨j - n, ?_⟩
    simpa only [G, ContinuousMap.coe_mk, Int.cast_sub, sub_add_cancel] using hj
  have hghi (b : ℝ) : ∃ i : ℤ, b < G i := by
    obtain ⟨j, hj⟩ := hhi b
    refine ⟨j - n, ?_⟩
    simpa only [G, ContinuousMap.coe_mk, Int.cast_sub, sub_add_cancel] using hj
  have hbot : Tendsto G atBot atBot := hg.tendsto_atBot_atBot fun b => by
    obtain ⟨i, hi⟩ := hglo b
    exact ⟨i, hi.le⟩
  have htop : Tendsto G atTop atTop := hg.tendsto_atTop_atTop fun b => by
    obtain ⟨i, hi⟩ := hghi b
    exact ⟨i, hi.le⟩
  have hfin (a b : ℝ) : {i : ℤ | G i ≤ b ∧ a ≤ G (i + 1)}.Finite := by
    obtain ⟨j, hj⟩ := hglo a
    obtain ⟨k, hk⟩ := hghi b
    apply (Set.finite_Icc (j - 1) k).subset
    intro i hi
    have hlow : j ≤ i + 1 := by
      by_contra hh
      have hij : ((i + 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast (le_of_not_ge hh)
      have hh' := hg hij
      have hi' : a ≤ G ((i + 1 : ℤ) : ℝ) := by
        simpa only [Int.cast_add, Int.cast_one] using hi.2
      exact (not_le_of_gt hj) (hi'.trans hh')
    have hupp : i ≤ k := by
      by_contra hh
      have hki : (k : ℝ) ≤ i := by exact_mod_cast (le_of_not_ge hh)
      exact (not_le_of_gt hk) ((hg hki).trans hi.1)
    exact ⟨by omega, hupp⟩
  let p : ParametrizedWalk := ⟨(fun i => w (i + n), G),
    fun i => by
      change grid.Adj (w (i + n)) (w (i + 1 + n))
      rw [show i + 1 + n = i + n + 1 by omega]
      exact hw (i + n),
    hg, hbot, htop, hfin, by
      change F (-1 + (n : ℝ)) < 0 ∧ 0 ≤ F (0 + (n : ℝ))
      constructor
      · have he : (-1 : ℝ) + n = ((n - 1 : ℤ) : ℝ) := by push_cast; ring
        rw [he]
        exact hn1
      · simpa only [zero_add] using hn0⟩
  refine ⟨p, -n, ?_, ?_⟩
  · intro i
    change w (i + -n + n) = w i
    rw [neg_add_cancel_right]
  · intro x
    change F (x + ((-n : ℤ) : ℝ) + (n : ℝ)) = F x
    rw [Int.cast_neg, neg_add_cancel_right]

end AhlbergHoffman.Strict.Improvement.ConcatenatedWalkAux
