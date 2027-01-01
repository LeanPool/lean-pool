/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtF

/-!
# The disks of the frame: proof of `DiskGoal`

`FrameS.level`: a component `Y` of `(F 0 ∘ ⋯ ∘ F (n-1))⁻¹(W i)` is a topological disk, and a fibre
has at most `2 ^ k` points in it, where `k` is the number of `j < n` with `j + 1 = i` in `ZMod p`.
Reason: the degree doubles at the level `j + 1` only if the critical point `x j` is in the image
of `Y` there; but `x j` goes to the island `j + 1` of the base, and the disks `W` are disjoint.
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real Finset

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

namespace FrameS
variable {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} (R : FrameS F x K n)

lemma nbds : Nbds (K 0) R.W where
  cell i := (cell_Sq _ R.δ_pos).preimage R.Ψ
  sub := R.sub
  disj i j hij := disjoint_left.2 fun z hz hz' => by
    have h1 := R.sep i j hij
    have h2 : |(R.Ψ z).re - (R.a i).re| < R.δ := hz.1
    have h3 : |(R.Ψ z).re - (R.a j).re| < R.δ := hz'.1
    have h4 := abs_sub_le (R.a i).re (R.Ψ z).re (R.a j).re
    rw [abs_sub_comm (R.a i).re (R.Ψ z).re] at h4; linarith

lemma pre_succ (k : ℕ) (A : Set ℂ) : ft F 0 (k + 1) ⁻¹' A = F k ⁻¹' (ft F 0 k ⁻¹' A) := by
  ext z; simp only [mem_preimage, ft_succ, zero_add]

include R in
/-- the critical point `x k` goes to the island `k + 1` of the base -/
lemma crit_ft (k : ℕ) : ft F 0 (k + 1) (x k) ∈ K 0 ((k : ZMod p) + 1) := by
  have := CycS.maps_ft R.cyc (k + 1) (R.cyc.crit k)
  rwa [zero_add, Nat.cast_succ] at this

theorem level (i : ZMod p) : ∀ (n : ℕ) (z : ℂ), ft F 0 n z ∈ R.W i → Cell (connectedComponentIn
    (ft F 0 n ⁻¹' R.W i) z) ∧
    ∀ w, (connectedComponentIn (ft F 0 n ⁻¹' R.W i) z ∩ ft F 0 n ⁻¹' {w}).Finite ∧
      (connectedComponentIn (ft F 0 n ⁻¹' R.W i) z ∩ ft F 0 n ⁻¹' {w}).ncard ≤ 2 ^ #{k ∈
          Finset.range n | ((k : ℕ) + 1 : ZMod p) = i} := by
  classical
  intro n
  induction n with
  | zero =>
    intro z hz
    have h1 : connectedComponentIn (ft F 0 0 ⁻¹' R.W i) z = R.W i := (R.nbds.cell
        i).conn.isPreconnected.connectedComponentIn hz
    rw [h1]
    refine ⟨R.nbds.cell i, fun w => ?_⟩
    have h2 : R.W i ∩ ft F 0 0 ⁻¹' {w} ⊆ {w} := inter_subset_right
    exact ⟨(finite_singleton w).subset h2, (ncard_le_ncard h2 (finite_singleton w)).trans (by simp)⟩
  | succ n ih =>
    intro z hz
    have hz' : ft F 0 n (F n z) ∈ R.W i := by rwa [ft_succ, zero_add] at hz
    obtain ⟨h1, h2⟩ := ih (F n z) hz'
    rw [pre_succ, cc_pre (R.dbl n).cont hz']
    set D := connectedComponentIn (ft F 0 n ⁻¹' R.W i) (F n z)
    obtain ⟨h3, h4⟩ := (R.dbl n).step h1 (mem_connectedComponentIn hz')
    refine ⟨h3, fun w => ?_⟩
    obtain ⟨f1, f2⟩ := h2 w
    rw [pre_succ, Finset.range_add_one, Finset.filter_insert]
    rcases h4 with ⟨-, -, s, hs, hs1, hs2⟩ | ⟨hx, hv, h5⟩
    · have h6 : connectedComponentIn (F n ⁻¹' D) z ∩ F n ⁻¹' (ft F 0 n ⁻¹' {w}) ⊆ s '' (D ∩ ft F 0
        n ⁻¹' {w}) := by
        rw [← hs2]
        rintro _ ⟨⟨u, hu, rfl⟩, hy⟩
        rw [mem_preimage, hs1 u hu] at hy; exact ⟨u, ⟨hu, hy⟩, rfl⟩
      refine ⟨(f1.image s).subset h6, ((ncard_le_ncard h6 (f1.image s)).trans (ncard_image_le
          f1)).trans (f2.trans (Nat.pow_le_pow_right two_pos ?_))⟩
      split_ifs
      · exact Finset.card_le_card (Finset.subset_insert _ _)
      · exact le_rfl
    · have h6 : ((n : ℕ) + 1 : ZMod p) = i := by
        by_contra hne
        have h7 : ft F 0 (n + 1) (x n) ∈ R.W i := by
          rw [ft_succ, zero_add]; exact connectedComponentIn_subset (ft F 0 n ⁻¹' R.W i) (F n z) hv
        exact disjoint_left.1 (R.nbds.disj _ _ hne) (R.sub _ (R.crit_ft n)) h7
      rw [h5, ← preimage_inter, ite_eq_left h6, Finset.card_insert_of_notMem (by simp), pow_succ']
      by_cases hc : F n (x n) ∈ D ∩ ft F 0 n ⁻¹' {w}
      · -- the fibre over the critical value has fewer points
        have h8 : F n ⁻¹' (D ∩ ft F 0 n ⁻¹' {w}) = {x n} ∪ F n ⁻¹' ((D ∩ ft F 0 n ⁻¹' {w})
            \ {F n (x n)}) := by
          ext u; constructor
          · intro hu
            by_cases h : F n u = F n (x n)
            · exact .inl ((R.dbl n).single u h)
            · exact .inr ⟨hu, h⟩
          · rintro (rfl | hu)
            exacts [hc, hu.1]
        obtain ⟨g1, g2⟩ := (R.dbl n).card_pre (f1.sdiff (t := {F n (x n)})) fun h => h.2 rfl
        have h9 := ncard_sdiff_singleton_add_one hc f1
        rw [h8]
        refine ⟨(finite_singleton _).union g1, (ncard_union_le _ _).trans ?_⟩
        rw [ncard_singleton, g2]; omega
      · obtain ⟨g1, g2⟩ := (R.dbl n).card_pre f1 hc
        exact ⟨g1, by rw [g2]; omega⟩

lemma Disk.cell (Y : R.Disk) : Cell Y.val.2 := by
  obtain ⟨z, hz, h⟩ := Y.property
  rw [← h]
  exact (R.level _ n z hz).1

lemma Disk.fib (Y : R.Disk) (w : ℂ) : (Y.val.2 ∩ ft F 0 n ⁻¹' {w}).Finite ∧ (Y.val.2 ∩ ft F 0 n ⁻¹'
    {w}).ncard ≤ 2 ^ #{k ∈ Finset.range n | ((k : ℕ) + 1 : ZMod p) = Y.val.1} := by
  obtain ⟨z, hz, h⟩ := Y.property
  rw [← h]
  exact (R.level _ n z hz).2 w

lemma fib_le_deg (Y : R.Disk) (w : ℂ) : (Y.val.2 ∩ ft F 0 n ⁻¹' { w }).ncard ≤ R.deg Y :=
  le_ciSup (f := fun w => (Y.val.2 ∩ ft F 0 n ⁻¹' { w }).ncard)
    ⟨_, by rintro _ ⟨w, rfl⟩; exact (Y.fib R w).2⟩ w

/-- **`DiskGoal` holds.** -/
theorem diskGoal [NeZero p] : R.DiskGoal := by
  rintro T rfl Y
  refine ⟨Y.cell R, ciSup_le fun w => ((Y.fib R w).2).trans ?_⟩
  rw [card_critical]

end FrameS
end MLC.Ct
