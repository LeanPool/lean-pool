/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicZeroAnchorPacking
public import LeanPool.NoisyCubicShell.U1.CubicTripleCount

/-! # Cubic Global Catalog -/

@[expose] public section
namespace U1.Chi.Descent
open Finset
noncomputable section

/-- Every genuine shell coordinate fits a signed dyadic box of depth logarithmic
in R. The constant extra level is for the upper end of a non-dyadic interval. -/
theorem shell_in_box {R : ℕ} {x : Site} (h : x ∈ sites R) : inBox (Nat.log 2 R + 1) x :=
  by
  have hmem := (mem_filter.mp h).1
  simp only [Finset.mem_product, Finset.mem_Icc] at hmem
  have hpow : (R : ℤ) < (2 : ℤ) ^ (Nat.log 2 R + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  dsimp [inBox]
  omega

/-- A fixed global displacement catalog for all the minimal blocks of a k-site
tuple: the weights are now identically one and the indices are physical sites,
without ties. Its size is polynomial in log R at every fixed k. -/
theorem shell_global_catalog (k : ℕ) :
    ∃ C d : ℕ,∀ R, ∃ D : Finset Site, D.card ≤ C*(Nat.log 2 R+3)^d ∧
      ∀ p : Fin k → Site, (∀ i,p i∈sites R) → Function.Injective p →
      (∑ i,siteM (p i)) = 0 → ∃ A : Finset (Fin k), 3*A.card ≤ k ∧
        ∀ i, ∃ a∈A,p i-p a∈D := by
  classical
  obtain ⟨C,d,uniform⟩ := native_order_cover_up_to k
  refine ⟨(2^k*k^2)*C,d,?_⟩
  intro R
  let B := C*(Nat.log 2 R+3)^d
  let n := Nat.log 2 R+1
  let IX := (Finset (Fin k)) × Fin k × Fin k
  have get (x:IX) := smaller_row_menu (I := Fin k) (k+1) n B
    (fun m hm => uniform m (by omega) (n+1)) (fun _ => 1) x.1 x.2.1 x.2.2
  choose E hE cov using get
  let D := (univ:Finset IX).biUnion E
  refine ⟨D,?_,?_⟩
  · calc
      D.card ≤ ∑ i : IX, (E i).card := card_biUnion_le
      _ ≤ ∑ _ : IX, B := sum_le_sum (fun i _ => hE i)
      _ = _ := by simp [IX,B,pow_two,mul_assoc]
  · intro p hp hinj hz
    have bank (u : Finset (Fin k)) (hu : u ⊆ univ) (hm : MinimalBlock (fun z => siteM (p z)) u)
        (i : Fin k) (hi : i ∈ u) (j : Fin k) (hj : j ∈ u) : p j-p i ∈ D := by
      have card := card_le_card hu
      have sz := native_minimal_three p hinj hm
      have rel : MinimalBlock (fun z => (1:RF)*siteM (p z)) u := by simpa using hm
      refine mem_biUnion.mpr
        ⟨(u, i, j), mem_univ _, cov _ p (fun z => shell_in_box (hp z)) ?_
          (show 2 ≤ u.card by omega) hi hj rel⟩
      simpa using Nat.lt_succ_of_le card
    obtain ⟨A,_,bound,wh⟩ := pack_shell_anchors p hinj univ D bank hz
    exact ⟨A,by simpa using bound,fun i=>wh i (mem_univ _)⟩
end
end U1.Chi.Descent
