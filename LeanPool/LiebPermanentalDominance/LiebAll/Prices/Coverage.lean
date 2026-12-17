/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperWidths
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.WidthTable
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Tiers

/-! # Covering the orders excluded by the width tests

The geometry of the intervals is checked separately from their prices.
Below 961 we use the actual width tables. Above that cutoff the desired
ratio is constant on each interval, so we test just the largest order
compatible with the enclosing rectangle.
-/

public section
namespace LiebAll.PricesData
open LiebAll.Rank

/-- The part of a payment entry that describes which shapes and orders it covers. -/
structure Region where
  /-- The width covered by this region. -/
  q : ℕ
  /-- The maximum height index covered by the region. -/
  R : ℕ
  /-- The upper allowance on order minus width. -/
  area : ℕ
  /-- The upper allowance on order minus width and the square contribution. -/
  E : ℕ
  deriving DecidableEq

/-- The lists of certified regions indexed by candidate width. -/
abbrev Schedule := List (List Region)

/-- Tests the width, height and area conditions for using this region. -/
@[expose] def Region.pays (b : Region) (n r q : ℕ) := decide
  (b.q = q ∧ r ≤ b.R ∧ n ≤ q+b.area ∧ n ≤ q+r*(r+1)+b.E)

/-- Whether any entry at the specified width covers the order and height index. -/
@[expose] def covers (s : Schedule) (n r q : ℕ) :=
  (s[q]?.getD []).any fun b => b.pays n r q

/-- The relevant desired width bound in the small and medium finite-order ranges. -/
@[expose] def lowerWidth (n r : ℕ) :=
  if n ≤ 528 then widthBound n (r+1) else upperWidth n (r+1)

/-- Checks that all width violations satisfying the shape limits are covered at one finite order. -/
@[expose] def firstCheck (s : Schedule) (n r : ℕ) :=
  let w := lowerWidth n r
  (List.range (min (n-r*(r+1)) (1019*r/250) - w)).all fun j =>
    let q := w+1+j
    decide (q < r+1 ∨ (r+1)*q < n ∨ 1019*r ≤ 250*q) || covers s n r q

/-- Checks the finite orders for which the specified height index is feasible. -/
@[expose] def early (s : Schedule) (r : ℕ) :=
  (List.range (961-(r+1)^2)).all fun i => firstCheck s ((r+1)^2+i) r

/-- Checks coverage for the highest relevant order in a tier when the width limit is violated. -/
@[expose] def lastCheck (s : Schedule) (r q m c : ℕ) :=
  let n := min m ((r+1)*q)
  decide (1000*q ≤ c*(r+1) ∨ n < q+r*(r+1) ∨ 1019*r ≤ 250*q) || covers s n r q

/-- Checks coverage for all relevant widths across the infinite comparison tiers that need
payments. -/
@[expose] def late (s : Schedule) (r : ℕ) :=
  (List.range (1019*r/250+1)).all fun q =>
    lastCheck s r q 1295 2500 && lastCheck s r q 2400 2680 && lastCheck s r q 6399 3080

variable {s : Schedule} {n r q : ℕ}

theorem early_sound (he : early s r = true) (hl : (r + 1) ^ 2 ≤ n) (hu : n ≤ 960)
    (hq : r + 1 ≤ q) (ha : q + r * (r + 1) ≤ n) (hb : n ≤ (r + 1) * q)
    (hs : 250 * q < 1019 * r) (hw : lowerWidth n r < q) : covers s n r q = true := by
  have hi := List.all_eq_true.mp he (n-(r+1)^2) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hl] at hi
  have hj := List.all_eq_true.mp hi (q-(lowerWidth n r+1)) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hw,Bool.or_eq_true,decide_eq_true_eq] at hj
  exact hj.resolve_left (by omega)

theorem last_sound {m c : ℕ} (he : lastCheck s r q m c = true) (hm : n ≤ m)
    (ha : q + r * (r + 1) ≤ n) (hb : n ≤ (r + 1) * q)
    (hs : 250 * q < 1019 * r) (hw : c * (r + 1) < 1000 * q) : covers s n r q = true := by
  simp only [lastCheck,Bool.or_eq_true,decide_eq_true_eq] at he
  have hn := le_min hm hb
  have ho := he.resolve_left (by omega)
  simp only [covers,List.any_eq_true,Region.pays,decide_eq_true_eq] at ho ⊢
  obtain ⟨b,hm,hq,hR,h₁,h₂⟩ := ho
  exact ⟨b,hm,hq,hR,hn.trans h₁,hn.trans h₂⟩

theorem late_sound (he : late s r = true) (ha : q + r * (r + 1) ≤ n) (hb : n ≤ (r + 1) * q)
    (hs : 250 * q < 1019 * r) (hw : Cycles.Mesh.widthFactor n * (r + 1) < 1000 * q) :
    covers s n r q = true := by
  have hi := List.all_eq_true.mp he q (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hi
  unfold Cycles.Mesh.widthFactor at hw
  split_ifs at hw with h₁ h₂ h₃
  · exact last_sound hi.1.1 h₁ ha hb hs hw
  · exact last_sound hi.1.2 h₂ ha hb hs hw
  · exact last_sound hi.2 h₃ ha hb hs hw
  · omega

end LiebAll.PricesData
