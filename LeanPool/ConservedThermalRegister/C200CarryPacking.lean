/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.CarryEncoding
public import LeanPool.ConservedThermalRegister.U3.ReportCoordinates
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Carry-uniform finite inner code certificates on the native report coordinates. -/

@[expose] public section

namespace C200.Coding
open U3 Finset
variable {d k : ℕ}
/-- A block of `k + 1` group-valued reports. Its first entry supplies the absolute coordinate. -/
abbrev Bundle (d k : ℕ) := Fin (k + 1) → G d

/-- Equal translation on all K reported coordinates, induced by a write address. -/
def diagonal (a : G d) : Bundle d k := fun _ => a

/-- Side information in the joint report vector. It is invariant under a diagonal write. -/
def differences (v : Bundle d k) : Side d k := fun i => v i.succ - v 0

/-- The exact shift addresses whose acceptance windows a raw noise vector may hit,
for a finite list of allowed vector shifts. -/
def hits (A : Side d k → Finset (G d)) (H : Finset (Bundle d k)) (v : Bundle d k) :
    Finset (G d) :=
  H.biUnion fun h => (A (differences (v - h))).image fun z => (v - h) 0 - z

/-- Membership in a translated list of joint noise fibers is exactly the simple
finite test on the side differences and the first absolute coordinate. -/
theorem mem_hits {A : Side d k → Finset (G d)} {H : Finset (Bundle d k)}
    {v : Bundle d k} {x : G d} :
    x ∈ hits A H v ↔ ∃ h ∈ H, v 0 - h 0 - x ∈ A (differences (v - h)) := by
  simp only [hits, mem_biUnion, mem_image, Pi.sub_apply]
  constructor
  · rintro ⟨h, hh, z, hz, rfl⟩
    exact ⟨h, hh, by simpa using hz⟩
  · rintro ⟨h, hh, hz⟩
    exact ⟨h, hh, _, hz, by abel⟩

/-- Each nuisance shift contributes at most one scalar center per kept atom,
regardless of how the K coordinates of the block are correlated. -/
theorem hits_card (A : Side d k → Finset (G d)) (H : Finset (Bundle d k))
    (cap : ℕ) (hcap : ∀ s, (A s).card ≤ cap) (v : Bundle d k) :
    (hits A H v).card ≤ H.card * cap := by
  unfold hits
  calc
    _ ≤ ∑ h ∈ H, ((A (differences (v - h))).image (fun z => (v - h) 0 - z)).card :=
      card_biUnion_le
    _ ≤ ∑ _h ∈ H, cap := sum_le_sum fun h _ => card_image_le.trans (hcap _)
    _ = _ := by simp

/-- All differences h'-h of allowed incoming carries. A shared set for the true
and hypothetical carries avoids an independence assumption for either. -/
def carryDiff (H : Finset (Bundle d k)) : Finset (Bundle d k) :=
  H.biUnion fun h => H.image fun h' => h'-h

/-- Acceptance by a candidate is robustly dominated by the precomputed rival list
for the unshifted raw noise, even for data-dependent true and hypothesized carries. -/
theorem rival_implies_raw (A : Side d k → Finset (G d)) (H : Finset (Bundle d k))
    {v h : Bundle d k} (hh : h ∈ H) (x y : G d)
    (acc : y ∈ hits A H (diagonal x + v + h)) :
    y - x ∈ hits A (carryDiff H) v := by
  obtain ⟨h', hh', ha⟩ := mem_hits.mp acc
  refine mem_hits.mpr ⟨h'-h, mem_biUnion.mpr ⟨h, hh, mem_image.mpr ⟨h', hh', rfl⟩⟩, ?_⟩
  have side : differences (diagonal x + v + h - h') = differences (v - (h'-h)) := by
    funext i; simp only [differences, Pi.sub_apply, Pi.add_apply, diagonal]; abel
  have first : (diagonal x + v + h : Bundle d k) 0 - h' 0 - y = v 0 - (h'-h) 0 - (y - x) := by
    simp only [Pi.sub_apply, Pi.add_apply, diagonal]; abel
  rwa [←side, ←first]

/-- The transmitted address always accepts if the raw joint noise itself is in
its kept fiber, uniformly over all allowed incoming carry shifts. -/
theorem true_accepts (A : Side d k → Finset (G d)) (H : Finset (Bundle d k))
    {v h : Bundle d k} (hh : h ∈ H) (x : G d) (hv : v 0 ∈ A (differences v)) :
    x ∈ hits A H (diagonal x + v + h) := by
  apply mem_hits.mpr; refine ⟨h, hh, ?_⟩
  have side : differences (diagonal x + v + h - h) = differences v := by
    funext i; simp only [differences, Pi.sub_apply, Pi.add_apply, diagonal]; abel
  rw [side]; simpa [diagonal, add_comm] using hv

/-- The whole set of accepting messages is the singleton sent one unless the
raw noise missed the kept fiber or hit a rival. The assertion is deterministic. -/
theorem unique_accept {M : Type*} [Fintype M]
    (code : M → G d) (A : Side d k → Finset (G d)) (H : Finset (Bundle d k))
    {v h : Bundle d k} (hh : h ∈ H) (m : M) (hv : v 0 ∈ A (differences v))
    (clean : ∀ j ≠ m, code j - code m ∉ hits A (carryDiff H) v) :
    univ.filter (fun j => code j ∈ hits A H (diagonal (code m) + v + h)) = {m} := by
  classical
  ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro ha; by_contra ne; exact clean j ne (rival_implies_raw A H hh _ _ ha)
  · rintro rfl; exact true_accepts A H hh _ hv

/-- Haar-averaged rival mass, before normalizing by the size of the address
group. It costs the fiber cap times the number of *vector* carry differences. -/
theorem sum_rival_mass (q : Bundle d k → ℚ) (hq : ∀ v, 0 ≤ q v) (hn : ∑ v, q v = 1)
    (A : Side d k → Finset (G d)) (H : Finset (Bundle d k)) (cap : ℕ)
    (hcap : ∀ s, (A s).card ≤ cap) :
    (∑ x : G d, ∑ v : Bundle d k, if x ∈ hits A H v then q v else 0) ≤ (H.card * cap : ℕ) := by
  rw [sum_comm]
  have row (v : Bundle d k) : (∑ x : G d, if x ∈ hits A H v then q v else 0) =
      ((hits A H v).card : ℚ) * q v := by simp
  simp_rw [row]
  calc _ ≤ ∑ v : Bundle d k, ((H.card * cap : ℕ) : ℚ) * q v := by
          apply sum_le_sum; intro v _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits_card A H cap hcap v) (hq v)
       _ = _ := by rw [←mul_sum, hn, mul_one]

/-- The exact two-weight integer carry window; the parameter weights permit the
statement at a cut with only one nonzero boundary coefficient as well. -/
def window (J : ℕ) (g₁ g₂ : G d) : Finset (G d) :=
  let I := Icc (-(J : ℤ)) (J : ℤ)
  (I ×ˢ I).image fun p => (p.1 : G d) * g₁ + (p.2 : G d) * g₂

/-- Independent choices of nuisance *values*, not independent random variables. -/
def vectorWindow (k J : ℕ) (g₁ g₂ : G d) : Finset (Bundle d k) :=
  Fintype.piFinset fun _ => window J g₁ g₂

/-- A difference of two admissible scalar carries belongs to the window with
radius doubled, not the vastly larger set obtained by squaring its cardinality. -/
theorem window_difference (J : ℕ) (g₁ g₂ : G d) {a b : G d}
    (ha : a ∈ window J g₁ g₂) (hb : b ∈ window J g₁ g₂) :
    b - a ∈ window (2 * J) g₁ g₂ := by
  obtain ⟨⟨x, y⟩, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨⟨z, w⟩, hz, rfl⟩ := mem_image.mp hb
  obtain ⟨hx, hy⟩ := mem_product.mp hx
  obtain ⟨hz, hw⟩ := mem_product.mp hz
  simp only [mem_Icc] at hx hy hz hw
  apply mem_image.mpr
  refine ⟨(z - x, w - y), mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩, ?_⟩
  all_goals first | (push_cast; omega) | (push_cast; ring)

/-- The number of carry difference vectors is at most (4J+1)^(2K), with
K=k+1 counting the first absolute coordinate as well as the remaining reports. -/
theorem carry_diff_volume (J : ℕ) (g₁ g₂ : G d) :
    (carryDiff (vectorWindow k J g₁ g₂)).card ≤ (4 * J + 1) ^ (2 * (k + 1)) := by
  have inc : carryDiff (vectorWindow k J g₁ g₂) ⊆ vectorWindow k (2 * J) g₁ g₂ := by
    intro v hv
    obtain ⟨h, hh, hv⟩ := mem_biUnion.mp hv
    obtain ⟨h', hh', rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr; intro i
    exact window_difference J _ _ (Fintype.mem_piFinset.mp hh i) (Fintype.mem_piFinset.mp hh' i)
  have len : (Icc (-((2 * J : ℕ) : ℤ)) ((2 * J : ℕ) : ℤ)).card = 4 * J + 1 := by
    rw [Int.card_Icc]; push_cast; omega
  have c : (window (2 * J) g₁ g₂).card ≤ (4 * J + 1) ^ 2 := by
    unfold window
    exact card_image_le.trans (by rw [card_product, len, pow_two])
  refine (card_le_card inc).trans ?_
  rw [vectorWindow, Fintype.card_piFinset_const, pow_mul]
  exact Nat.pow_le_pow_left c _

open C200.Entropy.Pulse

/-- In its own depth the normalized word starts with an arbitrary incoming
integer carry and ends with zero residual weight at the shallow boundary. -/
theorem local_address_with_carry (x : Fin d → ℤ) (c : Carry) :
    U3.addr ((normalize d x c).1) = U3.Q x + residual d d c := by
  have z := block_conservation (d := d) (s := 0) (n := d) (by omega) x c
  simpa only [blockValue_Q, Nat.zero_add, Entropy.Pulse.residual, Nat.zero_sub, weight_zero,
    mul_zero, add_zero, U3.addr] using z.symm

/-- The actual hard block observation uses one blank draw shared over every
report and K separate read draws; each observed word is the canonical emitted
block computed from its true incoming carry. -/
def actualBlock (cmd : Fin d → Bool) (z₀ : Fin d → ℤ) (zs : Fin (k + 1) → Fin d → ℤ)
    (c : Fin (k + 1) → Carry) : Bundle d k :=
  fun i => U3.addr ((normalize d ((fun j => U3.bit (cmd j)) + (z₀ - zs i)) (c i)).1)

/-- The manuscript's x1+V+v representation now uses the actual integer carry
and signed unbounded digit rows, rather than positing an abstract shifted channel. -/
theorem actual_block_form (cmd : Fin d → Bool) (z₀ : Fin d → ℤ)
    (zs : Fin (k + 1) → Fin d → ℤ) (c : Fin (k + 1) → Carry) :
    actualBlock cmd z₀ zs c = diagonal (U3.addr cmd) +
       (fun i => U3.Q z₀ - U3.Q (zs i)) + (fun i => residual d d (c i)) := by
  funext i
  have eq : U3.Q (z₀ - zs i) + U3.Q (zs i) = U3.Q z₀ := by
    rw [←U3.Q_add, sub_add_cancel]
  change U3.addr _ = (U3.addr cmd + (U3.Q z₀ - U3.Q (zs i))) + Entropy.Pulse.residual d d (c i)
  rw [local_address_with_carry, U3.Q_add, eq_sub_of_add_eq eq]
  rfl

/-- Componentwise finite raw carry magnitudes imply membership of the exact
native-weight nuisance vector in the printed box S^K. -/
theorem bounded_native_shift (J : ℕ) (c : Fin (k + 1) → Carry)
    (hc : ∀ i, (c i).1 ∈ Icc (-(J : ℤ)) J ∧ (c i).2 ∈ Icc (-(J : ℤ)) J) :
    (fun i => residual d d (c i)) ∈ vectorWindow k J (weightAt d d) (weightAt d (d - 1)) := by
  apply Fintype.mem_piFinset.mpr; intro i
  exact mem_image.mpr ⟨c i, mem_product.mpr (hc i), rfl⟩

end C200.Coding
