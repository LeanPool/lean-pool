/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

public import LeanPool.SectorReadout.Basic

/-!
# Sector readout: inversion, identifiability, consistency

Candidate model only; declared channels as in `Basic`. The point
of this module is identifiability, not substitution for its own
sake: each channel alone determines the density (its fiber over
any value is a singleton, and every rational value is attained),
any two channels are locked by an exact affine relation, and a
measured triple is realizable by some density if and only if two
explicit consistency relations hold. That is the overdetermined
readout: three numbers, one degree of freedom, two independent
falsifiable relations inside the model. Sum, gap, and product
readouts are treated separately, including the exact two-fold
ambiguity of the product. The `0.511` calibration is declared.
Background only: Joe Bolle,
https://doi.org/10.5281/zenodo.25661461 (CC BY). This Lean
formalization is original work by Joe Bolle
with Kai AI assistance, released under Apache-2.0.
-/

namespace LeanPool.SectorReadout

public section

/-! ## Round trips: inverse after channel, channel after inverse -/

theorem invA_sectorA (x : Rat) : invA (sectorA x) = x := by
  simp [invA, sectorA] <;> grind

theorem invB_sectorB (x : Rat) : invB (sectorB x) = x := by
  simp [invB, sectorB] <;> grind

theorem invK_stiffness (x : Rat) : invK (stiffness x) = x := by
  simp [invK, stiffness] <;> grind

theorem sectorA_invA (m : Rat) : sectorA (invA m) = m := by
  simp [sectorA, invA] <;> grind

theorem sectorB_invB (m : Rat) : sectorB (invB m) = m := by
  simp [sectorB, invB] <;> grind

theorem stiffness_invK (k : Rat) : stiffness (invK k) = k := by
  simp [stiffness, invK] <;> grind

/-! ## Fibers are singletons; every value is attained -/

/-- The heavy channel fiber over `m` is exactly `{invA m}`:
`sectorA y = m` if and only if `y = invA m`. -/
theorem sectorA_fiber (m y : Rat) :
    sectorA y = m ↔ y = invA m := by
  constructor
  · intro h
    have := congrArg invA h
    rwa [invA_sectorA] at this
  · intro h; rw [h]; exact sectorA_invA m

theorem sectorB_fiber (m y : Rat) :
    sectorB y = m ↔ y = invB m := by
  constructor
  · intro h
    have := congrArg invB h
    rwa [invB_sectorB] at this
  · intro h; rw [h]; exact sectorB_invB m

theorem stiffness_fiber (k y : Rat) :
    stiffness y = k ↔ y = invK k := by
  constructor
  · intro h
    have := congrArg invK h
    rwa [invK_stiffness] at this
  · intro h; rw [h]; exact stiffness_invK k

/-- Every rational heavy mass is attained, at a unique density. -/
theorem sectorA_surjective (m : Rat) :
    ∃ x, sectorA x = m ∧ ∀ y, sectorA y = m → y = x :=
  ⟨invA m, sectorA_invA m,
    fun y hy => (sectorA_fiber m y).mp hy⟩

theorem sectorB_surjective (m : Rat) :
    ∃ x, sectorB x = m ∧ ∀ y, sectorB y = m → y = x :=
  ⟨invB m, sectorB_invB m,
    fun y hy => (sectorB_fiber m y).mp hy⟩

theorem stiffness_surjective (k : Rat) :
    ∃ x, stiffness x = k ∧ ∀ y, stiffness y = k → y = x :=
  ⟨invK k, stiffness_invK k,
    fun y hy => (stiffness_fiber k y).mp hy⟩

/-- One channel value determines the whole triple: if the heavy
masses at `x` and `y` agree, all three channels agree and the
densities agree. Same for the other channels, in one statement. -/
theorem any_channel_determines_triple {x y : Rat}
    (h : sectorA x = sectorA y ∨ sectorB x = sectorB y
      ∨ stiffness x = stiffness y) :
    x = y ∧ readoutTriple x = readoutTriple y := by
  have hxy : x = y := by
    rcases h with h | h | h
    · exact sectorA_eq_iff.mp h
    · exact sectorB_eq_iff.mp h
    · exact stiffness_eq_iff.mp h
  exact ⟨hxy, by rw [hxy]⟩

/-! ## Cross-channel conversions, all six directions -/

/-- Light mass from heavy mass: `b = 1/10000000 + a/102200000`. -/
theorem sectorB_of_sectorA (x : Rat) :
    sectorB x = 1 / 10000000 + sectorA x / 102200000 := by
  simp [sectorA, sectorB] <;> grind

/-- Heavy mass from light mass. -/
theorem sectorA_of_sectorB (x : Rat) :
    sectorA x = 102200000 * sectorB x - 511 / 50 := by
  simp [sectorA, sectorB] <;> grind

theorem stiffness_of_sectorA (x : Rat) :
    stiffness x = (12000 / 184471) * sectorA x := by
  simp [stiffness, sectorA] <;> grind

theorem sectorA_of_stiffness (x : Rat) :
    sectorA x = (184471 / 12000) * stiffness x := by
  simp [sectorA, stiffness] <;> grind

theorem stiffness_of_sectorB (x : Rat) :
    stiffness x = (240 / 361) * (10000000 * sectorB x - 1) := by
  simp [stiffness, sectorB] <;> grind

theorem sectorB_of_stiffness (x : Rat) :
    sectorB x
      = 1 / 10000000 + (361 / 2400000000) * stiffness x := by
  simp [sectorB, stiffness] <;> grind

/-- Conversions are mutually inverse on values, not only on
densities: converting `a` to a light mass and back returns `a`. -/
theorem sectorA_sectorB_roundtrip (a : Rat) :
    102200000 * (1 / 10000000 + a / 102200000) - 511 / 50 = a := by
  grind

theorem stiffness_sectorA_roundtrip (a : Rat) :
    (184471 / 12000) * ((12000 / 184471) * a) = a := by
  grind

theorem sectorB_stiffness_roundtrip (k : Rat) :
    (240 / 361)
        * (10000000
            * (1 / 10000000 + (361 / 2400000000) * k) - 1)
      = k := by
  grind

/-! ## Pair consistency: realizable pairs are exactly a line -/

/-- A pair `(a, b)` comes from some density if and only if it
lies on the exact affine line `b = 1/10000000 + a/102200000`.
Off that line, no density in this model produces the pair: the
pair readout is falsifiable. -/
theorem pair_AB_consistent_iff (a b : Rat) :
    (∃ x, a = sectorA x ∧ b = sectorB x)
      ↔ b = 1 / 10000000 + a / 102200000 := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact sectorB_of_sectorA x
  · intro h
    exact ⟨invA a, by rw [sectorA_invA],
      by rw [h, sectorB_of_sectorA (invA a), sectorA_invA]⟩

theorem pair_AK_consistent_iff (a k : Rat) :
    (∃ x, a = sectorA x ∧ k = stiffness x)
      ↔ k = (12000 / 184471) * a := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact stiffness_of_sectorA x
  · intro h
    exact ⟨invA a, by rw [sectorA_invA],
      by rw [h, stiffness_of_sectorA (invA a), sectorA_invA]⟩

theorem pair_BK_consistent_iff (b k : Rat) :
    (∃ x, b = sectorB x ∧ k = stiffness x)
      ↔ k = (240 / 361) * (10000000 * b - 1) := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    exact stiffness_of_sectorB x
  · intro h
    exact ⟨invB b, by rw [sectorB_invB],
      by rw [h, stiffness_of_sectorB (invB b), sectorB_invB]⟩

/-! ## Triple consistency: the overdetermined headline -/

/-- **Overdetermined readout.** A triple `(a, b, k)` is the
readout of some density if and only if the two consistency
relations `b = 1/10000000 + a/102200000` and
`k = (12000/184471) * a` both hold. Three measured numbers carry
one degree of freedom; either relation failing rules out every
density in this declared model. -/
theorem triple_consistent_iff (a b k : Rat) :
    (∃ x, a = sectorA x ∧ b = sectorB x ∧ k = stiffness x)
      ↔ b = 1 / 10000000 + a / 102200000
        ∧ k = (12000 / 184471) * a := by
  constructor
  · rintro ⟨x, rfl, rfl, rfl⟩
    exact ⟨sectorB_of_sectorA x, stiffness_of_sectorA x⟩
  · rintro ⟨hb, hk⟩
    refine ⟨invA a, by rw [sectorA_invA], ?_, ?_⟩
    · rw [hb, sectorB_of_sectorA (invA a), sectorA_invA]
    · rw [hk, stiffness_of_sectorA (invA a), sectorA_invA]

/-- The density behind a consistent triple is unique. -/
theorem triple_density_unique {a b k x y : Rat}
    (hx : a = sectorA x ∧ b = sectorB x ∧ k = stiffness x)
    (hy : a = sectorA y ∧ b = sectorB y ∧ k = stiffness y) :
    x = y :=
  sectorA_eq_iff.mp (hx.1.symm.trans hy.1)

/-- Any two pair relations imply the third: the three pairwise
consistency lines are redundant in exactly the way one degree of
freedom predicts. Checked here as pure relations among `a b k`. -/
theorem pair_relations_redundant (a b k : Rat) :
    (b = 1 / 10000000 + a / 102200000
        ∧ k = (12000 / 184471) * a
      → k = (240 / 361) * (10000000 * b - 1))
    ∧ (b = 1 / 10000000 + a / 102200000
        ∧ k = (240 / 361) * (10000000 * b - 1)
      → k = (12000 / 184471) * a)
    ∧ (k = (12000 / 184471) * a
        ∧ k = (240 / 361) * (10000000 * b - 1)
      → b = 1 / 10000000 + a / 102200000) := by
  refine ⟨fun h => by rw [h.1, h.2] <;> grind,
    fun h => by rw [h.2, h.1] <;> grind,
    fun h => by grind⟩

/-- Inconsistent triple obstruction: if the light mass is off the
line by any nonzero amount, no density realizes the triple,
whatever the stiffness value is. -/
theorem inconsistent_triple_no_density {a b k : Rat}
    (h : b ≠ 1 / 10000000 + a / 102200000) :
    ¬ ∃ x, a = sectorA x ∧ b = sectorB x ∧ k = stiffness x := by
  intro hex
  exact h ((triple_consistent_iff a b k).mp hex).1

/-! ## Sum and gap readouts are injective; product is two-to-one -/

theorem sectorSum_eq_iff {x y : Rat} :
    sectorSum x = sectorSum y ↔ x = y := by
  have h := sectorSum_sub x y
  constructor
  · intro heq
    have : sectorSum x - sectorSum y = 0 := by grind
    rw [h] at this
    grind
  · intro heq; rw [heq]

theorem sectorGap_eq_iff {x y : Rat} :
    sectorGap x = sectorGap y ↔ x = y := by
  have h := sectorGap_sub x y
  constructor
  · intro heq
    have : sectorGap x - sectorGap y = 0 := by grind
    rw [h] at this
    grind
  · intro heq; rw [heq]

/-- Density from the sector gap, exact inverse formula. -/
theorem density_of_sectorGap (x : Rat) :
    (200000000 / 102199999) * (sectorGap x + 1 / 10000000)
      = x := by
  simp [sectorGap, sectorA, sectorB] <;> grind

theorem density_of_sectorSum (x : Rat) :
    (200000000 / 102200001) * (sectorSum x - 1 / 10000000)
      = x := by
  simp [sectorSum, sectorA, sectorB] <;> grind

/-- Gap sign threshold: heavy exceeds light exactly above the
tiny density `20/102199999`. Below it the affine light offset
wins; at it the sectors are equal. -/
theorem sectorGap_pos_iff {x : Rat} :
    0 < sectorGap x ↔ 20 / 102199999 < x := by
  rw [sectorGap_formula]
  constructor <;> intro h <;> grind

theorem sectorGap_eq_zero_iff {x : Rat} :
    sectorGap x = 0 ↔ x = 20 / 102199999 := by
  rw [sectorGap_formula]
  constructor <;> intro h <;> grind

theorem sector_ordered_of_lab {x : Rat} (hx : 1 ≤ x) :
    sectorB x < sectorA x := by
  have h : 0 < sectorGap x :=
    sectorGap_pos_iff.mpr (by grind)
  simp [sectorGap] at h
  grind

private theorem mul_self_eq_mul_self_rat_iff {x y : Rat} :
    x * x = y * y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have factor : (x - y) * (x + y) = 0 := by grind
    rcases Rat.mul_eq_zero.mp factor with h | h
    · left; grind
    · right; grind
  · rintro (rfl | h)
    · rfl
    · grind

/-- Product ambiguity, exact: equal sector products at densities
`x, y` force `x = y` or `x + y = -20`. The product channel alone
cannot distinguish a density from its reflection about `-10`;
every other channel here can. -/
theorem sectorProduct_eq_iff {x y : Rat} :
    sectorProduct x = sectorProduct y
      ↔ x = y ∨ x + y = -20 := by
  have squares : sectorProduct x = sectorProduct y ↔ (x + 10) * (x + 10) =
      (y + 10) * (y + 10) := by
    rw [sectorProduct_formula, sectorProduct_formula]
    constructor <;> intro h <;> grind
  rw [squares, mul_self_eq_mul_self_rat_iff]
  constructor
  · rintro (h | h)
    · left; grind
    · right; grind
  · rintro (rfl | h)
    · left; rfl
    · right; grind

/-- On nonnegative densities the product ambiguity disappears:
the reflection of a nonnegative density is nonpositive, so equal
products with both densities positive force equality. -/
theorem sectorProduct_injective_on_pos {x y : Rat}
    (hx : 0 < x) (hy : 0 < y)
    (h : sectorProduct x = sectorProduct y) : x = y := by
  rcases sectorProduct_eq_iff.mp h with h1 | h1
  · exact h1
  · grind

/-! ## Sum/product pair readout of two masses -/

/-- Discriminant identity: squared gap is sum squared minus four
times product, for any two masses. -/
theorem readout_discriminant (a b : Rat) :
    (a - b) * (a - b)
      = (a + b) * (a + b) - 4 * (a * b) := by
  grind

/-- Unordered uniqueness: equal sum and equal product force the
ordered pair to agree or to swap. No third possibility exists;
ordering is exactly the extra bit sum/product readout needs. -/
theorem sum_product_unordered_unique {a b a' b' : Rat}
    (hs : a + b = a' + b') (hp : a * b = a' * b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have hdisc : (a - b) * (a - b) = (a' - b') * (a' - b') := by
    rw [readout_discriminant, readout_discriminant, hs, hp]
  rcases mul_self_eq_mul_self_rat_iff.mp hdisc with h | h
  · left; constructor <;> grind
  · right; constructor <;> grind

/-- Ordered uniqueness: with the ordering `b ≤ a`, `b' ≤ a'`
known, sum and product determine the pair completely. -/
theorem sum_product_ordered_unique {a b a' b' : Rat}
    (hs : a + b = a' + b') (hp : a * b = a' * b')
    (ho : b ≤ a) (ho' : b' ≤ a') : a = a' ∧ b = b' := by
  rcases sum_product_unordered_unique hs hp with h | h
  · exact h
  · constructor <;> grind

/-- The sector sum determines density without any sign restriction. -/
theorem sector_sum_product_determine {x y : Rat}
    (hs : sectorSum x = sectorSum y) : x = y :=
  sectorSum_eq_iff.mp hs

/-! ## Ratio readout: light/heavy share falls as density rises -/

/-- Cross-multiplied ratio monotonicity: for `x < y`, the
light share of the heavy mass is strictly smaller at `y` than at
`x`. Stated without division so it is exact rational algebra. -/
theorem light_share_decreasing {x y : Rat}
    (hxy : x < y) :
    sectorB y * sectorA x < sectorB x * sectorA y := by
  simp [sectorA, sectorB]
  grind

/-- At lab density and above, the light mass is below one
millionth of the heavy mass, cross-multiplied exact form. -/
theorem light_share_lab_bound {x : Rat} (hx : 1 ≤ x) :
    1000000 * sectorB x < sectorA x := by
  simp [sectorA, sectorB] <;> grind

end

end LeanPool.SectorReadout
