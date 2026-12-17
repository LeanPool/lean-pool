/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSmallTorusLift

/-! # Cubic Missing Bit Geometry -/

@[expose] public section

namespace U1.Chi

/-- A top vote, a repair arm, an inner vote and a leaf of the inner pair. -/
abbrev MissingBitLeaf (J K : ℕ) :=
  Fin J × Bool × Fin K × Bool

/-- The two positive in-plane displacements in a dyadic repair. -/
def missingBitRepairShift (h : ℕ) : Bool → Site
  | false => (h, 0, 0)
  | true => (0, h, 0)

/-- Inner dyadic shift in units of the leaf spacing. -/
def missingBitInnerScale {K : ℕ} (i : Fin K) : ℕ :=
  2 ^ i.val

/-- Top dyadic shift in units of the leaf spacing. -/
def missingBitTopScale {J : ℕ} (K : ℕ) (j : Fin J) : ℕ :=
  2 ^ (K + 2 + j.val)

/-- Horizontal leaf coordinates in units of the spacing. -/
def missingBitNormalizedOffset {J K : ℕ} : MissingBitLeaf J K → ℕ × ℕ
  | (j, false, i, false) => (missingBitTopScale K j + missingBitInnerScale i, 0)
  | (j, false, i, true) => (missingBitTopScale K j, missingBitInnerScale i)
  | (j, true, i, false) => (missingBitInnerScale i, missingBitTopScale K j)
  | (j, true, i, true) => (0, missingBitTopScale K j + missingBitInnerScale i)

/-- The actual leaf site at integer anchor p, with dyadic spacing 2^n. -/
def missingBitLeafSite {J K : ℕ} (n : ℕ) (p : Site) (leaf : MissingBitLeaf J K) : Site :=
  p +
    ((2 ^ n : ℤ) * (missingBitNormalizedOffset leaf).1,
      (2 ^ n : ℤ) * (missingBitNormalizedOffset leaf).2, 0)

theorem missingBitLeafSite_eq_shifts {J K : ℕ} (n : ℕ) (p : Site) (j : Fin J) (arm : Bool)
    (i : Fin K) (pair : Bool) :
    missingBitLeafSite n p (j, arm, i, pair) =
      (p + missingBitRepairShift (2 ^ (n + (K + 2 + j.val))) arm) +
        missingBitRepairShift (2 ^ (n + i.val)) pair :=
  by
  rcases p with ⟨x, y, z⟩
  cases arm <;> cases pair <;>
    simp [missingBitLeafSite, missingBitNormalizedOffset, missingBitTopScale,
      missingBitInnerScale, missingBitRepairShift, pow_add, mul_add, add_assoc]

private theorem innerScale_pos {K : ℕ} (i : Fin K) : 0 < missingBitInnerScale i :=
  by
  unfold missingBitInnerScale
  positivity

private theorem innerScale_lt_cut {K : ℕ} (i : Fin K) :
    missingBitInnerScale i < 2 ^ (K + 2) :=
  Nat.pow_lt_pow_right (by decide) (by have := i.isLt; omega)

private theorem cut_le_topScale {J : ℕ} (K : ℕ) (j : Fin J) :
    2 ^ (K + 2) ≤ missingBitTopScale K j :=
  Nat.pow_le_pow_right (by decide) (by omega)

private theorem topScale_injective {J : ℕ} (K : ℕ) :
    Function.Injective (@missingBitTopScale J K) :=
  by
  intro j j' h
  apply Fin.ext
  have he := Nat.pow_right_injective (by decide : 1 < 2) h
  omega

private theorem innerScale_injective {K : ℕ} : Function.Injective (@missingBitInnerScale K) :=
  by
  intro i i' h
  exact Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) h)

private theorem axisCode_injective {J K : ℕ} {j j' : Fin J} {i i' : Fin K}
    (h :
      missingBitTopScale K j + missingBitInnerScale i =
        missingBitTopScale K j' + missingBitInnerScale i') :
    j = j' ∧ i = i' :=
  by
  have hmod (j : Fin J) (i : Fin K) :
    (missingBitTopScale K j + missingBitInnerScale i) % (2 ^ (K + 2)) =
      missingBitInnerScale i :=
    by
    unfold missingBitTopScale
    rw [pow_add, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (innerScale_lt_cut i)]
  have hi : missingBitInnerScale i = missingBitInnerScale i' := by
    rw [← hmod j i, h, hmod j' i']
  rw [hi] at h
  exact ⟨topScale_injective K (Nat.add_right_cancel h), innerScale_injective hi⟩

private theorem leafOffset_injective {J K : ℕ} :
    Function.Injective (@missingBitNormalizedOffset J K) :=
  by
  rintro ⟨j, arm, i, pair⟩ ⟨j', arm', i', pair'⟩ h
  have hi := innerScale_pos i
  have hi' := innerScale_pos i'
  have hicut := innerScale_lt_cut i
  have hicut' := innerScale_lt_cut i'
  have hjcut := cut_le_topScale K j
  have hjcut' := cut_le_topScale K j'
  cases arm <;> cases pair <;> cases arm' <;> cases pair' <;>
    simp only [missingBitNormalizedOffset, Prod.mk.injEq] at h
  all_goals try (exfalso; omega)
  · obtain ⟨rfl, rfl⟩ := axisCode_injective h.1
    rfl
  · obtain rfl := topScale_injective K h.1
    obtain rfl := innerScale_injective h.2
    rfl
  · obtain rfl := topScale_injective K h.2
    obtain rfl := innerScale_injective h.1
    rfl
  · obtain ⟨rfl, rfl⟩ := axisCode_injective h.2
    rfl

theorem missingBitLeafSite_injective {J K : ℕ} (n : ℕ) (p : Site) :
    Function.Injective (@missingBitLeafSite J K n p) :=
  by
  intro a b h
  apply leafOffset_injective
  have he := add_left_cancel h
  have hs : (2 ^ n : ℤ) ≠ 0 := by positivity
  apply Prod.ext
  · have hx := congrArg Prod.fst he
    exact_mod_cast (mul_left_cancel₀ hs hx)
  · have hy := congrArg (fun q : Site => q.2.1) he
    exact_mod_cast (mul_left_cancel₀ hs hy)

/-- Every coordinate of every leaf displacement is a multiple of the spacing. -/
theorem missingBitLeafSite_spacing {J K : ℕ} (n : ℕ) (p : Site) (a b : MissingBitLeaf J K)
    (axis : CubicPrime) :
    (2 ^ n : ℤ) ∣ axisCoordinate axis (missingBitLeafSite n p a - missingBitLeafSite n p b) :=
  by
  cases axis
  · refine ⟨((missingBitNormalizedOffset a).1 : ℤ) - (missingBitNormalizedOffset b).1, ?_⟩
    change
      p.1 + (2 ^ n : ℤ) * (missingBitNormalizedOffset a).1 -
          (p.1 + (2 ^ n : ℤ) * (missingBitNormalizedOffset b).1) =
        _
    ring
  · refine ⟨((missingBitNormalizedOffset a).2 : ℤ) - (missingBitNormalizedOffset b).2, ?_⟩
    change
      p.2.1 + (2 ^ n : ℤ) * (missingBitNormalizedOffset a).2 -
          (p.2.1 + (2 ^ n : ℤ) * (missingBitNormalizedOffset b).2) =
        _
    ring
  · refine ⟨0, ?_⟩
    change p.2.2 + 0 - (p.2.2 + 0) = _
    simp

theorem missingBitLeafSite_separated {J K : ℕ} (n : ℕ) (p : Site) {a b : MissingBitLeaf J K}
    (hne : a ≠ b) :
    ¬cubicShort ((2 ^ n : ℕ) - 1) (missingBitLeafSite n p a - missingBitLeafSite n p b) :=
  by
  intro hs
  let q := missingBitLeafSite n p a - missingBitLeafSite n p b
  have hspos : 0 < (2 ^ n : ℕ) := by positivity
  have hz (axis : CubicPrime) : axisCoordinate axis q = 0 :=
    by
    obtain ⟨hl, hu⟩ := hs axis
    have hlt : (axisCoordinate axis q).natAbs < 2 ^ n :=
      by
      change -(((2 ^ n : ℕ) - 1 : ℕ) : ℤ) ≤ axisCoordinate axis q at hl
      change axisCoordinate axis q ≤ (((2 ^ n : ℕ) - 1 : ℕ) : ℤ) at hu
      omega
    exact
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (missingBitLeafSite_spacing n p a b axis)
        (by simpa using hlt)
  have hq : q = 0 := Prod.ext (hz .x) (Prod.ext (hz .y) (hz .z))
  exact hne (missingBitLeafSite_injective n p (sub_eq_zero.mp hq))

/-- Largest scaled top displacement, with value zero for an empty top family. -/
def missingBitMaxTop (n K J : ℕ) : ℕ :=
  if J = 0 then 0 else 2 ^ n * 2 ^ (K + 2 + (J - 1))

/-- Both horizontal displacements are nonnegative and at most twice the largest top one. -/
theorem missingBitLeafSite_bounds {J K : ℕ} (n : ℕ) (p : Site) (leaf : MissingBitLeaf J K) :
    let q := missingBitLeafSite n p leaf
    p.1 ≤ q.1 ∧
      q.1 ≤ p.1 + (2 * missingBitMaxTop n K J : ℕ) ∧
        p.2.1 ≤ q.2.1 ∧ q.2.1 ≤ p.2.1 + (2 * missingBitMaxTop n K J : ℕ) ∧ q.2.2 = p.2.2 :=
  by
  rcases leaf with ⟨j, arm, i, pair⟩
  have hJ : J ≠ 0 := by have := j.isLt; omega
  let A : ℕ := 2 ^ (K + 2 + (J - 1))
  have ha : missingBitTopScale K j ≤ A := by
    exact Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)
  have hb : missingBitInnerScale i ≤ A :=
    ((innerScale_lt_cut i).le.trans (cut_le_topScale K j)).trans ha
  have bound (v : ℕ) (hv : v ≤ 2 * A) :
    0 ≤ (2 ^ n : ℤ) * v ∧ (2 ^ n : ℤ) * v ≤ ((2 * missingBitMaxTop n K J : ℕ) : ℤ) :=
    by
    refine ⟨by positivity, ?_⟩
    have h := Nat.mul_le_mul_left (2 ^ n) hv
    rw [missingBitMaxTop, ite_eq_right hJ]
    change (2 ^ n : ℤ) * (v : ℤ) ≤ ((2 * (2 ^ n * A) : ℕ) : ℤ)
    rw [show 2 * (2 ^ n * A) = 2 ^ n * (2 * A) by ac_rfl]
    exact_mod_cast h
  have hx :=
    bound (missingBitNormalizedOffset (j, arm, i, pair)).1
      (by cases arm <;> cases pair <;> simp only [missingBitNormalizedOffset] <;> omega)
  have hy :=
    bound (missingBitNormalizedOffset (j, arm, i, pair)).2
      (by cases arm <;> cases pair <;> simp only [missingBitNormalizedOffset] <;> omega)
  exact
    ⟨le_add_of_nonneg_right hx.1, add_le_add le_rfl hx.2, le_add_of_nonneg_right hy.1,
      add_le_add le_rfl hy.2, add_zero _⟩

/-- The corner `(R, R, -R)` of the lower panel at radius `R`. -/
def missingBitLowerCorner (R : ℕ) : Site :=
  (R, R, -(R : ℤ))

/-- The lower anchor `(R - l, R - l, -R)` in integer coordinates. -/
def missingBitLowerAnchor (R l : ℕ) : Site :=
  missingBitLowerCorner R - ((l, l, 0) : Site)

/-- The corner `(-R, -R, R)` used as the anchor on the upper panel. -/
def missingBitUpperAnchor (R : ℕ) : Site :=
  (-(R : ℤ), -(R : ℤ), R)

/-- Leaves on the negative-z panel belong to the original shell and avoid its missing corner.
-/
theorem missingBitLowerLeaf_bounds {J K n R l : ℕ} (hl : 1 ≤ l) (hR : l ≤ 2 * R)
    (hfit : 2 * missingBitMaxTop n K J ≤ l / 2) (leaf : MissingBitLeaf J K) :
    let q := missingBitLeafSite n (missingBitLowerAnchor R l) leaf;
    -(R : ℤ) ≤ q.1 ∧
      q.1 ≤ (R : ℤ) ∧
        -(R : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ (R : ℤ) ∧ q.2.2 = -(R : ℤ) ∧ q ≠ missingBitLowerCorner R :=
  by
  let q := missingBitLeafSite n (missingBitLowerAnchor R l) leaf
  change
    -(R : ℤ) ≤ q.1 ∧
      q.1 ≤ (R : ℤ) ∧
        -(R : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ (R : ℤ) ∧ q.2.2 = -(R : ℤ) ∧ q ≠ missingBitLowerCorner R
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz⟩ :=
    missingBitLeafSite_bounds n (missingBitLowerAnchor R l) leaf
  change (R : ℤ) - l ≤ q.1 at hx₀
  change q.1 ≤ (R : ℤ) - l + ((2 * missingBitMaxTop n K J : ℕ) : ℤ) at hx₁
  change (R : ℤ) - l ≤ q.2.1 at hy₀
  change q.2.1 ≤ (R : ℤ) - l + ((2 * missingBitMaxTop n K J : ℕ) : ℤ) at hy₁
  have hstrict : q.1 < (R : ℤ) := by omega
  have hz' : q.2.2 = -(R : ℤ) := hz.trans (sub_zero _)
  refine ⟨by omega, hstrict.le, by omega, by omega, hz', ?_⟩
  intro he
  exact (ne_of_lt hstrict) (congrArg Prod.fst he)

/-- Leaves used to estimate the opposite southwest corner are on the positive-z panel. -/
theorem missingBitUpperLeaf_bounds {J K n R : ℕ} (hfit : 2 * missingBitMaxTop n K J ≤ 2 * R)
    (leaf : MissingBitLeaf J K) :
    let q := missingBitLeafSite n (missingBitUpperAnchor R) leaf;
    -(R : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ -(R : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ (R : ℤ) ∧ q.2.2 = (R : ℤ) :=
  by
  let q := missingBitLeafSite n (missingBitUpperAnchor R) leaf
  change -(R : ℤ) ≤ q.1 ∧ q.1 ≤ (R : ℤ) ∧ -(R : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ (R : ℤ) ∧ q.2.2 = (R : ℤ)
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz⟩ :=
    missingBitLeafSite_bounds n (missingBitUpperAnchor R) leaf
  change q.1 ≤ -(R : ℤ) + ((2 * missingBitMaxTop n K J : ℕ) : ℤ) at hx₁
  change q.2.1 ≤ -(R : ℤ) + ((2 * missingBitMaxTop n K J : ℕ) : ℤ) at hy₁
  exact ⟨hx₀, by omega, hy₀, by omega, hz⟩

private theorem missingBit_mem_sites {R : ℕ} {q : Site} (hx₀ : -(R : ℤ) ≤ q.1)
    (hx₁ : q.1 ≤ (R : ℤ)) (hy₀ : -(R : ℤ) ≤ q.2.1) (hy₁ : q.2.1 ≤ (R : ℤ))
    (hz : q.2.2.natAbs = R) : q ∈ sites R :=
  by
  unfold sites
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hz₀ : -(R : ℤ) ≤ q.2.2 := by omega
  have hz₁ : q.2.2 ≤ (R : ℤ) := by omega
  exact ⟨⟨⟨hx₀, hx₁⟩, ⟨⟨hy₀, hy₁⟩, ⟨hz₀, hz₁⟩⟩⟩, Or.inr (Or.inr hz)⟩

theorem missingBitLowerLeaf_mem {J K n R l : ℕ} (hl : 1 ≤ l) (hR : l ≤ 2 * R)
    (hfit : 2 * missingBitMaxTop n K J ≤ l / 2) (leaf : MissingBitLeaf J K) :
    missingBitLeafSite n (missingBitLowerAnchor R l) leaf ∈ sites R :=
  by
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz, _⟩ := missingBitLowerLeaf_bounds hl hR hfit leaf
  exact missingBit_mem_sites hx₀ hx₁ hy₀ hy₁ (by rw [hz]; simp)

theorem missingBitUpperLeaf_mem {J K n R : ℕ} (hfit : 2 * missingBitMaxTop n K J ≤ 2 * R)
    (leaf : MissingBitLeaf J K) :
    missingBitLeafSite n (missingBitUpperAnchor R) leaf ∈ sites R :=
  by
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hz⟩ := missingBitUpperLeaf_bounds hfit leaf
  exact missingBit_mem_sites hx₀ hx₁ hy₀ hy₁ (by rw [hz]; simp)

theorem missingBitLeaf_card (J K : ℕ) : Fintype.card (MissingBitLeaf J K) = 4 * K * J :=
  by
  simp only [MissingBitLeaf, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

end U1.Chi
