/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveAffineSelector

/-!
# Range criterion for affine-floor selectors

The range of the selector k ↦ ⌊b * k + c⌋ is described by a
difference of two integer ceilings. This is the arithmetic bridge in
Kamae (1973), Example 2, p. 149.
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- Membership in the range of an affine-floor selector is equivalent to the
existence of a natural number in the associated half-open interval.
This is the interval reformulation in Kamae (1973), Example 2, p. 149. -/
private theorem affineFloorSelector_mem_range_iff_interval
    (b c : ℝ) (hb : 1 ≤ b) (hc : 0 ≤ c) (p : ℕ) :
    p ∈ Set.range (affineFloorSelector b c) ↔
      ∃ k : ℕ,
        ((p : ℝ) - c) / b ≤ (k : ℝ) ∧
        (k : ℝ) < ((p : ℝ) - c) / b + b⁻¹ := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hy_eq :
      ((p : ℝ) - c) / b + b⁻¹ =
        ((p : ℝ) + 1 - c) / b := by
    field_simp [ne_of_gt hbpos]
    ring
  constructor
  · rintro ⟨k, hk⟩
    change Nat.floor (b * (k : ℝ) + c) = p at hk
    have harg : 0 ≤ b * (k : ℝ) + c :=
      add_nonneg
        (mul_nonneg (zero_le_one.trans hb) (Nat.cast_nonneg k)) hc
    have hfloor := (Nat.floor_eq_iff harg).1 hk
    have hlow : (p : ℝ) - c ≤ b * (k : ℝ) := by
      linarith [hfloor.1]
    have hhigh : b * (k : ℝ) < (p : ℝ) + 1 - c := by
      linarith [hfloor.2]
    refine ⟨k, ?_, ?_⟩
    · apply (div_le_iff₀ hbpos).2
      nlinarith [hlow]
    · have hk' : (k : ℝ) < ((p : ℝ) + 1 - c) / b :=
        (lt_div_iff₀ hbpos).2 (by nlinarith [hhigh])
      rw [hy_eq]
      exact hk'
  · rintro ⟨k, hlow, hhigh⟩
    have harg : 0 ≤ b * (k : ℝ) + c :=
      add_nonneg
        (mul_nonneg (zero_le_one.trans hb) (Nat.cast_nonneg k)) hc
    have hlow' : (p : ℝ) - c ≤ (k : ℝ) * b :=
      (div_le_iff₀ hbpos).1 hlow
    have hhigh' : (k : ℝ) * b < (p : ℝ) + 1 - c := by
      have hk' : (k : ℝ) < ((p : ℝ) + 1 - c) / b := by
        rw [← hy_eq]
        exact hhigh
      exact (lt_div_iff₀ hbpos).1 hk'
    refine ⟨k, ?_⟩
    change Nat.floor (b * (k : ℝ) + c) = p
    apply (Nat.floor_eq_iff harg).2
    constructor <;> nlinarith [hlow', hhigh']

/-- A nonnegative half-open interval contains a natural number exactly when
its endpoint ceilings are distinct. This includes the cases where either
endpoint is an integer. -/
private theorem exists_nat_mem_interval_iff_ceil_lt
    (x b : ℝ) (hx : 0 ≤ x) (_hb : 1 ≤ b) :
    (∃ k : ℕ, x ≤ (k : ℝ) ∧ (k : ℝ) < x + b⁻¹) ↔
      Int.ceil x < Int.ceil (x + b⁻¹) := by
  constructor
  · rintro ⟨k, hxk, hky⟩
    have hleft : Int.ceil x ≤ (k : ℤ) := by
      apply Int.ceil_le.mpr
      simpa using hxk
    have hright : (k : ℤ) < Int.ceil (x + b⁻¹) := by
      apply Int.lt_ceil.mpr
      simpa using hky
    exact lt_of_le_of_lt hleft hright
  · intro hceil
    let k : ℕ := (Int.ceil x).toNat
    have hkint : ((k : ℕ) : ℤ) = Int.ceil x :=
      Int.toNat_of_nonneg (Int.ceil_nonneg hx)
    have hkreal : (k : ℝ) = (Int.ceil x : ℝ) := by
      rw [← hkint, Int.cast_natCast]
    refine ⟨k, ?_, ?_⟩
    · rw [hkreal]
      exact Int.le_ceil x
    · rw [hkreal]
      exact Int.lt_ceil.mp hceil

/-- Since b ≥ 1, the interval length b⁻¹ is at most one. Thus the
difference of its endpoint ceilings is either zero or one. -/
private theorem ceil_gap_eq_one_iff_lt
    (b x : ℝ) (hb : 1 ≤ b) :
    Int.ceil (x + b⁻¹) - Int.ceil x = 1 ↔
      Int.ceil x < Int.ceil (x + b⁻¹) := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hinv_nonneg : 0 ≤ b⁻¹ := inv_nonneg.2 hbpos.le
  have hinv_le_one : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hlower : Int.ceil x ≤ Int.ceil (x + b⁻¹) := by
    apply Int.ceil_le_ceil
    linarith
  have hupper : Int.ceil (x + b⁻¹) ≤ Int.ceil x + 1 := by
    calc
      Int.ceil (x + b⁻¹) ≤ Int.ceil (x + 1) :=
        Int.ceil_le_ceil (by linarith)
      _ = Int.ceil x + 1 := Int.ceil_add_one x
  omega

/-- For b ≥ 1 and c ≥ 0, a natural index p is attained by
k ↦ ⌊b * k + c⌋ exactly when the corresponding interval of length 1/b
contains an integer. The integer count is the difference of endpoint
ceilings, hence it is one precisely on the range. This is the ceiling
formula of Kamae (1973), Example 2, p. 149. -/
theorem affineFloor_mem_range_iff_ceil
    (b c : ℝ) (hb : 1 ≤ b) (hc : 0 ≤ c) {p : ℕ}
    (hp : Nat.ceil c ≤ p) :
    rangeIndicator (affineFloorSelector b c) p = true ↔
      Int.ceil (((p : ℝ) - c) / b + b⁻¹) -
        Int.ceil (((p : ℝ) - c) / b) = 1 := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hpc : c ≤ (p : ℝ) := Nat.ceil_le.mp hp
  have hx : 0 ≤ ((p : ℝ) - c) / b :=
    div_nonneg (sub_nonneg.mpr hpc) hbpos.le
  have hindicator :
      rangeIndicator (affineFloorSelector b c) p = true ↔
        p ∈ Set.range (affineFloorSelector b c) := by
    simp [rangeIndicator]
  rw [hindicator]
  constructor
  · intro hrange
    have hinterval :=
      (affineFloorSelector_mem_range_iff_interval b c hb hc p).1 hrange
    have hceil :=
      (exists_nat_mem_interval_iff_ceil_lt
        (((p : ℝ) - c) / b) b hx hb).1 hinterval
    exact (ceil_gap_eq_one_iff_lt b (((p : ℝ) - c) / b) hb).2 hceil
  · intro hgap
    have hceil :=
      (ceil_gap_eq_one_iff_lt b (((p : ℝ) - c) / b) hb).1 hgap
    have hinterval :=
      (exists_nat_mem_interval_iff_ceil_lt
        (((p : ℝ) - c) / b) b hx hb).2 hceil
    exact (affineFloorSelector_mem_range_iff_interval b c hb hc p).2 hinterval

end Agafonov.Kamae1973
