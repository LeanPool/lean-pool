/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Arithmetic

/-!
# Prepared lower-bound gap: quantitative gap and integer minimizers

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Non-attainment is quantitative: a rational displacement
`a / b` misses the threshold equation by at least
`1 / b^4`, so approximating the coexistence density in
the threshold equation forces the denominator to grow.
Among integer displacements the tilted profile is
minimized exactly at `±274`, giving the explicit integer
pair `87` and `635` with deficit to the stated strict
lower-bound line below `1 / 6` per site and exact profile
value. These are minimizers of the tilted (uncoupled)
site profile only; no optimum at nonzero coupling is
claimed here. The `1 / b^4` bound is the residual in the
quartic threshold equation, not an energy gap.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-- Rational absolute value, declared here since core
`Rat` has no absolute value in this toolchain slice. -/
@[expose] def ratAbs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem ratAbs_of_nonneg {x : Rat} (h : 0 ≤ x) :
    ratAbs x = x := by
  simp [ratAbs, h]

theorem ratAbs_of_neg {x : Rat} (h : ¬ 0 ≤ x) :
    ratAbs x = -x := by
  simp [ratAbs, h]

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  by_cases h : 0 ≤ x
  · rw [ratAbs_of_nonneg h]; exact h
  · rw [ratAbs_of_neg h]; grind

theorem ratAbs_mul (x y : Rat) :
    ratAbs (x * y) = ratAbs x * ratAbs y := by
  by_cases hx0 : x = 0
  · rw [hx0]
    simp [ratAbs]
  by_cases hy0 : y = 0
  · rw [hy0]
    simp [ratAbs]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [ratAbs_of_nonneg hx, ratAbs_of_nonneg hy,
      ratAbs_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hpos : 0 < x := by grind
    have hneg : x * y < 0 := by
      have := Rat.mul_pos hpos
        (show (0 : Rat) < -y by grind)
      grind
    rw [ratAbs_of_nonneg hx, ratAbs_of_neg hy,
      ratAbs_of_neg (by grind)]
    grind
  · have hpos : 0 < y := by grind
    have hneg : x * y < 0 := by
      have := Rat.mul_pos
        (show (0 : Rat) < -x by grind) hpos
      grind
    rw [ratAbs_of_neg hx, ratAbs_of_nonneg hy,
      ratAbs_of_neg (by grind)]
    grind
  · rw [ratAbs_of_neg hx, ratAbs_of_neg hy,
      ratAbs_of_nonneg (by
        have h1 : (0 : Rat) ≤ -x := by grind
        have h2 : (0 : Rat) ≤ -y := by grind
        have := Rat.mul_nonneg h1 h2
        grind)]
    grind

theorem ratAbs_intCast (n : Int) :
    ratAbs (n : Rat) = (n.natAbs : Rat) := by
  cases n with
  | ofNat k =>
      have hk : (0 : Rat)
          ≤ ((Int.ofNat k : Int) : Rat) := by
        have h1 : ((Int.ofNat k : Int) : Rat)
            = (k : Rat) := rfl
        rw [h1]
        grind
      rw [ratAbs_of_nonneg hk]
      rfl
  | negSucc k =>
      have hk : ¬ (0 : Rat)
          ≤ ((Int.negSucc k : Int) : Rat) := by
        have h1 : ((Int.negSucc k : Int) : Rat)
            = -((k : Rat) + 1) := by
          have e : Int.negSucc k = -((k : Int) + 1) := rfl
          rw [e]
          simp only [Rat.intCast_neg, Rat.intCast_add,
            Rat.intCast_ofNat, Rat.intCast_natCast]
        rw [h1]
        grind
      rw [ratAbs_of_neg hk]
      have h1 : ((Int.negSucc k : Int) : Rat)
          = -((k : Rat) + 1) := by
        have e : Int.negSucc k = -((k : Int) + 1) := rfl
        rw [e]
        simp only [Rat.intCast_neg, Rat.intCast_add,
          Rat.intCast_ofNat, Rat.intCast_natCast]
      rw [h1]
      simp only [Int.natAbs_negSucc]
      grind

theorem ratAbs_pow_four_nonneg (b : Nat) :
    ratAbs ((b : Rat) ^ 4) = (b : Rat) ^ 4 := by
  apply ratAbs_of_nonneg
  have e : (b : Rat) ^ 4 = ((b : Rat) ^ 2) ^ 2 := by
    grind
  rw [e]
  exact sq_nonneg_gap _

/-! ## Main results -/

/-- Quantitative rational threshold gap: a rational
displacement written with denominator `b` misses the
threshold equation by at least `1 / b^4`. Approximation
quality is bounded by denominator, exactly. -/
theorem rational_threshold_gap (a : Int) (b : Nat)
    (hb : b ≠ 0) :
    1 / (b : Rat) ^ 4
      ≤ ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)
    ∧ 3 * ((a : Rat) / (b : Rat)) ^ 4 ≠ 19 ^ 8 := by
  have hbpos : (0 : Rat) < b := by
    have h : 0 < b := by omega
    exact_mod_cast h
  have hpos4 : (0 : Rat) < (b : Rat) ^ 4 := by
    have h2 : (0 : Rat) < (b : Rat) * (b : Rat) :=
      Rat.mul_pos hbpos hbpos
    have e : (b : Rat) ^ 4
        = ((b : Rat) * (b : Rat))
          * ((b : Rat) * (b : Rat)) := by grind
    rw [e]
    exact Rat.mul_pos h2 h2
  have hscaled : (b : Rat) ^ 4
        * ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)
      = (Int.natAbs
          ((3 * a ^ 4 : Int)
            - (19 ^ 8 * (b : Int) ^ 4 : Int)) : Rat) := by
    have e1 : (b : Rat) ^ 4
          * ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4
              - 19 ^ 8)
        = ratAbs ((b : Rat) ^ 4
            * (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)) := by
      rw [ratAbs_mul, ratAbs_pow_four_nonneg]
    have e2 : (b : Rat) ^ 4
          * (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)
        = ((3 * a ^ 4
            - 19 ^ 8 * (b : Int) ^ 4 : Int) : Rat) := by
      simp only [Rat.intCast_sub, Rat.intCast_mul,
        Rat.intCast_pow, Rat.intCast_ofNat,
        Rat.intCast_natCast]
      have hbne : (b : Rat) ≠ 0 := by grind
      generalize (19 : Rat) ^ 8 = N
      generalize (a : Rat) = A
      generalize (b : Rat) = B at hbne ⊢
      grind
    rw [e1, e2, ratAbs_intCast]
  have hgap : 1 ≤ Int.natAbs
      ((3 * a ^ 4 : Int)
        - (19 ^ 8 * (b : Int) ^ 4 : Int)) := by
    have h := (integer_threshold_gap a.natAbs b hb).2
    have e : Int.natAbs
          ((3 * a ^ 4 : Int)
            - (19 ^ 8 * (b : Int) ^ 4 : Int))
        = Int.natAbs
          ((3 * a.natAbs ^ 4 : Int)
            - (19 ^ 8 * b ^ 4 : Int)) := by
      cases a with
      | ofNat n => simp
      | negSucc n => simp; grind
    rw [e]
    exact h
  have hmain : (1 : Rat) / (b : Rat) ^ 4
      ≤ ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4
          - 19 ^ 8) := by
    have hinv : (0 : Rat) < ((b : Rat) ^ 4)⁻¹ :=
      Rat.inv_pos.mpr hpos4
    have hle : (1 : Rat)
        ≤ (b : Rat) ^ 4
          * ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4
              - 19 ^ 8) := by
      rw [hscaled]
      exact_mod_cast hgap
    have := Rat.mul_le_mul_of_nonneg_right hle
      (Rat.le_of_lt hinv)
    have e1 : (1 : Rat) * ((b : Rat) ^ 4)⁻¹
        = 1 / (b : Rat) ^ 4 := by grind
    have e2 : ((b : Rat) ^ 4
          * ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4
              - 19 ^ 8)) * ((b : Rat) ^ 4)⁻¹
        = ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4
            - 19 ^ 8) := by grind
    grind
  refine ⟨hmain, ?_⟩
  intro heq
  rw [heq] at hmain
  have h0 : ratAbs ((19 : Rat) ^ 8 - 19 ^ 8) = 0 := by
    have e : (19 : Rat) ^ 8 - 19 ^ 8 = 0 := by grind
    rw [e]
    unfold ratAbs
    simp
  rw [h0] at hmain
  have hpos : (0 : Rat) < 1 / (b : Rat) ^ 4 :=
    div_pos_gap (by grind) hpos4
  grind

/-- Integer tilted minimizers, core estimate: among integer
displacements the tilted profile is minimized exactly at
`±274`, strictly above at every other
integer. The profile decreases while the symmetric form
stays below `19^8` and increases once it exceeds it; the
integer window `273^2` to `275^2` straddles the threshold
form exactly. -/
theorem integer_tilted_minimizers_core (d : Int) :
    tiltProfile (274 ^ 2) ≤ tiltProfile ((d : Rat) ^ 2)
    ∧ (d ≠ 274 → d ≠ -274 →
        tiltProfile (274 ^ 2)
          < tiltProfile ((d : Rat) ^ 2)) := by
  generalize hm : d.natAbs = m
  have hsq : (d : Rat) ^ 2 = (m : Rat) ^ 2 := by
    cases d with
    | ofNat n =>
        simp only [Int.natAbs_ofNat'] at hm
        rw [← hm]
        have e : ((Int.ofNat n : Int) : Rat)
            = (n : Rat) := rfl
        rw [e]
    | negSucc n =>
        have h1 : ((Int.negSucc n : Int) : Rat)
            = -((n : Rat) + 1) := by
          have e : Int.negSucc n = -((n : Int) + 1) := rfl
          rw [e]
          simp only [Rat.intCast_neg, Rat.intCast_add,
            Rat.intCast_ofNat, Rat.intCast_natCast]
        rw [h1]
        simp only [Int.natAbs_negSucc] at hm
        rw [← hm]
        grind
  have ht : (0 : Rat) ≤ (d : Rat) ^ 2 := sq_nonneg_gap _
  by_cases hcase : m = 274
  · have heq : (d : Rat) ^ 2 = 274 ^ 2 := by
      rw [hsq, hcase]
      grind
    rw [heq]
    refine ⟨by grind, ?_⟩
    intro hd1 hd2
    exfalso
    cases d with
    | ofNat n =>
        apply hd1
        simp only [Int.natAbs_ofNat'] at hm
        have hn : n = 274 := by omega
        rw [hn]
        rfl
    | negSucc n =>
        apply hd2
        simp only [Int.natAbs_negSucc] at hm
        have hn : n = 273 := by omega
        rw [hn]
        rfl
  by_cases hle : m ≤ 273
  · have hbound : (d : Rat) ^ 2 ≤ 273 ^ 2 := by
      rw [hsq]
      have hnat : m ^ 2 ≤ 273 ^ 2 := by
        have h1 : m * m ≤ 273 * 273 :=
          Nat.mul_le_mul hle hle
        grind
      have hcast : ((m ^ 2 : Nat) : Rat)
          ≤ ((273 ^ 2 : Nat) : Rat) := by
        exact_mod_cast hnat
      simp only [Rat.natCast_pow, Rat.natCast_ofNat]
        at hcast
      exact hcast
    have hlt : (d : Rat) ^ 2 < 274 ^ 2 := by grind
    have hform : (274 : Rat) ^ 2 ^ 2
          + 274 ^ 2 * (d : Rat) ^ 2
          + ((d : Rat) ^ 2) ^ 2 < 19 ^ 8 := by
      have h1 : 274 ^ 2 * (d : Rat) ^ 2
          ≤ 274 ^ 2 * 273 ^ 2 :=
        Rat.mul_le_mul_of_nonneg_left hbound (by grind)
      have h2 : ((d : Rat) ^ 2) ^ 2
          ≤ (273 : Rat) ^ 2 ^ 2 := by
        have h3 : (d : Rat) ^ 2 * (d : Rat) ^ 2
            ≤ 273 ^ 2 * 273 ^ 2 := by
          have ha := Rat.mul_le_mul_of_nonneg_left
            hbound ht
          have hb := Rat.mul_le_mul_of_nonneg_right
            hbound (by grind : (0 : Rat) ≤ 273 ^ 2)
          grind
        grind
      grind
    have hdec := (profile_difference_factorization
      ((d : Rat) ^ 2) (274 ^ 2)).2.1 hlt ht hform
    refine ⟨by grind, fun _ _ => hdec⟩
  · have hge : 275 ≤ m := by omega
    have hbound : (275 : Rat) ^ 2 ≤ (d : Rat) ^ 2 := by
      rw [hsq]
      have hnat : 275 ^ 2 ≤ m ^ 2 := by
        have h1 : 275 * 275 ≤ m * m :=
          Nat.mul_le_mul hge hge
        grind
      have hcast : ((275 ^ 2 : Nat) : Rat)
          ≤ ((m ^ 2 : Nat) : Rat) := by
        exact_mod_cast hnat
      simp only [Rat.natCast_pow, Rat.natCast_ofNat]
        at hcast
      exact hcast
    have hgt : (274 : Rat) ^ 2 < (d : Rat) ^ 2 := by
      grind
    have hform : (19 : Rat) ^ 8
        < ((d : Rat) ^ 2) ^ 2
          + (d : Rat) ^ 2 * 274 ^ 2
          + (274 : Rat) ^ 2 ^ 2 := by
      have h1 : 275 ^ 2 * 274 ^ 2
          ≤ (d : Rat) ^ 2 * 274 ^ 2 :=
        Rat.mul_le_mul_of_nonneg_right hbound (by grind)
      have h2 : (275 : Rat) ^ 2 ^ 2
          ≤ ((d : Rat) ^ 2) ^ 2 := by
        have h3 : 275 ^ 2 * 275 ^ 2
            ≤ (d : Rat) ^ 2 * (d : Rat) ^ 2 := by
          have ha := Rat.mul_le_mul_of_nonneg_left
            hbound (by grind : (0 : Rat) ≤ 275 ^ 2)
          have hb := Rat.mul_le_mul_of_nonneg_right
            hbound ht
          grind
        grind
      grind
    have hinc := (profile_difference_factorization
      (274 ^ 2) ((d : Rat) ^ 2)).2.2 hgt (by grind) hform
    refine ⟨by grind, fun _ _ => hinc⟩

/-- Integer tilted minimizers: `±274` are exactly the
integer minimizers of the tilted site profile. The profile
at every integer displacement is at least the value at
`274`, with equality exactly for displacement `274` or
`-274`, and strict inequality at every other integer.
This is the uncoupled tilted profile only; it does not
identify an optimum at nonzero coupling. -/
theorem integer_tilted_minimizers (d : Int) :
    tiltProfile (274 ^ 2) ≤ tiltProfile ((d : Rat) ^ 2)
    ∧ (tiltProfile ((d : Rat) ^ 2) = tiltProfile (274 ^ 2)
        ↔ d = 274 ∨ d = -274)
    ∧ (d ≠ 274 → d ≠ -274 →
        tiltProfile (274 ^ 2)
          < tiltProfile ((d : Rat) ^ 2)) := by
  have hcore := integer_tilted_minimizers_core d
  refine ⟨hcore.1, ?_, hcore.2⟩
  constructor
  · intro heq
    by_cases h1 : d = 274
    · exact Or.inl h1
    · by_cases h2 : d = -274
      · exact Or.inr h2
      · have hlt := hcore.2 h1 h2
        grind
  · intro hd
    cases hd with
    | inl h => rw [h]; grind
    | inr h => rw [h]; grind

/-- Integer pair deficit: at densities `87` and `635`,
displacement `274` each way, the deficit to the stated
strict lower-bound line per site is exactly
`5367808951 / 33967126082`, below `1 / 6`, and the pair
deficit is below `1 / 3`. The displacements are the integer
tilted-profile minimizers `±274`; the line is not optimal
and no coupled optimum is claimed. -/
theorem integer_pair_deficit (S0 : Rat) :
    compF S0 87 - lowerBoundLine S0 87
      = 5367808951 / 33967126082
    ∧ compF S0 635 - lowerBoundLine S0 635
      = 5367808951 / 33967126082
    ∧ compF S0 87 - lowerBoundLine S0 87 < 1 / 6
    ∧ (compF S0 87 - lowerBoundLine S0 87)
        + (compF S0 635 - lowerBoundLine S0 635) < 1 / 3 := by
  have h87 := (lower_bound_line_deficit S0 87).1
  have h635 := (lower_bound_line_deficit S0 635).1
  simp [deficitProfile] at h87 h635
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Integer pair profile: the mean site energy of the
integer pair `87`, `635` is the uniform reference energy
plus the exact tilted profile at displacement `274`,
beating uniformity by the exact pinned amount
`212974794706785 / 16983563041` per site. -/
theorem integer_pair_profile (S0 : Rat) :
    (compF S0 87 + compF S0 635) / 2
      = compF S0 361 + tiltProfile (274 ^ 2)
    ∧ (compF S0 87 + compF S0 635) / 2
      = compF S0 361
        - 212974794706785 / 16983563041
    ∧ (compF S0 87 + compF S0 635) / 2
        < compF S0 361 := by
  have h87 := (tilted_profile_identity S0 87).1
  have h635 := (tilted_profile_identity S0 635).1
  have h361 := (tilted_profile_identity S0 361).1
  have hprof : tiltProfile (274 ^ 2)
      = -212974794706785 / 16983563041 := by
    simp [tiltProfile]
    grind
  have e87 : ((87 : Rat) - 361) ^ 2 = 274 ^ 2 := by
    grind
  have e635 : ((635 : Rat) - 361) ^ 2 = 274 ^ 2 := by
    grind
  have e361 : ((361 : Rat) - 361) ^ 2 = 0 := by grind
  rw [e87] at h87
  rw [e635] at h635
  rw [e361] at h361
  have hprof0 : tiltProfile 0 = 0 := by
    simp only [tiltProfile]
    grind
  rw [hprof0] at h361
  refine ⟨by grind, by grind, by grind⟩
