/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# C19 prepared-background stability — finite chain

Candidate only. Claims only what is proved below.
Standalone stability slice: Lean core only, no Mathlib.

A finite chain profile is a `List Rat` of site densities.
Its energy is the sum of compensated local energies
`compF S0 x` plus, for each adjacent pair, a coupling
`(kappa / 2) * (next - current)^2`.  Names carry the
`stab` prefix to avoid overlap with other projects.

Proved: exact replicate (constant profile) energies,
coupling nonnegativity for `kappa >= 0`, coupling zero
exactly when all sites are equal (for `kappa > 0`),
pair averaging does not raise local energy at a midpoint
with `compFpp midpoint >= 0` (via the splitting identity
in `Potential`), exact two-site split energy including
the bond, and constant-profile minimization under an
explicitly stated supporting-line hypothesis at the
constant density together with the mean (zero total
deviation) condition.  Uniqueness is proved in the form:
a tied minimizer under those hypotheses, with
`kappa > 0` and at least one site, has every site equal
to the constant density.

Not proved: that a supporting line exists at any
particular density (that is a convexity input, stated
exactly where used, not derived from `compFpp >= 0` at a
point), existence of minimizers over infinite chains,
or any dynamical stability.  Those remain open.
-/

namespace LeanPool.PreparedStability

public section

/-! ## Rational helpers missing from core -/

/-- Division by a positive rational preserves nonnegativity. -/
theorem ratDiv_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]
  exact Rat.mul_nonneg ha (by
    have h := Rat.inv_pos.mpr hb
    grind)

/-- Cancel a positive factor from an inequality. -/
theorem ratLe_of_mul_le_mul_left {k x y : Rat}
    (hk : 0 < k) (h : k * x ≤ k * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hpos : 0 < k * (x - y) := Rat.mul_pos hk (by grind)
    grind

/-- `C / (k+1) ≤ C / k` for `C >= 0`, `k > 0`. -/
theorem ratDiv_succ_le {C k : Rat} (hC : 0 ≤ C) (hk : 0 < k) :
    C / (k + 1) ≤ C / k := by
  apply ratLe_of_mul_le_mul_left hk
  have e1 : k * (C / k) = C := by grind
  have e2 : (k + 1) * (C / (k + 1)) = C := by grind
  have hnn : 0 ≤ C / (k + 1) := ratDiv_nonneg hC (by grind)
  have hle : k * (C / (k + 1)) ≤ (k + 1) * (C / (k + 1)) :=
    Rat.mul_le_mul_of_nonneg_right (by grind) hnn
  grind

/-! ## Chain energy definitions -/

/-- Sum of compensated local energies over a profile. -/
@[expose] def stabLocal (S0 : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => compF S0 x + stabLocal S0 xs

/-- Adjacent coupling: `(kappa/2) * (next - current)^2`
summed over consecutive pairs. -/
@[expose] def stabCoupling (kappa : Rat) : List Rat → Rat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
      kappa / 2 * ((b - a) * (b - a)) + stabCoupling kappa (b :: rest)

/-- Total finite-chain energy. -/
@[expose] def stabChainEnergy (S0 kappa : Rat) (xs : List Rat) : Rat :=
  stabLocal S0 xs + stabCoupling kappa xs

/-- Sum of site densities. -/
@[expose] def stabSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + stabSum xs

/-- Total deviation from a reference density `y`:
`sum (x - y)`.  Zero exactly when the mean density is
`y` (for a nonempty profile; see `stabDevSum_eq_zero_iff`). -/
@[expose] def stabDevSum (y : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - y) + stabDevSum y xs

theorem stabLocal_nil (S0 : Rat) : stabLocal S0 [] = 0 := rfl

theorem stabLocal_cons (S0 x : Rat) (xs : List Rat) :
    stabLocal S0 (x :: xs) = compF S0 x + stabLocal S0 xs := rfl

theorem stabLocal_singleton (S0 x : Rat) :
    stabLocal S0 [x] = compF S0 x := by
  simp [stabLocal] <;> grind

theorem stabLocal_pair (S0 a b : Rat) :
    stabLocal S0 [a, b] = compF S0 a + compF S0 b := by
  simp [stabLocal] <;> grind

theorem stabCoupling_nil (kappa : Rat) :
    stabCoupling kappa [] = 0 := rfl

theorem stabCoupling_singleton (kappa x : Rat) :
    stabCoupling kappa [x] = 0 := rfl

theorem stabCoupling_pair (kappa a b : Rat) :
    stabCoupling kappa [a, b]
      = kappa / 2 * ((b - a) * (b - a)) := by
  simp [stabCoupling] <;> grind

theorem stabCoupling_cons_cons (kappa a b : Rat) (rest : List Rat) :
    stabCoupling kappa (a :: b :: rest)
      = kappa / 2 * ((b - a) * (b - a))
        + stabCoupling kappa (b :: rest) := rfl

theorem stabChainEnergy_nil (S0 kappa : Rat) :
    stabChainEnergy S0 kappa [] = 0 := by
  simp [stabChainEnergy, stabLocal, stabCoupling] <;> grind

theorem stabChainEnergy_singleton (S0 kappa x : Rat) :
    stabChainEnergy S0 kappa [x] = compF S0 x := by
  simp [stabChainEnergy, stabLocal_singleton,
    stabCoupling_singleton] <;> grind

theorem stabChainEnergy_pair (S0 kappa a b : Rat) :
    stabChainEnergy S0 kappa [a, b]
      = compF S0 a + compF S0 b
        + kappa / 2 * ((b - a) * (b - a)) := by
  simp [stabChainEnergy, stabLocal_pair, stabCoupling_pair] <;> grind

theorem stabChainEnergy_triple (S0 kappa a b c : Rat) :
    stabChainEnergy S0 kappa [a, b, c]
      = compF S0 a + compF S0 b + compF S0 c
        + kappa / 2 * ((b - a) * (b - a))
        + kappa / 2 * ((c - b) * (c - b)) := by
  simp [stabChainEnergy, stabLocal, stabCoupling] <;> grind

/-! ## Append, replicate, sums -/

theorem stabLocal_append (S0 : Rat) (xs ys : List Rat) :
    stabLocal S0 (xs ++ ys) = stabLocal S0 xs + stabLocal S0 ys := by
  induction xs with
  | nil => simp [stabLocal] <;> grind
  | cons x xs ih =>
      simp only [List.cons_append, stabLocal_cons, ih]
      grind

theorem stabSum_append (xs ys : List Rat) :
    stabSum (xs ++ ys) = stabSum xs + stabSum ys := by
  induction xs with
  | nil => simp [stabSum] <;> grind
  | cons x xs ih =>
      show x + stabSum (xs ++ ys) = (x + stabSum xs) + stabSum ys
      rw [ih]; grind

theorem stabDevSum_append (y : Rat) (xs ys : List Rat) :
    stabDevSum y (xs ++ ys)
      = stabDevSum y xs + stabDevSum y ys := by
  induction xs with
  | nil => simp [stabDevSum] <;> grind
  | cons x xs ih =>
      show (x - y) + stabDevSum y (xs ++ ys)
        = ((x - y) + stabDevSum y xs) + stabDevSum y ys
      rw [ih]; grind

theorem stabLocal_replicate (S0 y : Rat) (n : Nat) :
    stabLocal S0 (List.replicate n y) = (n : Rat) * compF S0 y := by
  induction n with
  | zero => simp [stabLocal] <;> grind
  | succ n ih =>
      rw [List.replicate_succ, stabLocal_cons, ih]
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
      rw [hc]; grind

theorem stabSum_replicate (y : Rat) (n : Nat) :
    stabSum (List.replicate n y) = (n : Rat) * y := by
  induction n with
  | zero => simp [stabSum] <;> grind
  | succ n ih =>
      rw [List.replicate_succ]
      show y + stabSum (List.replicate n y) = ((n + 1 : Nat) : Rat) * y
      rw [ih]
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
      rw [hc]; grind

theorem stabDevSum_replicate (y : Rat) (n : Nat) :
    stabDevSum y (List.replicate n y) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ]
      show (y - y) + stabDevSum y (List.replicate n y) = 0
      rw [ih]; grind

theorem stabCoupling_replicate (kappa y : Rat) (n : Nat) :
    stabCoupling kappa (List.replicate n y) = 0 := by
  have key : ∀ n : Nat,
      stabCoupling kappa (List.replicate n y) = 0
        ∧ stabCoupling kappa (y :: List.replicate n y) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
        constructor
        · rw [List.replicate_succ]; exact ih.2
        · rw [List.replicate_succ, stabCoupling_cons_cons, ih.2]
          grind
  exact (key n).1

/-- Constant profile energy is exactly `n` local terms;
the coupling contributes nothing. -/
theorem stabChainEnergy_replicate (S0 kappa y : Rat) (n : Nat) :
    stabChainEnergy S0 kappa (List.replicate n y)
      = (n : Rat) * compF S0 y := by
  simp [stabChainEnergy, stabLocal_replicate,
    stabCoupling_replicate] <;> grind

theorem stabDevSum_eq (y : Rat) (xs : List Rat) :
    stabDevSum y xs = stabSum xs - (xs.length : Rat) * y := by
  induction xs with
  | nil => simp [stabDevSum, stabSum] <;> grind
  | cons x xs ih =>
      show (x - y) + stabDevSum y xs
        = (x + stabSum xs) - ((x :: xs).length : Rat) * y
      rw [ih]
      simp only [List.length_cons]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

theorem stabDevSum_eq_zero_iff (y : Rat) (xs : List Rat) :
    stabDevSum y xs = 0 ↔ stabSum xs = (xs.length : Rat) * y := by
  rw [stabDevSum_eq]; constructor <;> intro h <;> grind

theorem stabDevSum_of_all_eq {y z : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, x = z) :
    stabDevSum y xs = (xs.length : Rat) * (z - y) := by
  induction xs with
  | nil => simp [stabDevSum] <;> grind
  | cons x xs ih =>
      have hx : x = z := h x (by simp)
      have ih' := ih (fun w hw => h w (by simp [hw]))
      show (x - y) + stabDevSum y xs
        = ((x :: xs).length : Rat) * (z - y)
      rw [ih', hx]
      simp only [List.length_cons]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

/-! ## Coupling sign, zero set, kappa dependence -/

theorem stabBondTerm_nonneg {kappa a b : Rat} (hk : 0 ≤ kappa) :
    0 ≤ kappa / 2 * ((b - a) * (b - a)) := by
  have h1 : 0 ≤ kappa / 2 := by grind
  exact Rat.mul_nonneg h1 (sq_nonneg' (b - a))

theorem stabCoupling_nonneg {kappa : Rat} (hk : 0 ≤ kappa)
    (xs : List Rat) : 0 ≤ stabCoupling kappa xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
      cases xs with
      | nil => exact Rat.le_refl
      | cons b rest =>
          rw [stabCoupling_cons_cons]
          exact Rat.add_nonneg (stabBondTerm_nonneg hk) ih

theorem stabChainEnergy_ge_local {S0 kappa : Rat} (hk : 0 ≤ kappa)
    (xs : List Rat) :
    stabLocal S0 xs ≤ stabChainEnergy S0 kappa xs := by
  unfold stabChainEnergy
  have := stabCoupling_nonneg hk xs
  grind

/-- Coupling zero (for `kappa > 0`) iff every two sites
are equal.  Both directions are proved; the forward
direction is the uniqueness input for minimizers. -/
theorem stabCoupling_eq_zero_iff {kappa : Rat} (hk : 0 < kappa)
    (xs : List Rat) :
    stabCoupling kappa xs = 0
      ↔ ∀ x ∈ xs, ∀ z ∈ xs, x = z := by
  induction xs with
  | nil =>
      constructor
      · intro _ x hx; simp at hx
      · intro _; rfl
  | cons a xs ih =>
      cases xs with
      | nil =>
          constructor
          · intro _ x hx z hz
            simp at hx hz; rw [hx, hz]
          · intro _; rfl
      | cons b rest =>
          rw [stabCoupling_cons_cons]
          constructor
          · intro h
            have hb := stabBondTerm_nonneg (show 0 ≤ kappa by grind)
              (a := a) (b := b)
            have hc := stabCoupling_nonneg (show 0 ≤ kappa by grind)
              (b :: rest)
            have hbond : kappa / 2 * ((b - a) * (b - a)) = 0 := by grind
            have hrest : stabCoupling kappa (b :: rest) = 0 := by grind
            have hab : a = b := by
              have hsq : (b - a) * (b - a) = 0 := by
                by_cases hs : (b - a) * (b - a) = 0
                · exact hs
                · have hpos : 0 < kappa / 2 * ((b - a) * (b - a)) :=
                    Rat.mul_pos (by grind)
                      (by have := sq_nonneg' (b - a); grind)
                  grind
              grind
            have hall := ih.mp hrest
            intro x hx z hz
            simp only [List.mem_cons] at hx hz
            rcases hx with rfl | hx <;> rcases hz with rfl | hz
            · rfl
            · exact hab.trans
                (hall b (by simp) z (List.mem_cons.mpr hz))
            · exact (hab.trans
                (hall b (by simp) x (List.mem_cons.mpr hx))).symm
            · exact hall x (List.mem_cons.mpr hx)
                z (List.mem_cons.mpr hz)
          · intro h
            have hab : a = b :=
              h a (by simp) b (by simp)
            have hrest : stabCoupling kappa (b :: rest) = 0 :=
              ih.mpr (fun x hx z hz =>
                h x (by simp [hx]) z (by simp [hz]))
            rw [hrest, ← hab]; grind

/-- A nonconstant profile pays strictly positive coupling. -/
theorem stabCoupling_pos_of_exists_ne {kappa : Rat} (hk : 0 < kappa)
    {xs : List Rat} (h : ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b) :
    0 < stabCoupling kappa xs := by
  have hnn := stabCoupling_nonneg (show 0 ≤ kappa by grind) xs
  by_cases hz : stabCoupling kappa xs = 0
  · obtain ⟨a, ha, b, hb, hab⟩ := h
    exact absurd ((stabCoupling_eq_zero_iff hk xs).mp hz a ha b hb) hab
  · grind

theorem stabCoupling_kappa_zero (xs : List Rat) :
    stabCoupling 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b rest =>
          rw [stabCoupling_cons_cons, ih]; grind

theorem stabCoupling_smul_kappa (c kappa : Rat) (xs : List Rat) :
    stabCoupling (c * kappa) xs = c * stabCoupling kappa xs := by
  induction xs with
  | nil => simp [stabCoupling] <;> grind
  | cons a xs ih =>
      cases xs with
      | nil => simp [stabCoupling] <;> grind
      | cons b rest =>
          rw [stabCoupling_cons_cons, stabCoupling_cons_cons, ih]
          grind

theorem stabCoupling_add_kappa (k1 k2 : Rat) (xs : List Rat) :
    stabCoupling (k1 + k2) xs
      = stabCoupling k1 xs + stabCoupling k2 xs := by
  induction xs with
  | nil => simp [stabCoupling] <;> grind
  | cons a xs ih =>
      cases xs with
      | nil => simp [stabCoupling] <;> grind
      | cons b rest =>
          rw [stabCoupling_cons_cons, stabCoupling_cons_cons,
            stabCoupling_cons_cons, ih]
          grind

theorem stabCoupling_mono_kappa {k1 k2 : Rat} (h : k1 ≤ k2)
    (xs : List Rat) :
    stabCoupling k1 xs ≤ stabCoupling k2 xs := by
  have e : k2 = k1 + (k2 - k1) := by grind
  have hadd := stabCoupling_add_kappa k1 (k2 - k1) xs
  rw [← e] at hadd
  have hnn := stabCoupling_nonneg (show 0 ≤ k2 - k1 by grind) xs
  grind

theorem stabChainEnergy_mono_kappa {S0 k1 k2 : Rat} (h : k1 ≤ k2)
    (xs : List Rat) :
    stabChainEnergy S0 k1 xs ≤ stabChainEnergy S0 k2 xs := by
  unfold stabChainEnergy
  have := stabCoupling_mono_kappa h xs
  grind

theorem stabChainEnergy_kappa_zero (S0 : Rat) (xs : List Rat) :
    stabChainEnergy S0 0 xs = stabLocal S0 xs := by
  simp [stabChainEnergy, stabCoupling_kappa_zero] <;> grind

/-! ## Local bounds and preparation shift -/

theorem stabLocal_le_of_forall_le {S0 M : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, compF S0 x ≤ M) :
    stabLocal S0 xs ≤ (xs.length : Rat) * M := by
  induction xs with
  | nil => simp [stabLocal] <;> grind
  | cons x xs ih =>
      have hx := h x (by simp)
      have ih' := ih (fun w hw => h w (by simp [hw]))
      rw [stabLocal_cons]
      simp only [List.length_cons]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

theorem stabLocal_ge_of_forall_ge {S0 M : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, M ≤ compF S0 x) :
    (xs.length : Rat) * M ≤ stabLocal S0 xs := by
  induction xs with
  | nil => simp [stabLocal] <;> grind
  | cons x xs ih =>
      have hx := h x (by simp)
      have ih' := ih (fun w hw => h w (by simp [hw]))
      rw [stabLocal_cons]
      simp only [List.length_cons]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

/-- Changing the prepared total `S0` shifts every site
energy by the same constant; profile comparisons at
fixed length are unaffected. -/
theorem compF_shift (S0 T y : Rat) :
    compF S0 y = compF T y + (S0 * S0 - T * T) / 4 := by
  unfold compF LeanPool.DensityGradient.compF; grind

theorem stabLocal_shift (S0 T : Rat) (xs : List Rat) :
    stabLocal S0 xs
      = stabLocal T xs + (xs.length : Rat) * ((S0 * S0 - T * T) / 4) := by
  induction xs with
  | nil => simp [stabLocal] <;> grind
  | cons x xs ih =>
      rw [stabLocal_cons, stabLocal_cons, ih, compF_shift]
      simp only [List.length_cons]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]
      generalize (S0 * S0 - T * T) / 4 = Q
      generalize (xs.length : Rat) = n
      generalize compF T x = F
      generalize stabLocal T xs = L
      grind

theorem stabChainEnergy_shift (S0 T kappa : Rat) (xs : List Rat) :
    stabChainEnergy S0 kappa xs
      = stabChainEnergy T kappa xs
        + (xs.length : Rat) * ((S0 * S0 - T * T) / 4) := by
  unfold stabChainEnergy
  rw [stabLocal_shift]
  generalize (S0 * S0 - T * T) / 4 = Q
  generalize (xs.length : Rat) = n
  generalize stabLocal T xs = L
  generalize stabCoupling kappa xs = C
  grind

/-! ## Pair averaging and two-site splitting on the chain -/

/-- Averaging two adjacent sites does not raise their
combined local energy when `compFpp` at the midpoint is
nonnegative.  This is the splitting identity read
backwards, with half-difference `d = (b - a) / 2`. -/
theorem stabPairAveraging_local {S0 a b : Rat}
    (h : 0 ≤ compFpp ((a + b) / 2)) :
    compF S0 ((a + b) / 2) + compF S0 ((a + b) / 2)
      ≤ compF S0 a + compF S0 b := by
  have hsplit := splitting_stable (S0 := S0) (y := (a + b) / 2)
    (d := (b - a) / 2) h
  have e1 : (a + b) / 2 + (b - a) / 2 = b := by grind
  have e2 : (a + b) / 2 - (b - a) / 2 = a := by grind
  rw [e1, e2] at hsplit
  grind

theorem stabPairAveraging_local_low {S0 a b : Rat}
    (h : (a + b) / 2 ≤ 177) :
    compF S0 ((a + b) / 2) + compF S0 ((a + b) / 2)
      ≤ compF S0 a + compF S0 b :=
  stabPairAveraging_local (by
    have := compFpp_pos_low h; grind)

theorem stabPairAveraging_local_high {S0 a b : Rat}
    (h : 545 ≤ (a + b) / 2) :
    compF S0 ((a + b) / 2) + compF S0 ((a + b) / 2)
      ≤ compF S0 a + compF S0 b :=
  stabPairAveraging_local (by
    have := compFpp_pos_high h; grind)

/-- Averaging an isolated two-site chain does not raise
total energy: local part by the midpoint condition, and
the averaged bond is zero while the original bond is
nonnegative for `kappa >= 0`. -/
theorem stabPairAveraging_energy {S0 kappa a b : Rat}
    (hk : 0 ≤ kappa) (h : 0 ≤ compFpp ((a + b) / 2)) :
    stabChainEnergy S0 kappa [(a + b) / 2, (a + b) / 2]
      ≤ stabChainEnergy S0 kappa [a, b] := by
  rw [stabChainEnergy_pair, stabChainEnergy_pair]
  have hloc := stabPairAveraging_local (S0 := S0) h
  have hbond := stabBondTerm_nonneg hk (a := a) (b := b)
  grind

/-- Exact split-pair excess on the chain: local splitting
excess plus the bond `2 * kappa * d^2` between `y+d`
and `y-d`. -/
theorem stabSplitPair_excess (S0 kappa y d : Rat) :
    stabChainEnergy S0 kappa [y + d, y - d]
      - stabChainEnergy S0 kappa [y, y]
    = compFpp y * (d * d)
      + (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
        / (2 * 19 ^ 8)
      + 2 * kappa * (d * d) := by
  rw [stabChainEnergy_pair, stabChainEnergy_pair]
  have hid := splitting_identity S0 y d
  generalize compF S0 (y + d) = A at hid ⊢
  generalize compF S0 (y - d) = B at hid ⊢
  generalize compF S0 y = C at hid ⊢
  generalize compFpp y * (d * d) = M at hid ⊢
  generalize (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
    / (2 * 19 ^ 8) = R at hid ⊢
  grind

/-- Coupling stabilizes the split pair as soon as
`2 * kappa >= -compFpp y`, even inside the concave band:
the remainder is nonnegative, so this threshold is
sufficient at every split size `d`. -/
theorem stabSplitPair_stable_of_kappa {S0 kappa y d : Rat}
    (h : -compFpp y ≤ 2 * kappa) :
    stabChainEnergy S0 kappa [y, y]
      ≤ stabChainEnergy S0 kappa [y + d, y - d] := by
  have hex := stabSplitPair_excess S0 kappa y d
  have hr := splitting_remainder_nonneg y d
  have hm : 0 ≤ (compFpp y + 2 * kappa) * (d * d) :=
    Rat.mul_nonneg (by grind) (sq_nonneg' d)
  generalize stabChainEnergy S0 kappa [y + d, y - d] = A at hex ⊢
  generalize stabChainEnergy S0 kappa [y, y] = B at hex ⊢
  generalize (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
    / (2 * 19 ^ 8) = R at hex hr
  grind

theorem stabSplitPair_stable_convex {S0 kappa y d : Rat}
    (hk : 0 ≤ kappa) (h : 0 ≤ compFpp y) :
    stabChainEnergy S0 kappa [y, y]
      ≤ stabChainEnergy S0 kappa [y + d, y - d] :=
  stabSplitPair_stable_of_kappa (by grind)

/-- Conversely, splitting still wins on the chain when
remainder plus bond are beaten by the concave term. -/
theorem stabSplitPair_unstable {S0 kappa y d : Rat}
    (h : (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
          / (2 * 19 ^ 8) + 2 * kappa * (d * d)
        < -compFpp y * (d * d)) :
    stabChainEnergy S0 kappa [y + d, y - d]
      < stabChainEnergy S0 kappa [y, y] := by
  have hex := stabSplitPair_excess S0 kappa y d
  have hlt : stabChainEnergy S0 kappa [y + d, y - d]
      - stabChainEnergy S0 kappa [y, y] < 0 := by
    rw [hex]
    generalize compFpp y = q at h ⊢
    generalize d * d = u at h ⊢
    generalize (15 * (y - 361) ^ 2 * (d * d) ^ 2 + (d * d) ^ 3)
      / (2 * 19 ^ 8) = R at h ⊢
    grind
  generalize stabChainEnergy S0 kappa [y + d, y - d] = A at hlt ⊢
  generalize stabChainEnergy S0 kappa [y, y] = B at hlt ⊢
  grind

/-! ## Constant-profile minimization -/

/-- Supporting-line bound summed over a profile.  The
hypothesis is exact: at every site present,
`compF S0 y + s * (x - y) <= compF S0 x`. -/
theorem stabLocal_ge_supporting {S0 y s : Rat} {xs : List Rat}
    (h : ∀ x ∈ xs, compF S0 y + s * (x - y) ≤ compF S0 x) :
    (xs.length : Rat) * compF S0 y + s * stabDevSum y xs
      ≤ stabLocal S0 xs := by
  induction xs with
  | nil => simp [stabLocal, stabDevSum] <;> grind
  | cons x xs ih =>
      have hx := h x (by simp)
      have ih' := ih (fun w hw => h w (by simp [hw]))
      rw [stabLocal_cons]
      show (↑(x :: xs).length) * compF S0 y
          + s * ((x - y) + stabDevSum y xs)
        ≤ compF S0 x + stabLocal S0 xs
      simp only [List.length_cons]
      have hc : ((xs.length + 1 : Nat) : Rat)
          = (xs.length : Rat) + 1 := by grind
      rw [hc]; grind

/-- Constant profile minimizes chain energy among
profiles with the same length and same mean density
`y`, provided a supporting line at `y` bounds `compF`
below at every site present and `kappa >= 0`. -/
theorem stabConstant_minimizer {S0 kappa y s : Rat} {xs : List Rat}
    (hk : 0 ≤ kappa)
    (hsupp : ∀ x ∈ xs, compF S0 y + s * (x - y) ≤ compF S0 x)
    (hmean : stabDevSum y xs = 0) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      ≤ stabChainEnergy S0 kappa xs := by
  rw [stabChainEnergy_replicate]
  unfold stabChainEnergy
  have hloc := stabLocal_ge_supporting hsupp
  rw [hmean] at hloc
  have hcou := stabCoupling_nonneg hk xs
  grind

/-- Pointwise version: if `y` minimizes `compF` at every
site present, no mean condition is needed. -/
theorem stabConstant_minimizer_pointwise {S0 kappa y : Rat}
    {xs : List Rat} (hk : 0 ≤ kappa)
    (h : ∀ x ∈ xs, compF S0 y ≤ compF S0 x) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      ≤ stabChainEnergy S0 kappa xs := by
  rw [stabChainEnergy_replicate]
  unfold stabChainEnergy
  have hloc := stabLocal_ge_of_forall_ge h
  have hcou := stabCoupling_nonneg hk xs
  grind

/-- Strict version: under the supporting-line and mean
hypotheses, a profile containing two distinct sites has
strictly higher energy than the constant profile when
`kappa > 0`, because its coupling is strictly positive. -/
theorem stabConstant_strict_of_exists_ne {S0 kappa y s : Rat}
    {xs : List Rat} (hk : 0 < kappa)
    (hsupp : ∀ x ∈ xs, compF S0 y + s * (x - y) ≤ compF S0 x)
    (hmean : stabDevSum y xs = 0)
    (hne : ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      < stabChainEnergy S0 kappa xs := by
  rw [stabChainEnergy_replicate]
  unfold stabChainEnergy
  have hloc := stabLocal_ge_supporting hsupp
  rw [hmean] at hloc
  have hcou := stabCoupling_pos_of_exists_ne hk hne
  grind

/-- Uniqueness, tied-minimizer form: under the
supporting-line and mean hypotheses with `kappa > 0`,
any nonempty profile whose energy is at most the
constant profile's energy is identically `y`. -/
theorem stabConstant_unique {S0 kappa y s : Rat} {xs : List Rat}
    (hk : 0 < kappa)
    (hsupp : ∀ x ∈ xs, compF S0 y + s * (x - y) ≤ compF S0 x)
    (hmean : stabDevSum y xs = 0)
    (hne : xs ≠ [])
    (htie : stabChainEnergy S0 kappa xs
      ≤ stabChainEnergy S0 kappa (List.replicate xs.length y)) :
    ∀ x ∈ xs, x = y := by
  rw [stabChainEnergy_replicate] at htie
  have hloc := stabLocal_ge_supporting hsupp
  rw [hmean] at hloc
  have hcou_nn := stabCoupling_nonneg (show 0 ≤ kappa by grind) xs
  have hcou : stabCoupling kappa xs = 0 := by
    unfold stabChainEnergy at htie
    grind
  have hall := (stabCoupling_eq_zero_iff hk xs).mp hcou
  obtain ⟨z, hz⟩ : ∃ z, z ∈ xs := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a rest => exact ⟨a, by simp⟩
  have hdev := stabDevSum_of_all_eq (y := y) (z := z)
    (fun x hx => hall x hx z hz)
  rw [hmean] at hdev
  have hlen : (0 : Rat) < xs.length := by
    have h1 : 1 ≤ xs.length := by
      cases xs with
      | nil => exact absurd rfl hne
      | cons a rest => simp
    have h2 : (1 : Rat) ≤ xs.length := by exact_mod_cast h1
    grind
  have hzy : z = y := by
    by_cases hzz : z - y = 0
    · grind
    · have hpos : (xs.length : Rat) * (z - y) ≠ 0 := by
        intro hzero
        have := ratLe_of_mul_le_mul_left hlen
          (show (xs.length : Rat) * (z - y)
            ≤ (xs.length : Rat) * 0 by grind)
        have := ratLe_of_mul_le_mul_left hlen
          (show (xs.length : Rat) * 0
            ≤ (xs.length : Rat) * (z - y) by grind)
        grind
      exact absurd hdev.symm hpos
  intro x hx
  exact (hall x hx z hz).trans hzy

end

end LeanPool.PreparedStability
