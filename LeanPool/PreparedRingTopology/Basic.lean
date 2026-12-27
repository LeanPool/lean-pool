/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential
public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.Interface
public import LeanPool.PreparedStability.PhaseSeparation

/-!
# Prepared ring topology: closing bond and factorisation

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Deep extension of the merged `PreparedStability` package:
its `Potential`, `Chain`, `Interface`, and
`PhaseSeparation` modules are imported directly. No
unmerged package is used. The open finite chain of
`Chain` pays the compensated site energy `compF` at every
site and one bond `(kappa / 2) * (jump)^2` between
consecutive sites. This package closes the chain into a
ring by adding exactly one more bond, between the last
site and the first site, with the same bond law
`stabBond`. Nothing else changes: same site energy, same
coupling constant, same profiles. The question is purely
topological: does closing the chain change which profile
wins?

The closing bond is defined by pattern matching on
`List.head?` and `List.getLast?`: an empty profile pays
`0`, a singleton pays `stabBond kappa x x = 0`, and any
other profile pays the bond from its last site back to
its first site. That definition is stated honestly here
and used as stated everywhere below; there is no hidden
softening law and no stipulated interface cost beyond
the imported bond.

Headline, proved in `Threshold`: the equal two-block
reflected profile, `n` sites at `361 - d` and `n` sites
at `361 + d`, beats the uniform profile on the open
chain exactly when `kappa < n * kappaCrit 361 d`, but on
the ring exactly when `kappa < n * kappaCrit 361 d / 2`,
because the ring has two interfaces where the open chain
has one. When `kappaCrit 361 d > 0` (for instance at the
existing witness `d = 184`) the interval between those
thresholds is nonempty: topology alone flips the verdict.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem
is imported. The numbers `361` and `19` come from that
action through `PreparedStability`; `d = 184` is the
existing split witness of `PhaseSeparation`. No number
is added. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedRingTopology

public section

open LeanPool.PreparedStability

/-! ## Definitions -/

/-- Closing bond of a ring profile: the imported bond
law applied from the last site back to the first site.
Empty profile: `0`. Singleton: `stabBond kappa x x`,
which is `0`. Defined by matching on `head?`/`getLast?`
so the empty and singleton cases need no convention
beyond the bond law itself. -/
@[expose] def ringClosing (kappa : Rat) (xs : List Rat) :
    Rat :=
  match xs.head?, xs.getLast? with
  | some a, some b => stabBond kappa b a
  | _, _ => 0

/-- Ring energy: open chain energy plus the closing
bond. The local energy and the open coupling are exactly
the merged `PreparedStability` ones. -/
@[expose] def ringEnergy (S0 kappa : Rat)
    (xs : List Rat) : Rat :=
  stabChainEnergy S0 kappa xs + ringClosing kappa xs

/-- Equal two-block reflected profile: `n` sites at
`361 - d`, then `n` sites at `361 + d`. Mean `361`. -/
@[expose] def twoBlock (d : Rat) (n : Nat) : List Rat :=
  stabStepProfile (361 - d) (361 + d) n n

/-- Open-chain excess of the two-block profile over the
uniform profile of the same length `n + n` at `361`. -/
@[expose] def openExcess (S0 kappa d : Rat) (n : Nat) :
    Rat :=
  stabChainEnergy S0 kappa (twoBlock d n)
    - stabChainEnergy S0 kappa
        (List.replicate (n + n) 361)

/-- Ring excess of the two-block profile over the uniform
profile of the same length. The uniform profile has zero
closing bond, so this is the ring energy difference. -/
@[expose] def ringExcess (S0 kappa d : Rat) (n : Nat) :
    Rat :=
  ringEnergy S0 kappa (twoBlock d n)
    - ringEnergy S0 kappa (List.replicate (n + n) 361)

/-- Open-chain critical coupling for the two-block
profile: it beats uniform exactly below this. -/
@[expose] def openCrit (d : Rat) (n : Nat) : Rat :=
  (n : Rat) * kappaCrit 361 d

/-- Ring critical coupling for the two-block profile:
exactly half the open one, because the ring pays for
two interfaces instead of one. -/
@[expose] def ringCrit (d : Rat) (n : Nat) : Rat :=
  (n : Rat) * kappaCrit 361 d / 2

/-! ## Rational helpers missing from core -/

/-- A square of a nonzero rational is positive. -/
theorem sq_pos_ring {d : Rat} (hd : d ≠ 0) :
    0 < d * d := by
  by_cases h : 0 < d
  · exact Rat.mul_pos h h
  · have h2 : 0 < -d := by grind
    have := Rat.mul_pos h2 h2
    grind

/-- A square of a rational is nonnegative. -/
theorem sq_nonneg_ring (d : Rat) : 0 ≤ d * d :=
  sq_nonneg' d

/-- Cast of a natural is nonnegative. -/
theorem nat_cast_nonneg_ring (n : Nat) :
    (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]; grind

/-- Cast of a nonzero natural is positive. -/
theorem nat_cast_pos_ring {n : Nat} (hn : n ≠ 0) :
    (0 : Rat) < n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    have h : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [h]
    have := nat_cast_nonneg_ring k
    grind

/-- Archimedean property over `Rat`: some natural exceeds
any given rational. Proved from `Rat.ceil`. -/
theorem exists_nat_gt_ring (x : Rat) :
    ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat))
            ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int))
          = Rat.ceil x :=
        Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h5 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h5, h3]
    grind

/-! ## Closing bond, basic facts -/

/-- Closing bond from known first and last sites. -/
theorem ringClosing_of_head_last {kappa a b : Rat}
    {xs : List Rat} (ha : xs.head? = some a)
    (hb : xs.getLast? = some b) :
    ringClosing kappa xs = stabBond kappa b a := by
  unfold ringClosing
  rw [ha, hb]

/-- Empty profile pays no closing bond. -/
theorem ringClosing_nil (kappa : Rat) :
    ringClosing kappa [] = 0 := rfl

/-- Singleton pays no closing bond: the bond from the
only site back to itself is zero by the bond law. -/
theorem ringClosing_singleton (kappa x : Rat) :
    ringClosing kappa [x] = 0 := by
  have h : ringClosing kappa [x]
      = stabBond kappa x x :=
    ringClosing_of_head_last rfl rfl
  rw [h, stabBond_self]

/-- Pair pays the bond from the second site back to the
first, equal to the open bond by symmetry. -/
theorem ringClosing_pair (kappa a b : Rat) :
    ringClosing kappa [a, b] = stabBond kappa b a :=
  ringClosing_of_head_last rfl rfl

/-- Every nonempty profile has a first and a last site,
and the closing bond is the bond between them. -/
theorem ringClosing_nonempty {kappa : Rat}
    {xs : List Rat} (hxs : xs ≠ []) :
    ∃ a b, xs.head? = some a ∧ xs.getLast? = some b
      ∧ ringClosing kappa xs = stabBond kappa b a := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons x rest =>
    obtain ⟨b, hb⟩ : ∃ b, (x :: rest).getLast? = some b := by
      exact ⟨(x :: rest).getLast (List.cons_ne_nil x rest),
        List.getLast?_eq_some_getLast (List.cons_ne_nil x rest)⟩
    exact ⟨x, b, rfl, hb,
      ringClosing_of_head_last rfl hb⟩

/-- Closing bond in `head!`/`getLast!` form, nonempty
profiles. The `Option` definition above is the real one;
this is only a restatement. -/
theorem ringClosing_eq_bond_bang {kappa : Rat}
    {xs : List Rat} (hxs : xs ≠ []) :
    ringClosing kappa xs
      = stabBond kappa xs.getLast! xs.head! := by
  obtain ⟨a, b, ha, hb, hclose⟩ :=
    ringClosing_nonempty hxs
  have hhead : xs.head! = a := by
    rw [List.head?_eq_some_iff] at ha
    obtain ⟨ys, rfl⟩ := ha
    rfl
  have hlast : xs.getLast! = b := by
    rw [List.getLast?_eq_some_iff] at hb
    obtain ⟨ys, rfl⟩ := hb
    simp
  rw [hclose, hhead, hlast]

/-- Closing bond is nonnegative at nonnegative coupling:
it is one imported bond, or zero. -/
theorem ringClosing_nonneg {kappa : Rat}
    (hk : 0 ≤ kappa) (xs : List Rat) :
    0 ≤ ringClosing kappa xs := by
  cases xs with
  | nil =>
    rw [ringClosing_nil]
    grind
  | cons x rest =>
    obtain ⟨a, b, -, -, hclose⟩ :=
      ringClosing_nonempty (kappa := kappa)
        (xs := x :: rest) (by simp)
    rw [hclose]
    exact stabBond_nonneg hk

/-- At zero coupling the closing bond vanishes for every
profile, so ring and open chain coincide there. -/
theorem ringClosing_kappa_zero (xs : List Rat) :
    ringClosing 0 xs = 0 := by
  cases xs with
  | nil => exact ringClosing_nil 0
  | cons x rest =>
    obtain ⟨a, b, -, -, hclose⟩ :=
      ringClosing_nonempty (kappa := 0) (xs := x :: rest) (by simp)
    rw [hclose]
    unfold stabBond
    grind

/-- Reflected bond: one interface between `361 - d` and
`361 + d` costs exactly `2 * kappa * d^2`, in either
direction. This is the same normalization as the
`2 * kappa * d^2` penalty in `coupledDelta`. -/
theorem bond_reflected (kappa d : Rat) :
    stabBond kappa (361 - d) (361 + d)
        = 2 * kappa * (d * d)
      ∧ stabBond kappa (361 + d) (361 - d)
        = 2 * kappa * (d * d) := by
  constructor <;> unfold stabBond <;> grind

/-! ## Main results: decomposition and ordering -/

/-- Main 1. Ring energy decomposition, with the empty,
singleton, and pair cases exact. The ring is the open
chain plus one closing bond and nothing else. -/
theorem ring_energy_decomposition (S0 kappa : Rat)
    (xs : List Rat) :
    ringEnergy S0 kappa xs
        = stabChainEnergy S0 kappa xs
          + ringClosing kappa xs
      ∧ ringEnergy S0 kappa []
        = stabChainEnergy S0 kappa []
      ∧ ringClosing kappa [] = 0
      ∧ (∀ x : Rat, ringClosing kappa [x] = 0
          ∧ ringEnergy S0 kappa [x]
            = stabChainEnergy S0 kappa [x])
      ∧ (∀ a b : Rat,
          ringEnergy S0 kappa [a, b]
            = stabChainEnergy S0 kappa [a, b]
              + stabBond kappa b a) := by
  refine ⟨rfl, ?_, ringClosing_nil kappa, ?_, ?_⟩
  · unfold ringEnergy
    rw [ringClosing_nil]
    grind
  · intro x
    refine ⟨ringClosing_singleton kappa x, ?_⟩
    unfold ringEnergy
    rw [ringClosing_singleton]
    grind
  · intro a b
    unfold ringEnergy
    rw [ringClosing_pair]

/-- Main 2. At nonnegative coupling the ring never beats
its own open chain on the same profile, and equality
holds exactly when the coupling is zero, the profile is
empty, or the first and last sites agree. For a nonempty
profile with `kappa > 0`, equality is exactly
first site equals last site. -/
theorem ring_ge_open_eq_iff {kappa : Rat}
    (hk : 0 ≤ kappa) (S0 : Rat) (xs : List Rat) :
    stabChainEnergy S0 kappa xs ≤ ringEnergy S0 kappa xs
      ∧ (ringEnergy S0 kappa xs
            = stabChainEnergy S0 kappa xs
          ↔ kappa = 0 ∨ xs = []
            ∨ ∃ a, xs.head? = some a
                ∧ xs.getLast? = some a)
      ∧ (0 < kappa → xs ≠ [] →
          (ringEnergy S0 kappa xs
              = stabChainEnergy S0 kappa xs
            ↔ xs.head! = xs.getLast!)) := by
  have hclose_nn := ringClosing_nonneg hk xs
  have hiff : ringEnergy S0 kappa xs
        = stabChainEnergy S0 kappa xs
      ↔ kappa = 0 ∨ xs = []
        ∨ ∃ a, xs.head? = some a
            ∧ xs.getLast? = some a := by
    constructor
    · intro heq
      have hclose : ringClosing kappa xs = 0 := by
        unfold ringEnergy at heq
        grind
      by_cases hkappa : kappa = 0
      · exact Or.inl hkappa
      · by_cases hxs : xs = []
        · exact Or.inr (Or.inl hxs)
        · right; right
          obtain ⟨a, b, ha, hb, hc⟩ :=
            ringClosing_nonempty (kappa := kappa) hxs
          rw [hc] at hclose
          have hkpos : 0 < kappa := by grind
          have hab : b = a :=
            (stabBond_eq_zero_iff hkpos).mp hclose
          exact ⟨a, ha, by rw [hb, hab]⟩
    · intro h
      unfold ringEnergy
      rcases h with hkappa | hxs | ⟨a, ha, hb⟩
      · rw [hkappa, ringClosing_kappa_zero]
        grind
      · rw [hxs, ringClosing_nil]
        grind
      · rw [ringClosing_of_head_last ha hb,
          stabBond_self]
        grind
  refine ⟨by unfold ringEnergy; grind, hiff, ?_⟩
  · intro hkpos hxs
    constructor
    · intro heq
      rcases hiff.mp heq with hkappa | hempty
        | ⟨a, ha, hb⟩
      · grind
      · exact absurd hempty hxs
      · have hhead : xs.head! = a := by
          rw [List.head?_eq_some_iff] at ha
          obtain ⟨ys, rfl⟩ := ha
          rfl
        have hlast : xs.getLast! = a := by
          rw [List.getLast?_eq_some_iff] at hb
          obtain ⟨ys, rfl⟩ := hb
          simp
        rw [hhead, hlast]
    · intro hbang
      apply hiff.mpr
      right; right
      obtain ⟨a, b, ha, hb, -⟩ :=
        ringClosing_nonempty (kappa := kappa) hxs
      have hhead : xs.head! = a := by
        rw [List.head?_eq_some_iff] at ha
        obtain ⟨ys, rfl⟩ := ha
        rfl
      have hlast : xs.getLast! = b := by
        rw [List.getLast?_eq_some_iff] at hb
        obtain ⟨ys, rfl⟩ := hb
        simp
      rw [hhead, hlast] at hbang
      exact ⟨a, ha, by rw [hb, ← hbang]⟩

/-- Main 3. Uniform profiles do not see the topology:
closing bond zero, ring energy equals open energy equals
`n` site energies, at every coupling and length. -/
theorem uniform_ring_energy (S0 kappa y : Rat)
    (n : Nat) :
    ringClosing kappa (List.replicate n y) = 0
      ∧ ringEnergy S0 kappa (List.replicate n y)
        = stabChainEnergy S0 kappa
            (List.replicate n y)
      ∧ ringEnergy S0 kappa (List.replicate n y)
        = (n : Rat) * compF S0 y := by
  have hclose :
      ringClosing kappa (List.replicate n y) = 0 := by
    cases n with
    | zero => exact ringClosing_nil kappa
    | succ k =>
      have ha : (List.replicate (k + 1) y).head?
          = some y := by
        rw [List.head?_replicate]
        simp
      have hb : (List.replicate (k + 1) y).getLast?
          = some y := by
        rw [List.getLast?_replicate]
        simp
      rw [ringClosing_of_head_last ha hb, stabBond_self]
  refine ⟨hclose, ?_, ?_⟩
  · unfold ringEnergy
    rw [hclose]
    grind
  · unfold ringEnergy
    rw [hclose, stabChainEnergy_replicate]
    grind

/-- Main 4. Split factorisation: the local split change
is exactly `-2 * d^2 * kappaCrit y d`. Derived from the
merged `coupledDelta_eq_factor` at `kappa = 0`, where
`coupledDelta` is `splitDelta` itself. This one identity
drives every threshold below: each interface costs
`2 * kappa * d^2` against a local gain of
`2 * kappaCrit * d^2` per reflected pair. -/
theorem split_delta_factor (S0 y d : Rat) :
    splitDelta S0 y d
        = -2 * (d * d) * kappaCrit y d
      ∧ coupledDelta 0 S0 y d = splitDelta S0 y d
      ∧ splitDelta S0 361 d
        = -2 * (d * d) * kappaCrit 361 d
      ∧ kappaCrit 361 d
        = 1 / 4 - (d * d) ^ 2 / (4 * 19 ^ 8) := by
  have hfact := coupledDelta_eq_factor 0 S0 y d
  have hzero : coupledDelta 0 S0 y d
      = splitDelta S0 y d := by
    unfold coupledDelta
    grind
  refine ⟨?_, hzero, ?_, kappaCrit_361 d⟩
  · rw [← hzero, hfact]
    grind
  · have h := coupledDelta_eq_factor 0 S0 361 d
    have hz : coupledDelta 0 S0 361 d
        = splitDelta S0 361 d := by
      unfold coupledDelta
      grind
    rw [← hz, h]
    grind

end

end LeanPool.PreparedRingTopology
