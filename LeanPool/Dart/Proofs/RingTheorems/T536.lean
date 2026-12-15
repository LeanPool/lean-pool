/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P23.Def
public import LeanPool.Dart.RingProperties.P64.Def
public import LeanPool.Dart.Proofs.RingProperties.P143.Def
public import LeanPool.Dart.Proofs.RingProperties.P171.Def
public import LeanPool.Dart.Proofs.Completion.LinearCompactComplete

/-! # Database of Ring Theory logic entry 000536 -/

@[expose] public section

universe u

namespace DartLean

open IsLocalRing

variable {R : Type u} [Ring R]

/-- A commutative Noetherian local ring that is linearly compact (in the discrete sense of
`P170`) is `m`-adically complete.

*Hausdorff* is the Krull intersection theorem (`Ideal.iInf_pow_eq_bot_of_isLocalRing`) and does
not use linear compactness.  *Precompleteness* is a direct application of linear compactness to
the countable system of congruences `x ≡ f n  [mod m ^ n]` attached to a Cauchy sequence `f`:
that system is finitely solvable (`f N` for `N` the largest index of the finite subsystem
solves it, by the Cauchy condition), so it has a global solution, which is exactly a limit
of `f`. -/
private theorem isAdicComplete_of_linearlyCompact {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hlc : P170.left R) : IsAdicComplete (maximalIdeal R) R := by
  have hsmul : ∀ (n : ℕ) (x : R), x ∈ (maximalIdeal R ^ n • (⊤ : Submodule R R)) ↔
      x ∈ maximalIdeal R ^ n := by
    intro n x
    simp only [smul_eq_mul, ← Ideal.one_eq_top, mul_one]
  have haus : IsHausdorff (maximalIdeal R) R := by
    refine ⟨fun x hx ↦ ?_⟩
    have hbot : ⨅ n : ℕ, maximalIdeal R ^ n = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top
    have hmem : x ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
      refine Ideal.mem_iInf.mpr fun n ↦ ?_
      have h := (SModEq.sub_mem ..).mp (hx n)
      rw [sub_zero] at h
      exact (hsmul n x).mp h
    rw [hbot] at hmem
    simpa using hmem
  have prec : IsPrecomplete (maximalIdeal R) R := by
    refine ⟨fun f hf ↦ ?_⟩
    have hfin : ∀ s : Finset (ULift.{u} ℕ), ∃ x : R,
        ∀ i ∈ s, x - f i.down ∈ maximalIdeal R ^ i.down := by
      intro s
      refine ⟨f (s.sup ULift.down), fun i hi ↦ ?_⟩
      have hle : i.down ≤ s.sup ULift.down := Finset.le_sup (f := ULift.down) hi
      have h1 := (SModEq.sub_mem ..).mp (hf hle)
      have h2 := neg_mem ((hsmul i.down _).mp h1)
      simpa using h2
    obtain ⟨x, hx⟩ := hlc (ULift.{u} ℕ) (fun i ↦ maximalIdeal R ^ i.down) (fun i ↦ f i.down) hfin
    exact ⟨x, fun n ↦ (SModEq.sub_mem ..).mpr
      ((hsmul n _).mpr (by simpa using neg_mem (hx (ULift.up n))))⟩
  exact { toIsHausdorff := haus, toIsPrecomplete := prec }

/-- DART `LOG_000536`: "ring is Noetherian on the left or right AND ring is complete local
`<==>` ring is Noetherian on the left or right AND ring is maximal ring AND ring is local".

**Sides.** `P64` (Noetherian) carries DART side code `4` ("on the left or right"), formalized per
this repo's convention as the disjunction `P64.left R ∨ P64.right R`.  `P143` (complete local),
`P171` (maximal ring) and `P23` (local) are all symmetric.  Note both `P143` and `P171` are
    built
with `ofCommRingProperty`, so each already carries commutativity of `R`; in particular the
Noetherian disjunction collapses on both sides.

Unfolded, the rule says: *for a commutative Noetherian local ring, `m`-adic completeness is
equivalent to linear compactness in the discrete topology* (`P171` = commutative + `P170.left`,
see `T522`).  This is the local case of Zelinsky's/Matlis's theorem that the Noetherian maximal
rings are exactly the finite products of complete Noetherian local rings.

The direction *linearly compact ⟹ complete* is proved above (Hausdorff is Krull intersection,
precompleteness is linear compactness applied to a Cauchy sequence's system of congruences).  The
converse (*complete ⟹ linearly compact*) is `isLinearlyCompact_of_isAdicComplete` in
`DartLean/Slop/Completion/LinearCompactComplete.lean`. -/
@[dart_ring_theorem]
theorem T536 : (P64.left R ∨ P64.right R) ∧ P143 R ↔
    (P64.left R ∨ P64.right R) ∧ P171 R ∧ P23 R := by
  dsimp [P64, P143, P171, P23, RingProperty.left, RingProperty.right]
  constructor
  · rintro ⟨hn, hcomm, hloc, hcomplete⟩
    refine ⟨hn, ⟨hcomm, ?_⟩, hloc⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ : IsNoetherianRing R := by
      rcases hn with h | h
      · exact h
      · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P64) hcomm).mpr h
    have _ : IsLocalRing R := hloc
    have _ : IsAdicComplete (maximalIdeal R) R := hcomplete
    exact isLinearlyCompact_of_isAdicComplete R
  · rintro ⟨hn, ⟨hcomm, hlc⟩, hloc⟩
    refine ⟨hn, hcomm, hloc, ?_⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have _ : IsNoetherianRing R := by
      rcases hn with h | h
      · exact h
      · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P64) hcomm).mpr h
    have _ : IsLocalRing R := hloc
    exact isAdicComplete_of_linearlyCompact hlc

end DartLean
