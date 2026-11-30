/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cyclotomic.Voronoi.StickelbergerInteger
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Cyclotomic.Kolyvagin.Components

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Principal units, places above q, primes 1 mod m split in cyclotomic fields. -/

@[expose] public section

namespace GRH

variable {q m : ℕ} [NeZero m] {B : ClosurePlace} [Fact q.Prime]

/-- The action of Gal(Ω/ℚ) on the multiplicative group Ω^×, written additively, as a ℤ-linear
representation. -/
noncomputable abbrev galUnitsRep := @unitsRep Gal(Ω/ℚ) Ω _ _ _

/-- The principal units of the valuation subring B of ℚBar (elements congruent to 1 modulo its
maximal ideal), as a subgroup of ℚBar^× written additively. -/
noncomputable def principalUnits (B : ClosurePlace) : AddSubgroup (DiscreteUnits Ω) :=
  B.principalUnitGroup.toAddSubgroup

lemma exists_isPlaceOver_prime (h : B.valuation q < 1) : ∃ v : FinPlace ℚ, IsPlaceOver B v ∧ v.q =
  q ∧ ordRat ℚ B (.ofNeZero q NeZero.out) = 1 := by
  obtain ⟨v, ⟨hq, _⟩, valuation, above⟩ := exists_rat_place_of_prime (Fact.out : q.Prime)
  have hB := above B h
  let rationalUnit : ℚˣ := Units.mk0 (q : ℚ) (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  have unit_eq : DiscreteUnits.ofNeZero (q : Ω) NeZero.out =
      DiscreteUnits.ofBase Gal(Ω/ℚ) Ω (.ofMul rationalUnit) := by
    ext
    simp [rationalUnit]
  refine ⟨v, hB, hq, ?_⟩
  rw [unit_eq, hB.ordRat_ofBase (Γ := Gal(Ω/ℚ))]
  change -(↑((v.valuation ℚ (q : ℚ)).log) : ℚ) = 1
  simp [valuation]

lemma decompGroup_le_cycloGalGroup (h : B q < 1) (k : q ≡ 1 [MOD m]) : decompGroup _ B ≤
  cycloGalGroup m := by
  obtain ⟨⟨_, v, ⟨⟩, _⟩, c⟩ := exists_isPlaceOver_prime h, k.coprime_of_modEq_one.valuation_eq_one h
  exact (v.exists_isFrob _).rec fun _ f ↦ v.decompGroup_le f Fact.out (fun _ ↦
    (cycCharMod_of_mem_inertiaGroup · c)) ((f.mem_ker_cycCharMod_iff c).2 k)

end GRH
