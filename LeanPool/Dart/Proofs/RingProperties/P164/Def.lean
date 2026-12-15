/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P76.Def

/-! # Database of Ring Theory property 000164 -/

@[expose] public section

universe u

namespace DartLean

/-- The "every pairwise-solvable system of congruences has a simultaneous solution"
condition appearing in DART's definition of a *maximal valuation ring* (`PROP_000164`).

A *system of congruences* is a family of ideals `b : ι → Ideal R` together with a family of
centres `r : ι → R`, read as the system `x ≡ r i (mod b i)` for `i : ι`. The system is
*pairwise solvable* when any two of its congruences admit a common solution, and it has a
*simultaneous solution* when some single `x` satisfies all of them at once.

The index type is quantified over `Type u`, the universe of `R` itself. That is not a
restriction: any system whatsoever can be reindexed by its image in `Ideal R × R`, which
lives in `Type u`. -/
def CongruenceSolvable (R : Type u) [Ring R] : Prop :=
  ∀ (ι : Type u) (b : ι → Ideal R) (r : ι → R),
    (∀ i j, ∃ x, x - r i ∈ b i ∧ x - r j ∈ b j) → ∃ x, ∀ i, x - r i ∈ b i

/-- `CongruenceSolvable` transfers along a ring isomorphism: pull the system back along `φ`
(replacing `b i` by `(b i).comap φ` and `r i` by `φ.symm (r i)`), solve it in `R`, and push
the solution forward. -/
theorem CongruenceSolvable.of_ringEquiv {R S : Type u} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : CongruenceSolvable R) : CongruenceSolvable S := by
  intro ι b r hpair
  have hpair' : ∀ i j, ∃ x : R, x - φ.symm (r i) ∈ (b i).comap (φ : R →+* S) ∧
      x - φ.symm (r j) ∈ (b j).comap (φ : R →+* S) := by
    intro i j
    obtain ⟨y, hyi, hyj⟩ := hpair i j
    refine ⟨φ.symm y, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      simpa using hyi
    · rw [Ideal.mem_comap]
      simpa using hyj
  obtain ⟨x, hx⟩ := h ι (fun i ↦ (b i).comap (φ : R →+* S)) (fun i ↦ φ.symm (r i)) hpair'
  refine ⟨φ x, fun i ↦ ?_⟩
  have hxi := hx i
  rw [Ideal.mem_comap] at hxi
  simpa using hxi

/-- DART `PROP_000164`, "maximal valuation ring".

DART's definition: "`R` is a commutative uniserial ring such that every system of congruences
`x ≡ r_λ mod b_λ` (`λ ∈ Λ`) which is pairwise solvable has a simultaneous solution in `R`."

The uniserial half is `P76` (`Ideal R` is linearly ordered — for a commutative ring the
left/right distinction of `P76` is vacuous, which is why DART marks this property
`symmetric = true` even though `P76` itself is not symmetric). The congruence half is
`CongruenceSolvable` above.

DART records `commutative_only = true` and `symmetric = true`, so commutativity is wrapped
existentially and `SymmetricRingProperty.ofIsMulCommutative` supplies `symmetric`. -/
@[dart_property]
def P164 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ P76.left R ∧ CongruenceSolvable R)
  (fun φ ⟨huni, hcong⟩ ↦ ⟨P76.well_defined φ huni, hcong.of_ringEquiv φ⟩)

section

universe v v' w

/-- Heterogeneous transfer of `CongruenceSolvable` along a ring isomorphism `φ : R ≃+* S`, where
`R` and `S` may live in *different* universes (same shrinking argument as
`DartLean.P170.of_ringEquiv`: only the data `(b i, r i) ∈ Ideal R × R` of a system matters, and
that data always lives in `R`'s own universe regardless of the index type `ι`). -/
theorem CongruenceSolvable.of_ringEquiv' {R : Type v} {S : Type v'} [Ring R] [Ring S]
    (φ : R ≃+* S) (h : ∀ (ι : Type v) (b : ι → Ideal R) (r : ι → R),
      (∀ i j, ∃ x, x - r i ∈ b i ∧ x - r j ∈ b j) → ∃ x, ∀ i, x - r i ∈ b i) :
    ∀ (ι : Type v') (b : ι → Ideal S) (r : ι → S),
      (∀ i j, ∃ x, x - r i ∈ b i ∧ x - r j ∈ b j) → ∃ x, ∀ i, x - r i ∈ b i := by
  intro ι b r hpair
  -- The "data" map: each index gives a pulled-back congruence on `R`.
  let f : ι → Ideal R × R := fun i => (Ideal.comap (φ : R →+* S) (b i), φ.symm (r i))
  have hpair' : ∀ p q : Set.range f, ∃ x : R, x - p.val.2 ∈ p.val.1 ∧ x - q.val.2 ∈ q.val.1 := by
    intro p q
    choose g hg using fun t : Set.range f => t.property
    obtain ⟨y, hyp, hyq⟩ := hpair (g p) (g q)
    have hfg : f (g p) = p.val := hg p
    have hfg' : f (g q) = q.val := hg q
    have hmemp : φ.symm y - φ.symm (r (g p)) ∈ Ideal.comap (φ : R →+* S) (b (g p)) := by
      rw [Ideal.mem_comap]; simpa using hyp
    have hmemq : φ.symm y - φ.symm (r (g q)) ∈ Ideal.comap (φ : R →+* S) (b (g q)) := by
      rw [Ideal.mem_comap]; simpa using hyq
    refine ⟨φ.symm y, ?_, ?_⟩
    · rw [show p.val.1 = Ideal.comap (φ : R →+* S) (b (g p)) from (congrArg Prod.fst hfg).symm,
        show p.val.2 = φ.symm (r (g p)) from (congrArg Prod.snd hfg).symm]
      exact hmemp
    · rw [show q.val.1 = Ideal.comap (φ : R →+* S) (b (g q)) from (congrArg Prod.fst hfg').symm,
        show q.val.2 = φ.symm (r (g q)) from (congrArg Prod.snd hfg').symm]
      exact hmemq
  obtain ⟨x₀, hx₀⟩ := h (Set.range f) (fun p => p.val.1) (fun p => p.val.2) hpair'
  refine ⟨φ x₀, fun i => ?_⟩
  have hmemi : x₀ - (⟨f i, ⟨i, rfl⟩⟩ : Set.range f).val.2 ∈ (⟨f i, ⟨i, rfl⟩⟩ : Set.range f).val.1 :=
    hx₀ ⟨f i, ⟨i, rfl⟩⟩
  have hmem : x₀ - φ.symm (r i) ∈ Ideal.comap (φ : R →+* S) (b i) := hmemi
  rw [Ideal.mem_comap] at hmem
  simpa using hmem

/-- Heterogeneous transfer of `P164`'s predicate along a ring isomorphism of commutative rings
(same argument as `P164.well_defined`, without pinning `R` and `S` to a shared universe). -/
theorem P164.of_ringEquiv {R : Type v} {S : Type v'} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : P76.left R ∧ CongruenceSolvable R) : P76.left S ∧ CongruenceSolvable S :=
  ⟨DartLean.P76.transfer φ h.1, CongruenceSolvable.of_ringEquiv' φ h.2⟩

/-- `P164` is invariant under `ULift`. -/
theorem P164.ulift_iff : RingPropertyULifts.{v, w} P164 P164 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P164.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P164.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
