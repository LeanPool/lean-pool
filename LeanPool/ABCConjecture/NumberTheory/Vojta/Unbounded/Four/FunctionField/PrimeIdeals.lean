/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.PrimeIdealValuation
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.FunctionField.Orders

/-!
# Residue fields of prime ideals
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open IsDedekindDomain WithZero

variable {F : Type} [Field F] [Algebra K F]

section

variable [IsCurve F]
  {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
  {x : F}

theorem res_zero (m : HeightOneSpectrum A) (y : A) :
    (atPrime m).res y = 0 ↔ y ∈ m.asIdeal := by
  rw [(atPrime m).res_eq_zero_iff (reg_in m y), van_in]

theorem Chart.inj (ha : Chart x A) {P Q : Place F} (hp : P.Reg x) (hq : Q.Reg x)
    (h : ∀ y : A, P.res y = Q.res y) : P = Q := by
  obtain ⟨m, rfl⟩ := ha.surj hp
  obtain ⟨n, rfl⟩ := ha.surj hq
  refine congrArg _ (HeightOneSpectrum.ext (Ideal.ext fun y => ?_))
  rw [← res_zero, ← res_zero, h]

omit [IsCurve F] in
theorem Chart.of_hom (ha : Chart x A) (f : A →ₐ[K] K) :
    ∃ P : Place F, P.Reg x ∧ ∀ y : A, P.res y = f y := by
  have hm : (RingHom.ker f.toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f.toRingHom (fun a => ⟨algebraMap K A a, by simp⟩)
  let m : HeightOneSpectrum A :=
    ⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm ha.not_field⟩
  refine ⟨atPrime m, reg_in m ⟨x, ha.mem⟩, fun y => ?_⟩
  apply (atPrime m).res_eq_of_van_sub
  apply (van_in m (y - algebraMap K A (f y))).mpr
  change f _ = 0
  simp

theorem separate (P Q : Place F) (hne : P ≠ Q) {t : F} (ht : Nonconstant t)
    (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x := by
  by_contra! h
  obtain ⟨B, _, _, _, hb⟩ := chart ht
  have hmem : t ∈ Algebra.adjoin K {t} := Algebra.subset_adjoin (Set.mem_singleton _)
  exact hne (hb.inj hp hq (fun y => h y (hb.integral hmem y.property)))

theorem local_num (P : Place F) {S : Subalgebra K F} {t : F}
    (ht : t ∈ S) (hn : Nonconstant t) (hp : S ≤ P.O) (hx : P.Reg x) :
    ∃ y : F, IsIntegral S y ∧ P.res y ≠ 0 ∧ IsIntegral S (x * y) := by
  obtain ⟨B, _, _, _, hb⟩ := chart hn
  obtain ⟨m, rfl⟩ := hb.surj (hp ht)
  obtain ⟨z, d, e⟩ := m.exists_primeCompl_mul_eq_of_integer x ((reg_at m).mp hx)
  refine ⟨algebraMap B F d.val, hb.integral ht d.val.property,
    fun h => d.property ((res_zero m d.val).mp h), ?_⟩
  rw [e]
  exact hb.integral ht z.property

end

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four
