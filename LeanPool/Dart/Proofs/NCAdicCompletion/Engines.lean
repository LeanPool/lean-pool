/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingMetaProperty
public import LeanPool.Dart.Proofs.Framework.QuotientCorrespondence
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import Mathlib.Tactic.NoncommRing

/-! # `MP13` engines over noncommutative rings

Noncommutative versions of the `AdicCompletionEngines` used to prove `MP13` (passing to
`I`-adic completions), for `R̂ = NCAdicCompletion I R` with `I` a proper two-sided ideal.

* **Stable filtration** (`equivQuotientOfPowStable`): if `Iⁿ = Iᴺ` for all `n ≥ N` then
  `R̂ ≃+* R ⧸ (Iᴺ • ⊤)`. Hence `MP13_of_MP4_of_stable` (quotient-closed properties whose
  ideals have stabilizing powers) and `MP13_of_MP4_of_mul_self` (all ideals idempotent, e.g.
  von Neumann regular rings: `MP13_of_MP4_of_vnr`).
* **Radical** (`ker_evalOneRingHom_le_jacobson`): the kernel of `π : R̂ ↠ R ⧸ I` lies in the
  Jacobson radical (Lam, *A First Course in Noncommutative Rings*, (21.30)), so units lift along
  `π` (`isUnit_of_isUnit_evalOneRingHom`), `R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸ J(R ⧸ I)`
  (`quotJacobsonEquiv`), and `R̂` is local when `R ⧸ I` is (`isLocalRing`).
* **Idempotents lift** along `π` (`exists_isIdempotentElem_evalOneRingHom_eq`), by lifting
  step by step through the square-zero kernels of `R ⧸ Iⁿ⁺¹ ↠ R ⧸ Iⁿ` (Lam, (21.31)). Unlike the
  commutative case the lift is not unique, so the compatible family is built recursively.
-/

@[expose] public section

universe u

open Submodule

namespace NCAdicCompletion

/-! ### Generalities on rings -/

section General

variable {A B : Type*} [Ring A] [Ring B]

/-- `1 + j` is a (two-sided) unit for `j` in the Jacobson radical. -/
theorem isUnit_one_add_of_mem_jacobson {j : A} (hj : j ∈ Ring.jacobson A) : IsUnit (1 + j) := by
  have hleft : ∀ k ∈ Ring.jacobson A, ∃ s : A, s * (1 + k) = 1 := fun k hk ↦ by
    obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp (show k ∈ Ideal.jacobson (⊥ : Ideal A) from
      (Ideal.jacobson_bot (R := A)).symm ▸ hk) 1
    rw [Ideal.mem_bot] at hz
    refine ⟨z, ?_⟩
    have e : z * (1 + k) = z * 1 * k + z - 1 + 1 := by noncomm_ring
    rw [e, hz, zero_add]
  obtain ⟨s, hs⟩ := hleft j hj
  have hs' : s = 1 + (-(s * j)) := by
    have : s * (1 + j) = s + s * j := by noncomm_ring
    rw [this] at hs
    rw [← sub_eq_iff_eq_add'.mpr hs.symm]; noncomm_ring
  obtain ⟨t, ht⟩ := hleft _ ((Ring.jacobson A).neg_mem (Ideal.mul_mem_left _ s hj))
  rw [← hs'] at ht
  -- `s` has left inverse `t` and right inverse `1 + j`, so it is a unit with inverse `1 + j`.
  have hts : t = 1 + j := by
    calc t = t * (s * (1 + j)) := by rw [hs, mul_one]
      _ = (t * s) * (1 + j) := by rw [mul_assoc]
      _ = 1 + j := by rw [ht, one_mul]
  exact ⟨⟨1 + j, s, by rw [← hts]; exact ht, hs⟩, rfl⟩

/-- An element with `u v` and `v u` both units is a unit. -/
theorem isUnit_of_isUnit_mul_of_isUnit_mul {u v : A} (h₁ : IsUnit (u * v))
    (h₂ : IsUnit (v * u)) : IsUnit u := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hr : u * (v * ↑a⁻¹) = 1 := by rw [← mul_assoc, ← ha, Units.mul_inv]
  have hl : (↑b⁻¹ * v) * u = 1 := by rw [mul_assoc, ← hb, Units.inv_mul]
  have heq : ↑b⁻¹ * v = v * ↑a⁻¹ := by
    calc ↑b⁻¹ * v = (↑b⁻¹ * v) * (u * (v * ↑a⁻¹)) := by rw [hr, mul_one]
      _ = ((↑b⁻¹ * v) * u) * (v * ↑a⁻¹) := by simp only [mul_assoc]
      _ = v * ↑a⁻¹ := by rw [hl, one_mul]
  exact ⟨⟨u, v * ↑a⁻¹, hr, heq ▸ hl⟩, rfl⟩

/-- Units lift along a surjection whose kernel lies in the Jacobson radical. -/
theorem isUnit_of_isUnit_map (f : A →+* B) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ring.jacobson A) {u : A} (hu : IsUnit (f u)) : IsUnit u := by
  obtain ⟨v, hv⟩ := hf ↑hu.unit⁻¹
  have h₁ : u * v - 1 ∈ Ring.jacobson A := hker (by
    rw [RingHom.mem_ker, map_sub, map_mul, hv, map_one, IsUnit.mul_val_inv, sub_self])
  have h₂ : v * u - 1 ∈ Ring.jacobson A := hker (by
    rw [RingHom.mem_ker, map_sub, map_mul, hv, map_one, IsUnit.val_inv_mul, sub_self])
  refine isUnit_of_isUnit_mul_of_isUnit_mul (v := v) ?_ ?_
  · simpa using isUnit_one_add_of_mem_jacobson h₁
  · simpa using isUnit_one_add_of_mem_jacobson h₂

/-- An ideal all of whose elements `x` make every `1 + y x` a unit lies in the radical. -/
theorem le_jacobson_of_forall_isUnit {K : Ideal A} (h : ∀ x ∈ K, ∀ y : A, IsUnit (1 + y * x)) :
    K ≤ Ring.jacobson A := fun x hx ↦ by
  rw [← Ideal.jacobson_bot]
  refine Ideal.mem_jacobson_iff.mpr fun y ↦ ?_
  obtain ⟨w, hw⟩ := h x hx y
  refine ⟨↑w⁻¹, ?_⟩
  rw [Ideal.mem_bot]
  have h1 : (↑w⁻¹ : A) * (1 + y * x) = 1 := by rw [← hw, Units.inv_mul]
  have e : (↑w⁻¹ : A) * y * x + ↑w⁻¹ - 1 = ↑w⁻¹ * (1 + y * x) - 1 := by noncomm_ring
  rw [e, h1, sub_self]

/-- If `f : A ↠ B` has kernel inside `J(A)`, then `J(A) = f⁻¹ J(B)`. -/
theorem comap_jacobson_of_surjective (f : A →+* B) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ring.jacobson A) :
    Ideal.comap f (Ring.jacobson B) = Ring.jacobson A := by
  have : RingHomSurjective f := ⟨hf⟩
  refine le_antisymm ?_ (Ring.le_comap_jacobson f)
  refine le_jacobson_of_forall_isUnit fun x hx y ↦ isUnit_of_isUnit_map f hf hker ?_
  rw [map_add, map_one, map_mul]
  exact isUnit_one_add_of_mem_jacobson ((Ring.jacobson B).mul_mem_left (f y) hx)

/-- If `f : A ↠ B` has kernel inside `J(A)`, then `A ⧸ J(A) ≃+* B ⧸ J(B)`. -/
noncomputable def quotJacobsonEquivOfSurjective (f : A →+* B) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ring.jacobson A) :
    A ⧸ Ring.jacobson A ≃+* B ⧸ Ring.jacobson B := by
  have hcomap : RingHom.ker ((Ideal.Quotient.mk (Ring.jacobson B)).comp f) =
      Ring.jacobson A := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact comap_jacobson_of_surjective f hf hker
  exact (Ideal.quotEquivOfEq hcomap.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hf))

theorem quotJacobsonEquivOfSurjective_mk (f : A →+* B) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ring.jacobson A) (a : A) :
    quotJacobsonEquivOfSurjective f hf hker (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (f a) := rfl

/-- **Dedekind-finiteness descends along a surjection whose kernel lies in `J(A)`.**  If
`a b = 1` in `B`, lift to `â, b̂`; then `â b̂ ≡ 1` is a unit, so `â` has a right inverse, hence
(`A` Dedekind finite) is a unit, and so is `a = f â`, forcing `b a = 1`. -/
theorem isDedekindFiniteMonoid_of_surjective (f : A →+* B) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ring.jacobson A) [IsDedekindFiniteMonoid A] :
    IsDedekindFiniteMonoid B := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨a', rfl⟩ := hf a
  obtain ⟨b', rfl⟩ := hf b
  obtain ⟨u, hu⟩ := isUnit_of_isUnit_map f hf hker (u := a' * b') (by rw [map_mul, hab]; simp)
  have hr : a' * (b' * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
  have ha' : IsUnit a' := ⟨⟨a', b' * ↑u⁻¹, hr, mul_eq_one_symm hr⟩, rfl⟩
  have ha : IsUnit (f a') := ha'.map f
  obtain ⟨v, hv⟩ := ha
  have hb : f b' = ↑v⁻¹ := by
    calc f b' = ↑v⁻¹ * (f a' * f b') := by rw [← mul_assoc, ← hv, Units.inv_mul, one_mul]
      _ = ↑v⁻¹ := by rw [hab, mul_one]
  rw [hb, ← hv, Units.inv_mul]

end General

/-! ### `MP4` for an `Ideal` -/

/-- `MP4` phrased for a two-sided `Ideal`. -/
theorem left_quotient_of_MP4 {P : DartLean.RingProperty} (h4 : DartLean.MP4.{u} P)
    {A : Type u} [Ring A] (J : Ideal A) [J.IsTwoSided] (hJ : J ≠ ⊤) (hA : P.left A) :
    P.left (A ⧸ J) := by
  have hT : J.toTwoSided ≠ ⊤ := fun h ↦ hJ (by
    rw [← Ideal.asIdeal_toTwoSided J, h]
    ext; simp)
  exact P.well_defined ((DartLean.TwoSidedIdeal.ringConQuotientRingEquiv _).trans
    (Ideal.quotEquivOfEq (Ideal.asIdeal_toTwoSided J))) (h4 J.toTwoSided hT hA)

variable {R : Type u} [Ring R] (I : Ideal R)

/-- `transitionMap` as a ring homomorphism. -/
def transitionRingHom {m n : ℕ} (hmn : m ≤ n) :
    R ⧸ (I ^ n • ⊤ : Ideal R) →+* R ⧸ (I ^ m • ⊤ : Ideal R) where
  toFun := transitionMap I R hmn
  map_one' := transitionMap_map_one I hmn
  map_mul' := transitionMap_map_mul I hmn
  map_zero' := map_zero _
  map_add' := map_add _

/-- `NCAdicCompletion.of` as a ring homomorphism `R →+* R̂`. -/
def ofRingHom : R →+* NCAdicCompletion I R where
  toFun := of I R
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem evalOneRingHom_ofRingHom [I.IsTwoSided] (r : R) :
    evalOneRingHom I (ofRingHom I r) = Ideal.Quotient.mk I r :=
  rfl

/-- Level `0` of the tower is the zero ring. -/
theorem eq_zero_level_zero (z : R ⧸ (I ^ 0 • ⊤ : Ideal R)) : z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.eq_zero_iff_mem]
  simp [Submodule.pow_zero, Ideal.one_eq_top]

/-! ### Stable filtration -/

section Stable

/-- The canonical map `M ⧸ p → M ⧸ q` induced by `p ≤ q` is injective when `p = q`. -/
theorem injective_factor_of_eq {M : Type*} [AddCommGroup M] [Module R M]
    {p q : Submodule R M} (hle : p ≤ q) (heq : p = q) :
    Function.Injective (Submodule.factor hle) := by
  have h : Submodule.factor hle = (Submodule.quotEquivOfEq p q heq).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective p x
    rfl
  rw [h]
  exact (Submodule.quotEquivOfEq p q heq).injective

/-- A stabilizing `I`-adic filtration: `evalRingHom I N` is injective. -/
theorem injective_evalRingHom_of_pow_stable (N : ℕ) (hstab : ∀ n, N ≤ n → I ^ n = I ^ N) :
    Function.Injective (evalRingHom I N) := by
  intro x y hxy
  have hN : x.val N = y.val N := hxy
  refine ext fun n ↦ ?_
  rcases le_total n N with h | h
  · rw [← x.property h, ← y.property h, hN]
  · exact injective_factor_of_eq _ (by rw [hstab n h])
      (by rw [x.property h, y.property h, hN])

/-- **A stabilizing filtration collapses the completion onto one stage.** -/
noncomputable def equivQuotientOfPowStable (N : ℕ) (hstab : ∀ n, N ≤ n → I ^ n = I ^ N) :
    NCAdicCompletion I R ≃+* R ⧸ (I ^ N • ⊤ : Ideal R) :=
  RingEquiv.ofBijective (evalRingHom I N)
    ⟨injective_evalRingHom_of_pow_stable I N hstab, evalRingHom_surjective I N⟩

/-- If `I * I = I` then `Iⁿ = I` for every `n ≥ 1`. -/
theorem pow_eq_self_of_mul_self_eq (h : I * I = I) : ∀ n, 1 ≤ n → I ^ n = I ^ 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Submodule.pow_succ, ih, Submodule.pow_one, h]

end Stable

/-! ### The radical of the completion -/

section Radical

variable [I.IsTwoSided]

theorem smul_top_eq_pow (n : ℕ) : (I ^ n • ⊤ : Ideal R) = I ^ n := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

omit [I.IsTwoSided] in
theorem transitionMap_trans {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (z : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    transitionMap I R hkm (transitionMap I R hmn z) = transitionMap I R (hkm.trans hmn) z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

omit [I.IsTwoSided] in
theorem transitionMap_refl (n : ℕ) (z : R ⧸ (I ^ n • ⊤ : Ideal R)) :
    transitionMap I R le_rfl z = z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- `evalOneRingHom` on a representative at level `1`. -/
theorem evalOneRingHom_eq_mk (x : NCAdicCompletion I R) (r : R)
    (h : x.val 1 = Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal R) r) :
    evalOneRingHom I x = Ideal.Quotient.mk I r := by
  rw [evalOneRingHom, RingHom.comp_apply, evalRingHom_apply, h]
  rfl

/-- An element of `ker evalOneRingHom` is nilpotent at every level. -/
theorem isNilpotent_val_of_evalOneRingHom_eq_zero {x : NCAdicCompletion I R}
    (hx : evalOneRingHom I x = 0) (n : ℕ) : IsNilpotent (x.val n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by rw [pow_one]; exact eq_zero_level_zero I _⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have h1 : x.val 1 = Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal R) r := by
    rw [← x.property hn, ← hr]; rfl
  have hrI : r ∈ I := by
    rw [evalOneRingHom_eq_mk I x r h1, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact hx
  refine ⟨n, ?_⟩
  rw [← hr, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow]
  exact Submodule.pow_mem_pow _ hrI n

omit [I.IsTwoSided] in
/-- A levelwise unit of `NCAdicCompletion I R` is a unit. -/
theorem isUnit_of_forall_isUnit_val {w : NCAdicCompletion I R}
    (hw : ∀ n, IsUnit (w.val n)) : IsUnit w := by
  let v : NCAdicCompletion I R := ⟨fun n ↦ ↑(hw n).unit⁻¹, fun {m n} hmn ↦ by
    have hu : Units.map (transitionRingHom I hmn).toMonoidHom (hw n).unit = (hw m).unit :=
      Units.ext (w.property hmn)
    exact congrArg (fun u ↦ ((u⁻¹ : Units _) : R ⧸ (I ^ m • ⊤ : Ideal R))) hu⟩
  refine ⟨⟨w, v, ext fun n ↦ ?_, ext fun n ↦ ?_⟩, rfl⟩
  · exact (hw n).mul_val_inv
  · exact (hw n).val_inv_mul

/-- **`ker (R̂ ↠ R ⧸ I) ≤ J(R̂)`** (Lam, (21.30)), with no finiteness hypothesis on `I`. -/
theorem ker_evalOneRingHom_le_jacobson :
    RingHom.ker (evalOneRingHom I) ≤ Ring.jacobson (NCAdicCompletion I R) :=
  le_jacobson_of_forall_isUnit fun x hx y ↦ by
    have hyx : evalOneRingHom I (y * x) = 0 := by
      rw [map_mul, RingHom.mem_ker.mp hx, mul_zero]
    refine isUnit_of_forall_isUnit_val I fun n ↦ ?_
    change IsUnit (1 + (y * x).val n)
    rw [add_comm]
    exact (isNilpotent_val_of_evalOneRingHom_eq_zero I hyx n).isUnit_add_one

/-- Units lift along `evalOneRingHom`. -/
theorem isUnit_of_isUnit_evalOneRingHom {w : NCAdicCompletion I R}
    (hw : IsUnit (evalOneRingHom I w)) : IsUnit w :=
  isUnit_of_isUnit_map _ (evalOneRingHom_surjective I) (ker_evalOneRingHom_le_jacobson I) hw

/-- **`R̂ ⧸ J(R̂) ≃+* (R ⧸ I) ⧸ J(R ⧸ I)`.** -/
noncomputable def quotJacobsonEquiv :
    NCAdicCompletion I R ⧸ Ring.jacobson (NCAdicCompletion I R) ≃+*
      (R ⧸ I) ⧸ Ring.jacobson (R ⧸ I) :=
  quotJacobsonEquivOfSurjective _ (evalOneRingHom_surjective I) (ker_evalOneRingHom_le_jacobson I)

/-- **`R̂` is local as soon as `R ⧸ I` is.** -/
theorem isLocalRing [IsLocalRing (R ⧸ I)] : IsLocalRing (NCAdicCompletion I R) := by
  have : Nontrivial (NCAdicCompletion I R) := (evalOneRingHom_surjective I).nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (evalOneRingHom I a) with h | h
  · exact Or.inl (isUnit_of_isUnit_evalOneRingHom I h)
  · refine Or.inr (isUnit_of_isUnit_evalOneRingHom I ?_)
    rwa [map_sub, map_one]

end Radical

/-! ### Idempotents lift along `evalOneRingHom` -/

section IdempotentLift

variable [I.IsTwoSided]

/-- The kernel of `R ⧸ Iⁿ ↠ R ⧸ Iᵐ` is nil when `m ≤ n ≤ 2m` (its square is zero). -/
theorem isNilpotent_of_transitionRingHom_eq_zero {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ 2 * m) (z : R ⧸ (I ^ n • ⊤ : Ideal R)) (hz : transitionRingHom I hmn z = 0) :
    IsNilpotent z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hr : r ∈ I ^ m := by
    have : Ideal.Quotient.mk (I ^ m • ⊤ : Ideal R) r = 0 := hz
    rwa [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow] at this
  refine ⟨2, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow, pow_two]
  refine Ideal.pow_le_pow_right hn ?_
  rw [two_mul, Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_mul hr hr

/-- **Idempotents lift from `R ⧸ I` to `NCAdicCompletion I R`** (Lam, (21.31)). -/
theorem exists_isIdempotentElem_evalOneRingHom_eq {e : R ⧸ I} (he : IsIdempotentElem e) :
    ∃ x : NCAdicCompletion I R, IsIdempotentElem x ∧ evalOneRingHom I x = e := by
  -- level 1: `R ⧸ (I¹ • ⊤) ↠ R ⧸ I` is injective, so its kernel is nil.
  let f1 : R ⧸ (I ^ 1 • ⊤ : Ideal R) →+* R ⧸ I :=
    Ideal.Quotient.factor (S := (I ^ 1 • ⊤ : Ideal R)) (T := I)
      (by rw [smul_top_eq_pow, Submodule.pow_one])
  obtain ⟨a₀, ha₀, ha₀e⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f1
    (fun z hz ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      have : Ideal.Quotient.mk I r = 0 := hz
      rw [Ideal.Quotient.eq_zero_iff_mem] at this
      refine ⟨1, ?_⟩
      rw [pow_one, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq_pow, Submodule.pow_one]
      exact this)
    e (Ideal.Quotient.factor_surjective _ e) he
  -- each successive step lifts through a square-zero kernel.
  have step : ∀ (k : ℕ) (a : R ⧸ (I ^ (k + 1) • ⊤ : Ideal R)), IsIdempotentElem a →
      ∃ b : R ⧸ (I ^ (k + 2) • ⊤ : Ideal R), IsIdempotentElem b ∧
        transitionRingHom I (show k + 1 ≤ k + 2 by omega) b = a := fun k a ha ↦
    exists_isIdempotentElem_eq_of_ker_isNilpotent _
      (fun z hz ↦ isNilpotent_of_transitionRingHom_eq_zero I _ (by omega) z hz) a
      (by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a; exact ⟨Ideal.Quotient.mk _ r, rfl⟩) ha
  choose b hb hbt using step
  let seq : (k : ℕ) → {a : R ⧸ (I ^ (k + 1) • ⊤ : Ideal R) // IsIdempotentElem a} :=
    fun k ↦ Nat.rec ⟨a₀, ha₀⟩ (fun k a ↦ ⟨b k a.val a.property, hb k a.val a.property⟩) k
  let f : (n : ℕ) → R ⧸ (I ^ n • ⊤ : Ideal R) := fun n ↦
    match n with
    | 0 => 0
    | k + 1 => (seq k).val
  have hf_idem : ∀ n, IsIdempotentElem (f n) := fun n ↦
    match n with
    | 0 => IsIdempotentElem.zero
    | k + 1 => (seq k).property
  have hsucc : ∀ n, transitionMap I R (Nat.le_succ n) (f (n + 1)) = f n := fun n ↦
    match n with
    | 0 => eq_zero_level_zero I _
    | k + 1 => hbt k (seq k).val (seq k).property
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n), transitionMap I R hmn (f n) = f m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact transitionMap_refl I m (f m)
    | succ n hmn ih =>
      rw [← transitionMap_trans I hmn (Nat.le_succ n), hsucc, ih]
  refine ⟨⟨f, fun hmn ↦ hcompat hmn⟩, ext fun n ↦ (hf_idem n).eq, ?_⟩
  change f1 (f 1) = e
  exact ha₀e

end IdempotentLift

end NCAdicCompletion

namespace DartLean

open NCAdicCompletion

/-- **`MP13` from `MP4` plus stabilization.** If `P` passes to proper quotients and in every
ring with `P` the powers of each proper two-sided ideal stabilize, then `MP13 P`: the completion
is then a proper quotient `R ⧸ (Iᴺ • ⊤)`. -/
theorem MP13_of_MP4_of_stable {P : RingProperty} (h4 : MP4.{u} P)
    (hstab : ∀ {A : Type u} [Ring A], P.left A → ∀ (I : Ideal A) [I.IsTwoSided], I ≠ ⊤ →
      ∃ N, ∀ n, N ≤ n → I ^ n = I ^ N) : MP13.{u} P := by
  intro A _ I _ hI hA
  obtain ⟨N, hN⟩ := hstab hA I hI
  have hN' : ∀ n, max N 1 ≤ n → I ^ n = I ^ (max N 1) := fun n hn ↦ by
    rw [hN n (le_of_max_le_left hn), hN _ (le_max_left _ _)]
  have hne : (I ^ (max N 1) • ⊤ : Ideal A) ≠ ⊤ := fun h ↦ hI (eq_top_iff.mpr (by
    rw [← h, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_self (by omega)))
  exact P.well_defined (equivQuotientOfPowStable I _ hN').symm
    (left_quotient_of_MP4 h4 _ hne hA)

/-- **`MP13` for a quotient-closed property all of whose two-sided ideals are idempotent.** -/
theorem MP13_of_MP4_of_mul_self {P : RingProperty} (h4 : MP4.{u} P)
    (hidem : ∀ {A : Type u} [Ring A], P.left A → ∀ (I : Ideal A) [I.IsTwoSided], I ≠ ⊤ →
      I * I = I) : MP13.{u} P :=
  MP13_of_MP4_of_stable h4 fun hA I _ hI ↦
    ⟨1, pow_eq_self_of_mul_self_eq I (hidem hA I hI)⟩

/-- In a von Neumann regular ring every two-sided ideal is idempotent. -/
theorem mul_self_eq_of_vnr {A : Type*} [Ring A] (h : ∀ x : A, ∃ y, x = x * y * x)
    (I : Ideal A) : I * I = I := by
  refine le_antisymm Ideal.mul_le_right fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := h x
  rw [hy, mul_assoc]
  exact Ideal.mul_mem_mul hx (I.mul_mem_left y hx)

/-- In a simple ring the only proper two-sided ideal is `⊥`. -/
theorem eq_bot_of_isSimpleRing {A : Type*} [Ring A] [IsSimpleRing A] (I : Ideal A)
    [I.IsTwoSided] (hI : I ≠ ⊤) : I = ⊥ := by
  rcases IsSimpleOrder.eq_bot_or_eq_top I.toTwoSided with h | h
  · rw [← Ideal.asIdeal_toTwoSided I, h]; ext; simp
  · exact absurd (by rw [← Ideal.asIdeal_toTwoSided I, h]; ext; simp) hI

/-- **`MP13` for a quotient-closed property of von Neumann regular rings.** -/
theorem MP13_of_MP4_of_vnr {P : RingProperty} (h4 : MP4.{u} P)
    (hv : ∀ {A : Type u} [Ring A], P.left A → ∀ x : A, ∃ y, x = x * y * x) : MP13.{u} P :=
  MP13_of_MP4_of_mul_self h4 fun hA I _ _ ↦ mul_self_eq_of_vnr (hv hA) I

/-! ### Semiprimary rings: the `I`-adic filtration stabilizes -/

/-- In a ring `A` with `A ⧸ J(A)` semisimple, every left ideal `I` satisfies
`I ≤ I * I ⊔ (I ⊓ J(A))`: the image of `I` in the semisimple ring is a direct summand
`(A ⧸ J) ē`, so each `x ∈ I` is `x e` modulo `J`, for a lift `e ∈ I` of `ē`. -/
theorem le_mul_self_sup_inf_jacobson {A : Type*} [Ring A]
    [IsSemisimpleRing (A ⧸ Ring.jacobson A)] (I : Ideal A) :
    I ≤ I * I ⊔ (I ⊓ Ring.jacobson A) := by
  intro x hx
  set π := Ideal.Quotient.mk (Ring.jacobson A)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨C, hC⟩ := exists_isCompl (I.map π)
  obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top :
    (1 : A ⧸ Ring.jacobson A) ∈ I.map π ⊔ C)
  obtain ⟨e, he, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hl
  have hc' : c = 1 - π e := by rw [← hlc]; abel
  have hxc : π (x - x * e) = π x * c := by rw [map_sub, map_mul, hc', mul_sub, mul_one]
  have hJ : x - x * e ∈ Ring.jacobson A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (x - x * e) = 0
    refine (Submodule.disjoint_def.mp hC.disjoint) _ ?_ (hxc ▸ C.mul_mem_left _ hc)
    exact Ideal.mem_map_of_mem π (I.sub_mem hx (I.mul_mem_left x he))
  have : x = x * e + (x - x * e) := by abel
  rw [this]
  exact Submodule.add_mem_sup (Ideal.mul_mem_mul hx he)
    ⟨I.sub_mem hx (I.mul_mem_left x he), hJ⟩

/-- **The `I`-adic filtration of a semiprimary ring stabilizes**, for every two-sided ideal
`I`, with no commutativity.  With `K = I ⊓ J(A)`, `le_mul_self_sup_inf_jacobson` gives
`I ≤ I² ⊔ K`, and by induction `Iⁿ⁺¹ ≤ Iⁿ⁺² ⊔ Kⁿ⁺¹`; once `J(A)ⁿ⁺¹ = 0` this is
`Iⁿ⁺¹ ≤ Iⁿ⁺²`. -/
theorem exists_pow_stable_of_isSemiprimaryRing {A : Type*} [Ring A] [IsSemiprimaryRing A]
    (I : Ideal A) : ∃ N, ∀ n, N ≤ n → I ^ n = I ^ N := by
  have := IsSemiprimaryRing.isSemisimpleRing (R := A)
  set K := I ⊓ Ring.jacobson A
  have hsucc : ∀ {L : Ideal A} (n : ℕ), L ^ (n + 2) = L * L ^ (n + 1) := fun n ↦
    Submodule.pow_succ' _ (Nat.succ_ne_zero n)
  have hbase : I ≤ I * I ⊔ K := le_mul_self_sup_inf_jacobson I
  have key : ∀ n : ℕ, I ^ (n + 1) ≤ I ^ (n + 2) ⊔ K ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa [Submodule.pow_one, hsucc 0] using hbase
    | succ n ih =>
      rw [show I ^ (n + 1 + 1) = I * I ^ (n + 1) from hsucc n,
        show I ^ (n + 1 + 2) = I * I ^ (n + 2) from hsucc (n + 1),
        show K ^ (n + 1 + 1) = K * K ^ (n + 1) from hsucc n]
      calc I * I ^ (n + 1) ≤ I * (I ^ (n + 2) ⊔ K ^ (n + 1)) := Ideal.mul_mono_right ih
        _ = I * I ^ (n + 2) ⊔ I * K ^ (n + 1) := Submodule.mul_sup _ _ _
        _ ≤ I * I ^ (n + 2) ⊔ (I * I * K ^ (n + 1) ⊔ K * K ^ (n + 1)) :=
            sup_le_sup_left ((Ideal.mul_mono_left hbase).trans_eq (Submodule.sup_mul _ _ _)) _
        _ ≤ I * I ^ (n + 2) ⊔ K * K ^ (n + 1) := by
            refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) le_sup_right)
            rw [mul_assoc, hsucc n]
            exact Ideal.mul_mono_right (Ideal.mul_mono_right
              (Ideal.pow_right_mono inf_le_left _))
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hK : K ^ (k + 1) = ⊥ := by
    refine eq_bot_iff.mpr ((Ideal.pow_right_mono inf_le_right _).trans ?_)
    rw [Submodule.pow_succ, hk, Submodule.zero_eq_bot, Submodule.bot_mul]
  have hstep : I ^ (k + 1) = I ^ (k + 2) :=
    le_antisymm (by simpa [hK] using key k) (Ideal.pow_le_pow_right (by omega))
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Submodule.pow_succ, ih, ← Submodule.pow_succ, hstep]

/-- **`MP13` for a quotient-closed property of semiprimary rings.** -/
theorem MP13_of_MP4_of_isSemiprimaryRing {P : RingProperty} (h4 : MP4.{u} P)
    (hsp : ∀ {A : Type u} [Ring A], P.left A → IsSemiprimaryRing A) : MP13.{u} P :=
  MP13_of_MP4_of_stable h4 fun hA I _ _ ↦
    have := hsp hA
    exists_pow_stable_of_isSemiprimaryRing I

/-! ### Refutation engine: completion along an idempotent ideal -/

/-- **Idempotent-ideal `MP13` refuter** (noncommutative form).  A ring `R` with `P`, and a
proper two-sided ideal `I` with `I * I = I` and `¬ P (R ⧸ I)`, refute `MP13 P`: the `I`-adic
completion is `R ⧸ I`.  (Distinct from the commutative `DartLean.not_MP13_of_idempotent_ideal`
in `AdicCompletionEngines`.) -/
theorem not_MP13_of_mul_self_eq {P : RingProperty} {R : Type u} [Ring R] (I : Ideal R)
    [I.IsTwoSided] (hI : I ≠ ⊤) (h : I * I = I) (hR : P.left R) (hQ : ¬ P.left (R ⧸ I)) :
    ¬ MP13.{u} P := fun hmp ↦
  hQ (P.well_defined ((equivQuotientOfPowStable I 1 (pow_eq_self_of_mul_self_eq I h)).trans
    (Ideal.quotEquivOfEq (by rw [smul_top_eq_pow, Submodule.pow_one]))) (hmp I hI hR))

/-- Surjection form of `not_MP13_of_mul_self_eq`: `f : R ↠ A` onto a nontrivial `A`, with
idempotent kernel, `P R` and `¬ P A`. -/
theorem not_MP13_of_surjective_ker_mul_self_eq {P : RingProperty} {R A : Type u} [Ring R]
    [Ring A] [Nontrivial A] (f : R →+* A) (hf : Function.Surjective f)
    (h : RingHom.ker f * RingHom.ker f = RingHom.ker f) (hR : P.left R) (hA : ¬ P.left A) :
    ¬ MP13.{u} P :=
  not_MP13_of_mul_self_eq (RingHom.ker f) (RingHom.ker_ne_top f) h hR
    fun hQ ↦ hA (P.well_defined (RingHom.quotientKerEquivOfSurjective hf) hQ)

/-! ### Refutation engine: descent along `R̂ ↠ R ⧸ I` -/

/-- **Descent `MP13` refuter.**  Let `f : R ↠ B` be onto a nontrivial `B`, with `P R`.  If no
ring `A` with `P` admits a surjection `g : A ↠ B` with `ker g ≤ J(A)` along which idempotents lift,
then `MP13 P` fails: for `I = ker f`, the completion `R̂` has exactly such a surjection
`R̂ ↠ R ⧸ I ≅ B` (`ker_evalOneRingHom_le_jacobson`, `exists_isIdempotentElem_evalOneRingHom_eq`).
Used for properties that *descend* along such maps (Dedekind finite, Abelian). -/
theorem not_MP13_of_surjective_descent {P : RingProperty} {R B : Type u} [Ring R] [Ring B]
    [Nontrivial B] (f : R →+* B) (hf : Function.Surjective f) (hR : P.left R)
    (hB : ∀ (A : Type u) [Ring A] (g : A →+* B), Function.Surjective g →
      RingHom.ker g ≤ Ring.jacobson A →
      (∀ e : B, IsIdempotentElem e → ∃ x : A, IsIdempotentElem x ∧ g x = e) → ¬ P.left A) :
    ¬ MP13.{u} P := by
  intro hmp
  let φ := RingHom.quotientKerEquivOfSurjective hf
  let g : NCAdicCompletion (RingHom.ker f) R →+* B :=
    φ.toRingHom.comp (evalOneRingHom (RingHom.ker f))
  refine hB _ g (φ.surjective.comp (evalOneRingHom_surjective _)) (fun x hx ↦ ?_) (fun e he ↦ ?_)
    (hmp (RingHom.ker f) (RingHom.ker_ne_top f) hR)
  · refine ker_evalOneRingHom_le_jacobson _ (RingHom.mem_ker.mpr (φ.injective ?_))
    rw [map_zero]
    exact RingHom.mem_ker.mp hx
  · obtain ⟨x, hx, hxe⟩ := exists_isIdempotentElem_evalOneRingHom_eq (RingHom.ker f)
      (he.map φ.symm)
    refine ⟨x, hx, ?_⟩
    change φ (evalOneRingHom _ x) = e
    rw [hxe, RingEquiv.apply_symm_apply]

/-! ### Idempotent ideals from radical-free quotients -/

/-- If `J(A ⧸ I²) = 0` then `I² = I`: the image of `I` in `A ⧸ I²` is a square-zero two-sided
ideal, hence lies in the radical. Used for V rings (`MP13_P75`) and PCI rings (`MP13_P147`). -/
theorem NCAdicCompletion.mul_self_eq_of_jacobson_quotient_eq_bot {A : Type*} [Ring A]
    (I : Ideal A) [I.IsTwoSided] (h : Ring.jacobson (A ⧸ I * I) = ⊥) : I * I = I := by
  refine le_antisymm Ideal.mul_le_right fun x hx ↦ ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← h]
  refine le_jacobson_of_forall_isUnit (K := Ideal.span {Ideal.Quotient.mk (I * I) x}) ?_
    (Ideal.subset_span rfl)
  intro z hz y
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
  refine IsNilpotent.isUnit_one_add ⟨2, ?_⟩
  rw [← map_mul, ← map_mul, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have : (y' * (r' * x)) ^ 2 = (y' * r') * ((x * (y' * r')) * x) := by noncomm_ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (I.mul_mem_right _ hx) hx)

/-- **`MP13` for a quotient-closed property whose rings have zero Jacobson radical**: every
proper two-sided ideal is idempotent (`mul_self_eq_of_jacobson_quotient_eq_bot` applied to the
proper quotient `A ⧸ I²`), so the filtration is constant. -/
theorem MP13_of_MP4_of_jacobson_eq_bot {P : RingProperty} (h4 : MP4.{u} P)
    (hJ : ∀ {A : Type u} [Ring A], P.left A → Ring.jacobson A = ⊥) : MP13.{u} P :=
  MP13_of_MP4_of_mul_self h4 fun {_A} _ hA I _ hI ↦
    NCAdicCompletion.mul_self_eq_of_jacobson_quotient_eq_bot I
      (hJ (left_quotient_of_MP4 h4 (I * I) (ne_top_of_le_ne_top hI Ideal.mul_le_right) hA))

end DartLean
