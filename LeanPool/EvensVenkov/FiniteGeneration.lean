/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.NormCocycles
public import LeanPool.EvensVenkov.Noetherian

/-! # The Evens–Venkov finite-generation theorem -/

@[expose] public section

/- Even centrality and the norm polynomial for the group algebra cohomology ring -/

namespace OMA.EV

open CategoryTheory Abelian Bialgebra Polynomial Finset
open scoped DirectSum

universe u

noncomputable section Final

local instance finalHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  repHasExt k' G'

/-- The product of two homogeneous elements of the cohomology ring. -/
theorem extOf_comp {k : Type u} [Field k] {A : Type u} [Ring A] [Bialgebra k A] {i j l : ℕ}
    (x : cohomologyDegree k A i) (y : cohomologyDegree k A j) (h : i + j = l) :
    (DirectSum.of (cohomologyDegree k A) l (x.comp y h) : cohomologyRing k A) =
      DirectSum.of (cohomologyDegree k A) i x * DirectSum.of (cohomologyDegree k A) j y := by
  subst h
  exact (cohomologyRing_of_mul_of x y).symm

theorem extEquiv_comp (k G : Type u) [Field k] [Group G] {a b c : ℕ} (h : a + b = c)
    (x : cohomologyDegree k (MonoidAlgebra k G) a) (y : cohomologyDegree k (MonoidAlgebra k G) b) :
    groupAlgebraExtEquivRepExt k G c (x.comp y h) =
      (groupAlgebraExtEquivRepExt k G a x).comp (groupAlgebraExtEquivRepExt k G b y) h := by
  subst h
  exact groupAlgebraExtEquivRepExt_comp k G x y

theorem extEquiv_symm_comp (k G : Type u) [Field k] [Group G] {a b c : ℕ} (h : a + b = c)
    (x : Ext (Rep.trivial k G k) (Rep.trivial k G k) a)
    (y : Ext (Rep.trivial k G k) (Rep.trivial k G k) b) :
    (groupAlgebraExtEquivRepExt k G c).symm (x.comp y h) =
      ((groupAlgebraExtEquivRepExt k G a).symm x).comp
        ((groupAlgebraExtEquivRepExt k G b).symm y) h := by
  apply (groupAlgebraExtEquivRepExt k G c).injective
  rw [LinearEquiv.apply_symm_apply, extEquiv_comp, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Classes of even degree are central in the cohomology ring of a group algebra. -/
theorem groupEvenCentral (k : Type u) [Field k] (G : Type u) [Group G] :
    GroupEvenCentral k G := by
  intro m hm x n y
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) m x *
      DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) n y =
    DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) n y *
      DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) m x
  rw [← extOf_comp x y rfl, ← extOf_comp y x (Nat.add_comm n m)]
  congr 1
  apply (groupAlgebraExtEquivRepExt k G (m + n)).injective
  rw [extEquiv_comp, extEquiv_comp]
  exact (Triv.self G).even_comm projective_tower_self m n hm _ _

section Polynomials

/-- A polynomial with leading coefficient one, written with descending powers. -/
theorem monic_descending {A : Type*} [Semiring A] (m : ℕ) (c : ℕ → A) (h0 : c 0 = 1) :
    (∑ r ∈ range (m + 1), C (c r) * X ^ (m - r)).Monic := by
  rw [sum_range_succ', h0, map_one, one_mul, Nat.sub_zero, add_comm]
  apply monic_X_pow_add
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_)
  intro r hr
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  have h : m - (r + 1) < m := by
    have := mem_range.mp hr
    omega
  exact Nat.cast_lt.mpr h

/-- The telescoping factorization of the norm polynomial. -/
theorem descending_factor {B : Type*} [Semiring B] (b : B) (m : ℕ) (u q : ℕ → B)
    (hu0 : u 0 = q 0) (hu : ∀ r, r < m → u (r + 1) = q (r + 1) + b * q r) (hqm : q m = 0) :
    ∑ r ∈ range (m + 1), C (u r) * X ^ (m - r) =
      (X + C b) * ∑ r ∈ range m, C (q r) * X ^ (m - 1 - r) := by
  have h1 : ∑ r ∈ range (m + 1), C (u r) * X ^ (m - r) =
      ∑ r ∈ range m, (C (q (r + 1)) * X ^ (m - 1 - r) + C b * (C (q r) * X ^ (m - 1 - r))) +
        C (q 0) * X ^ m := by
    rw [sum_range_succ', hu0, Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have he : m - (r + 1) = m - 1 - r := by omega
    rw [hu r hr', he, map_add, map_mul, add_mul, mul_assoc]
  have h2 : X * ∑ r ∈ range m, C (q r) * X ^ (m - 1 - r) =
      ∑ r ∈ range m, C (q (r + 1)) * X ^ (m - 1 - r) + C (q 0) * X ^ m := by
    have h3 : X * ∑ r ∈ range m, C (q r) * X ^ (m - 1 - r) =
        ∑ r ∈ range m, C (q r) * X ^ (m - r) := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      have hr' := mem_range.mp hr
      have he : m - r = m - 1 - r + 1 := by omega
      rw [← mul_assoc, X_mul_C, mul_assoc, he, pow_succ']
    have h4 : ∑ r ∈ range m, C (q r) * X ^ (m - r) =
        ∑ r ∈ range (m + 1), C (q r) * X ^ (m - r) := by
      rw [sum_range_succ, hqm, map_zero, zero_mul, add_zero]
    rw [h3, h4, sum_range_succ', Nat.sub_zero]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    have he : m - (r + 1) = m - 1 - r := by omega
    rw [he]
  rw [h1, add_mul, h2, mul_sum, sum_add_distrib]
  abel

end Polynomials

section Factors

variable (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)

theorem restrictionDegree_eq (n : ℕ) (z : cohomologyDegree k (MonoidAlgebra k G) n) :
    restrictionDegree k H n z = (groupAlgebraExtEquivRepExt k H n).symm
      ((groupAlgebraExtEquivRepExt k G n z).mapExactFunctor (Rep.resFunctor H.subtype)) := rfl

theorem resEven_val (z : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G))) :
    (resEven k H z).val = cohomologyRestriction k H z.val := rfl

variable [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)]
variable (f : StdM k G →ₗ[k] k) (hf : ∀ h : H, f ∘ₗ ρM k G (h : G) = f)
  (hcoc : f ∘ₗ dM k G = 0) (a : ℕ) (ha : Even a)
  (hdeg : ∀ m, m ≠ a → f ∘ₗ lofN k G m = 0)

/-- The norm classes as classes of the group algebra. -/
def normExt (r n : ℕ) : cohomologyDegree k (MonoidAlgebra k G) n :=
  (groupAlgebraExtEquivRepExt k G n).symm (normClass H f hf hcoc a ha hdeg r n)

/-- The quotient classes as classes of the group algebra of the subgroup. -/
def quotExt (r n : ℕ) : cohomologyDegree k (MonoidAlgebra k H) n :=
  (groupAlgebraExtEquivRepExt k H n).symm (quotClass H f hf hcoc a ha hdeg r n)

theorem normExt_zero : normExt k H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 _) := by
  rw [normExt, normClass_zero]
  exact (LinearEquiv.symm_apply_eq _).mpr (groupAlgebraExtEquivRepExt_id k G).symm

theorem quotExt_zero : quotExt k H f hf hcoc a ha hdeg 0 0 = Ext.mk₀ (𝟙 _) := by
  rw [quotExt, quotClass_zero]
  exact (LinearEquiv.symm_apply_eq _).mpr (groupAlgebraExtEquivRepExt_id k H).symm

theorem quotExt_card (n : ℕ) :
    quotExt k H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) n = 0 := by
  rw [quotExt, quotClass_card, map_zero]

/-- The restriction of a norm class, in the cohomology of the group algebras. -/
theorem restriction_normExt (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x)
    (r n m : ℕ) (hn : a + m = n) :
    restrictionDegree k H n (normExt k H f hf hcoc a ha hdeg (r + 1) n) =
      quotExt k H f hf hcoc a ha hdeg (r + 1) n +
        x.comp (quotExt k H f hf hcoc a ha hdeg r m) hn := by
  rw [restrictionDegree_eq, normExt, LinearEquiv.apply_symm_apply,
    res_normClass H f hf hcoc a ha hdeg r n m hn, map_add, hfx, extEquiv_symm_comp,
    LinearEquiv.symm_apply_apply]
  rfl

/-- The coefficients of the norm polynomial. -/
def normCoeff (r : ℕ) : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G)) :=
  ⟨DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) (a * r)
      (normExt k H f hf hcoc a ha hdeg r (a * r)),
    Algebra.subset_adjoin ⟨a * r, ha.mul_right r, _, rfl⟩⟩

/-- The coefficients of the cofactor of the norm polynomial. -/
def quotCoeff (r : ℕ) : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)) :=
  ⟨DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * r)
      (quotExt k H f hf hcoc a ha hdeg r (a * r)),
    Algebra.subset_adjoin ⟨a * r, ha.mul_right r, _, rfl⟩⟩

theorem normCoeff_zero : normCoeff k H f hf hcoc a ha hdeg 0 = 1 := by
  apply Subtype.ext
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k G)) 0
    (normExt k H f hf hcoc a ha hdeg 0 0) = 1
  rw [normExt_zero]
  rfl

theorem quotCoeff_zero : quotCoeff k H f hf hcoc a ha hdeg 0 = 1 := by
  apply Subtype.ext
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) 0
    (quotExt k H f hf hcoc a ha hdeg 0 0) = 1
  rw [quotExt_zero]
  rfl

theorem quotCoeff_card : quotCoeff k H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) = 0 := by
  apply Subtype.ext
  change DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * Fintype.card (G ⧸ H))
    (quotExt k H f hf hcoc a ha hdeg (Fintype.card (G ⧸ H)) (a * Fintype.card (G ⧸ H))) = 0
  rw [quotExt_card, map_zero]

/-- The restriction of a coefficient of the norm polynomial. -/
theorem map_normCoeff (b : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)))
    (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hbx : b.val = DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) a x)
    (hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x) (r : ℕ) :
    resEven k H (normCoeff k H f hf hcoc a ha hdeg (r + 1)) =
      quotCoeff k H f hf hcoc a ha hdeg (r + 1) + b * quotCoeff k H f hf hcoc a ha hdeg r := by
  have hn : a + a * r = a * (r + 1) := by rw [Nat.mul_succ, Nat.add_comm]
  apply Subtype.ext
  rw [resEven_val]
  change cohomologyRestriction k H (DirectSum.of (cohomologyDegree k (MonoidAlgebra k G))
      (a * (r + 1)) (normExt k H f hf hcoc a ha hdeg (r + 1) (a * (r + 1)))) =
    DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * (r + 1))
        (quotExt k H f hf hcoc a ha hdeg (r + 1) (a * (r + 1))) +
      b.val * DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) (a * r)
        (quotExt k H f hf hcoc a ha hdeg r (a * r))
  rw [cohomologyRestriction_of,
    restriction_normExt k H f hf hcoc a ha hdeg x hfx r (a * (r + 1)) (a * r) hn, map_add,
    extOf_comp x _ hn, hbx]

theorem normPoly_monic :
    (∑ r ∈ range (Fintype.card (G ⧸ H) + 1), C (normCoeff k H f hf hcoc a ha hdeg r) *
      X ^ (Fintype.card (G ⧸ H) - r)).Monic :=
  monic_descending _ _ (normCoeff_zero k H f hf hcoc a ha hdeg)

theorem normPoly_map :
    (∑ r ∈ range (Fintype.card (G ⧸ H) + 1), C (normCoeff k H f hf hcoc a ha hdeg r) *
      X ^ (Fintype.card (G ⧸ H) - r)).map (resEven k H).toRingHom =
      ∑ r ∈ range (Fintype.card (G ⧸ H) + 1),
        C (resEven k H (normCoeff k H f hf hcoc a ha hdeg r)) *
          X ^ (Fintype.card (G ⧸ H) - r) := by
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  rfl

omit [Fintype (G ⧸ H)] [LinearOrder (G ⧸ H)] in
include ha hdeg in
/-- The norm polynomial and its linear factor after restriction. -/
theorem exists_normPoly [Finite (G ⧸ H)]
    (b : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)))
    (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hbx : b.val = DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) a x)
    (hfx : (Triv.ofSubgroup H).cls a f hf hcoc = groupAlgebraExtEquivRepExt k H a x) :
    ∃ F : Polynomial (evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G))),
      F.Monic ∧ X + Polynomial.C b ∣ F.map (resEven k H).toRingHom := by
  let _ := Fintype.ofFinite (G ⧸ H)
  let numbering := Fintype.equivFin (G ⧸ H)
  let _ : LinearOrder (G ⧸ H) := LinearOrder.lift' numbering numbering.injective
  refine ⟨_, normPoly_monic k H f hf hcoc a ha hdeg,
    Dvd.intro (∑ r ∈ range (Fintype.card (G ⧸ H)),
      C (quotCoeff k H f hf hcoc a ha hdeg r) * X ^ (Fintype.card (G ⧸ H) - 1 - r)) ?_⟩
  rw [normPoly_map]
  exact (descending_factor b (Fintype.card (G ⧸ H)) _ (quotCoeff k H f hf hcoc a ha hdeg)
    (by rw [normCoeff_zero, map_one, quotCoeff_zero])
    (fun r _ => map_normCoeff k H f hf hcoc a ha hdeg b x hbx hfx r)
    (quotCoeff_card k H f hf hcoc a ha hdeg)).symm

end Factors

private theorem exists_normPoly_of_homogeneous (k : Type u) [Field k] {G : Type u}
    [Group G] [Finite G] (H : Subgroup G)
    (b : evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k H)))
    {a : ℕ} (ha : Even a) (x : cohomologyDegree k (MonoidAlgebra k H) a)
    (hbx : b.val = DirectSum.of (cohomologyDegree k (MonoidAlgebra k H)) a x) :
    ∃ F : Polynomial (evenSubalgebra (k := k) (cohomologyDegree k (MonoidAlgebra k G))),
      F.Monic ∧ X + Polynomial.C b ∣ F.map (resEven k H).toRingHom := by
  obtain ⟨f, hf, hcoc, hdeg, hfx⟩ := (Triv.ofSubgroup H).cls_surjective
    (projective_tower_subgroup H) a (groupAlgebraExtEquivRepExt k H a x)
  exact exists_normPoly k H f hf hcoc a ha hdeg b x hbx hfx

private theorem gradedFixedCosetFactors_intro (k : Type u) [Field k] (P D : ℕ → Type u)
    [∀ n, AddCommGroup (P n)] [∀ n, AddCommGroup (D n)]
    [DirectSum.GRing P] [DirectSum.GRing D] [∀ n, Module k (P n)] [∀ n, Module k (D n)]
    [DirectSum.GAlgebra k P] [DirectSum.GAlgebra k D]
    (restriction : evenSubalgebra (k := k) P →ₐ[k] evenSubalgebra (k := k) D)
    (factor : ∀ (b : evenSubalgebra (k := k) D) (a : ℕ), Even a →
      ∀ x : D a, b.val = DirectSum.of D a x →
        ∃ F : Polynomial (evenSubalgebra (k := k) P), F.Monic ∧
          X + Polynomial.C b ∣ F.map restriction.toRingHom) :
    GradedFixedCosetFactors k P D restriction := by
  rintro b ⟨a, ha, x, hbx⟩
  exact factor b a ha x hbx

/-- The norm polynomial: every homogeneous class of even degree of a subgroup of finite index is
a root, up to sign, of a monic polynomial whose coefficients are restrictions of even classes. -/
theorem fixedCosetFactors (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : FixedCosetFactors k H :=
  gradedFixedCosetFactors_intro k (cohomologyDegree k (MonoidAlgebra k G))
    (cohomologyDegree k (MonoidAlgebra k H)) (resEven k H)
    (fun b _ ha x hbx => exists_normPoly_of_homogeneous k H b ha x hbx)

end Final

end OMA.EV

theorem EvensVenkov.evens_venkov_proved (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite G] : Algebra.FiniteType k (Bialgebra.cohomologyRing k (MonoidAlgebra k G)) :=
  OMA.EV.solution_of_evenCentral_and_norm (fun k _ _ _ _ G _ _ => OMA.EV.groupEvenCentral k G)
    (fun k _ _ _ _ _ _ _ H => OMA.EV.fixedCosetFactors k H) k G
