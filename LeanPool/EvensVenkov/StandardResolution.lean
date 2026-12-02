/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.TensorContraction
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.GroupTheory.Complement

/-! # Bar resolution and chain comparison -/

@[expose] public section

/- The standard resolution as an ungraded contractible differential module -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Std

variable (k G : Type u) [CommRing k] [Group G]

/-- The module of `n`-simplices of the standard resolution. -/
abbrev Nn (n : ℕ) : Type u := MonoidAlgebra k (Fin (n + 1) → G)

/-- All simplices of the standard resolution. The instances are fixed so that the module
structure does not depend on the path by which it is found. -/
def StdM : Type u := ⨁ n, Nn k G n

instance : AddCommGroup (StdM k G) :=
  letI : AddCommMonoid (StdM k G) :=
    DirectSum.instAddCommMonoid ℕ fun n => Nn k G n
  letI : Module k (StdM k G) := (DirectSum.instModule : Module k (⨁ n, Nn k G n))
  Module.addCommMonoidToAddCommGroup k

instance : Module k (StdM k G) := (DirectSum.instModule : Module k (⨁ n, Nn k G n))

/-- The inclusion of the `n`-simplices. -/
def lofN (n : ℕ) : Nn k G n →ₗ[k] StdM k G := DirectSum.lof k ℕ (fun n => Nn k G n) n

/-- The projection onto the `n`-simplices. -/
def compN (n : ℕ) : StdM k G →ₗ[k] Nn k G n := DirectSum.component k ℕ (fun n => Nn k G n) n

variable {k G} in
/-- The linear map out of all simplices with prescribed restrictions to each dimension. -/
def ofFam {N : Type*} [AddCommMonoid N] [Module k N] (φ : ∀ n, Nn k G n →ₗ[k] N) :
    StdM k G →ₗ[k] N :=
  DirectSum.toModule k ℕ N φ

omit [Group G] in
variable {k G} in
theorem ofFam_lof {N : Type*} [AddCommMonoid N] [Module k N] (φ : ∀ n, Nn k G n →ₗ[k] N)
    (n : ℕ) (x : Nn k G n) : ofFam φ (lofN k G n x) = φ n x := by
  have h := DirectSum.toModule_lof k (M := fun n => Nn k G n) (N := N) (φ := φ) n x
  exact h

omit [Group G] in
variable {k G} in
theorem stdM_ext {N : Type*} [AddCommMonoid N] [Module k N] {ψ ψ' : StdM k G →ₗ[k] N}
    (H : ∀ n, ψ ∘ₗ lofN k G n = ψ' ∘ₗ lofN k G n) : ψ = ψ' := by
  have h := DirectSum.linearMap_ext k (M := fun n => Nn k G n) (N := N) (ψ := ψ) (ψ' := ψ') H
  exact h

omit [Group G] in
variable {k G} in
theorem compN_lof_self (n : ℕ) (x : Nn k G n) : compN k G n (lofN k G n x) = x := by
  have h := DirectSum.component.lof_self k (M := fun n => Nn k G n) n x
  exact h

variable {k G} in
theorem compN_lof_ne (n m : ℕ) (h : m ≠ n) (x : Nn k G m) : compN k G n (lofN k G m x) = 0 := by
  have h1 := DirectSum.component.of k (M := fun n => Nn k G n) n m x
  rw [dite_eq_right h] at h1
  exact h1

omit [Group G] in
variable {k G} in
theorem lofN_injective (n : ℕ) : Function.Injective (lofN k G n) := by
  have h := DirectSum.of_injective (β := fun n => Nn k G n) n
  exact h

/-- The differential of the standard resolution. -/
def dN (n : ℕ) : Nn k G (n + 1) →ₗ[k] Nn k G n := Rep.standardComplex.d k G (n + 1)

/-- The cone construction `(g₀, …, gₙ) ↦ (1, g₀, …, gₙ)`. -/
def coneN (n : ℕ) : Nn k G n →ₗ[k] Nn k G (n + 1) :=
  MonoidAlgebra.mapDomainLinearMap k k fun c : Fin (n + 1) → G => (Fin.cons 1 c : Fin (n + 2) → G)

/-- The augmentation. -/
def ε₀ : Nn k G 0 →ₗ[k] k :=
  (Finsupp.linearCombination k fun _ => (1 : k)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The base vertex. -/
def e₀ : Nn k G 0 := MonoidAlgebra.single (fun _ => 1) 1

/-- The diagonal action on simplices. -/
def ρN (n : ℕ) : G →* Module.End k (Nn k G n) := Representation.ofMulAction k G (Fin (n + 1) → G)

variable {k G}

theorem ρN_single (n : ℕ) (g : G) (c : Fin (n + 1) → G) (r : k) :
    ρN k G n g (MonoidAlgebra.single c r) = MonoidAlgebra.single (g • c) r :=
  Representation.ofMulAction_single g c r

omit [Group G] in
theorem ε₀_single (c : Fin 1 → G) (r : k) : ε₀ k G (MonoidAlgebra.single c r) = r := by
  simp [ε₀]

theorem coneN_single (n : ℕ) (c : Fin (n + 1) → G) (r : k) :
    coneN k G n (MonoidAlgebra.single c r) = MonoidAlgebra.single (Fin.cons 1 c) r :=
  MonoidAlgebra.mapDomainLinearMap_single _ _ _

omit [Group G] in
theorem dN_single (n : ℕ) (c : Fin (n + 2) → G) :
    dN k G n (MonoidAlgebra.single c 1) =
      ∑ p : Fin (n + 2), MonoidAlgebra.single (c ∘ p.succAbove) ((-1 : k) ^ p.val) :=
  Rep.standardComplex.d_of c

theorem dN_dN (n : ℕ) : dN k G n ∘ₗ dN k G (n + 1) = 0 := by
  have h := (Rep.standardComplex k G).d_comp_d (n + 2) (n + 1) n
  have h2 := congrArg (fun f => (Rep.Hom.hom f).toLinearMap) h
  simp only [Rep.hom_comp_toLinearMap, Rep.standardComplex.d_eq] at h2
  exact h2

theorem dN_ρN (n : ℕ) (g : G) : dN k G n ∘ₗ ρN k G (n + 1) g = ρN k G n g ∘ₗ dN k G n := by
  have h := ((Rep.standardComplex k G).d (n + 1) n).hom.isIntertwining' g
  rw [Rep.standardComplex.d_eq] at h
  exact h

theorem ε₀_ρN (g : G) : ε₀ k G ∘ₗ ρN k G 0 g = ε₀ k G := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [ρN_single, ε₀_single]

theorem ε₀_dN : ε₀ k G ∘ₗ dN k G 0 = 0 := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp [dN_single, Fin.sum_univ_two, ε₀_single]

theorem ε₀_e₀ : ε₀ k G (e₀ k G) = 1 := ε₀_single _ _

theorem dN_single_zero (c : Fin 2 → G) :
    dN k G 0 (MonoidAlgebra.single c 1) =
      MonoidAlgebra.single (c ∘ (0 : Fin 2).succAbove) 1 -
        MonoidAlgebra.single (c ∘ (1 : Fin 2).succAbove) 1 :=
  (dN_single 0 c).trans (by simp [Fin.sum_univ_two, sub_eq_add_neg])

/-- The cone is a contraction in degree zero. -/
theorem dN_coneN_zero : dN k G 0 ∘ₗ coneN k G 0 = LinearMap.id - (ε₀ k G).smulRight (e₀ k G) := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, coneN_single, dN_single_zero,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, ε₀_single, one_smul, e₀]
  have h0 : (Fin.cons 1 c : Fin 2 → G) ∘ (0 : Fin 2).succAbove = c := by
    funext i
    simp
  have h1 : (Fin.cons 1 c : Fin 2 → G) ∘ (1 : Fin 2).succAbove = fun _ => 1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  rw [h0, h1]

/-- The cone is a contraction in positive degrees. -/
theorem dN_coneN_succ (n : ℕ) :
    dN k G (n + 1) ∘ₗ coneN k G (n + 1) + coneN k G n ∘ₗ dN k G n = LinearMap.id := by
  refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, MonoidAlgebra.lsingle_apply, coneN_single,
    dN_single, LinearMap.id_apply, map_sum]
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons 1 c : Fin (n + 3) → G) ∘ (0 : Fin (n + 3)).succAbove = c := by
    funext i
    simp
  have hs : ∀ q : Fin (n + 2), (Fin.cons 1 c : Fin (n + 3) → G) ∘ q.succ.succAbove =
      Fin.cons 1 (c ∘ q.succAbove) := by
    intro q
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [h0]
  simp only [hs, Fin.val_zero, pow_zero, Fin.val_succ]
  rw [add_assoc, ← sum_add_distrib]
  have hz : ∀ q : Fin (n + 2),
      MonoidAlgebra.single (Fin.cons 1 (c ∘ q.succAbove) : Fin (n + 2) → G) ((-1 : k) ^
        (q.val + 1)) +
        MonoidAlgebra.single (Fin.cons 1 (c ∘ q.succAbove)) ((-1 : k) ^ q.val) = 0 := by
    intro q
    rw [← MonoidAlgebra.single_add, pow_succ, mul_neg_one, neg_add_cancel,
      MonoidAlgebra.single_zero]
  simp only [hz, sum_const_zero, add_zero]

variable (k G)

/-- The summands of the differential. -/
def dFam : ∀ n, Nn k G n →ₗ[k] StdM k G
  | 0 => 0
  | n + 1 => lofN k G n ∘ₗ dN k G n

/-- The summands of the augmentation. -/
def εFam : ∀ n, Nn k G n →ₗ[k] k
  | 0 => ε₀ k G
  | _ + 1 => 0

/-- The differential on all simplices. -/
def dM : Module.End k (StdM k G) := ofFam (dFam k G)

/-- The contraction on all simplices. -/
def sM : Module.End k (StdM k G) :=
  ofFam fun n => lofN k G (n + 1) ∘ₗ coneN k G n

/-- The augmentation on all simplices. -/
def εM : StdM k G →ₗ[k] k := ofFam (εFam k G)

/-- The projection onto the simplices of a given parity. -/
def PM (a : ZMod 2) : Module.End k (StdM k G) :=
  ofFam fun n => if (n : ZMod 2) = a then lofN k G n else 0

/-- The base vertex among all simplices. -/
def eM : StdM k G := lofN k G 0 (e₀ k G)

/-- The diagonal action on all simplices. -/
def ρM : G →* Module.End k (StdM k G) where
  toFun g := ofFam fun n => lofN k G n ∘ₗ ρN k G n g
  map_one' := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, ofFam_lof]
    simp
  map_mul' g h := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, mul_apply_eq_comp, ofFam_lof, map_mul]

variable {k G}

omit [Group G] in
@[simp] theorem dM_lof_zero (x : Nn k G 0) : dM k G (lofN k G 0 x) = 0 := by
  rw [dM, ofFam_lof]
  rfl

omit [Group G] in
@[simp] theorem dM_lof_succ (n : ℕ) (x : Nn k G (n + 1)) :
    dM k G (lofN k G (n + 1) x) = lofN k G n (dN k G n x) := by
  rw [dM, ofFam_lof]
  rfl

@[simp] theorem sM_lof (n : ℕ) (x : Nn k G n) :
    sM k G (lofN k G n x) = lofN k G (n + 1) (coneN k G n x) := by
  rw [sM, ofFam_lof]
  rfl

omit [Group G] in
@[simp] theorem εM_lof_zero (x : Nn k G 0) : εM k G (lofN k G 0 x) = ε₀ k G x := by
  rw [εM, ofFam_lof]
  rfl

omit [Group G] in
@[simp] theorem εM_lof_succ (n : ℕ) (x : Nn k G (n + 1)) : εM k G (lofN k G (n + 1) x) = 0 := by
  rw [εM, ofFam_lof]
  rfl

omit [Group G] in
theorem PM_lof (a : ZMod 2) (n : ℕ) (x : Nn k G n) :
    PM k G a (lofN k G n x) = if (n : ZMod 2) = a then lofN k G n x else 0 := by
  rw [PM, ofFam_lof]
  split_ifs <;> rfl

@[simp] theorem ρM_lof (g : G) (n : ℕ) (x : Nn k G n) :
    ρM k G g (lofN k G n x) = lofN k G n (ρN k G n g x) :=
  ofFam_lof _ n x

theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem zmod_succ_eq (n : ℕ) (a : ZMod 2) : ((n + 1 : ℕ) : ZMod 2) = a ↔ (n : ZMod 2) = a + 1 := by
  rw [Nat.cast_succ]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  constructor
  · intro h
    rw [← h, add_assoc, h2, add_zero]
  · intro h
    rw [h, add_assoc, h2, add_zero]

variable (k G)

/-- The standard resolution as a graded contractible differential module. -/
def stdCx : ParCx k (StdM k G) where
  P := PM k G
  d := dM k G
  s := sM k G
  ε := εM k G
  e := eM k G
  P_add := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, PM_lof, one_apply_eq_self]
    rcases zmod_two_cases (n : ZMod 2) with h | h <;> simp [h]
  P_P a b := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, mul_apply_eq_comp, PM_lof]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, PM_lof]
      split_ifs with h
      · rw [PM_lof, ite_eq_left h]
      · rw [map_zero]
    · rw [ite_eq_right hab, LinearMap.zero_apply]
      split_ifs with h
      · rw [PM_lof, ite_eq_right (fun h' => hab (h'.symm.trans h))]
      · rw [map_zero]
  d_P a := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, mul_apply_eq_comp, PM_lof]
    cases n with
    | zero =>
      split_ifs <;> simp
    | succ n =>
      rw [dM_lof_succ, PM_lof]
      by_cases h : ((n + 1 : ℕ) : ZMod 2) = a
      · rw [ite_eq_left h, ite_eq_left ((zmod_succ_eq n a).mp h), dM_lof_succ]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ((zmod_succ_eq n a).mpr h')), map_zero]
  s_P a := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, mul_apply_eq_comp, PM_lof, sM_lof]
    by_cases h : (n : ZMod 2) = a
    · have h' : ((n + 1 : ℕ) : ZMod 2) = a + 1 := by rw [Nat.cast_succ, h]
      rw [ite_eq_left h, ite_eq_left h', sM_lof]
    · have h' : ¬ ((n + 1 : ℕ) : ZMod 2) = a + 1 := by
        rw [Nat.cast_succ]
        exact fun e => h (add_right_cancel e)
      rw [ite_eq_right h, ite_eq_right h', map_zero]
  ε_P := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, PM_lof, LinearMap.zero_apply]
    cases n with
    | zero => simp
    | succ n => split_ifs <;> simp
  P_e := by
    rw [eM, PM_lof, ite_eq_left (by simp)]
  d_e := dM_lof_zero _
  ε_e := by
    rw [eM, εM_lof_zero, ε₀_e₀]
  ε_d := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    cases n with
    | zero => simp
    | succ n =>
      rw [dM_lof_succ]
      cases n with
      | zero =>
        rw [εM_lof_zero]
        exact congrArg (fun f : Nn k G 1 →ₗ[k] k => f x) ε₀_dN
      | succ n => simp
  ε_s := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp
  htpy := by
    refine stdM_ext fun n => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self, LinearMap.smulRight_apply, sM_lof,
      dM_lof_succ]
    cases n with
    | zero =>
      rw [dM_lof_zero, map_zero, add_zero, εM_lof_zero]
      have h := congrArg (fun f : Nn k G 0 →ₗ[k] Nn k G 0 => f x) dN_coneN_zero
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply] at h
      rw [h, map_sub, map_smul]
      rfl
    | succ n =>
      rw [dM_lof_succ, sM_lof, εM_lof_succ, zero_smul, sub_zero, ← map_add]
      have h := congrArg (fun f : Nn k G (n + 1) →ₗ[k] Nn k G (n + 1) => f x) (dN_coneN_succ n)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply] at h
      rw [h]

variable {k G}

theorem ρM_PM (g : G) (a : ZMod 2) : ρM k G g * PM k G a = PM k G a * ρM k G g := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, PM_lof, ρM_lof]
  split_ifs <;> simp

theorem ρM_dM (g : G) : ρM k G g * dM k G = dM k G * ρM k G g := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, mul_apply_eq_comp, ρM_lof]
  cases n with
  | zero => simp
  | succ n =>
    rw [dM_lof_succ, dM_lof_succ, ρM_lof]
    exact congrArg _ (congrArg (fun f : Nn k G (n + 1) →ₗ[k] Nn k G n => f x) (dN_ρN n g)).symm

theorem εM_ρM (g : G) : εM k G ∘ₗ ρM k G g = εM k G := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, ρM_lof]
  cases n with
  | zero =>
    rw [εM_lof_zero, εM_lof_zero]
    exact congrArg (fun f : Nn k G 0 →ₗ[k] k => f x) (ε₀_ρN g)
  | succ n => simp

end Std

end OMA.EV

/- The comparison theorem for the standard resolution -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Engine

/-- A group acting on `G` by left translations through a homomorphism, together with an
equivariant coordinate map to the acting group. This makes the simplices of `G` free over the
acting group. -/
structure Triv (Γ : Type*) [Group Γ] (G : Type u) [Group G] where
  /-- The group homomorphism along which to restrict the standard resolution. -/
  φ : Γ →* G
  /-- The coordinate map equivariant for the chosen left action. -/
  τ : G → Γ
  τ_mul : ∀ γ g, τ (φ γ * g) = γ * τ g

/-- The group itself. -/
def Triv.self (G : Type u) [Group G] : Triv G G where
  φ := MonoidHom.id G
  τ := id
  τ_mul _ _ := rfl

/-- A subgroup, with the retraction given by a right transversal. -/
def Triv.ofSubgroup {G : Type u} [Group G] (H : Subgroup G) : Triv H G where
  φ := H.subtype
  τ g := ((Classical.choose_spec (H.exists_isComplement_right 1)).1.equiv g).fst
  τ_mul h g := congrArg Prod.fst
    ((Classical.choose_spec (H.exists_isComplement_right 1)).1.equiv_mul_left h g)

theorem CTarget.htpy_apply {k : Type*} [CommRing k] {Γ : Type*} [Monoid Γ] {T : Type*}
    [AddCommGroup T] [Module k T] (𝒯 : CTarget k Γ T) (y : T) :
    𝒯.D (𝒯.s y) = y - 𝒯.ε y • 𝒯.e - 𝒯.s (𝒯.D y) := by
  have h := congrArg (fun F : Module.End k T => F y) 𝒯.htpy
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.smulRight_apply] at h
  rw [← h, add_sub_cancel_right]

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)

omit [Group G] in
theorem Nn_ext {n : ℕ} {T : Type*} [AddCommGroup T] [Module k T] {A B : Nn k G n →ₗ[k] T}
    (h : ∀ c, A (MonoidAlgebra.single c 1) = B (MonoidAlgebra.single c 1)) : A = B :=
  MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring (h c)

namespace Triv

/-- The action on the simplices of a fixed dimension. -/
def ρn (n : ℕ) : Γ →* Module.End k (Nn k G n) := (ρN k G n).comp t.φ

/-- The action on all simplices. -/
def ρm : Γ →* Module.End k (StdM k G) := (ρM k G).comp t.φ

theorem ρm_lof (γ : Γ) (n : ℕ) (x : Nn k G n) :
    t.ρm γ (lofN k G n x) = lofN k G n (t.ρn n γ x) := ρM_lof _ n x

theorem lof_ρn (γ : Γ) (n : ℕ) : lofN k G n ∘ₗ t.ρn n γ = t.ρm γ ∘ₗ lofN k G n :=
  LinearMap.ext fun x => (t.ρm_lof γ n x).symm

theorem dN_ρn (n : ℕ) (γ : Γ) : dN k G n ∘ₗ t.ρn (n + 1) γ = t.ρn n γ ∘ₗ dN k G n :=
  dN_ρN n (t.φ γ)

section Average

variable {T : Type*} [AddCommGroup T] [Module k T] (ρT : Γ →* Module.End k T)

/-- The equivariant map with prescribed values on the simplices starting at the base point of
their orbit. -/
def av (n : ℕ) (A : Nn k G n →ₗ[k] T) : Nn k G n →ₗ[k] T :=
  (MonoidAlgebra.basis (Fin (n + 1) → G) k).constr k fun c =>
    ρT (t.τ (c 0)) (A (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1))

theorem av_single (n : ℕ) (A : Nn k G n →ₗ[k] T) (c : Fin (n + 1) → G) :
    t.av ρT n A (MonoidAlgebra.single c 1) =
      ρT (t.τ (c 0)) (A (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1)) := by
  have h := (MonoidAlgebra.basis (Fin (n + 1) → G) k).constr_basis k (fun c =>
    ρT (t.τ (c 0)) (A (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1))) c
  rwa [MonoidAlgebra.basis_apply] at h

theorem av_equivariant (n : ℕ) (A : Nn k G n →ₗ[k] T) (γ : Γ) :
    t.av ρT n A ∘ₗ t.ρn n γ = ρT γ ∘ₗ t.av ρT n A := by
  apply Nn_ext
  intro c
  simp only [LinearMap.comp_apply, ρn, MonoidHom.comp_apply, ρN_single, t.av_single]
  have h0 : (t.φ γ • c) 0 = t.φ γ * c 0 := rfl
  rw [h0, t.τ_mul, map_mul, map_mul, mul_inv_rev, mul_smul, inv_smul_smul]
  rfl

theorem av_of_equivariant (n : ℕ) (A : Nn k G n →ₗ[k] T)
    (hA : ∀ γ, A ∘ₗ t.ρn n γ = ρT γ ∘ₗ A) : t.av ρT n A = A := by
  apply Nn_ext
  intro c
  rw [t.av_single]
  have h := congrArg (fun f : Nn k G n →ₗ[k] T =>
    f (MonoidAlgebra.single ((t.φ (t.τ (c 0)))⁻¹ • c) 1)) (hA (t.τ (c 0)))
  simp only [LinearMap.comp_apply, ρn, MonoidHom.comp_apply, ρN_single, smul_inv_smul] at h
  exact h.symm

theorem comp_av {T' : Type*} [AddCommGroup T'] [Module k T'] (ρT' : Γ →* Module.End k T')
    (n : ℕ) (A : Nn k G n →ₗ[k] T) (B : T →ₗ[k] T') (hB : ∀ γ, B ∘ₗ ρT γ = ρT' γ ∘ₗ B) :
    B ∘ₗ t.av ρT n A = t.av ρT' n (B ∘ₗ A) := by
  apply Nn_ext
  intro c
  rw [LinearMap.comp_apply, t.av_single, t.av_single, LinearMap.comp_apply]
  exact congrArg (fun f : T →ₗ[k] T' => f _) (hB _)

theorem av_zero (n : ℕ) : t.av ρT n (0 : Nn k G n →ₗ[k] T) = 0 := by
  apply Nn_ext
  intro c
  rw [t.av_single, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- A functional invariant under the group is unchanged by averaging. -/
theorem comp_av_invariant (n : ℕ) (A : Nn k G n →ₗ[k] T) (ψ : T →ₗ[k] k)
    (hψ : ∀ γ, ψ ∘ₗ ρT γ = ψ) (hA : ∀ γ, (ψ ∘ₗ A) ∘ₗ t.ρn n γ = ψ ∘ₗ A) :
    ψ ∘ₗ t.av ρT n A = ψ ∘ₗ A := by
  rw [t.comp_av ρT (1 : Γ →* Module.End k k) n A ψ (fun γ => by rw [hψ]; rfl)]
  exact t.av_of_equivariant _ n _ (fun γ => by rw [hA]; rfl)

end Average

section Lift

variable {T : Type*} [AddCommGroup T] [Module k T] (𝒯 : CTarget k Γ T)
  (f : StdM k G →ₗ[k] k)

/-- The graded pieces of the lift of a cocycle to a contractible target. -/
def liftN : ∀ n, Nn k G n →ₗ[k] T
  | 0 => t.av 𝒯.ρ 0 ((f ∘ₗ lofN k G 0).smulRight 𝒯.e)
  | n + 1 => t.av 𝒯.ρ (n + 1)
      ((f ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e + 𝒯.s ∘ₗ liftN n ∘ₗ dN k G n)

/-- The lift of a cocycle to a contractible target. -/
def lift : StdM k G →ₗ[k] T := ofFam (t.liftN 𝒯 f)

theorem lift_lof (n : ℕ) (x : Nn k G n) : t.lift 𝒯 f (lofN k G n x) = t.liftN 𝒯 f n x :=
  ofFam_lof _ n x

theorem liftN_equivariant (n : ℕ) (γ : Γ) :
    t.liftN 𝒯 f n ∘ₗ t.ρn n γ = 𝒯.ρ γ ∘ₗ t.liftN 𝒯 f n := by
  cases n <;> exact t.av_equivariant 𝒯.ρ _ _ γ

theorem lift_equivariant (γ : Γ) : t.lift 𝒯 f ∘ₗ t.ρm γ = 𝒯.ρ γ ∘ₗ t.lift 𝒯 f := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, ρm_lof, lift_lof]
  exact congrArg (fun F : Nn k G n →ₗ[k] T => F x) (t.liftN_equivariant 𝒯 f n γ)

variable (hinv : ∀ γ, f ∘ₗ t.ρm γ = f) (hcoc : f ∘ₗ dM k G = 0)

include hinv in
theorem f_lof_invariant (n : ℕ) (γ : Γ) :
    (f ∘ₗ lofN k G n) ∘ₗ t.ρn n γ = f ∘ₗ lofN k G n := by
  rw [LinearMap.comp_assoc, t.lof_ρn, ← LinearMap.comp_assoc, hinv]

include hinv in
theorem ε_liftN (n : ℕ) : 𝒯.ε ∘ₗ t.liftN 𝒯 f n = f ∘ₗ lofN k G n := by
  have h0 : ∀ m, 𝒯.ε ∘ₗ (f ∘ₗ lofN k G m).smulRight 𝒯.e = f ∘ₗ lofN k G m := by
    intro m
    refine LinearMap.ext fun x => ?_
    simp [𝒯.ε_e]
  cases n with
  | zero =>
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ 0 _ = _
    rw [t.comp_av_invariant 𝒯.ρ 0 _ 𝒯.ε 𝒯.ε_ρ (by rw [h0]; exact t.f_lof_invariant f hinv 0), h0]
  | succ n =>
    have h1 : 𝒯.ε ∘ₗ ((f ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e +
        𝒯.s ∘ₗ t.liftN 𝒯 f n ∘ₗ dN k G n) = f ∘ₗ lofN k G (n + 1) := by
      rw [LinearMap.comp_add, h0, ← LinearMap.comp_assoc, 𝒯.ε_s, LinearMap.zero_comp, add_zero]
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av_invariant 𝒯.ρ (n + 1) _ 𝒯.ε 𝒯.ε_ρ
      (by rw [h1]; exact t.f_lof_invariant f hinv (n + 1)), h1]

theorem D_liftN_zero : 𝒯.D ∘ₗ t.liftN 𝒯 f 0 = 0 := by
  change 𝒯.D ∘ₗ t.av 𝒯.ρ 0 _ = _
  rw [t.comp_av 𝒯.ρ 𝒯.ρ 0 _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
  have h : 𝒯.D ∘ₗ (f ∘ₗ lofN k G 0).smulRight 𝒯.e = 0 := by
    refine LinearMap.ext fun x => ?_
    simp [𝒯.D_e]
  rw [h, t.av_zero]

include hinv hcoc in
theorem D_liftN_succ (n : ℕ) :
    𝒯.D ∘ₗ t.liftN 𝒯 f (n + 1) = t.liftN 𝒯 f n ∘ₗ dN k G n := by
  have key : ∀ n, 𝒯.D ∘ₗ t.liftN 𝒯 f n ∘ₗ dN k G n = 0 →
      𝒯.D ∘ₗ t.liftN 𝒯 f (n + 1) = t.liftN 𝒯 f n ∘ₗ dN k G n := by
    intro n h0
    change 𝒯.D ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av 𝒯.ρ 𝒯.ρ (n + 1) _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
    have hA : 𝒯.D ∘ₗ ((f ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e +
        𝒯.s ∘ₗ t.liftN 𝒯 f n ∘ₗ dN k G n) = t.liftN 𝒯 f n ∘ₗ dN k G n := by
      refine LinearMap.ext fun x => ?_
      have hD : 𝒯.D (t.liftN 𝒯 f n (dN k G n x)) = 0 :=
        congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x) h0
      have hε : 𝒯.ε (t.liftN 𝒯 f n (dN k G n x)) = 0 := by
        have h1 := congrArg (fun F : Nn k G n →ₗ[k] k => F (dN k G n x)) (t.ε_liftN 𝒯 f hinv n)
        have h2 := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) hcoc
        simp only [LinearMap.comp_apply, dM_lof_succ, LinearMap.zero_apply] at h1 h2
        rw [h1, h2]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
        map_smul, 𝒯.D_e, smul_zero, zero_add]
      rw [𝒯.htpy_apply, hD, hε, zero_smul, map_zero, sub_zero, sub_zero]
    rw [hA]
    refine t.av_of_equivariant 𝒯.ρ (n + 1) _ (fun γ => ?_)
    rw [LinearMap.comp_assoc, t.dN_ρn, ← LinearMap.comp_assoc, t.liftN_equivariant,
      LinearMap.comp_assoc]
  induction n with
  | zero =>
    exact key 0 (by rw [← LinearMap.comp_assoc, t.D_liftN_zero, LinearMap.zero_comp])
  | succ n ih =>
    exact key (n + 1) (by
      rw [← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, dN_dN, LinearMap.comp_zero])

include hinv hcoc in
theorem D_lift : 𝒯.D ∘ₗ t.lift 𝒯 f = t.lift 𝒯 f ∘ₗ dM k G := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, lift_lof]
  cases n with
  | zero =>
    rw [dM_lof_zero, map_zero]
    exact congrArg (fun F : Nn k G 0 →ₗ[k] T => F x) (t.D_liftN_zero 𝒯 f)
  | succ n =>
    rw [dM_lof_succ, lift_lof]
    exact congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x) (t.D_liftN_succ 𝒯 f hinv hcoc n)

include hinv in
theorem ε_lift : 𝒯.ε ∘ₗ t.lift 𝒯 f = f := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, lift_lof]
  exact congrArg (fun F : Nn k G n →ₗ[k] k => F x) (t.ε_liftN 𝒯 f hinv n)

end Lift

section Homotopy

variable {T : Type*} [AddCommGroup T] [Module k T] (𝒯 : CTarget k Γ T)
  (C : StdM k G →ₗ[k] T) (u : StdM k G →ₗ[k] k)

/-- The graded pieces of a null-homotopy. -/
def htpyN : ∀ n, Nn k G n →ₗ[k] T
  | 0 => t.av 𝒯.ρ 0 (𝒯.s ∘ₗ C ∘ₗ lofN k G 0 + (u ∘ₗ lofN k G 0).smulRight 𝒯.e)
  | n + 1 => t.av 𝒯.ρ (n + 1)
      (𝒯.s ∘ₗ (C ∘ₗ lofN k G (n + 1) - htpyN n ∘ₗ dN k G n) +
        (u ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e)

/-- The null-homotopy. -/
def htpy : StdM k G →ₗ[k] T := ofFam (t.htpyN 𝒯 C u)

theorem htpy_lof (n : ℕ) (x : Nn k G n) : t.htpy 𝒯 C u (lofN k G n x) = t.htpyN 𝒯 C u n x :=
  ofFam_lof _ n x

theorem htpyN_equivariant (n : ℕ) (γ : Γ) :
    t.htpyN 𝒯 C u n ∘ₗ t.ρn n γ = 𝒯.ρ γ ∘ₗ t.htpyN 𝒯 C u n := by
  cases n <;> exact t.av_equivariant 𝒯.ρ _ _ γ

theorem htpy_equivariant (γ : Γ) : t.htpy 𝒯 C u ∘ₗ t.ρm γ = 𝒯.ρ γ ∘ₗ t.htpy 𝒯 C u := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, ρm_lof, htpy_lof]
  exact congrArg (fun F : Nn k G n →ₗ[k] T => F x) (t.htpyN_equivariant 𝒯 C u n γ)

variable (hCeq : ∀ γ, C ∘ₗ t.ρm γ = 𝒯.ρ γ ∘ₗ C) (hCD : 𝒯.D ∘ₗ C = C ∘ₗ dM k G)
  (huinv : ∀ γ, u ∘ₗ t.ρm γ = u) (hCu : 𝒯.ε ∘ₗ C = u ∘ₗ dM k G)

include hCeq in
theorem C_lof_equivariant (n : ℕ) (γ : Γ) :
    (C ∘ₗ lofN k G n) ∘ₗ t.ρn n γ = 𝒯.ρ γ ∘ₗ C ∘ₗ lofN k G n := by
  rw [LinearMap.comp_assoc, t.lof_ρn, ← LinearMap.comp_assoc, hCeq, LinearMap.comp_assoc]

include huinv in
theorem ε_htpyN (n : ℕ) : 𝒯.ε ∘ₗ t.htpyN 𝒯 C u n = u ∘ₗ lofN k G n := by
  have h0 : ∀ m, 𝒯.ε ∘ₗ (u ∘ₗ lofN k G m).smulRight 𝒯.e = u ∘ₗ lofN k G m := by
    intro m
    refine LinearMap.ext fun x => ?_
    simp [𝒯.ε_e]
  cases n with
  | zero =>
    have h1 : 𝒯.ε ∘ₗ (𝒯.s ∘ₗ C ∘ₗ lofN k G 0 + (u ∘ₗ lofN k G 0).smulRight 𝒯.e) =
        u ∘ₗ lofN k G 0 := by
      rw [LinearMap.comp_add, h0, ← LinearMap.comp_assoc, 𝒯.ε_s, LinearMap.zero_comp]
      exact zero_add _
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ 0 _ = _
    rw [t.comp_av_invariant 𝒯.ρ 0 _ 𝒯.ε 𝒯.ε_ρ
      (by rw [h1]; exact t.f_lof_invariant u huinv 0), h1]
  | succ n =>
    have h1 : 𝒯.ε ∘ₗ (𝒯.s ∘ₗ (C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n) +
        (u ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e) = u ∘ₗ lofN k G (n + 1) := by
      rw [LinearMap.comp_add, h0, ← LinearMap.comp_assoc, 𝒯.ε_s, LinearMap.zero_comp, zero_add]
    change 𝒯.ε ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av_invariant 𝒯.ρ (n + 1) _ 𝒯.ε 𝒯.ε_ρ
      (by rw [h1]; exact t.f_lof_invariant u huinv (n + 1)), h1]

include hCeq hCD hCu in
theorem D_htpyN_zero : 𝒯.D ∘ₗ t.htpyN 𝒯 C u 0 = C ∘ₗ lofN k G 0 := by
  change 𝒯.D ∘ₗ t.av 𝒯.ρ 0 _ = _
  rw [t.comp_av 𝒯.ρ 𝒯.ρ 0 _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
  have hA : 𝒯.D ∘ₗ (𝒯.s ∘ₗ C ∘ₗ lofN k G 0 + (u ∘ₗ lofN k G 0).smulRight 𝒯.e) =
      C ∘ₗ lofN k G 0 := by
    refine LinearMap.ext fun x => ?_
    have hD : 𝒯.D (C (lofN k G 0 x)) = 0 := by
      have h := congrArg (fun F : StdM k G →ₗ[k] T => F (lofN k G 0 x)) hCD
      simp only [LinearMap.comp_apply, dM_lof_zero, map_zero] at h
      exact h
    have hε : 𝒯.ε (C (lofN k G 0 x)) = 0 := by
      have h := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G 0 x)) hCu
      simp only [LinearMap.comp_apply, dM_lof_zero, map_zero] at h
      exact h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
      map_smul, 𝒯.D_e, smul_zero, add_zero]
    rw [𝒯.htpy_apply, hD, hε, zero_smul, map_zero, sub_zero, sub_zero]
  rw [hA]
  exact t.av_of_equivariant 𝒯.ρ 0 _ (t.C_lof_equivariant 𝒯 C hCeq 0)

include hCeq hCD huinv hCu in
theorem D_htpyN_succ (n : ℕ) : 𝒯.D ∘ₗ t.htpyN 𝒯 C u (n + 1) =
    C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
  have key : ∀ n, 𝒯.D ∘ₗ t.htpyN 𝒯 C u n ∘ₗ dN k G n = C ∘ₗ lofN k G n ∘ₗ dN k G n →
      𝒯.D ∘ₗ t.htpyN 𝒯 C u (n + 1) =
        C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
    intro n h0
    change 𝒯.D ∘ₗ t.av 𝒯.ρ (n + 1) _ = _
    rw [t.comp_av 𝒯.ρ 𝒯.ρ (n + 1) _ 𝒯.D (fun γ => 𝒯.D_ρ γ)]
    have hA : 𝒯.D ∘ₗ (𝒯.s ∘ₗ (C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n) +
        (u ∘ₗ lofN k G (n + 1)).smulRight 𝒯.e) =
        C ∘ₗ lofN k G (n + 1) - t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
      refine LinearMap.ext fun x => ?_
      have hD : 𝒯.D (C (lofN k G (n + 1) x) - t.htpyN 𝒯 C u n (dN k G n x)) = 0 := by
        have h1 := congrArg (fun F : StdM k G →ₗ[k] T => F (lofN k G (n + 1) x)) hCD
        have h2 := congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x) h0
        simp only [LinearMap.comp_apply, dM_lof_succ] at h1 h2
        rw [map_sub, h1, h2, sub_self]
      have hε : 𝒯.ε (C (lofN k G (n + 1) x) - t.htpyN 𝒯 C u n (dN k G n x)) = 0 := by
        have h1 := congrArg (fun F : StdM k G →ₗ[k] k => F (lofN k G (n + 1) x)) hCu
        have h2 := congrArg (fun F : Nn k G n →ₗ[k] k => F (dN k G n x))
          (t.ε_htpyN 𝒯 C u huinv n)
        simp only [LinearMap.comp_apply, dM_lof_succ] at h1 h2
        rw [map_sub, h1, h2, sub_self]
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smulRight_apply, map_add,
        map_smul, 𝒯.D_e, smul_zero, add_zero, LinearMap.sub_apply]
      rw [𝒯.htpy_apply, hD, hε, zero_smul, map_zero, sub_zero, sub_zero]
    rw [hA]
    refine t.av_of_equivariant 𝒯.ρ (n + 1) _ (fun γ => ?_)
    have e1 := t.C_lof_equivariant 𝒯 C hCeq (n + 1) γ
    have e2 : (t.htpyN 𝒯 C u n ∘ₗ dN k G n) ∘ₗ t.ρn (n + 1) γ =
        𝒯.ρ γ ∘ₗ t.htpyN 𝒯 C u n ∘ₗ dN k G n := by
      rw [LinearMap.comp_assoc, t.dN_ρn, ← LinearMap.comp_assoc, t.htpyN_equivariant,
        LinearMap.comp_assoc]
    rw [LinearMap.sub_comp, LinearMap.comp_sub, e1, e2]
  induction n with
  | zero =>
    exact key 0 (by
      rw [← LinearMap.comp_assoc, t.D_htpyN_zero 𝒯 C u hCeq hCD hCu, LinearMap.comp_assoc])
  | succ n ih =>
    refine key (n + 1) ?_
    rw [← LinearMap.comp_assoc, ih, LinearMap.sub_comp, LinearMap.comp_assoc,
      LinearMap.comp_assoc, dN_dN, LinearMap.comp_zero, sub_zero]

include hCeq hCD huinv hCu in
/-- A chain map into a contractible target which is zero on augmentations up to the coboundary
of `u` is null-homotopic. -/
theorem htpy_spec : C = 𝒯.D ∘ₗ t.htpy 𝒯 C u + t.htpy 𝒯 C u ∘ₗ dM k G := by
  refine stdM_ext fun n => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, htpy_lof]
  cases n with
  | zero =>
    rw [dM_lof_zero, map_zero, add_zero]
    exact (congrArg (fun F : Nn k G 0 →ₗ[k] T => F x)
      (t.D_htpyN_zero 𝒯 C u hCeq hCD hCu)).symm
  | succ n =>
    rw [dM_lof_succ, htpy_lof]
    have h := congrArg (fun F : Nn k G (n + 1) →ₗ[k] T => F x)
      (t.D_htpyN_succ 𝒯 C u hCeq hCD huinv hCu n)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
    rw [h, sub_add_cancel]

include hCeq hCD huinv hCu in
/-- Cocycles of the target pull back along a null-homotopic map to coboundaries. -/
theorem exists_cobound (Ψ : T →ₗ[k] k) (hΨD : Ψ ∘ₗ 𝒯.D = 0) (hΨ : ∀ γ, Ψ ∘ₗ 𝒯.ρ γ = Ψ) :
    ∃ w : StdM k G →ₗ[k] k, (∀ γ, w ∘ₗ t.ρm γ = w) ∧ Ψ ∘ₗ C = w ∘ₗ dM k G := by
  refine ⟨Ψ ∘ₗ t.htpy 𝒯 C u, fun γ => ?_, ?_⟩
  · rw [LinearMap.comp_assoc, t.htpy_equivariant, ← LinearMap.comp_assoc, hΨ]
  · conv_lhs => rw [t.htpy_spec 𝒯 C u hCeq hCD huinv hCu]
    rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hΨD, LinearMap.zero_comp, zero_add,
      LinearMap.comp_assoc]

end Homotopy

end Triv

end Engine

end OMA.EV
