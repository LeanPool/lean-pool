/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GrothendieckTeichmullerGroup.FreeProfinite
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Ring

/-!
# The endomorphisms of `F̂₂` in the definition of the Grothendieck–Teichmüller group

Let `F̂₂` be the free profinite group on `x`, `y`. The profinite Grothendieck–Teichmüller group is
defined by the pairs `(λ, f)`, `λ ∈ Ẑ^*`, `f` in the closed derived subgroup of `F̂₂`, that satisfy
the relations (I), (II), (III) and for which the endomorphism `x ↦ x^λ`, `y ↦ f⁻¹ y^λ f` is an
automorphism. This file shows that the last condition follows from (I) and (II).

* `bijective_gtHom`: if `λ` is a unit and `(λ, f)` satisfies (I) and (II), the endomorphism is an
  automorphism. The relation (III) and the condition that `f` be in the derived subgroup are not
  used.
* `not_surjective_gtHom`: without (II) this fails, even with (I): `λ = 1` and `f = y x y⁻¹ x⁻¹`.
* `image_z`: (I) and (II) imply that the endomorphism maps `z = (x y)⁻¹` to a conjugate of `z^λ`.
* `eq_top_of_isOpen_free`, `topologicalClosure_eq_top_free`, `bijective_free`: if generators of the
  closed subgroups of `x`, of a conjugate of `y` and of a conjugate of `z` have the product `1`,
  they generate `F̂₂`.

`IsFreeProfinite ![x, y]` says that `x`, `y` are a basis of a free profinite group;
`bijective_gtHom_completion` is the case of the profinite completion of the free group on two
generators.

## The proof

Let `U` be an open subgroup that contains the image. Since `λ` is a unit, `U` contains `x`, a
conjugate of `y` and a conjugate of `z`: the corresponding covering of the projective line has an
unramified point above each of `0`, `1`, `∞`. The sum of the classes of these three loops in
`H₁(U, ℤ/2)` is `0`, while the only relation between the classes of the loops around all the points
above `0`, `1`, `∞` is that their sum is `0`. So there are no other points and the covering has
degree `1`. The proof below replaces `H₁(U, ℤ/2)` by one explicit action on `π/U × ℤ/2`. So the
endomorphism is surjective, and `F̂₂` is Hopfian.

## References

* P. Lochak, L. Schneps, *Open problems in Grothendieck–Teichmüller theory*, in Problems on Mapping
  Class Groups and Related Topics, Proc. Sympos. Pure Math. 74 (2006); the definition, and question
  1.1 on the endomorphisms of all pairs `(λ, f)`
-/

@[expose] public section

namespace LeanPool.GrothendieckTeichmullerGroup

open Equiv
open scoped commutatorElement

universe u

variable {π : Type u} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π}

/-! ### Three inertia groups -/

/-- Two elements generate a profinite group topologically if no proper open subgroup contains
them. -/
lemma topologicalClosure_eq_top_of_open {a b : π}
    (h : ∀ H : Subgroup π, IsOpen (H : Set π) → a ∈ H → b ∈ H → H = ⊤) :
    (Subgroup.closure {a, b}).topologicalClosure = ⊤ := by
  let H := (Subgroup.closure {a, b}).topologicalClosure
  have hH : IsClosed (H : Set π) := Subgroup.isClosed_topologicalClosure _
  have h1 : a ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl))
  have h2 : b ∈ H := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr rfl))
  change H = ⊤
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.2 fun y _ => hall y)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hH.isOpen_compl.preimage (continuous_const_mul z)) (show z * 1 ∉ H by rwa [mul_one])
  have h4 := h (H ⊔ V.toSubgroup) (Subgroup.isOpen_mono le_sup_right V.isOpen')
    ((le_sup_left : H ≤ _) h1) ((le_sup_left : H ≤ _) h2)
  have h5 : z ∈ H ⊔ V.toSubgroup := h4.ge (Subgroup.mem_top z)
  have := V.isNormal'
  obtain ⟨y, hy, v, hv, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h5
  refine hV (inv_mem hv : v⁻¹ ∈ V.toSubgroup) ?_
  change y * v * v⁻¹ ∈ H
  rwa [mul_inv_cancel_right]

/-- Let `x`, `y` be a basis of a free profinite group `π` and `z = (x y)⁻¹`. If `X`, `Y`, `Z`
generate the same closed subgroups as `x`, `y`, `z`, and `X · g Y g⁻¹ · h Z h⁻¹ = 1`, then an open
subgroup `U` that contains `X` and `g Y g⁻¹` is `π`.

Let `v` be the class of `U` in `π/U`. The group `U` contains `x`, `g y g⁻¹` and `h z h⁻¹`. If `y
h⁻¹ v ≠ v`, let `π` act on `π/U × ℤ/2`, `x` by its action on `π/U` with `1` added above `v`, `y`
by its action on `π/U`. Then `g Y g⁻¹` and `h Z h⁻¹` fix the points above `v`, but `X` does not.
If `y h⁻¹ v = v`, then `h⁻¹ v = x y h⁻¹ v = v`, so that `x` and `y` fix `v`. -/
theorem eq_top_of_isOpen_free (hb : IsFreeProfinite ![x, y]) {X Y Z g h : π}
    (hX : closedZpowers X = closedZpowers x) (hY : closedZpowers Y = closedZpowers y)
    (hZ : closedZpowers Z = closedZpowers (x * y)⁻¹)
    (hXYZ : X * (g * Y * g⁻¹) * (h * Z * h⁻¹) = 1) {U : Subgroup π} (hU : IsOpen (U : Set π))
    (hXU : X ∈ U) (hYU : g * Y * g⁻¹ ∈ U) : U = ⊤ := by
  classical
  have hUc := Subgroup.isClosed_of_isOpen _ hU
  have : Finite (π ⧸ U) := Subgroup.quotient_finite_of_isOpen _ hU
  have hfin : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let v : π ⧸ U := ((1 : π) : π ⧸ U)
  have hv (g : π) : g • v = v ↔ g ∈ U := by
    change ((g * 1 : π) : π ⧸ U) = ((1 : π) : π ⧸ U) ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  -- a closed subgroup that contains `k a k⁻¹` contains the conjugate of `closedZpowers a`
  have hconj {S : Subgroup π} (hS : IsClosed (S : Set π)) {k a a' : π} (h1 : k * a * k⁻¹ ∈ S)
      (h2 : closedZpowers a = closedZpowers a') : k * a' * k⁻¹ ∈ S := by
    have h3 : closedZpowers a ≤ S.comap (MulAut.conj k).toMonoidHom :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h1)
        (hS.preimage ((continuous_const.mul continuous_id).mul continuous_const))
    exact h3 (h2 ▸ mem_closedZpowers a')
  have hxU : x • v = v := (hv x).2 (by
    simpa using hconj hUc (k := 1) (a := X) (by simpa using hXU) hX)
  have hyU : g * y * g⁻¹ ∈ U := hconj hUc hYU hY
  have hZU : h * Z * h⁻¹ ∈ U :=
    (Subgroup.mul_mem_cancel_left U (mul_mem hXU hYU)).1 (hXYZ ▸ one_mem U)
  have hzU : h * (x * y)⁻¹ * h⁻¹ ∈ U := hconj hUc hZU hZ
  have hcos {k a : π} (h1 : k * a * k⁻¹ ∈ U) : a • k⁻¹ • v = k⁻¹ • v := by
    have h2 := (hv _).2 h1
    rw [mul_smul, mul_smul] at h2
    exact eq_inv_smul_iff.2 h2
  have hz1 : x • y • h⁻¹ • v = h⁻¹ • v := by
    have h1 := hcos hzU
    rw [inv_smul_eq_iff, mul_smul] at h1
    exact h1.symm
  by_cases hyv : y • h⁻¹ • v = v
  · have h1 : h⁻¹ • v = v := by rw [← hz1, hyv, hxU]
    rw [h1] at hyv
    exact hb.eq_top_of_isClosed U hUc fun i => by
      fin_cases i
      · exact (hv x).1 hxU
      · exact (hv y).1 hyv
  exfalso
  let s : Perm ((π ⧸ U) × ZMod 2) :=
    { toFun := fun p => (x • p.1, p.2 + if p.1 = v then 1 else 0)
      invFun := fun p => (x⁻¹ • p.1, p.2 - if x⁻¹ • p.1 = v then 1 else 0)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  obtain ⟨φ, hφ, h1⟩ := hb.exists_hom (Perm ((π ⧸ U) × ZMod 2))
    ![s, (MulAction.toPerm y).prodCongr (Equiv.refl _)]
  have hx (p) : φ x p = (x • p.1, p.2 + if p.1 = v then 1 else 0) := congr($(h1 0) p)
  have hy (p) : φ y p = (y • p.1, p.2) := congr($(h1 1) p)
  -- `φ(k)` is above the action of `k`
  let H : Subgroup π :=
    { carrier := {k | ∀ p, (φ k p).1 = k • p.1}
      one_mem' := fun p => by rw [map_one, one_smul]; rfl
      mul_mem' := fun {k k'} hk hk' p => by rw [map_mul, Perm.mul_apply, hk, hk', mul_smul]
      inv_mem' := fun {k} hk p => by
        have h2 := hk (φ k⁻¹ p)
        rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h2
        exact eq_inv_smul_iff.2 h2.symm }
  have hH : H = ⊤ := by
    refine hb.eq_top_of_isClosed H (Subgroup.isClosed_of_isOpen _ ?_) fun i => ?_
    · have h3 : IsOpen (U.normalCore : Set π) := U.normalCore.isOpen_of_isClosed_of_finiteIndex
        (U.normalCore_isClosed hUc)
      refine Subgroup.isOpen_mono (H₁ := φ.ker ⊓ U.normalCore) ?_ (hφ.inter h3)
      rintro k ⟨h4, h5⟩ p
      rw [Subgroup.normalCore_eq_ker] at h5
      rw [show φ k = 1 from h4, show k • p.1 = p.1 from
        congr($(show MulAction.toPermHom π _ k = 1 from h5) p.1)]
      rfl
    · fin_cases i
      · exact fun p => congr_arg Prod.fst (hx p)
      · exact fun p => congr_arg Prod.fst (hy p)
  let S : Subgroup π := (MulAction.stabilizer (Perm ((π ⧸ U) × ZMod 2)) (v, (0 : ZMod 2))).comap φ
  have hS : IsClosed (S : Set π) := by
    refine Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := φ.ker) (fun k hk => ?_) hφ)
    change φ k (v, 0) = (v, 0)
    rw [show φ k = 1 from hk]
    rfl
  have hfix {k a : π} (h2 : ∀ t, φ a (k⁻¹ • v, t) = (k⁻¹ • v, t)) : k * a * k⁻¹ ∈ S := by
    change φ (k * a * k⁻¹) (v, 0) = (v, 0)
    have h3 : φ k⁻¹ (v, 0) = (k⁻¹ • v, (φ k⁻¹ (v, 0)).2) :=
      Prod.ext (hH.ge (Subgroup.mem_top k⁻¹) (v, 0)) rfl
    rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, h3, h2, ← h3, ← Perm.mul_apply,
      ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hYS : g * Y * g⁻¹ ∈ S :=
    hconj hS (hfix (k := g) (a := y) fun t => by rw [hy, hcos hyU]) hY.symm
  have hZS : h * Z * h⁻¹ ∈ S := by
    refine hconj hS (hfix (k := h) (a := (x * y)⁻¹) fun t => ?_) hZ.symm
    rw [map_inv, Perm.inv_eq_iff_eq, map_mul, Perm.mul_apply, hy, hx, hz1, ite_eq_right hyv,
      add_zero]
  have hXS : X ∈ S := by
    have h2 := hXYZ ▸ one_mem S
    exact (Subgroup.mul_mem_cancel_right S hYS).1 ((Subgroup.mul_mem_cancel_right S hZS).1 h2)
  have hxS : x ∈ S := by
    simpa using hconj hS (k := 1) (a := X) (by simpa using hXS) hX
  have h2 : φ x (v, 0) = (v, 0) := hxS
  rw [hx, ite_eq_left rfl] at h2
  exact absurd (show (0 : ZMod 2) + 1 = 0 from congr_arg Prod.snd h2) (by decide)

/-- Let `x`, `y` be a basis of a free profinite group and `z = (x y)⁻¹`. If `X`, `Y`, `Z` generate
the same closed subgroups as `x`, `y`, `z`, and `X · g Y g⁻¹ · h Z h⁻¹ = 1`, then `X` and `g Y g⁻¹`
generate the group topologically. -/
theorem topologicalClosure_eq_top_free (hb : IsFreeProfinite ![x, y]) {X Y Z g h : π}
    (hX : closedZpowers X = closedZpowers x) (hY : closedZpowers Y = closedZpowers y)
    (hZ : closedZpowers Z = closedZpowers (x * y)⁻¹)
    (hXYZ : X * (g * Y * g⁻¹) * (h * Z * h⁻¹) = 1) :
    (Subgroup.closure {X, g * Y * g⁻¹}).topologicalClosure = ⊤ :=
  topologicalClosure_eq_top_of_open fun _ hU h1 h2 =>
    eq_top_of_isOpen_free hb hX hY hZ hXYZ hU h1 h2

/-- With the same hypotheses, the continuous endomorphism `u` with `u(x) = X` and `u(y) = g Y g⁻¹`
is an automorphism. -/
theorem bijective_free (hb : IsFreeProfinite ![x, y]) {X Y Z g h : π}
    (hX : closedZpowers X = closedZpowers x) (hY : closedZpowers Y = closedZpowers y)
    (hZ : closedZpowers Z = closedZpowers (x * y)⁻¹)
    (hXYZ : X * (g * Y * g⁻¹) * (h * Z * h⁻¹) = 1) (u : π →ₜ* π) (h1 : u x = X)
    (h2 : u y = g * Y * g⁻¹) : Function.Bijective u := by
  have hsurj : Function.Surjective u := fun w => by
    have h3 : u.toMonoidHom.range = ⊤ := by
      refine top_le_iff.1 ((topologicalClosure_eq_top_free hb hX hY hZ hXYZ).ge.trans
        (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
          (isCompact_range (map_continuous u)).isClosed))
      rintro _ (rfl | rfl)
      exacts [⟨x, h1⟩, ⟨y, h2⟩]
    exact h3.ge (Subgroup.mem_top w)
  exact ⟨injective_of_surjective ![x, y] (fun H hH h => hb.eq_top_of_isClosed H hH h)
    u.toMonoidHom (map_continuous u) hsurj, hsurj⟩

/-! ### Powers with exponent in `Ẑ` -/

section Pow

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- The ring `Ẑ`, the profinite completion of `ℤ`. -/
abbrev ZHat : Type := Additive TauCeti.zHat.{0}

/-- The power `g^a`, for `g` in a profinite group and `a ∈ Ẑ`: the image of `a` under the
continuous homomorphism from `Ẑ` that maps `1` to `g`. -/
noncomputable def zhatPow (g : G) (a : ZHat) : G := TauCeti.zHat.lift g a.toMul

lemma zhatPow_one (g : G) : zhatPow g 1 = g := by
  rw [zhatPow, TauCeti.zHat.toMul_one, TauCeti.zHat.lift_gen]

lemma zhatPow_add (g : G) (a b : ZHat) : zhatPow g (a + b) = zhatPow g a * zhatPow g b :=
  map_mul (TauCeti.zHat.lift g) a.toMul b.toMul

lemma zhatPow_mul (g : G) (a b : ZHat) : zhatPow g (a * b) = zhatPow (zhatPow g a) b := by
  simp only [zhatPow, TauCeti.zHat.toMul_mul, TauCeti.zHat.map_lift]

lemma map_zhatPow {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (φ : G →ₜ* H) (g : G) (a : ZHat) :
    φ (zhatPow g a) = zhatPow (φ g) a :=
  TauCeti.zHat.map_lift φ g a.toMul

/-- Conjugation, as a continuous homomorphism. -/
def conjHom (k : G) : G →ₜ* G :=
  ⟨(MulAut.conj k).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩

lemma conj_zhatPow (k g : G) (a : ZHat) : zhatPow (k * g * k⁻¹) a = k * zhatPow g a * k⁻¹ :=
  (map_zhatPow (conjHom k) g a).symm

lemma zhatPow_mem_closedZpowers (g : G) (a : ZHat) : zhatPow g a ∈ closedZpowers g := by
  refine TauCeti.zHat.denseRange_ofInt.induction_on (p := fun b =>
    (TauCeti.zHat.lift g : TauCeti.zHat.{0} →ₜ* G) b ∈ closedZpowers g) a.toMul
    ((Subgroup.isClosed_topologicalClosure _).preimage (map_continuous _)) fun k => ?_
  rw [TauCeti.zHat.lift_ofInt]
  exact zpow_mem (mem_closedZpowers g) _

/-- If `λ` is a unit of `Ẑ`, then `g^λ` and `g` generate the same closed subgroup. -/
lemma closedZpowers_zhatPow (g : G) (l : ZHatˣ) :
    closedZpowers (zhatPow g l) = closedZpowers g := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2
    (zhatPow_mem_closedZpowers g _)) (Subgroup.isClosed_topologicalClosure _))
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_)
      (Subgroup.isClosed_topologicalClosure _))
  have h := zhatPow_mem_closedZpowers (zhatPow g (l : ZHat)) ((l⁻¹ : ZHatˣ) : ZHat)
  rwa [← zhatPow_mul, l.mul_inv, zhatPow_one] at h

end Pow

/-! ### The relations (I) and (II) -/

variable (hb : IsFreeProfinite ![x, y]) {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The homomorphism from the free profinite group on `x`, `y` that maps `x` to `a` and `y` to `b`.
Its value at `f` is written `f(a, b)` in the literature; `f = f(x, y)`. -/
noncomputable def subst (a b : G) : π →ₜ* G := (hb G ![a, b]).choose

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
@[simp]
lemma subst_x (a b : G) : subst hb a b x = a := (hb G ![a, b]).choose_spec.1 0

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
@[simp]
lemma subst_y (a b : G) : subst hb a b y = b := (hb G ![a, b]).choose_spec.1 1

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
include hb in
lemma hom_ext' {φ ψ : π →ₜ* G} (h1 : φ x = ψ x) (h2 : φ y = ψ y) : φ = ψ :=
  hb.hom_ext fun i => by
    fin_cases i
    exacts [h1, h2]

lemma subst_self (f : π) : subst hb x y f = f :=
  congr($(hom_ext' hb (φ := subst hb x y) (ψ := ContinuousMonoidHom.id π) (subst_x hb x y)
    (subst_y hb x y)) f)

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
/-- `φ(f(a, b)) = f(φ(a), φ(b))`. -/
lemma map_subst {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (φ : G →ₜ* H) (a b : G) (f : π) :
    φ (subst hb a b f) = subst hb (φ a) (φ b) f :=
  congr($(hom_ext' hb (φ := φ.comp (subst hb a b)) (ψ := subst hb (φ a) (φ b))
    (by change φ (subst hb a b x) = _; rw [subst_x, subst_x])
    (by change φ (subst hb a b y) = _; rw [subst_y, subst_y])) f)

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
lemma subst_conj (k a b : G) (f : π) :
    subst hb (k * a * k⁻¹) (k * b * k⁻¹) f = k * subst hb a b f * k⁻¹ :=
  (map_subst hb (conjHom k) a b f).symm

/-- The endomorphism `F` of `F̂₂` with `F(x) = x^λ` and `F(y) = f⁻¹ y^λ f`. -/
noncomputable def gtHom (l : ZHat) (f : π) : π →ₜ* π :=
  subst hb (zhatPow x l) (f⁻¹ * zhatPow y l * f)

/-- The relation (I): `f(x, y) f(y, x) = 1`. -/
def RelI (f : π) : Prop := subst hb x y f * subst hb y x f = 1

/-- The relation (II): `f(x, y) x^m f(z, x) z^m f(y, z) y^m = 1`, where `x y z = 1`. -/
def RelII (m : ZHat) (f : π) : Prop :=
  subst hb x y f * zhatPow x m * subst hb (x * y)⁻¹ x f * zhatPow (x * y)⁻¹ m *
    subst hb y (x * y)⁻¹ f *
    zhatPow y m = 1

/-- The computation behind `image_z`, in any group. Here `p`, `q`, `r` stand for `x^m`, `y^m`,
`z^m`, and `a`, `b`, `c` for `f(x, y)`, `f(z, x)`, `f(y, z)`. -/
lemma image_z_aux {H : Type*} [Group H] {x y z a b c p q r : H} (hz : z = (x * y)⁻¹)
    (h1 : a * p * b * r * c * q = 1)
    (h2 : a⁻¹ * q * (y * c⁻¹ * y⁻¹) * (y * r * y⁻¹) * (x⁻¹ * b⁻¹ * x) * p = 1) :
    p * x * p * (a⁻¹ * (q * y * q) * a) * (p * b * (r * r * z) * (p * b)⁻¹) = 1 := by
  have h3 : q * a = c⁻¹ * r⁻¹ * b⁻¹ * p⁻¹ := by
    calc q * a = (a * p * b * r * c)⁻¹ * (a * p * b * r * c * q) * a := by group
      _ = _ := by rw [h1]; group
  have h4 : a⁻¹ * q * y = p⁻¹ * x⁻¹ * b * z⁻¹ * r⁻¹ * c := by
    calc a⁻¹ * q * y = a⁻¹ * q * (y * c⁻¹ * y⁻¹) * (y * r * y⁻¹) * (x⁻¹ * b⁻¹ * x) * p *
          (p⁻¹ * x⁻¹ * b * (x * y) * r⁻¹ * c) := by group
      _ = _ := by rw [h2, hz]; group
  calc _ = p * x * p * (a⁻¹ * q * y * (q * a)) * (p * b * (r * r * z) * (p * b)⁻¹) := by group
    _ = 1 := by rw [h3, h4]; group

/-- For `λ = 2 m + 1` and `f` with (I) and (II), `F(x) F(y) = F(z)⁻¹` is conjugate to `z^{-λ}`:
`x^λ · f⁻¹ y^λ f · h z^λ h⁻¹ = 1`, where `h = x^m f(z, x)`. -/
theorem image_z {l m : ZHat} (hm : l = 2 * m + 1) {f : π} (h1 : RelI hb f) (h2 : RelII hb m f) :
    zhatPow x l * (f⁻¹ * zhatPow y l * f⁻¹⁻¹) *
      (zhatPow x m * subst hb (x * y)⁻¹ x f * zhatPow (x * y)⁻¹ l *
      (zhatPow x m * subst hb (x * y)⁻¹ x f)⁻¹) = 1 := by
  -- (I) for any two elements
  have hI (a b : π) : subst hb b a f = (subst hb a b f)⁻¹ := by
    have h3 := congr_arg (subst hb a b) h1
    rw [map_mul, map_one, map_subst, map_subst, subst_x, subst_y] at h3
    exact eq_inv_of_mul_eq_one_right h3
  -- (II) with `x` and `y` exchanged
  have h3 := congr_arg (subst hb y x) h2
  have e1 : (y * x)⁻¹ = y * (x * y)⁻¹ * y⁻¹ := by group
  have e2 : (y * x)⁻¹ = x⁻¹ * (x * y)⁻¹ * x⁻¹⁻¹ := by group
  have h4 : subst hb (y * x)⁻¹ y f = y * (subst hb y (x * y)⁻¹ f)⁻¹ * y⁻¹ := by
    rw [← hI, ← subst_conj, ← e1, mul_inv_cancel_right]
  have h5 : subst hb x (y * x)⁻¹ f = x⁻¹ * (subst hb (x * y)⁻¹ x f)⁻¹ * x := by
    have h6 := subst_conj hb x⁻¹ x (x * y)⁻¹ f
    rw [← e2, hI (x * y)⁻¹ x, inv_mul_cancel, one_mul, inv_inv] at h6
    exact h6
  simp only [map_mul, map_one, map_subst, map_zhatPow, map_inv, subst_x, subst_y] at h3
  rw [h4, h5, hI x y, subst_self, show zhatPow (y * x)⁻¹ m = y * zhatPow (x * y)⁻¹ m * y⁻¹ by
    rw [e1, conj_zhatPow]] at h3
  rw [RelII, subst_self] at h2
  have h7 := image_z_aux rfl h2 h3
  have h8 (g : π) : zhatPow g l = zhatPow g m * g * zhatPow g m := by
    rw [show l = m + 1 + m by rw [hm]; ring, zhatPow_add, zhatPow_add, zhatPow_one]
  have h9 (g : π) : zhatPow g l = zhatPow g m * zhatPow g m * g := by
    rw [show l = m + m + 1 by rw [hm]; ring, zhatPow_add, zhatPow_add, zhatPow_one]
  rw [inv_inv, h8 x, h8 y, h9 (x * y)⁻¹]
  exact h7

/-- Let `λ = 2 m + 1` be a unit of `Ẑ` and `f ∈ F̂₂`. If `(λ, f)` satisfies the relations (I) and
(II), then the endomorphism `x ↦ x^λ`, `y ↦ f⁻¹ y^λ f` of `F̂₂` is an automorphism. That `f` is in
the derived subgroup and the relation (III) are not used. -/
theorem bijective_gtHom (l : ZHatˣ) {m : ZHat} (hm : (l : ZHat) = 2 * m + 1) {f : π}
    (h1 : RelI hb f) (h2 : RelII hb m f) : Function.Bijective (gtHom hb (l : ZHat) f) :=
  bijective_free hb (closedZpowers_zhatPow x l) (closedZpowers_zhatPow y l)
    (closedZpowers_zhatPow _ l)
    (image_z hb hm h1 h2) _ (subst_x hb _ _) (by rw [inv_inv]; exact subst_y hb _ _)

/-- The relation (II) cannot be left out: for `λ = 1` and `f = y x y⁻¹ x⁻¹`, which is in the derived
subgroup and satisfies (I), the endomorphism `x ↦ x`, `y ↦ f⁻¹ y f` is not surjective. Its composite
with the homomorphism `x ↦ (0 1)`, `y ↦ (1 2)` to `𝔖₃` maps `y` to `(0 1)`. -/
theorem not_surjective_gtHom : ⁅y, x⁆ ∈ commutator π ∧ RelI hb ⁅y, x⁆ ∧
    ¬ Function.Surjective (gtHom hb 1 ⁅y, x⁆) := by
  refine ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_, ?_⟩
  · rw [RelI, subst_self, map_commutatorElement, subst_x, subst_y, ← commutatorElement_inv,
      inv_mul_cancel]
  intro hs
  let P := ULift.{u} (Perm (Fin 3))
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  let s : P := ⟨swap 0 1⟩
  let t : P := ⟨swap 1 2⟩
  let φ : π →ₜ* P := subst hb s t
  let H : Subgroup π := (Subgroup.centralizer {s}).comap (φ.comp (gtHom hb 1 ⁅y, x⁆)).toMonoidHom
  have hH : H = ⊤ := by
    refine hb.eq_top_of_isClosed H ((isClosed_discrete _).preimage
      (map_continuous (φ.comp (gtHom hb 1 ⁅y, x⁆)))) fun i => ?_
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    fin_cases i
    · change φ (gtHom hb 1 ⁅y, x⁆ x) * s = s * φ (gtHom hb 1 ⁅y, x⁆ x)
      rw [gtHom, subst_x, zhatPow_one, subst_x]
    · change φ (gtHom hb 1 ⁅y, x⁆ y) * s = s * φ (gtHom hb 1 ⁅y, x⁆ y)
      rw [gtHom, subst_y, zhatPow_one, map_mul, map_mul, map_inv, map_commutatorElement, subst_x,
        subst_y]
      refine ULift.down_injective ?_
      change ⁅swap (1 : Fin 3) 2, swap 0 1⁆⁻¹ * swap 1 2 * ⁅swap (1 : Fin 3) 2, swap 0 1⁆ *
        swap 0 1 = swap 0 1 * (⁅swap (1 : Fin 3) 2, swap 0 1⁆⁻¹ * swap 1 2 *
          ⁅swap (1 : Fin 3) 2, swap 0 1⁆)
      decide
  obtain ⟨w, hw⟩ := hs y
  have h1 : φ (gtHom hb 1 ⁅y, x⁆ w) * s = s * φ (gtHom hb 1 ⁅y, x⁆ w) :=
    Subgroup.mem_centralizer_singleton_iff.1 (hH.ge (Subgroup.mem_top w))
  rw [hw, subst_y] at h1
  have h2 : swap (1 : Fin 3) 2 * swap 0 1 = swap 0 1 * swap 1 2 := congr_arg ULift.down h1
  exact absurd h2 (by decide)

/-- The group `F̂₂`, the profinite completion of the free group on two generators. -/
abbrev FreeProfiniteGroupTwo : Type :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin 2)))

/-- The generators of the free group are a basis of `F̂₂`. -/
lemma isFreeProfinite_freeProfiniteGroupTwo : IsFreeProfinite
    ![(ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup (Fin 2))) (FreeGroup.of 0) :
      FreeProfiniteGroupTwo), ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup (Fin 2)))
        (FreeGroup.of 1)] := by
  convert isFreeProfinite_completion (Fin 2) using 1
  funext i
  fin_cases i <;> rfl

/-- `bijective_gtHom` for the profinite completion of the free group on two generators. -/
theorem bijective_gtHom_completion (l : ZHatˣ) {m : ZHat} (hm : (l : ZHat) = 2 * m + 1)
    {f : FreeProfiniteGroupTwo} (h1 : RelI isFreeProfinite_freeProfiniteGroupTwo f)
      (h2 : RelII isFreeProfinite_freeProfiniteGroupTwo m f) :
    Function.Bijective (gtHom isFreeProfinite_freeProfiniteGroupTwo (l : ZHat) f) :=
  bijective_gtHom _ l hm h1 h2

end LeanPool.GrothendieckTeichmullerGroup
