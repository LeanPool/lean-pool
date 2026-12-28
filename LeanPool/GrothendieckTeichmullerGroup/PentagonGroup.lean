/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GrothendieckTeichmullerGroup.PairGroup
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# The profinite Grothendieck–Teichmüller group

The group `ĜT` is defined by the pairs `(λ, f)`, `λ ∈ Ẑ^*`, `f` in the closed derived subgroup of
`F̂₂`, that satisfy (I), (II) and

(III) `f(x₁₂, x₂₃) f(x₃₄, x₄₅) f(x₅₁, x₁₂) f(x₂₃, x₃₄) f(x₄₅, x₅₁) = 1`

in the profinite completion of `K(0, 5)`, the pure mapping class group of the sphere with five
marked points.

* `exists_endo`: a pair with (I), (II) and (III) defines an automorphism of the profinite completion
  of `M(0, 5)`, which maps each half twist `σ` to a conjugate of `σ^λ`.
* `relIII_mul_iff`: if `p` satisfies (III), then `p q` satisfies (III) if and only if `q` does.
* `profiniteGT`: the pairs with (I), (II) and (III) are a subgroup of the group `GTPair` of the
  pairs with (I) and (II). So every element of the monoid of these pairs is invertible in it.
* `profiniteGT_toMulAut_injective`: this group embeds into `Aut(F̂₂)`.
* `mem_profiniteGT_iff_pure`: the definition uses (III) in the completion of `M(0, 5)`; it is the
  same relation as in the completion of `K(0, 5)`, since that of a subgroup of finite index embeds
  into that of the group (`completionMap_injective`).

`M(0, 5)` is given by its presentation, `K(0, 5)` is the kernel of the permutation of the points;
that they are the mapping class groups is not proved here.

## The proof

Let `c_{i+2} = c_i f(x_{i+2,i+3}, x_{i+3,i+4})`, `c_0 = 1`; (III) says that this has a solution
indexed by `ℤ/5`. The elements `c_i s_i^λ c_i⁻¹` satisfy the relations of the half twists `s_i`
(`isSphereBraid_deform`), which gives an endomorphism `Φ`. On the subgroup of `x_{i,i+1}` and
`x_{i+1,i+2}` it is `F` followed by the conjugation by `c_i`. Since `F` is surjective
(`bijective_gtHom`), the image of `Φ` contains the `c_i`, then the `s_i`; so `Φ` is surjective, and
injective since the completion is Hopfian. `Φ` maps the product (III) of `g` to a conjugate of that
of `f F(g)`.

## References

* P. Lochak, L. Schneps, *A cohomological interpretation of the Grothendieck–Teichmüller group*,
  Invent. Math. 127 (1997), 571–600
* P. Lochak, L. Schneps, *Open problems in Grothendieck–Teichmüller theory*, in Problems on Mapping
  Class Groups and Related Topics, Proc. Sympos. Pure Math. 74 (2006)
-/

@[expose] public section

namespace LeanPool.GrothendieckTeichmullerGroup

open scoped commutatorElement

universe u

/-! ### The mapping class group of the sphere with five marked points -/

/-- The relations of `M(0, 5)` between the half twists `a = σ₁`, `b = σ₂`, `c = σ₃`, `d = σ₄`: the
relations of the braid group, `σ₄σ₃σ₂σ₁²σ₂σ₃σ₄ = 1` and `(σ₄σ₃σ₂σ₁)⁵ = 1`. -/
structure SphereRel {G : Type*} [Group G] (a b c d : G) : Prop where
  ab : a * b * a = b * a * b
  bc : b * c * b = c * b * c
  cd : c * d * c = d * c * d
  ac : Commute a c
  ad : Commute a d
  bd : Commute b d
  sphere : d * c * b * a * (a * b * c * d) = 1
  pow_five : (d * c * b * a) ^ 5 = 1

/-- The five half twists `σ₁, σ₂, σ₃, σ₄, σ₅₁`; the last one is `ρ σ₁ ρ⁻¹`, `ρ = σ₄σ₃σ₂σ₁`. -/
def five {G : Type*} [Group G] (a b c d : G) : ZMod 5 → G :=
  ![a, b, c, d, d * c * b * a * a * (d * c * b * a)⁻¹]

/-- The four generators and the fifth half twist satisfy the cyclic relations. -/
theorem SphereRel.isSphereBraid {G : Type*} [Group G] {a b c d : G} (h : SphereRel a b c d) :
    IsSphereBraid (five a b c d) := by
  obtain ⟨r, hr⟩ : ∃ r, r = d * c * b * a := ⟨_, rfl⟩
  have h5 := h.pow_five
  have hsph := h.sphere
  rw [← hr] at h5 hsph
  have q0 : SemiconjBy r b a := by
    change r * b = a * r
    calc r * b = d * c * (b * a * b) := by rw [hr]; simp only [mul_assoc]
      _ = d * (c * a) * b * a := by rw [← h.ab]; simp only [mul_assoc]
      _ = d * a * c * b * a := by rw [← h.ac.eq]; simp only [mul_assoc]
      _ = a * r := by rw [← h.ad.eq, hr]; simp only [mul_assoc]
  have q1 : SemiconjBy r c b := by
    change r * c = b * r
    calc r * c = d * c * b * (a * c) := by rw [hr]; simp only [mul_assoc]
      _ = d * (c * b * c) * a := by rw [h.ac.eq]; simp only [mul_assoc]
      _ = d * b * c * b * a := by rw [← h.bc]; simp only [mul_assoc]
      _ = b * r := by rw [← h.bd.eq, hr]; simp only [mul_assoc]
  have q2 : SemiconjBy r d c := by
    change r * d = c * r
    calc r * d = d * c * b * (a * d) := by rw [hr]; simp only [mul_assoc]
      _ = d * c * (b * d) * a := by rw [h.ad.eq]; simp only [mul_assoc]
      _ = d * c * d * b * a := by rw [h.bd.eq]; simp only [mul_assoc]
      _ = c * r := by rw [← h.cd, hr]; simp only [mul_assoc]
  obtain ⟨e, he⟩ : ∃ e, e = r * a * r⁻¹ := ⟨_, rfl⟩
  have q4 : SemiconjBy r a e := by
    change r * a = e * r
    rw [he, inv_mul_cancel_right]
  have q3 : SemiconjBy r e d := by
    have h1 : SemiconjBy (r ^ 3) d a := by
      have := (q0.mul_left q1).mul_left q2
      rwa [show r * r * r = r ^ 3 by simp only [pow_succ, pow_zero, one_mul]] at this
    have h2 : SemiconjBy (r * r) a d := by
      have h3 : r * r * r ^ 3 = 1 := by
        rw [← h5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [eq_inv_of_mul_eq_one_left h3]
      exact h1.inv_symm_left
    change r * e = d * r
    rw [he]
    calc r * (r * a * r⁻¹) = r * r * a * r⁻¹ := by simp only [mul_assoc]
      _ = d * r := by rw [h2.eq]; simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hf : five a b c d = ![a, b, c, d, e] := by rw [five, he, hr]
  -- transport of a relation by the rotation
  have tr {u v u' v' : G} (h1 : SemiconjBy r u u') (h2 : SemiconjBy r v v') (h3 : u = v) :
      u' = v' := by
    have h4 := h1.eq
    rw [h3, h2.eq] at h4
    exact (mul_right_cancel h4).symm
  have ea : e * a * e = a * e * a :=
    tr ((q4.mul_right q0).mul_right q4) ((q0.mul_right q4).mul_right q0) h.ab
  have de : d * e * d = e * d * e :=
    tr ((q3.mul_right q4).mul_right q3) ((q4.mul_right q3).mul_right q4) ea
  have eb : Commute e b := tr (q4.mul_right q1) (q1.mul_right q4) h.ac.eq
  have ce : Commute c e := (tr (q4.mul_right q2) (q2.mul_right q4) h.ad.eq).symm
  have r1 : c * b * a * e = r :=
    (tr ((rfl : SemiconjBy r r r)) (((q2.mul_right q1).mul_right q0).mul_right q4) hr).symm
  have r2 : b * a * e * d = r :=
    (tr ((rfl : SemiconjBy r r r)) (((q1.mul_right q0).mul_right q4).mul_right q3) r1.symm).symm
  have r3 : a * e * d * c = r :=
    (tr ((rfl : SemiconjBy r r r)) (((q0.mul_right q4).mul_right q3).mul_right q2) r2.symm).symm
  have r4 : e * d * c * b = r :=
    (tr ((rfl : SemiconjBy r r r)) (((q4.mul_right q3).mul_right q2).mul_right q1) r3.symm).symm
  rw [hf]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, h.sphere, h.pow_five⟩
  · fin_cases i
    exacts [h.ac, h.bd, ce, h.ad.symm, eb]
  · fin_cases i
    exacts [h.ab, h.bc, h.cd, de, ea]
  · fin_cases i
    exacts [hr.symm.trans r4.symm, r4.trans r3.symm, r3.trans r2.symm, r2.trans r1.symm,
      r1.trans hr]

/-- The first four of five elements with the cyclic relations satisfy the relations of `M(0, 5)`. -/
lemma IsSphereBraid.sphereRel {G : Type*} [Group G] {s : ZMod 5 → G} (h : IsSphereBraid s) :
    SphereRel (s 0) (s 1) (s 2) (s 3) :=
  ⟨h.braid 0, h.braid 1, h.braid 2, h.comm 0, (h.comm 3).symm, h.comm 1, h.sphere, h.pow_five⟩

/-- The fifth element is determined by the first four. -/
lemma IsSphereBraid.eq_five {G : Type*} [Group G] {s : ZMod 5 → G} (h : IsSphereBraid s) :
    five (s 0) (s 1) (s 2) (s 3) = s := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact mul_inv_eq_iff_eq_mul.2 (h.rot_semiconj 4).eq

/-- The relators of `M(0, 5)` in the free group on `σ₁, σ₂, σ₃, σ₄`. -/
def sphereRels : Set (FreeGroup (Fin 4)) :=
  let a := FreeGroup.of (0 : Fin 4)
  let b := FreeGroup.of (1 : Fin 4)
  let c := FreeGroup.of (2 : Fin 4)
  let d := FreeGroup.of (3 : Fin 4)
  {a * b * a * (b * a * b)⁻¹, b * c * b * (c * b * c)⁻¹, c * d * c * (d * c * d)⁻¹,
    a * c * (c * a)⁻¹, a * d * (d * a)⁻¹, b * d * (d * b)⁻¹,
    d * c * b * a * (a * b * c * d), (d * c * b * a) ^ 5}

/-- `M(0, 5)`, the mapping class group of the sphere with five marked points that may be permuted,
by its presentation as a quotient of the braid group `B₅`. That this presented group is the mapping
class group is not proved here. -/
abbrev M05 : Type := PresentedGroup sphereRels

/-- The half twists in `M(0, 5)`. -/
def M05.sigma (i : Fin 4) : M05 := PresentedGroup.of i

lemma lift_sphereRels {G : Type*} [Group G] {t : Fin 4 → G} :
    (∀ r ∈ sphereRels, FreeGroup.lift t r = 1) ↔ SphereRel (t 0) (t 1) (t 2) (t 3) := by
  simp only [sphereRels, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

lemma M05.sphereRel : SphereRel (sigma 0) (sigma 1) (sigma 2) (sigma 3) :=
  lift_sphereRels.1 fun r hr => by
    have h : FreeGroup.lift sigma = PresentedGroup.mk sphereRels :=
      FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
    rw [h]
    exact PresentedGroup.one_of_mem hr

/-- The profinite completion of `M(0, 5)`. -/
abbrev M05Hat : Type := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of M05)

/-- The map from `M(0, 5)` to its profinite completion. -/
noncomputable def M05Hat.eta : M05 →* M05Hat :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of M05)).hom

/-- The five half twists `σ₁, σ₂, σ₃, σ₄, σ₅₁` in the profinite completion. -/
noncomputable def M05Hat.s : ZMod 5 → M05Hat :=
  five (eta (M05.sigma 0)) (eta (M05.sigma 1)) (eta (M05.sigma 2)) (eta (M05.sigma 3))

/-- Homomorphisms preserve the relations. -/
lemma SphereRel.map {G H : Type*} [Group G] [Group H] {a b c d : G} (h : SphereRel a b c d)
    (φ : G →* H) : SphereRel (φ a) (φ b) (φ c) (φ d) where
  ab := by simp only [← map_mul, h.ab]
  bc := by simp only [← map_mul, h.bc]
  cd := by simp only [← map_mul, h.cd]
  ac := h.ac.map φ
  ad := h.ad.map φ
  bd := h.bd.map φ
  sphere := by simp only [← map_mul, h.sphere, map_one]
  pow_five := by simp only [← map_mul, ← map_pow, h.pow_five, map_one]

lemma M05Hat.isSphereBraid : IsSphereBraid s := (M05.sphereRel.map eta).isSphereBraid

section Lift

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

lemma map_five {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b c d : G) (i : ZMod 5) :
    φ (five a b c d i) = five (φ a) (φ b) (φ c) (φ d) i := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change φ (d * c * b * a * a * (d * c * b * a)⁻¹) = φ d * φ c * φ b * φ a * φ a *
      (φ d * φ c * φ b * φ a)⁻¹
    simp only [map_mul, map_inv]

/-- The universal property: five elements of a profinite group with the cyclic relations are the
images of the half twists by a continuous homomorphism. -/
theorem M05Hat.exists_hom {t : ZMod 5 → G} (ht : IsSphereBraid t) :
    ∃ φ : M05Hat →ₜ* G, ∀ i, φ (s i) = t i := by
  let v : Fin 4 → G := ![t 0, t 1, t 2, t 3]
  let g : M05 →* G := PresentedGroup.toGroup (f := v) (lift_sphereRels.2 ht.sphereRel)
  let φ := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv M05 G).symm g
  have h (i : Fin 4) : φ (eta (M05.sigma i)) = v i :=
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn M05 G g _).trans
      (PresentedGroup.toGroup.of _)
  refine ⟨φ, fun i => ?_⟩
  have h1 := map_five φ.toMonoidHom (eta (M05.sigma 0)) (eta (M05.sigma 1)) (eta (M05.sigma 2))
    (eta (M05.sigma 3)) i
  refine h1.trans ?_
  change five (φ _) (φ _) (φ _) (φ _) i = _
  rw [h 0, h 1, h 2, h 3]
  exact congr_fun ht.eq_five i

/-- The half twists generate the completion topologically. -/
lemma M05Hat.eq_top {H : Subgroup M05Hat} (hH : IsClosed (H : Set M05Hat)) (h : ∀ i, s i ∈ H) :
    H = ⊤ := by
  have h1 : (⊤ : Subgroup M05) ≤ H.comap eta := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [h 0, h 1, h 2, h 3]
  have h2 : Dense (H : Set M05Hat) :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of M05)).mono (by
      rintro _ ⟨g, rfl⟩
      exact h1 (Subgroup.mem_top g))
  refine eq_top_iff.2 fun g _ => ?_
  have h3 := h2 g
  rwa [hH.closure_eq] at h3

end Lift

/-! ### The endomorphism of the completion of `M(0, 5)` -/

section Endo

variable {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π} {hb : IsFreeProfinite ![x, y]}

lemma sq_zhatPow {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (g : G) (l : ZHat) : zhatPow g l ^ 2 = zhatPow (g ^ 2) l := by
  rw [sq, sq, mul_zhatPow (Commute.refl g)]

/-- An endomorphism `Φ` with `Φ(s_i) = c_i s_i^λ c_i⁻¹` is, on the subgroup of `x_{i,i+1}` and
`x_{i+1,i+2}`, the endomorphism of `(λ, f)` followed by the conjugation by `c_i`. -/
lemma endo_subst {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {s : ZMod 5 → G} (hs : IsSphereBraid s) {l : ZHat} {f : π}
    {c : ZMod 5 → G} (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2)) {Φ : G →ₜ* G}
    (hΦ : ∀ i, Φ (s i) = deform s l c i) (i : ZMod 5) (g : π) :
    Φ (subst hb (s i ^ 2) (s (i + 1) ^ 2) g) =
      c i * subst hb (s i ^ 2) (s (i + 1) ^ 2) (gtHom hb l f g) * (c i)⁻¹ := by
  have h : Φ.comp (subst hb (s i ^ 2) (s (i + 1) ^ 2)) =
      (conjHom (c i)).comp ((subst hb (s i ^ 2) (s (i + 1) ^ 2)).comp (gtHom hb l f)) := by
    refine hom_ext' hb ?_ ?_
    · change Φ (subst hb _ _ x) = c i * subst hb _ _ (gtHom hb l f x) * (c i)⁻¹
      rw [subst_x, gtHom_x, map_zhatPow, subst_x, map_pow, hΦ, deform, conj_pow, sq_zhatPow]
    · change Φ (subst hb _ _ y) = c i * subst hb _ _ (gtHom hb l f y) * (c i)⁻¹
      rw [subst_y, gtHom_y, map_mul, map_mul, map_inv, map_zhatPow, subst_y, map_pow, hΦ, deform,
        conj_succ hs hc, conj_pow]
      change _ = c i * ((adj hb s f i)⁻¹ * _ * adj hb s f i) * _
      have h1 := conj_pow (i := 2) (a := (adj hb s f i)⁻¹) (b := zhatPow (s (i + 1)) l)
      rw [inv_inv] at h1
      rw [h1, sq_zhatPow]
  exact congr($h g)

/-- The endomorphism and the pentagon: the product of the relation (III) for `g` is mapped to a
conjugate of the product for `f F(g)`. -/
lemma endo_pentagon {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {s : ZMod 5 → G} (hs : IsSphereBraid s)
    {l : ZHat} {f : π} {c : ZMod 5 → G} (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2))
    {Φ : G →ₜ* G} (hΦ : ∀ i, Φ (s i) = deform s l c i) (hinj : Function.Injective Φ) (g : π) :
    RelIII hb s (f * gtHom hb l f g) ↔ RelIII hb s g := by
  have h (i : ZMod 5) : Φ (adj hb s g i) =
      c (i + 3) * adj hb s (f * gtHom hb l f g) i * (c i)⁻¹ := by
    rw [adj, endo_subst hs hc hΦ, c_add_three hc]
    change _ = c i * (adj hb s f i)⁻¹ * subst hb _ _ (f * gtHom hb l f g) * _
    rw [map_mul]
    change _ = c i * (adj hb s f i)⁻¹ * (adj hb s f i * _) * _
    simp only [mul_assoc, inv_mul_cancel_left]
  have h0 := h 0
  have h2 := h 2
  have h4 := h 4
  have h1 := h 1
  have h3 := h 3
  rw [show (0 : ZMod 5) + 3 = 3 from rfl] at h0
  rw [show (2 : ZMod 5) + 3 = 0 from rfl] at h2
  rw [show (4 : ZMod 5) + 3 = 2 from rfl] at h4
  rw [show (1 : ZMod 5) + 3 = 4 from rfl] at h1
  rw [show (3 : ZMod 5) + 3 = 1 from rfl] at h3
  rw [RelIII, RelIII]
  refine Iff.trans ?_ (hinj.eq_iff' (map_one Φ))
  simp only [map_mul Φ, h0, h1, h2, h3, h4]
  generalize adj hb s (f * gtHom hb l f g) = b
  rw [show c 3 * b 0 * (c 0)⁻¹ * (c 0 * b 2 * (c 2)⁻¹) * (c 2 * b 4 * (c 4)⁻¹) *
      (c 4 * b 1 * (c 1)⁻¹) * (c 1 * b 3 * (c 3)⁻¹) =
      c 3 * (b 0 * b 2 * b 4 * b 1 * b 3) * (c 3)⁻¹ by
    simp only [mul_assoc, inv_mul_cancel_left], conj_eq_one_iff]

/-- **The endomorphism of the completion of `M(0, 5)` is an automorphism.** Let `(λ, f)` satisfy
(I), (II) and (III), `λ` a unit, `f` in the closed derived subgroup. There are elements `c_i` and a
bijective endomorphism `Φ` of the profinite completion of `M(0, 5)` with
`Φ(s_i) = c_i s_i^λ c_i⁻¹` and `c_{i+2} = c_i f(x_{i+2,i+3}, x_{i+3,i+4})`, `c_0 = 1`. -/
theorem exists_endo (p : GTPair hb) (h3 : RelIII hb M05Hat.s p.f) :
    ∃ (c : ZMod 5 → M05Hat) (Φ : M05Hat →ₜ* M05Hat), c 0 = 1 ∧
      (∀ i, c (i + 2) = c i * adj hb M05Hat.s p.f (i + 2)) ∧
      (∀ i, Φ (M05Hat.s i) = deform M05Hat.s (p.l : ZHat) c i) ∧ Function.Bijective Φ := by
  obtain ⟨c, hc0, hc⟩ := h3.exists_conj
  obtain ⟨m, hm, h2⟩ := p.relII
  have hs := M05Hat.isSphereBraid
  obtain ⟨Φ, hΦ⟩ := M05Hat.exists_hom (isSphereBraid_deform hs hm p.mem p.relI h2 hc)
  have hcl : IsClosed (Φ.toMonoidHom.range : Set M05Hat) :=
    (isCompact_range (map_continuous Φ)).isClosed
  -- the elements `c_i` are in the image
  have hstep (i : ZMod 5) (hi : c i ∈ Φ.toMonoidHom.range) : c (i + 3) ∈ Φ.toMonoidHom.range := by
    obtain ⟨g, hg⟩ := p.bijective_hom.2 p.f
    have h4 := endo_subst hs hc hΦ i g
    change _ = c i * subst hb _ _ (p.hom g) * _ at h4
    rw [hg] at h4
    have h5 : adj hb M05Hat.s p.f i ∈ Φ.toMonoidHom.range := by
      have h6 : adj hb M05Hat.s p.f i = (c i)⁻¹ *
          Φ (subst hb (M05Hat.s i ^ 2) (M05Hat.s (i + 1) ^ 2) g) * c i := by
        rw [h4, adj]; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [h6]
      exact mul_mem (mul_mem (inv_mem hi) ⟨_, rfl⟩) hi
    rw [c_add_three hc]
    exact mul_mem hi (inv_mem h5)
  have c0 : c 0 ∈ Φ.toMonoidHom.range := by rw [hc0]; exact one_mem _
  have c3 := hstep 0 c0
  have c1 := hstep 3 c3
  have c4 := hstep 1 c1
  have c2 := hstep 4 c4
  have hcm (i : ZMod 5) : c i ∈ Φ.toMonoidHom.range := by
    fin_cases i
    exacts [c0, c1, c2, c3, c4]
  have hsurj : Function.Surjective Φ := by
    refine MonoidHom.range_eq_top.1 (M05Hat.eq_top hcl fun i => ?_)
    have h4 : zhatPow (M05Hat.s i) (p.l : ZHat) ∈ Φ.toMonoidHom.range := by
      have h5 : zhatPow (M05Hat.s i) (p.l : ZHat) = (c i)⁻¹ * Φ (M05Hat.s i) * c i := by
        rw [hΦ, deform]; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [h5]
      exact mul_mem (mul_mem (inv_mem (hcm i)) ⟨_, rfl⟩) (hcm i)
    have h5 : closedZpowers (zhatPow (M05Hat.s i) (p.l : ZHat)) ≤ Φ.toMonoidHom.range :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h4) hcl
    rw [closedZpowers_zhatPow] at h5
    exact h5 (mem_closedZpowers _)
  exact ⟨c, Φ, hc0, hc, hΦ, injective_of_surjective M05Hat.s
    (fun H hH h => M05Hat.eq_top hH h) Φ.toMonoidHom (map_continuous Φ) hsurj, hsurj⟩

/-- The relation (III) for a product, when the first factor satisfies it. -/
theorem relIII_mul_iff (p q : GTPair hb) (h : RelIII hb M05Hat.s p.f) :
    RelIII hb M05Hat.s (p * q).f ↔ RelIII hb M05Hat.s q.f := by
  obtain ⟨c, Φ, -, hc, hΦ, hbij⟩ := exists_endo p h
  exact endo_pentagon M05Hat.isSphereBraid hc hΦ hbij.1 q.f

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
lemma relIII_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (s : ZMod 5 → G) : RelIII hb s 1 := by
  simp only [RelIII, adj, map_one, mul_one]

variable (hb) in
/-- **The profinite Grothendieck–Teichmüller group**: the pairs `(λ, f)`, `λ ∈ Ẑ^*`, `f` in the
closed derived subgroup of `F̂₂`, that satisfy (I), (II) and (III), as a subgroup of the group of
the pairs with (I) and (II). In particular the inverse of such a pair satisfies (III). -/
noncomputable def profiniteGT : Subgroup (GTPair hb) where
  carrier := {p | RelIII hb M05Hat.s p.f}
  mul_mem' := fun {p q} hp hq => (relIII_mul_iff p q hp).2 hq
  one_mem' := relIII_one _
  inv_mem' := fun {p} hp => (relIII_mul_iff p p⁻¹ hp).1 (by
    rw [mul_inv_cancel]
    exact relIII_one _)

lemma mem_profiniteGT {p : GTPair hb} : p ∈ profiniteGT hb ↔ RelIII hb M05Hat.s p.f := Iff.rfl

/-- `profiniteGT` embeds into `Aut(F̂₂)`. -/
theorem profiniteGT_toMulAut_injective :
    Function.Injective ((GTPair.toMulAut (hb := hb)).comp (profiniteGT hb).subtype) :=
  (GTPair.toMulAut_injective hb).comp Subtype.val_injective

end Endo

/-! ### The relation (III) in the completion of the pure mapping class group -/

section Pure

open ProfiniteGrp.ProfiniteCompletion TauCeti.ProfiniteCompletion

/-- The continuous homomorphism from the completion of a subgroup to the completion of the group. -/
noncomputable def completionMap {G : Type} [Group G] (K : Subgroup G) :
    completion (GrpCat.of K) →ₜ* completion (GrpCat.of G) :=
  (continuousMonoidHomEquiv K _).symm ((eta (GrpCat.of G)).hom.comp K.subtype)

lemma completionMap_eta {G : Type} [Group G] (K : Subgroup G) (k : K) :
    completionMap K (etaFn (GrpCat.of K) k) = etaFn (GrpCat.of G) (k : G) :=
  continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ _

/-- The profinite completion of a subgroup of finite index embeds into that of the group. -/
theorem completionMap_injective {G : Type} [Group G] (K : Subgroup G) [K.FiniteIndex] :
    Function.Injective (completionMap K) := by
  refine (injective_iff_map_eq_one (completionMap K)).2 fun g hg => ?_
  by_contra hne
  obtain ⟨U, hU⟩ := exists_open_normal_notMem hne
  have hUo : IsOpen (U.toSubgroup : Set (completion (GrpCat.of K))) := U.isOpen'
  have hUn : U.toSubgroup.Normal := U.isNormal'
  have : Finite (completion (GrpCat.of K) ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ hUo
  -- the trace of `U` on `K`, and a normal subgroup of finite index of `G` contained in it
  let N : Subgroup K := U.toSubgroup.comap (eta (GrpCat.of K)).hom
  have hU' : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hN : N.FiniteIndex := inferInstance
  let N' : Subgroup G := N.map K.subtype
  have hN' : N'.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hN.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K))
  let C := N'.normalCore
  have hC : C.FiniteIndex := inferInstance
  let _ : TopologicalSpace (G ⧸ C) := ⊥
  have : DiscreteTopology (G ⧸ C) := ⟨rfl⟩
  have : Finite (G ⧸ C) := Subgroup.finite_quotient_of_finiteIndex
  let ψ : completion (GrpCat.of G) →ₜ* G ⧸ C :=
    (continuousMonoidHomEquiv G _).symm (QuotientGroup.mk' C)
  have hψ (a : G) : ψ (etaFn (GrpCat.of G) a) = (a : G ⧸ C) :=
    continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ _
  -- an element of `K` close to `g`
  have hopen : IsOpen ((fun w => g⁻¹ * w) ⁻¹' (U.toSubgroup : Set (completion (GrpCat.of K))) ∩
      (ψ.comp (completionMap K)) ⁻¹' {1}) :=
    (hUo.preimage (continuous_const_mul _)).inter
      ((isOpen_discrete _).preimage (map_continuous (ψ.comp (completionMap K))))
  obtain ⟨_, ⟨h1, h2⟩, k, rfl⟩ := (denseRange (GrpCat.of K)).inter_open_nonempty _ hopen
    ⟨g, by
      change g⁻¹ * g ∈ U.toSubgroup
      rw [inv_mul_cancel]
      exact one_mem _, by
      change ψ (completionMap K g) = 1
      rw [hg, map_one]⟩
  have h3 : ψ (completionMap K (etaFn (GrpCat.of K) k)) = 1 := h2
  rw [completionMap_eta, hψ, QuotientGroup.eq_one_iff] at h3
  obtain ⟨k', hk', hkk⟩ := Subgroup.normalCore_le N' h3
  have h4 : k' = k := Subtype.ext hkk
  subst h4
  have h5 : etaFn (GrpCat.of K) k' ∈ U.toSubgroup := hk'
  have h6 : g⁻¹ ∈ U.toSubgroup := (Subgroup.mul_mem_cancel_right _ h5).1 h1
  exact hU ((inv_mem_iff (H := U.toSubgroup)).1 h6)

/-- The permutation of the five marked points by an element of `M(0, 5)`. -/
def M05.perm : M05 →* Equiv.Perm (Fin 5) :=
  PresentedGroup.toGroup (f := ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4])
    (lift_sphereRels.2 (by constructor <;> first | decide | (rw [commute_iff_eq]; decide)))

/-- `K(0, 5)`, the pure mapping class group of the sphere with five marked points. -/
abbrev K05 : Subgroup M05 := M05.perm.ker

lemma M05.perm_sigma (i : Fin 4) : perm (sigma i) =
    ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4] i :=
  PresentedGroup.toGroup.of _

/-- The generators `x₁₂, x₂₃, x₃₄, x₄₅, x₅₁` of `K(0, 5)`, the squares of the half twists. -/
def K05.x (i : ZMod 5) : K05 :=
  ⟨five (M05.sigma 0) (M05.sigma 1) (M05.sigma 2) (M05.sigma 3) i ^ 2, by
    rw [MonoidHom.mem_ker, map_pow, map_five]
    simp only [M05.perm_sigma]
    revert i
    decide⟩

/-- The profinite completion of `K(0, 5)`. -/
abbrev K05Hat : Type := completion (GrpCat.of K05)

/-- The generators `x₁₂, x₂₃, x₃₄, x₄₅, x₅₁` in the profinite completion. -/
noncomputable def K05Hat.x (i : ZMod 5) : K05Hat := etaFn (GrpCat.of K05) (K05.x i)

lemma K05Hat.map_x (i : ZMod 5) : completionMap K05 (x i) = M05Hat.s i ^ 2 := by
  refine (completionMap_eta K05 (K05.x i)).trans ?_
  have h := map_five M05Hat.eta (M05.sigma 0) (M05.sigma 1) (M05.sigma 2) (M05.sigma 3) i
  exact (map_pow M05Hat.eta _ 2).trans (congr_arg (· ^ 2) h)

variable {π : Type} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π} (hb : IsFreeProfinite ![x, y])

/-- The relation (III) as in the definition of `ĜT`, in the profinite completion of the pure group
`K(0, 5)`: `f(x₁₂, x₂₃) f(x₃₄, x₄₅) f(x₅₁, x₁₂) f(x₂₃, x₃₄) f(x₄₅, x₅₁) = 1`. -/
def RelIIIPure (f : π) : Prop :=
  subst hb (K05Hat.x 0) (K05Hat.x 1) f * subst hb (K05Hat.x 2) (K05Hat.x 3) f *
    subst hb (K05Hat.x 4) (K05Hat.x 0) f * subst hb (K05Hat.x 1) (K05Hat.x 2) f *
      subst hb (K05Hat.x 3) (K05Hat.x 4) f = 1

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
/-- The relation (III) may be tested in the completion of `K(0, 5)` or of `M(0, 5)`. -/
theorem relIIIPure_iff (f : π) : RelIIIPure hb f ↔ RelIII hb M05Hat.s f := by
  have h : M05.perm.ker.FiniteIndex := inferInstance
  refine (Iff.trans ?_ ((completionMap_injective K05).eq_iff' (map_one _))).symm
  simp only [map_mul, map_subst, K05Hat.map_x]
  rfl

variable {hb} in
/-- `profiniteGT` is the group of the pairs with (I), (II), and (III) in the completion of
`K(0, 5)`. -/
theorem mem_profiniteGT_iff_pure {p : GTPair hb} : p ∈ profiniteGT hb ↔ RelIIIPure hb p.f :=
  (relIIIPure_iff hb p.f).symm

/-- The complex conjugation `(-1, 1)`, `x ↦ x⁻¹`, `y ↦ y⁻¹`, satisfies (I), (II) and (III). -/
theorem exists_mem_profiniteGT_neg_one : ∃ p ∈ profiniteGT hb, p.l = -1 ∧ p.f = 1 := by
  have h (g : π) : zhatPow g (-1) = g⁻¹ := by
    have h1 : zhatPow g (-1) = (zhatPow g 1)⁻¹ := map_inv (TauCeti.zHat.lift.{0} g) _
    rw [h1, zhatPow_one]
  refine ⟨⟨-1, 1, one_mem _, (1 : GTPair hb).relI, -1, ?_, ?_⟩, relIII_one _, rfl, rfl⟩
  · rw [Units.val_neg, Units.val_one]; ring
  · simp only [RelII, map_one, h, one_mul, mul_one, mul_inv_rev, inv_inv]
    group

end Pure

end LeanPool.GrothendieckTeichmullerGroup
