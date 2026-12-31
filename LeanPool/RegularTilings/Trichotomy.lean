/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.RegularTilings.ReflectionRep
public import LeanPool.RegularTilings.Schlafli
public import TauCeti.GroupTheory.TriangleGroup.Basic
import TauCeti.GroupTheory.Coxeter.Geometric.Transport
import TauCeti.GroupTheory.TriangleGroup.Dihedral
import TauCeti.GroupTheory.TriangleGroup.Polyhedral
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Coxeter group of `{p, q}`: finite, solvable, or with a free subgroup

Let `W` be the Coxeter group of the Schläfli symbol `{p, q}`, with `p, q ≠ 1`, an infinite order
being written `0`. Exactly one of the following holds.

* `{p, q}` is spherical, and `W` is finite, of order `8 p q / (2 (p + q) - p q)`.
* `{p, q}` is Euclidean, and `W` is infinite and solvable.
* `{p, q}` is hyperbolic, and `W` contains a free group on two generators, hence on `n` generators
  for every `n`.

## Main results

* `finite_iff`, `infinite_and_isSolvable_iff`, `exists_freeGroup_two_iff`,
  `infinite_and_not_isSolvable_iff`: the three cases.
* `natCard_mul_eq`: the order in the spherical case.
* `evenEquiv`: the kernel of the sign `sᵢ ↦ -1`, of index `2`, is the triangle group `Δ(2, p, q)` of
  Tau Ceti, infinite orders included.
* `finite_and_not_isSolvable`: the group of `{3, 5}`, the symmetry group of the icosahedron, is
  finite and not solvable. So the hyperbolic case is not described by "not solvable" alone.

## Implementation notes

No geometry is used. The infinite cases are read on the geometric representation, in
`LeanPool.RegularTilings.ReflectionRep`; the orders of the finite groups come from the orders of the
triangle groups `Δ(2, 2, n)` and `Δ(2, 3, n)`, `n = 3, 4, 5`, in Tau Ceti. The symbols `{1, q}` and
`{p, 1}` are excluded: they do not define a Coxeter matrix.

## References

* H. S. M. Coxeter, W. O. J. Moser, *Generators and relations for discrete groups*, Springer
* P. de la Harpe, *Groupes de Coxeter infinis non affines*, Expositiones Mathematicae 5 (1987),
  91–96, for the free subgroups of infinite Coxeter groups which are not affine
-/

@[expose] public section

namespace LeanPool.RegularTilings

open TauCeti

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type*} [Group W]
  (cs : CoxeterSystem (schlafliMatrix hp hq) W)

/-! ### The subgroup of the elements of even length -/

/-- The sign `W → {±1}`, `sᵢ ↦ -1`. -/
noncomputable def sign : W →* ℤˣ := cs.lift ⟨fun _ => -1, fun _ _ => by simp⟩

@[simp] theorem sign_simple (i : Fin 3) : sign cs (cs.simple i) = -1 :=
  cs.lift_apply_simple (fun _ _ => by simp) i

theorem simple_mul_pow :
    (cs.simple 0 * cs.simple 2) ^ 2 = 1 ∧ (cs.simple 1 * cs.simple 0) ^ p = 1 ∧
      (cs.simple 2 * cs.simple 1) ^ q = 1 :=
  ⟨cs.simple_mul_simple_pow 0 2, cs.simple_mul_simple_pow 1 0, cs.simple_mul_simple_pow 2 1⟩

/-- The homomorphism `Δ(2, p, q) → W`, `x ↦ s₀ s₂`, `y ↦ s₁ s₀`, `z ↦ s₂ s₁`. -/
def evenHom : TriangleGroup 2 p q →* W :=
  TriangleGroup.lift (cs.simple 0 * cs.simple 2) (cs.simple 1 * cs.simple 0)
    (cs.simple 2 * cs.simple 1) (simple_mul_pow cs).1 (simple_mul_pow cs).2.1
    (simple_mul_pow cs).2.2 (by simp [mul_assoc])

/-- The permutations of the set `Δ(2, p, q)` by which the generators of `W` act: `s₁` is the mirror
automorphism, `s₀` is the translation by `y` followed by the mirror, `s₂` the mirror followed by the
translation by `z`. -/
def evenPerm (p q : ℕ) : Fin 3 → Equiv.Perm (TriangleGroup 2 p q) :=
  let m : Equiv.Perm (TriangleGroup 2 p q) := TriangleGroup.mirror.toEquiv
  ![m * MulAction.toPermHom _ _ (TriangleGroup.y 2 p q), m,
    MulAction.toPermHom _ _ (TriangleGroup.z 2 p q) * m]

theorem evenPerm_apply (w : TriangleGroup 2 p q) :
    evenPerm p q 0 w = TriangleGroup.mirror (TriangleGroup.y 2 p q * w) ∧
      evenPerm p q 1 w = TriangleGroup.mirror w ∧
      evenPerm p q 2 w = TriangleGroup.z 2 p q * TriangleGroup.mirror w := ⟨rfl, rfl, rfl⟩

theorem isLiftable_evenPerm : (schlafliMatrix hp hq).IsLiftable (evenPerm p q) := by
  let L : TriangleGroup 2 p q →* Equiv.Perm (TriangleGroup 2 p q) := MulAction.toPermHom _ _
  have hL : ∀ g w, L g w = g * w := fun _ _ => rfl
  have h0 := fun w => (evenPerm_apply (p := p) (q := q) w).1
  have h1 := fun w => (evenPerm_apply (p := p) (q := q) w).2.1
  have h2 := fun w => (evenPerm_apply (p := p) (q := q) w).2.2
  have hs : ∀ i, evenPerm p q i * evenPerm p q i = 1 := fun i => by
    fin_cases i <;> ext w <;> simp [h0, h1, h2]
  have hinv : ∀ i, (evenPerm p q i)⁻¹ = evenPerm p q i := fun i =>
    inv_eq_of_mul_eq_one_right (hs i)
  have key : ∀ i j n, (evenPerm p q i * evenPerm p q j) ^ n = 1 →
      (evenPerm p q j * evenPerm p q i) ^ n = 1 := fun i j n h => by
    rw [← inv_inj, ← inv_pow, mul_inv_rev, hinv, hinv, h, inv_one]
  have h10 : (evenPerm p q 1 * evenPerm p q 0) ^ p = 1 := by
    have h : evenPerm p q 1 * evenPerm p q 0 = L (TriangleGroup.y 2 p q) := by
      ext w; rw [Equiv.Perm.mul_apply, h0, h1, TriangleGroup.mirror_mirror, hL]
    rw [h, ← map_pow, TriangleGroup.y_pow, map_one]
  have h21 : (evenPerm p q 2 * evenPerm p q 1) ^ q = 1 := by
    have h : evenPerm p q 2 * evenPerm p q 1 = L (TriangleGroup.z 2 p q) := by
      ext w; rw [Equiv.Perm.mul_apply, h1, h2, TriangleGroup.mirror_mirror, hL]
    rw [h, ← map_pow, TriangleGroup.z_pow, map_one]
  have h20 : (evenPerm p q 2 * evenPerm p q 0) ^ 2 = 1 := by
    have h : evenPerm p q 2 * evenPerm p q 0 = (L (TriangleGroup.x 2 p q))⁻¹ := by
      rw [← map_inv, ← eq_inv_of_mul_eq_one_left (TriangleGroup.z_mul_y_mul_x 2 p q)]
      ext w
      rw [Equiv.Perm.mul_apply, h0, h2, TriangleGroup.mirror_mirror, hL, mul_assoc]
    rw [h, inv_pow, ← map_pow, TriangleGroup.x_pow, map_one, inv_one]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [(pow_one _).trans (hs 0), key 1 0 p h10, key 2 0 2 h20, h10, (pow_one _).trans (hs 1),
    key 2 1 q h21, h20, h21, (pow_one _).trans (hs 2)]

/-- The action of `W` on the set `Δ(2, p, q)`. -/
noncomputable def permHom : W →* Equiv.Perm (TriangleGroup 2 p q) :=
  cs.lift ⟨evenPerm p q, isLiftable_evenPerm⟩

theorem permHom_simple (i : Fin 3) : permHom cs (cs.simple i) = evenPerm p q i :=
  cs.lift_apply_simple isLiftable_evenPerm i

/-- `Δ(2, p, q)` acts on itself, through `W`, by left translations. -/
theorem permHom_evenHom (g w : TriangleGroup 2 p q) : permHom cs (evenHom cs g) w = g * w := by
  have h : (permHom cs).comp (evenHom cs) = MulAction.toPermHom _ _ := by
    apply TriangleGroup.hom_ext
    · ext w
      rw [MonoidHom.comp_apply, evenHom, TriangleGroup.lift_x, map_mul, Equiv.Perm.mul_apply,
        permHom_simple, permHom_simple, (evenPerm_apply _).1, (evenPerm_apply _).2.2, map_mul,
        map_mul, TriangleGroup.mirror_mirror, TriangleGroup.mirror_y, TriangleGroup.mirror_z,
        ← mul_assoc, ← mul_inv_rev,
        inv_eq_of_mul_eq_one_right (TriangleGroup.z_mul_y_mul_x 2 p q)]
      rfl
    · ext w
      rw [MonoidHom.comp_apply, evenHom, TriangleGroup.lift_y, map_mul, Equiv.Perm.mul_apply,
        permHom_simple, permHom_simple, (evenPerm_apply _).1, (evenPerm_apply _).2.1,
        TriangleGroup.mirror_mirror]
      rfl
  exact congrArg (fun k : _ →* Equiv.Perm _ => k g w) h

theorem evenHom_injective : Function.Injective (evenHom cs) := by
  intro g g' h
  have h1 := permHom_evenHom cs g 1
  rwa [h, permHom_evenHom, mul_one, mul_one, eq_comm] at h1

theorem range_evenHom : (evenHom cs).range = (sign cs).ker := by
  apply le_antisymm
  · rw [TriangleGroup.range_eq_closure, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact MonoidHom.mem_ker.2 (by simp [evenHom])
    · exact MonoidHom.mem_ker.2 (by simp [evenHom])
  · refine (IsReflectionRep.ker_sign_le cs.subgroupClosure_range_simple
      cs.simple_mul_simple_self (sign cs) (sign_simple cs)).trans ?_
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨(TriangleGroup.y 2 p q)⁻¹, by simp [evenHom]⟩
    · exact ⟨(TriangleGroup.z 2 p q)⁻¹, by simp [evenHom]⟩

theorem evenHom_injective_and_range :
    Function.Injective (evenHom cs) ∧ (evenHom cs).range = (sign cs).ker :=
  ⟨evenHom_injective cs, range_evenHom cs⟩

/-- **The subgroup of the elements of even length** of the Coxeter group of `{p, q}`, that is, the
kernel of the sign `sᵢ ↦ -1`, is the triangle group `Δ(2, p, q) = ⟨x, y, z | x², y^p, z^q, zyx⟩`,
for all orders `p, q ≠ 1`, finite or infinite. -/
noncomputable def evenEquiv : TriangleGroup 2 p q ≃* (sign cs).ker :=
  (MonoidHom.ofInjective (evenHom_injective cs)).trans
    (MulEquiv.subgroupCongr (range_evenHom cs))

theorem evenEquiv_apply (g : TriangleGroup 2 p q) : (evenEquiv cs g : W) = evenHom cs g := rfl

/-- The subgroup of the elements of even length has index `2`. -/
theorem index_ker_sign : (sign cs).ker.index = 2 := by
  have h : Function.Surjective (sign cs) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    exacts [⟨1, map_one _⟩, ⟨cs.simple 0, sign_simple cs 0⟩]
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 h, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

include cs in
theorem natCard_eq : Nat.card W = 2 * Nat.card (TriangleGroup 2 p q) := by
  rw [← (sign cs).ker.card_mul_index, index_ker_sign, Nat.card_congr (evenEquiv cs).toEquiv,
    mul_comm]

/-! ### The spherical symbols -/

include cs in
/-- **The orders of the finite groups.** For a spherical symbol `|W| (2 (p + q) - p q) = 8 p q`: the
order is `4 q` for `{2, q}`, `24` for `{3, 3}`, `48` for `{3, 4}`, `120` for `{3, 5}`. -/
theorem natCard_mul_eq (h : IsSpherical p q) :
    (Nat.card W : ℤ) * (2 * (p + q) - p * q) = 8 * p * q := by
  have key : ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} (_ : CoxeterSystem (schlafliMatrix hp hq) W),
      (p = 2 ∨ p = 3 ∧ q = 3 ∨ p = 3 ∧ q = 4 ∨ p = 3 ∧ q = 5) →
      (Nat.card W : ℤ) * (2 * (p + q) - p * q) = 8 * p * q := by
    rintro p q hp hq cs (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [natCard_eq cs, TriangleGroup.natCard_two_two]; push_cast; ring
    · rw [natCard_eq cs, TriangleGroup.natCard_two_three_three]; norm_num
    · rw [natCard_eq cs, TriangleGroup.natCard_two_three_four]; norm_num
    · rw [natCard_eq cs, TriangleGroup.natCard_two_three_five]; norm_num
  obtain ⟨cs', -⟩ := exists_dual hp hq cs
  rcases (isSpherical_iff hp hq).1 h with h | h | h | h | h | h | h
  · exact key cs (Or.inl h.1)
  · linear_combination key cs' (Or.inl h.1)
  · exact key cs (Or.inr (Or.inl h))
  · exact key cs (Or.inr (Or.inr (Or.inl h)))
  · linear_combination key cs' (Or.inr (Or.inr (Or.inl h.symm)))
  · exact key cs (Or.inr (Or.inr (Or.inr h)))
  · linear_combination key cs' (Or.inr (Or.inr (Or.inr h.symm)))

include cs in
theorem finite_of_isSpherical (h : IsSpherical p q) : Finite W := by
  refine Nat.finite_of_card_ne_zero fun h0 => ?_
  have h1 := natCard_mul_eq cs h
  obtain ⟨hp0, hq0⟩ := h.ne_zero hp hq
  rw [h0, Nat.cast_zero, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at h1
  omega

/-! ### The geometric representation in coordinates -/

/-- The geometric representation of `W`, in coordinates. -/
theorem exists_isReflectionRep :
    ∃ R : W →* Module.End ℝ (Fin 3 → ℝ), Function.Injective R ∧
      IsReflectionRep (coeff p) (coeff q) cs.simple R := by
  have e : ∀ i j, schlafliMatrix hp hq i j = (!![1, p, 2; p, 1, q; 2, q, 1] : Matrix _ _ ℕ) i j :=
    fun _ _ => rfl
  refine ⟨cs.geometricRepresentationFun, cs.geometricRepresentationFun_injective,
    ⟨fun v => ?_, fun v => ?_, fun v => ?_, cs.subgroupClosure_range_simple,
      cs.simple_mul_simple_self⟩⟩
  all_goals
    rw [CoxeterSystem.geometricRepresentationFun_simple_apply]
    ext j
    simp only [Fin.sum_univ_three, e]
    fin_cases j <;> simp [coeff]
    ring

theorem coeff_mul_ne (h : IsHyperbolic p q) :
    coeff p ^ 2 * coeff q ^ 2 ≠ coeff p ^ 2 + coeff q ^ 2 := by
  have h4 := (isHyperbolic_iff_coeff h.ne_one.1 h.ne_one.2).1 h
  obtain ⟨hp, hq⟩ := h.three_le
  by_cases hp3 : p = 3
  · subst hp3; rw [coeff_three]; intro h5; linarith
  by_cases hq3 : q = 3
  · subst hq3; rw [coeff_three]; intro h5; linarith
  have h1 := two_le_coeff_sq (m := p) (by omega)
  have h2 := two_le_coeff_sq (m := q) (by omega)
  intro h5
  nlinarith

/-! ### The three cases -/

include cs in
theorem infinite_of_not_isSpherical (h : ¬ IsSpherical p q) : Infinite W := by
  rw [isSpherical_iff_coeff hp hq, not_lt] at h
  obtain ⟨R, -, hR⟩ := exists_isReflectionRep cs
  rw [← not_finite_iff_infinite]
  intro hf
  exact hR.coxeter_pow_ne_one h _
    (orderOf_pos (cs.simple 0 * cs.simple 1 * cs.simple 2)).ne' (pow_orderOf_eq_one _)

include cs in
/-- **The spherical symbols.** The Coxeter group of `{p, q}` is finite if and only if
`1 / 2 < 1 / p + 1 / q`; the list of these symbols is `isSpherical_iff`. -/
theorem finite_iff : Finite W ↔ IsSpherical p q := by
  refine ⟨fun hf => ?_, finite_of_isSpherical cs⟩
  by_contra h
  exact (infinite_of_not_isSpherical cs h).not_finite hf

include cs in
theorem isSolvable_of_isEuclidean (h : IsEuclidean p q) : Group.IsSolvable W := by
  obtain ⟨R, hR, hR'⟩ := exists_isReflectionRep cs
  exact hR'.isSolvable_of_radical ((isEuclidean_iff_coeff hp hq).1 h) hR (sign cs)
    (sign_simple cs)

include cs in
/-- For a hyperbolic symbol `W` contains a free group on countably many generators. -/
theorem exists_freeGroup_nat (h : IsHyperbolic p q) :
    ∃ f : FreeGroup ℕ →* W, Function.Injective f := by
  obtain ⟨R, -, hR⟩ := exists_isReflectionRep cs
  have h1 := one_le_coeff h.three_le.1
  have h2 := one_le_coeff h.three_le.2
  exact hR.exists_injective_freeGroup (by linarith) (by linarith)
    ((isHyperbolic_iff_coeff hp hq).1 h) (coeff_mul_ne h)

include cs in
/-- For a hyperbolic symbol `W` contains a free group on `n` generators, for every `n`. -/
theorem exists_freeGroup (h : IsHyperbolic p q) (n : ℕ) :
    ∃ f : FreeGroup (Fin n) →* W, Function.Injective f := by
  obtain ⟨f, hf⟩ := exists_freeGroup_nat cs h
  exact ⟨f.comp (FreeGroup.map Fin.val), hf.comp (FreeGroup.map_injective Fin.val_injective)⟩

/-- The free group on two generators is not solvable: it maps onto the symmetric group `𝔖₅`. -/
theorem not_isSolvable_freeGroup_two : ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  intro h
  let σ : Equiv.Perm (Fin 5) := finRotate 5
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![σ, Equiv.swap 0 (σ 0)]
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate (n := 3)) (supportFinset_finRotate (n := 3)) 0, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp [f, σ]⟩
    · exact ⟨FreeGroup.of 1, by simp [f, σ]⟩
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective hf)

include cs in
theorem not_isSolvable_of_isHyperbolic (h : IsHyperbolic p q) : ¬ Group.IsSolvable W := by
  intro hs
  obtain ⟨f, hf⟩ := exists_freeGroup cs h 2
  exact not_isSolvable_freeGroup_two (Group.isSolvable_of_isSolvable_injective hf)

include cs in
/-- **The Euclidean symbols.** The Coxeter group of `{p, q}` is infinite and solvable if and only if
`1 / p + 1 / q = 1 / 2`, that is (`isEuclidean_iff`), for `{4, 4}`, `{3, 6}`, `{6, 3}`, `{2, ∞}` and
`{∞, 2}`. -/
theorem infinite_and_isSolvable_iff : Infinite W ∧ Group.IsSolvable W ↔ IsEuclidean p q := by
  refine ⟨fun ⟨hi, hs⟩ => ?_, fun he =>
    ⟨infinite_of_not_isSpherical cs he.not_isSpherical, isSolvable_of_isEuclidean cs he⟩⟩
  rcases isSpherical_or_isEuclidean_or_isHyperbolic p q with h | h | h
  · exact absurd (finite_of_isSpherical cs h) hi.not_finite
  · exact h
  · exact absurd hs (not_isSolvable_of_isHyperbolic cs h)

include cs in
/-- **The hyperbolic symbols.** The Coxeter group of `{p, q}` contains a free group on two
generators if and only if `1 / p + 1 / q < 1 / 2`. -/
theorem exists_freeGroup_two_iff :
    (∃ f : FreeGroup (Fin 2) →* W, Function.Injective f) ↔ IsHyperbolic p q := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h => exists_freeGroup cs h 2⟩
  rcases isSpherical_or_isEuclidean_or_isHyperbolic p q with h | h | h
  · have := finite_of_isSpherical cs h
    exact (Finite.of_injective f hf).false.elim
  · have := isSolvable_of_isEuclidean cs h
    exact absurd (Group.isSolvable_of_isSolvable_injective hf) not_isSolvable_freeGroup_two
  · exact h

include cs in
/-- The Coxeter group of `{p, q}` is infinite and not solvable if and only if the symbol is
hyperbolic. -/
theorem infinite_and_not_isSolvable_iff :
    Infinite W ∧ ¬ Group.IsSolvable W ↔ IsHyperbolic p q := by
  refine ⟨fun ⟨hi, hs⟩ => ?_, fun h =>
    ⟨infinite_of_not_isSpherical cs h.not_isSpherical, not_isSolvable_of_isHyperbolic cs h⟩⟩
  rcases isSpherical_or_isEuclidean_or_isHyperbolic p q with h | h | h
  · exact absurd (finite_of_isSpherical cs h) hi.not_finite
  · exact absurd (isSolvable_of_isEuclidean cs h) hs
  · exact h

/-- The Coxeter group of `{3, 5}`, the symmetry group of the icosahedron, is finite and not
solvable: it contains the alternating group `𝔄₅`. -/
theorem finite_and_not_isSolvable {h3 : 3 ≠ 1} {h5 : 5 ≠ 1}
    (cs : CoxeterSystem (schlafliMatrix h3 h5) W) : Finite W ∧ ¬ Group.IsSolvable W := by
  refine ⟨finite_of_isSpherical cs ((isSpherical_iff h3 h5).2 (by simp)), fun h => ?_⟩
  have h1 : Group.IsSolvable (TriangleGroup 2 3 5) :=
    Group.isSolvable_of_isSolvable_injective (evenHom_injective cs)
  have h2 : Group.IsSolvable (alternatingGroup (Fin 5)) :=
    Group.isSolvable_of_surjective (f := TriangleGroup.equivIcosahedral.toMonoidHom)
      TriangleGroup.equivIcosahedral.surjective
  refine Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_ker_le_range
    (alternatingGroup (Fin 5)).subtype Equiv.Perm.sign ?_)
  rw [Subgroup.range_subtype]
  exact le_rfl

end LeanPool.RegularTilings
