/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GrothendieckTeichmullerGroup.Endomorphism

/-!
# The pentagon relation and the half twists of the sphere with five marked points

Let `(λ, f)` satisfy the relations (I) and (II) of the definition of the profinite
Grothendieck–Teichmüller group, `f` in the closed derived subgroup of `F̂₂`. This file contains the
computations for the relation (III).

* `hexagon`: for `s t s = t s t` and `a = f(s², t²)`, the elements `s^λ` and `a⁻¹ t^λ a` satisfy
  `s^λ · a⁻¹ t^λ a · s^λ = a⁻¹ ω^m · s t s`, where `ω = (s t)³` and `λ = 2 m + 1`.
* `IsSphereBraid`: five elements `s_i`, `i ∈ ℤ/5`, with the relations of the half twists
  `σ₁₂, σ₂₃, σ₃₄, σ₄₅, σ₅₁` of the sphere with five marked points.
* `RelIII`: the pentagon for the squares `x_{i,i+1}` of these elements.
* `isSphereBraid_deform`: if (III) holds, the elements `c_i s_i^λ c_i⁻¹` satisfy the same relations,
  where the `c_i` are the partial products of the pentagon.

## References

* P. Lochak, L. Schneps, *The Grothendieck–Teichmüller group and automorphisms of braid groups*, in
  The Grothendieck Theory of Dessins d'Enfants, LMS Lecture Note Ser. 200 (1994), Lemma 7
-/

@[expose] public section

namespace LeanPool.GrothendieckTeichmullerGroup

open scoped commutatorElement

universe u

variable {π : Type u} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π}

/-! ### Substitution and commutation -/

section Commute

variable (hb : IsFreeProfinite ![x, y]) {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- What commutes with `a` and `b` commutes with `f(a, b)`. -/
lemma commute_subst {g a b : G} (h1 : Commute g a) (h2 : Commute g b) (f : π) :
    Commute g (subst hb a b f) := by
  let H : Subgroup π := (Subgroup.centralizer {g}).comap (subst hb a b).toMonoidHom
  have hH : H = ⊤ := hb.eq_top_of_isClosed H
    ((Set.isClosed_centralizer {g}).preimage (map_continuous (subst hb a b))) fun i => by
      refine Subgroup.mem_centralizer_singleton_iff.2 ?_
      fin_cases i
      · change subst hb a b x * g = g * subst hb a b x
        rw [subst_x, h1.eq]
      · change subst hb a b y * g = g * subst hb a b y
        rw [subst_y, h2.eq]
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hH.ge (Subgroup.mem_top f))).symm

omit [CompactSpace G] in
lemma commute_of_mem_closedZpowers {g a b : G} (h : Commute g a) (hb : b ∈ closedZpowers a) :
    Commute g b := by
  have h1 : closedZpowers a ≤ Subgroup.centralizer {g} :=
    Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 h.eq.symm))
      (Set.isClosed_centralizer _)
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h1 hb)).symm

lemma commute_zhatPow {g a : G} (h : Commute g a) (k : ZHat) : Commute g (zhatPow a k) :=
  commute_of_mem_closedZpowers h (zhatPow_mem_closedZpowers a k)

lemma mul_zhatPow {a b : G} (h : Commute a b) (k : ZHat) :
    zhatPow (a * b) k = zhatPow a k * zhatPow b k :=
  TauCeti.zHat.lift_mul_apply a b h k.toMul

/-- A continuous homomorphism with commuting values at `x` and `y` is trivial on the closed derived
subgroup. -/
lemma subst_eq_one {a b : G} (h : Commute a b) {f : π}
    (hf : f ∈ (commutator π).topologicalClosure) : subst hb a b f = 1 := by
  have h1 (v w : π) : Commute (subst hb a b v) (subst hb a b w) :=
    commute_subst hb (commute_subst hb (Commute.refl a) h v).symm
      (commute_subst hb h.symm (Commute.refl b) v).symm w
  have h2 : (commutator π).topologicalClosure ≤ (subst hb a b).toMonoidHom.ker := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (isClosed_singleton.preimage (map_continuous (subst hb a b)))
    rw [commutator_def, Subgroup.commutator_le]
    intro v _ w _
    change subst hb a b ⁅v, w⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact h1 v w
  exact h2 hf

/-- For `f` in the derived subgroup, `f(c a, d b) = f(a, b)` if `c`, `d` commute with `a`, `b` and
with each other. -/
lemma subst_mul_mul {a b c d : G} (hcd : Commute c d) (hca : Commute c a) (hcb : Commute c b)
    (hda : Commute d a) (hdb : Commute d b) {f : π}
    (hf : f ∈ (commutator π).topologicalClosure) :
    subst hb (c * a) (d * b) f = subst hb a b f := by
  have h1 (v w : π) : Commute (subst hb c d v) (subst hb a b w) :=
    commute_subst hb (commute_subst hb hca.symm hda.symm v).symm
      (commute_subst hb hcb.symm hdb.symm v).symm w
  let φ : π →ₜ* G :=
    { toFun := fun w => subst hb c d w * subst hb a b w
      map_one' := by rw [map_one, map_one, one_mul]
      map_mul' := fun v w => by
        rw [map_mul, map_mul]
        exact (h1 w v).mul_mul_mul_comm _ _
      continuous_toFun := (map_continuous _).mul (map_continuous _) }
  have h2 : subst hb (c * a) (d * b) = φ := hom_ext' hb
    (by change _ = subst hb c d x * subst hb a b x; simp only [subst_x])
    (by change _ = subst hb c d y * subst hb a b y; simp only [subst_y])
  rw [h2]
  change subst hb c d f * subst hb a b f = _
  rw [subst_eq_one hb hcd hf, one_mul]

variable {hb} in
/-- The relation (I) for any two elements of a profinite group. -/
lemma RelI.symm {f : π} (h : RelI hb f) (a b : G) : subst hb b a f = (subst hb a b f)⁻¹ := by
  have h3 := congr_arg (subst hb a b) h
  rw [map_mul, map_one, map_subst, map_subst, subst_x, subst_y] at h3
  exact eq_inv_of_mul_eq_one_right h3

variable {hb} in
/-- The relation (II) for any two elements of a profinite group. -/
lemma RelII.apply {m : ZHat} {f : π} (h : RelII hb m f) (a b : G) :
    subst hb a b f * zhatPow a m * subst hb (a * b)⁻¹ a f * zhatPow (a * b)⁻¹ m *
      subst hb b (a * b)⁻¹ f * zhatPow b m = 1 := by
  have h3 := congr_arg (subst hb a b) h
  simpa only [map_mul, map_one, map_subst, map_zhatPow, map_inv, subst_x, subst_y] using h3

end Commute

/-! ### Two elements with the braid relation -/

section Braid

variable {hb : IsFreeProfinite ![x, y]} {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

lemma zhatPow_two_mul_add_one {l m : ZHat} (hm : l = 2 * m + 1) (s : G) :
    zhatPow s l = s * zhatPow (s ^ 2) m ∧ zhatPow s l = zhatPow (s ^ 2) m * s := by
  have h2 : zhatPow s (2 * m) = zhatPow (s ^ 2) m := by
    rw [zhatPow_mul, show (2 : ZHat) = 1 + 1 by norm_num, zhatPow_add, zhatPow_one, sq]
  constructor
  · rw [hm, add_comm, zhatPow_add, zhatPow_one, h2]
  · rw [hm, zhatPow_add, zhatPow_one, h2]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- In a braid relation, `Δ = s t s` exchanges `s` and `t`. -/
lemma braid_semiconj {s t : G} (hst : s * t * s = t * s * t) :
    SemiconjBy (s * t * s) s t ∧ SemiconjBy (s * t * s) t s := by
  constructor
  · change s * t * s * s = t * (s * t * s)
    rw [hst]
    simp only [mul_assoc] at hst ⊢
    rw [hst]
  · change s * t * s * t = s * (s * t * s)
    rw [show s * t * s * t = s * (t * s * t) by simp only [mul_assoc], ← hst]

/-- `f(s², t²)` for `s t s = t s t`: conjugation by `s t s` exchanges the two squares. -/
lemma braid_mul_subst {f : π} (h1 : RelI hb f) {s t : G} (hst : s * t * s = t * s * t) :
    s * t * s * subst hb (s ^ 2) (t ^ 2) f = (subst hb (s ^ 2) (t ^ 2) f)⁻¹ * (s * t * s) := by
  obtain ⟨e1, e2⟩ := braid_semiconj hst
  rw [← mul_inv_eq_iff_eq_mul, ← subst_conj, ← h1.symm, mul_inv_eq_iff_eq_mul.2 (e1.pow_right 2),
    mul_inv_eq_iff_eq_mul.2 (e2.pow_right 2)]

/-- The hexagon. Let `s t s = t s t` and `ω = (s t)³`. If `(λ, f)` satisfies (I) and (II), with `f`
in the closed derived subgroup, and `a = f(s², t²)`, then
`s^λ · a⁻¹ t^λ a · s^λ = a⁻¹ ω^m · s t s`. -/
lemma hexagon {l m : ZHat} (hm : l = 2 * m + 1) {f : π}
    (hf : f ∈ (commutator π).topologicalClosure) (h1 : RelI hb f) (h2 : RelII hb m f) {s t : G}
    (hst : s * t * s = t * s * t) {a : G} (ha : a = subst hb (s ^ 2) (t ^ 2) f) :
    zhatPow s l * (a⁻¹ * zhatPow t l * a) * zhatPow s l = a⁻¹ * zhatPow ((s * t) ^ 3) m *
      (s * t * s) := by
  obtain ⟨e1, e2⟩ := braid_semiconj hst
  have h3 := h2.apply (s ^ 2) (t ^ 2)
  rw [← ha] at h3
  set w := (s * t) ^ 3 with hw
  set z := (s ^ 2 * t ^ 2)⁻¹ with hz
  have hwD : w = s * t * s * (s * t * s) := by
    rw [hw]
    nth_rw 2 [hst]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hws : Commute w s := by
    rw [hwD]
    exact e2.mul_left e1
  have hwt : Commute w t := by
    rw [hwD]
    exact e1.mul_left e2
  have hwx := hws.pow_right 2
  have hwy := hwt.pow_right 2
  have hwz : Commute w z := (hwx.mul_right hwy).inv_right
  have h1w (g : G) : Commute (1 : G) g := Commute.one_left g
  -- conjugation by `s`
  have hsy : s * t ^ 2 = w * z * s := by
    rw [← mul_inv_eq_iff_eq_mul, hz, eq_mul_inv_iff_mul_eq]
    calc s * t ^ 2 * s⁻¹ * (s ^ 2 * t ^ 2) = s * t * (t * s * t) * t := by
          simp only [sq, mul_assoc, inv_mul_cancel_left]
      _ = w := by
          rw [← hst, hw]
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hx : s * s ^ 2 = s ^ 2 * s := (Commute.refl s).pow_right 2
  have k1 : s * a = (subst hb z (s ^ 2) f)⁻¹ * s := by
    rw [← mul_inv_eq_iff_eq_mul, ha, ← subst_conj, mul_inv_eq_iff_eq_mul.2 hx,
      mul_inv_eq_iff_eq_mul.2 hsy, ← h1.symm]
    have := subst_mul_mul hb (h1w w) (h1w _) (h1w z) hwx hwz hf (a := s ^ 2)
    rwa [one_mul] at this
  have k1' : s * a⁻¹ = subst hb z (s ^ 2) f * s := by
    rw [← mul_inv_eq_iff_eq_mul] at k1 ⊢
    rw [← conj_inv, k1, inv_inv]
  have k2 : s * zhatPow (t ^ 2) m = zhatPow w m * zhatPow z m * s := by
    rw [← mul_zhatPow hwz, ← mul_inv_eq_iff_eq_mul, ← conj_zhatPow, mul_inv_eq_iff_eq_mul.2 hsy]
  -- conjugation by `s t`
  have f1 : s * t * s ^ 2 = t ^ 2 * (s * t) := by
    have : SemiconjBy (s * t) s t := by
      change s * t * s = t * (s * t)
      rw [hst, mul_assoc]
    exact this.pow_right 2
  have f2 : s * t * t ^ 2 = w * z * (s * t) := by
    rw [mul_assoc, (Commute.refl t).pow_right 2, ← mul_assoc, hsy, mul_assoc]
  have k3 : s * t * a = subst hb (t ^ 2) z f * (s * t) := by
    rw [← mul_inv_eq_iff_eq_mul, ha, ← subst_conj, mul_inv_eq_iff_eq_mul.2 f1,
      mul_inv_eq_iff_eq_mul.2 f2]
    have := subst_mul_mul hb (h1w w) (h1w _) (h1w z) hwy hwz hf (a := t ^ 2)
    rwa [one_mul] at this
  have k4 : s * t * zhatPow (s ^ 2) m = zhatPow (t ^ 2) m * (s * t) := by
    rw [← mul_inv_eq_iff_eq_mul, ← conj_zhatPow, mul_inv_eq_iff_eq_mul.2 f1]
  rw [(zhatPow_two_mul_add_one hm s).2, (zhatPow_two_mul_add_one hm t).2]
  have c1 : Commute (zhatPow w m) (zhatPow (s ^ 2) m) :=
    commute_zhatPow (commute_zhatPow hwx.symm m).symm m
  have c2 : Commute (zhatPow w m) (subst hb z (s ^ 2) f) :=
    (commute_zhatPow (commute_subst hb hwz hwx f).symm m).symm
  have c3 : Commute (zhatPow w m) a := by
    rw [ha]
    exact (commute_zhatPow (commute_subst hb hwx hwy f).symm m).symm
  set X := zhatPow (s ^ 2) m
  set Y := zhatPow (t ^ 2) m
  set Z := zhatPow z m
  set W := zhatPow w m
  set b := subst hb z (s ^ 2) f
  set c := subst hb (t ^ 2) z f
  calc X * s * (a⁻¹ * (Y * t) * a) * (X * s) = X * (s * a⁻¹) * Y * t * a * X * s := by
        simp only [mul_assoc]
    _ = X * b * (s * Y) * t * a * X * s := by rw [k1']; simp only [mul_assoc]
    _ = X * b * W * Z * (s * t * a) * X * s := by rw [k2]; simp only [mul_assoc]
    _ = X * b * W * Z * c * (s * t * X) * s := by rw [k3]; simp only [mul_assoc]
    _ = X * b * W * Z * c * Y * (s * t * s) := by rw [k4]; simp only [mul_assoc]
    _ = W * (a⁻¹ * (a * X * b * Z * c * Y)) * (s * t * s) := by
        rw [← (c1.mul_right c2).eq]; simp only [mul_assoc, inv_mul_cancel_left]
    _ = a⁻¹ * W * (s * t * s) := by rw [h3, mul_one, c3.inv_right.eq]

end Braid

/-! ### Five elements with the relations of the mapping class group -/

/-- Five elements `s 0, …, s 4` of a group, numbered modulo `5`, that satisfy the relations of the
half twists `σ₁₂, σ₂₃, σ₃₄, σ₄₅, σ₅₁` in the mapping class group of the sphere with five marked
points. -/
structure IsSphereBraid {G : Type*} [Group G] (s : ZMod 5 → G) : Prop where
  comm (i) : Commute (s i) (s (i + 2))
  braid (i) : s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)
  rot (i) : s (i + 3) * s (i + 2) * s (i + 1) * s i =
    s (i + 4) * s (i + 3) * s (i + 2) * s (i + 1)
  sphere : s 3 * s 2 * s 1 * s 0 * (s 0 * s 1 * s 2 * s 3) = 1
  pow_five : (s 3 * s 2 * s 1 * s 0) ^ 5 = 1

lemma idx32 (i : ZMod 5) : i + 3 + 2 = i := by revert i; decide

lemma idx23 (i : ZMod 5) : i + 2 + 3 = i := by revert i; decide

lemma idx21 (i : ZMod 5) : i + 2 + 1 = i + 3 := by revert i; decide

lemma idx31 (i : ZMod 5) : i + 3 + 1 = i + 4 := by revert i; decide

lemma idx12 (i : ZMod 5) : i + 1 + 2 = i + 3 := by revert i; decide

lemma idx13 (i : ZMod 5) : i + 1 + 3 = i + 4 := by revert i; decide

lemma idx42 (i : ZMod 5) : i + 4 + 2 = i + 1 := by revert i; decide

lemma idx11 (i : ZMod 5) : i + 1 + 1 = i + 2 := by revert i; decide

lemma idx14 (i : ZMod 5) : i + 1 + 4 = i := by revert i; decide

namespace IsSphereBraid

variable {G : Type*} [Group G] {s : ZMod 5 → G}

lemma rot' (h : IsSphereBraid s) (i : ZMod 5) :
    s (i + 3) * s (i + 2) * s (i + 1) * s i = s 3 * s 2 * s 1 * s 0 := by
  have h0 := h.rot 0
  have h1 := h.rot 1
  have h2 := h.rot 2
  have h3 := h.rot 3
  fin_cases i
  · rfl
  · exact h0.symm
  · exact (h0.trans h1).symm
  · exact ((h0.trans h1).trans h2).symm
  · exact (((h0.trans h1).trans h2).trans h3).symm

/-- Conjugation by the rotation lowers the indices by `1`. -/
lemma rot_semiconj (h : IsSphereBraid s) (i : ZMod 5) :
    SemiconjBy (s 3 * s 2 * s 1 * s 0) (s (i + 1)) (s i) := by
  have h2 := (h.comm i).eq
  have h3 := (h.comm (i + 3)).eq
  rw [idx32] at h3
  rw [← h.rot' i]
  change s (i + 3) * s (i + 2) * s (i + 1) * s i * s (i + 1) =
    s i * (s (i + 3) * s (i + 2) * s (i + 1) * s i)
  calc _ = s (i + 3) * s (i + 2) * (s (i + 1) * s i * s (i + 1)) := by simp only [mul_assoc]
    _ = s (i + 3) * (s (i + 2) * s i) * s (i + 1) * s i := by
      rw [← h.braid i]; simp only [mul_assoc]
    _ = s (i + 3) * s i * s (i + 2) * s (i + 1) * s i := by rw [← h2]; simp only [mul_assoc]
    _ = _ := by rw [h3]; simp only [mul_assoc]

/-- The loop around three consecutive points is the loop around the other two. -/
lemma mul_pow_three (h : IsSphereBraid s) (i : ZMod 5) : (s i * s (i + 1)) ^ 3 = s (i + 3) ^ 2 := by
  have h0 : (s 0 * s 1) ^ 3 = s 3 ^ 2 := by
    have hr := h.sphere
    have h5 := h.pow_five
    have r0 : SemiconjBy (s 3 * s 2 * s 1 * s 0) (s 1) (s 0) := h.rot_semiconj 0
    have r1 : SemiconjBy (s 3 * s 2 * s 1 * s 0) (s 2) (s 1) := h.rot_semiconj 1
    have r2 : SemiconjBy (s 3 * s 2 * s 1 * s 0) (s 3) (s 2) := h.rot_semiconj 2
    have hac : Commute (s 0) (s 2) := h.comm 0
    have hda : Commute (s 3) (s 0) := h.comm 3
    have hab : s 0 * s 1 * s 0 = s 1 * s 0 * s 1 := h.braid 0
    have hbc : s 1 * s 2 * s 1 = s 2 * s 1 * s 2 := h.braid 1
    generalize s 0 = a at *
    generalize s 1 = b at *
    generalize s 2 = c at *
    generalize s 3 = d at *
    -- `ρ = c b a` satisfies `ρ⁴ = 1`
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = c * b * a := ⟨_, rfl⟩
    have q0 : SemiconjBy ρ b a := by
      change ρ * b = a * ρ
      calc ρ * b = c * (b * a * b) := by rw [hρ]; simp only [mul_assoc]
        _ = c * a * b * a := by rw [← hab]; simp only [mul_assoc]
        _ = a * ρ := by rw [← hac.eq, hρ]; simp only [mul_assoc]
    have q1 : SemiconjBy ρ c b := by
      change ρ * c = b * ρ
      calc ρ * c = c * b * (a * c) := by rw [hρ]; simp only [mul_assoc]
        _ = c * b * c * a := by rw [hac.eq]; simp only [mul_assoc]
        _ = b * ρ := by rw [← hbc, hρ]; simp only [mul_assoc]
    have h4 : ρ ^ 4 = 1 := by
      obtain ⟨r, hr'⟩ : ∃ r, r = d * c * b * a := ⟨_, rfl⟩
      have e : ρ = d⁻¹ * r := by rw [hρ, hr']; simp only [mul_assoc, inv_mul_cancel_left]
      rw [← hr'] at r0 r1 r2 hr h5
      have r0' := r0.inv_right.eq
      have r1' := r1.inv_right.eq
      have r2' := r2.inv_right.eq
      calc ρ ^ 4 = d⁻¹ * (r * d⁻¹) * (r * d⁻¹) * (r * d⁻¹) * r := by
            rw [e]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = d⁻¹ * c⁻¹ * (r * c⁻¹) * (r * c⁻¹) * r * r := by rw [r2']; simp only [mul_assoc]
        _ = d⁻¹ * c⁻¹ * b⁻¹ * (r * b⁻¹) * r * r * r := by rw [r1']; simp only [mul_assoc]
        _ = (a * b * c * d)⁻¹ * r ^ 4 := by
            rw [r0']; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev]
        _ = r * r ^ 4 := by rw [eq_inv_of_mul_eq_one_left hr]
        _ = 1 := by rw [← h5, pow_succ' r 4]
    have h6 : (b * a) ^ 3 = d ^ 2 := by
      have e : b * a = c⁻¹ * ρ := by rw [hρ]; simp only [mul_assoc, inv_mul_cancel_left]
      have q0' := q0.inv_right.eq
      have q1' := q1.inv_right.eq
      calc (b * a) ^ 3 = c⁻¹ * (ρ * c⁻¹) * (ρ * c⁻¹) * ρ := by
            rw [e]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = c⁻¹ * b⁻¹ * (ρ * b⁻¹) * ρ * ρ := by rw [q1']; simp only [mul_assoc]
        _ = c⁻¹ * b⁻¹ * a⁻¹ * ρ⁻¹ * ρ ^ 4 := by
            rw [q0']; simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left]
        _ = (ρ * (a * b * c))⁻¹ := by rw [h4]; simp only [mul_assoc, mul_inv_rev, mul_one]
        _ = d ^ 2 := by
            rw [inv_eq_iff_mul_eq_one]
            calc ρ * (a * b * c) * d ^ 2 =
                  d⁻¹ * (d * c * b * a * (a * b * c * d)) * d := by
                    rw [hρ]; simp only [sq, mul_assoc, inv_mul_cancel_left]
              _ = 1 := by rw [hr, mul_one, inv_mul_cancel]
    calc (a * b) ^ 3 = a * (b * a) ^ 3 * a⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_cancel, mul_one]
      _ = d ^ 2 := by rw [h6, ← (hda.pow_left 2).eq, mul_inv_cancel_right]
  have hs (i : ZMod 5) (hi : (s i * s (i + 1)) ^ 3 = s (i + 3) ^ 2) :
      (s (i + 1) * s (i + 1 + 1)) ^ 3 = s (i + 1 + 3) ^ 2 := by
    have h1 := ((h.rot_semiconj i).mul_right (h.rot_semiconj (i + 1))).pow_right 3
    have h2 := (h.rot_semiconj (i + 3)).pow_right 2
    rw [show i + 3 + 1 = i + 1 + 3 by ring, ← hi] at h2
    exact mul_left_cancel (h1.eq.trans h2.eq.symm)
  have h1 := hs 0 h0
  have h2 := hs 1 h1
  have h3 := hs 2 h2
  have h4 := hs 3 h3
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

end IsSphereBraid

/-! ### The deformation of the five elements -/

section Deform

variable (hb : IsFreeProfinite ![x, y]) {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `f(x_{i,i+1}, x_{i+1,i+2})`, where `x_{i,i+1}` is the square of `s i`. -/
noncomputable def adj (s : ZMod 5 → G) (f : π) (i : ZMod 5) : G :=
  subst hb (s i ^ 2) (s (i + 1) ^ 2) f

/-- The relation (III), the pentagon:
`f(x₁₂, x₂₃) f(x₃₄, x₄₅) f(x₅₁, x₁₂) f(x₂₃, x₃₄) f(x₄₅, x₅₁) = 1`. -/
def RelIII (s : ZMod 5 → G) (f : π) : Prop :=
  adj hb s f 0 * adj hb s f 2 * adj hb s f 4 * adj hb s f 1 * adj hb s f 3 = 1

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
variable {hb} in
/-- The partial products of the pentagon. -/
lemma RelIII.exists_conj {s : ZMod 5 → G} {f : π} (h : RelIII hb s f) :
    ∃ c : ZMod 5 → G, c 0 = 1 ∧ ∀ i, c (i + 2) = c i * adj hb s f (i + 2) := by
  let a := adj hb s f
  let c : ZMod 5 → G := ![1, a 2 * a 4 * a 1, a 2, a 2 * a 4 * a 1 * a 3, a 2 * a 4]
  refine ⟨c, rfl, fun i => ?_⟩
  fin_cases i
  · exact (one_mul (a 2)).symm
  · rfl
  · rfl
  · change (1 : G) = a 2 * a 4 * a 1 * a 3 * a 0
    have h1 : a 0 * (a 2 * a 4 * a 1 * a 3) = 1 := by
      unfold RelIII at h
      simpa only [mul_assoc] using h
    exact (mul_eq_one_comm.1 h1).symm
  · rfl

variable {hb} {s : ZMod 5 → G} {l m : ZHat} {f : π} {c : ZMod 5 → G}

lemma adj_comm (hs : IsSphereBraid s) (i : ZMod 5) : Commute (s i) (adj hb s f (i + 2)) := by
  have h1 := hs.comm i
  have h2 := hs.comm (i + 3)
  rw [idx32] at h2
  refine commute_subst hb (h1.pow_right 2) ?_ f
  rw [idx21]
  exact h2.symm.pow_right 2

lemma conj_succ (hs : IsSphereBraid s) (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2))
    (l : ZHat) (i : ZMod 5) :
    c (i + 1) * zhatPow (s (i + 1)) l * (c (i + 1))⁻¹ =
      c i * ((adj hb s f i)⁻¹ * zhatPow (s (i + 1)) l * adj hb s f i) * (c i)⁻¹ := by
  have h1 := hc (i + 3)
  rw [idx32] at h1
  have h2 := hc (i + 1)
  rw [idx12] at h2
  have h3 := adj_comm (hb := hb) (f := f) hs (i + 1)
  rw [idx12] at h3
  have h4 : (adj hb s f (i + 3)) * zhatPow (s (i + 1)) l * (adj hb s f (i + 3))⁻¹ =
      zhatPow (s (i + 1)) l := by
    rw [(commute_zhatPow h3.symm l).eq, mul_inv_cancel_right]
  have h5 : c (i + 1) = c i * (adj hb s f i)⁻¹ * (adj hb s f (i + 3))⁻¹ := by
    rw [h1, h2]; group
  rw [h5]
  calc _ = c i * (adj hb s f i)⁻¹ * ((adj hb s f (i + 3))⁻¹ * zhatPow (s (i + 1)) l *
        adj hb s f (i + 3)) * adj hb s f i * (c i)⁻¹ := by
        simp only [mul_assoc, mul_inv_rev, inv_inv]
    _ = _ := by
      nth_rw 1 [← h4]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- The computations in the images of two consecutive elements: with `a = adj i`,
`W = x_{i+3,i+4}^m` and `Δ = s_i s_{i+1} s_i`, the elements `P = s_i^λ` and `Q = a⁻¹ s_{i+1}^λ a`
satisfy `P Q P = Q P Q = a⁻¹ W Δ`. -/
lemma local_braid (hs : IsSphereBraid s) (hm : l = 2 * m + 1)
    (hf : f ∈ (commutator π).topologicalClosure) (h1 : RelI hb f) (h2 : RelII hb m f)
    (i : ZMod 5) :
    zhatPow (s i) l * ((adj hb s f i)⁻¹ * zhatPow (s (i + 1)) l * adj hb s f i) * zhatPow (s i) l =
        (adj hb s f i)⁻¹ * zhatPow (s (i + 3) ^ 2) m * (s i * s (i + 1) * s i) ∧
      (adj hb s f i)⁻¹ * zhatPow (s (i + 1)) l * adj hb s f i * zhatPow (s i) l *
          ((adj hb s f i)⁻¹ * zhatPow (s (i + 1)) l * adj hb s f i) =
        (adj hb s f i)⁻¹ * zhatPow (s (i + 3) ^ 2) m * (s i * s (i + 1) * s i) := by
  have hst := hs.braid i
  have hw := hs.mul_pow_three i
  constructor
  · have h3 := hexagon hm hf h1 h2 hst rfl
    rwa [hw] at h3
  · have h3 := hexagon hm hf h1 h2 hst.symm rfl
    have hw' : (s (i + 1) * s i) ^ 3 = s (i + 3) ^ 2 := by
      rw [← hw]
      calc (s (i + 1) * s i) ^ 3 = s (i + 1) * s i * s (i + 1) * (s i * s (i + 1) * s i) := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = s i * s (i + 1) * s i * (s (i + 1) * s i * s (i + 1)) := by rw [hst]
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h1.symm, hw', ← hst] at h3
    have h4 : s i * s (i + 1) * s i * adj hb s f i =
        (adj hb s f i)⁻¹ * (s i * s (i + 1) * s i) := braid_mul_subst h1 hst
    change zhatPow (s (i + 1)) l * ((adj hb s f i)⁻¹⁻¹ * zhatPow (s i) l * (adj hb s f i)⁻¹) *
      zhatPow (s (i + 1)) l = (adj hb s f i)⁻¹⁻¹ * zhatPow (s (i + 3) ^ 2) m *
        (s i * s (i + 1) * s i) at h3
    have h5 : Commute (zhatPow (s (i + 3) ^ 2) m) (adj hb s f i) := by
      have h6 := adj_comm (hb := hb) (f := f) hs (i + 3)
      rw [idx32] at h6
      exact (commute_zhatPow (h6.pow_left 2).symm m).symm
    generalize adj hb s f i = a at *
    generalize zhatPow (s (i + 1)) l = q at *
    generalize zhatPow (s i) l = p at *
    generalize zhatPow (s (i + 3) ^ 2) m = W at *
    generalize s i * s (i + 1) * s i = D at *
    calc _ = a⁻¹ * (q * (a⁻¹⁻¹ * p * a⁻¹) * q) * a := by simp only [mul_assoc, inv_inv]
      _ = W * (D * a) := by rw [h3]; simp only [mul_assoc, inv_inv, inv_mul_cancel_left]
      _ = a⁻¹ * W * D := by rw [h4, ← h5.inv_right.eq, mul_assoc]

/-- The deformation of the five elements. -/
noncomputable def deform (s : ZMod 5 → G) (l : ZHat) (c : ZMod 5 → G) (i : ZMod 5) : G :=
  c i * zhatPow (s i) l * (c i)⁻¹

omit [IsTopologicalGroup π] [CompactSpace π] [TotallyDisconnectedSpace π] in
lemma c_add_three (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2)) (i : ZMod 5) :
    c (i + 3) = c i * (adj hb s f i)⁻¹ := by
  have h1 := hc (i + 3)
  rw [idx32] at h1
  rw [eq_mul_inv_iff_mul_eq, ← h1]

/-- The images of the products of two consecutive elements. -/
lemma deform_mul (hs : IsSphereBraid s) (hm : l = 2 * m + 1)
    (hf : f ∈ (commutator π).topologicalClosure) (h1 : RelI hb f) (h2 : RelII hb m f)
    (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2)) (i : ZMod 5) :
    deform s l c (i + 1) * deform s l c i =
        c i * zhatPow (s (i + 3) ^ 2) m * (s (i + 1) * s i) *
          (s (i + 1) * (zhatPow (s (i + 1)) l)⁻¹) *
          (c (i + 3))⁻¹ ∧
      deform s l c (i + 1) * deform s l c i =
        c i * (zhatPow (s i) l)⁻¹ * (c i)⁻¹ * c (i + 3) * zhatPow (s (i + 3) ^ 2) m *
          (s i * (s (i + 1) * s i)) * (c i)⁻¹ ∧
      deform s l c i * deform s l c (i + 1) =
        c (i + 3) * zhatPow (s (i + 3) ^ 2) m * (s i * s (i + 1)) * (s i * (zhatPow (s i) l)⁻¹) *
          (c i)⁻¹ ∧
      deform s l c i * deform s l c (i + 1) =
        c (i + 3) * (zhatPow (s (i + 1)) l)⁻¹ * zhatPow (s (i + 3) ^ 2) m *
          (s (i + 1) * (s i * s (i + 1))) * (c i)⁻¹ := by
  obtain ⟨h3, h4⟩ := local_braid hs hm hf h1 h2 i
  have hst := hs.braid i
  have h5 : s i * s (i + 1) * s i * adj hb s f i =
      (adj hb s f i)⁻¹ * (s i * s (i + 1) * s i) := braid_mul_subst h1 hst
  have h6 : Commute (zhatPow (s (i + 3) ^ 2) m) (adj hb s f i) := by
    have h6 := adj_comm (hb := hb) (f := f) hs (i + 3)
    rw [idx32] at h6
    exact (commute_zhatPow (h6.pow_left 2).symm m).symm
  simp only [deform, conj_succ hs hc, c_add_three hc]
  generalize adj hb s f i = a at *
  generalize zhatPow (s (i + 1)) l = q at *
  generalize zhatPow (s i) l = p at *
  generalize zhatPow (s (i + 3) ^ 2) m = W at *
  generalize s (i + 1) = t at *
  generalize s i = r at *
  generalize c i = k at *
  have e1 : a⁻¹ * q * a * p = p⁻¹ * (a⁻¹ * W * (r * t * r)) := by
    rw [← h3]; simp only [mul_assoc, inv_mul_cancel_left]
  have e2 : p * (a⁻¹ * q * a) = a⁻¹ * W * (r * t * r) * p⁻¹ := by
    rw [← h3]; simp only [mul_assoc, mul_inv_cancel, mul_one]
  have e3 : p * (a⁻¹ * q * a) = (a⁻¹ * q * a)⁻¹ * (a⁻¹ * W * (r * t * r)) := by
    rw [← h4, eq_inv_mul_iff_mul_eq]; simp only [mul_assoc]
  have e4 : a⁻¹ * q * a * p = a⁻¹ * W * (r * t * r) * (a⁻¹ * q * a)⁻¹ := by
    rw [← h4, mul_inv_cancel_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h7 : a⁻¹ * W * (r * t * r) * a⁻¹ = W * (r * t * r) := by
      rw [← h6.inv_right.eq, mul_assoc W, ← h5, mul_assoc W, mul_inv_cancel_right]
    calc _ = k * (a⁻¹ * q * a * p) * k⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = k * (a⁻¹ * W * (r * t * r) * a⁻¹) * q⁻¹ * a * k⁻¹ := by
        rw [e4]; simp only [mul_assoc, mul_inv_rev, inv_inv]
      _ = _ := by rw [h7, hst]; simp only [mul_assoc, mul_inv_rev, inv_inv]
  · calc _ = k * (a⁻¹ * q * a * p) * k⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [e1]; simp only [mul_assoc, inv_mul_cancel_left]
  · calc _ = k * (p * (a⁻¹ * q * a)) * k⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [e2]; simp only [mul_assoc]
  · calc _ = k * (p * (a⁻¹ * q * a)) * k⁻¹ := by simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := by
        rw [e3, hst]; simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- The computation behind `deform_rot`, in any group. -/
lemma rot_aux {H : Type*} [Group H] {A B C D al bl cl dl X Y a c0 c2 c3 : H} (hc : c2 = c0 * a)
    (hal : al = X * A) (hdl : dl = Y * D) (hXA : Commute X A) (hXC : Commute X C)
    (hXD : Commute X D) (hXa : Commute X a)
    (hcX : Commute cl X) (b1 : A * B * A = B * A * B) (b2 : C * D * C = D * C * D)
    (h1 : C * D * C * a = a⁻¹ * (C * D * C)) (h2 : A * B * A * bl = al * (A * B * A))
    (h3 : C * D * C * dl = cl * (C * D * C)) :
    c2 * cl⁻¹ * c2⁻¹ * c0 * X * (C * (D * C)) * c2⁻¹ *
      (c0 * Y * (B * A) * (B * bl⁻¹) * c3⁻¹) = c2 * (D * C * B * A) * c3⁻¹ := by
  have h1' : C * D * C * a⁻¹ = a * (C * D * C) := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc a, h1, mul_inv_cancel_left]
  have h2' : A * B * A * bl⁻¹ = al⁻¹ * (A * B * A) := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc al⁻¹, h2, inv_mul_cancel_left]
  have h3' : cl⁻¹ * (C * D * C) = C * D * C * dl⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h3, mul_inv_cancel_right]
  have hXE : Commute X (C * D * C) := (hXC.mul_right hXD).mul_right hXC
  calc _ = c2 * cl⁻¹ * (c2⁻¹ * c0) * X * (C * D * C) * (c2⁻¹ * c0) * Y * (B * A * B) * bl⁻¹ *
        c3⁻¹ := by simp only [mul_assoc]
    _ = c2 * cl⁻¹ * a⁻¹ * X * (C * D * C * a⁻¹) * Y * (A * B * A * bl⁻¹) * c3⁻¹ := by
      rw [hc, ← b1]; simp only [mul_assoc, mul_inv_rev, inv_mul_cancel, mul_one]
    _ = c2 * cl⁻¹ * (a⁻¹ * X * a) * (C * D * C) * Y * al⁻¹ * (A * B * A) * c3⁻¹ := by
      rw [h1', h2']; simp only [mul_assoc]
    _ = c2 * (cl⁻¹ * X) * (C * D * C) * Y * al⁻¹ * (A * B * A) * c3⁻¹ := by
      rw [mul_assoc a⁻¹, hXa.eq, inv_mul_cancel_left]; simp only [mul_assoc]
    _ = c2 * X * (cl⁻¹ * (C * D * C)) * Y * al⁻¹ * (A * B * A) * c3⁻¹ := by
      rw [hcX.inv_left.eq]; simp only [mul_assoc]
    _ = c2 * (X * (C * D * C)) * D⁻¹ * (Y⁻¹ * Y) * A⁻¹ * X⁻¹ * (A * B * A) * c3⁻¹ := by
      rw [h3', hal, hdl]; simp only [mul_assoc, mul_inv_rev]
    _ = c2 * (C * D * C) * (X * (D⁻¹ * A⁻¹)) * X⁻¹ * (A * B * A) * c3⁻¹ := by
      rw [hXE.eq, inv_mul_cancel, mul_one]; simp only [mul_assoc]
    _ = c2 * (D * C * D) * D⁻¹ * A⁻¹ * (A * B * A) * c3⁻¹ := by
      rw [(hXD.inv_right.mul_right hXA.inv_right).eq, b2]
      simp only [mul_assoc, mul_inv_cancel_left]
    _ = _ := by simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]

/-- The computation behind `deform_rot'`, in any group. -/
lemma rot_aux' {H : Type*} [Group H] {A B C D al dl X Y c0 c2 c3 : H}
    (hal : al = X * A) (hdl : dl = Y * D) (hXD : Commute X D) (hYA : Commute Y A)
    (hYB : Commute Y B) (hYD : Commute Y D) (hXY : Commute X Y) :
    c3 * Y * (A * B) * (A * al⁻¹) * c0⁻¹ * (c0 * dl⁻¹ * X * (D * (C * D)) * c2⁻¹) =
      c3 * (A * B * C * D) * c2⁻¹ := by
  have hYE : Commute Y (A * B * A) := (hYA.mul_right hYB).mul_right hYA
  calc _ = c3 * (Y * (A * B * A)) * al⁻¹ * dl⁻¹ * X * (D * C * D) * c2⁻¹ := by
        simp only [mul_assoc, inv_mul_cancel_left]
    _ = c3 * (A * B * A) * (Y * A⁻¹) * X⁻¹ * (D⁻¹ * Y⁻¹) * X * (D * C * D) * c2⁻¹ := by
      rw [hYE.eq, hal, hdl]; simp only [mul_assoc, mul_inv_rev]
    _ = c3 * (A * B) * Y * (X⁻¹ * (Y⁻¹ * D⁻¹)) * X * (D * C * D) * c2⁻¹ := by
      rw [hYA.inv_right.eq, hYD.inv_inv.eq]; simp only [mul_assoc, mul_inv_cancel_left]
    _ = c3 * (A * B) * D⁻¹ * (D * C * D) * c2⁻¹ := by
      rw [(hXY.inv_inv.mul_right hXD.inv_inv).eq]
      simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
    _ = _ := by simp only [mul_assoc, inv_mul_cancel_left]

/-- The product of four consecutive images, in decreasing order. -/
lemma deform_rot (hs : IsSphereBraid s) (hm : l = 2 * m + 1)
    (hf : f ∈ (commutator π).topologicalClosure) (h1 : RelI hb f) (h2 : RelII hb m f)
    (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2)) (i : ZMod 5) :
    deform s l c (i + 3) * deform s l c (i + 2) * deform s l c (i + 1) * deform s l c i =
      c (i + 2) * (s (i + 3) * s (i + 2) * s (i + 1) * s i) * (c (i + 3))⁻¹ := by
  have e1 := (deform_mul hs hm hf h1 h2 hc i).1
  have e2 := (deform_mul hs hm hf h1 h2 hc (i + 2)).2.1
  have h3 : s (i + 2) * s (i + 2 + 1) * s (i + 2) * adj hb s f (i + 2) =
    (adj hb s f (i + 2))⁻¹ * (s (i + 2) * s (i + 2 + 1) * s (i + 2)) :=
    braid_mul_subst h1 (hs.braid (i + 2))
  rw [idx21, idx23] at e2
  rw [idx21] at h3
  have b1 := hs.braid i
  have b2 := hs.braid (i + 2)
  have hAC := hs.comm i
  have hBD := hs.comm (i + 1)
  have hDA := hs.comm (i + 3)
  rw [idx21] at b2
  rw [idx12] at hBD
  rw [idx32] at hDA
  have pA := (zhatPow_two_mul_add_one hm (s i)).2
  have pD := (zhatPow_two_mul_add_one hm (s (i + 3))).2
  have X1 (g : G) (h : Commute (s i) g) : Commute (zhatPow (s i ^ 2) m) g :=
    (commute_zhatPow (h.pow_left 2).symm m).symm
  have Y1 (g : G) (h : Commute (s (i + 3)) g) : Commute (zhatPow (s (i + 3) ^ 2) m) g :=
    (commute_zhatPow (h.pow_left 2).symm m).symm
  rw [mul_assoc, e1, e2]
  refine rot_aux (hc i) pA pD (X1 _ (Commute.refl _)) (X1 _ hAC) (X1 _ hDA.symm)
    (X1 _ (adj_comm hs i)) (X1 _ (commute_zhatPow hAC l)).symm b1 b2 h3 ?_ ?_
  · rw [← mul_inv_eq_iff_eq_mul, ← conj_zhatPow, mul_inv_eq_iff_eq_mul.2 (braid_semiconj b1).2]
  · rw [← mul_inv_eq_iff_eq_mul, ← conj_zhatPow, mul_inv_eq_iff_eq_mul.2 (braid_semiconj b2).2]

/-- The product of four consecutive images, in increasing order. -/
lemma deform_rot' (hs : IsSphereBraid s) (hm : l = 2 * m + 1)
    (hf : f ∈ (commutator π).topologicalClosure) (h1 : RelI hb f) (h2 : RelII hb m f)
    (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2)) (i : ZMod 5) :
    deform s l c i * deform s l c (i + 1) * deform s l c (i + 2) * deform s l c (i + 3) =
      c (i + 3) * (s i * s (i + 1) * s (i + 2) * s (i + 3)) * (c (i + 2))⁻¹ := by
  have e1 := (deform_mul hs hm hf h1 h2 hc i).2.2.1
  have e2 := (deform_mul hs hm hf h1 h2 hc (i + 2)).2.2.2
  rw [idx21, idx23] at e2
  have hBD := hs.comm (i + 1)
  have hDA := hs.comm (i + 3)
  rw [idx12] at hBD
  rw [idx32] at hDA
  have pA := (zhatPow_two_mul_add_one hm (s i)).2
  have pD := (zhatPow_two_mul_add_one hm (s (i + 3))).2
  have X1 (g : G) (h : Commute (s i) g) : Commute (zhatPow (s i ^ 2) m) g :=
    (commute_zhatPow (h.pow_left 2).symm m).symm
  have Y1 (g : G) (h : Commute (s (i + 3)) g) : Commute (zhatPow (s (i + 3) ^ 2) m) g :=
    (commute_zhatPow (h.pow_left 2).symm m).symm
  rw [mul_assoc (deform s l c i * _), e1, e2]
  exact rot_aux' pA pD (X1 _ hDA.symm) (Y1 _ hDA) (Y1 _ hBD.symm) (Y1 _ (Commute.refl _))
    (X1 _ (commute_zhatPow (hDA.symm.pow_right 2) m))

/-- **The five deformed elements satisfy the same relations.** Let `(λ, f)` satisfy (I), (II) and
(III), with `f` in the closed derived subgroup, let `c` be the partial products of the pentagon.
Then the elements `c_i s_i^λ c_i⁻¹` satisfy the relations of the half twists. -/
theorem isSphereBraid_deform (hs : IsSphereBraid s) (hm : l = 2 * m + 1)
    (hf : f ∈ (commutator π).topologicalClosure) (h1 : RelI hb f) (h2 : RelII hb m f)
    (hc : ∀ i, c (i + 2) = c i * adj hb s f (i + 2)) : IsSphereBraid (deform s l c) := by
  have hr := deform_rot hs hm hf h1 h2 hc
  simp only [hs.rot'] at hr
  -- the partial products and the rotation
  have hcr (i : ZMod 5) : c (i + 2) * (s 3 * s 2 * s 1 * s 0) * (c (i + 3))⁻¹ =
      c (i + 3) * (s 3 * s 2 * s 1 * s 0) * (c (i + 4))⁻¹ := by
    have h3 (j : ZMod 5) : s 3 * s 2 * s 1 * s 0 * adj hb s f (j + 1) =
        adj hb s f j * (s 3 * s 2 * s 1 * s 0) := by
      rw [← mul_inv_eq_iff_eq_mul, adj, ← subst_conj,
        mul_inv_eq_iff_eq_mul.2 ((hs.rot_semiconj j).pow_right 2),
        mul_inv_eq_iff_eq_mul.2 ((hs.rot_semiconj (j + 1)).pow_right 2)]
      rfl
    have k1 := c_add_three hc i
    have k2 := hc i
    have k3 := c_add_three hc (i + 1)
    have k4 := hc (i + 1)
    have r1 := h3 i
    have r2 := h3 (i + 2)
    rw [idx13] at k3
    rw [idx12] at k4
    rw [idx21] at r2
    have k5 : c (i + 3) * adj hb s f i = c i := by rw [k1, inv_mul_cancel_right]
    have k6 : c (i + 4) * adj hb s f (i + 1) * adj hb s f (i + 3) = c (i + 3) := by
      rw [k3, inv_mul_cancel_right, k4]
    rw [mul_inv_eq_iff_eq_mul]
    calc c (i + 2) * (s 3 * s 2 * s 1 * s 0) =
          c (i + 3) * adj hb s f i * (adj hb s f (i + 2) * (s 3 * s 2 * s 1 * s 0)) := by
            rw [k5, k2, mul_assoc]
      _ = c (i + 3) * (adj hb s f i * (s 3 * s 2 * s 1 * s 0)) * adj hb s f (i + 3) := by
            rw [← r2]; simp only [mul_assoc]
      _ = c (i + 3) * (s 3 * s 2 * s 1 * s 0) * (c (i + 4))⁻¹ *
            (c (i + 4) * adj hb s f (i + 1) * adj hb s f (i + 3)) := by
            rw [← r1]; simp only [mul_assoc, inv_mul_cancel_left]
      _ = _ := by rw [k6]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · have h3 := adj_comm (hb := hb) (f := f) hs i
    have h4 : Commute (zhatPow (s i) l) (adj hb s f (i + 2) * zhatPow (s (i + 2)) l *
        (adj hb s f (i + 2))⁻¹) :=
      ((commute_zhatPow h3.symm l).symm.mul_right
        (commute_zhatPow (commute_zhatPow (hs.comm i) l).symm l).symm).mul_right
          (commute_zhatPow h3.symm l).symm.inv_right
    have h5 : deform s l c (i + 2) = c i * (adj hb s f (i + 2) * zhatPow (s (i + 2)) l *
        (adj hb s f (i + 2))⁻¹) * (c i)⁻¹ := by
      rw [deform, hc]; simp only [mul_assoc, mul_inv_rev]
    rw [h5]
    exact (Commute.conj_iff (c i)).2 h4
  · obtain ⟨h3, h4⟩ := local_braid hs hm hf h1 h2 i
    have h5 := h3.trans h4.symm
    have h6 := congr_arg (fun g => c i * g * (c i)⁻¹) h5
    simp only [deform, conj_succ hs hc]
    simpa only [mul_assoc, inv_mul_cancel_left] using h6
  · have h3 := hr (i + 1)
    rw [idx13, idx12, idx11] at h3
    rw [hr i, h3, hcr i]
  · have h3 := deform_rot' hs hm hf h1 h2 hc 0
    have h4 := hr 0
    simp only [zero_add] at h3 h4
    rw [h4, h3]
    calc _ = c 2 * (s 3 * s 2 * s 1 * s 0 * (s 0 * s 1 * s 2 * s 3)) * (c 2)⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = 1 := by rw [hs.sphere, mul_one, mul_inv_cancel]
  · have h4 := hr 0
    have q0 := hcr 0
    have q1 := hcr 1
    have q2 := hcr 2
    have q3 := hcr 3
    simp only [zero_add] at h4 q0
    rw [show (1 : ZMod 5) + 2 = 3 from rfl, show (1 : ZMod 5) + 3 = 4 from rfl,
      show (1 : ZMod 5) + 4 = 0 from rfl] at q1
    rw [show (2 : ZMod 5) + 2 = 4 from rfl, show (2 : ZMod 5) + 3 = 0 from rfl,
      show (2 : ZMod 5) + 4 = 1 from rfl] at q2
    rw [show (3 : ZMod 5) + 2 = 0 from rfl, show (3 : ZMod 5) + 3 = 1 from rfl,
      show (3 : ZMod 5) + 4 = 2 from rfl] at q3
    rw [h4]
    have h5 := hs.pow_five
    generalize s 3 * s 2 * s 1 * s 0 = r at *
    calc (c 2 * r * (c 3)⁻¹) ^ 5 = c 2 * r * (c 3)⁻¹ * (c 3 * r * (c 4)⁻¹) *
          (c 4 * r * (c 0)⁻¹) * (c 0 * r * (c 1)⁻¹) * (c 1 * r * (c 2)⁻¹) := by
          rw [← q3, ← q2, ← q1, ← q0]; simp only [pow_succ, pow_zero, one_mul]
      _ = c 2 * r ^ 5 * (c 2)⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left]
      _ = 1 := by rw [h5, mul_one, mul_inv_cancel]

end Deform

end LeanPool.GrothendieckTeichmullerGroup
