/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.RegularTilings.Symmetries
public import LeanPool.RegularTilings.Trichotomy
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.RegularTilings

public theorem problem_exists_tiling.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (cs : CoxeterSystem (schlafliMatrix hp hq) W),
      (IsSpherical p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) Sphere.S2,
        IsChamberAction (S.act cs) S.chamber S.interior ∧ ∀ i, S.act cs (cs.simple i) = S.r i) ∧
      (IsEuclidean p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) ℂ,
        IsChamberAction (S.act cs) S.chamber S.interior ∧ ∀ i, S.act cs (cs.simple i) = S.r i) ∧
      (IsHyperbolic p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane,
        IsChamberAction (S.act cs) S.chamber S.interior ∧
          ∀ i, S.act cs (cs.simple i) = S.r i) :=
  exists_tiling

public theorem problem_exists_cellular_tiling.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (cs : CoxeterSystem (schlafliMatrix hp hq) W),
      (IsSpherical p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) Sphere.S2,
        IsChamberAction (S.act cs) S.chamber S.interior ∧ IsCellular cs S ∧
          isometries cs S = (S.act cs).range) ∧
      (IsEuclidean p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) ℂ,
        IsChamberAction (S.act cs) S.chamber S.interior ∧ IsCellular cs S ∧
          (isometries cs S = (S.act cs).range ↔ ¬(p = 2 ∧ q = 0))) ∧
      (IsHyperbolic p q → ∃ S : MirrorSystem (schlafliMatrix hp hq) UpperHalfPlane,
        IsChamberAction (S.act cs) S.chamber S.interior ∧ IsCellular cs S ∧
          isometries cs S = (S.act cs).range) :=
  exists_cellular_tiling

public theorem problem_exists_isometry_not_act.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (cs : CoxeterSystem (schlafliMatrix hp hq) W), p = 2 → q = 0 →
      ∀ h : coeff p ^ 2 + coeff q ^ 2 = 4,
      ∃ φ ∈ isometries cs (planeMirrors hp hq h), ∀ g, φ ≠ (planeMirrors hp hq h).act cs g :=
  exists_isometry_not_act

public theorem problem_MirrorSystem_IsTame_isChamberAction.{u, v, w} :
    ∀ {B : Type u} {W : Type v} {X : Type w} [Finite B] [Group W] [MetricSpace X] [ProperSpace X]
      {M : CoxeterMatrix B} {S : MirrorSystem M X} (_ : S.IsTame) (cs : CoxeterSystem M W),
      IsChamberAction (S.act cs) S.chamber S.interior :=
  MirrorSystem.IsTame.isChamberAction

public theorem problem_MirrorSystem_act_eq_self_iff.{u, v, w} :
    ∀ {B : Type u} {W : Type v} {X : Type w} [Group W] {M : CoxeterMatrix B} [MetricSpace X]
      (S : MirrorSystem M X) (cs : CoxeterSystem M W) {w : W} {x : X}, x ∈ S.chamber →
      (S.act cs w x = x ↔ w ∈ cs.parabolic {i | S.f i x = 0}) :=
  MirrorSystem.act_eq_self_iff

public theorem problem_MirrorSystem_IsTame_stabiliser_cases.{u, v} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (cs : CoxeterSystem (schlafliMatrix hp hq) W) {X : Type v} [MetricSpace X]
      {S : MirrorSystem (schlafliMatrix hp hq) X} (_ : S.IsTame) [ProperSpace X] (x : X),
      ∃ (w : W) (J : Set (Fin 3)), (∀ g, S.act cs g x = x ↔ w⁻¹ * g * w ∈ cs.parabolic J) ∧
        (J = ∅ ∨ (∃ i, J = {i}) ∨ (J = {0, 1} ∧ p ≠ 0) ∨ (J = {1, 2} ∧ q ≠ 0) ∨ J = {0, 2}) :=
  MirrorSystem.IsTame.stabiliser_cases

public theorem problem_MirrorSystem_IsTame_free_iff.{u, v} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (cs : CoxeterSystem (schlafliMatrix hp hq) W) {X : Type v} [MetricSpace X]
      {S : MirrorSystem (schlafliMatrix hp hq) X} (_ : S.IsTame) [ProperSpace X] (P : Subgroup W),
      (∀ g ∈ P, ∀ x, S.act cs g x = x → g = 1) ↔
        (∀ i, ∀ w : W, w⁻¹ * cs.simple i * w ∉ P) ∧
          ∀ i j, i ≠ j → schlafliMatrix hp hq i j ≠ 0 → ∀ w : W, ∀ h ∈ cs.parabolic {i, j},
            w⁻¹ * h * w ∈ P → h = 1 :=
  MirrorSystem.IsTame.free_iff

public theorem problem_isSpherical_of_normals :
    ∀ {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1) (n : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ i j, inner ℝ (n i) (n j) = -Real.cos (Real.pi / schlafliMatrix hp hq i j)) →
      (∀ x : Sphere.S2, ∃ i, Sphere.form (n i) x ≠ 0) → IsSpherical p q :=
  isSpherical_of_normals

public theorem problem_isEuclidean_of_normals :
    ∀ {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1) (u v : Fin 3 → ℝ),
      (∀ i j, u i * u j + v i * v j = -Real.cos (Real.pi / schlafliMatrix hp hq i j)) →
      IsEuclidean p q :=
  isEuclidean_of_normals

public theorem problem_finite_iff.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (_ : CoxeterSystem (schlafliMatrix hp hq) W),
      Finite W ↔ IsSpherical p q :=
  finite_iff

public theorem problem_natCard_mul_eq.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (_ : CoxeterSystem (schlafliMatrix hp hq) W), IsSpherical p q →
      (Nat.card W : ℤ) * (2 * (p + q) - p * q) = 8 * p * q :=
  natCard_mul_eq

public theorem problem_infinite_and_isSolvable_iff.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (_ : CoxeterSystem (schlafliMatrix hp hq) W),
      Infinite W ∧ Group.IsSolvable W ↔ IsEuclidean p q :=
  infinite_and_isSolvable_iff

public theorem problem_exists_freeGroup_two_iff.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (_ : CoxeterSystem (schlafliMatrix hp hq) W),
      (∃ f : FreeGroup (Fin 2) →* W, Function.Injective f) ↔ IsHyperbolic p q :=
  exists_freeGroup_two_iff

public theorem problem_isSpherical_iff :
    ∀ {p q : ℕ}, p ≠ 1 → q ≠ 1 → (IsSpherical p q ↔
      (p = 2 ∧ q ≠ 0) ∨ (q = 2 ∧ p ≠ 0) ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨
        (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3)) :=
  isSpherical_iff

public theorem problem_isEuclidean_iff :
    ∀ {p q : ℕ}, IsEuclidean p q ↔
      (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2) ∨ (p = 4 ∧ q = 4) ∨ (p = 3 ∧ q = 6) ∨ (p = 6 ∧ q = 3) :=
  isEuclidean_iff

public theorem problem_evenHom_injective_and_range.{u} :
    ∀ {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {W : Type u} [Group W]
      (cs : CoxeterSystem (schlafliMatrix hp hq) W),
      Function.Injective (evenHom cs) ∧ (evenHom cs).range = (sign cs).ker :=
  evenHom_injective_and_range
