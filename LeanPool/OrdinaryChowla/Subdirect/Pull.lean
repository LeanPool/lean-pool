/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Projection
public import LeanPool.OrdinaryChowla.Subdirect.RealQuotient

/-! # Coordinates after an automorphism and horizontal obstructions -/

@[expose] public section
noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

theorem refl_bound (e : Basis (Fin m) ℚ L) (hp : 0 ≤ p) :
    ∀ i j, rationalLogHeight (e.repr ((LieEquiv.refl : L ≃ₗ⁅ℚ⁆ L) (e i)) j) ≤ (p + 2) ^ 8 := by
  intro i j
  have h : RationalHeightLE (e.repr (e i) j) 1 := by
    by_cases hij : i = j
    · subst j
      simp [RationalHeightLE]
    · simp [RationalHeightLE, hij]
  exact logHeight_le h (by simpa using Real.one_le_exp_iff.mpr (show 0 ≤ (p + 2) ^ 8 by positivity))

theorem log_sum_prod {x y : Fin k → ℚ} (hp : 0 ≤ p)
    (hk : (k : ℝ) ≤ p) {a : ℕ} (hx : ∀ i, rationalLogHeight (x i) ≤ (p + 2) ^ a)
    (hy : ∀ i, rationalLogHeight (y i) ≤ (p + 2) ^ a) :
    rationalLogHeight (∑ i, x i * y i) ≤ (p + 2) ^ (a + 3) := by
  have h := rationalHeightLE_sum (fun i => x i * y i) (fun i =>
    ((height_floor_exp _ _).mpr (hx i)).mul ((height_floor_exp _ _).mpr (hy i)))
  rw [Fintype.card_fin] at h
  have hc := Nat.floor_le (exp_pos ((p + 2) ^ a)).le
  exact logHeight_le h (rational_sum_cost_le_exp k _ hp (a + 1) 1 (cost_product hp hc hc)
    (by rw [pow_one]; linarith))

theorem log_apply (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) {a : ℕ}
    (f : L →ₗ[ℚ] ℚ) (hf : ∀ i, rationalLogHeight (f (e i)) ≤ (p + 2) ^ a)
    {x : L} (hx : ∀ i, rationalLogHeight (e.repr x i) ≤ (p + 2) ^ a) :
    rationalLogHeight (f x) ≤ (p + 2) ^ (a + 3) := by
  rw [← e.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact log_sum_prod hp hm hx hf

namespace Frame

variable (F : Frame L m) (c : Fin F.k → ℤ) (φ : L ≃ₗ⁅ℚ⁆ L)

/-- Pull back the integral combination of horizontal coordinates along the Lie algebra map. -/
def pullAlong : L →ₗ[ℚ] ℚ :=
  ∑ i, (c i : ℚ) • (((LinearMap.proj i).comp F.horizontal).comp φ.toLieHom.toLinearMap)

theorem pullAlong_apply (x : L) :
    F.pullAlong c φ x = ∑ i, (c i : ℚ) * F.horizontal (φ x) i := by
  simp [pullAlong, LinearMap.sum_apply]

theorem pullAlong_horizontal : Horizontal (F.pullAlong c φ) := by
  intro x y
  simp [F.pullAlong_apply, LieEquiv.map_lie, F.horizontal_bracket]

theorem pullAlong_ne (hc : c ≠ 0) : F.pullAlong c φ ≠ 0 := by
  intro hz
  apply hc
  funext i
  have he := DFunLike.congr_fun hz (φ.symm (F.lift (Pi.single i 1)))
  simpa [F.pullAlong_apply, F.horizontal_lift, Pi.single_apply] using he

theorem pullAlong_real (x : ℝ ⊗[ℚ] L) :
    realForm (F.pullAlong c φ) x =
      ∑ i, (c i : ℝ) * F.realHorizontal (realificationLieHom φ.toLieHom x) i := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [realForm_tmul, F.pullAlong_apply, realificationLieHom_tmul, F.realHorizontal_tmul]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [mul_left_comm])
  | add x y hx hy =>
    simp only [map_add, hx, hy, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The rows of the projection and its conjugate have the same
    uniform log-height. The optional index selects the scalar row. -/
def component (i : Option (Fin F.k)) : L →ₗ[ℚ] ℚ :=
  match i with
  | none => F.scalar
  | some i => (LinearMap.proj i).comp F.horizontal

/-- Pull back a single coordinate form along the Lie algebra map. -/
def probe (i : Option (Fin F.k)) : L →ₗ[ℚ] ℚ :=
  (F.component i).comp φ.toLieHom.toLinearMap

theorem real_probe (i : Option (Fin F.k)) (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ i) x = realForm (F.component i) (realificationLieHom φ.toLieHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t x => rw [realificationLieHom_tmul, realForm_tmul, realForm_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem real_probe_some (i : Fin F.k) (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ (some i)) x = F.realHorizontal (realificationLieHom φ.toLieHom x) i :=
  F.real_probe φ (some i) x

theorem real_probe_none (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ none) x = F.realScalar (realificationLieHom φ.toLieHom x) :=
  F.real_probe φ none x

theorem probe_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p + 2) ^ 8)
    (i : Option (Fin F.k)) (j : Fin m) :
    rationalLogHeight (F.probe φ i (e j)) ≤ (p + 2) ^ 106 := by
  have h (u : Fin m) : rationalLogHeight (F.component i (e u)) ≤ (p + 2) ^ 103 := by
    cases i with
    | none => exact hF.scalar u
    | some a => exact (hF.horizontal u a).trans (pow_le_pow_right₀
        (by linarith) (by decide : 45 ≤ 103))
  exact log_apply hp hm _ h (x := φ (e j)) (fun k =>
    (hφ j k).trans (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 103)))

theorem pullAlong_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p + 2) ^ 8)
    {a : ℕ} (ha : 106 ≤ a) (hc : ∀ i, |(c i : ℝ)| ≤ exp ((p + 2) ^ a))
    (j : Fin m) :
    rationalLogHeight (F.pullAlong c φ (e j)) ≤ (p + 2) ^ (a + 3) := by
  rw [F.pullAlong_apply]
  have hk : (F.k : ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  refine log_sum_prod hp hk (a := a) ?_ (fun i =>
    (F.probe_bound φ hp hm hF hφ (some i) j).trans (pow_le_pow_right₀ (by linarith) ha))
  intro i
  have hi : (c i).natAbs ≤ ⌊exp ((p + 2) ^ a)⌋₊ :=
    Nat.le_floor (by simpa using hc i)
  have ho : 1 ≤ ⌊exp ((p + 2) ^ a)⌋₊ := Nat.le_floor (by
    simpa using Real.one_le_exp_iff.mpr (show 0 ≤ (p + 2) ^ a by positivity))
  apply (height_floor_exp _ _).mp
  simpa only [RationalHeightLE, Rat.num_intCast, Rat.den_intCast] using And.intro hi ho

end Frame

end Chowla.Subdirect
