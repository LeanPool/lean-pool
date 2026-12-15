/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Defs

/-!
# Splitting characters along the Chinese remainder theorem

For coprime `p, r` the additive character `e_{pr}` splits as `e_{pr}(z) = e_p(α z) e_r(β z)`
with units `α, β`, and words modulo `pr` correspond to pairs of words modulo `p` and `r`.
Consequently the normalized Fourier coefficient of a product `G(x mod p) D(x mod r)` factors
as a product of a Fourier coefficient modulo `p` and one modulo `r`; this is the form in which
the inner sum of `fourierForm` is evaluated.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix

variable {n p r : ℕ}

/-! ### The character splitting -/

section split

variable [NeZero p] [NeZero r] [NeZero (p * r)]

/-- **CRT splitting of the standard character.** -/
theorem eM_split (hpr : Nat.Coprime p r) :
    ∃ α : ZMod p, ∃ β : ZMod r, IsUnit α ∧ IsUnit β ∧ ∀ z : ZMod (p * r),
      eM (p * r) z = eM p (α * (z.cast : ZMod p)) * eM r (β * (z.cast : ZMod r)) := by
  have hg : ((Nat.gcd p r : ℕ) : ℤ) = p * Nat.gcdA p r + r * Nat.gcdB p r :=
    Nat.gcd_eq_gcd_ab p r
  rw [hpr.gcd_eq_one, Nat.cast_one] at hg
  set A := Nat.gcdA p r
  set B := Nat.gcdB p r
  refine ⟨(B : ZMod p), (A : ZMod r), ?_, ?_, fun z => ?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨(r : ZMod p), ?_⟩
    have h := congrArg (Int.cast : ℤ → ZMod p) hg
    push_cast at h
    rw [ZMod.natCast_self, zero_mul, zero_add] at h
    rw [mul_comm]; exact h.symm
  · refine isUnit_iff_exists_inv.mpr ⟨(p : ZMod r), ?_⟩
    have h := congrArg (Int.cast : ℤ → ZMod r) hg
    push_cast at h
    rw [ZMod.natCast_self, zero_mul, add_zero] at h
    rw [mul_comm]; exact h.symm
  · obtain ⟨j, rfl⟩ : ∃ j : ℤ, ((j : ZMod (p * r))) = z := ⟨_, ZMod.intCast_zmod_cast z⟩
    rw [ZMod.cast_intCast (dvd_mul_right p r), ZMod.cast_intCast (dvd_mul_left r p)]
    have e1 : (B : ZMod p) * (j : ZMod p) = ((B * j : ℤ) : ZMod p) := by push_cast; ring
    have e2 : (A : ZMod r) * (j : ZMod r) = ((A * j : ℤ) : ZMod r) := by push_cast; ring
    rw [e1, e2]
    simp only [eM, ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    have hg' : (1 : ℂ) = p * A + r * B := by exact_mod_cast hg
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
    push_cast
    field_simp
    linear_combination (j : ℂ) * hg'

end split

/-! ### Words modulo `pr` -/

theorem chineseRemainder_apply (hpr : Nat.Coprime p r) (x : ZMod (p * r)) :
    ZMod.chineseRemainder hpr x = ((x.cast : ZMod p), (x.cast : ZMod r)) := by
  refine Prod.ext ?_ ?_
  · simp [ZMod.chineseRemainder, Prod.fst_zmod_cast]
  · simp [ZMod.chineseRemainder, Prod.snd_zmod_cast]

/-- The coordinatewise CRT isomorphism on words. -/
noncomputable def crtW (hpr : Nat.Coprime p r) :
    (Fin n → ZMod (p * r)) ≃ (Fin n → ZMod p) × (Fin n → ZMod r) where
  toFun x := (fun i => (x i).cast, fun i => (x i).cast)
  invFun uv i := (ZMod.chineseRemainder hpr).symm (uv.1 i, uv.2 i)
  left_inv x := by
    funext i
    simp only
    rw [← chineseRemainder_apply hpr, RingEquiv.symm_apply_apply]
  right_inv uv := by
    have h := fun i => (ZMod.chineseRemainder hpr).apply_symm_apply (uv.1 i, uv.2 i)
    simp only [chineseRemainder_apply] at h
    exact Prod.ext (funext fun i => congrArg Prod.fst (h i))
      (funext fun i => congrArg Prod.snd (h i))

theorem crtW_apply (hpr : Nat.Coprime p r) (x : Fin n → ZMod (p * r)) :
    crtW hpr x = (fun i => (x i).cast, fun i => (x i).cast) := rfl

/-! ### Reduction of dot products and matrix actions -/

theorem cast_dotProduct {m k : ℕ} (h : m ∣ k) (u v : Fin n → ZMod k) :
    ((u ⬝ᵥ v : ZMod k).cast : ZMod m) = (fun i => (u i).cast) ⬝ᵥ (fun i => (v i).cast) := by
  have := RingHom.map_dotProduct (ZMod.castHom h (ZMod m)) u v
  simpa only [ZMod.castHom_apply, Function.comp_def] using this

theorem cast_mulVec {m k : ℕ} (h : m ∣ k) (A : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ZMod k) :
    (fun i => ((A.map (Int.cast : ℤ → ZMod k) *ᵥ x) i).cast) =
      (A.map (Int.cast : ℤ → ZMod m) *ᵥ fun i => ((x i).cast : ZMod m)) := by
  funext i
  have := RingHom.map_mulVec (ZMod.castHom h (ZMod m)) (A.map (Int.cast : ℤ → ZMod k)) x i
  simp only [ZMod.castHom_apply, Function.comp_def] at this
  rw [this]
  congr 1
  ext a b
  simp only [Matrix.map_apply, ZMod.castHom_apply, ZMod.cast_intCast h]

theorem cast_dotProduct_mulVec {m k : ℕ} (h : m ∣ k) (A : Matrix (Fin n) (Fin n) ℤ)
    (y x : Fin n → ZMod k) :
    ((y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod k) *ᵥ x) : ZMod k).cast : ZMod m) =
      (fun i => ((y i).cast : ZMod m)) ⬝ᵥ
        (A.map (Int.cast : ℤ → ZMod m) *ᵥ fun i => ((x i).cast : ZMod m)) := by
  rw [cast_dotProduct h, cast_mulVec h]

theorem dotProduct_mulVec_symm {R : Type*} [CommSemiring R] {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j, M i j = M j i) (y x : Fin n → R) :
    y ⬝ᵥ (M *ᵥ x) = (M *ᵥ y) ⬝ᵥ x := by
  have hT : Mᵀ = M := by ext i j; exact hM j i
  rw [Matrix.dotProduct_mulVec, ← vecMul_transpose, hT]

theorem intMatrix_mulVec_symm {k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = A j i) (y x : Fin n → ZMod k) :
    y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod k) *ᵥ x) = (A.map (Int.cast : ℤ → ZMod k) *ᵥ y) ⬝ᵥ x :=
  dotProduct_mulVec_symm (fun i j => by simp only [Matrix.map_apply, hA i j]) y x

/-! ### Factorization of Fourier coefficients -/

section factor

variable [NeZero p] [NeZero r] [NeZero (p * r)]

omit [NeZero (p * r)] [NeZero p] [NeZero r] in
theorem natCast_mul_pow_inv :
    (((p * r : ℕ) : ℂ) ^ n)⁻¹ = ((p : ℂ) ^ n)⁻¹ * ((r : ℂ) ^ n)⁻¹ := by
  rw [Nat.cast_mul, mul_pow, mul_inv]

/-- **The Fourier coefficient of a CRT product factors.** -/
theorem fhat_split (hpr : Nat.Coprime p r) {α : ZMod p} {β : ZMod r}
    (hα : ∀ z : ZMod (p * r),
      eM (p * r) z = eM p (α * (z.cast : ZMod p)) * eM r (β * (z.cast : ZMod r)))
    (G : (Fin n → ZMod p) → ℝ) (D : (Fin n → ZMod r) → ℝ) (w : Fin n → ZMod (p * r)) :
    fhat (p * r) (fun x => G (fun i => (x i).cast) * D (fun i => (x i).cast)) w =
      fhat p G (α • fun i => (w i).cast) * fhat r D (β • fun i => (w i).cast) := by
  unfold fhat
  set wp : Fin n → ZMod p := fun i => (w i).cast
  set wr : Fin n → ZMod r := fun i => (w i).cast
  have hsum : ∑ x : Fin n → ZMod (p * r),
      ((G (fun i => (x i).cast) * D (fun i => (x i).cast) : ℝ) : ℂ) * eM (p * r) (w ⬝ᵥ x) =
      ∑ uv : (Fin n → ZMod p) × (Fin n → ZMod r),
        ((G uv.1 : ℂ) * eM p ((α • wp) ⬝ᵥ uv.1)) * ((D uv.2 : ℂ) * eM r ((β • wr) ⬝ᵥ uv.2)) := by
    refine Fintype.sum_equiv (crtW hpr) _ _ (fun x => ?_)
    rw [crtW_apply, hα, cast_dotProduct (dvd_mul_right p r), cast_dotProduct (dvd_mul_left r p),
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [hsum, Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, natCast_mul_pow_inv]
  ring

/-- **The inner sum of `fourierForm` at a CRT product gate.** -/
theorem inner_split (hpr : Nat.Coprime p r) {α : ZMod p} {β : ZMod r}
    (hα : ∀ z : ZMod (p * r),
      eM (p * r) z = eM p (α * (z.cast : ZMod p)) * eM r (β * (z.cast : ZMod r)))
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, A i j = A j i)
    (G : (Fin n → ZMod p) → ℝ) (D : (Fin n → ZMod r) → ℝ) (y : Fin n → ZMod (p * r)) :
    (((p * r : ℕ) : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod (p * r),
        ((G (fun i => (x i).cast) * D (fun i => (x i).cast) : ℝ) : ℂ) *
          eM (p * r) (y ⬝ᵥ (A.map (Int.cast : ℤ → ZMod (p * r)) *ᵥ x)) =
      fhat p G (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ fun i => (y i).cast)) *
        fhat r D (β • (A.map (Int.cast : ℤ → ZMod r) *ᵥ fun i => (y i).cast)) := by
  simp_rw [intMatrix_mulVec_symm A hA y]
  have := fhat_split hpr hα G D (A.map (Int.cast : ℤ → ZMod (p * r)) *ᵥ y)
  rw [cast_mulVec (dvd_mul_right p r), cast_mulVec (dvd_mul_left r p)] at this
  rw [← this]
  rfl

end factor

end SharpSingularity
