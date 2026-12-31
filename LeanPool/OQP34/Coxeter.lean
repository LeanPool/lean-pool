/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Family

/-!
# The Coxeter functor `S`

Let `A_x = a_x E_{x,1} + b_x E_{x,2}` be a family on a nonzero Hilbert space `K` with sum `γ`,
where `γ > b_x` for every `x`. On `M = K ⊕ K ⊕ K` (an `ℓ²` direct sum) put

* `ι_x`, `π_x`: the inclusion of and projection onto the `x`-th summand;
* `J_x = √a_x E_{x,1} + √b_x E_{x,2}` (so `J_x² = A_x`) and `Q_x = E_{x,1} + E_{x,2}`;
* `W = Σ ι_x J_x : K → M` and `W* = Σ J_x π_x : M → K`, so `W* W = Σ A_x = γ`;
* `P = Σ ι_x Q_x π_x - W W* / γ`, a projection;
* `D_x = P ι_x π_x P`.

Then `H' = ran P` is nonzero, and the restrictions of `γ D_x` to `H'` form a family with weights
`(γ - b_x, γ - a_x)` and sum `γ`. This is the functor `S` of the written proof, with `H'` realised
as the range of `P` inside the direct sum of three copies of `K` rather than inside
`⊕ ran A_x`.

* `OQP34.FamilyExists.coxeter`, `OQP34.FinFamilyExists.coxeter`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The direct sum `K ⊕ K ⊕ K`. -/
abbrev Sum3 (K : Type*) :=
  PiLp 2 (fun _ : Setting => K)

section DirectSum

/-- The inclusion of the `x`-th summand. -/
def inj (x : Setting) : K →L[ℂ] Sum3 K :=
  LinearMap.mkContinuous
    { toFun := fun u => PiLp.single 2 x u
      map_add' := fun u v => by rw [PiLp.single_add]
      map_smul' := fun c u => by
        ext j
        by_cases h : j = x
        · subst h; simp [PiLp.single_eq_same]
        · simp }
    1 (fun u => by simp [PiLp.norm_single])

/-- The projection onto the `x`-th summand. -/
def prj (x : Setting) : Sum3 K →L[ℂ] K := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Setting => K) x

@[simp] theorem inj_apply (x : Setting) (u : K) : inj x u = PiLp.single 2 x u := rfl

@[simp] theorem prj_apply (x : Setting) (m : Sum3 K) : prj x m = m x := rfl

theorem prj_comp_inj_self (x : Setting) : prj x ∘L inj x = (1 : K →L[ℂ] K) := by
  ext u; simp [PiLp.single_eq_same]

theorem prj_comp_inj_ne {x y : Setting} (h : x ≠ y) : prj x ∘L inj y = (0 : K →L[ℂ] K) := by
  ext u; simp [h]

theorem sum_inj_comp_prj : ∑ x, inj x ∘L prj x = (1 : Sum3 K →L[ℂ] Sum3 K) := by
  ext m j
  simp only [FunLike.coe_sum, Finset.sum_apply, coe_comp, Function.comp_apply,
    inj_apply, prj_apply, one_apply_eq_self, WithLp.ofLp_sum]
  rw [Finset.sum_eq_single j]
  · simp [PiLp.single_eq_same]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

theorem inner_inj_left (x : Setting) (u : K) (m : Sum3 K) : ⟪inj x u, m⟫_ℂ = ⟪u, prj x m⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single x]
  · simp [PiLp.single_eq_same]
  · intro y _ hy; simp [hy]
  · simp

variable [CompleteSpace K]

theorem adjoint_inj (x : Setting) : ContinuousLinearMap.adjoint (inj (K := K) x) = prj x := by
  ext m
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_inj_left]

theorem adjoint_prj (x : Setting) : ContinuousLinearMap.adjoint (prj (K := K) x) = inj x := by
  rw [← adjoint_inj, ContinuousLinearMap.adjoint_adjoint]

end DirectSum

variable [CompleteSpace K]

section Helpers

variable {M N P : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  [NormedAddCommGroup N] [InnerProductSpace ℂ N] [NormedAddCommGroup P] [InnerProductSpace ℂ P]

theorem sum_comp' {ι : Type*} (s : Finset ι) (f : ι → N →L[ℂ] P) (g : M →L[ℂ] N) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, f i ∘L g := by
  ext v; simp

theorem comp_sum' {ι : Type*} (s : Finset ι) (f : N →L[ℂ] P) (g : ι → M →L[ℂ] N) :
    f ∘L (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘L g i := by
  ext v; simp [map_sum]

end Helpers

section Collapse

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]

omit [CompleteSpace K] in
theorem prj_comp_sum_inj (x : Setting) (T : Setting → N →L[ℂ] K) :
    prj x ∘L (∑ y, inj y ∘L T y) = T x := by
  rw [comp_sum', Finset.sum_eq_single x]
  · rw [← comp_assoc, prj_comp_inj_self, one_def, id_comp]
  · intro y _ hy; rw [← comp_assoc, prj_comp_inj_ne (Ne.symm hy), zero_comp]
  · simp

omit [CompleteSpace K] in
theorem sum_comp_prj_comp_inj (x : Setting) (T : Setting → K →L[ℂ] N) :
    (∑ y, T y ∘L prj y) ∘L inj x = T x := by
  rw [sum_comp', Finset.sum_eq_single x]
  · rw [comp_assoc, prj_comp_inj_self, one_def, comp_id]
  · intro y _ hy; rw [comp_assoc, prj_comp_inj_ne hy, comp_zero]
  · simp

omit [CompleteSpace K] in
theorem inj_comp_comp_prj_mul (x : Setting) (g h : K →L[ℂ] K) :
    (inj x ∘L g ∘L prj x) * (inj x ∘L h ∘L prj x) = inj x ∘L (g * h) ∘L prj x := by
  rw [mul_def]
  simp only [comp_assoc]
  rw [← comp_assoc (prj x), prj_comp_inj_self, one_def, id_comp, mul_def]
  rfl

end Collapse

section RingIdentities

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem cubic_expand (Z : R) (u v : ℂ) :
    Z * (Z - u • 1) * (Z - v • 1) = Z * Z * Z - (u + v) • (Z * Z) + (u * v) • Z := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_sub,
    smul_smul, add_smul]
  module

theorem cubic_XY (X Y : R) (u v : ℂ) :
    (X * Y) * ((X * Y) * ((X * Y) - u • 1) * ((X * Y) - v • 1)) =
      X * ((Y * X) * ((Y * X) - u • 1) * ((Y * X) - v • 1)) * Y := by
  rw [cubic_expand, cubic_expand]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

end RingIdentities

section SelfAdjointCubic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For self-adjoint `D` and real `u`, `v`: if `D² (D - u)(D - v) = 0` then
`D (D - u)(D - v) = 0`. -/
theorem cubic_of_sq_cubic {D : H →L[ℂ] H} (hDsa : IsSelfAdjoint D) (u v : ℝ)
    (hD2 : D * (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) = 0) :
    D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1) = 0 := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  have h2 : IsSelfAdjoint (D * D) := by simpa [pow_two] using hDsa.pow 2
  have h3 : IsSelfAdjoint (D * D * D) := by simpa [pow_succ, mul_assoc] using hDsa.pow 3
  have hTsa : IsSelfAdjoint (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) := by
    rw [cubic_expand]
    exact (h3.sub (((hr _).add (hr _)).smul h2)).add (((hr _).mul (hr _)).smul hDsa)
  have h1 : Commute D (D * D) := (Commute.refl D).mul_right (Commute.refl D)
  have hcomm : Commute D (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) := by
    rw [cubic_expand]
    exact ((h1.mul_right (Commute.refl D)).sub_right (h1.smul_right _)).add_right
      ((Commute.refl D).smul_right _)
  have hTT : (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) *
      (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) = 0 := by
    calc (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) *
          (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1))
        = ((D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) * D) *
            ((D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) := by simp only [mul_assoc]
      _ = (D * (D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1))) *
            ((D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)) := by rw [← hcomm.eq]
      _ = 0 := by rw [hD2, zero_mul]
  have hnorm : ‖D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)‖ *
      ‖D * (D - (u : ℂ) • 1) * (D - (v : ℂ) • 1)‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, hTsa.star_eq, hTT, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)

omit [CompleteSpace H] in
/-- If `T` is the restriction of `G` to `S`, then `T (T - c)(T - d)` is the restriction of
`G (G - c)(G - d)`. -/
theorem restrict_cubic_apply (S : Submodule ℂ H) {T : S →L[ℂ] S} {G : H →L[ℂ] H}
    (hT : ∀ w, (T w : H) = G w) (c d : ℂ) (w : S) :
    ((T * (T - c • 1) * (T - d • 1)) w : H) = (G * (G - c • 1) * (G - d • 1)) w := by
  simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, Submodule.coe_sub,
    Submodule.coe_smul, hT, map_sub, map_smul]

end SelfAdjointCubic

/-! ### The construction -/

section Construction

variable (E : Setting → Outcome → K →L[ℂ] K) (a b : Setting → ℝ) (γ : ℝ)

/-- `J_x = √a_x E_{x,1} + √b_x E_{x,2}`. -/
def sqOp (x : Setting) : K →L[ℂ] K :=
  ((Real.sqrt (a x) : ℝ) : ℂ) • E x 1 + ((Real.sqrt (b x) : ℝ) : ℂ) • E x 2

/-- `Q_x = E_{x,1} + E_{x,2}`. -/
def suppOp (x : Setting) : K →L[ℂ] K := ((1 : ℝ) : ℂ) • E x 1 + ((1 : ℝ) : ℂ) • E x 2

/-- `W = Σ ι_x J_x`. -/
def Wop : K →L[ℂ] Sum3 K := ∑ x, inj x ∘L sqOp E a b x

/-- `W* = Σ J_x π_x`. -/
def Wd : Sum3 K →L[ℂ] K := ∑ x, sqOp E a b x ∘L prj x

/-- `Q = Σ ι_x Q_x π_x`. -/
def Qm : Sum3 K →L[ℂ] Sum3 K := ∑ x, inj x ∘L suppOp E x ∘L prj x

/-- `P = Q - W W* / γ`. -/
def Pop : Sum3 K →L[ℂ] Sum3 K := Qm E - ((γ⁻¹ : ℝ) : ℂ) • (Wop E a b ∘L Wd E a b)

/-- `Π_x = ι_x π_x`. -/
def Piop (x : Setting) : Sum3 K →L[ℂ] Sum3 K := inj x ∘L prj x

/-- `D_x = P Π_x P`. -/
def Dop (x : Setting) : Sum3 K →L[ℂ] Sum3 K := Pop E a b γ * Piop x * Pop E a b γ

/-- `f_x = (1 - a_x/γ) E_{x,1} + (1 - b_x/γ) E_{x,2}`, the compression of `P` to summand `x`. -/
def fOp (x : Setting) : K →L[ℂ] K :=
  ((1 - a x / γ : ℝ) : ℂ) • E x 1 + ((1 - b x / γ : ℝ) : ℂ) • E x 2

variable {E a b γ}

section Algebra

variable (h : IsFamily E a b γ)
include h

theorem sqOp_mul_sqOp (x : Setting) : sqOp E a b x * sqOp E a b x = famOp E a b x := by
  rw [sqOp, comb_mul_comb h.pvm, famOp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (h.pos x).le, Real.mul_self_sqrt (by linarith [h.pos x, h.lt x])]

theorem suppOp_mul_sqOp (x : Setting) : suppOp E x * sqOp E a b x = sqOp E a b x := by
  rw [suppOp, sqOp, comb_mul_comb h.pvm, Complex.ofReal_one, one_mul, one_mul]

theorem sqOp_mul_suppOp (x : Setting) : sqOp E a b x * suppOp E x = sqOp E a b x := by
  rw [suppOp, sqOp, comb_mul_comb h.pvm, Complex.ofReal_one, mul_one, mul_one]

theorem suppOp_mul_suppOp (x : Setting) : suppOp E x * suppOp E x = suppOp E x := by
  rw [suppOp, comb_mul_comb h.pvm, Complex.ofReal_one, mul_one]

theorem Wd_comp_Wop : Wd E a b ∘L Wop E a b = (γ : ℂ) • (1 : K →L[ℂ] K) := by
  rw [Wd, sum_comp', ← h.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [comp_assoc, Wop, prj_comp_sum_inj, ← mul_def, sqOp_mul_sqOp h]

theorem Qm_comp_Wop : Qm E ∘L Wop E a b = Wop E a b := by
  rw [Qm, sum_comp', Wop]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [comp_assoc, comp_assoc, prj_comp_sum_inj, ← mul_def, suppOp_mul_sqOp h]

theorem Wd_comp_Qm : Wd E a b ∘L Qm E = Wd E a b := by
  rw [Qm, comp_sum', Wd]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← comp_assoc, sum_comp_prj_comp_inj, ← comp_assoc, ← mul_def, sqOp_mul_suppOp h]

theorem Qm_comp_Qm : Qm E ∘L Qm (E := E) = Qm E := by
  conv_lhs => rw [Qm, sum_comp']
  rw [Qm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [comp_assoc, comp_assoc, prj_comp_sum_inj, ← comp_assoc (suppOp E x), ← mul_def,
    suppOp_mul_suppOp h]

theorem Pop_mul_Pop (hγ : γ ≠ 0) : Pop E a b γ * Pop E a b γ = Pop E a b γ := by
  have hQQ : Qm E * Qm E = Qm E := by rw [mul_def, Qm_comp_Qm h]
  have hQW : Qm E * (Wop E a b ∘L Wd E a b) = Wop E a b ∘L Wd E a b := by
    rw [mul_def, ← comp_assoc, Qm_comp_Wop h]
  have hWQ : (Wop E a b ∘L Wd E a b) * Qm E = Wop E a b ∘L Wd E a b := by
    rw [mul_def, comp_assoc, Wd_comp_Qm h]
  have hWW : (Wop E a b ∘L Wd E a b) * (Wop E a b ∘L Wd E a b) =
      (γ : ℂ) • (Wop E a b ∘L Wd E a b) := by
    rw [mul_def, comp_assoc, ← comp_assoc (Wd E a b), Wd_comp_Wop h, smul_comp, one_def,
      id_comp, comp_smul]
  have hγc : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have hc2 : ((γ⁻¹ : ℝ) : ℂ) * (γ : ℂ) = 1 := by
    push_cast; field_simp
  rw [Pop]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hQQ, hQW, hWQ, hWW, smul_smul,
    hc2, one_smul]
  simp only [sub_self, smul_zero, sub_zero]

theorem isSelfAdjoint_sqOp (x : Setting) : IsSelfAdjoint (sqOp E a b x) :=
  isSelfAdjoint_comb h.pvm x _ _

theorem isSelfAdjoint_suppOp (x : Setting) : IsSelfAdjoint (suppOp E x) :=
  isSelfAdjoint_comb h.pvm x _ _

theorem adjoint_Wop : ContinuousLinearMap.adjoint (Wop E a b) = Wd E a b := by
  let adjointAdd : (K →L[ℂ] Sum3 K) →+ (Sum3 K →L[ℂ] K) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := K) (F := Sum3 K)).toLinearEquiv.toAddEquiv
      |>.toAddMonoidHom
  change adjointAdd (Wop E a b) = Wd E a b
  rw [Wop, map_sum adjointAdd, Wd]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ContinuousLinearMap.adjoint (inj x ∘L sqOp E a b x) = _
  rw [adjoint_comp, adjoint_inj, (isSelfAdjoint_sqOp h x).adjoint_eq]

theorem isSelfAdjoint_Qm : IsSelfAdjoint (Qm E) := by
  rw [IsSelfAdjoint, star_eq_adjoint, Qm, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [adjoint_comp, adjoint_comp, adjoint_inj, adjoint_prj, (isSelfAdjoint_suppOp h x).adjoint_eq,
    comp_assoc]

theorem isSelfAdjoint_Pop : IsSelfAdjoint (Pop E a b γ) := by
  have hWW : IsSelfAdjoint (Wop E a b ∘L Wd E a b) := by
    rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_Wop h, ← adjoint_Wop h,
      adjoint_adjoint]
  have hr : IsSelfAdjoint (((γ⁻¹ : ℝ) : ℂ)) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  have hscaled : IsSelfAdjoint (((γ⁻¹ : ℝ) : ℂ) • (Wop E a b ∘L Wd E a b)) := by
    rw [IsSelfAdjoint, star_smul, hr.star_eq, hWW.star_eq]
  rw [Pop, IsSelfAdjoint, star_sub (Qm E) (((γ⁻¹ : ℝ) : ℂ) • (Wop E a b ∘L Wd E a b)),
    (isSelfAdjoint_Qm h).star_eq, hscaled.star_eq]

omit h [CompleteSpace K] in
theorem prj_comp_Qm_comp_inj (x : Setting) : prj x ∘L Qm E ∘L inj x = suppOp E x := by
  have hQ : Qm E ∘L inj x = inj x ∘L suppOp E x := by
    rw [Qm, sum_comp', Finset.sum_eq_single x]
    · rw [comp_assoc, comp_assoc, prj_comp_inj_self, one_def, comp_id]
    · intro y _ hy; rw [comp_assoc, comp_assoc, prj_comp_inj_ne hy, comp_zero, comp_zero]
    · simp
  rw [hQ, ← comp_assoc, prj_comp_inj_self, one_def, id_comp]

theorem compress_Pop (x : Setting) :
    Piop x * Pop E a b γ * Piop x = inj x ∘L fOp E a b γ x ∘L prj x := by
  have hW : prj x ∘L (Wop E a b ∘L Wd E a b) ∘L inj x = sqOp E a b x * sqOp E a b x := by
    change prj x ∘L Wop E a b ∘L (Wd E a b ∘L inj x) = _
    rw [← comp_assoc, Wop, prj_comp_sum_inj, Wd, sum_comp_prj_comp_inj, mul_def]
  have hmid : prj x ∘L Pop E a b γ ∘L inj x = fOp E a b γ x := by
    rw [Pop, sub_comp, comp_sub, smul_comp, comp_smul, prj_comp_Qm_comp_inj, hW,
      sqOp_mul_sqOp h, suppOp, famOp, fOp]
    push_cast
    module
  rw [← hmid]; rfl

omit h [CompleteSpace K] in
theorem Piop_mul_Piop (x : Setting) : Piop (K := K) x * Piop x = Piop x := by
  rw [Piop, mul_def, comp_assoc, ← comp_assoc (prj x), prj_comp_inj_self, one_def, id_comp]

omit h in
theorem isSelfAdjoint_Piop (x : Setting) : IsSelfAdjoint (Piop (K := K) x) := by
  rw [IsSelfAdjoint, star_eq_adjoint, Piop, adjoint_comp, adjoint_inj, adjoint_prj]

omit h [CompleteSpace K] in
theorem sum_Piop : ∑ x, Piop (K := K) x = 1 := sum_inj_comp_prj

theorem isSelfAdjoint_Dop (x : Setting) : IsSelfAdjoint (Dop E a b γ x) := by
  have := (isSelfAdjoint_Piop x).conjugate (Pop E a b γ)
  rwa [(isSelfAdjoint_Pop h).star_eq] at this

/-- The two eigenvalue ratios `u = 1 - a_x/γ` and `v = 1 - b_x/γ`. -/
theorem Dop_cubic (x : Setting) (hγ : γ ≠ 0) :
    Dop E a b γ x * (Dop E a b γ x - ((1 - a x / γ : ℝ) : ℂ) • 1) *
      (Dop E a b γ x - ((1 - b x / γ : ℝ) : ℂ) • 1) = 0 := by
  set u : ℂ := ((1 - a x / γ : ℝ) : ℂ)
  set v : ℂ := ((1 - b x / γ : ℝ) : ℂ)
  set D := Dop E a b γ x
  set X := Pop E a b γ * Piop x
  set Y := Piop x * Pop E a b γ
  have hXY : D = X * Y := by
    simp only [D, X, Y, Dop, mul_assoc]
    rw [← mul_assoc (Piop x) (Piop x), Piop_mul_Piop]
  have hYX : Y * X = inj x ∘L fOp E a b γ x ∘L prj x := by
    simp only [X, Y, mul_assoc]
    rw [← mul_assoc (Pop E a b γ) (Pop E a b γ), Pop_mul_Pop h hγ, ← mul_assoc,
      compress_Pop h]
  have hf : fOp E a b γ x * (fOp E a b γ x - u • 1) * (fOp E a b γ x - v • 1) = 0 :=
    comb_cubic h.pvm x u v
  have hC : (Y * X) * ((Y * X) - u • 1) * ((Y * X) - v • 1) = 0 := by
    have key : inj x ∘L (fOp E a b γ x * (fOp E a b γ x - u • 1) * (fOp E a b γ x - v • 1)) ∘L
        prj x = 0 := by rw [hf, zero_comp, comp_zero]
    rw [cubic_expand] at key
    rw [hYX, cubic_expand, inj_comp_comp_prj_mul, inj_comp_comp_prj_mul]
    simpa only [comp_add, comp_sub, comp_smul, add_comp, sub_comp, smul_comp] using key
  -- `D² (D - u) (D - v) = 0`
  have hD2 : D * (D * (D - u • 1) * (D - v • 1)) = 0 := by
    rw [hXY, cubic_XY, hC, mul_zero, zero_mul]
  exact cubic_of_sq_cubic (isSelfAdjoint_Dop h x) _ _ hD2

end Algebra

/-! ### Restriction to `ran P` -/

section Restriction

variable (E a b γ) in
/-- `H' = ran P = ker (1 - P)`. -/
def Hsub : Submodule ℂ (Sum3 K) :=
  LinearMap.ker (((1 : Sum3 K →L[ℂ] Sum3 K) - Pop E a b γ : Sum3 K →L[ℂ] Sum3 K) :
    Sum3 K →ₗ[ℂ] Sum3 K)

omit [CompleteSpace K] in
theorem mem_Hsub {m : Sum3 K} : m ∈ Hsub E a b γ ↔ Pop E a b γ m = m := by
  rw [Hsub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    one_apply_eq_self, sub_eq_zero, eq_comm]

instance : CompleteSpace (Hsub E a b γ) :=
  (ContinuousLinearMap.isClosed_ker ((1 : Sum3 K →L[ℂ] Sum3 K) - Pop E a b γ)).completeSpace_coe

variable (h : IsFamily E a b γ) (hγ : γ ≠ 0)
include h hγ

theorem Pop_apply_mem (m : Sum3 K) : Pop E a b γ m ∈ Hsub E a b γ := by
  rw [mem_Hsub]
  simpa only [mul_apply_eq_comp] using
    congrArg (fun T : Sum3 K →L[ℂ] Sum3 K => T m) (Pop_mul_Pop h hγ)

theorem Dop_apply_mem (x : Setting) (m : Sum3 K) : Dop E a b γ x m ∈ Hsub E a b γ := by
  rw [Dop, mul_apply_eq_comp]
  exact Pop_apply_mem h hγ _

/-- The restriction of `γ D_x` to `H'`. -/
def Bres (x : Setting) : Hsub E a b γ →L[ℂ] Hsub E a b γ :=
  ContinuousLinearMap.codRestrict ((γ : ℂ) • (Dop E a b γ x ∘L (Hsub E a b γ).subtypeL))
    (Hsub E a b γ) (fun w => by
      rw [smul_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      exact Submodule.smul_mem (Hsub E a b γ) (γ : ℂ) (Dop_apply_mem h hγ x w))

theorem Bres_apply (x : Setting) (w : Hsub E a b γ) :
    ((Bres h hγ x w : Hsub E a b γ) : Sum3 K) = (γ : ℂ) • Dop E a b γ x w := rfl

theorem isSelfAdjoint_Bres (x : Setting) : IsSelfAdjoint (Bres h hγ x) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext1 w; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [Submodule.coe_inner, Bres_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  congr 1
  calc ⟪Dop E a b γ x u.val, w.val⟫_ℂ
      = ⟪(ContinuousLinearMap.adjoint (Dop E a b γ x)) u.val, w.val⟫_ℂ := by
        rw [← star_eq_adjoint, (isSelfAdjoint_Dop h x).star_eq]
    _ = ⟪u.val, Dop E a b γ x w.val⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _

theorem Bres_cubic (x : Setting) :
    Bres h hγ x * (Bres h hγ x - ((γ - b x : ℝ) : ℂ) • 1) *
      (Bres h hγ x - ((γ - a x : ℝ) : ℂ) • 1) = 0 := by
  set D := Dop E a b γ x
  have hsub : ∀ c : ℝ, (γ : ℂ) • D - ((γ - c : ℝ) : ℂ) • 1 =
      (γ : ℂ) • (D - ((1 - c / γ : ℝ) : ℂ) • 1) := by
    intro c
    rw [smul_sub, smul_smul]
    congr 2
    push_cast
    field_simp [show (γ : ℂ) ≠ 0 by exact_mod_cast hγ]
  have hop : ((γ : ℂ) • D) * ((γ : ℂ) • D - ((γ - b x : ℝ) : ℂ) • 1) *
      ((γ : ℂ) • D - ((γ - a x : ℝ) : ℂ) • 1) = 0 := by
    rw [hsub, hsub]
    simp only [smul_mul_assoc, mul_smul_comm]
    have hD : D * (D - ((1 - a x / γ : ℝ) : ℂ) • 1) *
        (D - ((1 - b x / γ : ℝ) : ℂ) • 1) = 0 := Dop_cubic h x hγ
    rw [mul_assoc, comm_sub_sub, ← mul_assoc]
    have hzero := smul_zero (A := Sum3 K →L[ℂ] Sum3 K) (γ : ℂ)
    rw [hD, hzero, hzero, hzero]
  ext1 w
  apply Subtype.ext
  rw [restrict_cubic_apply (Hsub E a b γ) (G := (γ : ℂ) • Dop E a b γ x)
    (fun w => by rw [Bres_apply, smul_apply]), hop]
  rfl

theorem sum_Bres : ∑ x, Bres h hγ x = (γ : ℂ) • (1 : Hsub E a b γ →L[ℂ] Hsub E a b γ) := by
  ext1 w
  apply Subtype.ext
  have hw : Pop E a b γ w.val = w.val := mem_Hsub.mp w.property
  have hsumD : ∑ x, Dop E a b γ x = Pop E a b γ := by
    simp only [Dop, ← Finset.sum_mul, ← Finset.mul_sum, sum_Piop, mul_one, Pop_mul_Pop h hγ]
  have : ∑ x, Dop E a b γ x w.val = w.val := by
    rw [← sum_apply, hsumD, hw]
  simp only [sum_apply, Submodule.coe_sum, Bres_apply, ← Finset.smul_sum,
    this, smul_apply, Submodule.coe_smul]
  rfl

theorem nontrivial_Hsub [Nontrivial K] (hb : ∀ x, b x < γ) : Nontrivial (Hsub E a b γ) := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hγpos : 0 < γ := lt_trans (lt_trans (h.pos 0) (h.lt 0)) (hb 0)
  have hP0 : Pop E a b γ = 0 := by
    ext1 m
    have hm := Pop_apply_mem h hγ m
    have h0 : (⟨_, hm⟩ : Hsub E a b γ) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val h0
  have hf0 : ∀ x, fOp E a b γ x = 0 := by
    intro x
    have hc := compress_Pop h (γ := γ) x
    rw [hP0, mul_zero, zero_mul] at hc
    have hc' := congrArg (fun T => prj x ∘L T ∘L inj x) hc
    simp only [zero_comp, comp_zero] at hc'
    rw [hc']
    rw [comp_assoc, comp_assoc, prj_comp_inj_self, one_def, comp_id, ← comp_assoc,
      prj_comp_inj_self, one_def, id_comp]
  have hne : ∀ c : ℝ, c < γ → ((1 - c / γ : ℝ) : ℂ) ≠ 0 := by
    intro c hc
    have : 0 < 1 - c / γ := by
      rw [sub_pos, div_lt_one hγpos]; exact hc
    exact_mod_cast this.ne'
  have hfam0 : ∀ x, famOp E a b x = 0 := by
    intro x
    have h1 := comb_mul_one h.pvm x ((1 - a x / γ : ℝ) : ℂ) ((1 - b x / γ : ℝ) : ℂ)
    have h2 := comb_mul_two h.pvm x ((1 - a x / γ : ℝ) : ℂ) ((1 - b x / γ : ℝ) : ℂ)
    rw [show ((1 - a x / γ : ℝ) : ℂ) • E x 1 + ((1 - b x / γ : ℝ) : ℂ) • E x 2 = fOp E a b γ x
      from rfl, hf0, zero_mul, eq_comm, smul_eq_zero] at h1 h2
    have hE1 : E x 1 = 0 := h1.resolve_left (hne _ (lt_trans (h.lt x) (hb x)))
    have hE2 : E x 2 = 0 := h2.resolve_left (hne _ (hb x))
    rw [famOp, hE1, hE2, smul_zero, smul_zero, add_zero]
  have hsum := h.sum
  simp only [hfam0, Finset.sum_const_zero] at hsum
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  have hv0 := congrArg (fun T : K →L[ℂ] K => T v) hsum
  simp only [zero_apply, smul_apply, one_apply_eq_self] at hv0
  rcases smul_eq_zero.mp hv0.symm with hγ0 | hv0'
  · exact hγ (by exact_mod_cast hγ0)
  · exact hv hv0'

end Restriction

/-! ### The functor `S` -/

/-- The Coxeter functor `S`: a family with weights `(a, b)` and sum `γ > b` on a nonzero space
gives a family with weights `(γ - b, γ - a)` and sum `γ` on a nonzero space. -/
theorem IsFamily.coxeter [Nontrivial K] (h : IsFamily E a b γ) (hb : ∀ x, b x < γ) :
    Nontrivial (Hsub E a b γ) ∧ ∃ E' : Setting → Outcome → Hsub E a b γ →L[ℂ] Hsub E a b γ,
      IsFamily E' (fun x => γ - b x) (fun x => γ - a x) γ := by
  have hγpos : 0 < γ := lt_trans (lt_trans (h.pos 0) (h.lt 0)) (hb 0)
  have hγ : γ ≠ 0 := hγpos.ne'
  refine ⟨nontrivial_Hsub h hγ hb, ?_⟩
  obtain ⟨E', hE', hB⟩ := exists_pvm_of_cubic (Bres h hγ) (fun x => γ - b x) (fun x => γ - a x)
    (isSelfAdjoint_Bres h hγ) (Bres_cubic h hγ) (fun x => (sub_pos.mpr (hb x)).ne')
    (fun x => (sub_pos.mpr (lt_trans (h.lt x) (hb x))).ne')
    (fun x => by have := h.lt x; intro h'; linarith)
  refine ⟨E', hE', fun x => sub_pos.mpr (hb x), fun x => by linarith [h.lt x], ?_⟩
  rw [← sum_Bres h hγ]
  exact Finset.sum_congr rfl fun x _ => (hB x).symm

end Construction

theorem FamilyExists.coxeter {a b : Setting → ℝ} {γ : ℝ} (h : FamilyExists a b γ)
    (hb : ∀ x, b x < γ) : FamilyExists (fun x => γ - b x) (fun x => γ - a x) γ := by
  obtain ⟨K, _, _, _, _, E, hE⟩ := h
  obtain ⟨hnt, E', hE'⟩ := hE.coxeter hb
  exact ⟨Hsub E a b γ, inferInstance, inferInstance, inferInstance, hnt, E', hE'⟩

theorem FinFamilyExists.coxeter {a b : Setting → ℝ} {γ : ℝ} (h : FinFamilyExists a b γ)
    (hb : ∀ x, b x < γ) : FinFamilyExists (fun x => γ - b x) (fun x => γ - a x) γ := by
  obtain ⟨K, _, _, _, _, _, E, hE⟩ := h
  obtain ⟨hnt, E', hE'⟩ := hE.coxeter hb
  have : FiniteDimensional ℂ (Sum3 K) :=
    LinearEquiv.finiteDimensional (WithLp.linearEquiv 2 ℂ (Setting → K)).symm
  exact ⟨Hsub E a b γ, inferInstance, inferInstance, inferInstance, hnt, inferInstance, E', hE'⟩

end OQP34
