/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.SurfFreeze

/-!
# Reducing the frozen elliptic operator to the Laplacian
-/

@[expose] public section

/-!
Cholesky reduction of a positive definite symbol by a real linear map
in the identity component. The change acts on the source of the loop.
-/

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
open Filter Topology Real InnerProductSpace Laplacian unitInterval
open scoped ContDiff

/-- A continuous real-linear endomorphism of the complex plane. -/
abbrev Endomorphism := ℂ →L[ℝ] ℂ

/-- Lower triangular real-linear map sending `(x, y)` to `(a*x, b*x + c*y)`. -/
def triangular (a b c : ℝ) : Endomorphism :=
  Complex.reCLM.smulRight (a • (1 : ℂ) + b • Complex.I) +
    Complex.imCLM.smulRight (c • Complex.I)

lemma triangular_re (a b c : ℝ) (z : ℂ) : (triangular a b c z).re = z.re * a := by
  simp [triangular]

lemma triangular_im (a b c : ℝ) (z : ℂ) :
    (triangular a b c z).im = z.re * b + z.im * c := by
  simp [triangular]

variable {u p : Plane} {k : ℕ} {a b c : ℝ} {M : Symbol} {D : ℤ}

lemma triangular_zero (ha : 0 < a) (hc : 0 < c) (b : ℝ) (z : ℂ) :
    triangular a b c z = 0 ↔ z = 0 := by
  rw [Complex.ext_iff, triangular_re, triangular_im]
  constructor
  · intro h
    have e := (mul_eq_zero.mp h.1).resolve_right ha.ne'
    simp only [e, zero_mul, zero_add] at h
    exact Complex.ext e ((mul_eq_zero.mp h.2).resolve_right hc.ne')
  intro hz; simp [hz]

lemma triangular_surj (ha : 0 < a) (hc : 0 < c) (b : ℝ) :
    Function.Surjective (triangular a b c) := by
  intro z
  refine ⟨⟨z.re / a, (z.im - z.re / a * b) / c⟩, ?_⟩
  apply Complex.ext
  · rw [triangular_re]; exact div_mul_cancel₀ _ ha.ne'
  rw [triangular_im]
  dsimp only
  rw [div_mul_cancel₀ _ hc.ne', add_sub_cancel]

lemma triangular_index {f : ℂ → ℂ} (ha : 0 < a) (hc : 0 < c) (b : ℝ)
    (cf : ContinuousGerm f) (h : LocalDegree f D) :
    LocalDegree (f ∘ triangular a b c) D := by
  let T (s : I) := triangular (1 - (s : ℝ) + s * a) (s * b) (1 - (s : ℝ) + s * c)
  have ht : Continuous (Function.uncurry (fun s => ⇑(T s))) := by
    change Continuous (fun p : I × ℂ => T p.1 p.2)
    simp only [triangular, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, mul_one, add_apply,
      ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, smul_add, Complex.imCLM_apply, T]
    fun_prop
  have pos (s : I) (x : ℝ) (hx : 0 < x) : 0 < 1 - (s : ℝ) + s * x := by
    rcases s.property.1.eq_or_lt with he|hs
    · simp [← he]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.property.2) (mul_pos hs hx)
  have h0 : ⇑(T 0) = id := by
    funext z
    apply Complex.ext <;> simp [T, triangular_re, triangular_im]
  have result := transport_degree cf h ht h0
    (fun s => triangular_zero (pos s _ ha) (pos s _ hc) _)
  simpa [T] using result

lemma cholesky (h : M.Positive) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧ M = ⟨a ^ 2, a * b, b ^ 2 + c ^ 2⟩ := by
  let a := √M.xx
  let b := M.xy / a
  have ha : 0 < a := Real.sqrt_pos.mpr h.1
  have aa : a ^ 2 = M.xx := Real.sq_sqrt h.1.le
  have ab : a * b = M.xy := mul_div_cancel₀ _ ha.ne'
  have d : 0 < M.yy - b ^ 2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg a)
    rw [mul_sub, ←mul_pow, aa, ab]
    exact h.2
  refine ⟨a, b,√(M.yy - b ^ 2), ha, Real.sqrt_pos.mpr d, ?_⟩
  rw [Real.sq_sqrt d.le, add_sub_cancel, aa, ab]

lemma laplacian_second (p : Plane) (z : ℂ) :
    (Δ p) z = second p z 1 1 + second p z Complex.I Complex.I := by
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, second]

lemma second_pullback (s : ContDiff ℝ ∞ p) (L : Endomorphism) (z x y : ℂ) :
    second (p ∘ L) z x y = second p (L z) (L x) (L y) := by
  have e := congrArg (fun A => A ![x, y])
    (L.iteratedFDeriv_comp_right s z (i := 2) (by simp))
  simpa [second, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply] using e

lemma laplacian_triangular (s : ContDiff ℝ ∞ p) (a b c : ℝ) (z : ℂ) :
    (Δ (p ∘ triangular a b c)) z =
      (Symbol.mk (a ^ 2) (a * b) (b ^ 2 + c ^ 2)).apply p (triangular a b c z) := by
  have e : triangular a b c 1 = a • (1 : ℂ) + b • Complex.I := by simp [triangular]
  have j : triangular a b c Complex.I = c • Complex.I := by simp [triangular]
  rw [laplacian_second, second_pullback s, second_pullback s, e, j]
  simp [Symbol.apply, second, map_add, map_smul, -Complex.real_smul]
  ring

lemma normalized_harmonic (s : ContDiff ℝ ∞ p) (eq : ∀ z, M.apply p z = 0)
    (m : M = ⟨a ^ 2, a * b, b ^ 2 + c ^ 2⟩) : HarmonicAt (p ∘ triangular a b c) 0 := by
  subst M
  refine ⟨((s.comp (triangular a b c).contDiff).of_le (by simp)).contDiffAt, ?_⟩
  exact Eventually.of_forall fun z => (laplacian_triangular s a b c z).trans (eq _)

lemma Smooth.linear (s : Smooth u) (L : Endomorphism) : Smooth (u ∘ L) := by
  have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using (L.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [t.eventually s] with z h
  exact h.comp z L.contDiff.contDiffAt

lemma RayLimits.linear (h : RayLimits u k p) (L : Endomorphism) :
    RayLimits (u ∘ L) k (p ∘ L) := by
  intro z
  simpa only [Function.comp_apply, map_smul] using h (L z)

lemma nonzero_linear (n : p ≠ 0) {L : Endomorphism} (h : Function.Surjective L) : p ∘ L ≠ 0 := by
  intro e
  apply n
  funext z
  obtain ⟨x, rfl⟩ := h z
  exact congrFun e x

end ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface
end
