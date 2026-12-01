/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Calculus for smooth log-concave laws

Mathlib-general calculus on real normed and inner product spaces, used throughout
`SumOfSquares.LogConcave`, in the namespace `ProbabilityTheory.LogConcave`.

* The **generator** `𝓛_b f = Δf - Df(b)` of a drift `b` (`ProbabilityTheory.LogConcave.generator`);
  `𝓛_V = 𝓛_{∇V}` is `Δf - ⟨∇V, ∇f⟩`.
* **Polynomial growth** `HasPolyGrowth k f`: `f` is `C^k` and `‖D^j f(x)‖ ≤ C (1 + ‖x‖)^N` for
  `j ≤ k` (`ProbabilityTheory.LogConcave.HasPolyGrowth`). It holds for functions of temperate
  growth (constants, continuous linear maps), and is kept by sums, continuous linear and bilinear
  images (`HasPolyGrowth.bilinear`: products, inner products), powers, derivatives (one order
  less: `HasPolyGrowth.fderiv`, `HasPolyGrowth.dirDeriv`, `HasPolyGrowth.gradient`), the Laplacian
  and the generator (two orders less: `HasPolyGrowth.laplacian`, `HasPolyGrowth.generator`).
* Directional derivatives `∂ₐ f = Df(·) a` (`ProbabilityTheory.LogConcave.dirDeriv`) of a `C²`
  function commute (`dirDeriv_comm`); `Δf = ∑ᵢ ∂ᵢ ∂ᵢ f` in an orthonormal basis and `∂ₐ Δw = Δ ∂ₐ w`
  (`fderiv_laplacian`).
* Gradients: `⟨a, ∇f(x)⟩ = Df(x) a` (`inner_gradient`), the Hessian `D(∇f)` of a `C²` function is
  symmetric (`inner_fderiv_gradient_comm`), gradients of constants, sums, products, and linear
  forms, and the commutation `∇ 𝓛_V w = 𝓛_V ∇w - D²V ∇w`
  (`ProbabilityTheory.LogConcave.gradient_generator`).
* A symmetric operator with `0 ≤ ⟨T v, v⟩ ≤ M ‖v‖²` has `‖T‖ ≤ M` (`norm_le_of_inner_le`).

**Proof sketch.** Polynomial growth of `B (f, g)` for a bilinear `B` is the Leibniz bound for its
iterated derivatives; the other closure properties follow from it, from linear images, and from
`‖D^j (Df)‖ = ‖D^{j+1} f‖`. Symmetry of second derivatives gives `∂ₐ ∂_b = ∂_b ∂ₐ`, hence
`∂ₐ Δw = Δ ∂ₐ w`, and differentiating `𝓛_V w = Δw - Dw(∇V)` in a direction `a` gives
`∂ₐ 𝓛_V w = 𝓛_V ∂ₐ w - ⟨D²V ∇w, a⟩`. The operator bound is `‖T‖ = sup_v |⟨T v, v⟩|/‖v‖²`
for symmetric `T` (`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`).
-/

@[expose] public section

open Laplacian
open scoped RealInnerProductSpace

namespace ProbabilityTheory.LogConcave

/-! ### The generator and polynomial growth -/

section Generator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **generator** `𝓛_b f = Δf - Df(b)` of the drift `b`; for `b = ∇V` it is
`𝓛_V f = Δf - ⟨∇V, ∇f⟩`, componentwise for vector-valued `f`. -/
noncomputable def generator (b : E → E) (f : E → F) (x : E) : F :=
  Δ f x - fderiv ℝ f x (b x)

end Generator

/-- `f` is `C^k` and its derivatives of order at most `k` grow at most polynomially:
`‖D^j f(x)‖ ≤ C (1 + ‖x‖)^N` for `j ≤ k`. -/
def HasPolyGrowth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) (f : E → F) : Prop :=
  ContDiff ℝ k f ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C * (1 + ‖x‖) ^ N

section PolyGrowth

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {k j : ℕ} {f f₁ f₂ : E → F} {g : E → G}

/-- Functions of polynomial growth are continuous. -/
protected theorem HasPolyGrowth.continuous (hf : HasPolyGrowth k f) : Continuous f :=
  hf.1.continuous

/-- Functions of polynomial growth through order `k ≥ 1` are differentiable. -/
protected theorem HasPolyGrowth.differentiable (hf : HasPolyGrowth k f) (hk : 1 ≤ k) :
    Differentiable ℝ f :=
  hf.1.differentiable (by exact_mod_cast (show k ≠ 0 by omega))

/-- Functions of polynomial growth through order `k ≥ 1` have continuous derivatives. -/
protected theorem HasPolyGrowth.continuous_fderiv (hf : HasPolyGrowth k f) (hk : 1 ≤ k) :
    Continuous (fderiv ℝ f) :=
  hf.1.continuous_fderiv (by exact_mod_cast (show k ≠ 0 by omega))

/-- Functions of polynomial growth through order `k ≥ 2` have `C¹` derivatives. -/
protected theorem HasPolyGrowth.contDiff_fderiv (hf : HasPolyGrowth k f) (hk : 2 ≤ k) :
    ContDiff ℝ 1 (fderiv ℝ f) :=
  hf.1.fderiv_right (by exact_mod_cast hk)

omit [NormedSpace ℝ E] in
private lemma one_add_norm_pow_le {N N' : ℕ} (h : N ≤ N') (x : E) :
    (1 + ‖x‖) ^ N ≤ (1 + ‖x‖) ^ N' :=
  pow_le_pow_right₀ (by linarith [norm_nonneg x]) h

/-- Bounds of polynomial growth with a nonnegative constant, valid for all large exponents. -/
protected theorem HasPolyGrowth.exists_bound (hf : HasPolyGrowth k f) :
    ∃ C, 0 ≤ C ∧ ∃ N : ℕ, ∀ N' ≥ N, ∀ j ≤ k, ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ C * (1 + ‖x‖) ^ N' := by
  obtain ⟨-, C, N, h⟩ := hf
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 (Nat.zero_le _) 0)
  exact ⟨C, hC, N, fun N' hN' j hj x ↦
    (h j hj x).trans (mul_le_mul_of_nonneg_left (one_add_norm_pow_le hN' x) hC)⟩

/-- Polynomial growth through order `k` gives it through every `j ≤ k`. -/
protected theorem HasPolyGrowth.mono (hf : HasPolyGrowth k f) (hjk : j ≤ k) :
    HasPolyGrowth j f := by
  obtain ⟨hc, C, N, h⟩ := hf
  exact ⟨hc.of_le (by exact_mod_cast hjk), C, N, fun i hi x ↦ h i (hi.trans hjk) x⟩

/-- Polynomial growth of order zero: continuity and a polynomial bound. -/
theorem hasPolyGrowth_zero_iff : HasPolyGrowth 0 f ↔
    Continuous f ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ N := by
  constructor
  · rintro ⟨hc, C, N, h⟩
    exact ⟨contDiff_zero.1 hc, C, N, fun x ↦ by simpa using h 0 le_rfl x⟩
  · rintro ⟨hc, C, N, h⟩
    refine ⟨contDiff_zero.2 hc, C, N, fun j hj x ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using h x

/-- Functions of temperate growth have polynomial growth through every order. -/
theorem _root_.Function.HasTemperateGrowth.hasPolyGrowth (hf : Function.HasTemperateGrowth f)
    (k : ℕ) : HasPolyGrowth k f := by
  obtain ⟨N, C, -, hC⟩ := hf.norm_iteratedFDeriv_le_uniform k
  exact ⟨contDiff_infty.1 hf.1 k, C, N, hC⟩

/-- Constants have polynomial growth. -/
theorem hasPolyGrowth_const (c : F) : HasPolyGrowth k fun _ : E ↦ c :=
  (Function.HasTemperateGrowth.const c).hasPolyGrowth k

/-- Continuous linear maps have polynomial growth. -/
theorem _root_.ContinuousLinearMap.hasPolyGrowth (L : E →L[ℝ] F) : HasPolyGrowth k L :=
  L.hasTemperateGrowth.hasPolyGrowth k

/-- The identity has polynomial growth. -/
theorem hasPolyGrowth_id : HasPolyGrowth k (id : E → E) :=
  (ContinuousLinearMap.id ℝ E).hasPolyGrowth

/-- Sums of functions of polynomial growth. -/
protected theorem HasPolyGrowth.add (h₁ : HasPolyGrowth k f₁) (h₂ : HasPolyGrowth k f₂) :
    HasPolyGrowth k fun x ↦ f₁ x + f₂ x := by
  obtain ⟨C₁, hC₁, N₁, b₁⟩ := h₁.exists_bound
  obtain ⟨C₂, hC₂, N₂, b₂⟩ := h₂.exists_bound
  refine ⟨h₁.1.add h₂.1, C₁ + C₂, max N₁ N₂, fun j hj x ↦ ?_⟩
  have hc₁ : ContDiff ℝ j f₁ := h₁.1.of_le (by exact_mod_cast hj)
  have hc₂ : ContDiff ℝ j f₂ := h₂.1.of_le (by exact_mod_cast hj)
  rw [show (fun x ↦ f₁ x + f₂ x) = f₁ + f₂ from rfl,
    iteratedFDeriv_add_apply hc₁.contDiffAt hc₂.contDiffAt, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (b₁ _ (le_max_left _ _) j hj x)
    (b₂ _ (le_max_right _ _) j hj x))

/-- Continuous linear images of functions of polynomial growth. -/
protected theorem HasPolyGrowth.continuousLinearMap_comp (L : F →L[ℝ] G) (hf : HasPolyGrowth k f) :
    HasPolyGrowth k fun x ↦ L (f x) := by
  obtain ⟨C, hC, N, h⟩ := hf.exists_bound
  refine ⟨L.contDiff.comp hf.1, ‖L‖ * C, N, fun j hj x ↦ ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left hf.1.contDiffAt (by exact_mod_cast hj)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h N le_rfl j hj x) (norm_nonneg L)

/-- Negatives of functions of polynomial growth. -/
protected theorem HasPolyGrowth.neg (hf : HasPolyGrowth k f) : HasPolyGrowth k fun x ↦ -f x :=
  hf.continuousLinearMap_comp (-ContinuousLinearMap.id ℝ F)

/-- Differences of functions of polynomial growth. -/
protected theorem HasPolyGrowth.sub (h₁ : HasPolyGrowth k f₁) (h₂ : HasPolyGrowth k f₂) :
    HasPolyGrowth k fun x ↦ f₁ x - f₂ x := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiples of functions of polynomial growth. -/
protected theorem HasPolyGrowth.const_smul (a : ℝ) (hf : HasPolyGrowth k f) :
    HasPolyGrowth k fun x ↦ a • f x := by
  simpa using hf.continuousLinearMap_comp (a • ContinuousLinearMap.id ℝ F)

/-- Finite sums of functions of polynomial growth. -/
protected theorem HasPolyGrowth.sum {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, HasPolyGrowth k (f i)) : HasPolyGrowth k fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolyGrowth_const (E := E) (k := k) (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuous bilinear images `B (f x) (g x)`, e.g. products and inner products. -/
protected theorem HasPolyGrowth.bilinear (B : F →L[ℝ] G →L[ℝ] H) (hf : HasPolyGrowth k f)
    (hg : HasPolyGrowth k g) : HasPolyGrowth k fun x ↦ B (f x) (g x) := by
  obtain ⟨C₁, hC₁, N₁, b₁⟩ := hf.exists_bound
  obtain ⟨C₂, hC₂, N₂, b₂⟩ := hg.exists_bound
  refine ⟨(B.contDiff.comp hf.1).clm_apply hg.1, ‖B‖ * 2 ^ k * (C₁ * C₂), N₁ + N₂,
    fun j hj x ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ j (fun x ↦ B (f x) (g x)) x‖
      ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (j - i) g x‖ :=
        B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (by exact_mod_cast hj)
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C₁ * (1 + ‖x‖) ^ N₁) *
          (C₂ * (1 + ‖x‖) ^ N₂) := by
        gcongr with i hi
        · exact b₁ N₁ le_rfl i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj) x
        · exact b₂ N₂ le_rfl (j - i) ((Nat.sub_le j i).trans hj) x
    _ = ‖B‖ * 2 ^ j * (C₁ * C₂) * (1 + ‖x‖) ^ (N₁ + N₂) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [this, pow_add]; ring
    _ ≤ ‖B‖ * 2 ^ k * (C₁ * C₂) * (1 + ‖x‖) ^ (N₁ + N₂) := by
        gcongr; norm_num

/-- Products of functions of polynomial growth. -/
protected theorem HasPolyGrowth.mul {f₁ f₂ : E → ℝ} (h₁ : HasPolyGrowth k f₁)
    (h₂ : HasPolyGrowth k f₂) : HasPolyGrowth k fun x ↦ f₁ x * f₂ x :=
  HasPolyGrowth.bilinear (ContinuousLinearMap.mul ℝ ℝ) h₁ h₂

/-- Powers of functions of polynomial growth. -/
protected theorem HasPolyGrowth.pow {f₁ : E → ℝ} (h : HasPolyGrowth k f₁) (n : ℕ) :
    HasPolyGrowth k fun x ↦ f₁ x ^ n := by
  induction n with
  | zero => simpa using hasPolyGrowth_const (E := E) (k := k) (1 : ℝ)
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- Powers of the norm of a function of polynomial growth. -/
protected theorem HasPolyGrowth.norm_pow (h : HasPolyGrowth 0 f) (n : ℕ) :
    HasPolyGrowth 0 fun x ↦ ‖f x‖ ^ n := by
  obtain ⟨hc, C, N, hb⟩ := hasPolyGrowth_zero_iff.1 h
  refine hasPolyGrowth_zero_iff.2 ⟨(continuous_norm.comp hc).pow n, C ^ n, N * n, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity), pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x) n

/-- The derivative of a function of polynomial growth through order `k + 1`. -/
protected theorem HasPolyGrowth.fderiv (hf : HasPolyGrowth (k + 1) f) :
    HasPolyGrowth k (fderiv ℝ f) := by
  obtain ⟨hc, C, N, h⟩ := hf
  refine ⟨hc.fderiv_right (by exact_mod_cast le_rfl), C, N, fun j hj x ↦ ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h (j + 1) (by omega) x

end PolyGrowth

/-! ### Directional derivatives and the Laplacian -/

section DirDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ}

/-- The directional derivative `∂ₐ f = Df(·) a`. -/
noncomputable def dirDeriv (a : E) (f : E → F) : E → F := fun y ↦ fderiv ℝ f y a

/-- `∂ₐ f` is `Cⁿ` for `Cⁿ⁺¹` `f`. -/
theorem contDiff_dirDeriv {n : ℕ} {f : E → F} (hf : ContDiff ℝ (n + 1) f) (a : E) :
    ContDiff ℝ n (dirDeriv a f) :=
  (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- `∂ₐ f` has polynomial growth through order `k` if `f` has it through `k + 1`. -/
protected theorem HasPolyGrowth.dirDeriv {f : E → F} (hf : HasPolyGrowth (k + 1) f) (a : E) :
    HasPolyGrowth k (dirDeriv a f) :=
  hf.fderiv.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ F a)

/-- Symmetry of second derivatives: `D²f(x)[a, b] = D²f(x)[b, a]` for `C²` `f`. -/
theorem fderiv_fderiv_comm {f : E → F} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a :=
  hf.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) a b

/-- `D(∂ₐ f)(x) b = D²f(x)[b, a]`. -/
theorem fderiv_dirDeriv {f : E → F} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (a b : E) :
    fderiv ℝ (dirDeriv a f) x b = fderiv ℝ (fderiv ℝ f) x b a := by
  unfold dirDeriv
  rw [fderiv_clm_apply hf (differentiableAt_const a)]
  simp

/-- Directional derivatives of a `C²` function commute. -/
theorem dirDeriv_comm {f : E → F} (hf : ContDiff ℝ 2 f) (a b : E) :
    dirDeriv b (dirDeriv a f) = dirDeriv a (dirDeriv b f) := by
  have hd : ∀ y, DifferentiableAt ℝ (fderiv ℝ f) y := fun y ↦
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  funext y
  change fderiv ℝ (dirDeriv a f) y b = fderiv ℝ (dirDeriv b f) y a
  rw [fderiv_dirDeriv (hd y), fderiv_dirDeriv (hd y), fderiv_fderiv_comm hf]

/-- `‖D²f(x)‖ = ‖D(Df)(x)‖`. -/
theorem norm_iteratedFDeriv_two_eq (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

/-- `‖D³f(x)‖ = ‖D(D(Df))(x)‖`. -/
theorem norm_iteratedFDeriv_three_eq (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 3 f x‖ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 2), norm_iteratedFDeriv_two_eq]

end DirDeriv

section Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι' : Type*} [Fintype ι'] {k : ℕ}

/-- `Δf(x) = ∑ᵢ D²f(x)[vᵢ, vᵢ]` in an orthonormal basis `v`. -/
theorem laplacian_eq_sum_fderiv_fderiv (v : OrthonormalBasis ι' ℝ E) (f : E → F) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (v i) (v i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f v]
  simp [iteratedFDeriv_two_apply]

/-- `Δf = ∑ᵢ ∂ᵢ ∂ᵢ f` in an orthonormal basis, for `C²` `f`. -/
theorem laplacian_eq_sum_dirDeriv (v : OrthonormalBasis ι' ℝ E) {f : E → F}
    (hf : ContDiff ℝ 2 f) : Δ f = fun x ↦ ∑ i, dirDeriv (v i) (dirDeriv (v i) f) x := by
  have hd : ∀ y, DifferentiableAt ℝ (fderiv ℝ f) y := fun y ↦
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  funext x
  rw [laplacian_eq_sum_fderiv_fderiv v]
  exact Finset.sum_congr rfl fun i _ ↦ (fderiv_dirDeriv (hd x) _ _).symm

/-- `∂ₐ Δw = Δ ∂ₐ w` for `C³` `w`. -/
theorem fderiv_laplacian {w : E → F} (hw : ContDiff ℝ 3 w) (x a : E) :
    fderiv ℝ (Δ w) x a = Δ (dirDeriv a w) x := by
  let v := stdOrthonormalBasis ℝ E
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hdw : ∀ e, ContDiff ℝ 2 (dirDeriv e w) := fun e ↦ contDiff_dirDeriv hw e
  rw [laplacian_eq_sum_dirDeriv v hw2, laplacian_eq_sum_dirDeriv v (hdw a)]
  have hdd : ∀ e, ContDiff ℝ 1 (dirDeriv e (dirDeriv e w)) := fun e ↦
    contDiff_dirDeriv (hdw e) e
  rw [fderiv_fun_sum fun i _ ↦ ((hdd (v i)).differentiable (by norm_num)) x]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change dirDeriv a (dirDeriv (v i) (dirDeriv (v i) w)) x = _
  rw [dirDeriv_comm (hdw (v i)) (v i) a, dirDeriv_comm hw2 (v i) a]

/-- The Laplacian of a `C³` function is differentiable. -/
theorem differentiable_laplacian {w : E → F} (hw : ContDiff ℝ 3 w) : Differentiable ℝ (Δ w) := by
  rw [laplacian_eq_sum_dirDeriv (stdOrthonormalBasis ℝ E) (hw.of_le (by norm_num))]
  exact Differentiable.fun_sum fun i _ ↦
    (contDiff_dirDeriv (contDiff_dirDeriv hw _) _).differentiable (by norm_num)

/-- `Δu` has polynomial growth through order `k` if `u` has it through `k + 2`. -/
protected theorem HasPolyGrowth.laplacian {u : E → F} (hu : HasPolyGrowth (k + 2) u) :
    HasPolyGrowth k (Δ u) := by
  rw [laplacian_eq_sum_dirDeriv (stdOrthonormalBasis ℝ E) (hu.1.of_le (by simp))]
  exact HasPolyGrowth.sum _ fun i _ ↦ (hu.dirDeriv _).dirDeriv _

/-- `𝓛_b u` has polynomial growth through order `k` if `u` has it through `k + 2` and `b` through
`k`. -/
protected theorem HasPolyGrowth.generator {u : E → F} (hu : HasPolyGrowth (k + 2) u) {b : E → E}
    (hb : HasPolyGrowth k b) : HasPolyGrowth k (generator b u) :=
  hu.laplacian.sub (HasPolyGrowth.bilinear (ContinuousLinearMap.apply ℝ F) hb
    (hu.mono (by omega : k + 1 ≤ k + 2)).fderiv)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The generator commutes with continuous linear maps: `𝓛_b (L ∘ u) = L (𝓛_b u)`. -/
theorem generator_continuousLinearMap_comp (L : F →L[ℝ] G) (b : E → E) {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) : generator b (fun y ↦ L (u y)) x = L (generator b u x) := by
  have h1 : Δ (⇑L ∘ u) x = L (Δ u x) := hu.laplacian_CLM_comp_left
  have h2 : fderiv ℝ (fun y ↦ L (u y)) x = L.comp (fderiv ℝ u x) :=
    (L.hasFDerivAt.comp x (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  simp only [generator, map_sub]
  rw [show (fun y ↦ L (u y)) = ⇑L ∘ u from rfl, h1, ← show (fun y ↦ L (u y)) = ⇑L ∘ u from rfl,
    h2]
  rfl

/-- The generator does not see constants: `𝓛_b (u - a) = 𝓛_b u`. -/
theorem generator_sub_const (b : E → E) {u : E → F} (a : F) {x : E} (hu : ContDiffAt ℝ 2 u x) :
    generator b (fun y ↦ u y - a) x = generator b u x := by
  have h1 : Δ (fun y ↦ u y - a) x = Δ u x := by
    have h := hu.laplacian_sub (contDiffAt_const (c := a))
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero] at h
    exact h
  simp only [generator, h1, fderiv_sub_const]

end Laplacian

/-! ### Gradients -/

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ}

variable (E) in
/-- The Riesz map `E^* → E` as a continuous linear map. -/
noncomputable def rieszL : StrongDual ℝ E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (InnerProductSpace.toDual ℝ E).symm φ
      map_add' := fun φ ψ ↦ map_add _ φ ψ
      map_smul' := fun c φ ↦ by simp }
    1 (fun φ ↦ by simp)

/-- `∇f(x)` is the Riesz representative of `Df(x)`. -/
theorem gradient_eq_rieszL (f : E → ℝ) : gradient f = fun x ↦ rieszL E (fderiv ℝ f x) := rfl

/-- `⟨v, R φ⟩ = φ v` for the Riesz map `R`. -/
theorem inner_rieszL (φ : StrongDual ℝ E) (v : E) : ⟪v, rieszL E φ⟫ = φ v := by
  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply

/-- The Riesz representative of `⟨a, ·⟩` is `a`. -/
theorem rieszL_innerSL (a : E) : rieszL E (innerSL ℝ a) = a :=
  ext_inner_left ℝ fun v ↦ by rw [inner_rieszL, innerSL_apply_apply, real_inner_comm]

/-- `⟨a, ∇f(x)⟩ = Df(x) a`. -/
theorem inner_gradient (f : E → ℝ) (a x : E) : ⟪a, gradient f x⟫ = fderiv ℝ f x a :=
  inner_rieszL _ a

/-- `‖∇f(x)‖ = ‖Df(x)‖`. -/
theorem norm_gradient_eq (f : E → ℝ) (x : E) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map _

/-- `∇f` is `Cⁿ` for `Cⁿ⁺¹` `f`. -/
theorem contDiff_gradient {n : ℕ} {f : E → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (gradient f) :=
  (rieszL E).contDiff.comp (hf.fderiv_right (by exact_mod_cast le_rfl))

/-- The gradient of a `C¹` function is continuous. -/
theorem continuous_gradient {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (contDiff_gradient (n := 0) hf).continuous

/-- `∇f` has polynomial growth through order `k` if `f` has it through `k + 1`. -/
protected theorem HasPolyGrowth.gradient {f : E → ℝ} (hf : HasPolyGrowth (k + 1) f) :
    HasPolyGrowth k (gradient f) :=
  hf.fderiv.continuousLinearMap_comp (rieszL E)

/-- `⟨a, D(∇f)(x) b⟩ = D²f(x)[b, a]`. -/
theorem inner_fderiv_gradient {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (a b : E) : ⟪a, fderiv ℝ (gradient f) x b⟫ = fderiv ℝ (fderiv ℝ f) x b a := by
  have h : HasFDerivAt (gradient f) ((rieszL E).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (rieszL E).hasFDerivAt.comp x hf.hasFDerivAt
  rw [h.fderiv]
  exact inner_rieszL _ a

/-- The Hessian `D(∇f)` of a `C²` function is symmetric. -/
theorem inner_fderiv_gradient_comm {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    ⟪a, fderiv ℝ (gradient f) x b⟫ = ⟪b, fderiv ℝ (gradient f) x a⟫ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  rw [inner_fderiv_gradient hd, inner_fderiv_gradient hd, fderiv_fderiv_comm hf]

/-- `∇(f - a) = ∇f`. -/
theorem gradient_sub_const (f : E → ℝ) (a : ℝ) (x : E) :
    gradient (fun y ↦ f y - a) x = gradient f x := by
  simp [gradient, fderiv_sub_const]

/-- `∇⟨a, ·⟩ = a`. -/
theorem gradient_inner_const (a x : E) : gradient (fun y ↦ ⟪a, y⟫) x = a := by
  change rieszL E (fderiv ℝ (fun y ↦ ⟪a, y⟫) x) = a
  rw [show fderiv ℝ (fun y ↦ ⟪a, y⟫) x = innerSL ℝ a from (innerSL ℝ a).fderiv, rieszL_innerSL]

/-- `∇(a b) = a ∇b + b ∇a`. -/
theorem gradient_mul' {a b : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    gradient (fun y ↦ a y * b y) x = a x • gradient b x + b x • gradient a x := by
  apply ext_inner_right ℝ fun v ↦ ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_gradient_left,
    inner_gradient_left, inner_gradient_left, fderiv_fun_mul ha hb]
  simp

/-- `∇ ∑ₖ fₖ = ∑ₖ ∇fₖ`. -/
theorem gradient_fun_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    gradient (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, gradient (f k) x := by
  apply ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_fun_sum hf, sum_inner]
  simp [inner_gradient_left]

/-- `⟨∇⟨c, u⟩, v⟩ = ⟨c, Du v⟩`. -/
theorem inner_gradient_inner {u : E → E} {x : E} (hu : DifferentiableAt ℝ u x) (c v : E) :
    ⟪gradient (fun y ↦ ⟪c, u y⟫) x, v⟫ = ⟪c, fderiv ℝ u x v⟫ := by
  have h : HasFDerivAt (fun y ↦ innerSL ℝ c (u y)) ((innerSL ℝ c).comp (fderiv ℝ u x)) x :=
    (innerSL ℝ c).hasFDerivAt.comp x hu.hasFDerivAt
  rw [inner_gradient_left, show (fun y ↦ ⟪c, u y⟫) = fun y ↦ innerSL ℝ c (u y) from rfl,
    h.fderiv]
  rfl

omit [CompleteSpace E] in
/-- Inner products of functions of polynomial growth. -/
protected theorem HasPolyGrowth.inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} (hf : HasPolyGrowth k f) (hg : HasPolyGrowth k g) :
    HasPolyGrowth k fun x ↦ ⟪f x, g x⟫ :=
  HasPolyGrowth.bilinear (innerSL ℝ) hf hg

omit [CompleteSpace E] in
/-- Linear forms have polynomial growth. -/
theorem hasPolyGrowth_inner_const (a : E) : HasPolyGrowth k fun x : E ↦ ⟪a, x⟫ :=
  (innerSL ℝ a).hasPolyGrowth

end Gradient

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `⟨a, 𝓛_b F⟩ = 𝓛_b ⟨a, F⟩` for a `C²` vector field `F`. -/
theorem inner_generator {F : E → E} (hF : ContDiff ℝ 2 F) (b : E → E) (a x : E) :
    ⟪a, generator b F x⟫ = generator b (fun y ↦ ⟪a, F y⟫) x :=
  (generator_continuousLinearMap_comp (innerSL ℝ a) b hF.contDiffAt).symm

/-- `∇ 𝓛_V w = 𝓛_V ∇w - D²V ∇w` for `C²` `V` and `C³` `w`. -/
theorem gradient_generator {V w : E → ℝ} (hV : ContDiff ℝ 2 V) (hw : ContDiff ℝ 3 w)
    (x : E) : gradient (generator (gradient V) w) x =
      generator (gradient V) (gradient w) x - fderiv ℝ (gradient V) x (gradient w x) := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hdw : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) x
  have hgV : DifferentiableAt ℝ (gradient V) x :=
    ((contDiff_gradient (n := 1) hV).differentiable (by norm_num)) x
  have hP : DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y (gradient V y)) x := hdw.clm_apply hgV
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_gradient, inner_sub_right, inner_generator (contDiff_gradient hw) _ v x]
  have hfun : (fun y ↦ ⟪v, gradient w y⟫) = dirDeriv v w := funext fun y ↦ inner_gradient w v y
  have hgen : generator (gradient V) w = fun y ↦ Δ w y - fderiv ℝ w y (gradient V y) := rfl
  rw [hfun, hgen, fderiv_fun_sub (differentiable_laplacian hw x) hP]
  simp only [sub_apply, generator]
  rw [fderiv_laplacian hw x v, fderiv_clm_apply hdw hgV, fderiv_dirDeriv hdw]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  rw [fderiv_fderiv_comm hw2 x v, ← inner_gradient w, inner_fderiv_gradient_comm hV,
    real_inner_comm (gradient w x)]
  abel

end Generator

/-! ### Operator norms -/

/-- A symmetric operator with `0 ≤ ⟨T v, v⟩ ≤ M ‖v‖²` has `‖T‖ ≤ M` (Mathlib-general). -/
theorem norm_le_of_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {M : ℝ} (hM : 0 ≤ M) (hsymm : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫)
    (hlow : ∀ v, 0 ≤ ⟪T v, v⟫) (hup : ∀ v, ⟪T v, v⟫ ≤ M * ‖v‖ ^ 2) : ‖T‖ ≤ M := by
  rw [T.norm_eq_iSup_rayleighQuotient hsymm]
  refine ciSup_le fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp [hM]
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hv', div_le_iff₀ hv']
  simpa [ContinuousLinearMap.reApplyInnerSelf, abs_of_nonneg (hlow v)] using hup v

/-- `⟨x, y⟩² ≤ ‖x‖² ‖y‖²` (Mathlib-general). -/
theorem inner_sq_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : F) :
    ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2

/-! ### Coordinates on `ℝ^ι` -/

section Coordinates

variable {ι : Type*} [Fintype ι]

/-- `⟨v, x⟩ = ∑ᵢ vᵢ xᵢ`. -/
theorem inner_eq_sum (v x : EuclideanSpace ℝ ι) : ⟪v, x⟫ = ∑ i, v i * x i := by
  simp [PiLp.inner_apply, mul_comm]

/-- `v = ∑ᵢ vᵢ eᵢ`. -/
theorem eq_sum_single [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr v]
  simp

/-- `x ↦ (∑ⱼ wⱼ xⱼ)ⁿ` has polynomial growth. -/
theorem hasPolyGrowth_sum_mul_pow {k : ℕ} (w : ι → ℝ) (n : ℕ) :
    HasPolyGrowth k fun x : EuclideanSpace ℝ ι ↦ (∑ j, w j * x j) ^ n := by
  have h := (hasPolyGrowth_inner_const (k := k) (WithLp.toLp 2 w : EuclideanSpace ℝ ι)).pow n
  simp only [inner_eq_sum] at h
  simpa using h

end Coordinates

end ProbabilityTheory.LogConcave
