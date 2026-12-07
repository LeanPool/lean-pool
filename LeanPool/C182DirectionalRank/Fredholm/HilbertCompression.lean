/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.Fredholm.SpectralSectionLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Basis-independent convergence of the finite principal determinants of an
actual Hilbert operator. Orthogonal compression does not need to preserve its
global eigenspaces. The unconditional real spectral trace is essential. -/

@[expose] public section

noncomputable section
open Filter Finset
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace C182Fredholm
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [DecidableEq I] [DecidableEq J]

/-- Matrix of operator pairings against the vectors indexed by a finite section. -/
def compression (B : E →L[ℂ] E) (u : J → E) (s : Finset J) : Matrix s s ℂ :=
  Matrix.of fun j k => ⟪u j.val, B (u k.val)⟫_ℂ

omit [DecidableEq I] in
/-- For every ONB u, det(compression of B) tends to the same spectral product.
The only convergence hypothesis is unconditional summability of real eigenvalue
deviations, available in particular from a HasSum to zero. -/
theorem hilbert_basis_compression_det (B : E →L[ℂ] E) (hB : B.IsSymmetric)
    (b : HilbertBasis I ℂ E) (x : I → ℝ) (he : ∀ i, B (b i) = (x i : ℂ) • b i)
    (ht : Summable (fun i => x i - 1)) (u : HilbertBasis J ℂ E) :
    Tendsto (fun s : Finset J => (compression B u s).det) atTop (𝓝 ((∏' i, x i : ℝ) : ℂ)) := by
  classical
  let d (i : I) : ℂ := ((x i-1 : ℝ) : ℂ)
  let a (s : Finset J) (j : s) (i : I) := ⟪u j.val, b i⟫_ℂ
  let D := B - ContinuousLinearMap.id ℂ E
  let G := fun s : Finset J => compression D u s
  have hd : Summable (fun i => ‖d i‖) := by
    simpa only [d, Complex.norm_real] using ht.norm
  have ha (s : Finset J) (i : I) : (∑ j : s, ‖a s j i‖^2) ≤ 1 := by
    rw [Finset.sum_coe_sort s (fun j => ‖⟪u j,b i⟫_ℂ‖^2)]
    simpa only [b.orthonormal.norm_eq_one i,
        one_pow] using u.orthonormal.sum_inner_products_le (s := s) (b i)
  have hD : D.IsSymmetric := hB.sub LinearMap.IsSymmetric.id
  have hDe (i : I) : D (b i) = d i • b i := by
    change B (b i) - b i = _
    rw [he]
    simp [d,sub_smul]
  have hG (s : Finset J) (j k : s) :
      HasSum (fun i => a s j i * d i * conj (a s k i)) (G s j k) := by
    have h := b.hasSum_inner_mul_inner (u j.val) (D (u k.val))
    refine h.congr_fun (fun i => ?_)
    have hswap : ⟪b i, D (u k.val)⟫_ℂ = ⟪D (b i),u k.val⟫_ℂ := (hD _ _).symm
    rw [hswap, hDe i, inner_smul_left]
    simp only [a, d, Complex.conj_ofReal, inner_conj_symm]
    ring
  have hP (i k : I) : Tendsto (fun s : Finset J => projEntry (a s) i k) atTop
      (𝓝 (if i = k then 1 else 0)) := by
    have h := u.hasSum_inner_mul_inner (b i) (b k)
    rw [orthonormal_iff_ite.mp b.orthonormal] at h
    change Tendsto (fun s : Finset J => ∑ j : s, conj ⟪u j.val,b i⟫_ℂ * ⟪u j.val,b k⟫_ℂ)
      atTop _
    simp_rw [Finset.sum_coe_sort _ (fun j => conj ⟪u j,b i⟫_ℂ * ⟪u j,b k⟫_ℂ), inner_conj_symm]
    exact h
  have h := noninvariant_section_limit a d G ha hd hG hP
  have hc (s : Finset J) : 1 + G s = compression B u s := by
    ext j k
    change (1 : Matrix s s ℂ) j k + ⟪u j.val, B (u k.val) - u k.val⟫_ℂ = _
    rw [inner_sub_right, orthonormal_iff_ite.mp u.orthonormal]
    simp only [compression, Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]
    ring
  have hx : HasProd x (∏' i, x i) := by
    have hp := hasProd_one_add_of_hasSum_prod (f := fun i => x i-1) (a := ∑' s : Finset I, ∏ i ∈ s,
        (x i-1)) <|
      (Summable.of_norm_bounded (summable_minor_weight hd) (fun s => by
        simpa only [d,Complex.norm_real] using Finset.norm_prod_le s (fun i => x i - 1))).hasSum
    have hxm : Multipliable x := ⟨_, hp.congr_fun (fun i => by ring)⟩
    exact hxm.hasProd
  have hx' : HasProd (fun i => (x i : ℂ)) ((∏' i, x i : ℝ) : ℂ) :=
    hx.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
  have hprod : (∏' i, (1 + d i)) = ((∏' i, x i : ℝ) : ℂ) := by
    simpa [d] using hx'.tprod_eq
  simpa only [hc,hprod] using h

end C182Fredholm
