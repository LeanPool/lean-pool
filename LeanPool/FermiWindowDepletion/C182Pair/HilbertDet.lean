/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C182Pair.SpectralBudget
public import LeanPool.FermiWindowDepletion.Fredholm.BlockConjugation
public import LeanPool.C182DirectionalRank.C182Rank.CompactDiagonalization
public import LeanPool.C182DirectionalRank.C182Rank.HilbertSchmidtCompact

/-! Unconditional fixed-radius identity for the normalized right Schur factor on
an actual compact Hilbert operator. No supplied eigenlist, singular values or determinant
limit. The finite ON-system trace budget and strict operator gap are explicit inputs. -/

@[expose] public section

noncomputable section
open Filter ContinuousLinearMap C182Fredholm
open scoped Topology
namespace C182Pair
universe u
variable {H : Type u} {Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
theorem hilbert_schur_factor {J : Type u} [DecidableEq J] (G : H →L[ℂ] Y)
    (u : HilbertBasis J ℂ H) {B : ℝ} (gap : ‖G‖ < 1)
    (budget : ∀ {I : Type u} (v : I → H), Orthonormal ℂ v →
        ∀ s : Finset I, ∑ i ∈ s, ‖G (v i)‖^2 ≤ B) :
    ∃ (I : Type u) (b : HilbertBasis I ℂ H) (x : I → ℝ),
      (∀ i, (G.adjoint ∘L G) (b i) = (x i : ℂ) • b i) ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ ‖G‖^2) ∧ Summable x ∧ (∑' i, x i ≤ B) ∧
      Summable (fun i => cost (x i)) ∧
      Tendsto (fun s : Finset J => -Real.log ((compression
        (ContinuousLinearMap.id ℂ H - G.adjoint ∘L G) u s).det.re))
        atTop (𝓝 (∑' i, cost (x i))) := by
  classical
  have sumv {I : Type u} (v : I → H) (h : Orthonormal ℂ v) :
      Summable (fun i => ‖G (v i)‖^2) := summable_of_sum_le (fun _ => sq_nonneg _) (budget v h)
  let P := G.adjoint ∘L G
  have hc := C182Rank.isCompactOperator_of_hilbertBasis_sq_summable G u (sumv u u.orthonormal)
  have hcP : IsCompactOperator P := hc.clm_comp G.adjoint
  have hs : P.IsSymmetric := by
    intro v w
    change inner ℂ (G.adjoint (G v)) w = inner ℂ v (G.adjoint (G w))
    rw [adjoint_inner_left, adjoint_inner_right]
  obtain ⟨I, b, x, hx⟩ := C182Rank.compact_real_eigenbasis P hcP hs
  have hread (i) : x i = ‖G (b i)‖^2 := by
    have hnorm := G.apply_norm_sq_eq_inner_adjoint_right (b i)
    change _ = (inner ℂ (b i) (P (b i))).re at hnorm
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at hnorm
    simpa using hnorm.symm
  have hband (i) : 0 ≤ x i ∧ x i ≤ ‖G‖^2 := by
    rw [hread]
    have hnorm : ‖G (b i)‖ ≤ ‖G‖ := by
      simpa [b.orthonormal.norm_eq_one] using G.le_opNorm (b i)
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hnorm 2⟩
  have ht : Summable x := by simpa only [←hread] using sumv b b.orthonormal
  have hB : ∑' i, x i ≤ B := by
    apply ht.tsum_le_of_sum_le
    intro s
    simpa only [hread] using budget b b.orthonormal s
  let δ := 1-‖G‖^2
  have hδ : 0 < δ := by
    dsimp [δ]
    have hpos : 0 < 1 + ‖G‖ := by positivity
    nlinarith [sq_nonneg ‖G‖, mul_pos (sub_pos.mpr gap) hpos]
  have floor (i) : δ ≤ 1-x i := sub_le_sub_left (hband i).2 1
  have hlog : Summable (fun i => Real.log (1-x i)) :=
    (ht.div_const δ).of_norm_bounded (fun i => singleton_log_bound hδ (hband i).1 (floor i))
  obtain ⟨hprod, hpos⟩ := singleton_product_positive x hδ (fun i => (hband i).1) floor ht
  let D := ContinuousLinearMap.id ℂ H-P
  have hD : D.IsSymmetric := LinearMap.IsSymmetric.id.sub hs
  have eig (i) : D (b i) = ((1-x i : ℝ) : ℂ) • b i := by
    change b i - P (b i) = _
    rw [hx];push_cast;rw [sub_smul, one_smul]
  have hsum : Summable (fun i => (1-x i)-1) := by simpa only [sub_sub_cancel_left] using ht.neg
  have hdet := hilbert_basis_compression_det D hD b _ eig hsum u
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp hdet
  have hfinal := ((Real.continuousAt_log hpos.ne').tendsto.comp hreal).neg
  refine ⟨I, b, x, hx, hband, ht, hB, hlog.neg, ?_⟩
  rw [hprod.tprod_eq, Real.log_exp] at hfinal
  simpa only [Function.comp_apply, D, P, cost, tsum_neg] using hfinal
end C182Pair
