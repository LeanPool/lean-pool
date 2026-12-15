/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.ProductExteriorMatch
public import LeanPool.C182DirectionalRank.C182Rank.TransverseBandwidth

/-! The *constructed* sinc-modulated transverse L² subspace supplies the
leakage and cyclic-band premises of the product proof. This is the planar
case: all coefficients use a globally orthonormal basis of the actual span. -/

@[expose] public section
noncomputable section
namespace U22P
open MeasureTheory Set Complex Filter C182Rank
open scoped Topology FourierTransform
variable {ι : Type*} [Fintype ι] {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem rowMix_rep (u : ι → Lp ℂ 2 μ) (q : ι → ℂ) :
    ⇑(∑ j, q j • u j) =ᵐ[μ] rowMix u q := by
  have hh := Lp.coeFn_fun_finsetSum Finset.univ (fun i => q i • u i)
  have hs : ∀ᵐ y ∂μ, ∀ i, (q i • u i) y = q i * u i y :=
    ae_all_iff.mpr fun i => Lp.coeFn_smul (q i) (u i)
  filter_upwards [hh,hs] with y hy hz
  rw [hy]; simp only [hz,rowMix]

/-- The transverse orthonormal basis vector in the frame of size `M + 1`. -/
def sincFrame {a : ℝ} (ha : 0 < a) (M : ℕ) (i : Fin (M + 1)) : TransverseL2 :=
  (transverseOrthobasis ha M (M+1) i).val

theorem sincFrame_ortho {a : ℝ} (ha : 0 < a) (M : ℕ) : Orthonormal ℂ (sincFrame ha M) :=
  (transverseSpan ha M (M+1)).subtypeₗᵢ.orthonormal_comp_iff.mpr (transverseOrthobasis ha M
      (M+1)).orthonormal

/-- The exponential rate in the transverse sinc-frame estimate. -/
def sincRate (w A : ℝ) := Real.log 2/40 * A*w

theorem actual_sinc_frame {w A : ℝ} (hw : 0 < w) (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∃ M : ℕ, A*w*R/10 ≤ (M:ℝ)+1 ∧
      (∀ i, ∃ f : ℝ → ℂ, Integrable f ∧ MemLp f 2 (volume : Measure ℝ) ∧
        (∀ ξ ∉ Icc (-(A*R)) (A*R), f ξ=0) ∧
        (⇑(sincFrame (inv_pos.mpr hw) M i) =ᵐ[volume] (𝓕⁻ f : ℝ → ℂ))) ∧
      ∀ q : Fin (M+1) → ℂ, massOn volume {y : ℝ | w≤|y|} (rowMix (sincFrame (inv_pos.mpr hw) M) q) ≤
        Real.exp (-(sincRate w A)*R)*∑ i, ‖q i‖^2 := by
  let a := w⁻¹
  have ha : 0<a := inv_pos.mpr hw
  let τ := sincRate w A
  have hτ : 0<τ := by dsimp [τ,sincRate]; positivity
  have hbig : Tendsto (fun R : ℝ => A*R) atTop atTop := tendsto_id.const_mul_atTop hA
  have hg := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
      hτ)).eventually_ge_atTop (16*a*transverseMass a)
  filter_upwards [hbig.eventually_ge_atTop (20*a),hg] with R hB hpow
  obtain ⟨M,card,band,budget⟩ := transverse_span_at_bandwidth ha hB
  refine ⟨M,?_,fun i => transverse_span_band ha M band (transverseOrthobasis ha M (M+1) i),?_⟩
  · apply card.trans'; dsimp [a]; field_simp; nlinarith
  intro q
  let v : transverseSpan ha M (M+1) := ∑ i, q i • transverseOrthobasis ha M (M+1) i
  have rep : ⇑v.val =ᵐ[volume] rowMix (sincFrame ha M) q := by
    have e : v.val=∑ i, q i • sincFrame ha M i := by simp [v,sincFrame]
    rw [e]; exact rowMix_rep _ _
  have meas (T : Set ℝ) : transverseEnergy (⇑v.val) T = massOn volume T (rowMix (sincFrame ha M)
      q) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae rep] with x hx; rw [hx]
  have hn : ‖v.val‖^2 = ∑ j, ‖q j‖^2 := by
    rw [←rowMix_energy _ (sincFrame_ortho ha M) q,←meas,transverseEnergy,setIntegral_univ,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner
          (𝕜:=ℂ) v.val v.val)]
    apply integral_congr_ae; filter_upwards with x; exact (InnerProductSpace.norm_sq_eq_re_inner
        (𝕜:=ℂ) _).symm
  have ht : transverseTail a={y : ℝ | w≤|y|} := by simp [transverseTail,a]
  have bnd := budget v
  rw [meas,ht,hn] at bnd
  apply bnd.trans; apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
  dsimp only [Function.comp_apply,id_eq]; rw [←Real.exp_add]; congr 1; dsimp [τ,sincRate,
      a]; field_simp; ring

end U22P
