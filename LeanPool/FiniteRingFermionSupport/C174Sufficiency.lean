/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174HeadlineModel

import LeanPool.FiniteRingFermionSupport.C174BathNonzero
import LeanPool.FiniteRingFermionSupport.C174FockBasis
import LeanPool.FiniteRingFermionSupport.C174FourierFilters

/-!
# Same-support reversible realization from feasible Gram matrices

The witness consists of every translate of every gain or loss factor row.
Its two matrix generators equal the balanced modal baths. A nonzero sampled
rate forces a nonscalar jump in the original translated family.
-/

open scoped BigOperators Matrix
open C174Fock C174Density C174FockDensity C174Fourier C174GramFilters C174Noise

@[expose] public section

noncomputable section

namespace C174Headline

variable {N r : ℕ} [NeZero N]

private abbrev Filter (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

private abbrev JumpIndex (r N : ℕ) := Fin r × (Fin N × Bool)

private def filterJump (U V : Filter r) : JumpIndex r N → Op N
  | (i, j, true) => lossRows ann V i j
  | (i, j, false) => gainRows ann U i j

private theorem filterJump_linear (U V : Filter r) (k : JumpIndex r N) :
    LinearLocalJump r (filterJump U V k) := by
  rcases k with ⟨i, j, b⟩
  cases b
  · exact ⟨j, fun s => star (U i s), Or.inr rfl⟩
  · exact ⟨j, V i, Or.inl rfl⟩

private theorem sum_filterJump (U V : Filter r) (L : Op N → Op N) :
    (∑ k : JumpIndex r N, L (filterJump U V k)) =
      ∑ i, ∑ j, (L (lossRows ann V i j) + L (gainRows ann U i j)) := by
  simp [Fintype.sum_prod_type, Fintype.univ_bool, filterJump]

private theorem schBath_filterJump (U V : Filter r) (X : Op N) :
    schBath (filterJump U V) X =
      C174Bath.bathSch ann (fun m => filterRate U (node m)) (fun m => filterRate V (node m)) X := by
  unfold schBath
  rw [sum_filterJump U V (fun J => C174Fourier.schD J X)]
  exact sum_schD_filterRows ann U V X

private theorem heisBath_filterJump (U V : Filter r) (X : Op N) :
    heisBath (filterJump U V) X =
      C174Bath.bathHeis ann
        (fun m => filterRate U (node m)) (fun m => filterRate V (node m)) X := by
  unfold heisBath
  rw [sum_filterJump U V (fun J => C174Fourier.heisD J X)]
  exact sum_heisD_filterRows ann U V X

private theorem translate_bathSch (gain loss : Fin N → ℝ) (t : ZMod N) (X : Op N) :
    translateOp t (C174Bath.bathSch ann gain loss X) =
      C174Bath.bathSch ann gain loss (translateOp t X) := by
  have hAdd (Y Z : Op N) : translateOp t (Y + Z) = translateOp t Y + translateOp t Z := by
    simp only [translateOp, Matrix.mul_add, Matrix.add_mul]
  have hD (V Y : Op N) : C174Bath.schD V Y = C174Fourier.schD V Y := rfl
  simp only [C174Bath.bathSch, C174Bath.modalSch, translateOp_sum, hAdd, translateOp_smul,
    hD, ann_conjTranspose, translateOp_schD_ann, translateOp_schD_cre]

private theorem filterJump_noise_pos (hr : r ≤ N) (U V : Filter r)
    (hMass : coefficientMass U + coefficientMass V = 1) :
    0 < noiseRate (filterJump U V : JumpIndex r N → Op N) := by
  apply (noiseRate_pos_iff _).mpr
  obtain ⟨m, hGain | hLoss⟩ := exists_positive_sample (node : Fin N → ℂ) node_injective hr U V hMass
  · rw [filterRate] at hGain
    obtain ⟨i, j, hj⟩ := C174Bath.gain_family_nonscalar_at ann (fun i => U i) m
      (ladder_smul_ne_scalar m true) (by simpa only [amplitude_eq_mulVec] using hGain.ne')
    exact ⟨(i, j, false), fun ⟨z, hz⟩ => hj z hz⟩
  · rw [filterRate] at hLoss
    obtain ⟨i, j, hj⟩ := C174Bath.loss_family_nonscalar_at ann (fun i => V i) m
      (ladder_smul_ne_scalar m true) (by simpa only [amplitude_eq_mulVec] using hLoss.ne')
    exact ⟨(i, j, true), fun ⟨z, hz⟩ => hj z hz⟩

/-- Theorem 1 (3) ⇒ (4) for the full faithful product target in the stated
cyclic CAR support convention. The constructed jumps have `K = 0`. -/
theorem reversibleLinearBath_of_gram (hr : r ≤ N) {f : Fin N → ℝ}
    (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (h : GramFeasible r f) : ReversibleLinearBath r f := by
  obtain ⟨U, V, hMass, hRates⟩ := (gram_feasibility_iff_filters node f h1).mp h
  have hBalance (m : Fin N) : filterRate U (node m) = odds f m * filterRate V (node m) := by
    rw [odds, div_mul_eq_mul_div]
    exact (eq_div_iff (sub_pos.mpr (h1 m)).ne').mpr (by
      rw [mul_comm (filterRate U (node m))]
      exact hRates m)
  have hOdds (m : Fin N) : odds f m ≠ 0 := (odds_pos f h0 h1 m).ne'
  have hMod (m : Fin N) : ann m * density f = odds f m • (density f * ann m) := by
    ext p q
    rw [Matrix.smul_apply, Complex.real_smul]
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun X : Op N => X p q) (density_ann_modular f h1 m)
  have hSqrt (m : Fin N) : √(odds f m) ≠ 0 := (Real.sqrt_pos.2 (odds_pos f h0 h1 m)).ne'
  have hHalfMod (m : Fin N) : ann m * halfDensity f = √(odds f m) • (halfDensity f * ann m) := by
    ext p q
    rw [Matrix.smul_apply, Complex.real_smul]
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun X : Op N => X p q) (halfDensity_ann_modular f h0 h1 m)
  have hHalfBalance (m : Fin N) : filterRate U (node m) =
      (√(odds f m) * √(odds f m)) * filterRate V (node m) := by
    rw [Real.mul_self_sqrt (odds_pos f h0 h1 m).le]
    exact hBalance m
  refine ⟨JumpIndex r N, inferInstance, filterJump U V, filterJump_linear U V,
    filterJump_noise_pos hr U V hMass, ?_, ?_, ?_, ?_⟩
  · rw [schBath_filterJump]
    exact C174Bath.bath_stationary (density_star f) hOdds hMod hBalance
  · intro t X
    rw [schBath_filterJump, schBath_filterJump]
    exact translate_bathSch _ _ t X
  · intro X Y
    rw [heisBath_filterJump, heisBath_filterJump]
    exact C174Bath.bath_gns_symmetric (density_star f) hOdds hMod hBalance X Y
  · intro X Y
    rw [heisBath_filterJump, heisBath_filterJump]
    exact C174Bath.bath_kms_symmetric (halfDensity_star f) hSqrt hHalfMod hHalfBalance X Y

end C174Headline

end

end
