/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Projection.PosSemidefSupport
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.FunctionalCalculus.CfcConjugation

/-!
# Order comparison with the spectral support projection

A positive contraction lies below its range projection, and a positive matrix bounded by `J`
lies below `J` times its range projection. These comparisons are used in the range-projection
reduction of ALVV, arXiv:1602.08828v2, Section 6.1, lines 1457–1460, and in the replacement of
the positive terms of a frustration-free Hamiltonian by their range projections before a sweep
(`ContinuousLinearMap.norm_pow_complementProd_le_of_gap`). `PosSemidef.le_smul_supportProj` is
moved from TNLean, `TNLean/PEPS/AreaLaw/FrustrationFree/RangeProjection.lean` at commit
`414a18fb88`, with no change to the statement.

The support projection of a Hermitian matrix commutes with transpose
(`IsHermitian.supportProj_transpose`). On a compact nonempty family of
nonzero positive semidefinite matrices sharing one kernel, minimizing
quadratic-form ratios on the fixed support yields a single positive lower
order scale across all pairs
(`exists_pos_sub_smul_posSemidef_of_isCompact_of_common_kernel`).
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- The existing spectral support projection is the indicator of the nonzero
spectrum applied to the same Hermitian matrix. ALVV, arXiv:1602.08828v2,
Section 6.1, lines 1457–1460. -/
theorem IsHermitian.supportProj_eq_cfc (hA : A.IsHermitian) :
    hA.supportProj = cfc (fun x : ℝ ↦ if x ≠ 0 then 1 else 0) A := by
  rw [hA.cfc_eq]
  unfold Matrix.IsHermitian.supportProj Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : hA.eigenvalues i = 0 <;> simp [hi]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The spectral support projection is a star projection on any finite index
space. ALVV, arXiv:1602.08828v2, Section 6.1, lines 1457–1460. -/
theorem IsHermitian.isStarProjection_supportProj (hA : A.IsHermitian) :
    IsStarProjection hA.supportProj := by
  rw [isStarProjection_iff']
  exact ⟨hA.supportProj_idem, hA.supportProj_isHermitian⟩

/-- A positive contraction is dominated by its actual range projection.
ALVV, arXiv:1602.08828v2, Section 6.1, lines 1457–1460. -/
theorem PosSemidef.le_supportProj_of_norm_le_one (hA : A.PosSemidef)
    (hnorm : ‖A‖ ≤ 1) : A ≤ hA.supportProj := by
  cases isEmpty_or_nonempty n with
  | inl hn =>
    have := hn
    exact le_of_eq (Subsingleton.elim _ _)
  | inr hn =>
    have := hn
    change A ≤ hA.isHermitian.supportProj
    rw [hA.isHermitian.supportProj_eq_cfc]
    conv_lhs => rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
    refine cfc_mono (fun x hx ↦ ?_) (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)
    split_ifs with hx0
    · exact (le_abs_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hnorm)
    · simp only [not_not] at hx0
      simp [hx0]

/-- A positive semidefinite matrix bounded by `J` lies below `J` times its range projection:
`A ≤ J Π_A`. For `J > 0` this is `A / J ≤ Π_A` for the positive contraction `A / J`. -/
theorem PosSemidef.le_smul_supportProj {A : Matrix n n ℂ} (hA : A.PosSemidef) {J : ℝ}
    (hAJ : A ≤ J • (1 : Matrix n n ℂ)) : A ≤ J • hA.supportProj := by
  have hsa : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  have hspec : ∀ x ∈ spectrum ℝ A, x ≤ J := by
    rw [← Algebra.algebraMap_eq_smul_one] at hAJ
    exact (le_algebraMap_iff_spectrum_le hsa).mp hAJ
  change A ≤ J • hA.isHermitian.supportProj
  have hc := A.finite_real_spectrum.continuousOn (fun x : ℝ ↦ if x ≠ 0 then (1 : ℝ) else 0)
  rw [hA.isHermitian.supportProj_eq_cfc, ← cfc_const_mul J _ A hc]
  conv_lhs => rw [← cfc_id' ℝ A hsa]
  refine cfc_mono (fun x hx ↦ ?_) (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)
  by_cases hx0 : x = 0
  · simp [hx0]
  · simpa [hx0] using hspec x hx

/-- Replacing every positive term by its range projection preserves the
kernel of their sum. ALVV, arXiv:1602.08828v2, Section 6.1, lines 1457–1460.
No bound on the norms of the original terms is required for this identity. -/
theorem PosSemidef.sum_supportProj_mulVec_eq_zero_iff
    {ι : Type*} [Fintype ι] {h : ι → Matrix n n ℂ}
    (hh : ∀ i, (h i).PosSemidef) (x : n → ℂ) :
    (∑ i, (hh i).supportProj) *ᵥ x = 0 ↔ (∑ i, h i) *ᵥ x = 0 := by
  have hp (i : ι) : ((hh i).supportProj).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp
      ((hh i).isHermitian.isStarProjection_supportProj).nonneg
  constructor
  · intro hx
    have hi (i : ι) := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero hp hx i
    have hz (i : ι) : h i *ᵥ x = 0 := by
      rw [← (hh i).mul_supportProj_self, ← Matrix.mulVec_mulVec, hi i, Matrix.mulVec_zero]
    simp only [Matrix.sum_mulVec, hz, Finset.sum_const_zero]
  · intro hx
    have hi (i : ι) := PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero hh hx i
    have hz (i : ι) : (hh i).supportProj *ᵥ x = 0 :=
      (hh i).supportProj_mulVec_eq_zero_of_mulVec_eq_zero x (hi i)
    simp only [Matrix.sum_mulVec, hz, Finset.sum_const_zero]

/-- The support projection of a Hermitian matrix commutes with transpose. -/
theorem IsHermitian.supportProj_transpose {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.transpose.supportProj = hA.supportProjᵀ := by
  let f : ℝ → ℝ := fun x ↦ if x ≠ 0 then 1 else 0
  rw [hA.transpose.supportProj_eq_cfc, hA.supportProj_eq_cfc]
  exact (cfc_transpose hA f).symm

section CommonSupport

omit [DecidableEq n]

open Set

private def quadRe (A : Matrix n n ℂ) (z : n → ℂ) : ℝ :=
  (star z ⬝ᵥ A *ᵥ z).re

private theorem continuous_quadRe :
    Continuous (fun t : Matrix n n ℂ × (n → ℂ) ↦ quadRe t.1 t.2) := by
  unfold quadRe dotProduct Matrix.mulVec
  fun_prop

private theorem quadRe_pos_of_mulVec_ne_zero {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {z : n → ℂ} (hz : A *ᵥ z ≠ 0) : 0 < quadRe A z := by
  have hnon := hA.dotProduct_mulVec_nonneg z
  have hre : 0 ≤ (star z ⬝ᵥ A *ᵥ z).re := hnon.1
  apply lt_of_le_of_ne hre
  intro h
  apply hz
  apply hA.dotProduct_mulVec_zero_iff.mp
  apply Complex.ext
  · exact h.symm
  · exact hnon.2.symm

private theorem quadRe_mulVec_support {A P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hPA : P * A = A) (hAP : A * P = A) (z : n → ℂ) :
    quadRe A (P *ᵥ z) = quadRe A z := by
  simp only [quadRe, Matrix.star_mulVec, hP.eq, Matrix.mulVec_mulVec, hAP,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPA]

/-- Every pair in a compact nonempty family of nonzero positive semidefinite
matrices with one common kernel admits the same positive lower scale.
Minimizing quadratic-form ratios on the fixed support avoids needing
continuity of the support pseudoinverse. -/
theorem exists_pos_sub_smul_posSemidef_of_isCompact_of_common_kernel
    {K : Set (Matrix n n ℂ)} (hc : IsCompact K) (hn : K.Nonempty)
    (hp : ∀ A ∈ K, A.PosSemidef) (hnz : ∀ A ∈ K, A ≠ 0)
    (hk : ∀ A ∈ K, ∀ B ∈ K, ∀ z, A *ᵥ z = 0 ↔ B *ᵥ z = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ A ∈ K, ∀ B ∈ K, (A - a • B).PosSemidef := by
  classical
  obtain ⟨R, hR⟩ := hn
  let P := (hp R hR).supportProj
  have hP : P.IsHermitian := (hp R hR).supportProj_isHermitian
  have hid : P * P = P := (hp R hR).supportProj_idem
  have hright (A : Matrix n n ℂ) (hA : A ∈ K) : A * P = A :=
    (hp R hR).isHermitian.mul_supportProj_eq_self_of_mulVec_kernel_le
      (fun z hz ↦ (hk R hR A hA z).mp hz)
  have hleft (A : Matrix n n ℂ) (hA : A ∈ K) : P * A = A := by
    simpa only [Matrix.conjTranspose_mul, hP.eq, (hp A hA).isHermitian.eq] using
      congrArg Matrix.conjTranspose (hright A hA)
  let U := Metric.sphere (0 : n → ℂ) 1 ∩ {z | P *ᵥ z = z}
  have hPcont : Continuous (fun z : n → ℂ ↦ P *ᵥ z) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hU : IsCompact U := (isCompact_sphere _ _).inter_right
    (isClosed_eq hPcont continuous_id)
  have hunit (z : n → ℂ) (hz : z ≠ 0) (hfix : P *ᵥ z = z) :
      ((‖z‖ : ℂ)⁻¹ • z) ∈ U := by
    refine ⟨?_, ?_⟩
    · simp [norm_smul, norm_ne_zero_iff.mpr hz]
    · change P *ᵥ ((‖z‖ : ℂ)⁻¹ • z) = (‖z‖ : ℂ)⁻¹ • z
      rw [Matrix.mulVec_smul, hfix]
  have hproj (z : n → ℂ) : P *ᵥ (P *ᵥ z) = P *ᵥ z := by
    rw [Matrix.mulVec_mulVec, hid]
  have hU_ne : U.Nonempty := by
    have hP₀ : P ≠ 0 := by
      intro hzero
      apply hnz R hR
      simpa [hzero] using (hright R hR).symm
    obtain ⟨z, hz⟩ : ∃ z, P *ᵥ z ≠ 0 := by
      by_contra! h
      exact hP₀ (Matrix.ext_iff_mulVec.mpr (by simpa using h))
    exact ⟨_, hunit _ hz (hproj z)⟩
  have hUpos (A : Matrix n n ℂ) (hA : A ∈ K) (z : n → ℂ) (hz : z ∈ U) :
      0 < quadRe A z := by
    apply quadRe_pos_of_mulVec_ne_zero (hp A hA)
    intro hzero
    have hRz := (hk A hA R hR z).mp hzero
    have hPz := (hp R hR).supportProj_mulVec_eq_zero_of_mulVec_eq_zero z hRz
    have hz0 : z = 0 := hz.2.symm.trans hPz
    simpa [hz0] using hz.1
  let V := K ×ˢ K ×ˢ U
  let f (t : Matrix n n ℂ × (Matrix n n ℂ × (n → ℂ))) :=
    quadRe t.1 t.2.2 / quadRe t.2.1 t.2.2
  have hf : ContinuousOn f V := by
    apply (continuous_quadRe.comp (continuous_fst.prodMk
      (continuous_snd.snd))).continuousOn.div
    · exact (continuous_quadRe.comp (continuous_snd.fst.prodMk
        (continuous_snd.snd))).continuousOn
    · exact fun t ht ↦ (hUpos _ ht.2.1 _ ht.2.2).ne'
  obtain ⟨z₀, hz₀⟩ := hU_ne
  have hV : V.Nonempty := ⟨(R, R, z₀), hR, hR, hz₀⟩
  obtain ⟨t, ht, hmin⟩ := (hc.prod (hc.prod hU)).exists_isMinOn hV hf
  let a := f t
  have ha : 0 < a := div_pos (hUpos _ ht.1 _ ht.2.2) (hUpos _ ht.2.1 _ ht.2.2)
  refine ⟨a, ha, fun A hA B hB ↦ ?_⟩
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hp A hA).isHermitian.sub ((hp B hB).isHermitian.smul (IsSelfAdjoint.all a)))
  intro z
  let w := P *ᵥ z
  have hqa := quadRe_mulVec_support hP (hleft A hA) (hright A hA) z
  have hqb := quadRe_mulVec_support hP (hleft B hB) (hright B hB) z
  have hreal : 0 ≤ quadRe A z - a * quadRe B z := by
    rw [← hqa, ← hqb]
    by_cases hw : w = 0
    · change 0 ≤ quadRe A w - a * quadRe B w
      simp [hw, quadRe]
    have hmin' := hmin (show (A, B, (‖w‖ : ℂ)⁻¹ • w) ∈ V from
      ⟨hA, hB, hunit _ hw (hproj z)⟩)
    have hpos := hUpos B hB _ (hunit _ hw (hproj z))
    have hle := (le_div_iff₀ hpos).1 hmin'
    have hscale (M : Matrix n n ℂ) :
        quadRe M ((‖w‖ : ℂ)⁻¹ • w) = (‖w‖⁻¹ * ‖w‖⁻¹) * quadRe M w := by
      simp [quadRe, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_assoc]
    change a * quadRe B _ ≤ quadRe A _ at hle
    rw [hscale, hscale] at hle
    have hfac : 0 < ‖w‖⁻¹ * ‖w‖⁻¹ := by positivity
    have hm : a * quadRe B w ≤ quadRe A w := by
      apply (mul_le_mul_iff_right₀ hfac).1
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hle
    exact sub_nonneg.mpr hm
  have hAq := (hp A hA).dotProduct_mulVec_nonneg z
  have hBq := (hp B hB).dotProduct_mulVec_nonneg z
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    ← Complex.coe_smul, smul_eq_mul]
  constructor
  · simpa [quadRe, Complex.sub_re, Complex.re_ofReal_mul] using hreal
  · simp [Complex.sub_im, ← hAq.2, ← hBq.2]

end CommonSupport

end Matrix
