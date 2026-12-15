/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralActiveRates
public import LeanPool.C149.C149QubitFaithfulExactLower

/-! Arbitrary complex rank-one qubit directions.  The source angle parameter
is derived from the actual weighted orthogonality, with no real-basis premise. -/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace C149.GeneralQubitComplexGeometry
open C149.DRE44OnePlane C149.OnePlaneScalar C149.DRE43Completion

private theorem normSq_expand (z : ℂ) : Complex.normSq z=z.re^2+z.im^2 := by
  simp [Complex.normSq_apply,pow_two]

/-- Complex two-column Lagrange identity, before any weighted geometry. -/
theorem normSq_det_add_overlap (u v r s : ℂ) :
    Complex.normSq (u*s-v*r)+Complex.normSq (star u*r+star v*s)=
      (Complex.normSq u+Complex.normSq v)*(Complex.normSq r+Complex.normSq s) := by
  simp only [normSq_expand,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The weighted determinant identity, valid for unrestricted complex entries. -/
theorem weighted_det_identity (p q : ℝ) (u v r s : ℂ) :
    (p*Complex.normSq u+q*Complex.normSq v)*
      (p*Complex.normSq r+q*Complex.normSq s)-
      Complex.normSq ((p:ℂ)*star u*r+(q:ℂ)*star v*s)=
        p*q*Complex.normSq (u*s-v*r) := by
  simp only [normSq_expand,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The adjugate trace identity for two columns. It allows a direct join to
trace one without choosing phases for either direction. -/
theorem weighted_trace_identity (p q : ℝ) (u v r s : ℂ) :
    (p*Complex.normSq u+q*Complex.normSq v)*(Complex.normSq r+Complex.normSq s)+
      (p*Complex.normSq r+q*Complex.normSq s)*(Complex.normSq u+Complex.normSq v)-
      2*(((p:ℂ)*star u*r+(q:ℂ)*star v*s)*
        star (star u*r+star v*s)).re =
      (p+q)*Complex.normSq (u*s-v*r) := by
  simp only [normSq_expand,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The geometric capacity pair is exactly the source root pair. Neither
ordering of the two original labels is assumed. The equal-spectrum case is
included in the same statement. -/
theorem weighted_unit_geometry (p q : ℝ) (u v r s : ℂ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hf : Complex.normSq u + Complex.normSq v = 1)
    (hw : Complex.normSq r + Complex.normSq s = 1)
    (hcross : (p : ℂ) * star u * r + (q : ℂ) * star v * s = 0) :
    let k := p*Complex.normSq u+q*Complex.normSq v
    let l := p*Complex.normSq r+q*Complex.normSq s
    let z := k+l
    0< k ∧ 0< l ∧ 4*p*q≤ z ∧ z≤1 ∧ k*l=p*q*z ∧
      Complex.normSq (star u*r+star v*s)=1-z ∧
      max k l=mPlus p q z := by
  dsimp only
  let k := p*Complex.normSq u+q*Complex.normSq v
  let l := p*Complex.normSq r+q*Complex.normSq s
  have hk : 0< k := by
    dsimp [k]
    have hu := Complex.normSq_nonneg u
    have hv := Complex.normSq_nonneg v
    have hmin : 0 < min p q := lt_min hp hq
    have hb : min p q ≤ p*Complex.normSq u+q*Complex.normSq v := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left p q)) hu,
        mul_nonneg (sub_nonneg.mpr (min_le_right p q)) hv]
    exact hmin.trans_le hb
  have hl : 0< l := by
    dsimp [l]
    have hr := Complex.normSq_nonneg r
    have hs := Complex.normSq_nonneg s
    have hmin : 0 < min p q := lt_min hp hq
    have hb : min p q ≤ p*Complex.normSq r+q*Complex.normSq s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left p q)) hr,
        mul_nonneg (sub_nonneg.mpr (min_le_right p q)) hs]
    exact hmin.trans_le hb
  have htrace := weighted_trace_identity p q u v r s
  rw [hf,hw,hcross,hpq] at htrace
  simp only [mul_one,zero_mul,Complex.zero_re,mul_zero,sub_zero,one_mul] at htrace
  change k+l=Complex.normSq (u*s-v*r) at htrace
  have hdet := weighted_det_identity p q u v r s
  rw [hcross,Complex.normSq_zero,sub_zero,←htrace] at hdet
  change k*l=p*q*(k+l) at hdet
  have hover := normSq_det_add_overlap u v r s
  rw [hf,hw,←htrace] at hover
  have hhi : k+l≤1 := by nlinarith [Complex.normSq_nonneg (star u*r+star v*s)]
  have hlo : 4*p*q≤ k+l := by
    have hsq : 0≤(k-l)^2 := sq_nonneg _
    have hz : 0< k+l := add_pos hk hl
    nlinarith
  have hdisc : (k+l)*((k+l)-4*p*q)=(k-l)^2 := by nlinarith [hdet]
  have hroot : max k l=mPlus p q (k+l) := by
    unfold mPlus
    rw [hdisc,Real.sqrt_sq_eq_abs]
    rcases le_total k l with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  exact ⟨hk,hl,hlo,hhi,hdet,by linarith,hroot⟩

end C149.GeneralQubitComplexGeometry
