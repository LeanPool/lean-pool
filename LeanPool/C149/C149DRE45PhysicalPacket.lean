/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE45MassCap

/-! DRE45 G3--G5/C1--C4: extract actual positive singular pairs from
arbitrary complex tau-orthogonal partial frames. No comparison matrix is
restricted or pinched; the packet depends only on tau,U,W. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE45PhysicalPacket

variable {k I J : Type*} [Fintype k] [DecidableEq k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Extract a matrix column as a matrix indexed on the right by `Unit`. -/
def column {a b : Type*} (A : Matrix a b ℂ) (i : b) : Matrix a Unit ℂ :=
  A.submatrix id (fun _ => i)

private lemma column_gram {a b : Type*} [Fintype a]
    (A B : Matrix a b ℂ) (i : b) :
    (column A i)ᴴ * column B i =
      (Aᴴ * B).submatrix (fun _ : Unit => i) (fun _ : Unit => i) := by
  ext a b
  cases a; cases b
  rfl

omit [DecidableEq k] in
private lemma real_mass (tau : Matrix k k ℂ) (u : Matrix k Unit ℂ)
    (hTau : tau.IsHermitian) :
    uᴴ*tau*u = (((uᴴ*tau*u) () ()).re : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  have hH := Matrix.isHermitian_conjTranspose_mul_mul u hTau
  have he := hH.apply () ()
  have him : ((uᴴ*tau*u) () ()).im = 0 := by
    have hi := congrArg Complex.im he
    have hi' : -((uᴴ*tau*u) () ()).im = ((uᴴ*tau*u) () ()).im := by
      simpa using hi
    linarith
  ext i j
  cases i; cases j
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  apply Complex.ext
  · rfl
  · exact him

private lemma mass_pos (tau : Matrix k k ℂ) (u : Matrix k Unit ℂ)
    (m t : ℝ) (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hu : uᴴ * u = 1) (ht : uᴴ * tau * u = (t : ℂ) • (1 : Matrix Unit Unit ℂ)) :
    0 < t := by
  have hp := (Matrix.le_iff.mp hlo).conjTranspose_mul_mul_same u
  have hd := hp.diag_nonneg (i := ())
  have hr : 0 ≤ t-m := by
    have hh : (0 : ℂ) ≤ (t-m : ℝ) := by
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hu, ht,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Complex.ofReal_sub, Complex.real_smul] using hd
    exact_mod_cast hh
  linarith

private lemma overlap_lt_one
    (tau : Matrix k k ℂ) (u v : Matrix k Unit ℂ) (sigma m : ℝ)
    (hTau : tau.IsHermitian) (hs : 0 ≤ sigma)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hu : uᴴ * u = 1) (hv : vᴴ * v = 1)
    (huv : uᴴ * v = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ))
    (hwt : uᴴ * tau * v = 0) : sigma < 1 := by
  have hvu : vᴴ*u = (sigma : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    have h := congrArg Matrix.conjTranspose huv
    simpa [conjTranspose_mul, conjTranspose_smul] using h
  let D := v - (sigma : ℂ) • u
  have hD : Dᴴ*D = (1-(sigma : ℂ)^2) • (1 : Matrix Unit Unit ℂ) := by
    dsimp [D]
    simp only [conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, hu, hv, huv, hvu]
    module
  have hnonneg := (Matrix.posSemidef_conjTranspose_mul_self D).diag_nonneg (i := ())
  rw [hD] at hnonneg
  have hz : 0 ≤ 1-sigma^2 := by
    have hc : (0 : ℂ) ≤ ((1-sigma^2 : ℝ) : ℂ) := by
      simpa [Matrix.smul_apply, Matrix.one_apply_eq, Complex.ofReal_sub,
        Complex.ofReal_pow] using hnonneg
    exact_mod_cast hc
  have hle : sigma ≤ 1 := by nlinarith
  apply lt_of_le_of_ne hle
  intro he
  have hDz : D = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by simp [hD, he])
  have hvu' : v=u := sub_eq_zero.mp (by simpa [D, he] using hDz)
  have hreal := real_mass tau u hTau
  have hp := mass_pos tau u m ((uᴴ*tau*u) () ()).re hm hlo hu hreal
  rw [hvu'] at hwt
  have he0 := congrArg (fun A : Matrix Unit Unit ℂ => (A () ()).re) hwt
  simpa using (ne_of_gt hp) (by simpa using he0)

/-- A positive mode of the rectangular cross Gram has unit columns, strict
overlap below one, real weighted masses and an orthonormal pair frame. -/
theorem positive_mode_geometry
    (tau : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (X : Matrix.unitaryGroup I ℂ) (sigma : I → ℝ) (Y : Matrix J I ℂ)
    (i : I) (m : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hs : 0 ≤ sigma i) (hi : 0 < sigma i)
    (hXY : (X : Matrix I I ℂ)ᴴ * (Uᴴ * W) * Y = diagonal (fun i => (sigma i : ℂ)))
    (hYY : Yᴴ * Y = diagonal (fun i => if sigma i = 0 then (0 : ℂ) else 1)) :
    let u := column (U*(X : Matrix I I ℂ)) i
    let v := column (W*Y) i
    uᴴ*u=1 ∧ vᴴ*v=1 ∧
    uᴴ*v = (sigma i : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
    uᴴ*tau*v=0 ∧ sigma i < 1 ∧
    uᴴ*tau*u = (((uᴴ*tau*u) () ()).re : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
    vᴴ*tau*v = (((vᴴ*tau*v) () ()).re : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
    (C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i))ᴴ *
      C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i) = 1 := by
  dsimp only
  let u := column (U*(X : Matrix I I ℂ)) i
  let v := column (W*Y) i
  have hX : (X : Matrix I I ℂ)ᴴ*X=1 := Unitary.coe_star_mul_self X
  have hUU : (U*(X : Matrix I I ℂ))ᴴ * (U*(X : Matrix I I ℂ))=1 := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hU, Matrix.one_mul, hX]
  have hVV : (W*Y)ᴴ*(W*Y)=diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W,
      hW, Matrix.one_mul] using hYY
  have hUV : (U*(X : Matrix I I ℂ))ᴴ*(W*Y)=diagonal (fun i => (sigma i : ℂ)) := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hXY
  have hu : uᴴ*u=1 := by
    rw [show u=column (U*(X : Matrix I I ℂ)) i from rfl, column_gram, hUU]
    ext a b; cases a; cases b; simp
  have hv : vᴴ*v=1 := by
    rw [show v=column (W*Y) i from rfl, column_gram, hVV]
    ext a b; cases a; cases b; simp [ne_of_gt hi]
  have huv : uᴴ*v=(sigma i : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    rw [show u=column (U*(X : Matrix I I ℂ)) i from rfl,
      show v=column (W*Y) i from rfl, column_gram, hUV]
    ext a b; cases a; cases b; simp
  have hw : uᴴ*tau*v=0 := by
    have hwhole : (U*(X : Matrix I I ℂ))ᴴ*tau*(W*Y)=0 := by
      calc
        (U*(X : Matrix I I ℂ))ᴴ*tau*(W*Y) =
            (X : Matrix I I ℂ)ᴴ*(Uᴴ*tau*W)*Y := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hUW]; simp
    ext a b
    cases a; cases b
    change ((U*(X : Matrix I I ℂ))ᴴ*tau*(W*Y)) i i = 0
    exact congrArg (fun A : Matrix I I ℂ => A i i) hwhole
  have hlt := overlap_lt_one tau u v (sigma i) m hTau hs hm hlo hu hv huv hw
  have ha := real_mass tau u hTau
  have hb := real_mass tau v hTau
  have hf := (C149.DRE45NormalizedPair.weighted_pair_C1 tau u v (sigma i)
    ((uᴴ*tau*u) () ()).re ((vᴴ*tau*v) () ()).re
    hTau hu hv huv hw ha hb hs hlt).1
  exact ⟨hu,hv,huv,hw,hlt,ha,hb,hf⟩

/-- The actual rectangular spectral packet has source-faithful physical
positive pairs. Every positive mode has sigma<1, real positive masses,
weighted cross zero, an actual orthonormal pair frame and both C4 caps.
There is no assumption on comparison C0,C1, since this geometric result
holds before choosing any full-coherent PSD comparison. Empty frame sides,
tied singular values and zero modes are retained in the outer packet. -/
theorem physical_positive_packet
    (tau : Matrix k k ℂ) (U : Matrix k I ℂ) (W : Matrix k J ℂ)
    (m : ℝ) (hTau : tau.IsHermitian)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hUW : Uᴴ * tau * W = 0)
    (hm : 0 < m) (hlo : m • (1 : Matrix k k ℂ) ≤ tau)
    (hhi : tau ≤ (4 * m) • (1 : Matrix k k ℂ)) :
    ∃ X : Matrix.unitaryGroup I ℂ, ∃ sigma : I → ℝ, ∃ Y : Matrix J I ℂ,
      (∀ i, 0 ≤ sigma i) ∧
      (Uᴴ*W)*Y = (X : Matrix I I ℂ)*diagonal (fun i => (sigma i : ℂ)) ∧
      (X : Matrix I I ℂ)ᴴ*(Uᴴ*W)*Y = diagonal (fun i => (sigma i : ℂ)) ∧
      Yᴴ*Y = diagonal (fun i => if sigma i=0 then (0 : ℂ) else 1) ∧
      ∀ i, 0 < sigma i →
        let u := column (U*(X : Matrix I I ℂ)) i
        let v := column (W*Y) i
        let t0 := ((uᴴ*tau*u) () ()).re
        let t1 := ((vᴴ*tau*v) () ()).re
        let z := 1-(sigma i)^2
        let omega := (t0+t1)/z
        let x := t0/omega
        let y := t1/omega
        uᴴ*u=1 ∧ vᴴ*v=1 ∧
        uᴴ*v = (sigma i : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        uᴴ*tau*v=0 ∧ sigma i < 1 ∧
        uᴴ*tau*u = (t0 : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        vᴴ*tau*v = (t1 : ℂ) • (1 : Matrix Unit Unit ℂ) ∧
        0<t0 ∧ 0<t1 ∧ 0<omega ∧
        (C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i))ᴴ *
          C149.DRE45NormalizedPair.pairOrthoFrame u v (sigma i) = 1 ∧
        x+y=z ∧ 4/25 ≤ x*y/z ∧ 4*z/25 ≤ x*y ∧
        16/25 ≤ z ∧ z ≤ 1 ∧
        x ≤ (z+Real.sqrt (z*(z-16/25)))/2 ∧
        y ≤ (z+Real.sqrt (z*(z-16/25)))/2 := by
  obtain ⟨X,sigma,Y,hs,hRY,hXY,hYY⟩ :=
    C149.DRE45PositivePacket.actual_rectangular_crossGram_packet (Uᴴ*W)
  refine ⟨X,sigma,Y,hs,hRY,hXY,hYY,?_⟩
  intro i hi
  dsimp only
  let u := column (U*(X : Matrix I I ℂ)) i
  let v := column (W*Y) i
  obtain ⟨hu,hv,huv,hw,hlt,ha,hb,hf⟩ :=
    positive_mode_geometry tau U W X sigma Y i m
      hTau hU hW hUW hm hlo (hs i) hi hXY hYY
  have hcap := C149.DRE45MassCap.weighted_pair_C3_C4 tau u v
    (sigma i) ((uᴴ*tau*u) () ()).re ((vᴴ*tau*v) () ()).re
    ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/(1-(sigma i)^2))
    (((uᴴ*tau*u) () ()).re /
      ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/(1-(sigma i)^2)))
    (((vᴴ*tau*v) () ()).re /
      ((((uᴴ*tau*u) () ()).re+((vᴴ*tau*v) () ()).re)/(1-(sigma i)^2)))
    m hTau hu hv huv hw ha hb (hs i) hlt hm hlo hhi rfl rfl rfl
  exact ⟨hu,hv,huv,hw,hlt,ha,hb,hcap.1,hcap.2.1,hcap.2.2.1,hf,hcap.2.2.2⟩

end C149.DRE45PhysicalPacket
