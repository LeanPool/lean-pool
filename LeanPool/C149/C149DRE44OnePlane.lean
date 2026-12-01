/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.LocalPhysicalObjective
public import LeanPool.C149.C149.DRE43ThresholdSupport
public import LeanPool.C149.C149.DRE43RateGeometry

/-!
Oriented finite frames and positive roots realizing the scalar one-plane angle parameter.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.DRE44OnePlane
open C149.OnePlaneScalar

/-- Every admissible scalar angle has a concrete orientation with the label-zero
mass on the larger root. The endpoint t=0 yields z=1; t=1/2 yields z=4pq. -/
theorem exists_oriented_angle (p q z : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (hpq : p + q = 1) (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) :
    ∃ t : ℝ, 0≤t ∧ t≤1/2 ∧ zAngle p q t=z ∧ kMass p q t=mPlus p q z := by
  have hc : ContinuousOn (zAngle p q) (Set.Icc 0 (1/2:ℝ)) := by
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const
      · unfold hZero
        fun_prop
      · intro t ht
        exact (hZero_pos p q t hp hq hqp.le ht.1).ne'
    · apply ContinuousOn.div continuousOn_const
      · unfold hOne
        fun_prop
      · intro t ht
        exact (hOne_pos p q t hp hq hqp.le (by linarith [ht.2])).ne'
  have hleft : zAngle p q 0=1 := by
    simp [zAngle,kMass,lMass,hZero,hOne,hp.ne',hq.ne']
    linarith
  have hright : zAngle p q (1/2)=4*p*q := by
    have h0 : hZero p q (1/2)=1/2 := by dsimp [hZero]; linarith
    have h1 : hOne p q (1/2)=1/2 := by dsimp [hOne]; linarith
    unfold zAngle kMass lMass
    rw [h0,h1]
    ring
  have hzmem : z ∈ Set.Icc (zAngle p q (1/2)) (zAngle p q 0) := by
    rw [hright,hleft]
    exact ⟨hzlo,hzhi⟩
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1/2) hc hzmem
  refine ⟨t,ht.1,ht.2,hz,?_⟩
  have ht1 : t≤1 := by linarith [ht.2]
  have h0 := hZero_pos p q t hp hq hqp.le ht.1
  have h1 := hOne_pos p q t hp hq hqp.le ht1
  have hh : hZero p q t≤hOne p q t := by
    dsimp [hZero,hOne]
    nlinarith [mul_nonneg (sub_nonneg.mpr hqp.le) (by linarith [ht.2] : 0≤1-2*t)]
  have hkl : lMass p q t≤kMass p q t := by
    exact div_le_div_of_nonneg_left (mul_nonneg hp.le hq.le) h0 hh
  rw [← hz,mPlus_eq_max_masses p q t hp hq hqp.le hpq ht.1 ht1,max_eq_left hkl]


/-- Real coordinate column for the complement of the rank-one projector. -/
def v0 (a b : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i=0 then b else -a

/-- Real coordinate column for the rank-one projector. -/
def v1 (a b : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i=0 then a else b

theorem v0_projection (a b t : ℝ) (ha : a ^ 2 = t) (hb : b ^ 2 = 1 - t) :
    v0 a b*(v0 a b)ᵀ=1-C149.DRE43LocalMatrixDraft.pMat t (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [v0,Matrix.mul_apply,Matrix.transpose_apply,C149.DRE43LocalMatrixDraft.pMat]
  all_goals nlinarith

theorem v1_projection (a b t : ℝ) (ha : a ^ 2 = t) (hb : b ^ 2 = 1 - t) :
    v1 a b*(v1 a b)ᵀ=C149.DRE43LocalMatrixDraft.pMat t (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [v1,Matrix.mul_apply,Matrix.transpose_apply,C149.DRE43LocalMatrixDraft.pMat]
  all_goals nlinarith

open C149.DRE43LocalCandidate hiding zAngle


/-- Diagonal real square root of the marginal with entries `p` and `q`. -/
def rootR (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt p,0;0,Real.sqrt q]

/-- Normalized real singleton frame for the label-zero mode. -/
def frame0R (p q t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  (Real.sqrt (hZero p q t))⁻¹ •
    (qMat p q*v0 (Real.sqrt t) (Real.sqrt (1-t)))

/-- Normalized real singleton frame for the label-one mode. -/
def frame1R (p q t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  (Real.sqrt (hOne p q t))⁻¹ •
    (qMat p q*v1 (Real.sqrt t) (Real.sqrt (1-t)))


/-- Entrywise embedding of a real matrix into a complex matrix. -/
def liftR {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map Complex.ofRealHom
lemma liftR_mul {m n k : Type*} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    liftR (A*B)=liftR A*liftR B := by simp [liftR,Matrix.map_mul]
lemma liftR_transpose {m n : Type*} (A : Matrix m n ℝ) :
    liftR Aᵀ=(liftR A)ᴴ := by ext i j; simp [liftR,Matrix.conjTranspose_apply]
lemma liftR_smul {m n : Type*} (a : ℝ) (A : Matrix m n ℝ) :
    liftR (a • A)=(a:ℂ) • liftR A := by ext i j; simp [liftR]
lemma liftR_one {k : Type*} [DecidableEq k] : liftR (1:Matrix k k ℝ)=1 := by simp [liftR]
lemma liftR_add {m n : Type*} (A B : Matrix m n ℝ) :
    liftR (A + B) = liftR A + liftR B := by
  simp [liftR, Matrix.map_add]
lemma liftR_zero {m n : Type*} : liftR (0:Matrix m n ℝ)=0 := by simp [liftR]


/-- Complex diagonal marginal with entries `p` and `q`. -/
def tau (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := liftR (dMat p q)

/-- Complex singleton frame for the label-zero mode. -/
def F (p q t : ℝ) : Matrix (Fin 2) (Fin 1) ℂ := liftR (frame0R p q t)

/-- Complex singleton frame for the label-one mode. -/
def W (p q t : ℝ) : Matrix (Fin 2) (Fin 1) ℂ := liftR (frame1R p q t)

/-- Marginal square root applied to the label-zero coordinate column. -/
def e0 (p q t : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  liftR (rootR p q*v0 (Real.sqrt t) (Real.sqrt (1-t)))

/-- Marginal square root applied to the label-one coordinate column. -/
def e1 (p q t : ℝ) : Matrix (Fin 2) (Fin 1) ℂ :=
  liftR (rootR p q*v1 (Real.sqrt t) (Real.sqrt (1-t)))

/-- Label-zero comparison block formed from its weighted coordinate column. -/
def C0 (p q t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := e0 p q t*(e0 p q t)ᴴ

/-- Label-one comparison block formed from its weighted coordinate column. -/
def C1 (p q t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := e1 p q t*(e1 p q t)ᴴ

theorem real_frames_isometry (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (frame0R p q t)ᵀ*frame0R p q t=1 ∧
    (frame1R p q t)ᵀ*frame1R p q t=1 := by
  have h0 := hZero_pos p q t hp hq hqp.le ht0
  have h1 := hOne_pos p q t hp hq hqp.le ht1
  have ht := Real.sq_sqrt ht0
  have hu := Real.sq_sqrt (sub_nonneg.mpr ht1)
  have hsp := Real.sq_sqrt hp.le
  have hsq := Real.sq_sqrt hq.le
  have hs0 := Real.sq_sqrt h0.le
  have hs1 := Real.sq_sqrt h1.le
  have hn0 := (Real.sqrt_pos.mpr h0).ne'
  have hn1 := (Real.sqrt_pos.mpr h1).ne'
  constructor
  · ext i j
    fin_cases i; fin_cases j
    simp [frame0R,v0,qMat,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul, dotProduct]
    field_simp [hn0]
    ring_nf
    rw [hsp,hsq,ht,hu,hs0]
    dsimp [hZero]
    ring
  · ext i j
    fin_cases i; fin_cases j
    simp [frame1R,v1,qMat,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecMul, dotProduct]
    field_simp [hn1]
    ring_nf
    rw [hsp,hsq,ht,hu,hs1]
    dsimp [hOne]
    ring

theorem frames_isometry (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (F p q t)ᴴ*F p q t=1 ∧ (W p q t)ᴴ*W p q t=1 := by
  obtain ⟨h0,h1⟩ := real_frames_isometry p q t hp hq hqp ht0 ht1
  constructor
  · simpa only [liftR_mul,liftR_transpose,liftR_one,F] using congrArg liftR h0
  · simpa only [liftR_mul,liftR_transpose,liftR_one,W] using congrArg liftR h1

lemma hOne_eq_local (p q t : ℝ) : hOne p q t=C149.DRE43LocalMatrixDraft.hOne p q t := by
  dsimp [hOne,C149.DRE43LocalMatrixDraft.hOne]; ring

/-- These are actual isometric singleton frames for the previously verified
local physical projectors, including t=0 and t=1. -/
theorem frames_projection (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    F p q t*(F p q t)ᴴ=C149.DRE43LocalComplexCandidate.fProjC p q t (Real.sqrt t*Real.sqrt (1-t)) ∧
    W p q t * (W p q t)ᴴ =
      C149.DRE43LocalComplexCandidate.wProjC p q t (Real.sqrt t * Real.sqrt (1 - t)) := by
  have ht := Real.sq_sqrt ht0
  have hu := Real.sq_sqrt (sub_nonneg.mpr ht1)
  have h0 := hZero_pos p q t hp hq hqp.le ht0
  have h1 := hOne_pos p q t hp hq hqp.le ht1
  have hqT : (qMat p q)ᵀ=qMat p q := C149.DRE43LocalComplexCandidate.qMat_transpose p q
  have hF : frame0R p q t*(frame0R p q t)ᵀ=fProj p q t (Real.sqrt t*Real.sqrt (1-t)) := by
    simp only [frame0R,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hqT]
    rw [show (Real.sqrt (hZero p q t))⁻¹*(Real.sqrt (hZero p q t))⁻¹=(hZero p q t)⁻¹ by
      rw [← mul_inv,Real.mul_self_sqrt h0.le]]
    unfold fProj fRaw
    congr 1
    rw [← v0_projection _ _ _ ht hu]
    simp only [Matrix.mul_assoc]
  have hW : frame1R p q t*(frame1R p q t)ᵀ=wProj p q t (Real.sqrt t*Real.sqrt (1-t)) := by
    simp only [frame1R,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,hqT]
    rw [show (Real.sqrt (hOne p q t))⁻¹*(Real.sqrt (hOne p q t))⁻¹=(hOne p q t)⁻¹ by
      rw [← mul_inv,Real.mul_self_sqrt h1.le],hOne_eq_local]
    unfold wProj wRaw
    congr 1
    rw [← v1_projection _ _ _ ht hu]
    simp only [Matrix.mul_assoc]
  constructor
  · change liftR (frame0R p q t) * (liftR (frame0R p q t))ᴴ =
      liftR (fProj p q t (Real.sqrt t * Real.sqrt (1 - t)))
    rw [← liftR_transpose,← liftR_mul,hF]
  · change liftR (frame1R p q t) * (liftR (frame1R p q t))ᴴ =
      liftR (wProj p q t (Real.sqrt t * Real.sqrt (1 - t)))
    rw [← liftR_transpose,← liftR_mul,hW]

theorem comparison_split (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (C0 p q t).PosSemidef ∧ (C1 p q t).PosSemidef ∧ C0 p q t+C1 p q t=tau p q := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,Matrix.posSemidef_self_mul_conjTranspose _,?_⟩
  unfold C0 C1 e0 e1 tau
  rw [← liftR_transpose,← liftR_transpose,← liftR_mul,← liftR_mul,← liftR_add]
  congr 1
  have ht := Real.sq_sqrt ht0
  have hu := Real.sq_sqrt (sub_nonneg.mpr ht1)
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [rootR,v0,v1,dMat,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp [Real.sq_sqrt,hp.le,hq.le,ht0,sub_nonneg.mpr ht1]
  all_goals ring

/-- Endpoint annihilation and weighted compatibility are proved from the
explicit columns, rather than supplied as witness hypotheses. -/
theorem opposite_annihilation (p q t : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (e1 p q t)ᴴ*F p q t=0 ∧ (e0 p q t)ᴴ*W p q t=0 ∧
    (F p q t)ᴴ*tau p q*W p q t=0 := by
  have h0 : (rootR p q*v1 (Real.sqrt t) (Real.sqrt (1-t)))ᵀ*frame0R p q t=0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [rootR,frame0R,qMat,v0,v1,Matrix.mul_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  have h1 : (rootR p q*v0 (Real.sqrt t) (Real.sqrt (1-t)))ᵀ*frame1R p q t=0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [rootR,frame1R,qMat,v0,v1,Matrix.mul_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  have hcross : (frame0R p q t)ᵀ*dMat p q*frame1R p q t=0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [frame0R,frame1R,qMat,v0,v1,dMat,Matrix.mul_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring_nf
    rw [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
    ring
  refine ⟨?_,?_,?_⟩
  · simpa only [liftR_mul,liftR_transpose,liftR_zero,e1,F] using congrArg liftR h0
  · simpa only [liftR_mul,liftR_transpose,liftR_zero,e0,W] using congrArg liftR h1
  · simpa only [liftR_mul,liftR_transpose,liftR_zero,F,W,tau] using congrArg liftR hcross

open C003B.BlockGap C149.DRE43Completion

theorem comparison_saturates (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (F p q t)ᴴ*C0 p q t*F p q t=(F p q t)ᴴ*tau p q*F p q t ∧
    (W p q t)ᴴ*C1 p q t*W p q t=(W p q t)ᴴ*tau p q*W p q t := by
  have hs := (comparison_split p q t hp hq ht0 ht1).2.2
  obtain ⟨ha,hb,hc⟩ := opposite_annihilation p q t hp hq
  constructor
  · rw [← hs,Matrix.mul_add,Matrix.add_mul]
    simp [C1,Matrix.mul_assoc,ha]
  · rw [← hs,Matrix.mul_add,Matrix.add_mul]
    simp [C0,Matrix.mul_assoc,hb]

theorem frame_masses (p q t : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mass (tau p q) (F p q t)=kMass p q t ∧
    mass (tau p q) (W p q t)=lMass p q t := by
  obtain ⟨hF,hW⟩ := frames_projection p q t hp hq hqp ht0 ht1
  have hTau : tau p q=C149.DRE43LocalPlaneFrame.dMatC 1 p q := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [tau,liftR,dMat,C149.DRE43LocalPlaneFrame.dMatC]
  constructor
  · rw [mass,hF,hTau]
    simpa only [Nat.cast_one,div_one,kMass,hZero,C149.DRE43LocalMatrixDraft.hZero] using
      C149.DRE43LocalPhysicalMass.local_F_mass 1
      (by norm_num) p q t (Real.sqrt t*Real.sqrt (1-t)) hp.le hq.le
  · rw [mass,hW,hTau]
    simpa only [Nat.cast_one,div_one,hOne_eq_local,lMass] using
      C149.DRE43LocalPhysicalMass.local_W_mass 1
      (by norm_num) p q t (Real.sqrt t*Real.sqrt (1-t)) hp.le hq.le

/-- Exact native inverse-dual mass when both rank-one modes are present. -/
theorem capped_mass (p q t c z : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (hpq : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hz : zAngle p q t = z) :
    cappedMass (tau p q) c (F p q t) (W p q t)=
      C149.DRE43LocalPhysicalObjective.bValue c z*z := by
  obtain ⟨hF,hW⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  obtain ⟨hPF,hPW⟩ := frames_projection p q t hp hq hqp ht0 ht1
  obtain ⟨hmF,hmW⟩ := frame_masses p q t hp hq hqp ht0 ht1
  have h0 : C149.DRE43LocalMatrixDraft.hZero p q t≠0 :=
    (hZero_pos p q t hp hq hqp.le ht0).ne'
  have h1 : C149.DRE43LocalMatrixDraft.hOne p q t≠0 := by
    rw [← hOne_eq_local]
    exact (hOne_pos p q t hp hq hqp.le ht1).ne'
  have hr : (Real.sqrt t*Real.sqrt (1-t))^2=t*(1-t) := by
    rw [mul_pow,Real.sq_sqrt ht0,Real.sq_sqrt (sub_nonneg.mpr ht1)]
  have hzloc : C149.DRE43LocalCandidate.zAngle p q t=z := by
    rw [← hz,zAngle_formula p q t hp hq hqp.le hpq ht0 ht1]
    dsimp [C149.DRE43LocalCandidate.zAngle,hZero,C149.DRE43LocalMatrixDraft.hZero,
      hOne,C149.DRE43LocalMatrixDraft.hOne]
    congr 1
    ring
  have hz0 : 0≤z := by
    have hb := (zAngle_bounds p q t hp hq hqp.le hpq ht0 ht1).1
    rw [hz] at hb
    nlinarith [mul_pos hp hq]
  have hc2 : c^2<1 := by nlinarith
  have hd : 0<1-c^2*(1-z) := by
    nlinarith [mul_nonneg (sq_nonneg c) hz0]
  let PF := F p q t*(F p q t)ᴴ
  let PW := W p q t*(W p q t)ᴴ
  have hPFsq : PF*PF=PF := by
    dsimp [PF]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (F p q t)ᴴ, hF,Matrix.one_mul]
  have hPWsq : PW*PW=PW := by
    dsimp [PW]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (W p q t)ᴴ, hW,Matrix.one_mul]
  have htripleF : PF*PW*PF=((1-z:ℝ):ℂ) • PF := by
    dsimp [PF,PW]
    rw [hPF,hPW]
    rw [C149.DRE43LocalPhysicalOverlap.fProjC_wProjC_fProjC p q t
      (Real.sqrt t*Real.sqrt (1-t)) hp.le hq.le hr h0 h1,hzloc]
    simp only [C149.DRE43LocalPhysicalBonus.real_smul_eq_complex_smul]
  have htripleW : PW*PF*PW=((1-z:ℝ):ℂ) • PW := by
    dsimp [PF,PW]
    rw [hPF,hPW]
    rw [C149.DRE43LocalPhysicalOverlap.wProjC_fProjC_wProjC p q t
      (Real.sqrt t*Real.sqrt (1-t)) hp.le hq.le hr h0 h1,hzloc]
    simp only [C149.DRE43LocalPhysicalBonus.real_smul_eq_complex_smul]
  have hden : (1:ℂ)-((c^2*(1-z):ℝ):ℂ)≠0 := by
    exact_mod_cast hd.ne'
  have hInvF := C149.DRE43LocalIdempotentInverse.inverse_one_sub_smul_idempotent
    PF hPFsq ((c^2*(1-z):ℝ):ℂ) hden
  have hInvW := C149.DRE43LocalIdempotentInverse.inverse_one_sub_smul_idempotent
    PW hPWsq ((c^2*(1-z):ℝ):ℂ) hden
  have hbonus : C149.DRE43AmbientBonus.ambientBonusDensity c (F p q t) (W p q t)=
      ((1-c^2)*(c^2*(1-z)/(1-c^2*(1-z)))) • (PF+PW) := by
    change (1-c^2) • ((1-c^2 • (PF*PW*PF))⁻¹-1+
      ((1-c^2 • (PW*PF*PW))⁻¹-1))= _
    rw [htripleF,htripleW]
    simp only [C149.DRE43LocalPhysicalBonus.real_smul_eq_complex_smul,
      smul_smul,← Complex.ofReal_mul]
    rw [hInvF,hInvW]
    simp only [← Complex.ofReal_sub,← Complex.ofReal_div,← Complex.ofReal_one]
    module
  have hb := C149.DRE43AmbientBonus.bonus_eq_ambient (tau p q) (F p q t)
    (W p q t) hF hW c hc hc1
  rw [hbonus,Matrix.mul_smul,rTr_smul,Matrix.mul_add,rTr_add] at hb
  change bonus (tau p q) c (F p q t) (W p q t)=
    (1-c^2)*(c^2*(1-z)/(1-c^2*(1-z)))*
      (mass (tau p q) (F p q t)+mass (tau p q) (W p q t)) at hb
  rw [bonus,hmF,hmW] at hb
  have hsum : kMass p q t+lMass p q t=z := hz
  rw [hsum] at hb
  unfold C149.DRE43LocalPhysicalObjective.bValue
  have hd' : 1-c^2+c^2*z=1-c^2*(1-z) := by ring
  rw [hd']
  have halg : (1-c^2)*z+(1-c^2)*(c^2*(1-z)/(1-c^2*(1-z)))*z =
      (1-c^2)/(1-c^2*(1-z))*z := by
    field_simp
    ring
  linarith

open C149.DRE43ThresholdSupport

theorem comparison_mass (p q t c z : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (hpq : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hz : zAngle p q t = z) :
    comparisonMass (C0 p q t) (C1 p q t) c (F p q t) (W p q t)=
      C149.DRE43LocalPhysicalObjective.bValue c z*z := by
  have hs := comparison_saturates p q t hp hq ht0 ht1
  unfold comparisonMass comparisonWeight
  rw [hs.1,hs.2]
  exact capped_mass p q t c z hp hq hqp hpq ht0 ht1 hc hc1 hz

/-- The literal output comparison mass of one inverse-dual threshold range. -/
def physicalMass {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p q t c : ℝ) (U : Matrix (Fin 2) I ℂ) (Z : Matrix (Fin 2) J ℂ) : ℝ :=
  rTr ((C149.PhysicalHS.cqVectors c*C149.PhysicalHS.reference (C0 p q t) (C1 p q t)*
    (C149.PhysicalHS.cqVectors c)ᴴ)*C149.ThresholdMass.rangeProjection
      (C149.DualGram.dualColumns (C149.PhysicalHS.cqVectors c) U Z))

/-- Literal capped generators; the complementary eigenvalue is zero. -/
def G0 (p q t beta : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  beta • (F p q t*(F p q t)ᴴ)

/-- Label-one capped generator with zero complementary eigenvalue. -/
def G1 (p q t alpha : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  alpha • (W p q t*(W p q t)ᴴ)


/-- Trace pairing of the two comparison blocks with their capped generators. -/
def inputCoefficient (p q t alpha beta : ℝ) : ℝ :=
  rTr (C0 p q t*G0 p q t beta+C1 p q t*G1 p q t alpha)

/-- Exact two-cut form of the native physical inverse-dual threshold integral:
both positive modes below alpha, then only label zero up to beta. This uses
actual dual-column range projections, not a supplied scalar coefficient. -/
def outputCoefficient (p q t c alpha beta : ℝ) : ℝ :=
  (∫ _s in (0:ℝ)..alpha, physicalMass p q t c (F p q t) (W p q t))+
  (∫ _s in alpha..beta, physicalMass p q t c (F p q t) (0:Matrix (Fin 2) (Fin 0) ℂ))

theorem native_coefficients (p q t c alpha beta z : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (hpq : p + q = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hz : zAngle p q t = z) :
    inputCoefficient p q t alpha beta=alpha*z+(beta-alpha)*kMass p q t ∧
    outputCoefficient p q t c alpha beta=
      alpha*C149.DRE43LocalPhysicalObjective.bValue c z*z+
        (beta-alpha)*(1-c^2)*kMass p q t := by
  obtain ⟨hF,hW⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  obtain ⟨hs0,hs1⟩ := comparison_saturates p q t hp hq ht0 ht1
  obtain ⟨hm0,hm1⟩ := frame_masses p q t hp hq hqp ht0 ht1
  have hmC0 : mass (C0 p q t) (F p q t)=kMass p q t := by
    rw [mass_eq_compressed_trace,hs0,← mass_eq_compressed_trace,hm0]
  have hmC1 : mass (C1 p q t) (W p q t)=lMass p q t := by
    rw [mass_eq_compressed_trace,hs1,← mass_eq_compressed_trace,hm1]
  have hsum : kMass p q t+lMass p q t=z := hz
  constructor
  · unfold inputCoefficient G0 G1
    rw [rTr_add,Matrix.mul_smul,Matrix.mul_smul,rTr_smul,rTr_smul]
    change beta*mass (C0 p q t) (F p q t)+alpha*mass (C1 p q t) (W p q t)=_
    rw [hmC0,hmC1,← hsum]
    ring
  · have hboth : physicalMass p q t c (F p q t) (W p q t)=
        C149.DRE43LocalPhysicalObjective.bValue c z*z := by
      rw [physicalMass,physical_mass_eq _ _ c hc hc1 _ _ hF hW]
      exact comparison_mass p q t c z hp hq hqp hpq ht0 ht1 hc hc1 hz
    have hempty : (0 : Matrix (Fin 2) (Fin 0) ℂ)ᴴ * (0 : Matrix (Fin 2) (Fin 0) ℂ) = 1 := by
      ext i
      exact Fin.elim0 i
    have hsingle : physicalMass p q t c (F p q t) (0:Matrix (Fin 2) (Fin 0) ℂ)=
        (1-c^2)*kMass p q t := by
      rw [physicalMass,physical_mass_eq _ _ c hc hc1 _ _ hF hempty,
        comparisonMass_empty_right _ _ c hc hc1,hmC0]
    simp only [outputCoefficient,hboth,hsingle,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
    ring

theorem generators_feasible (p q t alpha beta : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hqp : q < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < alpha) (hb : 0 < beta) :
    (G0 p q t beta).PosSemidef ∧ G0 p q t beta≤beta • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
    (G1 p q t alpha).PosSemidef ∧ G1 p q t alpha≤alpha • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
    G0 p q t beta*tau p q*G1 p q t alpha=0 ∧ (G1 p q t alpha).rank=1 := by
  obtain ⟨hF,hW⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  have hcross := (opposite_annihilation p q t hp hq).2.2
  have hscale0 : G0 p q t beta=(beta:ℂ) • (F p q t*(F p q t)ᴴ) := by
    simp only [G0,C149.DRE43LocalPhysicalBonus.real_smul_eq_complex_smul]
  have hscale1 : G1 p q t alpha=(alpha:ℂ) • (W p q t*(W p q t)ᴴ) := by
    simp only [G1,C149.DRE43LocalPhysicalBonus.real_smul_eq_complex_smul]
  refine ⟨(Matrix.posSemidef_self_mul_conjTranspose _).smul hb.le,?_,
    (Matrix.posSemidef_self_mul_conjTranspose _).smul ha.le,?_,?_,?_⟩
  · apply Matrix.le_iff.mpr
    simpa [G0, smul_sub] using
      (C149.TwoEigenvalueBonus.frame_complement_posSemidef (F p q t) hF).smul hb.le
  · apply Matrix.le_iff.mpr
    simpa [G1, smul_sub] using
      (C149.TwoEigenvalueBonus.frame_complement_posSemidef (W p q t) hW).smul ha.le
  · rw [G0,G1,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul]
    have hz : (F p q t*(F p q t)ᴴ)*tau p q*(W p q t*(W p q t)ᴴ)=0 := by
      calc
        _ = F p q t*((F p q t)ᴴ*tau p q*W p q t)*(W p q t)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hcross]; simp
    rw [hz]
    simp
  · rw [hscale1, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast ha.ne')),
      Matrix.rank_self_mul_conjTranspose,← Matrix.rank_conjTranspose_mul_self,hW,Matrix.rank_one]
    simp

/-- Concrete degree-one attainment of the source DRE44 table, for every
admissible z. No frame, comparison, coefficient, or orientation is assumed.
The output is the literal finite physical inverse-dual threshold integral. -/
theorem exists_physical_one_plane (p q c alpha beta z : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q < p) (hpq : p + q = 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (ha : 0 < alpha) (hb : alpha ≤ beta)
    (hzlo : 4 * p * q ≤ z) (hzhi : z ≤ 1) :
    ∃ t : ℝ, 0≤t ∧ t≤1/2 ∧
      (F p q t)ᴴ*F p q t=1 ∧ (W p q t)ᴴ*W p q t=1 ∧
      (C0 p q t).PosSemidef ∧ (C1 p q t).PosSemidef ∧ C0 p q t+C1 p q t=tau p q ∧
      (G0 p q t beta).PosSemidef ∧ G0 p q t beta≤beta • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      (G1 p q t alpha).PosSemidef ∧ G1 p q t alpha≤alpha • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      G0 p q t beta*tau p q*G1 p q t alpha=0 ∧ (G1 p q t alpha).rank=1 ∧
      mass (C0 p q t) (F p q t)=mPlus p q z ∧
      mass (C1 p q t) (W p q t)=z-mPlus p q z ∧
      inputCoefficient p q t alpha beta=alpha*z+(beta-alpha)*mPlus p q z ∧
      outputCoefficient p q t c alpha beta=
        alpha*C149.DRE43LocalPhysicalObjective.bValue c z*z+
          (beta-alpha)*(1-c^2)*mPlus p q z ∧
      ∀ lambda : ℝ, outputCoefficient p q t c alpha beta-
        lambda*inputCoefficient p q t alpha beta=
        C149.DRE43LocalPhysicalObjective.scalarSupport p q c alpha beta lambda z := by
  obtain ⟨t,ht0,htHalf,hz,hm⟩ := exists_oriented_angle p q z hp hq hqp hpq hzlo hzhi
  have ht1 : t≤1 := by linarith
  obtain ⟨hF,hW⟩ := frames_isometry p q t hp hq hqp ht0 ht1
  obtain ⟨hC0,hC1,hsum⟩ := comparison_split p q t hp hq ht0 ht1
  have hg := generators_feasible p q t alpha beta hp hq hqp ht0 ht1 ha (ha.trans_le hb)
  obtain ⟨hm0,hm1⟩ := frame_masses p q t hp hq hqp ht0 ht1
  obtain ⟨hs0,hs1⟩ := comparison_saturates p q t hp hq ht0 ht1
  obtain ⟨hx,hy⟩ := native_coefficients p q t c alpha beta z hp hq hqp hpq ht0 ht1 hc hc1 hz
  have hmC0 : mass (C0 p q t) (F p q t)=mPlus p q z := by
    rw [mass_eq_compressed_trace,hs0,← mass_eq_compressed_trace,hm0,hm]
  have hmC1 : mass (C1 p q t) (W p q t)=z-mPlus p q z := by
    rw [mass_eq_compressed_trace,hs1,← mass_eq_compressed_trace,hm1]
    have hh : kMass p q t+lMass p q t=z := hz
    linarith
  rw [hm] at hx hy
  refine ⟨t,ht0,htHalf,hF,hW,hC0,hC1,hsum,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2.1,hg.2.2.2.2.2,
    hmC0,hmC1,hx,hy,?_⟩
  intro lambda
  rw [hx,hy]
  unfold C149.DRE43LocalPhysicalObjective.scalarSupport
  ring

end C149.DRE44OnePlane
