/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.SplitPencil
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! DRE8 §4. A real determinant-pencil bridge to the normalized-label bound.
Rather than assume an eigenbasis, split the binary determinant quadratic.
All matrices and the ambient real-linear, complex-valued functional are actual
mathlib objects. -/

@[expose] public section

namespace A62U5.MatrixJoin
open Matrix
noncomputable section
/-- Two-by-two matrices over the given entry type. -/
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- The mixed coefficient in the determinant of the real two-matrix pencil. -/
def polar (G H : Mat ℝ) : ℝ :=
  G 0 0*H 1 1+H 0 0*G 1 1-G 0 1*H 1 0-H 0 1*G 1 0

/-- View a real two-by-two matrix as a complex matrix. -/
def cplx (G : Mat ℝ) : Mat ℂ := G.map (fun x => (x : ℂ))

theorem det_combo (G H : Mat ℝ) (u v : ℝ) :
    (u • G + v • H).det = G.det*u^2 + polar G H*u*v + H.det*v^2 := by
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,polar]
  ring

theorem det_phase (G H : Mat ℝ) (z : ℂ) :
    (cplx H-z • cplx G).det = (G.det:ℂ)*z^2-(polar G H:ℂ)*z+(H.det:ℂ) := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, polar,cplx,
    Matrix.map_apply,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
  ring

/-- If d is ±1 and the real quadratic has no root of complex modulus one,
its discriminant is strictly positive. This handles negative determinant
and the repeated-root case; checking only a finite set of phases is not enough. -/
theorem discr_pos (a d : ℝ) (hd : d ^ 2 = 1)
    (noRoot : ∀ z : ℂ, Complex.normSq z=1 → z^2-(a:ℂ)*z+(d:ℂ)≠0) :
    0<a^2-4*d := by
  by_contra! h
  have he : d=1 := by
    have hfac : (d-1)*(d+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with s|s
    · linarith
    · nlinarith [sq_nonneg a]
  subst d
  let z : ℂ := ⟨a/2, Real.sqrt (1-(a/2)^2)⟩
  have hr : 0≤1-(a/2)^2 := by nlinarith
  have hsq := Real.sq_sqrt hr
  apply noRoot z
  · change a/2*(a/2) + Real.sqrt (1-(a/2)^2)*Real.sqrt (1-(a/2)^2)=1
    nlinarith
  · simp only [pow_two] at hsq
    apply Complex.ext <;> simp [z,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith

/-- Construct both real linear factors of the *actual* determinant pencil
from no unit-circle relative eigenvalue and the two absolute determinants.
No diagonalizing basis or prior factorization is assumed. -/
theorem split_from_unit_exclusion (G H : Mat ℝ) (hg : |G.det| = 1) (hh : |H.det| = 1)
    (hu : ∀ z : ℂ, Complex.normSq z=1 → (cplx H-z • cplx G).det ≠ 0) :
    ∃ l m : ℝ, l≠m ∧ ∀ u v : ℝ,
      (u • G+v • H).det=G.det*(u+l*v)*(u+m*v) := by
  have ng : G.det ≠ 0 := by intro h; simp [h] at hg
  let a := polar G H / G.det
  let d := H.det / G.det
  have H1 : a*G.det=polar G H := div_mul_cancel₀ _ ng
  have H2 : d*G.det=H.det := div_mul_cancel₀ _ ng
  have gd : G.det^2=1 := by rw [←sq_abs,hg]; norm_num
  have hd : H.det^2=1 := by rw [←sq_abs,hh]; norm_num
  have d2 : d^2=1 := by simp [d,div_pow,hd,gd]
  have ha : ∀ z : ℂ, Complex.normSq z=1 → z^2-(a:ℂ)*z+(d:ℂ)≠0 := by
    intro z hz h
    apply hu z hz
    rw [det_phase,←H1,←H2]
    push_cast
    linear_combination (G.det:ℂ)*h
  have Δ := discr_pos a d d2 ha
  let s := Real.sqrt (a^2-4*d)
  have sp : 0<s := Real.sqrt_pos.mpr Δ
  have s2 : s^2=a^2-4*d := Real.sq_sqrt Δ.le
  refine ⟨(a+s)/2,(a-s)/2,by linarith,?_⟩
  intro u v
  rw [det_combo,←H1,←H2]
  have prod : (a+s)/2*((a-s)/2)=d := by nlinarith
  calc _ = G.det*(u^2+a*(u*v)+((a+s)/2*((a-s)/2))*v^2) := by rw [prod]; ring
       _ = _ := by ring

/-- The coefficient of the first linear factor in the split pencil coordinates. -/
def leftCoef (g h l m : ℝ) : ℝ := (h-m*g)/(l-m)
/-- The coefficient of the second linear factor in the split pencil coordinates. -/
def rightCoef (g h l m : ℝ) : ℝ := (l*g-h)/(l-m)

theorem unpack (g h l m u v : ℝ) (hl : l ≠ m) :
    leftCoef g h l m*(u+l*v)+rightCoef g h l m*(u+m*v)=u*g+v*h := by
  dsimp [leftCoef,rightCoef]
  field_simp [sub_ne_zero.mpr hl]
  ring

/-- Unnormalized pencil coordinates induce a fixed complex functional of
the two determinant factors, uniformly for the whole pencil. -/
theorem level_combo (G H : Mat ℝ) (F : Mat ℝ →ₗ[ℝ] ℂ) (l m u v : ℝ) (hl : l ≠ m) :
    SplitPencil.level (leftCoef (F G).re (F H).re l m) (leftCoef (F G).im (F H).im l m)
      (rightCoef (F G).re (F H).re l m) (rightCoef (F G).im (F H).im l m)
      (u+l*v) (u+m*v) = Complex.normSq (F (u • G+v • H)) := by
  simp only [SplitPencil.level, SplitPencil.sqNorm, unpack _ _ _ _ _ _ hl, map_add,
    map_smul, Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- A real label, its rank-two pencil coordinates, and a proof that equality of
normalized sign and radius loses at most the projective representative sign. -/
structure Chart {ι : Type*} (P : ι → Mat ℝ) (T : ℝ) where
  /-- Real coefficient of the first split pencil coordinate. -/
  a : ℝ
  /-- Imaginary coefficient of the first split pencil coordinate. -/
  ai : ℝ
  /-- Real coefficient of the second split pencil coordinate. -/
  b : ℝ
  /-- Imaginary coefficient of the second split pencil coordinate. -/
  bi : ℝ
  /-- The first normalized pencil coordinate for each label. -/
  r : ι → ℝ
  /-- The second normalized pencil coordinate for each label. -/
  s : ι → ℝ
  /-- The determinant-sign bit for each label. -/
  d : ι → Bool
  pos : ∀ i, 0<r i
  norm : ∀ i, r i*s i=SplitPencil.sign (d i)
  lev : ∀ i, SplitPencil.level a ai b bi (r i) (s i)=T
  sign_congr : ∀ i j, (P i).det=(P j).det → d i=d j
  projective : ∀ i j, d i=d j → r i=r j → P i=P j ∨ P i= -P j

theorem level_sign (a ai b bi X Y w : ℝ) (hw : w ^ 2 = 1) :
    SplitPencil.level a ai b bi (w*X) (w*Y) = SplitPencil.level a ai b bi X Y := by
  calc _ = w^2*SplitPencil.level a ai b bi X Y := by
          unfold SplitPencil.level SplitPencil.sqNorm; ring
       _ = _ := by rw [hw,one_mul]

theorem label_chart {ι : Type*} (G H : Mat ℝ) (P : ι → Mat ℝ) (F : Mat ℝ →ₗ[ℝ] ℂ) (T : ℝ)
    (hg : |G.det| = 1) (hh : |H.det| = 1)
    (hu : ∀ z : ℂ, Complex.normSq z=1 → (cplx H-z • cplx G).det ≠ 0)
    (hn : ∀ i, |(P i).det|=1) (hL : ∀ i, Complex.normSq (F (P i))=T)
    (hp : ∀ i, ∃ u v : ℝ, u • G+v • H=P i) : Nonempty (Chart P T) := by
  classical
  obtain ⟨l,m,lm,det⟩ := split_from_unit_exclusion G H hg hh hu
  choose u v hP using hp
  let X (i : ι) := u i+l*v i
  let Y (i : ι) := u i+m*v i
  let w (i : ι) : ℝ := if 0 < X i then 1 else -1
  let d (i : ι) := decide (0 < X i*Y i)
  have deta (i : ι) : (P i).det=G.det*(X i*Y i) := by
    rw [←hP i,det]; dsimp [X,Y]; ring
  have unit (i : ι) : |X i*Y i|=1 := by simpa [deta,abs_mul,hg] using hn i
  have sign (i : ι) : X i*Y i = SplitPencil.sign (d i) := by
    dsimp [SplitPencil.sign,d]
    by_cases e : 0<X i*Y i
    · simpa [e,abs_of_pos e] using unit i
    · have := unit i; rw [abs_of_nonpos (le_of_not_gt e)] at this
      simp [e]; linarith
  have W (i : ι) : w i=1 ∨ w i= -1 := by dsimp [w]; split <;> simp
  have w2 (i : ι) : w i^2=1 := by rcases W i with h|h <;> rw [h] <;> norm_num
  have pos (i : ι) : 0<w i*X i := by
    have U := unit i
    have ne : X i≠0 := by intro h; simp [h] at U
    by_cases h : 0<X i
    · simp [w,h]
    · simp only [h, ↓reduceIte, neg_mul, one_mul, Left.neg_pos_iff, gt_iff_lt, w]
      exact lt_of_le_of_ne (le_of_not_gt h) ne
  have norm (i : ι) : (w i*X i)*(w i*Y i)=SplitPencil.sign (d i) := by
    calc _ = w i^2*(X i*Y i) := by ring
         _ = _ := by rw [w2,one_mul,sign]
  refine ⟨⟨leftCoef (F G).re (F H).re l m,leftCoef (F G).im (F H).im l m,
      rightCoef (F G).re (F H).re l m,rightCoef (F G).im (F H).im l m,(fun i => w i*X i),(fun i =>
        w i*Y i),d,pos,norm,?_,?_,?_⟩⟩
  · intro i
    rw [level_sign _ _ _ _ _ _ _ (w2 i)]
    exact (level_combo G H F l m (u i) (v i) lm).trans ((congrArg (fun Q => Complex.normSq (F Q))
      (hP i)).trans (hL i))
  · intro i j h
    have ng : G.det≠0 := by intro e; simp [e] at hg
    rw [deta,deta] at h
    have e := mul_left_cancel₀ ng h
    dsimp [d]; rw [e]
  · intro i j hd hX
    change w i*X i=w j*X j at hX
    have hi := norm i
    have hj := norm j
    rw [hd,hX,←hj] at hi
    have hY := mul_left_cancel₀ (pos j).ne' hi
    dsimp [X,Y] at hX hY
    have Z : (l-m)*(w i*v i-w j*v j)=0 := by linear_combination hX-hY
    have hv := sub_eq_zero.mp ((mul_eq_zero.mp Z).resolve_left (sub_ne_zero.mpr lm))
    have hU : w i*u i=w j*u j := by linear_combination hX-l*hv
    have E : w i • P i=w j • P j := by
      rw [←hP i,←hP j,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,hU,hv]
    rcases W i with hi|hi <;> rcases W j with hj|hj <;> simp_all only [one_smul,neg_smul]
    all_goals grind

theorem five_matrix_collision (G H : Mat ℝ) (P : Fin 5 → Mat ℝ) (F : Mat ℝ →ₗ[ℝ] ℂ)
    (T : ℝ) (hT : 0 < T) (hg : |G.det| = 1) (hh : |H.det| = 1)
    (hu : ∀ z : ℂ, Complex.normSq z=1 → (cplx H-z • cplx G).det ≠ 0)
    (hn : ∀ i, |(P i).det|=1) (hl : ∀ i, Complex.normSq (F (P i))=T)
    (hp : ∀ i, ∃ u v : ℝ, u • G+v • H=P i) :
    ∃ i j, i≠j ∧ (P i=P j ∨ P i= -P j) := by
  obtain ⟨C⟩ := label_chart G H P F T hg hh hu hn hl hp
  obtain ⟨i,j,hij,hd,hr⟩ := SplitPencil.five_label_collision C.a C.ai C.b C.bi T C.r C.s C.d hT
    C.pos C.norm C.lev
  exact ⟨i,j,hij,C.projective i j hd hr⟩

/-- Three actual labels are already impossible on one determinant branch. -/
theorem three_matrix_collision (G H : Mat ℝ) (P : Fin 3 → Mat ℝ) (F : Mat ℝ →ₗ[ℝ] ℂ)
    (T : ℝ) (hT : 0 < T) (hg : |G.det| = 1) (hh : |H.det| = 1)
    (hu : ∀ z : ℂ, Complex.normSq z=1 → (cplx H-z • cplx G).det ≠ 0)
    (hn : ∀ i, |(P i).det|=1) (hl : ∀ i, Complex.normSq (F (P i))=T)
    (hp : ∀ i, ∃ u v : ℝ, u • G+v • H=P i)
    (same : ∀ i, (P i).det=(P 0).det) :
    ∃ i j, i≠j ∧ (P i=P j ∨ P i= -P j) := by
  obtain ⟨C⟩ := label_chart G H P F T hg hh hu hn hl hp
  have D (i : Fin 3) := C.sign_congr i 0 (same i)
  let A := SplitPencil.sqNorm C.a C.ai
  let B := SplitPencil.sqNorm C.b C.bi
  let c := 2*(SplitPencil.sign (C.d 0) : ℝ)*(C.a*C.b+C.ai*C.bi)-T
  have active : 0<A ∨ 0<B := by
    by_contra! h
    change C.a^2+C.ai^2 ≤ 0 ∧ C.b^2+C.bi^2 ≤ 0 at h
    have a : C.a=0 := by by_contra H; nlinarith [sq_nonneg C.ai, sq_pos_of_ne_zero H]
    have b : C.b=0 := by by_contra H; nlinarith [sq_nonneg C.bi, sq_pos_of_ne_zero H]
    have ai : C.ai=0 := by by_contra H; nlinarith [sq_nonneg C.a, sq_pos_of_ne_zero H]
    have bi : C.bi=0 := by by_contra H; nlinarith [sq_nonneg C.b, sq_pos_of_ne_zero H]
    have L := C.lev 0
    simp [SplitPencil.level,SplitPencil.sqNorm,a,ai,b,bi] at L
    linarith
  have e (i : Fin 3) : 0=A*(C.r i^2)^2+c*(C.r i^2)+B := by
    have L := SplitPencil.level_equation C.a C.ai C.b C.bi _ _ _ (C.norm i)
      (SplitPencil.sign_square (C.d i))
    rw [C.lev,D i] at L
    dsimp only [A,c,B]
    linarith
  have rep (i j : Fin 3) (E : (C.r i)^2 = (C.r j)^2) :=
    C.projective i j ((D i).trans (D j).symm) (SplitPencil.sq_inj_pos _ _ (C.pos i) (C.pos j) E)
  rcases SplitPencil.three_root_collision A c B _ _ _ active
      (sq_pos_of_pos (C.pos 0)) (sq_pos_of_pos (C.pos 1)) (sq_pos_of_pos (C.pos 2))
      (e 0) (e 1) (e 2) with h|h|h
  · exact ⟨0,1,by decide,rep 0 1 h⟩
  · exact ⟨0,2,by decide,rep 0 2 h⟩
  · exact ⟨1,2,by decide,rep 1 2 h⟩


end
end A62U5.MatrixJoin
