/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Lean

/-! A62U5-004 DRE8 §4 eq. (3): a split pencil after normalization.
The extension is an explicit *pencil-level squared-modulus* discrepancy
for three separated radii of a single sign, not a bound on arrival jitter. -/

@[expose] public section

namespace SplitPencil
open Std Lean.Grind
universe u

section Algebra
variable {R : Type u} [CommRing R]

/-- Complex coefficients are pairs of real coordinates. -/
def sqNorm (a b : R) : R := a^2 + b^2
/-- The squared norm of the complex linear functional in the two split coordinates. -/
def level (ar ai br bi r s : R) : R :=
  sqNorm (ar*r + br*s) (ai*r + bi*s)

/-- The squared modulus on the normalized point (r,s), rs=δ, δ²=1,
satisfies the level quadratic after setting t=r². No division at r=0. -/
theorem level_equation (ar ai br bi r s δ : R) (hd : r*s=δ) (hδ : δ^2=1) :
    r^2 * level ar ai br bi r s =
      sqNorm ar ai * (r^2)^2 + (2*δ*(ar*br+ai*bi))*(r^2) + sqNorm br bi := by
  calc
    _ = sqNorm ar ai * (r^2)^2 + (2*(r*s)*(ar*br+ai*bi))*(r^2)
      + sqNorm br bi*(r*s)^2 := by simp only [level,sqNorm]; grind
    _ = _ := by rw [hd,hδ]; grind

/-- Two independent weighted divided-difference identities for three measured
squared levels. E_i is their signed discrepancy from one target; C absorbs
this target as well as the determinant-cross term. -/
theorem divided_differences (A C B x y z e f g : R)
    (hx : x*e=A*x^2+C*x+B) (hy : y*f=A*y^2+C*y+B)
    (hz : z*g=A*z^2+C*z+B) :
    (x*(z-y))*e - (y*(z-x))*f + (z*(y-x))*g =
      (z-x)*(A*(y-x)*(z-y)) ∧
    ((x*y*z)*(z-y))*e - ((x*y*z)*(z-x))*f + ((x*y*z)*(y-x))*g =
      (z-x)*(B*(y-x)*(z-y)) := by
  constructor
  · calc _ = (z-y)*(x*e) - (z-x)*(y*f) + (y-x)*(z*g) := by grind
         _ = _ := by rw [hx,hy,hz]; grind
  · calc _ = (y*z*(z-y))*(x*e) - (x*z*(z-x))*(y*f) + (x*y*(y-x))*(z*g) := by grind
         _ = _ := by rw [hx,hy,hz]; grind

end Algebra

section Ordered
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem blend_upper (p q r e f g ε : R)
    (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (he : e≤ε) (hf : -ε≤f) (hg : g≤ε) :
    p*e-q*f+r*g ≤ (p+q+r)*ε := by
  have P := OrderedRing.mul_le_mul_of_nonneg_left he hp
  have Q := OrderedRing.mul_le_mul_of_nonneg_left hf hq
  have S := OrderedRing.mul_le_mul_of_nonneg_left hg hr
  grind

/-- Quantitative two-sided coefficient test: even one-sided residual constraints
(outer levels ≤ target+ε, middle ≥ target−ε) suffice. x,y,z are *squared*
radii; A=|a|², B=|b|². Avoid dividing by nearly colliding values. -/
theorem local_residual_floor (A C B x y z e f g ε : R)
    (hx0 : 0<x) (hxy : x<y) (hyz : y<z)
    (hx : x*e=A*x^2+C*x+B) (hy : y*f=A*y^2+C*y+B)
    (hz : z*g=A*z^2+C*z+B) (he : e≤ε) (hf : -ε≤f) (hg : g≤ε) :
    A*(y-x)*(z-y) ≤ 2*y*ε ∧ B*(y-x)*(z-y) ≤ 2*x*y*z*ε := by
  have h := divided_differences A C B x y z e f g hx hy hz
  have xp : 0≤x := by grind
  have yp : 0≤y := by grind
  have zp : 0≤z := by grind
  have d : 0≤z-y := by grind
  have m : 0<z-x := by grind
  have m' : 0≤z-x := by grind
  have k : 0≤y-x := by grind
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left m).mp
    have J := blend_upper _ _ _ e f g ε (OrderedRing.mul_nonneg xp d)
      (OrderedRing.mul_nonneg yp m') (OrderedRing.mul_nonneg zp k) he hf hg
    calc _ = _ := h.1.symm
         _ ≤ _ := J
         _ = _ := by grind
  · have prod := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg xp yp) zp
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left m).mp
    have J := blend_upper _ _ _ e f g ε (OrderedRing.mul_nonneg prod d)
      (OrderedRing.mul_nonneg prod m') (OrderedRing.mul_nonneg prod k) he hf hg
    calc _ = _ := h.2.symm
         _ ≤ _ := J
         _ = _ := by grind

/-- With a nonzero functional, either A or B is positive. Thus no three
distinct normalized points of one sign give the same squared modulus. -/
theorem no_three_ordered (A C B x y z : R)
    (nonzero : 0<A ∨ 0<B) (hx0 : 0<x) (hxy : x<y) (hyz : y<z)
    (hx : 0=A*x^2+C*x+B) (hy : 0=A*y^2+C*y+B)
    (hz : 0=A*z^2+C*z+B) : False := by
  have T := local_residual_floor A C B x y z 0 0 0 0 hx0 hxy hyz
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have k : 0<y-x := by grind
  have l : 0<z-y := by grind
  cases nonzero with
  | inl p => have := OrderedRing.mul_pos (OrderedRing.mul_pos p k) l; grind
  | inr p => have := OrderedRing.mul_pos (OrderedRing.mul_pos p k) l; grind

/-- The finite residual floor applied to measured levels, not polynomial error
supplied independently by the caller. Only the same determinant branch is used. -/
theorem measured_floor (ar ai br bi δ T ε : R) (r s : Fin 3 → R)
    (hδ : δ^2=1) (hd : ∀ i, r i*s i=δ)
    (hp : 0<r 0) (hxy : (r 0)^2<(r 1)^2) (hyz : (r 1)^2<(r 2)^2)
    (e : level ar ai br bi (r 0) (s 0)-T ≤ ε)
    (f : -ε ≤ level ar ai br bi (r 1) (s 1)-T)
    (g : level ar ai br bi (r 2) (s 2)-T ≤ ε) :
    sqNorm ar ai*((r 1)^2-(r 0)^2)*((r 2)^2-(r 1)^2) ≤ 2*(r 1)^2*ε ∧
    sqNorm br bi*((r 1)^2-(r 0)^2)*((r 2)^2-(r 1)^2) ≤
       2*(r 0)^2*(r 1)^2*(r 2)^2*ε := by
  have eqn (i : Fin 3) :
      (r i)^2 * (level ar ai br bi (r i) (s i)-T) =
       sqNorm ar ai*((r i)^2)^2+(2*δ*(ar*br+ai*bi)-T)*(r i)^2+sqNorm br bi := by
    calc _ = (r i)^2 * level ar ai br bi (r i) (s i) - T*(r i)^2 := by grind
         _ = _ := by rw [level_equation _ _ _ _ _ _ _ (hd i) hδ]; grind
  exact local_residual_floor _ _ _ _ _ _ _ _ _ _ (OrderedRing.sq_pos (by grind))
    hxy hyz (eqn 0) (eqn 1) (eqn 2) e f g

theorem sq_inj_pos (x y : R) (hx : 0<x) (hy : 0<y) (e : x^2=y^2) : x=y := by
  have q : (x-y)*(x+y)=0 := by grind
  cases Field.of_mul_eq_zero q <;> grind

/-- Unsorted root count on the positive branch. -/
theorem three_root_collision (A C B x y z : R) (nonzero : 0<A ∨ 0<B)
    (hx0 : 0<x) (hy0 : 0<y) (hz0 : 0<z)
    (hx : 0=A*x^2+C*x+B) (hy : 0=A*y^2+C*y+B)
    (hz : 0=A*z^2+C*z+B) : x=y ∨ x=z ∨ y=z := by
  have H (p q s : R) (P : p=x ∨ p=y ∨ p=z) (Q : q=x ∨ q=y ∨ q=z)
      (S : s=x ∨ s=y ∨ s=z) (h : p<q) (j : q<s) : False :=
    no_three_ordered A C B p q s nonzero (by grind) h j (by grind) (by grind) (by grind)
  have A' := H x y z (by grind) (by grind) (by grind)
  have B' := H x z y (by grind) (by grind) (by grind)
  have C' := H y x z (by grind) (by grind) (by grind)
  have D' := H y z x (by grind) (by grind) (by grind)
  have E' := H z x y (by grind) (by grind) (by grind)
  have F' := H z y x (by grind) (by grind) (by grind)
  grind

/-- Interpret the determinant-sign bit as `1` or `-1`. -/
def sign (b : Bool) : R := if b then 1 else -1

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sign_square (b : Bool) : (sign b : R)^2=1 := by cases b <;> simp only [sign] <;> grind

private theorem three_of_five (d : Fin 5 → Bool) :
    ∃ i j k : Fin 5, i≠j ∧ i≠k ∧ j≠k ∧ d i=d j ∧ d j=d k := by
  have T : ∀ a b c f g : Bool, (a=b ∧ b=c) ∨ (a=b ∧ b=f) ∨ (a=b ∧ b=g) ∨ (a=c ∧ c=f) ∨ (a=c ∧ c=g)
    ∨ (a=f ∧ f=g) ∨ (b=c ∧ c=f) ∨ (b=c ∧ c=g) ∨ (b=f ∧ f=g) ∨ (c=f ∧ f=g) := by decide
  rcases T (d 0) (d 1) (d 2) (d 3) (d 4) with h | h | h | h | h | h | h | h | h | h
  · exact ⟨0,1,2,by decide,by decide,by decide,h⟩
  · exact ⟨0,1,3,by decide,by decide,by decide,h⟩
  · exact ⟨0,1,4,by decide,by decide,by decide,h⟩
  · exact ⟨0,2,3,by decide,by decide,by decide,h⟩
  · exact ⟨0,2,4,by decide,by decide,by decide,h⟩
  · exact ⟨0,3,4,by decide,by decide,by decide,h⟩
  · exact ⟨1,2,3,by decide,by decide,by decide,h⟩
  · exact ⟨1,2,4,by decide,by decide,by decide,h⟩
  · exact ⟨1,3,4,by decide,by decide,by decide,h⟩
  · exact ⟨2,3,4,by decide,by decide,by decide,h⟩

/-- The exact ≤4 label cap: equality on five normalized projective labels
(with a positive first diagonal coefficient) would repeat a label. No premise
about the nonvanishing of either coefficient is needed beyond positive level. -/
theorem five_label_collision (ar ai br bi T : R) (r s : Fin 5 → R)
    (d : Fin 5 → Bool) (hT : 0<T) (hr : ∀ i, 0<r i)
    (hd : ∀ i, r i*s i=sign (d i))
    (hL : ∀ i, level ar ai br bi (r i) (s i)=T) :
    ∃ i j : Fin 5, i≠j ∧ d i=d j ∧ r i=r j := by
  obtain ⟨i,j,k,ij,ik,jk,dij,djk⟩ := three_of_five d
  let A := sqNorm ar ai
  let B := sqNorm br bi
  let C := 2*sign (d i)*(ar*br+ai*bi)-T
  have coeff (u v : R) (h : u≠0 ∨ v≠0) : 0<sqNorm u v := by
    have S := OrderedRing.sq_nonneg (a:=u)
    have U := OrderedRing.sq_nonneg (a:=v)
    simp only [sqNorm]
    cases h with
    | inl p => have := OrderedRing.sq_pos p; grind
    | inr p => have := OrderedRing.sq_pos p; grind
  have H : 0<A ∨ 0<B := by
    by_cases h : ar≠0 ∨ ai≠0
    · exact Or.inl (coeff _ _ h)
    · right; apply coeff; have := hL i; simp only [level,sqNorm] at this; grind
  have eqn (j : Fin 5) (D : d j=d i) : 0=A*((r j)^2)^2+C*(r j)^2+B := by
    have M := level_equation ar ai br bi (r j) (s j) (sign (d j)) (hd j) (sign_square _)
    rw [hL, D] at M
    dsimp only [A,B,C]; grind
  have act (j : Fin 5) := OrderedRing.sq_pos (show r j≠0 by have := hr j; grind)
  cases three_root_collision _ _ _ _ _ _ H (act i) (act j) (act k)
      (eqn i rfl) (eqn j dij.symm) (eqn k (dij.trans djk).symm) with
  | inl P => exact ⟨i,j,ij,dij,sq_inj_pos _ _ (hr i) (hr j) P⟩
  | inr P => cases P with
    | inl P => exact ⟨i,k,ik,dij.trans djk,sq_inj_pos _ _ (hr i) (hr k) P⟩
    | inr P => exact ⟨j,k,jk,djk,sq_inj_pos _ _ (hr j) (hr k) P⟩

/-- Both constants are attained simultaneously in an actual positive-sign pencil:
a=1, b=4i; normalized diagonals (1,1), (2,1/2), (4,1/4). Measured squared
levels are 17,8,17; the minimax center is 25/2 and radius 9/2. This is not a
lower bound on any experimental timing tolerance. -/
theorem sharp_rational_pencil :
    let a : Rat := level 1 0 0 4 1 1
    let b : Rat := level 1 0 0 4 2 (1/2)
    let c : Rat := level 1 0 0 4 4 (1/4)
    let E : Rat := 9/2
    let T : Rat := 25/2
    a=17 ∧ b=8 ∧ c=17 ∧ a-T=E ∧ T-b=E ∧ c-T=E ∧
    (sqNorm (1:Rat) 0)*(4-1)*(16-4) = 2*4*E ∧
    (sqNorm (0:Rat) 4)*(4-1)*(16-4) = 2*1*4*16*E ∧
    (∀ t e : Rat, a-t ≤ e → t-b ≤ e → E ≤ e) := by
  simp only [level,sqNorm]; grind


end Ordered
end SplitPencil
