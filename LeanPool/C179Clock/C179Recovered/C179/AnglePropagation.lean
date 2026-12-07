/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.ChartInterfaces

/-! # Angle Propagation

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
/-- Recurrence for the two multiple-angle polynomial coordinates. -/
def multAngle {T : Type*} [CommRing T] (x : T) : ℕ → T × T
  | 0 => (1,0)
  | n+1 =>
    let p := multAngle x n
    (p.1*x+p.2*(x^2-1),p.1+p.2*x)
theorem multAngle_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : A) (n : ℕ) : f (multAngle x n).1=(multAngle (f x) n).1 ∧
    f (multAngle x n).2=(multAngle (f x) n).2 := by
  induction n with
  | zero => simp [multAngle]
  | succ n ih => simp [multAngle,ih.1,ih.2]
theorem multAngle_eval (x : ℝ) (n : ℕ) :
    (multAngle (Real.cosh x) n).1=Real.cosh (n*x) ∧
    (multAngle (Real.cosh x) n).2*Real.sinh x = Real.sinh (n*x) := by
  induction n with
  | zero => simp [multAngle]
  | succ n ih =>
    simp only [multAngle,Nat.cast_succ,add_mul,one_mul,Real.cosh_add,Real.sinh_add,←ih.1,←ih.2]
    constructor
    · linear_combination (multAngle (Real.cosh x) n).2 * Real.cosh_sq_sub_sinh_sq x
    · ring
/-- Multiplying each coordinate by a fixed nonzero factor in the base
preserves a private sign change at that cell. Other factors may vanish. -/
theorem moves_scaled {K : Type*} [Field K] (S : Subfield K) (j : Cell → K) (f : Cell → S)
    (p : Cell) (h : MoveAt S j p) (hn : f p ≠ 0) :
    MoveAt S (fun k => (f k : K)*j k) p := by
  obtain ⟨σ,fix,move,rest⟩ := h.exists_map
  refine ⟨σ,fix,?_,?_⟩
  · rw [map_mul,fix];exact (mul_right_inj' (show (f p : K) ≠ 0 by exact_mod_cast hn)).not.mpr move
  · intro k hk;rw [map_mul,fix,rest k hk]
/-- One sign chart for the original cosh/sinh already supplies the chart at
*every* positive integer. This needs no extra physical sign independence at j times the marks. -/
noncomputable def signChartAtMultiple {a : Cell → ℝ} (D : SignChart a 1) (n : ℕ) (hn : 0 < n) :
    SignChart a n := by
  letI := D.field
  let c (k : Cell) := (multAngle (D.C k) n).1
  let f (k : Cell) := (multAngle (D.C k) n).2
  let ι := D.embed.comp D.S.subtype
  have evc (k : Cell) : ι (D.C k)=(Real.cosh (a k) : ℂ) := by simpa [ι] using D.evalC k
  have evj (k : Cell) : D.embed (D.J k)=(Real.sinh (a k) : ℂ) := by simpa using D.evalJ k
  have ec (k : Cell) : D.embed (c k)=(Real.cosh (n*a k) : ℂ) := by
    change ι (multAngle (D.C k) n).1=_
    rw [(multAngle_map ι _ _).1,evc]
    have h := (multAngle_map Complex.ofRealHom (Real.cosh (a k)) n).1
    simp only [Complex.ofRealHom_eq_coe] at h
    rw [←h,(multAngle_eval _ _).1]
  have ef (k : Cell) : D.embed ((f k : D.K)*D.J k)=(Real.sinh (n*a k) : ℂ) := by
    rw [map_mul,evj]
    change ι (multAngle (D.C k) n).2 * _=_
    rw [(multAngle_map ι _ _).2,evc]
    have h := (multAngle_map Complex.ofRealHom (Real.cosh (a k)) n).2
    simp only [Complex.ofRealHom_eq_coe] at h
    rw [←h,←Complex.ofReal_mul,(multAngle_eval _ _).2]
  have nz (k : Cell) (mv : MoveAt D.S D.J k) : f k ≠ 0 := by
    obtain ⟨σ,_,move,_⟩ := mv.exists_map
    have hj : D.J k ≠ 0 := by intro hz;apply move;rw [hz,map_zero]
    have hx : a k ≠ 0 := by
      intro hz;apply hj;apply D.embed.injective;rw
        [evj,hz,Real.sinh_zero,Complex.ofReal_zero,map_zero]
    intro hz
    have hh := ef k
    rw [hz,Subfield.coe_zero,zero_mul,map_zero] at hh
    have rhs := Complex.ofReal_eq_zero.mp hh.symm
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) hx (Real.sinh_eq_zero.mp rhs)
  exact {K:=D.K, field:=D.field, S:=D.S, C:=c, J:=fun k => (f k : D.K)*D.J k,
         moveO:=fun r => moves_scaled D.S D.J f _ (D.moveO r) (nz _ (D.moveO r)),
         moveM:=fun r => moves_scaled D.S D.J f _ (D.moveM r) (nz _ (D.moveM r)),
         embed:=D.embed, evalC:=ec, evalJ:=ef}
end C179
