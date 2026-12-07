/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.TwoFreeRows

/-! # Integer Minor

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
variable {K F : Type*} [Field K] [Field F]
/-- Private changes of each outer and each middle difference, fixing a common
base subfield and all unselected coordinates. -/
structure Changes (S : Subfield K) (U V : Rows → K) : Prop where
  outer : ∀ r, ∃ σ : K ≃+* K, (∀ x : S, σ x=x) ∧ σ (U r) ≠ U r ∧
    (∀ j, j ≠ r → σ (U j)=U j) ∧ (∀ j, σ (V j)=V j)
  middle : ∀ r, ∃ σ : K ≃+* K, (∀ x : S, σ x=x) ∧ σ (V r) ≠ V r ∧
    (∀ j, j ≠ r → σ (V j)=V j) ∧ (∀ j, σ (U j)=U j)
/-- The residual at a row after subtracting its combination of the two reference rows. -/
def res (q : Rows) (l m : Rows → K) (T : Rows → K) (i : Rows) :=
  T i - l i*T 0-m i*T q
theorem residual_minor (S : Subfield K) (U V : Rows → K) (act : Changes S U V)
    (q r s : Rows) (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hrq : r ≠ q) (hsq : s ≠ q) (hrs : r ≠ s)
    (l m : Rows → S) :
    let R := res q (fun i => (l i : K)) (fun i => (m i : K))
    R U r * R V s ≠ R V r * R U s := by
  dsimp only
  let R := res q (fun i => (l i : K)) (fun i => (m i : K))
  change R U r * R V s ≠ R V r * R U s
  obtain ⟨σ,f,changed,stable,vfix⟩ := act.outer r
  obtain ⟨ρ,g,delta,steady,_⟩ := act.middle s
  have hn : R V s ≠ 0 := by
    intro z
    have e := congrArg ρ z
    simp only [res, Fin.isValue, map_sub, map_mul, g, steady 0 hs0.symm, steady q hsq.symm,
      map_zero, R] at e
    dsimp [R,res] at z
    exact delta (by linear_combination e-z)
  have hu : σ (R U r) ≠ R U r := by
    intro he
    simp only [res, Fin.isValue, map_sub, map_mul, f, stable 0 hr0.symm, stable q hrq.symm,
      sub_left_inj, R] at he
    exact changed he
  have hvr (i) : σ (R V i)=R V i := by simp [R,res,vfix,f]
  have hus : σ (R U s)=R U s := by simp [R,res,stable s hrs.symm,stable 0 hr0.symm,stable q
    hrq.symm,f]
  intro he
  have hh := congrArg σ he
  rw [map_mul,map_mul,hvr,hvr,hus,←he] at hh
  exact hu (mul_right_cancel₀ hn hh)
/-- The two signed columns are independent modulo both invariant base columns
*after arbitrary field extension*; the coefficients being tested are not moved. -/
theorem signed_columns_quotient (S : Subfield K) (A B : Rows → S) (U V : Rows → K)
    (act : Changes S U V) (anchor : A 0 ≠ 0) (ι : K →+* F) (a b c d : F)
    (rel : ∀ i, a * ι (A i) + b * ι (B i) + c * ι (U i) + d * ι (V i) = 0) : c=0 ∧ d=0 := by
  obtain ⟨q,r,s,l,m,hr0,hs0,hrq,hsq,hrs,ha,hb⟩ := two_free_rows A B anchor
  let R := res q (fun i => (l i : K)) (fun i => (m i : K))
  have row (i) : c*ι (R U i)+d*ι (R V i)=0 := by
    have h1 := congrArg (fun x : S => ι (x:K)) (ha i)
    have h2 := congrArg (fun x : S => ι (x:K)) (hb i)
    simp only [Subfield.coe_add,Subfield.coe_mul,map_add,map_mul] at h1 h2
    simp only [R,res,map_sub,map_mul]
    linear_combination rel i - ι (l i : K)*rel 0 - ι (m i : K)*rel q - a*h1 - b*h2
  have hh := residual_minor S U V act q r s hr0 hs0 hrq hsq hrs l m
  have sep : ι (R U r)*ι (R V s)-ι (R V r)*ι (R U s) ≠ 0 := by
    apply sub_ne_zero.mpr;intro hz;apply hh;apply ι.injective;simpa only [map_mul] using hz
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left sep
    linear_combination ι (R V s)*row r - ι (R V r)*row s
  · apply (mul_eq_zero.mp ?_).resolve_left sep
    linear_combination ι (R U r)*row s - ι (R U s)*row r
end C179
