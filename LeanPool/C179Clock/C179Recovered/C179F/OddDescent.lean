/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.HeightSpecialization
public import Mathlib.RingTheory.Norm.Basic

/-! # Odd Descent

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open A62U5.RoundTwo IntermediateField Polynomial
noncomputable section
/-- Divisibility of an exponent of the distinguished positive time coordinate.
Membership of the possible root is explicit to allow changing the coefficient field. -/
def Rigid (S : Subfield ℂ) (x : ℂ) (p : ℕ) : Prop :=
  ∀ (v : ℤ) (b : ℂ), b∈S → x^v=b^p → (p:ℤ)∣v
theorem rigid_variable (F : Subfield ℂ) (x : ℂ) (hx : Transcendental F x) {p : ℕ} (hp : 0 < p) :
    Rigid (adjoin F {x}).toSubfield x p := by
  intro v b hb he
  let e := heightRatEquiv x hx
  let T := (RatFunc.X : RatFunc F)
  have tn : T≠0 := RatFunc.X_ne_zero
  let d := e.symm (⟨b,hb⟩ : F⟮x⟯)
  have h : T^v=d^p := by
    apply e.injective; apply Subtype.ext
    rw [map_zpow₀,map_pow,AlgEquiv.apply_symm_apply]
    change ((e T : ℂ)^v)=b^p; rw [show (e T:ℂ)=x from heightRatEquiv_X x hx]; exact he
  have dn : d ≠ 0 := fun eq => (zpow_ne_zero v tn) (by simpa [eq,hp.ne'] using h)
  let o := privateOrder (F:=F) 0
  have ot : (o (Units.mk0 T tn)).toAdd=1 := by
    change fracOrder 0 T=1
    simp only [T,fracOrder,RatFunc.num_X,RatFunc.denom_X]; rw [show (X:F[X])=X-C (0:F) by
      simp,rootMultiplicity_X_sub_C]; simp [rootMultiplicity_eq_zero (p := (1:F[X])) (x:=0) (by
      simp [IsRoot])]
  have eq : (Units.mk0 T tn)^v=(Units.mk0 d dn)^p := by
    apply Units.ext; simpa [Units.val_zpow_eq_zpow_val] using h
  have a := congrArg (fun u : (RatFunc F)ˣ => (o u).toAdd) eq
  simp only [map_zpow,map_pow,toAdd_zpow,toAdd_pow,zsmul_eq_mul,nsmul_eq_mul,ot,mul_one] at a
  exact ⟨_,a⟩

/-- A quadratic adjunction cannot destroy odd-prime exponent detection.
The norm is taken in the actual simple extension, including the split degree-one case. -/
theorem rigid_adjoin_quad (S : Subfield ℂ) (x : ℂ) (hx : x ∈ S) {p : ℕ} (hp : p.Prime)
    (odd : p ≠ 2) (hold : Rigid S x p) (y : ℂ) (P : S[X]) (mon : P.Monic)
    (deg : P.natDegree ≤ 2) (root : aeval y P = 0) : Rigid (adjoin S {y}).toSubfield x p := by
  let E := S⟮y⟯
  have hy : IsIntegral S y := ⟨P,mon,root⟩
  let : FiniteDimensional S E := adjoin.finiteDimensional hy
  let n := Module.finrank S E
  have hn : n≤2 := by rw [show n=(minpoly S y).natDegree from adjoin.finrank hy]; exact
    (natDegree_le_of_dvd (minpoly.dvd S y root) mon.ne_zero).trans deg
  have npos : 0<n := Module.finrank_pos
  have pn : ¬ (p:ℤ) ∣ (n:ℤ) := by
    intro h
    have h' : p∣n := by exact_mod_cast h
    have := Nat.le_of_dvd npos h'
    have := hp.two_le
    omega
  intro v b hb he
  let xS : S := ⟨x,hx⟩
  let bE : E := ⟨b,hb⟩
  have eq : algebraMap S E (xS^v)=bE^p := Subtype.ext (by exact he)
  have nh := congrArg (Algebra.norm S) eq
  rw [Algebra.norm_algebraMap,map_pow] at nh
  have cv : x^(v*(n:ℤ))=((Algebra.norm S bE:S):ℂ)^p := by
    rw [zpow_mul,zpow_natCast]
    exact congrArg Subtype.val nh
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp (hold _ _ (Algebra.norm S bE).property
    cv)).resolve_right pn
end
end C179F
