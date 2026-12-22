/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.OddCharacters

/-! # Height Conic

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open Polynomial IntermediateField C179 A62U5.RoundTwo
noncomputable section
/-- Solve the actual half-angle height law in the reverse direction: height
is quadratic over the single exponential. Both branches of the physical
distance law are retained; the distinguished real value is not a formal root. -/
theorem height_conic (F : Subfield ℂ) (t : ℂ) (tn : t ≠ 0) (a : ℝ)
    (h l c : F) (cn : c ≠ 0)
    (fac : (c : ℂ) * (t - h) * (t - l) / t = (((Real.cosh a + 1) / 2 : ℝ) : ℂ)) :
    let x : ℂ := Real.exp a
    ∃ P : F⟮x⟯[X], P.Monic ∧ P.natDegree ≤ 2 ∧ aeval t P = 0 := by
  dsimp only
  let x : ℂ := Real.exp a
  let A := F⟮x⟯
  let xx := AdjoinSimple.gen F x
  let U : A := - (algebraMap F A h+algebraMap F A l) - (xx+xx⁻¹+2)/(4*algebraMap F A c)
  let V : A := algebraMap F A (h*l)
  let P : A[X] := X^2+(C U*X+C V)
  have dg : (C U*X+C V).degree<2 := degree_linear_lt
  have dP : P.natDegree≤2 := by
    simpa [P,add_assoc] using (natDegree_quadratic_le (a:=(1:A)) (b:=U) (c:=V))
  refine ⟨P,monic_X_pow_add dg,dP,?_⟩
  have cx : x+x⁻¹=2*((Real.cosh a:ℝ):ℂ) := by
    change ((Real.exp a:ℝ):ℂ)+((Real.exp a:ℝ):ℂ)⁻¹=_
    exact_mod_cast (show Real.exp a + (Real.exp a)⁻¹=2*Real.cosh a by
      rw [Real.cosh_eq,Real.exp_neg]; ring)
  have cn' : (c:ℂ)≠0 := Subtype.coe_injective.ne cn
  simp only [P,map_add,map_pow,aeval_X,map_mul,aeval_C]
  change t^2+((-(↑h+↑l) - (x+x⁻¹+2)/(4*↑c))*t + (↑h*↑l))=0
  rw [cx]
  push_cast at fac
  field_simp [tn] at fac
  field_simp [cn']; rw [Complex.ofReal_cosh]; linear_combination fac * 2

theorem single_field (F : Subfield ℂ) (t : ℂ) (tn : t ≠ 0) (tr : Transcendental F t)
    (a : Cell → ℝ) (h l c : HC → F) (cn : ∀ i, c i ≠ 0)
    (fac : ∀ i, (c i : ℂ) * (t - h i) * (t - l i) / t = halfRad a i)
    {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (j : Cell) :
    ∃ H : Subfield ℂ, F ≤ H ∧ t∈H ∧ (∀ i, halfVal a i∈H) ∧ Rigid H (Real.exp (a j)) p := by
  obtain ⟨P,mon,deg,rt⟩ := height_conic F t tn (a j) _ _ _ (cn _) (fac (.inl j))
  obtain ⟨S,inc,hx,ht,rig⟩ := reciprocal_base F t _ tr P mon deg rt hp odd
  have hsq (i) : halfVal a i ^ 2 ∈ S := by
    rw [halfVal_pow,←fac]
    exact S.div_mem (S.mul_mem (S.mul_mem (inc (c i).property) (S.sub_mem ht (inc (h i).property)))
      (S.sub_mem ht (inc (l i).property))) ht
  obtain ⟨H,hs,mem,hr⟩ := radical_tower S _ hx hp odd rig (halfVal a) hsq
  exact ⟨H,inc.trans hs,hs ht,mem,hr⟩
end
end C179F
