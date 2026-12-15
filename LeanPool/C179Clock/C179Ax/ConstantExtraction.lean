/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Ax.MinimalRows
public import LeanPool.C179Clock.C179Ax.DimensionRows

/-! # Constant Extraction

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Ax.ConstantExtraction
open Finset Set C179Ax.ClosedRows
variable {C E F ι J : Type*} [Field C] [Field E] [Field F]
    [Algebra C E] [Algebra E F] [Algebra C F] [IsScalarTower C E F] [Fintype ι] [Fintype J]
local notation "j" => algebraMap E F

/-- A low-dimensional basis of the *internally generated* field E gives a
nonzero actual-constant relation among the genuine logarithmic-minus-exact
rows, valid for every coordinate derivation of E, not just the observed d. -/
theorem from_axes (d : Derivation C F F)
    (constants : ∀ z : F,d z=0 → ∃ w:C,z=algebraMap C F w)
    (p : J→Derivation C E E) (v : J→F)
    (ce : ∀ l m e,p l (p m e)=p m (p l e))
    (de : ∀ e:E,d (j e)=∑ l,v l*j (p l e))
    (allD : ∀ D : Derivation C E E,∃ q : J→E,∀ e,D e=∑ l,q l*p l e)
    (moving : ∃ e:E,d (j e)≠0) (few : Fintype.card J≤Fintype.card ι)
    (x y : ι→E) (hn : ∀ i,y i≠0) (ode : ∀ i,d (j (y i))=j (y i)*d (j (x i))) :
    ∃ c : ι→C,(∃ i,c i≠0) ∧
      ∀ D : Derivation C E E,∑ i,algebraMap C E (c i)*(D (y i)/y i-D (x i))=0 := by
  classical
  let ω := row p x y
  have closed_ (i l m) : p m (ω i l)=p l (ω i m) := closed p x y ce i m l
  have vel : ∃ l,v l≠0 := by
    by_contra! hz
    obtain ⟨e,he⟩ := moving
    exact he (by simp [de,hz])
  have ann (i) : ∑ l,v l*j (ω i l)=0 := by
    have yn : j (y i)≠0 := (map_ne_zero_iff j (algebraMap E F).injective).mpr (hn i)
    calc
      (∑ l,v l*j (ω i l)) =
          (∑ l,v l*j (p l (y i)))/j (y i) - ∑ l,v l*j (p l (x i)) := by
        simp only [ω,row,map_sub,map_mul,map_inv₀,div_eq_mul_inv,mul_sub,Finset.sum_sub_distrib,
          Finset.sum_mul,mul_assoc]
      _ = 0 := by rw [←de,←de,ode,mul_div_cancel_left₀ _ yn,sub_self]
  obtain ⟨a,na,zeros,rel⟩ := MinimalRows.minimal_constant_relation d p v de ω closed_ ann
    (DimensionRows.row_relation_of_annihilator ω v few vel ann)
  choose c hc using fun i => constants (j (a i)) (zeros i)
  have conv_ (i) : a i=algebraMap C E (c i) := (algebraMap E F).injective
    ((hc i).trans (IsScalarTower.algebraMap_apply C E F (c i)))
  obtain ⟨i₀,hi₀⟩ := na
  refine ⟨c,⟨i₀,fun hz => one_ne_zero ((hi₀.symm.trans (conv_ i₀)).trans (by simp [hz]))⟩,?_⟩
  intro D
  obtain ⟨q,expand⟩ := allD D
  have vanish (l) : ∑ i,algebraMap C E (c i)*ω i l=0 := by simpa only [←conv_] using rel l
  have express (i) : D (y i)/y i-D (x i)=∑ l,q l*ω i l := by
    rw [expand,expand]
    simp only [ω,row,div_eq_mul_inv,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
  simp_rw [express,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero; intro l _
  calc
    (∑ i,algebraMap C E (c i)*(q l*ω i l))=q l*(∑ i,algebraMap C E (c i)*ω i l) := by
      rw [mul_sum];apply sum_congr rfl;intro i _;ring
    _ = 0 := by rw [vanish,mul_zero]
end C179Ax.ConstantExtraction
