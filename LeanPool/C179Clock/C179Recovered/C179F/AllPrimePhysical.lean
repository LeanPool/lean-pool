/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179F.HeightConic

/-! # All Prime Physical

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179F
open C179 A62U5.RoundTwo IntermediateField
noncomputable section
/-- Join the odd-prime norm witness and the exceptional square case in the
same *physical* sign field. The ambient half-root field is used only for
odd descent, never incorrectly as the base for the square case. -/
theorem full_root {B : Type} [Field B] [CharZero B] [Algebra B ℂ]
    (F : Subfield ℂ) (t : ℂ) (tn : t ≠ 0) (tr : Transcendental F t) (a : Cell → ℝ)
    (h l c : HC → F) (cn : ∀ i, c i ≠ 0)
    (fac : ∀ i, (c i : ℂ) * (t - h i) * (t - l i) / t = halfRad a i)
    (embed : ∀ b : B, algebraMap B ℂ b ∈ adjoin F {t})
    (D : HC → B) (dn : ∀ i, D i≠0) (det : Detects D 2)
    (physical : ∀ i, algebraMap B ℂ (D i)=halfRad a i)
    {q : ℕ} (hq : 0<q) (z : B) (prim : IsPrimitiveRoot z q) : RootInput a q := by
  let K := Generated (B:=B) (halfVal a)
  let L := lifted (B:=B) (halfVal a)
  let S := signField B L
  let f : S →+* ℂ := K.val.toRingHom.comp S.val.toRingHom
  let : Algebra S ℂ := f.toAlgebra
  have pw (i) := (halfVal_pow a i).trans (physical i).symm
  have sq (i) : L i ^ 2=algebraMap B K (D i) := Subtype.ext (pw i)
  have gen := generated_top _ (by decide : 0<2) _ pw
  have unit (k : Cell) : D (.inl k)-D (.inr k)=1 := by
    apply (algebraMap B ℂ).injective
    rw [map_sub,physical,physical,map_one]
    change (((Real.cosh (a k)+1)/2 : ℝ):ℂ) - (((Real.cosh (a k)-1)/2 : ℝ):ℂ)=1
    push_cast; ring
  have apart (k : Cell) : D (.inl k) ≠ D (.inr k) := fun e => by simpa [e] using unit k
  let X := halfX D L
  have xv (k) : f (X k)=((Real.exp (a k):ℝ):ℂ) := by
    have eq := congrArg K.val (halfX_sq D L sq k)
    change _ = f (X k) at eq
    rw [←eq]
    change (((Real.cosh (a k/2):ℝ):ℂ) + ((Real.sinh (a k/2):ℝ):ℂ))^2 = _
    exact_mod_cast (show (Real.cosh (a k/2)+Real.sinh (a k/2))^2 = Real.exp (a k) by
      rw [Real.cosh_add_sinh, ←Real.exp_natCast_mul]; congr 1; push_cast; ring)
  have xn (k) : (X k:K) ≠0 := by
    intro eq
    apply Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (a k))
    rw [←xv];change K.val (X k:K)=0;rw [eq,map_zero]
  apply Or.inr; constructor
  apply physicalPrimeChart (B:=S) hq X xv (algebraMap B S z) (prim.map_of_injective (algebraMap B
    S).injective)
  intro p hp _
  by_cases two : p=2
  · subst p; exact actual_half_classes D L dn sq apart gen det
  have one (j : Cell) : ∃ H : Subfield ℂ, (∀ b : K, K.val b ∈ H) ∧ Rigid H (K.val (X j:K)) p := by
    obtain ⟨H,inc,ht,hl,hr⟩ := single_field F t tn tr a h l c cn fac hp two j
    have Hb (b : B) : algebraMap B ℂ b ∈ H := by
      have Fsub : (adjoin F {t}).toSubfield ≤ H := by
        intro x hx
        change x ∈ adjoin F {t} at hx
        refine IntermediateField.adjoin_induction F (motive := fun y _ => y ∈ H) ?_ ?_
          (fun _ _ _ _ h₁ h₂ => H.add_mem h₁ h₂)
          (fun _ _ h => H.inv_mem h)
          (fun _ _ _ _ h₁ h₂ => H.mul_mem h₁ h₂) hx
        · rintro _ rfl
          exact ht
        · intro b
          exact inc b.property
      exact Fsub (embed b)
    refine ⟨H,?_,?_⟩
    · intro b
      refine IntermediateField.adjoin_induction B (motive:=fun y _ => y∈H) ?_ Hb
        (fun _ _ _ _ => H.add_mem) (fun _ _ => H.inv_mem) (fun _ _ _ _ => H.mul_mem) b.property
      rintro _ ⟨i,rfl⟩; exact hl i
    · change Rigid H (f (X j)) p; rwa [xv]
  have main := odd_by_reciprocals (fun k => (X k:K)) K.val.toRingHom xn hp two
    (half_reciprocals D L dn sq gen det unit) one
  intro v b he
  apply main v (b:K)
  have ee := congrArg S.val he
  change zmon (fun k => S.val (X k)) v = (S.val b)^p
  simpa only [zmon,map_prod,map_zpow₀,map_pow] using ee
end
end C179F
