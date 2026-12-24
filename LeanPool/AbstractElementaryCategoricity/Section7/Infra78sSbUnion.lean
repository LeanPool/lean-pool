/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sMatrix
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the union of the θ⁺-chain of level-λ pairs inside X_i ≤ Y_i
- excerpt: aec.tex 2991-2993 "At proper limits take unions; the upper bound clause into X_i, Y_i
  keeps them strong there. ... Both unions are level-λ objects, and the common upper bound clause
  gives A ≤ U."
- note: piece of `infra_78s_sh_build`. The chain is given by level-λ pairs `A_α ≤ U_α` with arrows
  into `X_i ≤ Y_i` whose images increase; the chain arrows are the factorizations through the
  images (coherence), the union is Definition 5.2(1) (aec.tex 2383 "If all members of the chain map
  by the inclusions into one object Z at an eligible level ν ≥ µ, then the inclusion of the union
  into Z is an arrow"). Proved (Dec 8): chain arrows by factorization through the images
  (`infra_79s_factorImage`, coherence), the union by Definition 5.2(1) twice, and `A ≤ U` by the
  union property of A into U (the common upper bound clause); not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Arrows into a common target cancel on the right. -/
theorem infra_78s_sb_cancel {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y Z : SystemObject K S} {g1 g2 : SystemArrow K S X Y}
    (f : SystemArrow K S Y Z) (h : g1.comp f = g2.comp f) : g1 = g2 :=
  SystemArrow.ext fun v => DFunLike.ext _ _ fun x =>
    (f.onVertex v).injective (DFunLike.congr_fun (congrArg (fun z => z.onVertex v) h) x)

/-- **One union.** A chain of level-`λ` objects with arrows into a level-`κ` object whose images
increase has a level-`λ` union, mapping into the target, covered by the members, with the union
property for every cocone compatible with the factorizations. -/
theorem infra_78s_sb_union_one {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {Z0 : W.Object κ hκ}
    {ι : Type u} [LinearOrder ι] [Nonempty ι] (hι : #ι ≤ μ)
    (A : ι → W.Object μ hμ)
    (f : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ Z0))
    (hf : ∀ α, W.permitted (X := A α) (Y := Z0) (f α))
    (hm : ∀ α β, α ≤ β → Set.range (f α).mapOcc ⊆ Set.range (f β).mapOcc) :
    ∃ (A' : W.Object μ hμ) (inc : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ A'))
      (f' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hκ Z0)),
      (∀ α, W.permitted (X := A α) (Y := A') (inc α)) ∧ W.permitted (X := A') (Y := Z0) f' ∧
      (∀ α, (inc α).comp f' = f α) ∧
      (∀ v (x : ((W.asSystem hμ A').obj v).carrier), ∃ α y, (inc α).onVertex v y = x) ∧
      ∀ {ν : Cardinal.{u}} (hν : ν ∈ W.eligible) (Z : W.Object ν hν)
        (toZ : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hν Z)),
        (∀ α, W.permitted (X := A α) (Y := Z) (toZ α)) →
        (∀ α β, α ≤ β → ∀ g : SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (A β)),
          g.comp (f β) = f α → g.comp (toZ β) = toZ α) →
        μ ≤ ν →
        ∃ toU : SystemArrow K S (W.asSystem hμ A') (W.asSystem hν Z),
          W.permitted (X := A') (Y := Z) toU ∧ ∀ α, (inc α).comp toU = toZ α := by
  classical
  have hU := hW.1
  have hμ0 := W.eligible_infinite μ hμ
  have hr : ∀ α β, α ≤ β → ∀ x, ∃ y, (f α).mapOcc x = (f β).mapOcc y := fun α β h x => by
    obtain ⟨y, hy⟩ := hm α β h ⟨x, rfl⟩
    exact ⟨y, hy.symm⟩
  -- the chain arrows: factorizations through the images (coherence)
  choose le hle hlec using fun α β (h : α ≤ β) =>
    infra_79s_factorImage (f α) (f β) (hf α) (hf β) (hr α β h)
  have hid : ∀ α, le α α le_rfl = SystemArrow.refl _ := fun α =>
    infra_78s_sb_cancel (f α) (by rw [hlec]; rfl)
  have hcomp : ∀ α β γ (h1 : α ≤ β) (h2 : β ≤ γ),
      SystemArrow.comp (le α β h1) (le β γ h2) = le α γ (h1.trans h2) := fun α β γ h1 h2 =>
    infra_78s_sb_cancel (f γ) (by
      rw [hlec α γ]
      change (le α β h1).comp ((le β γ h2).comp (f γ)) = f α
      rw [hlec, hlec])
  have hcard : ∀ v, ∃ Aset : Set (Σ i, ((W.asSystem hμ (A i)).obj v).carrier),
      #Aset ≤ μ ∧ ∀ i (x : ((W.asSystem hμ (A i)).obj v).carrier), ∃ p, p ∈ Aset ∧
        ∃ (k : ι) (hik : i ≤ k) (hpk : p.1 ≤ k),
          (le i k hik).onVertex v x = (le p.1 k hpk).onVertex v p.2 := by
    intro v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, trivial, i, le_rfl, le_rfl, rfl⟩⟩
    calc #(Set.univ : Set (Σ i, ((W.asSystem hμ (A i)).obj v).carrier))
        = #(Σ i, ((W.asSystem hμ (A i)).obj v).carrier) := Cardinal.mk_univ
      _ = Cardinal.sum (fun i => #((W.asSystem hμ (A i)).obj v).carrier) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : ι => μ) :=
          Cardinal.sum_le_sum _ _ fun i => (W.vertex_card hμ (A i) v).le
      _ = #ι * μ := by rw [Cardinal.sum_const']
      _ ≤ μ * μ := mul_le_mul_left hι μ
      _ = μ := Cardinal.mul_eq_self hμ0
  obtain ⟨A', inc, hinc, hincc, hcov, huniv⟩ := hU.union hμ ι A le hle hid hcomp hcard
  obtain ⟨f', hf', hf'c⟩ := huniv hκ Z0 f hf (fun α β h => hlec α β h) hμκ
  refine ⟨A', inc, f', hinc, hf', hf'c, hcov, ?_⟩
  intro ν hν Z toZ htoZ hcompat hμν
  exact huniv hν Z toZ htoZ (fun α β h => hcompat α β h (le α β h) (hlec α β h)) hμν

/-- **The union pair.** An increasing (by images) chain of level-`λ` pairs inside a level-`κ`
pair `X_i ≤ Y_i`, of length at most `λ`, has a level-`λ` union pair inside `X_i ≤ Y_i` whose
images are the unions of the images. -/
theorem infra_78s_sb_union {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ κ : Cardinal.{u}}
    {hμ : μ ∈ W.eligible} {hκ : κ ∈ W.eligible} (hμκ : μ ≤ κ) {Xi Yi : W.Object κ hκ}
    (j : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Yi))
    (_hj : W.permitted (X := Xi) (Y := Yi) j)
    {ι : Type u} [LinearOrder ι] [Nonempty ι] (hι : #ι ≤ μ)
    (A U : ι → W.Object μ hμ)
    (fa : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hκ Xi))
    (fu : ∀ α, SystemArrow K S (W.asSystem hμ (U α)) (W.asSystem hκ Yi))
    (incl : ∀ α, SystemArrow K S (W.asSystem hμ (A α)) (W.asSystem hμ (U α)))
    (hfa : ∀ α, W.permitted (X := A α) (Y := Xi) (fa α))
    (hfu : ∀ α, W.permitted (X := U α) (Y := Yi) (fu α))
    (hincl : ∀ α, W.permitted (X := A α) (Y := U α) (incl α))
    (hsq : ∀ α, SystemArrow.comp (incl α) (fu α) = SystemArrow.comp (fa α) j)
    (hmA : ∀ α β, α ≤ β → Set.range (fa α).mapOcc ⊆ Set.range (fa β).mapOcc)
    (hmU : ∀ α β, α ≤ β → Set.range (fu α).mapOcc ⊆ Set.range (fu β).mapOcc) :
    ∃ (A' U' : W.Object μ hμ)
      (incl' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hμ U'))
      (fa' : SystemArrow K S (W.asSystem hμ A') (W.asSystem hκ Xi))
      (fu' : SystemArrow K S (W.asSystem hμ U') (W.asSystem hκ Yi)),
      W.permitted (X := A') (Y := U') incl' ∧ W.permitted (X := A') (Y := Xi) fa' ∧
      W.permitted (X := U') (Y := Yi) fu' ∧
      SystemArrow.comp incl' fu' = SystemArrow.comp fa' j ∧
      Set.range fa'.mapOcc = ⋃ α, Set.range (fa α).mapOcc ∧
      Set.range fu'.mapOcc = ⋃ α, Set.range (fu α).mapOcc := by
  classical
  obtain ⟨A', incA, fa', hincA, hfa', hfac, hcovA, hunivA⟩ :=
    infra_78s_sb_union_one hW hμκ hι A fa hfa hmA
  obtain ⟨U', incU, fu', hincU, hfu', hfuc, hcovU, -⟩ :=
    infra_78s_sb_union_one hW hμκ hι U fu hfu hmU
  -- "the common upper bound clause gives A ≤ U"
  obtain ⟨incl', hincl', hinclc⟩ := hunivA hμ U' (fun α => (incl α).comp (incU α))
    (fun α => W.comp _ _ (hincl α) (hincU α)) (fun α β h g hg => by
      apply infra_78s_sb_cancel fu'
      change g.comp ((incl β).comp ((incU β).comp fu')) = (incl α).comp ((incU α).comp fu')
      rw [hfuc, hfuc, hsq, hsq]
      change (g.comp (fa β)).comp j = _
      rw [hg]) le_rfl
  refine ⟨A', U', incl', fa', fu', hincl', hfa', hfu', ?_, ?_, ?_⟩
  · refine SystemArrow.ext fun v => DFunLike.ext _ _ fun x => ?_
    obtain ⟨α, y, rfl⟩ := hcovA v x
    have e1 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hinclc α)) y
    have e2 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hfuc α))
      ((incl α).onVertex v y)
    have e3 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hsq α)) y
    have e4 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) (hfac α)) y
    exact (congrArg (fu'.onVertex v) e1).trans (e2.trans (e3.trans (congrArg (j.onVertex v)
      e4).symm))
  · ext z
    constructor
    · rintro ⟨⟨v, x⟩, rfl⟩
      obtain ⟨α, y, rfl⟩ := hcovA v x
      exact Set.mem_iUnion.2 ⟨α, ⟨v, y⟩, by rw [← hfac α]; rfl⟩
    · intro hz
      obtain ⟨α, y, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨(incA α).mapOcc y, by rw [← hfac α]; rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨v, x⟩, rfl⟩
      obtain ⟨α, y, rfl⟩ := hcovU v x
      exact Set.mem_iUnion.2 ⟨α, ⟨v, y⟩, by rw [← hfuc α]; rfl⟩
    · intro hz
      obtain ⟨α, y, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨(incU α).mapOcc y, by rw [← hfuc α]; rfl⟩

end
end AEC
