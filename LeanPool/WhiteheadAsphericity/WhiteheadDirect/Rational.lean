/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Indicability
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Balance

/-!
# Rational abelianization and cyclic quotients

The tensor product vanishes precisely when every rational character is zero.
This statement applies to arbitrary groups. Finite generation is needed only
to pass from a nonzero rational character to an infinite cyclic quotient.
The comparison with first singular homology is a separate topological theorem.
-/

@[expose] public section

open CyclicTowers.Topology CyclicTowers.Indicability CyclicTowers.Presentation Multiplicative
open scoped TensorProduct

namespace WhiteheadDirect

/-- The rational tensor product of the additive form of the group abelianization. -/
abbrev RationalAbelianization (G : Type*) [Group G] :=
  ℚ ⊗[ℤ] Additive (Group.Abelianization G)

variable {G : Type*} [Group G]

theorem character_zero_of_rational (h : Subsingleton (RationalAbelianization G))
    (χ : G →* Multiplicative ℚ) (g : G) : χ g = 1 := by
  let f := (MonoidHom.toAdditiveLeft (Group.Abelianization.lift χ)).toIntLinearMap
  let d := TensorProduct.lift (((LinearMap.mul ℤ ℚ).comp f).flip)
  have hz : d ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)) = 0 := by
    exact (congrArg d (h.elim _ 0)).trans (map_zero d)
  unfold d at hz
  rw [TensorProduct.lift.tmul] at hz
  change f (Additive.ofMul (Group.Abelianization.of g)) * 1 = 0 at hz
  rw [mul_one] at hz
  change ((Group.Abelianization.lift χ) (Group.Abelianization.of g)).toAdd = 0 at hz
  rw [Group.Abelianization.lift_apply_of] at hz
  exact Multiplicative.toAdd.injective hz

theorem rational_of_characters (h : ∀ χ : G →* Multiplicative ℚ, ∀ g, χ g = 1) :
    Subsingleton (RationalAbelianization G) := by
  by_contra ht
  let : Nontrivial (RationalAbelianization G) := not_subsingleton_iff_nontrivial.mp ht
  obtain ⟨d,hd,_⟩ := Submodule.exists_le_ker_of_lt_top
    (⊥ : Submodule ℚ (RationalAbelianization G)) bot_lt_top
  let i := TensorProduct.mk ℤ ℚ (Additive (Group.Abelianization G)) 1
  let f := d.toAddMonoidHom.comp i.toAddMonoidHom
  let χ := (AddMonoidHom.toMultiplicativeRight f).comp Group.Abelianization.of
  have hz (y : Additive (Group.Abelianization G)) : d ((1 : ℚ) ⊗ₜ[ℤ] y) = 0 := by
    have hs : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G) :=
      QuotientGroup.mk_surjective
    obtain ⟨a,rfl⟩ := Additive.ofMul.surjective y
    obtain ⟨g,rfl⟩ := hs a
    exact congrArg Multiplicative.toAdd (h χ g)
  apply hd
  apply LinearMap.ext
  intro v
  change d v = 0
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add,hv,hw,add_zero]
  | tmul x y =>
    have he : x ⊗ₜ[ℤ] y = x • ((1 : ℚ) ⊗ₜ[ℤ] y) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [he,map_smul,hz,smul_zero]

theorem rational_iff_characters :
    Subsingleton (RationalAbelianization G) ↔
      ∀ χ : G →* Multiplicative ℚ, ∀ g, χ g = 1 :=
  ⟨character_zero_of_rational,rational_of_characters⟩

/-- This is the direction used for a source with zero rational first homology. -/
theorem no_epi_of_rational (h : Subsingleton (RationalAbelianization G)) :
    ¬ MapsOntoZ G := by
  rintro ⟨p,hp⟩
  obtain ⟨g,hg⟩ := hp (ofAdd 1)
  have hh := character_zero_of_rational h
    ((AddMonoidHom.toMultiplicative (Int.castAddHom ℚ)).comp p) g
  rw [MonoidHom.comp_apply,hg] at hh
  have hq : ((1 : ℤ) : ℚ) = 0 := congrArg Multiplicative.toAdd hh
  simp at hq

/-- The converse uses a finite list of generators to clear denominators. -/
theorem rational_of_no_epi (hfg : Group.FG G) (h : ¬ MapsOntoZ G) :
    Subsingleton (RationalAbelianization G) := by
  obtain ⟨X,hX,p,hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hfg
  apply rational_of_characters
  intro χ g
  by_contra hn
  exact h (onto_of_character p hp χ ⟨g,hn⟩)

theorem no_epi_iff_rational (hfg : Group.FG G) :
    ¬ MapsOntoZ G ↔ Subsingleton (RationalAbelianization G) :=
  ⟨rational_of_no_epi hfg,no_epi_of_rational⟩

section Presentations
variable {J A : Type*} (r : J → FreeGroup A)

/-- Every functional annihilating the relator boundaries descends to a
rational character. No finiteness hypothesis is used. -/
theorem boundary_of_rational (h : Subsingleton (RationalAbelianization (Old r))) :
    Function.Surjective (boundary ℚ r) := by
  apply LinearMap.range_eq_top.mp
  by_contra hn
  obtain ⟨d,hd,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let c := (AddMonoidHom.toMultiplicative d.toAddMonoidHom).comp (chain ℚ)
  have hle : Subgroup.normalClosure (Set.range r) ≤ c.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    have hv : (chain ℚ (r j)).toAdd ∈ (boundary ℚ r).range :=
      ⟨Finsupp.single j 1,by simp [boundary]⟩
    have hz : d (chain ℚ (r j)).toAdd = 0 := LinearMap.mem_ker.mp (hker hv)
    exact MonoidHom.mem_ker.mpr (congrArg ofAdd hz)
  let χ : Old r →* Multiplicative ℚ := QuotientGroup.lift _ c hle
  have hz (a : A) : d (Finsupp.single a 1) = 0 := by
    have he := character_zero_of_rational h χ (PresentedGroup.of a)
    change ofAdd (d (chain ℚ (FreeGroup.of a)).toAdd) = 1 at he
    simpa only [chain_of,toAdd_ofAdd,toAdd_one] using congrArg Multiplicative.toAdd he
  apply hd
  apply Finsupp.lhom_ext
  intro a x
  have he := congrArg (fun y : ℚ => x • y) (hz a)
  rw [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one,smul_zero] at he
  exact he

/-- Every character of the presented group factors through a linear
functional on the generator chains that annihilates each boundary. -/
theorem rational_of_boundary (h : Function.Surjective (boundary ℚ r)) :
    Subsingleton (RationalAbelianization (Old r)) := by
  apply rational_of_characters
  intro χ g
  let d := Finsupp.linearCombination ℚ (fun a : A => (χ (PresentedGroup.of a)).toAdd)
  have he : (AddMonoidHom.toMultiplicative d.toAddMonoidHom).comp (chain ℚ) =
      χ.comp (PresentedGroup.mk (Set.range r)) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply,chain_of]
    change ofAdd (d (Finsupp.single a 1)) = χ (PresentedGroup.of a)
    simp [d]
  have span := LinearMap.range_eq_top.mpr h
  rw [boundary,Finsupp.range_linearCombination] at span
  have hd : d = 0 := by
    apply LinearMap.ext_on span
    rintro _ ⟨j,rfl⟩
    have he' := DFunLike.congr_fun he (r j)
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,PresentedGroup.one_of_mem
      (Set.mem_range_self j),map_one] at he'
    exact congrArg Multiplicative.toAdd he'
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ g
  rw [← MonoidHom.comp_apply,← he,MonoidHom.comp_apply]
  change ofAdd (d (chain ℚ x).toAdd) = 1
  rw [hd]
  rfl

theorem rational_iff_boundary :
    Subsingleton (RationalAbelianization (Old r)) ↔ Function.Surjective (boundary ℚ r) :=
  ⟨boundary_of_rational r,rational_of_boundary r⟩

end Presentations

universe u

/-- Presentation argument from the proof of Lemma 2.1(c) of the Whitehead preprint
<https://arxiv.org/html/2612.22493v1#S2>, using vanishing of the rationalized
abelianization of the old group. -/
theorem Ambient.trivial_of_rational {J A : Type} [Finite J] [Finite A]
    {r : J → FreeGroup A} (h : Ambient.{u} r) (ha : Coefficients)
    (hz : Subsingleton (RationalAbelianization (Old r))) :
    Subsingleton (Old r) ∧ Function.Bijective (boundary ℤ r) := by
  exact h.trivial ha (boundary_of_rational r hz)

end WhiteheadDirect
