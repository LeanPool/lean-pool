/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Presentation
public import LeanPool.WhiteheadAsphericity.CyclicTowers.Topology

/-!
# Finite presentation tests for local indicability

The only topological realization assumption at the end of this file concerns
individual finite presentations and homomorphisms from their presented groups.
The selection of relators from a possibly infinitely generated kernel, and the
passage from rational linear functionals to epimorphisms onto ℤ, are algebraic.
-/

@[expose] public section

namespace CyclicTowers.Indicability

open Multiplicative CyclicTowers.Presentation CyclicTowers.Topology
noncomputable section

variable {G X : Type*} [Group G]

/-- Every finite list of rational numbers is contained in a cyclic subgroup.
We use the product of the denominators as a common denominator. -/
theorem finite_rationals [Finite X] (q : X → Multiplicative ℚ) :
    ∃ a : Multiplicative ℚ, ∀ i, q i ∈ Subgroup.zpowers a := by
  let := Fintype.ofFinite X
  let D := ∏ i : X, (q i).toAdd.den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).toAdd.den_ne_zero)
  refine ⟨ofAdd (D : ℚ)⁻¹, fun i => Subgroup.mem_zpowers_iff.mpr ?_⟩
  let r := (q i).toAdd
  have hd : r.den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).toAdd.den)
    (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := fun h => hD (by rw [hk, h, mul_zero])
  refine ⟨r.num * k, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, zsmul_eq_mul, toAdd_ofAdd, ← div_eq_mul_inv, hk, Nat.cast_mul,
    Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hk0)]
  exact Rat.num_div_den r

/-- A nonzero rational character of a finitely generated group gives a
surjection onto the infinite cyclic group, including when its original
values do not contain 1. -/
theorem onto_of_character [Finite X] (p : FreeGroup X →* G) (hp : Function.Surjective p)
    (f : G →* Multiplicative ℚ) (hf : ∃ g, f g ≠ 1) : MapsOntoZ G := by
  obtain ⟨a, ha⟩ := finite_rationals (fun i : X => f (p (FreeGroup.of i)))
  have ht : f.range ≤ Subgroup.zpowers a := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨u, rfl⟩ := hp g
    have hu : u ∈ Subgroup.closure (Set.range (FreeGroup.of : X → FreeGroup X)) := by
      rw [FreeGroup.closure_range_of]; exact Subgroup.mem_top _
    have hle : Subgroup.closure (Set.range (FreeGroup.of : X → FreeGroup X)) ≤
        (Subgroup.zpowers a).comap (f.comp p) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact ha i
    exact hle hu
  obtain ⟨g, hg⟩ := hf
  let : Nontrivial f.range := ⟨f.rangeRestrict g, 1, fun h => hg (congrArg Subtype.val h)⟩
  obtain ⟨e⟩ := LinearOrderedCommGroup.isCyclic_iff_nonempty_equiv_int.mp
    (Subgroup.isCyclic_of_le ht)
  exact ⟨e.toMulEquiv.toMonoidHom.comp f.rangeRestrict,
    e.surjective.comp f.rangeRestrict_surjective⟩

/-- Exponent sums of words in the kernel of a choice of generators. -/
def kernelVectors (p : FreeGroup X →* G) : Set (X →₀ ℚ) :=
  Set.range fun u : p.ker => (chain ℚ u.val).toAdd

/-- If the exponent vectors of the kernel do not span, a nonzero functional
annihilating their span descends to a character on G. -/
theorem span_of_not_onto [Finite X] (p : FreeGroup X →* G)
    (hp : Function.Surjective p) (h : ¬ MapsOntoZ G) :
    Submodule.span ℚ (kernelVectors p) = ⊤ := by
  by_contra hn
  obtain ⟨d, hd, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let χ := (AddMonoidHom.toMultiplicative d.toAddMonoidHom).comp (chain ℚ)
  have hc : p.ker ≤ χ.ker := by
    intro u hu
    have hh := hker (Submodule.subset_span (s := kernelVectors p)
      (a := (chain ℚ u).toAdd) ⟨⟨u, hu⟩, rfl⟩)
    have hz : d (chain ℚ u).toAdd = 0 := LinearMap.mem_ker.mp hh
    exact MonoidHom.mem_ker.mpr (congrArg ofAdd hz)
  let f := p.liftOfSurjective hp ⟨χ, hc⟩
  apply h
  apply onto_of_character p hp f
  by_contra! hzero
  apply hd
  apply LinearMap.ext
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | single i c =>
    have hχ : χ (FreeGroup.of i) = 1 := by
      have hh := hzero (p (FreeGroup.of i))
      simpa [f] using hh
    change ofAdd (d (chain ℚ (FreeGroup.of i)).toAdd) = 1 at hχ
    have hi : d (Finsupp.single i 1) = 0 := by
      simpa only [chain_of, toAdd_ofAdd, toAdd_one] using congrArg Multiplicative.toAdd hχ
    have hh := congrArg (fun z : ℚ => c • z) hi
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero] at hh
    exact hh

/-- Select exactly one relator for each generator, with rational exponent
vectors forming a basis. This uses no finiteness assumption on the kernel. -/
theorem select_basis (p : FreeGroup X →* G)
    (hspan : Submodule.span ℚ (kernelVectors p) = ⊤) :
    ∃ r : X → FreeGroup X, (∀ i, p (r i) = 1) ∧ Function.Bijective (boundary ℚ r) := by
  let B := Module.Basis.ofSpan hspan.ge
  let C := B.reindex (B.indexEquiv Finsupp.basisSingleOne)
  have hc : Set.range C ⊆ kernelVectors p := by
    rw [show Set.range C = Set.range B from Module.Basis.range_reindex _ _]
    exact Module.Basis.ofSpan_subset hspan.ge
  have hsel (i : X) : ∃ u : p.ker, (chain ℚ u.val).toAdd = C i :=
    hc (Set.mem_range_self i)
  choose u hu using hsel
  refine ⟨fun i => (u i).val, fun i => MonoidHom.mem_ker.mp (u i).property, ?_⟩
  rw [boundary, show (fun a => (chain ℚ (u a).val).toAdd) = ⇑C from funext hu]
  exact ⟨C.linearIndependent, fun y => ⟨C.repr y, C.linearCombination_repr y⟩⟩

/-- Descend the chosen generating map through a presentation whose relations
it kills, retaining surjectivity. -/
theorem presentation_surjection (p : FreeGroup X →* G) (hp : Function.Surjective p)
    (r : X → FreeGroup X) (hr : ∀ i, p (r i) = 1) :
    ∃ f : Old r →* G, Function.Surjective f := by
  let q := PresentedGroup.mk (Set.range r)
  have hle : q.ker ≤ p.ker := by
    intro x hx
    have hu : x ∈ Subgroup.normalClosure (Set.range r) :=
      PresentedGroup.mk_eq_one_iff.mp (MonoidHom.mem_ker.mp hx)
    exact (Subgroup.normalClosure_le_normal (N := p.ker)
      (by rintro _ ⟨i, rfl⟩; exact MonoidHom.mem_ker.mpr (hr i))) hu
  let f := q.liftOfSurjective (PresentedGroup.mk_surjective _) ⟨p, hle⟩
  refine ⟨f, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hp y
  exact ⟨q x, by simp [f]⟩

/-- Every finitely generated group not mapping onto ℤ is an image of a
finite balanced presentation whose rational boundary is bijective. -/
theorem acyclic_presentation (hfg : Group.FG G) (h : ¬ MapsOntoZ G) :
    ∃ (X : Type) (_ : Finite X) (r : X → FreeGroup X),
      Function.Bijective (boundary ℚ r) ∧ ∃ f : Old r →* G, Function.Surjective f := by
  obtain ⟨X, hX, p, hp⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hfg
  obtain ⟨r, hr, hb⟩ := select_basis p (span_of_not_onto p hp h)
  exact ⟨X, hX, r, hb, presentation_surjection p hp r hr⟩

/-- Surjectivity of the rational boundary already precludes epimorphisms onto ℤ. -/
theorem presentation_not_onto (r : X → FreeGroup X)
    (hb : Function.Surjective (boundary ℚ r)) : ¬ MapsOntoZ (Old r) := by
  rintro ⟨f, hf⟩
  have hspan := LinearMap.range_eq_top.mpr hb
  rw [boundary, Finsupp.range_linearCombination] at hspan
  let c (i : X) := (f (PresentedGroup.of i)).toAdd
  have hh : weight c = f.comp (PresentedGroup.mk (Set.range r)) := by
    apply FreeGroup.ext_hom
    intro i
    rw [weight_of]
    rfl
  have hc (i : X) : weight c (r i) = 1 := by
    rw [hh, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_range_self i), map_one]
  have hz : f = 1 := by
    apply PresentedGroup.ext
    intro i
    exact congrArg ofAdd (weight_vanishes_of_span r hspan c hc i)
  obtain ⟨g, hg⟩ := hf (ofAdd 1)
  rw [hz] at hg
  have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd hg
  exact zero_ne_one h01

/-- A criterion for local indicability using only finite presentations with
invertible rational boundary. -/
theorem locally_indicable
    (htest : ∀ (X : Type), Finite X → ∀ r : X → FreeGroup X,
      Function.Bijective (boundary ℚ r) → ∀ f : Old r →* G, f = 1) :
    LocallyIndicable G := by
  intro H hfg hnt
  by_contra hn
  obtain ⟨X, hX, r, hb, f, hf⟩ :=
    acyclic_presentation ((Group.fg_iff_subgroup_fg H).mpr hfg) hn
  have hz := htest X hX r hb (H.subtype.comp f)
  obtain ⟨u, hu⟩ := exists_ne (1 : H)
  obtain ⟨x, rfl⟩ := hf u
  exact hu (Subtype.ext (DFunLike.congr_fun hz x))

section Realizations

open _root_.Topology
universe u

/-- The outstanding geometric realization step. A finite presentation and a
homomorphism into the target can be realized by a finite connected complex and
a pointed map. Only a surjection from the presentation group is required here.
There is no assumption involving indicability, the rational boundary, or towers. -/
def RealizesPresentations (B : Stage.{u}) : Prop :=
  ∀ (x : B.carrier) (X : Type), Finite X → ∀ (r : X → FreeGroup X)
    (φ : Old r →* FundamentalGroup B.carrier x),
    ∃ (P : Stage.{u}) (_ : CWComplex.Finite P.carrier) (_ : ConnectedSpace P.carrier)
      (a : P.carrier) (f : C(P.carrier, B.carrier)) (h : f a = x)
      (e : Old r →* FundamentalGroup P.carrier a),
      Function.Surjective e ∧ (FundamentalGroup.mapOfEq f h).comp e = φ

/-- Derive the finite test used in the topological argument from ordinary
realization of finite presentations, with no restriction on the subgroup. -/
theorem finite_realizations {B : Stage} (hr : RealizesPresentations B) :
    FiniteRealizations B := by
  intro x H hfg hn
  obtain ⟨X, hX, r, hb, g, hg⟩ :=
    acyclic_presentation ((Group.fg_iff_subgroup_fg H).mpr hfg) hn
  obtain ⟨P, hf, hc, a, f, he, e, hs, hd⟩ := hr x X hX r (H.subtype.comp g)
  refine ⟨P, hf, hc, a, f, he, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    exact presentation_not_onto r hb.2 ⟨q.comp e, hq.comp hs⟩
  · have hh := congrArg MonoidHom.range hd
    rw [MonoidHom.range_comp, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hs,
      MonoidHom.range_eq_top.mpr hg, ← MonoidHom.range_eq_map, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at hh
    exact hh

/-- Conditional topological implication with the more elementary realization
input in place of the test subgroup construction. -/
theorem locally_indicable_of_realizations (B : Stage)
    (ht : PositiveTowerCriterion B) (hl : FiniteFactorizations B)
    (hr : RealizesPresentations B) (x : B.carrier) :
    LocallyIndicable (FundamentalGroup B.carrier x) :=
  locallyIndicable_of_towers B ht hl (finite_realizations hr) x

end Realizations

end

end CyclicTowers.Indicability
