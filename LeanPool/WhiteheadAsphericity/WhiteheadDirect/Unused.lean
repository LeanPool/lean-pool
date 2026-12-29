/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.Bridge
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PeriodLift

/-!
# An unused edge must separate its endpoints

Wind once on the distinguished edge and take the zero value on the rest
of the complex. Any real lift separates the two endpoints by one. It is
integral on the complement, giving an interval coordinate for the cut.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

variable {X : Type*} [TopologicalSpace X] [CWComplex (Set.univ : Set X)]

/-- The two endpoints may initially coincide. No separation or
injectivity at the endpoints is assumed. -/
structure FreeArc (C : CWComplex.Subcomplex (Set.univ : Set X)) (e : C(I, X)) : Prop where
  attach : ∀ t, e t ∈ (C : Set X) ↔ t = 0 ∨ t = 1
  cover : ∀ y, y ∈ (C : Set X) ∨ ∃ t, e t = y
  inj : ∀ s t, e s = e t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)

namespace FreeArc
variable [T2Space X] {C : CWComplex.Subcomplex (Set.univ : Set X)} {e : C(I, X)}

variable [CWComplex.Finite (Set.univ : Set X)]

theorem wind (h : FreeArc C e) :
    ∃ f : C(X,Period.Circle), (∀ x ∈ (C : Set X), f x = 0) ∧
      ∀ t, f (e t) = Period.proj t.val := by
  let : CompactSpace X := isCompact_univ_iff.mp (CyclicTowers.CWStage.finite_compact univ)
  let : CompactSpace C := isCompact_iff_compactSpace.mp C.closed.isCompact
  let q : C(C ⊕ I,X) := ⟨Sum.elim Subtype.val e,
    continuous_sum_dom.mpr ⟨continuous_subtypeVal,e.continuous⟩⟩
  let m : C(C ⊕ I,Period.Circle) := ⟨Sum.elim (fun _ => 0) (fun t => Period.proj t.val),
    continuous_sum_dom.mpr ⟨continuous_const,Period.cover.continuous.comp continuous_subtypeVal⟩⟩
  have onto : Function.Surjective q := by
    intro x
    rcases h.cover x with hx|⟨t,rfl⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨.inr t,rfl⟩
  have quotient : IsQuotientMap q := IsQuotientMap.of_surjective_continuous onto q.continuous
  have endpoint (t : I) (ht : t = 0 ∨ t = 1) : m (.inr t) = 0 := by
    rcases ht with rfl|rfl
    · exact AddCircle.coe_zero _
    · exact AddCircle.coe_period _
  have mixed (x : C) (t : I) (he : x.val = e t) : m (.inl x) = m (.inr t) :=
    (endpoint t ((h.attach t).mp (he ▸ x.property))).symm
  have fact : Function.FactorsThrough m q := by
    rintro (x|s) (y|t) he
    · rfl
    · exact mixed x t he
    · exact (mixed y s he.symm).symm
    · rcases h.inj s t he with rfl|⟨hs,ht⟩
      · rfl
      · exact (endpoint s hs).trans (endpoint t ht).symm
  have values := DFunLike.congr_fun (quotient.lift_comp m fact)
  exact ⟨quotient.lift m fact,fun x hx => values (.inl ⟨x,hx⟩),fun t => values (.inr t)⟩

theorem bridge (h : FreeArc C e)
    (lifts : ∀ f : C(X,AddCircle (1 : ℝ)), ∃ g : C(X,ℝ), ∀ z,
      (g z : AddCircle (1 : ℝ)) = f z) :
    ∃ q, BridgeArc C e q := by
  obtain ⟨f,hC,he⟩ := h.wind
  obtain ⟨g,hg⟩ := lifts f
  let c := g (e 0)
  have zero (x : X) (hx : x ∈ (C : Set X)) : Period.proj (g x) = 0 :=
    (hg x).trans (hC x hx)
  have hc : Period.proj c = 0 := zero _ ((h.attach 0).mpr (.inl rfl))
  have onArc (t : I) : g (e t) = (t : ℝ) + c := by
    have same : Period.proj ∘ (g ∘ e) = Period.proj ∘ (fun u : I => (u : ℝ) + c) := by
      funext u
      change (↑(g (e u)) : AddCircle (1 : ℝ)) = ↑((u : ℝ) + c)
      rw [hg,he,AddCircle.coe_add]
      change Period.proj u.val = Period.proj u.val + Period.proj c
      rw [hc,add_zero]
    have same0 : (g ∘ e) 0 = (0 : I).val + c := by simp [c]
    exact congrFun (Period.cover.eq_of_comp_eq (g.continuous.comp e.continuous)
      (continuous_subtypeVal.add continuous_const) same 0 same0) t
  let q : C(X,I) := ⟨fun x => ⟨min 1 |g x - c|,le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩,
    (continuous_const.min (g.continuous.sub continuous_const).abs).subtype_mk _⟩
  refine ⟨q,h.cover,?_,?_,h.attach⟩
  · intro t
    apply Subtype.ext
    change min 1 |g (e t) - c| = (t : ℝ)
    rw [onArc,add_sub_cancel_right,abs_of_nonneg t.property.1,min_eq_right t.property.2]
  · intro x hx
    by_cases eq : g x = c
    · exact .inl (Subtype.ext (by simp [q,eq]))
    obtain ⟨n,hn⟩ := Period.integral ((zero _ hx).trans hc.symm)
    have hn0 : n ≠ 0 := by
      intro hz
      rw [hz,Int.cast_zero] at hn
      exact eq (sub_eq_zero.mp hn.symm)
    have le : 1 ≤ |g x - c| := by
      rw [← hn,← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    exact .inr (Subtype.ext (min_eq_left le))

end FreeArc
end WhiteheadDirect
