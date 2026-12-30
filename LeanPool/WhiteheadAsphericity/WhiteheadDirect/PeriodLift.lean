/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCube

/-!
# Lifting circle-valued maps

Monodromy of the real covering gives an integer character by subtracting
the initial point of a lift from its endpoint. The displacement is
independent of the starting sheet. Triviality of this character is the
covering-space criterion for a continuous real-valued lift.
-/

@[expose] public section

open Set Topology CyclicTowers.Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.Period

/-- The additive circle of unit period. -/
abbrev Circle := AddCircle (1 : ℝ)
/-- Reduce a real number modulo the integer lattice. -/
abbrev proj (x : ℝ) : Circle := x
/-- The real lifts of a point of the additive circle. -/
abbrev Fiber (x : Circle) := proj ⁻¹' ({x} : Set Circle)

theorem cover : IsCoveringMap proj := AddCircle.isCoveringMap_coe (1 : ℝ)

theorem onto : Function.Surjective proj := QuotientAddGroup.mk_surjective

theorem integral {x y : ℝ} (h : proj x = proj y) : ∃ n : ℤ, (n : ℝ) = x - y := by
  have hh : proj (x-y) = 0 := (AddCircle.coe_sub 1 x y).trans (sub_eq_zero.mpr h)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hh
  exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn⟩

theorem displacement {u v : C(I, ℝ)} (h : ∀ t, proj (u t) = proj (v t)) :
    u 1 - u 0 = v 1 - v 0 := by
  have hv (t : I) : proj (u t - v t) = 0 :=
    (AddCircle.coe_sub 1 _ _).trans (sub_eq_zero.mpr (h t))
  have he := cover.const_of_comp (u.continuous.sub v.continuous)
    (fun s t => (hv s).trans (hv t).symm) 1 0
  change u 1 - v 1 = u 0 - v 0 at he
  linarith

variable {x : Circle}

/-- The integer displacement of a chosen lift after transporting it around a based loop. -/
def shift (e : Fiber x) (g : FundamentalGroup Circle x) : ℤ :=
  (integral (show proj (cover.monodromy g.toPath e).val = proj e.val from
    (show proj (cover.monodromy g.toPath e).val = x from (cover.monodromy g.toPath
      e).property).trans
      (show proj e.val = x from e.property).symm)).choose

theorem shift_cast (e : Fiber x) (g : FundamentalGroup Circle x) :
    (shift e g : ℝ) = (cover.monodromy g.toPath e).val - e.val :=
  (integral (show proj (cover.monodromy g.toPath e).val = proj e.val from
    (show proj (cover.monodromy g.toPath e).val = x from (cover.monodromy g.toPath
      e).property).trans
      (show proj e.val = x from e.property).symm)).choose_spec

theorem shift_eq (e e' : Fiber x) (g : FundamentalGroup Circle x) :
    (cover.monodromy g.toPath e).val - e.val = (cover.monodromy g.toPath e').val - e'.val := by
  obtain ⟨⟨γ⟩⟩ := g
  have h (z : Fiber x) : γ 0 = proj z.val :=
    γ.source.trans (show proj z.val = x from z.property).symm
  let L (z : Fiber x) := cover.liftPath γ.toContinuousMap z.val (h z)
  have he (z : Fiber x) (t : I) : proj (L z t) = γ t :=
    congrFun (cover.liftPath_lifts γ.toContinuousMap z.val (h z)) t
  have hd : L e 1 - L e 0 = L e' 1 - L e' 0 :=
    displacement (fun t => (he e t).trans (he e' t).symm)
  unfold L at hd
  rw [cover.liftPath_zero,cover.liftPath_zero] at hd
  exact hd

/-- The fundamental-group homomorphism that sends a loop to its integer lift displacement. -/
def winding (e : Fiber x) : FundamentalGroup Circle x →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (shift e g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change shift e 1 = 0
    apply Int.cast_injective (α := ℝ)
    rw [shift_cast, Int.cast_zero]
    change (cover.monodromy (Path.Homotopic.Quotient.refl x) e).val - e.val = 0
    rw [cover.monodromy_refl]
    exact sub_self _
  map_mul' := by
    intro g h
    apply Multiplicative.toAdd.injective
    change shift e (g*h) = shift e g + shift e h
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,shift_cast,shift_cast,shift_cast]
    change (cover.monodromy (Path.Homotopic.Quotient.trans h.toPath g.toPath) e).val - _ = _
    rw [cover.monodromy_trans_apply,shift_eq e (cover.monodromy h.toPath e) g]
    ring

theorem lift {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) (hn : ¬ MapsOntoZ (FundamentalGroup X x)) (f : C(X, Circle)) :
    ∃ g : C(X,ℝ), ∀ z, (g z : Circle) = f z := by
  let : PathConnectedSpace X := .of_locallyPathConnectedSpace
  obtain ⟨t,ht⟩ := onto (f x)
  let e : Fiber (f x) := ⟨t,ht⟩
  let p : C(ℝ,Circle) := ⟨proj,cover.continuous⟩
  have hr : (FundamentalGroup.map f x).range ≤
      (FundamentalGroup.mapOfEq p (x := t) (y := f x) ht).range := by
    rintro g ⟨w, hw⟩
    have hz : shift e g = 0 := by
      rw [← hw]
      exact congrArg Multiplicative.toAdd
        (character_trivial hn ((winding e).comp (FundamentalGroup.map f x)) w)
    have hlast : (cover.monodromy g.toPath e).val = t := by
      have hh := shift_cast e g
      rw [hz,Int.cast_zero] at hh
      exact sub_eq_zero.mp hh.symm
    obtain ⟨⟨γ⟩⟩ := g
    have h0 := γ.source.trans ht.symm
    let L : Path t t :=
      ⟨cover.liftPath γ.toContinuousMap t h0,cover.liftPath_zero γ.toContinuousMap t h0,hlast⟩
    refine ⟨FundamentalGroup.fromPath (.mk L),?_⟩
    rw [FundamentalGroup.mapOfEq_apply]
    have he : (L.map p.continuous).cast ht.symm ht.symm = γ :=
      Path.ext (cover.liftPath_lifts γ.toContinuousMap t h0)
    exact congrArg (fun q : Path (f x) (f x) => FundamentalGroup.fromPath (.mk q)) he
  obtain ⟨g,⟨_,hg⟩,_⟩ := cover.existsUnique_continuousMap_lifts_of_range_le (f := f) ht hr
  exact ⟨g,fun z => congrFun hg z⟩

end WhiteheadDirect.Period
