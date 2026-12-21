/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCells

/-!
# An elementary contraction criterion for presentation spaces

The attaching word of a disk is traced on the bottom side of a square,
the remaining sides being stationary at the vertex. Once the graph has
been contracted, each square represents a loop in a loop space.
The integral inverse of the exponent matrix prescribes a correcting
loop on every generator. The construction below uses actual characteristic
maps, and does not infer a marking from abstract cell counts.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.Presentation
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect
universe u v
namespace Rose

variable {X Y J L : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem solve {G : Type*} [CommGroup G] {r : J → FreeGroup L}
    (bij : Function.Bijective (boundary ℤ r)) (v : J → G) :
    ∃ φ : FreeGroup L →* G, ∀ j, φ (r j) = v j := by
  let e := LinearEquiv.ofBijective (boundary ℤ r) bij
  let d := Finsupp.linearCombination ℤ (fun j => Additive.ofMul (v j))
  let p := d.comp e.symm.toLinearMap
  let φ : FreeGroup L →* G :=
    { toFun := fun w => (p (chain ℤ w).toAdd).toMul
      map_one' := by simp
      map_mul' := by intro a b; simp }
  refine ⟨φ, fun j => ?_⟩
  have he : (chain ℤ (r j)).toAdd = e (Finsupp.single j 1) := by
    simp [e,boundary]
  change (d (e.symm (chain ℤ (r j)).toAdd)).toMul = _
  rw [he, e.symm_apply_apply]
  simp [d]

/-- The remaining axis after removing coordinate zero. -/
abbrev Axis := {j : Fin 2 // j ≠ 0}
/-- The unique remaining axis of the loop coordinate type. -/
def axis : Axis := ⟨1,by decide⟩
/-- The cubical loop type on the one remaining axis. -/
abbrev Loops (x : X) := Ω^ Axis X x
/-- The constant cubical loop at the base point. -/
abbrev zeroLoop (x : X) : Loops x := GenLoop.const

theorem axis_unique (j : Axis) : j = axis := by
  apply Subtype.ext
  change j.val = 1
  have h := j.property
  omega

/-- Identify the two concatenations using the cubical multiplication law. -/
theorem loops_comm (x : X) (p q : FundamentalGroup (Loops x) (zeroLoop x)) :
    p * q = q * p := by
  let e := homotopyGroupEquivFundamentalGroup (x := x) (0 : Fin 2)
  have ex (p q : π_ 2 X x) : e (p * q) = e p * e q := by
    obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    refine (congrArg e (HomotopyGroup.mul_spec (i := (0 : Fin 2)) (p := p) (q := q))).trans ?_
    rw [← GenLoop.fromLoop_trans_toLoop]
    let t := (GenLoop.toLoop (0 : Fin 2) q).trans (GenLoop.toLoop 0 p)
    exact congrArg (fun w => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w))
      (GenLoop.to_from 0 t)
  obtain ⟨p,rfl⟩ := e.surjective p
  obtain ⟨q,rfl⟩ := e.surjective q
  exact (ex p q).symm.trans ((congrArg e (mul_comm p q)).trans (ex q p))

/-- The vertex and interiors of a bouquet, with the quotient topology. -/
structure Bouquet (L : Type*) (x : X) where
  /-- The based characteristic path of each loop in the bouquet. -/
  edge : L → Path x x
  quotient : IsQuotientMap (Sum.elim (fun _ : Unit => x)
    (fun p : Σ _ : L, I => edge p.1 p.2))
  away : ∀ l t, edge l t = x → t = 0 ∨ t = 1
  disjoint : ∀ l k s t, edge l s ≠ x → edge l s = edge k t → l = k ∧ s = t

theorem compact_graph {X : Type*} [TopologicalSpace X] {L : Type} [Finite L]
    {x : X} (b : Bouquet L x) : CompactSpace X :=
  b.quotient.surjective.compactSpace b.quotient.continuous

theorem Bouquet.glue {x : X} (b : Bouquet L x) (y : Y) (p : L → Path y y) :
    ∃ f : C(X,Y), f x = y ∧ ∀ l t, f (b.edge l t) = p l t := by
  let u : C(Unit ⊕ (Σ _ : L, I),Y) :=
    ⟨Sum.elim (fun _ => y) (fun z => p z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_const, continuous_sigma fun l => (p l).continuous⟩⟩
  let q : C(Unit ⊕ (Σ _ : L, I),X) :=
    ⟨Sum.elim (fun _ => x) (fun z => b.edge z.1 z.2), b.quotient.continuous⟩
  have hq : IsQuotientMap q := b.quotient
  have base (z) (hz : q z = x) : u z = y := by
    rcases z with _ | ⟨l,t⟩
    · rfl
    rcases b.away l t hz with rfl | rfl
    · exact (p l).source
    · exact (p l).target
  have hf : Function.FactorsThrough u q := by
    intro z w he
    by_cases hz : q z = x
    · exact (base z hz).trans (base w (he.symm.trans hz)).symm
    rcases z with _ | ⟨l,s⟩
    · exact (hz rfl).elim
    rcases w with _ | ⟨k,t⟩
    · exact (hz he).elim
    obtain ⟨rfl,rfl⟩ := b.disjoint l k s t hz he
    rfl
  exact ⟨hq.lift u hf, DFunLike.congr_fun (hq.lift_comp u hf) (.inl ()),
    fun l t => DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨l,t⟩)⟩

/-- The fundamental-group class represented by a based path. -/
abbrev cls {x : X} (p : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

theorem Bouquet.realize {x : X} (b : Bouquet L x) (y : Y) (φ : FreeGroup L →* FundamentalGroup Y
  y) :
    ∃ (f : C(X,Y)) (h : f x = y), (FundamentalGroup.mapOfEq f h).comp
      (FreeGroup.lift fun l => cls (b.edge l)) = φ := by
  have reps (l : L) : ∃ p : Path y y, cls p = φ (FreeGroup.of l) := by
    obtain ⟨⟨p⟩⟩ := φ (FreeGroup.of l)
    exact ⟨p,rfl⟩
  choose p hp using reps
  obtain ⟨f,h,hf⟩ := b.glue y p
  refine ⟨f,h,FreeGroup.ext_hom _ _ fun l => ?_⟩
  rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, ← hp, cls, FundamentalGroup.mapOfEq_apply]
  exact congrArg cls (Path.ext (funext (hf l)))

theorem Bouquet.contract_edges {x : X} (b : Bouquet L x) (f : C(X, Y))
    (h : ∀ l, cls ((b.edge l).map f.continuous) = 1) :
    f.Homotopic (ContinuousMap.const _ (f x)) := by
  have edge (l : L) : ((b.edge l).map f.continuous).Homotopic (Path.refl (f x)) :=
    Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath (h l))
  let K (l : L) := (edge l).some
  let y := ContinuousMap.const I (f x)
  let p (l : L) : Path y y :=
    ⟨((K l).toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap).curry,
      ContinuousMap.ext fun t => ((K l).eq_fst t (show (0 : I) ∈ ({0,1} : Set I) by simp)).trans
        (congrArg f (b.edge l).source),
      ContinuousMap.ext fun t => ((K l).eq_fst t (show (1 : I) ∈ ({0,1} : Set I) by simp)).trans
        (congrArg f (b.edge l).target)⟩
  obtain ⟨g,hg,he⟩ := b.glue y p
  let A := g.uncurry.comp ContinuousMap.prodSwap
  refine ⟨{ toFun := A
            continuous_toFun := A.continuous
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    obtain ⟨z,rfl⟩ := b.quotient.surjective z
    rcases z with _ | ⟨l,t⟩
    · exact DFunLike.congr_fun hg 0
    · exact (DFunLike.congr_fun (he l t) 0).trans ((K l).apply_zero t)
  · intro z
    obtain ⟨z,rfl⟩ := b.quotient.surjective z
    rcases z with _ | ⟨l,t⟩
    · exact DFunLike.congr_fun hg 1
    · exact (DFunLike.congr_fun (he l t) 1).trans ((K l).apply_one t)

theorem Bouquet.contract {x : X} (b : Bouquet L x) (f : C(X, Y))
    (h : Subsingleton (FundamentalGroup Y (f x))) :
    f.Homotopic (ContinuousMap.const _ (f x)) :=
  b.contract_edges f fun _ => h.elim _ _

end Rose
end WhiteheadDirect
