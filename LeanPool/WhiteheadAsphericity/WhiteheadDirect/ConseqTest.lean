/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqCorrection

/-!
# Realizing homomorphisms from presentation complexes

Assignment of based loops to the edges of a bouquet yields a continuous
map. Each square is filled by a relative path homotopy because its word
is a relator. The only group generation hypothesis concerns the original
presentation space and does not refer to any target or test map.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.Presentation
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect
universe u
namespace Rose

variable {X Y J L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : Attachment X J 2} {r : J → FreeGroup L}

/-- Map the bouquet generators to their fundamental-group classes in the entire attachment space. -/
def Marking.generators (m : Marking a r) : FreeGroup L →* FundamentalGroup X m.pt.val :=
  (FundamentalGroup.map (incl a.lower) m.pt).comp
    (FreeGroup.lift fun l => cls (m.b.edge l))

theorem Marking.relator (m : Marking a r) (j : J) : m.generators (r j) = 1 := by
  change FundamentalGroup.map (incl a.lower) m.pt
    (FreeGroup.lift (fun l => cls (m.b.edge l)) (r j)) = 1
  rw [m.reads]
  let p := (m.loop j).map (incl a.lower).continuous
  have hh : p.Homotopic (Path.refl m.pt.val) := by
    refine ⟨{ toFun := fun z => a.chart j (square z.2 z.1)
              continuous_toFun := ?_
              map_zero_left := m.bottom j
              map_one_left := fun u => m.sides j u 1 (.inr (.inr rfl))
              prop' := ?_ }⟩
    · refine (a.chart j).continuous.comp (TwoSphere.pack.continuous.comp ?_)
      apply continuous_pi
      intro i
      by_cases hi : i = 0
      · simp only [hi,ite_true]; exact continuous_snd
      · simp only [hi,ite_false]; exact continuous_fst
    · intro t u hu
      change a.chart j (square u t) = (m.loop j u).val
      rcases hu with h | h
      · rw [show u = 0 from h,(m.loop j).source]
        exact m.sides j 0 t (.inl rfl)
      · rw [show u = 1 from h,(m.loop j).target]
        exact m.sides j 1 t (.inr (.inl rfl))
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hh)

theorem Marking.kernel (m : Marking a r) :
    (PresentedGroup.mk (Set.range r)).ker ≤ m.generators.ker := by
  intro w hw
  have hu : w ∈ Subgroup.normalClosure (Set.range r) :=
    PresentedGroup.mk_eq_one_iff.mp (MonoidHom.mem_ker.mp hw)
  exact (Subgroup.normalClosure_le_normal (N := m.generators.ker)
    (by rintro _ ⟨j,rfl⟩; exact MonoidHom.mem_ker.mpr (m.relator j))) hu

/-- Triviality of the presented group kills every actual edge loop.
No generation theorem for the ambient fundamental group is required. -/
theorem Marking.contractible_of_trivial (m : Marking a r)
    (triv : Subsingleton (Old r)) (bij : Function.Bijective (boundary ℤ r)) :
    ContractibleSpace X := by
  apply m.contractible_of_edges _ bij
  intro l
  have hw : FreeGroup.of l ∈ (PresentedGroup.mk (Set.range r)).ker :=
    MonoidHom.mem_ker.mpr (triv.elim _ _)
  have he := MonoidHom.mem_ker.mp (m.kernel hw)
  change FundamentalGroup.map (incl a.lower) m.pt
    (FreeGroup.lift (fun l => cls (m.b.edge l)) (FreeGroup.of l)) = 1 at he
  rw [FreeGroup.lift_apply_of] at he
  exact he

theorem Marking.presentation (m : Marking a r) (gen : Function.Surjective m.generators) :
    ∃ e : Old r →* FundamentalGroup X m.pt.val, Function.Surjective e ∧
      ∀ w, e (PresentedGroup.mk _ w) = m.generators w := by
  let q := PresentedGroup.mk (Set.range r)
  have hq : q.ker ≤ m.generators.ker := m.kernel
  let e := q.liftOfSurjective (PresentedGroup.mk_surjective _) ⟨m.generators,hq⟩
  have he (w) : e (q w) = m.generators w := by simp [e]
  refine ⟨e,?_,he⟩
  intro z
  obtain ⟨w,rfl⟩ := gen z
  exact ⟨q w,he w⟩

theorem Marking.extend (m : Marking a r) (y : Y) (φ : Old r →* FundamentalGroup Y y) :
    ∃ (f : C(X,Y)) (h : f m.pt.val = y),
      (FundamentalGroup.mapOfEq f h).comp m.generators = φ.comp (PresentedGroup.mk _) := by
  let p := φ.comp (PresentedGroup.mk (Set.range r))
  obtain ⟨s,hs,hh⟩ := m.b.realize y p
  have fill (j : J) :
      (((m.loop j).map s.continuous).cast hs.symm hs.symm).Homotopic (Path.refl y) := by
    have he := DFunLike.congr_fun hh (r j)
    rw [MonoidHom.comp_apply, m.reads, cls, FundamentalGroup.mapOfEq_apply] at he
    have ho : p (r j) = 1 := by
      unfold p
      rw [MonoidHom.comp_apply,
        PresentedGroup.one_of_mem (Set.mem_range_self j), map_one]
    exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath (he.trans ho))
  let H (j : J) := (fill j).some
  let d (j : J) : C(Disk 2,Y) := ⟨fun z => H j (Vt z,U z),
    (H j).continuous.comp (continuous_Vt.prodMk continuous_U)⟩
  have side (j : J) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d j z = s ⟨a.chart j z,a.boundary j z hz⟩ := by
    change H j (Vt z,U z) = _
    rcases boundary_square z hz with h0 | h0
    · have eq : (⟨a.chart j z,a.boundary j z hz⟩ : a.lower) = m.loop j (U z) := by
        apply Subtype.ext
        exact (congrArg (a.chart j) (square_uv z).symm).trans
          (by rw [h0,m.bottom])
      rw [eq,h0]
      exact (H j).apply_zero (U z)
    · have eq : (⟨a.chart j z,a.boundary j z hz⟩ : a.lower) = m.pt :=
        Subtype.ext ((congrArg (a.chart j) (square_uv z).symm).trans
          (m.sides j (U z) (Vt z) h0))
      rw [eq]
      refine Eq.trans ?_ hs.symm
      rcases h0 with h0 | h0 | h0
      · rw [h0]
        exact ((H j).eq_fst _ (show (0 : I) ∈ ({0,1} : Set I) by simp)).trans
          ((congrArg s (m.loop j).source).trans hs)
      · rw [h0]
        exact ((H j).eq_fst _ (show (1 : I) ∈ ({0,1} : Set I) by simp)).trans
          ((congrArg s (m.loop j).target).trans hs)
      · rw [h0]
        exact (H j).apply_one (U z)
  obtain ⟨f,hf,_⟩ := Cells.glue a s d side
  let he : f m.pt.val = y := (hf m.pt).trans hs
  refine ⟨f,he,?_⟩
  change _ = p
  rw [← hh]
  apply FreeGroup.ext_hom
  intro l
  have hg : m.generators (FreeGroup.of l) = cls ((m.b.edge l).map (incl a.lower).continuous) :=
    congrArg (FundamentalGroup.map (incl a.lower) m.pt)
      (FreeGroup.lift_apply_of (f := fun l => cls (m.b.edge l)) (x := l))
  rw [MonoidHom.comp_apply,hg,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  change FundamentalGroup.mapOfEq f he
    (cls ((m.b.edge l).map (incl a.lower).continuous)) =
    FundamentalGroup.mapOfEq s hs (cls (m.b.edge l))
  rw [cls,cls,FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  exact congrArg cls (Path.ext (funext fun t => hf (m.b.edge l t)))

/-- The factorization only uses generation on the source. It does not
require the isomorphism part of the presentation theorem. -/
theorem Marking.test (m : Marking a r) (gen : Function.Surjective m.generators)
    (y : Y) (φ : Old r →* FundamentalGroup Y y) :
    ∃ (f : C(X,Y)) (h : f m.pt.val = y) (e : Old r →* FundamentalGroup X m.pt.val),
      Function.Surjective e ∧ (FundamentalGroup.mapOfEq f h).comp e = φ := by
  obtain ⟨e,hs,he⟩ := m.presentation gen
  obtain ⟨f,h,hf⟩ := m.extend y φ
  refine ⟨f,h,e,hs,MonoidHom.ext fun z => ?_⟩
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ z
  rw [MonoidHom.comp_apply,he]
  exact DFunLike.congr_fun hf w

/-- Only the existence of the standard presentation space and generation
by its edges are needed. No map to the target is supplied. -/
def Presentations : Prop :=
  ∀ (L : Type), Finite L → ∀ r : L → FreeGroup L, Function.Bijective (boundary ℚ r) →
  ∃ (P : Stage.{u}) (a : Attachment P.carrier L 2) (m : Marking a r),
    CWComplex.Finite P.carrier ∧ ConnectedSpace P.carrier ∧ Function.Surjective m.generators

end Rose

theorem balancedTests_of_rose (hr : Rose.Presentations.{u}) (B : Stage.{u}) : BalancedTests B := by
  intro y L hf r hb φ
  obtain ⟨P,a,m,hfin,hc,gen⟩ := hr L hf r hb
  obtain ⟨f,h,e,hs,he⟩ := m.test gen y φ
  exact ⟨P,hfin,hc,m.pt.val,f,h,e,hs,he⟩

end WhiteheadDirect
