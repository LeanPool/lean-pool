/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.ConseqRose

/-!
# Killing the disk obstructions of a balanced presentation

Each characteristic square has the attaching loop on its bottom side.
The graph is first contracted in the total space. The resulting face
maps determine a correction on the graph with values in its loop space.
The final homotopy moves the bottom side through that correction.
-/

@[expose] public section

open Set Metric Topology CyclicTowers.Topology CyclicTowers.Presentation
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
noncomputable section
namespace WhiteheadDirect.Rose
open TwoSphere
variable {X J L : Type*} [TopologicalSpace X]

/-- Pack the two square coordinates into a point of the chosen disk model. -/
def square (u v : I) : Disk 2 := pack (fun i => if i = 0 then u else v)
/-- The first square coordinate of a disk point. -/
def U (z : Disk 2) := unpack z 0
/-- The second square coordinate of a disk point. -/
def Vt (z : Disk 2) := unpack z 1
theorem continuous_U : Continuous U := (continuous_apply _).comp unpack.continuous
theorem continuous_Vt : Continuous Vt := (continuous_apply _).comp unpack.continuous

theorem square_uv (z : Disk 2) : square (U z) (Vt z) = z := by
  refine (congrArg pack ?_).trans (pack_unpack z)
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem boundary_square (z : Disk 2) (hz : ‖z.val‖ = 1) :
    Vt z = 0 ∨ U z = 0 ∨ U z = 1 ∨ Vt z = 1 := by
  have h : z.val ∈ sphere 0 1 := by rw [mem_sphere, dist_zero_right]; exact hz
  obtain ⟨i,hi⟩ := unpack_rim h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact hi.elim (fun a => .inr (.inl a)) (fun a => .inr (.inr (.inl a)))
  · exact hi.elim Or.inl (fun a => .inr (.inr (.inr a)))

/-- The extra constant sides can be arranged by a change of the
attaching parametrization. The word is read in the group of the graph. -/
structure Marking (a : Attachment X J 2) (r : J → FreeGroup L) where
  /-- The common base point of the marked loops in the lower space. -/
  pt : a.lower
  /-- The bouquet of generator loops. -/
  b : Bouquet L pt
  /-- The boundary loop associated with each attached cell. -/
  loop : J → Path pt pt
  reads : ∀ j, FreeGroup.lift (fun l => cls (b.edge l)) (r j) = cls (loop j)
  bottom : ∀ j u, a.chart j (square u 0) = (loop j u).val
  sides : ∀ j u v, u = 0 ∨ u = 1 ∨ v = 1 → a.chart j (square u v) = pt.val

variable {a : Attachment X J 2} {r : J → FreeGroup L}

/-- Send a parameter to the path traced by its image during the homotopy. -/
def track {Z : Type*} [TopologicalSpace Z] {f g : C(Z, X)}
    (H : f.Homotopy g) : C(Z,C(I,X)) := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry

/-- Evaluate the family of paths at a fixed time. -/
def atTime (g : C(X, C(I, X))) (t : I) : C(X, X) :=
  ⟨fun z => g z t, g.continuous.eval continuous_const⟩

theorem atTime_hom (g : C(X, C(I, X))) : (atTime g 0).Homotopic (atTime g 1) :=
  ⟨{ toFun := g.uncurry.comp ContinuousMap.prodSwap
     continuous_toFun := (g.uncurry.comp ContinuousMap.prodSwap).continuous
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

theorem by_charts (a : Attachment X J 2) {f g : C(X, X)} (hl : ∀ w : a.lower, f w = g w)
    (hd : ∀ j z, f (a.chart j z) = g (a.chart j z)) : f = g := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨p,rfl⟩ := a.quotient.surjective z
  rcases p with w | ⟨j,z⟩
  · exact hl w
  · exact hd j z

theorem Marking.flatten_edges (m : Marking a r)
    (h1 : ∀ l, cls ((m.b.edge l).map (incl a.lower).continuous) = 1) :
    ∃ g : C(X,X), (ContinuousMap.id X).Homotopic g ∧ ∀ z : a.lower, g z.val = m.pt.val := by
  obtain ⟨H⟩ := m.b.contract_edges (incl a.lower) h1
  let wall (j : J) : C(I × CyclicTowers.DiskHEP.Boundary 2,X) :=
    ⟨fun p => H (p.1, Cells.attach a j p.2), H.continuous.comp
      (continuous_fst.prodMk ((Cells.attach a j).continuous.comp continuous_snd))⟩
  have hz (j : J) : ∀ b, wall j (0,b) = a.chart j (CyclicTowers.DiskHEP.boundaryInclusion 2 b) :=
    fun b => H.apply_zero (Cells.attach a j b)
  let ext (j : J) := CyclicTowers.DiskHEP.extend (a.chart j) (wall j) (hz j)
  let d (j : J) := ((ext j).comp ContinuousMap.prodSwap).curry
  have side (j : J) (z : Disk 2) (h : ‖z.val‖ = 1) :
      d j z = track H ⟨a.chart j z,a.boundary j z h⟩ :=
    ContinuousMap.ext fun t => CyclicTowers.DiskHEP.extend_side (a.chart j) (wall j) (hz j) t
      ⟨z.val,by rw [mem_sphere, dist_zero_right]; exact h⟩
  obtain ⟨K,hl,hd⟩ := Cells.glue a (track H) d side
  have start : atTime K 0 = ContinuousMap.id X := by
    apply by_charts a
    · exact fun z => (DFunLike.congr_fun (hl z) 0).trans (H.apply_zero z)
    · exact fun j z => (DFunLike.congr_fun (hd j z) 0).trans
        (CyclicTowers.DiskHEP.extend_zero (a.chart j) (wall j) (hz j) z)
  exact ⟨atTime K 1, start ▸ atTime_hom K,
    fun z => (DFunLike.congr_fun (hl z) 1).trans (H.apply_one z)⟩

theorem flat_rim (m : Marking a r) {g : C(X, X)} (hg : ∀ z : a.lower, g z.val = m.pt.val)
    (j : J) (u v : I) (h : v = 0 ∨ u = 0 ∨ u = 1 ∨ v = 1) :
    g (a.chart j (square u v)) = m.pt.val := by
  rcases h with rfl | h
  · rw [m.bottom]
    exact hg _
  · rw [m.sides j u v h]
    exact hg _

/-- Trace the characteristic disk after the lower space has been collapsed to the base point. -/
def diskPath (m : Marking a r) {g : C(X, X)} (hg : ∀ z : a.lower, g z.val = m.pt.val)
    (j : J) : Path (zeroLoop m.pt.val) (zeroLoop m.pt.val) := by
  let c : C(I × (Axis → I), X) :=
    ⟨fun p => g (a.chart j (square p.1 (p.2 axis))), by
      refine g.continuous.comp ((a.chart j).continuous.comp (pack.continuous.comp ?_))
      apply continuous_pi
      intro i
      by_cases hi : i = 0
      · simp only [hi,ite_true]; exact continuous_fst
      · simp only [hi,ite_false]; exact (continuous_apply axis).comp continuous_snd⟩
  have mem (u : I) : c.curry u ∈ GenLoop Axis X m.pt.val := by
    rintro z ⟨i,hi⟩
    rw [axis_unique i] at hi
    apply flat_rim m hg j u (z axis)
    exact hi.elim Or.inl (fun h => .inr (.inr (.inr h)))
  refine ⟨⟨fun u => ⟨c.curry u,mem u⟩, c.curry.continuous.subtype_mk _⟩, ?_, ?_⟩
  · exact GenLoop.ext _ _ fun z => flat_rim m hg j 0 (z axis) (.inr (.inl rfl))
  · exact GenLoop.ext _ _ fun z => flat_rim m hg j 1 (z axis) (.inr (.inr (.inl rfl)))

theorem correction (m : Marking a r) (bij : Function.Bijective (boundary ℤ r))
    {g : C(X, X)} (hg : ∀ z : a.lower, g z.val = m.pt.val) :
    ∃ (s : C(a.lower, Loops m.pt.val)) (hs : s m.pt = zeroLoop m.pt.val), ∀ j,
      (diskPath m hg j).Homotopic (((m.loop j).map s.continuous).cast hs.symm hs.symm) := by
  let x := m.pt.val
  let : CommGroup (FundamentalGroup (Loops x) (zeroLoop x)) :=
    { (inferInstance : Group (FundamentalGroup (Loops x) (zeroLoop x))) with
      mul_comm := loops_comm x }
  obtain ⟨φ,hφ⟩ := solve bij (fun j => cls (diskPath m hg j))
  obtain ⟨s,hs,hh⟩ := m.b.realize (zeroLoop x) φ
  refine ⟨s,hs,fun j => Path.Homotopic.Quotient.eq.mp ?_⟩
  have he := DFunLike.congr_fun hh (r j)
  rw [MonoidHom.comp_apply,m.reads,cls,FundamentalGroup.mapOfEq_apply,hφ] at he
  exact congrArg FundamentalGroup.toPath he.symm

/-- Evaluate a cubical loop at the constant coordinate determined by the given time. -/
def evalLoop {x : X} (p : Loops x) (t : I) := p (fun _ => t)

theorem eval_zero {x : X} (p : Loops x) : evalLoop p 0 = x :=
  GenLoop.boundary p _ ⟨axis,.inl rfl⟩

theorem eval_one {x : X} (p : Loops x) : evalLoop p 1 = x :=
  GenLoop.boundary p _ ⟨axis,.inr rfl⟩

theorem eval_continuous {Z : Type*} [TopologicalSpace Z] {x : X}
    {f : Z → Loops x} {g : Z → I} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => evalLoop (f z) (g z)) :=
  hf.eval (continuous_pi fun _ => hg)

theorem Marking.flatten (m : Marking a r) (h1 : Subsingleton (FundamentalGroup X m.pt.val)) :
    ∃ g : C(X,X), (ContinuousMap.id X).Homotopic g ∧ ∀ z : a.lower, g z.val = m.pt.val :=
  m.flatten_edges fun _ => h1.elim _ _

theorem Marking.contractible_of_edges (m : Marking a r)
    (h1 : ∀ l, cls ((m.b.edge l).map (incl a.lower).continuous) = 1)
    (bij : Function.Bijective (boundary ℤ r)) : ContractibleSpace X := by
  obtain ⟨g,hg,hflat⟩ := m.flatten_edges h1
  obtain ⟨s,hs,h⟩ := correction m bij hflat
  let x := m.pt.val
  let H (j : J) := (h j).some
  let d (j : J) : C(Disk 2,C(I,X)) :=
    (⟨fun p : Disk 2 × I => evalLoop (H j (p.2,U p.1)) (Vt p.1),
      eval_continuous ((H j).continuous.comp
        (continuous_snd.prodMk (continuous_U.comp continuous_fst)))
        (continuous_Vt.comp continuous_fst)⟩ : C(Disk 2 × I,X)).curry
  let l := ContinuousMap.const a.lower (ContinuousMap.const I x)
  have side (j : J) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d j z = l ⟨a.chart j z,a.boundary j z hz⟩ := by
    apply ContinuousMap.ext
    intro t
    change evalLoop (H j (t,U z)) (Vt z) = x
    rcases boundary_square z hz with h0 | h0 | h1 | h1
    · rw [h0, eval_zero]
    · rw [h0, (H j).eq_fst t (show (0 : I) ∈ ({0,1} : Set I) by simp)]
      exact flat_rim m hflat j 0 (Vt z) (.inr (.inl rfl))
    · rw [h1, (H j).eq_fst t (show (1 : I) ∈ ({0,1} : Set I) by simp)]
      exact flat_rim m hflat j 1 (Vt z) (.inr (.inr (.inl rfl)))
    · rw [h1, eval_one]
  obtain ⟨K,kl,kd⟩ := Cells.glue a l d side
  have start : atTime K 0 = g := by
    apply by_charts a
    · exact fun z => (DFunLike.congr_fun (kl z) 0).trans (hflat z).symm
    intro j z
    refine (DFunLike.congr_fun (kd j z) 0).trans ?_
    change evalLoop (H j (0,U z)) (Vt z) = _
    rw [(H j).apply_zero]
    exact congrArg (fun w => g (a.chart j w)) (square_uv z)
  let l' : C(a.lower,C(I,X)) :=
    (⟨fun p : a.lower × I => evalLoop (s p.1) p.2,
      eval_continuous (s.continuous.comp continuous_fst) continuous_snd⟩ :
      C(a.lower × I,X)).curry
  let d' (j : J) : C(Disk 2,C(I,X)) :=
    (⟨fun p : Disk 2 × I => evalLoop (s (m.loop j (U p.1))) (max p.2 (Vt p.1)),
      eval_continuous (s.continuous.comp ((m.loop j).continuous.comp
        (continuous_U.comp continuous_fst))) (continuous_snd.max
        (continuous_Vt.comp continuous_fst))⟩ : C(Disk 2 × I,X)).curry
  have side' (j : J) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d' j z = l' ⟨a.chart j z,a.boundary j z hz⟩ := by
    apply ContinuousMap.ext
    intro t
    change evalLoop (s (m.loop j (U z))) (max t (Vt z)) =
      evalLoop (s ⟨a.chart j z,a.boundary j z hz⟩) t
    rcases boundary_square z hz with h0 | h0
    · have eq : (⟨a.chart j z,a.boundary j z hz⟩ : a.lower) = m.loop j (U z) := by
        apply Subtype.ext
        exact (congrArg (a.chart j) (square_uv z).symm).trans
          (by rw [h0, m.bottom])
      rw [eq,h0,max_eq_left (show (0 : I) ≤ t from bot_le)]
    · have eq : (⟨a.chart j z,a.boundary j z hz⟩ : a.lower) = m.pt :=
        Subtype.ext ((congrArg (a.chart j) (square_uv z).symm).trans
          (m.sides j (U z) (Vt z) h0))
      rw [eq,hs]
      rcases h0 with h0 | h0 | h0
      · rw [h0, (m.loop j).source, hs]; rfl
      · rw [h0, (m.loop j).target, hs]; rfl
      · rw [h0, max_eq_right (show t ≤ (1 : I) from le_top), eval_one]; rfl
  obtain ⟨T,tl,td⟩ := Cells.glue a l' d' side'
  have middle : atTime K 1 = atTime T 0 := by
    apply by_charts a
    · intro z
      exact (DFunLike.congr_fun (kl z) 1).trans
        ((DFunLike.congr_fun (tl z) 0).trans (eval_zero (s z))).symm
    intro j z
    refine (DFunLike.congr_fun (kd j z) 1).trans
      (Eq.trans ?_ (DFunLike.congr_fun (td j z) 0).symm)
    change evalLoop (H j (1,U z)) (Vt z) =
      evalLoop (s (m.loop j (U z))) (max 0 (Vt z))
    rw [(H j).apply_one, max_eq_right (show (0 : I) ≤ Vt z from bot_le)]
    rfl
  have finish : atTime T 1 = ContinuousMap.const _ x := by
    apply by_charts a
    · exact fun z => (DFunLike.congr_fun (tl z) 1).trans (eval_one (s z))
    intro j z
    refine (DFunLike.congr_fun (td j z) 1).trans ?_
    change evalLoop (s (m.loop j (U z))) (max 1 (Vt z)) = x
    rw [max_eq_left (show Vt z ≤ (1 : I) from le_top), eval_one]
  have hk := atTime_hom K
  have ht := atTime_hom T
  rw [start,middle] at hk
  rw [finish] at ht
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨x,hg.trans (hk.trans ht)⟩

theorem Marking.contractible (m : Marking a r)
    (h1 : Subsingleton (FundamentalGroup X m.pt.val))
    (bij : Function.Bijective (boundary ℤ r)) : ContractibleSpace X :=
  m.contractible_of_edges (fun _ => h1.elim _ _) bij

end WhiteheadDirect.Rose
