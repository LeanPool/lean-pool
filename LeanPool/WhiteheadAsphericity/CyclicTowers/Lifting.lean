/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Topology

/-!
# Finite lifts in a cyclic tower

The cell count and maximal-image argument use the open cells of each CW stage.
Strict growth requires only the lifting and piecewise-image conditions.
-/

@[expose] public section

open Topology
noncomputable section
namespace CyclicTowers.Topology
universe u v

variable {A B D : Stage.{u}} {P : Type v} [TopologicalSpace P]

namespace Stage

/-- All cells of a stage, indexed by dimension and then by cell. -/
abbrev Cells (A : Stage) := Σ n, RelCWComplex.cell A.carrier n
/-- The open cell of the stage at the specified cell index. -/
def part (A : Stage) (j : A.Cells) : Set A.carrier := A.cell j.2

theorem exists_part (x : A.carrier) : ∃ j : A.Cells, x ∈ A.part j := by
  have hx : x.val ∈ ⋃ n, ⋃ j, RelCWComplex.openCell (C := A.carrier) n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact x.property
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
  exact ⟨⟨n,j⟩,hj⟩

theorem nonempty_part (j : A.Cells) : (A.part j).Nonempty := by
  have h := RelCWComplex.map_zero_mem_openCell j.1 j.2
  exact ⟨⟨_, RelCWComplex.openCell_subset_complex _ _ h⟩, h⟩

theorem part_unique {x : A.carrier} {j k : A.Cells} (hj : x ∈ A.part j)
    (hk : x ∈ A.part k) : j = k :=
  RelCWComplex.eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x.val,hj,hk⟩)

end Stage

/-- Sufficient local information to compare numbers of cells under a surjection. -/
def OnCells (A B : Stage) (f : C(A.carrier, B.carrier)) : Prop :=
  ∀ j : A.Cells, ∃ k : B.Cells, Set.MapsTo f (A.part j) (B.part k) ∧ Set.InjOn f (A.part j)

theorem OnCells.comp {f : C(A.carrier, B.carrier)} {g : C(B.carrier, D.carrier)}
    (hf : OnCells A B f) (hg : OnCells B D g) : OnCells A D (g.comp f) := by
  intro i
  obtain ⟨j, h1, h2⟩ := hf i
  obtain ⟨k, h3, h4⟩ := hg j
  exact ⟨k, h3.comp h1, h4.comp h2 h1⟩

theorem OnCells.inclusion (A : Stage) (S : CWComplex.Subcomplex A.carrier) :
    OnCells (A.sub S) A (A.embedding S) := by
  rintro ⟨n,j⟩
  refine ⟨⟨n,j.val⟩, fun _ h => h, ?_⟩
  intro x hx y hy hxy
  exact Subtype.ext (congrArg (fun z : A.carrier => z.val) hxy)

theorem RespectsCells.onCells {p : C(A.carrier, B.carrier)} (h : RespectsCells A B p) :
    OnCells A B p := by
  rintro ⟨n,i⟩
  obtain ⟨j,e,he⟩ := h n i
  refine ⟨⟨n,j⟩, ?_, ?_⟩
  · intro x hx
    rw [← he ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).property
  · intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective
      (show e ⟨x,hx⟩ = e ⟨y,hy⟩ from Subtype.ext
        ((he ⟨x,hx⟩).trans (hxy.trans (he ⟨y,hy⟩).symm))))

/-- If a map is onto and cellwise injective, failure of pointwise injectivity entails
a strict loss of cells. -/
theorem OnCells.strict {f : C(A.carrier, B.carrier)} (h : OnCells A B f)
    (hf : Function.Surjective f) [Finite A.Cells] (hn : ¬ Function.Injective f) :
    Nat.card B.Cells < Nat.card A.Cells := by
  choose c hc hi using h
  have hsur : Function.Surjective c := by
    intro j
    obtain ⟨y, hy⟩ := Stage.nonempty_part j
    obtain ⟨x, rfl⟩ := hf y
    obtain ⟨i, hx⟩ := Stage.exists_part x
    exact ⟨i, Stage.part_unique (hc _ hx) hy⟩
  by_contra! hle
  have hinj := (hsur.bijective_of_nat_card_le hle).1
  apply hn
  intro x y heq
  obtain ⟨i, hx⟩ := Stage.exists_part x
  obtain ⟨j, hy⟩ := Stage.exists_part y
  have hmem := hc _ hx
  rw [heq] at hmem
  have := hinj (Stage.part_unique hmem (hc _ hy))
  subst j
  exact hi _ hx hy heq

/-- A connected infinite cyclic covering admits no continuous section. -/
theorem CyclicCover.no_section {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {p : C(E, X)} (hp : CyclicCover p) (s : C(X, E)) (hs : ∀ x, p (s x) = x) : False := by
  obtain ⟨hc, -, hE, D, h0, -, hD, hu⟩ := hp
  let : PathConnectedSpace E := hE
  let e := Classical.arbitrary E
  have hex : (s ∘ p : E → E) = id := by
    apply hc.eq_of_comp_eq (s.continuous.comp p.continuous) continuous_id _ (s (p e))
    · exact congrArg s (hs _)
    · exact funext fun a => hs (p a)
  have he (a : E) : s (p a) = a := congr_fun hex a
  have hz : D 1 e = e := by
    calc D 1 e = s (p (D 1 e)) := (he _).symm
         _ = s (p e) := congrArg s (hD 1 e)
         _ = e := he e
  exact one_ne_zero ((hu e e rfl).unique hz (h0 e))

/-- The projection of a compact lifted image has strictly more cells in its domain
when it covers all of the previous image. -/
theorem strict_growth {p : C(A.carrier, B.carrier)} (hp : CyclicCover p)
    (hc : RespectsCells A B p) (S : CWComplex.Subcomplex A.carrier)
    [Finite (A.sub S).Cells] [CompactSpace (A.sub S).carrier]
    (hs : Function.Surjective (p.comp (A.embedding S))) :
    Nat.card B.Cells < Nat.card (A.sub S).Cells := by
  apply ((OnCells.inclusion A S).comp hc.onCells).strict hs
  intro hi
  let e := Equiv.ofBijective (p.comp (A.embedding S)) ⟨hi,hs⟩
  let q : (A.sub S).carrier ≃ₜ B.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := e) (p.comp (A.embedding S)).continuous
  exact hp.no_section ((A.embedding S).comp ⟨q.symm, q.symm.continuous⟩) q.apply_symm_apply



/-- A finite family of connected pieces covering the source. It can consist of
the open simplices of a triangulation. We do not need disjointness. -/
structure Pieces (P : Type v) [TopologicalSpace P] where
  /-- The number of pieces in the finite decomposition. -/
  size : ℕ
  /-- The subset with the specified index in the finite decomposition. -/
  part : Fin size → Set P
  cover : ∀ x : P, ∃ i, x ∈ part i
  connected : ∀ i, IsConnected (part i)

variable {s : Pieces P}

/-- Each piece is mapped into some prescribed open cell of the target stage. -/
def Piecewise (s : Pieces P) (B : Stage) (f : C(P, B.carrier)) : Prop :=
  ∀ i, ∃ j : B.Cells, f '' s.part i = B.part j

theorem Piecewise.bound {f : C(P, B.carrier)} (h : Piecewise s B f)
    (hs : Function.Surjective f) : Finite B.Cells ∧ Nat.card B.Cells ≤ s.size := by
  choose c hc using h
  have sur : Function.Surjective c := by
    intro j
    obtain ⟨y, hy⟩ := Stage.nonempty_part j
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨i,hx⟩ := s.cover x
    have hm : f x ∈ B.part (c i) := (hc i) ▸ Set.mem_image_of_mem f hx
    exact ⟨i, Stage.part_unique hm hy⟩
  exact ⟨Finite.of_surjective c sur, by simpa using Nat.card_le_card_of_surjective c sur⟩

/-- A piece still maps onto an entire open cell after lifting through a cellwise
cover. Compare the lift with the inverse of the homeomorphism of its chosen cell. -/
theorem Piecewise.lift {f : C(P, B.carrier)} (h : Piecewise s B f)
    {p : C(A.carrier, B.carrier)} (hp : CyclicCover p) (hc : RespectsCells A B p)
    {g : C(P, A.carrier)} (hg : p ∘ g = f) : Piecewise s A g := by
  intro i
  obtain ⟨k, hk⟩ := h i
  obtain ⟨x, hx⟩ := (s.connected i).nonempty
  obtain ⟨⟨n,j⟩, hj⟩ := Stage.exists_part (g x)
  obtain ⟨l,e,he⟩ := hc n j
  have hf (z : P) : p (g z) = f z := congr_fun hg z
  have hfx : f x ∈ B.part k := hk ▸ Set.mem_image_of_mem f hx
  have hl : f x ∈ B.part ⟨n,l⟩ := by
    rw [← hf, ← he ⟨g x,hj⟩]
    exact (e ⟨g x,hj⟩).property
  have heq : k = ⟨n,l⟩ := Stage.part_unique hfx hl
  subst k
  let : PreconnectedSpace (s.part i) :=
    isPreconnected_iff_preconnectedSpace.mp (s.connected i).isPreconnected
  let F : C(s.part i,B.cell l) := ⟨fun z => ⟨f z.val, show f z.val ∈ B.part ⟨n,l⟩ from hk ▸
    Set.mem_image_of_mem f z.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let G : C(s.part i,A.carrier) :=
    ⟨fun z => (e.symm (F z)).val, continuous_subtype_val.comp (e.symm.continuous.comp F.continuous)⟩
  have hG (z : s.part i) : p (G z) = f z.val :=
    (he (e.symm (F z))).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hgG : (fun z : s.part i => g z.val) = G := by
    refine hp.1.eq_of_comp_eq (g.continuous.comp continuous_subtype_val) G.continuous
      (funext fun z => (hf _).trans (hG z).symm) ⟨x,hx⟩ ?_
    have he' : e ⟨g x,hj⟩ = F ⟨x,hx⟩ := Subtype.ext ((he _).trans (hf _))
    exact congrArg Subtype.val (e.eq_symm_apply.mpr he')
  refine ⟨⟨n,j⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [show g z = G ⟨z,hz⟩ from congr_fun hgG ⟨z,hz⟩]
    exact (e.symm (F ⟨z,hz⟩)).property
  · intro y hy
    have hm : (e ⟨y,hy⟩).val ∈ f '' s.part i := by
      rw [hk]
      exact (e ⟨y,hy⟩).property
    obtain ⟨z,hz,hzy⟩ := hm
    have he' : F ⟨z,hz⟩ = e ⟨y,hy⟩ := Subtype.ext hzy
    exact ⟨z,hz,(congr_fun hgG ⟨z,hz⟩).trans
      (congrArg Subtype.val (e.symm_apply_eq.mpr he'))⟩

/-- Compactness makes the image of the lifted map a closed union of cells,
hence a subcomplex. The factor onto the image has the same piecewise property. -/
theorem Piecewise.image [CompactSpace P] {g : C(P, A.carrier)} (h : Piecewise s A g) :
    ∃ (S : CWComplex.Subcomplex A.carrier) (r : C(P,(A.sub S).carrier)),
      Function.Surjective r ∧ Piecewise s (A.sub S) r ∧ (A.embedding S).comp r = g := by
  let R := Set.range (fun z => (g z).val)
  let J := fun n => {j : RelCWComplex.cell A.carrier n |
    RelCWComplex.openCell n j ⊆ R}
  have inside {i} {j : A.Cells} (hj : g '' s.part i = A.part j) : j.2 ∈ J j.1 := by
    intro y hy
    let a : A.carrier := ⟨y, RelCWComplex.openCell_subset_complex _ _ hy⟩
    have ha : a ∈ g '' s.part i := by rw [hj]; exact hy
    obtain ⟨z,hz,hzy⟩ := ha
    exact ⟨z, congrArg Subtype.val hzy⟩
  let S : CWComplex.Subcomplex A.carrier :=
    { carrier := R
      I := J
      closed' := (isCompact_range (continuous_subtype_val.comp g.continuous)).isClosed
      union' := by
        rw [Set.empty_union]
        refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.iUnion_subset fun j =>
          j.property) ?_
        rintro _ ⟨z,rfl⟩
        obtain ⟨i, hz⟩ := s.cover z
        obtain ⟨j,hj⟩ := h i
        have hm : g z ∈ A.part j := hj ▸ Set.mem_image_of_mem g hz
        exact Set.mem_iUnion.mpr ⟨j.1, Set.mem_iUnion.mpr ⟨⟨j.2,inside hj⟩,hm⟩⟩ }
  let r : C(P,(A.sub S).carrier) :=
    ⟨fun z => ⟨(g z).val, show (g z).val ∈ R from ⟨z,rfl⟩⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  refine ⟨S, r, ?_, ?_, rfl⟩
  · rintro ⟨y, ⟨z,hz⟩⟩
    exact ⟨z, Subtype.ext hz⟩
  intro i
  obtain ⟨j,hj⟩ := h i
  refine ⟨⟨j.1,⟨j.2,inside hj⟩⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (show g z ∈ A.part j from hj ▸ Set.mem_image_of_mem g hz)
  · intro y hy
    have hm : A.embedding S y ∈ g '' s.part i := by rw [hj]; exact hy
    obtain ⟨z,hz,hzy⟩ := hm
    exact ⟨z,hz,Subtype.ext (congrArg (fun w : A.carrier => w.val) hzy)⟩



/-- Terminal image means that the map admits no further lift through any
infinite cyclic cover equipped with the lifted CW structure. -/
def Terminal (A : Stage.{u}) (g : C(P, A.carrier)) : Prop :=
  ∀ (D : Stage.{u}) (p : C(D.carrier,A.carrier)), CyclicCover p → RespectsCells D A p →
    ∀ z : C(P,D.carrier), p ∘ z ≠ g

/-- A piecewise map factors through a terminal stage of a cyclic tower.
The number of source pieces bounds the number of open cells in each image,
so one can choose a stage with a maximal cell count. -/
theorem finite_terminal [CompactSpace P] [ConnectedSpace P] {f : C(P, B.carrier)}
    (h : Piecewise s B f) (hf : Function.Surjective f) :
    ∃ (A : Stage.{u}) (g : C(P,A.carrier)) (q : C(A.carrier,B.carrier)),
      Tower A B q ∧ Function.Surjective g ∧ Piecewise s A g ∧ q.comp g = f ∧
        CWComplex.Finite A.carrier ∧ ConnectedSpace A.carrier ∧
        Nat.card A.Cells ≤ s.size ∧ Terminal A g := by
  classical
  let possible := fun k : ℕ =>
    ∃ (A : Stage.{u}) (g : C(P,A.carrier)) (q : C(A.carrier,B.carrier)),
      Tower A B q ∧ Function.Surjective g ∧ Piecewise s A g ∧ q.comp g = f ∧ Nat.card A.Cells = k
  have h0 : possible (Nat.card B.Cells) :=
    ⟨B, f, ContinuousMap.id _, Tower.id _, hf, h, rfl, rfl⟩
  let k := Nat.findGreatest possible s.size
  have hk : possible k := Nat.findGreatest_spec (h.bound hf).2 h0
  obtain ⟨A,g,q,hq,hg,hc,hfac,ha⟩ := hk
  obtain ⟨hfin,hb⟩ := hc.bound hg
  refine ⟨A,g,q,hq,hg,hc,hfac,CWComplex.finite_of_finite_cells hfin,
    hg.connectedSpace g.continuous,hb,?_⟩
  intro D p hp hcell z hz
  obtain ⟨S,r,hr,hpc,he⟩ := (hc.lift hp hcell hz).image
  let t := p.comp (D.embedding S)
  have ht : t.comp r = g := by
    change p.comp ((D.embedding S).comp r) = _
    rw [he]
    exact ContinuousMap.ext (congr_fun hz)
  have hsur : Function.Surjective t := by
    intro x
    obtain ⟨y,rfl⟩ := hg x
    exact ⟨r y,DFunLike.congr_fun ht y⟩
  let : Finite (D.sub S).Cells := (hpc.bound hr).1
  let : CompactSpace (D.sub S).carrier := hr.compactSpace r.continuous
  have hgrow := strict_growth hp hcell S hsur
  rw [ha] at hgrow
  have tower : Tower (D.sub S) B (q.comp t) :=
    ((Tower.sub D S).comp (Tower.cover D A p hp hcell)).comp hq
  have hnew : possible (Nat.card (D.sub S).Cells) := by
    refine ⟨D.sub S,r,q.comp t,tower,hr,hpc,?_,rfl⟩
    change q.comp (t.comp r) = f
    rw [ht, hfac]
  exact Nat.findGreatest_is_greatest hgrow (hpc.bound hr).2 hnew


/-- For an arbitrary group a nonzero character gives an epimorphism by replacing
its image by an isomorphic copy of the infinite cyclic group. -/
theorem character_trivial {G : Type*} [Group G] (h : ¬ MapsOntoZ G)
    (χ : G →* Multiplicative ℤ) (g : G) : χ g = 1 := by
  by_contra hg
  have : Nontrivial χ.range := ⟨χ.rangeRestrict g, 1,
    fun he => hg (congrArg (fun z : χ.range => z.val) he)⟩
  obtain ⟨e⟩ := LinearOrderedCommGroup.isCyclic_iff_nonempty_equiv_int.mp
    (inferInstance : IsCyclic χ.range)
  exact h ⟨e.toMulEquiv.toMonoidHom.comp χ.rangeRestrict,
    e.surjective.comp χ.rangeRestrict_surjective⟩

/-- The outstanding existence input from covering-space theory. The specified
epimorphism is realized by a cyclic CW cover, based over the given point. -/
def RealizesCyclicCovers (A : Stage.{u}) : Prop :=
  ∀ (x : A.carrier) (χ : FundamentalGroup A.carrier x →* Multiplicative ℤ),
    Function.Surjective χ →
    ∃ (D : Stage.{u}) (p : C(D.carrier,A.carrier)), CyclicCover p ∧ RespectsCells D A p ∧
      ∃ (e : D.carrier) (he : p e = x), χ.ker = (FundamentalGroup.mapOfEq p he).range

/-- A terminal image admits no infinite cyclic quotient of its fundamental group.
The lifting criterion is mathlib's, applied after killing the composite character. -/
theorem Terminal.no_cyclic_quotient [PathConnectedSpace P] [LocallyPathConnectedSpace P]
    {g : C(P, A.carrier)} (ht : Terminal A g) (hc : RealizesCyclicCovers A)
    (a : P) (h : ¬ MapsOntoZ (FundamentalGroup P a)) :
    ¬ MapsOntoZ (FundamentalGroup A.carrier (g a)) := by
  rintro ⟨χ,hχ⟩
  obtain ⟨D,p,hp,hcell,e,he,hker⟩ := hc (g a) χ hχ
  have hr : (FundamentalGroup.map g a).range ≤ (FundamentalGroup.mapOfEq p he).range := by
    rw [← hker]
    rintro _ ⟨w,rfl⟩
    exact character_trivial h (χ.comp (FundamentalGroup.map g a)) w
  obtain ⟨z,⟨-,hz⟩,-⟩ := hp.1.existsUnique_continuousMap_lifts_of_range_le (f := g) he hr
  exact ht D p hp hcell z hz

/-- The terminal conclusion, retaining the actual map from the top to the bottom. -/
theorem lemma_2_3 [CompactSpace P] [PathConnectedSpace P] [LocallyPathConnectedSpace P]
    {f : C(P, B.carrier)} (h : Piecewise s B f) (hf : Function.Surjective f)
    (a : P) (hs : ¬ MapsOntoZ (FundamentalGroup P a))
    (hcover : ∀ (A : Stage.{u}) (q : C(A.carrier, B.carrier)), Tower A B q →
      CWComplex.Finite A.carrier → ConnectedSpace A.carrier → RealizesCyclicCovers A) :
    ∃ (A : Stage.{u}) (g : C(P,A.carrier)) (q : C(A.carrier,B.carrier)),
      Tower A B q ∧ Function.Surjective g ∧ Piecewise s A g ∧ q.comp g = f ∧
        CWComplex.Finite A.carrier ∧ ConnectedSpace A.carrier ∧ Nat.card A.Cells ≤ s.size ∧
        ¬ MapsOntoZ (FundamentalGroup A.carrier (g a)) := by
  obtain ⟨A,g,q,hq,hg,hc,he,hfin,hconn,hb,ht⟩ := finite_terminal h hf
  exact ⟨A,g,q,hq,hg,hc,he,hfin,hconn,hb,
    ht.no_cyclic_quotient (hcover A q hq hfin hconn) a hs⟩


/-- The outstanding numerical step from cellular homology. It is not a
consequence of the covering-space argument itself. -/
def EulerBound (A : Stage) : Prop :=
  ∀ x : A.carrier, ¬ MapsOntoZ (FundamentalGroup A.carrier x) →
    Nat.card (RelCWComplex.cell A.carrier 1) <
      Nat.card (RelCWComplex.cell A.carrier 0) + Nat.card (RelCWComplex.cell A.carrier 2)

/-- The only inputs needed at finite connected stages after the approximation. -/
structure TowerInputs (B : Stage.{u}) : Prop where
  covers : ∀ (A : Stage.{u}) (q : C(A.carrier,B.carrier)), Tower A B q →
      CWComplex.Finite A.carrier → ConnectedSpace A.carrier → RealizesCyclicCovers A
  euler : ∀ (A : Stage.{u}) (q : C(A.carrier,B.carrier)), Tower A B q →
      CWComplex.Finite A.carrier → ConnectedSpace A.carrier → EulerBound A

/-- Apply the stopping argument to a map that need not be onto its original target.
First take its image, and keep the inclusion in the resulting tower. -/
theorem Piecewise.factors [CompactSpace P] [PathConnectedSpace P] [LocallyPathConnectedSpace P]
    {f : C(P, B.carrier)} (h : Piecewise s B f) (a : P)
    (hs : ¬ MapsOntoZ (FundamentalGroup P a)) (ht : TowerInputs B) : Factors B f := by
  obtain ⟨S, r, hr, hc, he⟩ := h.image
  have tower := Tower.sub B S
  obtain ⟨A,g,q,hq,-,-,heq,hfin,hconn,-,hz⟩ :=
    lemma_2_3 hc hr a hs (fun D t hD => ht.covers D _ (hD.comp tower))
  have tower' := hq.comp tower
  refine ⟨A,g,_,tower',⟨hfin,hconn,ht.euler A _ tower' hfin hconn _ hz⟩,?_⟩
  change f.Homotopic ((B.embedding S).comp (q.comp g))
  rw [heq,he]

/-- Initial approximation on a finite source model. In particular this assumes
neither existence of any tower nor information on the Euler characteristic of an image. -/
def PiecewiseModel (B : Stage.{u}) (f : C(P, B.carrier)) : Prop :=
  ∃ (Q : Type v) (_ : TopologicalSpace Q) (_ : CompactSpace Q)
    (_ : PathConnectedSpace Q) (_ : LocallyPathConnectedSpace Q) (a : Q),
    ¬ MapsOntoZ (FundamentalGroup Q a) ∧
    ∃ (s : Pieces Q) (u : C(P,Q)) (g : C(Q,B.carrier)), Piecewise s B g ∧ f.Homotopic (g.comp u)

theorem PiecewiseModel.factors {f : C(P, B.carrier)} (hf : PiecewiseModel B f)
    (ht : TowerInputs B) : Factors B f := by
  obtain ⟨Q,t,hc,hp,hl,a,hz,s,u,g,hg,he⟩ := hf
  obtain ⟨A,r,q,hq,hpos,hqr⟩ := hg.factors a hz ht
  exact ⟨A,r.comp u,q,hq,hpos,he.trans (hqr.comp (.refl u))⟩

/-- Approximation by piecewise maps for spheres and finite connected test complexes. -/
structure Approximations (B : Stage.{u}) : Prop where
  spheres : ∀ (n : ℕ) (f : C(CubeSphere (Fin (n+2)),B.carrier)), PiecewiseModel B f
  tests : ∀ (A : Stage.{u}) (_ : CWComplex.Finite A.carrier) (_ : ConnectedSpace A.carrier)
    (a : A.carrier), ¬ MapsOntoZ (FundamentalGroup A.carrier a) →
    ∀ f : C(A.carrier,B.carrier), PiecewiseModel B f

theorem geometricInputs_of_approximation (ht : TowerInputs B) (ha : Approximations B)
    (hp : PositiveTowerCriterion B) (hr : FiniteRealizations B) : GeometricInputs B where
  positive := hp
  spheres n f := (ha.spheres n f).factors ht
  finiteTests A hA hconn a hz f := (ha.tests A hA hconn a hz f).factors ht
  presentations := hr

end CyclicTowers.Topology
