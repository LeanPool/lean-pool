/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2SuSystem
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StLimUnion
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StLimSupport

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:279-289
- step: At a nonzero limit i < δ, take componentwise unions.
- excerpt: At a nonzero limit $ i < \delta $, take componentwise unions and put $ f_{i} =
  \bigcup_{j<i} f_{j} $. ... Union pieces are still independent by finite character. Every point in
  a union vertex occurs at some stage and has a finite support in that stage’s selected pieces, so
  the union pieces span. These are thus systems of the required shape, and inclusions continue to
  preserve relative independence.

The componentwise unions of a chain of stages form a cube (subsystems of both sides with selected
pieces H_s ∩ P(U_s)) whose vertex ranges and piece images are the unions, with growing pieces of
the common size ρ (aec.tex 5272–5274; sizes from the proper-stage checks 5276–5282 as hypotheses).
REPAIR OF STUB DECOMPOSITION: piece of `infra_14_3_st_limit`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem intersectStageRanges {I α : Type u} (H : Set α) (ranges pieces : I → Set α)
    (hpieces : ∀ i, pieces i = H ∩ ranges i) : H ∩ (⋃ i, ranges i) = ⋃ i, pieces i := by
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hr
    exact Set.mem_iUnion.2 ⟨i, hpieces i ▸ ⟨hx, hi⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have h := hpieces i ▸ hi
    exact ⟨h.1, Set.mem_iUnion.2 ⟨i, h.2⟩⟩

theorem infra_14_3_st_lim_cube (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {γ : Cardinal.{u}} (hls0 : ls K ≤ D.lam0)
    (hγΔ : D.diagramBound ≤ γ) {κ : Cardinal.{u}}
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ)
    (h : PrescribedBoundaryIso K X Y)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (I : Type u) [LinearOrder I] [Nonempty I] (S : I → LiftStage D PX PY h HX HY A κ)
    (hmono : ∀ i j, i ≤ j → (S i).Le (S j))
    (ρ : Cardinal.{u}) (hργ : γ ≤ ρ) (hρκ : ρ < κ)
    (hgrow : ∀ s (hs : s ∈ L), A.kappa s = κ →
      #↥(⋃ i, (S i).imgX s hs) = ρ ∧ #↥(⋃ i, (S i).imgY s hs) = ρ)
    (hvert : ∀ t, #↥(⋃ i, Set.range ((S i).intoX.onVertex t)) < κ ∧
      #↥(⋃ i, Set.range ((S i).intoY.onVertex t)) < κ) :
    ∃ C : LiftCube D PX PY h HX HY A κ,
      (∀ t, Set.range (C.intoX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t)) ∧
      (∀ t, Set.range (C.intoY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t)) ∧
      C.rho = ρ ∧
      ∀ s (hs : s ∈ L), C.imgX s hs = (⋃ i, (S i).imgX s hs) ∧
        C.imgY s hs = ⋃ i, (S i).imgY s hs := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty I›
  have h0 : ∅ ∈ L := hL.empty_mem
  have hUX : ∀ t, ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier (X.vertex t).carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range ((S i).intoX.onVertex t) := fun t =>
    infra_14_3_st_lim_union K (X.vertex t) (X.inK t) I (fun i => (S i).UX.vertex t)
      (fun i => (S i).intoX.onVertex t) (fun i => (S i).intoX.onVertex_strong t)
      (fun i j hij => (hmono i j hij).1 t)
  choose UX gX hUXm hgX hrgX using hUX
  have hleX : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UX s).carrier),
      X.le hst (gX s y) ∈ Set.range (gX t) := by
    intro s t hst y
    have hy : gX s y ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by
      rw [← hrgX s]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hy
    rw [hrgX t, ← hw]
    have hc := DFunLike.congr_fun ((S i).intoX.comm hst) w
    simp only [Language.Embedding.comp_apply] at hc
    exact Set.mem_iUnion.2 ⟨i, _, hc⟩
  have hcopyX : ∀ t a, PX.copy t a ∈ Set.range (gX t) := by
    intro t a
    rw [hrgX t]
    exact Set.mem_iUnion.2 ⟨i0, (S i0).PUX.copy t a, DFunLike.congr_fun ((S i0).ptX t) a⟩
  have hsuppX : ∀ t (y : (UX t).carrier), gX t y ∈ X.inP t →
      InClosure (X.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ z ∈ Set.range (gX s) ∧
          X.le hst z = w} (gX t y) := by
    intro t y hy
    have hmem : gX t y ∈ ⋃ i, Set.range ((S i).intoX.onVertex t) := by
      rw [← hrgX t]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hmem
    rw [← hw] at hy ⊢
    refine InClosure.mono ?_ (infra_14_3_st_lim_support hD (S i).PUX HX (S i).intoX t w hy)
    rintro _ ⟨s, hs, hst, z', hz', ⟨v, rfl⟩, rfl⟩
    refine ⟨s, hs, hst, _, hz', ?_, rfl⟩
    rw [hrgX s]
    exact Set.mem_iUnion.2 ⟨i, v, rfl⟩
  have hpγX : γ ≤ #((S i0).UX.piece ∅ h0) := by
    by_cases hk : A.kappa ∅ < κ
    · have e : #((S i0).UX.piece ∅ h0) = #(HX ∅ h0) := by
        rw [← (S i0).retainPieceX ∅ h0 hk]; exact (mk_image_eq ((S i0).intoX.onVertex
          ∅).injective).symm
      rw [e, (hcard ∅ h0).1]; exact A.lower ∅ h0
    · rw [(S i0).growX ∅ h0 (le_antisymm (hmax ∅ h0) (not_lt.mp hk))]; exact (S i0).rho_ge
  have hbigX : D.diagramBound ≤ Model.card (UX ∅) := by
    refine hγΔ.trans (hpγX.trans ((mk_set_le _).trans ?_))
    change #((S i0).UX.vertex ∅).carrier ≤ #(UX ∅).carrier
    rw [← mk_range_eq _ ((S i0).intoX.onVertex ∅).injective, ← mk_range_eq _ (gX ∅).injective]
    refine mk_le_mk_of_subset ?_
    rw [hrgX ∅]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoX.onVertex ∅)) i0
  obtain ⟨CX, PCX, intoCX, hptX, hrangeX, hpieceX, -⟩ :=
    infra_14_2_su_system K D hD hls0 X PX HX hbasX UX gX hUXm hgX hbigX hleX hcopyX hsuppX
  have himgX : ∀ s (hs : s ∈ L), intoCX.onVertex s '' CX.piece s hs = ⋃ i, (S i).imgX s hs := by
    intro s hs
    rw [hpieceX s hs, hrgX s]
    exact intersectStageRanges (HX s hs) _ _ (fun i => (S i).pieceX s hs)
  have hrX : ∀ t, Set.range (intoCX.onVertex t) = ⋃ i, Set.range ((S i).intoX.onVertex t) :=
    fun t => (hrangeX t).trans (hrgX t)
  have hUY : ∀ t, ∃ (U : Model K.τ) (g : Language.Embedding K.τ U.carrier (Y.vertex t).carrier),
      K.Mem U ∧ K.Strong g ∧ Set.range g = ⋃ i, Set.range ((S i).intoY.onVertex t) := fun t =>
    infra_14_3_st_lim_union K (Y.vertex t) (Y.inK t) I (fun i => (S i).UY.vertex t)
      (fun i => (S i).intoY.onVertex t) (fun i => (S i).intoY.onVertex_strong t)
      (fun i j hij => (hmono i j hij).2.1 t)
  choose UY gY hUYm hgY hrgY using hUY
  have hleY : ∀ {s t : Finset (Fin n)} (hst : s ⊆ t) (y : (UY s).carrier),
      Y.le hst (gY s y) ∈ Set.range (gY t) := by
    intro s t hst y
    have hy : gY s y ∈ ⋃ i, Set.range ((S i).intoY.onVertex s) := by
      rw [← hrgY s]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hy
    rw [hrgY t, ← hw]
    have hc := DFunLike.congr_fun ((S i).intoY.comm hst) w
    simp only [Language.Embedding.comp_apply] at hc
    exact Set.mem_iUnion.2 ⟨i, _, hc⟩
  have hcopyY : ∀ t a, PY.copy t a ∈ Set.range (gY t) := by
    intro t a
    rw [hrgY t]
    exact Set.mem_iUnion.2 ⟨i0, (S i0).PUY.copy t a, DFunLike.congr_fun ((S i0).ptY t) a⟩
  have hsuppY : ∀ t (y : (UY t).carrier), gY t y ∈ Y.inP t →
      InClosure (Y.indep t)
        {w | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ z ∈ Set.range (gY s) ∧
          Y.le hst z = w} (gY t y) := by
    intro t y hy
    have hmem : gY t y ∈ ⋃ i, Set.range ((S i).intoY.onVertex t) := by
      rw [← hrgY t]; exact ⟨y, rfl⟩
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.1 hmem
    rw [← hw] at hy ⊢
    refine InClosure.mono ?_ (infra_14_3_st_lim_support hD (S i).PUY HY (S i).intoY t w hy)
    rintro _ ⟨s, hs, hst, z', hz', ⟨v, rfl⟩, rfl⟩
    refine ⟨s, hs, hst, _, hz', ?_, rfl⟩
    rw [hrgY s]
    exact Set.mem_iUnion.2 ⟨i, v, rfl⟩
  have hpγY : γ ≤ #((S i0).UY.piece ∅ h0) := by
    by_cases hk : A.kappa ∅ < κ
    · have e : #((S i0).UY.piece ∅ h0) = #(HY ∅ h0) := by
        rw [← (S i0).retainPieceY ∅ h0 hk]; exact (mk_image_eq ((S i0).intoY.onVertex
          ∅).injective).symm
      rw [e, (hcard ∅ h0).2]; exact A.lower ∅ h0
    · rw [(S i0).growY ∅ h0 (le_antisymm (hmax ∅ h0) (not_lt.mp hk))]; exact (S i0).rho_ge
  have hbigY : D.diagramBound ≤ Model.card (UY ∅) := by
    refine hγΔ.trans (hpγY.trans ((mk_set_le _).trans ?_))
    change #((S i0).UY.vertex ∅).carrier ≤ #(UY ∅).carrier
    rw [← mk_range_eq _ ((S i0).intoY.onVertex ∅).injective, ← mk_range_eq _ (gY ∅).injective]
    refine mk_le_mk_of_subset ?_
    rw [hrgY ∅]
    exact Set.subset_iUnion (fun i => Set.range ((S i).intoY.onVertex ∅)) i0
  obtain ⟨CY, PCY, intoCY, hptY, hrangeY, hpieceY, -⟩ :=
    infra_14_2_su_system K D hD hls0 Y PY HY hbasY UY gY hUYm hgY hbigY hleY hcopyY hsuppY
  have himgY : ∀ s (hs : s ∈ L), intoCY.onVertex s '' CY.piece s hs = ⋃ i, (S i).imgY s hs := by
    intro s hs
    rw [hpieceY s hs, hrgY s]
    exact intersectStageRanges (HY s hs) _ _ (fun i => (S i).pieceY s hs)
  have hrY : ∀ t, Set.range (intoCY.onVertex t) = ⋃ i, Set.range ((S i).intoY.onVertex t) :=
    fun t => (hrangeY t).trans (hrgY t)
  let C : LiftCube D PX PY h HX HY A κ :=
    { UX := CX, UY := CY, PUX := PCX, PUY := PCY, intoX := intoCX, intoY := intoCY,
      ptX := hptX, ptY := hptY
      pieceX := fun s hs => by rw [hpieceX s hs]; exact congrArg (HX s hs ∩ ·) (hrangeX s).symm
      pieceY := fun s hs => by rw [hpieceY s hs]; exact congrArg (HY s hs ∩ ·) (hrangeY s).symm
      retainX := fun t ht x => by
        have hx : x ∈ Set.range (intoCX.onVertex t) := by
          rw [hrX t]; exact Set.mem_iUnion.2 ⟨i0, (S i0).retainX t ht x⟩
        exact hx
      retainY := fun t ht y => by
        have hy : y ∈ Set.range (intoCY.onVertex t) := by
          rw [hrY t]; exact Set.mem_iUnion.2 ⟨i0, (S i0).retainY t ht y⟩
        exact hy
      retainPieceX := fun s hs hk => by
        rw [hpieceX s hs, hrgX s]
        refine Set.inter_eq_left.2 fun x hx => Set.mem_iUnion.2 ⟨i0, ?_⟩
        rw [← (S i0).retainPieceX s hs hk] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact ⟨y, rfl⟩
      retainPieceY := fun s hs hk => by
        rw [hpieceY s hs, hrgY s]
        refine Set.inter_eq_left.2 fun x hx => Set.mem_iUnion.2 ⟨i0, ?_⟩
        rw [← (S i0).retainPieceY s hs hk] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact ⟨y, rfl⟩
      face := fun s ht => by
        refine Set.Subset.antisymm ?_ ?_
        · rintro _ ⟨x, ⟨w, rfl⟩, rfl⟩
          have hw : intoCX.onVertex s w ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) := by
            rw [← hrX s]; exact ⟨w, rfl⟩
          obtain ⟨i, v, hv⟩ := Set.mem_iUnion.1 hw
          have hfi : (h.onFace s ht).toEmbedding ((S i).intoX.onVertex s v) ∈
              Set.range ((S i).intoY.onVertex s) := by
            rw [← (S i).face s ht]; exact ⟨_, ⟨v, rfl⟩, rfl⟩
          have hu : (h.onFace s ht).toEmbedding ((S i).intoX.onVertex s v) ∈
              ⋃ i, Set.range ((S i).intoY.onVertex s) := Set.mem_iUnion.2 ⟨i, hfi⟩
          rw [← hrY s, hv] at hu
          exact hu
        · rintro y ⟨w, rfl⟩
          have hw : intoCY.onVertex s w ∈ ⋃ i, Set.range ((S i).intoY.onVertex s) := by
            rw [← hrY s]; exact ⟨w, rfl⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
          rw [← (S i).face s ht] at hi
          obtain ⟨x, ⟨v, rfl⟩, hx⟩ := hi
          have hv : (S i).intoX.onVertex s v ∈ ⋃ i, Set.range ((S i).intoX.onVertex s) :=
            Set.mem_iUnion.2 ⟨i, v, rfl⟩
          rw [← hrX s] at hv
          exact ⟨_, hv, hx⟩
      rho := ρ
      rho_ge := hργ
      rho_lt := hρκ
      growX := fun s hs hk => by
        rw [← mk_image_eq (intoCX.onVertex s).injective, himgX s hs]; exact (hgrow s hs hk).1
      growY := fun s hs hk => by
        rw [← mk_image_eq (intoCY.onVertex s).injective, himgY s hs]; exact (hgrow s hs hk).2
      smallX := fun t => by
        change #(CX.vertex t).carrier < κ
        rw [← mk_range_eq _ (intoCX.onVertex t).injective, hrX t]; exact (hvert t).1
      smallY := fun t => by
        change #(CY.vertex t).carrier < κ
        rw [← mk_range_eq _ (intoCY.onVertex t).injective, hrY t]; exact (hvert t).2 }
  exact ⟨C, hrX, hrY, rfl, fun s hs => ⟨himgX s hs, himgY s hs⟩⟩

end
end AEC
