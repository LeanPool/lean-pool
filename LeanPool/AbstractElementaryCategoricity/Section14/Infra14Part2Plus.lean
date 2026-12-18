/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.PointMatroid

/-!
- result: Lemma 14.2 (Choosing subcubes with prescribed supports)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:85-91
- step: For each proper active s, the isomorphism $ h_{s} $ takes its lower span onto the
  corresponding lower span on the plus side, since it agrees with the prescribed maps on every
  lower vertex.
- excerpt: Proof. Choose the pieces on the minus side. For each proper active s, the isomorphism $
  h_{s} $ takes its lower span onto the corresponding lower span on the plus side, since it agrees
  with the prescribed maps on every lower vertex. Thus $ h_{s} [H_{s^{−}}] $ is a relative basis at
  s. By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative
  basis at its top. Their cardinalities have the required values because relative rank is invariant
  under isomorphism. This gives the claimed partitions.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Closure computed in the point set is monotone in the generating set. -/
theorem plus142_pointClosure_mono {α : Type u} {ind : Set α → Prop} {S T : Set α}
    (h : S ⊆ T) : PointClosureOf ind S ⊆ PointClosureOf ind T := by
  rintro x ⟨h1, F, hF, hfin, hc⟩
  exact ⟨h1, F, hF.trans h, hfin, hc⟩

/-- A bijection preserving and reflecting independence carries closures into closures. -/
theorem plus142_pointClosure_image {α β : Type u} {indA : Set α → Prop} {indB : Set β → Prop}
    (e : α ≃ β) (hind : ∀ S, indA S ↔ indB (e '' S)) (S : Set α) :
    e '' PointClosureOf indA S ⊆ PointClosureOf indB (e '' S) := by
  have hext : ∀ (y : α) (M : Set α),
      IndependentlyExtends indA y M ↔ IndependentlyExtends indB (e y) (e '' M) := by
    intro y M
    unfold IndependentlyExtends
    rw [hind (insert y M), Set.image_insert_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rintro ⟨z, hz, hze⟩
      exact h1 (e.injective hze ▸ hz)
    · rintro ⟨h1, h2⟩
      exact ⟨fun hy => h1 ⟨y, hy, rfl⟩, h2⟩
  rintro _ ⟨x, ⟨h1, F, hF, hfin, M, ⟨hMF, hMind, hMmax⟩, hnx⟩, rfl⟩
  refine ⟨?_, e '' F, Set.image_mono hF, hfin.image _, e '' M, ⟨Set.image_mono hMF, ?_, ?_⟩, ?_⟩
  · rw [← Set.image_singleton]; exact (hind _).1 h1
  · exact (hind M).1 hMind
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hext]; exact hMmax y hy
  · rw [← hext]; exact hnx

/-- A strong isomorphism carrying one copy of `M₀` to another carries the point set. -/
theorem plus142_inPointSet_iso {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {M N : Model K.τ} (e : M.carrier ≃[K.τ] N.carrier)
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {incl' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hcomm : ∀ a, e (incl a) = incl' a) {x : M.carrier} (hx : InPointSet D M incl x) :
    InPointSet D N incl' (e x) := by
  obtain ⟨N0, f, g, b, hN0, hf, hg, hcard, hgf, hgb, hreal⟩ := hx
  refine ⟨N0, f, e.toEmbedding.comp g, b, hN0, hf, K.transport_strong g e hg, hcard, ?_, ?_, hreal⟩
  · ext a
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
    rw [← hcomm a, ← hgf]
    rfl
  · simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding, hgb]

/-- Finite independence (Definition 10.3) is carried by a strong isomorphism over `M₀`. -/
theorem plus142_finiteIndependent_iso {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {M N : Model K.τ} (e : M.carrier ≃[K.τ] N.carrier)
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {incl' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hcomm : ∀ a, e (incl a) = incl' a) {xs : List M.carrier}
    (hxs : FiniteIndependent D M incl xs) : FiniteIndependent D N incl' (xs.map e) := by
  refine ⟨hxs.nodup.map e.injective, ?_, ?_⟩
  · intro a ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    exact plus142_inPointSet_iso D e hcomm (hxs.inP a0 ha0)
  · intro N0 f g ys hN0 hf hg hcard hgf hys
    refine hxs.product N0 f (e.symm.toEmbedding.comp g) ys hN0 hf
      (K.transport_strong g e.symm hg) hcard ?_ ?_
    · ext a
      simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding]
      have : g (f a) = incl' a := by rw [← hgf]; rfl
      rw [this, ← hcomm a]
      exact e.symm_apply_apply _
    · have : ys.map (e.symm.toEmbedding.comp g) = (ys.map g).map e.symm := by
        rw [List.map_map]; rfl
      rw [this, hys, List.map_map]
      conv_rhs => rw [← List.map_id xs]
      apply List.map_congr_left
      intro a _
      exact e.symm_apply_apply a

/-- `pointIndep` is preserved and reflected by a strong isomorphism over `M₀`. -/
theorem plus142_pointIndep_iso {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    {M N : Model K.τ} (e : M.carrier ≃[K.τ] N.carrier)
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {incl' : Language.Embedding K.τ D.M0.carrier N.carrier}
    (hcomm : ∀ a, e (incl a) = incl' a) (S : Set M.carrier) :
    pointIndep D M incl S ↔ pointIndep D N incl' (e '' S) := by
  have hcomm' : ∀ a, e.symm (incl' a) = incl a := fun a => by
    rw [← hcomm a]; exact e.symm_apply_apply _
  constructor
  · rintro ⟨ys, hys, hmem⟩
    refine ⟨ys.map e, plus142_finiteIndependent_iso D e hcomm hys, fun z => ?_⟩
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact List.mem_map.2 ⟨a, (hmem a).1 ha, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      exact ⟨a, (hmem a).2 ha, rfl⟩
  · rintro ⟨ys, hys, hmem⟩
    refine ⟨ys.map e.symm, plus142_finiteIndependent_iso D e.symm hcomm' hys, fun z => ?_⟩
    constructor
    · intro hz
      exact List.mem_map.2 ⟨e z, (hmem (e z)).1 ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
    · intro hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      obtain ⟨w, hw, hwe⟩ := (hmem y).2 hy
      rw [← hwe, e.symm_apply_apply]
      exact hw

/-- Closure in a pointed system vertex lies in its point set. -/
theorem plus142_closure_sub_inP {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (t : Finset (Fin n)) (S : Set (X.vertex t).carrier) :
    PointClosureOf (X.indep t) S ⊆ X.inP t := by
  rintro x ⟨h1, -⟩
  rw [PX.inP_eq]
  obtain ⟨ys, hys, hmem⟩ := (PX.indep_eq t {x}).1 h1
  exact hys.inP x ((hmem x).1 rfl)

/-- A pointed vertex contains a copy of `M₀`, so it has at least `λ₀` elements. -/
theorem plus142_card_le {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (t : Finset (Fin n)) : D.lam0 ≤ Model.card (X.vertex t) := by
  rw [← D.card_eq]
  exact Cardinal.mk_le_of_injective (PX.copy t).injective

/-- The inclusions of a pointed system preserve and reflect finite independence (aec.tex 4012). -/
theorem plus142_indep_le (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hls0 : ls K ≤ D.lam0)
    {s t : Finset (Fin n)} (hst : s ⊆ t) (S : Set (X.vertex s).carrier) :
    pointIndep D (X.vertex s) (PX.copy s) S ↔
      pointIndep D (X.vertex t) (PX.copy t) (X.le hst '' S) :=
  infra_pm_indep_map K D hD (X.vertex s) (PX.copy s) (X.inK s) (PX.copy_strong s)
    (plus142_card_le PX s) hls0 (X.vertex t) (PX.copy t) (X.le hst) (X.inK t)
    (PX.copy_strong t) (X.le_strong hst) (PX.copy_comm hst) S

/-- The inclusions of a pointed system preserve and reflect points (aec.tex 4012). -/
theorem plus142_point_le (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hls0 : ls K ≤ D.lam0)
    {s t : Finset (Fin n)} (hst : s ⊆ t) (x : (X.vertex s).carrier) :
    InPointSet D (X.vertex s) (PX.copy s) x ↔
      InPointSet D (X.vertex t) (PX.copy t) (X.le hst x) := by
  rw [← pointIndep_singleton_iff D hD _ _ (X.inK s), ← pointIndep_singleton_iff D hD _ _ (X.inK t),
    plus142_indep_le K D hD PX hls0 hst, Set.image_singleton]

/-- In a pointed system the vertex closure is the point closure of Definition 10.3. -/
theorem plus142_pointClosureOf_eq {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L}
    (PX : X.IsPointed D) (t : Finset (Fin n)) (S : Set (X.vertex t).carrier) :
    PointClosureOf (X.indep t) S = pointClosure D (X.vertex t) (PX.copy t) S := by
  have : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
    funext fun S => propext (PX.indep_eq t S)
  rw [this, pointClosureOf_pointIndep D hD _ _ (X.inK t)]

/-- A set of points all of whose finite subsets are independent is independent in the point
matroid. -/
theorem plus142_matroid_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {S : Set M.carrier}
    (h : ∀ F ⊆ S, F.Finite → pointIndep D M incl F) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).Indep S :=
  ⟨fun x hx => (pointIndep_singleton_iff D hD M incl hM x).1
    (h {x} (Set.singleton_subset_iff.2 hx) (Set.finite_singleton x)), h⟩

/-- Reading a closure computed in a vertex in the top: the image of the closure lies in the
matroid closure of the image (aec.tex 4031). -/
theorem plus142_mclosure (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {Y : GeometricSystem K n L} (PY : Y.IsPointed D) (hls0 : ls K ≤ D.lam0)
    (t : Finset (Fin n)) {S S' : Set (Y.vertex t).carrier}
    (hS : S ⊆ {x | InPointSet D (Y.vertex t) (PY.copy t) x})
    (hS' : S' ⊆ PointClosureOf (Y.indep t) S) :
    Y.le (Finset.subset_univ t) '' S' ⊆
      (pointMatroid K D hD (Y.vertex Finset.univ) (PY.copy Finset.univ) (Y.inK _)
        (PY.copy_strong _) (plus142_card_le PY _) hls0).closure
        (Y.le (Finset.subset_univ t) '' S) := by
  have himg : Y.le (Finset.subset_univ t) '' S ⊆
      {x | InPointSet D (Y.vertex Finset.univ) (PY.copy Finset.univ) x} := by
    rintro _ ⟨y, hy, rfl⟩
    exact (plus142_point_le K D hD PY hls0 (Finset.subset_univ t) y).1 (hS hy)
  rw [infra_pm_closure K D hD _ _ _ _ _ hls0 himg]
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hS' hx
  rw [plus142_pointClosureOf_eq hD PY] at hx'
  exact infra_pm_closure_map K D hD (Y.vertex t) (PY.copy t) (Y.inK t) (PY.copy_strong t)
    (plus142_card_le PY t) hls0 (Y.vertex Finset.univ) (PY.copy Finset.univ)
    (Y.le (Finset.subset_univ t)) (Y.inK _) (PY.copy_strong _) (Y.le_strong _)
    (PY.copy_comm _) hS hx'

/-- Inclusions into the top factor through any intermediate vertex. -/
theorem plus142_le_univ {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}
    (X : GeometricSystem K n L) {r t : Finset (Fin n)} (hrt : r ⊆ t)
    (z : (X.vertex r).carrier) :
    X.le (Finset.subset_univ r) z = X.le (Finset.subset_univ t) (X.le hrt z) :=
  congrArg (fun g => g z) (X.le_trans hrt (Finset.subset_univ t))

open Classical in
private theorem transportedLowerAssembly (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ} {L : Set (Finset (Fin n))}
    {X Y : GeometricSystem K n L} (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (hls0 : ls K ≤ D.lam0)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) :
    let M := pointMatroid K D hD (Y.vertex Finset.univ) (PY.copy Finset.univ) (Y.inK _)
      (PY.copy_strong _) (plus142_card_le PY _) hls0
    let Fs : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s ∈ L ∧ s ≠ Finset.univ)
    let J : Finset (Fin n) → Set (Y.vertex Finset.univ).carrier := fun r =>
      {y | ∃ hr : r ∈ L, ∃ z, z ∈ Y.piece r hr ∧ Y.le (Finset.subset_univ r) z = y}
    let B : Finset (Fin n) → Set (Y.vertex Finset.univ).carrier := fun r =>
      {y | ∃ hr : r ∈ L, ∃ hru : r ≠ Finset.univ, ∃ z, z ∈ HX r hr ∧
        Y.le (Finset.subset_univ r) (h.onFace r hru z) = y}
    let U : ∀ t : Finset (Fin n), Set (X.vertex t).carrier := fun t =>
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y}
    let T : Set (Y.vertex Finset.univ).carrier :=
      {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ Y.le (Finset.subset_univ s) z = y}
    (∀ t (htu : t ≠ Finset.univ),
      Y.inP t ⊆ PointClosureOf (Y.indep t) (h.onFace t htu '' U t)) ∧
    M.Indep T ∧ (∀ r, J r ⊆ T) ∧ (∀ r t, r ≠ t → Disjoint (J r) (J t)) ∧
    M.Indep (⋃ r ∈ Fs, B r) ∧ M.closure (⋃ r ∈ Fs, B r) = M.closure (⋃ r ∈ Fs, J r) ∧
    ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (B r) (B t) := by
  intro M Fs J B U T
  have : M.Finitary := pointMatroid_finitary K D hD _ _ _ _ _ hls0
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ L ∧ s ≠ Finset.univ := fun s => by simp [Fs]
  have hMind : ∀ {S : Set (Y.vertex Finset.univ).carrier},
      (∀ F ⊆ S, F.Finite → pointIndep D _ (PY.copy Finset.univ) F) → M.Indep S :=
    fun h => plus142_matroid_indep K D hD _ _ _ _ _ hls0 h
  have hcommY : ∀ r t (hrt : r ⊆ t) (hru : r ≠ Finset.univ) (htu : t ≠ Finset.univ) z,
      Y.le (Finset.subset_univ r) (h.onFace r hru z) =
        Y.le (Finset.subset_univ t) (h.onFace t htu (X.le hrt z)) := by
    intro r t hrt hru htu z
    rw [plus142_le_univ Y hrt]
    congr 1
    have := congrArg (fun F => F z) (h.comm r t hru htu hrt)
    simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at this
    exact this.symm
  -- minus-side lower pieces below a face: independent (basis partition of `X`)
  have hUind : ∀ t (G : Set (X.vertex t).carrier), G.Finite → G ⊆ U t →
      pointIndep D (X.vertex t) (PX.copy t) G := by
    intro t G hG hGU
    rw [plus142_indep_le K D hD PX hls0 (Finset.subset_univ t)]
    refine hbasX.2 _ (hG.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hrt, z, hz, rfl⟩ := hGU hx
    exact ⟨r, hr, z, hz, plus142_le_univ X hrt z⟩
  have hUpt : ∀ t, U t ⊆ {x | InPointSet D (X.vertex t) (PX.copy t) x} := fun t x hx =>
    (pointIndep_singleton_iff D hD _ _ (X.inK t) x).1
      (hUind t {x} (Set.finite_singleton x) (Set.singleton_subset_iff.2 hx))
  -- plus-side lower pieces below a face
  let W : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier := fun t =>
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Y.piece s hs ∧ Y.le hst z = y}
  have hWpt : ∀ t, W t ⊆ {x | InPointSet D (Y.vertex t) (PY.copy t) x} := by
    rintro t _ ⟨r, hr, hrt, z, hz, rfl⟩
    change InPointSet D _ _ (Y.le hrt z)
    rw [plus142_point_le K D hD PY hls0 (Finset.subset_univ t), ← plus142_le_univ Y hrt]
    exact (pointIndep_singleton_iff D hD _ _ (Y.inK _) _).1
      (PY.piece_indep _ (Set.finite_singleton _) (by rintro _ rfl; exact ⟨r, hr, z, hz, rfl⟩))
  -- `h_t` carries the minus-side span identity at a proper face
  have hspanYt : ∀ t (htu : t ≠ Finset.univ),
      Y.inP t ⊆ PointClosureOf (Y.indep t) (h.onFace t htu '' U t) := by
    intro t htu x hx
    set e := h.onFace t htu with he
    have hcomm : ∀ a, e (PX.copy t a) = PY.copy t a := fun a => hpt t htu a
    have hcomm' : ∀ a, e.symm (PY.copy t a) = PX.copy t a := fun a => by
      rw [← hcomm a]; exact e.symm_apply_apply _
    have hx' : e.symm x ∈ X.inP t := by
      rw [PX.inP_eq]; rw [PY.inP_eq] at hx
      exact plus142_inPointSet_iso D e.symm hcomm' hx
    rw [hspanX t] at hx'
    have hind : ∀ S, X.indep t S ↔ Y.indep t (e.toEquiv '' S) := fun S => by
      rw [PX.indep_eq, PY.indep_eq]
      exact plus142_pointIndep_iso D e hcomm S
    have h1 := plus142_pointClosure_image e.toEquiv hind _ ⟨_, hx', rfl⟩
    have hex : e.toEquiv (e.symm x) = x := e.apply_symm_apply x
    rw [hex] at h1
    exact h1
  -- the lower unions at a proper face, read in the top
  have hrne : ∀ {r t : Finset (Fin n)}, r ⊆ t → t ≠ Finset.univ → r ≠ Finset.univ :=
    fun hrt htu hr => htu (Finset.univ_subset_iff.1 (hr ▸ hrt))
  have hlowJ : ∀ t, t ≠ Finset.univ →
      (⋃ r ∈ Fs.filter (· ⊆ t), J r) = Y.le (Finset.subset_univ t) '' W t := by
    intro t htu
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨r, hrF, hrL, z, hz, rfl⟩
      have hrt := (Finset.mem_filter.1 hrF).2
      exact ⟨Y.le hrt z, ⟨r, hrL, hrt, z, hz, rfl⟩, (plus142_le_univ Y hrt z).symm⟩
    · rintro ⟨_, ⟨r, hr, hrt, z, hz, rfl⟩, rfl⟩
      exact ⟨r, Finset.mem_filter.2 ⟨(hFs r).2 ⟨hr, hrne hrt htu⟩, hrt⟩, hr, z, hz,
        plus142_le_univ Y hrt z⟩
  have hlowB : ∀ t (htu : t ≠ Finset.univ),
      (⋃ r ∈ Fs.filter (· ⊆ t), B r) = Y.le (Finset.subset_univ t) '' (h.onFace t htu '' U t) := by
    intro t htu
    ext y
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨r, hrF, hrL, hru, z, hz, rfl⟩
      have hrt := (Finset.mem_filter.1 hrF).2
      exact ⟨h.onFace t htu (X.le hrt z), ⟨X.le hrt z, ⟨r, hrL, hrt, z, hz, rfl⟩, rfl⟩,
        (hcommY r t hrt hru htu z).symm⟩
    · rintro ⟨_, ⟨_, ⟨r, hr, hrt, z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨r, Finset.mem_filter.2 ⟨(hFs r).2 ⟨hr, hrne hrt htu⟩, hrt⟩, hr, hrne hrt htu, z, hz,
        hcommY r t hrt _ htu z⟩
  -- all pieces of `Y` in the top: independent
  have hTind : M.Indep T := hMind (fun F hF hFin => PY.piece_indep F hFin hF)
  have hJT : ∀ r, J r ⊆ T := fun r => by
    rintro _ ⟨hr, z, hz, rfl⟩; exact ⟨r, hr, z, hz, rfl⟩
  have hJdisjL : ∀ r t, r ≠ t → Disjoint (J r) (J t) := by
    intro r t hne
    rw [Set.disjoint_left]
    rintro _ ⟨hr', z, hz, rfl⟩ ⟨ht', w, hw, hw'⟩
    exact Set.disjoint_left.1 (PY.piece_disjoint r hr' t ht' hne) ⟨z, hz, rfl⟩ ⟨w, hw, hw'⟩
  have hJlowT : (⋃ r ∈ Fs, J r) ⊆ T := Set.iUnion₂_subset fun r _ => hJT r
  -- the hypotheses of the assembly (Lemma 11.4)
  have hJ : M.Indep (⋃ r ∈ Fs, J r) := hTind.subset hJlowT
  have hJdisj : ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (J r) (J t) :=
    fun r _ t _ hne => hJdisjL r t hne
  have hB : ∀ t ∈ Fs, M.Indep (⋃ r ∈ Fs.filter (· ⊆ t), B r) := by
    intro t ht
    obtain ⟨htL, htu⟩ := (hFs t).1 ht
    rw [hlowB t htu]
    apply hMind
    intro F hF hFfin
    obtain ⟨G, hGsub, rfl⟩ := Set.subset_image_iff.1 hF
    obtain ⟨G', hG'sub, rfl⟩ := Set.subset_image_iff.1 hGsub
    have hG'fin : G'.Finite :=
      (hFfin.of_finite_image (Y.le _).injective.injOn).of_finite_image
        (h.onFace t htu).injective.injOn
    rw [← plus142_indep_le K D hD PY hls0 (Finset.subset_univ t),
      ← plus142_pointIndep_iso D (h.onFace t htu) (fun a => hpt t htu a)]
    exact hUind t G' hG'fin hG'sub
  have hcl : ∀ t ∈ Fs, M.closure (⋃ r ∈ Fs.filter (· ⊆ t), B r) =
      M.closure (⋃ r ∈ Fs.filter (· ⊆ t), J r) := by
    intro t ht
    obtain ⟨htL, htu⟩ := (hFs t).1 ht
    rw [hlowB t htu, hlowJ t htu]
    have hEpt : h.onFace t htu '' U t ⊆ {x | InPointSet D (Y.vertex t) (PY.copy t) x} := by
      rintro _ ⟨x, hx, rfl⟩
      exact plus142_inPointSet_iso D (h.onFace t htu) (fun a => hpt t htu a) (hUpt t hx)
    have hsp : PointClosureOf (Y.indep t) (W t) = Y.inP t := (Y.span t).symm
    apply subset_antisymm
    · apply M.closure_subset_closure_of_subset_closure
      apply plus142_mclosure K D hD PY hls0 t (hWpt t)
      intro y hy
      rw [hsp, PY.inP_eq]; exact hEpt hy
    · apply M.closure_subset_closure_of_subset_closure
      apply plus142_mclosure K D hD PY hls0 t hEpt
      intro y hy
      apply hspanYt t htu
      rw [PY.inP_eq]; exact hWpt t hy
  have hBdisj : ∀ t ∈ Fs, ∀ r ∈ Fs, r ⊆ t → r ≠ t → Disjoint (B r) (B t) := by
    intro t ht r hr hrt hne
    rw [Set.disjoint_left]
    rintro _ ⟨hrL, hru, a, ha, rfl⟩ ⟨htL, htu', b, hb, hab⟩
    rw [hcommY r t hrt hru htu'] at hab
    have hab' : b = X.le hrt a := (h.onFace t htu').injective ((Y.le _).injective hab)
    apply Set.disjoint_left.1 (hbasX.1 r hrL t htL hne) ⟨a, ha, rfl⟩
    exact ⟨b, hb, by rw [hab', ← plus142_le_univ X hrt]⟩
  obtain ⟨hAind, hAcl, hAdisj⟩ := infra_pm_cube_assemble M Fs J B hJ hJdisj hB hcl hBdisj
  exact ⟨hspanYt, hTind, hJT, hJdisjL, hAind, hAcl, hAdisj⟩

/-- **Lemma 14.2, plus-side partition** (aec.tex 5300). "For each proper active s, the
isomorphism h_s takes its lower span onto the corresponding lower span on the plus side, since it
agrees with the prescribed maps on every lower vertex. Thus h_s[H_s⁻] is a relative basis at s.
By Lemma 11.4, these relative bases assemble in the plus system. Complete them by a relative
basis at its top."

On a proper face `HY s = h_s[HX s]`: `h_s` is a strong isomorphism over the copy of `M₀`, so it
carries `P`, finite independence and hence closures (`plus142_pointIndep_iso`,
`plus142_pointClosure_image`), and the minus-side span identity transports. At the top the
statement asks only for a spanning family of size `κ_top` (not an independent one), and the
union of all pieces of `Y` read in the top is such a family: it contains the top piece and has
at most `|L| · κ_top = κ_top` elements.

`hγ : ℵ₀ ≤ γ` is the standing choice of Section 14 (aec.tex, before Definition 14.1): "Fix a
common uniform level γ from Theorem 13.5 ... In particular γ > λ₀", as in `theorem_14_3`. -/
theorem infra_14_2_plus (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) {n : ℕ}
    {L : Set (Finset (Fin n))} (γ κ : Cardinal.{u})
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (htop : Finset.univ ∈ L) (hγ : aleph0 ≤ γ) (hls0 : ls K ≤ D.lam0)
    (_hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hcardX : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) :
    ∃ HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier,
      (∀ s (hs : s ∈ L), #(HY s hs) = A.kappa s) ∧
      (∀ t, Y.inP t = PointClosureOf (Y.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y}) ∧
      PY.IsBasisPartition HY ∧
      ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
        (h.onFace s ht).toEmbedding '' HX s hs = HY s hs := by
  classical
  have hκY : ∀ s (hs : s ∈ L), #(Y.piece s hs) = A.kappa s := fun s hs => by
    rw [Y.piece_card]; exact (hassign s hs).2
  -- the point matroid of the top vertex of `Y` (Theorem 10.5)
  set M := pointMatroid K D hD (Y.vertex Finset.univ) (PY.copy Finset.univ) (Y.inK _)
    (PY.copy_strong _) (plus142_card_le PY _) hls0 with hMdef
  have hid : ∀ y, Y.le (Finset.subset_univ Finset.univ) y = y := fun y => by
    rw [Y.le_refl]; rfl
  -- the proper active faces, the pieces of `Y` and the transported minus pieces, read in the top
  let Fs : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s ∈ L ∧ s ≠ Finset.univ)
  have hFs : ∀ s, s ∈ Fs ↔ s ∈ L ∧ s ≠ Finset.univ := fun s => by simp [Fs]
  let J : Finset (Fin n) → Set (Y.vertex Finset.univ).carrier := fun r =>
    {y | ∃ hr : r ∈ L, ∃ z, z ∈ Y.piece r hr ∧ Y.le (Finset.subset_univ r) z = y}
  let B : Finset (Fin n) → Set (Y.vertex Finset.univ).carrier := fun r =>
    {y | ∃ hr : r ∈ L, ∃ hru : r ≠ Finset.univ, ∃ z, z ∈ HX r hr ∧
      Y.le (Finset.subset_univ r) (h.onFace r hru z) = y}
  let W : ∀ t : Finset (Fin n), Set (Y.vertex t).carrier := fun t =>
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ Y.piece s hs ∧ Y.le hst z = y}
  let T : Set (Y.vertex Finset.univ).carrier :=
    {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ Y.le (Finset.subset_univ s) z = y}
  have hrne : ∀ {r t : Finset (Fin n)}, r ⊆ t → t ≠ Finset.univ → r ≠ Finset.univ :=
    fun hrt htu hr => htu (Finset.univ_subset_iff.1 (hr ▸ hrt))
  obtain ⟨hspanYt, hTind, hJT, hJdisjL, hAind, hAcl, hAdisj⟩ :=
    transportedLowerAssembly K D hD PX PY h hpt hls0 HX hspanX hbasX
  have hJlowT : (⋃ r ∈ Fs, J r) ⊆ T := Set.iUnion₂_subset fun r _ => hJT r
  -- complete by a basis of the top inside the pieces
  set Ab := ⋃ r ∈ Fs, B r with hAb
  have hAE := hAind.subset_ground
  have hTE := hTind.subset_ground
  obtain ⟨I, hIb, hAI⟩ := hAind.subset_isBasis_of_subset (Set.subset_union_left : Ab ⊆ Ab ∪ T)
    (Set.union_subset hAE hTE)
  -- the top piece of `Y` is skew to the lower bases
  have hAJl : Ab ⊆ M.closure (⋃ r ∈ Fs, J r) := by
    rw [← hAcl]; exact M.subset_closure Ab hAE
  have hJW : M.Indep ((⋃ r ∈ Fs, J r) ∪ J Finset.univ) :=
    hTind.subset (Set.union_subset hJlowT (hJT _))
  have hJWd : Disjoint (⋃ r ∈ Fs, J r) (J Finset.univ) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨r, hrF, hry⟩ := Set.mem_iUnion₂.1 hy
    exact Set.disjoint_left.1 (hJdisjL r Finset.univ ((hFs r).1 hrF).2) hry hy'
  obtain ⟨hAJ0, hAJ0d⟩ := infra_pm_skew M hAind hAJl hJW hJWd
  obtain ⟨I', hI'b, hAJI'⟩ := hAJ0.subset_isBasis_of_subset
    (Set.union_subset Set.subset_union_left ((hJT _).trans Set.subset_union_right))
    (Set.union_subset hAE hTE)
  have hcardeq : #↥(I \ Ab) = #↥(I' \ Ab) :=
    (hIb.contract_isBasis_sdiff_sdiff_of_subset hAI).cardinalMk_eq
      (hI'b.contract_isBasis_sdiff_sdiff_of_subset (Set.subset_union_left.trans hAJI'))
  -- the plus-side partition
  let HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier := fun s hs =>
    if hsu : s = Finset.univ then {y | Y.le (Finset.subset_univ s) y ∈ I \ Ab}
    else h.onFace s hsu '' HX s hs
  have hHYne : ∀ s (hs : s ∈ L) (hsu : s ≠ Finset.univ),
      HY s hs = h.onFace s hsu '' HX s hs := fun s hs hsu => by
    simp [HY, hsu]
  have hHYtop : ∀ hs : Finset.univ ∈ L, HY Finset.univ hs = I \ Ab := fun hs => by
    ext y
    simp only [HY, dite_true, Set.mem_ofPred_eq, hid]
  have hLHY : {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ Finset.univ, ∃ z, z ∈ HY s hs ∧
      Y.le hst z = y} = I := by
    ext y; constructor
    · rintro ⟨s, hs, hst, z, hz, rfl⟩
      by_cases hsu : s = Finset.univ
      · subst hsu
        rw [hHYtop hs] at hz
        rw [hid]; exact hz.1
      · rw [hHYne s hs hsu] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        exact hAI (Set.mem_iUnion₂.2 ⟨s, (hFs s).2 ⟨hs, hsu⟩, hs, hsu, a, ha, rfl⟩)
    · intro hy
      by_cases hyA : y ∈ Ab
      · obtain ⟨r, hrF, hrL, hru, a, ha, rfl⟩ := Set.mem_iUnion₂.1 hyA
        exact ⟨r, hrL, Finset.subset_univ r, h.onFace r hru a,
          by rw [hHYne r hrL hru]; exact ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨Finset.univ, htop, Finset.subset_univ _, y,
          by rw [hHYtop]; exact ⟨hy, hyA⟩, hid y⟩
  have himgI : ∀ s (hs : s ∈ L) z, z ∈ HY s hs → Y.le (Finset.subset_univ s) z ∈ I :=
    fun s hs z hz => by rw [← hLHY]; exact ⟨s, hs, _, z, hz, rfl⟩
  have hdisjTop : ∀ t (ht : t ∈ L) (htu : t ≠ Finset.univ),
      Disjoint (Y.le (Finset.subset_univ Finset.univ) '' HY Finset.univ htop)
        (Y.le (Finset.subset_univ t) '' HY t ht) := by
    intro t ht htu
    rw [hHYtop htop, hHYne t ht htu, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨_, ⟨a, ha, rfl⟩, he⟩
    apply hy.2
    rw [← hid y, ← he]
    exact Set.mem_iUnion₂.2 ⟨t, (hFs t).2 ⟨ht, htu⟩, ht, htu, a, ha, rfl⟩
  refine ⟨HY, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- cardinalities: transported on proper faces; relative rank at the top
    intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu
      rw [hHYtop hs]
      apply le_antisymm
      · have hsubT : I \ Ab ⊆ T := fun y hy => (hIb.subset hy.1).resolve_left hy.2
        let F : (Σ r : ↥L, ↥(Y.piece r.1 r.2)) → (Y.vertex Finset.univ).carrier :=
          fun p => Y.le (Finset.subset_univ p.1.1) p.2.1
        have hsub : T ⊆ Set.range F := by
          rintro y ⟨r, hr, z, hz, rfl⟩
          exact ⟨⟨⟨r, hr⟩, ⟨z, hz⟩⟩, rfl⟩
        have hinf : aleph0 ≤ A.kappa Finset.univ := hγ.trans (A.lower _ htop)
        calc #↥(I \ Ab) ≤ #T := Cardinal.mk_le_mk_of_subset hsubT
          _ ≤ #(Set.range F) := Cardinal.mk_le_mk_of_subset hsub
          _ ≤ #(Σ r : ↥L, ↥(Y.piece r.1 r.2)) := Cardinal.mk_range_le
          _ = Cardinal.sum (fun r : ↥L => #(Y.piece r.1 r.2)) := Cardinal.mk_sigma _
          _ ≤ Cardinal.sum (fun _ : ↥L => A.kappa Finset.univ) := by
              apply Cardinal.sum_le_sum
              intro r
              rw [hκY]
              exact A.mono _ _ r.2 htop (Finset.subset_univ _)
          _ = Cardinal.lift.{u} #↥L * A.kappa Finset.univ := by
              rw [Cardinal.sum_const]; simp
          _ ≤ max (max (Cardinal.lift.{u} #↥L) (A.kappa Finset.univ)) aleph0 :=
              Cardinal.mul_le_max _ _
          _ = A.kappa Finset.univ := by
              have hL : Cardinal.lift.{u} #↥L ≤ A.kappa Finset.univ :=
                ((Cardinal.lift_lt_aleph0.2 (Set.toFinite L).lt_aleph0).le).trans hinf
              rw [max_eq_right hL, max_eq_left hinf]
      · have hJ0 : J Finset.univ = Y.le (Finset.subset_univ _) '' Y.piece Finset.univ hs := by
          ext y; constructor
          · rintro ⟨hr, z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
          · rintro ⟨z, hz, rfl⟩; exact ⟨hs, z, hz, rfl⟩
        calc A.kappa Finset.univ = #(Y.piece Finset.univ hs) := (hκY _ _).symm
          _ = #(J Finset.univ) := by
              rw [hJ0]; exact (Cardinal.mk_image_eq (Y.le _).injective).symm
          _ ≤ #↥(I' \ Ab) := Cardinal.mk_le_mk_of_subset (fun y hy =>
              ⟨hAJI' (Or.inr hy), fun hyA => Set.disjoint_left.1 hAJ0d hyA hy⟩)
          _ = #↥(I \ Ab) := hcardeq.symm
    · rw [hHYne s hs hsu, Cardinal.mk_image_eq (h.onFace s hsu).injective]
      exact hcardX s hs
  · -- span identities
    intro t
    apply le_antisymm _ (plus142_closure_sub_inP PY t _)
    by_cases ht : t = Finset.univ
    · subst ht
      intro x hx
      have hsp : Y.inP Finset.univ = PointClosureOf (Y.indep Finset.univ) (W Finset.univ) :=
        Y.span Finset.univ
      have hWT : W Finset.univ = T := by
        ext y; constructor
        · rintro ⟨s, hs, hst, z, hz, rfl⟩; exact ⟨s, hs, z, hz, rfl⟩
        · rintro ⟨s, hs, z, hz, rfl⟩; exact ⟨s, hs, Finset.subset_univ s, z, hz, rfl⟩
      rw [hsp, hWT, plus142_pointClosureOf_eq hD PY,
        ← infra_pm_closure K D hD _ _ (Y.inK _) (PY.copy_strong _)
          (plus142_card_le PY _) hls0 hTE] at hx
      rw [hLHY, plus142_pointClosureOf_eq hD PY,
        ← infra_pm_closure K D hD _ _ (Y.inK _) (PY.copy_strong _) (plus142_card_le PY _) hls0
          hIb.indep.subset_ground]
      rw [hIb.closure_eq_closure]
      exact M.closure_subset_closure Set.subset_union_right hx
    · intro x hx
      refine plus142_pointClosure_mono ?_ (hspanYt t ht hx)
      rintro _ ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
      have hsu : s ≠ Finset.univ := hrne hst ht
      refine ⟨s, hs, hst, h.onFace s hsu z, ?_, ?_⟩
      · rw [hHYne s hs hsu]; exact ⟨z, hz, rfl⟩
      · have := congrArg (fun F => F z) (h.comm s t hsu ht hst)
        simp only [Language.Embedding.comp_apply, Language.Equiv.coe_toEmbedding] at this
        exact this.symm
  · -- disjointness of the pieces in the top
    intro s hs t ht hst
    by_cases hsu : s = Finset.univ
    · subst hsu
      exact hdisjTop t ht (fun h => hst h.symm)
    · by_cases htu : t = Finset.univ
      · subst htu
        exact (hdisjTop s hs hsu).symm
      · rw [hHYne s hs hsu, hHYne t ht htu]
        have := hAdisj s ((hFs s).2 ⟨hs, hsu⟩) t ((hFs t).2 ⟨ht, htu⟩) hst
        rw [Set.disjoint_left] at this ⊢
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨_, ⟨b, hb, rfl⟩, hbe⟩
        exact this ⟨hs, hsu, a, ha, rfl⟩ ⟨ht, htu, b, hb, hbe⟩
  · -- independence: the union of the pieces is the basis `I`
    intro F hFfin hF
    refine (show PointIndepSet D _ _ I from hIb.indep).2 F (fun y hy => ?_) hFfin
    obtain ⟨s, hs, z, hz, rfl⟩ := hF hy
    exact himgI s hs z hz
  · intro s hs ht
    rw [hHYne s hs ht]
    rfl

end
end AEC
