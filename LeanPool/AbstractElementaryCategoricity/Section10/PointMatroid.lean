/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pregeom
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5ExchFinite
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5IndepSubset
public import LeanPool.AbstractElementaryCategoricity.Section11.PointBasis

/-!
# The point geometry as a matroid (Theorem 10.5)

Theorem 10.5 (aec.tex 4026): "On P(M), for every M₀ ≤_K M of size at least λ₀, the preceding
finite independence is the independence relation of a finitary pregeometry." This file packages
that pregeometry as a finitary `Matroid` (independent sets: sets of points whose finite subsets
are finitely independent, Definition 10.3), so that the basis calculus used later (Lemma 11.4
(4356) "choose any basis B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition",
Lemma 14.2 "Complete them by a relative basis at its top", "relative rank is invariant") can use
Mathlib's matroid theory. Also: independence and closure along strong embeddings over `M₀`
(aec.tex 4012 "Strong embeddings over M₀ preserve and reflect both membership in P and finite
independence", 4031 "preserve and reflect finite closure").
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- `PointClosureOf` of finite independence is the point closure of Definition 10.3. -/
theorem pointClosureOf_pointIndep {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (S : Set M.carrier) :
    PointClosureOf (pointIndep D M incl) S = pointClosure D M incl S := by
  ext x
  simp only [PointClosureOf, pointClosure, Set.mem_ofPred_eq,
    pointIndep_singleton_iff D hD M incl hM x]

/-- Sets of points all of whose finite subsets are finitely independent. -/
def PointIndepSet {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) (I : Set M.carrier) : Prop :=
  I ⊆ {x | InPointSet D M incl x} ∧ ∀ J ⊆ I, J.Finite → pointIndep D M incl J

theorem pointIndep_empty {K : AbstractElementaryClass.{u}} (D : MinimalData K) (M : Model K.τ)
    (incl : Language.Embedding K.τ D.M0.carrier M.carrier) : pointIndep D M incl ∅ :=
  ⟨[], ⟨List.nodup_nil, fun a ha => by simp at ha,
    fun N f g ys _ _ _ _ _ hys => by
      have : ys = [] := List.map_eq_nil_iff.1 hys
      subst this; exact D.empty N f⟩, fun z => by simp⟩

theorem pointIndep_finite {K : AbstractElementaryClass.{u}} {D : MinimalData K} {M : Model K.τ}
    {incl : Language.Embedding K.τ D.M0.carrier M.carrier} {S : Set M.carrier}
    (h : pointIndep D M incl S) : S.Finite := by
  obtain ⟨ys, -, hys⟩ := h
  exact (List.finite_toSet ys).subset fun z hz => (hys z).1 hz

/-- **Exchange for one new point** (aec.tex 4026, Theorem 10.5(1)). Over a finite independent set,
  adding a point
outside it keeps independence exactly when the point is not in the closure. -/
theorem infra_pm_indep_insert (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {F : Set M.carrier} (hF : pointIndep D M incl F)
    {x : M.carrier} (hx : InPointSet D M incl x) (hxF : x ∉ F) :
    pointIndep D M incl (insert x F) ↔ x ∉ pointClosure D M incl F := by
  have hsub := fun {A B : Set M.carrier} (hAB : A ⊆ B) (hB : pointIndep D M incl B) =>
    infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0 hAB hB
  constructor
  · rintro hins ⟨-, G, hGF, -, S, ⟨hSG, -, hSmax⟩, hnot⟩
    have hGS : G ⊆ S := by
      intro y hy
      by_contra hyS
      exact hSmax y hy ⟨hyS, hsub (Set.insert_subset (hGF hy) (hSG.trans hGF)) hF⟩
    exact hnot ⟨fun hxS => hxF (hGF (hSG hxS)),
      hsub (Set.insert_subset_insert (hSG.trans hGF)) hins⟩
  · intro hncl
    by_contra hdep
    exact hncl ⟨hx, F, subset_rfl, pointIndep_finite hF, F,
      ⟨subset_rfl, hF, fun y hy h => h.1 hy⟩, fun h => hdep h.2⟩

/-- **Steinitz exchange** in the point pregeometry: a finite independent set inside the closure
of a finite independent set `I` has at most `|I|` elements. -/
theorem pm_steinitz (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {J : Set M.carrier} (hJ : pointIndep D M incl J) :
    ∀ (k : ℕ) (I : Set M.carrier), (I \ J).ncard = k → pointIndep D M incl I →
      J ⊆ pointClosure D M incl I → J.ncard ≤ I.ncard := by
  have hsub := fun {A B : Set M.carrier} (hAB : A ⊆ B) (hB : pointIndep D M incl B) =>
    infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0 hAB hB
  have hP : ∀ {A : Set M.carrier}, pointIndep D M incl A → A ⊆ {x | InPointSet D M incl x} := by
    rintro A ⟨ys, hys, hmem⟩ x hx
    exact hys.inP x ((hmem x).1 hx)
  have hJfin := pointIndep_finite hJ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro I hk hI hJI
  have hIfin := pointIndep_finite hI
  by_cases hIJ : I \ J = ∅
  · have hIJ' : I ⊆ J := Set.sdiff_eq_empty.1 hIJ
    have hJI' : J ⊆ I := by
      intro e he
      by_contra heI
      have hins : pointIndep D M incl (insert e I) := hsub (Set.insert_subset he hIJ') hJ
      exact ((infra_pm_indep_insert K D hD M incl hM hstrong hcard hls0 hI (hP hJ he) heI).1
        hins) (hJI he)
    exact Set.ncard_le_ncard hJI' hIfin
  · obtain ⟨f, hfI, hfJ⟩ := Set.nonempty_iff_ne_empty.2 hIJ
    set I' := I \ {f} with hI'
    have hI'ind : pointIndep D M incl I' := hsub Set.sdiff_subset hI
    have hI'fin : I'.Finite := hIfin.sdiff
    have hlt : (I' \ J).ncard < k := by
      rw [← hk]
      apply Set.ncard_lt_ncard _ (hIfin.sdiff)
      refine ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun h => ?_⟩
      exact (h ⟨hfI, hfJ⟩).1.2 rfl
    by_cases hcase : J ⊆ pointClosure D M incl I'
    · exact (ih _ hlt I' rfl hI'ind hcase).trans (Set.ncard_le_ncard Set.sdiff_subset hIfin)
    · obtain ⟨e, heJ, hecl⟩ := Set.not_subset.1 hcase
      have hePt : InPointSet D M incl e := hP hJ heJ
      have hfPt : InPointSet D M incl f := hP hI hfI
      have heI' : e ∉ I' := fun h => hecl
        (infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard I' (hP hI'ind) h)
      have hfI' : f ∉ I' := fun h => h.2 rfl
      have hinsf : insert f I' = I := (by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hfI])
      have hecl' : e ∈ pointClosure D M incl (insert f I') := hinsf ▸ hJI heJ
      have hfcl : f ∈ pointClosure D M incl (insert e I') :=
        infra_10_5_exch_finite K D hD M incl hM hstrong hcard hls0 I' hI'fin (hP hI'ind) e f
          hePt hfPt hfI' hecl' hecl
      have hI''ind : pointIndep D M incl (insert e I') :=
        (infra_pm_indep_insert K D hD M incl hM hstrong hcard hls0 hI'ind hePt heI').2 hecl
      have hI''P := hP hI''ind
      have hIcl : I ⊆ pointClosure D M incl (insert e I') := by
        intro y hy
        by_cases hyf : y = f
        · exact hyf ▸ hfcl
        · exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard _ hI''P
            (Or.inr ⟨hy, hyf⟩)
      have hJI'' : J ⊆ pointClosure D M incl (insert e I') := by
        intro y hy
        have h1 := infra_10_5_pregeom_mono K D hD M incl hM hstrong hcard _ _ hIcl (hJI hy)
        exact infra_10_5_pregeom_idem K D hD M incl hM hstrong hcard hls0 _ hI''P h1
      have hcardeq : (insert e I').ncard = I.ncard := by
        rw [Set.ncard_insert_of_notMem heI' hI'fin, hI', Set.ncard_sdiff_singleton_of_mem hfI]
        have : 0 < I.ncard := Set.ncard_pos hIfin |>.2 ⟨f, hfI⟩
        omega
      have hlt' : (insert e I' \ J).ncard < k := by
        have : insert e I' \ J = I' \ J := by
          ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff]
          constructor
          · rintro ⟨rfl | hx, hxJ⟩
            · exact absurd heJ hxJ
            · exact ⟨hx, hxJ⟩
          · rintro ⟨hx, hxJ⟩; exact ⟨Or.inr hx, hxJ⟩
        rw [this]; exact hlt
      exact hcardeq ▸ ih _ hlt' _ rfl hI''ind hJI''

/-- **Augmentation** (Steinitz exchange in the pregeometry of Theorem 10.5). -/
theorem infra_pm_augment (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {I J : Set M.carrier} (hI : pointIndep D M incl I)
    (hJ : pointIndep D M incl J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ pointIndep D M incl (insert e I) := by
  have hP : ∀ {A : Set M.carrier}, pointIndep D M incl A → A ⊆ {x | InPointSet D M incl x} := by
    rintro A ⟨ys, hys, hmem⟩ x hx
    exact hys.inP x ((hmem x).1 hx)
  by_contra hcon
  push Not at hcon
  have hJI : J ⊆ pointClosure D M incl I := by
    intro e he
    by_cases heI : e ∈ I
    · exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard I (hP hI) heI
    · by_contra hncl
      exact hcon e he heI
        ((infra_pm_indep_insert K D hD M incl hM hstrong hcard hls0 hI (hP hJ he) heI).2 hncl)
  exact absurd (pm_steinitz K D hD M incl hM hstrong hcard hls0 hJ _ I rfl hI hJI) (not_le.2 hlt)

/-- The point geometry of `M` as a finitary matroid on the point set (Theorem 10.5). -/
noncomputable def pointMatroid (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) : Matroid M.carrier :=
  (IndepMatroid.ofFinitaryCardAugment {x | InPointSet D M incl x} (PointIndepSet D M incl)
    ⟨Set.empty_subset _, fun J hJ _ => (Set.subset_empty_iff.1 hJ) ▸ pointIndep_empty D M incl⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, fun F hF hFin => hJ.2 F (hF.trans hIJ) hFin⟩)
    (fun I J hI hIfin hJ hJfin hlt => by
      obtain ⟨e, heJ, heI, hins⟩ := infra_pm_augment K D hD M incl hM hstrong hcard hls0
        (hI.2 I le_rfl hIfin) (hJ.2 J le_rfl hJfin) hlt
      refine ⟨e, heJ, heI, ?_, fun F hF hFin => ?_⟩
      · rintro y (rfl | hy)
        · exact hJ.1 heJ
        · exact hI.1 hy
      · exact infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0 hF hins)
    (fun I hI => ⟨fun x hx =>
        (hI {x} (Set.singleton_subset_iff.2 hx) (Set.finite_singleton x)).1 rfl,
      fun J hJ hJfin => (hI J hJ hJfin).2 J le_rfl hJfin⟩)
    (fun I hI => hI.1)).matroid

theorem pointMatroid_indep_iff (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (I : Set M.carrier) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).Indep I ↔ PointIndepSet D M incl I :=
  Iff.rfl

theorem pointMatroid_E (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).E = {x | InPointSet D M incl x} :=
  rfl

instance pointMatroid_finitary (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) : (pointMatroid K D hD M incl hM hstrong hcard hls0).Finitary := by
  refine ⟨fun I hI => ⟨fun x hx =>
    (hI {x} (Set.singleton_subset_iff.2 hx) (Set.finite_singleton x)).1 rfl,
    fun J hJ hJfin => (hI J hJ hJfin).2 J le_rfl hJfin⟩⟩

/-- **The matroid closure is the point closure** (Theorem 10.5). -/
theorem infra_pm_closure (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) {S : Set M.carrier} (hS : S ⊆ {x | InPointSet D M incl x}) :
    (pointMatroid K D hD M incl hM hstrong hcard hls0).closure S = pointClosure D M incl S := by
  set Mt := pointMatroid K D hD M incl hM hstrong hcard hls0
  have hsub := fun {A B : Set M.carrier} (hAB : A ⊆ B) (hB : pointIndep D M incl B) =>
    infra_10_5_indep_subset K D hD M incl hM hstrong hcard hls0 hAB hB
  ext x
  constructor
  · intro hx
    obtain ⟨I, hIS⟩ := Mt.exists_isBasis S hS
    rw [← hIS.closure_eq_closure] at hx
    have hxE : x ∈ Mt.E := Mt.closure_subset_ground I hx
    by_cases hxI : x ∈ I
    · exact infra_10_5_pregeom_ext K D hD M incl hM hstrong hcard S hS (hIS.subset hxI)
    · have hnot : ¬ Mt.Indep (insert x I) := fun h =>
        ((hIS.indep.insert_indep_iff_of_notMem hxI).1 h).2 hx
      have hIind : PointIndepSet D M incl I := hIS.indep
      have : ¬ (∀ J ⊆ insert x I, J.Finite → pointIndep D M incl J) := fun h =>
        hnot ⟨Set.insert_subset hxE hIind.1, h⟩
      push Not at this
      obtain ⟨J', hJ'sub, hJ'fin, hJ'dep⟩ := this
      have hxJ' : x ∈ J' := by
        by_contra hxJ'
        exact hJ'dep (hIind.2 J' (fun y hy => (hJ'sub hy).resolve_left
          (fun h => hxJ' (h ▸ hy))) hJ'fin)
      set F := J' \ {x}
      have hFI : F ⊆ I := fun y hy => (hJ'sub hy.1).resolve_left hy.2
      have hFind : pointIndep D M incl F := hIind.2 F hFI (hJ'fin.sdiff)
      have hdep : ¬ pointIndep D M incl (insert x F) := by
        rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hxJ']
      have hxcl : x ∈ pointClosure D M incl F := by
        by_contra h
        exact hdep ((infra_pm_indep_insert K D hD M incl hM hstrong hcard hls0 hFind hxE
          (fun h => h.2 rfl)).2 h)
      exact infra_10_5_pregeom_mono K D hD M incl hM hstrong hcard F S
        (hFI.trans hIS.subset) hxcl
  · rintro ⟨hxP, G, hGS, hGfin, S0, ⟨hS0G, hS0ind, -⟩, hnot⟩
    have hS0P : S0 ⊆ {x | InPointSet D M incl x} := hS0G.trans (hGS.trans hS)
    have hS0M : Mt.Indep S0 := ⟨hS0P, fun J hJ _ => hsub hJ hS0ind⟩
    apply Mt.closure_subset_closure (hS0G.trans hGS)
    by_cases hxS0 : x ∈ S0
    · exact Mt.subset_closure S0 hS0P hxS0
    · have hni : ¬ Mt.Indep (insert x S0) := fun h =>
        hnot ⟨hxS0, h.2 _ subset_rfl ((hGfin.subset hS0G).insert x)⟩
      by_contra hxcl
      exact hni ((hS0M.insert_indep_iff_of_notMem hxS0).2 ⟨hxP, hxcl⟩)

/-- **Strong embeddings over `M₀` preserve and reflect independence** (aec.tex 4012). -/
theorem infra_pm_indep_map (K : AbstractElementaryClass.{u})
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (M' : Model K.τ)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier) (hM' : K.Mem M')
    (_hstrong' : K.Strong incl') (hf : K.Strong f) (hcomp : f.comp incl = incl')
    (S : Set M.carrier) :
    pointIndep D M incl S ↔ pointIndep D M' incl' (f '' S) := by
  exact pointIndep_map_iff K D hD M M' incl incl' f hM hM' hstrong hf hcomp hcard hls0 S

/-- **Strong embeddings over `M₀` carry closures into closures** (aec.tex 4031). -/
theorem infra_pm_closure_map (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (hM : K.Mem M) (hstrong : K.Strong incl) (hcard : D.lam0 ≤ Model.card M)
    (hls0 : ls K ≤ D.lam0) (M' : Model K.τ)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier) (hM' : K.Mem M')
    (hstrong' : K.Strong incl') (hf : K.Strong f) (hcomp : f.comp incl = incl')
    {S : Set M.carrier} (hS : S ⊆ {x | InPointSet D M incl x}) {x : M.carrier}
    (hx : x ∈ pointClosure D M incl S) : f x ∈ pointClosure D M' incl' (f '' S) := by
  obtain ⟨hxP, G, hGS, hGfin, hG⟩ := hx
  have hxG : x ∈ pointClosure D M incl G := ⟨hxP, G, subset_rfl, hGfin, hG⟩
  have h := (infra_10_5_pres K D hD M incl hM hstrong hcard hls0 M' incl' f hM' hstrong' hf hcomp
    G hGfin (hGS.trans hS) x hxP).1 hxG
  exact ⟨h.1, InClosure.mono (Set.image_mono hGS) h.2⟩

open Set in
/-- **Skew transfer** (matroid calculus behind Lemma 11.4): if `J ∪ W` is independent with `J`,
`W` disjoint, any independent `B` spanned by `J` stays independent together with `W`. -/
theorem infra_pm_skew {α : Type*} (M : Matroid α) {B J W : Set α}
    (hB : M.Indep B) (hBJ : B ⊆ M.closure J) (hJW : M.Indep (J ∪ W)) (hdisj : Disjoint J W) :
    M.Indep (B ∪ W) ∧ Disjoint B W := by
  have hJ : M.Indep J := hJW.subset subset_union_left
  obtain ⟨B', hB'X, hBB'⟩ := hB.subset_isBasis_of_subset (subset_union_left : B ⊆ B ∪ J)
    (union_subset hB.subset_ground hJ.subset_ground)
  have hcl : M.closure B' = M.closure J := by
    rw [hB'X.closure_eq_closure]
    apply subset_antisymm
    · exact M.closure_subset_closure_of_subset_closure
        (union_subset hBJ (M.subset_closure J hJ.subset_ground))
    · exact M.closure_subset_closure subset_union_right
  have hWcl : Disjoint W (M.closure J) := by
    rw [Set.disjoint_left]
    intro e heW hecl
    have heJ : e ∉ J := fun h => Set.disjoint_left.1 hdisj h heW
    have hins : M.Indep (insert e J) :=
      hJW.subset (insert_subset (Or.inr heW) subset_union_left)
    exact ((hJ.insert_indep_iff_of_notMem heJ).1 hins).2 hecl
  have h1 : (M.contract J).Indep W := (hJ.contract_indep_iff).2 ⟨hdisj.symm, by rwa [union_comm]⟩
  have h2 : (M.contract (M.closure J)).Indep W := by
    rw [Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff]
    exact ⟨h1, hWcl.mono_right sdiff_subset⟩
  rw [← hcl, Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff] at h2
  have h3 := (hB'X.indep.contract_indep_iff).1 h2.1
  refine ⟨h3.2.subset ?_, (h3.1.mono_right hBB').symm⟩
  exact union_subset (hBB'.trans subset_union_right) subset_union_left

open Set in
/-- Closures of the assembled pieces over a downward closed set of faces. -/
theorem pm_cube_closure {α : Type*} (M : Matroid α) {n : ℕ}
    (Fs : Finset (Finset (Fin n))) (J B : Finset (Fin n) → Set α)
    (hcl : ∀ t ∈ Fs, M.closure (⋃ r ∈ Fs.filter (· ⊆ t), B r) =
      M.closure (⋃ r ∈ Fs.filter (· ⊆ t), J r))
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Fs) (hdown : ∀ t ∈ G, ∀ r ∈ Fs, r ⊆ t → r ∈ G) :
    M.closure (⋃ r ∈ G, B r) = M.closure (⋃ r ∈ G, J r) := by
  have key : ∀ X : Finset (Fin n) → Set α,
      (⋃ r ∈ G, X r) = ⋃ t ∈ (G : Set (Finset (Fin n))), ⋃ r ∈ Fs.filter (· ⊆ t), X r := by
    intro X
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨r, hr, hx⟩
      exact ⟨r, hr, r, ⟨hG hr, subset_rfl⟩, hx⟩
    · rintro ⟨t, ht, r, ⟨hr, hrt⟩, hx⟩
      exact ⟨r, hdown t ht r hr hrt, hx⟩
  rw [key B, key J]
  exact M.closure_biUnion_congr _ _ _ (fun t ht => hcl t (hG ht))

open Set in
/-- **Lemma 11.4, assembly of relative bases** (aec.tex 4356 "For each active s, choose any basis
B_s of P(X_s) over D_s(X). Then the B_s form a witnessing partition for X."), in matroid form:
pieces `B r` that,
at every face `t`, give an independent family spanning the same closure as the witnessing pieces
`J r` below `t`, assemble to an independent disjoint family with the same closure. -/
theorem infra_pm_cube_assemble {α : Type*} (M : Matroid α) {n : ℕ}
    (Fs : Finset (Finset (Fin n))) (J B : Finset (Fin n) → Set α)
    (hJ : M.Indep (⋃ r ∈ Fs, J r))
    (hJdisj : ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (J r) (J t))
    (hB : ∀ t ∈ Fs, M.Indep (⋃ r ∈ Fs.filter (· ⊆ t), B r))
    (hcl : ∀ t ∈ Fs, M.closure (⋃ r ∈ Fs.filter (· ⊆ t), B r) =
      M.closure (⋃ r ∈ Fs.filter (· ⊆ t), J r))
    (hBdisj : ∀ t ∈ Fs, ∀ r ∈ Fs, r ⊆ t → r ≠ t → Disjoint (B r) (B t)) :
    M.Indep (⋃ r ∈ Fs, B r) ∧ M.closure (⋃ r ∈ Fs, B r) = M.closure (⋃ r ∈ Fs, J r) ∧
      ∀ r ∈ Fs, ∀ t ∈ Fs, r ≠ t → Disjoint (B r) (B t) := by
  classical
  have main : ∀ G : Finset (Finset (Fin n)), G ⊆ Fs → (∀ t ∈ G, ∀ r ∈ Fs, r ⊆ t → r ∈ G) →
      M.Indep (⋃ r ∈ G, B r) ∧ ∀ r ∈ G, ∀ t ∈ G, r ≠ t → Disjoint (B r) (B t) := by
    intro G
    induction G using Finset.induction_on_max_value (fun r : Finset (Fin n) => r.card) with
    | empty => intro _ _; simp
    | insert t s hts hmax ih =>
      intro hsub hdown
      have hsFs : s ⊆ Fs := (Finset.subset_insert t s).trans hsub
      have htFs : t ∈ Fs := hsub (Finset.mem_insert_self t s)
      have hsdown : ∀ x ∈ s, ∀ r ∈ Fs, r ⊆ x → r ∈ s := by
        intro x hx r hr hrx
        rcases Finset.mem_insert.1 (hdown x (Finset.mem_insert_of_mem hx) r hr hrx) with h | h
        · subst h
          have hle := hmax x hx
          have : r = x := Finset.eq_of_subset_of_card_le hrx hle
          exact absurd (this ▸ hx) hts
        · exact h
      obtain ⟨hIs, hDs⟩ := ih hsFs hsdown
      -- the faces strictly below `t`
      set Lt := Fs.filter (fun r => r ⊆ t ∧ r ≠ t) with hLt
      have hLts : Lt ⊆ s := by
        intro r hr
        obtain ⟨hrF, hrt, hrne⟩ := Finset.mem_filter.1 hr
        rcases Finset.mem_insert.1 (hdown t (Finset.mem_insert_self t s) r hrF hrt) with h | h
        · exact absurd h hrne
        · exact h
      have hLtdown : ∀ x ∈ Lt, ∀ r ∈ Fs, r ⊆ x → r ∈ Lt := by
        intro x hx r hr hrx
        obtain ⟨-, hxt, hxne⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨hr, hrx.trans hxt, ?_⟩
        rintro rfl
        exact hxne (subset_antisymm hxt hrx)
      set C := ⋃ r ∈ Lt, B r with hC
      set UBs := ⋃ r ∈ s, B r with hUBs
      set UJs := ⋃ r ∈ s, J r with hUJs
      have hCs : C ⊆ UBs := biUnion_subset_biUnion_left (by exact_mod_cast hLts)
      have hfullB : (⋃ r ∈ Fs.filter (· ⊆ t), B r) = B t ∪ C := by
        ext x; simp only [mem_iUnion, Finset.mem_filter, mem_union, exists_prop, hC, hLt]
        constructor
        · rintro ⟨r, ⟨hr, hrt⟩, hx⟩
          by_cases hrt' : r = t
          · subst hrt'; exact Or.inl hx
          · exact Or.inr ⟨r, ⟨hr, hrt, hrt'⟩, hx⟩
        · rintro (hx | ⟨r, ⟨hr, hrt, -⟩, hx⟩)
          · exact ⟨t, ⟨htFs, subset_rfl⟩, hx⟩
          · exact ⟨r, ⟨hr, hrt⟩, hx⟩
      have hfullJ : (⋃ r ∈ Fs.filter (· ⊆ t), J r) = J t ∪ ⋃ r ∈ Lt, J r := by
        ext x; simp only [mem_iUnion, Finset.mem_filter, mem_union, exists_prop, hLt]
        constructor
        · rintro ⟨r, ⟨hr, hrt⟩, hx⟩
          by_cases hrt' : r = t
          · subst hrt'; exact Or.inl hx
          · exact Or.inr ⟨r, ⟨hr, hrt, hrt'⟩, hx⟩
        · rintro (hx | ⟨r, ⟨hr, hrt, -⟩, hx⟩)
          · exact ⟨t, ⟨htFs, subset_rfl⟩, hx⟩
          · exact ⟨r, ⟨hr, hrt⟩, hx⟩
      have hBt : M.Indep (B t ∪ C) := hfullB ▸ hB t htFs
      have hclt : M.closure (B t ∪ C) = M.closure (J t ∪ ⋃ r ∈ Lt, J r) := by
        rw [← hfullB, ← hfullJ]; exact hcl t htFs
      have hclC : M.closure C = M.closure (⋃ r ∈ Lt, J r) :=
        pm_cube_closure M Fs J B hcl Lt (Finset.filter_subset _ _) hLtdown
      have hclS : M.closure UBs = M.closure UJs := pm_cube_closure M Fs J B hcl s hsFs hsdown
      have hJsub : UJs ∪ J t ⊆ ⋃ r ∈ Fs, J r := by
        apply union_subset
        · exact biUnion_subset_biUnion_left (by exact_mod_cast hsFs)
        · exact subset_biUnion_of_mem (u := J) (show t ∈ (Fs : Set _) from htFs)
      have hJsdisj : Disjoint UJs (J t) := by
        rw [hUJs, Set.disjoint_iUnion₂_left]
        intro r hr
        exact hJdisj r (hsFs hr) t htFs (fun h => hts (h ▸ hr))
      -- (a) the new witnessing piece stays independent over the assembled pieces
      obtain ⟨ha, hadisj⟩ := infra_pm_skew M hIs
        (hclS ▸ M.subset_closure UBs hIs.subset_ground) (hJ.subset hJsub) hJsdisj
      -- (b) contract the pieces below `t`
      have hCind : M.Indep C := hIs.subset hCs
      have hBtC : Disjoint (B t) C := by
        rw [hC, Set.disjoint_iUnion₂_right]
        intro r hr
        obtain ⟨hrF, hrt, hrne⟩ := Finset.mem_filter.1 hr
        exact (hBdisj t htFs r hrF hrt hrne).symm
      set W := UBs \ C with hW
      have hJtC : Disjoint (J t) C := (hadisj.mono_left hCs).symm
      have hN1 : (M.contract C).Indep (J t ∪ W) := by
        rw [hCind.contract_indep_iff]
        refine ⟨disjoint_union_left.2 ⟨hJtC, disjoint_sdiff_left⟩, ha.subset ?_⟩
        intro x hx
        rcases hx with (hx | hx) | hx
        · exact Or.inr hx
        · exact Or.inl hx.1
        · exact Or.inl (hCs hx)
      have hN2 : (M.contract C).Indep (B t) := hCind.contract_indep_iff.2 ⟨hBtC, hBt⟩
      have hN3 : B t ⊆ (M.contract C).closure (J t) := by
        rw [Matroid.contract_closure_eq]
        intro x hx
        refine ⟨?_, fun hxC => Set.disjoint_left.1 hBtC hx hxC⟩
        have : M.closure (B t ∪ C) = M.closure (J t ∪ C) := by
          rw [hclt]; exact (M.closure_union_congr_right hclC).symm
        rw [← this]
        exact M.subset_closure _ hBt.subset_ground (Or.inl hx)
      have hJtW : Disjoint (J t) W := (hadisj.symm.mono_right sdiff_subset)
      obtain ⟨hN4, hBtW⟩ := infra_pm_skew (M.contract C) hN2 hN3 hN1 hJtW
      obtain ⟨-, hN5⟩ := hCind.contract_indep_iff.1 hN4
      have hU : (⋃ r ∈ insert t s, B r) = (B t ∪ W) ∪ C := by
        rw [Finset.set_biUnion_insert, hW]
        ext x; constructor
        · rintro (hx | hx)
          · exact Or.inl (Or.inl hx)
          · by_cases hxC : x ∈ C
            · exact Or.inr hxC
            · exact Or.inl (Or.inr ⟨hx, hxC⟩)
        · rintro ((hx | hx) | hx)
          · exact Or.inl hx
          · exact Or.inr hx.1
          · exact Or.inr (hCs hx)
      refine ⟨hU ▸ hN5, ?_⟩
      -- disjointness of the new piece from the old ones
      have hnew : ∀ r ∈ s, Disjoint (B r) (B t) := by
        intro r hr
        by_cases hrL : r ∈ Lt
        · obtain ⟨hrF, hrt, hrne⟩ := Finset.mem_filter.1 hrL
          exact hBdisj t htFs r hrF hrt hrne
        · have hrW : B r ⊆ W := by
            intro x hx
            refine ⟨subset_biUnion_of_mem (u := B) (show r ∈ (s : Set _) from hr) hx, ?_⟩
            rw [hC]; simp only [mem_iUnion, exists_prop, not_exists, not_and]
            intro r' hr' hxr'
            have hne : r ≠ r' := fun h => hrL (h ▸ hr')
            exact Set.disjoint_left.1 (hDs r hr r' (hLts hr') hne) hx hxr'
          exact (hBtW.mono_right hrW).symm
      intro r hr t' ht' hne
      rcases Finset.mem_insert.1 hr with hrt | hrs
      · rcases Finset.mem_insert.1 ht' with ht't | ht's
        · exact absurd (hrt.trans ht't.symm) hne
        · rw [hrt]; exact (hnew t' ht's).symm
      · rcases Finset.mem_insert.1 ht' with ht't | ht's
        · rw [ht't]; exact hnew r hrs
        · exact hDs r hrs t' ht's hne
  obtain ⟨h1, h2⟩ := main Fs subset_rfl (fun t _ r hr _ => hr)
  exact ⟨h1, pm_cube_closure M Fs J B hcl Fs subset_rfl (fun t _ r hr _ => hr), h2⟩

end
end AEC
