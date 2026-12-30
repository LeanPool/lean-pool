/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7ListIndep
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma712Products

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:340-357
- step: Theorem 7.13 gives a continuous witness chain (A_i : i ≤ θ) inside a λ₀-section N.
- excerpt: Take a strong section $N \leq_K B $ of size \(λ_{0}\) containing $ M_{0},$ Z, and all
  the copies. Their finite sublists have product type over $ M_{0}.$ The independent-list and
  finite-domination conclusions of Theorem 7.13 give a continuous witness chain $ (A_{i}: i ≤$ θ)
  inside N, starting at $ M_{0},$ in which $ x_{i}$ is free over $ A_{i}$ from $ M_{0}$ and is
  included in $ A_{i+1}.$ One may keep the chain inside N: at each step primeness embeds the
  required all-dominated increment into N over its already placed base and the specified next list.
  At limits finite domination keeps the next finite list free, and unions remain strong in N.
- note (restated Dec 13, fidelity): the earlier statement also placed the test `Z` inside the
  union `A_θ` of the chain. The paper only places `M₀`, `Z` and the copies in the section `N`
  and then applies local character to `tp(Z/A_θ)`; that extra conjunct is dropped. The chain is
  now stated in the terms the paper uses: the witnessing chain of Definition 7.10
  (`TiedListWitnessingChain`, each mark tied free over its stage from `M₀`, all-dominated
  increments) for the list of the points of the copies, in the single-model scheme at λ₀. The
  list is indexed by `θ ×ₗ Fin n` (the points of `x_i` in order, `i < θ`): the stage of
  `(i, 0)` is `A_i` and the stages of `(i, k)` are the successive models containing the
  earlier points of `x_i`. `Lemma 7.12(1)` (`lemma_7_12_existence`) builds the chain inside the
  ambient of the list (`Infra712Rec.preChain` has `top := L.host`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The index of the points of the copies `x_i` (`i < θ`, each of length `n`), in order. -/
abbrev stIdx (θ : Cardinal.{u}) (n : ℕ) : Type u := θ.ord.ToType ×ₗ Fin n

/-- The point of index `(i, k)`. -/
def stPt {θ : Cardinal.{u}} {n : ℕ} {α : Type u} (xN : θ.ord.ToType → List α) (d : α) :
    stIdx θ n → α :=
  fun p => (xN (ofLex p).1).getD (ofLex p).2.val d

instance ptListLinearOrder (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) [LinearOrder δ] (pt : δ → Ns.carrier) :
    LinearOrder (ptList K D hD0 Ns hNs hNsc fs hfs δ pt).δ :=
  inferInstanceAs (LinearOrder δ)

instance ptList_wellFoundedLT (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (Ns : Model K.τ) (hNs : K.Mem Ns)
    (hNsc : Model.card Ns = D.lam0) (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
    (hfs : K.Strong fs) (δ : Type u) [LinearOrder δ] [WellFoundedLT δ] (pt : δ → Ns.carrier) :
    WellFoundedLT (ptList K D hD0 Ns hNs hNsc fs hfs δ pt).δ :=
  inferInstanceAs (WellFoundedLT δ)

/-- The level hypotheses of Lemma 7.12(1) hold at `λ₀`. -/
theorem lamClosed_712 (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD0 : D.LamClosed) (A : SMObject K D.lam0) :
    infra712ExistenceAt (singleModelDataOfCategorical K) hD0.2.1 A := by
  let P := singleModelDataOfCategorical K
  have hμ : D.lam0 ∈ P.eligible := hD0.2.1
  have h0 : ℵ₀ < D.lam0 := hD0.1
  have hμC : D.lam0 ∈ infra615Closed P := by
    refine ⟨hμ, ?_⟩
    intro σ hσ hσμ β₀ hβ₀
    exact (hD0.2.2.1 σ hσ hσμ).1.2 β₀ hβ₀
  have hwide := lamClosed_wide_lt K D hD0
  have hw0 : ℵ₀ ≤ infra75Wide P ℵ₀ := le_self_add
  exact lemma_7_12_existence P hμ hD0.2 hμC
    (infra_712_recursionClosed_of_615 hμC le_rfl h0) (Order.succ_le_of_lt h0)
    (infra_712_recursionClosed_of_615 hμC hw0 hwide) (Order.succ_le_of_lt hwide) A

/-- The points of jointly independent copies, read in a λ₀-section: every duplicate-free list of
them is a product of copies of `p₀`. -/
theorem infra_10_7_st_points_product {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (B : PointedModel K D) (θ : Cardinal.{u})
    (x : θ.ord.ToType → List B.M.carrier) (n : ℕ) (hlen : ∀ i, (x i).length = n)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x))
    (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
    (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier) (hNs : K.Mem Ns) (hs : K.Strong s)
    (hfs : K.Strong fs) (hNsc : Model.card Ns = D.lam0) (hsc : ∀ m, s (fs m) = B.copy m)
    (xN : θ.ord.ToType → List Ns.carrier) (hxN : ∀ i, (xN i).map s = x i) (d : Ns.carrier)
    (l : List (stIdx θ n)) (hl : l.Nodup) :
    D.productCopies Ns fs (l.map (stPt xN d)) := by
  classical
  have hlenN : ∀ i, (xN i).length = n := fun i => by
    have := congrArg List.length (hxN i)
    rw [List.length_map] at this
    exact this.trans (hlen i)
  have hcomp : s.comp fs = B.copy := by
    ext m; exact hsc m
  have hfull : ∀ l' : List θ.ord.ToType, l'.Nodup → D.productCopies Ns fs (l'.flatMap xN) := by
    intro l' hl'
    refine (hind l' hl').product Ns fs s (l'.flatMap xN) hNs hfs hs hNsc hcomp ?_
    rw [List.map_flatMap]
    exact List.flatMap_congr (fun i _ => hxN i)
  let l' : List θ.ord.ToType := (l.map fun p => (ofLex p).1).dedup
  have hl' : l'.Nodup := List.nodup_dedup _
  have hF := hfull l' hl'
  have hFn : (l'.flatMap xN).Nodup := hD.nodup Ns fs _ hF
  obtain ⟨hFn1, hFn2⟩ := List.nodup_flatMap.mp hFn
  have hmemblock : ∀ p : stIdx θ n, stPt xN d p ∈ xN (ofLex p).1 := by
    intro p
    have hk : (ofLex p).2.val < (xN (ofLex p).1).length := by
      rw [hlenN]; exact (ofLex p).2.isLt
    change (xN (ofLex p).1).getD (ofLex p).2.val d ∈ xN (ofLex p).1
    rw [(List.getElem_eq_getD (h := hk) _).symm]
    exact List.getElem_mem hk
  have hmeml' : ∀ p ∈ l, (ofLex p).1 ∈ l' := by
    intro p hp
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hsub : l.map (stPt xN d) ⊆ l'.flatMap xN := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact List.mem_flatMap.mpr ⟨(ofLex p).1, hmeml' p hp, hmemblock p⟩
  have hinj : ∀ p ∈ l, ∀ q ∈ l, stPt xN d p = stPt xN d q → p = q := by
    intro p hp q hq hpq
    have hi : (ofLex p).1 = (ofLex q).1 := by
      by_contra hne
      have : Std.Symm (fun a b : θ.ord.ToType => List.Disjoint (xN a) (xN b)) :=
        ⟨fun a b hab => hab.symm⟩
      have hdis := hFn2.forall (hmeml' p hp) (hmeml' q hq) hne
      exact (List.disjoint_left.mp hdis (hmemblock p)) (hpq ▸ hmemblock q)
    have hkp : (ofLex p).2.val < (xN (ofLex p).1).length := by
      rw [hlenN]; exact (ofLex p).2.isLt
    have hkq : (ofLex q).2.val < (xN (ofLex p).1).length := by
      rw [hlenN]; exact (ofLex q).2.isLt
    have hpq' : (xN (ofLex p).1)[(ofLex p).2.val] = (xN (ofLex p).1)[(ofLex q).2.val] := by
      have h1 : stPt xN d p = (xN (ofLex p).1)[(ofLex p).2.val] :=
        (List.getElem_eq_getD (h := hkp) _).symm
      have h2 : stPt xN d q = (xN (ofLex p).1)[(ofLex q).2.val] := by
        change (xN (ofLex q).1).getD (ofLex q).2.val d = _
        rw [← hi]
        exact (List.getElem_eq_getD (h := hkq) _).symm
      rw [← h1, ← h2]; exact hpq
    have hk : (ofLex p).2.val = (ofLex q).2.val :=
      (List.Nodup.getElem_inj_iff (hFn1 _ (hmeml' p hp))).mp hpq'
    have : ofLex p = ofLex q := Prod.ext hi (Fin.ext hk)
    exact ofLex.injective this
  have hpsn : (l.map (stPt xN d)).Nodup := List.Nodup.map_on hinj hl
  obtain ⟨l2, hperm, hsubl⟩ := List.subperm_of_subset hpsn hsub
  exact hD.perm Ns fs l2 _ hperm (hD.sublist Ns fs l2 _ hsubl hF)

/-- **The witnessing chain of the copies (Lemma 7.12(1) / Theorem 7.13).** A λ₀-section
`Ns ≤ B` containing `M₀`, `Z` and the copies `x_i`, and a witnessing chain with all-dominated
increments for the list of the points of the copies over `M₀`. -/
theorem infra_10_7_st_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (B : PointedModel K D) (hB : K.Mem B.M) (hcard : D.lam0 < Model.card B.M)
    (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}) (hθ : θ.IsRegular) (hZ : #β < θ)
    (hθ0 : θ < D.lam0) (x : θ.ord.ToType → List B.M.carrier) (n : ℕ)
    (hlen : ∀ i, (x i).length = n)
    (hind : ∀ l : List θ.ord.ToType, l.Nodup → FiniteIndependent D B.M B.copy (l.flatMap x)) :
    ∃ (Ns : Model K.τ) (s : Language.Embedding K.τ Ns.carrier B.M.carrier)
      (fs : Language.Embedding K.τ D.M0.carrier Ns.carrier)
      (xN : θ.ord.ToType → List Ns.carrier) (hNs : K.Mem Ns) (hfs : K.Strong fs)
      (hNsc : Model.card Ns = D.lam0) (d : Ns.carrier),
      K.Strong s ∧ (∀ m, s (fs m) = B.copy m) ∧ (∀ z, ∃ y, s y = Z z) ∧
      (∀ i, (xN i).map s = x i) ∧
      ∃ C : TiedListWitnessingChain
          (ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)),
        C.AllDominatedIncrement := by
  classical
  have hinf : aleph0 ≤ D.lam0 := hD0.1.le
  have hM0c : #D.M0.carrier = D.lam0 := D.card_eq
  have hθinf : aleph0 ≤ θ := hθ.aleph0_le
  -- the points of the copies
  let pts : θ.ord.ToType × Fin n → B.M.carrier :=
    fun p => (x p.1).get (Fin.cast (hlen p.1).symm p.2)
  have hidxc : #(θ.ord.ToType × Fin n) ≤ D.lam0 := by
    have he : #(θ.ord.ToType × Fin n) = θ * n := by simp
    rw [he]
    exact (Cardinal.mul_lt_of_lt hinf hθ0 ((Cardinal.natCast_lt_aleph0 (n := n)).trans_le hinf)).le
  have hSc : #(Set.range B.copy ∪ Set.range Z ∪ Set.range pts : Set B.M.carrier) ≤ D.lam0 := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
    · refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hinf ?_ ?_)
      · exact Cardinal.mk_range_le.trans hM0c.le
      · exact Cardinal.mk_range_le.trans (hZ.trans hθ0).le
    · exact Cardinal.mk_range_le.trans hidxc
  obtain ⟨Ns, s, hNs, hs, hNsc, hcov⟩ := exists_strong_hull_exact_card K D.lam0 hls0 hinf B.M hB
    hcard.le _ hSc
  have hcm : ∀ m, ∃ y, s y = B.copy m := fun m => hcov _ (Or.inl (Or.inl ⟨m, rfl⟩))
  let fs := factorEmbedding B.copy s hcm
  have hfsc : ∀ m, s (fs m) = B.copy m := fun m =>
    congrArg (fun e => e m) (factorEmbedding_comp B.copy s hcm)
  have hfs : K.Strong fs := strongFactorEmbedding B.copy s B.copy_strong hs hcm
  have hNsne : Nonempty Ns.carrier := by
    have : Nonempty D.M0.carrier := by
      rw [← Cardinal.mk_ne_zero_iff, hM0c]
      exact (Cardinal.aleph0_pos.trans_le hinf).ne'
    exact this.map fs
  let d : Ns.carrier := Classical.choice hNsne
  let r : B.M.carrier → Ns.carrier := fun y => if h : ∃ c, s c = y then Classical.choose h else d
  have hr : ∀ y, (∃ c, s c = y) → s (r y) = y := by
    intro y hy
    have : r y = Classical.choose hy := dite_eq_left_of_eq_true (eq_true hy)
    rw [this]
    exact Classical.choose_spec hy
  let xN : θ.ord.ToType → List Ns.carrier := fun i => (x i).map r
  have hxN : ∀ i, (xN i).map s = x i := by
    intro i
    change ((x i).map r).map s = x i
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (x i)]
    refine List.map_congr_left (fun y hy => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
    refine hr _ (hcov _ (Or.inr ⟨(i, ⟨k, (hlen i) ▸ hk⟩), rfl⟩))
  have hprod := infra_10_7_st_points_product D hD B θ x n hlen hind Ns s fs hNs hs hfs hNsc hfsc
    xN hxN d
  have hPI := infra_10_7_list_indep K D hD hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d) hprod
  have hδ : #(ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)).δ ≤ D.lam0 := by
    change #(θ.ord.ToType ×ₗ Fin n) ≤ D.lam0
    exact (Cardinal.mk_congr (ofLex (α := θ.ord.ToType × Fin n))).le.trans hidxc
  obtain ⟨C, hC⟩ := lamClosed_712 K D hD0 (M0obj K D)
    (ptList K D hD0 Ns hNs hNsc fs hfs (stIdx θ n) (stPt xN d)) hδ hPI
  exact ⟨Ns, s, fs, xN, hNs, hfs, hNsc, d, hs, hfsc,
    fun z => hcov _ (Or.inl (Or.inr ⟨z, rfl⟩)), hxN, C, hC⟩

end
end AEC
