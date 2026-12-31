/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StDefs
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StCopiesStep
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part5Pres
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport

/-!
- result: Proposition 10.7 (Change of base for the geometry), converse
- source: source/openai-tex/build/sections/10-geometry.tex:330-338
- step: Inside B choose lists x_i, i < θ ... Saturation realizes its joint diagram inside B.
- excerpt: Inside B choose lists $ x_{i}, i \textless$ θ, so that every $ D^{K} (x_{i},$ Z) equals
  $ D^{K}$ (x, Z) and all the $ x_{i}$ together are independent over $ M_{0}.$ To make the
  successor choice, include in the bounded match the entire enumeration of $ M_{0},$ Z, and all
  earlier copies. The original x, being independent over P (B), is independent from those earlier
  copies. Saturation realizes its joint diagram inside B. Diagram equality is witnessed by an
  isomorphism, so it preserves every finite independence comparison over $ M_{0}.$ The total
  parameters at every choice are bounded at the level of B.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem stc_list_map_eq {α β : Type u} (f : α → β) :
    ∀ xs : List β, (∀ a ∈ xs, ∃ b, f b = a) → ∃ l : List α, l.map f = xs
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l, hl⟩ := stc_list_map_eq f as (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b :: l, by simp [hb, hl]⟩

/-- Finite independence is invariant under permutation (products are permutation invariant). -/
private theorem stc_fi_perm {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) (M : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    {xs ys : List M.carrier} (hp : xs.Perm ys) (h : FiniteIndependent D M incl xs) :
    FiniteIndependent D M incl ys := by
  refine ⟨hp.nodup_iff.mp h.nodup, fun a ha => h.inP a (hp.mem_iff.mpr ha), ?_⟩
  intro N f0 g ws hN hf0 hg hc hface hmap
  have hr : ∀ a ∈ xs, ∃ b, g b = a := by
    intro a ha
    have : a ∈ ws.map g := hmap ▸ hp.mem_iff.mp ha
    obtain ⟨b, -, hb⟩ := List.mem_map.mp this
    exact ⟨b, hb⟩
  obtain ⟨vs, hvs⟩ := stc_list_map_eq g xs hr
  have hP := h.product N f0 g vs hN hf0 hg hc hface hvs
  have hvw : vs.Perm ws := (List.map_perm_map_iff g.injective).mp (by rw [hvs, hmap]; exact hp)
  exact hD.perm N f0 vs ws hvw hP

/-- Strong maps over `M₀` reflect finite independence of lists of points. -/
private theorem stc_fi_reflect {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier) (hf : K.Strong f)
    (F : List M.carrier) (hpts : ∀ a ∈ F, InPointSet D M incl a)
    (hI : FiniteIndependent D M' (f.comp incl) (F.map f)) : FiniteIndependent D M incl F := by
  refine ⟨(List.nodup_map_iff f.injective).mp hI.nodup, hpts, ?_⟩
  intro N f0 g ys hN hf0 hg hcardN hface hmap
  have hg' : K.Strong (f.comp g) := K.strong_trans g f hg hf
  have hface' : (f.comp g).comp f0 = f.comp incl := by
    rw [show (f.comp g).comp f0 = f.comp (g.comp f0) from rfl, hface]
  have hmap' : ys.map (f.comp g) = F.map f := by
    calc
      ys.map (f.comp g) = (ys.map g).map f := by simp [List.map_map, Function.comp]
      _ = F.map f := by simp [hmap]
  exact hI.product N f0 (f.comp g) ys hN hf0 hg' hcardN hface' hmap'

/-- Copies of `x` inside `B` by saturation: `θ` lists in `B` with the joint diagram of `x` with
`Z`, all together independent over `M₀`. Only the closed level of the underlying model is
used; its copy need not belong to a previously chosen fixed-diagram scheme. -/
theorem infra_10_7_st_copies (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (_hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (μ : Cardinal.{u})
    (hcl : ClosedLevel K (singleModelDataOfCategorical K).E
      (singleModelDataOfCategorical K).D (singleModelDataOfCategorical K).g μ)
    (hlμ : D.lam0 < μ) :
    ∀ (B : PointedModel K D) (N : Model K.τ) (g : Language.Embedding K.τ B.M.carrier N.carrier),
      Model.card B.M = μ → K.Mem B.M → K.Mem N → K.Strong g →
      ∀ xs : List N.carrier, (∀ x ∈ xs, InPointSet D N (g.comp B.copy) x) →
        (∀ F : List B.M.carrier, FiniteIndependent D B.M B.copy F →
          FiniteIndependent D N (g.comp B.copy) (F.map g ++ xs)) →
      ∀ (β : Type u) (Z : β → B.M.carrier) (θ : Cardinal.{u}), θ.IsRegular → #β < θ →
        θ < D.lam0 →
        ∃ x : θ.ord.ToType → List B.M.carrier, ∃ hx : ∀ i, (x i).length = xs.length,
          (∀ i, JointAgree (singleModelDataOfCategorical K).D D.lam0 ((x i).get ∘ Fin.cast (hx
            i).symm)
            (xs.get) Z (g ∘ Z)) ∧
          ∀ l : List θ.ord.ToType, l.Nodup →
            FiniteIndependent D B.M B.copy (l.flatMap x) := by
  classical
  intro B N g hcB hBm hN hg xs hxs hind β Z θ hθ hβ hθl
  set P := singleModelDataOfCategorical K
  have hμ : μ ∈ P.eligible := ⟨hcl.closure, hcl.ls_lt⟩
  have hinf0 : ℵ₀ ≤ D.lam0 := (isLSBound_ls K).1.trans hls0
  have hθ0 : ℵ₀ ≤ θ := hθ.aleph0_le
  -- one successor choice for every bounded parameter set (aec.tex 4080, saturation)
  have S' : ∀ Par : Set B.M.carrier, ∃ y : List B.M.carrier, #Par < μ →
      ∃ k : Language.Embedding K.τ B.M.carrier N.carrier,
        K.Strong k ∧ (∀ p ∈ Par, k p = g p) ∧ y.map k = xs := by
    intro Par
    by_cases h : #Par < μ
    · obtain ⟨y, k, hk⟩ := infra_10_7_st_copies_step K hμ B.M N hBm hN hcB g hg xs Par h
      exact ⟨y, fun _ => ⟨k, hk⟩⟩
    · exact ⟨[], fun h' => (h h').elim⟩
  choose Y hY using S'
  -- the parameters at stage `i`: `M₀`, `Z`, and all earlier copies
  let Par : (i : θ.ord.ToType) → (∀ j, j < i → List B.M.carrier) → Set B.M.carrier :=
    fun i prev => Set.range B.copy ∪ Set.range Z ∪
      ⋃ j : {j : θ.ord.ToType // j < i}, {a | a ∈ prev j.val j.property}
  obtain ⟨x, hxeq⟩ : ∃ x : θ.ord.ToType → List B.M.carrier,
      ∀ i, x i = Y (Par i (fun j _ => x j)) :=
    ⟨_, fun i => WellFounded.fix_eq (wellFounded_lt (α := θ.ord.ToType))
      (fun i prev => Y (Par i prev)) i⟩
  -- the total parameters at every choice are bounded at the level of `B`
  have hPar : ∀ i, #(Par i (fun j _ => x j)) < μ := by
    intro i
    have h1 : #(Set.range B.copy) ≤ D.lam0 :=
      Cardinal.mk_range_le.trans (le_of_eq (by simpa [Model.card] using D.card_eq))
    have h2 : #(Set.range Z) ≤ D.lam0 := Cardinal.mk_range_le.trans (hβ.trans hθl).le
    have h3 : #(⋃ j : {j : θ.ord.ToType // j < i}, {a | a ∈ x j.val}) ≤ D.lam0 := by
      refine (Cardinal.mk_iUnion_le _).trans ?_
      have hs : #{j : θ.ord.ToType // j < i} ≤ θ :=
        (Cardinal.mk_subtype_le _).trans (Cardinal.mk_ord_toType θ).le
      have hf : (⨆ j : {j : θ.ord.ToType // j < i}, #({a | a ∈ x j.val} : Set B.M.carrier)) ≤ ℵ₀ :=
        ciSup_le' fun j => (List.finite_toSet (x j.val)).mk_lt_aleph0.le
      calc _ ≤ θ * ℵ₀ := mul_le_mul' hs hf
        _ = θ := Cardinal.mul_eq_left hθ0 hθ0 (by simp)
        _ ≤ D.lam0 := hθl.le
    have : #(Par i (fun j _ => x j)) ≤ D.lam0 := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine (add_le_add ((Cardinal.mk_union_le _ _).trans (add_le_add h1 h2)) h3).trans ?_
      rw [Cardinal.add_eq_self hinf0, Cardinal.add_eq_self hinf0]
    exact this.trans_lt hlμ
  have hk : ∀ i, ∃ k : Language.Embedding K.τ B.M.carrier N.carrier, K.Strong k ∧
      (∀ p ∈ Par i (fun j _ => x j), k p = g p) ∧ (x i).map k = xs := by
    intro i
    obtain ⟨k, hk1, hk2, hk3⟩ := hY _ (hPar i)
    exact ⟨k, hk1, hk2, by rw [hxeq i]; exact hk3⟩
  have hx : ∀ i, (x i).length = xs.length := by
    intro i
    obtain ⟨k, -, -, hk3⟩ := hk i
    rw [← hk3, List.length_map]
  refine ⟨x, hx, ?_, ?_⟩
  · -- every `D^K(x_i, Z)` equals `D^K(x, Z)`: the isomorphism carries the joint diagram
    intro i
    obtain ⟨k, hk1, hk2, hk3⟩ := hk i
    refine JointAgree.of_strong (SD := P.D) D.lam0 k hk1 _ _ (fun j => ?_) Z (g ∘ Z)
      (fun z => hk2 _ (Or.inl (Or.inr ⟨z, rfl⟩)))
    have := List.get_of_eq hk3.symm j
    simpa [List.get_eq_getElem] using this.symm
  · -- all the `x_i` together are independent over `M₀`
    have base : FiniteIndependent D B.M B.copy [] := by
      refine ⟨List.nodup_nil, fun a ha => by simp at ha, ?_⟩
      intro N' f0 g' ys _ _ _ _ _ hmap
      rw [List.map_eq_nil_iff.mp hmap]
      exact D.empty N' f0
    have main : ∀ n (l : List θ.ord.ToType), l.length = n → l.Nodup →
        FiniteIndependent D B.M B.copy (l.flatMap x) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro l hln hnd
        by_cases hnil : l = []
        · subst hnil; simpa using base
        have hfs : l.toFinset.Nonempty := by
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hnil
          exact ⟨a, List.mem_toFinset.mpr ha⟩
        set i := l.toFinset.max' hfs with hi_def
        have hil : i ∈ l := List.mem_toFinset.mp (Finset.max'_mem _ hfs)
        have hlen : (l.erase i).length < n := by
          rw [List.length_erase_of_mem hil, ← hln]
          exact Nat.sub_lt (List.length_pos_of_mem hil) Nat.one_pos
        have hF := ih _ hlen (l.erase i) rfl (hnd.erase i)
        set F := (l.erase i).flatMap x
        have hlt : ∀ j ∈ l.erase i, j < i := by
          intro j hj
          obtain ⟨hji, hjl⟩ := (hnd.mem_erase_iff).mp hj
          exact lt_of_le_of_ne (Finset.le_max' _ _ (List.mem_toFinset.mpr hjl)) hji
        obtain ⟨k, hk1, hk2, hk3⟩ := hk i
        have hFk : ∀ a ∈ F, k a = g a := by
          intro a ha
          obtain ⟨j, hj, haj⟩ := List.mem_flatMap.mp ha
          exact hk2 a (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hlt j hj⟩, haj⟩))
        have hcomp : g.comp B.copy = k.comp B.copy := by
          ext m
          exact (hk2 _ (Or.inl (Or.inl ⟨m, rfl⟩))).symm
        have hI := hind F hF
        have hlist : F.map g ++ xs = (F ++ x i).map k := by
          rw [List.map_append, ← hk3]
          congr 1
          exact List.map_congr_left (fun a ha => (hFk a ha).symm)
        rw [hlist, hcomp] at hI
        have hcard : D.lam0 ≤ Model.card B.M := hcB ▸ hlμ.le
        have hFi : FiniteIndependent D B.M B.copy (F ++ x i) :=
          stc_fi_reflect D B.M N B.copy k hk1 _ (fun a ha =>
            point_of_image K D hD B.M N B.copy (k.comp B.copy) k hBm hN B.copy_strong hk1 rfl
              hcard hls0 (hI.inP (k a) (List.mem_map_of_mem ha))) hI
        have hp1 : (F ++ x i).Perm ((i :: l.erase i).flatMap x) := by
          simpa [List.flatMap_cons] using List.perm_append_comm
        have hp2 : ((i :: l.erase i).flatMap x).Perm (l.flatMap x) :=
          List.Perm.flatMap_right x (List.perm_cons_erase hil).symm
        exact stc_fi_perm D hD B.M B.copy (hp1.trans hp2) hFi
    exact fun l hl => main _ l rfl hl

end
end AEC
