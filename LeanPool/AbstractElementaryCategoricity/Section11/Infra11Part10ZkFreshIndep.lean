/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110
public import LeanPool.AbstractElementaryCategoricity.Section10.Results
public import LeanPool.AbstractElementaryCategoricity.Section10.PointMatroid

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types), zero axes, step 2 (fresh is free)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:53
- step: Types in the pointed scheme over a whole pointed base are the underlying K-types
- excerpt: Proof. At zero axes this is the base-change calculation of Proposition 10.7.
- reading: on zero axes a jointly fresh tuple is a list of distinct new basis elements of the
  root over `P(X_∅)`: its entries are points and, appended to any independent list from the
  image of `X_∅`, stay independent (the hypotheses of Proposition 10.7's base change, in the form
  of `infra_10_7_same_type`). INTERPRETATION (Dec 8), not a repair of the English proof.
- proof: the pieces of `Y_∅` are a basis partition (Definition 11.1, aec.tex 4332 "The basis
  partition witnesses the definition"), so the image of `X`'s piece together with the
  complementary piece is independent in the point matroid of `Y_∅` (Theorem 10.5, aec.tex 4026);
  `P(X_∅)` is spanned by `X`'s piece and strong embeddings over `M₀` carry closures into closures
  (aec.tex 4031), so the image of an independent list from `X_∅` lies in the closure of that
  image; skew transfer then keeps it independent together with the fresh entries. Products are
  permutation invariant (aec.tex 4012), so the order of the list does not matter. The standing
  hypothesis `ls K ≤ λ₀` of Claim 11.10 (`claim_11_10`, `infra_11_10_zero_ktype`) is passed in;
  it is the hypothesis of Theorem 10.5's pregeometry. INTERPRETATION, not a repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private noncomputable def zkfPull {α β : Type u} (g : α → β) :
    (l : List β) → (∀ a ∈ l, ∃ c, g c = a) → List α
  | [], _ => []
  | a :: as, h =>
    Classical.choose (h a (List.mem_cons.mpr (Or.inl rfl))) ::
      zkfPull g as (fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem zkfPull_map {α β : Type u} (g : α → β) (l : List β)
    (h : ∀ a ∈ l, ∃ c, g c = a) : (zkfPull g l h).map g = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [zkfPull, ih, Classical.choose_spec (h a (List.mem_cons.mpr (Or.inl rfl)))]

/-- Finite independence is a property of the finite set (aec.tex 4012 "Products are permutation
invariant, so independence is a property of the finite set"): any duplicate-free list with the
same entries as an independent list is independent. -/
theorem zkf_finiteIndependent_of_mem {K : AbstractElementaryClass.{u}} (D : MinimalData K)
    (hD : D.ProductAxioms) {M : Model K.τ} {incl : Language.Embedding K.τ D.M0.carrier M.carrier}
    {zs xs : List M.carrier} (hzs : FiniteIndependent D M incl zs) (hxs : xs.Nodup)
    (hmem : ∀ z, z ∈ zs ↔ z ∈ xs) : FiniteIndependent D M incl xs := by
  classical
  refine ⟨hxs, fun a ha => hzs.inP a ((hmem a).2 ha), ?_⟩
  intro N f g ys hN hf hg hcard hgf hys
  have hcov : ∀ a ∈ zs, ∃ c, g c = a := by
    intro a ha
    have : a ∈ ys.map g := hys ▸ (hmem a).1 ha
    obtain ⟨c, -, hc⟩ := List.mem_map.1 this
    exact ⟨c, hc⟩
  set ws := zkfPull (⇑g) zs hcov
  have hws : ws.map g = zs := zkfPull_map (⇑g) zs hcov
  have hP := hzs.product N f g ws hN hf hg hcard hgf hws
  refine hD.perm N f ws ys ?_ hP
  have hndW : ws.Nodup := List.Nodup.of_map g (hws ▸ hzs.nodup)
  have hndY : ys.Nodup := List.Nodup.of_map g (hys ▸ hxs)
  refine (List.perm_ext_iff_of_nodup hndW hndY).mpr fun a => ?_
  constructor
  · intro ha
    have h1 : g a ∈ xs := (hmem _).1 (hws ▸ List.mem_map_of_mem ha)
    rw [← hys] at h1
    obtain ⟨c, hc, hca⟩ := List.mem_map.1 h1
    exact g.injective hca ▸ hc
  · intro ha
    have h1 : g a ∈ zs := (hmem _).2 (hys ▸ List.mem_map_of_mem ha)
    rw [← hws] at h1
    obtain ⟨c, hc, hca⟩ := List.mem_map.1 h1
    exact g.injective hca ▸ hc

/-- A pointed vertex contains a copy of `M₀`, so it has at least `λ₀` elements. -/
theorem zkf_card_le {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L : Set (Finset (Fin n))} {Z : GeometricSystem K n L} (PZ : Z.IsPointed D)
    (t : Finset (Fin n)) : D.lam0 ≤ Model.card (Z.vertex t) := by
  rw [← D.card_eq]
  exact Cardinal.mk_le_of_injective (PZ.copy t).injective

/-- On zero axes, finite subsets of the root piece are independent in the root (Definition 11.1:
the pieces form a basis partition of the top; aec.tex 4012, independence is reflected along the
inclusion of the root into the top). -/
theorem zkf_piece_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {L : Set (Finset (Fin 0))} {Z : GeometricSystem K 0 L} (PZ : Z.IsPointed D)
    (hL : (∅ : Finset (Fin 0)) ∈ L) (G : Set (Z.vertex ∅).carrier) (hG : G ⊆ Z.piece ∅ hL)
    (hGf : G.Finite) : pointIndep D (Z.vertex ∅) (PZ.copy ∅) G := by
  rw [infra_pm_indep_map K D hD (Z.vertex ∅) (PZ.copy ∅) (Z.inK ∅) (PZ.copy_strong ∅)
    (zkf_card_le PZ ∅) hls0 (Z.vertex Finset.univ) (PZ.copy Finset.univ)
    (Z.le (Finset.subset_univ ∅)) (Z.inK _) (PZ.copy_strong _) (Z.le_strong _)
    (PZ.copy_comm _) G]
  refine PZ.piece_indep _ (hGf.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨∅, hL, z, hG hz, rfl⟩

theorem infra_11_10_zk_fresh_indep (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {L : Set (Finset (Fin 0))}
    (X Y : GeometricSystem K 0 L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (f : GeometricArrow K X Y) (hf : f.IsPointed PX PY)
    (k : ℕ) (labs : Fin k → Finset (Fin 0)) (hlabs : ∀ i, labs i ∈ L)
    (b : ∀ i, (Y.vertex (labs i)).carrier) (hfr : JointlyFreshIndexed f labs hlabs b) :
    (∀ x ∈ List.ofFn (fun i => Y.le (fun z _ => z.elim0 : labs i ⊆ ∅) (b i)),
        InPointSet D (Y.vertex ∅) (PY.copy ∅) x) ∧
      ∀ F : List (X.vertex ∅).carrier, FiniteIndependent D (X.vertex ∅) (PX.copy ∅) F →
        FiniteIndependent D (Y.vertex ∅) (PY.copy ∅)
          (F.map (f.onVertex ∅) ++ List.ofFn (fun i => Y.le (fun z _ =>
            z.elim0 : labs i ⊆ ∅) (b i))) := by
  classical
  have hsub0 : ∀ s : Finset (Fin 0), s = ∅ := fun s => Subsingleton.elim _ _
  have hlabs0 : labs = fun _ => ∅ := funext fun i => hsub0 _
  subst hlabs0
  have hleY : ∀ (h : (∅ : Finset (Fin 0)) ⊆ ∅) (z : (Y.vertex ∅).carrier), Y.le h z = z := by
    intro h z
    rw [show Y.le h = Language.Embedding.refl K.τ _ from Y.le_refl _]
    rfl
  have hleX : ∀ (h : (∅ : Finset (Fin 0)) ⊆ ∅) (z : (X.vertex ∅).carrier), X.le h z = z := by
    intro h z
    rw [show X.le h = Language.Embedding.refl K.τ _ from X.le_refl _]
    rfl
  simp only [hleY]
  have hL : (∅ : Finset (Fin 0)) ∈ L := Y.admissible.empty_mem
  -- the point matroid of the root `Y_∅` (Theorem 10.5)
  set Mt := pointMatroid K D hD (Y.vertex ∅) (PY.copy ∅) (Y.inK ∅) (PY.copy_strong ∅)
    (zkf_card_le PY ∅) hls0 with hMt
  have hMind : ∀ S : Set (Y.vertex ∅).carrier, pointIndep D (Y.vertex ∅) (PY.copy ∅) S →
      Mt.Indep S := by
    intro S hS
    have hsubS := fun {A : Set (Y.vertex ∅).carrier} (hA : A ⊆ S) =>
      infra_10_5_indep_subset K D hD (Y.vertex ∅) (PY.copy ∅) (Y.inK ∅) (PY.copy_strong ∅)
        (zkf_card_le PY ∅) hls0 hA hS
    exact ⟨fun x hx => (pointIndep_singleton_iff D hD _ _ (Y.inK ∅) x).1
      (hsubS (Set.singleton_subset_iff.2 hx)), fun J hJ _ => hsubS hJ⟩
  -- the root piece of `Y` is independent
  have hPY : Mt.Indep (Y.piece ∅ hL) :=
    ⟨fun x hx => (pointIndep_singleton_iff D hD _ _ (Y.inK ∅) x).1
      (zkf_piece_indep K D hD hls0 PY hL {x} (Set.singleton_subset_iff.2 hx)
        (Set.finite_singleton x)),
     fun J hJ hJf => zkf_piece_indep K D hD hls0 PY hL J hJ hJf⟩
  obtain ⟨⟨extra, hdisj, hunion, hbmem⟩, hinj⟩ := hfr
  have hb : ∀ i, b i ∈ extra ∅ hL := hbmem
  set Bs := f.onVertex ∅ '' X.piece ∅ hL with hBs
  have hJsub : Set.range b ⊆ extra ∅ hL := Set.range_subset_iff.2 hb
  have hBsY : Bs ⊆ Y.piece ∅ hL := by
    rw [← hunion ∅ hL]; exact Set.subset_union_left
  have hBJ : Mt.Indep (Bs ∪ Set.range b) := hPY.subset (by
    rw [← hunion ∅ hL]; exact Set.union_subset_union_right _ hJsub)
  have hdBJ : Disjoint Bs (Set.range b) := (hdisj ∅ hL).mono_right hJsub
  refine ⟨fun x hx => ?_, fun F hF => ?_⟩
  · -- the fresh entries are points
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    have : b i ∈ Mt.E := hBJ.subset_ground (Or.inr ⟨i, rfl⟩)
    exact this
  -- the image of `F` lies in the closure of the image of `X`'s piece
  have hlow : X.lower ∅ ⊆ X.piece ∅ hL := by
    rintro x ⟨s, hs, hst, y, hy, rfl⟩
    obtain rfl := hsub0 s
    rw [hleX]; exact hy
  have hXpts : X.piece ∅ hL ⊆ {x | InPointSet D (X.vertex ∅) (PX.copy ∅) x} := fun x hx =>
    (pointIndep_singleton_iff D hD _ _ (X.inK ∅) x).1
      (zkf_piece_indep K D hD hls0 PX hL {x} (Set.singleton_subset_iff.2 hx)
        (Set.finite_singleton x))
  have hXcl : X.inP ∅ = pointClosure D (X.vertex ∅) (PX.copy ∅) (X.lower ∅) := by
    rw [X.span_lower]
    have : X.indep ∅ = pointIndep D (X.vertex ∅) (PX.copy ∅) :=
      funext fun S => propext (PX.indep_eq ∅ S)
    rw [this, pointClosureOf_pointIndep D hD _ _ (X.inK ∅)]
  have hfimg : f.onVertex ∅ '' X.lower ∅ ⊆ {x | InPointSet D (Y.vertex ∅) (PY.copy ∅) x} :=
    fun x hx => hPY.subset_ground (hBsY (Set.image_mono hlow hx))
  set Is : Set (Y.vertex ∅).carrier := {x | x ∈ F.map (f.onVertex ∅)} with hIs
  have hIcl : Is ⊆ Mt.closure Bs := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have haP : a ∈ X.inP ∅ := by
      rw [PX.inP_eq]; exact hF.inP a ha
    rw [hXcl] at haP
    have h1 := infra_pm_closure_map K D hD (X.vertex ∅) (PX.copy ∅) (X.inK ∅) (PX.copy_strong ∅)
      (zkf_card_le PX ∅) hls0 (Y.vertex ∅) (PY.copy ∅) (f.onVertex ∅) (Y.inK ∅)
      (PY.copy_strong ∅) (f.onVertex_strong ∅) (hf ∅) (hlow.trans hXpts) haP
    rw [← infra_pm_closure K D hD (Y.vertex ∅) (PY.copy ∅) (Y.inK ∅) (PY.copy_strong ∅)
      (zkf_card_le PY ∅) hls0 hfimg] at h1
    exact Mt.closure_subset_closure (Set.image_mono hlow) h1
  have hIind : Mt.Indep Is := by
    apply hMind
    have h0 : pointIndep D (X.vertex ∅) (PX.copy ∅) {a | a ∈ F} := ⟨F, hF, fun z => Iff.rfl⟩
    have h1 := (infra_pm_indep_map K D hD (X.vertex ∅) (PX.copy ∅) (X.inK ∅) (PX.copy_strong ∅)
      (zkf_card_le PX ∅) hls0 (Y.vertex ∅) (PY.copy ∅) (f.onVertex ∅) (Y.inK ∅)
      (PY.copy_strong ∅) (f.onVertex_strong ∅) (hf ∅) _).1 h0
    have he : f.onVertex ∅ '' {a | a ∈ F} = Is := by
      ext x; simp [hIs, List.mem_map]
    rwa [he] at h1
  -- skew transfer (matroid calculus)
  obtain ⟨hIJ, hdIJ⟩ := infra_pm_skew Mt hIind hIcl hBJ hdBJ
  have hfinIJ : (Is ∪ Set.range b).Finite :=
    (List.finite_toSet _).union (Set.finite_range b)
  obtain ⟨zs, hzs, hmz⟩ := hIJ.2 _ subset_rfl hfinIJ
  have hbinj : Function.Injective b := fun i j h =>
    hinj (congrArg (fun x => (⟨∅, x⟩ : Σ t : Finset (Fin 0), (Y.vertex t).carrier)) h)
  refine zkf_finiteIndependent_of_mem D hD hzs ?_ ?_
  · rw [List.nodup_append]
    refine ⟨hF.nodup.map (f.onVertex ∅).injective, List.nodup_ofFn.2 hbinj, ?_⟩
    intro a ha c hc hac
    subst hac
    exact Set.disjoint_left.1 hdIJ (show a ∈ Is from ha) (List.mem_ofFn.1 hc)
  · intro z
    rw [← hmz z, List.mem_append, List.mem_ofFn]
    rfl

end
end AEC
