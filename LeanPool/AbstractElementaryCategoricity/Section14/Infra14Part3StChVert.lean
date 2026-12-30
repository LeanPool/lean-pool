/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.LiftStage
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part2SuSmall

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: fix enumerations of every growing vertex on each side by κ
- excerpt: Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ, cofinal in κ, and
  fix enumerations of every growing vertex on each side by κ.

Every vertex of the two systems has an enumeration by κ (aec.tex 5256): its size is at most κ (by
the basis condition at γ, the vertex is the closure of finitely many pieces of size at most κ, or
it is smaller than γ). Stated for all vertices; the retained ones are smaller. REPAIR OF STUB
DECOMPOSITION: piece of `infra_14_3_st_chain`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_ch_vert (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (_hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (_ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))}
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (_hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (_hpt : h.IsPointed PX PY) (_htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (_hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) :
    (∀ t, ∃ e : κ.ord.ToType → (X.vertex t).carrier, Function.Surjective e) ∧
      ∀ t, ∃ e : κ.ord.ToType → (Y.vertex t).carrier, Function.Surjective e := by
  classical
  have hM0 : Nonempty D.M0.carrier := by
    have h1 : ℵ₀ ≤ Model.card D.M0 := D.card_eq ▸ ((isLSBound_ls K).1.trans hls0)
    exact Cardinal.mk_ne_zero_iff.mp (lt_of_lt_of_le aleph0_pos h1).ne'
  have key : ∀ (Z : GeometricSystem K n L) (PZ : Z.IsPointed D)
      (HZ : ∀ s, s ∈ L → Set (Z.vertex s).carrier)
      (hcZ : ∀ s (hs : s ∈ L), #(HZ s hs) = A.kappa s)
      (hspZ : ∀ t, Z.inP t = PointClosureOf (Z.indep t)
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HZ s hs ∧ Z.le hst z = y})
      (hbZ : PZ.IsBasisPartition HZ) (t : Finset (Fin n)),
      ∃ e : κ.ord.ToType → (Z.vertex t).carrier, Function.Surjective e := by
    intro Z PZ HZ hcZ hspZ hbZ t
    have : Nonempty (Z.vertex t).carrier := ⟨PZ.copy t (Classical.arbitrary _)⟩
    have hle : Model.card (Z.vertex t) ≤ κ := by
      by_cases hγt : γ ≤ Model.card (Z.vertex t)
      swap
      · exact (le_of_lt (not_le.1 hγt)).trans hκ.le
      let Q : Set (Z.vertex t).carrier :=
        {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HZ s hs ∧ Z.le hst z = y}
      have hZmem : K.Mem (Z.vertex t) := Z.inK t
      have hcardt : D.lam0 ≤ Model.card (Z.vertex t) := hγ0.le.trans hγt
      let PM : PointedModel K D := ⟨Z.vertex t, PZ.copy t, PZ.copy_strong t, PZ.copy_delta t⟩
      have hQind : ∀ F : Set (Z.vertex t).carrier, F.Finite → F ⊆ Q →
          pointIndep D (Z.vertex t) (PZ.copy t) F := by
        intro F hF hFQ
        refine (infra_pm_indep_map K D hD (Z.vertex t) (PZ.copy t) hZmem (PZ.copy_strong t) hcardt
          hls0 (Z.vertex Finset.univ) (PZ.copy Finset.univ) (Z.le (Finset.subset_univ t))
          (Z.inK _) (PZ.copy_strong _) (Z.le_strong _) (PZ.copy_comm _) F).2 ?_
        refine hbZ.2 _ (hF.image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨s, hs, hst, z, hz, rfl⟩ := hFQ hy
        exact ⟨s, hs, z, hz, congrArg (fun e => e z) (Z.le_trans hst (Finset.subset_univ t))⟩
      have hind : Z.indep t = pointIndep D (Z.vertex t) (PZ.copy t) :=
        funext fun S => propext (PZ.indep_eq t S)
      have hspan : {x | InPointSet D (Z.vertex t) (PZ.copy t) x} =
          PointClosureOf (pointIndep D (Z.vertex t) (PZ.copy t)) Q := by
        rw [← PZ.inP_eq t, hspZ t, hind]
      have hQ : #Q = Model.card (Z.vertex t) := hγbasis PM hZmem hγt Q hQind hspan
      rw [← hQ]
      refine (mk_le_of_surjective (f := fun p : Σ s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L},
          HZ s.val s.property.2 =>
            (⟨Z.le p.1.property.1 p.2.val, p.1.val, p.1.property.2, p.1.property.1,
              p.2.val, p.2.property, rfl⟩ : Q))
          ?_).trans
            (su_card_sigma (fun s : {s : Finset (Fin n) // s ⊆ t ∧ s ∈ L} =>
              HZ s.val s.property.2)
              (hγ.trans hκ.le) fun s => (hcZ s.val s.property.2).le.trans
                (hmax s.val s.property.2))
      rintro ⟨_, s, hs, hst, z, hz, rfl⟩
      exact ⟨⟨⟨s, hst, hs⟩, z, hz⟩, rfl⟩
    have hle' : #(Z.vertex t).carrier ≤ #κ.ord.ToType := by
      rw [mk_ord_toType]; exact hle
    obtain ⟨f⟩ := hle'
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  exact ⟨key X PX HX (fun s hs => (hcard s hs).1) hspanX hbasX,
    key Y PY HY (fun s hs => (hcard s hs).2) hspanY hbasY⟩

end
end AEC
