/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma115
public import LeanPool.AbstractElementaryCategoricity.Section11.PointBasis
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Split
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Maps

/-!
- result: Lemma 11.5 (Structural properties and the last-axis description), last-axis description,
  arrow to system: the glued system is pointed
- excerpt: aec.tex 4372 "use X and Y as the two layers"; the copies of M₀ are those of X and Y
  (Definition 11.1, 4332; the arrow is pointed, 4338).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Transport of the point set and of finite independence along an isomorphism over `M₀`. -/
theorem glue_pointed_equiv {K : AbstractElementaryClass.{u}}
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {A B : Model K.τ} (e : A.carrier ≃[K.τ] B.carrier)
    (cA : Language.Embedding K.τ D.M0.carrier A.carrier)
    (cB : Language.Embedding K.τ D.M0.carrier B.carrier) (hA : K.Mem A) (hB : K.Mem B)
    (hcA : K.Strong cA) (hcomp : e.toEmbedding.comp cA = cB) (hcard : D.lam0 ≤ Model.card A)
    (inPA : Set A.carrier) (inPB : Set B.carrier) (indepA : Set A.carrier → Prop)
    (indepB : Set B.carrier → Prop) (h1 : inPA = {x | InPointSet D A cA x})
    (h2 : ∀ S, indepA S ↔ pointIndep D A cA S) (hB1 : inPB = e '' inPA)
    (hB2 : ∀ S, indepB (e '' S) ↔ indepA S) :
    inPB = {x | InPointSet D B cB x} ∧ ∀ S, indepB S ↔ pointIndep D B cB S := by
  have hs : K.Strong e.toEmbedding := strong_of_equiv K e hA
  have hmap := pointIndep_map_iff K D hD A B cA cB e.toEmbedding hA hB hcA hs hcomp hcard hls0
  refine ⟨?_, fun S => ?_⟩
  · ext x
    rw [hB1, h1]
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have : z = y := e.injective hzx
      subst this
      rw [← pointIndep_singleton_iff D hD B cB hB, ← pointIndep_singleton_iff D hD A cA hA] at *
      have := (hmap {z}).mp hz
      simpa using this
    · intro hx
      refine ⟨y, ?_, rfl⟩
      rw [← pointIndep_singleton_iff D hD A cA hA]
      rw [← pointIndep_singleton_iff D hD B cB hB] at hx
      have := (hmap {y}).mpr (by simpa using hx)
      exact this
  · have hS : S = e '' (e ⁻¹' S) := (Set.image_preimage_eq S e.surjective).symm
    rw [hS, hB2, h2, hmap]
    rfl

/-- The glued system is pointed, with the copies of `X` on the lower layer (aec.tex 4372).
REPAIR OF STUB DECOMPOSITION (Dec 15): stated without a uniform level (the former hypotheses
`X.UniformAt μ`, `Y.UniformAt μ`, `#C_s = μ` and `Z.UniformAt μ` were not used); Theorem 14.3 glues
non-uniform layers (`infra_14_3_st_glue`). -/
theorem infra_11_5_glue_pointed (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (Q : Set (Finset (Fin n))) (hQ : Q ⊆ L) (_hQu : UpwardClosed L Q)
    (X Y : GeometricSystem K n L)
    (f : GeometricArrow K X Y) (C : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hC : IsPieceExtension f C)
    (_hCn : ∀ s (hs : s ∈ L), s ∉ Q → C s hs = ∅)
    (PX : X.IsPointed D) (PY : Y.IsPointed D) (hfP : f.IsPointed PX PY)
    (Z : GeometricSystem K (n + 1) (extendFamily n L Q))
    (a : ∀ s, (X.vertex s).carrier ≃[K.τ] (Z.vertex (castUp n s)).carrier)
    (b : ∀ s, (Y.vertex s).carrier ≃[K.τ] (Z.vertex (withLast n s)).carrier)
    (hZ :
      (∀ {s t} (h : s ⊆ t) x, a t (X.le h x) = Z.le (castUp_mono h) (a s x)) ∧
      (∀ {s t} (h : s ⊆ t) y, b t (Y.le h y) = Z.le (withLast_mono h) (b s y)) ∧
      (∀ s x, b s (f.onVertex s x) = Z.layerMap hL hQ s (a s x)) ∧
      (∀ s (S : Set (X.vertex s).carrier), Z.indep (castUp n s) (a s '' S) ↔ X.indep s S) ∧
      (∀ s (S : Set (Y.vertex s).carrier), Z.indep (withLast n s) (b s '' S) ↔ Y.indep s S) ∧
      (∀ s, Z.inP (castUp n s) = a s '' X.inP s) ∧
      (∀ s, Z.inP (withLast n s) = b s '' Y.inP s) ∧
      (∀ s (hs : s ∈ L), a s '' X.piece s hs =
        Z.piece (castUp n s) (castUp_mem_extendFamily hs)) ∧
      (∀ s (hs : s ∈ L), b s '' C s hs = Z.upperComplement s hs)) :
    ∃ PZ : Z.IsPointed D, ∀ s c, a s (PX.copy s c) = PZ.copy (castUp n s) c := by
  classical
  have hcA : ∀ s, D.lam0 ≤ Model.card (X.vertex s) := fun s => by
    have := Cardinal.mk_le_of_injective (PX.copy s).injective
    rw [← D.card_eq]; exact this
  have hcB : ∀ s, D.lam0 ≤ Model.card (Y.vertex s) := fun s => by
    have := Cardinal.mk_le_of_injective (PY.copy s).injective
    rw [← D.card_eq]; exact this
  obtain ⟨hZle, hZleY, hZlay, hZindX, hZindY, hZinPX, hZinPY, hZpX, hZpC⟩ := hZ
  have hsubU : ∀ t : Finset (Fin (n + 1)), castUp n (∅ : Finset (Fin n)) ⊆ t := fun t => by
    intro i hi; simp [castUp] at hi
  have LL : ∀ {a b c : Finset (Fin (n + 1))} (h1 : a ⊆ b) (h2 : b ⊆ c) (h3 : a ⊆ c)
      (x : (Z.vertex a).carrier), Z.le h2 (Z.le h1 x) = Z.le h3 x := fun h1 h2 h3 x =>
    infra_11_5_le_le Z h1 h2 h3 x
  have haS : ∀ s, K.Strong (a s).toEmbedding := fun s => strong_of_equiv K (a s) (X.inK s)
  have hbS : ∀ s, K.Strong (b s).toEmbedding := fun s => strong_of_equiv K (b s) (Y.inK s)
  let copy0 : Language.Embedding K.τ D.M0.carrier (Z.vertex (castUp n (∅ : Finset (Fin
    n)))).carrier :=
    (a ∅).toEmbedding.comp (PX.copy ∅)
  have hcopy0S : K.Strong copy0 := K.strong_trans _ _ (PX.copy_strong ∅) (haS ∅)
  have hdelta0 : D.Delta (Z.vertex (castUp n (∅ : Finset (Fin n)))) copy0 :=
    D.Delta_strong (X.vertex ∅) _ (PX.copy ∅) (a ∅).toEmbedding (X.inK ∅) (Z.inK _) (haS ∅)
      (PX.copy_delta ∅)
  have hdiag0 : D.HasDiagram (Z.vertex (castUp n (∅ : Finset (Fin n)))) copy0 :=
    D.HasDiagram_strong (X.vertex ∅) _ (PX.copy ∅) (a ∅).toEmbedding (X.inK ∅) (Z.inK _) (haS ∅)
      PX.root_diagram
  let cz : ∀ t, Language.Embedding K.τ D.M0.carrier (Z.vertex t).carrier :=
    fun t => (Z.le (hsubU t)).comp copy0
  have hczC : ∀ s, (a s).toEmbedding.comp (PX.copy s) = cz (castUp n s) := by
    intro s
    ext c
    have h1 := hZle (Finset.empty_subset s) (PX.copy ∅ c)
    have h2 : X.le (Finset.empty_subset s) (PX.copy ∅ c) = PX.copy s c :=
      DFunLike.congr_fun (PX.copy_comm (Finset.empty_subset s)) c
    rw [h2] at h1
    exact h1
  have hczL : ∀ s, (b s).toEmbedding.comp (PY.copy s) = cz (withLast n s) := by
    intro s
    ext c
    have h1 : PY.copy s c = f.onVertex s (PX.copy s c) :=
      (DFunLike.congr_fun (hfP s) c).symm
    have h2 := hZlay s (PX.copy s c)
    have h3 : a s (PX.copy s c) = cz (castUp n s) c := DFunLike.congr_fun (hczC s) c
    change b s (PY.copy s c) = Z.le (hsubU (withLast n s)) (copy0 c)
    rw [h1, h2, h3]
    exact LL _ _ _ _
  have hv : ∀ t, Z.inP t = {x | InPointSet D (Z.vertex t) (cz t) x} ∧
      ∀ S, Z.indep t S ↔ pointIndep D (Z.vertex t) (cz t) S := by
    intro t
    rcases infra_11_5_label_rep t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact glue_pointed_equiv D hD hls0 (a s) (PX.copy s) (cz (castUp n s)) (X.inK s) (Z.inK _)
        (PX.copy_strong s) (hczC s) (hcA s) (X.inP s) (Z.inP (castUp n s)) (X.indep s)
        (Z.indep (castUp n s)) (PX.inP_eq s) (fun S => PX.indep_eq s S) (hZinPX s)
        (fun S => hZindX s S)
    · exact glue_pointed_equiv D hD hls0 (b s) (PY.copy s) (cz (withLast n s)) (Y.inK s) (Z.inK _)
        (PY.copy_strong s) (hczL s) (hcB s) (Y.inP s) (Z.inP (withLast n s)) (Y.indep s)
        (Z.indep (withLast n s)) (PY.inP_eq s) (fun S => PY.indep_eq s S) (hZinPY s)
        (fun S => hZindY s S)
  let ψ : Language.Embedding K.τ (Y.vertex Finset.univ).carrier
      (Z.vertex (Finset.univ : Finset (Fin (n + 1)))).carrier :=
    (Z.le (Finset.subset_univ (withLast n (Finset.univ : Finset (Fin n))))).comp
      (b Finset.univ).toEmbedding
  have hψS : K.Strong ψ := K.strong_trans _ _ (hbS _) (Z.le_strong _)
  have hψc : ψ.comp (PY.copy Finset.univ) = cz Finset.univ := by
    ext c
    have h1 : b Finset.univ (PY.copy Finset.univ c) = cz (withLast n Finset.univ) c :=
      DFunLike.congr_fun (hczL Finset.univ) c
    change Z.le _ (b Finset.univ (PY.copy Finset.univ c)) = Z.le (hsubU _) (copy0 c)
    rw [h1]
    exact LL _ _ _ _
  have hmapψ := pointIndep_map_iff K D hD (Y.vertex Finset.univ) _ (PY.copy Finset.univ)
    (cz Finset.univ) ψ (Y.inK _) (Z.inK _) (PY.copy_strong _) hψS hψc (hcB _) hls0
  have M2 : ∀ s y, ψ (Y.le (Finset.subset_univ s) y) =
      Z.le (Finset.subset_univ (withLast n s)) (b s y) := by
    intro s y
    change Z.le _ (b Finset.univ (Y.le (Finset.subset_univ s) y)) = _
    rw [hZleY (Finset.subset_univ s) y]
    exact LL _ _ _ _
  have M1 : ∀ s x, ψ (Y.le (Finset.subset_univ s) (f.onVertex s x)) =
      Z.le (Finset.subset_univ (castUp n s)) (a s x) := by
    intro s x
    rw [M2]
    have h := hZlay s x
    change b s (f.onVertex s x) = Z.le (castUp_subset_withLast s) (a s x) at h
    rw [h]
    exact LL _ _ _ _
  have hYP : ∀ s (hs : s ∈ L), Y.piece s hs = f.onVertex s '' X.piece s hs ∪ C s hs :=
    fun s hs => ((hC s hs).2).symm
  have key : ∀ s (hs : s ∈ L) t (ht : t ∈ L), s ≠ t → ∀ y ∈ Y.piece s hs, ∀ y' ∈ Y.piece t ht,
      Y.le (Finset.subset_univ t) y' = Y.le (Finset.subset_univ s) y → False :=
    fun s hs t ht hne y hy y' hy' h =>
      Set.disjoint_left.mp (PY.piece_disjoint s hs t ht hne) ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
  -- representation of the pieces of `Z` in the top vertex through `Y`
  have repC : ∀ s (hs : s ∈ L) z, z ∈ Z.piece (castUp n s) (castUp_mem_extendFamily hs) →
      ∃ x ∈ X.piece s hs, Z.le (Finset.subset_univ (castUp n s)) z =
        ψ (Y.le (Finset.subset_univ s) (f.onVertex s x)) := by
    intro s hs z hz
    have : z ∈ a s '' X.piece s hs := by rw [hZpX s hs]; exact hz
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hx, (M1 s x).symm⟩
  have repL : ∀ s (hq : s ∈ Q) z, z ∈ Z.piece (withLast n s) (withLast_mem_extendFamily hq) →
      ∃ c ∈ C s (hQ hq), Z.le (Finset.subset_univ (withLast n s)) z =
        ψ (Y.le (Finset.subset_univ s) c) := by
    intro s hq z hz
    have : z ∈ b s '' C s (hQ hq) := by rw [hZpC s (hQ hq)]; exact ⟨hq, hz⟩
    obtain ⟨c, hc, rfl⟩ := this
    exact ⟨c, hc, (M2 s c).symm⟩
  have hYfx : ∀ s (hs : s ∈ L) x, x ∈ X.piece s hs → f.onVertex s x ∈ Y.piece s hs :=
    fun s hs x hx => by rw [hYP s hs]; exact Or.inl ⟨x, hx, rfl⟩
  have hYc : ∀ s (hs : s ∈ L) c, c ∈ C s hs → c ∈ Y.piece s hs :=
    fun s hs c hc => by rw [hYP s hs]; exact Or.inr hc
  have hcu : ∀ {s t : Finset (Fin n)}, castUp n s ≠ castUp n t → s ≠ t :=
    fun h e => h (e ▸ rfl)
  have hwl : ∀ {s t : Finset (Fin n)}, withLast n s ≠ withLast n t → s ≠ t :=
    fun h e => h (e ▸ rfl)
  refine ⟨{ copy := cz
            copy_strong := fun t => K.strong_trans _ _ hcopy0S (Z.le_strong _)
            copy_delta := fun t => D.Delta_strong _ _ copy0 (Z.le (hsubU t)) (Z.inK _) (Z.inK _)
              (Z.le_strong _) hdelta0
            root_diagram := D.HasDiagram_strong _ _ copy0 (Z.le (hsubU ∅)) (Z.inK _) (Z.inK _)
              (Z.le_strong _) hdiag0
            copy_comm := fun {s t} h => by
              ext c
              exact infra_11_5_le_le Z (hsubU s) h (hsubU t) _
            inP_eq := fun t => (hv t).1
            indep_eq := fun t S => (hv t).2 S
            piece_disjoint := ?_
            piece_indep := ?_ }, fun s c => DFunLike.congr_fun (hczC s) c⟩
  · intro u hu w hw huw
    rw [Set.disjoint_left]
    rintro v ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
    rcases mem_extendFamily.mp hu with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩ <;>
      rcases mem_extendFamily.mp hw with ⟨t, ht, rfl⟩ | ⟨t, hq', rfl⟩
    · obtain ⟨x, hx, hz1⟩ := repC s hs z hz
      obtain ⟨x', hx', hz2⟩ := repC t ht z' hz'
      rw [hz1, hz2] at hzz
      exact key s hs t ht (hcu huw) _ (hYfx s hs x hx) _ (hYfx t ht x' hx')
        (ψ.injective hzz)
    · obtain ⟨x, hx, hz1⟩ := repC s hs z hz
      obtain ⟨c, hc, hz2⟩ := repL t hq' z' hz'
      rw [hz1, hz2] at hzz
      have hY := ψ.injective hzz
      by_cases hst : s = t
      · subst hst
        have := (Y.le _).injective hY
        exact Set.disjoint_left.mp (hC s hs).1 ⟨x, hx, this.symm⟩ hc
      · exact key s hs t (hQ hq') hst _ (hYfx s hs x hx) _ (hYc t (hQ hq') c hc) hY
    · obtain ⟨c, hc, hz1⟩ := repL s hq z hz
      obtain ⟨x', hx', hz2⟩ := repC t ht z' hz'
      rw [hz1, hz2] at hzz
      have hY := ψ.injective hzz
      by_cases hst : s = t
      · subst hst
        have := (Y.le _).injective hY
        exact Set.disjoint_left.mp (hC s ht).1 ⟨x', hx', this⟩ hc
      · exact key s (hQ hq) t ht hst _ (hYc s (hQ hq) c hc) _ (hYfx t ht x' hx') hY
    · obtain ⟨c, hc, hz1⟩ := repL s hq z hz
      obtain ⟨c', hc', hz2⟩ := repL t hq' z' hz'
      rw [hz1, hz2] at hzz
      exact key s (hQ hq) t (hQ hq') (hwl huw) _ (hYc s (hQ hq) c hc) _ (hYc t (hQ hq') c' hc')
        (ψ.injective hzz)
  · intro F hF hsub
    let YP : Set (Y.vertex Finset.univ).carrier :=
      {y | ∃ s, ∃ hs : s ∈ L, ∃ z, z ∈ Y.piece s hs ∧ Y.le (Finset.subset_univ s) z = y}
    let F' : Set (Y.vertex Finset.univ).carrier := ψ ⁻¹' F ∩ YP
    have hF'fin : F'.Finite := (hF.preimage ψ.injective.injOn).subset Set.inter_subset_left
    have hF'sub : F' ⊆ YP := Set.inter_subset_right
    have hind := PY.piece_indep F' hF'fin hF'sub
    have himg : ψ '' F' = F := by
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy.1
      · intro hv
        obtain ⟨u, hu, z, hz, rfl⟩ := hsub hv
        rcases mem_extendFamily.mp hu with ⟨s, hs, rfl⟩ | ⟨s, hq, rfl⟩
        · obtain ⟨x, hx, hz1⟩ := repC s hs z hz
          refine ⟨Y.le (Finset.subset_univ s) (f.onVertex s x), ⟨?_, ?_⟩, hz1.symm⟩
          · change ψ _ ∈ F
            rw [← hz1]; exact hv
          · exact ⟨s, hs, _, hYfx s hs x hx, rfl⟩
        · obtain ⟨c, hc, hz1⟩ := repL s hq z hz
          refine ⟨Y.le (Finset.subset_univ s) c, ⟨?_, ?_⟩, hz1.symm⟩
          · change ψ _ ∈ F
            rw [← hz1]; exact hv
          · exact ⟨s, hQ hq, c, hYc s (hQ hq) c hc, rfl⟩
    rw [← himg]
    exact (hmapψ F').mp hind

end
end AEC
