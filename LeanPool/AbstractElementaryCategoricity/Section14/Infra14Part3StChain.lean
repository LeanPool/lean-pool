/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StInitial
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StSucc
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChRec
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChCofinal
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChVert
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChReqsize
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChInit
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChSucc
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChLimit
public import LeanPool.AbstractElementaryCategoricity.Section14.Infra14Part3StChCover

/-!
- result: Theorem 14.3 (Exact lifting at every larger cardinal)
- source: source/openai-tex/build/sections/14-cardinal-transfer.tex:210-216
- step: Let δ = cf(κ). We construct continuous chains of subsystems and compatible full system
  isomorphisms.
- excerpt: Let δ = cf(κ). Choose an increasing sequence $ (α_{i}: i < $ δ) of ordinals below κ,
  cofinal in κ, and fix enumerations of every growing vertex on each side by κ. We construct
  continuous chains of subsystems ... and compatible full system isomorphisms $ f_{i}: U_{i^{−}} ≃
  U_{i^{+}}. $

The transfinite construction (aec.tex 5256–5282). Assembly by recursion with history
(`infra_14_3_st_ch_rec`) along the index order of `infra_14_3_st_ch_cofinal` (type cf(κ)): an
initial index takes `infra_14_3_st_ch_init`, an index with a last predecessor
`infra_14_3_st_ch_succ`, a limit index `infra_14_3_st_ch_limit`; initial and successor indices i
request the enumeration values (`infra_14_3_st_ch_vert`) below α_i (`infra_14_3_st_ch_reqsize`),
limit indices request nothing; `infra_14_3_st_ch_cover` reads off the chain. REPAIR OF STUB
DECOMPOSITION (Dec 15): split into these stubs. The conclusion is the directed family of stages
covering every vertex of both systems (aec.tex 5284 "these unions are the two original systems"),
read off by `infra_14_3_st_final`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_14_3_st_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms)
    {γ : Cardinal.{u}} (hγ : ℵ₀ ≤ γ) (hls0 : ls K ≤ D.lam0) (hγ0 : D.lam0 < γ)
    (hγΔ : D.diagramBound ≤ γ)
    (hγbasis : ∀ M : PointedModel K D, K.Mem M.M → γ ≤ Model.card M.M →
      ∀ Q : Set M.M.carrier,
        (∀ F : Set M.M.carrier, F.Finite → F ⊆ Q → pointIndep D M.M M.copy F) →
        {x | InPointSet D M.M M.copy x} = PointClosureOf (pointIndep D M.M M.copy) Q →
        #Q = Model.card M.M)
    {κ : Cardinal.{u}} (hκ : γ < κ)
    (ih : ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
      (A : CardinalAssignment n L γ)
      (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
      (_hassign : ∀ s (hs : s ∈ L),
        X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
      (_hbelow : ∀ s, s ∈ L → A.kappa s < κ)
      (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
        BoundaryExtendsToTop PX PY h)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L)
    (A : CardinalAssignment n L γ)
    (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
    (hassign : ∀ s (hs : s ∈ L),
      X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
    (hmax : ∀ s, s ∈ L → A.kappa s ≤ κ) (hreach : ∃ s, s ∈ L ∧ A.kappa s = κ)
    (h : PrescribedBoundaryIso K X Y) (hpt : h.IsPointed PX PY) (htop : Finset.univ ∈ L)
    (HX : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (HY : ∀ s, s ∈ L → Set (Y.vertex s).carrier)
    (hcard : ∀ s (hs : s ∈ L), #(HX s hs) = A.kappa s ∧ #(HY s hs) = A.kappa s)
    (hspanX : ∀ t, X.inP t = PointClosureOf (X.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HX s hs ∧ X.le hst z = y})
    (hspanY : ∀ t, Y.inP t = PointClosureOf (Y.indep t)
      {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ HY s hs ∧ Y.le hst z = y})
    (hbasX : PX.IsBasisPartition HX) (hbasY : PY.IsBasisPartition HY)
    (hface : ∀ s (hs : s ∈ L) (ht : s ≠ Finset.univ),
      (h.onFace s ht).toEmbedding '' HX s hs = HY s hs) :
    ∃ (I : Type u) (_ : Nonempty I) (S : I → LiftStage D PX PY h HX HY A κ),
      (∀ i j, ∃ k, (S i).Le (S k) ∧ (S j).Le (S k)) ∧
      (∀ t (x : (X.vertex t).carrier), ∃ i y, (S i).intoX.onVertex t y = x) ∧
      ∀ t (y : (Y.vertex t).carrier), ∃ i z, (S i).intoY.onVertex t z = y := by
  have hκ0 : ℵ₀ < κ := hγ.trans_lt hκ
  obtain ⟨J, _, _, _, α, hα, hcof, hnomax, hIio⟩ := infra_14_3_st_ch_cofinal hκ0.le
  obtain ⟨hvX, hvY⟩ := infra_14_3_st_ch_vert K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih A X Y PX PY
    hmax hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface
  choose eX heX using hvX
  choose eY heY using hvY
  classical
  -- initial and successor indices request the segment below α_i; limit indices nothing
  let seg : J → Set κ.ord.ToType := fun i =>
    if (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i) then Set.Iio (α i) else ∅
  have hseg : ∀ i, seg i ⊆ Set.Iio (α i) := by
    intro i
    by_cases hc : (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i)
    · simp only [seg, hc, ↓reduceIte]; exact subset_rfl
    · simp only [seg, hc, ↓reduceIte]; exact Set.empty_subset _
  let reqX : J → ∀ t : Finset (Fin n), Set (X.vertex t).carrier := fun i t => eX t '' seg i
  let reqY : J → ∀ t : Finset (Fin n), Set (Y.vertex t).carrier := fun i t => eY t '' seg i
  have hsX : ∀ i, #(Σ t, {x // x ∈ reqX i t}) < κ := fun i =>
    infra_14_3_st_ch_reqsize hκ0 (fun t => (X.vertex t).carrier) eX (α i) (seg i) (hseg i)
  have hsY : ∀ i, #(Σ t, {x // x ∈ reqY i t}) < κ := fun i =>
    infra_14_3_st_ch_reqsize hκ0 (fun t => (Y.vertex t).carrier) eY (α i) (seg i) (hseg i)
  obtain ⟨Fs, hF⟩ := infra_14_3_st_ch_rec (σ := LiftStage D PX PY h HX HY A κ)
    (fun (i : J) c b => LiftStage.ChainStep c b (reqX i) (reqY i)) (fun i c hc => by
      by_cases hemp : ∀ k, ¬ k < i
      · have : IsEmpty {j // j < i} := ⟨fun x => hemp x.val x.property⟩
        exact infra_14_3_st_ch_init K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign hmax
          hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface (reqX i) (reqY i) (hsX i)
          (hsY i) {j // j < i} c
      · by_cases hmx : ∃ m : {j // j < i}, ∀ x : {j // j < i}, x ≤ m
        · obtain ⟨m, hm⟩ := hmx
          have hm' : ∀ x, (c x).Le (c m) := by
            intro x
            rcases (hm x).lt_or_eq with hlt | heq
            · exact (hc m).1 ⟨x.val, hlt⟩
            · rw [heq]; exact LiftStage.Le.refl _
          exact infra_14_3_st_ch_succ K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY hassign
            hmax
            hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface (reqX i) (reqY i) (hsX i)
            (hsY i) {j // j < i} c m hm' (hc m).2.2.2.1
        · have hne : ∃ k, k < i := by
            by_contra hn
            exact hemp fun k hk => hn ⟨k, hk⟩
          obtain ⟨k0, hk0⟩ := hne
          have : Nonempty {j // j < i} := ⟨⟨k0, hk0⟩⟩
          have hnot : ¬ ((∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i)) := by
            rintro (⟨j, hj, hjk⟩ | h')
            · exact hmx ⟨⟨j, hj⟩, fun x => hjk x.val x.property⟩
            · exact hemp h'
          have hrX : reqX i = fun _ => ∅ := funext fun t => by
            simp only [reqX, seg, hnot, ↓reduceIte, Set.image_empty]
          have hrY : reqY i = fun _ => ∅ := funext fun t => by
            simp only [reqY, seg, hnot, ↓reduceIte, Set.image_empty]
          rw [hrX, hrY]
          refine infra_14_3_st_ch_limit K D hD hγ hls0 hγ0 hγΔ hγbasis hκ ih hL A X Y PX PY
            hassign hmax
            hreach h hpt htop HX HY hcard hspanX hspanY hbasX hbasY hface {j // j < i} (hIio i) c
            (fun x y hxy => ?_) (fun x => (hc x).2.2.2.1) (fun x => ?_)
          · rcases hxy.lt_or_eq with hlt | heq
            · exact (hc y).1 ⟨x.val, hlt⟩
            · rw [heq]; exact LiftStage.Le.refl _
          · exact LiftStage.UniformOver.of_reindex
              (c := fun y : {k : J // k < x.val} => c ⟨y.val, y.property.trans x.property⟩)
              (c' := fun y : {y // y < x} => c y.val) (b := c x)
              (fun y => ⟨⟨⟨y.val, y.property.trans x.property⟩, y.property⟩, rfl⟩)
              (fun y => ⟨⟨y.val.val, y.property⟩, rfl⟩)
              (hc x).2.2.2.2)
  have hle : ∀ i j, i ≤ j → (Fs i).Le (Fs j) := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact (hF j).1 ⟨i, hlt⟩
    · rw [heq]; exact LiftStage.Le.refl _
  have hreqX' : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eX t a ∈ Set.range ((Fs i).intoX.onVertex t) := by
    intro i hi t a ha
    refine (hF i).2.1 t _ ⟨a, ?_, rfl⟩
    have hc : (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i) := Or.inl hi
    simp only [seg, hc, ↓reduceIte]
    exact ha
  have hreqY' : ∀ i, (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) → ∀ t a, a < α i →
      eY t a ∈ Set.range ((Fs i).intoY.onVertex t) := by
    intro i hi t a ha
    refine (hF i).2.2.1 t _ ⟨a, ?_, rfl⟩
    have hc : (∃ j, j < i ∧ ∀ k, k < i → k ≤ j) ∨ (∀ k, ¬ k < i) := Or.inl hi
    simp only [seg, hc, ↓reduceIte]
    exact ha
  obtain ⟨hdir, hcX, hcY⟩ :=
    infra_14_3_st_ch_cover J hnomax α hα hcof eX eY heX heY Fs hle hreqX' hreqY'
  exact ⟨J, inferInstance, Fs, hdir, hcX, hcY⟩

end
end AEC
