/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Claim1110Pos
public import LeanPool.AbstractElementaryCategoricity.Section11.Theorem119
public import LeanPool.AbstractElementaryCategoricity.Section11.GLComplementaryRank
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10LiMatch
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10LiRoot
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part11TypeBridge

/-!
- result: Claim 11.10 (Uniqueness of finite fresh types)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:645-659
- step: leaf isomorphism W ≃ U carrying the marked coordinates to the reserved ones.
- excerpt: aec.tex 4500 "For a leaf W, its root marked coordinates and those in U are independent
  over P(X_∅). Both full root complements have size µ, and the prescribed match uses fewer than µ
  coordinates. Extend that match to a bijection of root complements. The already proved second
  assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅ carrying all root marked
  coordinates correctly. At nonroot labels extend the prescribed matches of marked coordinates to
  bijections of the full pieces, whose sizes are µ. The first assertion for the present shape
  extends these maps and the root isomorphism to an isomorphism W ≃ U. The old nonroot pieces of X
  need not be fixed in this step."
- note: interpretation, not a repair (Dec 8): "the already proved second assertion for zero axes"
  is the hypothesis `hamal0` (Theorem 11.9(2) at zero axes, established before the positive-axis
  stage of the induction, 4549-4557), as `hext` is the first assertion for the shape (4553). The
  isomorphism is returned as a permitted scheme arrow (`GLSchemeBase.arrow_exists`,
  `permitted_iff`).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Leaf isomorphism (aec.tex 4500). Two root-rich extensions `V`, `U` of `X` at `μ` with
jointly fresh lists `mV`, `mU` of fewer than `μ` coordinates with the same labels: some permitted
scheme arrow `V → U` carries `mV` to `mU`. -/
theorem infra_11_10_tb_leaf_iso (K : AbstractElementaryClass.{u})
    {S : SystemShape.{u}} (W : WorkingScheme K S) (hpack : IsWorkingPackage W)
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))}
    (hL : Admissible n L) (_hn : n ≠ 0) (Gb : GLSchemeBase W D n L) {μ : Cardinal.{u}}
    (hμ : μ ∈ W.eligible) (_hSL : μ.IsStrongLimit) (hext : ClassifyExtend D n L μ)
    (hamal0 : ClassifyAmalgam D 0 ({∅} : Set (Finset (Fin 0))) μ)
    (X V U : W.Object μ hμ) (gV : GeometricArrow K (Gb.G X) (Gb.G V))
    (gU : GeometricArrow K (Gb.G X) (Gb.G U))
    (hpV : gV.IsPointed (Gb.P X) (Gb.P V)) (hpU : gU.IsPointed (Gb.P X) (Gb.P U))
    (hrV : gV.RootRich μ) (hrU : gU.RootRich μ)
    {ι : Type u} (hι : #ι < μ) (lab : ι → Finset (Fin n)) (hlab : ∀ i, lab i ∈ L)
    (mV : ∀ i, ((Gb.G V).vertex (lab i)).carrier) (mU : ∀ i, ((Gb.G U).vertex (lab i)).carrier)
    (hfV : JointlyFreshIndexed gV lab hlab mV) (hfU : JointlyFreshIndexed gU lab hlab mU) :
    ∃ φ : SystemArrow K S (W.asSystem hμ V) (W.asSystem hμ U), W.permitted (X := V) (Y := U) φ ∧
      ∀ i, φ.mapOcc ((Gb.F V).toOccurrence (⟨lab i, hlab i, mV i⟩ : Coordinate (Gb.G V))) =
        (Gb.F U).toOccurrence (⟨lab i, hlab i, mU i⟩ : Coordinate (Gb.G U)) := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- "The already proved second assertion for zero axes gives an isomorphism W_∅ ≃ U_∅ over X_∅
  -- carrying all root marked coordinates correctly."
  obtain ⟨e0, he0c, -, he0m⟩ := infra_11_10_li_root K W hpack D hD hls0 hL Gb hμ hamal0 X V U gV gU
    hpV hpU hrV hrU hι lab hlab mV mU hfV hfU
  have memV : ∀ i, mV i ∈ (Gb.G V).piece (lab i) (hlab i) := by
    intro i; obtain ⟨⟨extra, -, hun, hin⟩, -⟩ := hfV; rw [← hun]; exact Or.inr (hin i)
  have memU : ∀ i, mU i ∈ (Gb.G U).piece (lab i) (hlab i) := by
    intro i; obtain ⟨⟨extra, -, hun, hin⟩, -⟩ := hfU; rw [← hun]; exact Or.inr (hin i)
  have cast_mem : ∀ {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t) (hs : s ∈ L)
      (ht : t ∈ L) (x : (Y.vertex s).carrier), x ∈ Y.piece s hs →
        castCarrier h x ∈ Y.piece t ht := by
    intro Y s t h; subst h; intro hs ht x hx; exact hx
  have sig_cast : ∀ {Y : GeometricSystem K n L} {s t : Finset (Fin n)} (h : s = t)
      (x : (Y.vertex s).carrier),
      (⟨t, castCarrier h x⟩ : Σ r, (Y.vertex r).carrier) = ⟨s, x⟩ := by
    intro Y s t h; subst h; intro x; rfl
  have cast_map : ∀ (φ : ∀ t, ((Gb.G V).vertex t).carrier → ((Gb.G U).vertex t).carrier)
      {s t : Finset (Fin n)} (h : s = t) (x : ((Gb.G V).vertex s).carrier)
      (y : ((Gb.G U).vertex s).carrier), φ t (castCarrier h x) = castCarrier h y → φ s x = y := by
    intro φ s t h; subst h; intro x y hxy; exact hxy
  have card_piece : ∀ (Y : W.Object μ hμ) s (hs : s ∈ L), #((Gb.G Y).piece s hs) = μ :=
    fun Y s hs => ((Gb.G Y).piece_card s hs).trans ((Gb.uniform μ hμ Y).2 s hs)
  -- "At nonroot labels extend the prescribed matches of marked coordinates to bijections of the
  -- full pieces, whose sizes are µ."
  have hm : ∀ s (hs : s ∈ L), ∃ e : (Gb.G V).piece s hs ≃ (Gb.G U).piece s hs,
      ∀ j : {j // lab j = s},
        (e ⟨castCarrier j.property (mV j.val), cast_mem j.property _ hs _ (memV j.val)⟩ :
        ((Gb.G U).vertex s).carrier) = castCarrier j.property (mU j.val) := by
    intro s hs
    refine infra_11_10_li_match hinf _ _ (card_piece V s hs) (card_piece U s hs)
      ((mk_subtype_le _).trans_lt hι) (fun j => castCarrier j.property (mV j.val))
      (fun j => castCarrier j.property (mU j.val))
        (fun j => cast_mem j.property _ hs _ (memV j.val))
      (fun j => cast_mem j.property _ hs _ (memU j.val)) ?_ ?_
    · intro j k hjk
      apply Subtype.ext
      apply hfV.2
      have := congrArg (fun z => (⟨s, z⟩ : Σ r, ((Gb.G V).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
    · intro j k hjk
      apply Subtype.ext
      apply hfU.2
      have := congrArg (fun z => (⟨s, z⟩ : Σ r, ((Gb.G U).vertex r).carrier)) hjk
      simpa only [sig_cast] using this
  choose e he using hm
  -- "The first assertion for the present shape extends these maps and the root isomorphism to an
  -- isomorphism W ≃ U."
  obtain ⟨f, -, hroot, hpc⟩ := hext (Gb.G V) (Gb.G U) (Gb.P V) (Gb.P U) (Gb.uniform μ hμ V)
    (Gb.uniform μ hμ U) e0 he0c (fun s hs _ => e s hs)
  obtain ⟨sf, hag⟩ := Gb.arrow_exists μ μ hμ hμ V U f
  refine ⟨sf, (Gb.permitted_iff μ μ hμ hμ V U sf).2 ⟨f, hag⟩, fun i => ?_⟩
  refine (infra_11_11_occ_map (Gb.F V) (Gb.F U) sf (fun t => f.onVertex t) hag
    ⟨lab i, hlab i, mV i⟩).trans ?_
  have key : f.onVertex (lab i) (mV i) = mU i := by
    by_cases h0 : lab i = ∅
    · refine cast_map (fun t => f.onVertex t) h0 _ _ ?_
      have := he0m i h0
      rw [← hroot] at this
      exact this
    · exact (hpc (lab i) (hlab i) h0 ⟨mV i, memV i⟩).trans (he (lab i) (hlab i) ⟨i, rfl⟩)
  simp only [key]

end
end AEC
