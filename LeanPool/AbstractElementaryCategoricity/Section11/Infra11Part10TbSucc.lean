/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbTransport
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbFreshStack
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbLeRefl

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:623-626
- step: the successor step: pass the level η by the child for b η.
- excerpt: aec.tex 4494 "Transport the two witness extensions along this isomorphism to form the
  children of V. Their marked tuples are fresh over V, and their diagrams with f have the two
  specified different values."
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Successor step (aec.tex 4494): every stage has an arrow to a stage that has passed `η`. -/
theorem infra_11_10_tb_succ {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {D : MinimalData K} {n : ℕ} {L : Set (Finset (Fin n))} {Gb : GLSchemeBase W D n L}
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {X : W.Object μ hμ} {k : ℕ}
    {labs : Fin k → Finset (Fin n)} {hlabs : ∀ i,
      labs i ∈ L} {w : TbWitness Gb hμ X labs hlabs} {β : Type u} {f : β →
      Occurrence K S (W.asSystem hμ X)}
    {J : Type u} {b : J → Bool} [CategoricalUnbounded K]
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hβ : #β < μ) (a : TbStage w f b) (η : J) :
    ∃ (a' : TbStage w f b) (kg : GeometricArrow K (Gb.G a.V) (Gb.G a'.V)),
      TbLe a a' kg ∧ η ∈ a'.done := by
  -- aec.tex 4494: the children of the node are the transported witness extensions; the
  -- branch goes to the child c = b η.
  classical
  by_cases hη : η ∈ a.done
  · exact ⟨a, GeometricArrow.idArrow _, infra_11_10_tb_le_refl a, hη⟩
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlen : #(ULift.{u} (Fin k) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hμinf ((by simp : #(ULift.{u} (Fin k)) < ℵ₀).trans_le hμinf) hβ
  obtain ⟨V', sk, kg, extra', m', hsk, hkp, hkf, hpe', hm', hinj', hdg⟩ :=
    infra_11_10_tb_transport hD hls0 w f hβ a.sf a.hsf (b η)
  obtain ⟨gc, hgc⟩ := GeometricArrow.exists_comp K (Gb.G X) (Gb.G a.V) (Gb.G V') a.g kg
  have hgcp : gc.IsPointed (Gb.P X) (Gb.P V') := by
    intro t
    rw [hgc, Language.Embedding.comp_assoc, a.hg t, hkp t]
  obtain ⟨hst, hdis⟩ := infra_11_10_tb_fresh_stack a.g kg gc (fun t => (hgc t).symm) a.extra
    extra' a.hextra hpe'
  have hcast2 : ∀ {a0 b0 c0 : Finset (Fin n)} (H1 : a0 = b0) (H2 : b0 = c0)
      (y : ((Gb.G X).vertex a0).carrier),
      castCarrier (Y := Gb.G V') H2 (kg.onVertex b0 (castCarrier (Y := Gb.G a.V) H1
        (a.g.onVertex a0 y))) = castCarrier (H1.trans H2) (gc.onVertex a0 y) := by
    intro a0 b0 c0 H1 H2 y
    subst H1; subst H2
    rw [hgc]
    rfl
  have hface' : SchemeFacesAgree gc (SystemArrow.comp a.sf sk) (Gb.F X) (Gb.F V') := by
    intro v
    obtain ⟨h1, e1⟩ := a.hface v
    obtain ⟨h2, e2⟩ := hkf v
    refine ⟨h1.trans h2, fun x => ?_⟩
    change (Gb.F V').carrier v (sk.onVertex v (a.sf.onVertex v x)) = _
    rw [e2, e1]
    exact hcast2 h1 h2 _
  have sig : ∀ {s t : Finset (Fin n)} (x : ((Gb.G a.V).vertex s).carrier)
      (y : ((Gb.G a.V).vertex t).carrier),
      (⟨s, kg.onVertex s x⟩ : Σ r, ((Gb.G V').vertex r).carrier) = ⟨t, kg.onVertex t y⟩ →
      (⟨s, x⟩ : Σ r, ((Gb.G a.V).vertex r).carrier) = ⟨t, y⟩ := by
    intro s t x y h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    rw [(kg.onVertex s).injective (eq_of_heq h2)]
  have key : ∀ {s t : Finset (Fin n)} (hst : s = t) (x : ((Gb.G V').vertex s).carrier)
      (y : ((Gb.G V').vertex t).carrier) (hs : s ∈ L) (ht : t ∈ L),
      x ∈ extra' s hs → y ∈ kg.onVertex t '' a.extra t ht → HEq x y → False := by
    intro s t hst x y hs ht hx hy hxy
    subst hst
    have hxy' := eq_of_heq hxy
    subst hxy'
    exact Set.disjoint_left.1 (hdis s ht) hy hx
  let mm : ∀ p : J × ULift.{u} (Fin k), ((Gb.G V').vertex (labs p.2.down)).carrier :=
    fun p => if p.1 = η then m' p.2 else kg.onVertex _ (a.m p)
  refine ⟨{
      V := V'
      sf := SystemArrow.comp a.sf sk
      hsf := W.comp _ _ a.hsf hsk
      g := gc
      hg := hgcp
      hface := hface'
      extra := fun s hs => kg.onVertex s '' a.extra s hs ∪ extra' s hs
      hextra := hst
      done := insert η a.done
      m := mm
      hm_extra := ?_
      hm_inj := ?_
      hdiag := ?_ }, kg,
    ⟨sk, hsk, hkp, hkf, fun t => (hgc t).symm, rfl, Set.subset_insert _ _, ?_,
      fun s hs => Set.subset_union_left⟩, Set.mem_insert _ _⟩
  · rintro ⟨ι, i⟩ hp
    change (if ι = η then m' i else kg.onVertex _ (a.m (ι, i))) ∈
      kg.onVertex _ '' a.extra (labs i.down) (hlabs i.down) ∪ extra' (labs i.down) (hlabs i.down)
    by_cases h : ι = η
    · rw [ite_eq_left h]; exact Or.inr (hm' i)
    · rw [ite_eq_right h]
      exact Or.inl ⟨_, a.hm_extra (ι, i) ((Set.mem_insert_iff.1 hp).resolve_left h), rfl⟩
  · rintro ⟨ι, i⟩ ⟨κ, j⟩ hp hq hpq
    have hpq' : (⟨labs i.down, (if ι = η then m' i else kg.onVertex _ (a.m (ι, i)))⟩ :
        Σ t : Finset (Fin n), ((Gb.G V').vertex t).carrier) =
        ⟨labs j.down, (if κ = η then m' j else kg.onVertex _ (a.m (κ, j)))⟩ := hpq
    by_cases h1 : ι = η <;> by_cases h2 : κ = η
    · rw [ite_eq_left h1, ite_eq_left h2] at hpq'
      rw [h1, h2, hinj' hpq']
    · rw [ite_eq_left h1, ite_eq_right h2] at hpq'
      obtain ⟨hl, hv⟩ := Sigma.mk.inj_iff.mp hpq'
      exact (key hl _ _ (hlabs i.down) (hlabs j.down) (hm' i)
        ⟨_, a.hm_extra (κ, j) ((Set.mem_insert_iff.1 hq).resolve_left h2), rfl⟩ hv).elim
    · rw [ite_eq_right h1, ite_eq_left h2] at hpq'
      obtain ⟨hl, hv⟩ := Sigma.mk.inj_iff.mp hpq'
      exact (key hl.symm _ _ (hlabs j.down) (hlabs i.down) (hm' j)
        ⟨_, a.hm_extra (ι, i) ((Set.mem_insert_iff.1 hp).resolve_left h1), rfl⟩ hv.symm).elim
    · rw [ite_eq_right h1, ite_eq_right h2] at hpq'
      exact a.hm_inj (ι, i) (κ, j) ((Set.mem_insert_iff.1 hp).resolve_left h1)
        ((Set.mem_insert_iff.1 hq).resolve_left h2) (sig _ _ hpq')
  · intro ι hι c hc
    by_cases h : ι = η
    · have hm : (fun i => mm (ι, i)) = m' := by
        funext i
        change (if ι = η then m' i else kg.onVertex _ (a.m (ι, i))) = m' i
        rw [ite_eq_left h]
      have hc' : b η = c := by rw [← h]; exact hc
      change TbDiag w f c V' (SystemArrow.comp a.sf sk) (fun i => mm (ι, i))
      rw [hm, ← hc']
      exact hdg
    · have hι' := (Set.mem_insert_iff.1 hι).resolve_left h
      have hm : (fun i => mm (ι, i)) = fun i => kg.onVertex _ (a.m (ι, i)) := by
        funext i
        change (if ι = η then m' i else kg.onVertex _ (a.m (ι, i))) = _
        rw [ite_eq_right h]
      change TbDiag w f c V' (SystemArrow.comp a.sf sk) (fun i => mm (ι, i))
      rw [hm]
      have hd := a.hdiag ι hι' c hc
      have hpres := W.diagram_preserved a.V V' sk hsk
        (Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
          (⟨labs i.down, hlabs i.down, a.m (ι, i)⟩ : Coordinate (Gb.G a.V)))
          (fun j => a.sf.mapOcc (f j))) hlen hlen
      have heq : (fun t => (⟨(Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
          (⟨labs i.down, hlabs i.down, a.m (ι, i)⟩ : Coordinate (Gb.G a.V)))
          (fun j => a.sf.mapOcc (f j)) t).1, sk.onVertex _ (Sum.elim
          (fun i : ULift.{u} (Fin k) => (Gb.F a.V).toOccurrence
          (⟨labs i.down, hlabs i.down, a.m (ι, i)⟩ : Coordinate (Gb.G a.V)))
          (fun j => a.sf.mapOcc (f j)) t).2⟩ : Occurrence K S (W.asSystem hμ V'))) =
          Sum.elim (fun i : ULift.{u} (Fin k) => (Gb.F V').toOccurrence
            (⟨labs i.down, hlabs i.down, kg.onVertex _ (a.m (ι, i))⟩ : Coordinate (Gb.G V')))
            (fun j => (SystemArrow.comp a.sf sk).mapOcc (f j)) := by
        funext t
        rcases t with i | j
        · exact infra_11_11_occ_map (Gb.F a.V) (Gb.F V') sk (fun t => kg.onVertex t) hkf
            ⟨labs i.down, hlabs i.down, a.m (ι, i)⟩
        · rfl
      rw [heq] at hpres
      exact W.diagram_trans _ _ _ _ _ _ (W.diagram_symm _ _ _ _ hpres) hd
  · intro p hp
    have hne : p.1 ≠ η := fun h => hη (h ▸ hp)
    change kg.onVertex _ (a.m p) = (if p.1 = η then m' p.2 else kg.onVertex _ (a.m p))
    rw [ite_eq_right hne]

end
end AEC
