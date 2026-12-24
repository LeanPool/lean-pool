/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72DifferingTest
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sGaloisTrans
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra67sRealizeLarger
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Theorem 7.9 (all-dominated realization), arbitrary working scheme
- step: bounded diagram homogeneity: small tests decide the type over X
- excerpt: aec.tex 3026 "The retained anchors and bounded diagram homogeneity identify its marginal
  with the original p by an isomorphism A' ≃ X. Transport gives the required object over X."
- note: piece of `infra_79s_identify`; Theorem 6.6 (aec.tex 2643 "an amalgam over A identifying v_0
  and v_1 exists if and only if their diagrams agree on all parameter queries in A of size at most
  g(|v_i| + ℵ₀)"), for hosts above the level of the base as in aec.tex 2916 "The type tp(w/A) is a
  small-level type, computed by taking a level-ν section containing A and w".
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Same-level bounded testing (Theorem 6.6, sufficiency, aec.tex 2643), with the amalgam at the
level of the base. -/
theorem infra_79s_testing_level {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {R : Set Cardinal.{u}}
    (tail : Infra72TestingTail W R)
    {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (hT : μ ∈ tail.T)
    {base : W.Object μ hμ} (q q' : TupleOver K S W hμ base) (e : q.idx ≃ q'.idx)
    (hq : q.ν = μ) (hq' : q'.ν = μ) {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (hρμ : ρ < μ)
    (hι : #q.idx ≤ ρ)
    (hagree : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hμ base)), #β ≤ tail.g ρ →
      W.DiagramEq (X := q.host) (Y := q'.host)
        (alignJoint e (typeJoint (p := q) Z)) (typeJoint (p := q') Z)) :
    ∃ (top : W.Object μ hμ) (f1 : SystemArrow K S (W.asSystem q.hν q.host) (W.asSystem hμ top))
      (f2 : SystemArrow K S (W.asSystem q'.hν q'.host) (W.asSystem hμ top)),
      W.permitted (X := q.host) (Y := top) f1 ∧ W.permitted (X := q'.host) (Y := top) f2 ∧
      (∀ v, (f1.onVertex v).comp (q.incl.onVertex v) = (f2.onVertex v).comp (q'.incl.onVertex v)) ∧
      ∀ i, f1.mapOcc (q.val (e.symm i)) = f2.mapOcc (q'.val i) := by
  classical
  obtain ⟨ν, hlevel, host, incl, hincl, idx, val⟩ := q
  obtain ⟨ν', hlevel', host', incl', hincl', idx', val'⟩ := q'
  dsimp at hq hq' e hι hagree ⊢
  subst ν
  subst ν'
  have hsame : hlevel = hlevel' := proof_irrel hlevel hlevel'
  subst hsame
  have hsame2 : hlevel = hμ := proof_irrel _ _
  subst hsame2
  have hι' : #idx' ≤ ρ := (mk_congr e).symm.le.trans hι
  have hμC : μ ∈ tail.C.tail := (tail.mem hT).1
  have hμ0 : ℵ₀ < μ := (tail.mem hT).2.1
  have hclosed : ∀ σ, ℵ₀ ≤ σ → σ < μ → tail.g σ < μ := (tail.mem hT).2.2
  have hμinf := W.eligible_infinite μ hlevel
  have := S.vertexFinite
  have hlabμ := tail.lab hT
  have hlab (v : S.Vertex) : #(tail.fs.Lab v) < μ :=
    (le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans_lt hlabμ
  have hI := retWell_card hμinf
  have : Fact (IsPadded (RetWell μ)) := ⟨ret_padded _⟩
  have : Nonempty (RetWell μ) :=
    mk_ne_zero_iff.mp (by rw [hI]; exact (aleph0_pos.trans_le hμinf).ne')
  let G := tail.N.pres hlevel (RetWell μ) hI
  have hempty : #PEmpty.{u + 1} < μ := by rw [mk_eq_zero]; exact aleph0_pos.trans_le hμinf
  obtain ⟨φ, hφ, -⟩ :=
    (W.diagram_iso G base (fun i : PEmpty.{u + 1} => i.elim) (fun i => i.elim) hempty).1
      (W.diagram_empty G base)
  have hφp : W.permitted (X := G) (Y := base) φ := W.structural_iso G base φ hφ
  let f0 := SystemArrow.comp φ incl
  let f1 := SystemArrow.comp φ incl'
  have hf0 := W.comp φ incl hφp hincl
  have hf1 := W.comp φ incl' hφp hincl'
  let d0 : idx' → Occurrence K S (W.asSystem hlevel host) := fun i => val (e.symm i)
  let d1 : idx' → Occurrence K S (W.asSystem hlevel host') := fun i => val' i
  have htests : ∀ {β : Type u} (c : β → Occurrence K S (W.asSystem hlevel G)), #β ≤ tail.g ρ →
      W.DiagramEq (X := host) (Y := host')
        (Sum.elim (fun i => General.occMap f0 (c i)) d0)
        (Sum.elim (fun i => General.occMap f1 (c i)) d1) := by
    intro β c hc
    let Z : β → Occurrence K S (W.asSystem hlevel base) := fun j => General.occMap φ (c j)
    have hDE := hagree Z hc
    let p : TupleOver K S W hlevel base := ⟨μ, hlevel, host, incl, hincl, idx, val⟩
    let p' : TupleOver K S W hlevel base := ⟨μ, hlevel, host', incl', hincl', idx', val'⟩
    have hL : alignJoint e (typeJoint (p := p) Z) =
        Sum.elim d0 (fun j => General.occMap f0 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    have hR : typeJoint (p := p') Z = Sum.elim d1 (fun j => General.occMap f1 (c j)) := by
      funext t
      cases t with
      | inl i => rfl
      | inr j => rfl
    change W.DiagramEq (X := host) (Y := host') (alignJoint e (typeJoint (p := p) Z))
      (typeJoint (p := p') Z) at hDE
    rw [hL, hR] at hDE
    exact (General.diagEq_sumComm d0 (fun j => General.occMap f0 (c j))
      d1 (fun j => General.occMap f1 (c j))).mp hDE
  obtain ⟨top, g0, g1, hg0, hg1, hbase, hd⟩ :=
    General.general_66_sufficiency hW tail.C hμC hμ0 hlab tail.N (tail.bound hlevel) hclosed hI
      f0 f1 hf0 hf1 hρ hρμ hι' d0 d1 htests
  refine ⟨top, g0, g1, hg0, hg1, ?_, fun i => hd i⟩
  intro v
  ext y
  obtain ⟨x, hx⟩ := (W.isStructIso_bijective G base φ hφ v).surjective y
  have hcomm := hbase v x
  change (g0.onVertex v) ((incl.onVertex v) ((φ.onVertex v) x)) =
    (g1.onVertex v) ((incl'.onVertex v) ((φ.onVertex v) x)) at hcomm
  rw [hx] at hcomm
  exact hcomm

/-- A level-`ν` section of a host containing the base image and a tuple of size `≤ ν`. -/
theorem infra_79s_tuple_section {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {ν lv : Cardinal.{u}}
    {hν : ν ∈ W.eligible} {hlv : lv ∈ W.eligible} {X : W.Object ν hν} (H : W.Object lv hlv)
    (inc : SystemArrow K S (W.asSystem hν X) (W.asSystem hlv H))
    (hinc : W.permitted (X := X) (Y := H) inc) {idx : Type u}
    (val : idx → Occurrence K S (W.asSystem hlv H)) (hνl : ν ≤ lv) (hidx : #idx ≤ ν) :
    ∃ (C : W.Object ν hν) (j : SystemArrow K S (W.asSystem hν C) (W.asSystem hlv H))
      (inc' : SystemArrow K S (W.asSystem hν X) (W.asSystem hν C))
      (val' : idx → Occurrence K S (W.asSystem hν C)),
      W.permitted (X := C) (Y := H) j ∧ W.permitted (X := X) (Y := C) inc' ∧
      inc'.comp j = inc ∧ ∀ i, j.mapOcc (val' i) = val i := by
  classical
  let xs := Sum.elim inc.mapOcc val
  have hb : #(Occurrence K S (W.asSystem hν X) ⊕ idx) ≤ ν := by
    rw [mk_sum, lift_id, lift_id]
    exact (add_le_add (General.cardOcc X) hidx).trans (add_eq_self (W.eligible_infinite _ hν)).le
  obtain ⟨C, j, hj, hjr⟩ := hW.2.1.downward hlv hν H _ xs hνl hb
  obtain ⟨inc', hinc', hc⟩ := infra_79s_factorImage inc j hinc hj (fun x => hjr (.inl x))
  have hv : ∀ i, ∃ y, j.mapOcc y = val i := fun i => by
    obtain ⟨y, hy⟩ := hjr (.inr i)
    exact ⟨y, hy.symm⟩
  choose val' hval' using hv
  exact ⟨C, j, inc', val', hj, hinc', hc, hval'⟩

/-- **Theorem 6.6 for a host above the base level.** At closed levels `ν ≤ l` of the tail and
for each bounded size `σ < ν` there is a bounded testing size `τ0 < ν`: a tuple `r1` over a
level-`ν` object hosted at level `l` and a tuple `r2` hosted at the base level `ν` whose diagrams
agree on every parameter query of size at most `τ0` have the same type over the base. Proof
(aec.tex 2802 "A type over an object at a smaller eligible level is computed in a section of that
level; Corollary 6.7 makes this independent of the section"): a level-`ν` section of the host of
`r1` (aec.tex 2916), same-level Theorem 6.6 on the section and `r2` (`infra_79s_testing_level`,
aec.tex 2643), and Corollary 6.7 (`infra_67s_realize_larger`, aec.tex 2664) to embed the level-`ν`
amalgam into the host of `r1` over the section. Interpretation, not a repair: only one host lies
above the base level, as in Corollary 6.7; no amalgamation of hosts above the base level is used
(aec.tex 457). -/
theorem infra_79s_id_testing {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν l, ν ∈ T → l ∈ T → ∀ (hν : ν ∈ W.eligible) (_hl : l ∈ W.eligible), ν ≤ l →
      ∀ σ, σ < ν → ∃ τ0, τ0 < ν ∧
      ∀ (X : W.Object ν hν) (r1 r2 : TupleOver K S W hν X) (e : r1.idx ≃ r2.idx),
        r1.ν = l → r2.ν = ν → #r1.idx ≤ σ →
        (∀ {β : Type u} (Z0 : β → Occurrence K S (W.asSystem hν X)), #β ≤ τ0 →
          W.DiagramEq (X := r1.host) (Y := r2.host)
            (alignJoint e (typeJoint (p := r1) Z0)) (typeJoint (p := r2) Z0)) →
        SameGaloisType r1 r2 e (Equiv.refl _) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨Tc, hTc, hcor⟩ := infra_67s_realize_larger W hW T5 hT5
  refine ⟨tail.T ∩ Tc, tail.subclass.inter hTc, ?_⟩
  rintro ν l ⟨hνT, hνc⟩ ⟨hlT, hlc⟩ hν hl hνl σ hσν
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hρν : max σ ℵ₀ < ν := max_lt hσν hν0
  refine ⟨tail.g (max σ ℵ₀), (tail.mem hνT).2.2 _ (le_max_right _ _) hρν, ?_⟩
  intro X r1 r2 e h1 h2 hσ htest
  have hσ2 : #r2.idx ≤ σ := (mk_congr e).symm.le.trans hσ
  obtain ⟨C1, j1, inc1, val1, hj1, hinc1, hc1, hv1⟩ := infra_79s_tuple_section hW r1.host r1.incl
    r1.incl_arrow r1.val (le_of_le_of_eq hνl h1.symm) (hσ.trans hσν.le)
  let s1 : TupleOver K S W hν X := ⟨ν, hν, C1, inc1, hinc1, r1.idx, val1⟩
  have hνinf := W.eligible_infinite ν hν
  have hagree : ∀ {β : Type u} (Z : β → Occurrence K S (W.asSystem hν X)),
      #β ≤ tail.g (max σ ℵ₀) →
      W.DiagramEq (X := s1.host) (Y := r2.host)
        (alignJoint e (typeJoint (p := s1) Z)) (typeJoint (p := r2) Z) := by
    intro β Z hβ
    have hβν : #β < ν := hβ.trans_lt ((tail.mem hνT).2.2 _ (le_max_right _ _) hρν)
    have hcν : #(r2.idx ⊕ β) < ν := by
      rw [mk_sum, lift_id, lift_id]
      exact add_lt_of_lt hνinf (hσ2.trans_lt hσν) hβν
    have hc1l : #(r2.idx ⊕ β) < r1.ν := lt_of_lt_of_le hcν (le_of_le_of_eq hνl h1.symm)
    have dA := W.diagram_preserved C1 r1.host j1 hj1 (alignJoint e (typeJoint (p := s1) Z)) hcν hc1l
    have eA : (fun t => (⟨(alignJoint e (typeJoint (p := s1) Z) t).1,
        j1.onVertex _ (alignJoint e (typeJoint (p := s1) Z) t).2⟩ :
          Occurrence K S (W.asSystem r1.hν r1.host))) =
        alignJoint e (typeJoint (p := r1) Z) := by
      funext t
      rcases t with i | k
      · exact hv1 (e.symm i)
      · change j1.mapOcc (inc1.mapOcc (Z k)) = r1.incl.mapOcc (Z k)
        rw [← SystemArrow.mapOcc_comp, hc1]
    rw [eA] at dA
    exact W.diagram_trans _ _ _ _ _ _ dA (htest Z hβ)
  obtain ⟨T0, g1, g2, hg1, hg2, hcomm, hvals⟩ :=
    infra_79s_testing_level hW tail hνT s1 r2 e rfl h2 (le_max_right _ _) hρν
      (hσ.trans (le_max_left _ _)) hagree
  rcases hνl.lt_or_eq with hlt | heq
  · -- Corollary 6.7: the level-`ν` amalgam embeds into the host of `r1` over the section.
    have hr1l : r1.ν ∈ Tc := h1 ▸ hlc
    obtain ⟨k, hk, hgk⟩ := hcor ν r1.ν hνc hr1l hν r1.hν (lt_of_lt_of_eq hlt h1.symm)
      C1 T0 r1.host g1 j1 hg1 hj1
    refine ⟨r1.ν, r1.hν, r1.host, SystemArrow.refl _, g2.comp k,
      W.structural_iso _ _ _ (W.isStructIso_refl _), W.comp _ _ hg2 hk, fun v => ?_, fun i => ?_⟩
    · ext x
      have k1 := DFunLike.congr_fun (hcomm v) x
      have k2 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hgk) (inc1.onVertex v x)
      have k3 := DFunLike.congr_fun (congrArg (fun z => z.onVertex v) hc1) x
      change g1.onVertex v (inc1.onVertex v x) = g2.onVertex v (r2.incl.onVertex v x) at k1
      change k.onVertex v (g1.onVertex v (inc1.onVertex v x)) = j1.onVertex v (inc1.onVertex v x)
        at k2
      change j1.onVertex v (inc1.onVertex v x) = r1.incl.onVertex v x at k3
      change r1.incl.onVertex v x = k.onVertex v (g2.onVertex v (r2.incl.onVertex v x))
      rw [← k1, k2, k3]
    · have k1 := hvals i
      have k2 := congrArg (fun z => z.mapOcc (val1 (e.symm i))) hgk
      change g1.mapOcc (val1 (e.symm i)) = g2.mapOcc (r2.val i) at k1
      change k.mapOcc (g1.mapOcc (val1 (e.symm i))) = j1.mapOcc (val1 (e.symm i)) at k2
      change (⟨(r1.val (e.symm i)).1, (r1.val (e.symm i)).2⟩ : Occurrence K S _) =
        k.mapOcc (g2.mapOcc (r2.val i))
      rw [← k1, k2, hv1 (e.symm i)]
  · -- Same level: Theorem 6.6 directly on the two hosts.
    have h1' : r1.ν = ν := h1.trans heq.symm
    obtain ⟨T1, f1, f2, hf1, hf2, hc, hd⟩ :=
      infra_79s_testing_level hW tail hνT r1 r2 e h1' h2 (le_max_right _ _) hρν
        (hσ.trans (le_max_left _ _)) (fun Z hZ => htest Z hZ)
    exact ⟨ν, hν, T1, f1, f2, hf1, hf2, hc, fun i => hd i⟩


end
end AEC
