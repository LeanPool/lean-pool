/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBTesting
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBRestrict

/-!
- result: Proposition 10.6 (Pointed working levels)
- source: source/openai-tex/build/sections/10-geometry.tex:266-276
- step: p^{B'} is the tied free lift of p^B along a pointed arrow B → B' (Theorem 6.10's evaluation
  rule, mixed levels).
- note: lifting clause of Proposition 10.6 (aec.tex 4070): every bounded query Z ⊆ B' moved to Z₀ ⊆
  B (same diagram over the indicated copy) is answered alike by p^{B'} and p^B: restrict to a
  section of B' at B's level through Z, carry it onto B by bounded-diagram homogeneity (Proposition
  4.3, aec.tex 4068 'carries it between any two instances of ∆ by an isomorphism of the entire
  models') and apply uniqueness of p^B
- excerpt: For a pointed model B at such a level, $ p_{0} $ has a unique nonalgebraic extension $
  p^{B} $ over B; it is its free lift. This family lifts freely along pointed arrows, including the
  permitted mixed arrows.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Proposition 10.6, lifting clause: tied freeness** (aec.tex 4066 "This family lifts freely
  along
pointed arrows, including the permitted mixed arrows"; aec.tex 4070 "Uniqueness and transitivity of
free extension prove the assertion for pointed arrows"). The nonalgebraic extension `q'` of `p₀`
over
`B'` is a tied free lift of the one over `B` (`General.IsTiedFreeMixed`, Theorem 6.10 across
levels):
on a moved query its diagram is the one of `q`. -/
theorem infra_10_6_pB_lift_tied (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed)
    (W : WorkingScheme K oneVertexShape.{u}) (hW : IsWorkingPackage W)
    (hlev : ∀ μ ∈ W.eligible, D.lam0 < μ)
    (hne : ∀ μ (hμ : μ ∈ W.eligible), Nonempty (W.Object μ hμ))
    (C : PointedCopies D W) (hPS : C.IsPointedScheme) :
    ∀ μ ν (hμ : μ ∈ W.eligible) (hν : ν ∈ W.eligible)
      (B : W.Object μ hμ) (B' : W.Object ν hν)
      (f : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hν B'))
      (_hf : W.permitted (X := B) (Y := B') f)
      (q : TupleOver K oneVertexShape.{u} W hμ B) (q' : TupleOver K oneVertexShape.{u} W hν B')
      (e : q.idx ≃ q'.idx),
      Nonempty (q.idx ≃ PUnit.{u + 1}) → q.ν = μ → q'.ν = ν → q.NonAlg → q'.NonAlg →
      q.ExtendsP0 D C → q'.ExtendsP0 D C →
      General.IsTiedFreeMixed f q q' e := by
  classical
  intro μ ν hμ hν B B' f hf q q' e hsing hqν hq'ν hq hq' hqx hq'x seq ι Z Z0 hκ hιτ hιμ hmove
  have hPS0 := hPS
  have hBD := hPS.realizesDiagram B
  obtain ⟨hcl, hperm, honto, hdg⟩ := hPS
  set P := singleModelDataOfCategorical K with hPdef
  have hμc : LamClosedLevel K μ := hcl μ hμ
  have hμP : μ ∈ P.eligible := hμc.mem_eligible
  have hνP : ν ∈ P.eligible := (hcl ν hν).mem_eligible
  have hinf : ℵ₀ ≤ μ := hμc.1.le
  have hls : ls K ≤ μ := hμc.closedLevel.ls_lt.le
  -- vertices and maps
  set Bv := (W.asSystem hμ B).obj PUnit.unit
  set B'v := (W.asSystem hν B').obj PUnit.unit
  set H1 := (W.asSystem q.hν q.host).obj PUnit.unit
  set H2 := (W.asSystem q'.hν q'.host).obj PUnit.unit
  have hBm : K.Mem Bv := (W.asSystem hμ B).inK PUnit.unit
  have hB'm : K.Mem B'v := (W.asSystem hν B').inK PUnit.unit
  have hH1 : K.Mem H1 := (W.asSystem q.hν q.host).inK PUnit.unit
  have hH2 : K.Mem H2 := (W.asSystem q'.hν q'.host).inK PUnit.unit
  have hBc : Model.card Bv = μ := W.vertex_card hμ B PUnit.unit
  have hB'c : Model.card B'v = ν := W.vertex_card hν B' PUnit.unit
  have hH1c : Model.card H1 = μ := (W.vertex_card q.hν q.host PUnit.unit).trans hqν
  have hH2c : Model.card H2 = ν := (W.vertex_card q'.hν q'.host PUnit.unit).trans hq'ν
  let fv := f.onVertex PUnit.unit
  let ι1 := q.incl.onVertex PUnit.unit
  let ι2 := q'.incl.onVertex PUnit.unit
  have hfv : K.Strong fv := f.onVertex_strong _
  have hι2 : K.Strong ι2 := q'.incl.onVertex_strong _
  have hμν : μ ≤ ν := by rw [← hBc, ← hB'c]; exact Cardinal.mk_le_of_injective fv.injective
  have hM0 : #D.M0.carrier < μ := by
    have := D.card_eq; simp only [Model.card] at this; rw [this]; exact hlev μ hμ
  have hidx : #q.idx ≤ 1 := by
    obtain ⟨ε⟩ := hsing; rw [Cardinal.mk_congr ε, Cardinal.mk_punit]
  have hidxμ : #q.idx < μ := hidx.trans_lt (Cardinal.one_lt_aleph0.trans_le hinf)
  have hsz : #(D.M0.carrier ⊕ ι) < μ := by
    rw [Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.lift_id]; exact Cardinal.add_lt_of_lt hinf hM0 hιμ
  have hsz2 : #(D.M0.carrier ⊕ (q.idx ⊕ ι)) < μ := by
    rw [Cardinal.mk_sum, Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt hinf hM0 (Cardinal.add_lt_of_lt hinf hidxμ hιμ)
  -- Step 1: the move gives equal diagrams of `mBar₀ Z₀` in `B` and `mBar₀ Z` in `B'` (clause 4)
  have hne : Nonempty seq.κIndex := by
    rw [← Cardinal.mk_ne_zero_iff]
    intro h0; rw [h0] at hκ; simp at hκ
  obtain ⟨i0⟩ := hne
  have hsj : ∀ {X : SystemObject K oneVertexShape} {a b : Type u} (v : a →
    Occurrence K oneVertexShape X)
      (w : b → Occurrence K oneVertexShape X), seqJoint v w = Sum.elim v w := by
    intro X a b v w; funext x; cases x <;> rfl
  have hm := hmove i0
  rw [hsj, hsj] at hm
  have hZZ : W.DiagramEq (X := B) (Y := B') Z0 Z := (W.diagram_restrict B B' _ _ _ _ hm).2
  have S0 : P.D.SameD Bv B'v (C.pointedList B Z0) (C.pointedList B' Z) :=
    (hdg μ ν hμ hν B B' Z0 Z hιμ (hιμ.trans_le hμν)).mp hZZ
  -- Step 2: a section `Bm ≤ B'` at µ through `mBar₀` and `Z`, carried onto `B` (Proposition 4.3)
  obtain ⟨Bm, b'', hBm', hb'', hBmc, hcov⟩ := exists_strong_hull_exact_card K μ hls hinf B'v hB'm
    (by rw [hB'c]; exact hμν)
    (Set.range (C.copy B') ∪ Set.range (fun j => (Z j).2))
    (by
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine (add_le_add (Cardinal.mk_range_le.trans hM0.le)
        (Cardinal.mk_range_le.trans hιμ.le)).trans ?_
      rw [Cardinal.add_eq_self hinf])
  have hpc : ∀ a, ∃ y, b'' y = C.copy B' a := fun a => hcov _ (Or.inl ⟨a, rfl⟩)
  have hpz : ∀ j, ∃ y, b'' y = (Z j).2 := fun j => hcov _ (Or.inr ⟨j, rfl⟩)
  let pc : D.M0.carrier → Bm.carrier := fun a => Classical.choose (hpc a)
  let pz : ι → Bm.carrier := fun j => Classical.choose (hpz j)
  have hpc' : ∀ a, b'' (pc a) = C.copy B' a := fun a => Classical.choose_spec (hpc a)
  have hpz' : ∀ j, b'' (pz j) = (Z j).2 := fun j => Classical.choose_spec (hpz j)
  have S1 : P.D.SameD Bm B'v (Sum.elim pc pz) (C.pointedList B' Z) :=
    P.sameD_of_strong hμP hνP hBmc hB'c b'' hb'' _ _ (by rintro (a | j); exacts [hpc' a, hpz' j])
      hsz (hsz.trans_le hμν)
  obtain ⟨τ, hτ⟩ := P.sameD_equiv hμP hBc hBmc (S0.trans S1.symm) hsz
  have hτc : ∀ a, τ (C.copy B a) = pc a := fun a => hτ (Sum.inl a)
  have hτz : ∀ j, τ (Z0 j).2 = pz j := fun j => hτ (Sum.inr j)
  have hτs : K.Strong τ.toEmbedding := strong_of_equiv K τ hBm
  -- Step 3: a section `Hm` of the host of `q'` at µ through `Bm` and the point
  have hs' : Nonempty (q'.idx ≃ PUnit.{u + 1}) := ⟨e.symm.trans (Classical.choice hsing)⟩
  have hidx' : #q'.idx ≤ μ := by
    obtain ⟨ε⟩ := hs'
    rw [Cardinal.mk_congr ε, Cardinal.mk_punit]; exact Cardinal.one_le_aleph0.trans hinf
  have hμH2 : μ ≤ Model.card H2 := by rw [hH2c]; exact hμν
  obtain ⟨Hm, h'', hHm, hh'', hHmc, hcov2⟩ := exists_strong_hull_exact_card K μ hls hinf H2 hH2 hμH2
    (Set.range (ι2.comp b'') ∪ Set.range (fun j => (q'.val j).2))
    (by
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine (add_le_add (Cardinal.mk_range_le.trans hBmc.le)
        (Cardinal.mk_range_le.trans hidx')).trans ?_
      rw [Cardinal.add_eq_self hinf])
  have hcBm : ∀ x, ∃ y, h'' y = (ι2.comp b'') x := fun x => hcov2 _ (Or.inl ⟨x, rfl⟩)
  let k := factorEmbedding (ι2.comp b'') h'' hcBm
  have hιb : K.Strong (ι2.comp b'') := K.strong_trans _ _ hb'' hι2
  have hk : K.Strong k := strongFactorEmbedding (ι2.comp b'') h'' hιb hh'' hcBm
  have hkc : ∀ x, h'' (k x) = ι2 (b'' x) := fun x =>
    congrArg (fun g => g x) (factorEmbedding_comp (ι2.comp b'') h'' hcBm)
  have hpt : ∀ j, ∃ y, h'' y = (q'.val j).2 := fun j => hcov2 _ (Or.inr ⟨j, rfl⟩)
  let bj : q'.idx → Hm.carrier := fun j => Classical.choose (hpt j)
  have hbj : ∀ j, h'' (bj j) = (q'.val j).2 := fun j => Classical.choose_spec (hpt j)
  -- the base map `B → Hm` (through `τ`), the pointed model, and its object `X2`
  let m := k.comp τ.toEmbedding
  have hm' : K.Strong m := K.strong_trans _ _ hτs hk
  have hmc : ∀ a, m (C.copy B a) = k (pc a) := fun a => by
    change k (τ (C.copy B a)) = k (pc a); rw [hτc]
  have hmz : ∀ j, m (Z0 j).2 = k (pz j) := fun j => by
    change k (τ (Z0 j).2) = k (pz j); rw [hτz]
  let PM : PointedModel K D :=
    { M := Hm
      copy := m.comp (C.copy B)
      copy_strong := K.strong_trans _ _ (C.strong B) hm'
      hasDiagram := D.Delta_strong _ Hm (C.copy B) m hBm hHm hm' (C.delta B) }
  obtain ⟨X2, ee, hee⟩ := (honto _ hμ PM hHm hHmc).mp (hBD.map m hm' (fun _ => rfl))
  have hee_s : K.Strong ee.toEmbedding := strong_of_equiv K ee hHm
  have hX2m : K.Mem ((W.asSystem hμ X2).obj PUnit.unit) := (W.asSystem hμ X2).inK PUnit.unit
  let g2 : SystemArrow K oneVertexShape (W.asSystem hμ B) (W.asSystem hμ X2) :=
    ⟨fun _ => ee.toEmbedding.comp m, fun _ => K.strong_trans _ _ hm' hee_s, fun hs => hs.elim⟩
  have hg2 : W.permitted (X := B) (Y := X2) g2 := (hperm _ _ hμ hμ B X2 g2).mpr fun a => hee a
  let r : TupleOver K oneVertexShape.{u} W hμ B :=
    ⟨μ, hμ, X2, g2, hg2, q'.idx, fun j => ⟨PUnit.unit, ee (bj j)⟩⟩
  have hcopyB' : ∀ a, fv (C.copy B a) = C.copy B' a := C.arrow B B' f hf
  have hcopyH : ∀ a, ι2 (C.copy B' a) = C.copy q'.host a := C.arrow B' q'.host q'.incl q'.incl_arrow
  have hcopyH1 : ∀ a, ι1 (C.copy B a) = C.copy q.host a := C.arrow B q.host q.incl q.incl_arrow
  have hr : r.NonAlg := by
    intro j x hx
    have hx' : ee (m x) = ee (bj j) := hx
    have h1 := congrArg h'' (ee.injective hx')
    rw [hbj] at h1
    have h2 : h'' (m x) = ι2 (b'' (τ x)) := hkc _
    exact hq' j (b'' (τ x)) (h2.symm.trans h1)
  have hrx : r.ExtendsP0 D C := by
    intro j
    have h1 := hq'x j
    have hc : (q'.incl.onVertex PUnit.unit).comp (C.copy B') = h''.comp (m.comp (C.copy B)) := by
      ext a
      change ι2 (C.copy B' a) = h'' (m (C.copy B a))
      rw [hmc, hkc, hpc']
    have h1' : D.realizes H2 (h''.comp (m.comp (C.copy B))) (h'' (bj j)) := by
      rw [← hc, hbj]; exact h1
    have h2 := (D.realizes_strong hD (m.comp (C.copy B)) h'' hHm hH2
      (K.strong_trans _ _ (C.strong B) hm') hh'' (bj j)).mp h1'
    exact (D.realizes_strong hD (m.comp (C.copy B)) ee.toEmbedding hHm hX2m
      (K.strong_trans _ _ (C.strong B) hm') hee_s (bj j)).mpr h2
  -- Step 4: uniqueness of `p^B` at µ identifies `q` with `r` (aec.tex 4070)
  have hsz0 : P.g aleph0 + ls K < D.lam0 :=
    Cardinal.add_lt_of_lt (hD0.1.le) (hD0.closedLevel.g_lt le_rfl hD0.1) hD0.closedLevel.ls_lt
  obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hpts⟩ :=
    infra_10_6_pB_testing K D hD hD0 W hW hlev hne C hPS0 μ hμ B q r e hsing hqν rfl hq hr hqx hrx
      (fun β hβ Z i => infra_10_6_pB_restrict K D hD hD0 hD0.closedLevel.ls_lt.le W hlev C μ hμ B
        q r
        e hq hr hqx hrx β (hβ.trans_lt hsz0) Z i)
  set T := (W.asSystem hρ top).obj PUnit.unit
  have hTc : Model.card T = ρ := W.vertex_card hρ top PUnit.unit
  have hρP : ρ ∈ P.eligible := (hcl ρ hρ).mem_eligible
  let f1v := f1.onVertex PUnit.unit
  let f2v := f2.onVertex PUnit.unit
  have hf1v : K.Strong f1v := f1.onVertex_strong _
  have hf2v : K.Strong f2v := f2.onVertex_strong _
  have hμρ : μ ≤ ρ := by rw [← hH1c, ← hTc]; exact Cardinal.mk_le_of_injective f1v.injective
  have hcm : ∀ x, f1v (ι1 x) = f2v (ee (m x)) := fun x => congrArg (fun g => g x) (hcomm PUnit.unit)
  have hpq : ∀ i, f1v (q.val i).2 = f2v (ee (bj (e i))) := by
    intro i
    have h' := eq_of_heq (Sigma.mk.inj_iff.mp (hpts (e i))).2
    have hk : e.symm (e i) = i := e.symm_apply_apply i
    rw [hk] at h'
    exact h'
  have hc1 : ∀ a, f1v (C.copy q.host a) = C.copy top a := C.arrow q.host top f1 hf1
  have hc2 : ∀ a, f2v (C.copy X2 a) = C.copy top a := C.arrow X2 top f2 hf2
  -- Step 5: the diagram chain `L1 ~ f1 L1 = f2 LX ~ LX ~ LH ~ L2`
  let L1 := C.pointedList q.host (typeJoint (p := q) Z0)
  let L2 := C.pointedList q'.host (General.infra612Anchored e q'.incl q'.val Z)
  let LX : D.M0.carrier ⊕ (q.idx ⊕ ι) → ((W.asSystem hμ X2).obj PUnit.unit).carrier :=
    Sum.elim (C.copy X2) (Sum.elim (fun i => ee (bj (e i))) (fun j => ee (m (Z0 j).2)))
  let LH : D.M0.carrier ⊕ (q.idx ⊕ ι) → Hm.carrier :=
    Sum.elim (fun a => k (pc a)) (Sum.elim (fun i => bj (e i)) (fun j => k (pz j)))
  have hX2c : Model.card ((W.asSystem hμ X2).obj PUnit.unit) = μ := W.vertex_card hμ X2 PUnit.unit
  have A1 : P.D.SameD H1 T L1 (fun x => f1v (L1 x)) :=
    P.sameD_of_strong hμP hρP hH1c hTc f1v hf1v _ _ (fun _ => rfl) hsz2 (hsz2.trans_le hμρ)
  have hfeq : ∀ x, f1v (L1 x) = f2v (LX x) := by
    rintro (a | i | j)
    · change f1v (C.copy q.host a) = f2v (C.copy X2 a); rw [hc1, hc2]
    · exact hpq i
    · exact hcm (Z0 j).2
  have A2 : P.D.SameD ((W.asSystem hμ X2).obj PUnit.unit) T LX (fun x => f1v (L1 x)) :=
    P.sameD_of_strong hμP hρP hX2c hTc f2v hf2v _ _ (fun x =>
      (hfeq x).symm) hsz2 (hsz2.trans_le hμρ)
  have A3 : P.D.SameD Hm ((W.asSystem hμ X2).obj PUnit.unit) LH LX := by
    refine P.sameD_of_strong hμP hμP hHmc hX2c ee.toEmbedding hee_s _ _ ?_ hsz2 hsz2
    rintro (a | i | j)
    · change ee (k (pc a)) = C.copy X2 a
      rw [← hee a]; change ee (k (pc a)) = ee (m (C.copy B a)); rw [hmc]
    · rfl
    · change ee (k (pz j)) = ee (m (Z0 j).2); rw [hmz]
  have A4 : P.D.SameD Hm H2 LH L2 := by
    refine P.sameD_of_strong hμP hνP hHmc hH2c h'' hh'' _ _ ?_ hsz2 (hsz2.trans_le hμν)
    rintro (a | i | j)
    · change h'' (k (pc a)) = C.copy q'.host a; rw [hkc, hpc', hcopyH]
    · exact hbj (e i)
    · change h'' (k (pz j)) = ι2 (Z j).2; rw [hkc, hpz']
  have hfin : P.D.SameD H1 H2 L1 L2 := A1.trans (A2.symm.trans (A3.symm.trans A4))
  exact (hdg (α := q.idx ⊕ ι) _ _ q.hν q'.hν q.host q'.host _ _ (by rw [hqν]; exact
    (Cardinal.mk_sum _ _ ▸ by simpa using Cardinal.add_lt_of_lt hinf hidxμ hιμ))
    (by rw [hq'ν]; exact (by simpa using Cardinal.add_lt_of_lt hinf hidxμ hιμ : #(q.idx ⊕ ι) <
      μ).trans_le hμν)).mpr hfin

end
end AEC
