/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sStUnion
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sTiedRestrict
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sTiedBaseMono
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sLocal
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedType
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: eventual freeness of a fixed list along the matrix (local character in the final union)
- excerpt: aec.tex 2983 "In the final union, the tuple (b, d) has length at most λ < ρ^+. Local
  character makes its type free from some X_j. Its restrictions at every later successor are then
  free from their preceding base"
- note: piece of `infra_78s_stage`; general-scheme counterpart of `infra_78_matrix_eventually_free`
  (IsolatedStage.lean): Proposition 6.13 (`infra_613s_local`) on the whole ρ⁺-chain, then base
  monotonicity and restriction. The level κ is drawn from an eligible subclass (local character and
  Lemma 6.9 at κ). Proved (Dec 8): the final union (`infra_78s_st_union`) as a `SameLevelChain`,
  `infra_613s_local`, `infra_78s_tied_base_mono`, `infra_78s_tied_restrict`, and the reading of the
  type over `X_k` in `Y_k` (right/left congruence, `infra_79s_tiedFreeMixed_*_congr`). Not a
  repair.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Tied freeness depends on the arrow only through its value. -/
theorem infra_78s_tied_arrow_congr {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} {A B : W.Object μ hμ}
    {f f' : SystemArrow K S (W.asSystem hμ A) (W.asSystem hμ B)}
    (hf : W.permitted (X := A) (Y := B) f) (hf' : W.permitted (X := A) (Y := B) f')
    (q : TupleOver K S W hμ B) (heq : f = f')
    (h : General.IsTiedFree f (q.restrict f hf) q (Equiv.refl _)) :
    General.IsTiedFree f' (q.restrict f' hf') q (Equiv.refl _) := by
  subst heq; exact h

/-- Tied freeness over `X_i → X_k` moves along an arrow of hosts `Y_k → Y` commuting over `X_k`
(the same type over `X_k`, read in the final union or in `Y_k`). -/
theorem infra_78s_tied_host_pull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {κ : Cardinal.{u}} {hκ : κ ∈ W.eligible}
    {Xi Xk Yk Xu Yu : W.Object κ hκ}
    (f : SystemArrow K S (W.asSystem hκ Xi) (W.asSystem hκ Xk))
    (hf : W.permitted (X := Xi) (Y := Xk) f)
    (jk : SystemArrow K S (W.asSystem hκ Xk) (W.asSystem hκ Yk))
    (hjk : W.permitted (X := Xk) (Y := Yk) jk)
    (lXk : SystemArrow K S (W.asSystem hκ Xk) (W.asSystem hκ Xu))
    (hlXk : W.permitted (X := Xk) (Y := Xu) lXk)
    (lYk : SystemArrow K S (W.asSystem hκ Yk) (W.asSystem hκ Yu))
    (hlYk : W.permitted (X := Yk) (Y := Yu) lYk)
    (ju : SystemArrow K S (W.asSystem hκ Xu) (W.asSystem hκ Yu))
    (hju : W.permitted (X := Xu) (Y := Yu) ju)
    (hsq : SystemArrow.comp jk lYk = SystemArrow.comp lXk ju) {I : Type u}
    (V : I → Occurrence K S (W.asSystem hκ Yk)) (hI : #I < κ)
    (h : General.IsTiedFree f
      (((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
      ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk) (Equiv.refl _)) :
    General.IsTiedFree f ((asTuple jk hjk V).restrict f hf) (asTuple jk hjk V)
      (Equiv.refl _) := by
  classical
  have hsqv : ∀ v (x : ((W.asSystem hκ Xk).obj v).carrier),
      lYk.onVertex v (jk.onVertex v x) = ju.onVertex v (lXk.onVertex v x) := fun v x =>
    DFunLike.congr_fun (congrArg (fun e => e.onVertex v) hsq) x
  -- right congruence: the type over `X_k` read in `Y_k`
  have hS : SameGaloisType ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk)
      (asTuple jk hjk V) (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨κ, hκ, Yu, SystemArrow.refl _, lYk,
      W.structural_iso Yu Yu _ (W.isStructIso_refl Yu), hlYk, fun v => ?_, fun t => rfl⟩
    ext x
    exact (hsqv v x).symm
  have h' : General.IsTiedFreeMixed f
      (((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
      ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk) (Equiv.refl _) := h
  have hR := infra_79s_tiedFreeMixed_right_congr
    (q := ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
    (qB := (asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk) (qB' := asTuple jk hjk V)
    f (Equiv.refl _) (Equiv.refl _) h' hS hI (le_refl κ) (le_refl κ)
  -- left congruence: the restricted types agree on small tests (`lYk` preserves diagrams)
  have hL := infra_79s_tiedFreeMixed_left_congr
    (q := ((asTuple ju hju (lYk.mapOcc ∘ V)).restrict lXk hlXk).restrict f hf)
    (q' := (asTuple jk hjk V).restrict f hf) (qB := asTuple jk hjk V)
    f ((Equiv.refl _).trans (Equiv.refl _)) (Equiv.refl _) hR (fun {β} Z hβ => by
      have hs : #(I ⊕ β) < κ := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.add_lt_of_lt (W.eligible_infinite κ hκ) hI hβ
      have D := W.diagram_preserved Yk Yu lYk hlYk
        (typeJoint (p := (asTuple jk hjk V).restrict f hf) Z) hs hs
      refine infra_613s_diagramEq_of_eq D (fun t => rfl) ?_
      rintro (t | b)
      · rfl
      · change (⟨(Z b).1, lYk.onVertex (Z b).1 (jk.onVertex (Z b).1 (f.onVertex (Z b).1 (Z b).2))⟩ :
          Occurrence K S (W.asSystem hκ Yu)) =
          ⟨(Z b).1, ju.onVertex (Z b).1 (lXk.onVertex (Z b).1 (f.onVertex (Z b).1 (Z b).2))⟩
        rw [hsqv])
  have key : ∀ e' : I ≃ I, e' = Equiv.refl _ →
      General.IsTiedFreeMixed f ((asTuple jk hjk V).restrict f hf) (asTuple jk hjk V) e' →
      General.IsTiedFree f ((asTuple jk hjk V).restrict f hf) (asTuple jk hjk V)
        (Equiv.refl _) := by
    rintro e' rfl h'
    exact h'
  exact key _ (by ext t; rfl) hL

/-- **Eventual freeness along the matrix.** A list `v` of length `≤ λ` in `Y_j`, joined with the
mark and moved to `Y_k`, is tied free over `X_i → X_k` for all `j* ≤ i ≤ k` (some `j*`). -/
theorem infra_78s_st_free {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ (μ κ ρ : Cardinal.{u}) (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible), κ ∈ T →
        ℵ₀ ≤ μ → μ < ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (seq : ApproximationSequence p)
          (M : General.Matrix78 W hμ hκ X p seq ρ), #p.idx < μ →
        ∀ (j : (Order.succ ρ).ord.ToType) {I : Type u}
          (v : I → Occurrence K S (W.asSystem hκ (M.Ys j))), #I ≤ μ →
        ∃ jstar : (Order.succ ρ).ord.ToType, ∀ (i k : (Order.succ ρ).ord.ToType) (hji : j ≤ i),
          jstar ≤ i → ∀ hik : i ≤ k,
          General.IsTiedFree (M.stX i k hik)
            ((asTuple (M.j k) (M.j_arrow k)
              ((M.stY j k (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v)).restrict
              (M.stX i k hik) (M.stX_arrow i k hik))
            (asTuple (M.j k) (M.j_arrow k)
              ((M.stY j k (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v))
            (Equiv.refl _) := by
  classical
  obtain ⟨T1, h1, Hloc⟩ := infra_613s_local W hW T5 hT5
  obtain ⟨T2, h2, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨T1 ∩ T2, h1.inter h2, ?_⟩
  rintro μ κ ρ hμ hκ ⟨hκ1, hκ2⟩ hμ0 hμρ hρκ X p seq M hp j I v hI
  have hρ : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  obtain ⟨Xu, Yu, lX, lY, ju, hlX, hlY, hju, hlXc, hlYc, hsq, hcov⟩ :=
    infra_78s_st_union hW hρ hρκ M
  -- the whole `ρ⁺`-chain of bases, with union `X_∞`
  let C : General.SameLevelChain W hκ :=
    { δ := (Order.succ ρ).ord
      hlim := ⟨by simp, Cardinal.isSuccLimit_ord (hρ.trans (Order.le_succ ρ))⟩
      obj := fun α hα => M.Xs (Ordinal.ToType.mk ⟨α, hα⟩)
      le := fun hα hβ h => M.stX _ _ (Ordinal.ToType.mk.le_iff_le.2
        (show (⟨_, hα⟩ : Set.Iio (Order.succ ρ).ord) ≤ ⟨_, hβ⟩ from h))
      le_arrow := fun _ _ _ => M.stX_arrow _ _ _
      le_comp := fun _ _ _ _ _ => M.stX_comp _ _ _ _ _
      unionObj := Xu
      toUnion := fun α hα => lX _
      toUnion_arrow := fun _ _ => hlX _
      toUnion_comp := fun _ _ _ => hlXc _ _ _
      joint := fun x => by
        obtain ⟨i, y, hy⟩ := hcov x
        obtain ⟨⟨α, hα⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
        exact ⟨α, hα, y, hy⟩ }
  -- "In the final union, the tuple (b, d) has length at most λ < ρ^+."
  let q : TupleOver K S W hκ C.unionObj := asTuple ju hju ((lY j).mapOcc ∘ seqJoint (M.b j) v)
  have hqμ : #q.idx ≤ μ := by
    change #(p.idx ⊕ I) ≤ μ
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_le_of_le hμ0 hp.le hI
  have hqκ : #q.idx < κ := hqμ.trans_lt hμκ
  have hcof : #q.idx < C.δ.cof := by
    change #q.idx < (Order.succ ρ).ord.cof
    rw [(Cardinal.isRegular_succ hρ).cof_ord]
    exact (hqμ.trans hμρ.le).trans_lt (Order.lt_succ_of_not_isMax (not_isMax ρ))
  -- "Local character makes its type free from some X_j."
  obtain ⟨jo, hjo, hF⟩ := Hloc κ hκ1 hκ C q rfl hqκ hcof
  refine ⟨Ordinal.ToType.mk ⟨jo, hjo⟩, ?_⟩
  intro i k hji hsi hik
  obtain ⟨⟨io, hio⟩, rfl⟩ := Ordinal.ToType.mk.surjective i
  obtain ⟨⟨ko, hko⟩, rfl⟩ := Ordinal.ToType.mk.surjective k
  have hjoi : jo ≤ io := Ordinal.ToType.mk.le_iff_le.1 hsi
  have hiok : io ≤ ko := Ordinal.ToType.mk.le_iff_le.1 hik
  have hS : ∀ {A : W.Object κ hκ} (q' : TupleOver K S W hκ A),
      q'.ν = κ → #q'.idx < κ → ∀ lam, lam < κ →
      ∃ seq : ApproximationSequence q',
        lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < κ ∧ seq.τ = max lam ℵ₀ :=
    fun q' => Hseq κ hκ2 hκ q'
  -- "Its restrictions at every later successor are then free from their preceding base"
  have e1 := infra_78s_tied_arrow_congr (C.toUnion_arrow jo hjo)
    (W.comp _ _ (C.le_arrow hjo hio hjoi) (C.toUnion_arrow io hio)) q
    (C.toUnion_comp hjo hio hjoi).symm hF
  have e2 := infra_78s_tied_base_mono hW hS (C.le hjo hio hjoi) (C.le_arrow hjo hio hjoi)
    (C.toUnion io hio) (C.toUnion_arrow io hio) q rfl hqκ e1
  have e3 := infra_78s_tied_arrow_congr (C.toUnion_arrow io hio)
    (W.comp _ _ (C.le_arrow hio hko hiok) (C.toUnion_arrow ko hko)) q
    (C.toUnion_comp hio hko hiok).symm e2
  have e4 := infra_78s_tied_restrict (C.le hio hko hiok) (C.le_arrow hio hko hiok)
    (C.toUnion ko hko) (C.toUnion_arrow ko hko) q e3
  -- read the type over `X_k` in `Y_k`
  have hV : (lY j).mapOcc ∘ seqJoint (M.b j) v =
      (lY _).mapOcc ∘ ((M.stY j _ (hji.trans hik)).mapOcc ∘ seqJoint (M.b j) v) := by
    funext t
    simp only [Function.comp_apply]
    rw [← SystemArrow.mapOcc_comp, hlYc]
  have hI' : #(p.idx ⊕ I) < κ := hqκ
  refine infra_78s_tied_host_pull (M.stX _ _ hik) (M.stX_arrow _ _ hik) (M.j _) (M.j_arrow _)
    (lX _) (hlX _) (lY _) (hlY _) ju hju (hsq _) _ hI' ?_
  rw [← hV]
  exact e4

end
end AEC
