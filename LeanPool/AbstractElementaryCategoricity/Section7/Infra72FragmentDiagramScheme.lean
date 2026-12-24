/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation
public import LeanPool.AbstractElementaryCategoricity.Section6.FreeExtension
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72MovesAgreeScheme

/-!
Once a structural arrow agrees with the given arrow on an isolating fragment, the fragment's
diagram and the anchored answer of a pulled-back query transport along the Galois witness.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

private theorem diagramEq_cast {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {α : Type u}
    {xs xs' : α → Occurrence K S (W.asSystem hμ X)}
    {ys ys' : α → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (hx : xs = xs') (hy : ys = ys') :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  subst hx hy
  exact h

/-- The isolating fragment has the same diagram for `q` and for `qB` read along an arrow that
agrees with `f` on the fragment. -/
theorem infra_72_fragment_diagram_scheme {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx wι : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (Wfrag : wι → Occurrence K S (W.asSystem hν A))
    (hagree : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w))
    (hq : q.ν = ν) (hB : qB.ν = ν)
    (hidx : #q.idx < ν) (hw : #wι < ν)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx)) :
    let q' := qB.restrict ψ hψ
    let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
    W.DiagramEq (X := q.host) (Y := q'.host)
      (alignJoint e (typeJoint (p := q) Wfrag))
      (alignJoint e' (typeJoint (p := q') Wfrag)) := by
  intro q' e'
  have hBidx : #qB.idx < ν := (Cardinal.mk_congr eB) ▸ hidx
  have hsum : #(qB.idx ⊕ wι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hBidx hw
  have h0 := General.isolation_diagram hW hq hB hExt Wfrag hsum
  let eqv : qB.idx ⊕ wι ≃ (uIdx ⊕ cIdx) ⊕ wι :=
    { toFun := fun
        | Sum.inl i => Sum.inl (e' i)
        | Sum.inr w => Sum.inr w
      invFun := fun
        | Sum.inl k => Sum.inl (e'.symm k)
        | Sum.inr w => Sum.inr w
      left_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl
      right_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl }
  have h1 := (W.diagram_reindex q.host (qB.restrict f hf).host eqv
    (alignJoint eB (typeJoint (p := q) Wfrag))
    (alignJoint (Equiv.refl qB.idx) (typeJoint (p := qB.restrict f hf) Wfrag))).mp h0
  have hL : (fun b => alignJoint eB (typeJoint (p := q) Wfrag) (eqv.symm b)) =
      alignJoint e (typeJoint (p := q) Wfrag) := by
    funext b
    cases b with
    | inl k =>
      change q.val (eB.symm (e'.symm k)) = q.val (e.symm k)
      have hkey : eB.symm (e'.symm k) = e.symm k := by
        dsimp [e']
        rw [Equiv.symm_apply_apply]
      rw [hkey]
    | inr _ => rfl
  have hRf : (fun b => alignJoint (Equiv.refl qB.idx)
        (typeJoint (p := qB.restrict f hf) Wfrag) (eqv.symm b)) =
      alignJoint e' (typeJoint (p := qB.restrict f hf) Wfrag) := by
    funext b
    cases b with
    | inl k =>
      change qB.val (e'.symm k) = qB.val (e'.symm k)
      rfl
    | inr _ => rfl
  have hRψ : alignJoint e' (typeJoint (p := qB.restrict f hf) Wfrag) =
      alignJoint e' (typeJoint (p := q') Wfrag) := by
    funext b
    cases b with
    | inl _ => rfl
    | inr w =>
      have hpt : ψ.onVertex (Wfrag w).1 (Wfrag w).2 = f.onVertex (Wfrag w).1 (Wfrag w).2 := by
        have h := hagree w
        obtain ⟨_, h⟩ := Sigma.mk.inj_iff.mp h
        exact eq_of_heq h
      change (⟨(Wfrag w).1, qB.incl.onVertex (Wfrag w).1 (f.onVertex (Wfrag w).1 (Wfrag w).2)⟩ :
          Occurrence K S (W.asSystem qB.hν qB.host)) =
        ⟨(Wfrag w).1, qB.incl.onVertex (Wfrag w).1 (ψ.onVertex (Wfrag w).1 (Wfrag w).2)⟩
      rw [hpt]
  exact diagramEq_cast h1 hL (hRf.trans hRψ)

/-- A list pulled back along an arrow that agrees with `f` on the approximation family is a
sequence-move of its image. -/
theorem infra_72_pulled_is_move {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    {q : TupleOver K S W hν A} (seq : ApproximationSequence q) {ι : Type u}
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z' : ι → Occurrence K S (W.asSystem hν A))
    (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    (hZ : ∀ j, Z j = ψ.mapOcc (Z' j))
    (hαν : #(q.idx ⊕ ι) < ν) (hαμ : #(q.idx ⊕ ι) < μ) :
    General.infra78IsMoveMixed f seq Z Z' := by
  intro i
  have h := W.diagram_preserved A B ψ hψ (seqJoint (seq.family i) Z') hαν hαμ
  have himg : (fun t => (⟨(seqJoint (seq.family i) Z' t).1,
      ψ.onVertex (seqJoint (seq.family i) Z' t).1 (seqJoint (seq.family i) Z' t).2⟩ :
      Occurrence K S (W.asSystem hμ B))) =
      seqJoint (fun j => f.mapOcc (seq.family i j)) Z := by
    funext t
    cases t with
    | inl j => exact hfamily i j
    | inr k => exact (hZ k).symm
  rw [himg] at h
  exact h

/-- A Galois match with the tuple read along `ψ` is the anchored answer on the image query. -/
theorem infra_72_anchored_of_same {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx ι : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (Z' : ι → Occurrence K S (W.asSystem hν A))
    (Z : ι → Occurrence K S (W.asSystem hμ B))
    (hZ : ∀ j, Z j = ψ.mapOcc (Z' j))
    (hq : q.ν = ν) (hB : qB.ν = ν)
    (hidx : #(uIdx ⊕ cIdx) < ν) (hι : #ι < ν)
    (hSame : SameGaloisType q (qB.restrict ψ hψ) e (eB.symm.trans e)) :
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z')
      (General.infra612Anchored eB qB.incl qB.val Z) := by
  let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
  let q' : TupleOver K S W hν A := qB.restrict ψ hψ
  have hsum : #((uIdx ⊕ cIdx) ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have h0 := General.isolation_diagram hW hq hB hSame Z' hsum
  let eqv : (uIdx ⊕ cIdx) ⊕ ι ≃ q.idx ⊕ ι :=
    { toFun := fun
        | Sum.inl k => Sum.inl (e.symm k)
        | Sum.inr j => Sum.inr j
      invFun := fun
        | Sum.inl k => Sum.inl (e k)
        | Sum.inr j => Sum.inr j
      left_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl
      right_inv := by
        intro t
        cases t with
        | inl _ => simp
        | inr _ => rfl }
  have h1 := (W.diagram_reindex q.host q'.host eqv
    (alignJoint e (typeJoint (p := q) Z'))
    (alignJoint e' (typeJoint (p := q') Z'))).mp h0
  have hL : (fun b => alignJoint e (typeJoint (p := q) Z') (eqv.symm b)) =
      typeJoint (p := q) Z' := by
    funext b
    cases b with
    | inl k =>
      change q.val (e.symm (e k)) = q.val k
      rw [Equiv.symm_apply_apply]
    | inr _ => rfl
  have hkey (k : q.idx) : e'.symm (e k) = eB k := by
    dsimp [e']
    rw [Equiv.symm_apply_apply]
  have hR : (fun b => alignJoint e' (typeJoint (p := q') Z') (eqv.symm b)) =
      General.infra612Anchored eB qB.incl qB.val Z := by
    funext b
    cases b with
    | inl k =>
      change qB.val (e'.symm (e k)) = qB.val (eB k)
      rw [hkey]
    | inr j =>
      have hrhs : General.infra612Anchored eB qB.incl qB.val Z (Sum.inr j) =
          (⟨(Z j).1, qB.incl.onVertex (Z j).1 (Z j).2⟩ :
            Occurrence K S (W.asSystem qB.hν qB.host)) := rfl
      rw [hrhs, hZ j]
      rfl
  exact diagramEq_cast h1 hL hR

/-- A test in the source, moved along an arrow that agrees with `f` on an approximation
sequence, does not separate the two marginals. -/
theorem infra_72_marginal_test_agrees {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S}
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    (hMarg : General.IsTiedFreeMixed f (q.marginal e)
      (qB.marginal (eB.symm.trans e)) (Equiv.refl uIdx))
    (seq : ApproximationSequence (q.marginal e))
    (hfamily : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    {β : Type u} (Y : β → Occurrence K S (W.asSystem hν A))
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hβτ : #β ≤ seq.τ) (hβν : #β < ν)
    (hαν : #(uIdx ⊕ β) < ν) (hαμ : #(uIdx ⊕ β) < μ) :
    let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
    let qu' := (qB.restrict ψ hψ).marginal e'
    W.DiagramEq (X := (q.marginal e).host) (Y := qu'.host)
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := q.marginal e) Y))
      (alignJoint (Equiv.refl uIdx) (typeJoint (p := qu') Y)) := by
  intro e' qu'
  let Zimg : β → Occurrence K S (W.asSystem hμ B) := fun j => ψ.mapOcc (Y j)
  have hmove :=
    infra_72_pulled_is_move f ψ hψ seq Zimg Y hfamily (fun _ => rfl) hαν hαμ
  have hT := hMarg seq Zimg Y hlong hβτ hβν hmove
  have hAns :
      General.infra612Anchored (Equiv.refl uIdx)
        (qB.marginal (eB.symm.trans e)).incl
        (qB.marginal (eB.symm.trans e)).val Zimg =
      typeJoint (p := qu') Y := by
    funext t
    cases t with
    | inl k =>
      change (qB.marginal (eB.symm.trans e)).val k = qu'.val k
      rfl
    | inr j =>
      change (⟨(Zimg j).1,
          (qB.marginal (eB.symm.trans e)).incl.onVertex (Zimg j).1 (Zimg j).2⟩ :
          Occurrence K S (W.asSystem qB.hν qB.host)) =
        ⟨(Y j).1, qu'.incl.onVertex (Y j).1 (Y j).2⟩
      rfl
  have hL : alignJoint (Equiv.refl uIdx) (typeJoint (p := q.marginal e) Y) =
      typeJoint (p := q.marginal e) Y := by
    funext t
    cases t <;> rfl
  have hR : alignJoint (Equiv.refl uIdx) (typeJoint (p := qu') Y) =
      typeJoint (p := qu') Y := by
    funext t
    cases t <;> rfl
  exact diagramEq_cast (diagramEq_cast hT rfl hAns) hL.symm hR.symm

/-- One sequence-move is answered by the anchored joint once the marginals match along an arrow
that agrees with `f` on the isolating fragment and on the approximation family. -/
theorem infra_72_tied_step_of_marginal {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {ν μ : Cardinal.{u}} {hν : ν ∈ W.eligible} {hμ : μ ∈ W.eligible}
    {A : W.Object ν hν} {B : W.Object μ hμ}
    (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hf : W.permitted (X := A) (Y := B) f)
    (ψ : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
    (hψ : W.permitted (X := A) (Y := B) ψ)
    (q : TupleOver K S W hν A) (qB : TupleOver K S W hμ B)
    (eB : q.idx ≃ qB.idx) {uIdx cIdx : Type u} (e : q.idx ≃ uIdx ⊕ cIdx)
    {wι : Type u} (Wfrag : wι → Occurrence K S (W.asSystem hν A))
    (hfrag : IsIsolatingFragment q e Wfrag)
    (hExt : SameGaloisType q (qB.restrict f hf) eB (Equiv.refl qB.idx))
    (hq : q.ν = ν) (hB : qB.ν = ν) (hidx : #q.idx < ν) (hνμ : ν ≤ μ)
    (hψW : ∀ w, ψ.mapOcc (Wfrag w) = f.mapOcc (Wfrag w))
    (seq : ApproximationSequence q)
    (hψF : ∀ i j, ψ.mapOcc (seq.family i j) = f.mapOcc (seq.family i j))
    {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B))
    (Z' : ι → Occurrence K S (W.asSystem hν A))
    (hZ : ∀ j, Z j = ψ.mapOcc (Z' j))
    (Z0 : ι → Occurrence K S (W.asSystem hν A))
    (hmove : General.infra78IsMoveMixed f seq Z Z0)
    (hlong : seq.τ + ℵ₀ < #seq.κIndex) (hιτ : #ι ≤ seq.τ) (hι : #ι < ν)
    (hMarg : SameGaloisType (q.marginal e)
      ((qB.restrict ψ hψ).marginal (eB.symm.trans e))
      (Equiv.refl uIdx) (Equiv.refl uIdx)) :
    W.DiagramEq (X := q.host) (Y := qB.host)
      (typeJoint (p := q) Z0)
      (General.infra612Anchored eB qB.incl qB.val Z) := by
  let e' : qB.idx ≃ uIdx ⊕ cIdx := eB.symm.trans e
  let q' : TupleOver K S W hν A := qB.restrict ψ hψ
  have hFrag := infra_72_fragment_diagram_scheme W hW f hf ψ hψ q qB eB e Wfrag hψW
    hq hB hidx hfrag.1 hExt
  have hSame := hfrag.2 q' e' hB hMarg hFrag
  have huc : #(uIdx ⊕ cIdx) < ν := (Cardinal.mk_congr e) ▸ hidx
  have hAns := infra_72_anchored_of_same W hW ψ hψ q qB eB e Z' Z hZ hq hB huc hι hSame
  have hsum : #(q.idx ⊕ ι) < ν := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite ν hν) hidx hι
  have hmove' := infra_72_pulled_is_move f ψ hψ seq Z Z' hψF hZ hsum (hsum.trans_le hνμ)
  have hκ : #ι + ℵ₀ < #seq.κIndex := (add_le_add hιτ le_rfl).trans_lt hlong
  have hAgree := infra_72_moves_agree_scheme f seq Z Z0 Z' hmove hmove' hιτ hκ
  exact W.diagram_trans q.host q.host qB.host _ _ _ hAgree hAns

end
end AEC
