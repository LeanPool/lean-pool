/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.MatrixEngine

/-!
# Concrete operators for the Prop 7.8 matrix recursion (grokbot cycle 51)

Split of `infra_78_matrix_operators`; this file is the mark/base part (`infra_78_matrix_mark_ops`).
The extra stage data `Infra78MarkData` carries, as plain data on the fixed carrier, the base map
`g : X_b → X_i`, the mark `b` in `Y_i` and the bookkeeping set `R`.

* `infra78SuccSpec`: one successor step (commuting stage arrows, mark and base moved, `R` given
  by an update `Rnext`, invariant (5) at the new stage `infra78StageInv5`, and the successor
  dichotomy `infra78StageDich` for candidate lists `d`). `infra_78_succSpec_exists`: it exists
  at any stage with invariant (5) (`infra_78_recursion_succ_stage`).
* `infra78SuccOp`: the concrete successor operator (chosen spec, identity fallback), always a
  stage arrow (`infra_78_succOp_stageArr`, the `hsop` input of `infra78PairMatrix`).
* `infra78LimMarkE`: limit data (mark and base moved along a cocone leg, `R` = union of images).
* `infra_78_opMatrix_succ`: successor stages of the resulting matrix meet the spec when the
  previous stage has invariant (5); `infra_78_opMatrix_coherent`: mark/base coherence along all
  chain steps.

Cycle 52 (`infra_78_cand_coverage`): the candidate lists `infra78CandS` are all lists
`cIdx → S_i` drawn from the stage's own `S`-part (as in the paper: "some list d of length at most
λ from `S_i`", with no enumeration needed), `infra_78_Slists_card` counts them (`≤ ρ^λ = ρ`), and
`infra_78_opMatrix_failing_list` is the failing-list/coverage property consumed by the stationary
contradiction (`infra_78_isolated_stage`): at each stage with (5), either every `S`-list is
isolated relative to `b`, or a failing `S`-list gets a nonfree extension at the next stage.
The concrete bookkeeping update `Rnext` (`infra_78_pair_bookkeeping_close`, taken for the *new*
pair, so `Rnext` sees the new stage's `X`, `Y`, `p`) is `infra78Rcl` in
`AEC.Section7.RnextClosure` (cycle 53, `infra_78_rnext_closure`).
-/

@[expose] public section

universe u
open Cardinal
namespace AEC
variable {K : AbstractElementaryClass.{u}}

/-- Plain extra stage data for the Prop 7.8 recursion: base map `g` (from the fixed base
`X_b` into `X_i`), mark `b` (in `Y_i`) and bookkeeping set `R ⊆ |X_i| ⊕ |Y_i|`, all on the fixed
carrier. -/
structure Infra78MarkData (κ : Cardinal.{u}) (uIdx : Type u) where
  /-- The index map used to compare the two enumerated objects at the current stage. -/
  g : κ.ord.ToType → κ.ord.ToType
  /-- The indices of the marked occurrences of the current tuple. -/
  b : uIdx → κ.ord.ToType
  /-- The set of designated indices contributed by the two sides of the stage. -/
  R : Set (κ.ord.ToType ⊕ κ.ord.ToType)

section SuccOperator
variable {P : SingleModelData K} {κ : Cardinal.{u}} {hκ : κ ∈ P.eligible} {uIdx : Type u}

/-- The mark of a stage as occurrences in `Y`. -/
def infra78StageMark (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) :
    uIdx → Occurrence K oneVertexShape (P.scheme.asSystem hκ s.Y) :=
  fun k => ⟨PUnit.unit, s.e.b k⟩

/-- Invariant (5) for a plain stage: the base map is an arrow `X_b → X_i` and the mark is tied
free over `X_b` along it. -/
def infra78StageInv5 (Xb : P.scheme.Object κ hκ)
    (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) : Prop :=
  ∃ hg : infra78IsArr Xb s.X s.e.g,
    IsTiedFree (infra78ToArr hg)
      ((infra78MarkTuple (infra78ToArr s.hp) (infra78StageMark s)).restrict
        (infra78ToArr hg) trivial)
      (infra78MarkTuple (infra78ToArr s.hp) (infra78StageMark s)) (Equiv.refl _)

/-- The successor dichotomy in plain form (identity-type case: all candidates isolated; or a
failing candidate with a nonfree extension along the `X`-step). -/
def infra78StageDich {cIdx L : Type u} (s t : Infra78Stage P hκ (Infra78MarkData κ uIdx))
    (stX : SystemArrow K oneVertexShape (P.scheme.asSystem hκ s.X) (P.scheme.asSystem hκ t.X))
    (fY : κ.ord.ToType → κ.ord.ToType) (d : L → cIdx → κ.ord.ToType) : Prop :=
  (∀ l, IsRelativelyIsolated (infra78MarkTuple (infra78ToArr s.hp)
      (Sum.elim (infra78StageMark s) (fun c => ⟨PUnit.unit, d l c⟩)))
      (Equiv.refl (uIdx ⊕ cIdx))) ∨
  ∃ l, ¬ IsRelativelyIsolated (infra78MarkTuple (infra78ToArr s.hp)
      (Sum.elim (infra78StageMark s) (fun c => ⟨PUnit.unit, d l c⟩)))
      (Equiv.refl (uIdx ⊕ cIdx)) ∧
    ¬ IsTiedFree stX
      ((infra78MarkTuple (infra78ToArr t.hp)
        (fun k => (⟨PUnit.unit, fY (Sum.elim s.e.b (d l) k)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hκ t.Y)))).restrict stX trivial)
      (infra78MarkTuple (infra78ToArr t.hp)
        (fun k => (⟨PUnit.unit, fY (Sum.elim s.e.b (d l) k)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem hκ t.Y)))) (Equiv.refl _)

/-- Specification of one successor step of the plain recursion: commuting stage arrows, mark and
base moved along the step, bookkeeping set given by `Rnext`, invariant (5) at the new stage, and
the successor dichotomy for the candidate lists `d`. -/
def infra78SuccSpec {cIdx L : Type u} (Xb : P.scheme.Object κ hκ)
    (Rnext : Infra78Stage P hκ (Infra78MarkData κ uIdx) → P.scheme.Object κ hκ →
      P.scheme.Object κ hκ → (κ.ord.ToType → κ.ord.ToType) → Infra78Step κ →
      Set (κ.ord.ToType ⊕ κ.ord.ToType))
    (d : L → cIdx → κ.ord.ToType) (s : Infra78Stage P hκ (Infra78MarkData κ uIdx))
    (out : Infra78Stage P hκ (Infra78MarkData κ uIdx) × Infra78Step κ) : Prop :=
  ∃ (hX : infra78IsArr s.X out.1.X out.2.1) (_ : infra78IsArr s.Y out.1.Y out.2.2),
    out.1.p ∘ out.2.1 = out.2.2 ∘ s.p ∧ out.1.e.g = out.2.1 ∘ s.e.g ∧
    out.1.e.b = out.2.2 ∘ s.e.b ∧ out.1.e.R = Rnext s out.1.X out.1.Y out.1.p out.2 ∧
    infra78StageInv5 Xb out.1 ∧ infra78StageDich s out.1 (infra78ToArr hX) out.2.2 d

theorem infra_78_succSpec_stageArr {cIdx L : Type u} {Xb : P.scheme.Object κ hκ}
    {Rnext : Infra78Stage P hκ (Infra78MarkData κ uIdx) → P.scheme.Object κ hκ →
      P.scheme.Object κ hκ → (κ.ord.ToType → κ.ord.ToType) → Infra78Step κ →
      Set (κ.ord.ToType ⊕ κ.ord.ToType)}
    {d : L → cIdx → κ.ord.ToType} {s : Infra78Stage P hκ (Infra78MarkData κ uIdx)}
    {out : Infra78Stage P hκ (Infra78MarkData κ uIdx) × Infra78Step κ}
    (h : infra78SuccSpec Xb Rnext d s out) : infra78StageArr s out.1 out.2 :=
  let ⟨hX, hY, hsq, _⟩ := h; ⟨hX, hY, hsq⟩


open Classical in
/-- **The concrete successor operator** of the Prop 7.8 recursion: a successor stage meeting
`infra78SuccSpec` for the candidate lists `cand β s` (chosen), or the identity step if none
exists (never used once invariant (5) is propagated). -/
noncomputable def infra78SuccOp {ι cIdx L : Type u} (Xb : P.scheme.Object κ hκ)
    (Rnext : Infra78Stage P hκ (Infra78MarkData κ uIdx) → P.scheme.Object κ hκ →
      P.scheme.Object κ hκ → (κ.ord.ToType → κ.ord.ToType) → Infra78Step κ →
      Set (κ.ord.ToType ⊕ κ.ord.ToType))
    (cand : ι → Infra78Stage P hκ (Infra78MarkData κ uIdx) → L → cIdx → κ.ord.ToType)
    (β : ι) (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) :
    Infra78Stage P hκ (Infra78MarkData κ uIdx) × Infra78Step κ :=
  if h : ∃ out, infra78SuccSpec Xb Rnext (cand β s) s out then Classical.choose h
  else (s, infra78StepId)

theorem infra_78_succOp_spec {ι cIdx L : Type u} (Xb : P.scheme.Object κ hκ)
    (Rnext : Infra78Stage P hκ (Infra78MarkData κ uIdx) → P.scheme.Object κ hκ →
      P.scheme.Object κ hκ → (κ.ord.ToType → κ.ord.ToType) → Infra78Step κ →
      Set (κ.ord.ToType ⊕ κ.ord.ToType))
    (cand : ι → Infra78Stage P hκ (Infra78MarkData κ uIdx) → L → cIdx → κ.ord.ToType)
    (β : ι) (s : Infra78Stage P hκ (Infra78MarkData κ uIdx))
    (h : ∃ out, infra78SuccSpec Xb Rnext (cand β s) s out) :
    infra78SuccSpec Xb Rnext (cand β s) s (infra78SuccOp Xb Rnext cand β s) := by
  unfold infra78SuccOp
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The concrete successor operator always produces stage arrows (the `hsop` input of
`infra78PairMatrix`). -/
theorem infra_78_succOp_stageArr {ι cIdx L : Type u} (Xb : P.scheme.Object κ hκ)
    (Rnext : Infra78Stage P hκ (Infra78MarkData κ uIdx) → P.scheme.Object κ hκ →
      P.scheme.Object κ hκ → (κ.ord.ToType → κ.ord.ToType) → Infra78Step κ →
      Set (κ.ord.ToType ⊕ κ.ord.ToType))
    (cand : ι → Infra78Stage P hκ (Infra78MarkData κ uIdx) → L → cIdx → κ.ord.ToType)
    (β : ι) (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) :
    infra78StageArr s (infra78SuccOp Xb Rnext cand β s).1
      (infra78SuccOp Xb Rnext cand β s).2 := by
  by_cases h : ∃ out, infra78SuccSpec Xb Rnext (cand β s) s out
  · exact infra_78_succSpec_stageArr (infra_78_succOp_spec Xb Rnext cand β s h)
  · unfold infra78SuccOp
    rw [dite_eq_right h]
    exact infra_78_stageArr_id s


open Classical in
/-- **The concrete limit data**: at a limit `k`, the base and mark are moved along the cocone leg
of some earlier stage `j₀` (independent of `j₀` by coherence), and the bookkeeping set is the
union of the images of the earlier sets along the legs. `e0` is a dummy for empty index sets. -/
noncomputable def infra78LimMarkE {ι : Type u} [Preorder ι] (e0 : Infra78MarkData κ uIdx) (k : ι)
    (cf : Set.Iio k → Infra78Stage P hκ (Infra78MarkData κ uIdx))
    (_mf : Set.Iio k → Set.Iio k → Infra78Step κ) (_Xδ _Yδ : P.scheme.Object κ hκ)
    (_pδ : κ.ord.ToType → κ.ord.ToType) (legs : Set.Iio k → Infra78Step κ) :
    Infra78MarkData κ uIdx :=
  if h : Nonempty (Set.Iio k) then
    ⟨(legs (Classical.choice h)).1 ∘ (cf (Classical.choice h)).e.g,
      (legs (Classical.choice h)).2 ∘ (cf (Classical.choice h)).e.b,
      ⋃ j, Sum.map (legs j).1 (legs j).2 '' (cf j).e.R⟩
  else e0

end SuccOperator

section SuccExists
variable (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
  {μ : Cardinal.{u}} (hμT : μ ∈ infra73TailSet P σ) {uIdx : Type u}

/-- **Concrete successor step exists** (from `infra_78_recursion_succ_stage`): at a stage with
invariant (5), for any candidate lists `d` with `|b| + |d_l| ≤ σ` and any bookkeeping update
`Rnext`, a successor stage meeting `infra78SuccSpec` exists. -/
theorem infra_78_succSpec_exists {cIdx L : Type u}
    (Xb : P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT))
    (Rnext : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) → (μ.ord.ToType → μ.ord.ToType) →
      Infra78Step μ → Set (μ.ord.ToType ⊕ μ.ord.ToType))
    (d : L → cIdx → μ.ord.ToType) (hidx : #(uIdx ⊕ cIdx) ≤ σ)
    (s : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx))
    (h5 : infra78StageInv5 Xb s) : ∃ out, infra78SuccSpec Xb Rnext d s out := by
  obtain ⟨hg, h5⟩ := h5
  obtain ⟨X', Y', stX, stY, pr', hsq, h5', hdich⟩ :=
    infra_78_recursion_succ_stage P σ hσ hμT (infra78ToArr s.hp) (infra78ToArr hg)
      (infra78StageMark s) (fun l c => ⟨PUnit.unit, d l c⟩) hidx h5
  let st : Infra78Step μ := (infra78Plain stX, infra78Plain stY)
  let t : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) :=
    ⟨X', Y', infra78Plain pr', infra_78_isArr_plain pr',
      ⟨infra78Plain stX ∘ s.e.g, infra78Plain stY ∘ s.e.b,
        Rnext s X' Y' (infra78Plain pr') st⟩⟩
  have hpr : infra78ToArr t.hp = pr' := infra_78_toArr_plain pr'
  have hstX : infra78ToArr (infra_78_isArr_plain stX) = stX := infra_78_toArr_plain stX
  refine ⟨(t, st), infra_78_isArr_plain stX, infra_78_isArr_plain stY, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · funext x
    have := DFunLike.congr_fun (congrArg (fun e => e.onVertex PUnit.unit) hsq) x
    change pr'.onVertex PUnit.unit (stX.onVertex PUnit.unit x) =
      stY.onVertex PUnit.unit (s.p x)
    rw [← infra_78_toArr_apply s.hp x]
    exact this.symm
  · have hg' : infra78IsArr Xb X' (infra78Plain stX ∘ s.e.g) :=
    infra_78_isArr_comp hg (infra_78_isArr_plain stX)
    refine ⟨hg', ?_⟩
    have hc : infra78ToArr hg' = SystemArrow.comp (infra78ToArr hg) stX := by
      rw [infra_78_toArr_comp hg (infra_78_isArr_plain stX) hg', hstX]
    rw [hc, hpr]
    exact h5'
  · rw [hstX]
    rcases hdich with hall | ⟨l, hl, hnf⟩
    · exact Or.inl hall
    · refine Or.inr ⟨l, hl, ?_⟩
      rw [hpr]
      have hf : (fun k => (⟨PUnit.unit, infra78Plain stY (Sum.elim s.e.b (d l) k)⟩ :
          Occurrence K oneVertexShape (P.scheme.asSystem _ Y'))) =
          fun k => pushOcc stY (Sum.elim (infra78StageMark s)
            (fun c => (⟨PUnit.unit, d l c⟩ : Occurrence K oneVertexShape (P.scheme.asSystem _
              s.Y))) k) := by
        funext k; cases k <;> rfl
      exact hf ▸ hnf


/-- At a stage with invariant (5) the concrete successor operator meets its specification. -/
theorem infra_78_succOp_spec_of_inv5 {ι cIdx L : Type u}
    (Xb : P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT))
    (Rnext : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) → (μ.ord.ToType → μ.ord.ToType) →
      Infra78Step μ → Set (μ.ord.ToType ⊕ μ.ord.ToType))
    (cand : ι → Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) →
      L → cIdx → μ.ord.ToType) (hidx : #(uIdx ⊕ cIdx) ≤ σ) (β : ι)
    (s : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx))
    (h5 : infra78StageInv5 Xb s) :
    infra78SuccSpec Xb Rnext (cand β s) s (infra78SuccOp Xb Rnext cand β s) :=
  infra_78_succOp_spec Xb Rnext cand β s
    (infra_78_succSpec_exists P σ hσ hμT Xb Rnext (cand β s) hidx s h5)

/-- **Successor stages of the recursion matrix** built with the concrete successor operator:
if stage `β` has invariant (5) and `β ⋖ k`, then stage `k` is the specified successor of stage
`β` (commuting arrows, mark/base moved, `R = Rnext`, invariant (5), dichotomy). -/
theorem infra_78_opMatrix_succ {ρ : Cardinal.{u}} (hρκ : Order.succ ρ < μ) {cIdx L : Type u}
    (Xb : P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT))
    (Rnext : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) → (μ.ord.ToType → μ.ord.ToType) →
      Infra78Step μ → Set (μ.ord.ToType ⊕ μ.ord.ToType))
    (cand : (Order.succ ρ).ord.ToType →
      Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) →
      L → cIdx → μ.ord.ToType) (hidx : #(uIdx ⊕ cIdx) ≤ σ)
    (s0 : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx))
    (limE : (k : (Order.succ ρ).ord.ToType) →
      (Set.Iio k → Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx)) →
      (Set.Iio k → Set.Iio k → Infra78Step μ) → P.scheme.Object μ _ → P.scheme.Object μ _ →
      (μ.ord.ToType → μ.ord.ToType) → (Set.Iio k → Infra78Step μ) → Infra78MarkData μ uIdx)
    {β k : (Order.succ ρ).ord.ToType} (hβ : β ⋖ k)
    (h5 : infra78StageInv5 Xb (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) limE β)) :
    infra78SuccSpec Xb Rnext (cand β (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) limE β))
      (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) limE β)
      (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) limE k,
        infra78PcMap s0 (infra78SuccOp Xb Rnext cand) limE β k) := by
  obtain ⟨hc, hm⟩ := infra_78_pairMatrix_succ hρκ s0 (infra78SuccOp Xb Rnext cand) limE
    (infra_78_succOp_stageArr Xb Rnext cand) hβ
  rw [hc, hm]
  exact infra_78_succOp_spec_of_inv5 P σ hσ hμT Xb Rnext cand hidx β _ h5


end SuccExists

section Coherence
variable {P : SingleModelData K} {ρ κ : Cardinal.{u}} {hκ : κ ∈ P.eligible} {uIdx cIdx L : Type u}
variable (hρκ : Order.succ ρ < κ) (Xb : P.scheme.Object κ hκ)
  (Rnext : Infra78Stage P hκ (Infra78MarkData κ uIdx) → P.scheme.Object κ hκ →
      P.scheme.Object κ hκ → (κ.ord.ToType → κ.ord.ToType) → Infra78Step κ →
    Set (κ.ord.ToType ⊕ κ.ord.ToType))
  (cand : (Order.succ ρ).ord.ToType → Infra78Stage P hκ (Infra78MarkData κ uIdx) →
    L → cIdx → κ.ord.ToType)
  (s0 : Infra78Stage P hκ (Infra78MarkData κ uIdx)) (e0 : Infra78MarkData κ uIdx)

/-- The concrete operators move the mark and the base along each successor step (also in the
identity fallback). -/
theorem infra_78_succOp_moves {ι : Type u} (cand : ι → Infra78Stage P hκ (Infra78MarkData κ uIdx) →
    L → cIdx → κ.ord.ToType) (β : ι) (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) :
    (infra78SuccOp Xb Rnext cand β s).1.e.g = (infra78SuccOp Xb Rnext cand β s).2.1 ∘ s.e.g ∧
    (infra78SuccOp Xb Rnext cand β s).1.e.b = (infra78SuccOp Xb Rnext cand β s).2.2 ∘ s.e.b
      := by
  by_cases h : ∃ out, infra78SuccSpec Xb Rnext (cand β s) s out
  · obtain ⟨-, -, -, hg, hb, -⟩ := infra_78_succOp_spec Xb Rnext cand β s h
    exact ⟨hg, hb⟩
  · unfold infra78SuccOp
    rw [dite_eq_right h]
    exact ⟨rfl, rfl⟩

include hρκ in
/-- **Mark/base coherence** of the recursion matrix built from the concrete operators: for
`i ≤ k`, the base and mark at stage `k` are those at stage `i` moved along the chain step. -/
theorem infra_78_opMatrix_coherent (i k : (Order.succ ρ).ord.ToType) (hik : i ≤ k) :
    (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) k).e.g =
      (infra78PcMap s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) i k).1 ∘
        (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) i).e.g ∧
    (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) k).e.b =
      (infra78PcMap s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) i k).2 ∘
        (infra78PcObj s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) i).e.b := by
  have hsop := infra_78_succOp_stageArr Xb Rnext cand
  obtain ⟨-, hI, hC⟩ := infra_78_pairChain_laws hρκ s0 (infra78SuccOp Xb Rnext cand)
    (infra78LimMarkE e0) hsop
  set c := infra78PcObj s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) with hc
  set m := infra78PcMap s0 (infra78SuccOp Xb Rnext cand) (infra78LimMarkE e0) with hm
  induction k using WellFoundedLT.induction generalizing i with
  | _ k IH =>
  rcases hik.lt_or_eq with hik | rfl
  swap
  · rw [hI]; exact ⟨rfl, rfl⟩
  by_cases hs : ∃ β, β ⋖ k
  · obtain ⟨β, hβ⟩ := hs
    obtain ⟨hck, hmk⟩ := infra_78_pairMatrix_succ hρκ s0 (infra78SuccOp Xb Rnext cand)
      (infra78LimMarkE e0) hsop hβ
    have hck' : c k = (infra78SuccOp Xb Rnext cand β (c β)).1 := hck
    have hmk' : m β k = (infra78SuccOp Xb Rnext cand β (c β)).2 := hmk
    have hmv := infra_78_succOp_moves Xb Rnext cand β (c β)
    have hiβ : i ≤ β := hβ.le_of_lt hik
    obtain ⟨IHg, IHb⟩ := IH β hβ.lt i hiβ
    rw [hC i β k hiβ hβ.le, hck', hmk']
    refine ⟨?_, ?_⟩
    · rw [hmv.1, IHg]; rfl
    · rw [hmv.2, IHb]; rfl
  have hmin : ¬ IsMin k := fun h => absurd hik (not_lt.2 (h hik.le))
  have hk : Order.IsSuccLimit k := ⟨hmin, fun b hb => hs ⟨b, hb⟩⟩
  have hL := (infra_78_pairMatrix_limit hρκ s0 (infra78SuccOp Xb Rnext cand)
    (infra78LimMarkE e0) hsop hk).2.2.1
  have hne : Nonempty (Set.Iio k) := ⟨⟨i, hik⟩⟩
  simp only [infra78LimMarkE, dite_eq_left hne] at hL
  set j0 := Classical.choice hne
  have key : ∀ {D : Type u} (f : Infra78MarkData κ uIdx → D → κ.ord.ToType)
      (π : Infra78Step κ → κ.ord.ToType → κ.ord.ToType)
      (hπ : ∀ a b, π (infra78StepComp a b) = π b ∘ π a)
      (IHf : ∀ y, y < k → ∀ x, x ≤ y → f (c y).e = π (m x y) ∘ f (c x).e),
      π (m j0.val k) ∘ f (c j0.val).e = π (m i k) ∘ f (c i).e := by
    intro D f π hπ IHf
    rcases le_total i j0.val with h | h
    · rw [IHf j0.val j0.property i h, hC i j0.val k h j0.property.le, hπ]; rfl
    · rw [IHf i hik j0.val h, hC j0.val i k h hik.le, hπ]; rfl
  refine ⟨?_, ?_⟩
  · rw [congrArg Infra78MarkData.g hL]
    exact key (fun e => e.g) (fun a => a.1) (fun _ _ => rfl) (fun y hy x hx => (IH y hy x hx).1)
  · rw [congrArg Infra78MarkData.b hL]
    exact key (fun e => e.b) (fun a => a.2) (fun _ _ => rfl) (fun y hy x hx => (IH y hy x hx).2)

end Coherence

section Candidates
variable {P : SingleModelData K} {κ : Cardinal.{u}} {hκ : κ ∈ P.eligible} {uIdx : Type u}

/-- The top bookkeeping set `S_i` of a stage: the `Y`-part of `R`. -/
def infra78Spart (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) : Set κ.ord.ToType :=
  Sum.inr ⁻¹' s.e.R

open Classical in
/-- **Candidate lists from the `S`-part (paper: "some list d of length at most λ from `S_i`").**
Candidates are indexed by all lists `cIdx → |Y|`; a list inside `S_i` is its own candidate, and a
list not inside `S_i` is replaced by a fixed list inside `S_i` (if any). The candidates are drawn
from the stage's own `S_i` (not from its closure), as Fodor's argument needs `d_i ⊆ S_{j(i)}` by
continuity. -/
noncomputable def infra78CandS {ι : Type u} (cIdx : Type u) (_β : ι)
    (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) (l : cIdx → κ.ord.ToType) :
    cIdx → κ.ord.ToType :=
  if Set.range l ⊆ infra78Spart s then l
  else if h : ∃ d0 : cIdx → κ.ord.ToType, Set.range d0 ⊆ infra78Spart s then Classical.choose h
  else l

theorem infra_78_candS_of_mem {ι cIdx : Type u} (β : ι)
    (s : Infra78Stage P hκ (Infra78MarkData κ uIdx)) (l : cIdx → κ.ord.ToType)
    (hl : Set.range l ⊆ infra78Spart s) : infra78CandS cIdx β s l = l := by
  unfold infra78CandS; rw [ite_eq_left hl]

theorem infra_78_candS_mem {ι cIdx : Type u} (β : ι)
    (s : Infra78Stage P hκ (Infra78MarkData κ uIdx))
    (hS : ∃ d0 : cIdx → κ.ord.ToType, Set.range d0 ⊆ infra78Spart s) (l : cIdx → κ.ord.ToType) :
    Set.range (infra78CandS cIdx β s l) ⊆ infra78Spart s := by
  unfold infra78CandS
  by_cases hl : Set.range l ⊆ infra78Spart s
  · rw [ite_eq_left hl]; exact hl
  · rw [ite_eq_right hl, dite_eq_left hS]; exact Classical.choose_spec hS

/-- An `S`-list exists as soon as `S_i` is nonempty (e.g. it contains a coordinate of `b`). -/
theorem infra_78_exists_Slist {cIdx : Type u} (s : Infra78Stage P hκ (Infra78MarkData κ uIdx))
    {x : κ.ord.ToType} (hx : x ∈ infra78Spart s) :
    ∃ d0 : cIdx → κ.ord.ToType, Set.range d0 ⊆ infra78Spart s :=
  ⟨fun _ => x, by rintro _ ⟨_, rfl⟩; exact hx⟩

/-- **Counting lists** (paper: "at most `ρ^λ = ρ` possible lists in `S_j`"): the lists
`cIdx → S` with `|S| ≤ ρ`, `|cIdx| ≤ λ`, `ρ^λ = ρ` number at most `ρ` (the `hcount` input of
`infra_78_stationary_fixed_list`). -/
theorem infra_78_Slists_card {C : Type u} {cIdx : Type u} (S : Set C) {ρ ℓ : Cardinal.{u}}
    (hρ0 : ρ ≠ 0) (hS : #S ≤ ρ) (hc : #cIdx ≤ ℓ) (hpow : ρ ^ ℓ = ρ) :
    #{d : cIdx → C // Set.range d ⊆ S} ≤ ρ := by
  have hinj : Function.Injective (fun d : {d : cIdx → C // Set.range d ⊆ S} =>
      fun i => (⟨d.val i, d.property ⟨i, rfl⟩⟩ : S)) := by
    intro d e h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  calc #S ^ #cIdx ≤ ρ ^ #cIdx := Cardinal.power_le_power_right hS
    _ ≤ ρ ^ ℓ := Cardinal.power_le_power_left hρ0 hc
    _ = ρ := hpow

end Candidates

section FailingList
variable (P : SingleModelData K) (σ : Cardinal.{u}) (hσ : ℵ₀ ≤ σ)
  {μ : Cardinal.{u}} (hμT : μ ∈ infra73TailSet P σ) {uIdx : Type u}

/-- **Failing-list property / coverage at every stage** (Prop 7.8, "if some list d of length at
most λ from `S_i` makes tp(b, d/X_i) nonisolated relative to b, apply Proposition 7.3"). In the
recursion matrix built with the concrete successor operator and the `S`-part candidates, at every
stage `β` with invariant (5) and some list inside `S_β`: either every list `d : cIdx → S_β` is
isolated relative to `b`, or some list `d ⊆ S_β` is failing and gets a nonfree extension at the
next stage `k` (`β ⋖ k`). -/
theorem infra_78_opMatrix_failing_list {ρ : Cardinal.{u}} (hρκ : Order.succ ρ < μ) {cIdx : Type u}
    (Xb : P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT))
    (Rnext : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) →
      P.scheme.Object μ (Tail.mem (infra_73_tail P σ hσ) hμT) → (μ.ord.ToType → μ.ord.ToType) →
      Infra78Step μ → Set (μ.ord.ToType ⊕ μ.ord.ToType))
    (hidx : #(uIdx ⊕ cIdx) ≤ σ)
    (s0 : Infra78Stage P (Tail.mem (infra_73_tail P σ hσ) hμT) (Infra78MarkData μ uIdx))
    (e0 : Infra78MarkData μ uIdx) {β k : (Order.succ ρ).ord.ToType} (hβ : β ⋖ k)
    (h5 : infra78StageInv5 Xb (infra78PcObj s0
      (infra78SuccOp Xb Rnext (infra78CandS cIdx)) (infra78LimMarkE e0) β))
    (hS : ∃ d0 : cIdx → μ.ord.ToType, Set.range d0 ⊆ infra78Spart (infra78PcObj s0
      (infra78SuccOp Xb Rnext (infra78CandS cIdx)) (infra78LimMarkE e0) β)) :
    let c := infra78PcObj s0 (infra78SuccOp Xb Rnext (infra78CandS cIdx))
      (infra78LimMarkE e0)
    let m := infra78PcMap s0 (infra78SuccOp Xb Rnext (infra78CandS cIdx))
      (infra78LimMarkE e0)
    ∃ (hX : infra78IsArr (c β).X (c k).X (m β k).1),
      (∀ d : cIdx → μ.ord.ToType, Set.range d ⊆ infra78Spart (c β) →
        IsRelativelyIsolated (infra78MarkTuple (infra78ToArr (c β).hp)
          (Sum.elim (infra78StageMark (c β)) (fun x => ⟨PUnit.unit, d x⟩)))
          (Equiv.refl (uIdx ⊕ cIdx))) ∨
      ∃ d : cIdx → μ.ord.ToType, Set.range d ⊆ infra78Spart (c β) ∧
        ¬ IsRelativelyIsolated (infra78MarkTuple (infra78ToArr (c β).hp)
          (Sum.elim (infra78StageMark (c β)) (fun x => ⟨PUnit.unit, d x⟩)))
          (Equiv.refl (uIdx ⊕ cIdx)) ∧
        ¬ IsTiedFree (infra78ToArr hX)
          ((infra78MarkTuple (infra78ToArr (c k).hp)
            (fun x => (⟨PUnit.unit, (m β k).2 (Sum.elim (c β).e.b d x)⟩ :
              Occurrence K oneVertexShape (P.scheme.asSystem _ (c k).Y)))).restrict
            (infra78ToArr hX) trivial)
          (infra78MarkTuple (infra78ToArr (c k).hp)
            (fun x => (⟨PUnit.unit, (m β k).2 (Sum.elim (c β).e.b d x)⟩ :
              Occurrence K oneVertexShape (P.scheme.asSystem _ (c k).Y)))) (Equiv.refl _) := by
  intro c m
  obtain ⟨hX, -, -, -, -, -, -, hD⟩ := infra_78_opMatrix_succ P σ hσ hμT hρκ Xb Rnext
    (infra78CandS cIdx) hidx s0 (infra78LimMarkE e0) hβ h5
  refine ⟨hX, ?_⟩
  rcases hD with hall | ⟨l, hl, hnf⟩
  · refine Or.inl fun d hd => ?_
    have := hall d
    rwa [infra_78_candS_of_mem β _ d hd] at this
  · exact Or.inr ⟨_, infra_78_candS_mem β _ hS l, hl, hnf⟩

end FailingList
end AEC
