/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DesignatedC
public import LeanPool.AbstractElementaryCategoricity.Section6.General615
public import LeanPool.AbstractElementaryCategoricity.Section9.ReturnTree
public import LeanPool.AbstractElementaryCategoricity.Section9.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra72TestingTail

/-!
# Completion from joint diagrams (Theorem 9.6, text.md:161-171)

Iterating the condition-(C) step through `ω` stages along an exhaustion of the source and taking
the union gives an arrow extending the candidate images of the designated parameters.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- A stage of the completion (text.md:165): a same-level extension `k : Kf → X` and a list
`ys` of `X` such that `(xs, ys)` satisfies condition (C) for the candidate images composed
with `k`. -/
structure DesignatedStage {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible} (J Kf : W.Object μ hμ)
    {P : Type u} (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf)) {α : Type u}
    (xs : α → Occurrence K S (W.asSystem hμ J)) where
  /-- The chosen stage object that contains the designated occurrences. -/
  X : W.Object μ hμ
  /-- The arrow carrying the fixed object into that stage. -/
  k : SystemArrow K S (W.asSystem hμ Kf) (W.asSystem hμ X)
  hk : W.permitted (X := Kf) (Y := X) k
  /-- The designated occurrences chosen in the stage object. -/
  ys : α → Occurrence K S (W.asSystem hμ X)
  hC : DesignatedC W J X pJ (fun p => k.mapOcc (pK p)) xs ys

section Stages

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

private theorem sum_lt_level (hμ : μ ∈ W.eligible) {a b : Type u} (ha : #a < μ) (hb : #b < μ) :
    #(a ⊕ b) < μ := by
  rw [mk_sum, lift_id, lift_id]
  exact add_lt_of_lt (W.eligible_infinite μ hμ) ha hb

private theorem pempty_lt_level (hμ : μ ∈ W.eligible) : #PEmpty.{u + 1} < μ := by
  rw [mk_eq_zero]
  exact aleph0_pos.trans_le (W.eligible_infinite μ hμ)

/-- The initial stage: the empty list, in `Kf` itself. -/
theorem DesignatedStage.initial {J Kf : W.Object μ hμ} {P : Type u}
    (pJ : P → Occurrence K S (W.asSystem hμ J)) (pK : P → Occurrence K S (W.asSystem hμ Kf))
    (joint : ∀ {β : Type u} (u : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i))) :
    Nonempty (DesignatedStage W J Kf pJ pK (fun i : PEmpty.{u + 1} => i.elim)) := by
  refine ⟨⟨Kf, SystemArrow.refl _, W.structural_iso _ _ _ (W.isStructIso_refl Kf),
    fun i => i.elim, ?_⟩⟩
  intro β u hβ
  have h := General.diagEq_comp_map (W := W)
    (fun x : PEmpty.{u + 1} ⊕ β => Sum.elim (fun i : PEmpty.{u + 1} => i.elim) id x)
    _ _ hβ (sum_lt_level hμ (pempty_lt_level hμ) hβ) (joint u hβ)
  convert h using 1
  · funext x
    rcases x with x | x
    · exact x.elim
    · rfl
  · funext x
    rcases x with x | x
    · exact x.elim
    · rfl

/-- One extension step between stages, coherent along a reindexing of the lists. -/
theorem DesignatedStage.next {𝒱 : Set S.Vertex} (step : DesignatedStepAt W 𝒱 hμ)
    {J Kf : W.Object μ hμ} {P : Type u}
    {pJ : P → Occurrence K S (W.asSystem hμ J)} {pK : P → Occurrence K S (W.asSystem hμ Kf)}
    (hdes : ∀ p, (pJ p).1 ∈ 𝒱)
    (hcov : ∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 → ∃ p, pJ p = o)
    {α α' : Type u} {xs : α → Occurrence K S (W.asSystem hμ J)}
    (st : DesignatedStage W J Kf pJ pK xs) (hα : #α < μ)
    (xs' : α' → Occurrence K S (W.asSystem hμ J)) (hα' : #α' < μ)
    (e : α → α') (he : ∀ i, xs' (e i) = xs i) :
    ∃ (st' : DesignatedStage W J Kf pJ pK xs')
      (s : SystemArrow K S (W.asSystem hμ st.X) (W.asSystem hμ st'.X)),
      W.permitted (X := st.X) (Y := st'.X) s ∧ st'.k = st.k.comp s ∧
      ∀ i, st'.ys (e i) = s.mapOcc (st.ys i) := by
  obtain ⟨K', s, c', hs, hC'⟩ := step J st.X pJ (fun p => st.k.mapOcc (pK p)) hdes hcov
    xs st.ys xs' hα hα' st.hC
  refine ⟨⟨K', st.k.comp s, W.comp _ _ st.hk hs, c', ?_⟩, s, hs, rfl, fun i => ?_⟩
  · intro β u hβ
    have h := General.diagEq_comp_map (W := W)
      (fun x : α' ⊕ β => Sum.map (Sum.inr (α := α)) id x) _ _
      (sum_lt_level hμ (sum_lt_level hμ hα hα') hβ) (sum_lt_level hμ hα' hβ) (hC' u hβ)
    convert h using 1
    · funext x
      rcases x with x | x <;> rfl
    · funext x
      rcases x with x | x <;> rfl
  · have h := hC' (fun i : PEmpty.{u + 1} => i.elim) (pempty_lt_level hμ)
    exact (General.diagEq_entry_eq _ _
      (sum_lt_level hμ (sum_lt_level hμ hα hα') (pempty_lt_level hμ)) h
      (i := Sum.inl (Sum.inl i)) (j := Sum.inl (Sum.inr (e i))) (he i).symm).symm

/-- The `ω`-sequence of stages along an increasing sequence of bounded lists. -/
theorem DesignatedStage.exists_chain {𝒱 : Set S.Vertex} (step : DesignatedStepAt W 𝒱 hμ)
    {J Kf : W.Object μ hμ} {P : Type u}
    {pJ : P → Occurrence K S (W.asSystem hμ J)} {pK : P → Occurrence K S (W.asSystem hμ Kf)}
    (hdes : ∀ p, (pJ p).1 ∈ 𝒱)
    (hcov : ∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 → ∃ p, pJ p = o)
    (joint : ∀ {β : Type u} (u : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i)))
    {α : ℕ → Type u} (xs : ∀ n, α n → Occurrence K S (W.asSystem hμ J))
    (hα : ∀ n, #(α n) < μ) (e : ∀ n, α n → α (n + 1))
    (he : ∀ n i, xs (n + 1) (e n i) = xs n i) :
    ∃ (stage : ∀ n, DesignatedStage W J Kf pJ pK (xs n))
      (s : ∀ n, SystemArrow K S (W.asSystem hμ (stage n).X) (W.asSystem hμ (stage (n + 1)).X)),
      (∀ n, W.permitted (X := (stage n).X) (Y := (stage (n + 1)).X) (s n)) ∧
      (∀ n, (stage (n + 1)).k = (stage n).k.comp (s n)) ∧
      ∀ n i, (stage (n + 1)).ys (e n i) = (s n).mapOcc ((stage n).ys i) := by
  classical
  obtain ⟨init⟩ := DesignatedStage.initial pJ pK joint
  obtain ⟨st0, -⟩ := init.next step hdes hcov (pempty_lt_level hμ) (xs 0) (hα 0)
    (fun i => i.elim) (fun i => i.elim)
  have hnext : ∀ n (st : DesignatedStage W J Kf pJ pK (xs n)),
      ∃ (st' : DesignatedStage W J Kf pJ pK (xs (n + 1)))
        (s : SystemArrow K S (W.asSystem hμ st.X) (W.asSystem hμ st'.X)),
        W.permitted (X := st.X) (Y := st'.X) s ∧ st'.k = st.k.comp s ∧
        ∀ i, st'.ys (e n i) = s.mapOcc (st.ys i) := fun n st =>
    st.next step hdes hcov (hα n) (xs (n + 1)) (hα (n + 1)) (e n) (he n)
  choose F s hs hk hys using hnext
  let stage : ∀ n, DesignatedStage W J Kf pJ pK (xs n) := fun n =>
    Nat.rec (motive := fun n => DesignatedStage W J Kf pJ pK (xs n)) st0 (fun n st => F n st) n
  exact ⟨stage, fun n => s n (stage n), fun n => hs n (stage n), fun n => hk n (stage n),
    fun n => hys n (stage n)⟩

end Stages

section NatChain

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}

private theorem arrow_comp_refl {X Y : SystemObject K S} (f : SystemArrow K S X Y) :
    f.comp (SystemArrow.refl Y) = f :=
  SystemArrow.ext fun _ => rfl

private theorem arrow_refl_comp {X Y : SystemObject K S} (f : SystemArrow K S X Y) :
    (SystemArrow.refl X).comp f = f :=
  SystemArrow.ext fun _ => rfl

/-- **Union of an `ω`-chain of same-level arrows** (Definition 5.2(1)). -/
theorem exists_nat_chain_union (hu : HasChainUnions W) (X : ℕ → W.Object μ hμ)
    (s : ∀ n, SystemArrow K S (W.asSystem hμ (X n)) (W.asSystem hμ (X (n + 1))))
    (hs : ∀ n, W.permitted (X := X n) (Y := X (n + 1)) (s n)) :
    ∃ (U : W.Object μ hμ)
      (incl : ∀ n, SystemArrow K S (W.asSystem hμ (X n)) (W.asSystem hμ U)),
      (∀ n, W.permitted (X := X n) (Y := U) (incl n)) ∧
      (∀ n, (s n).comp (incl (n + 1)) = incl n) ∧
      ∀ v (x : ((W.asSystem hμ U).obj v).carrier), ∃ n y, (incl n).onVertex v y = x := by
  classical
  let le : ∀ n m : ℕ, n ≤ m → SystemArrow K S (W.asSystem hμ (X n)) (W.asSystem hμ (X m)) :=
    fun n m h => Nat.leRec
      (motive := fun m _ => SystemArrow K S (W.asSystem hμ (X n)) (W.asSystem hμ (X m)))
      (SystemArrow.refl _) (fun k _ f => f.comp (s k)) h
  have le_self : ∀ n, le n n le_rfl = SystemArrow.refl _ := fun n => Nat.leRec_self _ _
  have le_succ : ∀ n m (h : n ≤ m),
      le n (m + 1) (Nat.le_succ_of_le h) = (le n m h).comp (s m) := fun n m h =>
    Nat.leRec_succ _ _ h
  have le_perm : ∀ n m (h : n ≤ m), W.permitted (X := X n) (Y := X m) (le n m h) := by
    intro n m h
    induction m, h using Nat.le_induction with
    | base =>
      rw [le_self]
      exact W.structural_iso _ _ _ (W.isStructIso_refl (X n))
    | succ m h ih =>
      rw [le_succ n m h]
      exact W.comp _ _ ih (hs m)
  have le_trans : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      (le i j hij).comp (le j k hjk) = le i k (hij.trans hjk) := by
    intro i j k hij hjk
    induction k, hjk using Nat.le_induction with
    | base => rw [le_self, arrow_comp_refl]
    | succ k hjk ih =>
      rw [le_succ j k hjk, ← SystemArrow.comp_assoc, ih, ← le_succ i k (hij.trans hjk)]
  obtain ⟨U, inc, hinc, hcomp, hcover, -⟩ := hu.union hμ (ULift.{u} ℕ) (fun i => X i.down)
    (fun i j h => le i.down j.down h) (fun i j h => le_perm i.down j.down h)
    (fun i => le_self i.down) (fun i j k hij hjk => le_trans i.down j.down k.down hij hjk) (by
    intro v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    have hω : #(ULift.{u} ℕ) ≤ μ := by
      simpa [mk_uLift, mk_nat, lift_aleph0] using W.eligible_infinite μ hμ
    have hcard : #(ULift.{u} ℕ) * μ ≤ μ :=
      mul_le_of_le (W.eligible_infinite _ hμ) hω le_rfl
    simpa [mk_univ, mk_sigma, show (fun n : ULift.{u} ℕ =>
        #((W.asSystem hμ (X n.down)).obj v).carrier) =
      fun _ => μ from funext (fun n => W.vertex_card hμ (X n.down) v),
      sum_const, lift_id, mk_uLift, mk_nat, lift_aleph0] using hcard)
  refine ⟨U, fun n => inc ⟨n⟩, fun n => hinc ⟨n⟩, fun n => ?_, fun v x => ?_⟩
  · have h := hcomp ⟨n⟩ ⟨n + 1⟩ (Nat.le_succ n)
    have h1 : le n (n + 1) (Nat.le_succ n) = s n := by
      rw [le_succ n n le_rfl, le_self, arrow_refl_comp]
    rw [← h1]
    exact h
  · obtain ⟨i, y, hy⟩ := hcover v x
    exact ⟨i.down, y, hy⟩

end NatChain

/-- **Completion at one level** (text.md:161-171): the `ω`-iteration of the extension step
along a vertexwise exhaustion of `J`, and the union of the resulting chain. -/
theorem designated_completion_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {T5 : Set Cardinal.{u}}
    (C : General.LevelClosure W T5) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (hμC : μ ∈ C.tail) (hμ0 : ℵ₀ < μ) {𝒱 : Set S.Vertex} (step : DesignatedStepAt W 𝒱 hμ)
    (J Kf : W.Object μ hμ) {P : Type u}
    (pJ : P → Occurrence K S (W.asSystem hμ J))
    (pK : P → Occurrence K S (W.asSystem hμ Kf))
    (hdes : ∀ p, (pJ p).1 ∈ 𝒱)
    (hcov : ∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 → ∃ p, pJ p = o)
    (joint : ∀ {β : Type u} (u : β → P), #β < μ →
      W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i))) :
    ∃ (Z : W.Object μ hμ)
      (f : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ Z))
      (g : SystemArrow K S (W.asSystem hμ Kf) (W.asSystem hμ Z)),
      W.permitted (X := J) (Y := Z) f ∧ W.permitted (X := Kf) (Y := Z) g ∧
      ∀ p, f.mapOcc (pJ p) = g.mapOcc (pK p) := by
  classical
  have h0 : #PEmpty.{u + 1} < μ := pempty_lt_level hμ
  -- exhaustion of `J` by an increasing `ω`-sequence of bounded lists
  obtain ⟨M, j, ι, hj, -, hι, hjcov, -, hcard⟩ :=
    General.infra_615_scheme_vertex_tower C hμC hμ0 (B := J)
      (d := fun i : PEmpty.{u + 1} => i.elim) h0
  let α : ℕ → Type u := fun n => Σ v : S.Vertex, (M v n).carrier
  let xs : ∀ n, α n → Occurrence K S (W.asSystem hμ J) := fun n p => ⟨p.1, j p.1 n p.2⟩
  let e : ∀ n, α n → α (n + 1) := fun n p => ⟨p.1, ι p.1 n p.2⟩
  have he : ∀ n i, xs (n + 1) (e n i) = xs n i := fun n i =>
    congrArg (Sigma.mk i.1) (hι i.1 n i.2)
  -- the stages and their union
  obtain ⟨stage, s, hs, hk, hys⟩ :=
    DesignatedStage.exists_chain step hdes hcov joint xs hcard e he
  obtain ⟨U, incl, hincl, hcomp, -⟩ :=
    exists_nat_chain_union hW.1 (fun n => (stage n).X) s hs
  let g : SystemArrow K S (W.asSystem hμ Kf) (W.asSystem hμ U) := (stage 0).k.comp (incl 0)
  have hg : ∀ n, (stage n).k.comp (incl n) = g := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hk n, SystemArrow.comp_assoc, hcomp n, ih]
  -- each stage list is carried by a structural isomorphism
  have hiso : ∀ n, ∃ φ : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ (stage n).X),
      W.IsStructIso (X := J) (Y := (stage n).X) φ ∧
      ∀ i, (stage n).ys i = ⟨(xs n i).1, φ.onVertex (xs n i).1 (xs n i).2⟩ := fun n =>
    (W.diagram_iso J (stage n).X (xs n) (stage n).ys (hcard n)).1
      (W.diagram_restrict J (stage n).X _ _ _ _
        ((stage n).hC (fun i : PEmpty.{u + 1} => i.elim) h0)).1
  choose φ hφ hφys using hiso
  let ψ : ∀ n, SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ U) := fun n =>
    (φ n).comp (incl n)
  have hψ : ∀ n, W.permitted (X := J) (Y := U) (ψ n) := fun n =>
    W.comp _ _ (W.structural_iso _ _ _ (hφ n)) (hincl n)
  have hψstep : ∀ v n (x : (M v n).carrier),
      (ψ (n + 1)).onVertex v (j v (n + 1) (ι v n x)) = (ψ n).onVertex v (j v n x) := by
    intro v n x
    have h1 := hys n ⟨v, x⟩
    rw [hφys (n + 1), hφys n] at h1
    have h2 : (φ (n + 1)).onVertex v (j v (n + 1) (ι v n x)) =
        (s n).onVertex v ((φ n).onVertex v (j v n x)) :=
      eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    have h3 := congrArg (fun a => a.onVertex v ((φ n).onVertex v (j v n x))) (hcomp n)
    change (incl (n + 1)).onVertex v ((φ (n + 1)).onVertex v (j v (n + 1) (ι v n x))) =
      (incl n).onVertex v ((φ n).onVertex v (j v n x))
    rw [h2]
    exact h3
  -- vertexwise glue
  have hglue : ∀ v, ∃ F : Language.Embedding K.τ ((W.asSystem hμ J).obj v).carrier
      ((W.asSystem hμ U).obj v).carrier,
      K.Strong F ∧ ∀ n x, F (j v n x) = (ψ n).onVertex v (j v n x) := by
    intro v
    obtain ⟨F, hF, hFj⟩ := exists_strong_of_nat_exhaustion ((W.asSystem hμ J).inK v)
      ((W.asSystem hμ U).inK v) (M v) (j v) (hj v) (fun n x => ⟨ι v n x, hι v n x⟩)
      (hjcov v) (fun n => ((ψ n).onVertex v).comp (j v n))
      (fun n => K.strong_trans _ _ (hj v n) ((ψ n).onVertex_strong v)) (by
        intro n x y hxy
        have hy : y = ι v n x := (j v (n + 1)).injective (hxy.trans (hι v n x).symm)
        subst hy
        exact hψstep v n x)
    exact ⟨F, hF, hFj⟩
  choose Fv hFvS hFv using hglue
  have hmono : ∀ v n m, n ≤ m → ∀ x, ∃ y, j v m y = j v n x := by
    intro v n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun x => ⟨x, rfl⟩
    | succ m _ ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      exact ⟨ι v m y, (hι v m y).trans hy⟩
  have hFv' : ∀ v n m, n ≤ m → ∀ x, Fv v (j v n x) = (ψ m).onVertex v (j v n x) := by
    intro v n m hnm x
    obtain ⟨y, hy⟩ := hmono v n m hnm x
    rw [← hy]
    exact hFv v m y
  let f : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ U) :=
    { onVertex := Fv
      onVertex_strong := hFvS
      comm := by
        intro a b h
        ext x
        obtain ⟨n1, x1, hx1⟩ := hjcov a x
        obtain ⟨n2, y2, hy2⟩ := hjcov b ((W.asSystem hμ J).edge h x)
        have hc := DFunLike.congr_fun ((ψ (max n1 n2)).comm h) x
        simp only [Language.Embedding.comp_apply] at hc ⊢
        rw [← hy2, hFv' b n2 (max n1 n2) (le_max_right _ _) y2, hy2, hc, ← hx1,
          hFv' a n1 (max n1 n2) (le_max_left _ _) x1] }
  have hfxs : ∀ n i, f.mapOcc (xs n i) = (ψ n).mapOcc (xs n i) := fun n i =>
    congrArg (Sigma.mk i.1) (hFv i.1 n i.2)
  have hf : W.permitted (X := J) (Y := U) f := by
    refine hW.2.2.2.1.exhaustion J U f xs hcard (fun n => ⟨e n, he n⟩) ?_ ?_
    · rintro ⟨v, b⟩
      obtain ⟨n, x, hx⟩ := hjcov v b
      exact ⟨n, ⟨v, x⟩, congrArg (Sigma.mk v) hx⟩
    · intro n
      have h := W.diagram_preserved J U (ψ n) (hψ n) (xs n) (hcard n) (hcard n)
      have e1 : (fun i => (⟨(xs n i).1, f.onVertex (xs n i).1 (xs n i).2⟩ :
          Occurrence K S (W.asSystem hμ U))) =
          fun i => ⟨(xs n i).1, (ψ n).onVertex (xs n i).1 (xs n i).2⟩ :=
        funext fun i => hfxs n i
      rw [e1]
      exact h
  refine ⟨U, f, g, hf, hg 0 ▸ W.comp _ _ (stage 0).hk (hincl 0), fun p => ?_⟩
  obtain ⟨n, x, hx⟩ := hjcov (pJ p).1 (pJ p).2
  have hxp : xs n ⟨(pJ p).1, x⟩ = pJ p := congrArg (Sigma.mk (pJ p).1) hx
  have h1 := (stage n).hC (fun _ : PUnit.{u + 1} => p)
    ((mk_lt_aleph0 (α := PUnit.{u + 1})).trans hμ0)
  have h2 : (stage n).ys ⟨(pJ p).1, x⟩ = (stage n).k.mapOcc (pK p) :=
    General.diagEq_entry_eq _ _
      (sum_lt_level hμ (hcard n) ((mk_lt_aleph0 (α := PUnit.{u + 1})).trans hμ0)) h1
      (i := Sum.inl ⟨(pJ p).1, x⟩) (j := Sum.inr PUnit.unit) hxp
  have h3 : (ψ n).mapOcc (xs n ⟨(pJ p).1, x⟩) = (incl n).mapOcc ((stage n).ys ⟨(pJ p).1, x⟩) := by
    rw [hφys n]
    rfl
  rw [← hxp, hfxs, h3, h2, ← hg n]
  rfl

/-- **Completion over designated sorts.** At sufficiently closed levels, if every bounded list
of designated parameters of `J` has the diagram of its candidate image in `Kf`, some same-level
extension of `Kf` receives an arrow from `J` extending the candidate images. The extension
step for condition (C) at that level is a hypothesis here; it is `designated_step`. -/
theorem designated_completion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (hE : EligibleSubclass W.eligible W.eligible) (𝒱 : Set S.Vertex) :
    ∃ T, EligibleSubclass W.eligible T ∧
      ∀ μ (hμ : μ ∈ W.eligible), μ ∈ T → DesignatedStepAt W 𝒱 hμ →
        ∀ (J Kf : W.Object μ hμ) {P : Type u}
        (pJ : P → Occurrence K S (W.asSystem hμ J))
        (pK : P → Occurrence K S (W.asSystem hμ Kf)),
        (∀ p, (pJ p).1 ∈ 𝒱) →
        (∀ o : Occurrence K S (W.asSystem hμ J), o.1 ∈ 𝒱 → ∃ p, pJ p = o) →
        (∀ {β : Type u} (u : β → P), #β < μ →
          W.DiagramEq (X := J) (Y := Kf) (fun i => pJ (u i)) (fun i => pK (u i))) →
        ∃ (Z : W.Object μ hμ)
          (f : SystemArrow K S (W.asSystem hμ J) (W.asSystem hμ Z))
          (g : SystemArrow K S (W.asSystem hμ Kf) (W.asSystem hμ Z)),
          W.permitted (X := J) (Y := Z) f ∧ W.permitted (X := Kf) (Y := Z) g ∧
          ∀ p, f.mapOcc (pJ p) = g.mapOcc (pK p) := by
  classical
  let Pd := singleModelDataOfCategorical K
  let C : General.LevelClosure W W.eligible := ⟨Pd, fun κ =>
    ⟨_, (infra_78_closedTowerT_sup_mem Pd W.eligible hE.2.1 hE.2.2 κ).1,
      (infra_78_closedTowerT_sup_mem Pd W.eligible hE.2.1 hE.2.2 κ).2⟩⟩
  let G : Cardinal.{u} → Cardinal.{u} := fun σ => σ
  have hS : EligibleSubclass W.eligible (testingClosed C G) := by
    refine ⟨fun μ hμ => hμ.1.1, fun κ => ?_, testingClosed_countablySupClosed C hE.2.2 G⟩
    obtain ⟨μ, hκ, hcl, h0, hgμ⟩ := general_closedTail_under C.P W.eligible hE.2.1 hE.2.2 G κ
    exact ⟨μ, hκ, hcl, h0, hgμ⟩
  refine ⟨testingClosed C G, hS, ?_⟩
  intro μ hμ hμT step J Kf P pJ pK hdes hcov joint
  exact designated_completion_at hW C hμT.1 hμT.2.1 step J Kf pJ pK hdes hcov joint

namespace CubeScheme

variable {K : AbstractElementaryClass.{u}} {n : ℕ} (C : CubeScheme K n)

/-- **Lemma 9.5 at one level**: every mark-preserving boundary map between objects of that level
preserves the diagram of every bounded boundary list. -/
def BoundaryJointAt {μ : Cardinal.{u}} (hμ : μ ∈ C.W.eligible) : Prop :=
  ∀ (J Kf : C.W.Object μ hμ)
    (h : BoundaryMap K (C.faces hμ J) (C.faces hμ Kf)), h.PreservesMarks C →
    ∀ {α : Type u} (xs : α → BoundaryElt (C.faces hμ J)), #α < μ →
      C.W.DiagramEq (X := J) (Y := Kf)
        (fun i => C.boundaryOcc J (xs i).1.val (xs i).2)
        (fun i => C.boundaryOcc Kf (xs i).1.val (h.onFace (xs i).1.property (xs i).2))

/-- **Theorem 9.6 from Lemma 9.5 in the same dimension** (text.md:161-171). -/
theorem completion_of_joint (hC : C.IsMarked) [CategoricalUnbounded K] :
    ∃ T, EligibleSubclass C.W.eligible T ∧
      ∀ μ (hμ : μ ∈ C.W.eligible), μ ∈ T →
        DesignatedStepAt C.W {v | IsProper v.down} hμ →
        C.BoundaryJointAt hμ → C.BoundaryCompletionAt hμ := by
  obtain ⟨T, hT, h⟩ := designated_completion C.W hC.package hC.eligible {v | IsProper v.down}
  refine ⟨T, hT, fun μ hμ hμT step joint X Y q hq => ?_⟩
  obtain ⟨Z, f, g, hf, hg, hfg⟩ := h μ hμ hμT step X Y
    (P := BoundaryElt (C.faces hμ X))
    (fun x => C.boundaryOcc X x.1.val x.2)
    (fun x => C.boundaryOcc Y x.1.val (q.onFace x.1.property x.2))
    (fun x => x.1.property)
    (fun o ho => ⟨⟨⟨o.1.down, ho⟩, o.2⟩, rfl⟩)
    (fun u hβ => joint X Y q hq (fun i => u i) hβ)
  refine ⟨Z, f, g, hf, hg, fun s hs x => ?_⟩
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hfg ⟨⟨s, hs⟩, x⟩)).2

end CubeScheme

end
end AEC
