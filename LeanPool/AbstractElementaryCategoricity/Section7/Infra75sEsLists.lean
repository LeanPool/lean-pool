/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra75sEsStep
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevelAmalgam

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: the exhausting lists and the union-to-arrow criterion
- excerpt: aec.tex 2900 "Choose increasing bounded lists c_n, n < ω, exhausting Y; include b, the
  prescribed initial data, and exhaustions of every vertex by smaller strong submodels. ... Taking
  the union gives a map on all of Y fixing X: whenever an entry of X occurs in a list, its equality
  with the corresponding parameter is part of its full type. The strong-submodel exhaustions and
  the map criterion in the working package show that this map is an arrow."
- note: piece of `infra_75s_embed_same`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Finitely many vertices: stages of size `< µ` at each vertex give a joint stage of size `< µ`. -/
theorem infra_75s_stage_card {S : SystemShape.{u}} {μ : Cardinal.{u}} (hμinf : ℵ₀ ≤ μ)
    (M : S.Vertex → Type u) (hM : ∀ v, #(M v) < μ) : #(Σ v, M v) < μ := by
  classical
  have := S.vertexFinite
  let κ : Cardinal.{u} := ⨆ v : S.Vertex, #(M v)
  have hsup : κ < μ := by
    rcases isEmpty_or_nonempty S.Vertex with hv | hv
    · simpa [κ, ciSup_of_empty, hv] using (aleph0_pos.trans_le hμinf)
    · obtain ⟨v0, hv0⟩ := exists_eq_ciSup_of_finite (f := fun v : S.Vertex => #(M v))
      exact (show κ = #(M v0) from hv0.symm) ▸ hM v0
  have hsum : #(Σ v : S.Vertex, M v) ≤ #S.Vertex * κ := by
    rw [mk_sigma]
    refine (sum_le_sum (fun v : S.Vertex => #(M v)) (fun _ => κ)
        (fun v => le_ciSup (f := fun w : S.Vertex => #(M w))
          (Set.finite_range _).bddAbove v)).trans ?_
    exact (sum_const' (ι := S.Vertex) κ).le
  exact hsum.trans_lt (mul_lt_of_lt hμinf ((lt_aleph0_of_finite _).trans_le hμinf) hsup)

/-- Equal occurrences at one vertex have equal entries. -/
theorem infra_75s_occ_snd {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X : SystemObject K S} {v : S.Vertex} {a b : (X.obj v).carrier}
    (h : (⟨v, a⟩ : Occurrence K S X) = ⟨v, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2


/-- **Lists and union (Prop 7.5 proof, aec.tex 2900).** At closed levels, every `Y` over `X` has
increasing bounded lists `c_n` (`n < ω`) exhausting `Y` (chosen to contain exhaustions of every
vertex by smaller strong submodels) such that any compatible family of images `d_n` in a level-`μ`
extension `N` of `X`, each with "the correct full type over X" jointly with `b ↦ b'`, unions to a
permitted arrow `Y → N` over `X`. -/
theorem infra_75s_es_lists {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f),
        ∃ (α : ℕ → Type u) (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y))
          (e : ∀ n, α n → α (n + 1)),
          (∀ n, #(α n) < μ) ∧ (∀ n i, c (n + 1) (e n i) = c n i) ∧
          (∀ o, ∃ n i, c n i = o) ∧
          ∀ (N : W.Object μ hμ)
            (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
            (hg : W.permitted (X := X) (Y := N) g) {bIdx : Type u}
            (b : bIdx → Occurrence K S (W.asSystem hμ Y))
            (b' : bIdx → Occurrence K S (W.asSystem hμ N))
            (d : ∀ n, α n → Occurrence K S (W.asSystem hμ N)),
            (∀ n i, d (n + 1) (e n i) = d n i) →
            (∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
              (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : TupleOver K S W hμ X)
              (Equiv.refl _) (Equiv.refl _)) →
            ∃ h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
              W.permitted (X := Y) (Y := N) h ∧
              SystemArrow.comp f h = g ∧
              (∀ n i, h.mapOcc (c n i) = d n i) ∧
              ∀ i, h.mapOcc (b i) = b' i := by
  classical
  have hT55 : EligibleSubclass T5 T5 := ⟨subset_rfl, hT5.2.1, hT5.2.2⟩
  refine ⟨eligibleTail {μ ∈ T5 | Ordinal.cof μ.ord = ℵ₀} (Order.succ (ls K)),
    hT55.countableCofinality.tail _, ?_⟩
  rintro μ ⟨⟨-, hcof⟩, hls⟩ hμ X Y f hf
  have hμinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hlsμ : ls K < μ := Order.succ_le_iff.mp hls
  -- exhaustions of every vertex by smaller strong submodels (aec.tex 2900)
  have htw : ∀ v : S.Vertex,
      ∃ (M : ℕ → Model K.τ) (j : ∀ n, Language.Embedding K.τ (M n).carrier
          ((W.asSystem hμ Y).obj v).carrier),
        (∀ n, K.Strong (j n)) ∧ (∀ n, Model.card (M n) < μ) ∧
        (∀ n x, ∃ y, j (n + 1) y = j n x) ∧ (∀ b, ∃ n x, j n x = b) ∧
        ∀ a : PEmpty.{u+1}, ∃ x, j 0 x = a.elim := fun v =>
    exists_strong_tower ((W.asSystem hμ Y).inK v) hμinf hcof hlsμ (W.vertex_card hμ Y v)
      (fun a : PEmpty.{u+1} => a.elim)
      (by rw [Cardinal.mk_eq_zero]; exact lt_of_lt_of_le Cardinal.aleph0_pos hμinf)
  choose M j hj hMc hmono hcov _h0 using htw
  choose ι hι using hmono
  have hup : ∀ v n k, n ≤ k → ∀ x, ∃ y, j v k y = j v n x := by
    intro v n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact fun x => ⟨x, rfl⟩
    | succ k _ ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      exact ⟨ι v k y, (hι v k y).trans hy⟩
  let α : ℕ → Type u := fun n => Σ v : S.Vertex, (M v n).carrier
  let c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y) := fun n i => ⟨i.1, j i.1 n i.2⟩
  let e : ∀ n, α n → α (n + 1) := fun n i => ⟨i.1, ι i.1 n i.2⟩
  have hcard : ∀ n, #(α n) < μ := fun n =>
    infra_75s_stage_card hμinf (fun v => (M v n).carrier) (fun v => hMc v n)
  have hce : ∀ n i, c (n + 1) (e n i) = c n i := fun n i => by
    change (⟨i.1, j i.1 (n + 1) (ι i.1 n i.2)⟩ : Occurrence K S (W.asSystem hμ Y)) = ⟨i.1,
      j i.1 n i.2⟩
    rw [hι]
  have hcv : ∀ o, ∃ n i, c n i = o := by
    rintro ⟨v, y⟩
    obtain ⟨n, x, hx⟩ := hcov v y
    exact ⟨n, ⟨v, x⟩, by change (⟨v, j v n x⟩ : Occurrence K S (W.asSystem hμ Y)) = ⟨v, y⟩; rw [hx]⟩
  refine ⟨α, c, e, hcard, hce, hcv, ?_⟩
  intro N g hg bIdx b b' d hd hGal
  -- each stage is matched by a structural isomorphism `Y ≃ N` (one-level diagram criterion)
  have hGalc : ∀ n, SameGaloisType (asTuple f hf (c n))
      (⟨μ, hμ, N, g, hg, α n, d n⟩ : TupleOver K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    intro n
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun k => hval (Sum.inr k)⟩
  have hDn : ∀ n, W.DiagramEq (X := Y) (Y := N) (c n) (d n) := by
    intro n
    have h0 : #(α n ⊕ PEmpty.{u+1}) < μ := by
      simpa using hcard n
    have h := infra_79s_diagramEq_of_sameGalois (hGalc n)
      (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ X)) h0 h0
    exact infra_75s_dEq_sub h Sum.inl Sum.inl_injective (fun k => rfl) (fun k => rfl)
  have hφex : ∀ n, ∃ φ : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N),
      W.IsStructIso (X := Y) (Y := N) φ ∧
        ∀ i, d n i = ⟨(c n i).1, φ.onVertex (c n i).1 (c n i).2⟩ := fun n =>
    (W.diagram_iso Y N (c n) (d n) (hcard n)).1 (hDn n)
  choose φ hφiso hφ using hφex
  have hφv : ∀ n v x, (⟨v, (φ n).onVertex v (j v n x)⟩ : Occurrence K S (W.asSystem hμ N)) =
      d n ⟨v, x⟩ := fun n v x => (hφ n ⟨v, x⟩).symm
  -- the stage maps cohere
  have hcoh : ∀ v n x y, j v (n + 1) y = j v n x →
      (φ (n + 1)).onVertex v (j v (n + 1) y) = (φ n).onVertex v (j v n x) := by
    intro v n x y hxy
    have h1 := hφv (n + 1) v (ι v n x)
    have h2 := hφv n v x
    have h3 : d (n + 1) (e n ⟨v, x⟩) = d n ⟨v, x⟩ := hd n ⟨v, x⟩
    have hyι : j v (n + 1) y = j v (n + 1) (ι v n x) := hxy.trans (hι v n x).symm
    rw [hyι]
    exact infra_75s_occ_snd (h1.trans (h3.trans h2.symm))
  -- glue at every vertex (union of a countable strong exhaustion, Lemma 2.1)
  have hglue : ∀ v, ∃ F : Language.Embedding K.τ ((W.asSystem hμ Y).obj v).carrier
      ((W.asSystem hμ N).obj v).carrier, K.Strong F ∧
        ∀ n x, F (j v n x) = (φ n).onVertex v (j v n x) := fun v =>
    exists_strong_of_nat_exhaustion ((W.asSystem hμ Y).inK v) ((W.asSystem hμ N).inK v)
      (M v) (j v) (hj v) (fun n x => ⟨ι v n x, hι v n x⟩) (hcov v)
      (fun n => ((φ n).onVertex v).comp (j v n))
      (fun n => K.strong_trans _ _ (hj v n) ((φ n).onVertex_strong v))
      (fun n x y hxy => hcoh v n x y hxy)
  choose F hF hFj using hglue
  have hFφ : ∀ v k y, (∃ x, j v k x = y) → F v y = (φ k).onVertex v y := by
    rintro v k _ ⟨x, rfl⟩
    exact hFj v k x
  let h : SystemArrow K S (W.asSystem hμ Y) (W.asSystem hμ N) :=
    { onVertex := F
      onVertex_strong := hF
      comm := by
        intro v w hvw
        ext y
        obtain ⟨n, x, rfl⟩ := hcov v y
        obtain ⟨m, x', hx'⟩ := hcov w ((W.asSystem hμ Y).edge hvw (j v n x))
        obtain ⟨y1, hy1⟩ := hup v n (max n m) (le_max_left _ _) x
        obtain ⟨y2, hy2⟩ := hup w m (max n m) (le_max_right _ _) x'
        have e1 := hFφ w (max n m) ((W.asSystem hμ Y).edge hvw (j v n x)) ⟨y2, hy2.trans hx'⟩
        have e2 := hFφ v (max n m) (j v n x) ⟨y1, hy1⟩
        have e3 := DFunLike.congr_fun ((φ (max n m)).comm hvw) (j v n x)
        simp only [Language.Embedding.comp_apply] at e3 ⊢
        rw [e1, e2, e3] }
  have hhc : ∀ n i, h.mapOcc (c n i) = d n i := by
    rintro n ⟨v, x⟩
    change (⟨v, F v (j v n x)⟩ : Occurrence K S (W.asSystem hμ N)) = d n ⟨v, x⟩
    rw [hFj]
    exact hφv n v x
  refine ⟨h, ?_, ?_, hhc, ?_⟩
  · -- the map criterion of the working package (Definition 5.2(4))
    refine hW.2.2.2.1.exhaustion Y N h c hcard (fun n => ⟨e n, hce n⟩) hcv (fun n => ?_)
    have hfun : (fun i => (⟨(c n i).1, h.onVertex (c n i).1 (c n i).2⟩ :
        Occurrence K S (W.asSystem hμ N))) = d n := funext fun i => hhc n i
    rw [hfun]
    exact hDn n
  · -- the union fixes `X`: equality with a parameter is part of the full type
    apply SystemArrow.ext
    intro v
    ext x
    change F v (f.onVertex v x) = g.onVertex v x
    obtain ⟨n, x0, hx0⟩ := hcov v (f.onVertex v x)
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have hv : (⟨v, f1.onVertex v (j v n x0)⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n ⟨v, x0⟩).1, f2.onVertex (d n ⟨v, x0⟩).1 (d n ⟨v, x0⟩).2⟩ :=
      hval (Sum.inr ⟨v, x0⟩)
    rw [← hφv n v x0] at hv
    have hv' := infra_75s_occ_snd hv
    have hc := DFunLike.congr_fun (hcomm v) x
    simp only [Language.Embedding.comp_apply] at hc
    change f1.onVertex v (f.onVertex v x) = f2.onVertex v (g.onVertex v x) at hc
    have hFx : F v (f.onVertex v x) = (φ n).onVertex v (j v n x0) := by
      rw [← hx0]; exact hFj v n x0
    rw [hFx]
    apply (f2.onVertex v).injective
    exact hv'.symm.trans ((congrArg (f1.onVertex v) hx0).trans hc)
  · -- `b ↦ b'`
    intro i
    obtain ⟨n, k, hk⟩ := hcv (b i)
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal n
    have h1 : (⟨(b i).1, f1.onVertex (b i).1 (b i).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(b' i).1, f2.onVertex (b' i).1 (b' i).2⟩ := hval (Sum.inl i)
    have h2 : (⟨(c n k).1, f1.onVertex (c n k).1 (c n k).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d n k).1, f2.onVertex (d n k).1 (d n k).2⟩ := hval (Sum.inr k)
    rw [hk] at h2
    rw [← hk, hhc]
    exact infra_75s_occ_inj f2 (h2.symm.trans h1)

end
end AEC
