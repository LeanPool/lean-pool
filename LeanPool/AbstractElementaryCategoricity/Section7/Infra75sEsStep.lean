/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra79sTiedCongr

/-!
- result: Proposition 7.5 (1), arbitrary working scheme
- step: one step of the copy construction
- excerpt: aec.tex 2900 "Suppose the image of c_n has already been chosen with the correct full
  type over X. Let Z_{n+1} ⊆ X isolate tp(b, c_{n+1}/X). The old image and the source list have the
  same diagram over Z_{n+1}. Saturation in N extends this bounded match to (b, c_{n+1}, Z_{n+1}).
  Relative isolation makes its full type over X correct."
- note: piece of `infra_75s_embed_same`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Pushing occurrences along an arrow is injective. -/
theorem infra_75s_occ_inj {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {X Y : SystemObject K S} (f : SystemArrow K S X Y) {o o' : Occurrence K S X}
    (h : (⟨o.1, f.onVertex o.1 o.2⟩ : Occurrence K S Y) = ⟨o'.1, f.onVertex o'.1 o'.2⟩) :
    o = o' := by
  obtain ⟨v, x⟩ := o
  obtain ⟨v', x'⟩ := o'
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp h
  have hx' : x = x' := (f.onVertex v).injective (eq_of_heq hx)
  subst hx'
  rfl

/-- A diagram equality restricts along an injective reindexing (a sublist): complete the image to
the whole index by its complement and restrict (Definition 5.2(3) reindexing and restriction). -/
theorem infra_75s_dEq_sub {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} {μ ν : Cardinal.{u}} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν} {γ δ : Type u}
    {xs : γ → Occurrence K S (W.asSystem hμ X)} {ys : γ → Occurrence K S (W.asSystem hν Y)}
    (h : W.DiagramEq (X := X) (Y := Y) xs ys) (ρ : δ → γ) (hρ : Function.Injective ρ)
    {xs' : δ → Occurrence K S (W.asSystem hμ X)} {ys' : δ → Occurrence K S (W.asSystem hν Y)}
    (hx : ∀ k, xs' k = xs (ρ k)) (hy : ∀ k, ys' k = ys (ρ k)) :
    W.DiagramEq (X := X) (Y := Y) xs' ys' := by
  classical
  let E : δ ⊕ ↥(Set.range ρ)ᶜ ≃ γ :=
    (Equiv.sumCongr (Equiv.ofInjective ρ hρ) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have h2 := infra_79s_dEq_transport h E
    (xs' := Sum.elim xs' (fun c => xs c.val)) (ys' := Sum.elim ys' (fun c => ys c.val))
    (by rintro (k | c) <;> simp [E, hx]) (by rintro (k | c) <;> simp [E, hy])
  exact (W.diagram_restrict X Y _ _ _ _ h2).1

/-- **Saturation pulled back into an object** (Definition 5.2(3), aec.tex 2389; as in
`infra_610s_move_mixed`): if a bounded list `xs` of `N` has the diagram of `ys` in `Y` (same
level), any bounded extension of `ys` in `Y` is matched by an extension of `xs` inside `N`.
Saturation realizes the joint diagram over `xs` in an extension of `N`; the one-level diagram
criterion identifies that extension with `N` over `xs`. -/
theorem infra_75s_sat_pull {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    {W : WorkingScheme K S} (hW : IsWorkingPackage W) {μ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
    (N Y : W.Object μ hμ) {γ β : Type u} (xs : γ → Occurrence K S (W.asSystem hμ N))
    (ys : γ → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
    (hγ : #γ < μ) (hβ : #β < μ) (h : W.DiagramEq (X := N) (Y := Y) xs ys) :
    ∃ w : β → Occurrence K S (W.asSystem hμ N),
      W.DiagramEq (X := N) (Y := Y) (Sum.elim xs w) (Sum.elim ys c') := by
  classical
  have hsat : IsSaturated W := hW.2.2.1
  obtain ⟨Zext, φ, zs, hφ, hzs, hzsEq⟩ :=
    hsat.saturated N Y xs ys (Sum.elim ys c') hγ hβ (fun _ => rfl) h
  have hEqZsInl : W.DiagramEq (X := N) (Y := Zext) xs (fun a => zs (Sum.inl a)) := by
    have h := W.diagram_preserved N Zext φ hφ xs hγ hγ
    have e : (fun a => zs (Sum.inl a)) = fun i => ⟨(xs i).1, φ.onVertex (xs i).1 (xs i).2⟩ :=
      funext hzs
    rw [e]; exact h
  obtain ⟨ψ, hψiso, hψ⟩ := (W.diagram_iso N Zext xs (fun a => zs (Sum.inl a)) hγ).mp hEqZsInl
  have hbij := W.isStructIso_bijective N Zext ψ hψiso
  let w : β → Occurrence K S (W.asSystem hμ N) := fun j =>
    ⟨(zs (Sum.inr j)).1, Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2⟩
  have hψjoint : ∀ t, zs t = ψ.mapOcc (Sum.elim xs w t) := by
    rintro (a | j)
    · exact hψ a
    · change zs (Sum.inr j) = ⟨(zs (Sum.inr j)).1, ψ.onVertex (zs (Sum.inr j)).1
        (Function.surjInv (hbij (zs (Sum.inr j)).1).2 (zs (Sum.inr j)).2)⟩
      rw [Function.surjInv_eq (hbij (zs (Sum.inr j)).1).2]
  have hcard : #(γ ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (W.eligible_infinite μ hμ) hγ hβ
  have hPush : W.DiagramEq (X := N) (Y := Zext) (Sum.elim xs w) zs := by
    have h := W.diagram_preserved N Zext ψ (W.structural_iso N Zext ψ hψiso) (Sum.elim xs w)
      hcard hcard
    have heq : (fun t => (⟨(Sum.elim xs w t).1, ψ.onVertex _ (Sum.elim xs w t).2⟩ :
        Occurrence K S (W.asSystem hμ Zext))) = zs := funext fun t => (hψjoint t).symm
    rwa [heq] at h
  exact ⟨w, W.diagram_trans _ _ _ _ _ _ hPush hzsEq⟩


/-- **Recursion step, isolation form (Prop 7.5 proof, aec.tex 2900; reused by Lemma 8.3,
aec.tex 3391 "At each step the whole new list, the preceding list, and b satisfy the isolation
conclusion already proved. The constructive primeness argument of Proposition 7.5 realizes the new
list over the previous assignment and X_H").** Only the relative isolation of `tp(b, c'/X)` for the
new list is used: if the image `d` of a bounded list `c` in a level-`μ` extension `N` has the
correct full type over `X` jointly with `b ↦ b'`, then `d` extends to an image `d'` of `c'` with
the correct full type.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the body of `infra_75s_es_step` with its
all-domination hypothesis weakened to isolation of the new list, so that Lemma 8.3 shares it. -/
theorem infra_75s_es_step_iso {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
    (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
    (b : bIdx → Occurrence K S (W.asSystem hμ Y)) (hb : #bIdx < μ)
    (N : W.Object μ hμ)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
    (hg : W.permitted (X := X) (Y := N) g)
    (b' : bIdx → Occurrence K S (W.asSystem hμ N)) {α β : Type u}
    (c : α → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
    (e : α → β) (hce : ∀ i, c' (e i) = c i) (hβ : #β < μ)
    (hIsoNew : IsRelativelyIsolated (uIdx := bIdx) (cIdx := β)
      (asTuple f hf (seqJoint b c')) (Equiv.refl _))
    (d : α → Occurrence K S (W.asSystem hμ N))
    (hGal : SameGaloisType (asTuple f hf (seqJoint b c))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ α, seqJoint b' d⟩ : TupleOver K S W hμ X)
      (Equiv.refl _) (Equiv.refl _)) :
    ∃ d' : β → Occurrence K S (W.asSystem hμ N), (∀ i, d' (e i) = d i) ∧
      SameGaloisType (asTuple f hf (seqJoint b c'))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' d'⟩ : TupleOver K S W hμ X)
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  have hinf : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  -- the bounded part of the old list: the entries of `c'` already matched (`e` need not be
  -- injective, and its domain need not be bounded)
  let α0 : Type u := {j : β // ∃ i, e i = j}
  let sec : α0 → α := fun j => Classical.choose j.property
  have hsec : ∀ j : α0, e (sec j) = j.val := fun j => Classical.choose_spec j.property
  have hα0 : #α0 < μ := (Cardinal.mk_subtype_le _).trans_lt hβ
  -- `d` respects the coincidences of `c` (its full type over `X` is that of `c`)
  have hdc : ∀ i i', c i = c i' → d i = d i' := by
    intro i i' hii
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal
    have h1 : (⟨(c i).1, f1.onVertex (c i).1 (c i).2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d i).1, f2.onVertex (d i).1 (d i).2⟩ := hval (Sum.inr i)
    have h2 : (⟨(c i').1, f1.onVertex (c i').1 (c i').2⟩ : Occurrence K S (W.asSystem hρ top)) =
        ⟨(d i').1, f2.onVertex (d i').1 (d i').2⟩ := hval (Sum.inr i')
    rw [hii] at h1
    exact infra_75s_occ_inj f2 (h1.symm.trans h2)
  -- Relative isolation of `tp(b, c'/X)` (Definition 7.4): an isolating fragment `Z ⊆ X`
  obtain ⟨ι, Z, hι, hiso⟩ := hIsoNew
  -- the old image and the source list have the same diagram over `Z`
  let t1 : TupleOver K S W hμ X := asTuple f hf (seqJoint b (fun j : α0 => c' j.val))
  let t2 : TupleOver K S W hμ X := ⟨μ, hμ, N, g, hg, bIdx ⊕ α0, seqJoint b' (fun j => d (sec j))⟩
  have hGal0 : SameGaloisType t1 t2 (Equiv.refl _) (Equiv.refl _) := by
    obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, ?_⟩
    rintro (i | j)
    · exact hval (Sum.inl i)
    · have h : (⟨(c (sec j)).1, f1.onVertex (c (sec j)).1 (c (sec j)).2⟩ :
          Occurrence K S (W.asSystem hρ top)) =
          ⟨(d (sec j)).1, f2.onVertex (d (sec j)).1 (d (sec j)).2⟩ := hval (Sum.inr (sec j))
      change (⟨(c' j.val).1, f1.onVertex (c' j.val).1 (c' j.val).2⟩ :
          Occurrence K S (W.asSystem hρ top)) =
          ⟨(d (sec j)).1, f2.onVertex (d (sec j)).1 (d (sec j)).2⟩
      rw [← hsec j, hce]
      exact h
  have hbα0 : #(bIdx ⊕ α0) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hinf hb hα0
  have hjoint : #((bIdx ⊕ α0) ⊕ ι) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hinf hbα0 hι
  have hD0 := infra_79s_diagramEq_of_sameGalois hGal0 Z hjoint hjoint
  -- saturation in `N` extends this bounded match to `(b, c', Z)`
  obtain ⟨w, hw⟩ := infra_75s_sat_pull hW N Y _ _ c' hjoint hβ (W.diagram_symm _ _ _ _ hD0)
  have hwY := W.diagram_symm _ _ _ _ hw
  have hlen : #(((bIdx ⊕ α0) ⊕ ι) ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]; exact add_lt_of_lt hinf hjoint hβ
  -- the extension agrees with the old image
  have hwe : ∀ i, w (e i) = d i := by
    intro i
    obtain ⟨θ, -, hθ⟩ := (W.diagram_iso Y N _ _ hlen).1 hwY
    have h' : w (e i) = d (sec ⟨e i, i, rfl⟩) := by
      have a := hθ (Sum.inr (e i))
      have b2 := hθ (Sum.inl (Sum.inl (Sum.inr ⟨e i, i, rfl⟩)))
      exact a.trans b2.symm
    rw [h']
    apply hdc
    rw [← hce, ← hce i, hsec]
  refine ⟨w, hwe, ?_⟩
  -- relative isolation makes its full type over `X` correct
  refine hiso ⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' w⟩ (Equiv.refl _) rfl ?_ ?_
  · obtain ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, hval⟩ := hGal
    exact ⟨ρ, hρ, top, f1, f2, hf1, hf2, hcomm, fun i => hval (Sum.inl i)⟩
  · let π : (bIdx ⊕ β) ⊕ ι → ((bIdx ⊕ α0) ⊕ ι) ⊕ β
      | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
      | Sum.inl (Sum.inr j) => Sum.inr j
      | Sum.inr z => Sum.inl (Sum.inr z)
    have hπ : Function.Injective π := by
      rintro ((i | j) | z) ((i' | j') | z') h <;> simp_all [π]
    exact infra_75s_dEq_sub hwY π hπ (by rintro ((i | j) | z) <;> rfl)
      (by rintro ((i | j) | z) <;> rfl)


/-- **Recursion step (Prop 7.5 proof, aec.tex 2900).** At closed levels, if `Y` is
all-dominated over `X + b` and the image `d` of a bounded list `c` in a level-`μ` extension `N`
has the correct full type over `X` jointly with `b ↦ b'`, then `d` extends to an image `d'` of
any larger bounded list `c'`, again with the correct full type. -/
theorem infra_75s_es_step {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ, μ ∈ T → ∀ (hμ : μ ∈ W.eligible) (X Y : W.Object μ hμ)
        (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y))
        (hf : W.permitted (X := X) (Y := Y) f) {bIdx : Type u}
        (b : bIdx → Occurrence K S (W.asSystem hμ Y)), #bIdx < μ →
        AllDominated f hf bIdx b →
        ∀ (N : W.Object μ hμ)
          (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N))
          (hg : W.permitted (X := X) (Y := N) g)
          (b' : bIdx → Occurrence K S (W.asSystem hμ N)) {α β : Type u}
          (c : α → Occurrence K S (W.asSystem hμ Y)) (c' : β → Occurrence K S (W.asSystem hμ Y))
          (e : α → β), (∀ i, c' (e i) = c i) → #β < μ →
          ∀ d : α → Occurrence K S (W.asSystem hμ N),
          SameGaloisType (asTuple f hf (seqJoint b c))
            (⟨μ, hμ, N, g, hg, bIdx ⊕ α, seqJoint b' d⟩ : TupleOver K S W hμ X)
            (Equiv.refl _) (Equiv.refl _) →
          ∃ d' : β → Occurrence K S (W.asSystem hμ N), (∀ i, d' (e i) = d i) ∧
            SameGaloisType (asTuple f hf (seqJoint b c'))
              (⟨μ, hμ, N, g, hg, bIdx ⊕ β, seqJoint b' d'⟩ : TupleOver K S W hμ X)
              (Equiv.refl _) (Equiv.refl _) := by
  refine ⟨T5, ⟨subset_rfl, hT5.2.1, hT5.2.2⟩, ?_⟩
  intro μ _ hμ X Y f hf bIdx b hb hAll N g hg b' α β c c' e hce hβ d hGal
  exact infra_75s_es_step_iso W hW hμ X Y f hf b hb N g hg b' c c' e hce hβ (hAll β c' hβ) d hGal


/-- **The recursion along nested lists (Prop 7.5 proof, aec.tex 2900: "Suppose the image of c_n
has already been chosen with the correct full type over X. ... Saturation in N extends this bounded
match ... Relative isolation makes its full type over X correct"; reused by Lemma 8.3, aec.tex
3391).** Along nested bounded lists `c n`, each with `tp(b, c n/X)` isolated relative to `b`, a
realization `b'` of `tp(b/X)` in `N` extends to nested images `d n` with the correct full types.
REPAIR OF STUB DECOMPOSITION (Dec 9; not of the paper): the recursion of `infra_75s_embed_same`,
stated once for both Proposition 7.5 and Lemma 8.3. -/
theorem infra_75s_es_recursion {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    {μ : Cardinal.{u}} (hμ : μ ∈ W.eligible) (X Y N : W.Object μ hμ)
    (f : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ Y)) (hf : W.permitted (X := X) (Y := Y) f)
    (g : SystemArrow K S (W.asSystem hμ X) (W.asSystem hμ N)) (hg : W.permitted (X := X) (Y := N) g)
    {bIdx : Type u} (b : bIdx → Occurrence K S (W.asSystem hμ Y))
    (b' : bIdx → Occurrence K S (W.asSystem hμ N)) (hb : #bIdx < μ)
    {α : ℕ → Type u} (c : ∀ n, α n → Occurrence K S (W.asSystem hμ Y)) (e : ∀ n, α n → α (n + 1))
    (hcard : ∀ n, #(α n) < μ) (hce : ∀ n i, c (n + 1) (e n i) = c n i)
    (hisoN : ∀ n, IsRelativelyIsolated (uIdx := bIdx) (cIdx := α n)
      (asTuple f hf (seqJoint b (c n))) (Equiv.refl _))
    (hGal : SameGaloisType (asTuple f hf b)
      (⟨μ, hμ, N, g, hg, bIdx, b'⟩ : TupleOver K S W hμ X) (Equiv.refl bIdx) (Equiv.refl bIdx)) :
    ∃ d : ∀ n, α n → Occurrence K S (W.asSystem hμ N), (∀ n i, d (n + 1) (e n i) = d n i) ∧
      ∀ n, SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' (d n)⟩ : TupleOver K S W hμ X)
        (Equiv.refl _) (Equiv.refl _) := by
  classical
  let Stage : ℕ → Type u := fun n => {d : α n → Occurrence K S (W.asSystem hμ N) //
      SameGaloisType (asTuple f hf (seqJoint b (c n)))
        (⟨μ, hμ, N, g, hg, bIdx ⊕ α n, seqJoint b' d⟩ : TupleOver K S W hμ X)
        (Equiv.refl _) (Equiv.refl _)}
  -- Stage 0: "the correct full type over X" of the empty list is tp(b/X) = tp(b'/X).
  have h0 : SameGaloisType
      (asTuple f hf (seqJoint b (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ Y))))
      (⟨μ, hμ, N, g, hg, bIdx ⊕ PEmpty.{u+1},
        seqJoint b' (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ N))⟩ :
          TupleOver K S W hμ X) (Equiv.refl _) (Equiv.refl _) := by
    rcases hGal with ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, hv⟩
    refine ⟨ρ, hρ, top, f1, f2, hf1, hf2, hc, ?_⟩
    rintro (i | i)
    · exact hv i
    · exact i.elim
  have d0ex := infra_75s_es_step_iso W hW hμ X Y f hf b hb N g hg b'
    (PEmpty.elim : PEmpty.{u+1} → Occurrence K S (W.asSystem hμ Y)) (c 0)
    (PEmpty.elim : PEmpty.{u+1} → α 0) (fun i => i.elim) (hcard 0) (hisoN 0) PEmpty.elim h0
  let D0 : Stage 0 := ⟨Classical.choose d0ex, (Classical.choose_spec d0ex).2⟩
  have stepEx := fun n (s : Stage n) =>
    infra_75s_es_step_iso W hW hμ X Y f hf b hb N g hg b' (c n) (c (n + 1)) (e n) (hce n)
      (hcard (n + 1)) (hisoN (n + 1)) s.val s.property
  let step : ∀ n, Stage n → Stage (n + 1) := fun n s =>
    ⟨Classical.choose (stepEx n s), (Classical.choose_spec (stepEx n s)).2⟩
  let D : ∀ n, Stage n := fun n => Nat.rec (motive := Stage) D0 step n
  exact ⟨fun n => (D n).val, fun n i => (Classical.choose_spec (stepEx n (D n))).1 i,
    fun n => (D n).property⟩
end
end AEC
