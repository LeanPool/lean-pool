/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sEbEngine
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSccPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Infra78sSccCopy
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra613sTrans

/-!
- result: Proposition 7.8 (isolated realizations), arbitrary working scheme
- step: the successor bookkeeping closure — enlarge the bookkeeping sets of a successor stage so
  that they serve all at-most-λ requests of the preceding stage (level-λ pairs and Lemma 6.9
  copies), keeping the pair, the arrows and size ≤ ρ
- excerpt: aec.tex 2969 "At successor stages, process all at-most-λ lists in the current parameter
  sets. There are at most ρ^λ = ρ of them. Mixed Löwenheim--Skolem supplies the requested level-λ
  pairs. Lemma 6.9 supplies copies of each top list in the current base, at the test sizes below λ
  and with the displayed exception estimate. Their total number of coordinates is at most ρ."
- note: piece of `infra_78s_eb_succ`; general-scheme counterpart of the single-model RnextClosure /
  Bookkeeping (successor part). Enlarging the bookkeeping sets does not change the pair, so the
  dichotomy of the step is kept. Proved (Dec 8) from `infra_78s_scc_pair` and `infra_78s_scc_copy`;
  the list requests are served through one representative list per (subset of λ, values in S_i).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {μ κ : Cardinal.{u}} {hμ : μ ∈ W.eligible}
  {hκ : κ ∈ W.eligible} {X : W.Object μ hμ} {p : TupleOver K S W hμ X}
  {seq : ApproximationSequence p} {ρ : Cardinal.{u}}

/-- **The successor bookkeeping closure.** -/
theorem infra_78s_sc_close (W : WorkingScheme K S) (hW : IsWorkingPackage W)
    [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5)
    (_Cl : General.LevelClosure W T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ μ κ ρ, μ ∈ T → κ ∈ T → ∀ (hμ : μ ∈ W.eligible) (hκ : κ ∈ W.eligible),
        μ < ρ → ρ ^ μ = ρ → Order.succ ρ < κ →
        ∀ (X : W.Object μ hμ) (p : TupleOver K S W hμ X) (θ : Cardinal.{u}), ℵ₀ ≤ θ → θ < μ →
        (Finite p.idx ∨ (#p.idx ≤ θ ∧ General.ContinuityTiedAt p hκ)) → p.ν = μ →
        ∀ (seq : ApproximationSequence p) (s : General.Stage78 W hμ hκ X p seq ρ),
          ∀ (t : General.Stage78 W hμ hκ X p seq ρ) (f : General.StageArr78 s t),
          ∃ t', ∃ f' : General.StageArr78 s t',
            General.BkS178 s t' f' ∧ General.BkS278 s t' f' ∧
              (General.DichS78 s t f → General.DichS78 s t' f') := by
  classical
  obtain ⟨Tc, hc, Hc⟩ := infra_78s_scc_copy W hW T5 hT5
  refine ⟨Tc, hc, ?_⟩
  intro μ κ ρ hμT hκT hμ hκ hμρ hpow hρκ X p θ hθ hθμ hp hν seq s t f
  have hμ0 : ℵ₀ ≤ μ := W.eligible_infinite μ hμ
  have hμκ : μ < κ := hμρ.trans ((Order.lt_succ_of_not_isMax (not_isMax ρ)).trans hρκ)
  have hρ0 : ℵ₀ ≤ ρ := hμ0.trans hμρ.le
  have hμρ' : μ ≤ ρ := hμρ.le
  have hρne : ρ ≠ 0 := (Cardinal.aleph0_pos.trans_le hρ0).ne'
  have hUn : ∀ {α ι : Type u} (F : ι → Set α), #ι ≤ ρ → (∀ i, #(F i) ≤ ρ) → #(⋃ i, F i) ≤ ρ :=
    fun F h1 h2 => (Cardinal.mk_iUnion_le F).trans (Cardinal.mul_le_of_le hρ0 h1 (ciSup_le' h2))
  have hsub : ∀ {α : Type u} (A : Set α), #A ≤ ρ → #{B : Set A // #B ≤ μ} ≤ ρ := by
    intro α A hA
    refine (Cardinal.mk_bounded_set_le A μ).trans ?_
    exact (Cardinal.power_le_power_right (max_le hA hρ0)).trans hpow.le
  -- "There are at most ρ^λ = ρ of them": the requests of the preceding stage
  -- (1) "Mixed Löwenheim--Skolem supplies the requested level-λ pairs"
  let Pr := {A : Set s.R // #A ≤ μ} × {B : Set s.Sb // #B ≤ μ}
  have hPr : #Pr ≤ ρ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le hρ0 (hsub _ s.R_card) (hsub _ s.S_card)
  have hP := fun ab : Pr => infra_78s_scc_pair hW hμ hκ hμκ.le t.j t.j_arrow
    (f.fX.mapOcc '' (Subtype.val '' ab.1.val)) (f.fY.mapOcc '' (Subtype.val '' ab.2.val))
    (Cardinal.mk_image_le.trans (Cardinal.mk_image_le.trans ab.1.property))
    (Cardinal.mk_image_le.trans (Cardinal.mk_image_le.trans ab.2.property))
  choose A V fa fv incl hfa hfv hincl hsq hcA hcB hrA hrB using hP
  -- (2) "Lemma 6.9 supplies copies of each top list in the current base": one representative
  -- list per subset of `λ` and values in `S_i`
  let Rp := Σ U : Set (Quotient.out μ), (U → s.Sb)
  have hRp : #Rp ≤ ρ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_mk_mul_iSup _).trans (Cardinal.mul_le_of_le hρ0 ?_ (ciSup_le' fun U
      => ?_))
    · rw [Cardinal.mk_set, Cardinal.mk_out]
      exact (Cardinal.power_le_power_right
        ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hρ0)).trans hpow.le
    · rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
      refine (Cardinal.power_le_power_right s.S_card).trans
        ((Cardinal.power_le_power_left hρne ?_).trans hpow.le)
      exact (Cardinal.mk_set_le U).trans (Cardinal.mk_out μ).le
  have hC := fun r : Rp => Hc μ κ hκT hμκ hμ0 hκ t.j t.j_arrow
    (fun u : r.1 => f.fY.mapOcc (r.2 u).val) ((Cardinal.mk_set_le r.1).trans (Cardinal.mk_out μ).le)
  choose κI fam hκI hfam using hC
  -- the enlarged bookkeeping sets; "Their total number of coordinates is at most ρ"
  let R' : Set (Occurrence K S (W.asSystem hκ t.Xo)) :=
    t.R ∪ (⋃ ab, Set.range (fa ab).mapOcc) ∪ (⋃ r, ⋃ l, Set.range (fam r l))
  let Sb' : Set (Occurrence K S (W.asSystem hκ t.Yo)) :=
    t.Sb ∪ (⋃ ab, Set.range (fv ab).mapOcc) ∪ t.j.mapOcc '' R'
  have hR' : #R' ≤ ρ := by
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0
      ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0 t.R_card
        (hUn _ hPr fun ab => (hrA ab).trans hμρ'))) (hUn _ hRp fun r => hUn _ ?_ fun l => ?_))
    · rw [hκI r]; exact hμρ'
    · exact Cardinal.mk_range_le.trans ((Cardinal.mk_set_le r.1).trans ((Cardinal.mk_out
      μ).le.trans hμρ'))
  have hS' : #Sb' ≤ ρ :=
    (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0
      ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hρ0 t.S_card
        (hUn _ hPr fun ab => (hrB ab).trans hμρ'))) (Cardinal.mk_image_le.trans hR'))
  let t' : General.Stage78 W hμ hκ X p seq ρ :=
    { Xo := t.Xo, Yo := t.Yo, j := t.j, j_arrow := t.j_arrow, ι := t.ι, ι_arrow := t.ι_arrow,
      b := t.b, R := R', Sb := Sb', R_card := hR', S_card := hS',
      R_sub_S := fun x hx => Or.inr hx,
      anchors := fun a k => Or.inl (Or.inl (t.anchors a k)),
      b_mem := fun a => Or.inl (Or.inl (t.b_mem a)),
      mark_type := t.mark_type, inv5 := t.inv5 }
  let f' : General.StageArr78 s t' :=
    ⟨f.fX, f.fY, f.hfX, f.hfY, f.sq, f.ι_comp, f.b_comp,
      f.R_mono.trans fun x h => Or.inl (Or.inl h), f.S_mono.trans fun x h => Or.inl (Or.inl h)⟩
  refine ⟨t', f', ?_, ?_, fun h => h⟩
  · -- the pairs
    intro A0 B0 hA0 hB0 hA hB
    let ab : Pr := (⟨Subtype.val ⁻¹' A0,
        (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans hA⟩,
      ⟨Subtype.val ⁻¹' B0, (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective).trans hB⟩)
    have hvA : Subtype.val '' (Subtype.val ⁻¹' A0 : Set s.R) = A0 := by
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hA0
    have hvB : Subtype.val '' (Subtype.val ⁻¹' B0 : Set s.Sb) = B0 := by
      rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.2 hB0
    refine ⟨A ab, V ab, fa ab, fv ab, incl ab, hfa ab, hfv ab, hincl ab, hsq ab, ?_, ?_, ?_, ?_⟩
    · intro x hx; apply hcA ab
      change x ∈ f.fX.mapOcc '' (Subtype.val '' (Subtype.val ⁻¹' A0 : Set s.R))
      rw [hvA]; exact hx
    · intro x hx; apply hcB ab
      change x ∈ f.fY.mapOcc '' (Subtype.val '' (Subtype.val ⁻¹' B0 : Set s.Sb))
      rw [hvB]; exact hx
    · exact fun x hx => Or.inl (Or.inr (Set.mem_iUnion.2 ⟨ab, hx⟩))
    · exact fun x hx => Or.inl (Or.inr (Set.mem_iUnion.2 ⟨ab, hx⟩))
  · -- the copies, through the representative of the list
    intro J d hJ hdS
    have hJo : #J ≤ #(Quotient.out μ) := hJ.trans (Cardinal.mk_out μ).ge
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hJo
    let e : J ≃ Set.range emb := Equiv.ofInjective emb emb.injective
    let r : Rp := ⟨Set.range emb, fun u => ⟨d (e.symm u), hdS _⟩⟩
    refine ⟨κI r, fun l a => fam r l (e a), (hκI r).ge, ?_, fun l a => ?_, fun {ι} Z hι => ?_⟩
    · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hκI r]
      exact (Cardinal.mul_le_of_le hμ0 le_rfl hJ).trans_lt hμκ
    · exact Or.inr (Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨l, ⟨e a, rfl⟩⟩⟩)
    · refine le_trans ?_ (hfam r Z hι)
      refine Cardinal.mk_le_of_injective (f := fun l => ⟨l.val, fun h => l.property ?_⟩)
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
      refine (W.diagram_reindex _ _ (Equiv.sumCongr e (Equiv.refl ι)) _ _).2
        (infra_613s_diagramEq_of_eq h (fun x => ?_) (fun x => ?_))
      · rcases x with x | x <;> rfl
      · rcases x with x | x
        · change fam r l x = fam r l (e (e.symm x))
          rw [Equiv.apply_symm_apply]
        · rfl

end
end AEC
