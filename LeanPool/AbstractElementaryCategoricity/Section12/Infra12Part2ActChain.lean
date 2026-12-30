/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BoundaryMatch

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:495-497
- step: (g) the alternating chain: at a level of countable cofinality, countable bounded
  exhaustions of both tops and alternating forward and backward steps give one matched family
  covering both tops, every finite part of which satisfies (15).
- excerpt: aec.tex 4786 "Since cf(µ) = ℵ0, choose countable bounded exhaustions of both tops and
  alternate these two steps so that both are covered."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION (refined Dec 15: the level hypotheses ls K + ℵ₀
  < µ and t(κ) < µ for κ < µ were added, "sufficiently closed", so that diagrams of bounded stages
  and their finite parts are computed in the tops): piece of `infra_12_2_succ_active` (fewer-axis
  lifting on one common class `infra_12_2_act_fewer`, top cardinality `infra_12_2_act_card`, the
  empty match `infra_12_2_act_match_empty`, the forward step `infra_12_2_act_forward`, the backward
  step `infra_12_2_act_backward`, the alternating chain `infra_12_2_act_chain`, the union map
  `infra_12_2_act_unionmap` with atomic preservation `infra_12_2_act_atomic`, and the assembly); no
  hypothesis beyond `infra_12_2_succ_active`'s own.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_act_chain {K : AbstractElementaryClass.{u}} (SD : StableDiagram K) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (h : PrescribedBoundaryIso K X Y)
    (μ : Cardinal.{u}) (hcof : Ordinal.cof μ.ord = ℵ₀) (hls : ls K + aleph0 < μ)
    (hclosed : ∀ κ < μ, SD.t κ < μ)
    (hX : #(X.vertex Finset.univ).carrier = μ) (hY : #(Y.vertex Finset.univ).carrier = μ)
    (h0 : BoundaryMatch SD h μ (PEmpty.elim : PEmpty.{u + 1} → _) PEmpty.elim)
    (hfwd : ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ v : β → (X.vertex Finset.univ).carrier, #β < μ →
        ∃ w : β → (Y.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w))
    (hbwd : ∀ {α β : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ w : β → (Y.vertex Finset.univ).carrier, #β < μ →
        ∃ v : β → (X.vertex Finset.univ).carrier,
          BoundaryMatch SD h μ (Sum.elim a v) (Sum.elim b w)) :
    ∃ (ι : Type u) (a : ι → (X.vertex Finset.univ).carrier)
      (b : ι → (Y.vertex Finset.univ).carrier),
      Function.Surjective a ∧ Function.Surjective b ∧
        ∀ F : Set ι, F.Finite → BoundaryMatch SD h μ (fun i : F => a i) (fun i : F => b i) := by
  classical
  have hμ0 : aleph0 ≤ μ := (le_add_left le_rfl).trans hls.le
  -- t of a maximum is at most the maximum of the t's (t is monotone)
  have tmax : ∀ c d : Cardinal.{u}, SD.t (c ⊔ d) ≤ SD.t c ⊔ SD.t d := by
    intro c d
    rcases le_total c d with hcd | hcd
    · rw [sup_eq_right.2 hcd]; exact le_sup_right
    · rw [sup_eq_left.2 hcd]; exact le_sup_left
  -- restriction of the invariant (15) along a reindexing of a bounded match
  have restrict : ∀ {α α' : Type u} (a : α → (X.vertex Finset.univ).carrier)
      (b : α → (Y.vertex Finset.univ).carrier), #α < μ → BoundaryMatch SD h μ a b →
      ∀ ρ : α' → α, BoundaryMatch SD h μ (fun i => a (ρ i)) (fun i => b (ρ i)) := by
    intro α α' a b hα hab ρ γ occ hlt σ hσ hσinf hXσ hYσ
    have hγ : #γ < μ := (Cardinal.mk_le_of_injective Sum.inr_injective).trans_lt hlt
    have hαγ : #(α ⊕ γ) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]; exact add_lt_of_lt hμ0 hα hγ
    set σ1 := σ ⊔ #(α ⊕ γ) ⊔ (ls K + aleph0) with hσ1
    have h1σ : σ ≤ σ1 := le_sup_left.trans le_sup_left
    have h1αγ : #(α ⊕ γ) ≤ σ1 := le_sup_right.trans le_sup_left
    have h1ls : ls K + aleph0 ≤ σ1 := le_sup_right
    have ht1 : SD.t σ1 ≤ μ := by
      refine (tmax _ _).trans (sup_le ((tmax _ _).trans (sup_le ?_ (hclosed _ hαγ).le))
        (hclosed _ hls).le)
      rw [← hX]; exact hXσ
    have hX1 : SD.t σ1 ≤ Model.card (X.vertex Finset.univ) := by rw [Model.card, hX]; exact ht1
    have hY1 : SD.t σ1 ≤ Model.card (Y.vertex Finset.univ) := by rw [Model.card, hY]; exact ht1
    have H := hab occ hαγ σ1 h1αγ (hσinf.trans h1σ) hX1 hY1
    have H' := SD.same_relevel h1αγ (hσinf.trans h1σ) hσinf le_rfl h1σ
      ((le_add_right le_rfl).trans h1ls) (X.inK _) (Y.inK _) hX1 hY1 hX1 hY1 hXσ hYσ _ _ H hσ
      (Sum.map ρ id)
    convert H' using 2 <;> rename_i i <;> rcases i with i | i <;> rfl
  -- countable bounded exhaustions (cf µ = ℵ₀)
  have exhaust : ∀ (A : Type u), #A = μ →
      ∃ S : ℕ → Set A, (∀ k, #(S k) < μ) ∧ ∀ x, ∃ k, x ∈ S k := by
    intro A hA
    have hW : #(μ.ord.ToType) = μ := by simp
    obtain ⟨eA⟩ : Nonempty (A ≃ μ.ord.ToType) := Cardinal.eq.1 (hA.trans hW.symm)
    obtain ⟨s, hs, hscard⟩ := Order.exists_cof_eq μ.ord.ToType
    rw [Ordinal.cof_toType, hcof] at hscard
    have hsne : s.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      rintro rfl
      rw [Cardinal.mk_eq_zero] at hscard
      exact Cardinal.aleph0_ne_zero hscard.symm
    have hsc : s.Countable := Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 hscard.le)
    obtain ⟨g, rfl⟩ := hsc.exists_eq_range hsne
    have htype : Ordinal.type (α := μ.ord.ToType) (· < ·) = (#(μ.ord.ToType)).ord := by
      rw [hW, Ordinal.type_toType]
    refine ⟨fun k => {x | eA x ≤ g k}, fun k => ?_, fun x => ?_⟩
    · have hIio : #(Set.Iio (g k)) < μ := by
        have := Cardinal.mk_Iio_lt (g k) htype.symm
        rwa [hW] at this
      have hIic : #(Set.Iic (g k)) < μ := by
        rw [← Set.insert_Iio]
        exact (Cardinal.mk_insert_le).trans_lt
          (add_lt_of_lt hμ0 hIio (Cardinal.one_lt_aleph0.trans_le hμ0))
      refine (Cardinal.mk_le_of_injective (f := fun x : {x | eA x ≤ g k} =>
        (⟨eA x.val, x.property⟩ : Set.Iic (g k))) ?_).trans_lt hIic
      intro x y hxy
      exact Subtype.ext (eA.injective (congrArg Subtype.val hxy))
    · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hs (eA x)
      exact ⟨k, hk⟩
  obtain ⟨SX, hSX, hSXc⟩ := exhaust _ hX
  obtain ⟨SY, hSY, hSYc⟩ := exhaust _ hY
  -- the stages of the alternating chain
  let St := Σ α : Type u, {p : (α → (X.vertex Finset.univ).carrier) ×
    (α → (Y.vertex Finset.univ).carrier) // #α < μ ∧ BoundaryMatch SD h μ p.1 p.2}
  let fw : ∀ (s : St) (k : ℕ), SX k → (Y.vertex Finset.univ).carrier := fun s k =>
    Classical.choose
      (hfwd s.2.val.1 s.2.val.2 s.2.property.1 s.2.property.2 (fun x : SX k => x.val) (hSX k))
  have hfw : ∀ (s : St) (k : ℕ), BoundaryMatch SD h μ (Sum.elim s.2.val.1 (fun x : SX k => x.val))
      (Sum.elim s.2.val.2 (fw s k)) := fun s k =>
    Classical.choose_spec
      (hfwd s.2.val.1 s.2.val.2 s.2.property.1 s.2.property.2 (fun x : SX k => x.val) (hSX k))
  have hsz1 : ∀ (s : St) (k : ℕ), #(s.1 ⊕ SX k) < μ := fun s k => by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    exact add_lt_of_lt hμ0 s.2.property.1 (hSX k)
  let bw : ∀ (s : St) (k : ℕ), SY k → (X.vertex Finset.univ).carrier := fun s k =>
    Classical.choose (hbwd _ _ (hsz1 s k) (hfw s k) (fun y : SY k => y.val) (hSY k))
  have hbw : ∀ (s : St) (k : ℕ), BoundaryMatch SD h μ
      (Sum.elim (Sum.elim s.2.val.1 (fun x : SX k => x.val)) (bw s k))
      (Sum.elim (Sum.elim s.2.val.2 (fw s k)) (fun y : SY k => y.val)) := fun s k =>
    Classical.choose_spec (hbwd _ _ (hsz1 s k) (hfw s k) (fun y : SY k => y.val) (hSY k))
  have hsz2 : ∀ (s : St) (k : ℕ), #((s.1 ⊕ SX k) ⊕ SY k) < μ := fun s k => by
    rw [Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.lift_id]; exact add_lt_of_lt hμ0 (hsz1 s k) (hSY k)
  let next : St → ℕ → St := fun s k =>
    ⟨(s.1 ⊕ SX k) ⊕ SY k, ⟨(Sum.elim (Sum.elim s.2.val.1 (fun x : SX k => x.val)) (bw s k),
      Sum.elim (Sum.elim s.2.val.2 (fw s k)) (fun y : SY k => y.val)), hsz2 s k, hbw s k⟩⟩
  let s0 : St := ⟨PEmpty, ⟨(PEmpty.elim, PEmpty.elim),
    by rw [Cardinal.mk_eq_zero]; exact Cardinal.aleph0_pos.trans_le hμ0, h0⟩⟩
  let stage : ℕ → St := fun k => Nat.rec s0 (fun k s => next s k) k
  have hstage : ∀ k, stage (k + 1) = next (stage k) k := fun k => rfl
  -- lifting a coordinate to a later stage
  let up : ∀ {k m : ℕ}, k ≤ m → (stage k).1 → (stage m).1 := fun {k m} hkm =>
    Nat.leRecOn hkm (fun {j} x => (Sum.inl (Sum.inl x) : (stage (j + 1)).1))
  have hup : ∀ {k m : ℕ} (hkm : k ≤ m) (x : (stage k).1),
      (stage m).2.val.1 (up hkm x) = (stage k).2.val.1 x ∧
        (stage m).2.val.2 (up hkm x) = (stage k).2.val.2 x := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => intro x; simp [up, Nat.leRecOn_self]
    | succ m hkm ihm =>
      intro x
      have : up (Nat.le_succ_of_le hkm) x = (Sum.inl (Sum.inl (up hkm x)) : (stage (m + 1)).1) :=
        Nat.leRecOn_succ hkm _
      rw [this]
      exact ihm x
  let ι := Σ k : ℕ, (stage k).1
  refine ⟨ι, fun p => (stage p.1).2.val.1 p.2, fun p => (stage p.1).2.val.2 p.2, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := hSXc x
    exact ⟨⟨k + 1, (Sum.inl (Sum.inr ⟨x, hk⟩) : (stage (k + 1)).1)⟩, rfl⟩
  · intro y
    obtain ⟨k, hk⟩ := hSYc y
    exact ⟨⟨k + 1, (Sum.inr ⟨y, hk⟩ : (stage (k + 1)).1)⟩, rfl⟩
  · intro F hF
    obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ F, p.1 ≤ M :=
      ⟨hF.toFinset.sup Sigma.fst, fun p hp => Finset.le_sup (f := Sigma.fst) (hF.mem_toFinset.2 hp)⟩
    have H : BoundaryMatch SD h μ
        (fun p : F => (stage M).2.val.1 (up (hM p.val p.property) p.val.2))
        (fun p : F => (stage M).2.val.2 (up (hM p.val p.property) p.val.2)) :=
      restrict (stage M).2.val.1 (stage M).2.val.2 (stage M).2.property.1 (stage M).2.property.2
        (fun p : F => up (hM p.val p.property) p.val.2)
    have ha : (fun p : F => (stage p.val.1).2.val.1 p.val.2) =
        fun p : F => (stage M).2.val.1 (up (hM p.val p.property) p.val.2) :=
      funext fun p => ((hup (hM p.val p.property) p.val.2).1).symm
    have hb : (fun p : F => (stage p.val.1).2.val.2 p.val.2) =
        fun p : F => (stage M).2.val.2 (up (hM p.val p.property) p.val.2) :=
      funext fun p => ((hup (hM p.val p.property) p.val.2).2).symm
    change BoundaryMatch SD h μ (fun p : F => (stage p.val.1).2.val.1 p.val.2)
      (fun p : F => (stage p.val.1).2.val.2 p.val.2)
    rw [ha, hb]
    exact H

end
end AEC
