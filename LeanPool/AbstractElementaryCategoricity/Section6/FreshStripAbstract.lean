/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStrip

/-!
# An abstract substrip tower for Proposition 6.15

The proof of `infra_615_middle_exhaust` builds the enlargement as `L ⊕ₗ (ℕ ×ₗ lvlOrder μ) ⊕ₗ R`.
The paper's strip is arbitrary: "Insert into `J` a fresh convex strip of size `µ` with countably
many
disjoint convex substrips, each of size `µ`".  Here the enlargement is an ambient order `Γ` with an
increasing sequence of subsets `X n`, each of size `µ`, each step adding a fresh substrip of size
`µ`
lying on one side of each older point.  `infra_615_tower_exhaust` is the `ω`-tower, with every stage
realized by `infra_615_realize_in_substrip`.
-/

@[expose] public section

namespace AEC
section

universe u

open Cardinal FirstOrder Function Set Sum

attribute [local instance] Classical.propDecidable

variable {K : AbstractElementaryClass.{u}}

/-- The `ω`-tower of subsets of an ambient order `Γ` over a base order `J` (embedded by `emb`). -/
structure StripTower (Γ : Type u) [LinearOrder Γ] (J : Type u) [LinearOrder J]
    (μ : Cardinal.{u}) where
  /-- The nested sets of support points of the tower indexed by its finite levels. -/
  X : ℕ → Set Γ
  /-- The embedding of the base order into the ambient tower order. -/
  emb : J ↪o Γ
  mono : ∀ n, X n ⊆ X (n + 1)
  base : ∀ j, emb j ∈ X 0
  card_base : #J = μ
  card : ∀ n, #(X n) = μ
  fresh_cardX : ∀ n, #(↥(X (n + 1) \ X n)) = μ
  side : ∀ n, ∀ x ∈ X n, (∀ a ∈ X (n + 1) \ X n, x < a) ∨ (∀ a ∈ X (n + 1) \ X n, a < x)

namespace StripTower

variable {Γ : Type u} [LinearOrder Γ] {J : Type u} [LinearOrder J] {μ : Cardinal.{u}}
  (T : StripTower Γ J μ)

theorem X_mono_le {n m : ℕ} (h : n ≤ m) : T.X n ⊆ T.X m :=
  monotone_nat_of_le_succ T.mono h

theorem baseMem (n : ℕ) (j : J) : T.emb j ∈ T.X n := T.X_mono_le (Nat.zero_le n) (T.base j)

instance [Nonempty J] (n : ℕ) : Nonempty ↥(T.X n) :=
  ⟨⟨T.emb (Classical.arbitrary J), T.baseMem n _⟩⟩

/-- Stage inclusion. -/
def inc (n : ℕ) : ↥(T.X n) ↪o ↥(T.X (n + 1)) :=
  OrderEmbedding.ofStrictMono (Set.inclusion (T.mono n)) (fun _ _ h => h)

/-- The base order inside stage `n`. -/
def bse (n : ℕ) : J ↪o ↥(T.X n) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨T.emb j, T.baseMem n j⟩)
    (fun _ _ h => T.emb.strictMono h)

/-- Stage `n` inside `Γ`. -/
def ycl (n : ℕ) : ↥(T.X n) ↪o Γ := OrderEmbedding.subtype _

theorem bse_inc (n : ℕ) : (T.bse n).trans (T.inc n) = T.bse (n + 1) :=
  RelEmbedding.ext fun _ => rfl

theorem inc_ycl (n : ℕ) : (T.inc n).trans (T.ycl (n + 1)) = T.ycl n :=
  RelEmbedding.ext fun _ => rfl

theorem bse_ycl (n : ℕ) : (T.bse n).trans (T.ycl n) = T.emb :=
  RelEmbedding.ext fun _ => rfl

/-- The fresh substrip added at step `n`, inside stage `n + 1`. -/
def fresh (n : ℕ) : Set ↥(T.X (n + 1)) := {y | y.val ∉ T.X n}

theorem fresh_card (n : ℕ) : #(↥(T.fresh n)) = μ := by
  refine (Cardinal.mk_congr
    { toFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (T.fresh_cardX n)

theorem fresh_side (n : ℕ) (x : ↥(T.X n)) :
    (∀ a ∈ T.fresh n, T.inc n x < a) ∨ (∀ a ∈ T.fresh n, a < T.inc n x) := by
  rcases T.side n x.val x.property with h | h
  · exact Or.inl fun a ha => h a.val ⟨a.property, ha⟩
  · exact Or.inr fun a ha => h a.val ⟨a.property, ha⟩

theorem push_step (P : SingleModelData K) (n : ℕ) [Nonempty J] [Nonempty Γ]
    (x : (P.E.obj ↥(T.X (n + 1))).carrier) :
    P.E.map (T.ycl (n + 2)) (P.E.map (T.inc (n + 1)) x) = P.E.map (T.ycl (n + 1)) x := by
  have h := congrArg (fun e => e x) (P.E.map_comp (T.inc (n + 1)) (T.ycl (n + 2)))
  rw [T.inc_ycl (n + 1)] at h
  simpa [Language.Embedding.comp_apply] using h.symm

theorem push_base (P : SingleModelData K) (n : ℕ) [Nonempty J] [Nonempty Γ]
    (a : (P.E.obj J).carrier) :
    P.E.map (T.ycl (n + 1)) (P.E.map (T.bse (n + 1)) a) = P.E.map T.emb a := by
  have h := congrArg (fun e => e a) (P.E.map_comp (T.bse (n + 1)) (T.ycl (n + 1)))
  rw [T.bse_ycl (n + 1)] at h
  simpa [Language.Embedding.comp_apply] using h.symm

end StripTower

/-- `infra_615_realize_in_substrip` with the colors replaced by the side condition. -/
theorem infra_615_realize_in_substrip_side
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    {I : Type u} [LinearOrder I] [Nonempty I]
    (hI : #I = μ)
    {Jt : Type u} [LinearOrder Jt] [Nonempty Jt]
    (slotEmb : I ↪o Jt) (Vs : Set Jt) (hVcard : #Vs = μ)
    (hside : ∀ i, (∀ a ∈ Vs, slotEmb i < a) ∨ (∀ a ∈ Vs, a < slotEmb i))
    (hJcard : #Jt = μ)
    {B : Model K.τ}
    (incl : Language.Embedding K.τ (P.E.obj I).carrier B.carrier)
    (hB : K.Mem B) (hstrong : K.Strong incl) (hcard : Model.card B = μ)
    {α : Type u} (d : α → B.carrier) (hα : #α < μ) :
    ∃ z : α → (P.E.obj Jt).carrier,
      LiftsTuple P.E P.D hB incl μ slotEmb d z := by
  have hVne : Vs.Nonempty :=
    Set.nonempty_coe_sort.mp (mk_ne_zero_iff.mp
      (by rw [hVcard]; exact (aleph0_pos.trans_le (P.aleph0_le hμ.1)).ne'))
  obtain ⟨a0, ha0⟩ := hVne
  refine infra_615_realize_in_substrip P hμ hI slotEmb Vs hVcard
    (fun i => if ∀ a ∈ Vs, slotEmb i < a then 0 else 1) ?_ ?_ hJcard incl hB hstrong hcard d hα
  · intro i a ha
    by_cases h : ∀ a ∈ Vs, slotEmb i < a
    · rw [ite_eq_left h]; exact ⟨fun _ => rfl, fun _ => h a ha⟩
    · rcases hside i with h' | h'
      · exact (h h').elim
      · rw [ite_eq_right h]; simp [not_lt.mpr (h' a ha).le]
  · intro i a ha
    by_cases h : ∀ a ∈ Vs, slotEmb i < a
    · rw [ite_eq_left h]; simp [not_lt.mpr (h a ha).le]
    · rcases hside i with h' | h'
      · exact (h h').elim
      · rw [ite_eq_right h]; simp [h' a ha]

section Tower

variable {Γ : Type u} [LinearOrder Γ] [Nonempty Γ] {J : Type u} [LinearOrder J] [Nonempty J]

omit [Nonempty Γ] in
/-- One stage of the tower: the abstract analog of `infra_615_middle_step`. -/
theorem infra_615_tower_step
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    (T : StripTower Γ J μ)
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hcard : Model.card B = μ)
    (hL : ClosedLevel K P.E P.D P.g μ)
    {n : ℕ} {M M' : Model K.τ}
    (j : Language.Embedding K.τ M.carrier B.carrier) (_hj : K.Strong j)
    (hM : Model.card M < μ)
    (j' : Language.Embedding K.τ M'.carrier B.carrier) (hj' : K.Strong j')
    (hM' : Model.card M' < μ)
    (ι : M.carrier → M'.carrier) (hι : ∀ x, j' (ι x) = j x)
    (prev : Language.Embedding K.τ M.carrier
      (P.E.obj ↥(T.X (n + 1))).carrier)
    (_hprev : K.Strong prev)
    (hlift : LiftsTuple P.E P.D hB f μ (T.bse (n + 1)) (fun x => j x) prev) :
    ∃ step : Language.Embedding K.τ M'.carrier
        (P.E.obj ↥(T.X (n + 2))).carrier,
      K.Strong step ∧
      LiftsTuple P.E P.D hB f μ (T.bse (n + 2)) (fun x => j' x) step ∧
      ∀ x, step (ι x) = P.E.map (T.inc (n + 1)) (prev x) := by
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμel
  let σ : Cardinal.{u} := max (Model.card M) ℵ₀
  have hσ : ℵ₀ ≤ σ := le_max_right _ _
  have hσμ : σ < μ := max_lt hM (P.aleph0_lt hμel)
  obtain ⟨Q, gB, gS, hQ, hgB, hgS, hcQ, hbase, htup⟩ :=
    hL.exists_tuple_amalgam hσ hσμ (le_max_left _ _) (P.E.obj J) B
      (P.E.obj ↥(T.X (n + 1))) f
      (P.E.map (T.bse (n + 1)))
      (fun x => j x) (fun x => prev x) (P.hE _) hB (P.hE _) hf (P.E.map_strong _)
      (P.card_obj_eq hμel _ T.card_base) hcard
      (P.card_obj_eq hμel _ (T.card (n + 1)))
      (fun {β} _hβ ρ hρinf hρμ p hj h₀ h₁ => hlift ρ hρinf hρμ p hj h₀ h₁)
  obtain ⟨z, hz⟩ := infra_615_realize_in_substrip_side P hμ
    (T.card (n + 1))
    (T.inc (n + 1))
    (T.fresh (n + 1)) (T.fresh_card (n + 1)) (T.fresh_side (n + 1))
    (T.card (n + 2))
    gS hQ hgS hcQ (fun x => gB (j' x)) hM'
  have hzB := infra_615_transport_emb P hμ f hB hcard
    (T.bse (n + 1)) (T.inc (n + 1))
    gB gS hQ hgB hcQ hbase (fun x => j' x) z hz
  obtain ⟨step, hstep, hstepz⟩ := exists_strong_of_liftsTuple hL hcard
    (T.bse (n + 2))
    (le_of_eq (P.card_obj_eq hμel _ (T.card (n + 2))).symm)
    j' hj' hM' hzB
  refine ⟨step, hstep, ?_, ?_⟩
  · intro β ρ hρinf hρμ p hj hBc hJc
    rw [show z = fun x => step x from funext fun x => (hstepz x).symm] at hzB
    exact hzB ρ hρinf hρμ p hj hBc hJc
  · intro x
    rw [hstepz]
    have hρinf : ℵ₀ ≤ Model.card M' ⊔ ℵ₀ := le_sup_right
    have hρμ : Model.card M' ⊔ ℵ₀ < μ := max_lt hM' (P.aleph0_lt hμel)
    have hjρ : #(M'.carrier ⊕ PUnit.{u + 1}) ≤ Model.card M' ⊔ ℵ₀ := by
      rw [mk_sum, lift_id, lift_id, mk_punit]
      exact add_le_of_le hρinf le_sup_left (one_le_aleph0.trans le_sup_right)
    have hQc : P.D.t (Model.card M' ⊔ ℵ₀) ≤ Model.card Q :=
      (hL.t_lt hρinf hρμ).le.trans hcQ.ge
    have hSc : P.D.t (Model.card M' ⊔ ℵ₀) ≤
        Model.card (P.E.obj ↥(T.X (n + 2))) :=
      (hL.t_lt hρinf hρμ).le.trans
        (le_of_eq (P.card_obj_eq hμel _ (T.card (n + 2))).symm)
    have hsame := hz (Model.card M' ⊔ ℵ₀) hρinf hρμ (fun _ : PUnit.{u + 1} => prev x)
      hjρ hQc hSc
    have hxeq : gB (j' (ι x)) = gS (prev x) := (congrArg gB (hι x)).trans (htup x)
    exact (P.D.preserves_atomic hjρ hQ (P.hE _) hQc hSc _ _ hsame
      (Sum.inl (ι x)) (Sum.inr PUnit.unit)).mp hxeq


/-- Every same-level strong extension of `E(J)` embeds into `E(Γ)` over `emb`. -/
theorem infra_615_tower_exhaust
    (P : SingleModelData K)
    {μ : Cardinal.{u}} (hμ : μ ∈ infra615Closed P)
    (T : StripTower Γ J μ)
    {B : Model K.τ}
    (f : Language.Embedding K.τ (P.E.obj J).carrier B.carrier)
    (hB : K.Mem B) (hf : K.Strong f) (hcard : Model.card B = μ) :
    ∃ g : Language.Embedding K.τ B.carrier
        (P.E.obj Γ).carrier,
      K.Strong g ∧ ∀ a, g (f a) = P.E.map T.emb a := by
  classical
  have hμel : μ ∈ P.eligible := hμ.1
  have : CategoricalUnbounded K := P.D.categoricalUnbounded
  have hμinf : ℵ₀ ≤ μ := P.aleph0_le hμel
  have hL : ClosedLevel K P.E P.D P.g μ :=
    ClosedLevel.of_closurePoint P.tester hμel.1 hμel.2
  obtain ⟨M, j, hj, hMc, hmono, hcov, _⟩ :=
    exists_strong_tower hB (P.aleph0_le hμel) hμel.1.working.countableCof (P.ls_lt hμel)
      hcard (fun e : PEmpty.{u + 1} => e.elim)
      (by rw [mk_pempty]; exact aleph0_pos.trans_le (P.aleph0_le hμel))
  choose ι hι using hmono
  obtain ⟨z0, hz0⟩ := infra_615_realize_in_substrip_side P hμ T.card_base
    (T.bse 1) (T.fresh 0) (T.fresh_card 0)
    (fun j => T.fresh_side 0 (T.bse 0 j))
    (T.card 1)
    f hB hf hcard (fun x => j 0 x) (hMc 0)
  obtain ⟨s0, hs0, hs0z⟩ := exists_strong_of_liftsTuple hL hcard
    (T.bse 1)
    (le_of_eq (P.card_obj_eq hμel _ (T.card 1)).symm)
    (j 0) (hj 0) (hMc 0) hz0
  have hlift0 : LiftsTuple P.E P.D hB f μ (T.bse 1) (fun x => j 0 x)
      (fun x => s0 x) := by
    rw [show z0 = fun x => s0 x from funext fun x => (hs0z x).symm] at hz0
    exact hz0
  have hstep : ∀ n (prev : Language.Embedding K.τ (M n).carrier
        (P.E.obj ↥(T.X (n + 1))).carrier),
      K.Strong prev →
      LiftsTuple P.E P.D hB f μ (T.bse (n + 1)) (fun x => j n x) prev →
      ∃ step : Language.Embedding K.τ (M (n + 1)).carrier
          (P.E.obj ↥(T.X (n + 2))).carrier,
        K.Strong step ∧
        LiftsTuple P.E P.D hB f μ (T.bse (n + 2))
          (fun x => j (n + 1) x) step ∧
        ∀ x, step (ι n x) =
          P.E.map (T.inc (n + 1)) (prev x) :=
    fun n prev hp hl => infra_615_tower_step P hμ T f hB hf hcard hL (j n) (hj n) (hMc n)
      (j (n + 1)) (hj (n + 1)) (hMc (n + 1)) (ι n) (hι n) prev hp hl
  let S : ∀ n, {s : Language.Embedding K.τ (M n).carrier
      (P.E.obj ↥(T.X (n + 1))).carrier //
      K.Strong s ∧
        LiftsTuple P.E P.D hB f μ (T.bse (n + 1)) (fun x => j n x) s} :=
    fun n => Nat.rec (motive := fun n => {s : Language.Embedding K.τ (M n).carrier
        (P.E.obj ↥(T.X (n + 1))).carrier //
        K.Strong s ∧ LiftsTuple P.E P.D hB f μ (T.bse (n + 1))
          (fun x => j n x) s})
      ⟨s0, hs0, hlift0⟩
      (fun n P =>
        let e := hstep n P.val P.property.1 P.property.2
        ⟨Classical.choose e, (Classical.choose_spec e).1, (Classical.choose_spec e).2.1⟩) n
  have hS : ∀ n x, (S (n + 1)).val (ι n x) =
      P.E.map (T.inc (n + 1)) ((S n).val x) :=
    fun n x => (Classical.choose_spec (hstep n (S n).val (S n).property.1 (S n).property.2)).2.2 x
  let h : ∀ n, Language.Embedding K.τ (M n).carrier
      (P.E.obj Γ).carrier :=
    fun n => (P.E.map (T.ycl (n + 1))).comp (S n).val
  have hh : ∀ n, K.Strong (h n) := fun n =>
    K.strong_trans _ _ (S n).property.1 (P.E.map_strong _)
  have hcoh : ∀ n x y, j (n + 1) y = j n x → (h (n + 1)) y = (h n) x := by
    intro n x y hxy
    have hy : y = ι n x := (j (n + 1)).injective (hxy.trans (hι n x).symm)
    rw [hy]
    change P.E.map (T.ycl (n + 2)) ((S (n + 1)).val (ι n x)) =
      P.E.map (T.ycl (n + 1)) ((S n).val x)
    rw [hS n x]
    exact T.push_step P n ((S n).val x)
  obtain ⟨F, hF, hFj⟩ := exists_strong_of_nat_exhaustion hB (P.hE Γ) M j hj
    (fun n x => ⟨ι n x, hι n x⟩) hcov h hh hcoh
  refine ⟨F, hF, fun a => ?_⟩
  obtain ⟨n, x, hx⟩ := hcov (f a)
  rw [← hx, hFj]
  have hfix : (S n).val x = P.E.map (T.bse (n + 1)) a := by
    have hρinf : ℵ₀ ≤ Model.card (M n) ⊔ ℵ₀ := le_sup_right
    have hρμ : Model.card (M n) ⊔ ℵ₀ < μ := max_lt (hMc n) (P.aleph0_lt hμel)
    have hjρ : #((M n).carrier ⊕ PUnit.{u + 1}) ≤ Model.card (M n) ⊔ ℵ₀ := by
      rw [mk_sum, lift_id, lift_id, mk_punit]
      exact add_le_of_le hρinf le_sup_left (one_le_aleph0.trans le_sup_right)
    have hBc : P.D.t (Model.card (M n) ⊔ ℵ₀) ≤ Model.card B :=
      (hL.t_lt hρinf hρμ).le.trans hcard.ge
    have hGc : P.D.t (Model.card (M n) ⊔ ℵ₀) ≤
        Model.card (P.E.obj ↥(T.X (n + 1))) :=
      (hL.t_lt hρinf hρμ).le.trans
        (le_of_eq (P.card_obj_eq hμel _ (T.card (n + 1))).symm)
    have hsame := (S n).property.2 (Model.card (M n) ⊔ ℵ₀) hρinf hρμ
      (fun _ : PUnit.{u + 1} => a) hjρ hBc hGc
    exact (P.D.preserves_atomic hjρ hB (P.hE _) hBc hGc _ _ hsame
      (Sum.inl x) (Sum.inr PUnit.unit)).mp hx
  change P.E.map (T.ycl (n + 1)) ((S n).val x) =
    P.E.map T.emb a
  rw [hfix]
  exact T.push_base P n a


end Tower

end
end AEC
