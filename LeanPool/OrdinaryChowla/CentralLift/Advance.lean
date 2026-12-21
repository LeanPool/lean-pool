/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Paths

/-! # A single central lift on the surviving vertices

Each vertex receives one integer polynomial. The conclusion holds on
every retained arc with the original comparison constants.
-/

@[expose] public section
noncomputable section

/-! ## Solving the simultaneous congruences on the regular unions -/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.Marked

variable {α ι : Type*} {F : System α ι} (M : Marked F)
variable {x y : α} {p q k : ℕ} {A B : Finset (Pt α)} {τ σ : Coeff}
variable {S : α → Finset (Pt α)}

/-- Every eligible branch, including all comparisons to a repeated label. -/
def Solves (x : α) (k : ℕ) (A : Finset (Pt α)) (τ : Coeff) : Prop :=
  ∀ ⦃x' r a D⦄, (x', r) ∈ A → r ≠ k → r ∉ M.bad x →
    F.Comp F.limit (x, k) (x', r) a D → Level F.pos.d k (D + shift r τ)

lemma local_solution (hk : k ∈ F.P) (x : α) (hA : F.Cluster F.limit A) :
    ∃ τ, Degree F.pos.d τ ∧ M.Solves x k A τ := by
  let R (r : ℕ) (D : Coeff) := r ≠ k ∧ r ∉ M.bad x ∧
    ∃ x' a, (x', r) ∈ A ∧ F.Comp F.limit (x, k) (x', r) a D
  have hcop (r D) (hR : R r D) : Nat.Coprime r k := by
    obtain ⟨hne, _, x', a, hx', _⟩ := hR
    exact (Nat.coprime_primes (F.pos.prime _ (hA.1 _ hx')) (F.pos.prime _ hk)).mpr hne
  have hcompat (r D) (hR : R r D) (s L) (hS : R s L) :
      Level F.pos.d k (shift r L - shift s D) := by
    obtain ⟨_, hxr, x', a, hx', hD⟩ := hR
    obtain ⟨_, hxs, y', b, hy', hL⟩ := hS
    obtain ⟨e, B, hB⟩ := hA.2 _ hx' _ hy'
    exact M.triangle hk (hA.1 _ hx') (hA.1 _ hy') hxr hxs hD hL hB
  obtain ⟨τ, hτ, hsol⟩ := simultaneous F.pos.d k R hcop hcompat
  exact ⟨τ, hτ, fun _ _ _ _ hv hn hb hd => hsol _ _ ⟨hn, hb, _, _, hv, hd⟩⟩

lemma joint_solution (hk : k ∈ F.P) (W : Finset α)
    (hS : ∀ x ∈ W, F.Cluster F.limit (S x)) :
    ∃ τ : α → Coeff, (∀ x, Degree F.pos.d (τ x)) ∧
      ∀ x ∈ W, M.Solves x k (S x) (τ x) := by
  classical
  have hc (x) : ∃ t, Degree F.pos.d t ∧ (x ∈ W → M.Solves x k (S x) t) := by
    by_cases hx : x ∈ W
    · obtain ⟨t, ht, hs⟩ := M.local_solution hk x (hS x hx)
      exact ⟨t, ht, fun _ => hs⟩
    · exact ⟨0, fun _ _ => rfl, fun h => (hx h).elim⟩
  exact ⟨fun x => (hc x).choose, fun x => (hc x).choose_spec.1,
    fun x hx => (hc x).choose_spec.2 hx⟩

/-- Excluded labels may vary with the vertex. -/
def banned (k : ℕ) (x y : α) := insert k (M.bad x ∪ M.bad y)

lemma label_survives (hB : F.Cluster F.limit B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < B.card) :
    ∃ v ∈ B, v.2 ≠ k ∧ v.2 ∉ M.bad x ∧ v.2 ∉ M.bad y := by
  by_contra! hn
  have hmap (v) (hv : v ∈ B) : v.2 ∈ M.banned k x y := by
    by_cases he : v.2 = k
    · exact mem_insert.mpr (.inl he)
    by_cases hb : v.2 ∈ M.bad x
    · exact mem_insert_of_mem (mem_union_left _ hb)
    exact mem_insert_of_mem (mem_union_right _ (hn v hv he hb))
  have hh : (M.banned k x y).card ≤ 1 + (M.bad x).card + (M.bad y).card := by
    unfold banned
    apply (card_insert_le _ _).trans
    have hm := card_union_le (M.bad x) (M.bad y)
    omega
  apply hbig.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width F.limit)
    (fun a _ => F.thin_cluster hB a)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hh

lemma along_edge {E : Edges α} {D : Coeff} {c : Hor ι}
    (he : F.Respects E) (hbase : F.base ≤ F.limit)
    (hk : k ∈ F.P) (hxq : q ∉ M.bad x)
    (hxy : (p, q) ∈ E x y) (hD : F.Comp F.limit (x, p) (y, q) c D)
    (hA : F.Cluster F.limit A) (hB : F.Cluster F.limit B) (hx : (x, k) ∈ A) (hy : (y, k) ∈ B)
    (hτ : M.Solves x k A τ) (hσ : M.Solves y k B σ)
    {U : Finset (Pt α)} (hU : U ⊆ B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < U.card)
    (hpre : ∀ v ∈ U, ∃ a, (a, v.2) ∈ A ∧ (p, q) ∈ E a v.1) :
    Level F.pos.d k (D + shift q τ - shift p σ) := by
  obtain ⟨v, hv, hne, hrx, hry⟩ := M.label_survives (k := k) (F.cluster_mono hB hU) hbig
  obtain ⟨a, ha, he'⟩ := hpre v hv
  obtain ⟨_, _, hL⟩ := F.D_mono (he.2 he') hbase
  obtain ⟨_, _, h₁⟩ := hA.2 _ hx _ ha
  obtain ⟨_, _, h₂⟩ := hB.2 _ hy _ (hU hv)
  have hr := hB.1 _ (hU hv)
  have hcop := (Nat.coprime_primes (F.pos.prime _ hr) (F.pos.prime _ hk)).mpr hne
  exact correct_edge hcop
    (M.square hk hr (he.1 hxy).1 (he.1 hxy).2.1 hxq hrx hD h₁ h₂ hL)
    (hτ ha hne hrx h₁) (hσ (hU hv) hne hry h₂)

end Chowla.CentralLift.Marked

end

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : System α ι}
variable {C σ θ : ℝ} {E E' Es Ew : Edges α} {V W S : Finset α} {r : ℕ}

theorem System.Ready.base_le (h : F.Ready C σ θ) : F.base ≤ F.limit := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have h₁ := F.le_outer hc
  exact ((h.radius _).trans h₁).trans ((F.le_grow (hc.trans h₁)).trans h.hsmall)

/-- A degree-bounded correction that brings each retained comparison to level `r`. -/
def Lifted (F : System α ι) (E' : Edges α) (r : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p, q) ∈ E' x y →
    ∀ ⦃c A⦄, F.Comp F.base (x, p) (y, q) c A →
      Level F.pos.d r (A + shift q (τ x) - shift p (τ y))

namespace Marked
variable [Fintype α] [DecidableEq α] (M : Marked F)

/-- At least one matched label avoids the two forbidden sets. -/
def Room : Prop := ∀ x y : α,
  ((1 + (M.bad x).card + (M.bad y).card : ℝ) * width F.limit) < F.N ^ ((995 : ℝ) / 1000)

omit [DecidableEq α] in
theorem complete (h : F.Ready C σ θ) (he : F.Respects E) (hr : r ∈ F.P)
    (hroom : M.Room) (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hw : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x, r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p, q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p, q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p, q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  classical
  let U (x : α) := F.through (F.radii C 11) F.threshold (x, r)
  have hu x hx := F.last_union h (hreg x hx) (hreach x hx)
  obtain ⟨τ, hτ, hsol⟩ := M.joint_solution (S := U) hr W (fun x hx => (hu x hx).2.1)
  refine ⟨τ, hτ, ?_⟩
  intro x y p q hxy c A hA
  obtain ⟨hx, hy, hE⟩ := hsub hxy
  obtain ⟨S₁, S₂, hS₁, hS₂, hx', hy', hm₁, hm₂, hmatch⟩ :=
    F.matched_last h he hg (hw hx) (hw hy) hE (hreach x hx)
  have h₁ := (hu x hx).2.2 S₁ hS₁ hx' hm₁
  have h₂ := (hu y hy).2.2 S₂ hS₂ hy' hm₂
  have hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < S₂.card := by
    exact_mod_cast (hroom x y).trans_le ((h.lower le_rfl le_rfl).trans hm₂)
  have hxy' := (hg.choose_spec.2 (hw hx) (hw hy) hE).1
  refine M.along_edge he h.base_le hr (hmark hxy) hxy' (F.extend hA h.base_le)
    (hu x hx).2.1 (hu y hy).2.1 (hu x hx).1 (hu y hy).1 (hsol x hx) (hsol y hy)
    h₂ hbig ?_
  intro v hv
  obtain ⟨a, ha, hv'⟩ := hmatch v hv
  exact ⟨a, h₁ ha, hv'⟩

omit [DecidableEq α] in
theorem advance {Ts Tw : α → α → ℝ} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hroom : M.Room)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 7, F.Gate E Ew V r F.weak (F.radii C (4 + i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ * F.N) x)
    (hW : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x, r))
    (hpath : ∀ x ∈ W, ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x)
    (hsub : ∀ ⦃x y p q⦄, (p, q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p, q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p, q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  classical
  have hreach (x) (hx : x ∈ W) := F.propagate h he hgs (fun i hi => hgw i (by omega))
    hs hw hstart (hpath x hx)
  exact M.complete h he hr hroom (hgw 6 (by decide)) hW hreg hreach hsub hmark

end Marked
end Chowla.CentralLift
