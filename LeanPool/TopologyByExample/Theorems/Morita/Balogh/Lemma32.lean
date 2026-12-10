/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Balogh.Prop31

/-!
# Balogh's spaces: the reflection lemma (Lemma 3.2)

Lemma 3.2 of Z. Balogh, *Nonshrinking open covers and K. Morita's duality conjectures*, Topology
Appl. 115 (2001) 333–341: for a column `β` outside the model `N`, an index `γ` and a height `μ`,
some point `x` of the domain of `u`, over a column of `N` and at the same height `μ`, looks
like `(β, μ)` from the model `M`: it uses the same stages of `M` (in the directions needed), has
the same sides at them, and `u x` lists the traces of its stages outside `M`.

The proof follows the paper: the parameter `tau γ μ β` records what `(β, μ)` looks like from `M`;
the fixed maximal family `E_p` of columns satisfying the formula `φ` with pairwise disjoint new
stages has more than `κ` members (otherwise it lies in `M` and can be extended by `β`), so at
least `κ` of its members have no new stage in `M`, and the point chosen for this parameter in
Proposition 3.1 is the required `x`. Elementary submodels are replaced by explicit closure sets
(our device; see `Balogh.Models`). Nothing here is claimed as new.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, Lemma 3.2.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set
open scoped Cardinal

namespace TopologyByExample.Morita.Balogh

namespace MainArg

variable {κ : Cardinal.{0}} {ξs : Kap κ → Stage κ} {S : NbhdSystem κ ξs}

/-- A stage used in some `t¹` is never the stage of a pair in some `t²`. -/
theorem not_t1_t2 {γ γ' : Kap κ} {y y' : Pt κ} {ξ : Stage κ} {n : ℕ}
    (h1 : ξ ∈ (S.d γ y).t1) (h2 : (ξ, n) ∈ (S.d γ' y').t2) : False := by
  obtain ⟨c, hc, -⟩ := (served_iff ξ).1 ((S.valid γ y).t1_served ξ h1)
  obtain ⟨Y, hY, -⟩ := (S.valid γ' y').t2_mem (ξ, n) h2
  rw [hc] at hY
  cases hY

variable (Mo : Models S)

open Classical in
/-- The parameter recording what the point `(β, μ)` looks like from `M`, for the index `γ`. -/
def tau (γ : Kap κ) (μ : Omega1) (β : Col κ) : Param κ where
  γ := γ
  μ := μ
  r1 := (S.d γ (β, μ)).t1.filter (· ∈ Mo.MI)
  r2 := ((S.d γ (β, μ)).t2.image Prod.fst).filter (· ∈ Mo.MI)
  f1 := ((S.d γ (β, μ)).t1.filter (· ∈ Mo.MI)).filter fun ξ ↦ sideAt ξ (β, μ) = true
  T := (S.d γ (β, μ)).t2.filter (·.1 ∈ Mo.MI)

theorem mem_tau_r1 {γ : Kap κ} {μ : Omega1} {β : Col κ} {ξ : Stage κ} :
    ξ ∈ (tau Mo γ μ β).r1 ↔ ξ ∈ (S.d γ (β, μ)).t1 ∧ ξ ∈ Mo.MI := by
  classical
  simp [tau]

theorem mem_tau_r2 {γ : Kap κ} {μ : Omega1} {β : Col κ} {ξ : Stage κ} :
    ξ ∈ (tau Mo γ μ β).r2 ↔ (∃ n, (ξ, n) ∈ (S.d γ (β, μ)).t2) ∧ ξ ∈ Mo.MI := by
  classical
  simp [tau]

theorem mem_tau_f1 {γ : Kap κ} {μ : Omega1} {β : Col κ} {ξ : Stage κ} :
    ξ ∈ (tau Mo γ μ β).f1 ↔ (ξ ∈ (S.d γ (β, μ)).t1 ∧ ξ ∈ Mo.MI) ∧ sideAt ξ (β, μ) = true := by
  classical
  simp [tau]

theorem mem_tau_T {γ : Kap κ} {μ : Omega1} {β : Col κ} {q : Stage κ × ℕ} :
    q ∈ (tau Mo γ μ β).T ↔ q ∈ (S.d γ (β, μ)).t2 ∧ q.1 ∈ Mo.MI := by
  classical
  simp [tau]

theorem tau_stages (γ : Kap κ) (μ : Omega1) (β : Col κ) : (tau Mo γ μ β).stages ⊆ Mo.MI := by
  intro ξ hξ
  rcases Param.mem_stages.1 hξ with h | h | h | ⟨n, h⟩
  · exact ((mem_tau_r1 Mo).1 h).2
  · exact ((mem_tau_r2 Mo).1 h).2
  · exact ((mem_tau_f1 Mo).1 h).1.2
  · exact ((mem_tau_T Mo).1 h).2

theorem phi_tau (γ : Kap κ) (μ : Omega1) (β : Col κ) : phi S (tau Mo γ μ β) β := by
  refine ⟨fun ξ hξ ↦ ⟨((mem_tau_r1 Mo).1 hξ).1, ?_⟩, fun q hq ↦ ?_⟩
  · rw [mem_tau_f1, ← mem_tau_r1]
    exact ⟨fun h ↦ ⟨hξ, h⟩, fun h ↦ h.2⟩
  · rw [mem_tau_T]
    exact ⟨fun h ↦ ⟨h, ((mem_tau_r2 Mo).1 hq).2⟩, fun h ↦ h.1⟩

theorem disjoint_off_tau (γ : Kap κ) (μ : Omega1) (β : Col κ) :
    Disjoint (off S (tau Mo γ μ β) β) Mo.MI := by
  refine disjoint_left.2 fun ξ hξ hM ↦ hξ.2 ?_
  rcases (mem_stg S).1 hξ.1 with h | ⟨n, h⟩
  · exact Or.inl ((mem_tau_r1 Mo).2 ⟨h, hM⟩)
  · exact Or.inr ((mem_tau_r2 Mo).2 ⟨⟨n, h⟩, hM⟩)

/-- In Lemma 3.2, `E_p` has more than `κ` members. -/
theorem not_mk_bigE_le {γ : Kap κ} {μ : Omega1} {β : Col κ} (hβ : β ∉ Mo.MC) :
    ¬ #(bigE S (tau Mo γ μ β)) ≤ κ := by
  intro hle
  set p := tau Mo γ μ β
  have hE : bigE S p ⊆ Mo.MC := Mo.mo2 p (tau_stages Mo γ μ β) hle
  apply hβ
  apply hE
  apply mem_bigE_of_psi
  have hpsi := psi_bigE S p
  refine ⟨fun δ hδ ↦ ?_, ?_⟩
  · rcases hδ with rfl | hδ
    exacts [phi_tau Mo γ μ δ, hpsi.1 δ hδ]
  · refine pairwise_insert.2 ⟨hpsi.2, fun δ hδ _ ↦ ?_⟩
    have hoff : off S p δ ⊆ Mo.MI := fun ξ hξ ↦ Mo.mo1 δ (hE hδ) γ μ hξ.1
    have hd : Disjoint (off S p β) (off S p δ) :=
      (disjoint_off_tau Mo γ μ β).mono_right hoff
    exact ⟨hd, hd.symm⟩

/-- In Lemma 3.2, at least `κ` members of `E_p` have no new stage in `M`. -/
theorem kappa_le_E1 (hκ : ℵ₁ ≤ κ) {γ : Kap κ} {μ : Omega1} {β : Col κ} (hβ : β ∉ Mo.MC) :
    κ ≤ #(E1 S Mo.MI (tau Mo γ μ β)) := by
  have hκ0 : ℵ₀ ≤ κ := aleph0_le_of_aleph_one_le hκ
  set p := tau Mo γ μ β
  by_contra hlt
  refine not_mk_bigE_le (γ := γ) (μ := μ) Mo hβ ?_
  have hdiff : #(bigE S p \ E1 S Mo.MI p : Set (Col κ)) ≤ κ := by
    have key : ∀ δ : (bigE S p \ E1 S Mo.MI p : Set (Col κ)),
        ∃ ξ, ξ ∈ off S p δ.val ∧ ξ ∈ Mo.MI := fun δ ↦
      not_disjoint_iff.1 fun h ↦ δ.property.2 ⟨δ.property.1, h⟩
    refine (Cardinal.mk_le_of_injective (f := fun δ ↦
      (⟨(key δ).choose, (key δ).choose_spec.2⟩ : Mo.MI)) ?_).trans Mo.card_MI
    intro δ δ' h
    by_contra hne
    have hd := (psi_bigE S p).2 δ.property.1 δ'.property.1 fun e ↦ hne (Subtype.ext e)
    have hy := (key δ).choose_spec.1
    have hy' := (key δ').choose_spec.1
    have hc : (key δ).choose = (key δ').choose := congrArg Subtype.val h
    rw [hc] at hy
    exact disjoint_left.1 hd hy hy'
  have hsub : bigE S p ⊆ E1 S Mo.MI p ∪ (bigE S p \ E1 S Mo.MI p) := by
    intro δ hδ
    by_cases h : δ ∈ E1 S Mo.MI p
    exacts [Or.inl h, Or.inr ⟨hδ, h⟩]
  exact (Cardinal.mk_le_mk_of_subset hsub).trans ((Cardinal.mk_union_le _ _).trans
    ((add_le_add (not_le.1 hlt).le hdiff).trans (Cardinal.add_eq_self hκ0).le))

/-- **Lemma 3.2** (Balogh): for a column `β` outside `N`, an index `γ` and a height `μ`, there is
a point `x` of height `μ` over a column of `N` such that
(a) the stages of `M` used in `t¹` at `(β, μ)` are used in `t¹` at `x`;
(b) `x` and `(β, μ)` have the same side at every stage of `M` used in `t¹` at `x`;
(c) the pairs of `t²` at `x` with stage in `M` are pairs of `t²` at `(β, μ)`;
(d) `u x` consists of the items of the `γ`th neighbourhood datum of `x` outside `M`. -/
theorem lemma32 (hκ : ℵ₁ ≤ κ) {β : Col κ} (hβ : β ∉ Mo.NC) (γ : Kap κ) (μ : Omega1) :
    ∃ x : Pt κ, x.2 = μ ∧ x.1 ∈ Mo.NC ∧
      (∀ θ ∈ (S.d γ (β, μ)).t1, θ ∈ Mo.MI → θ ∈ (S.d γ x).t1) ∧
      (∀ ξ ∈ (S.d γ x).t1, ξ ∈ Mo.MI → sideAt ξ x = sideAt ξ (β, μ)) ∧
      (∀ q ∈ (S.d γ x).t2, q.1 ∈ Mo.MI → q ∈ (S.d γ (β, μ)).t2) ∧
      uFun Mo hκ x = ↑(items S Mo.MI Mo.NC γ x) := by
  have hβM : β ∉ Mo.MC := fun h ↦ hβ (Mo.MC_sub h)
  set p := tau Mo γ μ β with hp
  let v : VP Mo := ⟨p, tau_stages Mo γ μ β, kappa_le_E1 Mo hκ hβM⟩
  obtain ⟨δ, hδ, hx⟩ := xs_mem Mo hκ v
  have hE1 := kset_subset S _ _ hδ
  have hphi : phi S p δ := (psi_bigE S p).1 δ hE1.1
  have hdis : Disjoint (off S p δ) Mo.MI := hE1.2
  have hu := uFun_xs Mo hκ v
  rw [← hx] at hu
  refine ⟨(δ, μ), rfl, Mo.no3 p (tau_stages Mo γ μ β) (kappa_le_E1 Mo hκ hβM) hδ,
    fun θ hθ hM ↦ (hphi.1 θ ((mem_tau_r1 Mo).2 ⟨hθ, hM⟩)).1, fun ξ hξ hM ↦ ?_,
    fun q hq hM ↦ ?_, hu⟩
  · have hr0 : ξ ∈ p.r0 := by
      by_contra h
      exact disjoint_left.1 hdis ⟨mem_stg_of_t1 S hξ, h⟩ hM
    rcases hr0 with h | h
    · have := (hphi.1 ξ h).2
      rw [mem_tau_f1, ← mem_tau_r1] at this
      exact Bool.eq_iff_iff.2 (this.trans ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩)
    · obtain ⟨⟨n, hn⟩, -⟩ := (mem_tau_r2 Mo).1 h
      exact (not_t1_t2 hξ hn).elim
  · have hr0 : q.1 ∈ p.r0 := by
      by_contra h
      exact disjoint_left.1 hdis ⟨mem_stg_of_t2 S hq, h⟩ hM
    rcases hr0 with h | h
    · exact (not_t1_t2 ((mem_tau_r1 Mo).1 h).1 hq).elim
    · exact ((mem_tau_T Mo).1 ((hphi.2 q h).1 hq)).1

end MainArg

end TopologyByExample.Morita.Balogh
