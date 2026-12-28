/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtK
public import LeanPool.MandelbrotLocalConnectivity.CtM

/-!
# A lift is complete, or it leaves every compact set

`notes-review/WdH-check.md`, R3. `Full is N D ℓ`: the leaf `ℓ` has a complete lift by `ι^N`.
`Lifts.fin` says that the maximal lift is complete or leaves every compact subset of `U N`. Here:
the two exclude each other,
so `¬ Full` is the same as escaping (`Lifts.esc_iff`), also for a lift that is given without a
`Lifts` (`not_full_iff`).
-/

public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw

section
variable {V : Set ℂ} {φ : ℂ → ℂ}

/-- two lifts of one curve that start at the same copy agree -/
lemma lifts_agree (hV : IsOpen V) (hd : DifferentiableOn ℂ φ V)
    (hi : ∀ z ∈ V, deriv φ z ≠ 0) {K₀ O : Set ℂ} (hO : IsOpen O) (hKO : K₀ ⊆ O)
    (hin : InjOn φ O) {T T' : ℝ} (hT : 0 < T) (hTT : T ≤ T') {c g g' : ℝ → ℂ}
    (g1 : ContinuousOn g (Ioo 0 T)) (g2 : ∀ y ∈ Ioo 0 T, g y ∈ V ∧ φ (g y) = c y)
    (g3 : Tendsto g (𝓝[>] 0) (𝓝ˢ K₀)) (h1 : ContinuousOn g' (Ioo 0 T'))
    (h2 : ∀ y ∈ Ioo 0 T', g' y ∈ V ∧ φ (g' y) = c y) (h3 : Tendsto g' (𝓝[>] 0) (𝓝ˢ K₀)) :
    EqOn g g' (Ioo 0 T) :=
  by
  have hs : Ioo 0 T ⊆ Ioo 0 T' := Ioo_subset_Ioo_right hTT
  have hO' := hO.mem_nhdsSet.2 hKO
  obtain ⟨y, k1, k2, k3⟩ :=
    ((g3.eventually_mem hO').and ((h3.eventually_mem hO').and (Ioo_mem_nhdsGT hT))).exists
  exact
    lift_eqOn hV hd hi isPreconnected_Ioo g1 (h1.mono hs) (fun y hy => (g2 y hy).1)
      (fun y hy => (h2 y (hs hy)).1) (fun y hy => by rw [(g2 y hy).2, (h2 y (hs hy)).2]) k3
      (hin k1 k2 (by rw [(g2 y k3).2, (h2 y (hs k3)).2]))

/-- a lift that leaves every compact set is not a part of a complete lift -/
theorem not_complete (hV : IsOpen V) (hd : DifferentiableOn ℂ φ V) (hi : ∀ z ∈ V, deriv φ z ≠ 0)
    {K₀ K₁ O : Set ℂ} (hO : IsOpen O) (hKO : K₀ ⊆ O) (hin : InjOn φ O) (hK₁ : IsCompact K₁)
    (hKV : K₁ ⊆ V)
    {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {c g g' : ℝ → ℂ} (g1 : ContinuousOn g (Ioo 0 T))
        (g2 : ∀ y ∈ Ioo 0 T, g y ∈ V ∧ φ (g y) = c y) (g3 : Tendsto g (𝓝[>] 0) (𝓝ˢ K₀))
    (g4 : ∀ A ⊆ V, IsCompact A → ∀ᶠ y in 𝓝[<] T, g y ∉ A) (h1 : ContinuousOn g' (Ioo 0 1))
        (h2 : ∀ y ∈ Ioo (0 : ℝ) 1, g' y ∈ V ∧ φ (g' y) = c y) (h3 : Tendsto g' (𝓝[>] 0) (𝓝ˢ K₀))
    (h4 : Tendsto g' (𝓝[<] 1) (𝓝ˢ K₁)) : False := by
  have e := lifts_agree hV hd hi hO hKO hin hT.1 hT.2 g1 g2 g3 h1 h2 h3
  -- the complete lift stays in a compact set before `T`
  obtain ⟨A, a1, a2, a3⟩ : ∃ A, IsCompact A ∧ A ⊆ V ∧ ∀ᶠ y in 𝓝[<] T, g' y ∈ A := by
    rcases hT.2.lt_or_eq with h | rfl
    · obtain ⟨A, a1, a2, a3⟩ := exists_compact_subset hV (h2 T ⟨hT.1, h⟩).1
      exact ⟨A, a1, a3, nhdsWithin_le_nhds ((h1.continuousAt (Ioo_mem_nhds hT.1 h)).eventually_mem
          (mem_interior_iff_mem_nhds.1 a2))⟩
    · obtain ⟨A, a1, a2, a3⟩ := exists_compact_between hK₁ hV hKV
      exact ⟨A, a1, a3, h4.eventually_mem (mem_of_superset (isOpen_interior.mem_nhdsSet.2 a2)
          interior_subset)⟩
  obtain ⟨y, k1, k2, k3⟩ := (a3.and ((g4 A a2 a1).and (Ioo_mem_nhdsLT hT.1))).exists
  exact k2 (e k3 ▸ k1)
end

variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon (U 0) (C 0) lw Ce} {N : ℕ}

lemma tower_imm (T : Tw.Tower p U C fs is) (N : ℕ) : Imm (U N) (C N) (U 0) (C 0) (ft is 0 N) := by
  have := T.imm 0 N; rwa [zero_add] at this

/-- **`¬ Full` is escaping**, for the maximal lifts `Γ`. -/
theorem Lifts.esc_iff (T : Tw.Tower p U C fs is) (Γ : Lifts D (ft is 0 N) (U N) (C N))
    {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) : ℓ ∈ Γ.Esc ↔ ¬Full is N D ℓ :=
  by
  have A := tower_imm T N
  obtain ⟨O, o1, o2, -, o4⟩ := A.near (D.hs ℓ.1)
  have hc := Γ.cont_leaf hℓ
  constructor
  · rintro ⟨-, h⟩ ⟨g, g1, g2, g3, g4⟩
    exact
      not_complete (T.opn N) A.holo A.imm o1 o2 o4 ((T.holes N).compact _)
        (fun z hz => ((A.pre (D.ht ℓ.1)).symm.subset hz).1) (Γ.s_mem ℓ hℓ) hc
        (fun y hy => ⟨Γ.mem ℓ hℓ y hy, Γ.lift ℓ hℓ y hy⟩) (Γ.start ℓ hℓ) h g1 g2 g3 g4
  · intro h
    rcases Γ.fin ℓ hℓ with ⟨h1, h2⟩ | h1
    · rw [h1] at hc
      exact
        absurd
          ⟨_, hc, fun y hy => ⟨Γ.mem ℓ hℓ y (h1 ▸ hy), Γ.lift ℓ hℓ y (h1 ▸ hy)⟩,
            Γ.start ℓ hℓ, h2⟩
          h
    · exact ⟨hℓ, h1⟩

/-- **The set of the count.** -/
theorem Lifts.esc_eq (T : Tw.Tower p U C fs is) (Γ : Lifts D (ft is 0 N) (U N) (C N)) : Γ.Esc =
    {ℓ | ℓ ∈ Lv D.XH ∧ ¬ Full is N D ℓ} := by
  ext ℓ; exact ⟨fun h => ⟨h.1, (Γ.esc_iff T h.1).1 h⟩, fun h => (Γ.esc_iff T h.1).2 h.2⟩

/-- the maximal lifts exist for a tower -/
theorem exists_lifts (T : Tw.Tower p U C fs is) {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
    (hE : Nonempty (D.Quads h P))
    (hP : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) (N : ℕ) :
    Nonempty (Lifts D (ft is 0 N) (U N) (C N)) :=
  liftsGoal p (U 0) (U N) (C 0) (C N) lw Ce D h P _ hE hP (T.opn 0) (T.opn N)
    (T.holes 0).compact (T.holes N).compact (T.holes 0).disj (tower_imm T N)

end MLC.Ct
