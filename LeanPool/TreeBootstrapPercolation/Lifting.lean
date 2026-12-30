/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified for Lean Pool's toolchain and module layout.
module

public import LeanPool.TreeBootstrapPercolation.Definitions
public import LeanPool.TreeBootstrapPercolation.Basic
import Mathlib.Tactic.FinCases

/-! # Corona and color lifts for graph bootstrap percolation -/

@[expose] public section

namespace FMS2311C83

/-! ## Corona lifting with three leaves per vertex -/

/-- The original vertices together with three pendant vertices for each original vertex. -/
abbrev CoronaVert (U : Type*) : Type _ :=
  AttachVert U (fun _ => 3)

/-- Attach three leaves to every vertex of the pattern graph. -/
abbrev coronaTree {U : Type*} (F : SimpleGraph U) : SimpleGraph (CoronaVert U) :=
  attachLeaves (fun _ => 3) F

lemma card_coronaVert (U : Type*) [Fintype U] :
    Fintype.card (CoronaVert U) = 4 * Fintype.card U := by
  simp only [CoronaVert, AttachVert, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

/-- Join the original host graph to an independent set reserved for pendant vertices. -/
def coronaHost (W : Type*) {U : Type*} (H : SimpleGraph U) : SimpleGraph (U ⊕ W) where
  Adj
    | .inl u₁, .inl u₂ => H.Adj u₁ u₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · trivial
    · trivial
    · exact h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact H.loopless.irrefl _ h
    · exact h⟩

private def coronaProj {U : Type*} : CoronaVert U → U
  | .inl u => u
  | .inr p => p.1

private lemma two_fin3_ne (o : Option (Fin 3)) :
    ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ some i₁ ≠ o ∧ some i₂ ≠ o := by
  cases o with
  | none =>
      exact ⟨0, 1, by decide, by decide, by decide⟩
  | some i₀ =>
      fin_cases i₀
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma corona_preserves_core {U W : Type*} [Fintype U]
    (F H : SimpleGraph U) {u₁ u₂ : U} (φ : CoronaVert U → U ⊕ W)
    (hcard_le : ((Finset.univ : Finset (CoronaVert U)).filter (fun z => (φ z).isLeft)).card ≤
      Fintype.card U)
    (hm : ∀ x y, (coronaTree F).Adj x y →
      (coronaHost W H ⊔ SimpleGraph.fromEdgeSet {s(.inl u₁, .inl u₂)}).Adj (φ x) (φ y)) :
    (∀ v : U, (φ (.inl v)).isLeft = true) ∧
      (∀ p : Σ _ : U, Fin 3, (φ (.inr p)).isLeft = false) := by
  classical
  let T := coronaTree F
  let G := coronaHost W H
  let U' := (Finset.univ : Finset (CoronaVert U)).filter (fun z => (φ z).isLeft)
  have cardBound : U'.card ≤ Fintype.card U := hcard_le
  let fib : U → Finset (CoronaVert U) :=
    fun v => U'.filter (fun z => coronaProj z = v)
  have hsum_eq : U'.card = ∑ v : U, (fib v).card := by
    simpa [fib] using
      (Finset.card_eq_sum_card_fiberwise
        (f := coronaProj) (s := U') (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
  have hleaf_in_U' : ∀ (v : U) (w : W) (i : Fin 3),
      φ (.inl v) = .inr w → .inr ⟨v, i⟩ ∈ fib v := by
    intro v w i hfv
    have hT_adj : T.Adj (.inl v) (.inr ⟨v, i⟩) := rfl
    have hG'_adj := hm (.inl v) (.inr ⟨v, i⟩) hT_adj
    rw [hfv] at hG'_adj
    rcases hG'_adj with hG_adj | hnew
    · rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, rfl⟩
      cases hleaf : φ (.inr ⟨v, i⟩) with
      | inl _ => rfl
      | inr w' =>
          rw [hleaf] at hG_adj
          exact False.elim hG_adj
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
      rcases hnew.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  have hfib_pos : ∀ v : U, 1 ≤ (fib v).card := by
    intro v
    cases hfv : φ (.inl v) with
    | inl u =>
        refine Finset.card_pos.mpr ⟨.inl v, ?_⟩
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, by simp [hfv]⟩, rfl⟩
    | inr w =>
        have h0 : .inr ⟨v, 0⟩ ∈ fib v := hleaf_in_U' v w 0 hfv
        exact Finset.card_pos.mpr ⟨.inr ⟨v, 0⟩, h0⟩
  have hinl_left : ∀ v : U, (φ (.inl v)).isLeft = true := by
    intro v
    cases hfv : φ (.inl v) with
    | inl _ => rfl
    | inr w =>
        have h0 : .inr ⟨v, 0⟩ ∈ fib v := hleaf_in_U' v w 0 hfv
        have h1 : .inr ⟨v, 1⟩ ∈ fib v := hleaf_in_U' v w 1 hfv
        have hne01 : (.inr ⟨v, 0⟩ : CoronaVert U) ≠ .inr ⟨v, 1⟩ := by
          intro h
          have h01 : (0 : Fin 3) = 1 :=
            eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective h)).2
          exact absurd h01 (by decide)
        have hgt : 1 < (fib v).card :=
          Finset.one_lt_card.mpr ⟨_, h0, _, h1, hne01⟩
        have hlt_sum : Fintype.card U < U'.card := by
          rw [hsum_eq, ← Finset.card_univ]
          simpa using Finset.sum_lt_sum (fun u _ => hfib_pos u)
            ⟨v, Finset.mem_univ v, hgt⟩
        omega
  have hinr_not_left : ∀ p : Σ _ : U, Fin 3, (φ (.inr p)).isLeft = false := by
    intro p
    cases hfp : φ (.inr p) with
    | inr _ => rfl
    | inl u =>
        have h_inl : .inl p.1 ∈ fib p.1 := by
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, hinl_left p.1⟩, rfl⟩
        have h_inr : .inr p ∈ fib p.1 := by
          rw [Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, by simp [hfp]⟩, rfl⟩
        have hgt : 1 < (fib p.1).card :=
          Finset.one_lt_card.mpr ⟨_, h_inl, _, h_inr, by simp⟩
        have hlt_sum : Fintype.card U < U'.card := by
          rw [hsum_eq, ← Finset.card_univ]
          simpa using Finset.sum_lt_sum (fun u' _ => hfib_pos u')
            ⟨p.1, Finset.mem_univ p.1, hgt⟩
        omega
  exact ⟨hinl_left, hinr_not_left⟩

private lemma corona_lift_completion {U W : Type*} [Fintype U] [Fintype W]
    (F H : SimpleGraph U) (hW : 3 * Fintype.card U ≤ Fintype.card W) {u₁ u₂ : U}
    (hu_ne : u₁ ≠ u₂) (ψ : U → U) (hψ : Function.Injective ψ)
    {a₀ b₀ : U} (hab₀ : F.Adj a₀ b₀) (hψa : ψ a₀ = u₁) (hψb : ψ b₀ = u₂)
    (hm : ∀ x y, F.Adj x y → (H ⊔ SimpleGraph.fromEdgeSet {s(u₁, u₂)}).Adj (ψ x) (ψ y)) :
    Sum.inl (β := W) u₁ ≠ .inl u₂ ∧
      ∃ φ : CoronaVert U → U ⊕ W, Function.Injective φ ∧
        (∃ a b, (coronaTree F).Adj a b ∧ φ a = .inl u₁ ∧ φ b = .inl u₂) ∧
        ∀ x y, (coronaTree F).Adj x y →
          (coronaHost W H ⊔ SimpleGraph.fromEdgeSet {s(.inl u₁, .inl u₂)}).Adj (φ x) (φ y) := by
  classical
  have hcard_L : Fintype.card (Σ _ : U, Fin 3) ≤ Fintype.card W := by
    simpa [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Nat.mul_comm] using hW
  obtain ⟨η⟩ := Function.Embedding.nonempty_of_card_le hcard_L
  let φ : CoronaVert U → U ⊕ W
    | .inl u => .inl (ψ u)
    | .inr p => .inr (η p)
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ hz
    cases z₁ <;> cases z₂
    · exact congrArg Sum.inl (hψ (Sum.inl_injective hz))
    · cases hz
    · cases hz
    · exact congrArg Sum.inr (η.injective (Sum.inr_injective hz))
  refine ⟨fun h => hu_ne (Sum.inl_injective h), φ, hφ_inj,
    ⟨.inl a₀, .inl b₀, hab₀, congrArg Sum.inl hψa, congrArg Sum.inl hψb⟩, ?_⟩
  intro z₁ z₂ hz
  cases z₁ with
  | inl x₁ =>
      cases z₂ with
      | inl x₂ =>
          rcases hm x₁ x₂ hz with hH_adj | hnew
          · exact Or.inl hH_adj
          · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
            refine Or.inr ?_
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            rcases hnew.1 with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
            · exact ⟨Or.inl ⟨congrArg Sum.inl hx₁, congrArg Sum.inl hx₂⟩,
                fun h => hnew.2 (Sum.inl_injective h)⟩
            · exact ⟨Or.inr ⟨congrArg Sum.inl hx₁, congrArg Sum.inl hx₂⟩,
                fun h => hnew.2 (Sum.inl_injective h)⟩
      | inr p₂ =>
          exact Or.inl trivial
  | inr p₁ =>
      cases z₂ with
      | inl x₂ =>
          exact Or.inl trivial
      | inr p₂ =>
          exact False.elim hz

lemma bootstrapStep_corona {U W : Type*} [Fintype U] [Fintype W]
    (F H : SimpleGraph U) (hW : 3 * Fintype.card U ≤ Fintype.card W) :
    bootstrapStep (coronaTree F) (coronaHost W H) = coronaHost W (bootstrapStep F H) := by
  classical
  let T := coronaTree F
  let G := coronaHost W H
  have hU'_le : ∀ (φ : CoronaVert U → U ⊕ W), Function.Injective φ →
      ((Finset.univ : Finset (CoronaVert U)).filter (fun z => (φ z).isLeft)).card ≤
        Fintype.card U := by
    intro φ hφ
    let U' := (Finset.univ : Finset (CoronaVert U)).filter (fun z => (φ z).isLeft)
    have hsub : U'.image φ ⊆ (Finset.univ : Finset U).image (Sum.inl : U → U ⊕ W) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
      rw [Finset.mem_filter] at hz
      cases hfz : φ z with
      | inl u => exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
      | inr w =>
          rw [hfz] at hz
          cases hz.2
    calc U'.card = (U'.image φ).card := (Finset.card_image_of_injective U' hφ).symm
      _ ≤ ((Finset.univ : Finset U).image (Sum.inl : U → U ⊕ W)).card := Finset.card_le_card hsub
      _ = (Finset.univ : Finset U).card :=
          Finset.card_image_of_injective _ Sum.inl_injective
      _ = Fintype.card U := Finset.card_univ
  ext x y
  cases x with
  | inl u₁ =>
      cases y with
      | inl u₂ =>
          change (bootstrapStep T G).Adj (.inl u₁) (.inl u₂) ↔ (bootstrapStep F H).Adj u₁ u₂
          rw [bootstrapStep_adj_iff_completes, bootstrapStep_adj_iff_completes]
          have hGH : G.Adj (.inl u₁) (.inl u₂) ↔ H.Adj u₁ u₂ := Iff.rfl
          by_cases hH : H.Adj u₁ u₂
          · simp [hGH, hH]
          simp only [hGH, hH, false_or, not_false_eq_true, true_and]
          constructor
          · rintro ⟨hne_inl, φ, hφ, ⟨a, b, hab, hfa, hfb⟩, hm⟩
            have hu_ne : u₁ ≠ u₂ := fun h => hne_inl (congrArg Sum.inl h)
            obtain ⟨hinl_left, hinr_not_left⟩ := corona_preserves_core F H φ (hU'_le φ hφ) hm
            obtain ⟨a₀, rfl⟩ : ∃ a₀ : U, a = .inl a₀ := by
              cases a with
              | inl a₀ => exact ⟨a₀, rfl⟩
              | inr pa =>
                  have := hinr_not_left pa
                  rw [hfa] at this
                  cases this
            obtain ⟨b₀, rfl⟩ : ∃ b₀ : U, b = .inl b₀ := by
              cases b with
              | inl b₀ => exact ⟨b₀, rfl⟩
              | inr pb =>
                  have := hinr_not_left pb
                  rw [hfb] at this
                  cases this
            let ψ : U → U := fun u =>
              match hfu : φ (.inl u) with
              | .inl u' => u'
              | .inr _ =>
                  False.elim (by
                    have hl := hinl_left u
                    rw [hfu] at hl
                    cases hl)
            have hφ_inl : ∀ u : U, φ (.inl u) = .inl (ψ u) := by
              intro u
              dsimp only [ψ]
              split
              · rename_i u' hfu
                exact hfu
              · rename_i hfu
                have hl := hinl_left u
                rw [hfu] at hl
                cases hl
            have hψ_inj : Function.Injective ψ := by
              intro x₁ x₂ hx
              have : φ (.inl x₁) = φ (.inl x₂) := by rw [hφ_inl, hφ_inl, hx]
              exact Sum.inl_injective (hφ this)
            have hψa : ψ a₀ = u₁ := Sum.inl_injective ((hφ_inl a₀).symm.trans hfa)
            have hψb : ψ b₀ = u₂ := Sum.inl_injective ((hφ_inl b₀).symm.trans hfb)
            refine ⟨hu_ne, ψ, hψ_inj, ⟨a₀, b₀, hab, hψa, hψb⟩, ?_⟩
            intro x₁ y₁ hxy₁
            have hG'_xy := hm (.inl x₁) (.inl y₁) hxy₁
            rw [hφ_inl x₁, hφ_inl y₁] at hG'_xy
            rcases hG'_xy with hG_xy | hnew
            · exact Or.inl hG_xy
            · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
              refine Or.inr ?_
              rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
              rcases hnew.1 with ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁⟩
              · exact ⟨Or.inl ⟨Sum.inl_injective hx₁, Sum.inl_injective hy₁⟩,
                  fun h => hnew.2 (congrArg Sum.inl h)⟩
              · exact ⟨Or.inr ⟨Sum.inl_injective hx₁, Sum.inl_injective hy₁⟩,
                  fun h => hnew.2 (congrArg Sum.inl h)⟩
          · rintro ⟨hu_ne, ψ, hψ, ⟨a₀, b₀, hab₀, hψa, hψb⟩, hm⟩
            exact corona_lift_completion F H hW hu_ne ψ hψ hab₀ hψa hψb hm
      | inr w₂ =>
          change (bootstrapStep T G).Adj (.inl u₁) (.inr w₂) ↔ True
          simp only [iff_true]
          exact bootstrapStep_le T G (by trivial : G.Adj (.inl u₁) (.inr w₂))
  | inr w₁ =>
      cases y with
      | inl u₂ =>
          change (bootstrapStep T G).Adj (.inr w₁) (.inl u₂) ↔ True
          simp only [iff_true]
          exact bootstrapStep_le T G (by trivial : G.Adj (.inr w₁) (.inl u₂))
      | inr w₂ =>
          change (bootstrapStep T G).Adj (.inr w₁) (.inr w₂) ↔ False
          simp only [iff_false]
          rw [bootstrapStep_adj_iff_completes]
          rintro (hG_adj | ⟨hw_ne, _, φ, hφ, ⟨a, b, hab, hfa, hfb⟩, hm⟩)
          · exact hG_adj
          · let U' := (Finset.univ : Finset (CoronaVert U)).filter (fun z => (φ z).isLeft)
            let fib : U → Finset (CoronaVert U) :=
              fun v => U'.filter (fun z => coronaProj z = v)
            have hsum_eq : U'.card = ∑ v : U, (fib v).card := by
              simpa [fib] using
                (Finset.card_eq_sum_card_fiberwise
                  (f := coronaProj) (s := U') (t := Finset.univ)
                  (fun _ _ => Finset.mem_univ _))
            have hcard_le : U'.card ≤ Fintype.card U := hU'_le φ hφ
            have hfib_two_of_inr : ∀ (v : U) (w : W), φ (.inl v) = .inr w → 1 < (fib v).card := by
              intro v w hfv
              let bad : Option (Fin 3) :=
                if ha : ∃ i : Fin 3, a = .inr ⟨v, i⟩ then some ha.choose
                else if hb : ∃ i : Fin 3, b = .inr ⟨v, i⟩ then some hb.choose
                else none
              have hnot_ab : ∀ i : Fin 3, some i ≠ bad →
                  (.inr ⟨v, i⟩ : CoronaVert U) ≠ a ∧ (.inr ⟨v, i⟩ : CoronaVert U) ≠ b := by
                intro i hi
                constructor
                · intro hia
                  have hex_a : ∃ j : Fin 3, a = .inr ⟨v, j⟩ := ⟨i, hia.symm⟩
                  have hbad_eq : bad = some hex_a.choose := by simp [bad, hex_a]
                  have hj : hex_a.choose = i :=
                    eq_of_heq (Sigma.mk.inj_iff.mp
                        (Sum.inr_injective (hex_a.choose_spec.symm.trans hia.symm))).2
                  exact hi (by rw [hbad_eq, hj])
                · intro hib
                  by_cases hex_a : ∃ j : Fin 3, a = .inr ⟨v, j⟩
                  · rcases hex_a with ⟨ja, hja⟩
                    rw [hja, ← hib] at hab
                    exact False.elim hab
                  · have hex_b : ∃ j : Fin 3, b = .inr ⟨v, j⟩ := ⟨i, hib.symm⟩
                    have hbad_eq : bad = some hex_b.choose := by simp [bad, hex_a, hex_b]
                    have hj : hex_b.choose = i :=
                      eq_of_heq (Sigma.mk.inj_iff.mp
                        (Sum.inr_injective (hex_b.choose_spec.symm.trans hib.symm))).2
                    exact hi (by rw [hbad_eq, hj])
              have hmem_fib : ∀ i : Fin 3, some i ≠ bad → .inr ⟨v, i⟩ ∈ fib v := by
                intro i hi
                obtain ⟨hne_a, hne_b⟩ := hnot_ab i hi
                have hG'_adj := hm (.inl v) (.inr ⟨v, i⟩) (rfl : T.Adj (.inl v) (.inr ⟨v, i⟩))
                rw [hfv] at hG'_adj
                rcases hG'_adj with hG_adj | hnew
                · rw [Finset.mem_filter, Finset.mem_filter]
                  refine ⟨⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  cases hleaf : φ (.inr ⟨v, i⟩) with
                  | inl _ => rfl
                  | inr _ =>
                      rw [hleaf] at hG_adj
                      exact False.elim hG_adj
                · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
                  rcases hnew.1 with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact False.elim (hne_b (hφ (h2.trans hfb.symm)))
                  · exact False.elim (hne_a (hφ (h2.trans hfa.symm)))
              obtain ⟨i₁, i₂, hi_ne, hi₁, hi₂⟩ := two_fin3_ne bad
              refine Finset.one_lt_card.mpr ⟨.inr ⟨v, i₁⟩, hmem_fib i₁ hi₁,
                .inr ⟨v, i₂⟩, hmem_fib i₂ hi₂, ?_⟩
              intro heq
              exact hi_ne (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective heq)).2)
            have hfib_pos : ∀ v : U, 1 ≤ (fib v).card := by
              intro v
              cases hfv : φ (.inl v) with
              | inl _ =>
                  refine Finset.card_pos.mpr ⟨.inl v, ?_⟩
                  rw [Finset.mem_filter, Finset.mem_filter]
                  exact ⟨⟨Finset.mem_univ _, by simp [hfv]⟩, rfl⟩
              | inr w =>
                  exact Nat.le_of_lt (hfib_two_of_inr v w hfv)
            obtain ⟨v₀, w₀, hfv₀⟩ : ∃ (v₀ : U) (w₀ : W), φ (.inl v₀) = .inr w₀ := by
              cases a with
              | inl v₀ => exact ⟨v₀, w₁, hfa⟩
              | inr _ =>
                  cases b with
                  | inl v₀ => exact ⟨v₀, w₂, hfb⟩
                  | inr _ => exact False.elim hab
            have hlt_sum : Fintype.card U < U'.card := by
              rw [hsum_eq, ← Finset.card_univ]
              simpa using Finset.sum_lt_sum (fun v _ => hfib_pos v)
                ⟨v₀, Finset.mem_univ v₀, hfib_two_of_inr v₀ w₀ hfv₀⟩
            omega

lemma bootstrapIter_corona {U W : Type*} [Fintype U] [Fintype W]
    (F H₀ : SimpleGraph U) (hW : 3 * Fintype.card U ≤ Fintype.card W) :
    ∀ i : ℕ, bootstrapIter (coronaTree F) (coronaHost W H₀) i =
      coronaHost W (bootstrapIter F H₀ i)
  | 0 => rfl
  | i + 1 => by
      change bootstrapStep (coronaTree F) (bootstrapIter (coronaTree F) (coronaHost W H₀) i) =
        coronaHost W (bootstrapStep F (bootstrapIter F H₀ i))
      rw [bootstrapIter_corona F H₀ hW i, bootstrapStep_corona F _ hW]

lemma coronaHost_inj {U W : Type*} {H₁ H₂ : SimpleGraph U} :
    coronaHost W H₁ = coronaHost W H₂ ↔ H₁ = H₂ := by
  constructor
  · intro h
    ext u₁ u₂
    have h' : (coronaHost W H₁).Adj (.inl u₁) (.inl u₂) ↔
        (coronaHost W H₂).Adj (.inl u₁) (.inl u₂) := by rw [h]
    exact h'
  · intro h
    rw [h]

lemma runningTime_corona {U W : Type*} [Fintype U] [Fintype W]
    (F H₀ : SimpleGraph U) (hW : 3 * Fintype.card U ≤ Fintype.card W) :
    runningTime (coronaTree F) (coronaHost W H₀) = runningTime F H₀ := by
  unfold runningTime
  congr 1
  ext i
  simp only [bootstrapIter_corona F H₀ hW, coronaHost_inj]

/-! ## Link 2: Colored Tree Lifting (`L_j = 2j + 2`) -/

/-- A missing edge completes a copy via a vertex map that preserves every color. -/
def coloredCompletes {C : Type*} (χ : C → ℕ) (F₀ G : SimpleGraph C) (u v : C) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧
    ∃ φ : C → C, Function.Injective φ ∧
      (∀ z : C, χ (φ z) = χ z) ∧
      (∃ a b : C, F₀.Adj a b ∧ φ a = u ∧ φ b = v) ∧
      ∀ x y : C, F₀.Adj x y →
        (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj (φ x) (φ y)

/-- Add all edges completing a color-preserving copy in one simultaneous round. -/
def coloredBootstrapStep {C : Type*} (χ : C → ℕ) (F₀ G : SimpleGraph C) : SimpleGraph C where
  Adj u v := G.Adj u v ∨ coloredCompletes χ F₀ G u v
  symm := ⟨by
    intro u v h
    rcases h with hG | ⟨hne, hnG, φ, hφ, hχ, ⟨a, b, hab, hfa, hfb⟩, hm⟩
    · exact Or.inl hG.symm
    · refine Or.inr ⟨hne.symm, fun h' => hnG h'.symm, φ, hφ, hχ,
        ⟨b, a, hab.symm, hfb, hfa⟩, ?_⟩
      intro x y hxy
      have := hm x y hxy
      rwa [Sym2.eq_swap] at this⟩
  loopless := ⟨by
    intro u h
    rcases h with hG | ⟨hne, _⟩
    · exact G.loopless.irrefl u hG
    · exact hne rfl⟩

/-- The colored bootstrap process after a specified number of rounds. -/
def coloredBootstrapIter {C : Type*} (χ : C → ℕ) (F₀ G : SimpleGraph C) : ℕ → SimpleGraph C
  | 0 => G
  | i + 1 => coloredBootstrapStep χ F₀ (coloredBootstrapIter χ F₀ G i)

/-- The pendant vertices used to encode colors by even leaf counts. -/
abbrev LiftLeaf (C : Type*) (χ : C → ℕ) : Type _ :=
  Σ z : C, Fin (2 * χ z + 2)

/-- The original vertices and the pendant vertices in the color lift. -/
abbrev LiftVert (C : Type*) (χ : C → ℕ) : Type _ :=
  AttachVert C (fun z => 2 * χ z + 2)

/-- Forget the colors after attaching twice the color index plus two leaves to each vertex. -/
abbrev liftGraph {C : Type*} (χ : C → ℕ) (G : SimpleGraph C) : SimpleGraph (LiftVert C χ) :=
  attachLeaves (fun z => 2 * χ z + 2) G

private lemma card_liftLeaf_fiber {C : Type*} [Fintype C]
    (χ : C → ℕ) (z₀ : C) [DecidablePred (fun q : LiftLeaf C χ => q.1 = z₀)] :
    ((Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => q.1 = z₀)).card = 2 * χ z₀ + 2 := by
  classical
  let emb : Fin (2 * χ z₀ + 2) → LiftLeaf C χ := fun i => ⟨z₀, i⟩
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have heq : (Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => q.1 = z₀) =
      (Finset.univ : Finset (Fin (2 * χ z₀ + 2))).image emb := by
    ext ⟨z, i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
    constructor
    · rintro rfl
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      exact (congrArg Sigma.fst hj).symm
  rw [heq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_liftLeaf_preimage_fiber {C : Type*} [Fintype C]
    (χ : C → ℕ) (eL : LiftLeaf C χ ≃ LiftLeaf C χ) (z₀ : C)
    [DecidablePred (fun q : LiftLeaf C χ => (eL.symm q).1 = z₀)] :
    ((Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => (eL.symm q).1 = z₀)).card =
      2 * χ z₀ + 2 := by
  classical
  have heq : (Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => (eL.symm q).1 = z₀) =
      ((Finset.univ : Finset (LiftLeaf C χ)).filter (fun p => p.1 = z₀)).image eL := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨eL.symm q, h, eL.apply_symm_apply q⟩
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
  rw [heq, Finset.card_image_of_injective _ eL.injective, card_liftLeaf_fiber]

private lemma three_in_two_false {α : Type*} {q₁ q₂ q₃ A B : α}
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (h1 : q₁ = A ∨ q₁ = B) (h2 : q₂ = A ∨ q₂ = B) (h3 : q₃ = A ∨ q₃ = B) : False := by
  rcases h1 with rfl | rfl <;> rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b
  · exact h12 h2a.symm
  · exact h12 h2a.symm
  · exact h13 h3a.symm
  · exact h23 (h2b.trans h3b.symm)
  · exact h23 (h2a.trans h3a.symm)
  · exact h13 h3b.symm
  · exact h12 h2b.symm
  · exact h12 h2b.symm

private lemma color_lift_preserves_core {C : Type*} (χ : C → ℕ)
    (F₀ G : SimpleGraph C) (hdeg : ∀ z : C, ∃ w : C, F₀.Adj z w)
    {x y : LiftVert C χ} (hxy : x ≠ y) (e : LiftVert C χ ≃ LiftVert C χ)
    (hm : ∀ z₁ z₂, (liftGraph χ F₀).Adj z₁ z₂ →
      (liftGraph χ G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj (e z₁) (e z₂)) :
    ∀ z : C, (e (.inl z)).isLeft = true := by
  classical
  let F := liftGraph χ F₀
  let H := liftGraph χ G
  intro z
  cases hez : e (.inl z) with
  | inl _ => rfl
  | inr p =>
      obtain ⟨w, hzw⟩ := hdeg z
      let idx₀ : Fin (2 * χ z + 2) := ⟨0, Nat.zero_lt_succ _⟩
      let idx₁ : Fin (2 * χ z + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
      let ℓ₀ : LiftVert C χ := .inr ⟨z, idx₀⟩
      let ℓ₁ : LiftVert C χ := .inr ⟨z, idx₁⟩
      have hd12 : (.inl w : LiftVert C χ) ≠ ℓ₀ := by simp [ℓ₀]
      have hd13 : (.inl w : LiftVert C χ) ≠ ℓ₁ := by simp [ℓ₁]
      have hd23 : ℓ₀ ≠ ℓ₁ := by
        intro h
        have : idx₀ = idx₁ :=
          eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr_injective h)).2
        cases Fin.mk.inj this
      let q_extra : LiftVert C χ := if (.inr p : LiftVert C χ) = x then y else x
      have hnbr_two : ∀ t : LiftVert C χ, F.Adj (.inl z) t →
          e t = .inl p.1 ∨ e t = q_extra := by
        intro t hFt
        have hH'_adj : (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj (e (.inl z)) (e t) :=
          hm (.inl z) t hFt
        rw [hez] at hH'_adj
        rcases hH'_adj with hH_adj | hnew
        · cases het : e t with
          | inl u' =>
              rw [het] at hH_adj
              change u' = p.1 at hH_adj
              exact Or.inl (by rw [hH_adj])
          | inr _ =>
              rw [het] at hH_adj
              exact False.elim hH_adj
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
          rcases hnew.1 with ⟨hpx, hty⟩ | ⟨hpy, htx⟩
          · refine Or.inr ?_
            simp [q_extra, hpx, hty]
          · refine Or.inr ?_
            have hnpx : (.inr p : LiftVert C χ) ≠ x := by
              intro hpx
              exact hxy (hpx.symm.trans hpy)
            simp [q_extra, hnpx, htx]
      exact False.elim (three_in_two_false
        (fun h => hd12 (e.injective h))
        (fun h => hd13 (e.injective h))
        (fun h => hd23 (e.injective h))
        (hnbr_two (.inl w) hzw)
        (hnbr_two ℓ₀ rfl)
        (hnbr_two ℓ₁ rfl))

private lemma color_lift_no_mixed_edge {C : Type*} [Finite C] (χ : C → ℕ)
    (F₀ G : SimpleGraph C) {x y a b : LiftVert C χ}
    (e : LiftVert C χ → LiftVert C χ) (eC : C ≃ C) (eL : LiftLeaf C χ ≃ LiftLeaf C χ)
    (he_inl : ∀ z, e (.inl z) = .inl (eC z))
    (he_inr : ∀ p, e (.inr p) = .inr (eL p))
    (hnH : ¬ (liftGraph χ G).Adj x y)
    (hab : (liftGraph χ F₀).Adj a b) (hfa : e a = x) (hfb : e b = y)
    (hm : ∀ z₁ z₂, (liftGraph χ F₀).Adj z₁ z₂ →
      (liftGraph χ G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj (e z₁) (e z₂)) :
    ∀ (p₀ : LiftLeaf C χ) (y₀ : C), s(x, y) = s(.inr p₀, .inl y₀) → False := by
  classical
  let := Fintype.ofFinite C
  let F := liftGraph χ F₀
  let H := liftGraph χ G
  intro p₀ y₀ hsym_xy
  have hp₀_ne_y₀ : p₀.1 ≠ y₀ := by
    intro heq
    apply hnH
    have hH_py : H.Adj (.inr p₀) (.inl y₀) := heq.symm
    rcases Sym2.eq_iff.mp hsym_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hH_py
    · exact hH_py.symm
  let z₀ : C := eC.symm y₀
  have he_z₀ : e (.inl z₀) = .inl y₀ := by
    rw [he_inl]
    exact congrArg Sum.inl (eC.apply_symm_apply y₀)
  have hab_p₀ : (eL.symm p₀).1 = z₀ := by
    have hsym_ab : s(e a, e b) = s(.inr p₀, .inl y₀) := by
      rw [hfa, hfb, hsym_xy]
    cases a with
    | inl za =>
        cases b with
        | inl zb =>
            rw [he_inl, he_inl, Sym2.eq_iff] at hsym_ab
            rcases hsym_ab with ⟨h1, _⟩ | ⟨_, h1⟩ <;> cases h1
        | inr pb =>
            rw [he_inl, he_inr, Sym2.eq_iff] at hsym_ab
            rcases hsym_ab with ⟨h1, _⟩ | ⟨h1, h2⟩
            · cases h1
            · have hza : za = z₀ :=
                eC.injective ((Sum.inl_injective h1).trans (eC.apply_symm_apply y₀).symm)
              have hpb : pb = eL.symm p₀ :=
                eL.injective ((Sum.inr_injective h2).trans (eL.apply_symm_apply p₀).symm)
              change za = pb.1 at hab
              rw [← hpb, ← hab, hza]
    | inr pa =>
        cases b with
        | inl zb =>
            rw [he_inr, he_inl, Sym2.eq_iff] at hsym_ab
            rcases hsym_ab with ⟨h1, h2⟩ | ⟨_, h2⟩
            · have hzb : zb = z₀ :=
                eC.injective ((Sum.inl_injective h2).trans (eC.apply_symm_apply y₀).symm)
              have hpa : pa = eL.symm p₀ :=
                eL.injective ((Sum.inr_injective h1).trans (eL.apply_symm_apply p₀).symm)
              change zb = pa.1 at hab
              rw [← hpa, ← hab, hzb]
            · cases h2
        | inr pb =>
            exact False.elim hab
  have hset_eq : (Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => (eL.symm q).1 = z₀) =
      insert p₀ ((Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => q.1 = y₀)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hqz
      let p := eL.symm q
      have hFp : F.Adj (.inl z₀) (.inr p) := hqz.symm
      have hH'_q : (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj (e (.inl z₀)) (e (.inr p)) :=
        hm (.inl z₀) (.inr p) hFp
      have he_p : e (.inr p) = .inr q := by
        rw [he_inr]
        exact congrArg Sum.inr (eL.apply_symm_apply q)
      rw [he_z₀, he_p] at hH'_q
      rcases hH'_q with hH_q | hnew
      · change y₀ = q.1 at hH_q
        exact Or.inr hH_q.symm
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hsym_xy, Sym2.eq_iff] at hnew
        rcases hnew.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · exact Or.inl (Sum.inr_injective h2)
    · rintro (rfl | hqy)
      · exact hab_p₀
      · have hq_ne_p₀ : q ≠ p₀ := fun h => hp₀_ne_y₀ (h ▸ hqy)
        let p := eL.symm q
        have hFp : F.Adj (.inl p.1) (.inr p) := rfl
        have hH'_q : (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj (e (.inl p.1)) (e (.inr p)) :=
          hm (.inl p.1) (.inr p) hFp
        have he_p : e (.inr p) = .inr q := by
          rw [he_inr]
          exact congrArg Sum.inr (eL.apply_symm_apply q)
        rw [he_inl, he_p] at hH'_q
        rcases hH'_q with hH_q | hnew
        · change eC p.1 = q.1 at hH_q
          have : eC p.1 = eC z₀ := by
            change eC p.1 = eC (eC.symm y₀)
            rw [hH_q, hqy, eC.apply_symm_apply]
          exact eC.injective this
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hsym_xy, Sym2.eq_iff] at hnew
          rcases hnew.1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases h1
          · exact False.elim (hq_ne_p₀ (Sum.inr_injective h2))
  have hcard_eq := congrArg Finset.card hset_eq
  have hp₀_notMem : p₀ ∉ (Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => q.1 = y₀) := by
    simp [hp₀_ne_y₀]
  rw [card_liftLeaf_preimage_fiber, Finset.card_insert_of_notMem hp₀_notMem,
    card_liftLeaf_fiber] at hcard_eq
  omega

private lemma color_lift_completion {C : Type*} [Finite C] (χ : C → ℕ)
    (F₀ G : SimpleGraph C) (hdeg : ∀ z : C, ∃ w : C, F₀.Adj z w) :
    ∀ {x y : LiftVert C χ}, x ≠ y → ¬ (liftGraph χ G).Adj x y →
      ∀ (φ : LiftVert C χ → LiftVert C χ), Function.Injective φ →
        (∃ a b : LiftVert C χ, (liftGraph χ F₀).Adj a b ∧ φ a = x ∧ φ b = y) →
        (∀ z₁ z₂ : LiftVert C χ, (liftGraph χ F₀).Adj z₁ z₂ →
          (liftGraph χ G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj (φ z₁) (φ z₂)) →
        ∃ u v : C, x = .inl u ∧ y = .inl v ∧ coloredCompletes χ F₀ G u v := by
  classical
  let := Fintype.ofFinite C
  let F := liftGraph χ F₀
  let H := liftGraph χ G
  intro x y hxy hnH φ hφ ⟨a, b, hab, hfa, hfb⟩ hm
  let e : LiftVert C χ ≃ LiftVert C χ :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ)
  have hinl_isLeft := color_lift_preserves_core χ F₀ G hdeg hxy e hm
  let ψ_fn : C → C := fun z =>
    match hez : e (.inl z) with
    | .inl z' => z'
    | .inr _ =>
        False.elim (by
          have hl := hinl_isLeft z
          rw [hez] at hl
          cases hl)
  have he_inl : ∀ z : C, e (.inl z) = .inl (ψ_fn z) := by
    intro z
    dsimp only [ψ_fn]
    split
    · rename_i z' hez
      exact hez
    · rename_i hez
      have hl := hinl_isLeft z
      rw [hez] at hl
      cases hl
  have hψ_inj : Function.Injective ψ_fn := by
    intro z₁ z₂ hz
    have : e (.inl z₁) = e (.inl z₂) := by rw [he_inl, he_inl, hz]
    exact Sum.inl_injective (e.injective this)
  let eC : C ≃ C := Equiv.ofBijective ψ_fn (Finite.injective_iff_bijective.mp hψ_inj)
  have hinr_notLeft : ∀ p : LiftLeaf C χ, (e (.inr p)).isLeft = false := by
    intro p
    cases hep : e (.inr p) with
    | inr _ => rfl
    | inl z' =>
        have h1 : e (.inl (eC.symm z')) = .inl z' := by
          rw [he_inl]
          exact congrArg Sum.inl (eC.apply_symm_apply z')
        have : (.inl (eC.symm z') : LiftVert C χ) = .inr p :=
          e.injective (h1.trans hep.symm)
        cases this
  let φL_fn : LiftLeaf C χ → LiftLeaf C χ := fun p =>
    match hep : e (.inr p) with
    | .inr q => q
    | .inl _ =>
        False.elim (by
          have hr := hinr_notLeft p
          rw [hep] at hr
          cases hr)
  have he_inr : ∀ p : LiftLeaf C χ, e (.inr p) = .inr (φL_fn p) := by
    intro p
    dsimp only [φL_fn]
    split
    · rename_i q hep
      exact hep
    · rename_i hep
      have hr := hinr_notLeft p
      rw [hep] at hr
      cases hr
  have hφL_inj : Function.Injective φL_fn := by
    intro p₁ p₂ hp
    have : e (.inr p₁) = e (.inr p₂) := by rw [he_inr, he_inr, hp]
    exact Sum.inr_injective (e.injective this)
  let eL : LiftLeaf C χ ≃ LiftLeaf C χ :=
    Equiv.ofBijective φL_fn (Finite.injective_iff_bijective.mp hφL_inj)
  have hno_mixed := color_lift_no_mixed_edge χ F₀ G e eC eL he_inl he_inr hnH hab hfa hfb hm
  -- Deduce both x and y are `.inl`
  obtain ⟨u, rfl⟩ : ∃ u : C, x = .inl u := by
    cases x with
    | inl u => exact ⟨u, rfl⟩
    | inr px =>
        cases y with
        | inl v => exact False.elim (hno_mixed px v rfl)
        | inr py =>
            cases a with
            | inl za =>
                have := he_inl za
                change φ (.inl za) = .inl (ψ_fn za) at this
                rw [hfa] at this
                cases this
            | inr pa =>
                cases b with
                | inl zb =>
                    have := he_inl zb
                    change φ (.inl zb) = .inl (ψ_fn zb) at this
                    rw [hfb] at this
                    cases this
                | inr pb =>
                    exact False.elim hab
  obtain ⟨v, rfl⟩ : ∃ v : C, y = .inl v := by
    cases y with
    | inl v => exact ⟨v, rfl⟩
    | inr py =>
        exact False.elim (hno_mixed py u Sym2.eq_swap)
  -- Deduce color preservation `χ (ψ_fn z) = χ z`
  have hχ_pres : ∀ z : C, χ (ψ_fn z) = χ z := by
    intro z
    have hset_z : (Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => (eL.symm q).1 = z) =
        (Finset.univ : Finset (LiftLeaf C χ)).filter (fun q => q.1 = ψ_fn z) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let p := eL.symm q
      have he_p : e (.inr p) = .inr q := by
        rw [he_inr]
        exact congrArg Sum.inr (eL.apply_symm_apply q)
      constructor
      · intro hpz
        have hFp : F.Adj (.inl z) (.inr p) := hpz.symm
        have hH'_q : (H ⊔ SimpleGraph.fromEdgeSet {s(.inl u, .inl v)}).Adj
            (e (.inl z)) (e (.inr p)) := hm (.inl z) (.inr p) hFp
        rw [he_inl, he_p] at hH'_q
        rcases hH'_q with hH_q | hnew
        · change ψ_fn z = q.1 at hH_q
          exact hH_q.symm
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
          rcases hnew.1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · intro hq_psi
        have hFp : F.Adj (.inl p.1) (.inr p) := rfl
        have hH'_q : (H ⊔ SimpleGraph.fromEdgeSet {s(.inl u, .inl v)}).Adj
            (e (.inl p.1)) (e (.inr p)) := hm (.inl p.1) (.inr p) hFp
        rw [he_inl, he_p] at hH'_q
        rcases hH'_q with hH_q | hnew
        · change ψ_fn p.1 = q.1 at hH_q
          exact hψ_inj (hH_q.trans hq_psi)
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
          rcases hnew.1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    have hcard_z := congrArg Finset.card hset_z
    rw [card_liftLeaf_preimage_fiber, card_liftLeaf_fiber] at hcard_z
    omega
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : C, a = .inl a₀ := by
    cases a with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr pa =>
        have := he_inr pa
        change φ (.inr pa) = .inr (φL_fn pa) at this
        rw [hfa] at this
        cases this
  obtain ⟨b₀, rfl⟩ : ∃ b₀ : C, b = .inl b₀ := by
    cases b with
    | inl b₀ => exact ⟨b₀, rfl⟩
    | inr pb =>
        have := he_inr pb
        change φ (.inr pb) = .inr (φL_fn pb) at this
        rw [hfb] at this
        cases this
  have hψa : ψ_fn a₀ = u := Sum.inl_injective ((he_inl a₀).symm.trans hfa)
  have hψb : ψ_fn b₀ = v := Sum.inl_injective ((he_inl b₀).symm.trans hfb)
  refine ⟨u, v, rfl, rfl, fun h => hxy (congrArg Sum.inl h), hnH, ψ_fn, hψ_inj, hχ_pres,
    ⟨a₀, b₀, hab, hψa, hψb⟩, ?_⟩
  intro z₁ z₂ hz
  have hH'_zz := hm (.inl z₁) (.inl z₂) hz
  change (H ⊔ SimpleGraph.fromEdgeSet {s(.inl u, .inl v)}).Adj
    (e (.inl z₁)) (e (.inl z₂)) at hH'_zz
  rw [he_inl, he_inl] at hH'_zz
  rcases hH'_zz with hG_zz | hnew
  · exact Or.inl hG_zz
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
    refine Or.inr ?_
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    rcases hnew.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl ⟨Sum.inl_injective h1, Sum.inl_injective h2⟩,
        fun h => hnew.2 (congrArg Sum.inl h)⟩
    · exact ⟨Or.inr ⟨Sum.inl_injective h1, Sum.inl_injective h2⟩,
        fun h => hnew.2 (congrArg Sum.inl h)⟩

lemma bootstrapStep_liftGraph {C : Type*} [Fintype C] (χ : C → ℕ)
    (F₀ G : SimpleGraph C) (hdeg : ∀ z : C, ∃ w : C, F₀.Adj z w) :
    bootstrapStep (liftGraph χ F₀) (liftGraph χ G) =
      liftGraph χ (coloredBootstrapStep χ F₀ G) := by
  classical
  let F := liftGraph χ F₀
  let H := liftGraph χ G
  ext x y
  by_cases hH_xy : H.Adj x y
  · constructor
    · intro _
      cases x <;> cases y
      · exact Or.inl hH_xy
      · exact hH_xy
      · exact hH_xy
      · exact False.elim hH_xy
    · intro _
      exact bootstrapStep_le F H hH_xy
  change (bootstrapStep F H).Adj x y ↔ (liftGraph χ (coloredBootstrapStep χ F₀ G)).Adj x y
  rw [bootstrapStep_adj_iff_completes]
  simp only [hH_xy, false_or, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hxy, φ, hφ, hab, hm⟩
    obtain ⟨u, v, rfl, rfl, hcol⟩ := color_lift_completion χ F₀ G hdeg hxy hH_xy φ hφ hab hm
    exact Or.inr hcol
  · intro hRHS
    cases x with
    | inl u =>
        cases y with
        | inl v =>
            rcases hRHS with hG_uv | ⟨huv_ne, hnG_uv, ψ, hψ, hχ, ⟨a₀, b₀, hab₀, hψa, hψb⟩, hm⟩
            · exact False.elim (hH_xy hG_uv)
            · have hlen_eq : ∀ z : C, 2 * χ z + 2 = 2 * χ (ψ z) + 2 := fun z => by rw [hχ z]
              let φ : LiftVert C χ → LiftVert C χ
                | .inl z => .inl (ψ z)
                | .inr ⟨z, i⟩ => .inr (⟨ψ z, Fin.cast (hlen_eq z) i⟩ : LiftLeaf C χ)
              have hφ_inj : Function.Injective φ := by
                intro z₁ z₂ hz
                cases z₁ with
                | inl c₁ =>
                    cases z₂ with
                    | inl c₂ => exact congrArg Sum.inl (hψ (Sum.inl_injective hz))
                    | inr _ => cases hz
                | inr p₁ =>
                    cases z₂ with
                    | inl _ => cases hz
                    | inr p₂ =>
                        rcases p₁ with ⟨c₁, i₁⟩
                        rcases p₂ with ⟨c₂, i₂⟩
                        have hsig := Sum.inr_injective hz
                        have hc : c₁ = c₂ := hψ (congrArg Sigma.fst hsig)
                        subst hc
                        have hi : Fin.cast (hlen_eq c₁) i₁ = Fin.cast (hlen_eq c₁) i₂ :=
                          eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
                        have hi' : i₁ = i₂ := Fin.ext (by simpa using congrArg Fin.val hi)
                        exact congrArg (fun idx => Sum.inr (⟨c₁, idx⟩ : LiftLeaf C χ)) hi'
              refine ⟨fun h => huv_ne (Sum.inl_injective h), φ, hφ_inj,
                ⟨.inl a₀, .inl b₀, hab₀, congrArg Sum.inl hψa, congrArg Sum.inl hψb⟩, ?_⟩
              intro z₁ z₂ hz
              cases z₁ with
              | inl c₁ =>
                  cases z₂ with
                  | inl c₂ =>
                      rcases hm c₁ c₂ hz with hG_adj | hnew
                      · exact Or.inl hG_adj
                      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hnew
                        refine Or.inr ?_
                        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
                        rcases hnew.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact ⟨Or.inl ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩,
                            fun h => hnew.2 (Sum.inl_injective h)⟩
                        · exact ⟨Or.inr ⟨congrArg Sum.inl h1, congrArg Sum.inl h2⟩,
                            fun h => hnew.2 (Sum.inl_injective h)⟩
                  | inr p₂ =>
                      rcases p₂ with ⟨c₂, i₂⟩
                      change c₁ = c₂ at hz
                      subst hz
                      exact Or.inl rfl
              | inr p₁ =>
                  cases z₂ with
                  | inl c₂ =>
                      rcases p₁ with ⟨c₁, i₁⟩
                      change c₂ = c₁ at hz
                      subst hz
                      exact Or.inl rfl
                  | inr _ =>
                      exact False.elim hz
        | inr p =>
            exact False.elim (hH_xy hRHS)
    | inr p =>
        cases y with
        | inl v =>
            exact False.elim (hH_xy hRHS)
        | inr q =>
            exact False.elim hRHS

lemma bootstrapIter_liftGraph {C : Type*} [Fintype C] (χ : C → ℕ)
    (F₀ G₀ : SimpleGraph C) (hdeg : ∀ z : C, ∃ w : C, F₀.Adj z w) :
    ∀ i : ℕ, bootstrapIter (liftGraph χ F₀) (liftGraph χ G₀) i =
      liftGraph χ (coloredBootstrapIter χ F₀ G₀ i)
  | 0 => rfl
  | i + 1 => by
      change bootstrapStep (liftGraph χ F₀) (bootstrapIter (liftGraph χ F₀) (liftGraph χ G₀) i) =
        liftGraph χ (coloredBootstrapStep χ F₀ (coloredBootstrapIter χ F₀ G₀ i))
      rw [bootstrapIter_liftGraph χ F₀ G₀ hdeg i, bootstrapStep_liftGraph χ F₀ _ hdeg]

lemma liftGraph_inj {C : Type*} {χ : C → ℕ} {G₁ G₂ : SimpleGraph C} :
    liftGraph χ G₁ = liftGraph χ G₂ ↔ G₁ = G₂ := by
  constructor
  · intro h
    ext z₁ z₂
    have h' : (liftGraph χ G₁).Adj (.inl z₁) (.inl z₂) ↔
        (liftGraph χ G₂).Adj (.inl z₁) (.inl z₂) := by rw [h]
    exact h'
  · intro h
    rw [h]

end FMS2311C83
