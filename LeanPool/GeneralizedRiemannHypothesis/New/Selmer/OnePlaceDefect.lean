/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import Mathlib.NumberTheory.Primorial
public import LeanPool.GeneralizedRiemannHypothesis.New.Selmer.CrystallineBound

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Crystalline losses above ℓ are affordable (see New.Selmer.RibetElement).

This file: Crystalline defect of the dual of a block at one place, by cases. -/

@[expose] public section

namespace GRH

open Lift CoeffRing Module Nat  NeZero NumberField Data Finset

private lemma jump_windows_of_support {P : Parameters} {D : Data P} {i t : ℕ}
    {σ : D.E →+* ℂ} {support : Finset ℤ} (hrow : t ≤ D.t) (hrange : 3 * D.t ≤ D.h₂)
    (hscale : D.h₂ ≤ D.h₂ * D.h₂)
    (bound : ∀ u ∈ support, (D.h₂ ≤ 2 * u.natAbs ∧ u.natAbs ≤ D.h₂ ^ 2 ∨
      |↑(cmSign σ) * u + ↑(D.w i (InfinitePlace.mk σ))| ≤ ↑D.t) ∨ ∃ j < t, u = ↑j) :
    let window := fun sign : ℤˣ ↦ IsInJumpWindow (D.h₂ ^ 2 + 1) sign
      (ite (id (InfinitePlace.mk σ ∈ D.thick)) D.b₁ D.b₂ + (i * D.h + D.h₂ - 2 * D.t))
      (4 * D.t)
    window (-cmSign σ) support ∧ window (cmSign σ) (support.image (-· - 1)) := by
  have positive := D.t_odd.pos
  have centerNonneg' : 2 * D.t ≤ i * D.h + D.h₂ := by omega
  simpa [IsInJumpWindow, ← forall_and] using fun u h ↦ by
    obtain ⟨h, ⟨⟩⟩ := bound u h, Int.units_eq_one_or (cmSign σ) <;>
      simp [*, w, abs_le, Nat.cast_sub centerNonneg'] at h ⊢ <;> lia

/-- Local loss at one place above ℓ. For O large take lattices: one of rank r with row jumps J,
others with single jump c ∈ [0, t); and a class `Lift.InClass` with jumps among theirs, crystalline,
or tame for ℓ ∣ g. For L among them and in the class, Z_f(L^∨(1)) modulo `Lift.cupOrthogonal` has
normalised length ≤ [G_ℓ : j(Γ)]·rk L·loss/x, x = 1 for the row, else D.t.

Crystalline losses above ℓ are affordable. -/
lemma block_defect_le_at_place {P ℓ Γ} {D : Data P} [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 :
  OverGp Γ ℓ] [TopologicalSpace Γ] {e r t J} (hJ : IsRowType D r t J) (hj :
  IsCompletionGroup e 𝒥.toGp) : ∀ᶠ O : CoeffRing ℓ in .atTop, ∀ {L : _ → GalLattice O Γ} {F K U},
  (∃ n, ℓ = D.g n ∧ ∀ s, IsWeilPair (toGp s) 0 → Lift.IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
  F = ⊤ ∧ K = ⊥ → (∀ g, ∀ a ∈ U g, ∃ i, jump (L i).ρ g a ≠ 0) →
  (∀ i g, HasJumps (L i).ρ (coeffEmb O g) (i.elim (J (complexEmbOf e g)) fun c : Fin t ↦ {↑c})) →
  finrank O (L none) = r → ∀ c, let x := ite (c = none) 1 D.t; InClass F K U (L c) →
    O.normLength (relLength (crysCocycles (L c).tateDual.ρ) (cupOrthogonal (InClass F K U) _)) ≤
    𝒥.toGp.range.index * ↑(finrank O (L c) * (loss D ℓ / x)) := by
  have three_t : 3 * D.t ≤ D.h₂ := D.nat_le_of_hasLogBound
  obtain ⟨⟨k, -, he, un, y, A, hy⟩, N, ⟨i, a, m⟩⟩ := exists_kummer_chart Γ,
    D.nat_le_of_hasLogBound (B := D.k * D.t).trans' ∘
    le_of_dvd one_le ∘ hp.out.dvd_of_dvd_pow ∘ (dvd_trans · P.N₁_mul_d_dvd_M_omega), hJ.low_or_high,
    D.t_odd.pos, D.k_pos, hJ.t_le, D.h₂.le_mul_self
  filter_upwards [eventually_primitiveRoot (ℓ ^ k.f.val - 1)] with O ⟨ζ, z⟩ L F K U Y B T rfl c x H
  choose r R using @coeffEmb_surjective _ _ O; replace T i g a := R g ▸ T i _ a
  simp only [T, ne_eq, Multiset.count_eq_zero, Decidable.not_not, Option.exists, Option.elim_none,
    Option.elim_some, Multiset.mem_singleton, Fin.exists_iff, exists_prop] at B
  have W g : let σ := complexEmbOf e (r g)
    let v := (IsInJumpWindow (D.h₂ ^ 2 + 1) · (ite (id (.mk σ ∈ D.thick)) D.b₁ D.b₂ + (i * D.h +
      D.h₂ - 2 * D.t)) (4 * D.t)); v (-cmSign σ) (U g) ∧ v (cmSign σ) ((U g).image (-· - 1)) := by
    intro σ
    exact jump_windows_of_support hJ.t_le three_t D.h₂.le_mul_self
      fun u h ↦ (B g u h).imp_left (m σ u)
  obtain ⟨hD, ⟨X⟩, ⟨n, ⟨⟩, Y⟩ | ⟨⟨⟩, ⟨⟩⟩⟩ := H.dual, (by lia : x ≤ D.t ∧ 0 < x), Y
  · have G g := (hj.2 g).2 (fixes_emb_of_fixes_rootsOfUnity fun z hz ↦
      (exists_apply_eq_pow (P.not_dvd_N₁_mul_d_of_modEq_one (D.g_modEq_one _)) hz
      g).elim (by simp [pow_eq_pow_of_modEq ((D.g_modEq_one _).pow _) hz]))
    refine normLength_defect_le hD.isPotCrys ?_ (tame_types_exponent (Γ :=
      ⟨Γ⟩) hj.1 G hD Y (hj.complexEmbOf_eq_iff.2
      (G (_ / 1)) ▸ W ·) (by grw [sub_le, a]; split <;> use D.nat_lt_of_hasLogBound))
    have divides : D.g n ∣ D.gProd := by
      clear * -; revert n; simp [gProd]
    have positive := one_le_multiplicity_of_dvd out divides
    grw [finrank_linearMap_self, loss, Nat.padicValNat_def, ← positive, ← le_self_add, X]
    gcongr; rify; use D.le_of_hasLogBound
  let F := (coeffEmb O · ζ)
  have C {g g' k} (this : F g' = F g ^ k) :=
    cycCharMod_eq_iff.1 (cycCharMod_eq_of_isPrimitiveRoot (g := g' * g⁻¹) (.map_of_injective
    (.coe_submonoidClass_iff.2 z) g.injective) (by simpa [coeffEmb, F, ← map_pow]))
  let w z g := ite (ℓ ∣ D.cycloConductor) (.mk (complexEmbOf e g) ∈ D.thick) (F g = z)
  have u h := un fun _ ↦
    (hj.2 _).2 ∘ fixes_emb_of_fixes_rootsOfUnity ∘ apply_eq_self_of_mem_inertiaGroup h
  have σ h g g' (H : F g = F g' ^ 1) :=
    hj.complexEmbOf_eq_iff.2 (k.chart_isChartOf _ ⟨(fixes_roots_iff_fixesLambda (g * g'⁻¹)).1
    (by simpa using C H), sub_eq_iff_eq_add.2 (u h).1 ▸ by simp [k.theta_E]⟩)
  refine crystalline_defect_le (Γ := ⟨Γ⟩) _ D.m D.h₂ (finrank O (L c) * D.m / (D.k * x))
    D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound
    D.nat_le_of_hasLogBound D.lt_of_hasLogBound (by grw [sub_le, a]; use D.nat_lt_of_hasLogBound)
    D.nat_le_of_hasLogBound (W · |>.1) (fun g _ h ↦ (W g).2 _
    (filter_subset (jump (L c).tateDual.ρ g · ≠ 0) _ h)) (hD.imp_right (by simp +contextual)) ?_ (by
    simp only [reducePow, finrank_linearMap, finrank_self, mul_one, cast_mul, cast_ofNat, cast_add,
      loss]
    grw [cast_div_le, cast_div_le, ← X]; field_simp
    norm_cast; clear * -
    lia) k ⟨ζ, by erw [card_units, card_flatFq, z.pow_eq_one]⟩ (∃ g,
    .mk (complexEmbOf e g) ∈ D.thick ∧
    F g = ·) (cmSign ∘ complexEmbOf e ∘ Classical.epsilon ∘ w) hj.1 he (by
    grw [Nat.le_mul_of_pos_right k.e k.f.pos, he, hj.index_eq_card_range, Finite.card_subtype_le]
    simpa [Embeddings.card, finrank_eq_two_mul_card_infinitePlace] using D.nat_le_of_hasLogBound)
    (fun g H ↦ by
      clear * - R σ H N C
      grind [cmSign_eq_of_thick, @Classical.epsilon_spec _ (w (g ζ)) (by grind)])
    (if h : _ then .inr ⟨N h, by simp [w, h]⟩ else
      .inl ⟨u h, le_of_not_ge (h ∘ (dvd_trans
        · (.trans (by cbv) ((P.dvd_N₀.mul_right _).mul_right _))) ∘ hp.out.dvd_primorial_iff.2)⟩)
        (by
    rintro h _ a p b q ⟨_, c, ⟨⟩⟩ ⟨_, _, E⟩ ⟨_, v, B⟩
    rcases (pow_sub_one_mul out _).trans (apply_eq_pow_of_isFrob hy (not_dvd_ordCompl hp.out out)
      ((P.isPrimitiveRoot_zeta.pow_of_dvd out (ordProj_dvd ..)).map_of_injective
      e.injective).pow_eq_one).symm,
      log_mono .refl hp.out.one_lt (D.nat_le_of_hasLogBound : D.h₂ ^ 3 ≤ (2 ^ D.s) ^ 12) with X
    simp only [k_pos, MonoidHom.mem_range, id_eq, Pi.bot_apply, AlgEquiv.smul_def,
      AlgEquiv.mul_apply, AlgEquiv.coe_inv, pow_one, mem_Icc, map_pow, (hj.2 _).1 A, ne_eq,
      pow_eq_zero_iff', map_eq_zero,
      P.isPrimitiveRoot_zeta.ne_zero out, not_and, Decidable.not_not, false_and,
      not_false_eq_true, mul_eq_right₀, succ_eq_add_one, reduceAdd, ← pow_mul 2, Order.lt_two_iff,
      Std.le_refl, log_pow] at *
    apply not_thick_of_short_arc c v (C B _ X) (C (by rwa [E, ← pow_mul, ← pow_add]) _ X)
      h <;> omega)
  cases c with
  | none =>
    left
    simp only [jump_tateDual H.isPotCrys, Option.elim_none, ne_eq, Multiset.count_eq_zero,
      Decidable.not_not, mem_filter, mem_image, cast_add, cast_pow, cast_one, neg_add_rev,
      Int.reduceNeg, x, ↓reduceIte, mul_one, le_div_iff_mul_le, *]
    clear W T H hD C
    exact fun g ↦ ⟨by grind [Int.units_natAbs], (hJ.card_low_le _).trans' (by
      gcongr
      induction J _ using Multiset.induction <;> simp [Multiset.count_cons,
        Multiset.countP_cons, sub_eq_iff_eq_add, neg_eq_iff_eq_neg]
      lia)⟩
  | some chosen =>
    right
    simp only [jump_tateDual H.isPotCrys, Option.elim_some, ne_eq,
      Multiset.count_eq_zero, Multiset.mem_singleton, Decidable.not_not, cast_add, cast_pow,
      cast_one, neg_add_rev, Int.reduceNeg, T]
    clear W T H hD C
    intro g u hu
    have equality := (mem_filter.1 hu).2
    have small : (chosen : ℕ) ≤ D.h₂ ^ 2 := by
      have chosen_le : (chosen : ℕ) ≤ D.t := chosen.isLt.le.trans hJ.t_le
      have quadratic := D.h₂.le_mul_self
      rw [pow_two]
      omega
    have smallInt : (chosen : ℤ) ≤ ↑D.h₂ ^ 2 := by exact_mod_cast small
    exact mem_Icc.2 ⟨by omega, by omega⟩

end GRH
