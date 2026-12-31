/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.Shimura.IntegralModel.NeatLevel
public import LeanPool.GeneralizedRiemannHypothesis.New.Seesaw.IndexTypes
public import LeanPool.GeneralizedRiemannHypothesis.Lib.SiegelWeil.Formula.SiegelWeilFormula

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: Chosen places above g, the integer `Data.chosenGroupOrder`, principal level, trivial
stabilisers, sizes. -/

@[expose] public section

namespace GRH

noncomputable section

variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}

namespace Data

/-- A chosen bijection from the infinite places of E to the chosen places above g_i. -/
def chosenEquiv : D.Φ ≃ D.ChosenPlace i :=
  (Parameters.nonempty_infinitePlace_equiv_finPlace (g_modEq_one ..) D.exists_cofactor).some

/-- For each i ∈ {0, 1}, the number of chosen places of E above g_i equals f, the number of
infinite places of E. -/
lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f :=
  (Fintype.card_congr (D.chosenEquiv i)).symm

lemma v_N_eq_exp_neg_one (h : ↑D.N ∈ w.asIdeal) : Valued.v (D.N : LocField w) = .exp (-1) := by
  simp [← Parameters.intValuation_p h (Parameters.not_dvd_N₁_mul_d_of_modEq_one D.N_modEq_one),
    ← v_algebraMap_eq_intValuation]

lemma intValuation_pi (h : D.π ∈ w.asIdeal) : w.intValuation D.π = .exp (-1) :=
  Parameters.intValuation_eq_of_mul_star D.N_modEq_one
  (D.π_mul_star ▸ w.asIdeal.mul_mem_right _ h) ⟨1, by simp [π_mul_star]⟩ h

/-- The product, over the chosen places w of E (those above g₀ and those above g₁), of the
orders of the groups GL_{rt}(𝔽_w), 𝔽_w the residue field. -/
def chosenGroupOrder := Nat.card (∀ x, GL (Fin (D.r * D.t)) (ResField (D.chosen x))) deriving NeZero

lemma prod_q_chosenPlace : ∏ x, (D.chosen x).q = D.gProd ^ D.f := by simp [chosen,
  Fintype.prod_sigma, D.q_eq_g (_ : D.ChosenPlace _).property.2, card_chosenPlace, gProd, mul_pow]

/-- The principal congruence subgroup of level `Data.piGBar` (1 at the chosen places) in the
finite adelic unitary group of rank
n. -/
abbrev chosenLevel := levelOf (n := n) D.chosen ⊥

lemma isChosen_star_iff {i} : ↑(D.g i) ∈ w.asIdeal → (D.IsChosen (star w) ↔ ¬D.IsChosen w) :=
    (Parameters.star_mem_iff (g_modEq_one ..) · D.exists_cofactor)

/-- For a finite index set n with at most rt elements, the order of ∏_w GL_n(𝔽_w), over the
chosen places w above g₀ and g₁, divides `Data.chosenGroupOrder`. -/
lemma card_GL_dvd_chosenGroupOrder (h : Fintype.card n ≤ D.r * D.t) :
  .card (∀ x, GL n (ResField (D.chosen x))) ∣ D.chosenGroupOrder :=
  Subgroup.card_dvd_of_injective (.piMap fun _ ↦ extendGL (Function.Embedding.nonempty_of_card_le
  (by simpa)).some) (by simp [Function.Injective, funext_iff]; grind [extendGL_spec, Units.ext])

instance isConjApart_chosen : IsConjApart D.chosen := ⟨by grind [g_injective, q_eq_g, chosen,
  Function.Injective], fun i ↦ by grind [D.isChosen_star_iff i.2.property.2, chosen, IsChosen]⟩

lemma range_chosen : .range D.chosen =
  {w | D.IsChosen w} := by
  ext w
  constructor
  · rintro ⟨⟨i, chosen⟩, rfl⟩
    exact chosen.property.1
  · intro hw
    obtain ⟨i, chosen, above⟩ := D.isChosen_iff.mp hw
    exact ⟨⟨i, ⟨w, chosen, above⟩⟩, rfl⟩

lemma principalLevel_le_chosenLevel {a} (h : D.piGBar ∣ a) : principalLevel n a ≤ D.chosenLevel :=
  principalLevel_le_levelOf (Ideal.mem_of_dvd _ h ·.2.property.1)

/-- If n has at most 2𝐧_m elements, every subgroup K of the level `Data.chosenLevel` is a free level
for I_n: the stabiliser of each point gK in the rational unitary group is trivial. -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ chosenLevel) (h : Fintype.card n ≤ 2 * D.n D.m) :
  ∀ g, classAut stdRatPoints K g = ⊥ := classAut_eq_bot D.isConjApart_chosen.injective
  (by grw [prod_q_chosenPlace, h, finrank_eq_two_mul_card_infinitePlace,
  pow_mul]; gcongr; use D.nat_lt_of_hasLogBound) hK

/-- Minkowski's lemma: for the standard definite hermitian space of rank at most 2n_m, a
subgroup K of the stabiliser of the standard lattice and any finite adelic g, the stabiliser
of gK in the rational unitary group has order dividing `Data.chosenGroupOrder`. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m) (hK : K ≤ Kf _ n) g :
    .card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := .trans (Subgroup.card_dvd_of_injective
  ((Kf.reduceFamily _).comp (.comp (.subgroupComap ..) (Subgroup.inclusion fun _ ↦ (hK ·.2))))
  ((injective_iff_map_eq_one _).2 (Subtype.ext <| (D.classAut_eq_bot_of_le_chosenLevel le_rfl hn
  _).le ⟨·.property.1, _, ·, rfl⟩))) (D.card_GL_dvd_chosenGroupOrder
      (hn.trans D.nat_le_of_hasLogBound))

lemma IsChosen.not_star : D.IsChosen w →
  ¬D.IsChosen (star w) := by grind [isChosen_iff, isChosen_star_iff]

/-- For an integer n with 0 < |n| ≤ 8m and a finite place w of E, the residue character ω_w^n is
non-trivial if and only if w is a chosen place (`Data.IsChosen`). -/
lemma omega_zpow_ne_one (n : ℤ) (h : n ≠ 0 ∧ n.natAbs ≤ 8 * D.m := by omega) w : (D.ω ^ n) w ≠ 1 ↔
  D.IsChosen w := by
  by_cases chosen : D.IsChosen w
  · refine ⟨fun _ ↦ chosen, fun _ power ↦ ?_⟩
    have divides : (orderOf (D.ω w) : ℤ) ∣ n :=
      orderOf_dvd_iff_zpow_eq_one.mpr (by simpa only [Pi.pow_apply] using power)
    rw [D.orderOf_ω chosen, Int.natCast_dvd] at divides
    exact (Nat.not_dvd_of_pos_of_lt (by lia) (h.2.trans_lt D.nat_lt_of_hasLogBound))
      (Parameters.N₁_mul_d_dvd_M_omega.trans divides)
  · simp [ω, chosen]

instance : D.HasLogUpper (P.Mω D.s) (D.logB / 9) :=
  Parameters.Mω.eq_1 .. ▸ .of_mem_Icc (a := by simpa using D.le_of_hasLogBound)

instance : D.HasLogUpper (.log D.chosenGroupOrder) (32 * D.logX) := ⟨by
  simp only [↓reduceIte]
  grw [chosenGroupOrder, Nat.card_pi, card_GL_le _] <;>
    simp only [card_ResField, Finset.prod_pow, prod_q_chosenPlace,
      Fintype.card_fin, Nat.cast_prod, Nat.cast_pow]
  · use D.le_of_hasLogBound
  · exact Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr Nat.card_pos⟩

end Data

end

end GRH
