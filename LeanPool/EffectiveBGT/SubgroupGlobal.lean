/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Explicit
public import LeanPool.EffectiveBGT.GlobalSeries
public import LeanPool.EffectiveBGT.GlobalStatement

/-! # Subgroup global in the approximate-group development -/

@[expose] public section

namespace BGT.Global
open scoped Pointwise
open Local.Paths Local.Chart
variable {G : Type} [Group G] [DecidableEq G] {A X P : Finset G}

open Classical in
theorem growth_bound (cover : A ^ 2 ⊆ X * A) (n : ℕ) :
    (A ^ (n + 1)).card ≤ X.card ^ n * A.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sub : A ^ (n + 1 + 1) ⊆ X * A ^ (n + 1) := by
      rw [show n + 1 + 1 = 2 + n by omega, pow_add, pow_succ' A n, ← mul_assoc]
      exact Finset.mul_subset_mul cover (Finset.Subset.refl _)
    apply (Finset.card_le_card sub).trans
    apply Finset.card_mul_le.trans
    rw [pow_succ' X.card n, mul_assoc]
    exact Nat.mul_le_mul_left _ ih

open Classical in
theorem cosets_times_progression (U : Subgroup G) (sub : P ⊆ A ^ 4)
    (inside : (P : Set G) ⊆ U) :
    (A.image (QuotientGroup.mk (s := U))).card * P.card ≤ (A ^ 5).card := by
  let T := A.image (QuotientGroup.mk (s := U))
  have reps (x : ↥T) : ∃ a ∈ A, (QuotientGroup.mk a : G ⧸ U) = x.val :=
    Finset.mem_image.mp x.property
  choose v hv eq using reps
  have into (x : ↥T × ↥P) : v x.1 * x.2.val ∈ A ^ 5 := by
    rw [pow_succ' A 4]
    exact Finset.mem_mul.mpr ⟨_, hv _, _, sub x.2.property, rfl⟩
  let f : ↥T × ↥P → ↥(A ^ 5) := fun x => ⟨_, into x⟩
  have inj : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, w⟩ h
    have e : v x * u.val = v y * w.val := congrArg Subtype.val h
    have q : x = y := by
      apply Subtype.ext
      rw [← eq, ← eq, ← QuotientGroup.mk_mul_of_mem (v x) (inside u.property), e,
        QuotientGroup.mk_mul_of_mem _ (inside w.property)]
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f inj

open Classical in
theorem coset_bound {k F n m : ℕ} (growth : (A ^ 5).card ≤ k ^ 6 * A.card)
    (ne : P.Nonempty) (sub : P ⊆ A ^ 4) (large : A.card ≤ F * P.card)
    (cost : F ≤ 2 ^ n) (budget : 6 * k + n ≤ m) :
    (A.image (QuotientGroup.mk (s := Subgroup.closure (P : Set G)))).card ≤ 2 ^ m := by
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ne)
  apply (cosets_times_progression _ sub Subgroup.subset_closure).trans
  apply growth.trans
  apply (Nat.mul_le_mul_left _ large).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : k ≤ 2 ^ k) 6) cost).trans
  rw [← pow_mul, ← pow_add, mul_comm k 6]
  exact Nat.pow_le_pow_right (by decide) budget

end BGT.Global

namespace BGT
open Global Local.Paths Local.Chart
open scoped Pointwise

open Classical in
/-- Only the growth profile is needed to extract the subgroup from the chart. -/
theorem structure_profile {K : Local.Budget} (hK : 1 ≤ K.base)
    {G : Type} [Group G] [DecidableEq G] {A : Finset G} (h : (total G).Covered K A)
    {rank costBound : ℕ}
    (rk : 2 * bits (Local.param K) (Local.branch K) ≤ rank)
    (cb : 512 * bits (Local.param K) (Local.branch K) ^ 2 ≤ costBound) :
      ∃ (G₀ : Subgroup G) (I : Subgroup G₀) (_ : I.Normal),
        Finite I ∧
        (∃ H : Subgroup G₀, H.FiniteIndex ∧ Group.IsNilpotent H) ∧
        (I.map G₀.subtype : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
        (∃ T : Finset G, (T : Set G) ⊆ (↑(A ^ 4) : Set G) ∧
          Subgroup.closure (T : Set G) = G₀) ∧
        (∃ _ : Group.IsNilpotent (G₀ ⧸ I),
          Group.nilpotencyClass (G₀ ⧸ I) ≤ rank) ∧
        (∃ U : Finset (G₀ ⧸ I), U.card ≤ rank ∧
          Subgroup.closure (U : Set (G₀ ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := G₀))).card ≤ 2 ^ costBound := by
  let k := Local.param K
  have hk := Local.param_two K
  have ga : (A ^ 5).card ≤ k ^ 6 * A.card := by
    obtain ⟨W, sub, limit⟩ := Local.growth h 4 (by decide)
    rw [power] at sub
    apply (Finset.card_le_card (show A ^ 5 ⊆ W from sub)).trans
    have le : W.card ≤ k ^ 3 * Local.branch K ^ 3 * A.card := by
      change (W.card : ℝ) ≤ ((k ^ 3 * Local.branch K ^ 3 : ℕ) : ℝ) * A.card at limit
      exact_mod_cast limit
    apply le.trans
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Local.branch_le K) _)).trans_eq
      (pow_add k 3 3).symm
  let p := packingCount K
  let E := Nat.clog 2 p
  let a := linearRadius (2 * E) / growth (2 * E)
  have pos : 0 < a := div_pos (linearRadius_pos _) (growth_pos _)
  have le : a ≤ 1 := (div_le_self (linearRadius_pos (2 * E)).le (growth_one _)).trans
    ((linearRadius_small _).trans (by norm_num))
  have hp : p ≤ 2 ^ E := Nat.le_pow_clog (by decide) p
  obtain ⟨R⟩ := regular_exists hK h
  have half := R.packing h hK
  obtain ⟨r, hr, u, m, S, T⟩ := Tower.construct_linear hp ((R.chart h).dyadic_clog half)
  have budget := radius_budget hr (linearRadius_pos _) le_rfl
  let D := R.quotientData h
  let B := (R.chart h).progression u (sides (linearRadius (2 * E)) m)
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ B := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have sub : R.inner (a / 10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q, T.contains_ball budget (R.ball_size_le h le q)⟩
  have ne : P.Nonempty := ⟨1, sub (R.unit h (by positivity))⟩
  have large := R.covered_density h half (halvings (2 * E)) (scale_reached (2 * E)) sub
  have inside : P ⊆ A ^ 4 := by
    intro x hx
    have t := ((mem x).mp hx).1.1.1
    rwa [power] at t
  let U := Subgroup.closure (P : Set G)
  have dm (x : G) : x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ (B : Set R.Class) := mem x
  obtain ⟨I, hn, fin, sm, series, g, gen⟩ := Global.Window.structure_of_box
    (show Subgroup.closure (P : Set G) = U from rfl) dm (T.main_box budget) T.side_one
        (T.triangular budget)
  have : Group.IsNilpotent (U ⧸ I) := ⟨r, series⟩
  have limit := packing_exponent K
  have bound := hr.trans ((Nat.mul_le_mul_left _ limit).trans rk)
  have cost := costs hp (density_le_packing K)
  refine ⟨U, I, hn, fin, virtually I inferInstance, fun _ hx => inside (sm hx), ⟨P, inside, rfl⟩,
    ⟨inferInstance, (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp series).trans
        bound⟩,
    ⟨Finset.univ.image g,?_,?_⟩, coset_bound ga ne inside large cost
      ((total_exponent hk (Local.branch_pos K) limit).trans cb)⟩
  · exact Finset.card_image_le.trans (by simpa using bound)
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using gen

open Classical in
theorem covered_structure : CoveredStructure := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨X, s, cx, cov⟩ := cover
  have h : (total G).Covered K A := by
    refine ⟨⟨one, inv⟩, fun w _ => ⟨_, product w⟩,.inl ⟨Local.branch_real K, X,?_, cx,?_⟩⟩
    · rw [power]; exact s
    rw [sq] at cov
    intro x hx
    exact Finset.mem_mul.mp (cov (Finset.mem_mul.mpr hx))
  have hk : 2 ≤ k := le_max_left _ _
  have bound : bits (Local.param K) (Local.branch K) ≤ k ^ explicitPackingExponent := by
    rw [Local.branch_real]
    have a : 768 * 2 ^ 99 ≤ k ^ 131 :=
      (by decide : 768 * 2 ^ 99 ≤ 2 ^ 131).trans (Nat.pow_le_pow_left hk _)
    change 768 * 2 ^ 99 * k ^ 40 * k ^ 89 ≤ k ^ explicitPackingExponent
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a)).trans_eq
      (by unfold explicitPackingExponent; ring)
  apply structure_profile hK h
  · exact (Nat.mul_le_mul hk bound).trans_eq (pow_succ' _ explicitPackingExponent).symm
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left hk 9) (Nat.pow_le_pow_left bound 2)).trans_eq
    (by rw [explicitCoverExponent, pow_add, pow_mul])

open Classical in
theorem corollary12Ultra : Corollary12Ultra := by
  intro K hK k G inst dec A one inv cover
  have hk : 2 ≤ k := le_max_left _ _
  have c := reduced_bounds hk
  apply structure_profile hK (approx one inv cover).controlled
  · rw [Local.reduced_rate]
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans c.1
  rw [Local.reduced_rate]
  exact c.2

open Classical in
theorem corollary12Sharp : Corollary12Sharp := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨X, _, _, s, c, b⟩ := cover
  exact covered_structure K hK G A one inv ⟨X, s, c, b⟩

open Classical in
theorem corollary12 : Corollary12 := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨U, I, hn, fin, virt, sm, gen, ⟨nil, cls⟩, ⟨T, sz, span⟩, c⟩ :=
    corollary12Sharp K hK G A one inv cover
  have hk : 1 ≤ k := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have up : k ^ explicitRankExponent ≤ k ^ 1300000 := by
    apply pow_le_pow_right₀ hk
    decide
  refine ⟨U, I, hn, fin, virt, sm, gen, ⟨nil, cls.trans up⟩, ⟨T, sz.trans up, span⟩, c.trans ?_⟩
  apply pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2)
  apply pow_le_pow_right₀ hk
  decide

end BGT
