/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LogRankStatement
public import LeanPool.EffectiveBGT.Slices
public import LeanPool.EffectiveBGT.Boundary
public import LeanPool.EffectiveBGT.ChartCount
public import LeanPool.EffectiveBGT.SubgroupGlobal

/-! # Log rank in the approximate-group development -/

@[expose] public noncomputable section

namespace BGT.LogRank
open Finset Local.Paths Local.Chart
open scoped Pointwise

attribute [local irreducible] chartParam power colours windowPower lastScale

variable {G : Type} [Group G] [DecidableEq G] {U : Subgroup G} {A X B : Finset G}
  {p k n m a : ℕ}

open Classical in
/-- The real scale given by the reciprocal integral precision denominator. -/
def delta (k : ℕ) := 1 / (denominator k : ℝ)

open Classical in
theorem den_eq (k : ℕ) :
    (denominator k : ℝ) = 2 ^ (128 * (depth k + 1)) * (precision k : ℝ) * precision k * (colours k
        + 1) := by
  unfold denominator
  push_cast
  rfl

open Classical in
theorem delta_pos (k : ℕ) : 0 < delta k := by
  have := prec_one k
  rw [delta, den_eq]
  positivity

open Classical in
theorem delta_small (k : ℕ) : delta k ≤ linearRadius (depth k) := by
  rw [delta, linearRadius, den_eq]
  apply one_div_le_one_div_of_le (by positivity)
  have := prec_one k
  exact ((le_mul_of_one_le_right (by positivity) this).trans
    (le_mul_of_one_le_right (by positivity) this)).trans
      (le_mul_of_one_le_right (by positivity) (by simp))

open Classical in
theorem input_small (le : n ≤ depth k) : growth n * rho k ≤ 1 / 1000000 := by
  rw [rho, mul_one_div, div_le_div_iff₀ (by have := prec_one k; positivity) (by norm_num)]
  unfold precision growth
  push_cast
  rw [one_mul, pow_succ _ (depth k)]
  apply mul_le_mul _ (by norm_num) (by norm_num) (by positivity)
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (10000000000 : ℝ) ≤ 1000000000000) _).trans
    (pow_le_pow_right₀ (by norm_num) le)

open Classical in
theorem padding_room (le : n ≤ depth k) :
    (colours k + 1 : ℝ) * delta k * 10 ^ n ≤ rho k := by
  have big : (10 : ℝ) ^ n ≤ precision k := by
    unfold precision
    push_cast
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 1000000000000) _).trans
      (pow_le_pow_right₀ (by norm_num) (le.trans (Nat.le_succ _)))
  have ge := prec_one k
  have u : (10 : ℝ) ^ n ≤ 2 ^ (128 * (depth k + 1)) * (precision k : ℝ) :=
    big.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  rw [delta, rho, den_eq]
  field_simp
  exact u

open Classical in
theorem reached (k : ℕ) :
    (1 / 1000 : ℝ) / 2 ^ (halvings k) ≤ delta k / growth (depth k) := by
  rw [delta, div_div, div_div]
  have e : (0 : ℝ) < denominator k := by rw [den_eq]; have := prec_one k; positivity
  apply one_div_le_one_div_of_le (by have := growth_pos (depth k); positivity)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
  have b : (halvings k : ℝ) ≤ 2 ^ halvings k := by exact_mod_cast Nat.lt_two_pow_self.le
  apply le_trans _ b
  rw [halvings, growth]
  push_cast
  exact le_rfl

open Classical in
/-- The window and the smaller extraction radius can be budgeted independently. -/
structure Extraction (k m j : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ linearRadius (depth k)
  room : ∀ {n}, n ≤ depth k → ((k : ℝ) ^ m + 1) * δ * 10 ^ n ≤ rho k
  scale : (1 / 1000 : ℝ) / 2 ^ j ≤ δ / growth (depth k)

variable {j : ℕ} {δ : ℝ}

section
variable {K : ℝ} (h : (Global.total G).Covered K B) (R : Regular (Global.total G) B K)

open Classical in
omit [DecidableEq G] in
theorem triple_image {x y : G} {z : R.Class}
    (hx : x ∈ R.inner (rho k / 10)) (hy : y ∈ R.inner (rho k / 10))
    (hz : (R.chart h).d z ≤ rho k) :
    x * y * R.rep z ∈ R.inner 1 ∧ product3 (R.quotient h) (R.pi h x) (R.pi h y) z =
      R.pi h (x * y * R.rep z) := by
  have sm : rho k / 10 ≤ 1 / 10 := by linarith [rho_le k]
  have a := R.mono sm hx
  have b := R.mono sm hy
  have d : R.rep z ∈ R.inner (1 / 10) := by
    change 10 * R.t (R.rep z) ≤ _ at hz
    exact ⟨(R.rep_mem _).1, by linarith [rho_le k]⟩
  have u : x * y ∈ R.inner (1 / 3) := R.combine h a b rfl (by norm_num) (by norm_num)
  have w : x * y * R.rep z ∈ R.inner 1 := R.combine h u d rfl (by norm_num) (by norm_num)
  have ux := R.mono (by norm_num : (1 : ℝ) / 10 ≤ 1)
  have v := R.mono (by norm_num : (1 : ℝ) / 3 ≤ 1) u
  have e := (R.quotient h).total_eq (R.descend h (ux a) (ux b) v rfl)
  have f := (R.quotient h).total_eq (R.descend h v (R.rep_mem z) w rfl)
  rw [R.pi_rep h] at f
  exact ⟨w, by rw [product3, e, f]⟩

open Classical in
theorem stop (budget : Extraction k m j δ) (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) (cov : A ^
    2 ⊆ X * A)
    (cx : X.card ≤ a) (ak : a ≤ k) (ak' : 1 ≤ a)
    (sub : ∀ x ∈ R.inner 1, x ∈ U ∧ x ∈ A ^ m)
    (tiny : ∀ x ∈ slice (A ^ 2) U, x ∈ R.inner (rho k / 10)) :
    ∃ r ≤ depth k, 2 ^ r ≤ a ^ 2 ∧ ∃ g : Fin r → R.Class, ∃ l S, Tower δ (R.chart h) g l S := by
  let n := Nat.log 2 (a ^ 2) + 1
  have pos : a ^ 2 ≠ 0 := by positivity
  have low : 2 ^ (Nat.log 2 (a ^ 2)) ≤ a ^ 2 := Nat.pow_log_le_self _ pos
  have high : a ^ 2 < 2 ^ n := Nat.lt_pow_succ_log_self (by decide) _
  have lt : n ≤ depth k := by
    have e : a ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (ak.trans Nat.lt_two_pow_self.le) _
    rw [← pow_mul, mul_comm k 2] at e
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans e)
    unfold n depth
    omega
  let F := (X ^ m)⁻¹
  have hc : Fintype.card ↥F ≤ k ^ m := by
    unfold F
    rw [Fintype.card_coe, card_inv]
    exact card_pow_le.trans (Nat.pow_le_pow_left (cx.trans ak) _)
  have rep (q : R.Class) : ∃ t : ↥F, R.rep q * t.val⁻¹ ∈ A := by
    have hz := (sub _ (R.rep_mem q)).2
    obtain ⟨x, hx, t, ht, e⟩ := Finset.mem_mul.mp
      (right_powers sym cov m (pad one hz (Nat.le_succ _)))
    exact ⟨⟨t, ht⟩, by change R.rep q * t⁻¹ ∈ A; rw [← e, mul_inv_cancel_right]; exact hx⟩
  choose f hf using rep
  have cut := budget.small.trans (linearRadius_small _)
  have sm : rho k ≤ 1 / 1000000 :=
    (le_mul_of_one_le_left (rho_pos k).le (growth_one _)).trans (input_small lt)
  rcases expand_or_stop (C := R.chart h) n f hc (rho_pos k) (rho_pos k) budget.pos
      cut (input_small lt) sm (by push_cast; exact budget.room lt) with ⟨r, hr, l⟩|⟨t, e⟩
  · exact ⟨r, hr.le.trans lt, (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt_succ hr)).trans low, l⟩
  obtain ⟨b, mb, largest⟩ := exists_max_image A
    (fun b => ((through A U b).image (R.pi h)).card) ⟨1, one⟩
  let T := through A U b
  let V := (R.inner_finite h 1).toFinset.filter (fun x => x * t.val⁻¹ ∈ A ^ 3)
  have iv : ∀ x ∈ V, x ∈ R.inner 1 ∧ x ∈ U ∧ x * t.val⁻¹ ∈ A ^ 3 := by
    intro x hx
    obtain ⟨m, w⟩ := mem_filter.mp hx
    have b := (Set.Finite.mem_toFinset _).mp m
    exact ⟨b, (sub x b).1, w⟩
  have mem : ∀ x ∈ slice (A ^ 2) U, x ∈ R.inner 1 := fun _ hx =>
    R.mono (by linarith [rho_le k]) (tiny _ hx)
  have up : (V.image (R.pi h)).card ≤ a ^ 2 * (T.image (R.pi h)).card :=
    projected_slice (R.quotientData h) sym cx cov mem largest t.val V iv
  have ne : (1 : G) ∈ T := mem_filter.mpr
    ⟨mem_filter.mpr ⟨one_mem_pow one, U.one_mem⟩, by simpa using mb⟩
  exfalso
  apply (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right high
    (Finset.card_pos.mpr (show (T.image (R.pi h)).Nonempty from
      ⟨_, mem_image_of_mem _ ne⟩))))
  apply le_trans _ up
  apply e
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    exact R.ball_size_le h (rho_le k) ((R.mem_ballFin h).mpr (tiny _ (mem_filter.mp hx).1))
  intro i hi j hj q hq eq
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  have yi : y⁻¹ ∈ R.inner (rho k / 10) := R.inverse h (tiny _ (mem_filter.mp hy).1)
  have fyi : (R.quotient h).inv (R.pi h y) = R.pi h y⁻¹ :=
    R.flip_pi h (mem _ (mem_filter.mp hy).1)
  rw [fyi]
  obtain ⟨w, id⟩ := triple_image h R (tiny _ (mem_filter.mp hx).1) yi hq
  have l := hf q
  rw [eq] at l
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr w, by
    rw [mul_assoc (x * y⁻¹)]
    exact mul_pow (through_diff sym hx hy)
      (by simpa using l : R.rep q * t.val⁻¹ ∈ A ^ 1)⟩, id.symm⟩

end

open Classical in
/-- Keep the unit side-length lower bounds through extraction by passing
the same chart box to the global subgroup construction. -/
def Witness (A : Finset G) (a m F : ℕ) :=
  ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ P ⊆ A ^ m ∧
    A.card ≤ F * P.card ∧ 2 ^ r ≤ a ^ 2 ∧
    CosetNormal (Global.total G) P r r ((4 : ℝ) ^ r) ∧
    let V := Subgroup.closure (P : Set G)
    ∃ (I : Subgroup V) (_ : I.Normal), Finite I ∧ (I.map V.subtype : Set G) ⊆ P ∧
      Subgroup.upperCentralSeries (V ⧸ I) r = ⊤ ∧
      ∃ g : Fin r → (V ⧸ I), Subgroup.closure (Set.range g) = ⊤

attribute [local irreducible] size index halvings

open Classical in
theorem extract (hp : 2 ≤ p) (w : Extraction k m j δ)
    (h : (Global.total G).Covered (p : ℝ) B) (R : Regular (Global.total G) B (p : ℝ))
    (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) (cov : A ^ 2 ⊆ X * A)
    (cx : X.card ≤ a) (ak : a ≤ k) (ak' : 1 ≤ a)
    (sub : ∀ x ∈ R.inner 1, x ∈ U ∧ x ∈ A ^ m)
    (tiny : ∀ x ∈ slice (A ^ 2) U, x ∈ R.inner (rho k / 10))
    (big : A.card ≤ 2 ^ (k ^ explicitCoverExponent) * B.card) :
    Witness A a m (2 ^ (k ^ explicitCoverExponent) * (2 ^ (p ^ explicitPackingExponent)) ^ (j +
        1)) := by
  obtain ⟨r, hr, rank, u, l, S, T⟩ := stop h R w one sym cov cx ak ak' sub tiny
  have budget := radius_budget hr w.pos w.small
  let D := R.quotientData h
  let V := (R.chart h).progression u (sides δ l)
  let P := (R.inner_finite h 1).toFinset.filter (fun x => R.pi h x ∈ V)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi h x ∈ V := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have le : δ / growth (depth k) ≤ 1 :=
    (div_le_self w.pos.le (growth_one _)).trans
      (w.small.trans ((linearRadius_small _).trans (by norm_num)))
  have inc : R.inner (δ / growth (depth k) / 10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin h).mpr hx
    exact (mem x).mpr ⟨R.ball_window h le q, T.contains_ball budget (R.ball_size_le h le q)⟩
  have ne : P.Nonempty := ⟨1, inc (R.unit h (by
    have := w.pos; have := growth_pos (depth k); positivity))⟩
  have hK : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have large := R.covered_density h (R.packing h hK) j w.scale inc
  have pc := packingCount_le (p : ℝ)
  rw [param_of_nat hp] at pc
  have dm (x : G) : x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ (V : Set R.Class) := mem x
  have cut : δ ≤ linearRadius r := by
    apply w.small.trans
    unfold linearRadius
    exact one_div_le_one_div_of_le (by positivity)
      (two_pow_mono (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr)))
  have tight := radius_budget (le_refl r) w.pos cut
  have eq : (4 : ℝ) ^ r = normalC r := by simp [normalC, factor]
  refine ⟨P, r, ne, fun x hx => (sub x ((mem x).mp hx).1).2,?_, rank,?_,?_⟩
  · apply big.trans
    rw [mul_assoc, pow_succ' (2 ^ (p ^ explicitPackingExponent)) j]
    apply Nat.mul_le_mul_left
    exact large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      ((density_le_packing _).trans pc) (Nat.pow_le_pow_left pc _)))
  · rw [eq]
    exact ⟨R.Class, D, V, T.normal tight, mem⟩
  exact Global.Window.structure_of_box rfl dm (T.main_box budget) T.side_one (T.triangular budget)

open Classical in
theorem from_window {l : ℕ}
    (hp : 2 ≤ p) (w : Extraction k m j δ) (em : m = 4 * l * 4)
    (h : (Global.total G).Covered (p : ℝ) B) (inc : slice (A ^ 4) U ⊆ B)
    (sub : B ⊆ (slice (A ^ 4) U) ^ l) (R : Regular (Global.total G) B (p : ℝ))
    (tiny : (slice (A ^ 4) U : Set G) ⊆ R.inner (rho k / 10))
    (big : A.card ≤ 2 ^ (k ^ explicitCoverExponent) * (slice (A ^ 4) U).card)
    (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A) (cov : A ^ 2 ⊆ X * A)
    (cx : X.card ≤ a) (ak : a ≤ k) (ak' : 1 ≤ a) :
    Witness A a m (2 ^ (k ^ explicitCoverExponent) * (2 ^ (p ^ explicitPackingExponent)) ^ (j +
        1)) := by
  have small : B ⊆ A ^ (4 * l) := by
    rw [pow_mul]
    exact sub.trans (pow_subset_pow_left (filter_subset _ _))
  have inside : ∀ x ∈ slice (A ^ 4) U, x ∈ U := fun _ hx => (mem_filter.mp hx).2
  have inU := in_pow (U := U) (fun x hx => in_pow inside _ x (sub hx)) 4
  subst m
  apply extract hp w h R one sym cov cx ak ak' (U := U)
  · intro x hx
    have t := hx.1.1
    rw [Global.power] at t
    refine ⟨inU _ t,?_⟩
    rw [pow_mul]
    exact pow_subset_pow_left small t
  · intro x hx
    obtain ⟨m, v⟩ := mem_filter.mp hx
    exact tiny (mem_filter.mpr ⟨pad one m (by decide), v⟩)
  exact big.trans (Nat.mul_le_mul_left _ (card_le_card inc))

open Classical in
theorem witness {K : ℝ} (hK : 1 ≤ K)
    (one : (1 : G) ∈ A) (sym : ∀ x ∈ A, x⁻¹ ∈ A)
    (cover : ∃ X : Finset G, X ⊆ A ^ 3 ∧ (X.card : ℝ) ≤ K ∧ A ^ 2 ⊆ X * A) :
    Witness A ⌊K⌋₊ (power (max 2 ⌈K⌉₊)) (size (max 2 ⌈K⌉₊)) := by
  let k := max 2 ⌈K⌉₊
  obtain ⟨U, I, hn, _, _, sm, _, ⟨nil, cls⟩, _, idx⟩ := covered_structure K hK G A one sym cover
  obtain ⟨Z, S, eq⟩ := pull_series I cls
  obtain ⟨X, _, sz, cov⟩ := cover
  have cx := Nat.le_floor sz
  have ak : ⌊K⌋₊ ≤ k := (Nat.floor_le_ceil K).trans (le_max_right _ _)
  have base : Region U (Z 0) (slice (A ^ 4) U) (k ^ 7) := by
    apply slice_power one sym (cx.trans ak) cov (S.le 0)
    rw [eq]
    exact fun _ h => sm h
  have pd : chartParam k = ratio (k ^ explicitRankExponent) (covers (k ^ explicitRankExponent) k
      (k ^ explicitRankExponent)) := by rw [chartParam]
  obtain ⟨B, h, inc, sub, R, tiny⟩ := build_window pd S base
  have hp := (ratio_two _ _).trans pd.ge
  have w : Extraction k (power k) (halvings k) (delta k) := by
    refine ⟨delta_pos k, delta_small k,?_, reached k⟩
    intro n hn
    simpa only [colours, Nat.cast_pow] using padding_room hn
  unfold size
  exact from_window hp w (by rw [power, windowPower, lastScale]) h inc sub R tiny (slice_large one
      sym idx) one sym cov cx ak (Nat.le_floor (by simpa using hK))


variable {P : Finset G}

open Classical in
theorem cosets_times_progression (U : Subgroup G) (sub : P ⊆ A ^ m)
    (inside : (P : Set G) ⊆ U) :
    (A.image (QuotientGroup.mk (s := U))).card * P.card ≤ (A ^ (m + 1)).card := by
  let T := A.image (QuotientGroup.mk (s := U))
  have reps (x : ↥T) : ∃ a ∈ A, (QuotientGroup.mk a : G ⧸ U) = x.val :=
    Finset.mem_image.mp x.property
  choose v hv eq using reps
  have into (x : ↥T × ↥P) : v x.1 * x.2.val ∈ A ^ (m + 1) := by
    rw [pow_succ' A m]
    exact Finset.mem_mul.mpr ⟨_, hv _, _, sub x.2.property, rfl⟩
  let f : ↥T × ↥P → ↥(A ^ (m + 1)) := fun x => ⟨_, into x⟩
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
theorem cosets {F : ℕ} (cx : X.card ≤ k) (cov : A ^ 2 ⊆ X * A) (ne : P.Nonempty)
    (sub : P ⊆ A ^ m) (large : A.card ≤ F * P.card) :
    (A.image (QuotientGroup.mk (s := Subgroup.closure (P : Set G)))).card ≤ k ^ m * F := by
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr ne)
  apply (cosets_times_progression _ sub Subgroup.subset_closure).trans
  apply (Global.growth_bound cov m).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left cx _) large

end BGT.LogRank

namespace BGT
open LogRank
open scoped Pointwise

open Classical in
theorem logRankProgression : LogRankProgression := by
  intro K hK k G inst dec A one inv cover
  obtain ⟨P, r, ne, sub, large, rank, normal, _⟩ := witness hK one inv cover
  exact ⟨P, r, ne, sub, large, rank, normal⟩

open Classical in
theorem LogRank.to_subgroup {G : Type} [Group G] [DecidableEq G] {A X : Finset G}
    {k a m F : ℕ} (cx : X.card ≤ k) (cov : A ^ 2 ⊆ X * A) (w : Witness A a m F) :
    ∃ (V : Subgroup G) (I : Subgroup V) (_ : I.Normal),
      Finite I ∧ (I.map V.subtype : Set G) ⊆ (↑(A ^ m) : Set G) ∧
      (∃ T : Finset G, T ⊆ A ^ m ∧ Subgroup.closure (T : Set G) = V) ∧
      (∃ _ : Group.IsNilpotent (V ⧸ I), 2 ^ Group.nilpotencyClass (V ⧸ I) ≤ a ^ 2) ∧
      (∃ T : Finset (V ⧸ I), 2 ^ T.card ≤ a ^ 2 ∧ Subgroup.closure (T : Set (V ⧸ I)) = ⊤) ∧
      (A.image (QuotientGroup.mk (s := V))).card ≤ k ^ m * F := by
  obtain ⟨P, r, ne, sub, large, rank, _, I, hn, fin, sm, series, g, gen⟩ := w
  let V := Subgroup.closure (P : Set G)
  have : Group.IsNilpotent (V ⧸ I) := ⟨r, series⟩
  have bd := cosets cx cov ne sub large
  refine ⟨V, I, hn, fin, fun _ hx => sub (sm hx), ⟨P, sub, rfl⟩, ⟨inferInstance,?_⟩,
    ⟨Finset.univ.image g,?_,?_⟩, bd⟩
  · exact (Nat.pow_le_pow_right (by decide)
      (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp series)).trans rank
  · exact (Nat.pow_le_pow_right (by decide)
      (Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin r)).card ≤ r))).trans rank
  simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using gen

open Classical in
theorem logRankSubgroup : LogRankSubgroup := by
  intro K hK k G inst dec A one inv cover
  have w := witness hK one inv cover
  obtain ⟨X, _, sz, cov⟩ := cover
  have cx : X.card ≤ k := (Nat.cast_le.mp (sz.trans (Nat.le_ceil K))).trans (le_max_right _ _)
  exact to_subgroup cx cov w

end BGT
