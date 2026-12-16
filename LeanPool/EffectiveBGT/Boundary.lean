/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Enlarge
public import LeanPool.EffectiveBGT.Counting
public import LeanPool.EffectiveBGT.TotalGroup

/-! # Boundary estimates for spectral coordinates of local approximate groups -/

@[expose] public noncomputable section
namespace BGT.LogRank
open Finset Local Local.Paths Matrix Spectral
open scoped Pointwise

open Classical in
theorem difference {ι : Type} [Fintype ι] [DecidableEq ι] (E : Finset ι)
    (σ : Equiv.Perm ι) (f : ι → ℝ) (v : ℝ)
    (eq : ∀ i, f i = if i ∈ E then v else 0) :
    (∑ i, (f i - f (σ.symm i)) ^ 2) ≤
      2 * (↑((E ∪ E.image σ).card - E.card) : ℝ) * v ^ 2 := by
  let F := E.image σ
  let T := E ∪ F
  have ef (i : ι) : f (σ.symm i) = if i ∈ F then v else 0 := by
    rw [eq]
    simp [F, ← Equiv.eq_symm_apply]
  have cf : F.card = E.card := card_image_of_injective _ σ.injective
  calc
    _ ≤ ∑ i, ((if i ∈ T \ E then v ^ 2 else 0) + (if i ∈ T \ F then v ^ 2 else 0)) := by
      apply sum_le_sum
      intro i _
      rw [ef, eq]
      by_cases a : i ∈ E <;> by_cases b : i ∈ F <;> simp [T, a, b]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        card_sdiff_of_subset (show E ⊆ T from subset_union_left),
        card_sdiff_of_subset (show F ⊆ T from subset_union_right), cf]
      rw [← two_mul, ← mul_assoc]

variable {G : Type} [Group G] [DecidableEq G] {A W : Finset G} {K : ℝ}
  {p k n l v : ℕ} {g : G}
local notation "Ω" => Window (Global.total G) A

open Classical in
theorem in_total {x : G} (h : x ∈ A ^ n) : x ∈ (Global.total G).power A n := by
  rw [Global.power]; exact h

private theorem translated_mem_power {x a : G} {j m : ℕ}
    (hx : x ∈ A ^ j) (ha : a ∈ A) (one : (1 : G) ∈ A) (le : j + 1 ≤ m) :
    x * a ∈ (Global.total G).power A m := by
  apply in_total
  apply pow_subset_pow_right one le
  rw [pow_succ]
  exact mul_mem_mul hx ha

open Classical in
theorem support_bound [Fintype Ω] (h : (Global.total G).Covered K A)
    (one : (1 : G) ∈ A) (σ : Equiv.Perm Ω) (ext : Extends g σ)
    (y : Ω) (hy : y.val ∈ A ^ 24) {V : Finset G} (sub : A ⊆ V)
    (right : ∀ a ∈ A, (y.val⁻¹ * g * y.val) * a ∈ V) :
    (∑ i : Ω, ((Global.total G).kernel A i y -
      (Global.total G).kernel A (σ.symm i) y) ^ 2) ≤
      2 * (↑(V.card - A.card) : ℝ) * ((A.card : ℝ)⁻¹) ^ 2 := by
  let E := univ.filter (fun i : Ω => (Global.total G).Edge A i y)
  have iff (i : Ω) : i ∈ E ↔ ∃ a ∈ A, y.val * a = i.val := by
    simp only [E, mem_filter, mem_univ, true_and]
    exact ⟨reverse_edge h, reverse_edge h⟩
  apply (difference E σ (fun i => (Global.total G).kernel A i y) ((A.card : ℝ)⁻¹)
    (by intro i; simp [E, kernel])).trans
  have product_in_window (a : G) (ha : a ∈ A) :
      y.val * a ∈ (Global.total G).power A 72 :=
    translated_mem_power (A := A) (j := 24) (m := 72) (x := y.val) (a := a)
      hy ha one (by decide)
  have low : A.card ≤ E.card := by
    have inc : A ⊆ E.image (fun i => y.val⁻¹ * i.val) := by
      intro a ha
      have m := product_in_window a ha
      exact mem_image.mpr ⟨⟨_, m⟩, (iff _).mpr ⟨_, ha, rfl⟩, inv_mul_cancel_left _ _⟩
    exact (card_le_card inc).trans card_image_le
  have high : (E ∪ E.image σ).card ≤ V.card := by
    let f := fun i : Ω => y.val⁻¹ * i.val
    rw [← card_image_of_injective _ (show Function.Injective f from
      fun _ _ e => Subtype.ext (mul_left_cancel e))]
    apply card_le_card
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    unfold f
    rcases mem_union.mp hi with a|a
    · obtain ⟨z, hz, e⟩ := (iff _).mp a
      rw [← e, inv_mul_cancel_left]
      exact sub hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp a
    obtain ⟨z, hz, e⟩ := (iff _).mp hj
    have m : j.val ∈ (Global.total G).power A 60 :=
      e ▸ translated_mem_power (j := 24) (m := 60) hy hz one (by decide)
    have ee : g * j.val = (σ j).val := ext j m
    rw [← ee, ← e, ← mul_assoc, ← mul_assoc]
    exact right z hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (tsub_le_tsub high low)) (by norm_num)) (sq_nonneg _)

open Classical in
theorem mass_cost {a p d : ℝ} (ha : 0 < a) (hp : 2 ≤ p) (hd : 0 ≤ d)
    (small : 2 * p ^ 120 * d ≤ a) :
    p ^ 23 * a * (2 * d * (a⁻¹) ^ 2) ≤ (p ^ 23)⁻¹ ^ 2 := by
  have pos : 0 < p := by linarith
  have le : 2 * p ^ 69 * d ≤ a :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ p) (by decide : 69 ≤ 120)) (by norm_num)) hd).trans
          small
  field_simp
  linarith only [le]

open Classical in
theorem boundary_probe [Fintype Ω] (h : (Global.total G).Covered K A) (hK : 1 ≤ K)
    (one : (1 : G) ∈ A) {σ : Equiv.Perm Ω} (ext : Extends g σ)
    {V : Finset G} (sub : A ⊆ V)
    (right : ∀ y ∈ A ^ 24, ∀ a ∈ A, (y⁻¹ * g * y) * a ∈ V)
    (small : tolerance (param K) * (V.card - A.card) ≤ A.card) :
    Probe σ ((param K : ℝ) ^ 23)⁻¹ := by
  let D := (Global.total G).kernel A
  let B := patch (Global.total G) A 23
  let M : Matrix Ω Ω ℝ := Matrix.of fun i j =>
    if j ∈ B then D i j - D (σ.symm i) j else 0
  have bound : mass M ≤ ((param K : ℝ) ^ 23)⁻¹ ^ 2 := by
    unfold mass
    rw [sum_comm]
    rw [← sum_subset (subset_univ B) (by intro j _ hj; simp [M, hj])]
    have e : (2 : ℝ) * (param K : ℝ) ^ 120*↑(V.card - A.card) ≤ (A.card : ℝ) := by
      unfold tolerance at small
      exact_mod_cast small
    apply le_trans _ (mass_cost (Local.card_pos h) (param_big K) (Nat.cast_nonneg _) e)
    have patch_bound := patch_size h hK (i := 23) (by decide)
    rw [branch_real, show multiplier (param K) (param K) 23 = param K ^ 23 by
      change param K ^ 5 * param K ^ 18 = _
      rw [← pow_add], Nat.cast_pow] at patch_bound
    apply le_trans _ (mul_le_mul_of_nonneg_right patch_bound (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    have m := (mem_filter.mp hj).2
    rw [Global.power] at m
    simpa only [M, Matrix.of_apply, ite_eq_left hj] using
      support_bound h one σ ext j m sub (right _ m)
  intro x hx
  have eq : delta σ (D *ᵥ x) = M *ᵥ x := by
    ext i
    simp only [delta, mulVec, dotProduct, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases nz : x j = 0
    · simp [nz]
    have m : j ∈ B := mem_filter.mpr ⟨mem_univ _, hx _ nz⟩
    simp [M, m, sub_mul]
  change normSq (delta σ (D *ᵥ x)) ≤ _
  rw [eq]
  exact op_of_mass bound x

open Classical in
theorem param_of_nat (hp : 2 ≤ p) : param (p : ℝ) = p := by
  change max 2 ⌈(p : ℝ)⌉₊ = p
  rw [Nat.ceil_natCast, max_eq_right hp]

open Classical in
theorem monitored [Fintype Ω] (h : (Global.total G).Covered K A) (hK : 1 ≤ K)
    (one : (1 : G) ∈ A) {V : Finset G} (sub : A ⊆ V)
    (small : tolerance (param K) * (V.card - A.card) ≤ A.card)
    (mem : ∀ i ≤ n, g ^ i ∈ A)
    (right : ∀ i ≤ n, ∀ y ∈ A ^ 24, ∀ a ∈ A, (y⁻¹ * g ^ i * y) * a ∈ V) :
    Monitored (Global.total G) A K g n := by
  have sm : (8 * (cutoffD K : ℝ))⁻¹ ≤ (272 * (unitCost K : ℝ))⁻¹ :=
    inv_anti₀ (by have := unit_pos K; positivity)
      (by unfold cutoffD; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (unitCost K)])
  have cut : ((param K : ℝ) ^ 23)⁻¹ ≤ (8 * (cutoffD K : ℝ))⁻¹ := by
    apply inv_anti₀ (by have := cutoffD_pos K; positivity)
    have c : 8 * 2048 ≤ param K ^ 18 :=
      (by decide : 8 * 2048 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left (param_two K) _)
    rw [cutoffD, unitCost, branch_real]
    exact_mod_cast (show 8 * (2048 * (param K ^ 4 * param K)) ≤ param K ^ 23 from
      (mul_assoc _ _ _).symm.le.trans ((Nat.mul_le_mul_right _ c).trans_eq (by ring)))
  have aux (i : ℕ) (hi : i ≤ n) : ∃ σ : Equiv.Perm Ω, Extends (g ^ i) σ ∧
      Probe σ (8 * (cutoffD K : ℝ))⁻¹ := by
    obtain ⟨σ, ext⟩ := extend_shift h (in_total (into_power one (by decide) (mem i hi)))
    refine ⟨σ, ext, fun x hx => (boundary_probe h hK one ext sub (right i hi) small x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cut _) (normSq_nonneg x)
  have prod (i : ℕ) : (Global.total G).Product (List.replicate i g) (g ^ i) := by
    simpa using Global.product (List.replicate i g)
  refine ⟨?_, fun i hi => ⟨_, prod i, aux i hi⟩⟩
  intro i _ hi
  obtain ⟨σ, ext, bd⟩ := aux i hi
  exact ⟨_, probe_shift h hK ext (by positivity) sm bd, prod i⟩

open Classical in
/-- The reciprocal precision used as the comparison scale at the boundary of a chart. -/
def rho (k : ℕ) := 1 / (precision k : ℝ)
open Classical in
theorem prec_one (k : ℕ) : 1 ≤ (precision k : ℝ) := by
  unfold precision
  push_cast
  exact one_le_pow₀ (by norm_num)
open Classical in
theorem rho_pos (k : ℕ) : 0 < rho k := by unfold rho; have := prec_one k; positivity
open Classical in
theorem rho_le (k : ℕ) : rho k ≤ 1 := one_div_le_one_div_of_le (by norm_num) (prec_one k) |>.trans
  (by norm_num)

open Classical in
theorem stretch_cost (hp : 2 ≤ p) (k : ℕ) :
    10 * (stretch (p : ℝ) * scale (p : ℝ)) * (tests k p : ℝ)⁻¹ ≤ rho k := by
  have pp : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have d : densityScale (p : ℝ) (1 / 1000) ≤ p ^ 304 := by
    apply (densityScale_le _).trans
    unfold testLength H cutoffD spread unitCost
    rw [branch_real, param_of_nat hp]
    have c : 2 ^ 171 ≤ p ^ 189 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 171 ≤ 189)).trans
        (Nat.pow_le_pow_left hp _)
    calc
      _ = 2 ^ 171 * p ^ 115 := by ring
      _ ≤ p ^ 189 * p ^ 115 := Nat.mul_le_mul_right _ c
      _ = _ := by ring
  have e : 10 * stretch (p : ℝ) * scale (p : ℝ) / (1 / 1000) ≤ (p : ℝ) ^ 304 := by
    rw [← Nat.cast_pow]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans d))
  have a : stretch (p : ℝ) * scale (p : ℝ) ≤ (p : ℝ) ^ 304 := by
    linarith only [e, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) 304]
  have q := prec_one k
  rw [← div_eq_mul_inv, rho, div_le_div_iff₀ (by unfold tests precision; positivity) (by linarith)]
  unfold tests
  push_cast
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num))
    (by positivity)).trans
  rw [← mul_assoc, one_mul]
  gcongr
  norm_num

open Classical in
theorem tiny_model (hp : 2 ≤ p) (h : (Global.total G).Covered (p : ℝ) A)
    (one : (1 : G) ∈ A) {V T : Finset G} (sub : A ⊆ V)
    (small : tolerance p * (V.card - A.card) ≤ A.card)
    (mem : ∀ g ∈ T, ∀ i ≤ p ^ 35 * (p ^ 126 * tests k p), g ^ i ∈ A)
    (right : ∀ g ∈ T, ∀ i ≤ p ^ 35 * (p ^ 126 * tests k p),
      ∀ y ∈ A ^ 24, ∀ a ∈ A, (y⁻¹ * g ^ i * y) * a ∈ V) :
    ∃ R : Regular (Global.total G) A (p : ℝ), (T : Set G) ⊆ R.inner (rho k / 10) := by
  let : Fintype Ω := (finite_window h).fintype
  have hK : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  obtain ⟨M, run⟩ := monitored_model hK h
  let R := M.regular h
  refine ⟨R,?_⟩
  intro g hg
  have hn : 0 < tests k p := by unfold tests precision; positivity
  have mon : Monitored (Global.total G) A (p : ℝ) g
      (extra (p : ℝ) * (testLength (p : ℝ) * tests k p)) := by
    have len : extra (p : ℝ) * (testLength (p : ℝ) * tests k p) ≤ p ^ 35 * (p ^ 126 * tests k p)
        := by
      unfold extra testLength H cutoffD spread unitCost
      rw [branch_real, param_of_nat hp]
      calc
        _ = 2 ^ 69 * p ^ 72 * tests k p := by ring
        _ ≤ p ^ 89 * p ^ 72 * tests k p := by gcongr <;> omega
        _ = _ := by ring
    apply monitored h hK one sub _ (fun i hi => mem g hg i (hi.trans len))
      (fun i hi => right g hg i (hi.trans len))
    rwa [param_of_nat hp]
  have q : R.q g ≤ (tests k p : ℝ)⁻¹ := run hn mon
  have m := mem _ hg 1 (show 0 < _ by positivity)
  rw [pow_one] at m
  have e := stretch_cost hp k
  have a := R.upper (in_total (into_power one (by decide) m))
  have b := a.trans (mul_le_mul_of_nonneg_left q
    (mul_nonneg (stretch_spec _).1.le (scale_pos _).le))
  exact ⟨⟨in_total (into_power one (by decide) m), q.trans (inv_le_one_of_one_le₀
    (by exact_mod_cast hn))⟩, by linarith only [e, b]⟩

open Classical in
theorem ratio_two (c b : ℕ) : 2 ≤ ratio c b :=
  (by decide : 2 ≤ 64 ^ 1).trans (Nat.pow_le_pow_right (by decide)
    (show 1 ≤ 4 * (degree c (b + 1) + 1) by omega))

open Classical in
theorem chart_cover (one : (1 : G) ∈ W) (sym : ∀ x ∈ W, x⁻¹ ∈ W)
    (lo : n ≤ v) (hi : v ≤ 2 * n) (good : (W ^ (64 * n)).card ≤ p * (W ^ n).card) :
    (Global.total G).Covered (p : ℝ) (W ^ (2 * v)) := by
  have sm : ((W ^ v) ^ 5).card ≤ p * (W ^ v).card := by
    rw [← pow_mul]
    exact (card_le_card (pow_subset_pow_right one (by omega))).trans (good.trans
      (Nat.mul_le_mul_left _ (card_le_card (pow_subset_pow_right one lo))))
  obtain ⟨B, hB, cb, cc⟩ := Balls.centers (K := p) (one_mem_pow one)
    (Balls.symmetric sym v) (by exact_mod_cast sm)
  rw [Nat.floor_natCast] at cb
  rw [← pow_mul] at hB
  rw [← pow_mul, ← pow_mul] at cc
  refine ⟨⟨one_mem_pow one, Balls.symmetric sym _⟩, fun w _ => ⟨_, Global.product w⟩,
    .inl ⟨branch_real (p : ℝ), B,?_, Nat.cast_le.mpr cb,?_⟩⟩
  · rw [Global.power, ← pow_mul]
    exact hB.trans (pow_subset_pow_right one (by omega))
  rw [show v * 4 = 2 * v + 2 * v by omega, pow_add, show v * 2 = 2 * v by omega] at cc
  intro x hx
  exact Finset.mem_mul.mp (cc (Finset.mem_mul.mpr hx))

open Classical in
theorem control_model {c r : ℕ} (hp : 2 ≤ p) (one : (1 : G) ∈ W)
    (h : (Global.total G).Covered (p : ℝ) (W ^ (2 * v)))
    (ctrl : ∀ g ∈ A, ∀ y ∈ W ^ r, y⁻¹ * g * y ∈ W ^ (c + 1))
    (reach : 2 * v * 24 ≤ r) (len : width k p c ≤ 2 * v)
    (smooth : tolerance p * ((W ^ (2 * v + width k p c)).card - (W ^ (2 * v)).card) ≤ (W ^ (2 *
        v)).card) :
    ∃ R : Regular (Global.total G) (W ^ (2 * v)) (p : ℝ), (A : Set G) ⊆ R.inner (rho k / 10) := by
  have short (g : G) (hg : g ∈ A) (i : ℕ) (le : i ≤ p ^ 35 * (p ^ 126 * tests k p))
      (y : G) (hy : y ∈ (W ^ (2 * v)) ^ 24) :
      y⁻¹ * g ^ i * y ∈ W ^ (width k p c) := by
    rw [← pow_mul] at hy
    have m := ctrl g hg y (LogRank.pad (n := 2 * v * 24) one hy reach)
    rw [show y⁻¹ * g ^ i * y = (y⁻¹ * g * y) ^ i by
      simpa using (conj_pow (a := y⁻¹) (b := g) (i := i)).symm]
    have b := Finset.pow_mem_pow (n := i) m
    rw [← pow_mul] at b
    exact LogRank.pad one b ((mul_comm _ _).le.trans (Nat.mul_le_mul_right _ le))
  apply tiny_model hp h (one_mem_pow one) (pow_subset_pow_right one
    (Nat.le_add_right _ (width k p c))) smooth
  · intro g hg i le
    have q := short _ hg i le 1 (one_mem_pow (one_mem_pow one))
    simp only [inv_one, one_mul, mul_one] at q
    exact LogRank.pad one q len
  intro g hg i le y hy a ha
  rw [add_comm (2 * v)]
  exact mul_pow (short g hg i le y hy) ha

open Classical in
theorem build_window {c : ℕ} (pdef : p = ratio c (covers c k c))
    {U : Subgroup G} {Z : ℕ → Subgroup G} (S : Series U Z c)
    (base : Region U (Z 0) A (k ^ 7)) :
    let T := upper (start k p c)
    ∃ B : Finset G, (Global.total G).Covered (p : ℝ) B ∧ A ⊆ B ∧
      B ⊆ A ^ (cost c c (1000 * T) * (4 * T)) ∧
      ∃ R : Regular (Global.total G) B (p : ℝ), (A : Set G) ⊆ R.inner (rho k / 10) := by
  let T := upper (start k p c)
  dsimp only
  have hp : 2 ≤ p := (ratio_two _ _).trans pdef.ge
  obtain ⟨W, H, inc, sub, ctrl⟩ := S.control base (1000 * T)
  obtain ⟨t, lo, hi, good⟩ := H.good S (start k p c)
  rw [← pdef] at good
  obtain ⟨v, tv, vt, smooth⟩ := smooth_scale H.one lo good
  have len : width k p c + 1 ≤ t := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans lo
  have vp : 1 ≤ v := by omega
  have h := chart_cover H.one H.sym tv vt good
  have upper_v : 2 * v ≤ 4 * T := by change t ≤ T at hi; omega
  refine ⟨W ^ (2 * v), h, inc.trans (into_power H.one (by omega)),?_,?_⟩
  · rw [pow_mul A]
    exact (pow_subset_pow_left (n := 2 * v) sub).trans
      (pow_subset_pow_right (one_mem_pow base.one) upper_v)
  exact control_model hp H.one h ctrl (by clear * - upper_v; omega) (by omega) smooth

end BGT.LogRank
