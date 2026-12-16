/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Costs
public import LeanPool.EffectiveBGT.Gauge
public import LeanPool.EffectiveBGT.Plateau
public import LeanPool.EffectiveBGT.Runs

/-! # Second in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget} [Fintype (Window L A)]
variable {g : G} {σ : Equiv.Perm (Window L A)}
variable (h : L.Covered K A)

open Classical in
/-- The spectral projection of the weighted kernel above threshold `t`. -/
def second (t : ℝ) := projection (hermitian h (broad L A K)) t

variable (hK : 1 ≤ K.base) {t : ℝ} (lo : ((cutoffD K : ℝ))⁻¹ ≤ t) (hi : t ≤ 2 * ((cutoffD K : ℝ))⁻¹)
include h hK

open Classical in
theorem broad_change (hg : g ∈ shifts L A K) (ext : Extends g σ)
    {j : ℕ} (pos : 0 < j) (run : Run L (shifts L A K) g j) :
    normSq (delta σ (broad L A K)) ≤ ((spread K : ℝ) ^ 2 * ((j : ℝ)⁻¹) ^ 2) * A.card :=
  (norm_control h hK (i := 23) (by decide) (broad_size K) σ (delta_patch (broad_support h hK))
      (broad_lipschitz h hK hg ext pos run)).trans_eq (by ring)

include lo

open Classical in
theorem second_support (x : Window L A → ℝ) : Supported 36 (second h t *ᵥ x) :=
  projection_support h (fun i z => pad h (broad_support h hK i z) (by decide) (by decide))
      (lt_of_lt_of_le
    (inv_pos.mpr (Nat.cast_pos.mpr (cutoffD_pos K))) lo) x

open Classical in
include hi in
theorem second_detect (hg : g ∈ L.power A 12)
    (b : gauge (second h t) g ≤ 200 * scale K) : g ∈ shifts L A K := by
  let u := broad L A K
  have hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i => plateau_mem i.val
  have ht := le_trans (by positivity : 0 ≤ ((cutoffD K : ℝ))⁻¹) lo
  obtain ⟨τ, ext⟩ := extend_shift h hg
  have op := (lower_displacement (hermitian h u) ht (sq_nonneg _)
    (weighted_contract h hu) (gauge_op ext b)).mono
    (test_cost K ht hi)
  have flat : ∀ i : Window L A, i.val ∈ L.power A 20 → u i = 1 := broad_one h
  have sm := detect hK h u (fun i a => flat i (pad h a (by decide) (by decide))) ext
    (test_small K) op
  exact plateau h sm ext u flat (fun x _ => op_delta.mp op x)

open Classical in
omit h hK lo in
theorem delta_iteration {ι : Type} (π : Equiv.Perm ι) (x : ι → ℝ)
    {c : ℝ} (bd : ∀ i, |delta π x i| ≤ c) (n : ℕ) (i : ι) :
    |delta (π ^ n) x i| ≤ n * c := by
  induction n generalizing i with
  | zero => simp [delta, pull_end]
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    have e : delta (π * π ^ n) x i = delta π x i + delta (π ^ n) x (π.symm i) := by
      change x i - x ((π ^ n).symm (π.symm i)) = x i - x (π.symm i) + (x (π.symm i) - _)
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (bd i) (ih _))

open Classical in
theorem dense_step {j : ℕ} (hj : 0 < j) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Monitored L A K g (extra K * j))
    (i : ℕ) (hi : 1 ≤ i) (le : i ≤ j) :
    OpSq ((1 - shift (σ ^ i)) * second h t) (1 / 8) := by
  let u := broad L A K
  have hp := extra_pos K
  have cp := cutoffD_pos K
  have il : i ≤ extra K * j := le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨z, p, τ, et, probe⟩ := r.2 i il
  obtain ⟨v, hv, pv⟩ := r.1 i hi il
  rw [p.unique L pv] at et
  have eq (b : Window L A → ℝ) (sb : Supported 36 b) : delta (σ ^ i) b = delta τ b := by
    apply delta_congr
    intro x nz
    have rs : Run L (L.power A 4) g i := by
      intro a ha la
      obtain ⟨w, hw, q⟩ := r.1 a ha (la.trans il)
      exact ⟨w, hw.1, q⟩
    exact Subtype.ext (L.unique (power_action h hg.1 ext pv rs _ (sb x nz))
      (et _ (pad h (sb x nz) (by decide) (by decide))))
  have su : Supported 24 u := broad_support h hK
  have du : normSq (delta τ u) ≤ (spread K : ℝ) ^ 2 * (((extra K : ℝ))⁻¹) ^ 2 * A.card := by
    rw [mul_right_comm, ← eq u (fun x nz => pad h (su x nz) (by decide) (by decide))]
    apply norm_control h hK (i := 23) (by decide) (broad_size K) _ (delta_patch su)
    intro x
    have q := broad_lipschitz h hK hg ext (show 0 < extra K * j by positivity) r.1
    apply (delta_iteration σ u q i x).trans
    rw [Nat.cast_mul, mul_inv, ← mul_assoc, mul_right_comm]
    have a : (i : ℝ) * (j : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast le
    exact mul_le_of_le_one_left (by positivity) a
  have op := weighted_delta h su (fun x => plateau_mem x.val) (sq_nonneg _) (by positivity) du probe
  have lift := (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (dense_cost K)
  rw [op_delta]
  intro x
  rw [eq _ (second_support h hK lo x)]
  exact op_delta.mp lift x

open Classical in
theorem second_sharp_aux {j : ℕ} (hj : 0 < j)
    (ext : Extends g σ)
    (steps : ∀ i ≤ j, OpSq ((1 - shift (σ ^ i)) * second h t) (1 / 8))
    (leak : OpSq ((1 - second h t) * shift σ * second h t)
      ((4 * (H K : ℝ) * ((cutoffD K : ℝ)) ^ 3) ^ 2 * ((spread K : ℝ) ^ 2 * ((j : ℝ)⁻¹) ^ 2))) :
    gauge (second h t) g ≤ ((testLength K : ℝ) / j) * scale K := by
  let P := second h t
  have supp := second_support h hK lo
  have hp := scale_pos K
  apply gauge_of_op h supp ext (by positivity)
  rw [op_delta]
  intro x
  have av := compression_average P (projection_laws _ _).1 σ j le_rfl steps leak x
  apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) ^ 2 by positivity)
  rw [← mul_assoc ((j : ℝ) ^ 2)]
  refine av.trans (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg x))
  exact sharp_cost K (Nat.cast_pos.mpr hj)

end BGT.Local.Paths

namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- The spectral projection and quantitative path tests produced by the second model. -/
structure Model (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget)
    extends Tests L A K where
  /-- The spectral projection supporting the second model. -/
  P : Matrix (Window L A) (Window L A) ℝ
  support : ∀ x, Supported 36 (P *ᵥ x)
  contract : OpSq P (1 ^ 2)
  formula : ∀ g, gauge P g = q g * scale K

open Classical in
/-- The second projection gives one normalized length at all scales.
Neither an abstract trace nor a power-increment hypothesis is required. -/
theorem model_exists_monitored (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    ∃ M : Model L A K, ∀ {g j}, 0 < j → Monitored L A K g (extra K * j) →
      M.q g ≤ (testLength K : ℝ) / j := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let u := broad L A K
  obtain ⟨t, lo, hi, _, _, leak⟩ := operator_leakage hK h u
    (fun i => plateau_mem i.val) (broad_support h hK) (cutoffD K) (cutoffD_pos K)
  let P := second h t
  let q := fun g => gauge P g / scale K
  have hp := scale_pos K
  have supp := second_support h hK lo
  have enter (x : G) (hx : x ∈ L.power A 12) (b : q x ≤ 200) : x ∈ shifts L A K :=
    second_detect h hK lo hi hx ((div_le_iff₀ hp).mp b)
  have apply_run (g : G) (j : ℕ) (hj : 0 < j) (hg : g ∈ shifts L A K)
      (run : Run L (shifts L A K) g j)
      (steps : ∀ σ : Equiv.Perm (Window L A), Extends g σ →
        ∀ i ≤ j, OpSq ((1 - shift (σ ^ i)) * P) (1 / 8)) : q g ≤ (testLength K : ℝ) / j := by
    obtain ⟨σ, ext, bd⟩ := leak g (pad h hg.1 (by decide) (by decide))
    apply (div_le_iff₀ hp).mpr
    apply second_sharp_aux h hK lo hj ext (steps σ ext)
    · have e : (∑ i, (u i - u (σ i)) ^ 2) = normSq (delta σ u) := by
        unfold normSq
        rw [← Equiv.sum_comp σ (fun i => delta σ u i ^ 2)]
        exact sum_congr rfl fun i _ => by simp [delta, sub_sq_comm]
      rw [e] at bd
      have hn := card_pos h
      refine bd.mono (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have c := broad_change h hK hg ext hj run
      exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ (A.card : ℝ)⁻¹)).trans_eq
        (by field_simp)
  have zero_displacement (σ : Equiv.Perm (Window L A)) (x : Window L A → ℝ) :
      normSq (delta (σ ^ (0 : ℕ)) (P *ᵥ x)) = 0 := by
    unfold normSq
    apply Finset.sum_eq_zero
    intro i _
    change ((P *ᵥ x) i - (P *ᵥ x) i) ^ 2 = 0
    rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
  have monitor {g : G} {j : ℕ} (hj : 0 < j) (mon : Monitored L A K g (extra K * j)) :
      q g ≤ (testLength K : ℝ) / j := by
    have pk := extra_pos K
    have jl : j ≤ extra K * j := Nat.le_mul_of_pos_left _ (by positivity)
    have run : Run L (shifts L A K) g j := fun i pi li => mon.1 i pi (li.trans jl)
    obtain ⟨z, hz, p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    apply apply_run g j hj hg run
    intro σ ext i li
    by_cases e : i = 0
    · subst i
      rw [op_delta]
      intro x
      rw [zero_displacement σ x]
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sq_nonneg (x i))
    exact dense_step h hK lo hj hg ext mon i (by omega) li
  refine ⟨⟨⟨q, fun g => div_nonneg (gauge_nonneg P g) hp.le,?_,?_,?_,?_,?_,?_⟩,
    P, supp, projection_contract _ _, fun _ => (div_mul_cancel₀ _ hp.ne').symm⟩, fun {_ _} hj mon
        => monitor hj mon⟩
  · unfold q
    rw [gauge_zero h supp, zero_div]
  · intro g hg
    unfold q
    rw [gauge_inv h supp hg]
  · intro x y z hx hy m
    unfold q
    rw [← add_div]
    exact div_le_div_of_nonneg_right (gauge_add h supp hx hy m) hp.le
  · exact fun hg b => (enter _ hg b).1
  · intro g j hj r
    have run : Run L (shifts L A K) g j := by
      intro i pi li
      obtain ⟨z, ⟨hz, b⟩, p⟩ := r i pi li
      exact ⟨z, enter z (pad h hz (by decide) (by decide)) (b.trans (by norm_num)), p⟩
    obtain ⟨z, hz, p⟩ := run 1 le_rfl hj
    have hg : g ∈ shifts L A K := p.single L ▸ hz
    apply apply_run g j hj hg run
    intro σ ext i le
    rw [op_delta]
    intro x
    by_cases e : i = 0
    · subst i
      rw [zero_displacement σ x]
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sq_nonneg (x i))
    have pos : 1 ≤ i := by omega
    obtain ⟨z, hz, prod⟩ := run i pos le
    obtain ⟨τ, et⟩ := extend_shift h (pad h hz.1 (n := 12) (by decide) (by decide))
    have rs : Run L (L.power A 4) g i := by
      intro k hk lk
      obtain ⟨a, ha, pa⟩ := run k hk (lk.trans le)
      exact ⟨a, ha.1, pa⟩
    have eq : delta (σ ^ i) (P *ᵥ x) = delta τ (P *ᵥ x) := by
      apply delta_congr
      intro y nz
      have hy := supp x y nz
      exact Subtype.ext (L.unique (power_action h hg.1 ext prod rs y hy)
        (et y (pad h hy (by decide) (by decide))))
    rw [eq]
    obtain ⟨v, ⟨_, b⟩, pv⟩ := r i pos le
    have bv := (div_le_iff₀ hp).mp b
    rw [← prod.unique L pv] at bv
    exact op_delta.mp ((gauge_op et bv).mono (run_small K)) x
  · intro n hn
    let j := testLength K * n
    have hj : 0 < j := Nat.mul_pos (testLength_pos K) hn
    obtain ⟨F, sub, size, r⟩ := cell_runs h hK (resolution_spec K n).1 (resolution_cost K n)
    refine ⟨F, sub, size,?_⟩
    intro s hs b hb g m
    have mon : Monitored L A K g (extra K * j) := r s hs b hb _ m
    refine (monitor hj mon).trans_eq ?_
    have := testLength_pos K
    unfold j
    rw [Nat.cast_mul]
    field_simp

open Classical in
theorem monitored_model (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    ∃ M : Model L A K, ∀ {g : G} {n : ℕ}, 0 < n →
      Monitored L A K g (extra K * (testLength K * n)) → M.q g ≤ (n : ℝ)⁻¹ := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M, hm⟩ := model_exists_monitored hK h
  refine ⟨M, fun {g n} hn mon => ?_⟩
  have hj : 0 < testLength K * n := Nat.mul_pos (testLength_pos K) hn
  refine (hm hj mon).trans_eq ?_
  have := testLength_pos K
  rw [Nat.cast_mul]
  field_simp

open Classical in
theorem model_exists (hK : 1 ≤ K.base) (h : L.Covered K A) :
    let : Fintype (Window L A) := (finite_window h).fintype
    Nonempty (Model L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M, _⟩ := model_exists_monitored hK h
  exact ⟨M⟩

open Classical in
theorem tests_exist (hK : 1 ≤ K.base) (h : L.Covered K A) :
    Nonempty (Tests L A K) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  obtain ⟨M⟩ := model_exists hK h
  exact ⟨M.toTests⟩

end BGT.Local.Paths
