/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialCoreConsistency
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

/-! # Lattice shells and radial summation bounds -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein
open scoped BigOperators
noncomputable section

/-- Maximum coordinate magnitude of a lattice point. -/
def cubicIndex (i : CubicSite) : ℕ := Finset.univ.sup (fun j : Fin 3 => (i j).natAbs)

/-- Finite set of sites within a prescribed maximum-coordinate radius. -/
def cubicBox (n : ℕ) : Finset CubicSite :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) (n : ℤ))

theorem mem_cubic_box {n : ℕ} {i : CubicSite} : i ∈ cubicBox n ↔ cubicIndex i ≤ n := by
  simp only [cubicBox, Fintype.mem_piFinset, Finset.mem_Icc, cubicIndex, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  constructor <;> intro h j <;> have hj := h j <;> omega

theorem cubic_index_le_radius (i : CubicSite) : (cubicIndex i : ℝ) ≤ latticeRadius i := by
  have each (j : Fin 3) : ((i j).natAbs : ℝ) ≤ latticeRadius i := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact lattice_coordinate_le_radius i j
  unfold cubicIndex
  obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin 3 => (i j).natAbs)
  rw [h]
  exact each j

theorem cubic_box_card (n : ℕ) : (cubicBox n).card = (2 * n + 1) ^ 3 := by
  have intCard : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  simp [cubicBox, Fintype.card_piFinset, intCard]

/-- Sites having a fixed positive maximum-coordinate radius, including the origin shell. -/
def cubicShell : ℕ → Finset CubicSite
  | 0 => cubicBox 0
  | n + 1 => cubicBox (n + 1) \ cubicBox n

theorem mem_cubic_shell {i : CubicSite} (n : ℕ) : i ∈ cubicShell n ↔ cubicIndex i = n := by
  cases n with
  | zero => simp [cubicShell, mem_cubic_box]
  | succ n => simp only [cubicShell, Finset.mem_sdiff, mem_cubic_box]; omega

/-- A cubic shell contains at most a quadratic number of sites. -/
theorem cubic_shell_card_le (n : ℕ) : (cubicShell n).card ≤ 26 * (n + 1) ^ 2 := by
  cases n with
  | zero => norm_num [cubicShell, cubic_box_card]
  | succ n =>
    have sub : cubicBox n ⊆ cubicBox (n + 1) := fun _ hi =>
      mem_cubic_box.2 ((mem_cubic_box.1 hi).trans (Nat.le_succ _))
    simp only [cubicShell, Finset.card_sdiff_of_subset sub, cubic_box_card]
    rw [show (2 * (n + 1) + 1) ^ 3 = (2 * n + 1) ^ 3 + (24 * (n + 1) ^ 2 + 2) by ring,
      Nat.add_sub_cancel_left]
    have one : 1 ≤ (n + 1) ^ 2 := by
      simpa using pow_le_pow_left' (show 1 ≤ n + 1 by omega) 2
    calc
      _ ≤ 26 * (n + 1) ^ 2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_left' (Nat.le_succ _) 2)

/-- Domination by a summable cubic-shell majorant controls all finite
subsets and hence the entire infinite-lattice sum. -/
theorem sum_by_cubic_shells (f : CubicSite → ℝ) (majorant : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hm : ∀ n, 0 ≤ majorant n)
    (bound : ∀ i, f i ≤ majorant (cubicIndex i))
    (summable : Summable (fun n => (26 : ℝ) * (n + 1) ^ 2 * majorant n)) :
    Summable f ∧ ∑' i, f i ≤ ∑' n, (26 : ℝ) * (n + 1) ^ 2 * majorant n := by
  have finite (sites : Finset CubicSite) :
      ∑ i ∈ sites, f i ≤ ∑' n, (26 : ℝ) * (n + 1) ^ 2 * majorant n := by
    let shells := sites.image cubicIndex
    have group := Finset.sum_fiberwise_of_maps_to
      (s := sites) (t := shells) (g := cubicIndex)
      (fun i hi => Finset.mem_image_of_mem cubicIndex hi) f
    rw [← group]
    refine (Finset.sum_le_sum (fun n _ => ?_)).trans
      (summable.sum_le_tsum shells fun n _ => by positivity [hm n])
    let fiber := sites.filter (fun i => cubicIndex i = n)
    have sub : fiber ⊆ cubicShell n := fun i hi =>
      (mem_cubic_shell n).2 (Finset.mem_filter.1 hi).2
    have card : (fiber.card : ℝ) ≤ (26 : ℝ) * (n + 1) ^ 2 := by
      exact_mod_cast (Finset.card_le_card sub).trans (cubic_shell_card_le n)
    have each (i : CubicSite) (hi : i ∈ fiber) : f i ≤ majorant n := by
      simpa only [(Finset.mem_filter.1 hi).2] using bound i
    calc
      ∑ i ∈ fiber, f i ≤ ∑ _i ∈ fiber, majorant n := Finset.sum_le_sum each
      _ = (fiber.card : ℝ) * majorant n := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right card (hm n)
  have sf := summable_of_sum_le hf finite
  exact ⟨sf, sf.tsum_le_of_sum_le finite⟩

/-- Exponential majorant used for lattice shell sums. -/
def radialDecay (a : ℝ) (i : CubicSite) : ℝ := Real.exp (-a * latticeRadius i)

private theorem geometric_decay_bound (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * n)) ∧
      ∑' n : ℕ, Real.exp (-a * n) ≤ 1 + 1 / a := by
  let q := Real.exp (-a)
  have qpos : 0 < q := Real.exp_pos _
  have qlt : q < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos ha)
  have geom := hasSum_geometric_of_lt_one qpos.le qlt
  have h : HasSum (fun n : ℕ => Real.exp (-a * n)) (1 - q)⁻¹ := by
    convert geom using 1
    funext n
    rw [mul_comm, Real.exp_natCast_mul]
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  have mulq : (1 + a) * q ≤ 1 := by
    dsimp [q]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos a)]
    simpa [add_comm] using Real.add_one_le_exp a
  rw [← one_div]
  apply (div_le_iff₀ (sub_pos.2 qlt)).2
  rw [show 1 + 1 / a = (1 + a) / a by field_simp; ring]
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith only [mulq]

/-- The Coulomb weight cancels the quadratic growth of a cubic shell.
The resulting square-sum budget grows at most as the inverse mesh. -/
theorem radial_decay_inverse_square_sum (a : ℝ) (ha : 0 < a) :
    Summable (fun i => radialDecay a i / (1 + latticeRadius i) ^ 2) ∧
      ∑' i, radialDecay a i / (1 + latticeRadius i) ^ 2 ≤ 26 * (1 + 1 / a) := by
  let term (i : CubicSite) := radialDecay a i / (1 + latticeRadius i) ^ 2
  let shell (n : ℕ) := Real.exp (-a * n) / (1 + (n : ℝ)) ^ 2
  have clear (n : ℕ) : (26 : ℝ) * (n + 1) ^ 2 * shell n = 26 * Real.exp (-a * n) := by
    dsimp [shell]
    field_simp
    ring
  obtain ⟨summed, budget⟩ := geometric_decay_bound a ha
  have summable : Summable (fun n : ℕ => (26 : ℝ) * (n + 1) ^ 2 * shell n) :=
    (summed.mul_left 26).congr (fun n => (clear n).symm)
  have bounds (i : CubicSite) : term i ≤ shell (cubicIndex i) := by
    have index := cubic_index_le_radius i
    dsimp [term, shell, radialDecay]
    apply div_le_div₀
    · exact (Real.exp_pos _).le
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left index (neg_nonpos.2 ha.le))
    · positivity
    · gcongr
  have total := sum_by_cubic_shells term shell (fun i => by dsimp [term, radialDecay]; positivity)
    (fun n => by dsimp [shell]; positivity) bounds summable
  refine ⟨total.1, total.2.trans ?_⟩
  simp only [clear, summed.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left budget (by norm_num)

theorem radial_inverse_fourth_summable :
    Summable (fun i : CubicSite => 1 / (1 + latticeRadius i) ^ 4) := by
  let shell (n : ℕ) := 1 / (1 + (n : ℝ)) ^ 4
  have series : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).congr (fun n => ?_)
    rw [abs_of_nonneg (by positivity), Real.rpow_two]
  have scaled : Summable (fun n : ℕ => (26 : ℝ) * (n + 1) ^ 2 * shell n) := by
    refine (series.mul_left 26).congr (fun n => ?_)
    dsimp [shell]
    field_simp
    ring
  apply (sum_by_cubic_shells _ shell (fun i => by positivity)
    (fun n => by dsimp [shell]; positivity) _ scaled).1
  intro i
  have hi := cubic_index_le_radius i
  dsimp [shell]
  gcongr

/-- The unweighted decay budget is cubic in the inverse decay
parameter, uniformly over all lattice sites. -/
theorem radial_decay_sum (a : ℝ) (ha : 0 < a) (small : a ≤ 1) :
    Summable (radialDecay a) ∧ ∑' i, radialDecay a i ≤ (1248 * Real.exp (1 / 2)) / a ^ 3 := by
  let K := 416 * Real.exp (1 / 2) / a ^ 2
  let shell (n : ℕ) := Real.exp (-a * n)
  obtain ⟨series, hseries⟩ := geometric_decay_bound (a / 2) (by positivity)
  have estimates (n : ℕ) : (26 : ℝ) * (n + 1) ^ 2 * shell n ≤ K * Real.exp (-(a / 2) * n) := by
    let t := a * ((n : ℝ) + 1) / 4
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hte := (show t ≤ t + 1 by linarith).trans (Real.add_one_le_exp t)
    have hs := pow_le_pow_left₀ ht hte 2
    rw [← Real.exp_natCast_mul] at hs
    have middle : (n + 1 : ℝ) ^ 2 ≤ (16 / a ^ 2) * Real.exp (a * (n + 1) / 2) := by
      have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 16 / a ^ 2)
      dsimp [t] at h
      convert h using 1
      · field_simp; norm_num
      · rw [show (2 : ℝ)* (a * ((n : ℝ) + 1) / 4) = a * ((n : ℝ) + 1) / 2 by ring]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left middle (by norm_num : (0 : ℝ) ≤ 26)) (Real.exp_pos (-a * n)).le
    refine h.trans ?_
    have combine : Real.exp (a * ((n : ℝ) + 1) / 2) * Real.exp (-a * n) =
        Real.exp (a / 2) * Real.exp (-(a / 2) * n) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = (416 / a ^ 2) * (Real.exp (a / 2) * Real.exp (-(a / 2) * n)) := by rw [← combine]; ring
      _ ≤ (416 / a ^ 2) * (Real.exp (1 / 2) * Real.exp (-(a / 2) * n)) := by
        gcongr
      _ = _ := by dsimp [K]; ring
  have summed := (series.mul_left K).of_nonneg_of_le (fun n => by
    dsimp [shell]
    positivity) estimates
  have result := sum_by_cubic_shells (radialDecay a) shell
    (fun i => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
    (fun i => Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (cubic_index_le_radius i)
      (neg_nonpos.2 ha.le))) summed
  refine ⟨result.1, result.2.trans ?_⟩
  calc
    _ ≤ ∑' n : ℕ, K * Real.exp (-(a / 2) * n) := summed.tsum_le_tsum estimates (series.mul_left K)
    _ ≤ K * (1 + 1 / (a / 2)) := by
      rw [series.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hseries (by dsimp [K]; positivity)
    _ ≤ _ := by
      dsimp [K]
      field_simp
      linarith only [small]

/-- Weighted square majorant for radial finite-difference errors. -/
def kineticSquareEnvelope (s k : ℝ) (i : CubicSite) : ℝ :=
  s / (1 + latticeRadius i) ^ 4 +
    s ^ 3 * (radialDecay (k * s) i / (1 + latticeRadius i) ^ 2) + s ^ 5 * radialDecay (k * s) i

/-- The three square-sum budgets for a radial stencil remainder
vanish at the binding scale, including on the increasing radii. -/
theorem kinetic_square_envelope_sum (s k : ℝ) (hs : 0 < s) (hk : 0 < k) (mesh : k * s ≤ 1) :
    Summable (kineticSquareEnvelope s k) ∧
      (∑' i, kineticSquareEnvelope s k i) ≤ s * (∑' i : CubicSite, 1 / (1 + latticeRadius i) ^ 4)+
        26 * (s ^ 3 + s ^ 2 / k) + (1248 * Real.exp (1 / 2) / k ^ 3) * s ^ 2 := by
  let W (i : CubicSite) := 1 / (1 + latticeRadius i) ^ 4
  let V (i : CubicSite) := radialDecay (k * s) i / (1 + latticeRadius i) ^ 2
  obtain ⟨hV, vbound⟩ := radial_decay_inverse_square_sum (k * s) (mul_pos hk hs)
  obtain ⟨hExp, ebound⟩ := radial_decay_sum (k * s) (mul_pos hk hs) mesh
  have hW : Summable W := radial_inverse_fourth_summable
  have h₁ := hW.mul_left s
  have h₂ := hV.mul_left (s ^ 3)
  have h₃ := hExp.mul_left (s ^ 5)
  have envelope (i : CubicSite) :
      kineticSquareEnvelope s k i = (s * W i + s ^ 3 * V i) + s ^ 5 * radialDecay (k * s) i := by
    simp only [kineticSquareEnvelope, W, V, mul_one_div]
  refine ⟨((h₁.add h₂).add h₃).congr (fun i => (envelope i).symm), ?_⟩
  simp only [envelope]
  rw [(h₁.add h₂).tsum_add h₃, h₁.tsum_add h₂, hW.tsum_mul_left, hV.tsum_mul_left,
    hExp.tsum_mul_left]
  have v := mul_le_mul_of_nonneg_left vbound (pow_nonneg hs.le 3)
  have e := mul_le_mul_of_nonneg_left ebound (pow_nonneg hs.le 5)
  have v' := v.trans_eq (show s ^ 3 * (26 * (1 + 1 / (k * s))) = 26 * (s ^ 3 + s ^ 2 / k) by
    field_simp [hs.ne', hk.ne'])
  have e' := e.trans_eq (show s ^ 5 * (1248 * Real.exp (1 / 2) / (k * s) ^ 3) =
      (1248 * Real.exp (1 / 2) / k ^ 3) * s ^ 2 by field_simp [hs.ne', hk.ne'])
  exact add_le_add (add_le_add le_rfl v') e'

end
end Rydberg.Quiet
