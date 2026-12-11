/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalRay
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellAllGrades
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed Cell Directional Limit -/

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace C181Broader

private theorem fixedCell_rational_ray_close {d : ℕ} (p : Fin d → ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (r : ℕ) (g : LaurentModes d),
    0 < r ∧ dist (fixedCellRaySlope r g) p < δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((1 : ℝ) / δ))
  have rp : 0 < (r : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hr.le)
  have ne : 0 < r := Nat.cast_pos.mp rp
  have u : (1 : ℝ) / (r : ℝ) < δ := (div_lt_iff₀ rp).2
    ((div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hr) |>.trans_eq (mul_comm _ _))
  let g : LaurentModes d := fun i => ⌊(r : ℝ) * p i⌋
  refine ⟨r, g, ne, ?_⟩
  rw [dist_eq_norm]
  apply (pi_norm_lt_iff hδ).2
  intro i
  change ‖((⌊(r : ℝ) * p i⌋:ℤ) : ℝ) / (r : ℝ)-p i‖ < δ
  rw [Real.norm_eq_abs]
  apply lt_of_le_of_lt _ u
  have lo := Int.lt_floor_add_one ((r : ℝ) * p i)
  have hi := Int.floor_le ((r : ℝ) * p i)
  have a : ((⌊(r : ℝ) * p i⌋:ℤ) : ℝ) / (r : ℝ) ≤ p i :=
    (div_le_iff₀ rp).2 (by linarith only [hi])
  have c : p i ≤ (((⌊(r : ℝ) * p i⌋:ℤ) : ℝ) + 1) / (r : ℝ) :=
    (le_div_iff₀ rp).2 (by linarith only [lo])
  rw [add_div] at c
  exact abs_le.mpr ⟨by linarith only [c], by linarith only [a, (div_pos zero_lt_one rp).le]⟩

private def fixedCellDirectionalValue {d : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) (k : ℕ → LaurentModes d) (n : ℕ) : ℝ :=
  fixedCellPrintedT F E n (k n) / (n : ℝ)

-- Use the ordinary default heartbeat budget.
private theorem fixedCell_same_interior_ray_tube {d : ℕ}
    {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hE : IsCompact E) (Ene : E.Nonempty)
    {C : ℝ} (hC : 0 ≤ C)
    (hAll : ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade F n,
      0 < sInf (fixedCellMonicSupValues F E n k) ∧
      -C * (n : ℝ) ≤ fixedCellPrintedT F E n k ∧ fixedCellPrintedT F E n k ≤ 0)
    {p : Fin d → ℝ} (hp : p ∈ interior F) {ε : ℝ} (hu : 0 < ε) :
    ∃ A : ℝ, ∀ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
      Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 p) →
      ∀ᶠ n : ℕ in atTop, dist (fixedCellDirectionalValue F E k n) A < ε / 3 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let η := min (1 / 4 : ℝ) (ε / (16 * (C + 1)))
  let τ := ε / 16
  have τp : 0 < τ := by dsimp only [τ]; positivity
  have ηp : 0 < η := lt_min (by norm_num) (div_pos hu (by positivity))
  have ηb : η ≤ 1 / 4 := min_le_left _ _
  have ηo : 0 < 1-η := by linarith only [ηb]
  have budget : 2 * η * C + 2 * τ < ε / 3 := by
    have h := (le_div_iff₀ (show 0 < (16 : ℝ) * (C + 1) by positivity)).1
      (min_le_right (1 / 4 : ℝ) (ε / (16 * (C + 1))))
    change η * (16 * (C + 1)) ≤ ε at h
    dsimp only [τ]
    nlinarith only [h, ηp, hu]
  let δ := η * ρ / 8
  have δp : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨r, g, rp, dq⟩ := fixedCell_rational_ray_close p δp
  let q := fixedCellRaySlope r g
  change dist q p < δ at dq
  have rR : 0 < (r : ℝ) := Nat.cast_pos.mpr rp
  have qF : q ∈ F := by
    apply interior_subset
    apply hball
    change dist q p < ρ
    have dlt : δ < ρ := by
      dsimp only [δ]
      nlinarith only [mul_le_mul_of_nonneg_right ηb hρ.le, hρ]
    exact dq.trans dlt
  obtain ⟨A, Ab, Aconv⟩ := fixedCell_printed_ray_limit cF hE Ene
    (fun n hn k hk => (hAll n hn k hk).1) hC
    (fun n hn k hk => (hAll n hn k hk).2) rp g qF
  let v (a : ℕ) := fixedCellPrintedT F E (r * a) (a • g) / ((r * a : ℕ) : ℝ)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp Aconv τ τp
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((r : ℝ) / η) ((r : ℝ) * ((m : ℝ) + 1) / (1-η)))
  refine ⟨A, fun k hgrade hk => ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ), hgrade,
    Metric.tendsto_nhds.mp hk δ δp] with n nN np gN xClose
  let x := fixedCellRaySlope n (k n)
  change dist x p < δ at xClose
  have nR : 0 < (n : ℝ) := Nat.cast_pos.mpr np
  have nT : max ((r : ℝ) / η) ((r : ℝ) * ((m : ℝ) + 1) / (1-η)) < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr nN)
  have t1 : (r : ℝ) < (n : ℝ) * η := (div_lt_iff₀ ηp).1 ((le_max_left _ _).trans_lt nT)
  have t2 : (r : ℝ) * ((m : ℝ) + 1) < (n : ℝ) * (1-η) :=
    (div_lt_iff₀ ηo).1 ((le_max_right _ _).trans_lt nT)
  have hsize : (r : ℝ) ≤ (1-η) * (n : ℝ) := by
    nlinarith only [t2, mul_nonneg rR.le (Nat.cast_nonneg m)]
  have xq : dist x q < 2 * δ := by
    have h := dist_triangle x p q
    rw [dist_comm p q] at h
    linarith only [h, xClose, dq]
  let w := η⁻¹ • (x-q)
  have sw : ‖w‖ < ρ / 4 := by
    have y : ‖x-q‖ < η * (ρ / 4) := by
      rw [← dist_eq_norm]
      exact xq.trans_eq (by dsimp only [δ]; ring)
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ηp.le), ← div_eq_inv_mul]
    exact (div_lt_iff₀ ηp).2 (y.trans_eq (mul_comm _ _))
  have qnear : ‖q-p‖ < ρ / 4 := by
    rw [← dist_eq_norm]
    apply dq.trans_le
    dsimp only [δ]
    nlinarith only [mul_le_mul_of_nonneg_right ηb hρ.le, hρ]
  have fplus : q + w ∈ F := by
    apply interior_subset
    apply hball
    change dist (q + w) p < ρ
    rw [dist_eq_norm, show q + w-p=(q-p) + w by abel]
    linarith only [norm_add_le (q-p) w, qnear, sw, hρ]
  have fminus : q-w ∈ F := by
    apply interior_subset
    apply hball
    change dist (q-w) p < ρ
    rw [dist_eq_norm, show q-w-p=(q-p)-w by abel]
    linarith only [norm_sub_le (q-p) w, qnear, sw, hρ]
  obtain ⟨a, b, ap, bp, rl, rl', ru', ru⟩ := fixedCell_printed_ray_rounding rp np ηp hsize
  obtain ⟨ha, hb, dm, dp⟩ := fixedCell_printed_ray_bracketing_grades cF rp np g (k n)
    ηp rl' ru' qF fplus fminus
  obtain ⟨low, up⟩ := fixedCell_printed_ray_bracketing_t cF hE Ene
    (fun n hn k hk => (hAll n hn k hk).1)
    (fun n hn k hk => (hAll n hn k hk).2.2) rp ap bp np g (k n) qF gN ha hb dm dp
  have ma : m ≤ a := by
    have h : (m : ℝ) < a := (lt_of_mul_lt_mul_left (by nlinarith only [t2, rl]) rR.le)
    exact_mod_cast h.le
  have mb : m ≤ b := by
    have h : (r : ℝ) * (m : ℝ) < (r : ℝ) * (b : ℝ) := by
      nlinarith only [t2, ru', mul_nonneg ηp.le nR.le, rR]
    exact_mod_cast (lt_of_mul_lt_mul_left h rR.le).le
  have va : v a ≤ A + τ := by
    have z := hm a ma
    rw [Real.dist_eq, abs_lt] at z
    change v a ≤ A + τ
    linarith only [z.2]
  have vb : A-τ ≤ v b := by
    have z := hm b mb
    rw [Real.dist_eq, abs_lt] at z
    change A-τ ≤ v b
    linarith only [z.1]
  let α := (r : ℝ) * (a : ℝ) / (n : ℝ)
  let β := (r : ℝ) * (b : ℝ) / (n : ℝ)
  have a0 : 0 ≤ α := by dsimp only [α]; positivity
  have a1 : α ≤ 1 := (div_le_iff₀ nR).2 (by nlinarith only [rl', mul_nonneg ηp.le nR.le])
  have aη : 1-2 * η ≤ α := (le_div_iff₀ nR).2 (by nlinarith only [rl, t1])
  have b1 : 1 ≤ β := (le_div_iff₀ nR).2 (by nlinarith only [ru', mul_nonneg ηp.le nR.le])
  have bη : β ≤ 1 + 2 * η := (div_le_iff₀ nR).2 (by nlinarith only [ru, t1])
  have b0 : 0 ≤ β := zero_le_one.trans b1
  have b2 : β ≤ 2 := by linarith only [bη, ηb]
  have cancel (j : ℕ) (jp : 0 < j) :
      (r : ℝ) * (j : ℝ) / (n : ℝ) * v j = fixedCellPrintedT F E (r * j) (j • g) / (n : ℝ) := by
    dsimp only [v]
    rw [Nat.cast_mul]
    field_simp [nR.ne', rR.ne', (Nat.cast_pos.mpr jp : (0 : ℝ)<j).ne']
  have loU : β * v b ≤ fixedCellDirectionalValue F E k n := by
    rw [show β * v b = fixedCellPrintedT F E (r * b) (b • g) / (n : ℝ) from cancel b bp]
    exact div_le_div_of_nonneg_right low nR.le
  have hiU : fixedCellDirectionalValue F E k n ≤ α * v a := by
    rw [show α * v a = fixedCellPrintedT F E (r * a) (a • g) / (n : ℝ) from cancel a ap]
    exact div_le_div_of_nonneg_right up nR.le
  have eea : (1-α) * (-A) ≤ 2 * η * C :=
    mul_le_mul (by linarith only [aη]) (neg_le.mpr Ab.1) (neg_nonneg.mpr Ab.2) (by positivity)
  have eeb : (β-1) * (-A) ≤ 2 * η * C :=
    mul_le_mul (by linarith only [bη]) (neg_le.mpr Ab.1) (neg_nonneg.mpr Ab.2) (by positivity)
  have top := hiU.trans (mul_le_mul_of_nonneg_left va a0)
  have bot := (mul_le_mul_of_nonneg_left vb b0).trans loU
  have aTau := mul_le_mul_of_nonneg_right a1 τp.le
  have bTau := mul_le_mul_of_nonneg_right b2 τp.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by nlinarith only [eeb, bot, bTau, budget],
    by nlinarith only [eea, top, aTau, budget, τp]⟩

-- Use the ordinary default heartbeat budget.
/-- A single uniquely determined interior directional value of the actual
printed log norm serves every admissible lattice sequence that approaches
p. The input seed is any one such sequence, not a presumed limit. -/
theorem fixedCell_printed_unique_interior_directional_limit {d : ℕ}
    {F : Set (Fin d → ℝ)} {E : Set (UnitAddTorus (Fin d))}
    (cF : Convex ℝ F) (hE : IsCompact E) (Ene : E.Nonempty)
    {C : ℝ} (hC : 0 ≤ C)
    (hAll : ∀ n > 0, ∀ k ∈ fixedCellLaurentGrade F n,
      0 < sInf (fixedCellMonicSupValues F E n k) ∧
      -C * (n : ℝ) ≤ fixedCellPrintedT F E n k ∧ fixedCellPrintedT F E n k ≤ 0)
    {p : Fin d → ℝ} (hp : p ∈ interior F) (seed : ℕ → LaurentModes d)
    (hseed : ∀ᶠ n : ℕ in atTop, seed n ∈ fixedCellLaurentGrade F n)
    (sconv : Tendsto (fun n => fixedCellRaySlope n (seed n)) atTop (𝓝 p)) :
    ∃! L : ℝ, L ∈ Icc (-C) 0 ∧ ∀ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
      Tendsto (fun n => fixedCellRaySlope n (k n)) atTop (𝓝 p) →
      Tendsto (fun n => fixedCellPrintedT F E n (k n) / (n : ℝ)) atTop (𝓝 L) := by
  let u := fixedCellDirectionalValue F E seed
  have cu : CauchySeq u := by
    apply Metric.cauchySeq_iff.2
    intro ε he
    obtain ⟨A, hA⟩ := fixedCell_same_interior_ray_tube cF hE Ene hC hAll hp he
    obtain ⟨N, hh⟩ := eventually_atTop.mp (hA seed hseed sconv)
    refine ⟨N, fun m hm n hn => ?_⟩
    have t := dist_triangle (u m) A (u n)
    rw [dist_comm A (u n)] at t
    linarith only [t, hh m hm, hh n hn, he]
  obtain ⟨L, conv⟩ := cauchySeq_tendsto_of_complete cu
  have floorCeil : ∀ᶠ n : ℕ in atTop, -C ≤ u n ∧ u n ≤ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hseed] with n hn hkn
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨_, lo, hi⟩ := hAll n hn _ hkn
    exact ⟨(le_div_iff₀ np).2 lo, div_nonpos_of_nonpos_of_nonneg hi np.le⟩
  refine ⟨L, ⟨⟨ge_of_tendsto conv (floorCeil.mono fun _ h => h.1),
    le_of_tendsto conv (floorCeil.mono fun _ h => h.2)⟩, ?_⟩, ?_⟩
  · intro k hK hc
    apply Metric.tendsto_nhds.2
    intro ε he
    obtain ⟨A, hA⟩ := fixedCell_same_interior_ray_tube cF hE Ene hC hAll hp he
    have la : dist L A ≤ ε / 3 := le_of_tendsto (conv.dist tendsto_const_nhds)
      ((hA seed hseed sconv).mono fun _ h => h.le)
    filter_upwards [hA k hK hc] with n hn
    change dist (fixedCellDirectionalValue F E k n) L < ε
    have t := dist_triangle (fixedCellDirectionalValue F E k n) A L
    rw [dist_comm A L] at t
    linarith only [t, hn, la, he]
  · intro L' h
    exact tendsto_nhds_unique (h.2 seed hseed sconv) conv

end C181Broader
