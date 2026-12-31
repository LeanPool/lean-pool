/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumZeroDecayFiniteNets
import Mathlib.Tactic

/-! # Continuum zero decay interpolation -/

@[expose] public section

namespace PathLaws.DL

local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}

/-- Scalar auxiliary estimate for the interpolation callsite in DOV
`P:zero-decay`, Proposition 10.6, lines 2850–2854. The paper's cited passage
does not print this standalone estimate; Lean supplies the exponential
damping detail used by the callsite. -/
theorem zeroDecay_exp_rpow_bound (w : ℝ) (hw : 0 ≤ w) :
    Real.exp (-w) * w ^ ((4 : ℝ) / 3) ≤ 6 := by
  -- Compare the fractional power to a quadratic with base at least one.
  have hp : w ^ ((4 : ℝ) / 3) ≤ (1 + w) ^ 2 := by
    calc
      w ^ ((4 : ℝ) / 3) ≤ (1 + w) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow hw (by linarith) (by norm_num)
      _ ≤ (1 + w) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (1 + w) ^ 2 := Real.rpow_natCast _ _
  have hquad : (1 + w) ^ 2 ≤ 2 * (1 + w ^ 2) := by nlinarith [sq_nonneg (w - 1)]
  -- The quadratic Taylor lower bound controls the exponential inverse.
  have he := Real.quadratic_le_exp_of_nonneg hw
  have hexp : 0 < Real.exp (-w) := Real.exp_pos _
  have hinv : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left he hexp.le
  have hbound : Real.exp (-w) * (1 + w ^ 2 / 2) ≤ 1 := by
    nlinarith [mul_nonneg hexp.le hw]
  calc
    Real.exp (-w) * w ^ ((4 : ℝ) / 3) ≤ Real.exp (-w) * (1 + w) ^ 2 :=
      mul_le_mul_of_nonneg_left hp hexp.le
    _ ≤ Real.exp (-w) * (2 * (1 + w ^ 2)) :=
      mul_le_mul_of_nonneg_left hquad hexp.le
    _ ≤ 6 := by nlinarith

/-- Scalar auxiliary estimate for the interpolation callsite in DOV
`P:zero-decay`, Proposition 10.6, lines 2850–2854. This standalone
mesh-ratio estimate is supplied in Lean as a detail of that application, not
claimed as a printed estimate in the cited passage. -/
theorem zeroDecay_log_ratio_bound (a η : ℝ) (ha : Real.log 2 ≤ a)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    η * (a + Real.log η⁻¹) ^ ((4 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((4 : ℝ) / 3) *
        (1 + 6 / (Real.log 2) ^ ((4 : ℝ) / 3)) * a ^ ((4 : ℝ) / 3) := by
  let w := Real.log η⁻¹
  have ha0 : 0 ≤ a := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans ha
  have hw : 0 ≤ w := Real.log_nonneg ((one_le_inv₀ hη).mpr hη₁)
  have hηeq : Real.exp (-w) = η := by
    dsimp [w]
    rw [← Real.log_inv, inv_inv, Real.exp_log hη]
  have hwbound : η * w ^ ((4 : ℝ) / 3) ≤ 6 := by
    rw [← hηeq]
    exact zeroDecay_exp_rpow_bound w hw
  have hbase : a + w ≤ 2 * max a w := by
    have h₁ := le_max_left a w
    have h₂ := le_max_right a w
    linarith
  have hpower : (a + w) ^ ((4 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((4 : ℝ) / 3) *
        (a ^ ((4 : ℝ) / 3) + w ^ ((4 : ℝ) / 3)) := by
    calc
      (a + w) ^ ((4 : ℝ) / 3) ≤ (2 * max a w) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (add_nonneg ha0 hw) hbase (by norm_num)
      _ = (2 : ℝ) ^ ((4 : ℝ) / 3) * (max a w) ^ ((4 : ℝ) / 3) :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left ha0)
      _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) *
          (a ^ ((4 : ℝ) / 3) + w ^ ((4 : ℝ) / 3)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
        rw [Real.rpow_max ha0 hw (by norm_num)]
        exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hw _))
          (le_add_of_nonneg_left (Real.rpow_nonneg ha0 _))
  have hlpos : 0 < (Real.log 2) ^ ((4 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  have hla : (Real.log 2) ^ ((4 : ℝ) / 3) ≤ a ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.log_pos (by norm_num)).le ha (by norm_num)
  have hscale : 6 ≤ 6 / (Real.log 2) ^ ((4 : ℝ) / 3) * a ^ ((4 : ℝ) / 3) := by
    have := mul_le_mul_of_nonneg_left hla (show 0 ≤ 6 / (Real.log 2) ^ ((4 : ℝ) / 3) by positivity)
    have hid : 6 / (Real.log 2) ^ ((4 : ℝ) / 3) * (Real.log 2) ^ ((4 : ℝ) / 3) = 6 := by
      field_simp
    linarith
  have hpow0 : 0 ≤ a ^ ((4 : ℝ) / 3) := Real.rpow_nonneg ha0 _
  have hsum : η * (a ^ ((4 : ℝ) / 3) + w ^ ((4 : ℝ) / 3)) ≤
      (1 + 6 / (Real.log 2) ^ ((4 : ℝ) / 3)) * a ^ ((4 : ℝ) / 3) := by
    nlinarith [mul_le_mul_of_nonneg_right hη₁ hpow0]
  calc
    η * (a + Real.log η⁻¹) ^ ((4 : ℝ) / 3) ≤
        η * ((2 : ℝ) ^ ((4 : ℝ) / 3) *
          (a ^ ((4 : ℝ) / 3) + w ^ ((4 : ℝ) / 3))) :=
      mul_le_mul_of_nonneg_left hpower hη.le
    _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) *
        ((1 + 6 / (Real.log 2) ^ ((4 : ℝ) / 3)) * a ^ ((4 : ℝ) / 3)) := by
      nlinarith [mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ((4
        : ℝ) / 3))]
    _ = _ := by ring

/-- The mesh bound in `zeroDecayNet_approx` gives the cube-root estimate used
in the final interpolation in DOV `P:zero-decay`, Proposition 10.6. -/
theorem zeroDecay_mesh_root_bound (b d δ : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hmesh : δ ≤ (min d 1 / (4 * b)) ^ 3) :
    δ ^ ((1 : ℝ) / 3) ≤ d / (4 * b) := by
  have hr : 0 ≤ min d 1 / (4 * b) := by positivity
  have hp := Real.rpow_le_rpow hδ hmesh (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  have hroot : ((min d 1 / (4 * b)) ^ 3) ^ ((1 : ℝ) / 3) =
      min d 1 / (4 * b) := by
    convert Real.pow_rpow_inv_natCast (n := 3) hr (by decide) using 1
    norm_num
  rw [hroot] at hp
  exact hp.trans (div_le_div_of_nonneg_right (min_le_left d 1) (by positivity))

/-- The duration comparison in `zeroDecayNet_approx` bounds the net logarithm
in the final interpolation in DOV `P:zero-decay`, Proposition 10.6. -/
theorem zeroDecay_net_log_bound (b d e : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hd_box : d ≤ 2 * b) (he_low : d / 2 ≤ e) :
    Real.log 2 ≤ Real.log (4 * b / d) ∧
      Real.log (4 * b / e) ≤ 2 * Real.log (4 * b / d) := by
  have hb0 : 0 < b := by linarith
  have he : 0 < e := by linarith
  have hx : 0 < 4 * b / d := by positivity
  have hx2 : 2 ≤ 4 * b / d := by
    apply (le_div_iff₀ hd).2
    linarith
  have ha : Real.log 2 ≤ Real.log (4 * b / d) :=
    Real.log_le_log (by norm_num) hx2
  have hratio : 4 * b / e ≤ 2 * (4 * b / d) := by
    apply (div_le_iff₀ he).2
    have h' : d ≤ 2 * e := by linarith
    have h := mul_le_mul_of_nonneg_left h' (show 0 ≤ 4 * b / d by positivity)
    have hid : (4 * b / d) * d = 4 * b := by field_simp
    nlinarith
  have hlog := Real.log_le_log (show 0 < 4 * b / e by positivity) hratio
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at hlog
  exact ⟨ha, by linarith⟩

private theorem zeroDecay_net_weight_bound (b d e : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hd_box : d ≤ 2 * b) (he_low : d / 2 ≤ e) (he_high : e ≤ d) :
    e ^ ((1 : ℝ) / 3) * (Real.log (4 * b / e)) ^ ((2 : ℝ) / 3) ≤
      ((2 : ℝ) ^ ((2 : ℝ) / 3) / (Real.log 2) ^ ((2 : ℝ) / 3)) *
        (d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3)) := by
  let a := Real.log (4 * b / d)
  have he : 0 < e := (half_pos hd).trans_le he_low
  -- The inward duration controls the cube root and the logarithm.
  obtain ⟨ha, hlog⟩ := zeroDecay_net_log_bound b d e hb hd hd_box he_low
  have hroot : e ^ ((1 : ℝ) / 3) ≤ d ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow he.le he_high (by norm_num)
  have he_log : 0 < Real.log (4 * b / e) :=
    Real.log_pos ((lt_div_iff₀ he).2 (by linarith only [hb, hd_box, he_high]))
  have ha_pos : 0 < a := (Real.log_pos (by norm_num)).trans_le ha
  have hlog_power : (Real.log (4 * b / e)) ^ ((2 : ℝ) / 3) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) := by
    calc
      (Real.log (4 * b / e)) ^ ((2 : ℝ) / 3) ≤ (2 * a) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow he_log.le hlog (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) ha_pos.le
  -- Use the uniform lower bound on the box logarithm to raise its power.
  have hl : 0 < (Real.log 2) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _
  have hla : (Real.log 2) ^ ((2 : ℝ) / 3) ≤ a ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (Real.log_pos (by norm_num)).le ha (by norm_num)
  have hraise : a ^ ((2 : ℝ) / 3) ≤ a ^ ((4 : ℝ) / 3) / (Real.log 2) ^ ((2 : ℝ) / 3) := by
    apply (le_div_iff₀ hl).2
    calc
      a ^ ((2 : ℝ) / 3) * (Real.log 2) ^ ((2 : ℝ) / 3) ≤
          a ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left hla (Real.rpow_nonneg ha_pos.le _)
      _ = a ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_add ha_pos]
        norm_num
  calc
    e ^ ((1 : ℝ) / 3) * (Real.log (4 * b / e)) ^ ((2 : ℝ) / 3) ≤
        d ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * a ^ ((2 : ℝ) / 3)) :=
      mul_le_mul hroot hlog_power (Real.rpow_nonneg he_log.le _) (Real.rpow_nonneg hd.le _)
    _ ≤ d ^ ((1 : ℝ) / 3) *
        ((2 : ℝ) ^ ((2 : ℝ) / 3) * (a ^ ((4 : ℝ) / 3) / (Real.log 2) ^ ((2 : ℝ) / 3))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hraise (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg hd.le _)
    _ = _ := by
      change _ = _ * (d ^ ((1 : ℝ) / 3) * a ^ ((4 : ℝ) / 3))
      ring

private theorem zeroDecay_pair_weight_bound (b d δ : ℝ) (hb : 2 ≤ b) (hd : 0 < d)
    (hd_box : d ≤ 2 * b) (hδ : 0 < δ) (hmesh : δ ≤ (min d 1 / (4 * b)) ^ 3) :
    δ ^ ((1 : ℝ) / 3) * (Real.log δ⁻¹) ^ ((4 : ℝ) / 3) ≤
      ((3 : ℝ) ^ ((4 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) *
        (1 + 6 / (Real.log 2) ^ ((4 : ℝ) / 3))) *
        (d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3)) := by
  let q := δ ^ ((1 : ℝ) / 3)
  let r := d / (4 * b)
  let η := q / r
  let a := Real.log (4 * b / d)
  have hb4 : 0 < 4 * b := by linarith only [hb]
  have hq : 0 < q := Real.rpow_pos_of_pos hδ _
  have hr : 0 < r := div_pos hd hb4
  have hη : 0 < η := div_pos hq hr
  have ha : Real.log 2 ≤ a :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).2 (by linarith only [hd_box]))
  -- Normalize the cube root of the distance by the maximum mesh root.
  have hη_le : η ≤ 1 :=
    (div_le_one hr).2 (zeroDecay_mesh_root_bound b d δ hb hd hδ.le hmesh)
  have hq_eq : q = r * η := by
    change q = r * (q / r)
    rw [mul_comm, div_mul_cancel₀ _ hr.ne']
  have hq_cube : q ^ 3 = δ := by
    calc
      q ^ 3 = δ ^ (((1 : ℝ) / 3) * (3 : ℕ)) :=
        (Real.rpow_mul_natCast hδ.le _ 3).symm
      _ = δ := by rw [show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  -- Decompose the logarithm into the box term and the mesh-ratio term.
  have hq_inv : q⁻¹ = (4 * b / d) * η⁻¹ := by
    calc
      q⁻¹ = (r * η)⁻¹ := congrArg Inv.inv hq_eq
      _ = _ := by rw [mul_inv, show r⁻¹ = 4 * b / d from inv_div _ _]
  have hlog : Real.log δ⁻¹ = 3 * (a + Real.log η⁻¹) := by
    calc
      Real.log δ⁻¹ = Real.log ((q⁻¹) ^ 3) := by rw [inv_pow, hq_cube]
      _ = 3 * Real.log q⁻¹ := by norm_num only [Real.log_pow, Nat.cast_ofNat]
      _ = _ := by
        rw [hq_inv, Real.log_mul (div_pos hb4 hd).ne' (inv_ne_zero hη.ne')]
  have hlog_base : 0 ≤ a + Real.log η⁻¹ :=
    add_nonneg ((Real.log_pos (by norm_num)).le.trans ha)
      (Real.log_nonneg ((one_le_inv₀ hη).2 hη_le))
  -- Bound the duration scale left after factoring out the mesh ratio.
  have hd_power : d ^ ((2 : ℝ) / 3) ≤ 4 * b := by
    calc
      d ^ ((2 : ℝ) / 3) ≤ (2 * b) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hd.le hd_box (by norm_num)
      _ ≤ (2 * b) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hb]) (by norm_num)
      _ = 2 * b := Real.rpow_one _
      _ ≤ 4 * b := by linarith only [hb]
  have hr_le : r ≤ d ^ ((1 : ℝ) / 3) := by
    apply (div_le_iff₀ hb4).2
    calc
      d = d ^ ((1 : ℝ) / 3) * d ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_add hd, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd_power (Real.rpow_nonneg hd.le _)
  -- Exponential damping absorbs the extra logarithm uniformly in the ratio.
  have hratio := zeroDecay_log_ratio_bound a η ha hη hη_le
  calc
    δ ^ ((1 : ℝ) / 3) * (Real.log δ⁻¹) ^ ((4 : ℝ) / 3) =
        r * ((3 : ℝ) ^ ((4 : ℝ) / 3) * (η * (a + Real.log η⁻¹) ^ ((4 : ℝ) / 3))) := by
      change q * (Real.log δ⁻¹) ^ ((4 : ℝ) / 3) = _
      rw [hq_eq, hlog, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hlog_base]
      ring
    _ ≤ d ^ ((1 : ℝ) / 3) * ((3 : ℝ) ^ ((4 : ℝ) / 3) *
        ((2 : ℝ) ^ ((4 : ℝ) / 3) *
          (1 + 6 / (Real.log 2) ^ ((4 : ℝ) / 3)) * a ^ ((4 : ℝ) / 3))) :=
      mul_le_mul hr_le (mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg (by norm_num) _))
        (by positivity) (Real.rpow_nonneg hd.le _)
    _ = _ := by
      change _ = _ * (d ^ ((1 : ℝ) / 3) * a ^ ((4 : ℝ) / 3))
      ring

/-- The final deterministic step of DOV `P:zero-decay`, Proposition 10.6,
lines 2850–2854. At the inward approximant, `E:L-bd-Z` is the net-point input
controlling the field value, while `E:L-bd` is the nearby-pair input controlling
the increment. The duration comparison, mesh-ratio decomposition, and
exponential damping are Lean's supplied scalar details for this callsite. -/
theorem zeroDecay_interpolation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (b A B : ℝ), 2 ≤ b → 0 ≤ A → 0 ≤ B → ∀ F : X → ℝ,
        (∀ (k : ℕ), 1 ≤ k → ∀ p ∈ zeroDecayNet b k,
          |F p| ≤ A * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) *
            (Real.log (4 * b / (p.val 3 - p.val 2))) ^ ((2 : ℝ) / 3)) →
        (∀ p u : X, (∀ i : Fin 4, |p.val i| ≤ b) → (∀ i : Fin 4, |u.val i| ≤ b) →
          0 < ‖p.val - u.val‖ →
          b * ‖p.val - u.val‖ ^ ((1 : ℝ) / 3) ≤
            min (min (p.val 3 - p.val 2) (u.val 3 - u.val 2)) 1 / 2 →
          |F p - F u| ≤ B * ‖p.val - u.val‖ ^ ((1 : ℝ) / 3) *
            (Real.log (‖p.val - u.val‖⁻¹)) ^ ((4 : ℝ) / 3)) →
        ∀ p : X, (∀ i : Fin 4, |p.val i| ≤ b) →
          |F p| ≤ K * (A + B) * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) *
            (Real.log (4 * b / (p.val 3 - p.val 2))) ^ ((4 : ℝ) / 3) := by
  -- Choose the constant before any box or field data.
  let Cnet := (2 : ℝ) ^ ((2 : ℝ) / 3) / (Real.log 2) ^ ((2 : ℝ) / 3)
  let Cpair := (3 : ℝ) ^ ((4 : ℝ) / 3) * (2 : ℝ) ^ ((4 : ℝ) / 3) *
    (1 + 6 / (Real.log 2) ^ ((4 : ℝ) / 3))
  let K := max Cnet Cpair
  have hK_net : Cnet ≤ K := le_max_left _ _
  have hK_pair : Cpair ≤ K := le_max_right _ _
  have hK : 0 < K :=
    (show 0 < Cnet by
      exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _)).trans_le hK_net
  refine ⟨K, hK, ?_⟩
  intro b A B hb hA hB F hnet hpair p hp
  -- Select the inward net point in the same box and retain its mesh bounds.
  obtain ⟨k, hk, _, _, u, hu, hu_low, hu_high, hdist, hmesh, hnear, _⟩ :=
    zeroDecayNet_approx hb p hp
  have hu_box : ∀ i : Fin 4, |u.val i| ≤ b := ((mem_zeroDecayNet hb k u).mp hu).1
  let d := p.val 3 - p.val 2
  let e := u.val 3 - u.val 2
  let W := d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3)
  have hd : 0 < d := sub_pos.mpr p.property
  have hd_box : d ≤ 2 * b := by
    dsimp only [d]
    linarith only [(abs_le.mp (hp 3)).2, (abs_le.mp (hp 2)).1]
  have ha : Real.log 2 ≤ Real.log (4 * b / d) :=
    (zeroDecay_net_log_bound b d e hb hd hd_box hu_low).1
  have hW : 0 ≤ W :=
    mul_nonneg (Real.rpow_nonneg hd.le _)
      (Real.rpow_nonneg ((Real.log_pos (by norm_num)).le.trans ha) _)
  -- Apply the net input at the shorter duration and compare its weight.
  have hvalue : |F u| ≤ K * A * W := by
    calc
      |F u| ≤ A * (e ^ ((1 : ℝ) / 3) * (Real.log (4 * b / e)) ^ ((2 : ℝ) / 3)) := by
        simpa only [mul_assoc] using hnet k hk u hu
      _ ≤ A * (Cnet * W) :=
        mul_le_mul_of_nonneg_left (zeroDecay_net_weight_bound b d e hb hd hd_box hu_low hu_high) hA
      _ ≤ A * (K * W) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_net hW) hA
      _ = _ := by ring
  -- Use the exact nearness test when the points differ.
  let δ := ‖p.val - u.val‖
  have hδ_eq : δ = ‖u.val - p.val‖ := norm_sub_rev _ _
  have hincrement : |F p - F u| ≤ K * B * W := by
    by_cases hzero : δ = 0
    · have hpu : p = u := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero))
      rw [hpu, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hK.le hB) hW
    · have hδ : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (fun h => hzero h.symm)
      have hδ_mesh : δ ≤ (min d 1 / (4 * b)) ^ 3 :=
        (hδ_eq.le.trans hdist).trans hmesh
      have hδ_near : b * δ ^ ((1 : ℝ) / 3) ≤ min (min d e) 1 / 2 := by
        rw [hδ_eq]
        exact hnear
      calc
        |F p - F u| ≤ B * (δ ^ ((1 : ℝ) / 3) * (Real.log δ⁻¹) ^ ((4 : ℝ) / 3)) := by
          simpa only [mul_assoc] using hpair p u hp hu_box hδ hδ_near
        _ ≤ B * (Cpair * W) :=
          mul_le_mul_of_nonneg_left (zeroDecay_pair_weight_bound b d δ hb hd hd_box hδ hδ_mesh) hB
        _ ≤ B * (K * W) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_pair hW) hB
        _ = _ := by ring
  -- The triangle inequality combines the two inputs with the sum A + B.
  calc
    |F p| = |(F p - F u) + F u| := by rw [sub_add_cancel]
    _ ≤ |F p - F u| + |F u| := abs_add_le _ _
    _ ≤ K * B * W + K * A * W := add_le_add hincrement hvalue
    _ = _ := by
      change _ = K * (A + B) * d ^ ((1 : ℝ) / 3) * (Real.log (4 * b / d)) ^ ((4 : ℝ) / 3)
      dsimp only [W]
      ring

end PathLaws.DL
