/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Limit
public import LeanPool.OrdinaryChowla.Ladder.Marked
public import LeanPool.OrdinaryChowla.Ladder.Placement
public import LeanPool.OrdinaryChowla.Ladder.Supply
public import LeanPool.OrdinaryChowla.Raising.Late

/-! # Supplying the ladder from approximation and the marked theorem

The fixed terminal depth is selected after the correlation threshold and
before the original length or ambient center. All remaining analytic
bounds are uniform in those last two variables.
-/

@[expose] public section
noncomputable section

/-! ## A common envelope from the dyadic bounds -/

section

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The majorant at a start can be chosen simultaneously for all
dyadic intervals of starts that contain it. -/
theorem onDyadic_estimate {W : Waves} {f : Word} {Y ε : ℝ} {h : ℕ} (hy : 0 < Y)
    (he : ∀ x : ℝ, Y / 16 ≤ x → x ≤ 4 * Y →
      OnDyadic W f x h ∧ 1 / R x ≤ ε) :
    Sliding.Estimate W f Y h ε := by
  let bounds (u : ℕ) := {v : ℝ | 0 ≤ v ∧ Sliding.Envelope W f u h v}
  let m (u : ℕ) := max 0 (sInf (bounds u))
  refine ⟨m, fun _ => le_max_left _ _, ?_, ?_⟩
  · intro u hu
    obtain ⟨hl, hu⟩ := mem_points.mp hu
    let x := min (u : ℝ) (4 * Y)
    have hx : Y / 16 ≤ x := le_min hl (by linarith)
    have hx' : u ∈ points x (2 * x) := by
      refine mem_points.mpr ⟨min_le_left _ _, ?_⟩
      unfold x
      rcases le_total (u : ℝ) (4 * Y) with h|h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    obtain ⟨M, hn, hb, _⟩ := (he x hx (min_le_right _ _)).1
    have hn' : (bounds u).Nonempty := ⟨M u, hn u hx', hb u hx'⟩
    intro a ha l r hl hr
    exact (le_csInf hn' (fun v hv => hv.2 a ha l r hl hr)).trans (le_max_right _ _)
  · intro x hx hx'
    obtain ⟨⟨M, hn, hb, hs⟩, hh⟩ := he x hx hx'
    have hm : ∑ u ∈ points x (2 * x), m u ≤ ∑ u ∈ points x (2 * x), M u := by
      refine Finset.sum_le_sum fun u hu => max_le (hn u hu) ?_
      exact csInf_le (show BddBelow (bounds u) from ⟨0, fun _ hv => hv.1⟩)
        ⟨hn u hu, hb u hu⟩
    have hx'' : 0 < x := lt_of_lt_of_le (by positivity) hx
    exact hm.trans (hs.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end Chowla.Ladder

end

/-! ## Terminal positions, powers and masses for every pair of bands -/

section

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {X x Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem strip_full (q : ℕ) : strip q 1 = Law.primes q := by
  ext p
  rw [Law.mem_primes]
  constructor
  · intro hp
    exact ⟨strip_dyadic _ _ _ hp, strip_prime _ _ _ hp⟩
  · rintro ⟨⟨hl, hu⟩, hp⟩
    refine (mem_strip le_rfl).mpr ⟨hp, by exact_mod_cast hl, ?_⟩
    rw [Real.rpow_one, mul_comm]
    exact_mod_cast hu

theorem row_full_eq (k : ℕ) : row 1 k = Law.primes (2 ^ k) := strip_full _

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem qbounds (hk : k ∈ lateBins A B (R X)) :
    A * R X ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧ Real.log ((2 ^ k : ℕ) : ℝ) ≤ B * R X := by
  have hl : 2 ^ k < (2 : ℕ) ^ (k + 1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  refine ⟨(d.in_second hk ⟨le_rfl, hl⟩).1, ?_⟩
  push_cast
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg k)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)])).trans
    (d.late_bounds hk).2

theorem qmass (h : Nearby X x) (hd : 32 * (128 * B) ≤ R X) (hk : k ∈ lateBins A B (R X)) :
    1 / (R x) ^ 5 ≤ mass (Law.primes (2 ^ k)) := by
  have hb := d.B_pos
  have hr : 1 ≤ R X := by linarith [d.positive]
  have hk' : 0 < k := lt_of_lt_of_le (by decide) (d.second.large k hk)
  rw [← row_full_eq]
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (d.second.broad_mass hk)
  have hu := (d.late_bounds hk).2.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hb.le)
  exact le_trans (by linarith) (mass_budget h hr hd)

theorem window (e : Space X J) (h : Nearby X x)
    (hd : 32 * 4096 ≤ R X) (hd' : 32 * (128 * B) ≤ R X)
    (hj : 20 * B ≤ ((J - 1 : ℕ) : ℝ) * a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    TerminalWindow x i (2 ^ k) (3 * (H * i ^ (J - 1))) (narrow ξ i)
      (a / 2) (A / 2) (2 * B) (2 * ((J : ℝ) + 4)) := by
  obtain ⟨hl, hu⟩ := d.edge_bounds hi
  obtain ⟨h₁, h₂⟩ := d.qbounds hk
  have hi' := (d.edge_even hi).2
  have hp : 0 < i := by omega
  have hk' := d.second.large k hk
  have hq : 2 ≤ (2 : ℕ) ^ k :=
    (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hx := h.lo
  have ha := d.exponents.pos
  have hr := d.pos
  refine ⟨h.gt, by linarith [e.large], by omega, hq, ?_, by linarith, ?_, ?_,
    long_enough hh hp (by positivity) hr.le hl h₂ hj, ?_, ?_, ?_, d.qmass h hd' hk⟩
  · linarith [mul_le_mul_of_nonneg_left h.hi ha.le]
  · linarith [mul_le_mul_of_nonneg_left h.hi d.A_pos.le]
  · linarith [mul_le_mul_of_nonneg_left h.lo d.B_pos.le]
  · linarith [e.log_length hp hu hh hh', mul_le_mul_of_nonneg_left h.lo
      (by positivity : 0 ≤ (J : ℝ) + 4)]
  · intro p hp
    exact Law.mem_primes.mpr ⟨strip_dyadic _ _ _ hp, strip_prime _ _ _ hp⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (mass_budget h (by linarith [e.large]) hd)) (d.edge_mass hi)

end FixedBands
end Chowla.Ladder

end

/-! ## From the dyadic estimate to the final sliding estimate -/

section

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The analytic input needed for a specific pair of powers and depth. -/
def AtDepth (W : Waves) (a A B : ℝ) (J : ℕ) (x : ℝ) : Prop :=
  ∀ (P Q h : ℕ) (S : Finset ℕ),
    TerminalWindow x P Q h S (a / 2) (A / 2) (2 * B) (2 * ((J : ℝ) + 4)) →
    OnDyadic W (fun n => (F S (mark (Law.primes Q)) J n : ℂ)) x h

variable {W : Waves} {X Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem Marked.choose (hm : Marked W) (b : ℝ) :
    ∃ a A B : ℝ, ∃ J : ℕ, Powers b a A B ∧ 2 ≤ J ∧ 20 * B ≤ ((J - 1 : ℕ) : ℝ) * a ∧
      ∀ᶠ x : ℝ in atTop, AtDepth W a A B J x := by
  obtain ⟨B₀, hB₀, h⟩ := hm
  obtain ⟨a, B, hp⟩ := choose_powers b (show 1 ≤ 2 * B₀ by linarith)
  have ha := hp.pos
  have h₁ := h (a / 2) (2 * B) (by positivity) (by linarith [hp.wide])
  obtain ⟨J, ⟨hJ, hJ'⟩, h₂⟩ := ((levels_eventually ha B).and h₁).exists
  refine ⟨a, 2 * B₀, B, J, hp, hJ, hJ', ?_⟩
  unfold AtDepth
  rw [show 2 * B₀ / 2 = B₀ by ring]
  exact h₂ _ (by positivity)

theorem FixedBands.sliding (d : FixedBands X b a A B ξ)
    (e : Space X J)
    (hd : 32 * 4096 ≤ R X) (hd' : 32 * (128 * B) ≤ R X)
    (hj : 20 * B ≤ ((J - 1 : ℕ) : ℝ) * a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hz : 2 * X ≤ Z) (hz' : Z ≤ 2 * X * height X)
    (hr : ∀ x : ℝ, X / 8 ≤ x → AtDepth W a A B J x)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    Sliding.Estimate W (fun n => (F (narrow ξ i) (mark (row 1 k)) J n : ℂ))
      (Z * (i : ℝ) ^ (J - 1)) (3 * (H * i ^ (J - 1))) (1 * (Real.log i) ^ (-(1 : ℝ))) := by
  have hx := e.gt
  have hZ : 0 < Z := by linarith
  have hp : 0 < i := lt_of_lt_of_le (by decide) (d.edge_even hi).2
  obtain ⟨hl, hu⟩ := d.edge_bounds hi
  rw [row_full_eq]
  apply onDyadic_estimate (by positivity)
  intro x hx hx'
  have h := e.nearby hp hu hz hz' hx hx'
  refine ⟨hr x h.far _ _ _ _ (d.window e h hd hd' hj hh hh' hi hk), ?_⟩
  rw [one_mul, Real.rpow_neg_one, ← one_div]
  exact one_div_le_one_div_of_le ((mul_pos d.exponents.pos d.pos).trans_le hl)
    (by linarith [h.lo, d.positive])

end Chowla.Ladder

end

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {c b a A B : ℝ} {J : ℕ}

theorem early (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) : ∃ M, Early W c M :=
  early_supply hθ hn.nets hc hc' (hn.earlyRaising ha hθ hc hc')

theorem late (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (hp : Powers b a A B) (hj : 20 * B ≤ ((J - 1 : ℕ) : ℝ) * a)
    (hm : ∀ᶠ x : ℝ in atTop, AtDepth W a A B J x) :
    ∀ᶠ X : ℝ in atTop, Late W X a b c 1 1 J := by
  obtain ⟨x₀, h₀⟩ := eventually_atTop.mp hm
  obtain ⟨M, _, ht⟩ := tail_exists (C := 1) hc hc' hb J 1
  have hraise := hn.lateRaising (b := b) (A := A) (D := B) ha hc hc' hp.pos J
  filter_upwards [fixed_eventually hθ hp, space_eventually J,
    R_tendsto.eventually_ge_atTop (32 * 4096), R_tendsto.eventually_ge_atTop (32 * (128 * B)),
    height_tendsto.eventually_ge_atTop (2 * M), eventually_ge_atTop (8 * x₀), hraise]
    with X h₁ e h₂ h₃ h₄ h₅ hr
  intro H hh hh' Z hz hz'
  have hl : M ≤ H := by omega
  have hH := (ht.usable H hl).pos
  obtain ⟨ht₁, ht₂, ht₃⟩ := ht.logs H hl
  have h₆ := (ht.usable H hl).ready.small
  have d := h₁ _ (base_shrink hc'.le e.toBase hh ht₁ ht₂ ht₃ hH)
    (pow_le_one₀ h₆.pos.le (by linarith [h₆.upper]))
  refine ⟨_, d.sound e.gt.le hb rfl, ?_, ?_⟩
  · intro i hi j hj
    exact hr H hh hh' Z hz d i hi j hj
  · intro i hi k hk
    exact d.sliding e h₂ h₃ hj hH hh hz hz' (fun x hx => h₀ x (by linarith)) hi hk

theorem terminal_supply (hθ : Theta) (hn : Raise.WaveNets W)
    (ha : Raise.LargeApprox W c) (hm : Marked W)
    (hc : 0 < c) (hc' : c < 1) : TerminalSupply W c := by
  intro b hb
  obtain ⟨a, A, B, J, hp, hJ, hj, h⟩ := hm.choose b
  refine ⟨a, 1, 1, J, hp.pos, by norm_num, by norm_num, hJ, ?_⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (late hθ hn ha hc hc' hb hp hj h)

end Chowla.Ladder
