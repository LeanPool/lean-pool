/-
Copyright (c) 2026 Matija Bucić. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matija Bucić
-/
module

public import LeanPool.BabaiDiameter.FirstRange

/-! # Hypotheses used in the polynomial iteration -/

@[expose] public section

namespace BabaiDiameter

-- PolyScope
section


namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The tau given by `1 / 10 ^ 160`. -/
def tau : ℝ := 1 / 10 ^ 160

/-- The radius given by `⌊(W : ℝ) * exp (C * log n)⌋₊`. -/
def radius (n W : ℕ) (C : ℝ) : ℕ := ⌊(W : ℝ) * exp (C * log n)⌋₊

/-- The filtered set `(Finset.univ.filter fun x => g x = x).card` used by `PolyDiam`. -/
def fixed (g : Perm V) : ℕ := (Finset.univ.filter fun x => g x = x).card

/--
The existence condition `∃ g ∈ ball S R, g ≠ 1 ∧ (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed g
: ℝ)`.
-/
def Many (S : Finset (Perm V)) (R : ℕ) : Prop :=
  ∃ g ∈ ball S R, g ≠ 1 ∧ (Fintype.card V : ℝ) ^ (1 - tau) ≤ (fixed g : ℝ)

/-- The uniform condition `∀ j ≤ k, Five.Close p j ((Fintype.card V : ℝ) ^ (-100 * (k : ℝ)))`. -/
def Precise (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Five.Close p j ((Fintype.card V : ℝ) ^ (-100 * (k : ℝ)))

/-- The existence condition `∃ p : Prob V, p.Supported S W ∧ Precise p k`. -/
def ExactAt (S : Finset (Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ Precise p k

/-- The start data used by `PolyDiam`, carrying `frame`, `pos`, `volume`, `law`. -/
structure Start (S : Finset (Perm V)) (U : ℕ) : Prop where
  frame : Frame S
  pos : 1 ≤ U
  volume : 4 * (mark (Fintype.card V) : ℝ) ≤ exponent S U
  law : Sixteen.Ready S U (mark (Fintype.card V))

/-- A1, used after the first range in Section 12. -/
def LastRange (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U : ℕ),
    n₀ ≤ Fintype.card X → Start S U → Covers S (radius (Fintype.card X) U C)

/-- A3–A11. The retained law at U is kept independently of the later radius. -/
def ManyFinish (C : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U R : ℕ),
    n₀ ≤ Fintype.card X → Start S U → U ≤ R → Many S R →
    Covers S (radius (Fintype.card X) R C)

/-- A slow step without a large fixed set, before the stopping rule. -/
structure Sparse (S : Finset (Perm V)) (U W k b : ℕ) (ρ : ℝ) : Prop extends Start S U where
  budget : U * (Fintype.card V) ^ b ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : (k : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10000)
  smallT : exponent S W ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 10000)
  precision : ExactAt S W k
  growth : ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  few : ¬ Many S (30 * W)

/-- A12–A26. Only a fixed multiplicative increase is used. -/
def SparseStep (b M n₀ : ℕ) (ρ : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)) (U W k : ℕ),
    n₀ ≤ Fintype.card X → Sparse S U W k b ρ →
    ExactAt S (M * W) (k + k / 100000)

end
end PolyDiam

end

-- PolyAmplify
section

/-! # Precision from accuracy, page A2 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

lemma ExactAt.mono (h : ExactAt S U k) (hw : U ≤ W) : ExactAt S W k := by
  obtain ⟨q, hq, he⟩ := h
  exact ⟨q, fun g hg => ball_mono hw (hq g hg), he⟩

lemma precise_of_err (he : p.Err k δ) (hd : 0 ≤ δ)
    (hk : k ≤ Fintype.card V)
    (hb : δ * (Fintype.card V : ℝ) ^ k ≤ (Fintype.card V : ℝ) ^ (-100 * (k : ℝ))) :
    Precise p k := by
  intro j hj
  apply Eleven.relative_mono hj hk
  intro x y
  let N := (Fintype.card (Tuple V k) : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hh := he.event x {y}
  simp only [Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, one_div] at hh
  change |p.imageMass x y - N⁻¹| ≤ δ / 2 at hh
  have eq : N * p.imageMass x y - 1 = (p.imageMass x y - N⁻¹) * N := by
    rw [sub_mul, inv_mul_cancel₀ hn.ne', mul_comm]
  rw [eq, abs_mul, abs_of_pos hn]
  exact (mul_le_mul (hh.trans (by linarith only [hd]))
    (show N ≤ (Fintype.card V : ℝ) ^ k by unfold N; exact_mod_cast Five.tuple_bound V k)
    hn.le hd).trans hb

lemma accurate_power (hn : 0 < (n : ℝ)) (hL : 1 ≤ log n) (hk : 1 ≤ k) :
    (2 * exp (-10 * (k : ℝ))) ^ ⌈20 * log n⌉₊ * (n : ℝ) ^ k ≤ (n : ℝ) ^ (-100 * (k : ℝ)) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 2 * exp (-10 * (k : ℝ)) ≤ exp (-9 * k) := by
    rw [show -9 * (k : ℝ) = k + -10 * k by ring, exp_add]
    exact mul_le_mul_of_nonneg_right ((by linarith only [hkr] : (2 : ℝ) ≤ k + 1).trans
      (add_one_le_exp k)) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _)
    (by positivity : 0 ≤ (n : ℝ) ^ k)).trans ?_
  rw [← exp_natCast_mul, ← Real.rpow_natCast, rpow_def_of_pos hn, rpow_def_of_pos hn,
    ← exp_add, exp_le_exp]
  have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (20 * log n)) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hc, mul_nonneg (show 0 ≤ log n by linarith only [hL]) (Nat.cast_nonneg (α:=ℝ) k)]

theorem amplify (h : Frame S) (ha : Sixteen.Ready S U k)
    (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ExactAt S (⌈20 * log (Fintype.card V)⌉₊ * U) k := by
  let n := Fintype.card V
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk.trans hkn)
  have hL : 1 ≤ log n := by linarith only [show 100000000 ≤ log n from h.large]
  let l := ⌈20 * log n⌉₊
  have hl : 1 ≤ l := Nat.ceil_pos.mpr (by linarith only [hL])
  obtain ⟨q, hq, _, ha⟩ := ha
  have hh := Prob.copies ((Prob.accurate_iff q k).mp ha) (by positivity) hq (l-1)
  rw [Nat.sub_add_cancel hl] at hh
  obtain ⟨r, he, hr⟩ := hh
  exact ⟨r, hr, precise_of_err he (by positivity) hkn (accurate_power hn hL hk)⟩

theorem amplify_start (h : Start S U) :
    ExactAt S (⌈20 * log (Fintype.card V)⌉₊ * U) (mark (Fintype.card V)) := by
  have h' := h.frame
  obtain ⟨ha, hb, hm, _⟩ := mark_bounds h'
  have hk : 1 ≤ mark (Fintype.card V) := by
    have hh := ha.trans (Nat.cast_le.mpr hb)
    exact_mod_cast (show (1 : ℝ) ≤ mark (Fintype.card V) by linarith only [h'.large, hh])
  exact amplify h' h.law hk hm

end
end PolyDiam

end

-- PolyStop
section

/-! # Stopping at a fixed exponent -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

/-- The stop given by `(n : ℝ) ^ ((1 : ℝ) / 20000)`. -/
def stop (n : ℕ) := (n : ℝ) ^ ((1 : ℝ) / 20000)
/-- The gate given by `(n : ℝ) ^ ((1 : ℝ) / 10000)`. -/
def gate (n : ℕ) := (n : ℝ) ^ ((1 : ℝ) / 10000)

lemma gate_eq (hn : 0 < n) : gate n = stop n * stop n := by
  rw [gate, stop,← rpow_add (Nat.cast_pos.mpr hn)]
  norm_num

lemma stop_large (hL : 100000000 ≤ log n) (hn : 0 < n) : 1000 ≤ stop n := by
  rw [stop, rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  exact le_trans (by linarith only [hL]) (add_one_le_exp _)

lemma room_gate (hn : 9 ≤ n) (hL : 100000000 ≤ log n) : 2 * gate n ≤ n := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [gate, rpow_def_of_pos hp]
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_mul (by norm_num) (by positivity), log_exp]
  linarith only [hL, log_two_lt_d9]

lemma mark_large (h : Frame S) : 100000000 ≤ mark (Fintype.card V) := by
  obtain ⟨ha, hb, _⟩ := mark_bounds h
  exact_mod_cast (h.large.trans (ha.trans (Nat.cast_le.mpr hb)))

lemma ExactAt.routes (he : ExactAt S W k) (hk : 1 ≤ k) (hn : 1 < Fintype.card V)
    {j : ℕ} (hj : j ≤ k) : Routes S j W := by
  obtain ⟨p, hp, hc⟩ := he
  have he' : (Fintype.card V : ℝ) ^ (-100 * (k : ℝ)) < 1 := by
    have hn' : 1 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact rpow_lt_one_of_one_lt_of_neg hn' (mul_neg_of_neg_of_pos (by norm_num)
      (Nat.cast_pos.mpr hk))
  intro x y
  by_contra! h
  have hz : p.imageMass x y = 0 := by
    apply Finset.sum_eq_zero
    intro g _
    split
    · rename_i hg
      exact by_contra fun hne => h g (hp g hne) hg
    · rfl
  have hh := (hc j hj x y).trans_lt he'
  rw [hz, mul_zero, zero_sub, abs_neg, abs_one] at hh
  exact lt_irrefl _ hh

theorem ExactAt.volume (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    {j : ℕ} (hj : j ≤ k) (hcap : 2 * j ≤ Fintype.card V) :
    (1-1 / 100000000) * (j : ℝ) ≤ exponent S W := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hx := he.routes hk (by omega) hj
  have h₀ : 0 < (n-j) ^ j := Nat.pow_pos (by omega)
  have h₁ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : 0 < ((n-j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (n : ℝ) ≤ 2 * ((n-j : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n-j) by omega)
  have hlog := log_le_log h₁ hsub
  rw [log_mul (by norm_num) h₂.ne'] at hlog
  apply (le_div_iff₀ h.pos).mpr
  refine le_trans ?_ (log_le_log (Nat.cast_pos.mpr h₀) (Nat.cast_le.mpr (hx.card_lower (by omega))))
  rw [Nat.cast_pow, log_pow, mul_right_comm]
  have hh : (1-1 / 100000000) * log n ≤ log (n-j : ℕ) := by linarith only [hl, hlog, log_two_lt_d9]
  rw [mul_comm (j : ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem ExactAt.small (he : ExactAt S W k) (h : Frame S) (hk : 1 ≤ k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k : ℝ) ≤ gate (Fintype.card V) := by
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have hl : 100000000 ≤ log n := h.large
  have hp : 0 < n := by omega
  have hstop := stop_large hl hp
  let j := ⌈2 * stop n⌉₊
  have hj : (j : ℝ) ≤ gate n := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2 * stop n by linarith only [hstop])
    rw [gate_eq hp]
    change (⌈2 * stop n⌉₊:ℝ) ≤ _
    nlinarith only [hstop, hh]
  by_contra! hbig
  have hjk : j ≤ k := by exact_mod_cast (hj.trans hbig.le)
  have hcap : 2 * j ≤ n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 2)).trans
      (room_gate hn hl)
  have hh := (he.volume h hk hjk hcap).trans_lt ht
  have hh' : 2 * stop n ≤ (j : ℝ) := Nat.le_ceil _
  change (1-1 / 100000000) * (j : ℝ) < stop n at hh
  linarith only [hh, hh', hstop]

/--
The exit cost given by `Last.cost (Last.coefficient HexPrefix.growth) * log (1 / ((1 : ℝ) /
20000))`.
-/
def exitCost : ℝ := Last.cost (Last.coefficient HexPrefix.growth) * log (1 / ((1 : ℝ) / 20000))

theorem finish_mark (h : Start S U) (hw : U ≤ W) (ht : stop (Fintype.card V) ≤ exponent S W) :
    Covers S (radius (Fintype.card V) W exitCost) := by
  have hf := h.frame
  have hl := hf.logs
  have hd : 1 / log (log (Fintype.card V)) ≤ 1 / 20000 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  have hm := (mark_bounds hf).2.2.1
  have hh := HexPrefix.proposition_five hf (h.pos.trans hw)
    (h.law.mono hw le_rfl hm) hd (by norm_num) ht
  unfold radius exitCost
  rwa [mul_right_comm]

end
end PolyDiam

end

-- PolyIterate
section

/-! # A common iteration for the last two ranges -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

lemma radius_cost {A B C : ℝ} (h : Frame S) (hw : 1 ≤ W) (hr : 1 ≤ R)
    (hl : log R ≤ log W + A * log (Fintype.card V)) (hc : A + B ≤ C) :
    radius (Fintype.card V) R B ≤ radius (Fintype.card V) W C := by
  apply Nat.floor_mono
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (W : ℝ) := Nat.cast_pos.mpr hw
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hp.ne' (exp_pos _).ne', log_mul hq.ne' (exp_pos _).ne', log_exp, log_exp]
  linarith only [hl, mul_le_mul_of_nonneg_right hc h.pos.le]

/-- The score given by `log (exponent S W) + log k`. -/
def score (S : Finset (Perm V)) (W k : ℕ) := log (exponent S W) + log k

/-- The original accurate law stays at U. Later states only change W and k. -/
structure Phase (S : Finset (Perm V)) (R W k : ℕ) : Prop where
  reach : R ≤ W
  lower : mark (Fintype.card V) ≤ k
  upper : k ≤ Fintype.card V
  law : ExactAt S W k

variable {C D d : ℝ}

lemma Start.mass (h : Start S U) (hu : U ≤ W) : 1 ≤ exponent S W := by
  have hm : (100000000 : ℝ) ≤ mark (Fintype.card V) := by exact_mod_cast mark_large h.frame
  exact (le_trans (by linarith only [hm]) h.volume).trans (exp_mono S h.frame.large hu)

lemma Phase.k_large (hw : Phase S R W k) (h : Frame S) : 100000000 ≤ k :=
  (mark_large h).trans hw.lower

lemma Phase.bounds (hw : Phase S R W k) (h : Start S U) (hu : U ≤ R) :
    0 ≤ score S W k ∧ score S W k ≤ 2 * log (Fintype.card V) := by
  have ht := h.mass (hu.trans hw.reach)
  have hk : (1 : ℝ) ≤ k := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 100000000) (hw.k_large h.frame))
  unfold score
  rw [two_mul]
  exact ⟨add_nonneg (log_nonneg ht) (log_nonneg hk),
    add_le_add (log_le_log (zero_lt_one.trans_le ht) (exp_upper S W h.frame.nine_le))
      (log_le_log (zero_lt_one.trans_le hk) (Nat.cast_le.mpr hw.upper))⟩

/-- The existence condition on advance used in the poly diam argument. -/
def Advance (S : Finset (Perm V)) (R W k : ℕ) (d C : ℝ) : Prop :=
  ∃ W' k', Phase S R W' k' ∧ score S W k + d ≤ score S W' k' ∧
    log W' ≤ log W + C * (score S W' k' - score S W k)

/-- A radius charge proportional to the gain suffices. -/
theorem iteration (h : Start S U) (hu : U ≤ R) (he : ExactAt S R (mark (Fintype.card V)))
    (hd : 0 < d) (hc : 0 ≤ C)
    (step : ∀ W k : ℕ, Phase S R W k → exponent S W < stop (Fintype.card V) →
      Covers S (radius (Fintype.card V) W D) ∨ Advance S R W k d C) :
    Covers S (radius (Fintype.card V) R (2 * C + max D exitCost)) := by
  let n := Fintype.card V
  let L := log n
  have hr := h.pos.trans hu
  have h₀ : Phase S R R (mark n) := ⟨le_rfl, le_rfl, (mark_bounds h.frame).2.2.1, he⟩
  by_contra hn
  have loop (m : ℕ) : ∃ W k : ℕ, Phase S R W k ∧ m * d ≤ score S W k ∧
      log W ≤ log R + C * score S W k := by
    induction m with
    | zero =>
      have hp := (h₀.bounds h hu).1
      exact ⟨R, mark n, h₀, by simpa using hp, le_add_of_nonneg_right (mul_nonneg hc hp)⟩
    | succ m ih =>
      obtain ⟨W, k, hw, hm, hl⟩ := ih
      have hh : log W ≤ log R + 2 * C * L := hl.trans (by
        rw [show 2 * C * L = C * (2 * L) by ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hw.bounds h hu).2 hc) _)
      have hno {B : ℝ} (hb : B ≤ max D exitCost) (hp : Covers S (radius n W B)) : False :=
        hn (hp.mono (radius_cost h.frame hr (hr.trans hw.reach) hh (add_le_add_right hb _)))
      rcases le_or_gt (stop n) (exponent S W) with ht|ht
      · exact (hno (le_max_right _ _) (finish_mark h (hu.trans hw.reach) ht)).elim
      rcases step W k hw ht with hcov|⟨W', k', hw', hs, hc'⟩
      · exact (hno (le_max_left _ _) hcov).elim
      refine ⟨W', k', hw',?_,?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact (add_le_add_left hm d).trans hs
      · linarith only [hl, hc']
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * L / d)
  obtain ⟨W, k, hw, hm', _⟩ := loop m
  exact ((div_lt_iff₀ hd).mp hm).not_ge (hm'.trans (hw.bounds h hu).2)

end
end PolyDiam

end

-- PolyMoves
section

/-! # Paying for one multiplicative increase -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {m j : ℕ} {d a C ρ : ℝ}

lemma volume_gain (h : Frame S) (hg : ((ball S W).card : ℝ) ^ (1 + ρ) ≤ (ball S R).card) :
    (1 + ρ) * exponent S W ≤ exponent S R := by
  have hp : 0 < ((ball S W).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, one_mem S W⟩)
  rw [rpow_def_of_pos hp] at hg
  have hl := log_le_log (exp_pos _) hg
  rw [log_exp] at hl
  unfold exponent
  rw [← mul_div_assoc, mul_comm (1 + ρ)]
  exact div_le_div_of_nonneg_right hl h.pos.le

lemma advance_cost (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C * a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m * W) j)
    (hs : score S W k + a ≤ score S (m * W) j) :
    Advance S R W k d C := by
  refine ⟨m * W, j, ⟨hw.reach.trans (Nat.le_mul_of_pos_left _ hm), hw.lower.trans hj, hjn, hp⟩,
    (add_le_add_right ha _).trans hs,?_⟩
  have hW : 0 < (W : ℝ) := Nat.cast_pos.mpr ((h.pos.trans hu).trans hw.reach)
  have hd : a ≤ score S (m * W) j - score S W k := by linarith only [hs]
  rw [Nat.cast_mul, log_mul (by positivity) hW.ne', add_comm]
  exact add_le_add_right (he.trans (mul_le_mul_of_nonneg_left hd hc)) _

lemma advance_mass (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C * a) (ha : d ≤ a)
    (hg : exp a * exponent S W ≤ exponent S (m * W)) :
    Advance S R W k d C := by
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hl := log_le_log (mul_pos (exp_pos a) ht) hg
  rw [log_mul (exp_pos _).ne' ht.ne', log_exp] at hl
  apply advance_cost h hu hw hm hc he ha le_rfl hw.upper (hw.law.mono (Nat.le_mul_of_pos_left _ hm))
  unfold score
  linarith only [hl]

lemma advance_law (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hm : 1 ≤ m) (hc : 0 ≤ C) (he : log m ≤ C * a) (ha : d ≤ a)
    (hj : k ≤ j) (hjn : j ≤ Fintype.card V) (hp : ExactAt S (m * W) j)
    (hbound : exp a * k ≤ (j : ℝ)) : Advance S R W k d C := by
  have hk := hw.k_large h.frame
  have hkr : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_le_log (mul_pos (exp_pos a) hkr) hbound
  rw [log_mul (exp_pos _).ne' hkr.ne', log_exp] at hl
  have ht := zero_lt_one.trans_le (h.mass (hu.trans hw.reach))
  have hg := log_le_log ht (exp_mono S h.frame.large (Nat.le_mul_of_pos_left W hm))
  apply advance_cost h hu hw hm hc he ha hj hjn hp
  unfold score
  linarith only [hg, hl]

theorem rad_small (h : Frame S) (hw : 1 ≤ W) (hs : Small S W) :
    Covers S (radius (Fintype.card V) W 400) := by
  obtain ⟨g, hg, he, hf⟩ := hs
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  apply Covers.mono (proposition_three h.symm h.nine h.degree W hw g hg he hf)
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_pow]
  have heq := Real.exp_natCast_mul 400 (log (Fintype.card V))
  rw [exp_log hp] at heq
  norm_num at heq
  rw [heq]

end
end PolyDiam

end

-- PolyCharge
section

/-! # Uniform charges for the two iterations -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {b M : ℕ} {ρ : ℝ} {D : ℝ}

/-- The fee given by `min (log (1 + ρ)) (log (1 + 1 / 200000))`. -/
def fee (ρ : ℝ) := min (log (1 + ρ)) (log (1 + 1 / 200000))
/-- The price given by `(log 30 + log M) / fee ρ + 200`. -/
def price (ρ : ℝ) (M : ℕ) := (log 30 + log M) / fee ρ + 200

lemma fee_pos (hp : 0 < ρ) : 0 < fee ρ :=
  lt_min (log_pos (by linarith)) (log_pos (by norm_num))

lemma price_bound (hp : 0 < ρ) (hm : 1 ≤ M) :
    200 ≤ price ρ M ∧ log 30 ≤ price ρ M * fee ρ ∧ log M ≤ price ρ M * fee ρ := by
  have h := fee_pos hp
  have h₁ : 0 ≤ log 30 := log_nonneg (by norm_num)
  have h₂ := log_nonneg (show 1 ≤ (M : ℝ) by exact_mod_cast hm)
  unfold price
  rw [add_mul, div_mul_cancel₀ _ h.ne']
  exact ⟨le_add_of_nonneg_left (by positivity), by linarith, by linarith⟩

lemma price_nn (hp : 0 < ρ) (hm : 1 ≤ M) : 0 ≤ price ρ M :=
  le_trans (by norm_num) (price_bound hp hm).1

lemma fast (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hp : 0 < ρ) (hm : 1 ≤ M)
    (hg : ((ball S W).card : ℝ) ^ (1 + ρ) ≤ (ball S (30 * W)).card) :
    Advance S R W k (fee ρ) (price ρ M) := by
  have hc := (price_bound hp hm).2.1
  have hc' : log (↑(30 : ℕ) : ℝ) ≤ price ρ M * fee ρ := by simpa using hc
  apply advance_mass h hu hw (by decide) (price_nn hp hm) hc' le_rfl
  refine le_trans ?_ (volume_gain h.frame hg)
  have hf : exp (fee ρ) ≤ 1 + ρ := (exp_le_exp.mpr (min_le_left _ _)).trans_eq
    (exp_log (by positivity))
  exact mul_le_mul_of_nonneg_right hf (zero_le_one.trans (h.mass (hu.trans hw.reach)))

lemma slow_small (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (ht : exponent S W < stop (Fintype.card V)) :
    (k : ℝ) ≤ gate (Fintype.card V) ∧ exponent S W ≤ gate (Fintype.card V) := by
  have hh : 0 < Fintype.card V := le_trans (by decide) h.frame.nine_le
  have hk := hw.k_large h.frame
  refine ⟨hw.law.small h.frame (by omega) ht,?_⟩
  rw [gate_eq hh]
  have hp := (h.mass (hu.trans hw.reach)).trans ht.le
  exact ht.le.trans (le_mul_of_one_le_left (zero_le_one.trans hp) hp)

lemma factor_thirty (h : Frame S) (hw : 1 ≤ W) :
    radius (Fintype.card V) (30 * W) D ≤ radius (Fintype.card V) W (1 + D) := by
  apply radius_cost h hw (by omega) _ le_rfl
  have hn := h.degree
  have hp : 0 < (W : ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hp.ne', one_mul, add_comm]
  exact add_le_add_right (log_le_log (by norm_num) (by exact_mod_cast
    (by omega : 30 ≤ Fintype.card V))) _

theorem prepare_phase (h : Start S U) (hu : U ≤ R) (b : ℕ) :
    let n := Fintype.card V
    let Y := R * n ^ (b + 2)
    R ≤ Y ∧ log Y ≤ log R + ((b : ℝ) + 2) * log n ∧ ExactAt S Y (mark n) := by
  intro n Y
  have hn : 10 ^ 16 ≤ n := h.frame.degree
  have hn' : 1 ≤ n := by omega
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (h.pos.trans hu)
  refine ⟨Nat.le_mul_of_pos_right _ (one_le_pow₀ hn'),?_, (amplify_start h).mono ?_⟩
  · unfold Y
    rw [Nat.cast_mul, Nat.cast_pow, log_mul hr.ne' (by positivity), log_pow]
    push_cast
    exact le_rfl
  · have hc : ⌈20 * log n⌉₊ ≤ n ^ (b + 2) := by
      refine le_trans (b := n ^ 2) (Nat.ceil_le.mpr ?_) (Nat.pow_le_pow_right hn' (by omega))
      rw [Nat.cast_pow]
      have hm : (20 : ℝ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
      nlinarith only [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hm hp.le]
    rw [mul_comm]
    exact Nat.mul_le_mul hu hc

end
end PolyDiam

end

-- PolyA27
section

/-! # The final iteration, page A27 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {b M n₀ n₁ : ℕ} {ρ D : ℝ}

theorem slow_law (h : Start S U) (hu : U ≤ R) (hw : Phase S R W k)
    (hp : 0 < ρ) (hm : 1 ≤ M) (hk : (k : ℝ) ≤ gate (Fintype.card V))
    (he : ExactAt S (M * W) (k + k / 100000)) :
    Advance S R W k (fee ρ) (price ρ M) := by
  have hcap := (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2)).trans
    (room_gate h.frame.nine_le h.frame.large)
  have h₁ : 2 * k ≤ Fintype.card V := by exact_mod_cast hcap
  have h₂ := hw.k_large h.frame
  refine advance_law h hu hw hm (price_nn hp hm) (price_bound hp hm).2.2 le_rfl
    (by omega) (by omega) he ?_
  have hf : exp (fee ρ) ≤ 1 + 1 / 200000 := (exp_le_exp.mpr (min_le_right _ _)).trans_eq
    (exp_log (by norm_num))
  have hj : 200001 * (k : ℝ) ≤ 200000 * ((k + k / 100000 : ℕ) : ℝ) := by
    exact_mod_cast (show 200001 * k ≤ 200000 * (k + k / 100000) by omega)
  exact (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans (by linarith only [hj])

theorem last_range (hp : 0 < ρ) (hm : 1 ≤ M) (hs : SparseStep b M n₀ ρ)
    (hf : ManyFinish D n₁) :
    LastRange ((b : ℝ) + 2 + (2 * price ρ M + max (1 + D) exitCost)) (max n₀ n₁) := by
  intro X _ _ S U hn h
  let n := Fintype.card X
  obtain ⟨hu, hlog, he⟩ := prepare_phase h le_rfl b
  have hr := h.pos.trans hu
  apply Covers.mono _ (radius_cost h.frame h.pos hr hlog le_rfl)
  apply iteration h hu he (fee_pos hp) (price_nn hp hm)
  intro W k hw ht
  have hW := hr.trans hw.reach
  have hW' := hu.trans hw.reach
  by_cases hg : ((ball S (30 * W)).card : ℝ) ≤ ((ball S W).card : ℝ) ^ (1 + ρ)
  · by_cases many : Many S (30 * W)
    · exact Or.inl ((hf S U (30 * W) (max_le_iff.mp hn).2 h (by omega) many).mono
        (factor_thirty h.frame hW))
    obtain ⟨hk, ht'⟩ := slow_small h hu hw ht
    have hb : U * n ^ b ≤ W := by
      have h₁ : 1 ≤ n := le_trans (by decide) h.frame.nine_le
      exact (Nat.mul_le_mul_left U (Nat.pow_le_pow_right h₁ (by omega : b ≤ b + 2))).trans hw.reach
    exact Or.inr (slow_law h hu hw hp hm hk (hs S U W k (max_le_iff.mp hn).1
      ⟨h, hb, hw.lower, hk, ht', hw.law, hg, many⟩))
  exact Or.inr (fast h hu hw hp hm (le_of_not_ge hg))

end
end PolyDiam

end

-- PolyChild
section

/-! # A single smaller-degree call in Section 12 -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {A H B C D : ℝ} {n₀ : ℕ}

/-- The uniform condition on recur used in the poly diam argument. -/
def Recur (V : Type) [Fintype V] [DecidableEq V] (H C : ℝ) : Prop :=
  ∀ (Y : Finset V) (P : Finset (Perm ↥Y)), 9 ≤ Y.card → Y.card < Fintype.card V →
    (∀ g ∈ P, g⁻¹ ∈ P) → Nine P → H * log Y.card ≤ exponent P 1 →
    Covers P ⌊exp (C * log Y.card)⌋₊

theorem child (h : Frame S) (hw : 1 ≤ W) (hC : 0 ≤ C)
    (hc : Child S W H (19 * log (log (Fintype.card V)))) (ih : Recur V H C) :
    let n := Fintype.card V
    ∃ U : ℕ, W ≤ U ∧ 4 * (mark n : ℝ) ≤ exponent S U ∧
      log U ≤ log W + (1 + (999 / 1000) * C) * log n := by
  intro n
  obtain ⟨Y, P, hY, hsm, hlo, hcap, hs, hn, he, hcount⟩ := hc
  let N := Y.card
  let R := ⌊exp (C * log N)⌋₊
  have hcov : Covers P R := ih Y P hY hsm hs hn he
  have ha : 100000 ≤ log (log n) := h.logs
  change 19 * log (log n) ≤ log N at hlo
  have hN : 1 < log N := by linarith only [hlo, ha]
  have hR : 1 ≤ R := by
    apply Nat.le_floor
    rw [Nat.cast_one, one_le_exp_iff]
    exact mul_nonneg hC (zero_lt_one.trans hN).le
  have hRp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hj := jump n N _ h.large hY hlo (hcount R hcov)
  refine ⟨2 * W * R, (by omega : W ≤ 2 * W).trans (Nat.le_mul_of_pos_right _ hR), hj.1,?_⟩
  have hh : log R ≤ C * log N := (log_le_iff_le_exp hRp).mpr (Nat.floor_le (exp_pos _).le)
  have hw' : 0 < (W : ℝ) := Nat.cast_pos.mpr hw
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) hRp.ne',
    log_mul (by norm_num) hw'.ne']
  have h₂ : log 2 ≤ log n := by
    linarith only [show 100000000 ≤ log n from h.large, log_two_lt_d9]
  change log N ≤ 999 / 1000 * log n at hcap
  linarith only [hh, h₂, mul_le_mul_of_nonneg_left hcap hC]

theorem induction_step (hb : 0 ≤ B)
    (init : Initial H A) (first : First H B) (last : LastRange D n₀)
    (hC : 0 ≤ C) (hcost : A + B + 10 ^ 27 + max 400 D ≤ C / 1000)
    (h : Frame S) (hn : n₀ ≤ Fintype.card V)
    (ih : Recur V H C) (hr : 1 ≤ R) (ht : H * log (Fintype.card V) ≤ exponent S R) :
    Covers S (radius (Fintype.card V) R C) := by
  let n := Fintype.card V
  have hl : 0 < log n := h.pos
  have hd : 400 ≤ max 400 D := le_max_left _ _
  obtain ⟨W, hw, h₁, hs⟩ := init S h R hr ht
  have hW := hr.trans hw
  rcases hs with hs|hs
  · exact (rad_small h hW hs).mono (radius_cost h hr hW h₁ (by linarith only [hcost, hd, hC, hb]))
  obtain ⟨U, hU, h₂, hstop⟩ := first S h W hW (ht.trans (exp_mono S h.large hw)) hs
  have hu := hW.trans hU
  have h₃ : log U ≤ log R + (A + B) * log n := by linarith only [h₁, h₂]
  rcases hstop with hstop|hstop
  · exact (rad_small h hu hstop).mono (radius_cost h hr hu h₃ (by linarith only [hcost, hd, hC]))
  have ht' : ∃ Y : ℕ, U ≤ Y ∧ 4 * (mark n : ℝ) ≤ exponent S Y ∧
      log Y ≤ log U + (1 + 999 / 1000 * C) * log n := by
    rcases hstop with hstop|hstop
    · exact ⟨U, le_rfl, hstop, le_add_of_nonneg_right (by positivity)⟩
    exact child h hu hC hstop ih
  obtain ⟨Y, hy, hT, h₄⟩ := ht'
  have hY := hu.trans hy
  have hbase := (start_degree n h.large h.logs).2.1
  obtain ⟨Z, hz, h₅, he⟩ := up_to_mark h hY hT (hs.mono (hU.trans hy) le_rfl hbase)
  have hZ := hY.trans hz
  have hc : log Z ≤ log R + (A + B + 1 + 999 / 1000 * C + 10 ^ 26) * log n := by
    linarith only [h₃, h₄, h₅]
  rcases he with small|mix
  · exact (rad_small h hZ small).mono (radius_cost h hr hZ hc (by linarith only [hcost, hd]))
  exact (last S Z hn ⟨h, hZ, hT.trans (exp_mono S h.large hz), mix⟩).mono
    (radius_cost h hr hZ hc (by linarith only [hcost, le_max_right (400 : ℝ) D]))

end
end PolyDiam

end

-- PolyVolume
section

/-! # Polynomial volume-to-diameter induction -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {H C D : ℝ} {n₀ : ℕ}

/-- The uniform condition on volume used in the poly diam argument. -/
def Volume (H C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    Hexagon.Ready S → ∀ R : ℕ, 1 ≤ R → H * log n ≤ exponent S R →
      Covers S (radius n R C)

theorem all_degrees (last : LastRange D n₀)
    (hH : exp (exp 100000) ≤ H) (hH' : 10 ^ 66 + (n₀ : ℝ) < H)
    (hC : 0 ≤ C)
    (hcost : Hexagon.Start.cost Hexagon.Start.startConstant + 10 ^ 28 + 10 ^ 27 + max 400 D ≤
        C / 1000) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
      Fintype.card V = n → (∀ g ∈ S, g⁻¹ ∈ S) → Nine S → 9 ≤ n → ∀ R : ℕ, 1 ≤ R →
        H * log n ≤ exponent S R → Covers S (radius n R C) := by
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro V _ _ S he hs h9 hn R hr ht
  subst n
  have hu := exp_upper S R hn
  obtain ⟨hL, ha', hb, _, _⟩ := start_size _ H _ hn hH ht hu
  have hge : H ≤ (Fintype.card V : ℝ) :=
    (le_mul_of_one_le_right (by linarith only [hb]) (by linarith only [hL])).trans (ht.trans hu)
  have hbig : 10 ^ 16 ≤ Fintype.card V := by
    exact_mod_cast (show (10 : ℝ) ^ 16 ≤ Fintype.card V by linarith only [hb, hge])
  have h₀ : n₀ ≤ Fintype.card V :=
    Nat.cast_le (α:=ℝ) |>.mp (by linarith only [hH', hge])
  have hA : (10 : ℝ) ^ 66 < H := by linarith only [hH', Nat.cast_nonneg (α:=ℝ) n₀]
  have init : Initial H (Hexagon.Start.cost Hexagon.Start.startConstant) :=
    Hexagon.Start.initial Hexagon.lemma_two hA Hexagon.Start.constant_ge
  refine induction_step (by norm_num) init (first_range hb) last hC hcost
    ⟨hs, h9, hbig, hL, ha'⟩ h₀ ?_ hr ht
  intro Y P hy hlt hP hy' ht'
  have hh := ih Y.card hlt P (Fintype.card_coe Y) hP hy' hy 1 le_rfl ht'
  simpa only [radius, Nat.cast_one, one_mul] using hh

theorem volume (last : LastRange D n₀) :
    ∃ H C : ℝ, 0 < H ∧ 0 ≤ C ∧ Volume H C := by
  let H := max (exp (exp 100000)) (10 ^ 66 + (n₀ : ℝ) + 1)
  let K := Hexagon.Start.cost Hexagon.Start.startConstant + 10 ^ 28 + 10 ^ 27 + max 400 D
  have hA := Hexagon.Start.cost_ge Hexagon.Start.constant_ge
  have hK : 0 ≤ K := by unfold K; linarith only [hA, le_max_left (400 : ℝ) D]
  have hH : exp (exp 100000) ≤ H := le_max_left _ _
  have hH' : 10 ^ 66 + (n₀ : ℝ) < H := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hC : 0 ≤ 1000 * K := by positivity
  refine ⟨H, 1000 * K, (exp_pos _).trans_le hH, hC,?_⟩
  intro X _ _ S n h R hr ht
  exact all_degrees last hH hH' hC (by unfold K; linarith) n S rfl h.symm h.nine
    (le_trans (by decide) h.degree) R hr ht

end
end PolyDiam

end

-- PolyScale
section

/-! # The initial word ball and bounded degrees -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree Seventeen
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

open scoped Pointwise

variable {b N : ℕ} {C A : ℝ}

theorem finite_cost (hn : 3 ≤ n) (h : n ≤ N) (hc : 2 * (N.factorial : ℝ) ≤ C) :
    n.factorial ≤ ⌊(n : ℝ) ^ C⌋₊ := by
  have hl := (positive_logs hn).1
  have hp : 0 ≤ C := by linarith only [hc, Nat.cast_nonneg (α:=ℝ) N.factorial]
  have h₃ : (n.factorial : ℝ) ≤ N.factorial := Nat.cast_le.mpr (Nat.factorial_le h)
  apply Nat.le_floor
  rw [rpow_def_of_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr (by omega))]
  linarith only [hc, h₃, hp, le_mul_of_one_le_left hp hl.le, add_one_le_exp (log n * C)]

theorem power_cost (hn : 1 ≤ n) (hc : (b : ℝ) ≤ C) : n ^ b ≤ ⌊(n : ℝ) ^ C⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc

theorem mixed_cost (hn : 1 ≤ n) (hc : (b : ℝ) + A ≤ C) :
    radius n (n ^ b) A ≤ ⌊(n : ℝ) ^ C⌋₊ := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply Nat.floor_mono
  rw [Nat.cast_pow, ← Real.rpow_natCast, mul_comm A, ← rpow_def_of_pos hp, ← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc

theorem one_scale {H A C : ℝ} {b j d : ℕ}
    (hshort : ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Finset (Perm X)},
      Hexagon.Ready T → ∀ {R : ℕ}, 1 ≤ R → Hexagon.Small T R →
        Diameter.Covers T (R * (Fintype.card X) ^ 400))
    (hp : 0 < H) (hv : Volume H A) (ho : LargeOrder (2 * H + 2) j d)
    (hb : BoundedOrder H b d)
    (c₁ : ((b * 40 : ℕ) : ℝ) ≤ C) (c₂ : (b : ℝ) + A ≤ C)
    (c₃ : ((b + j + 400 : ℕ) : ℝ) ≤ C) (c₄ : ((b + j : ℕ) : ℝ) + A ≤ C)
    {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : Hexagon.Ready S) (hd : d ≤ Fintype.card V)
    (hx : 2 * H + 3 ≤ log (Fintype.card V)) :
    Covers S ⌊(Fintype.card V : ℝ) ^ C⌋₊ := by
  let n := Fintype.card V
  have hn : 1 ≤ n := (by decide : 1 ≤ 10 ^ 16).trans h.degree
  have hr : 1 ≤ n ^ b := one_le_pow₀ hn
  by_cases cover : Covers S ((n ^ b) ^ 40)
  · rw [← pow_mul] at cover
    exact cover.mono (power_cost hn c₁)
  by_cases bound : ∀ g ∈ ball S (n ^ b), orderOf g ≤ n ^ 2
  · have hm : H * log n ≤ exponent S (n ^ b) := by
      have hlog : 0 < log n := by linarith only [show 100000000 ≤ log n from h.large]
      apply (le_div_iff₀ hlog).mpr
      rw [mul_assoc,← sq]
      exact hb S hd h cover bound
    exact (hv S h _ hr hm).mono (mixed_cost hn c₂)
  push Not at bound
  obtain ⟨g, hg, hl⟩ := bound
  have result : Small S (n ^ b * n ^ j) ∨ Routes S ⌈(2 * H + 2) * log n⌉₊ (n ^ b * n ^ j) :=
    ho S hd h _ hr g hg hl
  rw [← pow_add] at result
  have hR : 1 ≤ n ^ (b + j) := one_le_pow₀ hn
  rcases result with small|routes
  · have hh := hshort h hR small
    rw [← pow_add] at hh
    exact hh.mono (power_cost hn c₃)
  · have hm := routes_give_volume rfl h hp hx routes
    exact (hv S h _ hR hm).mono (mixed_cost hn c₄)

/-- The existence condition on alt bound used in the poly diam argument. -/
def AltBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
    ∀ S : Finset (Perm V), Subgroup.closure (S : Set (Perm V)) = alternatingGroup V →
      Covers (S ∪ S⁻¹) ⌊(Fintype.card V : ℝ) ^ C⌋₊

theorem diameter_of_inputs {H A : ℝ} {b j d₂ d₃ : ℕ}
    (hshort : ∀ {X : Type} [Fintype X] [DecidableEq X] {T : Finset (Perm X)},
      Hexagon.Ready T → ∀ {R : ℕ}, 1 ≤ R → Hexagon.Small T R →
        Diameter.Covers T (R * (Fintype.card X) ^ 400))
    (hp : 0 < H) (hv : Volume H A) (ho : LargeOrder (2 * H + 2) j d₂)
    (hb : BoundedOrder H b d₃) : AltBound := by
  let d := max d₂ d₃
  let N := max (max d (10 ^ 16)) ⌈exp (max 100000000 (2 * H + 3))⌉₊
  let C := max (2 * (N.factorial : ℝ))
    (max ((b * 40 : ℕ) : ℝ) (max ((b : ℝ) + A)
      (max ((b + j + 400 : ℕ) : ℝ) (((b + j : ℕ) : ℝ) + A))))
  have hC : 2 * (N.factorial : ℝ) ≤ C := le_max_left _ _
  have hC' : 0 < C :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos N))) hC
  refine ⟨C, hC',?_⟩
  intro V _ _ hn S hS
  by_cases hn' : N ≤ Fintype.card V
  · obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn'
    obtain ⟨hd, hbig⟩ := max_le_iff.mp h₁
    have hr := (le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < Fintype.card V) :
      (0 : ℝ) < Fintype.card V)).mpr (Nat.ceil_le.mp h₂)
    obtain ⟨hL, hx⟩ := max_le_iff.mp hr
    obtain ⟨T, hT, hs, hfew, hgen, h9⟩ := generate (by omega) hS
    have h : Hexagon.Ready T := ⟨hs, hgen, hfew, h9, hbig, hL⟩
    have hcost : max ((b * 40 : ℕ) : ℝ) (max ((b : ℝ) + A)
        (max ((b + j + 400 : ℕ) : ℝ) (((b + j : ℕ) : ℝ) + A))) ≤ C := le_max_right _ _
    obtain ⟨c₁, c₂, c₃, c₄⟩ : ((b * 40 : ℕ) : ℝ) ≤ C ∧ (b : ℝ) + A ≤ C ∧
        ((b + j + 400 : ℕ) : ℝ) ≤ C ∧ ((b + j : ℕ) : ℝ) + A ≤ C := by
      simpa only [max_le_iff] using hcost
    apply Covers.subset (S := T) _ hT
    refine one_scale (d:=d) hshort hp hv ?_ ?_ c₁ c₂ c₃ c₄ h hd hx
    · intro X _ _ P n hdn
      exact ho P ((le_max_left _ _).trans hdn)
    · intro X _ _ P n hdn
      exact hb P ((le_max_right _ _).trans hdn)
  · intro g hg
    exact ball_mono (finite_cost hn (le_of_not_ge hn') hC) (factorial_bound hS hg)

/-- The uniform condition `∀ H : ℝ, 0 < H → ∃ b d : ℕ, 1 ≤ b ∧ BoundedOrder H b d`. -/
def InitialBalls : Prop :=
  ∀ H : ℝ, 0 < H → ∃ b d : ℕ, 1 ≤ b ∧ BoundedOrder H b d

theorem alternating {n₀ : ℕ} {D : ℝ} (hb : InitialBalls) (hl : LastRange D n₀) : AltBound := by
  obtain ⟨H, A, hH, _, hv⟩ := volume hl
  obtain ⟨b, d, _, hb⟩ := hb H hH
  obtain ⟨j, d', ho⟩ := HexOrder.large_order (by linarith only [hH] : 0 < 2 * H + 2)
  exact diameter_of_inputs (by
    intro X _ _ T h R hr hs
    exact Hexagon.small_covers h hr hs) hH hv ho hb

end
end PolyDiam

end

-- PolyAuxRadius
section

/-! # Choosing an auxiliary radius by summing the increments -/
namespace PolyDiam
open Real Equiv Diameter WordBall Sixteen Hexagon Hexagon.Induct Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
variable {n R W U k : ℕ} {p : Prob V} {δ : ℝ}

variable {r a : ℝ}

lemma ball_increment (h : Frame S)
    (hg : ((ball S R).card : ℝ) * (Fintype.card V : ℝ) ^ a ≤ ((ball S W).card : ℝ)) :
    exponent S R + a ≤ exponent S W := by
  have h₁ : 0 < ((ball S R).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, one_mem S R⟩)
  have h₂ : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (le_trans (by decide) h.nine_le)
  have hh := log_le_log (mul_pos h₁ (rpow_pos_of_pos h₂ a)) hg
  rw [log_mul h₁.ne' (by positivity), log_rpow h₂] at hh
  unfold exponent
  rw [le_div_iff₀ h.pos, add_mul, div_mul_cancel₀ _ h.pos.ne']
  exact hh

lemma radii_aux (hr : (10 : ℝ) ^ 20 ≤ r) :
    1 + ⌈r ^ 10⌉₊ * 11 ≤ ⌊r ^ 20⌋₊ ∧ r * (4 * r ^ 8) ≤ (⌈r ^ 10⌉₊:ℝ) ∧
    ⌊r ^ 20⌋₊ ≤ ⌈r ^ 40⌉₊ := by
  have hr' : 1 ≤ r := by linarith only [hr]
  have h₁ : r ≤ r ^ 10 := by simpa using pow_le_pow_right₀ hr' (by decide : 1 ≤ 10)
  refine ⟨Nat.le_floor ?_, le_trans ?_ (Nat.le_ceil (r ^ 10)),?_⟩
  · push_cast
    rw [show r ^ 20 = (r ^ 10) ^ 2 by ring]
    nlinarith only [hr, h₁, Nat.ceil_lt_add_one (by positivity : 0 ≤ r ^ 10)]
  · rw [show r * (4 * r ^ 8) = 4 * r ^ 9 by ring, pow_succ r 9]
    rw [mul_comm (r ^ 9)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity)
  · exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (by positivity : 0 ≤ r ^ 20)).trans
      ((pow_le_pow_right₀ hr' (by decide : 20 ≤ 40)).trans (Nat.le_ceil _)))

theorem select_radius (h : Frame S) (hp : 0 ≤ exponent S W) (hr : (10 : ℝ) ^ 20 ≤ r) :
    r * exponent S W ≤ exponent S (⌈r ^ 40⌉₊ * W) ∨
    ∃ R, W ≤ R ∧ (R : ℝ) ≤ r ^ 20 * W ∧
      ((ball S (R + 11 * W)).card : ℝ) ≤
        ((ball S R).card : ℝ) * (Fintype.card V : ℝ) ^ (exponent S W / (4 * r ^ 8)) := by
  apply or_iff_not_imp_right.mpr
  intro he
  push Not at he
  have hr' : 0 < r := by linarith only [hr]
  obtain ⟨h₁, h₂, h₃⟩ := radii_aux hr
  let a := exponent S W / (4 * r ^ 8)
  let B (l : ℕ) := (1 + l * 11) * W
  have hl (l : ℕ) (hm : l ≤ ⌈r ^ 10⌉₊) : B l ≤ ⌊r ^ 20⌋₊ * W :=
    Nat.mul_le_mul_right _ (le_trans (by omega) h₁)
  have hh (l : ℕ) (hm : l ≤ ⌈r ^ 10⌉₊) :
      exponent S W + l * a ≤ exponent S (B l) := by
    induction l with
    | zero => simp [B]
    | succ l ih =>
      have hm' := Nat.le_of_succ_le hm
      have hR : (B l : ℝ) ≤ r ^ 20 * W := by
        have hh := Nat.cast_le (α:=ℝ) |>.mpr (hl l hm')
        rw [Nat.cast_mul ⌊r ^ 20⌋₊ W] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ r ^ 20))
          (Nat.cast_nonneg (α := ℝ) W))
      have hW : W ≤ B l := Nat.le_mul_of_pos_left _ (by omega)
      have hl' := ball_increment h (he _ hW hR).le
      change exponent S (B l) + a ≤ exponent S (B l + 11 * W) at hl'
      rw [show B (l + 1) = B l + 11 * W by unfold B; ring, Nat.cast_succ]
      linarith only [ih hm', hl']
  have hz := (hh _ le_rfl).trans (exp_mono S h.large
    ((hl _ le_rfl).trans (Nat.mul_le_mul_right W h₃)))
  refine le_trans ?_ hz
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a by unfold a; positivity)
  rw [show r * (4 * r ^ 8) * a = r * exponent S W by unfold a; field_simp] at h₄
  exact h₄.trans (le_add_of_nonneg_left hp)

end
end PolyDiam

end

end BabaiDiameter

namespace BabaiDiameter

-- PolyWalkStage
section

/-! # Rotation removal with only a total variance lower bound

We retain the estimates of the earlier rotation descent, tracking
the jump bound on the entire alphabet separately. No directional
bound is needed in this part of the argument.
-/
namespace PolyWalk
open RotationWord Hexagon Module Real Finset HexRotation
noncomputable section

/-- The phase data used by `PolyWalk`, carrying `rank`, `nn`, `total`, `jump`, `mean`. -/
structure Phase {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Action J E) (w : J → ℝ) (n P d : ℕ) (u h : ℝ) : Prop where
  rank : finrank ℝ E ≤ d
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ room P 20 (finrank ℝ E)
  variance : 2 / 5 * ((d : ℝ) * (h / 2)) + (finrank ℝ E : ℝ) * h / 10 ≤ ∑ a, w a * ‖A.step a‖ ^ 2
  bounded : ∀ a, ‖A.step a‖ ≤ 5
  powers : ∀ v : List J, v.length ≤ (P ^ 10) ^ 10 →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧
      gap (A.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ E) ∧
      ‖A.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ E)

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ}
    {U : Submodule ℝ E} {B : Action J U} {n P d : ℕ} {u h : ℝ}

theorem Phase.affine_periods (s : Phase A w n P d u h) (hp : 100 ≤ P) :
    A.PowerBound ((P ^ 4) ^ 10) n (error (P ^ 4)) := by
  have hp' : (2 : ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P ^ 4) ^ 10 ≤ (P ^ 10) ^ 10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  have he : error (P ^ 4) = 1 / (P : ℝ) ^ 800 := by rw [error, Nat.cast_pow,← pow_mul]
  intro v hv
  obtain ⟨m, hm, hm', hg, ht⟩ := s.powers v (hv.trans hlen)
  rw [he]
  exact ⟨m, hm, hm', hg.trans (room_le hp' (by decide)), ht.trans (room_le hp' (by decide))⟩

theorem Phase.linear_periods (s : Phase A w n P d u h) (hp : 100 ≤ P) :
    (rotations A).PowerBound ((P ^ 9) ^ 10) n (error (P ^ 9)) := by
  have hp' : (2 : ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hlen : (P ^ 9) ^ 10 ≤ (P ^ 10) ^ 10 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _
  intro v hv
  obtain ⟨m, hm, hm', hg, _⟩ := s.powers v (hv.trans hlen)
  refine ⟨m, hm, hm',?_, by rw [rotations_zero, norm_zero]; exact error_nonneg _⟩
  rw [error, Nat.cast_pow,← pow_mul]
  exact hg.trans (room_le hp' (by decide))

theorem Phase.commuting (s : Phase A w n P d u h) (hp : 100 ≤ P)
    (hn : 2 ≤ n) (hnp : n ≤ P) (v z : List J) (hv : v.length ≤ 4 * P) (hz : z.length ≤ 4 * P)
    (hx : gap (A.rot v) 1 ≤ 1 / 10) (hy : gap (A.rot z) 1 ≤ 1 / 10) :
    gap (A.rot v * A.rot z) (A.rot z * A.rot v) ≤ 1 / (P : ℝ) ^ 1700 := by
  have hp' : (2 : ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have h₁ : (1 : ℝ) ≤ P := by linarith only [hp']
  have hp₁ : 1 ≤ P := by omega
  have hb : n ≤ P ^ 9 := hnp.trans (le_self_pow₀ hp₁ (by decide))
  have hlen : 4 * P ≤ 2 * (P ^ 9) ^ 3 := by
    have h₂ := Nat.mul_le_mul_right P (show 4 ≤ P by omega)
    rw [← pow_mul]
    exact h₂.trans ((sq P).symm.le.trans ((Nat.pow_le_pow_right hp₁ (by decide)).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  have hc := (rotations A).approximate_commute hn hb (s.linear_periods hp) v z
    (hv.trans hlen) (hz.trans hlen) hx hy
  rw [comm_gap, Nat.cast_pow,← pow_mul] at hc
  refine hc.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (P : ℝ) ^ 1700)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h₁ (by decide)

theorem Phase.space (s : Phase A w n P d u h) (geo : Geometry) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1 / log n ≤ h) (hd : (d : ℝ) ≤ 2 / h) (hm : Middle A n P) :
    ∃ (Q : Submodule ℝ E) (c : E), finrank ℝ Q < finrank ℝ E ∧ ‖c‖ ≤ (P : ℝ) ^ 10 ∧
      (∀ a x, ‖Q.starProjection (A.letter a x) - A.letter a (Q.starProjection x)‖ ≤
        1 / (P : ℝ) ^ 1202 * ‖x‖) ∧
      ∀ a, ‖(A.step a + A.letter a c - c) -
        Q.starProjection (A.step a + A.letter a c - c)‖ ≤ 1 / (P : ℝ) ^ 16 := by
  have hp := b.degree.trans b.hD
  have hn := (by decide : 2 ≤ 100).trans b.degree
  have hp' : (2 : ℝ) ≤ P := by exact_mod_cast hn.trans b.hD
  have hd' : d ≤ P := by
    have hh' := (one_div_pos.mpr hl).trans_le hh
    apply Nat.cast_le (α:=ℝ) |>.mp
    have ht : 2 ≤ h * u := by
      have hf := trace_floor (d:=1) b hl hh le_rfl
      rw [Nat.cast_one, one_mul] at hf
      linarith only [hf]
    exact hd.trans ((div_le_iff₀ hh').mpr (by
      linarith only [ht, mul_le_mul_of_nonneg_left b.to_time hh'.le]))
  obtain ⟨v, hv, hlo, hhi⟩ := hm
  have hl' : 2 * P ≤ (P ^ 10) ^ 10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ (hn.trans b.hD)).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨m, hm, hm', hg, _⟩ := s.powers v (hv.trans hl')
  exact geo A hp hn b.hD (s.rank.trans hd') (fun a => (s.jump a).trans b.to_time)
    (s.affine_periods hp) (s.commuting hp hn b.hD) v hv hlo hhi hm hm'
    (hg.trans (room_le hp' (by decide)))

theorem Phase.reduce (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1 / log n ≤ h) (hd : (d : ℝ) ≤ 2 / h)
    (ht : finrank ℝ U < finrank ℝ E) (c : Cut A U B (1 / (P : ℝ) ^ 1200))
    (hv : (∑ a, w a * ‖A.step a‖ ^ 2) ≤ (∑ a, w a * ‖B.step a‖ ^ 2) + h / 10) :
    Phase B w n P d u h := by
  have hp : (2 : ℝ) ≤ P := by linarith only [b.time_large]
  have h₀ := (one_div_pos.mpr hl).trans_le hh
  have hr : (2 : ℝ) ^ (finrank ℝ E) ≤ (P : ℝ) ^ 2 := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((by decide : 0 < 100).trans_le b.degree)
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) s.rank).trans
      ((rank_factor hn hh hl hd).trans (pow_le_pow_left₀ hn.le (Nat.cast_le.mpr b.hD) _))
  refine ⟨ht.le.trans s.rank, s.nn, s.total,?_,?_,?_,?_,?_⟩
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.jump _)
  · have hm := (U.norm_orthogonalProjectionOnto_apply_le
        (∑ a, w a • A.step a)).trans s.mean
    simp only [c.step,← map_smul,← map_sum]
    exact hm.trans ((le_add_of_nonneg_right (by unfold room; positivity)).trans
      (double_room hp ht))
  · have ha : (finrank ℝ U : ℝ) + 1 ≤ (finrank ℝ E : ℝ) := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right ha h₀.le, s.variance, hv]
  · intro a
    rw [c.step]
    exact (U.norm_orthogonalProjectionOnto_apply_le _).trans (s.bounded _)
  · intro v hlen
    obtain ⟨m, hm, hm', hg, hy⟩ := s.powers v hlen
    have hlen' : (repeatWord v m).length ≤ P ^ 102 := by
      rw [repeat_length]
      exact repeat_cost b.hD hm' hlen
    obtain ⟨hg', hy'⟩ := word_errors hp hr b.to_time hlen'
    have he (C : Action J E) : C.rot (repeatWord v m) = C.rot v ^ m := repeat_eval C.letter v m
    rw [← he] at hg
    refine ⟨m, hm, hm',?_,?_⟩
    · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
      exact (c.rotation_bound _ hg).trans
        ((add_le_add hg' le_rfl).trans (double_room hp ht))
    · have hh' := (c.shifted_word b.pos.le s.jump (repeatWord v m)).trans hy'
      have hh'' := (U.norm_orthogonalProjectionOnto_apply_le _).trans hy
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh' hh'').trans (double_room hp ht))

theorem Phase.relations (s : Phase A w n P d u h)
    (hp : (2 : ℝ) ≤ P) (hno : ¬ Middle A n P) : Relations A P (error P) := by
  have h₁ : 1 ≤ P := by exact_mod_cast (le_trans (by norm_num : (1 : ℝ) ≤ 2) hp)
  have h₂ : 2 ≤ P := by exact_mod_cast hp
  have hlen : 2 * P ≤ (P ^ 10) ^ 10 := by
    rw [← pow_mul]
    exact (Nat.mul_le_mul_right _ h₂).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right h₁ (by decide)))
  have hb : A.PowerBound ((P ^ 10) ^ 10) n (1 / (P : ℝ) ^ 800) := by
    intro v hv
    obtain ⟨m, hm, hm', hg, ht⟩ := s.powers v hv
    exact ⟨m, hm, hm', hg.trans (room_le hp (by decide)), ht.trans (room_le hp (by decide))⟩
  intro v hv hg
  have hc : gap (A.rot v) 1 < cutoff n := lt_of_not_ge fun hx => hno ⟨v, hv, hx, hg⟩
  obtain ⟨ha, ht⟩ := A.equation_twenty_eight hb (hv.trans hlen) hc
  refine (add_le_add ha ht).trans ?_
  rw [← add_mul, error,← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h4 : 2 + 2 ≤ (P : ℝ) ^ 2 := (by norm_num : (2 : ℝ) + 2 ≤ 2 ^ 2).trans
    (pow_le_pow_left₀ (by norm_num) hp _)
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (P : ℝ) ^ 200)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hp]) (by decide)

theorem Phase.lower (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1 / log n ≤ h) (hd : (d : ℝ) ≤ 2 / h) (hm : Middle A n P) :
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Phase B w n P d u h := by
  have geo : Geometry := HexRotation.verified_geometry
  obtain ⟨Q, c, hr, hc, hp, hc'⟩ := s.space geo b hl hh hd hm
  have hp' := b.time_large
  have hP := b.time_pos
  obtain ⟨hε, hδ, hγ⟩ := polar_prices hp'
  obtain ⟨B, C⟩ := Polar.make_cut A Q (by positivity) hε hδ hp
  refine ⟨Q, hr, B, s.reduce b hl hh hd hr C ?_⟩
  have h₀ : 1 / (P : ℝ) ≤ h := by
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) b.degree)
    refine (one_div_le_one_div_of_le hl ?_).trans hh
    exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans
      (Nat.cast_le.mpr b.hD))
  have hβ := s.mean.trans (room_le (by linarith only [hp']) (by decide : 16 ≤ 20))
  have ha (a : J) : ‖remainder Q (A.step a) - remainder Q c‖ ≤
      ‖remainder Q c‖ + (1 / (P : ℝ) ^ 16 + 1 / (P : ℝ) ^ 16) := by
    have hv := (hp a c).trans ((mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ 1 / (P : ℝ) ^ 1202)).trans hγ)
    exact affine_remainder Q c (A.step a) (A.letter a) hv (hc' a)
  have hvar := mean_energy Q c A.step w (by positivity) hc s.nn s.total hβ ha
  simp only [C.step]
  exact hvar.trans (add_le_add le_rfl (energy_price hp' h₀))

theorem Phase.terminal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} (s : Phase A w n P d u h) (b : Budget n P u)
    (hl : 0 < log n) (hh : 1 / log n ≤ h) (hd : (d : ℝ) ≤ 2 / h)
    (Z : Prop)
    (finish : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (B : Action J F), Phase B w n P d u h →
      Relations B P (error P) → Z) : Z := by
  by_cases hm : Middle A n P
  · obtain ⟨U, hr, B, s'⟩ := s.lower b hl hh hd hm
    exact Phase.terminal s' b hl hh hd Z finish
  exact finish A s (s.relations (by linarith only [b.time_large]) hm)
termination_by finrank ℝ E
decreasing_by exact hr

end
end PolyWalk

end

-- PolyWalkStop
section

/-! # Stopping on first exit

An increment law may have a few very large jumps. Stopping at distance N
or after N² letters gives a displacement bounded by 2N with mean square
at least N²/2. This only uses a finite averaging recursion.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) (N : ℕ)

/-- The advance given by `if ‖A.shift u‖ < N then u ++ [a] else u`. -/
def advance (u : List J) (a : J) : List J :=
  if ‖A.shift u‖ < N then u ++ [a] else u

/-- The stop data in the poly walk construction. -/
def stop : ∀ j : ℕ, (Fin j → J) → List J
  | 0, _ => []
  | j + 1, q => advance A N (stop j (fun i => q i.castSucc)) (q (Fin.last j))

lemma stop_extend {j : ℕ} (q : Fin j → J) (a : J) :
    stop A N (j + 1) (extend q a) = advance A N (stop A N j q) a := by
  rw [stop]
  simp only [extend, Fin.snoc_castSucc, Fin.snoc_last]

lemma advance_shift (u : List J) (a : J) :
    A.shift (advance A N u a) =
      A.shift u + if ‖A.shift u‖ < N then A.rot u (A.step a) else 0 := by
  unfold advance
  split
  · rw [Action.shift_append, Action.shift, Action.shift, map_zero, add_zero]
  · rw [add_zero]

lemma stop_size (hb : ∀ a, ‖A.step a‖ ≤ N) (j : ℕ) (q : Fin j → J) :
    (stop A N j q).length ≤ j ∧ ‖A.shift (stop A N j q)‖ ≤ 2 * N := by
  induction j with
  | zero => simp [stop, Action.shift]
  | succ j ih =>
    obtain ⟨⟨a, q⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j + 1) => J)).surjective q
    change (stop A N (j + 1) (extend q a)).length ≤ _ ∧
      ‖A.shift (stop A N (j + 1) (extend q a))‖ ≤ _
    rw [stop_extend, advance_shift]
    obtain ⟨hl, hu⟩ := ih q
    unfold advance
    split
    · rename_i h
      refine ⟨by simp [hl], (norm_add_le _ _).trans ?_⟩
      rw [LinearIsometryEquiv.norm_map]
      linarith only [hb a, h]
    · exact ⟨by omega, by rwa [add_zero]⟩

variable [Fintype J] (w : J → ℝ) {ε : ℝ}

theorem average_extend {j : ℕ} (f : (Fin (j + 1) → J) → E) :
    (∑ q, trials w q • f q) =
      ∑ q : Fin j → J, trials w q • ∑ a, w a • f (extend q a) := by
  let e := Fin.snocEquiv (fun _ : Fin (j + 1) => J)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun q _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun a _ => ?_
  change trials w (extend q a) • f (extend q a) = _
  rw [weight_extend, smul_smul]

theorem stop_mean (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (j : ℕ) :
    ‖∑ q, trials w q • A.shift (stop A N j q)‖ ≤ j * ε := by
  induction j with
  | zero => simp [stop, Action.shift]
  | succ j ih =>
    rw [average_extend w (fun q => A.shift (stop A N (j + 1) q)), Nat.cast_succ, add_mul, one_mul]
    simp_rw [stop_extend, advance_shift, smul_add, sum_add_distrib]
    simp only [← sum_smul, ht, one_smul, smul_add, sum_add_distrib]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    refine Walk.Model.mean_bound_aux _ _ (trials_nn w hw) (trials_total w ht) ?_
    intro q
    by_cases h : ‖A.shift (stop A N j q)‖ < N
    · simp only [h,↓reduceIte,← map_smul,← map_sum, LinearIsometryEquiv.norm_map]
      exact hm
    · simp only [h,↓reduceIte, smul_zero, sum_const_zero, norm_zero]
      exact (norm_nonneg _).trans hm

theorem advance_second (hn : 1 ≤ N) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (he : 2 * (N : ℝ) * ε ≤ 1)
    (hv : (∑ a, w a * ‖A.step a‖ ^ 2) = 2) (u : List J) :
    ‖A.shift u‖ ^ 2 + 1 - ‖A.shift u‖ ^ 2 / (N : ℝ) ^ 2 ≤
      ∑ a, w a * ‖A.shift (advance A N u a)‖ ^ 2 := by
  by_cases h : ‖A.shift u‖ < N
  · let x := (A.rot u).symm (A.shift u)
    have hx : ‖x‖ ≤ N := (LinearIsometryEquiv.norm_map _ _).le.trans h.le
    have hi : -((N : ℝ) * ε) ≤ ⟪x,∑ a, w a • A.step a⟫ :=
      (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) (Nat.cast_nonneg _))).trans
        (abs_le.mp (abs_real_inner_le_norm _ _)).1
    have ha (a : J) : w a * ‖A.shift (advance A N u a)‖ ^ 2 =
        w a * ‖A.shift u‖ ^ 2 + 2*⟪x, w a • A.step a⟫ + w a * ‖A.step a‖ ^ 2 := by
      have hj : ⟪x, A.step a⟫ = ⟪A.shift u, A.rot u (A.step a)⟫ := by
        rw [← (A.rot u).inner_map_map]
        simp only [x, LinearIsometryEquiv.apply_symm_apply]
      rw [advance_shift, ite_eq_left h, norm_add_sq_real, LinearIsometryEquiv.norm_map,
        real_inner_smul_right, hj]
      ring
    simp only [ha, sum_add_distrib,← sum_mul,← mul_sum,← inner_sum, ht, hv]
    linarith only [he, hi, show 0 ≤ ‖A.shift u‖ ^ 2 / (N : ℝ) ^ 2 by positivity]
  · simp only [advance, h,↓reduceIte,← sum_mul, ht, one_mul]
    have hl := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) (le_of_not_gt h) 2
    have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hn)
    have hd := (one_le_div (by positivity : 0 < (N : ℝ) ^ 2)).mpr hl
    linarith only [hd]

theorem stop_second (hn : 1 ≤ N) (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ ε) (he : 2 * (N : ℝ) * ε ≤ 1)
    (hv : (∑ a, w a * ‖A.step a‖ ^ 2) = 2) (j : ℕ) (hj : j ≤ N ^ 2) :
    (j : ℝ) / 2 ≤ ∑ q, trials w q * ‖A.shift (stop A N j q)‖ ^ 2 := by
  induction j with
  | zero => simp [stop, Action.shift]
  | succ j ih =>
    let f := fun q => ‖A.shift (stop A N j q)‖ ^ 2
    rw [condition_last w (fun q => ‖A.shift (stop A N (j + 1) q)‖ ^ 2)]
    simp only [stop_extend]
    refine le_trans ?_ (sum_le_sum (s:=univ) fun q _ =>
      mul_le_mul_of_nonneg_left (advance_second A N w hn ht hm he hv (stop A N j q))
        (trials_nn w hw q))
    let e := ∑ q, trials w q * f q
    simp only [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib,← mul_div_assoc,
      ← sum_div, trials_total w ht, Nat.cast_succ]
    change ((j : ℝ) + 1) / 2 ≤ e + 1-e / (N : ℝ) ^ 2
    have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast hn
    have h₂ : (j : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (show j ≤ N ^ 2 by omega)
    have hi : (j : ℝ) / 2 ≤ e := ih (by omega)
    apply le_sub_iff_add_le.mpr
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)]
    linarith only [mul_nonneg (sub_nonneg.mpr hi)
      (sub_nonneg.mpr (one_le_pow₀ h₁ (n:=2))), h₂]

end
end PolyWalk

end

-- PolyWalkLaw
section

/-! # The finite affine laws used in the induction

The parameter r controls the number of labels, not necessarily the
dimension. The scale n may change after the induction step.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

/-- The size given by `2 ^ (100 * r)`. -/
def size (r : ℕ) : ℕ := 2 ^ (100 * r)
/-- The child given by `2 * r / 1000000000000`. -/
def child (r : ℕ) := 2 * r / 1000000000000
/-- The power given by `r / 1000000000000000`. -/
def power (r : ℕ) := r / 1000000000000000
/-- The horizon given by `n ^ 1000000000000000000`. -/
def horizon (n : ℕ) := n ^ 1000000000000000000
/-- The span time given by `n ^ 10000000000000000`. -/
def spanTime (n : ℕ) := n ^ 10000000000000000
/-- The observation given by `n ^ 100000000000`. -/
def observation (n : ℕ) := n ^ 100000000000
/-- The defect scale given by `n ^ 1000000000000`. -/
def defectScale (n : ℕ) := n ^ 1000000000000

/-- The scale data used by `PolyWalk`, carrying `high`, `eq`. -/
structure Scale (r n : ℕ) : Prop where
  high : 2000000000000000 ≤ r
  eq : n = size r

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r n : ℕ}

/-- The existence condition on labelled used in the poly walk argument. -/
def Labelled (A : Action J E) (r n : ℕ) : Prop :=
  ∃ c : {v : List J // v.length ≤ horizon n} → Fin (128 ^ (r ^ 2)), ∀ u v,
    c u = c v → ‖A.shift u.val - A.shift v.val‖ ≤ 1

/-- The packet data used by `PolyWalk`, carrying `nn`, `total`, `jumps`, `drift`, `second`. -/
structure Packet [Fintype J] (A : Action J E) (w : J → ℝ) (r n : ℕ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jumps : ∀ a, ‖A.step a‖ ≤ n
  drift : ‖∑ a, w a • A.step a‖ ≤ 1 / (horizon n : ℝ)
  second : (∑ a, w a * ‖A.step a‖ ^ 2) = 2
  periods : A.PowerBound (horizon n) n (1 / (horizon n : ℝ))
  labels : Labelled A r n

/-- The block step given by `c • A.shift (f a)`. -/
def blockStep (A : Action J E) (f : I → List J) (c : ℝ) (a : I) := c • A.shift (f a)
/-- The block rot given by `A.rot (f a)`. -/
def blockRot (A : Action J E) (f : I → List J) (a : I) := A.rot (f a)

/-- The brief data used by `PolyWalk`, carrying `nn`, `total`, `pos`, `unit`, `short`. -/
structure Brief [Fintype I] (A : Action J E) (n : ℕ) (w : I → ℝ) (f : I → List J)
    (c : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  pos : 0 ≤ c
  unit : c ≤ 1
  short : ∀ i, (f i).length ≤ n ^ 2
  jumps : ∀ i, ‖blockStep A f c i‖ ≤ 4
  drift : ‖∑ i, w i • blockStep A f c i‖ ≤ 1 / (spanTime n : ℝ) ^ 30
  second : (∑ i, w i * ‖blockStep A f c i‖ ^ 2) = 2

lemma renormalize {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) (h : 2 ≤ b ^ 2 * z) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ b ∧ c ^ 2 * z = 2 := by
  refine ⟨√(2 / z), by positivity,?_,?_⟩
  · exact (sqrt_le_iff.mpr ⟨hb, (div_le_iff₀ hz).mpr h⟩)
  · rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hz.ne']

lemma scaled_second [Fintype I] (w : I → ℝ) (b : I → E) (c : ℝ) :
    (∑ i, w i * ‖c • b i‖ ^ 2) = c ^ 2 * (∑ i, w i * ‖b i‖ ^ 2) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

lemma scaled_mean [Fintype I] (w : I → ℝ) (b : I → E) {c : ℝ} (hc : 0 ≤ c) :
    ‖∑ i, w i • c • b i‖ = c*‖∑ i, w i • b i‖ := by
  rw [show (∑ i, w i • c • b i) = c • (∑ i, w i • b i) from by
    rw [smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

lemma span_pos (hn : 1 ≤ n) : 0 < (spanTime n : ℝ) := by
  unfold spanTime
  positivity

lemma horizon_pos (hn : 1 ≤ n) : 0 < (horizon n : ℝ) := by
  unfold horizon
  positivity

lemma stop_prices (hn : 2 ≤ n) :
    2 * (n : ℝ) * (1 / (horizon n : ℝ)) ≤ 1 ∧
    ((n : ℝ) ^ 2) * (1 / (horizon n : ℝ)) ≤ 1 / (spanTime n : ℝ) ^ 30 := by
  have hn₀ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hh := horizon_pos (by omega : 1 ≤ n)
  have ht := span_pos (by omega : 1 ≤ n)
  constructor
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ hh, one_mul, horizon, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right hn₀ (Nat.cast_nonneg _)).trans
      ((sq _).symm.le.trans (pow_le_pow_right₀ hn₁ (by decide)))
  · rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hh (pow_pos ht 30), one_mul]
    rw [horizon, spanTime, Nat.cast_pow, Nat.cast_pow,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hn₁ (by decide)

variable [Fintype J] {A : Action J E} {w : J → ℝ}

theorem Packet.brief (l : Packet A w r n) (hn : 2 ≤ n) :
    ∃ c, Brief A n (trials w) (stop A n (n ^ 2)) c := by
  have hn₀ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ n := by omega
  let z := ∑ q, trials w q * ‖A.shift (stop A n (n ^ 2) q)‖ ^ 2
  obtain ⟨h₁, h₂⟩ := stop_prices hn
  have hl : (n : ℝ) ^ 2 / 2 ≤ z := by
    simpa only [Nat.cast_pow] using
      (stop_second A n w hn' l.nn l.total l.drift h₁ l.second (n ^ 2) le_rfl)
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have hm : 2 ≤ (2 / (n : ℝ)) ^ 2 * z := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hl]
  obtain ⟨c, hc, hc', he⟩ := renormalize (by positivity) hz hm
  have hu := hc'.trans ((div_le_one (by positivity : 0 < (n : ℝ))).mpr hn₀)
  have hb := stop_size A n l.jumps (n ^ 2)
  refine ⟨c, trials_nn _ l.nn, trials_total _ l.total, hc, hu, fun i => (hb i).1,?_,?_,?_⟩
  · intro i
    rw [blockStep, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    refine (mul_le_mul hc' (hb i).2 (norm_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith
  · unfold blockStep
    rw [scaled_mean _ _ hc]
    refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      ((stop_mean A n w l.nn l.total l.drift (n ^ 2)).trans ?_)
    rw [Nat.cast_pow]
    exact h₂
  · unfold blockStep
    rw [scaled_second]
    exact he

end
end PolyWalk

end

-- PolyWalkSamples
section

/-! # Moments of a centred walk

Prepend each fresh letter. In this order the covariance recursion is
an exact sum of positive terms and no auxiliary operator on matrices
is needed.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The numerical draw used in the poly walk estimate. -/
def draw (U : I → Rot E) (Y : I → E) : ∀ j : ℕ, (Fin j → I) → E
  := Nat.rec (motive := fun j => (Fin j → I) → E) (fun _ => 0) fun j prev q =>
    Y (q (Fin.last j)) + U (q (Fin.last j)) (prev (fun i => q i.castSucc))

variable (U : I → Rot E) (Y : I → E)

lemma draw_extend {j : ℕ} (q : Fin j → I) (a : I) :
    draw U Y (j + 1) (extend q a) = Y a + U a (draw U Y j q) := by
  change Y ((extend q a) (Fin.last j)) + U ((extend q a) (Fin.last j))
    (draw U Y j (fun i => extend q a i.castSucc)) = _
  simp only [extend, Fin.snoc_castSucc, Fin.snoc_last]

lemma draw_bound {B : ℝ} (hb : ∀ i, ‖Y i‖ ≤ B) (j : ℕ) (q : Fin j → I) :
    ‖draw U Y j q‖ ≤ j * B := by
  induction j with
  | zero => simp [draw]
  | succ j ih =>
    obtain ⟨⟨a, q⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j + 1) => I)).surjective q
    change ‖draw U Y (j + 1) (extend q a)‖ ≤ _
    rw [draw_extend, Nat.cast_succ, add_mul, one_mul, add_comm ((j : ℝ) * B)]
    refine (norm_add_le _ _).trans (add_le_add (hb _) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact ih _

variable [Fintype I] (w : I → ℝ)

/-- The centered given by `f a - ∑ b, w b • f b`. -/
def centered (w : I → ℝ) (f : I → E) (a : I) := f a - ∑ b, w b • f b

lemma centered_zero (ht : ∑ i, w i = 1) (f : I → E) :
    ∑ i, w i • centered w f i = 0 := by
  simp only [centered, smul_sub, sum_sub_distrib,← sum_smul, ht, one_smul, sub_self]

lemma centered_energy (ht : ∑ i, w i = 1) (f : I → E) (Q : E →ₗ[ℝ] E) :
    (∑ i, w i * ‖Q (centered w f i)‖ ^ 2) =
      (∑ i, w i * ‖Q (f i)‖ ^ 2) - ‖Q (∑ i, w i • f i)‖ ^ 2 := by
  let b := ∑ i, w i • f i
  have he (i : I) : w i * ‖Q (centered w f i)‖ ^ 2 =
      w i * ‖Q (f i)‖ ^ 2 + w i * ‖Q b‖ ^ 2 - 2*⟪Q (w i • f i), Q b⟫ := by
    unfold centered
    rw [map_sub, norm_sub_sq_real, map_smul, real_inner_smul_left]
    unfold b
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib,← sum_mul, ht, one_mul,
    ← mul_sum,← sum_inner,← map_sum]
  unfold b
  rw [real_inner_self_eq_norm_sq]
  ring

lemma draw_mean (_ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (j : ℕ) :
    (∑ q, trials w q • draw U Y j q) = 0 := by
  induction j with
  | zero => simp [draw]
  | succ j ih =>
    rw [average_extend w (draw U Y (j + 1))]
    simp only [draw_extend, smul_add, sum_add_distrib, hm,
      zero_add, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    simp_rw [smul_comm _ (w a),← map_smul]
    rw [← map_sum,← smul_sum, ih, smul_zero, map_zero]

/-- The sum over `q` of `trials w q * ‖Q (draw U Y j q)‖ ^ 2`. -/
def V (j : ℕ) (Q : E →ₗ[ℝ] E) := ∑ q, trials w q * ‖Q (draw U Y j q)‖ ^ 2

/-- The sum over `a` of `w a * ‖Q (Y a)‖ ^ 2`. -/
def K (Q : E →ₗ[ℝ] E) := ∑ a, w a * ‖Q (Y a)‖ ^ 2
/-- The after given by `Q.comp (U a).toLinearEquiv.toLinearMap`. -/
def after (Q : E →ₗ[ℝ] E) (a : I) := Q.comp (U a).toLinearEquiv.toLinearMap

lemma V_zero (Q : E →ₗ[ℝ] E) : V U Y w 0 Q = 0 := by simp [V, draw]

lemma V_succ (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0)
    (j : ℕ) (Q : E →ₗ[ℝ] E) :
    V U Y w (j + 1) Q = K Y w Q + ∑ a, w a * V U Y w j (after U Q a) := by
  have he (q : Fin j → I) (a : I) :
      trials w q * ‖Q (draw U Y (j + 1) (extend q a))‖ ^ 2 =
        trials w q * ‖Q (Y a)‖ ^ 2 + trials w q * ‖after U Q a (draw U Y j q)‖ ^ 2 +
        2*⟪Q (Y a), after U Q a (trials w q • draw U Y j q)⟫ := by
    rw [draw_extend, map_add, norm_add_sq_real, map_smul, real_inner_smul_right]
    change _ = trials w q * ‖Q (Y a)‖ ^ 2 + trials w q * ‖Q (U a (draw U Y j q))‖ ^ 2 +
        2 * (trials w q * ⟪Q (Y a), Q (U a (draw U Y j q))⟫)
    ring
  rw [V, condition_last w (fun q => ‖Q (draw U Y (j + 1) q)‖ ^ 2)]
  simp_rw [mul_sum]
  rw [sum_comm, K,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mul_left_comm _ (w a), he]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib,← mul_sum,← inner_sum,← map_sum,
    draw_mean U Y w ht hm, map_zero, inner_zero_right, mul_zero, add_zero,← sum_mul,
    trials_total _ ht, one_mul, mul_add]
  rfl

lemma V_mono (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (Q : E →ₗ[ℝ] E) : Monotone (fun j => V U Y w j Q) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j generalizing Q with
  | zero =>
    rw [V_zero]
    exact sum_nonneg fun q _ => mul_nonneg (trials_nn w hw q) (sq_nonneg _)
  | succ j ih =>
    rw [V_succ U Y w ht hm (j + 1), V_succ U Y w ht hm j Q]
    exact add_le_add le_rfl (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ih _) (hw a))

lemma V_norm (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (j : ℕ) :
    V U Y w j LinearMap.id = j * ∑ i, w i * ‖Y i‖ ^ 2 := by
  induction j with
  | zero => simp [V_zero]
  | succ j ih =>
    have he (a : I) : V U Y w j (after U LinearMap.id a) =
        V U Y w j LinearMap.id := by
      simp [V, after]
    rw [V_succ U Y w ht hm]
    simp only [he,← sum_mul, ht, one_mul, ih, K, LinearMap.id_apply, Nat.cast_succ]
    ring

end
end PolyWalk

end

-- PolyWalkMoment
section

/-! # Uniformly mixing positive block lengths

For S the sum of the covariance tests at lengths 1 through t, the
identity S = tK + TS − TV_t gives both the retained energy and a
bound for the defect. Only monotonicity of the individual tests is
used to compare TV_t with TS/t.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : I → Rot E) (Y : I → E) (w : I → ℝ)
  {t : ℕ} {h : ℝ}

/-- The sum over `i ∈ range t` of `V U Y w (i + 1) Q`. -/
def momentSum (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  ∑ i ∈ range t, V U Y w (i + 1) Q

/-- The moment given by `momentSum U Y w t Q / (2 * (t : ℝ) ^ 2)`. -/
def moment (t : ℕ) (Q : E →ₗ[ℝ] E) :=
  momentSum U Y w t Q / (2 * (t : ℝ) ^ 2)

lemma momentSum_trace (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (t : ℕ) :
    momentSum U Y w t LinearMap.id = (t : ℝ) * (t + 1) / 2 * ∑ i, w i * ‖Y i‖ ^ 2 := by
  unfold momentSum
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, V_norm U Y w ht hm, Nat.cast_succ]
    ring

lemma momentSum_shift (Q : E →ₗ[ℝ] E) (t : ℕ) :
    ∑ j ∈ range t, V U Y w j Q = momentSum U Y w t Q - V U Y w t Q := by
  apply eq_sub_iff_add_eq.mpr
  rw [← sum_range_succ, sum_range_succ', V_zero, add_zero]
  rfl

lemma momentSum_eq (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0)
    (Q : E →ₗ[ℝ] E) (t : ℕ) :
    momentSum U Y w t Q = (t : ℝ) * K Y w Q +
      (∑ a, w a * momentSum U Y w t (after U Q a)) -
      ∑ a, w a * V U Y w t (after U Q a) := by
  unfold momentSum
  simp_rw [V_succ U Y w ht hm]
  conv_lhs =>
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    arg 2
    rw [sum_comm]
  rw [add_sub_assoc]
  congr 1
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, momentSum_shift, mul_sub]
  simp only [momentSum, V_succ U Y w ht hm]

lemma momentSum_end (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (Q : E →ₗ[ℝ] E) (t : ℕ) :
    momentSum U Y w t Q ≤ (t : ℝ) * V U Y w t Q := by
  refine (sum_le_sum (s:=range t) (fun i hi =>
    V_mono U Y w hw ht hm Q (show i + 1 ≤ t from mem_range.mp hi))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

lemma weighted_after (t : ℕ) (Q : E →ₗ[ℝ] E) :
    (∑ a, w a * moment U Y w t (after U Q a)) =
    (∑ a, w a * momentSum U Y w t (after U Q a)) / (2 * (t : ℝ) ^ 2) := by
  simp only [moment,← mul_div_assoc,← sum_div]

lemma moment_test (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t)
    (Q : E →ₗ[ℝ] E)
    (hx : (∑ a, w a * moment U Y w t (after U Q a)) ≤ moment U Y w t Q) :
    2 * moment U Y w t Q ≤ K Y w Q ∧
    2 * t * (moment U Y w t Q - ∑ a, w a * moment U Y w t (after U Q a)) ≤ K Y w Q := by
  have hp₀ : (1 : ℝ) ≤ t := by exact_mod_cast hp
  have hp' := zero_lt_one.trans_le hp₀
  let s := momentSum U Y w t Q
  let a := ∑ i, w i * momentSum U Y w t (after U Q i)
  let b := ∑ i, w i * V U Y w t (after U Q i)
  have h₁ : a ≤ s := by
    rw [weighted_after, moment, div_le_div_iff_of_pos_right (by positivity)] at hx
    exact hx
  have h₂ : s = t * K Y w Q + a - b := momentSum_eq U Y w ht hm Q t
  have h₃ : a ≤ t * b := by
    unfold b
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (momentSum_end U Y w hw ht hm _ t) (hw i)
  have hb : 0 ≤ b := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sum_nonneg fun q _ => mul_nonneg (trials_nn w hw q) (sq_nonneg _))
  rw [weighted_after, moment]
  change 2 * (s / (2 * (t : ℝ) ^ 2)) ≤ _ ∧
    2 * t * (s / (2 * (t : ℝ) ^ 2)-a / (2 * (t : ℝ) ^ 2)) ≤ _
  constructor
  · field_simp
    linarith only [h₃, mul_nonneg (sub_nonneg.mpr hp₀) (sub_nonneg.mpr h₁),
      congrArg (fun z => (t : ℝ) * z) h₂]
  · field_simp
    linarith only [h₂, hb]

end
end PolyWalk

end

-- PolyWalkMix
section

/-! # The probability law used in both alternatives -/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

/-- The mixed functions of type `Σ j : Fin t, Fin (j.val + 1) → I`. -/
abbrev Mixed (I : Type) (t : ℕ) := Σ j : Fin t, Fin (j.val + 1) → I

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ}

/-- The law given by `trials w i.2 / t`. -/
def law (w : I → ℝ) (t : ℕ) (i : Mixed I t) := trials w i.2 / t
/-- The sample given by `((2 : ℝ)/√t) • draw U Y (i.1.val + 1) i.2`. -/
def sample (t : ℕ) (i : Mixed I t) := ((2 : ℝ)/√t) • draw U Y (i.1.val + 1) i.2

omit [Fintype I] in
lemma law_nn (hw : ∀ a, 0 ≤ w a) (t : ℕ) (i : Mixed I t) :
    0 ≤ law w t i := div_nonneg (trials_nn _ hw _) (Nat.cast_nonneg _)

lemma law_total (ht : ∑ i, w i = 1) (hp : 1 ≤ t) :
    ∑ i, law w t i = 1 := by
  simp only [law, Fintype.sum_sigma,← sum_div, trials_total w ht, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

omit [Fintype I] in
lemma sample_bound (hy : ∀ i, ‖Y i‖ ≤ 5) (hp : 1 ≤ t) (i : Mixed I t) :
    ‖sample U Y t i‖ ≤ 10*√t := by
  have ht : 0 < (t : ℝ) := Nat.cast_pos.mpr hp
  rw [sample, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := (draw_bound U Y hy (i.1.val + 1) i.2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show i.1.val + 1 ≤ t from i.1.isLt))
      (by norm_num))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)/√t)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc,← sq, sq_sqrt ht.le]
  linarith

lemma sample_mean (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (t : ℕ) :
    (∑ i, law w t i • sample U Y t i) = 0 := by
  rw [Fintype.sum_sigma]
  refine sum_eq_zero fun j _ => ?_
  have h (q : Fin (j.val + 1) → I) :
      law w t ⟨j, q⟩ • sample U Y t ⟨j, q⟩ =
      ((2 : ℝ)/√t / t) • (trials w q • draw U Y (j.val + 1) q) := by
    rw [sample, law, smul_smul, smul_smul]
    congr 1
    ring
  simp only [h,← smul_sum, draw_mean U Y w ht hm, smul_zero]

lemma sample_test (hp : 1 ≤ t) (Q : E →ₗ[ℝ] E) :
    (∑ i, (law w t i / 8) * ‖Q (sample U Y t i)‖ ^ 2) = moment U Y w t Q := by
  have ht : 0 < (t : ℝ) := Nat.cast_pos.mpr hp
  have he (j : Fin t) (q : Fin (j.val + 1) → I) :
      (law w t ⟨j, q⟩ / 8) * ‖Q (sample U Y t ⟨j, q⟩)‖ ^ 2 =
      trials w q * ‖Q (draw U Y (j.val + 1) q)‖ ^ 2 / (2 * (t : ℝ) ^ 2) := by
    rw [sample, law, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, sq_sqrt ht.le]
    ring
  rw [Fintype.sum_sigma, moment, momentSum,← Fin.sum_univ_eq_sum_range]
  simp only [he, V,← sum_div]

lemma sample_energy (ht : ∑ i, w i = 1) (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t)
    (he : 3 / 2 ≤ ∑ i, w i * ‖Y i‖ ^ 2) (hu : (∑ i, w i * ‖Y i‖ ^ 2) ≤ 2) :
    3 ≤ (∑ i, law w t i * ‖sample U Y t i‖ ^ 2) ∧
    (∑ i, law w t i * ‖sample U Y t i‖ ^ 2) ≤ 8 := by
  have hx := sample_test U Y w hp LinearMap.id
  simp only [LinearMap.id_apply, div_mul_eq_mul_div,← sum_div, moment,
    momentSum_trace U Y w ht hm] at hx
  have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast hp
  have h₀ := zero_lt_one.trans_le h₁
  field_simp at hx
  constructor
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hx, he, mul_le_mul_of_nonneg_left he h₀.le]
  · apply le_of_mul_le_mul_left _ h₀
    linarith only [hx, h₁, hu, mul_le_mul_of_nonneg_left hu h₀.le]

end
end PolyWalk

end

-- PolyWalkGap
section

/-! # A one-letter estimate from a mixture of blocks

The spectral projection of the mixture retains energy on the
original step distribution. Its commutator is small on average.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty Module
open scoped RealInnerProductSpace
noncomputable section
variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : I → Rot E) (Y : I → E) (w : I → ℝ) {t : ℕ} {h : ℝ}

theorem peak_test [FiniteDimensional ℝ E] (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hm : ∑ i, w i • Y i = 0) (hp : 1 ≤ t) (he : (∑ i, w i * ‖Y i‖ ^ 2) ≤ 2)
    (Q : Submodule ℝ E)
    (hg : Gap.Good (sample U Y t) (fun i => law w t i / 8) h Q) :
    (finrank ℝ Q : ℝ) * h ≤ ∑ i, w i * ‖Q.starProjection (Y i)‖ ^ 2 ∧
    h ^ 2 * (∑ i, w i * ‖Gap.defect Q (U i)‖ ^ 2) ≤ 12 / t := by
  let R := Q.starProjection.toLinearMap
  have h₁ : (finrank ℝ Q : ℝ) * h / 2 ≤ moment U Y w t R :=
    hg.2.2.1.trans_eq (sample_test U Y w hp R)
  have h₂ (i : I) : moment U Y w t (after U R i) +
      h ^ 2 / 12 * ‖Gap.defect Q (U i)‖ ^ 2 ≤ moment U Y w t R := by
    rw [← sample_test U Y w hp,← sample_test U Y w hp]
    exact hg.2.2.2 (U i)
  let z := ∑ i, w i * moment U Y w t (after U R i)
  let y := ∑ i, w i * ‖Gap.defect Q (U i)‖ ^ 2
  have h₃ : z + h ^ 2 / 12 * y ≤ moment U Y w t R := by
    unfold z y
    rw [mul_sum,← sum_add_distrib]
    refine le_trans (b:=∑ i, w i * moment U Y w t R) ?_ (by rw [← sum_mul, ht, one_mul])
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (h ^ 2 / 12),← mul_add]
    exact mul_le_mul_of_nonneg_left (h₂ i) (hw i)
  have hy : 0 ≤ y := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hz : z ≤ moment U Y w t R :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hy)).trans h₃
  obtain ⟨hu, hv⟩ := moment_test U Y w hw ht hm hp R hz
  have hr : K Y w R ≤ 2 := by
    refine le_trans ?_ he
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Q.norm_starProjection_apply_le _) 2) (hw i)
  constructor
  · change _ ≤ K Y w R
    linarith only [hu, h₁]
  · have htp : 0 < (t : ℝ) := Nat.cast_pos.mpr hp
    change h ^ 2 * y ≤ _
    rw [le_div_iff₀ htp]
    change 2 * t * (moment U Y w t R - z) ≤ _ at hv
    linarith only [mul_le_mul_of_nonneg_left h₃ htp.le, hv, hr]

variable {w} {A : Action J E} {f : I → List J} {c : ℝ} {n : ℕ}

theorem Brief.center (b : Brief A n w f c) (hn : 2 ≤ n) :
    let Z := centered w (blockStep A f c)
    (∀ i, ‖Z i‖ ≤ 5) ∧ 3 / 2 ≤ (∑ i, w i * ‖Z i‖ ^ 2) ∧
      (∑ i, w i * ‖Z i‖ ^ 2) ≤ 2 := by
  intro Z
  have ht : (2 : ℝ) ≤ spanTime n := by
    exact_mod_cast (hn.trans (le_self_pow₀ (by omega) (by decide : 10000000000000000 ≠ 0)))
  let m := ∑ i, w i • blockStep A f c i
  have hm : ‖m‖ ≤ 1 / 2 :=
    b.drift.trans (one_div_le_one_div_of_le (by norm_num)
      (ht.trans (le_self_pow₀ (by linarith only [ht]) (by decide))))
  have he : (∑ i, w i * ‖Z i‖ ^ 2) = 2 - ‖m‖ ^ 2 := by
    simpa only [LinearMap.id_apply, b.second] using
      centered_energy w b.total (blockStep A f c) LinearMap.id
  refine ⟨?_, by linarith only [he, pow_le_pow_left₀ (norm_nonneg _) hm 2],
    by linarith only [he, sq_nonneg ‖m‖]⟩
  intro i
  exact (norm_sub_le (blockStep A f c i) m).trans (by linarith only [b.jumps i, hm])

/-- The mixture given by `sample (blockRot A f) (centered w (blockStep A f c)) t`. -/
def mixture (A : Action J E) (w : I → ℝ) (f : I → List J) (c : ℝ) (t : ℕ) :=
  sample (blockRot A f) (centered w (blockStep A f c)) t

theorem Brief.profile [FiniteDimensional ℝ E] (b : Brief A n w f c) (hn : 2 ≤ n) :
    let t := spanTime n
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧
      (∀ x : E, (∑ i, law w t i * ⟪x, mixture A w f c t i⟫^2) ≤ 8 * h*‖x‖ ^ 2) ∧
      (0 < h → ∃ Q : Submodule ℝ E,
        1 ≤ finrank ℝ Q ∧ (finrank ℝ Q : ℝ) ≤ 2 / h ∧
        (finrank ℝ Q : ℝ) * h ≤ ∑ i, w i * ‖Q.starProjection (blockStep A f c i)‖ ^ 2 ∧
        h ^ 2 * (∑ i, w i * ‖Gap.defect Q (blockRot A f i)‖ ^ 2) ≤ 12 / t) := by
  intro t
  let U := blockRot A f
  let Y := centered w (blockStep A f c)
  obtain ⟨_, he, hu⟩ := b.center hn
  have hm : ∑ i, w i • Y i = 0 := centered_zero w b.total _
  have hp : 1 ≤ t := Nat.cast_pos.mp (span_pos (by omega : 1 ≤ n))
  have ht := (sample_energy U Y w b.total hm hp he hu).2
  have ht' : (∑ i, (law w t i / 8)*‖sample U Y t i‖ ^ 2) ≤ 1 := by
    simp only [div_mul_eq_mul_div,← sum_div]
    linarith only [ht]
  obtain ⟨h, h₁, h₂, hx, hg⟩ := Gap.attained (sample U Y t) _ (fun i =>
    div_nonneg (law_nn w b.nn t i) (by norm_num)) ht'
  refine ⟨h, h₁, h₂,?_,?_⟩
  · intro x
    have ha := hx x
    simp only [div_mul_eq_mul_div,← sum_div] at ha
    change (∑ i, law w t i * ⟪x, sample U Y t i⟫^2) ≤ _
    linarith only [ha]
  · intro hpos
    obtain ⟨Q, hQ⟩ := (hg hpos).2
    obtain ⟨hv, hd⟩ := peak_test U Y w b.nn b.total hm hp hu Q hQ
    refine ⟨Q, hQ.1, hQ.2.1, hv.trans ?_, hd⟩
    exact (centered_energy w b.total (blockStep A f c) Q.starProjection.toLinearMap).le.trans
      (sub_le_self _ (sq_nonneg _))

end
end PolyWalk

end

-- PolyWalkScale
section

/-! # Integral scales for the dimension induction

The child has a rank bound of floor(2r/10¹²). The exponential scale
2^(100r) is chosen so that all comparisons of labels and periods are
integer inequalities.
-/
namespace PolyWalk
open Real
noncomputable section
variable {r n d : ℕ} {h : ℝ}

lemma below_binary (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

lemma below_size (r : ℕ) : r + 1 ≤ size r :=
  (below_binary r).trans (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 100 * r))

namespace Scale
variable (s : Scale r n)
include s

lemma degree : 100000000 ≤ n := by
  have h := (below_size r).trans_eq s.eq.symm
  have hl := s.high
  omega

lemma lower : 2 ≤ n := le_trans (by decide) s.degree

lemma rpos : 0 < r := lt_of_lt_of_le (by decide) s.high

lemma exponent : 50 * (r : ℝ) ≤ log n := by
  rw [s.eq, size, Nat.cast_pow, log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) r)]

lemma large : 100000000 ≤ log n := by
  have h : (2000000000000000 : ℝ) ≤ r := by exact_mod_cast s.high
  linarith only [s.exponent, h]

lemma span : 100000000 ≤ spanTime n :=
  s.degree.trans (le_self_pow₀ (by have := s.lower; omega) (by decide))

lemma p_lower : 1 ≤ power r := by
  have hl := s.high
  unfold power
  omega

lemma p_bound : 1000000000000000 * power r ≤ r ∧ r ≤ 2000000000000000 * power r := by
  have hl := s.high
  unfold power
  omega

omit s in
lemma scale_products {x a b : ℕ} (hx : 0 < x) (h : (2 + a) + a * 10 ≤ b) :
    x ^ 2 * x ^ a * (x ^ a) ^ 10 ≤ x ^ b := by
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hx h

lemma time_cost : n ^ 2 * spanTime n * (spanTime n) ^ 10 ≤ horizon n := by
  unfold spanTime horizon
  exact scale_products (lt_of_lt_of_le (by decide) s.lower) (by decide)

lemma label_cost : 128 ^ (r ^ 2) < (spanTime n) ^ power r := by
  have h := s.p_bound.2
  rw [show (128 : ℕ) = 2 ^ 7 by decide,← pow_mul, spanTime, s.eq, size,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right r h, show 0 < r ^ 2 by have := s.rpos; positivity]

lemma direction (hh : h ≤ 1000000000000 / r) :
    8 * h ≤ 1 / (50 * (power r : ℝ)) := by
  have hp : 0 < (power r : ℝ) := Nat.cast_pos.mpr s.p_lower
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr s.rpos
  have hh' : (1000000000000000 : ℝ) * power r ≤ r := by exact_mod_cast s.p_bound.1
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  field_simp
  linarith only [hh', hp]

lemma peak (hh : 1000000000000 / r < h) :
    0 < h ∧ 1 / log n ≤ h ∧ 1 / (defectScale n : ℝ) ≤ h := by
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr s.rpos
  have hl : 0 < log n := by linarith only [s.large]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) s.lower)
  have hd : n ≤ defectScale n := le_self_pow₀ (by have := s.lower; omega) (by decide)
  have ht : 1 / log n ≤ h := by
    refine le_trans ?_ hh.le
    field_simp
    linarith only [s.exponent, hr]
  refine ⟨(one_div_pos.mpr hl).trans_le ht, ht, (one_div_le_one_div_of_le hl ?_).trans ht⟩
  exact (log_le_sub_one_of_pos hn).trans ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hd))

lemma child_bounds : r ≤ 1000000000000 * child r ∧
    1000000000000 * child r ≤ 2 * r ∧ child r < r := by
  have hl := s.high
  unfold child
  omega

lemma rank (hh : 1000000000000 / r < h) (hd : (d : ℝ) ≤ 2 / h) : d ≤ child r := by
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr s.rpos
  have hu := (le_div_iff₀ (s.peak hh).1).mp hd
  have hb : (d : ℝ) * 1000000000000 ≤ 2 * r := by
    linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hr).mp hh).le
      (Nat.cast_nonneg (α:=ℝ) d), mul_le_mul_of_nonneg_right hu hr.le]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000000000000)).mpr (by exact_mod_cast hb)

lemma small_cost (hd : d ≤ child r) (hd' : d < 2000000000000000) :
    ((128 ^ (d ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) ^ 1000000000 := by
  have h := s.child_bounds.2.1
  have hb : 1000000000000 * d ≤ 2 * r := by omega
  have hh : d ^ 2 ≤ 4000 * r := by nlinarith only [hb, Nat.mul_le_mul_right d hd'.le]
  refine (Nat.cast_le (α:=ℝ) |>.mpr (show 128 ^ (d ^ 2) ≤ n ^ 1000000000 from ?_)).trans_eq ?_
  · rw [show (128 : ℕ) = 2 ^ 7 by decide,← pow_mul, s.eq, size,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.cast_pow]

lemma next_cost : horizon (size (child r)) * size (child r) ^ 2 ≤ observation n := by
  have h := s.child_bounds.2.1
  rw [horizon,← pow_add, observation, s.eq, size, size,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma next_size : 100 ≤ size (child r) := by
  have hl := s.high
  have h := s.child_bounds.1
  exact le_trans (by omega) (below_size _)

omit s in
lemma next_rank (hd : d ≤ child r) : 41 ^ d ≤ size (child r) := by
  refine (Nat.pow_le_pow_left (by decide : 41 ≤ 2 ^ 6) d).trans ?_
  rw [← pow_mul, size]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma next_factor (hh : 1000000000000 / r < h) :
    10 / h ≤ size (child r) := by
  have hr : 0 < (r : ℝ) := Nat.cast_pos.mpr s.rpos
  have hn : (r : ℝ) ≤ 1000000000000 * child r := by exact_mod_cast s.child_bounds.1
  have hb : 100 * (child r : ℝ) + 1 ≤ size (child r) := by
    exact_mod_cast below_binary (100 * child r)
  rw [div_le_iff₀ (s.peak hh).1]
  have h₁ := (div_lt_iff₀ hr).mp hh
  have hh' := (s.peak hh).1
  linarith only [mul_le_mul_of_nonneg_left hn hh'.le,
    mul_le_mul_of_nonneg_left hb hh'.le, h₁, hh']

end Scale
end
end PolyWalk

end

-- PolyWalkLift
section

/-! # Lifting a sequence of mixed blocks to an ordinary word

Subtracting the drift changes the displacement by at most the number
of letters times the drift. This is enough for the small-ball bound
with arbitrary endpoint labels.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n r t : ℕ} {c ε : ℝ}

lemma flat_size (f : I → List J) {k : ℕ} (hf : ∀ a, (f a).length ≤ k) (v : List I) :
    (v.flatMap f).length ≤ k * v.length := by
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ, add_comm (k * _)]
    exact Nat.add_le_add (hf _) ih

/-- The path given by `List.rec (motive := fun _ => E) 0 (fun a _ z => Y a + A.rot (f a) z)`. -/
def path (A : Action J E) (f : I → List J) (Y : I → E) : List I → E :=
  List.rec (motive := fun _ => E) 0 (fun a _ z => Y a + A.rot (f a) z)

variable (A : Action J E) (f : I → List J) (Y : I → E)

lemma path_cons (a : I) (v : List I) :
    path A f Y (a::v) = Y a + A.rot (f a) (path A f Y v) := rfl

lemma path_append (v : List I) (a : I) :
    path A f Y (v ++ [a]) = path A f Y v + A.rot (v.flatMap f) (Y a) := by
  induction v with
  | nil =>
    change Y a + A.rot (f a) 0 = 0 + A.rot [] (Y a)
    simp [Action.rot, rot_one]
  | cons b v ih =>
    rw [List.cons_append, path_cons, ih, map_add, path_cons, List.flatMap_cons, Action.rot_append,
      rot_mul, add_assoc]

lemma path_predictable (m : ℕ) :
    Predictable Y (fun j q => path A f Y (readWord j q)) m := by
  intro j _ q
  refine ⟨A.rot ((readWord j q).flatMap f), fun a => ?_⟩
  dsimp only
  rw [read_extend, path_append]

lemma path_error (h : ∀ i, ‖Y i - c • A.shift (f i)‖ ≤ ε) (v : List I) :
    ‖path A f Y v - c • A.shift (v.flatMap f)‖ ≤ v.length * ε := by
  induction v with
  | nil => simp [path, Action.shift]
  | cons i v ih =>
    rw [path_cons, List.flatMap_cons, Action.shift_append, smul_add, add_sub_add_comm,
      ← map_smul,← map_sub, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (_ * ε)]
    refine (norm_add_le _ _).trans (add_le_add (h i) ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact ih

lemma draw_path (j : ℕ) (q : Fin j → I) :
    draw (blockRot A f) Y j q = path A f Y (readWord j q).reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨⟨a, q⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (j + 1) => I)).surjective q
    change draw _ _ _ (extend q a) = path _ _ _ (readWord _ (extend q a)).reverse
    rw [draw_extend, ih, read_extend, List.reverse_append]
    rfl

/-- The mixed word given by `(readWord (a.1.val + 1) a.2).reverse.flatMap f`. -/
def mixedWord (f : I → List J) (t : ℕ) (a : Mixed I t) :=
  (readWord (a.1.val + 1) a.2).reverse.flatMap f

lemma mixed_size (hf : ∀ i, (f i).length ≤ n ^ 2) (a : Mixed I t) :
    (mixedWord f t a).length ≤ n ^ 2 * t := by
  refine (flat_size f hf _).trans (Nat.mul_le_mul_left _ ?_)
  rw [List.length_reverse, read_length]
  exact a.1.isLt

variable [Fintype I] {A f} {w : I → ℝ}

lemma Brief.mixed_error (b : Brief A n w f c) (ht : t = spanTime n) (hp : 4 ≤ (t : ℝ))
    (a : Mixed I t) :
    ‖mixture A w f c t a - ((2 : ℝ)/√t * c) • A.shift (mixedWord f t a)‖ ≤
        t * (1 / (t : ℝ) ^ 30) := by
  have hm (i : I) : ‖centered w (blockStep A f c) i - c • A.shift (f i)‖ ≤
      1 / (t : ℝ) ^ 30 := by
    change ‖blockStep A f c i - _ - blockStep A f c i‖ ≤ _
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, ht]
    exact b.drift
  have h₁ : 2/√(t : ℝ) ≤ 1 := by
    have h₂ : 2 ≤ √(t : ℝ) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    exact (div_le_one (by linarith)).mpr h₂
  rw [mixture, sample, draw_path, mixedWord,← smul_smul,← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    ((path_error A f _ hm _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [List.length_reverse, read_length]
  exact Nat.cast_le.mpr a.1.isLt

variable {Y}

theorem lift_labels (A : Action J E) (f : I → List J) {B : ℝ} {p k : ℕ}
    (h : Labelled A r n) (hf : ∀ a, (f a).length ≤ k) (hs : k * m ≤ horizon n)
    (he : ∀ i, ‖Y i - c • A.shift (f i)‖ ≤ ε) (hc : 0 ≤ c)
    (hε : c + 2 * m * ε ≤ 1) (hb : Hyp w Y m p B) :
    ((offset B p + (m : ℝ) / 2) / (offset B p + 1)) ^ p ≤ ((128 ^ (r ^ 2) : ℕ) : ℝ) := by
  obtain ⟨g, hg⟩ := h
  let u (q : Fin m → I) : {v : List J // v.length ≤ horizon n} :=
    ⟨(readWord m q).flatMap f, (flat_size f hf _).trans (by rwa [read_length])⟩
  let X := fun (j : ℕ) (q : Fin j → I) => path A f Y (readWord j q)
  have hD (q : Fin m → I) : ‖X m q - c • A.shift (u q).val‖ ≤ m * ε :=
    (path_error A f Y he _).trans_eq (by rw [read_length])
  have hd (q s : Fin m → I) (heq : g (u q) = g (u s)) : ‖X m q - X m s‖ ≤ 1 := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (X m q) (c • A.shift (u q).val) (X m s)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (c • A.shift (u q).val)
      (c • A.shift (u s).val) (X m s)
    have h₃ : ‖c • A.shift (u q).val - c • A.shift (u s).val‖ ≤ c := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (hg _ _ heq)
    rw [norm_sub_rev (c • A.shift (u s).val)] at h₂
    linarith only [h₁, h₂, h₃, hD q, hD s, hε]
  have hu := encoding_card hb (fun _ => rfl) (path_predictable A f Y m)
    univ (fun q => g (u q)) (fun _ _ => mem_univ _) (fun q s _ _ => hd q s)
  simpa only [card_univ, Fintype.card_fin] using hu

end
end PolyWalk

end

end BabaiDiameter

namespace BabaiDiameter

-- PolyBoundedOrder.lean
section

-- PolyWalkDiffuse
section

/-! # The diffuse case has too many labels -/
namespace PolyWalk
open RotationWord Real Finset Five Twenty
open scoped RealInnerProductSpace
noncomputable section
variable {r n t p : ℕ} {c h : ℝ}

lemma code_margin (ht : 16 ≤ (t : ℝ)) (hc : c ≤ 1) :
    2/√(t : ℝ) * c + 2 * ((t ^ 10 : ℕ) : ℝ) * (t * (1 / (t : ℝ) ^ 30)) ≤ 1 := by
  have hu : 4 ≤ √(t : ℝ) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h₁ : 2/√(t : ℝ) * c ≤ 1 / 2 :=
    (mul_le_of_le_one_right (by positivity) hc).trans
      ((div_le_iff₀ (by positivity)).mpr (by linarith only [hu]))
  have h₂ : 2 * ((t ^ 10 : ℕ) : ℝ) * (t * (1 / (t : ℝ) ^ 30)) ≤ 1 / 2 := by
    have h₀ : (1 : ℝ) ≤ t := by linarith
    rw [Nat.cast_pow,← mul_div_assoc, mul_one,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 11,
      pow_le_pow_right₀ h₀ (by decide : 12 ≤ 30),
      mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α:=ℝ) t) 11)]
  linarith only [h₁, h₂]

lemma Scale.block_prices (s : Scale r n) (ht : t = spanTime n) :
    let B := 2 * (n : ℝ) ^ 2*√(t : ℝ)
    1 ≤ B ∧ 10*√(t : ℝ) ≤ B ∧ offset B (power r) ≤ (t : ℝ) ^ 4 := by
  intro B
  have hn : (100000000 : ℝ) ≤ n := by exact_mod_cast s.degree
  have ht' : (100000000 : ℝ) ≤ t := by exact_mod_cast s.span.trans_eq ht.symm
  have hr : (r : ℝ) + 1 ≤ n := by exact_mod_cast (below_size _).trans_eq s.eq.symm
  have h₁ : 1000000000000000 * (power r : ℝ) ≤ r := by exact_mod_cast s.p_bound.1
  have h₀ : 200 * (power r : ℝ) ≤ n := by
    linarith only [hr, h₁, Nat.cast_nonneg (α:=ℝ) (power r)]
  have h₂ : (n : ℝ) ^ 6 ≤ t := by
    rw [ht, spanTime, Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith only [hn]) (by decide)
  obtain ⟨hB, _, hu⟩ := Twenty.block_bound s.lower
    (by linarith only [ht'] : 10 ≤ (t : ℝ)) h₂ s.p_lower h₀ (show B = _ from rfl)
  exact ⟨hB, mul_le_mul_of_nonneg_right (by nlinarith only [hn]) (sqrt_nonneg _), hu⟩

variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Action J E} {f : I → List J} {w : I → ℝ}

theorem Brief.diffuse (b : Brief A n w f c) (s : Scale r n)
    (hl : Labelled A r n) (ht : t = spanTime n)
    (hd : ∀ x : E, (∑ i, law w t i * ⟪x, mixture A w f c t i⟫^2) ≤ 8 * h*‖x‖ ^ 2)
    (hh : h ≤ 1000000000000 / r) : False := by
  let B := 2 * (n : ℝ) ^ 2*√(t : ℝ)
  have ht' : (100000000 : ℝ) ≤ t := by exact_mod_cast s.span.trans_eq ht.symm
  have h₀ : 1 ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by push_cast; linarith only [ht'])
  obtain ⟨hB, hB', hu⟩ := s.block_prices ht
  obtain ⟨hb, he, he'⟩ := b.center s.lower
  have hm := centered_zero w b.total (blockStep A f c)
  have hY : Hyp (law w t) (mixture A w f c t) (t ^ 10) (power r) B := by
    refine ⟨law_nn _ b.nn _, law_total _ b.total h₀, s.p_lower, hB,?_,?_,?_,?_⟩
    · exact fun i _ => (sample_bound _ _ hb h₀ i).trans hB'
    · rw [mixture, sample_mean _ _ _ b.total hm, norm_zero, mul_zero]
      norm_num
    · exact le_trans (by norm_num : (3 : ℝ) / 2 ≤ 3)
        (sample_energy _ _ _ b.total hm h₀ he he').1
    · intro x
      refine (hd x).trans ((mul_le_mul_of_nonneg_right (s.direction hh) (sq_nonneg _)).trans_eq ?_)
      ring
  have hs : n ^ 2 * t * t ^ 10 ≤ horizon n := by rw [ht]; exact s.time_cost
  have hc : 0 ≤ 2/√(t : ℝ) * c := mul_nonneg (by positivity) b.pos
  have hx := lift_labels A (mixedWord f t) hl (mixed_size f b.short) hs
    (b.mixed_error ht (by linarith only [ht'])) hc
    (code_margin (by linarith only [ht']) b.unit) hY
  have hy : (t : ℝ) ^ 2 ≤
      (offset B (power r) + ((t ^ 10 : ℕ) : ℝ) / 2) / (offset B (power r) + 1) :=
    Twenty.ratio_lower (by linarith only [ht']) hu (offset_pos hB s.p_lower).le
  have hz := (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) t)
    ((le_self_pow₀ (by linarith only [ht']) (by decide : (2 : ℕ) ≠ 0)).trans hy)
      (power r)).trans hx
  apply s.label_cost.not_ge
  rw [← ht]
  exact_mod_cast hz

end
end PolyWalk

end

-- PolyWalkTrim
section

/-! # Conditioning the bounded steps

The stopping rule already bounds every displacement, so the only
exceptional letters have large commutator with the spectral projection.
-/
namespace PolyWalk
open RotationWord Real Finset Five Twenty Module
open scoped RealInnerProductSpace
noncomputable section

variable {r n D : ℕ} {h c x : ℝ}

lemma Scale.defect_large (s : Scale r n) : 100 ≤ (defectScale n : ℝ) := by
  have hn := s.degree
  exact_mod_cast (show 100 ≤ defectScale n from
    (le_trans (by omega : 100 ≤ n) (le_self_pow₀ (by omega) (by decide))))

lemma Scale.defect_prices (s : Scale r n) (hh : 1000000000000 / r < h)
    (hx : h ^ 2 * x ≤ 12 / (spanTime n : ℝ)) :
    x ≤ (defectScale n : ℝ) ^ (-1999 : ℝ) := by
  let D := (defectScale n : ℝ)
  have hd : 100 ≤ D := s.defect_large
  have h₀ : 0 < D := by linarith
  obtain ⟨hp, _, hm⟩ := s.peak hh
  have he : (spanTime n : ℝ) = D ^ 10000 := by
    rw [spanTime, Nat.cast_pow]
    unfold D defectScale
    rw [Nat.cast_pow,← pow_mul]
  change x ≤ D ^ (-1999 : ℝ)
  rw [Real.rpow_neg h₀.le, show (1999 : ℝ) = ↑(1999 : ℕ) by norm_num, rpow_natCast,← one_div]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [he] at hx
  refine hx.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / D) hm 2)
      (by positivity : 0 ≤ 1 / D ^ 1999))))
  change 12 / D ^ 10000 ≤ (1 / D) ^ 2 * (1 / D ^ 1999)
  rw [div_pow, one_pow, div_mul_div_comm, one_mul,← pow_add,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right (show 12 ≤ D by linarith)
    (show 0 ≤ D ^ (2 + 1999) by positivity)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma Scale.mean_price (s : Scale r n) :
    1 / (spanTime n : ℝ) ^ 30 ≤ (defectScale n : ℝ) ^ (-10 : ℝ) := by
  have hd := s.defect_large
  have ht : (defectScale n : ℝ) ≤ spanTime n := by
    rw [defectScale, spanTime, Nat.cast_pow, Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by have := s.lower; omega))
      (by decide)
  rw [Real.rpow_neg (by linarith : 0 ≤ (defectScale n : ℝ)),
    show (10 : ℝ) = ↑(10 : ℕ) by norm_num, rpow_natCast,← one_div]
  exact one_div_le_one_div_of_le (pow_pos (by linarith) _)
    ((pow_le_pow_left₀ (by linarith) ht 10).trans (pow_le_pow_right₀ (by linarith) (by decide)))

variable {I J E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Action J E} {f : I → List J} {w : I → ℝ}

/-- The retained data used by `PolyWalk`, carrying `nn`, `total`, `short`, `unit`, `jumps`. -/
structure Retained (A : Action J E) (n : ℕ) (Q : Submodule ℝ E) [FiniteDimensional ℝ E]
    (f : I → List J) (c h : ℝ) (w : I → ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  short : ∀ a, (f a).length ≤ n ^ 2
  unit : 0 ≤ c ∧ c ≤ 1
  jumps : ∀ a, ‖blockStep A f c a‖ ≤ 4
  defect : ∀ a, ‖Gap.defect Q (blockRot A f a)‖ ≤ 1 / (defectScale n : ℝ) ^ 400
  mean : ‖∑ a, w a • Q.starProjection (blockStep A f c a)‖ ≤ 1 / (defectScale n : ℝ) ^ 8
  variance : 2 / 5 * ((finrank ℝ Q : ℝ) * h) ≤ ∑ a, w a * ‖Q.starProjection (blockStep A f c a)‖ ^ 2

variable [FiniteDimensional ℝ E]

lemma Brief.projected_upper (b : Brief A n w f c) (Q : Submodule ℝ E) (x : E) :
    (∑ i, w i * ⟪x, Q.starProjection (blockStep A f c i)⟫^2) ≤ 2*‖x‖ ^ 2 := by
  rw [← b.second, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, mul_comm (‖blockStep A f c i‖ ^ 2),← mul_pow]
  have hb := (abs_real_inner_le_norm x (Q.starProjection (blockStep A f c i))).trans
    (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le _) (norm_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ (b.nn _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem Brief.retain (b : Brief A n w f c) (s : Scale r n) (hl : Labelled A r n) :
    ∃ (h : ℝ) (Q : Submodule ℝ E) (H : Finset I) (v : H → ℝ),
      1000000000000 / r < h ∧ 1 ≤ finrank ℝ Q ∧ (finrank ℝ Q : ℝ) ≤ 2 / h ∧
      Retained A n Q (fun i : H => f i.val) c h v := by
  obtain ⟨h, _, hh, hd, hP⟩ := b.profile s.lower
  have hx : 1000000000000 / r < h := lt_of_not_ge (b.diffuse s hl rfl hd)
  obtain ⟨hp, _, hm⟩ := s.peak hx
  obtain ⟨Q, hQ, hQ', hmass, hdiff⟩ := hP hp
  let D := (defectScale n : ℝ)
  let C := fun i => ‖Gap.defect Q (blockRot A f i)‖
  let Y := blockStep A f c
  have hD : 100 ≤ D := s.defect_large
  have h₀ : 0 < D := by linarith
  have hk : 1 ≤ h * D := (div_le_iff₀ h₀).mp hm
  have hu : (∑ i, if 4 < ‖Y i‖ then w i * (1+‖Y i‖ ^ 2) else 0) ≤ D ^ (-10 : ℝ) := by
    simp only [Y, not_lt.mpr (b.jumps _),↓reduceIte, sum_const_zero]
    positivity
  have ht := Twenty.Tail.joint w C Y (by linarith : 2 ≤ D) (by norm_num)
    (by linarith : (4 : ℝ) ≤ D) b.nn (s.defect_prices hx hdiff) hu
  have hv : (finrank ℝ Q : ℝ) * h / 2 - 3 * D ^ (-10 : ℝ) ≤ ∑ i, w i * ‖Q.starProjection
      (Y i)‖ ^ 2 :=
    le_trans (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) hp.le,
      show 0 ≤ D ^ (-10 : ℝ) by positivity]) hmass
  have hh' (x : E) : (∑ i, w i * ⟪x, Q.starProjection (Y i)⟫^2) ≤
      (6 * 1 + 3 * D ^ (-10 : ℝ))*‖x‖ ^ 2 :=
    (b.projected_upper Q x).trans (mul_le_mul_of_nonneg_right (by
      linarith only [show 0 ≤ D ^ (-10 : ℝ) by positivity]) (sq_nonneg _))
  obtain ⟨H, v, hv₁, hv₂, hj, he, hb, hv', _⟩ :=
    Twenty.Tail.Wide.condition w C Y Q.starProjection hQ hD hk hh b.nn b.total
      Q.norm_starProjection_apply_le ht (b.drift.trans s.mean_price) hv hh'
  rw [Real.rpow_neg h₀.le, show (8 : ℝ) = ↑(8 : ℕ) by norm_num, rpow_natCast,← one_div] at hb
  refine ⟨h, Q, H, v, hx, hQ, hQ', hv₁, hv₂, fun a => b.short _, ⟨b.pos, b.unit⟩, hj,?_, hb, hv'⟩
  intro a
  have ha := he a
  rw [Real.rpow_neg h₀.le, show (400 : ℝ) = ↑(400 : ℕ) by norm_num, rpow_natCast,← one_div] at ha
  exact ha

end
end PolyWalk

end

-- PolyWalkSigned
section

/-! # Expanding signed blocks

Use the original reversed word for a formal inverse. The rotation
is exactly the inverse, and the period estimate for a word times
its reverse gives the needed bound on its displacement.
-/
namespace PolyWalk
open RotationWord Real Finset Module
noncomputable section

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n r m : ℕ} {c h : ℝ}

/-- The letters given by `Sum.elim f (fun i => A.invert (f i))`. -/
def letters (A : Action J E) (f : I → List J) : I ⊕ I → List J :=
  Sum.elim f (fun i => A.invert (f i))

/-- The with inverse data in the poly walk construction. -/
def withInverse (A : Action J E) (f : I → List J) (c : ℝ) : Action (I ⊕ I) E where
  letter a := A.rot (letters A f a)
  step a := c • A.shift (letters A f a)
  rev := Sum.swap
  undo a := by cases a <;> simp [letters, A.rot_invert]

variable (A : Action J E) (f : I → List J)

lemma withInverse_rot (v : List (I ⊕ I)) :
    (withInverse A f c).rot v = A.rot (v.flatMap (letters A f)) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.flatMap_cons, A.rot_append,← ih]
    rfl

lemma withInverse_shift (v : List (I ⊕ I)) :
    (withInverse A f c).shift v = c • A.shift (v.flatMap (letters A f)) := by
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [List.flatMap_cons, A.shift_append, Action.shift, ih, smul_add, map_smul]
    rfl

lemma flat_repeat (v : List I) (m : ℕ) :
    (repeatWord v m).flatMap f = repeatWord (v.flatMap f) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatWord, List.flatMap_append, ih, repeatWord]

variable {A f} {w : I → ℝ} {Q : Submodule ℝ E}

lemma signed_cost {n : ℕ} (hn : 0 < n) {a b : ℕ} (h : a ≤ b) :
    n ^ a ≤ n ^ b := Nat.pow_le_pow_right hn h

lemma signed_expansion {n a b : ℕ} (hn : 0 < n) (h : 2 + a * (10 * 10) ≤ b) :
    n ^ 2 * ((n ^ a) ^ 10) ^ 10 ≤ n ^ b := by
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right hn h

lemma Scale.expansion_cost (s : Scale r n) :
    n ^ 2 * (observation n ^ 10) ^ 10 ≤ horizon n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) s.lower
  unfold observation horizon
  exact signed_expansion hn (by decide)

lemma Scale.reverse_cost (s : Scale r n) :
    n ^ 2 + n ^ 2 ≤ horizon n ∧ 2 * (1 / (horizon n : ℝ)) ≤ 1 := by
  have hn := s.lower
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide) hn
  have hp := horizon_pos hn₀
  constructor
  · rw [← two_mul]
    exact (Nat.mul_le_mul_right _ hn).trans
      ((pow_succ' n 2).symm.le.trans
        (signed_cost hn₀ (a := 2 + 1) (b := 1000000000000000000) (by decide)))
  · rw [← mul_div_assoc, mul_one, div_le_one hp]
    exact_mod_cast hn.trans (show n ≤ horizon n from le_self_pow₀ hn₀ (by decide))

variable [Fintype I] [FiniteDimensional ℝ E]

lemma Retained.signed_periods (l : Retained A n Q f c h w) (s : Scale r n)
    (hp : A.PowerBound (horizon n) n (1 / (horizon n : ℝ))) :
    (withInverse A f c).PowerBound ((observation n ^ 10) ^ 10) n (1 / (horizon n : ℝ)) := by
  have hlen (a : I ⊕ I) : (letters A f a).length ≤ n ^ 2 := by
    cases a with
    | inl a => exact l.short a
    | inr a => simpa only [letters, Sum.elim_inr, A.invert_length] using l.short a
  intro v hv
  obtain ⟨m, hm, hm', hg, ht⟩ := hp (v.flatMap (letters A f))
    ((flat_size _ hlen _).trans ((Nat.mul_le_mul_left _ hv).trans s.expansion_cost))
  rw [withInverse_rot]
  refine ⟨m, hm, hm', hg,?_⟩
  rw [withInverse_shift, flat_repeat, norm_smul, Real.norm_eq_abs, abs_of_nonneg l.unit.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) l.unit.2).trans ht

lemma Retained.signed_jumps (l : Retained A n Q f c h w) (s : Scale r n)
    (hp : A.PowerBound (horizon n) n (1 / (horizon n : ℝ))) (a : I ⊕ I) :
    ‖(withInverse A f c).step a‖ ≤ 5 := by
  cases a with
  | inl i => exact (l.jumps i).trans (by norm_num)
  | inr i =>
    obtain ⟨ha, hb⟩ := s.reverse_cost
    have hlen : (A.invert (f i) ++ f i).length ≤ horizon n := by
      rw [List.length_append, A.invert_length]
      exact (Nat.add_le_add (l.short _) (l.short _)).trans ha
    have ht := (A.equation_twenty_eight hp hlen (by
      rw [A.rot_append, A.rot_invert, inv_mul_cancel, gap_self]
      exact cutoff_pos (by have := s.lower; omega))).2.trans hb
    have hd := (mul_le_of_le_one_left (norm_nonneg _) l.unit.2).trans ht
    rw [← abs_of_nonneg l.unit.1,← Real.norm_eq_abs,← norm_smul,
      A.shift_append, smul_add,← map_smul] at hd
    change ‖c • A.shift (A.invert (f i))‖ ≤ 5
    have hb' := l.jumps i
    unfold blockStep at hb'
    have hr := norm_sub_le
      (c • A.shift (A.invert (f i)) + A.rot (A.invert (f i)) (c • A.shift (f i)))
      (A.rot (A.invert (f i)) (c • A.shift (f i)))
    rw [add_sub_cancel_right, LinearIsometryEquiv.norm_map] at hr
    linarith only [hr, hd, hb']

lemma Retained.signed_error (l : Retained A n Q f c h w) (a : I ⊕ I) (x : E) :
    ‖Q.starProjection ((withInverse A f c).letter a x) -
      (withInverse A f c).letter a (Q.starProjection x)‖ ≤
      1 / (defectScale n : ℝ) ^ 400 * ‖x‖ := by
  have he (i : I) (z : E) :
      ‖Q.starProjection (A.rot (f i) z) - A.rot (f i) (Q.starProjection z)‖ ≤
        1 / (defectScale n : ℝ) ^ 400 * ‖z‖ :=
    ((Gap.defect Q (blockRot A f i)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (l.defect i) (norm_nonneg _))
  cases a with
  | inl i => exact he i x
  | inr i =>
    change ‖Q.starProjection (A.rot (A.invert (f i)) x) -
      A.rot (A.invert (f i)) (Q.starProjection x)‖ ≤ _
    rw [A.rot_invert, ← norm_difference (A.rot (f i)), ← rot_mul, mul_inv_cancel, rot_one,
      norm_sub_rev]
    have h' := he i ((A.rot (f i))⁻¹ x)
    rw [← rot_mul, mul_inv_cancel, rot_one, LinearIsometryEquiv.norm_map] at h'
    exact h'

end
end PolyWalk

end

-- PolyWalkCompress
section

/-! # Projecting the law onto the spectral subspace

One additional factor of two in the error allowance suffices for
the first polar compression. The projected part of the energy is
then used for the whole rotation descent.
-/
namespace PolyWalk
open RotationWord Real Finset Module Hexagon
noncomputable section
variable {r n P d : ℕ} {h u : ℝ}

lemma Scale.budget (s : Scale r n) :
    Budget n (observation n) ((n : ℝ) ^ 1000000000) :=
  inner_budget ((by decide : 100 ≤ 100000000).trans s.degree) rfl rfl

lemma Scale.margin (s : Scale r n) (he : P = observation n) (hh : 1000000000000 / r < h)
    (hd : (d : ℝ) ≤ 2 / h) : (2 : ℝ) ^ (d + 1) ≤ (P : ℝ) ^ 2 := by
  have hl : 0 < log n := by linarith only [s.large]
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast s.lower
  have ho : 1 ≤ (n : ℝ) := by linarith
  have hr := rank_factor (by linarith : (0 : ℝ) < n) (s.peak hh).2.1 hl hd
  rw [pow_succ]
  refine (mul_le_mul hr hn (by norm_num) (sq_nonneg _)).trans ?_
  rw [← pow_succ, he, observation, Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ ho (by decide)

lemma Scale.reserved (s : Scale r n) (he : P = observation n)
    (hr : (2 : ℝ) ^ d ≤ (P : ℝ) ^ 2) {k : ℕ} (hk : k ≤ 1850) :
    1 / (horizon n : ℝ) ≤ room P k d := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast s.lower
  have hp : (2 : ℝ) ≤ P := hn.trans (Nat.cast_le.mpr (he.symm ▸ s.budget.hD))
  have h₀ : 0 < (P : ℝ) := by linarith
  refine le_trans ?_ (reserve (i:=200) hp hr (by omega : k + 2 ≤ 10 * 200))
  rw [Nat.cast_pow,← pow_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [he, observation, Nat.cast_pow, horizon, Nat.cast_pow,← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma Scale.small_defect (s : Scale r n) (he : P = observation n) :
    1 / (defectScale n : ℝ) ^ 400 ≤ 1 / (P : ℝ) ^ 1202 := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast s.lower
  rw [he, observation, defectScale, Nat.cast_pow, Nat.cast_pow,← pow_mul,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))

variable {I J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Submodule ℝ E} {A : Action J E}

lemma compressed_periods (s : Scale r n) (he : P = observation n)
    (b : Budget n P u) (hr : (2 : ℝ) ^ (finrank ℝ Q + 1) ≤ (P : ℝ) ^ 2)
    (hj : ∀ a, ‖A.step a‖ ≤ u)
    (hb : A.PowerBound ((P ^ 10) ^ 10) n (1 / (horizon n : ℝ)))
    {B : Action J Q} (c : Cut A Q B (1 / (P : ℝ) ^ 1200))
    (v : List J) (hv : v.length ≤ (P ^ 10) ^ 10) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ^ 2 ∧
      gap (B.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ Q) ∧
      ‖B.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ Q) := by
  have hp : (2 : ℝ) ≤ P := by linarith only [b.time_large]
  obtain ⟨m, hm, hm', hg, hy⟩ := hb v hv
  have hlen : (repeatWord v m).length ≤ P ^ 102 := by
    rw [repeat_length]
    exact repeat_cost b.hD hm' hv
  obtain ⟨hg', hy'⟩ := word_errors hp hr b.to_time hlen
  have ht := Nat.lt_succ_self (finrank ℝ Q)
  rw [show A.rot v ^ m = A.rot (repeatWord v m) from (repeat_eval A.letter v m).symm] at hg
  refine ⟨m, hm, hm',?_,?_⟩
  · rw [show B.rot v ^ m = B.rot (repeatWord v m) from (repeat_eval B.letter v m).symm]
    exact (c.rotation_bound _ hg).trans
      ((add_le_add hg' (s.reserved he hr le_rfl)).trans (double_room hp ht))
  · have hh := (c.shifted_word b.pos.le hj (repeatWord v m)).trans hy'
    have hh' := (Q.norm_orthogonalProjectionOnto_apply_le _).trans hy
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add hh (hh'.trans (s.reserved he hr (by decide)))).trans (double_room hp ht))

variable [Fintype I] {w : I → ℝ} {f : I → List J} {c : ℝ}

theorem Retained.compress (l : Retained A n Q f c h w) (s : Scale r n)
    (hh : 1000000000000 / r < h) (hd : (finrank ℝ Q : ℝ) ≤ 2 / h)
    (hb : A.PowerBound (horizon n) n (1 / (horizon n : ℝ))) :
    ∃ B : Action (I ⊕ I) Q, Phase B (signedWeight w) n (observation n)
      (finrank ℝ Q) ((n : ℝ) ^ 1000000000) h := by
  let P := observation n
  let U := (n : ℝ) ^ 1000000000
  let D := withInverse A f c
  have b : Budget n P U := s.budget
  have hp : (2 : ℝ) ≤ P := by linarith only [b.time_large]
  have hP := b.time_pos
  have hr : (2 : ℝ) ^ (finrank ℝ Q + 1) ≤ (P : ℝ) ^ 2 := s.margin rfl hh hd
  have hr' := (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.le_succ (finrank ℝ Q))).trans hr
  have hu : 5 ≤ U := by linarith only [b.large]
  have hj (a) : ‖D.step a‖ ≤ 5 := l.signed_jumps s hb a
  obtain ⟨hε, hδ, _⟩ := polar_prices b.time_large
  obtain ⟨B, C⟩ := Polar.make_cut D Q (by positivity) hε hδ
    (fun a x => (l.signed_error a x).trans
      (mul_le_mul_of_nonneg_right (s.small_defect rfl) (norm_nonneg _)))
  have hj' (a) : ‖B.step a‖ ≤ 5 := by
    rw [C.step]
    exact (Q.norm_orthogonalProjectionOnto_apply_le _).trans (hj a)
  refine ⟨B, le_rfl,?_,?_, fun a => (hj' a).trans hu,?_,?_, hj',?_⟩
  · intro a
    cases a with
    | inl a => exact l.nn a
    | inr _ => exact le_rfl
  · simpa [Fintype.sum_sum_type, signedWeight] using l.total
  · have hm := l.mean
    have hD : defectScale n = P ^ 10 := by unfold defectScale P observation; rw [← pow_mul]
    rw [hD] at hm
    have hm' := hm.trans (reserve (k:=20) hp hr' (by decide))
    simp only [C.step, Fintype.sum_sum_type, signedWeight, Sum.elim_inl, Sum.elim_inr, zero_smul,
      sum_const_zero, add_zero,← map_smul,← map_sum]
    simp only [← map_smul,← map_sum] at hm'
    exact hm'
  · refine le_trans ?_ (show 2 / 5 * ((finrank ℝ Q : ℝ) * h) ≤
        ∑ a, signedWeight w a * ‖B.step a‖ ^ 2 from ?_)
    · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ Q)) (s.peak hh).1.le]
    · simp only [C.step, Fintype.sum_sum_type, signedWeight, Sum.elim_inl, Sum.elim_inr, zero_mul,
        sum_const_zero, add_zero]
      exact l.variance
  · exact compressed_periods s rfl b hr (fun a => (hj a).trans hu) (l.signed_periods s hb) C

end
end PolyWalk

end

-- PolyWalkRenew
section

/-! # Returning to a shorter time

At the end of the rotation descent, rotation codes suffice as labels.
Cayley–Hamilton gives a period bounded exponentially in the reduced
rank, and there is room to normalize the energy back to two.
-/
namespace PolyWalk
open RotationWord HexRotation Hexagon Real Module
noncomputable section

variable {r n d P y : ℕ} {c h z : ℝ}

lemma afford {e : ℕ} (hy : 100 ≤ y) (hp : horizon y * y ^ 2 ≤ P)
    (he : 1 ≤ e) (hc : c ≤ (y : ℝ)) :
    c * (1 / (P : ℝ) ^ e) ≤ 1 / (horizon y : ℝ) := by
  have ht := horizon_pos (by omega : 1 ≤ y)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hm : horizon y * y ≤ P :=
    (Nat.mul_le_mul_left _ (le_self_pow₀ (by omega : 1 ≤ y) (by decide))).trans hp
  have h₀ : 0 < (P : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (Nat.mul_pos (Nat.cast_pos.mp ht) (by omega)) hm)
  have h₁ : 1 ≤ (P : ℝ) := by exact_mod_cast (Nat.cast_pos.mp h₀ : 1 ≤ P)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) ht, one_mul, mul_comm c]
  refine (mul_le_mul_of_nonneg_left hc ht.le).trans
    (le_trans ?_ (le_self_pow₀ h₁ (Nat.ne_of_gt he)))
  exact_mod_cast hm

lemma normalize_price (hy : 100 ≤ (y : ℝ)) (hh : 0 < h) (hb : 10 / h ≤ y)
    (hz : h / 5 ≤ z) : 2 ≤ ((y : ℝ) / 5) ^ 2 * z := by
  have ht := (div_le_iff₀ hh).mp hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (sq_nonneg ((y : ℝ) / 5)))
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) y), hy]

variable {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scale by given by `A.letter step a := c • A.step a rev := A.rev undo := A.undo`. -/
def scaleBy (A : Action J E) (c : ℝ) : Action J E where
  letter := A.letter
  step a := c • A.step a
  rev := A.rev
  undo := A.undo

lemma scaleBy_shift (A : Action J E) (v : List J) :
    (scaleBy A c).shift v = c • A.shift v := by
  induction v with
  | nil => simp [Action.shift]
  | cons a v ih =>
    rw [Action.shift, Action.shift, ih, smul_add, map_smul]
    rfl

variable [FiniteDimensional ℝ E] {A : Action J E}

lemma fresh_periods (hy : 100 ≤ y) (hp : horizon y * y ^ 2 ≤ P)
    (hr : 41 ^ finrank ℝ E ≤ y) (hc : 0 ≤ c) (hc' : c ≤ (y : ℝ))
    (ha : Relations A P (error P)) :
    (scaleBy A c).PowerBound (horizon y) y (1 / (horizon y : ℝ)) := by
  intro v hv
  obtain ⟨m, hm, hm', hg⟩ := HexRotation.short_power (A.rot v)
  have hb := hm'.trans (hr.trans (show y ≤ y ^ 2 from le_self_pow₀ (by omega) (by decide)))
  have hl : (repeatWord v m).length ≤ 2 * P := by
    rw [repeat_length]
    exact ((Nat.mul_le_mul hv hb).trans hp).trans (Nat.le_mul_of_pos_left _ (by decide))
  have he : A.rot (repeatWord v m) = A.rot v ^ m := repeat_eval A.letter v m
  have ht := ha (repeatWord v m) hl (by rw [he]; exact hg.le.trans (by norm_num))
  rw [he] at ht
  have h₁ : error P ≤ 1 / (horizon y : ℝ) := by
    simpa only [one_mul, error] using afford (e:=200) hy hp (by decide)
      (by exact_mod_cast (show 1 ≤ y by omega) : (1 : ℝ) ≤ y)
  refine ⟨m, hm, hb, ((le_add_of_nonneg_right (norm_nonneg _)).trans ht).trans h₁,?_⟩
  rw [scaleBy_shift, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have h₂ := (le_add_of_nonneg_left (gap_nonneg _ _)).trans ht
  exact (mul_le_mul_of_nonneg_left h₂ hc).trans (afford hy hp (by decide) hc')

lemma fresh_labels (hy : 100 ≤ y) (hp : horizon y * y ^ 2 ≤ P)
    (hr : finrank ℝ E ≤ d) (hc : 0 ≤ c) (hc' : c ≤ (y : ℝ))
    (ha : Relations A P (error P)) :
    Labelled (scaleBy A c) d y := by
  obtain ⟨f, hf⟩ := HexRotation.classes A hr ha
  have h₀ : 1 ≤ horizon y := Nat.cast_pos.mp (horizon_pos (by omega))
  have hl := (Nat.le_mul_of_pos_right (horizon y) (pow_pos (by omega : 0 < y) 2)).trans hp
  let inc (v : {v : List J // v.length ≤ horizon y}) :
      {v : List J // v.length ≤ P} := ⟨v.val, v.property.trans hl⟩
  refine ⟨fun v => f (inc v), fun u v huv => ?_⟩
  rw [scaleBy_shift, scaleBy_shift,← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (hf (inc u) (inc v) huv).2 hc).trans ?_
  rw [mul_left_comm]
  have hx := afford (e:=200) hy hp (by decide) hc'
  refine (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have ht : 2 ≤ horizon y :=
    le_trans (by omega : 2 ≤ y) (le_self_pow₀ (by omega) (by decide))
  rw [← mul_div_assoc, mul_one, div_le_one (Nat.cast_pos.mpr h₀)]
  exact_mod_cast ht

variable [Fintype J] {w : J → ℝ}

theorem Phase.renew (p : Phase A w n (observation n) d ((n : ℝ) ^ 1000000000) h)
    (s : Scale r n) (hh : 1000000000000 / r < h) (hd : (d : ℝ) ≤ 2 / h) (hd' : 1 ≤ d)
    (ha : Relations A (observation n) (error (observation n))) :
    ∃ c : ℝ, Packet (scaleBy A c) w (child r) (size (child r)) := by
  let y := size (child r)
  let z := ∑ i, w i * ‖A.step i‖ ^ 2
  have hh' := (s.peak hh).1
  have hy : (100 : ℝ) ≤ y := by exact_mod_cast s.next_size
  have hz : h / 5 ≤ z := by
    have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd'
    refine le_trans ?_ p.variance
    linarith only [mul_le_mul_of_nonneg_right h₁ hh'.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)) hh'.le]
  obtain ⟨c, hc, hc', he⟩ := renormalize (by positivity) (lt_of_lt_of_le (by positivity) hz)
    (normalize_price hy hh' (s.next_factor hh) hz)
  have hc'' : c ≤ (y : ℝ) := by linarith only [hc', hy]
  have hr := p.rank.trans (s.rank hh hd)
  refine ⟨c, p.nn, p.total,?_,?_,?_, fresh_periods s.next_size s.next_cost
    (Scale.next_rank hr) hc hc'' ha, fresh_labels s.next_size s.next_cost hr hc hc'' ha⟩
  · intro a
    change ‖c • A.step a‖ ≤ (y : ℝ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (p.bounded a) hc).trans (by linarith only [hc'])
  · change ‖∑ i, w i • c • A.step i‖ ≤ _
    rw [scaled_mean _ _ hc]
    have hp : (2 : ℝ) ≤ observation n := by linarith only [s.budget.time_large]
    have hm := p.mean.trans (room_le hp (le_rfl : 20 ≤ 20))
    exact (mul_le_mul_of_nonneg_left hm hc).trans (afford s.next_size s.next_cost (by decide) hc'')
  · exact (scaled_second w A.step c).trans he

theorem Phase.finish (p : Phase A w n (observation n) d ((n : ℝ) ^ 1000000000) h)
    (s : Scale r n) (hh : 1000000000000 / r < h) (hd : (d : ℝ) ≤ 2 / h) (hd' : 1 ≤ d)
    (ha : Relations A (observation n) (error (observation n)))
    (hs : d < 2000000000000000) : False := by
  have hp : (2 : ℝ) ≤ observation n := by linarith only [s.budget.time_large]
  have hl : 0 < log n := by linarith only [s.large]
  obtain ⟨h₀, h₁, _⟩ := s.peak hh
  exact HexRotation.small_impossible A w s.budget p.rank (s.small_cost (s.rank hh hd) hs)
    (trace_floor s.budget hl h₁ hd') p.nn p.total p.jump (p.mean.trans (room_le hp (by decide)))
    ((le_add_of_nonneg_right (by positivity)).trans p.variance) ha

end
end PolyWalk

end

-- PolyWalkDescent
section

/-! # Descent on the label budget

The inductive parameter bounds the logarithm of the number of labels
by a constant times its square. There is no dimension restriction on
the ambient space or bound on the size of the alphabet.
-/
namespace PolyWalk
open RotationWord HexRotation Real Module

/-- The uniform condition on obstruction used in the poly walk argument. -/
def Obstruction (r : ℕ) : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Action J E} {w : J → ℝ} {n : ℕ},
      Scale r n → Packet A w r n → False

theorem impossible (r : ℕ) : Obstruction r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro J E _ _ _ _ A w n s l
    obtain ⟨c, b⟩ := l.brief s.lower
    obtain ⟨h, Q, H, v, hh, hQ, hd, hv⟩ := b.retain s l.labels
    obtain ⟨B, p⟩ := hv.compress s hh hd l.periods
    have hl : 0 < log n := by linarith only [s.large]
    refine p.terminal s.budget hl (s.peak hh).2.1 hd False ?_
    intro F _ _ _ C q ha
    by_cases hs : finrank ℝ Q < 2000000000000000
    · exact q.finish s hh hd hQ ha hs
    have hy : Scale (child r) (size (child r)) := ⟨(le_of_not_gt hs).trans (s.rank hh hd), rfl⟩
    obtain ⟨a, hc⟩ := q.renew s hh hd hQ ha
    exact ih (child r) s.child_bounds.2.2 hy hc

end PolyWalk

end

-- PolyWalkRoot
section

/-! # Applying the obstruction to a word ball

Use the endpoint of each word as its label. Bounded orders give exact
periods on the initial scale. Only the subsequent compressed laws
need the error terms in the abstract obstruction.
-/
namespace PolyWalk
open RotationWord Walk Hexagon WordBall Diameter Equiv Real
noncomputable section

variable {X E : Type} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset (Perm X)} {r n T : ℕ}

/-- The numerical root action used in the poly walk estimate. -/
def rootAction (M : Model S E T) (hs : ∀ g ∈ S, g⁻¹ ∈ S) : Action S E where
  letter a := walkHom M a.val
  step a := M.b a.val
  rev a := ⟨a.val⁻¹, hs _ a.property⟩
  undo a := map_inv (walkHom M) a.val

variable (M : Model S E T) (hs : ∀ g ∈ S, g⁻¹ ∈ S)

lemma root_rot (v : List S) :
    (rootAction M hs).rot v = walkHom M (v.map Subtype.val).prod := by
  induction v with
  | nil => simp [Action.rot]
  | cons a v ih =>
    rw [List.map_cons, List.prod_cons, map_mul,← ih]
    rfl

lemma root_shift (v : List S) :
    (rootAction M hs).shift v = M.b (v.map Subtype.val).prod := by
  induction v with
  | nil => simp [Action.shift, M.zero]
  | cons a v ih =>
    rw [List.map_cons, List.prod_cons, M.add, Action.shift, ih]
    rfl

lemma root_mean (hn : 1 ≤ n) (ht : horizon n ≤ T) :
    ‖∑ i, M.w i • (rootAction M hs).step i‖ ≤ 1 / (horizon n : ℝ) := by
  have ht' := horizon_pos hn
  have h₁ : 1 ≤ T := (Nat.cast_pos.mp ht').trans_le ht
  have hm := M.small_eps h₁ h₁
  rw [Nat.cast_one, sqrt_one, one_mul,← one_div] at hm
  refine hm.trans (one_div_le_one_div_of_le ht' ?_)
  exact (Nat.cast_le.mpr ht).trans
    (le_self_pow₀ (by exact_mod_cast h₁) (by decide))

variable [DecidableEq X]

lemma root_mem (v : List S) (hv : v.length ≤ T) : (v.map Subtype.val).prod ∈ ball S T := by
  refine mem_ball.mpr ⟨v.map Subtype.val,?_,?_, rfl⟩
  · intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    exact a.property
  · rwa [List.length_map]

lemma root_periods (hn : Fintype.card X ≤ n) (ht : horizon n ≤ T)
    (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card X) ^ 2) :
    (rootAction M hs).PowerBound (horizon n) n (1 / (horizon n : ℝ)) := by
  refine (rootAction M hs).powerBound_of_relations Subtype.val (fun v hv =>
    (ho _ (root_mem v (hv.trans ht))).trans (Nat.pow_le_pow_left hn _)) ?_
  intro v _ he
  rw [root_rot, root_shift, he, map_one, M.zero, gap_self, norm_zero, zero_add]
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

lemma root_labels (ht : horizon n ≤ T) (hb : (ball S T).card ≤ 128 ^ (r ^ 2)) :
    Labelled (rootAction M hs) r n := by
  let f : (ball S T) ↪ Fin (128 ^ (r ^ 2)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (ball S T))).toEmbedding.trans (Fin.castLEEmb hb)
  let val (v : {v : List S // v.length ≤ horizon n}) : (ball S T) :=
    ⟨(v.val.map Subtype.val).prod, root_mem _ (v.property.trans ht)⟩
  refine ⟨fun v => f (val v), fun u v huv => ?_⟩
  have he : (u.val.map Subtype.val).prod = (v.val.map Subtype.val).prod :=
    congrArg Subtype.val (f.injective huv)
  rw [root_shift, root_shift, he, sub_self, norm_zero]
  exact zero_le_one

theorem ball_growth (a : Ready S) (s : Scale r n)
    (hn : 2 * (Fintype.card X) ^ 2 ≤ n) (ht : horizon n ≤ T)
    (ht' : (Fintype.card X) ^ 10 ≤ T)
    (hm : ¬ Covers S (T ^ 40)) (ho : ∀ g ∈ ball S T, orderOf g ≤ (Fintype.card X) ^ 2) :
    128 ^ (r ^ 2) < (ball S T).card := by
  have h₀ := (by decide : 2 ≤ 10 ^ 16).trans a.degree
  have hx : Fintype.card X ≤ n :=
    (le_self_pow₀ (by omega : 1 ≤ Fintype.card X) (by decide : 2 ≠ 0)).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans hn)
  unfold Covers at hm
  push Not at hm
  obtain ⟨y, hy, hy'⟩ := hm
  obtain ⟨M⟩ := exists_model a.symm h₀ ht' a.few a.gen y hy hy'
  apply lt_of_not_ge
  intro hb
  refine impossible r (A:=rootAction M a.symm) (w:=M.w) s
    ⟨M.nn, M.total,?_, root_mean M a.symm (by omega) ht, M.second,
      root_periods M a.symm hx ht ho, root_labels M a.symm ht hb⟩
  intro i
  exact (M.bound i).trans (by exact_mod_cast hn)

end
end PolyWalk

end

-- PolyWalkBounded
section

/-! # A polynomial radius for the bounded-order alternative

For K at least one and at least H, choose r = K ceil(log m),
where m is the degree. The time spent on the first scale is at
most m^(200 K 10^18). Each subsequent scale fits inside that time.
-/
namespace PolyWalk
open Real Hexagon WordBall
noncomputable section

/-- The cost given by `200 * K * 1000000000000000000`. -/
def cost (K : ℕ) := 200 * K * 1000000000000000000
/-- The start given by `⌈exp (2000000000000000 : ℝ)⌉₊`. -/
def start := ⌈exp (2000000000000000 : ℝ)⌉₊

variable {m n r K : ℕ} {H : ℝ}

lemma cost_large (hk : 1 ≤ K) : 10 ≤ cost K := by
  unfold cost
  omega

lemma start_log (hm : start ≤ m) : 2000000000000000 ≤ log m := by
  have h : exp (2000000000000000 : ℝ) ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  simpa only [log_exp] using log_le_log (exp_pos _) h

lemma start_scale (hm : start ≤ m) (hk : 1 ≤ K)
    (hr : r = K * ⌈log m⌉₊) : Scale r (size r) := by
  have hh := (start_log hm).trans (Nat.le_ceil (log m))
  refine ⟨?_, rfl⟩
  rw [hr]
  exact le_trans (by exact_mod_cast hh : 2000000000000000 ≤ ⌈log m⌉₊)
    (Nat.le_mul_of_pos_left _ hk)

lemma start_room (hm : 2 ≤ m) (hl : 1 ≤ log m) (hk : 1 ≤ K)
    (hr : r = K * ⌈log m⌉₊) (s : Scale r n) : 2 * m ^ 2 ≤ n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) s.lower
  have hh : log m ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr (hr.symm ▸
    Nat.le_mul_of_pos_left _ hk))
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [hh, s.exponent, hl, log_two_lt_d9]

lemma start_time (hm : 2 ≤ m) (hl : 1 ≤ log m)
    (hr : r = K * ⌈log m⌉₊) (s : Scale r n) :
    horizon n ≤ m ^ (cost K) := by
  have hn := horizon_pos (show 1 ≤ n by have := s.lower; omega)
  have hm' : 0 < (m : ℝ) := by positivity
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  apply (log_le_log_iff hn (pow_pos hm' _)).mp
  rw [horizon, Nat.cast_pow, log_pow, log_pow, cost, s.eq, size, Nat.cast_pow, log_pow]
  push_cast
  have hu : (r : ℝ) ≤ K * (2 * log m) := by
    rw [hr, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact (Nat.ceil_lt_add_one (by linarith only [hl] : 0 ≤ log m)).le.trans (by linarith)
  have ht := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [hu, ht, Nat.cast_nonneg (α:=ℝ) r]

lemma start_count (hl : 1 ≤ log m) (hk : 1 ≤ K) (hh : H ≤ K)
    (hr : r = K * ⌈log m⌉₊) :
    H * (log m) ^ 2 ≤ log ((128 ^ (r ^ 2) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, log_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h₁ : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have h₂ : 1 ≤ log 128 := by
    have ht := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by norm_num : (2 : ℝ) ^ 2 ≤ 128)
    rw [log_pow, Nat.cast_ofNat] at ht
    linarith only [ht, log_two_gt_d9]
  have hb : (K : ℝ) * log m ≤ r := by
    rw [hr, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h₂)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ h₁ (by decide))) (sq_nonneg _)

theorem bounded_order_at (hk : 1 ≤ K) (hh : H ≤ K) :
    BoundedOrder H (cost K) start := by
  intro X _ _ S m hm a hno ho
  have hm' : 2 ≤ m := (by decide : 2 ≤ 10 ^ 16).trans a.degree
  have hl : 1 ≤ log m := by linarith only [start_log hm]
  let r := K * ⌈log m⌉₊
  have s : Scale r (size r) := start_scale hm hk rfl
  have hb := ball_growth a s (start_room hm' hl hk rfl s) (start_time hm' hl rfl s)
    (Nat.pow_le_pow_right (by omega : 0 < m) (cost_large hk)) hno ho
  exact (start_count hl hk hh rfl).trans
    (log_le_log (Nat.cast_pos.mpr (pow_pos (by decide) _)) (Nat.cast_le.mpr hb.le))

theorem bounded_order (H : ℝ) (hp : 0 < H) :
    ∃ b n₀ : ℕ, 1 ≤ b ∧ Hexagon.BoundedOrder H b n₀ := by
  have hk : 1 ≤ ⌈H⌉₊ := Nat.ceil_pos.mpr hp
  exact ⟨cost ⌈H⌉₊, start, (by decide : 1 ≤ 10).trans (cost_large hk),
    bounded_order_at hk (Nat.le_ceil _)⟩

end
end PolyWalk

end

end

-- PolyTupleNorms.lean
section

-- PolyManyProbe
section

/-! # Testing a tuple walk against two vectors in counting norm -/
namespace PolyDiam.ManyStep
open Equiv Finset Real LowDegree PrefixMixing Law MatrixTransfer
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The form given by `p.E fun g => ∑ P, ∑ z, v P z * u (onTuple i g P) (postperm (Fin s) g z)`. -/
def form (i s : ℕ) (p : Prob V) (v u : Tuple V i → (Fin s → V) → ℝ) : ℝ :=
  p.E fun g => ∑ P, ∑ z, v P z * u (onTuple i g P) (postperm (Fin s) g z)

/-- The uniform condition on prefix bound used in the many step argument. -/
def PrefixBound (i : ℕ) (p : Prob V) (δ : ℝ) : Prop :=
  ∀ x y : Tuple V i → ℝ, (∑ P, x P ^ 2) ≤ 1 → (∑ P, y P ^ 2) ≤ 1 →
    |p.E (fun g => ∑ P, x P * y (onTuple i g P)) -
      (Prob.unif V).E (fun g => ∑ P, x P * y (onTuple i g P))| ≤ δ

/-- The uniform condition on row bound used in the many step argument. -/
def RowBound (i s : ℕ) (p : Prob V) (ε : ℝ) : Prop :=
  ∀ v u : Tuple V i → (Fin s → V) → ℝ,
    (∀ P, harmonic prefixRow P (v P)) →
    (∑ P, ∑ z, v P z ^ 2) ≤ 1 → (∑ P, ∑ z, u P z ^ 2) ≤ 1 →
    |form i s p v u| ≤ ε

variable {i s : ℕ} {p : Prob V}

lemma form_sum (x y u : Tuple V i → (Fin s → V) → ℝ) :
    form i s p (x + y) u = form i s p x u + form i s p y u := by
  simp only [form, Prob.E, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

lemma form_sum_right (v x y : Tuple V i → (Fin s → V) → ℝ) :
    form i s p v (x + y) = form i s p v x + form i s p v y := by
  simp only [form, Prob.E, Pi.add_apply, mul_add, sum_add_distrib]

omit [DecidableEq V] in
lemma move_squares (u : Tuple V i → (Fin s → V) → ℝ) (g : Perm V) :
    (∑ P, ∑ z, u (onTuple i g P) (postperm (Fin s) g z) ^ 2) =
      ∑ P, ∑ z, u P z ^ 2 := by
  exact Fintype.sum_equiv (onTuple i g) _ _ fun P =>
    Fintype.sum_equiv (postperm (Fin s) g) _ _ fun z => rfl

end
end PolyDiam.ManyStep

end

-- PolySingular
section

/-! # Singular values of tuple walks
Taking the transpose merely reverses the relabelling. We use the left singular
vector, so that a harmonicity hypothesis is only needed on the first test. -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {j : ℕ} {p : Prob V} {δ : ℝ}

/-- Real vectors indexed by ordered injective tuples of length `j`. -/
abbrev Vec (V : Type) (j : ℕ) := Rows (Tuple V j)

/-- The diff given by `p.w g - (Prob.unif V).w g`. -/
def diff (p : Prob V) (g : Perm V) := p.w g - (Prob.unif V).w g

/-- The op given by `walk (diff p) (onTuple j)`. -/
def op (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (onTuple j)

/-- The tr given by `walk (diff p) (fun g => onTuple j g⁻¹)`. -/
def tr (j : ℕ) (p : Prob V) : Vec V j →ₗ[ℝ] Vec V j :=
  walk (diff p) (fun g => onTuple j g⁻¹)

/-- The sq op given by `(op j p).comp (tr j p)`. -/
def sqOp (j : ℕ) (p : Prob V) := (op j p).comp (tr j p)

theorem tr_pair (x y : Vec V j) :
    inner ℝ (tr j p x) y = inner ℝ x (op j p y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [tr, op, Real.inner_apply, walk_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Tuple V j)))]
  apply sum_congr rfl
  intro g _
  apply Fintype.sum_equiv (onTuple j g⁻¹)
  intro z
  have he : onTuple j g (onTuple j g⁻¹ z) = z := by
    ext a
    exact g.apply_symm_apply (z a)
  rw [he]
  ring

theorem sqSym (j : ℕ) (p : Prob V) : (sqOp j p).IsSymmetric := by
  intro x y
  change inner ℝ (op j p (tr j p x)) y = inner ℝ x (op j p (tr j p y))
  rw [real_inner_comm, ← tr_pair, real_inner_comm, tr_pair]

theorem tr_pair_eq (x y : Vec V j) :
    inner ℝ (tr j p x) y =
      p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
      (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) := by
  rw [tr_pair, PiLp.inner_apply]
  simp only [op, Real.inner_apply, walk_apply, mul_sum]
  rw [sum_comm, Prob.E, Prob.E, ← sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  rw [← sub_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by unfold diff; ring

theorem vec_sq {X : Type} [Fintype X] (x : Rows X) :
    ∑ z, x z ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem dot_zero_bound {X : Type} [Fintype X] (x : Rows X) (hd : 0 ≤ δ)
    (h : ∀ y : Rows X, ‖y‖ ≤ 1 → |inner ℝ x y| ≤ δ) : ‖x‖ ≤ δ := by
  by_cases hx : x = 0
  · simpa only [hx, norm_zero] using hd
  have hn := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne',
    abs_of_pos hn] at hh
  exact hh

theorem bound_scale {X : Type} [Fintype X] {T : Rows X →ₗ[ℝ] Rows X} (x : Rows X)
    (h : ∀ c : ℝ, ‖c • x‖ ≤ 1 → ‖T (c • x)‖ ≤ δ) :
    ‖T x‖ ≤ δ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have he : ‖(‖x‖⁻¹ : ℝ)‖ = ‖x‖⁻¹ := (Real.norm_eq_abs _).trans (abs_of_pos (inv_pos.mpr hn))
  have hh := h ‖x‖⁻¹ (by rw [norm_smul, he, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, norm_smul, he, inv_mul_le_iff₀ hn, mul_comm] at hh
  exact hh

theorem PrefixBound.tr_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖tr j p x‖ ≤ δ * ‖x‖ := by
  apply bound_scale
  intro c hc
  apply dot_zero_bound _ hd
  intro y hy
  rw [tr_pair_eq]
  exact h (c • x).ofLp y.ofLp
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hc)
    (by rw [vec_sq]; exact pow_le_one₀ (norm_nonneg _) hy)

theorem prefix_of_tr (hd : 0 ≤ δ) (h : ∀ x : Vec V j, ‖tr j p x‖ ≤ δ * ‖x‖) :
    PrefixBound j p δ := by
  intro x y hx hy
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  have ha : ‖a‖ ≤ 1 := by
    have hh : ‖a‖ ^ 2 ≤ 1 := (vec_sq a).symm.trans_le hx
    nlinarith
  have hb : ‖b‖ ≤ 1 := by
    have hh : ‖b‖ ^ 2 ≤ 1 := (vec_sq b).symm.trans_le hy
    nlinarith
  rw [← tr_pair_eq a b]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans
      ((h a).trans (mul_le_of_le_one_right hd ha)))

theorem PrefixBound.op_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖op j p x‖ ≤ δ * ‖x‖ := by
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [real_inner_comm, ← tr_pair]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((h.tr_contract hd y).trans (mul_le_of_le_one_right hd hy)) (norm_nonneg _))

theorem PrefixBound.sq_contract (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    (x : Vec V j) : ‖sqOp j p x‖ ≤ δ ^ 2 * ‖x‖ := by
  rw [sq, mul_assoc]
  exact (h.op_contract hd _).trans (mul_le_mul_of_nonneg_left (h.tr_contract hd _) hd)

end
end PolyDiam.ManyStep

end

-- PolyDelete
section

/-! # Deleting one coordinate of a singular vector -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

/-- The full given by `if h : Function.Injective x then f ⟨x, h⟩ else 0`. -/
def full (f : Vec V j) (x : Fin j → V) : ℝ :=
  if h : Function.Injective x then f ⟨x, h⟩ else 0

omit [Fintype V] in
lemma full_inj (f : Vec V j) (x : Tuple V j) : full f x = f x := dite_eq_left x.injective

omit [Fintype V] in
lemma full_nz (f : Vec V j) (x : Fin j → V) (hx : full f x ≠ 0) : Function.Injective x :=
  by_contra fun h => hx (dite_eq_right h)

lemma full_walk (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V j) (x : Fin j → V) :
    full (walk w (fun g => onTuple j (a g)) f) x =
    ∑ g, w g * full f (a g ∘ x) := by
  by_cases hx : Function.Injective x
  · rw [full, dite_eq_left hx, walk_apply]
    exact sum_congr rfl fun g _ => congrArg (w g * ·)
      (full_inj f (onTuple j (a g) ⟨x, hx⟩)).symm
  · rw [full, dite_eq_right hx]
    symm
    apply sum_eq_zero
    intro g _
    have hb : ¬Function.Injective (a g ∘ x) :=
      fun h => hx fun _ _ e => h (congrArg (a g) e)
    rw [full, dite_eq_right hb, mul_zero]

/-- The ins given by `r.insertNth (α := fun _ => V) y z`. -/
def ins (r : Fin (j + 1)) (z : Fin j → V) (y : V) : Fin (j + 1) → V :=
  r.insertNth (α := fun _ => V) y z

omit [DecidableEq V] [Fintype V] in
lemma ins_relabel (r : Fin (j + 1)) (z : Fin j → V) (g : Perm V) (y : V) :
    g ∘ ins r z y = ins r (g ∘ z) (g y) := by
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp [ins]
  · funext a
    simp [ins, Fin.removeNth]

/-- The numerical delete used in the many step estimate. -/
def delete (r : Fin (j + 1)) : Vec V (j + 1) →ₗ[ℝ] Vec V j where
  toFun f := WithLp.toLp 2 fun x => ∑ y, full f (ins r x y)
  map_add' f g := by
    ext x
    change ∑ y, full (f + g) (ins r x y) =
      (∑ y, full f (ins r x y)) + ∑ y, full g (ins r x y)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp
  map_smul' c f := by
    ext x
    change ∑ y, full (c • f) (ins r x y) = c * ∑ y, full f (ins r x y)
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    unfold full
    split <;> simp

lemma delete_walk (r : Fin (j + 1)) (w : Perm V → ℝ) (a : Perm V → Perm V)
    (f : Vec V (j + 1)) :
    walk w (fun g => onTuple j (a g)) (delete r f) =
    delete r (walk w (fun g => onTuple (j + 1) (a g)) f) := by
  ext x
  change (∑ g, w g * ∑ y, full f (ins r (a g ∘ x) y)) =
    ∑ y, full (walk w (fun g => onTuple (j + 1) (a g)) f) (ins r x y)
  simp_rw [full_walk, ins_relabel, mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun g _ =>
    (Equiv.sum_comp (a g) (fun y => w g * full f (ins r (a g ∘ x) y))).symm

lemma delete_sq (r : Fin (j + 1)) (f : Vec V (j + 1)) :
    sqOp j p (delete r f) = delete r (sqOp (j + 1) p f) := by
  change op j p (tr j p (delete r f)) = delete r (op (j + 1) p (tr (j + 1) p f))
  rw [tr, delete_walk r _ (fun g => g⁻¹)]
  exact delete_walk r _ id _

theorem high_harmonic (h : PrefixBound j p δ) (hd : 0 ≤ δ)
    {a : ℝ} {f : Vec V (j + 1)} (he : sqOp (j + 1) p f = a • f)
    (ha : δ ^ 2 < |a|) : HarmonicFill.Harmonic (full f) := by
  intro r z
  have heq (y : V) : Function.update z r y = ins r (z ∘ r.succAbove) y := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    exact ⟨by simp,
      (Function.update_comp_eq_of_forall_ne z y r.succAbove_ne).symm⟩
  simp_rw [heq]
  by_cases hn : Function.Injective (z ∘ r.succAbove)
  · have hh := kernel_of_large_eigen (delete r) (delete_sq r) (h.sq_contract hd) he ha
    exact congrArg (fun t : Vec V j => t ⟨_, hn⟩) hh
  · apply sum_eq_zero
    intro y _
    apply dite_eq_right
    intro hin
    apply hn
    have hh := hin.comp (Fin.succAbove_right_injective (p:=r))
    simpa only [ins, Function.comp_def, Fin.insertNth_apply_succAbove] using hh

end
end PolyDiam.ManyStep

end

-- PolySlice
section

/-! # Passing to prefix and suffix rows -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

/-- The slice given by `HarmonicFill.row finSumFinEquiv (full f) P`. -/
def slice (i s : ℕ) (f : Vec V (i + s)) (P : Tuple V i) : (Fin s → V) → ℝ :=
  HarmonicFill.row finSumFinEquiv (full f) P

lemma slice_harmonic {f : Vec V (i + s)} (hf : HarmonicFill.Harmonic (full f))
    (P : Tuple V i) : harmonic prefixRow P (slice i s f P) := by
  refine ⟨?_, fun z a => row_harmonic hf finSumFinEquiv P a z⟩
  intro z hz
  by_contra he
  have hs := row_supported (full_nz f) finSumFinEquiv P z he
  exact hz ⟨hs.1, fun a b hab => hs.2 a (mem_image.mpr ⟨b, mem_univ _, hab.symm⟩)⟩

omit [DecidableEq V] in
lemma sum_slices (i s : ℕ) (f : (Fin (i + s) → V) → ℝ)
    (hf : ∀ x, ¬Function.Injective x → f x = 0) :
    (∑ P : Tuple V i, ∑ z : Fin s → V, HarmonicFill.row finSumFinEquiv f P z) =
    ∑ x : Tuple V (i + s), f x := by
  rw [← inj_sum f _ (fun _ => rfl) hf, ← (splitTuple finSumFinEquiv V).symm.sum_comp f,
      Fintype.sum_prod_type]
  symm
  apply inj_sum _ _ (fun _ => rfl)
  intro y hy
  apply sum_eq_zero
  intro z _
  apply hf
  intro he
  apply hy
  intro a b hab
  have eq : finSumFinEquiv (Sum.inl a : Fin i ⊕ Fin s) =
      finSumFinEquiv (Sum.inl b) := he (by simp [splitTuple, hab])
  exact Sum.inl.inj (finSumFinEquiv.injective eq)

lemma slice_sq (i s : ℕ) (f : Vec V (i + s)) :
    ∑ P, ∑ z, slice i s f P z ^ 2 = ‖f‖ ^ 2 := by
  have h := sum_slices i s (fun x => full f x ^ 2) (by
    intro x hx
    simp only [full, dite_eq_right hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
  simp only [full_inj] at h
  exact h.trans (vec_sq f)

omit [Fintype V] [DecidableEq V] in
lemma combined_move (g : Perm V) (P : Fin i → V) (z : Fin s → V) :
    g ∘ ((splitTuple finSumFinEquiv V).symm (P, z)) =
    (splitTuple finSumFinEquiv V).symm (g ∘ P, g ∘ z) := by
  funext j
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective j
  cases a <;> simp [splitTuple]

lemma slice_form (i s : ℕ) (f u : Vec V (i + s)) (p : Prob V) :
    form i s p (slice i s f) (slice i s u) =
    p.E (fun g => ∑ x, f x * u (onTuple (i + s) g x)) := by
  apply congrArg p.E
  funext g
  have h := sum_slices i s (fun x => full f x * full u (g ∘ x)) (by
    intro x hx; rw [full, dite_eq_right hx, zero_mul])
  simp only [HarmonicFill.row, combined_move, full_inj] at h
  simp_rw [show ∀ x : Tuple V (i + s), full u (g ∘ x) = u (onTuple (i + s) g x)
    from fun x => full_inj u (onTuple (i + s) g x)] at h
  exact h

theorem harmonic_zero_sum {f : Vec V j} (hj : 1 ≤ j)
    (h : HarmonicFill.Harmonic (full f)) : ∑ x, f x = 0 := by
  classical
  let i : Fin j := ⟨0, hj⟩
  let e := Equiv.funSplitAt i V
  rw [← inj_sum (full f) _ (full_inj f) (fun _ hx => dite_eq_right hx),
    ← e.symm.sum_comp (full f), Fintype.sum_prod_type_right]
  apply sum_eq_zero
  intro y _
  cases isEmpty_or_nonempty V with
  | inl hm => exact sum_of_isEmpty _
  | inr hn =>
    obtain ⟨b⟩ := hn
    have aux (a : V) : Function.update (e.symm (b, y)) i a = e.symm (a, y) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [e, Equiv.funSplitAt]
      · simp [e, Equiv.funSplitAt, hl]
    simpa only [aux] using h i (e.symm (b, y))

lemma uniform_zero_dot {f u : Tuple V j → ℝ} (h : ∑ x, f x = 0) :
    (Prob.unif V).E (fun g => ∑ x, f x * u (onTuple j g x)) = 0 := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  have hh (x : Tuple V j) :
      ∑ g, (Prob.unif V).w g * (f x * u (onTuple j g x)) =
      f x * ∑ y, (Fintype.card (Tuple V j) : ℝ)⁻¹ * u y := by
    rw [← Prob.E_unif x u, Prob.E, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [hh]
  rw [← sum_mul, h, zero_mul]

theorem row_contract (hr : RowBound i s p δ) (hd : 0 ≤ δ) (hs : 1 ≤ s)
    {f : Vec V (i + s)} (hf : HarmonicFill.Harmonic (full f)) :
    ‖tr (i + s) p f‖ ≤ δ * ‖f‖ := by
  apply bound_scale
  intro c hc
  have hcf : HarmonicFill.Harmonic (full (c • f)) := by
    have eq : ∀ x, full (c • f) x = c * full f x := fun x => by
      unfold full; split <;> simp
    intro a z
    simp_rw [eq,← mul_sum, hf a z, mul_zero]
  apply dot_zero_bound _ hd
  intro u hu
  rw [tr_pair_eq, uniform_zero_dot (harmonic_zero_sum (by omega) hcf), sub_zero,← slice_form]
  exact hr _ _ (slice_harmonic hcf) ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hc))
    ((slice_sq _ _ _).trans_le (pow_le_one₀ (norm_nonneg _) hu))

end
end PolyDiam.ManyStep

end

-- PolyLift
section

/-! # The lifting argument of page A2 -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

theorem extend_one (hd : 0 ≤ δ) (h : PrefixBound j p δ)
    (hr : ∃ i s, i + s = j + 1 ∧ 1 ≤ s ∧ RowBound i s p δ) :
    PrefixBound (j + 1) p δ := by
  have hs : ((tr (j + 1) p).comp (op (j + 1) p)).IsSymmetric := by
    intro x y
    change inner ℝ (tr (j + 1) p (op (j + 1) p x)) y =
      inner ℝ x (tr (j + 1) p (op (j + 1) p y))
    rw [tr_pair, real_inner_comm (tr (j + 1) p (op (j + 1) p y)), tr_pair, real_inner_comm]
  apply prefix_of_tr hd
  apply bound_of_eigen (sqSym (j + 1) p) hs _ (fun _ => rfl) hd
  intro a x he
  rcases le_or_gt |a| (δ ^ 2) with ha|ha
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, tr_pair]
    change inner ℝ x (sqOp (j + 1) p x) ≤ _
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self a).trans ha) (sq_nonneg _)
  · have hh := high_harmonic h hd he ha
    obtain ⟨i, s, eq, hs', hr⟩ := hr
    have key : ∀ (l : ℕ), i + s = l → ∀ f : Vec V l, HarmonicFill.Harmonic (full f) →
        ‖tr l p f‖ ≤ δ * ‖f‖ := by
      rintro _ rfl f hf
      exact row_contract hr hd hs' hf
    exact key _ eq x hh

/-- At each degree one may choose the number of deferred coordinates separately. -/
theorem extend_general {m : ℕ} (hd : 0 ≤ δ) (h : PrefixBound k p δ)
    (hr : ∀ j, k < j → j ≤ m → ∃ i s, i + s = j ∧ 1 ≤ s ∧ RowBound i s p δ)
    (hkm : k ≤ m) : PrefixBound m p δ := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ l hkl ih =>
    exact extend_one hd (ih (fun j hj hjl => hr j hj (Nat.le_succ_of_le hjl)))
      (hr _ (Nat.lt_succ_of_le hkl) le_rfl)

end
end PolyDiam.ManyStep

end

-- PolyOperator
section

/-! # From relative errors to operator bounds and back -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

theorem op_value (x : Tuple V j) (y : Vec V j) :
    op j p y x = p.E (fun g => y (onTuple j g x)) -
    (Prob.unif V).E (fun g => y (onTuple j g x)) := by
  simp only [op, walk_apply, diff, Prob.E, sub_mul, sum_sub_distrib]

theorem dot_kernel (x y : Tuple V j → ℝ) :
    p.E (fun g => ∑ z, x z * y (onTuple j g z)) -
    (Prob.unif V).E (fun g => ∑ z, x z * y (onTuple j g z)) =
    ∑ z, ∑ w, (p.imageMass z w - (Fintype.card (Tuple V j) : ℝ)⁻¹) * (x z * y w) := by
  let a : Vec V j := WithLp.toLp 2 x
  let b : Vec V j := WithLp.toLp 2 y
  rw [← tr_pair_eq a b, tr_pair, PiLp.inner_apply]
  apply sum_congr rfl
  intro z _
  rw [Real.inner_apply, op_value, Prob.E_diff, mul_sum]
  exact sum_congr rfl fun w _ => by change x z * (_ * y w) = _; ring

theorem prefix_of_close (hd : 0 ≤ δ) (hp : Five.Close p j δ) : PrefixBound j p δ := by
  intro x y hx hy
  rw [dot_kernel]
  let N := (Fintype.card (Tuple V j) : ℝ)
  cases isEmpty_or_nonempty (Tuple V j) with
  | inl h => simpa only [sum_of_isEmpty, abs_zero] using hd
  | inr h =>
    have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hl (z w : Tuple V j) : |p.imageMass z w - N⁻¹| ≤ δ / N := by
      rw [le_div_iff₀ hn, mul_comm]
      have h' := hp z w
      have e : |N * (p.imageMass z w - N⁻¹)| ≤ δ := by
        rw [mul_sub, mul_inv_cancel₀ hn.ne']; exact h'
      rwa [abs_mul, abs_of_pos hn] at e
    calc
      _ ≤ ∑ z, ∑ w, δ / N * ((x z) ^ 2 + (y w) ^ 2) / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_))
        rw [abs_mul, mul_div_assoc]
        apply mul_le_mul (hl z w) _ (abs_nonneg _) (by positivity)
        rw [abs_mul]
        nlinarith [sq_nonneg (|x z| - |y w|), sq_abs (x z), sq_abs (y w)]
      _ = (δ / N * (N * (∑ z, x z ^ 2) + N * (∑ w, y w ^ 2))) / 2 := by
        simp only [← sum_div,← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, N]
      _ ≤ (δ / N * (N * 1 + N * 1)) / 2 := by gcongr
      _ = δ := by field_simp; ring

theorem precise_prefix (h : Precise p j) :
    PrefixBound j p ((Fintype.card V : ℝ) ^ (-100 * (j : ℝ))) :=
  prefix_of_close (by positivity) (h j le_rfl)

theorem PrefixBound.close (h : PrefixBound j p δ) :
    Five.Close p j (δ * (Fintype.card V : ℝ) ^ j) := by
  intro z w
  let a (x y : Tuple V j) : ℝ := if y = x then 1 else 0
  have ha (x : Tuple V j) : ∑ y, (a x y) ^ 2 ≤ 1 := by
    simp [a, ite_pow]
  have hh := h _ _ (ha z) (ha w)
  rw [dot_kernel] at hh
  simp only [a, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ,↓reduceIte] at hh
  let N := (Fintype.card (Tuple V j) : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he : N * p.imageMass z w - 1 = (p.imageMass z w - N⁻¹) * N := by
    rw [sub_mul, inv_mul_cancel₀ hn.ne', mul_comm]
  rw [he, abs_mul, abs_of_pos hn]
  exact mul_le_mul hh (by unfold N; exact_mod_cast Five.tuple_bound V j)
    hn.le ((abs_nonneg _).trans hh)

theorem PrefixBound.weaken {ε : ℝ} (h : PrefixBound j p δ) (he : δ ≤ ε) : PrefixBound j p ε :=
  fun x y hx hy => (h x y hx hy).trans he

end
end PolyDiam.ManyStep

end

-- PolyCopies
section

/-! # Taking independent copies in operator norm -/
namespace PolyDiam.ManyStep
open Real Finset Equiv LowDegree Law MatrixTransfer PrefixMixing HarmonicFill
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {i s j k : ℕ} {p : Prob V} {δ : ℝ}

variable {q : Prob V} {ε : ℝ} {W : ℕ} {S : Finset (Perm V)}

theorem op_product (p q : Prob V) (y : Vec V j) :
    op j (p.thenP q) y = op j p (op j q y) := by
  ext x
  rw [op_value, op_value]
  simp_rw [op_value, Prob.E_unif _ (fun t => y t)]
  rw [Prob.E_sub, Prob.E_sub, Prob.E_const, Prob.E_const, sub_sub_sub_cancel_right]
  rw [← Prob.E_unif x y.ofLp, ← Prob.unif_thenP q, Prob.E_thenP, Prob.E_thenP]
  simp only [onTuple_mul, Prob.unif_thenP]

theorem PrefixBound.product (h : PrefixBound j p δ) (hh : PrefixBound j q ε)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) : PrefixBound j (p.thenP q) (δ * ε) := by
  apply prefix_of_tr (mul_nonneg hd he)
  intro x
  apply dot_zero_bound _ (by positivity)
  intro y hy
  rw [tr_pair, op_product]
  have hl : ‖op j q y‖ ≤ ε := (hh.op_contract he y).trans (mul_le_of_le_one_right he hy)
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm (‖x‖)]
    exact mul_le_mul_of_nonneg_right ((h.op_contract hd _).trans
      (mul_le_mul_of_nonneg_left hl hd)) (norm_nonneg _))

theorem PrefixBound.copies (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Supported S (l * W) ∧ PrefixBound j q (δ ^ l) := by
  induction l, hl using Nat.le_induction with
  | base => rw [one_mul, pow_one]; exact ⟨p, hw, h⟩
  | succ l _ ih =>
    obtain ⟨q, hq, hq'⟩ := ih
    rw [pow_succ, Nat.succ_mul]
    exact ⟨_, hq.thenP hw, hq'.product h (by positivity) hd⟩

theorem PrefixBound.precise (h : PrefixBound j p δ) (hj : j ≤ Fintype.card V)
    (hc : δ * (Fintype.card V : ℝ) ^ j ≤ (Fintype.card V : ℝ) ^ (-100 * (j : ℝ))) :
    Precise p j := fun _ hi => Eleven.relative_mono hi hj fun x y => (h.close x y).trans hc

theorem PrefixBound.power (h : PrefixBound j p δ) (hd : 0 ≤ δ) (hw : p.Supported S W)
    (hj : j ≤ Fintype.card V) (l : ℕ) (hl : 1 ≤ l)
    (hc : δ ^ l * (Fintype.card V : ℝ) ^ j ≤ (Fintype.card V : ℝ) ^ (-100 * (j : ℝ))) :
    ExactAt S (l * W) j := by
  obtain ⟨q, hq, hq'⟩ := h.copies hd hw l hl
  exact ⟨q, hq, hq'.precise hj hc⟩

end
end PolyDiam.ManyStep

end

end

end BabaiDiameter
