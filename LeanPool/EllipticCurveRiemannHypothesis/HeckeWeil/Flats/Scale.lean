/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Oom

/-! # Hierarchy of scale parameters -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

/-- `⌜n⌝` is notation for `shield n`, an opaque identity that keeps large computations from being
unfolded. -/
scoped notation "⌜" n "⌝" => shield n

local notation "gap" => ⌜1000000000000000000⌝

/-- One choice of the hierarchy of natural number parameters, such as `k`, `M`, `R`, `p`, `T`, `P`,
`E`, `q`, with their growth constraints. -/
structure Scale where
  /-- The scale parameter `k`, with `1 ≤ k ≤ M`. -/
  k : ℕ
  /-- The scale parameter `M`, at least `gap`. -/
  M : ℕ
  /-- The scale parameter `R0`, at least `gap * M`. -/
  R0 : ℕ
  /-- The scale parameter `R`, at least `gap * R0`. -/
  R : ℕ
  /-- The binary exponent `dS` of `S`, at least `gap * R`. -/
  dS : ℕ
  /-- The scale parameter `S`, equal to `2 ^ dS`. -/
  S : ℕ
  /-- The binary exponent `dp` of `p`, equal to `M * S`. -/
  dp : ℕ
  /-- The binary exponent `dJ` of `J`, equal to `S ^ 2`. -/
  dJ : ℕ
  /-- The binary exponent `dH` of `H`, equal to `10 * dJ`. -/
  dH : ℕ
  /-- The binary exponent `dT` of `T`, equal to `S ^ 4`. -/
  dT : ℕ
  /-- The scale parameter `r0`, equal to `2 ^ R0`. -/
  r0 : ℕ
  /-- The scale parameter `r`, equal to `2 ^ R`. -/
  r : ℕ
  /-- The scale parameter `s`, equal to `2 ^ S`. -/
  s : ℕ
  /-- The scale parameter `p`, equal to `2 ^ dp`. -/
  p : ℕ
  /-- The scale parameter `J`, equal to `2 ^ dJ`. -/
  J : ℕ
  /-- The scale parameter `H`, equal to `2 ^ dH`. -/
  H : ℕ
  /-- The scale parameter `T`, equal to `2 ^ dT`. -/
  T : ℕ
  /-- The scale parameter `h`, a fixed large power of `p` with `h ≥ gap * dT`. -/
  h : ℕ
  /-- The scale parameter `P`, equal to `2 ^ h * h / s ^ 4`. -/
  P : ℕ
  /-- The scale parameter `E`, equal to `T * P`. -/
  E : ℕ
  /-- The scale parameter `q`, equal to `H / p ^ 20`. -/
  q : ℕ
  k_upper : k ≤ M
  k_lower : k ≥ 1
  M_lower : M ≥ gap
  R0_lower : R0 ≥ gap * M
  R_lower : R ≥ gap * R0
  dS_lower : dS ≥ gap * R
  S_eq : S = 2 ^ dS
  S_lower : S ≥ gap * dS
  dp_eq : dp = M * S
  dp_lower : dp ≥ gap * S
  dJ_eq : dJ = S ^ 2
  dJ_lower : dJ ≥ gap * dp
  dH_eq : dH = 10 * dJ
  dT_eq : dT = S ^ 4
  dT_lower : dT ≥ gap * dJ
  r0_eq : r0 = 2 ^ R0
  r_eq : r = 2 ^ R
  s_eq : s = 2 ^ S
  p_eq : p = 2 ^ dp
  J_eq : J = 2 ^ dJ
  H_eq : H = 2 ^ dH
  T_eq : T = 2 ^ dT
  h_eq : h = p ^ ⌜10000⌝
  h_lower : h ≥ gap * dT
  P_eq : P = 2 ^ h * h / s ^ 4
  E_eq : E = T * P
  q_eq : q = H / p ^ 20

namespace Scale

attribute [oom_hint] k_upper
  k_lower
  M_lower
  R0_lower
  R_lower
  dS_lower
  S_eq
  S_lower
  dp_eq
  dp_lower
  dJ_eq
  dJ_lower
  dH_eq
  dT_eq
  dT_lower
  r0_eq
  r_eq
  s_eq
  p_eq
  J_eq
  H_eq
  T_eq
  h_eq
  h_lower
  P_eq
  E_eq
  q_eq

variable (c : Scale)
@[oom_hint] theorem M_upper : c.M ≤ 2 ^ c.M := Nat.lt_two_pow_self.le
@[oom_hint] theorem R0_upper : c.R0 ≤ 2 ^ c.R0 := Nat.lt_two_pow_self.le
@[oom_hint] theorem R_upper : c.R ≤ 2 ^ c.R := Nat.lt_two_pow_self.le
@[oom_hint] theorem dS_upper : c.dS ≤ 2 ^ c.dS := Nat.lt_two_pow_self.le

open Filter

/-- `P c` holds for all scales `c` with the given `k` once `M`, `R0`, `R` and `dS` are chosen
successively large enough. -/
def Large (k : ℕ) (P : Scale → Prop) : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ R0 in atTop, ∀ᶠ R in atTop, ∀ᶠ dS in atTop,
  ∀ c : Scale, c.k = k → c.M = M → c.R0 = R0 → c.R = R → c.dS = dS → P c

namespace Large

variable {k : ℕ} {P Q : Scale → Prop}

theorem mono (h : Large k P) (f : ∀ c : Scale, c.k = k → P c → Q c) : Large k Q :=
  Eventually.mono h fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h c e u v w x =>
    f c e (h c e u v w x)

theorem and (h : Large k P) (j : Large k Q) : Large k fun c => P c ∧ Q c := by
  unfold Large at *
  filter_upwards [h, j] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b c e u v w x
  exact ⟨a c e u v w x, b c e u v w x⟩

private theorem square (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ => rw [pow_succ 2]; nlinarith

theorem exists_scale (h : Large k Q) (kpos : 1 ≤ k) : ∃ c : Scale, c.k = k ∧ Q c := by
  unfold Large at h
  obtain ⟨M, h, hk, hm⟩ := (h.and ((eventually_ge_atTop k).and
    (eventually_ge_atTop (2 * gap)))).exists
  have hm' : gap ≤ M := by oom
  obtain ⟨R0, h, ha⟩ := (h.and (eventually_ge_atTop (gap * M))).exists
  obtain ⟨R, h, hb⟩ := (h.and (eventually_ge_atTop (gap * R0))).exists
  obtain ⟨dS, hQ, hc⟩ := (h.and (eventually_ge_atTop (gap * R))).exists
  let S := 2 ^ dS
  let dp := M * S
  let dJ := S ^ 2
  let dH := 10 * dJ
  let dT := S ^ 4
  let r0 := 2 ^ R0
  let r := 2 ^ R
  let s := 2 ^ S
  let p := 2 ^ dp
  let J := 2 ^ dJ
  let H := 2 ^ dH
  let T := 2 ^ dT
  let h := p ^ ⌜10000⌝
  let P := 2 ^ h * h / s ^ 4
  let E := T * P
  let q := H / p ^ 20
  have Mu : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have Sq : dS ^ 2 ≤ S := square _ (by oom)
  have S_lower : S ≥ gap * dS := by oom
  have dp_lower : dp ≥ gap * S := by oom
  have dJ_lower : dJ ≥ gap * dp := by oom
  have dT_lower : dT ≥ gap * dJ := by oom
  have h_lower : h ≥ gap * dT := by oom
  let c : Scale := {
    k, M, R0, R, dS, S, dp, dJ, dH, dT, r0, r, s, p, J, H, T, h, P, E, q
    k_upper := hk
    k_lower := kpos
    M_lower := hm'
    R0_lower := ha
    R_lower := hb
    dS_lower := hc
    S_eq := rfl
    S_lower
    dp_eq := rfl
    dp_lower
    dJ_eq := rfl
    dJ_lower
    dH_eq := rfl
    dT_eq := rfl
    dT_lower
    r0_eq := rfl
    r_eq := rfl
    s_eq := rfl
    p_eq := rfl
    J_eq := rfl
    H_eq := rfl
    T_eq := rfl
    h_eq := rfl
    h_lower
    P_eq := rfl
    E_eq := rfl
    q_eq := rfl
  }
  exact ⟨c, rfl, hQ c rfl rfl rfl rfl rfl⟩

end Large

end Scale
end OAI.NumberTheory.HeckeWeil.Flats
