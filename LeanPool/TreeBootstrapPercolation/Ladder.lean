/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified for Lean Pool's toolchain and module layout.
module

public import LeanPool.TreeBootstrapPercolation.Definitions
public import LeanPool.TreeBootstrapPercolation.Basic
public import LeanPool.TreeBootstrapPercolation.Lifting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exact bootstrap evolution of a colored modular ladder -/

@[expose] public section

namespace FMS2311C83

/-! ## Section 1: Bijection Matching Rigidity & Modular Cycle Chord Impossibility -/

lemma equiv_eq_of_eq_or_pair {α : Type*} (g₁ g₂ : α ≃ α) (p₀ q₀ : α)
    (h : ∀ i : α, g₁ i = g₂ i ∨ (g₁ i = p₀ ∧ g₂ i = q₀)) :
    ∀ i : α, g₁ i = g₂ i := by
  intro i₁
  rcases h i₁ with h1 | ⟨hp₁, hq₁⟩
  · exact h1
  · by_cases hpq : p₀ = q₀
    · rw [hp₁, hq₁, hpq]
    · let i₂ := g₂.symm p₀
      have hg₂ : g₂ i₂ = p₀ := g₂.apply_symm_apply p₀
      rcases h i₂ with h2 | ⟨_, hq₂⟩
      · have hg₁ : g₁ i₂ = g₁ i₁ := by rw [h2, hg₂, hp₁]
        have hi : i₂ = i₁ := g₁.injective hg₁
        rw [hi, hq₁] at hg₂
        exact False.elim (hpq hg₂.symm)
      · rw [hg₂] at hq₂
        exact False.elim (hpq hq₂)

private lemma natCast_zmod_ne_zero {N n : ℕ} (h0 : 0 < n) (hN : n < N) :
    (n : ZMod N) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hN, ZMod.val_zero] at hv
  omega

private lemma natCast_zmod_ne_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hab hv

/-- Lemma 1A(1): if `π (i + 1) = π i + 1` for all `i ≠ 0` in `ZMod N` (`N ≥ 2`), then
`π i = i + π 0` for all `i`. -/
lemma zmod_shift_of_step {N : ℕ} (hN : 2 ≤ N) (π : ZMod N → ZMod N)
    (hstep : ∀ i : ZMod N, i ≠ 0 → π (i + 1) = π i + 1) :
    ∀ i : ZMod N, π i = i + π 0 := by
  have : NeZero N := ⟨by omega⟩
  have hind : ∀ d : ℕ, 1 + d ≤ N → π ((1 + d : ℕ) : ZMod N) = π 1 + (d : ZMod N) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro hm
        have hlt : 1 + m < N := by omega
        have hne0 : ((1 + m : ℕ) : ZMod N) ≠ 0 := natCast_zmod_ne_zero (by omega) hlt
        have hcast : ((1 + (m + 1) : ℕ) : ZMod N) = ((1 + m : ℕ) : ZMod N) + 1 := by
          push_cast
          ring
        rw [hcast, hstep _ hne0, ih (by omega)]
        push_cast
        ring
  have h1 : π 1 = 1 + π 0 := by
    have htop := hind (N - 1) (by omega)
    have hN1 : 1 + (N - 1) = N := by omega
    rw [hN1, ZMod.natCast_self] at htop
    have hcastN1 : ((N - 1 : ℕ) : ZMod N) = -1 := by
      have : ((N - 1 : ℕ) : ZMod N) + 1 = ((N - 1 + 1 : ℕ) : ZMod N) := by push_cast; ring
      have hN_eq : N - 1 + 1 = N := by omega
      rw [hN_eq, ZMod.natCast_self] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hcastN1] at htop
    calc π 1 = (π 1 + (-1)) + 1 := by ring
      _ = π 0 + 1 := by rw [← htop]
      _ = 1 + π 0 := by ring
  intro i
  rcases Nat.eq_zero_or_pos i.val with hv0 | hv_pos
  · have hi0 : i = 0 := by
      rw [← ZMod.natCast_zmod_val i, hv0]
      simp
    rw [hi0]
    ring
  · have hval_lt : i.val < N := i.val_lt
    have heq_d : 1 + (i.val - 1) = i.val := by omega
    have hi_eq := hind (i.val - 1) (by omega)
    rw [heq_d, ZMod.natCast_zmod_val, h1] at hi_eq
    have hcast_i : (1 : ZMod N) + ((i.val - 1 : ℕ) : ZMod N) = i := by
      calc (1 : ZMod N) + ((i.val - 1 : ℕ) : ZMod N)
          = ((1 + (i.val - 1) : ℕ) : ZMod N) := by push_cast; ring
        _ = (i.val : ZMod N) := by rw [heq_d]
        _ = i := ZMod.natCast_zmod_val i
    rw [hi_eq]
    calc (1 + π 0) + ((i.val - 1 : ℕ) : ZMod N)
        = (1 + ((i.val - 1 : ℕ) : ZMod N)) + π 0 := by ring
      _ = i + π 0 := by rw [hcast_i]

/-- Lemma 1A(2): no bijection `π : ZMod N ≃ ZMod N` (`N ≥ 3`) can embed `{i → i + 1 : i ≠ 0}`
into `D_N ∪ {p₀ → q₀}` while using a non-cycle chord `p₀ → q₀` (`q₀ ≠ p₀ + 1`). -/
lemma zmod_no_chord_spanning {N : ℕ} (hN : 3 ≤ N) (π : ZMod N ≃ ZMod N)
    (i₀ p₀ q₀ : ZMod N) (hi₀ : i₀ ≠ 0) (hp₀ : π i₀ = p₀) (hq₀ : π (i₀ + 1) = q₀)
    (hne_succ : q₀ ≠ p₀ + 1)
    (hstep : ∀ i : ZMod N, i ≠ 0 → (π (i + 1) = π i + 1 ∨ (π i = p₀ ∧ π (i + 1) = q₀))) :
    False := by
  have : NeZero N := ⟨by omega⟩
  have hstep_clean : ∀ i : ZMod N, i ≠ 0 → i ≠ i₀ → π (i + 1) = π i + 1 := by
    intro i hi0 hii₀
    rcases hstep i hi0 with h1 | ⟨hpi, _⟩
    · exact h1
    · exact False.elim (hii₀ (π.injective (hpi.trans hp₀.symm)))
  let k₀ : ℕ := i₀.val
  have hk₀_lt : k₀ < N := i₀.val_lt
  have hk₀_pos : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · exfalso
      apply hi₀
      rw [← ZMod.natCast_zmod_val i₀]
      change ((k₀ : ℕ) : ZMod N) = 0
      rw [h0]
      simp
    · exact hpos
  have hk₀_cast : (k₀ : ZMod N) = i₀ := ZMod.natCast_zmod_val i₀
  have hleft : ∀ r : ℕ, r ≤ k₀ - 1 → π ((k₀ - r : ℕ) : ZMod N) = p₀ - (r : ZMod N) := by
    intro r
    induction r with
    | zero =>
        intro _
        simp [hk₀_cast, hp₀]
    | succ r' ih =>
        intro hr'
        let m : ℕ := k₀ - (r' + 1)
        have hm_pos : 0 < m := by omega
        have hm_lt_k₀ : m < k₀ := by omega
        have hm_lt_N : m < N := by omega
        have hm_ne0 : (m : ZMod N) ≠ 0 := natCast_zmod_ne_zero hm_pos hm_lt_N
        have hm_nei₀ : (m : ZMod N) ≠ i₀ := by
          rw [← hk₀_cast]
          exact natCast_zmod_ne_of_lt hm_lt_N hk₀_lt (by omega)
        have hm_succ : ((m : ZMod N) + 1) = ((k₀ - r' : ℕ) : ZMod N) := by
          have hadd : m + 1 = k₀ - r' := by omega
          rw [← hadd]
          push_cast
          ring
        have hstep_m := hstep_clean (m : ZMod N) hm_ne0 hm_nei₀
        rw [hm_succ, ih (by omega)] at hstep_m
        change π ((m : ℕ) : ZMod N) = p₀ - ((r' + 1 : ℕ) : ZMod N)
        calc π (m : ZMod N) = (π (m : ZMod N) + 1) - 1 := by ring
          _ = (p₀ - (r' : ZMod N)) - 1 := by rw [← hstep_m]
          _ = p₀ - ((r' + 1 : ℕ) : ZMod N) := by push_cast; ring
  have hright : ∀ s : ℕ, s ≤ N - 1 - k₀ →
      π ((k₀ + 1 + s : ℕ) : ZMod N) = q₀ + (s : ZMod N) := by
    intro s
    induction s with
    | zero =>
        intro _
        have hcast0 : ((k₀ + 1 + 0 : ℕ) : ZMod N) = i₀ + 1 := by
          rw [Nat.add_zero]
          push_cast
          rw [hk₀_cast]
        rw [hcast0, hq₀]
        ring
    | succ s' ih =>
        intro hs'
        let m : ℕ := k₀ + 1 + s'
        have hm_gt_k₀ : k₀ < m := by omega
        have hm_lt_N : m < N := by omega
        have hm_ne0 : (m : ZMod N) ≠ 0 := natCast_zmod_ne_zero (by omega) hm_lt_N
        have hm_nei₀ : (m : ZMod N) ≠ i₀ := by
          rw [← hk₀_cast]
          exact natCast_zmod_ne_of_lt hm_lt_N hk₀_lt (by omega)
        have hm_succ : ((k₀ + 1 + (s' + 1) : ℕ) : ZMod N) = (m : ZMod N) + 1 := by
          have hadd : k₀ + 1 + (s' + 1) = m + 1 := by omega
          rw [hadd]
          push_cast
          ring
        rw [hm_succ, hstep_clean (m : ZMod N) hm_ne0 hm_nei₀, ih (by omega)]
        push_cast
        ring
  let δ : ZMod N := p₀ - q₀
  let d : ℕ := δ.val
  have hd_lt : d < N := δ.val_lt
  have hd_cast : (d : ZMod N) = p₀ - q₀ := ZMod.natCast_zmod_val δ
  have hd_ne_top : d ≠ N - 1 := by
    intro hd_eq
    apply hne_succ
    have h0 : (d : ZMod N) + 1 = 0 := by
      calc (d : ZMod N) + 1 = ((d + 1 : ℕ) : ZMod N) := by push_cast; ring
        _ = (N : ZMod N) := by
            have : d + 1 = N := by omega
            rw [this]
        _ = 0 := ZMod.natCast_self N
    rw [hd_cast] at h0
    calc q₀ = q₀ + ((p₀ - q₀) + 1) := by rw [h0, add_zero]
      _ = p₀ + 1 := by ring
  have hd_le : d ≤ N - 2 := by omega
  by_cases hcase : d ≤ N - 1 - k₀
  · have h1 := hleft 0 (by omega)
    have h2 := hright d hcase
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at h1
    rw [hd_cast] at h2
    have h2' : π ((k₀ + 1 + d : ℕ) : ZMod N) = p₀ := by
      rw [h2]
      ring
    have heq_in : ((k₀ : ℕ) : ZMod N) = ((k₀ + 1 + d : ℕ) : ZMod N) :=
      π.injective (h1.trans h2'.symm)
    rcases Nat.lt_or_eq_of_le (by omega : k₀ + 1 + d ≤ N) with hltN | heqN
    · exact natCast_zmod_ne_of_lt hk₀_lt hltN (by omega) heq_in
    · rw [heqN, ZMod.natCast_self, hk₀_cast] at heq_in
      exact hi₀ heq_in
  · let s : ℕ := N - 1 - k₀
    let r : ℕ := d - s
    have hr_pos : 1 ≤ r := by omega
    have hr_le : r ≤ k₀ - 1 := by omega
    have h1 := hleft r hr_le
    have h2 := hright s le_rfl
    have hs_top : k₀ + 1 + s = N := by omega
    rw [hs_top, ZMod.natCast_self] at h2
    have hsr : (s : ZMod N) + (r : ZMod N) = p₀ - q₀ := by
      have hadd : s + r = d := by omega
      calc (s : ZMod N) + (r : ZMod N) = ((s + r : ℕ) : ZMod N) := by push_cast; ring
        _ = (d : ZMod N) := by rw [hadd]
        _ = p₀ - q₀ := hd_cast
    have hval_eq : π ((k₀ - r : ℕ) : ZMod N) = π 0 := by
      rw [h1, h2]
      calc p₀ - (r : ZMod N) = q₀ + (p₀ - q₀) - (r : ZMod N) := by ring
        _ = q₀ + ((s : ZMod N) + (r : ZMod N)) - (r : ZMod N) := by rw [← hsr]
        _ = q₀ + (s : ZMod N) := by ring
    have hx_ne0 : ((k₀ - r : ℕ) : ZMod N) ≠ 0 :=
      natCast_zmod_ne_zero (by omega) (by omega)
    exact hx_ne0 (π.injective hval_eq)

/-- Lemma 1B(1): if `σ : ZMod k ≃ ZMod k` (`k ≥ 3`) satisfies `σ (j + 1) = σ j + 1` for all
`j ∉ {0, 1}`, then `σ j = j + σ 0` for all `j : ZMod k`. -/
lemma zmod_shift_of_step_two {k : ℕ} (hk : 3 ≤ k) (σ : ZMod k ≃ ZMod k)
    (hstep : ∀ j : ZMod k, j ≠ 0 → j ≠ 1 → σ (j + 1) = σ j + 1) :
    ∀ j : ZMod k, σ j = j + σ 0 := by
  have : NeZero k := ⟨by omega⟩
  have hind : ∀ d : ℕ, 2 + d ≤ k → σ ((2 + d : ℕ) : ZMod k) = σ 2 + (d : ZMod k) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro hm
        have hlt : 2 + m < k := by omega
        have hne0 : ((2 + m : ℕ) : ZMod k) ≠ 0 := natCast_zmod_ne_zero (by omega) hlt
        have hne1 : ((2 + m : ℕ) : ZMod k) ≠ 1 := by
          simpa using natCast_zmod_ne_of_lt hlt (by omega : 1 < k) (by omega)
        have hcast : ((2 + (m + 1) : ℕ) : ZMod k) = ((2 + m : ℕ) : ZMod k) + 1 := by
          push_cast
          ring
        rw [hcast, hstep _ hne0 hne1, ih (by omega)]
        push_cast
        ring
  have h2 : σ 2 = 2 + σ 0 := by
    have htop := hind (k - 2) (by omega)
    have hk2 : 2 + (k - 2) = k := by omega
    rw [hk2, ZMod.natCast_self] at htop
    have hcast_k2 : ((k - 2 : ℕ) : ZMod k) = -2 := by
      have : ((k - 2 : ℕ) : ZMod k) + 2 = ((k - 2 + 2 : ℕ) : ZMod k) := by push_cast; ring
      have hk_eq : k - 2 + 2 = k := by omega
      rw [hk_eq, ZMod.natCast_self] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hcast_k2] at htop
    calc σ 2 = (σ 2 + (-2)) + 2 := by ring
      _ = σ 0 + 2 := by rw [← htop]
      _ = 2 + σ 0 := by ring
  have hnot1 : ∀ j : ZMod k, j ≠ 1 → σ j = j + σ 0 := by
    intro j hj1
    rcases Nat.eq_zero_or_pos j.val with hv0 | hv_pos
    · have hj0 : j = 0 := by
        rw [← ZMod.natCast_zmod_val j, hv0]
        simp
      rw [hj0]
      ring
    · have hv_ne1 : j.val ≠ 1 := by
        intro hv1
        apply hj1
        rw [← ZMod.natCast_zmod_val j, hv1]
        simp
      have hv_ge2 : 2 ≤ j.val := by omega
      have hval_lt : j.val < k := j.val_lt
      have heq_d : 2 + (j.val - 2) = j.val := by omega
      have hj_eq := hind (j.val - 2) (by omega)
      rw [heq_d, ZMod.natCast_zmod_val, h2] at hj_eq
      have hcast_j : (2 : ZMod k) + ((j.val - 2 : ℕ) : ZMod k) = j := by
        calc (2 : ZMod k) + ((j.val - 2 : ℕ) : ZMod k)
            = ((2 + (j.val - 2) : ℕ) : ZMod k) := by push_cast; ring
          _ = (j.val : ZMod k) := by rw [heq_d]
          _ = j := ZMod.natCast_zmod_val j
      rw [hj_eq]
      calc (2 + σ 0) + ((j.val - 2 : ℕ) : ZMod k)
          = (2 + ((j.val - 2 : ℕ) : ZMod k)) + σ 0 := by ring
        _ = j + σ 0 := by rw [hcast_j]
  intro j
  by_cases hj1 : j = 1
  · subst hj1
    let j' := σ.symm (1 + σ 0)
    have hσj' : σ j' = 1 + σ 0 := σ.apply_symm_apply _
    by_cases hj'1 : j' = 1
    · exact (congrArg σ hj'1.symm).trans hσj'
    · have hbad := hnot1 j' hj'1
      rw [hσj'] at hbad
      have : (1 : ZMod k) = j' := add_right_cancel hbad
      exact False.elim (hj'1 this.symm)
  · exact hnot1 j hj1

/-- Lemma 1B(2): when `σ 1 = σ 0 + 1` (forced by the two rungs), shifting `u ↦ σ (u + 1)` reduces
the `(k - 1)`-vertex strand chord impossibility directly to `zmod_no_chord_spanning`. -/
lemma zmod_no_chord_rung {k : ℕ} (hk : 3 ≤ k) (σ : ZMod k ≃ ZMod k)
    (h01 : σ 1 = σ 0 + 1)
    (j₀ p₀ q₀ : ZMod k) (_hj0 : j₀ ≠ 0) (hj1 : j₀ ≠ 1)
    (hp₀ : σ j₀ = p₀) (hq₀ : σ (j₀ + 1) = q₀) (hne_succ : q₀ ≠ p₀ + 1)
    (hstep : ∀ j : ZMod k, j ≠ 0 → j ≠ 1 → (σ (j + 1) = σ j + 1 ∨ (σ j = p₀ ∧ σ (j + 1) = q₀))) :
    False := by
  let σ' : ZMod k ≃ ZMod k := (Equiv.addRight (1 : ZMod k)).trans σ
  have hσ'_apply : ∀ u : ZMod k, σ' u = σ (u + 1) := fun _ => rfl
  let u₀ : ZMod k := j₀ - 1
  have hu₀_ne0 : u₀ ≠ 0 := fun h => hj1 (sub_eq_zero.mp h)
  have hu₀_p : σ' u₀ = p₀ := by
    rw [hσ'_apply]
    simpa [u₀] using hp₀
  have hu₀_q : σ' (u₀ + 1) = q₀ := by
    rw [hσ'_apply]
    have : u₀ + 1 + 1 = j₀ + 1 := by dsimp [u₀]; ring
    rw [this, hq₀]
  refine zmod_no_chord_spanning hk σ' u₀ p₀ q₀ hu₀_ne0 hu₀_p hu₀_q hne_succ ?_
  intro u hu0
  simp only [hσ'_apply]
  by_cases hu1 : u + 1 = 0
  · left
    rw [hu1, zero_add, h01]
  · have hu1_ne1 : u + 1 ≠ 1 := by
      intro h
      apply hu0
      exact add_right_cancel (h.trans (zero_add (1 : ZMod k)).symm)
    exact hstep (u + 1) hu1 hu1_ne1

/-! ## Section 2: Link 1 — Colored Ladder Two-Cycles -/

/-- The nine vertex families of the subdivided cycle and the two strands of the ladder. -/
inductive CoreVert (m k : ℕ) : Type
  | a (i : ZMod m)
  | u (i : ZMod m)
  | v (i : ZMod m)
  | b (j : ZMod k)
  | x (j : ZMod k)
  | y (j : ZMod k)
  | r (j : ZMod k)
  | s (j : ZMod k)
  | w (j : ZMod k)
  deriving DecidableEq

/-- Assign one color to each vertex family of the core. -/
def coreColor {m k : ℕ} : CoreVert m k → ℕ
  | .a _ => 0
  | .u _ => 1
  | .v _ => 2
  | .b _ => 3
  | .x _ => 4
  | .y _ => 5
  | .r _ => 6
  | .s _ => 7
  | .w _ => 8

private lemma sym2_ne_of_color {m k : ℕ} {p q z₁ z₂ : CoreVert m k}
    (h1 : ¬ (coreColor p = coreColor z₁ ∧ coreColor q = coreColor z₂))
    (h2 : ¬ (coreColor p = coreColor z₂ ∧ coreColor q = coreColor z₁)) :
    s(p, q) ≠ s(z₁, z₂) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1 ⟨rfl, rfl⟩
  · exact h2 ⟨rfl, rfl⟩

/-- Identify core vertices with three cyclic families of size m and six of size k. -/
def coreVertEquiv (m k : ℕ) : CoreVert m k ≃ (Fin 3 × ZMod m) ⊕ (Fin 6 × ZMod k) where
  toFun
    | .a i => .inl (0, i)
    | .u i => .inl (1, i)
    | .v i => .inl (2, i)
    | .b j => .inr (0, j)
    | .x j => .inr (1, j)
    | .y j => .inr (2, j)
    | .r j => .inr (3, j)
    | .s j => .inr (4, j)
    | .w j => .inr (5, j)
  invFun
    | .inl (c, i) =>
        match c with
        | ⟨0, _⟩ => .a i
        | ⟨1, _⟩ => .u i
        | ⟨2, _⟩ => .v i
    | .inr (d, j) =>
        match d with
        | ⟨0, _⟩ => .b j
        | ⟨1, _⟩ => .x j
        | ⟨2, _⟩ => .y j
        | ⟨3, _⟩ => .r j
        | ⟨4, _⟩ => .s j
        | ⟨5, _⟩ => .w j
  left_inv z := by cases z <;> rfl
  right_inv
    | .inl (c, i) => by fin_cases c <;> rfl
    | .inr (d, j) => by fin_cases d <;> rfl

instance instFintypeCoreVert (m k : ℕ) [NeZero m] [NeZero k] : Fintype (CoreVert m k) :=
  Fintype.ofEquiv _ (coreVertEquiv m k).symm

lemma card_coreVert (m k : ℕ) [NeZero m] [NeZero k] :
    Fintype.card (CoreVert m k) = 3 * m + 6 * k := by
  rw [Fintype.card_congr (coreVertEquiv m k)]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]

lemma card_liftCoreVert (m k : ℕ) [NeZero m] [NeZero k] :
    Fintype.card (LiftVert (CoreVert m k) coreColor) = 15 * m + 84 * k := by
  simp only [LiftVert, AttachVert, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [card_coreVert]
  have hsum : (∑ z : CoreVert m k, (2 * coreColor z + 2)) = 12 * m + 78 * k := by
    rw [← Equiv.sum_comp (coreVertEquiv m k).symm (fun z => 2 * coreColor z + 2)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hA : (∑ c : Fin 3, ∑ _i : ZMod m,
        (2 * coreColor ((coreVertEquiv m k).symm (.inl (c, _i))) + 2)) = 12 * m := by
      rw [Fin.sum_univ_three]
      simp only [coreVertEquiv, Equiv.coe_fn_symm_mk, coreColor, Finset.sum_const,
        Finset.card_univ, ZMod.card, smul_eq_mul]
      omega
    have hB : (∑ d : Fin 6, ∑ _j : ZMod k,
        (2 * coreColor ((coreVertEquiv m k).symm (.inr (d, _j))) + 2)) = 78 * k := by
      simp only [Fin.sum_univ_six, coreVertEquiv, Equiv.coe_fn_symm_mk, coreColor,
        Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      omega
    rw [hA, hB]
  rw [hsum]
  omega

/-- Orient the pattern edges according to their roles in the cycle and ladder. -/
def ladderTreeDir {m k : ℕ} : CoreVert m k → CoreVert m k → Prop
  | .a i, .u i' => i' = i
  | .u i, .v i' => i' = i
  | .v i, .a i' => i ≠ 0 ∧ i' = i + 1
  | .b j, .x j' => j' = j
  | .x j, .y j' => j' = j
  | .y j, .b j' => j ≠ 0 ∧ j ≠ 1 ∧ j' = j + 1
  | .r j, .s j' => j' = j
  | .s j, .w j' => j' = j
  | .w j, .r j' => j ≠ 0 ∧ j ≠ 1 ∧ j' = j + 1
  | .b j, .r j' => (j = 0 ∨ j = 1) ∧ j' = j
  | .a i, .b j => (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)
  | _, _ => False

private lemma ladderTreeDir_color_ne {m k : ℕ} {x y : CoreVert m k}
    (h : ladderTreeDir x y) : coreColor x ≠ coreColor y := by
  cases x <;> cases y <;> simp [ladderTreeDir, coreColor] at h ⊢

/-- The undirected colored pattern tree on the core vertices. -/
def ladderTree (m k : ℕ) : SimpleGraph (CoreVert m k) where
  Adj x y := ladderTreeDir x y ∨ ladderTreeDir y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h1 | h1 <;> exact ladderTreeDir_color_ne h1 rfl⟩

private lemma ladderTreeDir_cases {m k : ℕ} {x y : CoreVert m k} (h : ladderTreeDir x y) :
    (∃ i, x = .a i ∧ y = .u i) ∨
    (∃ i, x = .u i ∧ y = .v i) ∨
    (∃ i, i ≠ 0 ∧ x = .v i ∧ y = .a (i + 1)) ∨
    (∃ j, x = .b j ∧ y = .x j) ∨
    (∃ j, x = .x j ∧ y = .y j) ∨
    (∃ j, j ≠ 0 ∧ j ≠ 1 ∧ x = .y j ∧ y = .b (j + 1)) ∨
    (∃ j, x = .r j ∧ y = .s j) ∨
    (∃ j, x = .s j ∧ y = .w j) ∨
    (∃ j, j ≠ 0 ∧ j ≠ 1 ∧ x = .w j ∧ y = .r (j + 1)) ∨
    (∃ j, (j = 0 ∨ j = 1) ∧ x = .b j ∧ y = .r j) ∨
    ((x = .a 0 ∧ y = .b 0) ∨ (x = .a 1 ∧ y = .b 1)) := by
  cases x <;> cases y <;> simp only [ladderTreeDir] at h
  · subst h; exact Or.inl ⟨_, rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
  · subst h; exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
  · rcases h with ⟨hi, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨_, hi, rfl, rfl⟩))
  · subst h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩)))
  · rcases h with ⟨hj, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hj, rfl, rfl⟩)))))))))
  · subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩))))
  · rcases h with ⟨hj0, hj1, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hj0, hj1, rfl, rfl⟩)))))
  · subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩))))))
  · subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩)))))))
  · rcases h with ⟨hj0, hj1, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hj0, hj1, rfl, rfl⟩))))))))

/-- The fixed side edges and the cross edges available through the current round. -/
def ladderStateDir {m k : ℕ} (t : ℕ) : CoreVert m k → CoreVert m k → Prop
  | .a i, .u i' => i' = i
  | .u i, .v i' => i' = i
  | .v i, .a i' => i' = i + 1
  | .b j, .x j' => j' = j
  | .x j, .y j' => j' = j
  | .y j, .b j' => j' = j + 1
  | .r j, .s j' => j' = j
  | .s j, .w j' => j' = j
  | .w j, .r j' => j' = j + 1
  | .b j, .r j' => j' = j
  | .a i, .b j =>
      ∃ s : ℤ, -(t : ℤ) ≤ s ∧ s ≤ (t : ℤ) ∧ i = (s : ZMod m) ∧ j = (s : ZMod k)
  | _, _ => False

private lemma ladderStateDir_color_ne {m k t : ℕ} {x y : CoreVert m k}
    (h : ladderStateDir t x y) : coreColor x ≠ coreColor y := by
  cases x <;> cases y <;> simp [ladderStateDir, coreColor] at h ⊢

/-- The undirected starting graph or a later graph in the colored process. -/
def ladderState (m k t : ℕ) : SimpleGraph (CoreVert m k) where
  Adj x y := ladderStateDir t x y ∨ ladderStateDir t y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h1 | h1 <;> exact ladderStateDir_color_ne h1 rfl⟩

lemma ladderTree_has_neighbor {m k : ℕ} (z : CoreVert m k) :
    ∃ w : CoreVert m k, (ladderTree m k).Adj z w := by
  cases z with
  | a i => exact ⟨.u i, Or.inl rfl⟩
  | u i => exact ⟨.v i, Or.inl rfl⟩
  | v i => exact ⟨.u i, Or.inr rfl⟩
  | b j => exact ⟨.x j, Or.inl rfl⟩
  | x j => exact ⟨.y j, Or.inl rfl⟩
  | y j => exact ⟨.x j, Or.inr rfl⟩
  | r j => exact ⟨.s j, Or.inl rfl⟩
  | s j => exact ⟨.w j, Or.inl rfl⟩
  | w j => exact ⟨.s j, Or.inr rfl⟩

/-! ### Claim 2.1: `ladderTree m k` is a tree -/

private def ordA {m : ℕ} (i : ZMod m) : ℕ :=
  if i.val = 0 then m - 1 else i.val - 1

private lemma ordA_lt {m : ℕ} (hm : 3 ≤ m) (i : ZMod m) : ordA i < m := by
  have : NeZero m := ⟨by omega⟩
  have hlt := i.val_lt
  dsimp [ordA]
  split_ifs <;> omega

private lemma ordA_add_one {m : ℕ} (hm : 3 ≤ m) {i : ZMod m} (hi : i ≠ 0) :
    ordA (i + 1) = ordA i + 1 := by
  have : NeZero m := ⟨by omega⟩
  have hval_lt : i.val < m := i.val_lt
  have hval_pos : 1 ≤ i.val := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · exfalso
      apply hi
      rw [← ZMod.natCast_zmod_val i, h0]
      simp
    · exact hpos
  have hord_i : ordA i = i.val - 1 := by
    dsimp [ordA]
    split_ifs <;> omega
  rcases Nat.lt_or_eq_of_le (by omega : i.val + 1 ≤ m) with hlt | heq
  · have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    have hv1 : (i + 1).val = i.val + 1 := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hord_i]
    dsimp [ordA]
    rw [hv1, ite_eq_right (Nat.succ_ne_zero i.val)]
    omega
  · have h0 : i + 1 = 0 := by
      calc i + 1 = (i.val : ZMod m) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = ((i.val + 1 : ℕ) : ZMod m) := by push_cast; ring
        _ = (m : ZMod m) := by rw [heq]
        _ = 0 := ZMod.natCast_self m
    rw [h0, hord_i]
    dsimp [ordA]
    rw [ZMod.val_zero]
    simp
    omega

private def ordB {k : ℕ} (j : ZMod k) : ℕ :=
  k - j.val

private lemma ordB_bounds {k : ℕ} (hk : 3 ≤ k) {j : ZMod k} (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    1 ≤ ordB j ∧ ordB j ≤ k - 2 := by
  have : NeZero k := ⟨by omega⟩
  have hlt := j.val_lt
  have hv0 : j.val ≠ 0 := by
    intro h
    apply hj0
    rw [← ZMod.natCast_zmod_val j, h]
    simp
  have hv1 : j.val ≠ 1 := by
    intro h
    apply hj1
    rw [← ZMod.natCast_zmod_val j, h]
    simp
  dsimp [ordB]
  omega

private lemma ordB_add_one {k : ℕ} (hk : 3 ≤ k) {j : ZMod k} (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    j + 1 = 0 ∨ (j + 1 ≠ 0 ∧ j + 1 ≠ 1 ∧ ordB (j + 1) + 1 = ordB j) := by
  have : NeZero k := ⟨by omega⟩
  have hlt := j.val_lt
  have hb := ordB_bounds hk hj0 hj1
  have hj_ge2 : 2 ≤ j.val := by
    dsimp [ordB] at hb
    omega
  rcases Nat.lt_or_eq_of_le (by omega : j.val + 1 ≤ k) with hlt1 | heq1
  · right
    have hcast : j + 1 = ((j.val + 1 : ℕ) : ZMod k) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    have hv1 : (j + 1).val = j.val + 1 := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have hne0 : j + 1 ≠ 0 := by
      rw [hcast]
      exact natCast_zmod_ne_zero (by omega) hlt1
    have hne1 : j + 1 ≠ 1 := by
      rw [hcast]
      simpa using natCast_zmod_ne_of_lt hlt1 (by omega : 1 < k) (by omega)
    refine ⟨hne0, hne1, ?_⟩
    dsimp [ordB] at hb ⊢
    rw [hv1]
    omega
  · left
    calc j + 1 = (j.val : ZMod k) + 1 := by rw [ZMod.natCast_zmod_val]
      _ = ((j.val + 1 : ℕ) : ZMod k) := by push_cast; ring
      _ = (k : ZMod k) := by rw [heq1]
      _ = 0 := ZMod.natCast_self k

private def ladderPar {m k : ℕ} : CoreVert m k → CoreVert m k
  | .a i => if i = 1 then .a 1 else .v (i - 1)
  | .u i => .a i
  | .v i => .u i
  | .b j => if j = 0 then .a 0 else if j = 1 then .a 1 else .x j
  | .x j => if j = 0 ∨ j = 1 then .b j else .y j
  | .y j => if j = 0 ∨ j = 1 then .x j else .b (j + 1)
  | .r j => if j = 0 then .b 0 else if j = 1 then .b 1 else .s j
  | .s j => if j = 0 ∨ j = 1 then .r j else .w j
  | .w j => if j = 0 ∨ j = 1 then .s j else .r (j + 1)

private def ladderRk {m k : ℕ} : CoreVert m k → ℕ
  | .a i => 3 * ordA i
  | .u i => 3 * ordA i + 1
  | .v i => 3 * ordA i + 2
  | .b j => if j = 0 ∨ j = 1 then 3 * m else 3 * m + 3 * ordB j + 2
  | .x j => if j = 0 ∨ j = 1 then 3 * m + 1 else 3 * m + 3 * ordB j + 1
  | .y j => if j = 0 ∨ j = 1 then 3 * m + 2 else 3 * m + 3 * ordB j
  | .r j => if j = 0 ∨ j = 1 then 3 * m + 3 * k else 3 * m + 3 * k + 3 * ordB j + 2
  | .s j => if j = 0 ∨ j = 1 then 3 * m + 3 * k + 1 else 3 * m + 3 * k + 3 * ordB j + 1
  | .w j => if j = 0 ∨ j = 1 then 3 * m + 3 * k + 2 else 3 * m + 3 * k + 3 * ordB j

lemma isTree_ladderTree {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) :
    (ladderTree m k).IsTree := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have h10_k : (1 : ZMod k) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (N := k) (n := 1) (by omega) (by omega)
  refine isTree_of_parent (ladderTree m k) (.a 1) ladderRk ladderPar (by simp [ladderPar]) ?_ ?_
  · intro z hz
    cases z with
    | a i =>
        have hi1 : i ≠ 1 := fun h => hz (by rw [h])
        simp only [ladderPar, hi1, ↓reduceIte, ladderRk]
        have hi'0 : i - 1 ≠ 0 := fun h => hi1 (sub_eq_zero.mp h)
        have hstep := ordA_add_one hm hi'0
        have hcancel : i - 1 + 1 = i := sub_add_cancel i 1
        rw [hcancel] at hstep
        omega
    | u i =>
        simp only [ladderPar, ladderRk]
        omega
    | v i =>
        simp only [ladderPar, ladderRk]
        omega
    | b j =>
        by_cases hj0 : j = 0
        · subst hj0
          have ha0 := ordA_lt hm 0
          simp only [ladderPar, ↓reduceIte, ladderRk, true_or]
          omega
        · by_cases hj1 : j = 1
          · subst hj1
            have ha1 := ordA_lt hm 1
            simp only [ladderPar, h10_k, ↓reduceIte, ladderRk, or_true]
            omega
          · simp only [ladderPar, hj0, hj1, ↓reduceIte, ladderRk, or_self]
            omega
    | x j =>
        by_cases hj01 : j = 0 ∨ j = 1
        · rcases hj01 with rfl | rfl <;> simp [ladderPar, ladderRk, h10_k]
        · simp only [ladderPar, hj01, ↓reduceIte, ladderRk]
          omega
    | y j =>
        by_cases hj01 : j = 0 ∨ j = 1
        · rcases hj01 with rfl | rfl <;> simp [ladderPar, ladderRk]
        · have hj0 : j ≠ 0 := fun h => hj01 (Or.inl h)
          have hj1 : j ≠ 1 := fun h => hj01 (Or.inr h)
          have hb := ordB_bounds hk hj0 hj1
          simp only [ladderPar, hj01, ↓reduceIte, ladderRk]
          rcases ordB_add_one hk hj0 hj1 with h0 | ⟨hne0, hne1, hstep⟩
          · rw [h0]
            simp only [true_or, ↓reduceIte]
            omega
          · have hnot01 : ¬ (j + 1 = 0 ∨ j + 1 = 1) := by tauto
            simp only [hnot01, ↓reduceIte]
            omega
    | r j =>
        by_cases hj0 : j = 0
        · subst hj0
          simp only [ladderPar, ↓reduceIte, ladderRk, true_or]
          omega
        · by_cases hj1 : j = 1
          · subst hj1
            simp only [ladderPar, h10_k, ↓reduceIte, ladderRk, or_true]
            omega
          · simp only [ladderPar, hj0, hj1, ↓reduceIte, ladderRk, or_self]
            omega
    | s j =>
        by_cases hj01 : j = 0 ∨ j = 1
        · rcases hj01 with rfl | rfl <;> simp [ladderPar, ladderRk, h10_k]
        · simp only [ladderPar, hj01, ↓reduceIte, ladderRk]
          omega
    | w j =>
        by_cases hj01 : j = 0 ∨ j = 1
        · rcases hj01 with rfl | rfl <;> simp [ladderPar, ladderRk]
        · have hj0 : j ≠ 0 := fun h => hj01 (Or.inl h)
          have hj1 : j ≠ 1 := fun h => hj01 (Or.inr h)
          have hb := ordB_bounds hk hj0 hj1
          simp only [ladderPar, hj01, ↓reduceIte, ladderRk]
          rcases ordB_add_one hk hj0 hj1 with h0 | ⟨hne0, hne1, hstep⟩
          · rw [h0]
            simp only [true_or, ↓reduceIte]
            omega
          · have hnot01 : ¬ (j + 1 = 0 ∨ j + 1 = 1) := by tauto
            simp only [hnot01, ↓reduceIte]
            omega
  · have hdir_to_par : ∀ x y : CoreVert m k, ladderTreeDir x y →
        (x ≠ .a 1 ∧ ladderPar x = y) ∨ (y ≠ .a 1 ∧ ladderPar y = x) := by
      intro x y hdir
      rcases ladderTreeDir_cases hdir with
        ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, hi0, rfl, rfl⟩ |
        ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, hj0, hj1, rfl, rfl⟩ |
        ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, hj0, hj1, rfl, rfl⟩ |
        ⟨j, hj01, rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨by simp, rfl⟩
      · exact Or.inr ⟨by simp, rfl⟩
      · have hi1 : i + 1 ≠ 1 := fun h =>
          hi0 (add_right_cancel (h.trans (zero_add (1 : ZMod m)).symm))
        exact Or.inr ⟨fun h => hi1 (CoreVert.a.inj h), by simp [ladderPar, hi1]⟩
      · by_cases hj : j = 0 ∨ j = 1
        · exact Or.inr ⟨by simp, by simp [ladderPar, hj]⟩
        · have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
          have hj1 : j ≠ 1 := fun h => hj (Or.inr h)
          exact Or.inl ⟨by simp, by simp [ladderPar, hj0, hj1]⟩
      · by_cases hj : j = 0 ∨ j = 1
        · exact Or.inr ⟨by simp, by simp [ladderPar, hj]⟩
        · exact Or.inl ⟨by simp, by simp [ladderPar, hj]⟩
      · have hj : ¬ (j = 0 ∨ j = 1) := by tauto
        exact Or.inl ⟨by simp, by simp [ladderPar, hj]⟩
      · by_cases hj : j = 0 ∨ j = 1
        · exact Or.inr ⟨by simp, by simp [ladderPar, hj]⟩
        · have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
          have hj1 : j ≠ 1 := fun h => hj (Or.inr h)
          exact Or.inl ⟨by simp, by simp [ladderPar, hj0, hj1]⟩
      · by_cases hj : j = 0 ∨ j = 1
        · exact Or.inr ⟨by simp, by simp [ladderPar, hj]⟩
        · exact Or.inl ⟨by simp, by simp [ladderPar, hj]⟩
      · have hj : ¬ (j = 0 ∨ j = 1) := by tauto
        exact Or.inl ⟨by simp, by simp [ladderPar, hj]⟩
      · rcases hj01 with rfl | rfl
        · exact Or.inr ⟨by simp, by simp [ladderPar]⟩
        · exact Or.inr ⟨by simp, by simp [ladderPar, h10_k]⟩
      · exact Or.inr ⟨by simp, by simp [ladderPar]⟩
      · exact Or.inr ⟨by simp, by simp [ladderPar, h10_k]⟩
    have hpar_to_adj : ∀ z : CoreVert m k, z ≠ .a 1 → (ladderTree m k).Adj z (ladderPar z) := by
      intro z hz
      cases z with
      | a i =>
          have hi1 : i ≠ 1 := fun h => hz (by rw [h])
          simp only [ladderPar, hi1, ↓reduceIte]
          refine Or.inr ⟨fun h => hi1 (sub_eq_zero.mp h), ?_⟩
          ring
      | u i => exact Or.inr rfl
      | v i => exact Or.inr rfl
      | b j =>
          by_cases hj0 : j = 0
          · subst hj0; simp [ladderPar, ladderTree, ladderTreeDir]
          · by_cases hj1 : j = 1
            · subst hj1; simp [ladderPar, h10_k, ladderTree, ladderTreeDir]
            · simp [ladderPar, hj0, hj1, ladderTree, ladderTreeDir]
      | x j =>
          by_cases hj : j = 0 ∨ j = 1 <;> simp [ladderPar, hj, ladderTree, ladderTreeDir]
      | y j =>
          by_cases hj : j = 0 ∨ j = 1
          · simp [ladderPar, hj, ladderTree, ladderTreeDir]
          · have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
            have hj1 : j ≠ 1 := fun h => hj (Or.inr h)
            simp only [ladderPar, hj, ↓reduceIte]
            exact Or.inl ⟨hj0, hj1, rfl⟩
      | r j =>
          by_cases hj0 : j = 0
          · subst hj0; simp [ladderPar, ladderTree, ladderTreeDir]
          · by_cases hj1 : j = 1
            · subst hj1; simp [ladderPar, h10_k, ladderTree, ladderTreeDir]
            · simp [ladderPar, hj0, hj1, ladderTree, ladderTreeDir]
      | s j =>
          by_cases hj : j = 0 ∨ j = 1 <;> simp [ladderPar, hj, ladderTree, ladderTreeDir]
      | w j =>
          by_cases hj : j = 0 ∨ j = 1
          · simp [ladderPar, hj, ladderTree, ladderTreeDir]
          · have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
            have hj1 : j ≠ 1 := fun h => hj (Or.inr h)
            simp only [ladderPar, hj, ↓reduceIte]
            exact Or.inl ⟨hj0, hj1, rfl⟩
    intro x y
    constructor
    · intro hxy
      rcases hxy with h1 | h2
      · exact hdir_to_par x y h1
      · exact (hdir_to_par y x h2).symm
    · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact hpar_to_adj x hx
      · exact (hpar_to_adj y hy).symm

/-! ### Lemma 2: Exact Evolution of Colored Ladder Two-Cycles -/

private def shiftCore {m k : ℕ} (δA : ZMod m) (δB : ZMod k) : CoreVert m k → CoreVert m k
  | .a i => .a (i + δA)
  | .u i => .u (i + δA)
  | .v i => .v (i + δA)
  | .b j => .b (j + δB)
  | .x j => .x (j + δB)
  | .y j => .y (j + δB)
  | .r j => .r (j + δB)
  | .s j => .s (j + δB)
  | .w j => .w (j + δB)

private lemma shiftCore_cancel {m k : ℕ} (δA : ZMod m) (δB : ZMod k) (z : CoreVert m k) :
    shiftCore (-δA) (-δB) (shiftCore δA δB z) = z := by
  cases z <;> simp [shiftCore]

private lemma shiftCore_injective {m k : ℕ} (δA : ZMod m) (δB : ZMod k) :
    Function.Injective (shiftCore δA δB) :=
  Function.LeftInverse.injective (shiftCore_cancel δA δB)

private lemma shiftCore_color {m k : ℕ} (δA : ZMod m) (δB : ZMod k) (z : CoreVert m k) :
    coreColor (shiftCore δA δB z) = coreColor z := by
  cases z <;> rfl

private lemma ladderState_mono {m k t : ℕ} :
    ladderState m k t ≤ ladderState m k (t + 1) := by
  have hdir : ∀ x y : CoreVert m k, ladderStateDir t x y → ladderStateDir (t + 1) x y := by
    intro x y h
    cases x <;> cases y <;> try exact h
    rcases h with ⟨s, hs1, hs2, hi, hj⟩
    exact ⟨s, by omega, by omega, hi, hj⟩
  intro x y h
  rcases h with h1 | h2
  · exact Or.inl (hdir x y h1)
  · exact Or.inr (hdir y x h2)

/-- Structured decomposition of any color-preserving bijection `φ : CoreVert m k → CoreVert m k`
into 9 coordinate equivalences. -/
private structure CoreDecomp (m k : ℕ) (φ : CoreVert m k → CoreVert m k) where
  fa : ZMod m ≃ ZMod m
  fu : ZMod m ≃ ZMod m
  fv : ZMod m ≃ ZMod m
  fb : ZMod k ≃ ZMod k
  fx : ZMod k ≃ ZMod k
  fy : ZMod k ≃ ZMod k
  fr : ZMod k ≃ ZMod k
  fs : ZMod k ≃ ZMod k
  fw : ZMod k ≃ ZMod k
  ha : ∀ i, φ (.a i) = .a (fa i)
  hu : ∀ i, φ (.u i) = .u (fu i)
  hv : ∀ i, φ (.v i) = .v (fv i)
  hb : ∀ j, φ (.b j) = .b (fb j)
  hx : ∀ j, φ (.x j) = .x (fx j)
  hy : ∀ j, φ (.y j) = .y (fy j)
  hr : ∀ j, φ (.r j) = .r (fr j)
  hs : ∀ j, φ (.s j) = .s (fs j)
  hw : ∀ j, φ (.w j) = .w (fw j)

private noncomputable def extractCoreDecomp {m k : ℕ} [NeZero m] [NeZero k]
    (φ : CoreVert m k → CoreVert m k) (hφ : Function.Injective φ)
    (hcol : ∀ z : CoreVert m k, coreColor (φ z) = coreColor z) :
    CoreDecomp m k φ := by
  have mk_equiv_A : ∀ (mkC : ZMod m → CoreVert m k) (c : ℕ),
      Function.Injective mkC →
      (∀ z : CoreVert m k, coreColor z = c → ∃ i : ZMod m, z = mkC i) →
      (∀ i : ZMod m, coreColor (mkC i) = c) →
      ∃ e : ZMod m ≃ ZMod m, ∀ i : ZMod m, φ (mkC i) = mkC (e i) := by
    intro mkC c hmk_inj hinv hc
    have hex : ∀ i : ZMod m, ∃ i' : ZMod m, φ (mkC i) = mkC i' :=
      fun i => hinv (φ (mkC i)) ((hcol (mkC i)).trans (hc i))
    let f : ZMod m → ZMod m := fun i => (hex i).choose
    have hf_spec : ∀ i : ZMod m, φ (mkC i) = mkC (f i) := fun i => (hex i).choose_spec
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ h
      have : φ (mkC i₁) = φ (mkC i₂) := by rw [hf_spec, hf_spec, h]
      exact hmk_inj (hφ this)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩
  have mk_equiv_B : ∀ (mkC : ZMod k → CoreVert m k) (c : ℕ),
      Function.Injective mkC →
      (∀ z : CoreVert m k, coreColor z = c → ∃ j : ZMod k, z = mkC j) →
      (∀ j : ZMod k, coreColor (mkC j) = c) →
      ∃ e : ZMod k ≃ ZMod k, ∀ j : ZMod k, φ (mkC j) = mkC (e j) := by
    intro mkC c hmk_inj hinv hc
    have hex : ∀ j : ZMod k, ∃ j' : ZMod k, φ (mkC j) = mkC j' :=
      fun j => hinv (φ (mkC j)) ((hcol (mkC j)).trans (hc j))
    let f : ZMod k → ZMod k := fun j => (hex j).choose
    have hf_spec : ∀ j : ZMod k, φ (mkC j) = mkC (f j) := fun j => (hex j).choose_spec
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      have : φ (mkC j₁) = φ (mkC j₂) := by rw [hf_spec, hf_spec, h]
      exact hmk_inj (hφ this)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩
  have h0 := mk_equiv_A CoreVert.a 0 (fun _ _ h => CoreVert.a.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h1 := mk_equiv_A CoreVert.u 1 (fun _ _ h => CoreVert.u.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h2 := mk_equiv_A CoreVert.v 2 (fun _ _ h => CoreVert.v.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h3 := mk_equiv_B CoreVert.b 3 (fun _ _ h => CoreVert.b.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h4 := mk_equiv_B CoreVert.x 4 (fun _ _ h => CoreVert.x.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h5 := mk_equiv_B CoreVert.y 5 (fun _ _ h => CoreVert.y.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h6 := mk_equiv_B CoreVert.r 6 (fun _ _ h => CoreVert.r.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h7 := mk_equiv_B CoreVert.s 7 (fun _ _ h => CoreVert.s.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  have h8 := mk_equiv_B CoreVert.w 8 (fun _ _ h => CoreVert.w.inj h)
      (by intro z hz; cases z <;> simp [coreColor] at hz ⊢) (fun _ => rfl)
  exact
    { fa := h0.choose, fu := h1.choose, fv := h2.choose
      fb := h3.choose, fx := h4.choose, fy := h5.choose
      fr := h6.choose, fs := h7.choose, fw := h8.choose
      ha := h0.choose_spec, hu := h1.choose_spec, hv := h2.choose_spec
      hb := h3.choose_spec, hx := h4.choose_spec, hy := h5.choose_spec
      hr := h6.choose_spec, hs := h7.choose_spec, hw := h8.choose_spec }

private lemma ladder_lock_blocks {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (∀ i₁ i₂, s(p, q) ≠ s(.a i₁, .u i₂)) →
    (∀ i₁ i₂, s(p, q) ≠ s(.u i₁, .v i₂)) →
    (∀ j₁ j₂, s(p, q) ≠ s(.b j₁, .x j₂)) →
    (∀ j₁ j₂, s(p, q) ≠ s(.x j₁, .y j₂)) →
    (∀ j₁ j₂, s(p, q) ≠ s(.r j₁, .s j₂)) →
    (∀ j₁ j₂, s(p, q) ≠ s(.s j₁, .w j₂)) →
    (∀ i, D.fu i = D.fa i ∧ D.fv i = D.fa i) ∧
    (∀ j, D.fx j = D.fb j ∧ D.fy j = D.fb j) ∧
    (∀ j, D.fs j = D.fr j ∧ D.fw j = D.fr j) := by
  intro hno01 hno12 hno34 hno45 hno67 hno78
  have h_au : ∀ i, D.fu i = D.fa i := by
    intro i
    have h' := hm_all (.a i) (.u i) (Or.inl rfl)
    rw [D.ha, D.hu] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (hno01 _ _ hnew.1.symm)
  have h_uv : ∀ i, D.fv i = D.fa i := by
    intro i
    have h' := hm_all (.u i) (.v i) (Or.inl rfl)
    rw [D.hu, D.hv] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG.trans (h_au i)
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (hno12 _ _ hnew.1.symm)
  have h_bx : ∀ j, D.fx j = D.fb j := by
    intro j
    have h' := hm_all (.b j) (.x j) (Or.inl rfl)
    rw [D.hb, D.hx] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (hno34 _ _ hnew.1.symm)
  have h_xy : ∀ j, D.fy j = D.fb j := by
    intro j
    have h' := hm_all (.x j) (.y j) (Or.inl rfl)
    rw [D.hx, D.hy] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG.trans (h_bx j)
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (hno45 _ _ hnew.1.symm)
  have h_rs : ∀ j, D.fs j = D.fr j := by
    intro j
    have h' := hm_all (.r j) (.s j) (Or.inl rfl)
    rw [D.hr, D.hs] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (hno67 _ _ hnew.1.symm)
  have h_sw : ∀ j, D.fw j = D.fr j := by
    intro j
    have h' := hm_all (.s j) (.w j) (Or.inl rfl)
    rw [D.hs, D.hw] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG.trans (h_rs j)
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (hno78 _ _ hnew.1.symm)
  exact ⟨fun i => ⟨h_au i, h_uv i⟩, fun j => ⟨h_bx j, h_xy j⟩, fun j => ⟨h_rs j, h_sw j⟩⟩

private lemma ladder_cycle_chord {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hm : 3 ≤ m)
    {i₀ : ZMod m} (hi₀ : i₀ ≠ 0)
    (hnG : ¬ (ladderState m k t).Adj p q)
    (hp_eq : p = .v (D.fv i₀)) (hq_eq : q = .a (D.fa (i₀ + 1)))
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (ladderState m k (t + 1)).Adj p q := by
  obtain ⟨hA, _, _⟩ := ladder_lock_blocks D hm_all
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
  have hfv_eq : ∀ i, D.fv i = D.fa i := fun i => (hA i).2
  rw [hfv_eq] at hp_eq
  have hne_succ : D.fa (i₀ + 1) ≠ D.fa i₀ + 1 := by
    intro hsucc
    apply hnG
    rw [hp_eq, hq_eq]
    exact Or.inl hsucc
  refine False.elim (zmod_no_chord_spanning hm D.fa i₀ (D.fa i₀) (D.fa (i₀ + 1)) hi₀
      rfl rfl hne_succ ?_)
  intro i hi0
  have h' := hm_all (.v i) (.a (i + 1)) (Or.inl ⟨hi0, rfl⟩)
  rw [D.hv, D.ha, hfv_eq] at h'
  rcases h' with (hG | hfalse) | hnew
  · exact Or.inl hG
  · exact False.elim hfalse
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew
    rcases hnew.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨CoreVert.v.inj h1, CoreVert.a.inj h2⟩
    · cases h1

private lemma ladder_upper_ladder_chord {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hk : 3 ≤ k)
    {j₀ : ZMod k} (hj0 : j₀ ≠ 0) (hj1 : j₀ ≠ 1)
    (hnG : ¬ (ladderState m k t).Adj p q)
    (hp_eq : p = .y (D.fy j₀)) (hq_eq : q = .b (D.fb (j₀ + 1)))
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (ladderState m k (t + 1)).Adj p q := by
  obtain ⟨_, hB_top, hB_bot⟩ := ladder_lock_blocks D hm_all
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
  have hfy_eq : ∀ j, D.fy j = D.fb j := fun j => (hB_top j).2
  have hfw_eq : ∀ j, D.fw j = D.fr j := fun j => (hB_bot j).2
  rw [hfy_eq] at hp_eq
  have hfr_shift : ∀ j : ZMod k, D.fr j = j + D.fr 0 := by
    refine zmod_shift_of_step_two hk D.fr ?_
    intro j hj0' hj1'
    have h' := hm_all (.w j) (.r (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
    rw [D.hw, D.hr, hfw_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hrung0 : D.fb 0 = D.fr 0 := by
    have h' := hm_all (.b 0) (.r 0) (Or.inl ⟨Or.inl rfl, rfl⟩)
    rw [D.hb, D.hr] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact Eq.symm hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hrung1 : D.fb 1 = D.fr 1 := by
    have h' := hm_all (.b 1) (.r 1) (Or.inl ⟨Or.inr rfl, rfl⟩)
    rw [D.hb, D.hr] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact Eq.symm hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hfb01 : D.fb 1 = D.fb 0 + 1 := by
    rw [hrung1, hfr_shift 1, ← hrung0]
    ring
  have hne_succ : D.fb (j₀ + 1) ≠ D.fb j₀ + 1 := by
    intro hsucc
    apply hnG
    rw [hp_eq, hq_eq]
    exact Or.inl hsucc
  refine False.elim (zmod_no_chord_rung hk D.fb hfb01 j₀ (D.fb j₀) (D.fb (j₀ + 1)) hj0 hj1
      rfl rfl hne_succ ?_)
  intro j hj0' hj1'
  have h' := hm_all (.y j) (.b (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
  rw [D.hy, D.hb, hfy_eq] at h'
  rcases h' with (hG | hfalse) | hnew
  · exact Or.inl hG
  · exact False.elim hfalse
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew
    rcases hnew.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨CoreVert.y.inj h1, CoreVert.b.inj h2⟩
    · cases h1

private lemma ladder_lower_ladder_chord {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hk : 3 ≤ k)
    {j₀ : ZMod k} (hj0 : j₀ ≠ 0) (hj1 : j₀ ≠ 1)
    (hnG : ¬ (ladderState m k t).Adj p q)
    (hp_eq : p = .w (D.fw j₀)) (hq_eq : q = .r (D.fr (j₀ + 1)))
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (ladderState m k (t + 1)).Adj p q := by
  obtain ⟨_, hB_top, hB_bot⟩ := ladder_lock_blocks D hm_all
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
  have hfy_eq : ∀ j, D.fy j = D.fb j := fun j => (hB_top j).2
  have hfw_eq : ∀ j, D.fw j = D.fr j := fun j => (hB_bot j).2
  rw [hfw_eq] at hp_eq
  have hfb_shift : ∀ j : ZMod k, D.fb j = j + D.fb 0 := by
    refine zmod_shift_of_step_two hk D.fb ?_
    intro j hj0' hj1'
    have h' := hm_all (.y j) (.b (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
    rw [D.hy, D.hb, hfy_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hrung0 : D.fb 0 = D.fr 0 := by
    have h' := hm_all (.b 0) (.r 0) (Or.inl ⟨Or.inl rfl, rfl⟩)
    rw [D.hb, D.hr] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact Eq.symm hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hrung1 : D.fb 1 = D.fr 1 := by
    have h' := hm_all (.b 1) (.r 1) (Or.inl ⟨Or.inr rfl, rfl⟩)
    rw [D.hb, D.hr] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact Eq.symm hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hfr01 : D.fr 1 = D.fr 0 + 1 := by
    rw [← hrung1, hfb_shift 1, hrung0]
    ring
  have hne_succ : D.fr (j₀ + 1) ≠ D.fr j₀ + 1 := by
    intro hsucc
    apply hnG
    rw [hp_eq, hq_eq]
    exact Or.inl hsucc
  refine False.elim (zmod_no_chord_rung hk D.fr hfr01 j₀ (D.fr j₀) (D.fr (j₀ + 1)) hj0 hj1
      rfl rfl hne_succ ?_)
  intro j hj0' hj1'
  have h' := hm_all (.w j) (.r (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
  rw [D.hw, D.hr, hfw_eq] at h'
  rcases h' with (hG | hfalse) | hnew
  · exact Or.inl hG
  · exact False.elim hfalse
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew
    rcases hnew.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨CoreVert.w.inj h1, CoreVert.r.inj h2⟩
    · cases h1

private lemma ladder_rung_completion {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hk : 3 ≤ k)
    {j₀ : ZMod k} (hj01 : j₀ = 0 ∨ j₀ = 1)
    (h10_k : (1 : ZMod k) ≠ 0)
    (hnG : ¬ (ladderState m k t).Adj p q)
    (hp_eq : p = .b (D.fb j₀)) (hq_eq : q = .r (D.fr j₀))
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (ladderState m k (t + 1)).Adj p q := by
  obtain ⟨_, hB_top, hB_bot⟩ := ladder_lock_blocks D hm_all
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
  have hfy_eq : ∀ j, D.fy j = D.fb j := fun j => (hB_top j).2
  have hfw_eq : ∀ j, D.fw j = D.fr j := fun j => (hB_bot j).2
  have hfb_shift : ∀ j : ZMod k, D.fb j = j + D.fb 0 := by
    refine zmod_shift_of_step_two hk D.fb ?_
    intro j hj0' hj1'
    have h' := hm_all (.y j) (.b (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
    rw [D.hy, D.hb, hfy_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hfr_shift : ∀ j : ZMod k, D.fr j = j + D.fr 0 := by
    refine zmod_shift_of_step_two hk D.fr ?_
    intro j hj0' hj1'
    have h' := hm_all (.w j) (.r (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
    rw [D.hw, D.hr, hfw_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  let j₁ : ZMod k := if j₀ = 0 then 1 else 0
  have hj₁_01 : j₁ = 0 ∨ j₁ = 1 := by
    dsimp [j₁]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hj₁_ne : j₁ ≠ j₀ := by
    rcases hj01 with rfl | rfl
    · simp [j₁, h10_k]
    · simp [j₁, h10_k, h10_k.symm]
  have h'_rung := hm_all (.b j₁) (.r j₁) (Or.inl ⟨hj₁_01, rfl⟩)
  rw [D.hb, D.hr] at h'_rung
  have heq_j₁ : D.fb j₁ = D.fr j₁ := by
    rcases h'_rung with (hG | hfalse) | hnew
    · exact Eq.symm hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew
      rcases hnew.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact False.elim (hj₁_ne (D.fb.injective (CoreVert.b.inj h1)))
      · cases h1
  rw [hfb_shift j₁, hfr_shift j₁] at heq_j₁
  have h0_eq : D.fb 0 = D.fr 0 := add_left_cancel heq_j₁
  apply False.elim (hnG ?_)
  rw [hp_eq, hq_eq, hfb_shift j₀, hfr_shift j₀, h0_eq]
  exact Or.inl rfl

private lemma ladder_first_cross_completion {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hm : 3 ≤ m)
    (hk : 3 ≤ k)
    (h10_m : (1 : ZMod m) ≠ 0)
    (hp_eq : p = .a (D.fa 0)) (hq_eq : q = .b (D.fb 0))
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (ladderState m k (t + 1)).Adj p q := by
  obtain ⟨hA, hB_top, _⟩ := ladder_lock_blocks D hm_all
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
  have hfv_eq : ∀ i, D.fv i = D.fa i := fun i => (hA i).2
  have hfy_eq : ∀ j, D.fy j = D.fb j := fun j => (hB_top j).2
  have hfa_shift : ∀ i : ZMod m, D.fa i = i + D.fa 0 := by
    refine zmod_shift_of_step (by omega) D.fa ?_
    intro i hi0
    have h' := hm_all (.v i) (.a (i + 1)) (Or.inl ⟨hi0, rfl⟩)
    rw [D.hv, D.ha, hfv_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hfb_shift : ∀ j : ZMod k, D.fb j = j + D.fb 0 := by
    refine zmod_shift_of_step_two hk D.fb ?_
    intro j hj0' hj1'
    have h' := hm_all (.y j) (.b (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
    rw [D.hy, D.hb, hfy_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hcross1 := hm_all (.a 1) (.b 1) (Or.inl (Or.inr ⟨rfl, rfl⟩))
  rw [D.ha, D.hb] at hcross1
  rcases hcross1 with (⟨s, hs1, hs2, hsa, hsb⟩ | hrev) | hnew1
  · rw [hp_eq, hq_eq]
    refine Or.inl ⟨s - 1, by omega, by omega, ?_, ?_⟩
    · rw [hfa_shift 1] at hsa
      push_cast
      calc D.fa 0 = (1 + D.fa 0) - 1 := by ring
        _ = (s : ZMod m) - 1 := by rw [hsa]
    · rw [hfb_shift 1] at hsb
      push_cast
      calc D.fb 0 = (1 + D.fb 0) - 1 := by ring
        _ = (s : ZMod k) - 1 := by rw [hsb]
  · exact False.elim hrev
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew1
    rcases hnew1.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim (h10_m (D.fa.injective (CoreVert.a.inj h1)))
    · cases h1

private lemma ladder_second_cross_completion {m k t : ℕ} {p q : CoreVert m k}
    {φ : CoreVert m k → CoreVert m k} (D : CoreDecomp m k φ)
    (hm : 3 ≤ m)
    (hk : 3 ≤ k)
    (h10_m : (1 : ZMod m) ≠ 0)
    (hp_eq : p = .a (D.fa 1)) (hq_eq : q = .b (D.fb 1))
    (hm_all : ∀ x y, (ladderTree m k).Adj x y →
      (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) :
    (ladderState m k (t + 1)).Adj p q := by
  obtain ⟨hA, hB_top, _⟩ := ladder_lock_blocks D hm_all
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
    (fun _ _ => sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
      (by simp [hp_eq, hq_eq, coreColor]))
  have hfv_eq : ∀ i, D.fv i = D.fa i := fun i => (hA i).2
  have hfy_eq : ∀ j, D.fy j = D.fb j := fun j => (hB_top j).2
  have hfa_shift : ∀ i : ZMod m, D.fa i = i + D.fa 0 := by
    refine zmod_shift_of_step (by omega) D.fa ?_
    intro i hi0
    have h' := hm_all (.v i) (.a (i + 1)) (Or.inl ⟨hi0, rfl⟩)
    rw [D.hv, D.ha, hfv_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hfb_shift : ∀ j : ZMod k, D.fb j = j + D.fb 0 := by
    refine zmod_shift_of_step_two hk D.fb ?_
    intro j hj0' hj1'
    have h' := hm_all (.y j) (.b (j + 1)) (Or.inl ⟨hj0', hj1', rfl⟩)
    rw [D.hy, D.hb, hfy_eq] at h'
    rcases h' with (hG | hfalse) | hnew
    · exact hG
    · exact False.elim hfalse
    · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hnew
      exact False.elim (sym2_ne_of_color (by simp [hp_eq, hq_eq, coreColor])
        (by simp [hp_eq, hq_eq, coreColor]) hnew.1.symm)
  have hcross0 := hm_all (.a 0) (.b 0) (Or.inl (Or.inl ⟨rfl, rfl⟩))
  rw [D.ha, D.hb] at hcross0
  rcases hcross0 with (⟨s, hs1, hs2, hsa, hsb⟩ | hrev) | hnew0
  · rw [hp_eq, hq_eq, hfa_shift 1, hfb_shift 1, hsa, hsb]
    refine Or.inl ⟨s + 1, by omega, by omega, ?_, ?_⟩ <;> (push_cast; ring)
  · exact False.elim hrev
  · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew0
    rcases hnew0.1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact False.elim (h10_m (D.fa.injective (CoreVert.a.inj h1)).symm)
    · cases h1

private lemma ladder_completed_edge {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (t : ℕ) :
    ∀ {p q : CoreVert m k}, ¬ (ladderState m k t).Adj p q →
      ∀ (φ : CoreVert m k → CoreVert m k), Function.Injective φ →
        (∀ z, coreColor (φ z) = coreColor z) →
        ∀ (a₀ b₀ : CoreVert m k), ladderTreeDir a₀ b₀ → φ a₀ = p → φ b₀ = q →
        (∀ x y, (ladderTree m k).Adj x y →
          (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y)) →
        (ladderState m k (t + 1)).Adj p q := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have h10_m : (1 : ZMod m) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (N := m) (n := 1) (by omega) (by omega)
  have h10_k : (1 : ZMod k) ≠ 0 := by
    simpa using natCast_zmod_ne_zero (N := k) (n := 1) (by omega) (by omega)
  intro p q hnG φ hφ hcol a₀ b₀ hab_dir hfa hfb hm_all
  let D := extractCoreDecomp φ hφ hcol
  have hmatch_false : ∀ {α : Type} (mk₁ mk₂ : α → CoreVert m k)
      (g₁ g₂ : α ≃ α) (i₀ : α),
      Function.Injective mk₁ → Function.Injective mk₂ →
      (∀ i₁ i₂, coreColor (mk₁ i₁) ≠ coreColor (mk₂ i₂)) →
      (∀ i, φ (mk₁ i) = mk₁ (g₁ i)) → (∀ i, φ (mk₂ i) = mk₂ (g₂ i)) →
      (∀ i, (ladderTree m k).Adj (mk₁ i) (mk₂ i)) →
      (∀ i₁ i₂, (ladderState m k t).Adj (mk₁ i₁) (mk₂ i₂) ↔ i₂ = i₁) →
      p = mk₁ (g₁ i₀) → q = mk₂ (g₂ i₀) → False := by
    intro α mk₁ mk₂ g₁ g₂ i₀ hinj₁ hinj₂ hcol_ne hφ₁ hφ₂ hF_adj hG_iff hp_eq hq_eq
    have hpair : ∀ i : α, g₁ i = g₂ i ∨ (g₁ i = g₁ i₀ ∧ g₂ i = g₂ i₀) := by
      intro i
      have h' := hm_all (mk₁ i) (mk₂ i) (hF_adj i)
      rw [hφ₁, hφ₂] at h'
      rcases h' with hG | hnew
      · exact Or.inl ((hG_iff _ _).mp hG).symm
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, hp_eq, hq_eq, Sym2.eq_iff] at hnew
        rcases hnew.1 with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Or.inr ⟨hinj₁ h1, hinj₂ h2⟩
        · exact False.elim (hcol_ne _ _ (congrArg coreColor h1))
    have heq := equiv_eq_of_eq_or_pair g₁ g₂ (g₁ i₀) (g₂ i₀) hpair i₀
    apply hnG
    rw [hp_eq, hq_eq, heq, hG_iff]
  rcases ladderTreeDir_cases hab_dir with
    ⟨i₀, rfl, rfl⟩ | ⟨i₀, rfl, rfl⟩ | ⟨i₀, hi₀, rfl, rfl⟩ |
    ⟨j₀, rfl, rfl⟩ | ⟨j₀, rfl, rfl⟩ | ⟨j₀, hj0, hj1, rfl, rfl⟩ |
    ⟨j₀, rfl, rfl⟩ | ⟨j₀, rfl, rfl⟩ | ⟨j₀, hj0, hj1, rfl, rfl⟩ |
    ⟨j₀, hj01, rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · -- Case 1a: {0, 1}
    exact False.elim (hmatch_false CoreVert.a CoreVert.u D.fa D.fu i₀
      (fun _ _ h => CoreVert.a.inj h) (fun _ _ h => CoreVert.u.inj h)
      (by simp [coreColor]) D.ha D.hu
      (fun _ => Or.inl rfl) (fun _ _ => by simp [ladderState, ladderStateDir])
      (hfa.symm.trans (D.ha i₀)) (hfb.symm.trans (D.hu i₀)))
  · -- Case 1b: {1, 2}
    exact False.elim (hmatch_false CoreVert.u CoreVert.v D.fu D.fv i₀
      (fun _ _ h => CoreVert.u.inj h) (fun _ _ h => CoreVert.v.inj h)
      (by simp [coreColor]) D.hu D.hv
      (fun _ => Or.inl rfl) (fun _ _ => by simp [ladderState, ladderStateDir])
      (hfa.symm.trans (D.hu i₀)) (hfb.symm.trans (D.hv i₀)))
  · -- Case 2: {2, 0}
    have hp_eq : p = .v (D.fv i₀) := hfa.symm.trans (D.hv i₀)
    have hq_eq : q = .a (D.fa (i₀ + 1)) := hfb.symm.trans (D.ha (i₀ + 1))
    exact ladder_cycle_chord D hm hi₀ hnG hp_eq hq_eq hm_all
  · -- Case 1c: {3, 4}
    exact False.elim (hmatch_false CoreVert.b CoreVert.x D.fb D.fx j₀
      (fun _ _ h => CoreVert.b.inj h) (fun _ _ h => CoreVert.x.inj h)
      (by simp [coreColor]) D.hb D.hx
      (fun _ => Or.inl rfl) (fun _ _ => by simp [ladderState, ladderStateDir])
      (hfa.symm.trans (D.hb j₀)) (hfb.symm.trans (D.hx j₀)))
  · -- Case 1d: {4, 5}
    exact False.elim (hmatch_false CoreVert.x CoreVert.y D.fx D.fy j₀
      (fun _ _ h => CoreVert.x.inj h) (fun _ _ h => CoreVert.y.inj h)
      (by simp [coreColor]) D.hx D.hy
      (fun _ => Or.inl rfl) (fun _ _ => by simp [ladderState, ladderStateDir])
      (hfa.symm.trans (D.hx j₀)) (hfb.symm.trans (D.hy j₀)))
  · -- Case 3: {5, 3}
    have hp_eq : p = .y (D.fy j₀) := hfa.symm.trans (D.hy j₀)
    have hq_eq : q = .b (D.fb (j₀ + 1)) := hfb.symm.trans (D.hb (j₀ + 1))
    exact ladder_upper_ladder_chord D hk hj0 hj1 hnG hp_eq hq_eq hm_all
  · -- Case 1e: {6, 7}
    exact False.elim (hmatch_false CoreVert.r CoreVert.s D.fr D.fs j₀
      (fun _ _ h => CoreVert.r.inj h) (fun _ _ h => CoreVert.s.inj h)
      (by simp [coreColor]) D.hr D.hs
      (fun _ => Or.inl rfl) (fun _ _ => by simp [ladderState, ladderStateDir])
      (hfa.symm.trans (D.hr j₀)) (hfb.symm.trans (D.hs j₀)))
  · -- Case 1f: {7, 8}
    exact False.elim (hmatch_false CoreVert.s CoreVert.w D.fs D.fw j₀
      (fun _ _ h => CoreVert.s.inj h) (fun _ _ h => CoreVert.w.inj h)
      (by simp [coreColor]) D.hs D.hw
      (fun _ => Or.inl rfl) (fun _ _ => by simp [ladderState, ladderStateDir])
      (hfa.symm.trans (D.hs j₀)) (hfb.symm.trans (D.hw j₀)))
  · -- Case 4: {8, 6}
    have hp_eq : p = .w (D.fw j₀) := hfa.symm.trans (D.hw j₀)
    have hq_eq : q = .r (D.fr (j₀ + 1)) := hfb.symm.trans (D.hr (j₀ + 1))
    exact ladder_lower_ladder_chord D hk hj0 hj1 hnG hp_eq hq_eq hm_all
  · -- Case 5: {3, 6} (rungs)
    have hp_eq : p = .b (D.fb j₀) := hfa.symm.trans (D.hb j₀)
    have hq_eq : q = .r (D.fr j₀) := hfb.symm.trans (D.hr j₀)
    exact ladder_rung_completion D hk hj01 h10_k hnG hp_eq hq_eq hm_all
  · -- Case 6a: cross-edge `(a 0, b 0)`
    have hp_eq : p = .a (D.fa 0) := hfa.symm.trans (D.ha 0)
    have hq_eq : q = .b (D.fb 0) := hfb.symm.trans (D.hb 0)
    exact ladder_first_cross_completion D hm hk h10_m hp_eq hq_eq hm_all
  · -- Case 6b: cross-edge `(a 1, b 1)`
    have hp_eq : p = .a (D.fa 1) := hfa.symm.trans (D.ha 1)
    have hq_eq : q = .b (D.fb 1) := hfb.symm.trans (D.hb 1)
    exact ladder_second_cross_completion D hm hk h10_m hp_eq hq_eq hm_all

lemma coloredBootstrapStep_ladder {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) (t : ℕ) :
    coloredBootstrapStep coreColor (ladderTree m k) (ladderState m k t) =
      ladderState m k (t + 1) := by
  have hshift_dir_pres : ∀ (δA : ZMod m) (δB : ZMod k) (x y : CoreVert m k),
      ladderTreeDir x y → ¬ (x = .a 0 ∧ y = .b 0) → ¬ (x = .a 1 ∧ y = .b 1) →
      (ladderState m k t).Adj (shiftCore δA δB x) (shiftCore δA δB y) := by
    intro δA δB x y hdir hnot0 hnot1
    rcases ladderTreeDir_cases hdir with
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩ |
      ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, _, _, rfl, rfl⟩ |
      ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, _, _, rfl, rfl⟩ |
      ⟨j, _, rfl, rfl⟩ | (⟨h0a, h0b⟩ | ⟨h1a, h1b⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · refine Or.inl ?_; dsimp [shiftCore, ladderStateDir]; ring
    · exact Or.inl rfl
    · exact Or.inl rfl
    · refine Or.inl ?_; dsimp [shiftCore, ladderStateDir]; ring
    · exact Or.inl rfl
    · exact Or.inl rfl
    · refine Or.inl ?_; dsimp [shiftCore, ladderStateDir]; ring
    · exact Or.inl rfl
    · exact False.elim (hnot0 ⟨h0a, h0b⟩)
    · exact False.elim (hnot1 ⟨h1a, h1b⟩)
  have hadd_cross : ∀ (s : ℤ), -(↑(t + 1) : ℤ) ≤ s → s ≤ (↑(t + 1) : ℤ) →
      (coloredBootstrapStep coreColor (ladderTree m k) (ladderState m k t)).Adj
        (.a (s : ZMod m)) (.b (s : ZMod k)) := by
    intro s hs1 hs2
    let p : CoreVert m k := .a (s : ZMod m)
    let q : CoreVert m k := .b (s : ZMod k)
    by_cases hGt : (ladderState m k t).Adj p q
    · exact Or.inl hGt
    · refine Or.inr ⟨(fun h => by cases h), hGt, ?_⟩
      have hs_bd : s = ((t + 1 : ℕ) : ℤ) ∨ s = -((t + 1 : ℕ) : ℤ) := by
        by_cases hmid : -(t : ℤ) ≤ s ∧ s ≤ (t : ℤ)
        · exact False.elim (hGt (Or.inl ⟨s, hmid.1, hmid.2, rfl, rfl⟩))
        · omega
      rcases hs_bd with rfl | rfl
      · let δA : ZMod m := ((t : ℤ) : ZMod m)
        let δB : ZMod k := ((t : ℤ) : ZMod k)
        let φ := shiftCore δA δB
        have hφa : φ (.a 1) = p := by
          simp only [φ, shiftCore, δA, p]
          congr 1
          push_cast
          ring
        have hφb : φ (.b 1) = q := by
          simp only [φ, shiftCore, δB, q]
          congr 1
          push_cast
          ring
        refine ⟨φ, shiftCore_injective δA δB, shiftCore_color δA δB,
          ⟨.a 1, .b 1, Or.inl (Or.inr ⟨rfl, rfl⟩), hφa, hφb⟩, ?_⟩
        have hm_dir : ∀ x y : CoreVert m k, ladderTreeDir x y →
            (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y) := by
          intro x y hxy
          by_cases h00 : x = .a 0 ∧ y = .b 0
          · rcases h00 with ⟨rfl, rfl⟩
            refine Or.inl (Or.inl ⟨(t : ℤ), by omega, by omega, ?_, ?_⟩)
            · dsimp only [φ, shiftCore, δA]; ring
            · dsimp only [φ, shiftCore, δB]; ring
          · by_cases h11 : x = .a 1 ∧ y = .b 1
            · rcases h11 with ⟨rfl, rfl⟩
              rw [hφa, hφb]
              refine Or.inr ?_
              rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Set.mem_singleton _, (fun h => by dsimp [p, q] at h; cases h)⟩
            · exact Or.inl (hshift_dir_pres δA δB x y hxy h00 h11)
        intro x y hxy
        rcases hxy with h1 | h2
        · exact hm_dir x y h1
        · exact (hm_dir y x h2).symm
      · let δA : ZMod m := (-((t + 1 : ℕ) : ℤ) : ZMod m)
        let δB : ZMod k := (-((t + 1 : ℕ) : ℤ) : ZMod k)
        let φ := shiftCore δA δB
        have hφa : φ (.a 0) = p := by dsimp [φ, shiftCore, δA, p]; congr 1; push_cast; ring
        have hφb : φ (.b 0) = q := by dsimp [φ, shiftCore, δB, q]; congr 1; push_cast; ring
        refine ⟨φ, shiftCore_injective δA δB, shiftCore_color δA δB,
          ⟨.a 0, .b 0, Or.inl (Or.inl ⟨rfl, rfl⟩), hφa, hφb⟩, ?_⟩
        have hm_dir : ∀ x y : CoreVert m k, ladderTreeDir x y →
            (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj (φ x) (φ y) := by
          intro x y hxy
          by_cases h00 : x = .a 0 ∧ y = .b 0
          · rcases h00 with ⟨rfl, rfl⟩
            rw [hφa, hφb]
            refine Or.inr ?_
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨Set.mem_singleton _, (fun h => by dsimp [p, q] at h; cases h)⟩
          · by_cases h11 : x = .a 1 ∧ y = .b 1
            · rcases h11 with ⟨rfl, rfl⟩
              refine Or.inl (Or.inl ⟨-(t : ℤ), by omega, by omega, ?_, ?_⟩)
              · dsimp only [φ, shiftCore, δA]; push_cast; ring
              · dsimp only [φ, shiftCore, δB]; push_cast; ring
            · exact Or.inl (hshift_dir_pres δA δB x y hxy h00 h11)
        intro x y hxy
        rcases hxy with h1 | h2
        · exact hm_dir x y h1
        · exact (hm_dir y x h2).symm
  ext p q
  constructor
  · rintro (hGt | ⟨_, hnG, φ, hφ, hcol, ⟨a₀, b₀, hab, hfa, hfb⟩, mapsEdges⟩)
    · exact ladderState_mono hGt
    · rcases hab with hdir | hdir
      · exact ladder_completed_edge hm hk t hnG φ hφ hcol a₀ b₀ hdir hfa hfb mapsEdges
      · have hm_swap : ∀ x y, (ladderTree m k).Adj x y →
            (ladderState m k t ⊔ SimpleGraph.fromEdgeSet {s(q, p)}).Adj (φ x) (φ y) := by
          intro x y hxy
          have := mapsEdges x y hxy
          rwa [Sym2.eq_swap] at this
        exact (ladder_completed_edge hm hk t (fun h => hnG h.symm)
          φ hφ hcol b₀ a₀ hdir hfb hfa hm_swap).symm
  · intro hnext
    by_cases hGt : (ladderState m k t).Adj p q
    · exact Or.inl hGt
    · rcases hnext with hdir | hdir
      · cases p <;> cases q <;> try exact Or.inl (Or.inl hdir)
        rcases hdir with ⟨s, hs1, hs2, rfl, rfl⟩
        exact hadd_cross s hs1 hs2
      · cases p <;> cases q <;> try exact Or.inl (Or.inr hdir)
        rcases hdir with ⟨s, hs1, hs2, rfl, rfl⟩
        exact (hadd_cross s hs1 hs2).symm

lemma coloredBootstrapIter_ladder {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k) :
    ∀ t : ℕ, coloredBootstrapIter coreColor (ladderTree m k) (ladderState m k 0) t =
      ladderState m k t
  | 0 => rfl
  | t + 1 => by
      change coloredBootstrapStep coreColor (ladderTree m k)
          (coloredBootstrapIter coreColor (ladderTree m k) (ladderState m k 0) t) =
        ladderState m k (t + 1)
      rw [coloredBootstrapIter_ladder hm hk t, coloredBootstrapStep_ladder hm hk t]

/-! ### Step 3: Chinese Remainder Theorem Stabilization at `⌊m k / 2⌋` -/

lemma ladderState_ne_before_half {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hcop : Nat.Coprime m k) :
    ladderState m k ((m * k) / 2 - 1) ≠ ladderState m k ((m * k) / 2) := by
  let L : ℕ := (m * k) / 2
  have hmk_ge : 9 ≤ m * k := Nat.mul_le_mul hm hk
  have hL_pos : 1 ≤ L := by dsimp [L]; omega
  let x : CoreVert m k := .a ((L : ℤ) : ZMod m)
  let y : CoreVert m k := .b ((L : ℤ) : ZMod k)
  have h_in_L : (ladderState m k L).Adj x y :=
    Or.inl ⟨(L : ℤ), by omega, by omega, rfl, rfl⟩
  have h_not_prev : ¬ (ladderState m k (L - 1)).Adj x y := by
    rintro (⟨s, hs1, hs2, ha, hb⟩ | hrev)
    · have hdm : (m : ℤ) ∣ ((L : ℤ) - s) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ha, sub_self]
      have hdk : (k : ℤ) ∣ ((L : ℤ) - s) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hb, sub_self]
      have hdmk : ((m : ℤ) * (k : ℤ)) ∣ ((L : ℤ) - s) :=
        hcop.isCoprime.mul_dvd hdm hdk
      have hL_sub : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := Int.ofNat_sub hL_pos
      have hpos_diff : 0 < (L : ℤ) - s := by omega
      have hle_diff : (m : ℤ) * (k : ℤ) ≤ (L : ℤ) - s :=
        Int.le_of_dvd hpos_diff hdmk
      have h2L : 2 * L ≤ m * k := Nat.mul_div_le (m * k) 2
      have hlt_diff : (L : ℤ) - s < ((m * k : ℕ) : ℤ) := by omega
      rw [Nat.cast_mul] at hlt_diff
      exact absurd hlt_diff (not_lt_of_ge hle_diff)
    · exact hrev
  intro heq
  rw [← heq] at h_in_L
  exact h_not_prev h_in_L

lemma ladderState_eq_at_half {m k : ℕ} (hm : 3 ≤ m) (hk : 3 ≤ k)
    (hcop : Nat.Coprime m k) :
    ladderState m k ((m * k) / 2) = ladderState m k ((m * k) / 2 + 1) := by
  have : NeZero (m * k) := ⟨by
    have : 9 ≤ m * k := Nat.mul_le_mul hm hk
    omega⟩
  let L : ℕ := (m * k) / 2
  have h2L1 : m * k ≤ 2 * L + 1 := by dsimp [L]; omega
  have hall_cross : ∀ (i : ZMod m) (j : ZMod k),
      ∃ s : ℤ, -(L : ℤ) ≤ s ∧ s ≤ (L : ℤ) ∧ i = (s : ZMod m) ∧ j = (s : ZMod k) := by
    intro i j
    let crt := ZMod.chineseRemainder hcop
    let z : ZMod (m * k) := crt.symm (i, j)
    let n : ℕ := z.val
    have hn_lt : n < m * k := z.val_lt
    have hcrt_n : crt (n : ZMod (m * k)) = (i, j) := by
      change crt (z.val : ZMod (m * k)) = (i, j)
      rw [ZMod.natCast_zmod_val]
      exact crt.apply_symm_apply (i, j)
    have hmap_n : crt (n : ZMod (m * k)) = ((n : ZMod m), (n : ZMod k)) :=
      map_natCast crt n
    have hpair : ((n : ZMod m), (n : ZMod k)) = (i, j) := hmap_n.symm.trans hcrt_n
    have hi_n : i = (n : ZMod m) := (Prod.mk.inj hpair).1.symm
    have hj_n : j = (n : ZMod k) := (Prod.mk.inj hpair).2.symm
    by_cases hn_le : n ≤ L
    · refine ⟨(n : ℤ), by omega, by omega, ?_, ?_⟩
      · simpa using hi_n
      · simpa using hj_n
    · refine ⟨(n : ℤ) - ((m * k : ℕ) : ℤ), by omega, by omega, ?_, ?_⟩
      · push_cast
        rw [ZMod.natCast_self, zero_mul, sub_zero]
        exact hi_n
      · push_cast
        rw [ZMod.natCast_self, mul_zero, sub_zero]
        exact hj_n
  apply le_antisymm ladderState_mono
  have hdir : ∀ x y : CoreVert m k, ladderStateDir (L + 1) x y → ladderStateDir L x y := by
    intro x y h
    cases x <;> cases y <;> try exact h
    exact hall_cross _ _
  intro x y h
  rcases h with h1 | h2
  · exact Or.inl (hdir x y h1)
  · exact Or.inr (hdir y x h2)

end FMS2311C83
