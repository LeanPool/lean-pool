/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted the walk and path proofs from RainbowBasics.lean.
module

public import LeanPool.RainbowTournaments.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! # Rainbow walks and paths -/

@[expose] public section

namespace RainbowTournaments

/-! ### 1. Tournament Fundamentals & Symmetric Pair-Flip Construction -/

lemma IsTournament.irrefl {V : Type} {T : V → V → Prop} (hT : IsTournament T) (v : V) :
    ¬ T v v :=
  hT.1 v

lemma IsTournament.asymm {V : Type} {T : V → V → Prop} (hT : IsTournament T) {u v : V}
    (h : T u v) : ¬ T v u := by
  by_cases huv : u = v
  · subst huv
    exact hT.1 u
  · exact (hT.2 u v huv).mp h

lemma IsTournament.total {V : Type} {T : V → V → Prop} (hT : IsTournament T) {u v : V}
    (huv : u ≠ v) : T u v ∨ T v u := by
  by_cases hvu : T v u
  · exact Or.inr hvu
  · exact Or.inl ((hT.2 u v huv).mpr hvu)

lemma IsTournament.not_iff {V : Type} {T : V → V → Prop} (hT : IsTournament T) {u v : V}
    (huv : u ≠ v) : ¬ T u v ↔ T v u := by
  constructor
  · intro hnot
    rcases hT.total huv with huv' | hvu'
    · exact False.elim (hnot huv')
    · exact hvu'
  · exact hT.asymm

lemma IsTournament.op {V : Type} {T : V → V → Prop} (hT : IsTournament T) :
    IsTournament (fun u v ↦ T v u) := by
  refine ⟨fun v ↦ hT.1 v, fun u v huv ↦ ?_⟩
  constructor
  · exact fun hvu ↦ hT.asymm hvu
  · intro hnot
    exact (hT.not_iff huv).mp hnot

/-- Unordered pair indicator on `ℕ`: true iff `{x, y} = {a, b}`. -/
def symPair (a b x y : ℕ) : Bool :=
  (x == a && y == b) || (x == b && y == a)

lemma symPair_comm (a b x y : ℕ) : symPair a b x y = symPair a b y x := by
  dsimp [symPair]
  cases (x == a) <;> cases (y == b) <;> cases (x == b) <;> cases (y == a) <;> simp_all

/-! ### 2. Rainbow Walks, Subwalk Slicing, and Loop-Shortcutting -/

/-- A rainbow directed walk from `x` to `y` uses pairwise distinct edge colors `c : Fin l → ι`,
without requiring the vertex sequence `v : Fin (l + 1) → V` to be injective. -/
def HasRainbowWalk {V ι : Type} (T : ι → V → V → Prop) (x y : V) : Prop :=
  ∃ (l : ℕ) (v : Fin (l + 1) → V) (c : Fin l → ι),
    Function.Injective c ∧
    v ⟨0, Nat.succ_pos l⟩ = x ∧
    v ⟨l, Nat.lt_succ_self l⟩ = y ∧
    ∀ j : Fin l,
      T (c j) (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private lemma hasRainbowPath_of_walk_aux {V ι : Type} (T : ι → V → V → Prop) {x y : V} :
    ∀ (l : ℕ) (v : Fin (l + 1) → V) (c : Fin l → ι),
      Function.Injective c →
      v ⟨0, Nat.succ_pos l⟩ = x →
      v ⟨l, Nat.lt_succ_self l⟩ = y →
      (∀ j : Fin l,
        T (c j) (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) →
      HasRainbowPath T x y := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro v c hc hv0 hvl hstep
    by_cases hinj : Function.Injective v
    · exact ⟨l, v, c, hinj, hc, hv0, hvl, hstep⟩
    · have hex : ∃ a b : Fin (l + 1), a.val < b.val ∧ v a = v b := by
        unfold Function.Injective at hinj
        push Not at hinj
        rcases hinj with ⟨a, b, hvab, hab_ne⟩
        have hval_ne : a.val ≠ b.val := fun h ↦ hab_ne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact ⟨a, b, hlt, hvab⟩
        · exact ⟨b, a, hgt, hvab.symm⟩
      rcases hex with ⟨a, b, hab_lt, hvab⟩
      have ha_lt : a.val < l + 1 := a.isLt
      have hb_lt : b.val < l + 1 := b.isLt
      let d : ℕ := b.val - a.val
      have hd_pos : 1 ≤ d := by dsimp [d]; omega
      have hd_le : d ≤ l := by dsimp [d]; omega
      let l' : ℕ := l - d
      have hl'_lt : l' < l := by dsimp [l']; omega
      let v' : Fin (l' + 1) → V := fun k ↦
        if k.val ≤ a.val then
          v ⟨k.val, by have := k.isLt; dsimp [l', d] at *; omega⟩
        else
          v ⟨k.val + d, by have := k.isLt; dsimp [l', d] at *; omega⟩
      let c' : Fin l' → ι := fun j ↦
        if j.val < a.val then
          c ⟨j.val, by have := j.isLt; dsimp [l', d] at *; omega⟩
        else
          c ⟨j.val + d, by have := j.isLt; dsimp [l', d] at *; omega⟩
      apply ih l' hl'_lt v' c'
      · intro j₁ j₂ hceq
        have hj₁ : j₁.val < l' := j₁.isLt
        have hj₂ : j₂.val < l' := j₂.isLt
        dsimp [c'] at hceq
        split_ifs at hceq with h1 h2 h2
        · have heq := congrArg Fin.val (hc hceq)
          exact Fin.ext heq
        · have heq := congrArg Fin.val (hc hceq)
          dsimp at heq
          omega
        · have heq := congrArg Fin.val (hc hceq)
          dsimp at heq
          omega
        · have heq := congrArg Fin.val (hc hceq)
          dsimp at heq
          apply Fin.ext
          omega
      · exact hv0
      · dsimp [v']
        split_ifs with hl'a
        · have h1 : (⟨l', by omega⟩ : Fin (l + 1)) = a := by
            apply Fin.ext; dsimp [l', d] at *; omega
          have h2 : b = ⟨l, Nat.lt_succ_self l⟩ := by
            apply Fin.ext; dsimp [l', d] at *; omega
          rw [h1, hvab, h2, hvl]
        · have h1 : (⟨l' + d, by dsimp [l', d] at *; omega⟩ : Fin (l + 1)) =
              ⟨l, Nat.lt_succ_self l⟩ := by
            apply Fin.ext; dsimp [l'] at *; omega
          rw [h1, hvl]
      · intro j
        have hj : j.val < l' := j.isLt
        rcases Nat.lt_trichotomy j.val a.val with hja | hjeq | hjgt
        · have hc_eq : c' j = c ⟨j.val, by omega⟩ := by
            simp only [c', ite_eq_left hja]
          have hv1_eq : v' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = v ⟨j.val, by omega⟩ := by
            simp only [v', ite_eq_left hja.le]
          have hv2_eq : v' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = v ⟨j.val + 1, by omega⟩ := by
            simp only [v', ite_eq_left (Nat.succ_le_of_lt hja)]
          rw [hc_eq, hv1_eq, hv2_eq]
          exact hstep ⟨j.val, by omega⟩
        · have hb_lt_l : b.val < l := by dsimp [l', d] at *; omega
          have hc_eq : c' j = c ⟨b.val, hb_lt_l⟩ := by
            dsimp [c']
            split_ifs with hlt
            · omega
            · exact congrArg c (Fin.ext (by dsimp [d]; omega))
          have hv1_eq : v' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
              v ⟨b.val, Nat.lt_succ_of_lt hb_lt_l⟩ := by
            dsimp [v']
            split_ifs with hle
            · have ha_fin : (⟨j.val, by omega⟩ : Fin (l + 1)) = a := Fin.ext hjeq
              have hb_fin : b = (⟨b.val, Nat.lt_succ_of_lt hb_lt_l⟩ : Fin (l + 1)) := Fin.ext rfl
              rw [ha_fin, hvab, hb_fin]
            · omega
          have hv2_eq : v' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
              v ⟨b.val + 1, Nat.succ_lt_succ hb_lt_l⟩ := by
            dsimp [v']
            split_ifs with hle
            · omega
            · exact congrArg v (Fin.ext (by dsimp [d]; omega))
          rw [hc_eq, hv1_eq, hv2_eq]
          exact hstep ⟨b.val, hb_lt_l⟩
        · have hjd_lt : j.val + d < l := by dsimp [l'] at *; omega
          have hc_eq : c' j = c ⟨j.val + d, hjd_lt⟩ := by
            simp only [c', ite_eq_right (not_lt_of_ge hjgt.le)]
          have hv1_eq : v' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
              v ⟨j.val + d, Nat.lt_succ_of_lt hjd_lt⟩ := by
            simp only [v', ite_eq_right (not_le_of_gt hjgt)]
          have hv2_eq : v' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ =
              v ⟨j.val + d + 1, Nat.succ_lt_succ hjd_lt⟩ := by
            dsimp [v']
            split_ifs with hle
            · omega
            · exact congrArg v (Fin.ext (by dsimp; omega))
          rw [hc_eq, hv1_eq, hv2_eq]
          exact hstep ⟨j.val + d, hjd_lt⟩

/-- Loop-shortcutting equivalence: a rainbow simple path from `x` to `y` exists if and only if
a rainbow walk from `x` to `y` exists. -/
theorem hasRainbowPath_iff_hasRainbowWalk {V ι : Type} (T : ι → V → V → Prop) (x y : V) :
    HasRainbowPath T x y ↔ HasRainbowWalk T x y := by
  constructor
  · rintro ⟨l, v, c, _, hc, hv0, hvl, hstep⟩
    exact ⟨l, v, c, hc, hv0, hvl, hstep⟩
  · rintro ⟨l, v, c, hc, hv0, hvl, hstep⟩
    exact hasRainbowPath_of_walk_aux T l v c hc hv0 hvl hstep

lemma hasRainbowPath_of_hasRainbowWalk {V ι : Type} {T : ι → V → V → Prop} {x y : V}
    (h : HasRainbowWalk T x y) : HasRainbowPath T x y :=
  (hasRainbowPath_iff_hasRainbowWalk T x y).mpr h

/-- A slice `p ≤ q` of a rainbow walk `(v, c)` yields a rainbow path from `v p` to `v q`. -/
lemma hasRainbowPath_of_subwalk {V ι : Type} {T : ι → V → V → Prop}
    {L : ℕ} (v : Fin (L + 1) → V) (c : Fin L → ι)
    (hc : Function.Injective c)
    (hstep : ∀ j : Fin L,
      T (c j) (v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
    (p q : Fin (L + 1)) (hpq : p.val ≤ q.val) :
    HasRainbowPath T (v p) (v q) := by
  have hp_lt : p.val < L + 1 := p.isLt
  have hq_lt : q.val < L + 1 := q.isLt
  let l : ℕ := q.val - p.val
  apply hasRainbowPath_of_hasRainbowWalk
  refine ⟨l,
    fun k ↦ v ⟨p.val + k.val, by have := k.isLt; dsimp [l] at *; omega⟩,
    fun j ↦ c ⟨p.val + j.val, by have := j.isLt; dsimp [l] at *; omega⟩,
    ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hceq
    have heq := congrArg Fin.val (hc hceq)
    dsimp at heq
    apply Fin.ext
    omega
  · exact congrArg v (Fin.ext (by dsimp))
  · exact congrArg v (Fin.ext (by dsimp [l]; omega))
  · intro j
    dsimp only
    have hj : p.val + j.val < L := by have := j.isLt; dsimp [l] at *; omega
    have h2 : (⟨p.val + (j.val + 1), by omega⟩ : Fin (L + 1)) =
        ⟨p.val + j.val + 1, Nat.succ_lt_succ hj⟩ := Fin.ext (by dsimp; omega)
    rw [h2]
    exact hstep ⟨p.val + j.val, hj⟩

/-! ### 3. Short Rainbow Path Constructors -/

lemma hasRainbowPath_refl {V ι : Type} (T : ι → V → V → Prop) (x : V) :
    HasRainbowPath T x x := by
  apply hasRainbowPath_of_hasRainbowWalk
  refine ⟨0, fun _ ↦ x, fun j ↦ Fin.elim0 j, ?_, rfl, rfl, fun j ↦ Fin.elim0 j⟩
  intro j; exact Fin.elim0 j

lemma hasRainbowPath_one {V ι : Type} {T : ι → V → V → Prop} {x y : V} {c₀ : ι}
    (h0 : T c₀ x y) : HasRainbowPath T x y := by
  apply hasRainbowPath_of_hasRainbowWalk
  refine ⟨1, fun k ↦ if k.val = 0 then x else y, fun _ ↦ c₀, ?_, rfl, rfl, ?_⟩
  · intro i j _
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  · intro j
    fin_cases j
    exact h0

lemma hasRainbowPath_two {V ι : Type} {T : ι → V → V → Prop} {x u y : V} {c₀ c₁ : ι}
    (hc01 : c₀ ≠ c₁) (h0 : T c₀ x u) (h1 : T c₁ u y) : HasRainbowPath T x y := by
  apply hasRainbowPath_of_hasRainbowWalk
  refine ⟨2,
    fun k ↦ if k.val = 0 then x else if k.val = 1 then u else y,
    fun j ↦ if j.val = 0 then c₀ else c₁,
    ?_, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> simp_all
  · intro j
    fin_cases j
    · exact h0
    · exact h1

lemma hasRainbowPath_three {V ι : Type} {T : ι → V → V → Prop} {x u w y : V} {c₀ c₁ c₂ : ι}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (h0 : T c₀ x u) (h1 : T c₁ u w) (h2 : T c₂ w y) : HasRainbowPath T x y := by
  apply hasRainbowPath_of_hasRainbowWalk
  refine ⟨3,
    fun k ↦ if k.val = 0 then x else if k.val = 1 then u else if k.val = 2 then w else y,
    fun j ↦ if j.val = 0 then c₀ else if j.val = 1 then c₁ else c₂,
    ?_, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> simp_all
  · intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2

lemma hasRainbowPath_four {V ι : Type} {T : ι → V → V → Prop} {x u₁ u₂ u₃ y : V}
    {c₀ c₁ c₂ c₃ : ι}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (h0 : T c₀ x u₁) (h1 : T c₁ u₁ u₂) (h2 : T c₂ u₂ u₃) (h3 : T c₃ u₃ y) :
    HasRainbowPath T x y := by
  apply hasRainbowPath_of_hasRainbowWalk
  refine ⟨4,
    fun k ↦
      if k.val = 0 then x else if k.val = 1 then u₁ else if k.val = 2 then u₂
      else if k.val = 3 then u₃ else y,
    fun j ↦
      if j.val = 0 then c₀ else if j.val = 1 then c₁ else if j.val = 2 then c₂ else c₃,
    ?_, rfl, rfl, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> simp_all
  · intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-! ### 4. Cyclic Shifts, Predecessors, Cut-Crossings, and Pigeonhole Helpers -/

lemma cyclicNext_val {n : ℕ} (i : Fin n) :
    (cyclicNext i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  unfold cyclicNext
  split_ifs <;> rfl

/-- Predecessor on `Fin n` in cyclic order, sending `0` to `n - 1`. -/
def cyclicPrev {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, by omega⟩ else ⟨i.val - 1, by omega⟩

lemma cyclicNext_prev {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cyclicNext (cyclicPrev hn i) = i := by
  have hi : i.val < n := i.isLt
  apply Fin.ext
  rw [cyclicNext_val]
  have hp : (cyclicPrev hn i).val = if i.val = 0 then n - 1 else i.val - 1 := by
    unfold cyclicPrev
    split_ifs <;> rfl
  rw [hp]
  split_ifs <;> omega

lemma cyclicNext_two_ne {n : ℕ} (hn4 : 4 ≤ n) (p : Fin n) :
    cyclicNext (cyclicNext p) ≠ p := by
  have hp : p.val < n := p.isLt
  have h1 := cyclicNext_val p
  have h2 := cyclicNext_val (cyclicNext p)
  intro heq
  have hval := congrArg Fin.val heq
  split_ifs at h1 h2 <;> omega

lemma cyclicNext_three_ne {n : ℕ} (hn4 : 4 ≤ n) (p : Fin n) :
    cyclicNext (cyclicNext (cyclicNext p)) ≠ p := by
  have hp : p.val < n := p.isLt
  have h1 := cyclicNext_val p
  have h2 := cyclicNext_val (cyclicNext p)
  have h3 := cyclicNext_val (cyclicNext (cyclicNext p))
  intro heq
  have hval := congrArg Fin.val heq
  split_ifs at h1 h2 h3 <;> omega

/-- Advance `k` steps from `a` in the cyclic order on `Fin n`. -/
def cyclicShift {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.val + k) % n, Nat.mod_lt _ hn⟩

lemma cyclicNext_shift {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) :
    cyclicNext (cyclicShift hn a k) = cyclicShift hn a (k + 1) := by
  apply Fin.ext
  rw [cyclicNext_val]
  change (if (a.val + k) % n + 1 < n then (a.val + k) % n + 1 else 0) = (a.val + (k + 1)) % n
  let r : ℕ := (a.val + k) % n
  let q : ℕ := (a.val + k) / n
  have hdiv : n * q + r = a.val + k := Nat.div_add_mod (a.val + k) n
  have hr_lt : r < n := Nat.mod_lt _ hn
  have hdecomp : a.val + (k + 1) = (r + 1) + q * n := by
    have hmul : n * q = q * n := Nat.mul_comm n q
    omega
  change (if r + 1 < n then r + 1 else 0) = (a.val + (k + 1)) % n
  rw [hdecomp, Nat.add_mul_mod_self_right]
  split_ifs with hlt
  · exact (Nat.mod_eq_of_lt hlt).symm
  · have h_eq_n : r + 1 = n := by omega
    rw [h_eq_n, Nat.mod_self]

lemma cyclicShift_zero {n : ℕ} (hn : 0 < n) (a : Fin n) :
    cyclicShift hn a 0 = a := by
  apply Fin.ext
  dsimp [cyclicShift]
  exact Nat.mod_eq_of_lt a.isLt

lemma cyclicShift_surj {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    ∃ k : ℕ, k < n ∧ cyclicShift hn a k = b := by
  let k : ℕ := if a.val ≤ b.val then b.val - a.val else b.val + n - a.val
  refine ⟨k, by dsimp [k]; split_ifs <;> omega, ?_⟩
  apply Fin.ext
  dsimp [cyclicShift, k]
  split_ifs with hle
  · have hsum : a.val + (b.val - a.val) = b.val := by omega
    rw [hsum, Nat.mod_eq_of_lt b.isLt]
  · have hsum : a.val + (b.val + n - a.val) = b.val + 1 * n := by omega
    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

/-- On any cyclic ordering `v : Fin n → Fin n` (`Bijective v`), every nontrivial Boolean cut `S`
(`S x = true`, `S y = false`) is exited by at least one cycle step `i` (`S (v i) = true` and
`S (v (cyclicNext i)) = false`). -/
lemma cycle_exists_cut_exit {n : ℕ} (hn : 0 < n) {v : Fin n → Fin n} (hv : Function.Bijective v)
    (S : Fin n → Bool) {x y : Fin n} (hx : S x = true) (hy : S y = false) :
    ∃ i : Fin n, S (v i) = true ∧ S (v (cyclicNext i)) = false := by
  rcases hv.surjective x with ⟨a, rfl⟩
  rcases hv.surjective y with ⟨b, rfl⟩
  by_contra hno
  push Not at hno
  have hclosed : ∀ i : Fin n, S (v i) = true → S (v (cyclicNext i)) = true := by
    intro i hSi
    have := hno i hSi
    cases hnext : S (v (cyclicNext i))
    · exact False.elim (this hnext)
    · rfl
  have hall : ∀ k : ℕ, S (v (cyclicShift hn a k)) = true := by
    intro k
    induction k with
    | zero =>
      rw [cyclicShift_zero hn a]
      exact hx
    | succ k ih =>
      rw [← cyclicNext_shift hn a k]
      exact hclosed (cyclicShift hn a k) ih
  rcases cyclicShift_surj hn a b with ⟨k_ab, _, hreach⟩
  have hSb : S (v b) = true := by
    rw [← hreach]
    exact hall k_ab
  rw [hy] at hSb
  contradiction

/-- Three pairwise distinct indices cannot injectively map into a 2-value set `{a, b}`. -/
lemma three_in_two_false {n : ℕ} {c : Fin n → Fin n} (hc : Function.Injective c)
    {p₁ p₂ p₃ : Fin n} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {a b : ℕ}
    (hc1 : (c p₁).val = a ∨ (c p₁).val = b)
    (hc2 : (c p₂).val = a ∨ (c p₂).val = b)
    (hc3 : (c p₃).val = a ∨ (c p₃).val = b) : False := by
  have n12 : (c p₁).val ≠ (c p₂).val := fun h ↦ h12 (hc (Fin.ext h))
  have n13 : (c p₁).val ≠ (c p₃).val := fun h ↦ h13 (hc (Fin.ext h))
  have n23 : (c p₂).val ≠ (c p₃).val := fun h ↦ h23 (hc (Fin.ext h))
  omega

/-- Cofinal counterexample reduction: exhibiting a strongly rainbow-connected non-Hamiltonian
tournament collection for all `n ≥ M` immediately refutes `StronglyRainbowConnectedConjecture`. -/
theorem not_stronglyRainbowConnectedConjecture_of_ge (M : ℕ)
    (h : ∀ n : ℕ, M ≤ n →
      ∃ T : Fin n → Fin n → Fin n → Prop,
        (∀ i : Fin n, IsTournament (T i)) ∧
        IsStronglyRainbowConnected T ∧
        ¬ HasRainbowHamiltonCycle T) :
    ¬ StronglyRainbowConnectedConjecture := by
  rintro ⟨N₀, _, hN₀⟩
  let n : ℕ := max N₀ M
  have hn_N₀ : N₀ ≤ n := Nat.le_max_left N₀ M
  have hn_M : M ≤ n := Nat.le_max_right N₀ M
  rcases h n hn_M with ⟨T, hT, hsrc, hnrhc⟩
  exact hnrhc (hN₀ n hn_N₀ T hT hsrc)

end RainbowTournaments

end
