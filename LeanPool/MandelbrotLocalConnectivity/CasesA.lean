/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RenRedC

/-! # At most two cycles of rays at a periodic point

`cases`: the field `cases` of `LitRen.Mil00bP`, [Mil00b, Lemma 2.7]: the rays that land at a
periodic point `z` of period `p` are on one orbit under doubling, or there are at most two of
them, both fixed by `2^p`.

Proof (a variant of Milnor's, without critical value sectors). Let `(t, t')` be a shortest pair of
angles of rays with a common landing point `y` on the orbit; `ℓ = t' - t < 1/2`. No angle of the
orbit is in `(t, t')` (`Orb.none`). If the arc from `α` to `β` at one point of the orbit is longer
than `1/2`,
then the arc from `2α` to `2β` contains `(t, t')` (`Orb.long`; [Mil00b, Lemma 2.6]). Let `t`, `t'`
be on different orbits, and let `(α, β)` be another gap between neighbours at `y`, with `α = t'`
or `β = t`. Its shortest image under doubling is the image of an arc longer than `1/2`, so it
contains `(t, t')`; it is not a gap at `y`; so all angles at `y` lie in it,
and it is not longer than `(α, β)`: hence `(α, β)` is longer than `1/2` (`Orb.big`). With three
rays at `y` there are two such gaps, which is impossible. If `t`, `t'` are on one orbit, then so
are all the angles at `y` (`Orb.all`). -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.StarRot

/-! ## Fractional parts -/

lemma fr_eq {x y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (h : ∃ k : ℤ, x = y + k) : Int.fract x = y := by
  obtain ⟨k, rfl⟩ := h; rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨h0, h1⟩]

lemma fr_ex (x : ℝ) : ∃ k : ℤ, x = Int.fract x + k := ⟨⌊x⌋, (Int.fract_add_floor x).symm⟩

lemma fr_pos {x : ℝ} (h : ¬∃ k : ℤ, x = k) : 0 < Int.fract x :=
  lt_of_le_of_ne (Int.fract_nonneg _) fun h1 =>
    h (by obtain ⟨k, hk⟩ := fr_ex x; exact ⟨k, by rw [hk, ← h1, zero_add]⟩)

lemma fr_congr {x y : ℝ} (h : ∃ k : ℤ, x = y + k) : Int.fract x = Int.fract y := by
  obtain ⟨k, rfl⟩ := h; exact Int.fract_add_intCast _ _

/-- the length of the doubled arc -/
lemma fr_two (x : ℝ) :
    Int.fract (2 * x) =
      if Int.fract x < 1 / 2 then 2 * Int.fract x else 2 * Int.fract x - 1 :=
  by
  obtain ⟨k, hk⟩ := fr_ex x
  have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x
  split_ifs with h
  · exact fr_eq (by linarith) (by linarith) ⟨2 * k, by push_cast; linarith⟩
  · exact fr_eq (by linarith) (by linarith) ⟨2 * k + 1, by push_cast; linarith⟩

namespace Dyn
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
include X

/-- **Rays at different points are not linked.** -/
lemma unlink (hJ : Fib.Janiszewski) {x x' : ℂ} (hx : x ∈ K) (hx' : x' ∈ K) (hne : x' ≠ x)
    {α β γ δ : ℝ} (ha : Ld r α x) (hb : Ld r β x) (hc : Ld r γ x') (hd : Ld r δ x')
    (h0 : 0 < Int.fract (γ - α)) (h1 : Int.fract (γ - α) < Int.fract (β - α)) :
    0 < Int.fract (δ - α) ∧ Int.fract (δ - α) < Int.fract (β - α) :=
  by
  have l1 := Int.fract_lt_one (β - α)
  have shift : ∀ {θ : ℝ} {w : ℂ}, Ld r θ w → Ld r (α + Int.fract (θ - α)) w :=
    fun {θ w} h => by
    obtain ⟨k, hk⟩ := fr_ex (θ - α)
    have := X.ld_add (-k) h
    rwa [show θ + ((-k : ℤ) : ℝ) = α + Int.fract (θ - α) by push_cast; linarith] at this
  set β' := α + Int.fract (β - α)
  have hb' := shift hb; have hc' := shift hc
  have b1 : α < β' := by simp only [β']; linarith
  have b2 : β' < α + 1 := by simp only [β']; linarith
  have h2 : r (α + Int.fract (γ - α)) 1 ∈ Sec r x α β' :=
    X.mem_sec hx b1 b2 ⟨by linarith, by simp only [β']; linarith⟩ one_pos
  have hbase : r ((α + β') / 2) 1 ∈ (ry r x α ∪ ry r x β')ᶜ :=
    X.avoid hx b2 ⟨by linarith, by linarith⟩ one_pos
  have hsub : ∀ {θ : ℝ}, Ld r θ x' → ry r x' θ ⊆ (ry r x α ∪ ry r x β')ᶜ :=
    fun {θ} h z hz hz' => by
    rcases hz' with hz' | hz'
    · exact disjoint_left.1 (X.ry_disj hx' hx h ha hne) hz hz'
    · exact disjoint_left.1 (X.ry_disj hx' hx h hb' hne) hz hz'
  have h3 : x' ∈ Sec r x α β' :=
    comp_sub hbase (X.ry_conn hc') (hsub hc') (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩) h2
      (Or.inl rfl)
  have h4 : r δ 1 ∈ Sec r x α β' :=
    comp_sub hbase (X.ry_conn hd) (hsub hd) (Or.inl rfl) h3
      (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
  obtain ⟨k, hk1, hk2⟩ := X.angle_sec hJ hx b1 b2 ha hb' one_pos h4
  have h5 : Int.fract (δ - α) = δ + k - α :=
    fr_eq (by linarith) (by linarith) ⟨-k, by push_cast; ring⟩
  rw [h5]
  exact ⟨by linarith, by simp only [β'] at hk2; linarith⟩

end Dyn

/-! ## An orbit with a shortest pair -/

/--
the orbit of `y`, `P^n(y) = y`; all rays that land on it are fixed by `2^n`; `(t, t')` is a
shortest pair with a common landing point, which is `y`; at each point at least two rays land
-/
structure Orb (r : ℝ → ℝ → ℂ) (K : Set ℂ) (P : ℂ → ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ) :
    Prop where
  hn : 0 < n
  mem : y ∈ K
  fix : P^[n] y = y
  ne : ∀ i, P^[i] y ≠ 0
  fx : ∀ i θ, Ld r θ (P^[i] y) → ∃ m : ℤ, 2 ^ n * θ = θ + m
  land : Ld r t y
  land' : Ld r t' y
  pos : 0 < Int.fract (t' - t)
  min :
    ∀ i α β,
      Ld r α (P^[i] y) →
        Ld r β (P^[i] y) → 0 < Int.fract (β - α) → Int.fract (t' - t) ≤ Int.fract (β - α)
  two : ∀ i α, Ld r α (P^[i] y) → ∃ β, Ld r β (P^[i] y) ∧ 0 < Int.fract (β - α)

namespace Orb
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} {n : ℕ} {y : ℂ} {t t' : ℝ}

lemma sub_fr {α β γ : ℝ} (h : Int.fract (γ - α) ≤ Int.fract (β - α)) :
    Int.fract (β - γ) = Int.fract (β - α) - Int.fract (γ - α) :=
  by
  obtain ⟨k, hk⟩ := fr_ex (γ - α); obtain ⟨j, hj⟩ := fr_ex (β - α)
  exact
    fr_eq (by linarith) (by linarith [Int.fract_nonneg (γ - α), Int.fract_lt_one (β - α)])
      ⟨j - k, by push_cast; linarith⟩

lemma sub_fr' {α β γ : ℝ} (h : Int.fract (β - α) < Int.fract (γ - α)) :
    Int.fract (β - γ) = 1 + Int.fract (β - α) - Int.fract (γ - α) :=
  by
  obtain ⟨k, hk⟩ := fr_ex (γ - α); obtain ⟨j, hj⟩ := fr_ex (β - α)
  exact
    fr_eq (by linarith [Int.fract_nonneg (β - α), Int.fract_lt_one (γ - α)]) (by linarith)
      ⟨j - k - 1, by push_cast; linarith⟩

variable (X : Dyn r K P g) (hJ : Fib.Janiszewski) (O : Orb r K P n y t t')
include X O

omit X in
lemma pow_mul (i : ℕ) {θ : ℝ} {j : ℕ} (h : Ld r θ (P^[j] y)) :
    ∃ m : ℤ, 2 ^ (n * i) * θ = θ + m :=
  LitRen.fix_mul (O.fx j θ h) i

/-- going back on the orbit -/
lemma prev {i j : ℕ} {θ : ℝ} (h : Ld r θ (P^[i + j] y)) :
    ∃ θ', Ld r θ' (P^[j] y) ∧ ∃ m : ℤ, 2 ^ i * θ' = θ + m :=
  by
  refine ⟨2 ^ (n * i - i) * θ, ?_, ?_⟩
  · have h1 := X.ld_iter h (n * i - i)
    have h2 : i ≤ n * i := Nat.le_mul_of_pos_left i O.hn
    rw [← Function.iterate_add_apply, show n * i - i + (i + j) = j + n * i by omega,
      Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed O.fix] at h1
    exact h1
  · have h2 : i ≤ n * i := Nat.le_mul_of_pos_left i O.hn
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h2]
    exact O.pow_mul i h

lemma half {i : ℕ} {α β : ℝ} (ha : Ld r α (P^[i] y)) (hb : Ld r β (P^[i] y)) :
    Int.fract (β - α) ≠ 1 / 2 := fun h =>
  by
  obtain ⟨k, hk⟩ := fr_ex (β - α)
  rw [h] at hk
  have h1 := X.ld_neg ha
  have h2 := X.ld_add (-k) hb
  rw [show β + ((-k : ℤ) : ℝ) = α + 1 / 2 by push_cast; linarith] at h2
  have h3 : P^[i] y = -P^[i] y := tendsto_nhds_unique h2 h1
  exact
    O.ne i
      (by
        have h4 : (2 : ℂ) * P^[i] y = 0 := by linear_combination h3
        exact (mul_eq_zero.1 h4).resolve_left two_ne_zero)

lemma lt_half : Int.fract (t' - t) < 1 / 2 :=
  by
  have h1 := O.half X (i := 0) O.land O.land'
  have h2 : Int.fract (t - t') = 1 - Int.fract (t' - t) :=
    by
    obtain ⟨k, hk⟩ := fr_ex (t' - t)
    exact
      fr_eq (by linarith [Int.fract_lt_one (t' - t)]) (by linarith [O.pos])
        ⟨-k - 1, by push_cast; linarith⟩
  have h3 := O.min 0 t' t O.land' O.land (by rw [h2]; linarith [Int.fract_lt_one (t' - t)])
  rw [h2] at h3
  exact lt_of_le_of_ne (by linarith) h1

include hJ

/-- **No angle of the orbit lies in the shortest arc.** -/
lemma none {i : ℕ} {γ : ℝ} (h : Ld r γ (P^[i] y)) (h0 : 0 < Int.fract (γ - t)) :
    Int.fract (t' - t) ≤ Int.fract (γ - t) :=
  by
  by_contra! h1
  by_cases hy : P^[i] y = y
  · exact absurd (O.min 0 t γ O.land (hy ▸ h) h0) (not_le.2 h1)
  · obtain ⟨δ, hd, hd0⟩ := O.two i γ h
    obtain ⟨h2, h3⟩ := X.unlink hJ O.mem (X.mem_iter O.mem i) hy O.land O.land' h hd h0 h1
    rcases lt_or_ge (Int.fract (γ - t)) (Int.fract (δ - t)) with h4 | h4
    · have := O.min i γ δ h hd hd0
      rw [sub_fr h4.le] at this; linarith
    · have h5 : Int.fract (γ - δ) = Int.fract (γ - t) - Int.fract (δ - t) := sub_fr h4
      have h6 : Int.fract (δ - t) ≠ Int.fract (γ - t) := fun h6 =>
        by
        have := sub_fr (α := t) (β := δ) (γ := γ) h6.ge
        rw [h6, sub_self] at this; exact hd0.ne' this
      have h7 := lt_of_le_of_ne h4 h6
      have := O.min i δ γ hd h (by rw [h5]; linarith)
      rw [h5] at this; linarith

/-- **The image of a long arc contains the shortest arc** ([Mil00b, Lemma 2.6]). -/
lemma long {i : ℕ} {α β : ℝ} (ha : Ld r α (P^[i] y)) (hb : Ld r β (P^[i] y)) (h : 1 / 2 <
    Int.fract (β - α)) :
    Int.fract (t - 2 * α) + Int.fract (t' - t) ≤ Int.fract (2 * β - 2 * α) := by
  have hl := O.lt_half X; have hl0 := O.pos
  have hx := X.mem_iter O.mem i
  have ha2 : Ld r (2 * α) (P^[i + 1] y) := by rw [Function.iterate_succ_apply']; exact X.ld_step ha
  have hb2 : Ld r (2 * β) (P^[i + 1] y) := by rw [Function.iterate_succ_apply']; exact X.ld_step hb
  set ℓ := Int.fract (t' - t)
  set μ := Int.fract (β - α)
  have hμ1 : μ < 1 := Int.fract_lt_one _
  have e1 : Int.fract (2 * β - 2 * α) = 2 * μ - 1 := by rw [← mul_sub, fr_two, ite_eq_right (by
      linarith)]
  rw [e1]
  set s := Int.fract (t - 2 * α) with hs
  have hs0 : 0 ≤ s := Int.fract_nonneg _; have hs1 : s < 1 := Int.fract_lt_one _
  by_contra! hcon
  -- positions from `2α`: `t` is at `s`, `2β` at `2μ - 1`, and `t'` at `s + ℓ`
  have hs2 : 2 * μ - 1 ≤ s := by
    by_contra! h1
    -- `2β` would be in `(t, t')`
    have h2 : Int.fract (2 * β - t) = 2 * μ - 1 - s := by rw [sub_fr (α := 2 * α)
        (by rw [e1]; exact h1.le), e1]
    have := O.none X hJ hb2 (by rw [h2]; linarith)
    rw [h2] at this; linarith
  have hs3 : s + ℓ ≤ 1 := by
    by_contra! h1
    -- `2α` would be in `(t, t')`
    have h2 : Int.fract (2 * α - t) = 1 - s := by
      obtain ⟨k, hk⟩ := fr_ex (t - 2 * α)
      exact fr_eq (by linarith) (by linarith) ⟨-k - 1, by push_cast; linarith⟩
    have := O.none X hJ ha2 (by rw [h2]; linarith)
    rw [h2] at this; linarith
  -- the preimages of `t`, `t'` in the short arc from `β` to `α`
  obtain ⟨k, hk⟩ := fr_ex (t - 2 * α)
  obtain ⟨j, hj⟩ := fr_ex (t' - t)
  obtain ⟨b, hb'⟩ := fr_ex (β - α)
  set τ := α + (s + 1) / 2 with hτ
  set τ' := τ + ℓ / 2 with hτ'
  obtain ⟨σ, hσ, m, hm⟩ := O.prev X (i := 1) (j := n - 1) (θ := t)
      (by rw [show 1 + (n - 1) = n by have := O.hn; omega, O.fix]; exact O.land)
  obtain ⟨σ', hσ', m', hm'⟩ := O.prev X (i := 1) (j := n - 1) (θ := t')
      (by rw [show 1 + (n - 1) = n by have := O.hn; omega, O.fix]; exact O.land')
  set w := P^[n - 1] y
  have hw0 : w ≠ 0 := O.ne _
  have hww : w ≠ -w := fun h => hw0 (by have h4 : (2 : ℂ) * w = 0 := by linear_combination h
                                        exact (mul_eq_zero.1 h4).resolve_left two_ne_zero)
  have hwK : w ∈ K := X.mem_iter O.mem _
  -- a ray whose double is that of a ray at `w`
  have dbl : ∀ {σ x : ℝ} {a : ℤ}, Ld r σ w → 2 * x = 2 * σ + a → (Ld r x w ∧ Ld r (x + 1 / 2)
      (-w)) ∨ (Ld r x (-w) ∧ Ld r (x + 1 / 2) w) := fun {σ x a} h1 h2 => by
    rcases Int.even_or_odd' a with ⟨c, rfl | rfl⟩
    · have h3 : Ld r x w := by have := X.ld_add c h1; rwa [show σ + (c : ℝ) =
        x by push_cast at h2; linarith] at this
      exact Or.inl ⟨h3, X.ld_neg h3⟩
    · have h3 : Ld r (x + 1 / 2) w := by have := X.ld_add (c + 1) h1; rwa [show σ + ((c + 1 : ℤ)
        : ℝ) = x + 1 / 2 by push_cast at h2 ⊢; linarith] at this
      have h4 := X.ld_add (-1) (X.ld_neg h3)
      rw [show x + 1 / 2 + 1 / 2 + ((-1 : ℤ) : ℝ) = x by push_cast; ring] at h4
      exact Or.inr ⟨h4, h3⟩
  have d1 := dbl (x := τ) (a := -m - k + 1) hσ (by
    rw [pow_one] at hm
    push_cast
    simp only [hτ]
    linarith)
  have d2 := dbl (x := τ') (a := -m' - k - j + 1)
    hσ' (by rw [pow_one] at hm'; push_cast; simp only [hτ', hτ]; linarith)
  -- positions from `α`
  have p1 : Int.fract (τ - α) = (s + 1) / 2 := fr_eq (by linarith) (by linarith) ⟨0,
      by simp only [hτ]; push_cast; ring⟩
  have p3 : Int.fract (τ + 1 / 2 - α) = s / 2 := fr_eq (by linarith) (by linarith) ⟨1,
      by simp only [hτ]; push_cast; ring⟩
  have p4 : Int.fract (τ' + 1 / 2 - α) = (s + ℓ) / 2 := fr_eq (by linarith) (by linarith) ⟨1,
      by simp only [hτ', hτ]; push_cast; ring⟩
  -- a point `v ≠ P^i(y)` with one ray strictly in the long arc and one in the short arc
  have link : ∀ {v : ℂ} {γ δ : ℝ}, v ∈ K → v ≠ P^[i] y → Ld r γ v → Ld r δ v → 0 < Int.fract (γ -
      α) → Int.fract (γ - α) < μ → μ ≤ Int.fract (δ - α) → False := fun {v γ δ} hv hne h1 h2 h3 h4
      h5 =>
    absurd (X.unlink hJ hx hv hne ha hb h1 h2 h3 h4).2 (not_lt.2 h5)
  -- rays that land at `P^i(y)` are not at position `0`, unless equal to `α`
  have key : ∀ {v v' : ℂ}, v ∈ K → v' ∈ K → v ≠ v' → Ld r τ v → Ld r (τ + 1 / 2) v' → Ld r τ' v' →
      Ld r (τ' + 1 / 2) v → False := fun {v v'} hv hv' hne h1 h2 h3 h4 => by
    have hv1 : v = P^[i] y := by
      by_contra h5
      exact link hv h5 h4 h1 (by rw [p4]; linarith) (by rw [p4]; linarith) (by rw [p1]; linarith)
    have h6 : v' ≠ P^[i] y := fun h => hne (hv1.trans h.symm)
    rcases hs0.lt_or_eq with h7 | h7
    · rcases lt_or_ge (s + ℓ) 1 with h8 | h8
      · have p2 : Int.fract (τ' - α) = (s + ℓ + 1) / 2 := fr_eq (by linarith) (by linarith) ⟨0,
          by simp only [hτ', hτ]; push_cast; ring⟩
        exact link hv' h6 h2 h3 (by rw [p3]; linarith) (by rw [p3]; linarith) (by rw [p2]; linarith)
      · -- `τ'` is `α` mod 1
        have h9 := X.ld_add (-1) h3
        rw [show τ' + ((-1 : ℤ) : ℝ) = α by simp only [hτ', hτ]; push_cast; linarith] at h9
        exact h6 (tendsto_nhds_unique h9 ha)
    · -- `τ + 1/2` is `α` mod 1
      have h9 := X.ld_add (-1) h2
      rw [show τ + 1 / 2 + ((-1 : ℤ) : ℝ) = α by simp only [hτ]; push_cast; linarith] at h9
      exact h6 (tendsto_nhds_unique h9 ha)
  -- a pair of length `ℓ/2`
  have short : ∀ {x x' : ℝ}, Ld r x w → Ld r x' w → x' - x = ℓ / 2 → False := fun {x x'}
      h1 h2 h3 => by
    have h4 : Int.fract (x' - x) = ℓ / 2 := by rw [h3]; exact Int.fract_eq_self.2 ⟨by linarith,
        by linarith⟩
    have := O.min (n - 1) x x' h1 h2 (by rw [h4]; linarith)
    rw [h4] at this; linarith
  rcases d1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases d2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact short a1 b1 (by simp only [hτ']; ring)
  · exact key hwK (X.nK _ hwK) hww a1 a2 b1 b2
  · exact key (X.nK _ hwK) hwK hww.symm a1 a2 b1 b2
  · exact short a2 b2 (by simp only [hτ']; ring)

/-- **A gap at `y`, not an iterated image of `(t, t')`, is longer than `1/2`.** -/
lemma big {α β : ℝ} (ha : Ld r α y) (hb : Ld r β y) (h0 : 0 < Int.fract (β - α)) (hgap : ∀ γ,
    Ld r γ y → 0 < Int.fract (γ - α) → Int.fract (β - α) ≤ Int.fract (γ - α))
    (hno : ∀ i : ℕ, ¬ ((∃ m : ℤ, 2 ^ i * α = t + m) ∧ ∃ m : ℤ, 2 ^ i * β = t' + m))
        : 1 / 2 < Int.fract (β - α) := by
  have hl0 := O.pos
  let L : ℕ → ℝ := fun i => Int.fract (2 ^ i * β - 2 ^ i * α)
  have hA : ∀ i, Ld r (2 ^ i * α) (P^[i] y) := fun i => X.ld_iter ha i
  have hB : ∀ i, Ld r (2 ^ i * β) (P^[i] y) := fun i => X.ld_iter hb i
  have hLpos : ∀ i, 0 < L i := fun i => by
    have := X.order_iter hJ O.mem (m := i) (fun j _ => O.ne j)
        ha ha hb (by rw [sub_self, Int.fract_zero]; exact h0)
    rwa [sub_self, Int.fract_zero] at this
  have hLn : L n = L 0 := by
    obtain ⟨a, h1⟩ := O.fx 0 α ha; obtain ⟨b, h2⟩ := O.fx 0 β hb
    exact fr_congr ⟨b - a, by rw [h1, h2]; push_cast; ring⟩
  -- a shortest image, not the first one
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 n) L ⟨n, Finset.mem_Icc.2 ⟨O.hn,
      le_rfl⟩⟩
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.1 hi
  have hle0 : L i ≤ L 0 := hLn ▸ hmin n (Finset.mem_Icc.2 ⟨O.hn, le_rfl⟩)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hstep : L (k + 1) = Int.fract (2 * (2 ^ k * β - 2 ^ k * α)) :=
      by simp only [L]; congr 1; ring
  have hlek : L (k + 1) ≤ L k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact hle0
    · exact hmin k (Finset.mem_Icc.2 ⟨hk, by omega⟩)
  have hk2 : 1 / 2 < L k := by
    by_contra! h1
    have h2 : L k < 1 / 2 := lt_of_le_of_ne h1 (O.half X (hA k) (hB k))
    rw [hstep, fr_two, ite_eq_left h2] at hlek
    have := hLpos k
    have hlek : 2 * L k ≤ L k := hlek
    linarith
  have hlong := O.long X hJ (hA k) (hB k) hk2
  have e1 : 2 * (2 ^ k * α) = 2 ^ (k + 1) * α := by ring
  have e2 : 2 * (2 ^ k * β) = 2 ^ (k + 1) * β := by ring
  rw [e1, e2] at hlong
  set i := k + 1
  have hlong : Int.fract (t - 2 ^ i * α) + Int.fract (t' - t) ≤ L i := hlong
  have hL0 : L 0 = Int.fract (β - α) := by simp [L]
  have hs0 := Int.fract_nonneg (t - 2 ^ i * α)
  by_cases hy : P^[i] y = y
  · -- then the image is the gap `(t, t')`
    exfalso
    have hA' : Ld r (2 ^ i * α) y := hy ▸ hA i
    have hB' : Ld r (2 ^ i * β) y := hy ▸ hB i
    -- no ray at `y` lies in the image
    have hgap' : ∀ γ, Ld r γ y → 0 < Int.fract (γ - 2 ^ i * α) → L i ≤ Int.fract (γ - 2 ^ i * α)
        := fun γ hγ h1 => by
      by_contra! h2
      obtain ⟨γ', h3, m, h4⟩ := O.prev X (i := i) (j := 0) (θ := γ) (by rw [add_zero, hy]; exact hγ)
      have h3 : Ld r γ' y := h3
      have h5 : Int.fract (2 ^ i * γ' - 2 ^ i * α) = Int.fract (γ - 2 ^ i * α) := fr_congr ⟨m,
          by rw [h4]; ring⟩
      have h6 : 0 < Int.fract (γ' - α) := by
        refine lt_of_le_of_ne (Int.fract_nonneg _) fun h6 => ?_
        obtain ⟨j, hj⟩ := fr_ex (γ' - α)
        rw [← h6, zero_add] at hj
        have : Int.fract (2 ^ i * γ' - 2 ^ i * α) = 0 := fr_eq le_rfl one_pos ⟨2 ^ i * j,
            by push_cast; rw [← hj]; ring⟩
        rw [h5] at this; exact h1.ne' this
      rcases (hgap γ' h3 h6).lt_or_eq with h7 | h7
      · have := X.order_iter hJ O.mem (m := i) (fun j _ => O.ne j) ha hb h3 h7
        rw [h5] at this; exact lt_asymm this h2
      · -- `γ' = β` mod 1
        obtain ⟨j, hj⟩ := fr_ex (γ' - α); obtain ⟨j', hj'⟩ := fr_ex (β - α)
        have : L i = Int.fract (2 ^ i * γ' - 2 ^ i * α) := fr_congr ⟨2 ^ i * (j' - j),
            by push_cast; linear_combination (2 : ℝ) ^ i * (hj' - hj + h7)⟩
        rw [h5] at this; exact h2.ne' this
    have h1 : Int.fract (t - 2 ^ i * α) = 0 := by
      by_contra h2
      have h3 := hgap' t O.land (lt_of_le_of_ne hs0 (Ne.symm h2))
      linarith
    obtain ⟨m, hm⟩ := fr_ex (t - 2 ^ i * α)
    rw [h1, zero_add] at hm
    have h2 : Int.fract (t' - 2 ^ i * α) = Int.fract (t' - t) := fr_congr ⟨m, by linarith⟩
    have h3 := hgap' t' O.land' (by rw [h2]; exact hl0)
    rw [h2] at h3
    have h4 : L i = Int.fract (t' - t) := le_antisymm h3 (by linarith)
    refine hno i ⟨⟨-m, by push_cast; linarith⟩, ?_⟩
    obtain ⟨j, hj⟩ := fr_ex (2 ^ i * β - 2 ^ i * α); obtain ⟨j', hj'⟩ := fr_ex (t' - t)
    have h4 : Int.fract (2 ^ i * β - 2 ^ i * α) = Int.fract (t' - t) := h4
    exact ⟨j - j' - m, by push_cast; linarith⟩
  · -- all rays at `y` lie in the image
    have h1 : 0 < Int.fract (t - 2 ^ i * α) := by
      refine lt_of_le_of_ne hs0 fun h1 => hy ?_
      obtain ⟨m, hm⟩ := fr_ex (t - 2 ^ i * α)
      rw [← h1, zero_add] at hm
      have h2 := X.ld_add m (hA i)
      rw [show 2 ^ i * α + (m : ℝ) = t by linarith] at h2
      exact tendsto_nhds_unique h2 O.land
    have hin : ∀ γ, Ld r γ y → 0 < Int.fract (γ - 2 ^ i * α) ∧ Int.fract (γ - 2 ^ i * α) < L i :=
        fun γ hγ =>
      X.unlink hJ (X.mem_iter O.mem i) O.mem (Ne.symm hy) (hA i) (hB i)
          O.land hγ h1 (by change _ < L i; linarith)
    obtain ⟨a1, a2⟩ := hin α ha
    obtain ⟨b1, b2⟩ := hin β hb
    rw [hL0] at hle0
    rcases le_or_gt (Int.fract (α - 2 ^ i * α)) (Int.fract (β - 2 ^ i * α)) with h2 | h2
    · rw [sub_fr h2] at hle0; linarith
    · rw [sub_fr' h2] at hle0 ⊢; linarith

/-- **Three rays at `y`**: then `t` and `t'` are on one orbit. -/
lemma three {s : ℝ} (hs : Ld r s y) (h1 : 0 < Int.fract (s - t)) (h2 : 0 < Int.fract (s - t'))
    : LitRen.SameOrb t t' ∨ LitRen.SameOrb t' t := by
  by_contra! hcon
  obtain ⟨n1, n2⟩ := hcon
  have hl0 := O.pos
  set ℓ := Int.fract (t' - t) with hℓ
  -- the angles at `y` in `[0, 1)`
  have hfin : {γ : ℝ | 0 ≤ γ ∧ γ < 1 ∧ Ld r γ y}.Finite := by
    refine ((LitRen.Fx_card O.hn).1.insert 0).subset ?_
    rintro γ ⟨h3, h4, h5⟩
    rcases h3.lt_or_eq with h6 | h6
    · exact Or.inr ⟨h6, h4, O.fx 0 γ h5⟩
    · exact Or.inl h6.symm
  have red : ∀ γ, Ld r γ y → Int.fract γ ∈ {γ : ℝ | 0 ≤ γ ∧ γ < 1 ∧ Ld r γ y} := fun γ h => by
    refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
    obtain ⟨k, hk⟩ := fr_ex γ
    have := X.ld_add (-k) h
    rwa [show γ + ((-k : ℤ) : ℝ) = Int.fract γ by push_cast; linarith] at this
  -- a nearest ray for a function that depends on the class mod 1
  have near : ∀ F : ℝ → ℝ, (∀ γ, F (Int.fract γ) = F γ) → 0 < F s → ∃ v, Ld r v y ∧ 0 < F v ∧ ∀ γ,
      Ld r γ y → 0 < F γ → F v ≤ F γ := fun F hF h0 => by
    obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := Set.exists_min_image ({γ : ℝ | 0 ≤ γ ∧ γ < 1 ∧ Ld r γ
        y} ∩ {γ | 0 < F γ}) F (hfin.subset inter_subset_left) ⟨_, red s hs,
        by change 0 < F _; rw [hF]; exact h0⟩
    exact ⟨v, hv1.2.2, hv2, fun γ h3 h4 => by have := hv3 _ ⟨red γ h3,
          by change 0 < F _; rw [hF]; exact h4⟩; rwa [hF] at this⟩
  have fF : ∀ γ a : ℝ, Int.fract (Int.fract γ - a) = Int.fract (γ - a) := fun γ a => by
    obtain ⟨k, hk⟩ := fr_ex γ; exact fr_congr ⟨-k, by push_cast; linarith⟩
  have fF' : ∀ γ a : ℝ, Int.fract (a - Int.fract γ) = Int.fract (a - γ) := fun γ a => by
    obtain ⟨k, hk⟩ := fr_ex γ; exact fr_congr ⟨k, by linarith⟩
  have neg : ∀ {a b : ℝ}, 0 < Int.fract (b - a) → Int.fract (a - b) = 1 - Int.fract (b - a) :=
      fun {a b} h => by
    obtain ⟨k, hk⟩ := fr_ex (b - a)
    exact fr_eq (by linarith [Int.fract_lt_one (b - a)]) (by linarith) ⟨-k - 1,
        by push_cast; linarith⟩
  -- the right neighbour `u` of `t'`, the left neighbour `w` of `t`
  obtain ⟨u, hu, hu0, humin⟩ := near (fun γ => Int.fract (γ - t')) (fun γ => fF γ t') h2
  obtain ⟨w, hw, hw0, hwmin⟩ := near (fun γ => Int.fract (t - γ)) (fun γ => fF' γ t)
      (by rw [neg h1]; linarith [Int.fract_lt_one (s - t)])
  -- the position of `s`
  have hs1 : ℓ < Int.fract (s - t) := by
    refine lt_of_le_of_ne (O.none X hJ (i := 0) hs h1) fun h => ?_
    have := sub_fr (α := t) (β := s) (γ := t') h.le
    rw [← hℓ, ← h, sub_self] at this; exact h2.ne' this
  have hs2 : Int.fract (s - t') = Int.fract (s - t) - ℓ := sub_fr hs1.le
  have hs3 : Int.fract (t - s) = 1 - Int.fract (s - t) := neg h1
  have hl1 := Int.fract_lt_one (s - t)
  have b1 := O.big X hJ O.land' hu hu0 (fun γ hγ h => humin γ hγ h) fun i ⟨⟨m, hm⟩, _⟩ => n2 ⟨i,
      -m, by push_cast; linarith⟩
  have b2 := O.big X hJ hw O.land hw0 (fun γ hγ h => by
    -- a ray between `w` and `t` would be nearer to `t`
    by_contra! h3
    have h4 := sub_fr h3.le
    have h5 := hwmin γ hγ (by rw [h4]; linarith)
    rw [h4] at h5; linarith) fun i ⟨_, m, hm⟩ => n1 ⟨i, -m, by push_cast; linarith⟩
  have c1 := humin s hs h2
  have c2 := hwmin s hs (by rw [hs3]; linarith)
  rw [hs2] at c1; rw [hs3] at c2
  linarith

/-- **`t` and `t'` on one orbit**: then all rays at `y` are on this orbit. -/
lemma all {k : ℕ} (hk : ∃ m : ℤ, t' = 2 ^ k * t + m) {γ : ℝ} (hγ : Ld r γ y) : LitRen.SameOrb t γ
    := by
  by_contra hcon
  have hl0 := O.pos
  obtain ⟨m₀, hm₀⟩ := hk
  -- the rays at `y` on the orbit of `t`, as `2^i t`, `i < n`
  let B : Set ℕ := {i | i < n ∧ Ld r (2 ^ i * t) y}
  have hBf : B.Finite := (finite_lt_nat n).subset fun i h => h.1
  have hB0 : 0 ∈ B := ⟨O.hn, by simpa using O.land⟩
  obtain ⟨i, ⟨hin, hi⟩, hmin⟩ := Set.exists_min_image B (fun i => Int.fract (γ - 2 ^ i * t))
      hBf ⟨0, hB0⟩
  have hred : ∀ j, Ld r (2 ^ j * t) y → Int.fract (γ - 2 ^ i * t) ≤ Int.fract (γ - 2 ^ j * t) :=
      fun j hj => by
    have h1 : ∃ m : ℤ, 2 ^ j * t = 2 ^ (j % n) * t + m := by
      obtain ⟨m, hm⟩ := O.pow_mul (j / n) (j := 0) (θ := t) O.land
      refine ⟨2 ^ (j % n) * m, ?_⟩
      conv_lhs => rw [← Nat.mod_add_div j n, pow_add, mul_assoc, hm]
      push_cast; ring
    obtain ⟨m, hm⟩ := h1
    have h2 : Ld r (2 ^ (j % n) * t) y := by
      have := X.ld_add (-m) hj; rwa [show 2 ^ j * t + ((-m : ℤ) : ℝ) = 2 ^ (j % n)
          * t by push_cast; linarith] at this
    have h3 := hmin (j % n) ⟨Nat.mod_lt _ O.hn, h2⟩
    refine h3.trans_eq (fr_congr ⟨m, by rw [hm]; ring⟩)
  have hpos : 0 < Int.fract (γ - 2 ^ i * t) := fr_pos fun ⟨m, hm⟩ => hcon ⟨i, m, by linarith⟩
  -- back to `t`: `2^e` with `e = n i - i`
  have hiy : P^[i] y = y := tendsto_nhds_unique (X.ld_iter O.land i) hi
  set e := n * i - i
  have hie : i ≤ n * i := Nat.le_mul_of_pos_left i O.hn
  have hey : P^[e] y = y := by
    have h1 : P^[e] (P^[i] y) = y := by rw [← Function.iterate_add_apply,
        Nat.sub_add_cancel hie, Function.iterate_mul]; exact Function.iterate_fixed O.fix _
    rwa [hiy] at h1
  obtain ⟨m₁, hm₁⟩ := O.pow_mul i (j := 0) (θ := t) O.land
  have he1 : 2 ^ e * (2 ^ i * t) = t + m₁ := by rw [←
    mul_assoc, ← pow_add, Nat.sub_add_cancel hie]; exact hm₁
  -- the ray `b' = 2^i t'` is sent to `t'`
  have hb' : Ld r (2 ^ i * t') y := by have := X.ld_iter O.land' i; rwa [hiy] at this
  obtain ⟨m₂, hm₂⟩ := O.pow_mul i (j := 0) (θ := t') O.land'
  have he2 : 2 ^ e * (2 ^ i * t') = t' + m₂ :=
    by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hie]; exact hm₂
  have hlt : Int.fract (γ - 2 ^ i * t) < Int.fract (2 ^ i * t' - 2 ^ i * t) := by
    by_contra! h1
    have h0 : 0 < Int.fract (2 ^ i * t' - 2 ^ i * t) := by
      have := X.order_iter hJ O.mem (m := i) (fun j _ => O.ne j) O.land O.land O.land'
          (by rw [sub_self, Int.fract_zero]; exact hl0)
      rwa [sub_self, Int.fract_zero] at this
    have h2 := sub_fr h1
    have h3 : Int.fract (γ - 2 ^ i * t') = Int.fract (γ - 2 ^ (i + k) * t) := fr_congr ⟨-(2 ^ i *
        m₀), by rw [hm₀]; push_cast; ring⟩
    have h4 : Ld r (2 ^ (i + k) * t) y := by
      have := X.ld_add (-(2 ^ i * m₀)) hb'
      rwa [show 2 ^ i * t' + ((-(2 ^ i * m₀) : ℤ) : ℝ) = 2 ^ (i + k)
          * t by rw [hm₀]; push_cast; ring] at this
    have h5 := hred _ h4
    rw [← h3, h2] at h5; linarith
  have h5 := X.order_iter hJ O.mem (m := e) (fun j _ => O.ne j) hi hγ hb' hlt
  have h6 := X.order_iter hJ O.mem (m := e) (fun j _ => O.ne j)
      hi hi hγ (by rw [sub_self, Int.fract_zero]; exact hpos)
  rw [sub_self, Int.fract_zero] at h6
  have h7 : Int.fract (2 ^ e * (2 ^ i * t') - 2 ^ e * (2 ^ i * t)) = Int.fract (t' - t) :=
      fr_congr ⟨m₂ - m₁, by rw [he1, he2]; push_cast; ring⟩
  have h8 : Int.fract (2 ^ e * γ - 2 ^ e * (2 ^ i * t)) = Int.fract (2 ^ e * γ - t) :=
      fr_congr ⟨-m₁, by rw [he1]; push_cast; ring⟩
  rw [h7, h8] at h5; rw [h8] at h6
  have h9 : Ld r (2 ^ e * γ) (P^[0] y) := by have := X.ld_iter hγ e; rwa [hey] at this
  exact absurd (O.none X hJ h9 h6) (not_le.2 h5)

end Orb
end MLC.StarRot
