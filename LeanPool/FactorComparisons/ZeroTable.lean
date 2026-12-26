/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.ZeroHistory
public import LeanPool.FactorComparisons.Split

/-!
# The table criterion at length zero

Exact residual equivalence when no positive length digit has yet appeared.
-/

@[expose] public section

namespace MarkerExact
open FactorBound FactorBound.PowerTests

variable {k s Q L : ℕ} {q r : Query}

/-- During a window of length less than Q, a marker can only be at
offset zero or at the start of the next Q-block. -/
private lemma short_hit (hQ : 0 < Q) {t : ℕ} (ht : t < 2 * Q) (a : ℕ) :
    Q * L ∣ Q * a + t ↔ (t = 0 ∧ L ∣ a) ∨ (t = Q ∧ L ∣ a + 1) := by
  constructor
  · intro h
    have hd : Q ∣ t :=
      (Nat.dvd_add_iff_right (Nat.dvd_mul_right Q a)).mpr
        ((Nat.dvd_mul_right Q L).trans h)
    obtain ⟨u, rfl⟩ := hd
    rw [Nat.mul_comm 2] at ht
    have hu := Nat.lt_of_mul_lt_mul_left ht
    rw [← Nat.mul_add, Nat.mul_dvd_mul_iff_left hQ] at h
    rcases (show u = 0 ∨ u = 1 by omega) with rfl | rfl
    · exact Or.inl ⟨by simp, by simpa using h⟩
    · exact Or.inr ⟨by simp, h⟩
  · rintro (⟨he, h⟩ | ⟨he, h⟩) <;> subst t
    · simpa using Nat.mul_dvd_mul_left Q h
    · simpa [Nat.mul_add] using Nat.mul_dvd_mul_left Q h

private lemma short_mark {a b x z i : ℕ} (hx : x < Q) (hz : z < Q) (hi : i < z)
    (h₀ : 2 ≤ Q → (L ∣ a ↔ L ∣ b)) (h₁ : 3 ≤ Q → (L ∣ a + 1 ↔ L ∣ b + 1)) :
    mark (Q * L) (Q * a + x + i) = mark (Q * L) (Q * b + x + i) := by
  have hQ : 0 < Q := by omega
  have ht : x+i < 2*Q := by omega
  simp only [mark, decide_eq_decide, Nat.add_assoc, short_hit hQ ht, h₀ (by omega)]
  by_cases he : x+i = Q
  · rw [h₁ (by omega)]
  · simp only [he, false_and]

/-- Orient the answer so that c names the track under test. -/
private def probe (Q L : ℕ) (q : Query) (c : Bool) (x y z : ℕ) : Prop :=
  ∀ i < z, (Q*L ∣ Q*q.pos c+x+i ↔ Q*L ∣ Q*q.pos (!c)+y+i)

private lemma probe_agree (hq : q.len = 0) (hr : r.len = 0)
    (h : agree (Q * L) Q q r) (c : Bool) {x y z : ℕ}
    (hx : x < Q) (hy : y < Q) (hz : z < Q) :
    probe Q L q c x y z ↔ probe Q L r c x y z := by
  cases c
  · simpa only [probe, Bool.not_false, ans, hq, hr, Nat.mul_zero, Nat.zero_add,
      mark, decide_eq_decide] using h x hx y hy z hz
  · have e := h y hy x hx z hz
    simp only [ans, hq, hr, Nat.mul_zero, Nat.zero_add, mark, decide_eq_decide] at e
    constructor
    · intro u i hi
      exact (e.mp (fun j hj => (u j hj).symm) i hi).symm
    · intro u i hi
      exact (e.mpr (fun j hj => (u j hj).symm) i hi).symm

private lemma probe_start (hQ : 2 ≤ Q) (q : Query) (c : Bool) :
    probe Q L q c 0 1 1 ↔ ¬ L ∣ q.pos c := by
  have hp : 0 < Q := by omega
  have h1 : 1 < 2*Q := by omega
  have t (i : ℕ) (hi : i < 1) :
      (Q*L ∣ Q*q.pos c+0+i ↔ Q*L ∣ Q*q.pos (!c)+1+i) ↔ ¬ L ∣ q.pos c := by
    rw [show i = 0 by omega]
    simp only [Nat.add_zero, Nat.mul_dvd_mul_iff_left hp, short_hit hp h1,
      show 1 ≠ Q by omega, show 1 ≠ 0 by omega, false_and, or_false, iff_false]
  exact ⟨fun h => (t 0 (by decide)).mp (h 0 (by decide)),
    fun h i hi => (t i hi).mpr h⟩

private lemma probe_next (hQ : 3 ≤ Q) (q : Query) (c : Bool) :
    probe Q L q c (Q - 1) 1 2 ↔ ¬ L ∣ q.pos c + 1 := by
  have hp : 0 < Q := by omega
  have t (i : ℕ) (hi : i < 2) :
      (Q*L ∣ Q*q.pos c+(Q-1)+i ↔ Q*L ∣ Q*q.pos (!c)+1+i) ↔
        ¬ (i = 1 ∧ L ∣ q.pos c+1) := by
    rw [Nat.add_assoc, Nat.add_assoc,
      short_hit hp (show Q-1+i < 2*Q by omega), short_hit hp (show 1+i < 2*Q by omega)]
    simp only [show Q-1+i ≠ 0 by omega, show Q-1+i = Q ↔ i = 1 by omega,
      show 1+i ≠ 0 by omega, show 1+i ≠ Q by omega, false_and, false_or, iff_false]
  exact ⟨fun h hd => (t 1 (by decide)).mp (h 1 (by decide)) ⟨rfl, hd⟩,
    fun h i hi => (t i hi).mpr (fun v => h v.2)⟩

private theorem short_agree (hq : q.len = 0) (hr : r.len = 0) :
    agree (Q * L) Q q r ↔ ∀ c : Bool,
      (2 ≤ Q → (L ∣ q.pos c ↔ L ∣ r.pos c)) ∧
      (3 ≤ Q → (L ∣ q.pos c + 1 ↔ L ∣ r.pos c + 1)) := by
  constructor
  · intro h c
    constructor
    · intro hQ
      have e := probe_agree hq hr h c (x := 0) (y := 1) (z := 1)
        (by omega) (by omega) (by omega)
      rwa [probe_start hQ, probe_start hQ, not_iff_not] at e
    · intro hQ
      have e := probe_agree hq hr h c (x := Q-1) (y := 1) (z := 2)
        (by omega) (by omega) (by omega)
      rwa [probe_next hQ, probe_next hQ, not_iff_not] at e
  · intro h x hx y hy z hz
    simp only [ans, hq, hr, Nat.mul_zero, Nat.zero_add]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [short_mark hx hz hi (h false).1 (h false).2, short_mark hy hz hi (h true).1 (h true).2]

private lemma start_visible (hk : 2 ≤ k) {l : ℕ} (hl : 1 ≤ l) :
    2 ≤ k ^ (s - l) ↔ l ≤ s - 1 := by
  constructor
  · intro h
    by_contra hlt
    rw [show s-l = 0 by omega, pow_zero] at h
    omega
  · intro h
    have hm := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ s-l by omega)
    rw [pow_one] at hm
    exact hk.trans hm

private lemma next_visible (hk : 2 ≤ k) {l : ℕ} (hl : 1 ≤ l) :
    3 ≤ k ^ (s - l) ↔ l ≤ rightBound k s := by
  unfold rightBound
  split
  · next he =>
    subst k
    constructor
    · intro h
      by_contra hlt
      have e := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s-l ≤ 1 by omega)
      rw [pow_one] at e
      omega
    · intro h
      exact (show 3 ≤ 2^2 by decide).trans
        (Nat.pow_le_pow_right (by decide) (show 2 ≤ s-l by omega))
  · constructor
    · intro h
      exact (start_visible hk hl).mp (by omega)
    · intro h
      have hm := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ s-l by omega)
      rw [pow_one] at hm
      omega

theorem zero_iff (hk : 2 ≤ k) (hs : 1 ≤ s) {q r : Query} (hq : q.len = 0) (hr : r.len = 0) :
    residual k s q = residual k s r ↔
      pairHistory k s (q.pos false, q.pos true) = pairHistory k s (r.pos false, r.pos true) := by
  rw [split hk hs, and_iff_right (by omega), pairHistory_eq_iff]
  have localEq (l : ℕ) (hl : 1 ≤ l) (hu : l ≤ s) :
      agree (k^s) (k^(s-l)) q r ↔ ∀ c : Bool,
        (l ≤ s-1 → (k^l ∣ q.pos c ↔ k^l ∣ r.pos c)) ∧
        (l ≤ rightBound k s → (k^l ∣ q.pos c+1 ↔ k^l ∣ r.pos c+1)) := by
    have hp : k^s = k^(s-l)*k^l := by rw [← pow_add, Nat.sub_add_cancel hu]
    rw [hp, short_agree hq hr, start_visible hk hl, next_visible hk hl]
  constructor
  · intro h
    have e (c : Bool) : history k s (q.pos c) = history k s (r.pos c) := by
      rw [history_eq_iff]
      constructor
      · intro l hl hu
        have hle : l ≤ s := by omega
        exact ((localEq l hl hle).mp (h l hl hle) c).1 hu
      · intro l hl hu
        have hle : l ≤ s := by unfold rightBound at hu; split at hu <;> omega
        exact ((localEq l hl hle).mp (h l hl hle) c).2 hu
    exact ⟨e false, e true⟩
  · rintro ⟨e₀, e₁⟩ l hl hu
    apply (localEq l hl hu).mpr
    intro c
    have e : history k s (q.pos c) = history k s (r.pos c) := by
      cases c
      · exact e₀
      · exact e₁
    rw [history_eq_iff] at e
    exact ⟨e.1 l hl, e.2 l hl⟩

end MarkerExact
