/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.CyclicRainbowFacets.Defs
public import LeanPool.CyclicRainbowFacets.KSSCnt

/-! # Rotation of Gale facets and their colorings -/

@[expose] public section

namespace KSS2301

/-! # Cyclic rotation in even dimension -/

/-- Cyclic successor. -/
def sc (n x : ℕ) : ℕ := (x + 1) % n

/-- Cyclic predecessor. -/
def pc (n y : ℕ) : ℕ := (y + n - 1) % n

theorem sc_lt {n : ℕ} (hn : 0 < n) (x : ℕ) : sc n x < n := Nat.mod_lt _ hn

theorem pc_lt {n : ℕ} (hn : 0 < n) (x : ℕ) : pc n x < n := Nat.mod_lt _ hn

theorem sc_of_lt {n x : ℕ} (h : x + 1 < n) : sc n x = x + 1 := Nat.mod_eq_of_lt h

theorem sc_last (m : ℕ) : sc (m + 1) m = 0 := Nat.mod_self _

theorem sc_pc {n y : ℕ} (hy : y < n) : sc n (pc n y) = y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold pc
  have e : y + (m + 1) - 1 = y + m := by omega
  rw [e]
  rcases Nat.eq_zero_or_pos y with rfl | hpos
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
    exact sc_last m
  · obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
    have e2 : k + 1 + m = k + (m + 1) := by omega
    rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact sc_of_lt hy

theorem pc_sc {n x : ℕ} (hx : x < n) : pc n (sc n x) = x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.lt_or_ge (x + 1) (m + 1) with h | h
  · rw [sc_of_lt h]
    unfold pc
    have e : x + 1 + (m + 1) - 1 = x + (m + 1) := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hxm : x = m := by omega
    rw [hxm, sc_last]
    unfold pc
    have e : 0 + (m + 1) - 1 = m := by omega
    rw [e, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]

/-- Rotate by one step: position `x` of `rot n F` is position `x + 1 (mod n)` of `F`. -/
def rot (n : ℕ) (F : Finset ℕ) : Finset ℕ := (Finset.range n).filter (fun x => sc n x ∈ F)

theorem mem_rot {n x : ℕ} {F : Finset ℕ} : x ∈ rot n F ↔ x < n ∧ sc n x ∈ F := by
  simp [rot]

theorem cnt_rot (n : ℕ) (F : Finset ℕ) (x : ℕ) (hx : x + 1 ≤ n) :
    cnt (rot n F) x + (if 0 ∈ F then 1 else 0) = cnt F (x + 1) := by
  induction x with
  | zero => rw [cnt_succ]; simp
  | succ x ih =>
    have h1 := ih (by omega)
    have hs : cnt (rot n F) (x + 1) = cnt (rot n F) x + if x + 1 ∈ F then 1 else 0 := by
      rw [cnt_succ]
      congr 1
      apply if_congr _ rfl rfl
      rw [mem_rot, sc_of_lt (by omega)]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hs, cnt_succ F (x + 1)]
    omega

theorem gale_rot {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) (hD : Even D) :
    Gale n D (rot n F) := by
  obtain ⟨k, hk⟩ := hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx; rw [mem_rot] at hx; exact hx.1
    · have := h.2.1; simpa using this
    · intro x y hx; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ x, x < m + 1 → x ∉ rot (m + 1) F →
      ∃ z, z < m + 1 ∧ z ∉ F ∧
        (cnt (rot (m + 1) F) x + (if 0 ∈ F then 1 else 0)) % 2 = cnt F z % 2 := by
    intro x hx hxF
    rw [mem_rot] at hxF
    rcases Nat.lt_or_ge (x + 1) (m + 1) with hlt | hge
    · have hxF' : x + 1 ∉ F := by
        intro hm; apply hxF; rw [sc_of_lt hlt]; exact ⟨hx, hm⟩
      exact ⟨x + 1, hlt, hxF', by rw [cnt_rot _ _ _ (by omega)]⟩
    · have hxm : x = m := by omega
      have h0 : 0 ∉ F := by
        intro hm; apply hxF; rw [hxm, sc_last]; exact ⟨by omega, hm⟩
      refine ⟨0, by omega, h0, ?_⟩
      rw [cnt_rot _ _ _ (by omega), hxm, h.2.1, hk]
      simp
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; rw [mem_rot] at hx; exact hx.1
  · have h1 := cnt_rot (m + 1) F m (by omega)
    have hs : cnt (rot (m + 1) F) (m + 1) = cnt (rot (m + 1) F) m + if 0 ∈ F then 1 else 0 := by
      rw [cnt_succ]
      congr 1
      apply if_congr _ rfl rfl
      rw [mem_rot, sc_last]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hs, h1]; exact h.2.1
  · intro x y hx hy hxF hyF
    obtain ⟨z1, hz1, hz1F, e1⟩ := key x hx hxF
    obtain ⟨z2, hz2, hz2F, e2⟩ := key y hy hyF
    have := h.par hz1 hz2 hz1F hz2F
    omega

theorem rot_inj {n : ℕ} {F G : Finset ℕ} (hF : ∀ x ∈ F, x < n) (hG : ∀ x ∈ G, x < n)
    (h : rot n F = rot n G) : F = G := by
  have key : ∀ (A B : Finset ℕ), (∀ x ∈ A, x < n) → rot n A = rot n B → ∀ y, y ∈ A → y ∈ B := by
    intro A B hA hAB y hy
    have hyn := hA y hy
    have hn : 0 < n := by omega
    have : pc n y ∈ rot n A := by
      rw [mem_rot, sc_pc hyn]; exact ⟨pc_lt hn y, hy⟩
    rw [hAB, mem_rot, sc_pc hyn] at this
    exact this.2
  ext y
  exact ⟨key F G hF h y, key G F hG h.symm y⟩

/-- Rotation by `r` steps. -/
def rotk (n r : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun x => (x + r) % n ∈ F)

theorem mem_rotk {n r x : ℕ} {F : Finset ℕ} : x ∈ rotk n r F ↔ x < n ∧ (x + r) % n ∈ F := by
  simp [rotk]

theorem rotk_lt {n r : ℕ} {F : Finset ℕ} : ∀ x ∈ rotk n r F, x < n :=
  fun _ hx => (mem_rotk.mp hx).1

theorem rotk_zero {n : ℕ} {F : Finset ℕ} (hF : ∀ x ∈ F, x < n) : rotk n 0 F = F := by
  ext x
  rw [mem_rotk]
  constructor
  · rintro ⟨hx, h⟩
    rwa [Nat.add_zero, Nat.mod_eq_of_lt hx] at h
  · intro h
    have hx := hF x h
    exact ⟨hx, by rwa [Nat.add_zero, Nat.mod_eq_of_lt hx]⟩

theorem rotk_succ (n r : ℕ) (F : Finset ℕ) : rotk n (r + 1) F = rot n (rotk n r F) := by
  ext x
  rw [mem_rotk, mem_rot, mem_rotk]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, sc_lt (by omega) x, ?_⟩
    unfold sc
    rw [Nat.mod_add_mod]
    have e : x + 1 + r = x + (r + 1) := by omega
    rw [e]; exact h
  · rintro ⟨hx, _, h⟩
    refine ⟨hx, ?_⟩
    unfold sc at h
    rw [Nat.mod_add_mod] at h
    have e : x + 1 + r = x + (r + 1) := by omega
    rw [e] at h; exact h

theorem rotk_add {n r k x : ℕ} {F : Finset ℕ} (hx : x < n) :
    x ∈ rotk n (r + k) F ↔ (x + k) % n ∈ rotk n r F := by
  rw [mem_rotk, mem_rotk, Nat.mod_add_mod]
  have e : x + k + r = x + (r + k) := by omega
  rw [e]
  constructor
  · exact fun h => ⟨Nat.mod_lt _ (by omega), h.2⟩
  · exact fun h => ⟨hx, h.2⟩

theorem gale_rotk {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) (hD : Even D) (r : ℕ) :
    Gale n D (rotk n r F) := by
  induction r with
  | zero => rw [rotk_zero h.1]; exact h
  | succ r ih => rw [rotk_succ]; exact gale_rot ih hD

/-- All cyclic transition edges between `τ` and `σ` are monochromatic. -/
def CycMono (n : ℕ) (τ σ : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ x, x < n → ((x ∈ τ ∧ sc n x ∈ σ) ∨ (x ∈ σ ∧ sc n x ∈ τ)) → c x = c (sc n x)

/-- The conclusion of Lemma D. -/
def DGoal (n D : ℕ) (τ σ : Finset ℕ) : Prop := ∃ c, Valid n D τ σ c ∧ CycMono n τ σ c

theorem DGoal.symm {n D : ℕ} {τ σ : Finset ℕ} (h : DGoal n D τ σ) : DGoal n D σ τ := by
  obtain ⟨c, hv, hm⟩ := h
  exact ⟨c, hv.symm, fun x hx hc => hm x hx hc.symm⟩

theorem dgoal_rot {n D : ℕ} {τ σ : Finset ℕ} (hD : Even D) (hτ : ∀ x ∈ τ, x < n)
    (hσ : ∀ x ∈ σ, x < n) (h : DGoal n D (rot n τ) (rot n σ)) : DGoal n D τ σ := by
  obtain ⟨c, ⟨hlt, hRτ, hRσ, huniq⟩, hmono⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨c, ⟨fun x hx => by omega, ?_, ?_, ?_⟩, fun x hx => by omega⟩
    · intro x hx; have := hτ x hx; omega
    · intro x hx; have := hσ x hx; omega
    · intro F hF _
      left
      ext x
      constructor
      · intro hx; have := hF.lt hx; omega
      · intro hx; have := hτ x hx; omega
  have hRb : ∀ G : Finset ℕ, (∀ x ∈ G, x < n) → Rb c (rot n G) → Rb (fun y => c (pc n y)) G := by
    intro G hG hR x hx y hy hxy
    have hxn := hG x hx
    have hyn := hG y hy
    have h1 : pc n x ∈ rot n G := by rw [mem_rot, sc_pc hxn]; exact ⟨pc_lt hn x, hx⟩
    have h2 : pc n y ∈ rot n G := by rw [mem_rot, sc_pc hyn]; exact ⟨pc_lt hn y, hy⟩
    have := hR _ h1 _ h2 hxy
    rw [← sc_pc hxn, ← sc_pc hyn, this]
  refine ⟨fun y => c (pc n y), ⟨fun y _ => hlt _ (pc_lt hn y), hRb τ hτ hRτ, hRb σ hσ hRσ, ?_⟩, ?_⟩
  · intro F hF hR
    have hG := gale_rot hF hD
    have hR' : Rb c (rot n F) := by
      intro a ha b hb hab
      rw [mem_rot] at ha hb
      have := hR _ ha.2 _ hb.2 (by
        change c (pc n (sc n a)) = c (pc n (sc n b))
        rw [pc_sc ha.1, pc_sc hb.1]; exact hab)
      rw [← pc_sc ha.1, ← pc_sc hb.1, this]
    rcases huniq _ hG hR' with h | h
    · left; exact rot_inj hF.1 hτ h
    · right; exact rot_inj hF.1 hσ h
  · intro y hy hc
    change c (pc n y) = c (pc n (sc n y))
    rw [pc_sc hy]
    have hpy := pc_lt hn y
    have e := sc_pc hy
    have := hmono (pc n y) hpy (by
      rw [mem_rot, mem_rot, mem_rot, mem_rot, e]
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨⟨hpy, h1⟩, ⟨hy, h2⟩⟩
      · exact Or.inr ⟨⟨hpy, h1⟩, ⟨hy, h2⟩⟩)
    rw [e] at this
    exact this

theorem dgoal_rotk {n D : ℕ} (hD : Even D) (r : ℕ) : ∀ {τ σ : Finset ℕ}, (∀ x ∈ τ, x < n) →
    (∀ x ∈ σ, x < n) → DGoal n D (rotk n r τ) (rotk n r σ) → DGoal n D τ σ := by
  induction r with
  | zero =>
    intro τ σ hτ hσ h
    rwa [rotk_zero hτ, rotk_zero hσ] at h
  | succ r ih =>
    intro τ σ hτ hσ h
    rw [rotk_succ, rotk_succ] at h
    exact ih hτ hσ (dgoal_rot hD rotk_lt rotk_lt h)

end KSS2301

end
