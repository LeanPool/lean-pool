/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.CyclicRainbowFacets.Defs
public import LeanPool.CyclicRainbowFacets.KSSCnt
public import LeanPool.CyclicRainbowFacets.KSSSurg
public import LeanPool.CyclicRainbowFacets.KSSRot
public import LeanPool.CyclicRainbowFacets.KSSLemD

/-! # The coloring construction for arbitrary pairs of Gale facets -/

@[expose] public section

namespace KSS2301

/-! # Uncontraction of shared vertices and the main combinatorial theorem -/

/-- All linear transition edges between a `τ`-only and a `σ`-only vertex are monochromatic. -/
def LinMono (n : ℕ) (τ σ : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ x, x + 1 < n →
    ((x ∈ τ ∧ x ∉ σ ∧ x + 1 ∈ σ ∧ x + 1 ∉ τ) ∨ (x ∈ σ ∧ x ∉ τ ∧ x + 1 ∈ τ ∧ x + 1 ∉ σ)) →
    c x = c (x + 1)

/-- A valid coloring with equal colors across every linear transition between the two facets. -/
def SGoal (n D : ℕ) (τ σ : Finset ℕ) : Prop := ∃ c, Valid n D τ σ c ∧ LinMono n τ σ c

theorem SGoal.symm {n D : ℕ} {τ σ : Finset ℕ} (h : SGoal n D τ σ) : SGoal n D σ τ := by
  obtain ⟨c, hv, hm⟩ := h
  exact ⟨c, hv.symm, fun x hx hc => hm x hx hc.symm⟩

theorem insert_inj' {a : ℕ} {F G : Finset ℕ} (hF : a ∉ F) (hG : a ∉ G)
    (h : insert a F = insert a G) : F = G := by
  ext x
  have := Finset.ext_iff.mp h x
  rw [Finset.mem_insert, Finset.mem_insert] at this
  constructor
  · intro hx
    rcases this.mp (Or.inr hx) with e | e
    · exact absurd (e ▸ hx) hF
    · exact e
  · intro hx
    rcases this.mpr (Or.inr hx) with e | e
    · exact absurd (e ▸ hx) hG
    · exact e

theorem gale_insert_n {n D : ℕ} {G : Finset ℕ} (hG1 : ∀ x ∈ G, x < n) (hG2 : cnt G n = D)
    (hodd : D % 2 = 1) (hp : ∀ z, z < n → z ∉ G → cnt G z % 2 = 0) :
    Gale (n + 2) (D + 1) (insert n G) := by
  have hc : ∀ x, x ≤ n → cnt (insert n G) x = cnt G x := by
    intro x hx
    apply cnt_congr
    intro z hz
    rw [Finset.mem_insert]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact fun h => Or.inr h
  have hn1 : n + 1 ∉ insert n G := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · omega
    · have := hG1 _ h; omega
  have e1 : cnt (insert n G) (n + 1) = D + 1 := by
    rw [cnt_succ_mem (Finset.mem_insert_self n G), hc n le_rfl, hG2]
  refine ⟨?_, (cnt_succ_not hn1).trans e1, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with h | h
    · omega
    · have := hG1 _ h; omega
  · have key : ∀ x, x < n + 2 → x ∉ insert n G → cnt (insert n G) x % 2 = 0 := by
      intro x hx hxm
      rw [Finset.mem_insert] at hxm
      rcases Nat.lt_or_ge x n with h | h
      · rw [hc x h.le]
        exact hp x h (fun hm => hxm (Or.inr hm))
      · have : x = n + 1 := by
          have : x ≠ n := fun e => hxm (Or.inl e)
          omega
        rw [this, e1]; omega
    intro x y hx hy hxm hym
    rw [key x hx hxm, key y hy hym]

theorem gale_insert_n1 {n D : ℕ} {G : Finset ℕ} (hG1 : ∀ x ∈ G, x < n) (hG2 : cnt G n = D)
    (hodd : D % 2 = 1) (hp : ∀ z, z < n → z ∉ G → cnt G z % 2 = 1) :
    Gale (n + 2) (D + 1) (insert (n + 1) G) := by
  have hc : ∀ x, x ≤ n + 1 → cnt (insert (n + 1) G) x = cnt G x := by
    intro x hx
    apply cnt_congr
    intro z hz
    rw [Finset.mem_insert]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact fun h => Or.inr h
  have hnG : n ∉ G := fun h => by have := hG1 _ h; omega
  have e1 : cnt (insert (n + 1) G) (n + 1) = D := by
    rw [hc (n + 1) le_rfl, cnt_succ_not hnG, hG2]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with h | h
    · omega
    · have := hG1 _ h; omega
  · have := cnt_succ_mem (Finset.mem_insert_self (n + 1) G)
    rw [e1] at this
    exact this
  · have key : ∀ x, x < n + 2 → x ∉ insert (n + 1) G → cnt (insert (n + 1) G) x % 2 = 1 := by
      intro x hx hxm
      rw [Finset.mem_insert] at hxm
      have hxn : x ≠ n + 1 := fun e => hxm (Or.inl e)
      rcases Nat.lt_or_ge x n with h | h
      · rw [hc x (by omega)]
        exact hp x h (fun hm => hxm (Or.inr hm))
      · have : x = n := by omega
        rw [this, hc n (by omega), hG2]; exact hodd
    intro x y hx hy hxm hym
    rw [key x hx hxm, key y hy hym]

/-- Base of the uncontraction induction, odd dimension: append one `σ`- and one `τ`-vertex and
apply Lemma D. -/
theorem thmS_odd {n D : ℕ} {τ σ : Finset ℕ} (hD : Odd D) (hn : n = 2 * D)
    (hτ : Gale n D τ) (hσ : Gale n D σ) (hcov : ∀ x, x < n → x ∈ τ ∨ x ∈ σ)
    (hdis : ∀ x, x ∈ τ → x ∉ σ) (hlast : n - 1 ∈ σ) : SGoal n D τ σ := by
  obtain ⟨k, hk⟩ := hD
  have hodd : D % 2 = 1 := by omega
  have hn2 : 2 ≤ n := by omega
  have hlτ : n - 1 ∉ τ := fun h => hdis _ h hlast
  have eτ : cnt τ (n - 1) = D := by
    have := cnt_pred (by omega : 0 < n) τ
    rw [ifn hlτ, hτ.2.1] at this; omega
  have h0σ : 0 ∉ σ := by
    intro h0
    have h0τ : 0 ∉ τ := fun h => hdis _ h h0
    have := hτ.par (x := 0) (y := n - 1) (by omega) (by omega) h0τ hlτ
    rw [cnt_zero, eτ] at this; omega
  have hnτ : n ∉ τ := fun h => by have := hτ.lt h; omega
  have hnσ : n ∉ σ := fun h => by have := hσ.lt h; omega
  have hn1τ : n + 1 ∉ τ := fun h => by have := hτ.lt h; omega
  have hn1σ : n + 1 ∉ σ := fun h => by have := hσ.lt h; omega
  have gσ : Gale (n + 2) (D + 1) (insert n σ) := by
    apply gale_insert_n hσ.1 hσ.2.1 hodd
    intro z hz hzσ
    have := hσ.par hz (by omega : 0 < n) hzσ h0σ
    rw [cnt_zero] at this; omega
  have gτ : Gale (n + 2) (D + 1) (insert (n + 1) τ) := by
    apply gale_insert_n1 hτ.1 hτ.2.1 hodd
    intro z hz hzτ
    have := hτ.par hz (by omega : n - 1 < n) hzτ hlτ
    rw [eτ] at this; omega
  have hdis' : ∀ x, x ∈ insert (n + 1) τ → x ∉ insert n σ := by
    intro x hx hx'
    rw [Finset.mem_insert] at hx hx'
    rcases hx with h | h
    · rcases hx' with h' | h'
      · omega
      · rw [h] at h'; exact hn1σ h'
    · rcases hx' with h' | h'
      · rw [h'] at h; exact hnτ h
      · exact hdis x h h'
  have e : n + 2 = 2 * (D + 1) := by omega
  rw [e] at gσ gτ
  obtain ⟨cp, ⟨hlt, hRτp, hRσp, huniq⟩, hmono⟩ := lemD (D := D + 1) ⟨k + 1, by omega⟩ (by omega)
    gτ gσ hdis'
  have hκ : cp n = cp (n + 1) := by
    have es : sc (2 * (D + 1)) n = n + 1 := sc_of_lt (by omega)
    have := hmono n (by omega) (Or.inr ⟨Finset.mem_insert_self n σ, by
      rw [es]; exact Finset.mem_insert_self (n + 1) τ⟩)
    rwa [es] at this
  have hne : ∀ x, x < n → cp x ≠ cp n := by
    intro x hx e
    rcases hcov x hx with h | h
    · have := hRτp x (Finset.mem_insert_of_mem h) (n + 1) (Finset.mem_insert_self _ _)
        (e.trans hκ)
      omega
    · have := hRσp x (Finset.mem_insert_of_mem h) n (Finset.mem_insert_self _ _) e
      omega
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ x, c x = if cp x = D then cp n else cp x :=
    ⟨_, fun _ => rfl⟩
  have hcl : ∀ x, x < n → c x < D := by
    intro x hx
    have h1 := hlt x (by omega)
    have h2 := hlt n (by omega)
    have h3 := hne x hx
    rw [hc]
    by_cases h : cp x = D
    · rw [ifp h]; omega
    · rw [ifn h]; omega
  have hci : ∀ x y, x < n → y < n → c x = c y → cp x = cp y := by
    intro x y hx hy hxy
    rw [hc, hc] at hxy
    have := hne x hx
    have := hne y hy
    by_cases h1 : cp x = D <;> by_cases h2 : cp y = D
    · omega
    · rw [ifp h1, ifn h2] at hxy; omega
    · rw [ifn h1, ifp h2] at hxy; omega
    · rw [ifn h1, ifn h2] at hxy; exact hxy
  have hcc : ∀ x y, cp x = cp y → c x = c y := by
    intro x y h; rw [hc, hc, h]
  refine ⟨c, ⟨hcl, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact hRτp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      (hci x y (hτ.lt hx) (hτ.lt hy) hxy)
  · intro x hx y hy hxy
    exact hRσp x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      (hci x y (hσ.lt hx) (hσ.lt hy) hxy)
  · intro F hF hR
    have hRp : Rb cp F := fun x hx y hy hxy => hR x hx y hy (hcc x y hxy)
    have hnF : n ∉ F := fun h => by have := hF.lt h; omega
    have hn1F : n + 1 ∉ F := fun h => by have := hF.lt h; omega
    have hR1 : Rb cp (insert n F) := by
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · exfalso; rw [hx] at hxy; exact hne y (hF.lt hy) hxy.symm
      · exfalso; rw [hy] at hxy; exact hne x (hF.lt hx) hxy
      · exact hRp x hx y hy hxy
    have hR2 : Rb cp (insert (n + 1) F) := by
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · exfalso; rw [hx] at hxy; exact hne y (hF.lt hy) (hκ.trans hxy).symm
      · exfalso; rw [hy] at hxy; exact hne x (hF.lt hx) (hxy.trans hκ.symm)
      · exact hRp x hx y hy hxy
    have use1 : Gale (n + 2) (D + 1) (insert n F) → F = τ ∨ F = σ := by
      intro hG
      rw [e] at hG
      rcases huniq _ hG hR1 with h | h
      · exfalso
        have : n ∈ insert (n + 1) τ := by rw [← h]; exact Finset.mem_insert_self _ _
        rw [Finset.mem_insert] at this
        rcases this with h' | h'
        · omega
        · exact hnτ h'
      · right; exact insert_inj' hnF hnσ h
    have use2 : Gale (n + 2) (D + 1) (insert (n + 1) F) → F = τ ∨ F = σ := by
      intro hG
      rw [e] at hG
      rcases huniq _ hG hR2 with h | h
      · left; exact insert_inj' hn1F hn1τ h
      · exfalso
        have : n + 1 ∈ insert n σ := by rw [← h]; exact Finset.mem_insert_self _ _
        rw [Finset.mem_insert] at this
        rcases this with h' | h'
        · omega
        · exact hn1σ h'
    by_cases hall : ∃ z0, z0 < n ∧ z0 ∉ F
    · obtain ⟨z0, hz0, hz0F⟩ := hall
      rcases Nat.mod_two_eq_zero_or_one (cnt F z0) with hp | hp
      · exact use1 (gale_insert_n hF.1 hF.2.1 hodd
          (fun z hz hzF => by rw [hF.par hz hz0 hzF hz0F]; exact hp))
      · exact use2 (gale_insert_n1 hF.1 hF.2.1 hodd
          (fun z hz hzF => by rw [hF.par hz hz0 hzF hz0F]; exact hp))
    · exact use1 (gale_insert_n hF.1 hF.2.1 hodd
        (fun z hz hzF => absurd ⟨z, hz, hzF⟩ hall))
  · intro x hx hc'
    have es : sc (2 * (D + 1)) x = x + 1 := sc_of_lt (by omega)
    have := hmono x (by omega) (by
      rw [es]
      rcases hc' with ⟨a, _, b, _⟩ | ⟨a, _, b, _⟩
      · exact Or.inl ⟨Finset.mem_insert_of_mem a, Finset.mem_insert_of_mem b⟩
      · exact Or.inr ⟨Finset.mem_insert_of_mem a, Finset.mem_insert_of_mem b⟩)
    rw [es] at this
    exact hcc _ _ this

/-- Base of the uncontraction induction: no shared vertices. -/
theorem thmS_base {n D : ℕ} {τ σ : Finset ℕ} (hn : 0 < n) (hτ : Gale n D τ) (hσ : Gale n D σ)
    (hcov : ∀ x, x < n → x ∈ τ ∨ x ∈ σ) (hdis : ∀ x, x ∈ τ → x ∉ σ) : SGoal n D τ σ := by
  have hn2 : n = 2 * D := by
    have hsub : τ ∪ σ = Finset.range n := by
      ext x
      rw [Finset.mem_union, Finset.mem_range]
      constructor
      · rintro (h | h)
        · exact hτ.lt h
        · exact hσ.lt h
      · exact hcov x
    have hcard : (τ ∪ σ).card = 2 * D := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdis), hτ.card, hσ.card]
      omega
    rw [hsub, Finset.card_range] at hcard
    exact hcard
  rcases Nat.even_or_odd D with hD | hD
  · subst hn2
    obtain ⟨c, hv, hm⟩ := lemD hD (by omega) hτ hσ hdis
    refine ⟨c, hv, ?_⟩
    intro x hx hc
    have es : sc (2 * D) x = x + 1 := sc_of_lt hx
    have := hm x (by omega) (by
      rw [es]
      rcases hc with ⟨a, _, b, _⟩ | ⟨a, _, b, _⟩
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨a, b⟩)
    rwa [es] at this
  · rcases hcov (n - 1) (by omega) with h | h
    · exact (thmS_odd hD hn2 hσ hτ (fun x hx => (hcov x hx).symm)
        (fun x hx hx' => hdis x hx' hx) h).symm
    · exact thmS_odd hD hn2 hτ hσ hcov hdis h

/-- The class handled by uncontraction: `τ ∪ σ` is everything, shared vertices are interior and
pairwise non-adjacent. -/
structure SC (n D : ℕ) (τ σ : Finset ℕ) : Prop where
  τG : Gale n D τ
  σG : Gale n D σ
  cov : ∀ x, x < n → x ∈ τ ∨ x ∈ σ
  h0 : ¬ (0 ∈ τ ∧ 0 ∈ σ)
  hl : ¬ (n - 1 ∈ τ ∧ n - 1 ∈ σ)
  adj : ∀ v, v ∈ τ → v ∈ σ → ¬ (v + 1 ∈ τ ∧ v + 1 ∈ σ)

theorem SC.symm {n D : ℕ} {τ σ : Finset ℕ} (h : SC n D τ σ) : SC n D σ τ :=
  ⟨h.σG, h.τG, fun x hx => (h.cov x hx).symm, fun a => h.h0 a.symm, fun a => h.hl a.symm,
    fun v a b c => h.adj v b a c.symm⟩

theorem mem_ins_of_lt {g y : ℕ} {F : Finset ℕ} (h : y < g) : y ∈ ins g F ↔ y ∈ F := by
  have := up_mem_ins (g := g) (x := y) (F := F)
  rwa [up_of_lt h] at this

theorem succ_mem_ins_of_ge {g y : ℕ} {F : Finset ℕ} (h : g ≤ y) : y + 1 ∈ ins g F ↔ y ∈ F := by
  have := up_mem_ins (g := g) (x := y) (F := F)
  rwa [up_of_ge h] at this

theorem thmS_stepA {s n D v : ℕ} {τ σ : Finset ℕ}
    (IH : ∀ τ' σ' : Finset ℕ, (τ' ∩ σ').card = s → SC (n + 1) D τ' σ' → SGoal (n + 1) D τ' σ')
    (hcard : (τ ∩ σ).card = s + 1) (h : SC n D τ σ) (hvτ : v ∈ τ) (hvσ : v ∈ σ)
    (hv1 : 1 ≤ v) (hvn : v + 1 < n) (hA1 : v - 1 ∉ σ) (hA2 : v + 1 ∉ τ) : SGoal n D τ σ := by
  obtain ⟨hτ, hσ, hcov, h0, hl, hadj⟩ := h
  have mτ1 : ∀ w, w < v + 1 → (w ∈ ins (v + 1) τ ↔ w ∈ τ) := fun w hw => mem_ins_of_lt hw
  have mτ2 : ∀ w, v + 1 ≤ w → (w + 1 ∈ ins (v + 1) τ ↔ w ∈ τ) :=
    fun w hw => succ_mem_ins_of_ge hw
  have mσ1 : ∀ w, w < v → (w ∈ ins v σ ↔ w ∈ σ) := fun w hw => mem_ins_of_lt hw
  have mσ2 : ∀ w, v ≤ w → (w + 1 ∈ ins v σ ↔ w ∈ σ) := fun w hw => succ_mem_ins_of_ge hw
  have nτ : v + 1 ∉ ins (v + 1) τ := not_mem_ins _ _
  have nσ : v ∉ ins v σ := not_mem_ins _ _
  have gτ : Gale (n + 1) D (ins (v + 1) τ) :=
    gale_ins hτ.1 hτ.2.1 (by omega) (fun z hz hzτ => hτ.par hz hvn hzτ hA2)
  have gσ : Gale (n + 1) D (ins v σ) :=
    gale_ins hσ.1 hσ.2.1 (by omega) (fun z hz hzσ => by
      have e := cnt_pred (by omega : 0 < v) σ
      rw [ifn hA1] at e
      have p := hσ.par hz (by omega : v - 1 < n) hzσ hA1
      omega)
  have sc' : SC (n + 1) D (ins (v + 1) τ) (ins v σ) := by
    refine ⟨gτ, gσ, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Nat.lt_trichotomy x v with hlt | heq | hgt
      · rcases hcov x (by omega) with h | h
        · exact Or.inl ((mτ1 x (by omega)).mpr h)
        · exact Or.inr ((mσ1 x hlt).mpr h)
      · rw [heq]; exact Or.inl ((mτ1 v (by omega)).mpr hvτ)
      · obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (show v ≤ y by omega) with heq | hlt
        · rw [← heq]; exact Or.inr ((mσ2 v le_rfl).mpr hvσ)
        · rcases hcov y (by omega) with h | h
          · exact Or.inl ((mτ2 y (by omega)).mpr h)
          · exact Or.inr ((mσ2 y (by omega)).mpr h)
    · rintro ⟨a, b⟩
      exact h0 ⟨(mτ1 0 (by omega)).mp a, (mσ1 0 (by omega)).mp b⟩
    · rintro ⟨a, b⟩
      have e : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [e] at a b
      exact hl ⟨(mτ2 (n - 1) (by omega)).mp a, (mσ2 (n - 1) (by omega)).mp b⟩
    · rintro w a b ⟨a', b'⟩
      rcases Nat.lt_trichotomy w v with hlt | heq | hgt
      · have a0 := (mτ1 w (by omega)).mp a
        have b0 := (mσ1 w hlt).mp b
        rcases Nat.lt_or_ge (w + 1) v with h1 | h1
        · exact hadj w a0 b0 ⟨(mτ1 _ (by omega)).mp a', (mσ1 _ h1).mp b'⟩
        · have : w + 1 = v := by omega
          rw [this] at b'; exact nσ b'
      · rw [heq] at b; exact nσ b
      · obtain ⟨y, rfl⟩ : ∃ y, w = y + 1 := ⟨w - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (show v ≤ y by omega) with heq | hlt
        · rw [← heq] at a; exact nτ a
        · have a0 := (mτ2 y (by omega)).mp a
          have b0 := (mσ2 y (by omega)).mp b
          exact hadj y a0 b0 ⟨(mτ2 (y + 1) (by omega)).mp a', (mσ2 (y + 1) (by omega)).mp b'⟩
  have hcard' : (ins (v + 1) τ ∩ ins v σ).card = s := by
    have : ins (v + 1) τ ∩ ins v σ = ins v ((τ ∩ σ).erase v) := by
      ext w
      rw [Finset.mem_inter, mem_ins (g := v) (F := (τ ∩ σ).erase v)]
      constructor
      · rintro ⟨a, b⟩
        rcases Nat.lt_trichotomy w v with hlt | heq | hgt
        · refine ⟨w, ?_, up_of_lt hlt⟩
          rw [Finset.mem_erase, Finset.mem_inter]
          exact ⟨by omega, (mτ1 w (by omega)).mp a, (mσ1 w hlt).mp b⟩
        · rw [heq] at b; exact absurd b nσ
        · obtain ⟨y, rfl⟩ : ∃ y, w = y + 1 := ⟨w - 1, by omega⟩
          rcases Nat.eq_or_lt_of_le (show v ≤ y by omega) with heq | hlt
          · rw [← heq] at a; exact absurd a nτ
          · refine ⟨y, ?_, up_of_ge (by omega)⟩
            rw [Finset.mem_erase, Finset.mem_inter]
            exact ⟨by omega, (mτ2 y (by omega)).mp a, (mσ2 y (by omega)).mp b⟩
      · rintro ⟨x, hx, rfl⟩
        rw [Finset.mem_erase, Finset.mem_inter] at hx
        obtain ⟨hxv, hxτ, hxσ⟩ := hx
        rcases Nat.lt_or_ge x v with hlt | hge
        · rw [up_of_lt hlt]
          exact ⟨(mτ1 x (by omega)).mpr hxτ, (mσ1 x hlt).mpr hxσ⟩
        · rw [up_of_ge hge]
          exact ⟨(mτ2 x (by omega)).mpr hxτ, (mσ2 x hge).mpr hxσ⟩
    rw [this, ins_card, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hvτ, hvσ⟩), hcard]
    rfl
  obtain ⟨c', hv', hm'⟩ := IH _ _ hcard' sc'
  have hcj : c' v = c' (v + 1) :=
    hm' v (by omega) (Or.inl ⟨(mτ1 v (by omega)).mpr hvτ, nσ, (mσ2 v le_rfl).mpr hvσ, nτ⟩)
  refine ⟨fun x => c' (up v x), valid_contract (by omega) hv' hcj hvτ hvσ, ?_⟩
  intro x hx hc
  change c' (up v x) = c' (up v (x + 1))
  have hxv : x ≠ v := by
    intro e
    rw [e] at hc
    rcases hc with ⟨_, a, _, _⟩ | ⟨_, a, _, _⟩
    · exact a hvσ
    · exact a hvτ
  have hxv' : x + 1 ≠ v := by
    intro e
    rw [e] at hc
    rcases hc with ⟨_, _, _, a⟩ | ⟨_, _, _, a⟩
    · exact a hvτ
    · exact a hvσ
  rcases Nat.lt_or_ge x v with hlt | hge
  · rw [up_of_lt hlt, up_of_lt (by omega)]
    apply hm' x (by omega)
    rcases hc with ⟨a, b, c1, d⟩ | ⟨a, b, c1, d⟩
    · exact Or.inl ⟨(mτ1 x (by omega)).mpr a, fun h => b ((mσ1 x hlt).mp h),
        (mσ1 _ (by omega)).mpr c1, fun h => d ((mτ1 _ (by omega)).mp h)⟩
    · exact Or.inr ⟨(mσ1 x hlt).mpr a, fun h => b ((mτ1 x (by omega)).mp h),
        (mτ1 _ (by omega)).mpr c1, fun h => d ((mσ1 _ (by omega)).mp h)⟩
  · rw [up_of_ge hge, up_of_ge (by omega)]
    apply hm' (x + 1) (by omega)
    rcases hc with ⟨a, b, c1, d⟩ | ⟨a, b, c1, d⟩
    · exact Or.inl ⟨(mτ2 x (by omega)).mpr a, fun h => b ((mσ2 x hge).mp h),
        (mσ2 (x + 1) (by omega)).mpr c1, fun h => d ((mτ2 (x + 1) (by omega)).mp h)⟩
    · exact Or.inr ⟨(mσ2 x hge).mpr a, fun h => b ((mτ2 x (by omega)).mp h),
        (mτ2 (x + 1) (by omega)).mpr c1, fun h => d ((mσ2 (x + 1) (by omega)).mp h)⟩

theorem thmS : ∀ s n D (τ σ : Finset ℕ), (τ ∩ σ).card = s → 0 < n → SC n D τ σ →
    SGoal n D τ σ := by
  intro s
  induction s with
  | zero =>
    intro n D τ σ hcard hn h
    have hdis : ∀ x, x ∈ τ → x ∉ σ := by
      intro x hx hx'
      have : x ∈ τ ∩ σ := Finset.mem_inter.mpr ⟨hx, hx'⟩
      rw [Finset.card_eq_zero.mp hcard] at this
      exact absurd this (Finset.notMem_empty x)
    exact thmS_base hn h.τG h.σG h.cov hdis
  | succ s ih =>
    intro n D τ σ hcard hn h
    obtain ⟨v, hv⟩ : (τ ∩ σ).Nonempty := by rw [← Finset.card_pos, hcard]; omega
    rw [Finset.mem_inter] at hv
    obtain ⟨hvτ, hvσ⟩ := hv
    have hvn := h.τG.lt hvτ
    have hv0 : v ≠ 0 := by
      intro e; rw [e] at hvτ hvσ; exact h.h0 ⟨hvτ, hvσ⟩
    have hvl : v ≠ n - 1 := by
      intro e; rw [e] at hvτ hvσ; exact h.hl ⟨hvτ, hvσ⟩
    have hv1 : 1 ≤ v := by omega
    have hvn' : v + 1 < n := by omega
    have hpre : ¬ (v - 1 ∈ τ ∧ v - 1 ∈ σ) := by
      rintro ⟨a, b⟩
      have := h.adj (v - 1) a b
      rw [show v - 1 + 1 = v by omega] at this
      exact this ⟨hvτ, hvσ⟩
    have hsuc := h.adj v hvτ hvσ
    have IH : ∀ τ' σ' : Finset ℕ, (τ' ∩ σ').card = s → SC (n + 1) D τ' σ' →
        SGoal (n + 1) D τ' σ' := fun τ' σ' hc hs => ih (n + 1) D τ' σ' hc (by omega) hs
    by_cases hA : v - 1 ∈ τ
    · have hA1 : v - 1 ∉ σ := fun b => hpre ⟨hA, b⟩
      have hB : v + 1 ∈ σ := by
        by_contra hb
        have := h.σG.nosing (x := v - 1) (by omega) hA1
          (by rwa [show v - 1 + 2 = v + 1 by omega])
        rw [show v - 1 + 1 = v by omega] at this
        exact this hvσ
      have hA2 : v + 1 ∉ τ := fun a => hsuc ⟨a, hB⟩
      exact thmS_stepA IH hcard h hvτ hvσ hv1 hvn' hA1 hA2
    · have hB : v + 1 ∈ τ := by
        by_contra hb
        have := h.τG.nosing (x := v - 1) (by omega) hA
          (by rwa [show v - 1 + 2 = v + 1 by omega])
        rw [show v - 1 + 1 = v by omega] at this
        exact this hvτ
      have hA2 : v + 1 ∉ σ := fun b => hsuc ⟨hB, b⟩
      exact (thmS_stepA IH (by rw [Finset.inter_comm]; exact hcard) h.symm hvσ hvτ hv1 hvn'
        hA hA2).symm

theorem exists_diff {n D : ℕ} {τ σ : Finset ℕ} (hτ : Gale n D τ) (hσ : Gale n D σ)
    (hne : τ ≠ σ) : ∃ a, a ∈ τ ∧ a ∉ σ := by
  by_contra hcon
  push Not at hcon
  exact hne (Finset.eq_of_subset_of_card_le hcon (by rw [hτ.card, hσ.card]))

/-- **Main combinatorial theorem.** Any two distinct Gale facets of `C(n, D)` are the only two
rainbow Gale facets of a suitable `D`-colouring. -/
theorem main_comb : ∀ n D (τ σ : Finset ℕ), Gale n D τ → Gale n D σ → τ ≠ σ →
    ∃ c, Valid n D τ σ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D τ σ hτ hσ hne
    obtain ⟨a, haτ, haσ⟩ := exists_diff hτ hσ hne
    have han := hτ.lt haτ
    by_cases hU : ∃ g, g < n ∧ g ∉ τ ∧ g ∉ σ
    · obtain ⟨g, hgn, hgτ, hgσ⟩ := hU
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hag : a ≠ g := fun e => hgτ (e ▸ haτ)
      have hne' : del g τ ≠ del g σ := fun e => hne (del_inj hgτ hgσ e)
      obtain ⟨c', hc'⟩ := ih m (by omega) D _ _ (gale_del hτ hgτ (by omega))
        (gale_del hσ hgσ (by omega)) hne'
      obtain ⟨u, hu, hun⟩ : ∃ u, (u + 1 = g ∨ u = g + 1) ∧ u ≤ m := by
        rcases Nat.eq_zero_or_pos g with h0 | hpos
        · exact ⟨1, Or.inr (by omega), by omega⟩
        · exact ⟨g - 1, Or.inl (by omega), by omega⟩
      exact valid_unused hτ hσ hne hgτ hgσ (by omega) hu hun hc'
    · push Not at hU
      have hcov : ∀ x, x < n → x ∈ τ ∨ x ∈ σ := by
        intro x hx
        by_cases h : x ∈ τ
        · exact Or.inl h
        · exact Or.inr (hU x hx h)
      have hDpos : 0 < D := by
        rw [← hτ.card]; exact Finset.card_pos.mpr ⟨a, haτ⟩
      by_cases hL : n - 1 ∈ τ ∧ n - 1 ∈ σ
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hL
        have hne' : del m τ ≠ del m σ := fun e => hne (del_inj_mem hL.1 hL.2 e)
        obtain ⟨c', hc'⟩ := ih m (by omega) D' _ _ (gale_del_mem hτ hL.1 (Or.inr rfl))
          (gale_del_mem hσ hL.2 (Or.inr rfl)) hne'
        exact valid_peel hτ hσ hL.1 hL.2 (Or.inr rfl) hc'
      · by_cases h0 : 0 ∈ τ ∧ 0 ∈ σ
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
          have hne' : del 0 τ ≠ del 0 σ := fun e => hne (del_inj_mem h0.1 h0.2 e)
          obtain ⟨c', hc'⟩ := ih m (by omega) D' _ _ (gale_del_mem hτ h0.1 (Or.inl rfl))
            (gale_del_mem hσ h0.2 (Or.inl rfl)) hne'
          exact valid_peel hτ hσ h0.1 h0.2 (Or.inl rfl) hc'
        · by_cases hA : ∃ v, v ∈ τ ∧ v ∈ σ ∧ v + 1 ∈ τ ∧ v + 1 ∈ σ
          · obtain ⟨v, h1, h2, h3, h4⟩ := hA
            have hvn := hτ.lt h3
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            have hD2 : 2 ≤ D := by
              have e := cnt_add2 τ v
              rw [ifp h1, ifp h3] at e
              have := cnt_mono τ (show v + 2 ≤ m + 2 by omega)
              rw [hτ.2.1] at this; omega
            obtain ⟨D', rfl⟩ : ∃ D', D = D' + 2 := ⟨D - 2, by omega⟩
            have hm : ∀ G : Finset ℕ, v + 1 ∈ G → v ∈ del v G := by
              intro G h; rw [mem_del, up_of_ge le_rfl]; exact h
            have hne' : del v (del v τ) ≠ del v (del v σ) :=
              fun e => hne (del_inj_mem h1 h2 (del_inj_mem (hm τ h3) (hm σ h4) e))
            obtain ⟨c', hc'⟩ := ih m (by omega) D' _ _ (gale_del_two hτ h1 h3)
              (gale_del_two hσ h2 h4) hne'
            exact valid_peel2 hτ hσ h1 h3 h2 h4 hc'
          · push Not at hA
            have hsc : SC n D τ σ :=
              ⟨hτ, hσ, hcov, h0, hL, fun v a b ⟨a', b'⟩ => hA v a b a' b'⟩
            obtain ⟨c, hc, _⟩ := thmS _ n D τ σ rfl (by omega) hsc
            exact ⟨c, hc⟩

end KSS2301

end
