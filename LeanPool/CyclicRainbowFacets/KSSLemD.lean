/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.CyclicRainbowFacets.Defs
public import LeanPool.CyclicRainbowFacets.KSSCnt
public import LeanPool.CyclicRainbowFacets.KSSRot
public import Mathlib.Data.Finset.Max

/-! # The coloring construction for complementary even-dimensional Gale facets -/

@[expose] public section

namespace KSS2301

/-! # Lemma D: complementary pairs of Gale facets in even dimension -/

theorem cnt_add2 (F : Finset ℕ) (m : ℕ) :
    cnt F (m + 2) = cnt F m + (if m ∈ F then 1 else 0) + (if m + 1 ∈ F then 1 else 0) := rfl

theorem cnt_add3 (F : Finset ℕ) (m : ℕ) :
    cnt F (m + 3) = cnt F m + (if m ∈ F then 1 else 0) + (if m + 1 ∈ F then 1 else 0)
      + (if m + 2 ∈ F then 1 else 0) := rfl

theorem cnt_add4 (F : Finset ℕ) (m : ℕ) :
    cnt F (m + 4) = cnt F m + (if m ∈ F then 1 else 0) + (if m + 1 ∈ F then 1 else 0)
      + (if m + 2 ∈ F then 1 else 0) + (if m + 3 ∈ F then 1 else 0) := rfl

theorem cnt_pred {N : ℕ} (hN : 0 < N) (F : Finset ℕ) :
    cnt F N = cnt F (N - 1) + if N - 1 ∈ F then 1 else 0 := by
  have := cnt_succ F (N - 1)
  rwa [show N - 1 + 1 = N by omega] at this

theorem cnt_full {F : Finset ℕ} {N : ℕ} (h : ∀ z, z < N → z ∈ F) : cnt F N = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [cnt_succ_mem (h N (by omega)), ih (fun z hz => h z (by omega))]

theorem sc_pred {N : ℕ} (hN : 0 < N) : sc N (N - 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  exact sc_last m

/-- A complementary pair of Gale facets. -/
structure CP (n D : ℕ) (τ σ : Finset ℕ) : Prop where
  τG : Gale n D τ
  σG : Gale n D σ
  dis : ∀ x, x ∈ τ → x ∉ σ
  cov : ∀ x, x < n → x ∈ τ ∨ x ∈ σ

theorem CP.symm {n D : ℕ} {τ σ : Finset ℕ} (h : CP n D τ σ) : CP n D σ τ :=
  ⟨h.σG, h.τG, fun x hx hx' => h.dis x hx' hx, fun x hx => (h.cov x hx).symm⟩

theorem CP.rotk {n D : ℕ} {τ σ : Finset ℕ} (h : CP n D τ σ) (hD : Even D) (r : ℕ) :
    CP n D (rotk n r τ) (rotk n r σ) := by
  refine ⟨gale_rotk h.τG hD r, gale_rotk h.σG hD r, ?_, ?_⟩
  · intro x h1 h2
    rw [mem_rotk] at h1 h2
    exact h.dis _ h1.2 h2.2
  · intro x hx
    rw [mem_rotk, mem_rotk]
    rcases h.cov ((x + r) % n) (Nat.mod_lt _ (by omega)) with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, h1⟩

/-- The normalised local pattern: the last four positions read `τ τ σ σ`. -/
def Pat (N : ℕ) (A B : Finset ℕ) : Prop := N ∈ A ∧ N + 1 ∈ A ∧ N + 2 ∈ B ∧ N + 3 ∈ B

theorem exists_boundary {n D : ℕ} {τ σ : Finset ℕ} (h : CP n D τ σ) (hτne : τ.Nonempty)
    (hσne : σ.Nonempty) : ∃ i, i < n ∧ i ∈ τ ∧ sc n i ∈ σ := by
  have ha := Finset.max'_mem τ hτne
  have han := h.τG.lt ha
  rcases Nat.lt_or_ge (τ.max' hτne + 1) n with hlt | hge
  · refine ⟨τ.max' hτne, han, ha, ?_⟩
    rw [sc_of_lt hlt]
    refine (h.cov _ hlt).resolve_left ?_
    intro hm
    have := Finset.le_max' τ _ hm
    omega
  · have hb := Finset.min'_mem σ hσne
    have hbn := h.σG.lt hb
    rcases Nat.eq_zero_or_pos (σ.min' hσne) with h0 | hpos
    · refine ⟨τ.max' hτne, han, ha, ?_⟩
      have e : sc n (τ.max' hτne) = 0 := by
        have : τ.max' hτne = n - 1 := by omega
        rw [this]; exact sc_pred (by omega)
      rw [e, ← h0]; exact hb
    · refine ⟨σ.min' hσne - 1, by omega, ?_, ?_⟩
      · refine (h.cov _ (by omega)).resolve_right ?_
        intro hm
        have := Finset.min'_le σ _ hm
        omega
      · rw [sc_of_lt (by omega), show σ.min' hσne - 1 + 1 = σ.min' hσne by omega]
        exact hb

theorem exists_pat {N D : ℕ} {τ σ : Finset ℕ} (hD : Even D) (h : CP (N + 4) D τ σ)
    (hτne : τ.Nonempty) (hσne : σ.Nonempty) :
    ∃ r, Pat N (rotk (N + 4) r τ) (rotk (N + 4) r σ) := by
  obtain ⟨i, hi, hiτ, hiσ⟩ := exists_boundary h hτne hσne
  refine ⟨i + 3, ?_⟩
  have h' := h.rotk hD (i + 3)
  have h1 : N + 1 ∈ rotk (N + 4) (i + 3) τ := by
    rw [mem_rotk]
    refine ⟨by omega, ?_⟩
    have e : N + 1 + (i + 3) = i + (N + 4) := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hi]; exact hiτ
  have h2 : N + 2 ∈ rotk (N + 4) (i + 3) σ := by
    rw [mem_rotk]
    refine ⟨by omega, ?_⟩
    have e : N + 2 + (i + 3) = (i + 1) + (N + 4) := by omega
    rw [e, Nat.add_mod_right]; exact hiσ
  have h0 : N ∈ rotk (N + 4) (i + 3) τ := by
    by_contra hc
    exact h'.τG.nosing (x := N) (by omega) hc (fun hm => h'.dis _ hm h2) h1
  have h3 : N + 3 ∈ rotk (N + 4) (i + 3) σ := by
    by_contra hc
    exact h'.σG.nosing (x := N + 1) (by omega) (h'.dis _ h1) hc h2
  exact ⟨h0, h1, h2, h3⟩

theorem exists_pat_ctx {N D : ℕ} {τ σ : Finset ℕ} (hN : 1 ≤ N) (hD : Even D)
    (h : CP (N + 4) D τ σ) (hτne : τ.Nonempty) (hσne : σ.Nonempty) :
    ∃ r, (Pat N (rotk (N + 4) r τ) (rotk (N + 4) r σ) ∧
          (N - 1 ∈ rotk (N + 4) r σ ∨ 0 ∈ rotk (N + 4) r σ)) ∨
        (Pat N (rotk (N + 4) r σ) (rotk (N + 4) r τ) ∧
          (N - 1 ∈ rotk (N + 4) r τ ∨ 0 ∈ rotk (N + 4) r τ)) := by
  obtain ⟨r, hp⟩ := exists_pat hD h hτne hσne
  have h' := h.rotk hD r
  by_cases hc : N - 1 ∈ rotk (N + 4) r σ ∨ 0 ∈ rotk (N + 4) r σ
  · exact ⟨r, Or.inl ⟨hp, hc⟩⟩
  · push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨p0, p1, p2, p3⟩ := hp
    have a0 : 0 ∈ rotk (N + 4) r τ := (h'.cov _ (by omega)).resolve_right hc2
    have q2 : N + 2 ∉ rotk (N + 4) r τ := fun hm => h'.dis _ hm p2
    have q3 : N + 3 ∉ rotk (N + 4) r τ := fun hm => h'.dis _ hm p3
    have a1 : 1 ∈ rotk (N + 4) r τ := by
      by_contra h1
      obtain ⟨k, hk⟩ := hD
      have e := cnt_add2 (rotk (N + 4) r τ) (N + 2)
      rw [ifn q2, ifn q3] at e
      have e' : cnt (rotk (N + 4) r τ) (N + 2 + 2) = D := h'.τG.2.1
      have e1 : cnt (rotk (N + 4) r τ) 1 = 1 := cnt_succ_mem a0
      have := h'.τG.par (x := 1) (y := N + 2) (by omega) (by omega) h1 q2
      omega
    refine ⟨r + 2, Or.inr ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl ?_⟩⟩
    · rw [rotk_add (by omega), Nat.mod_eq_of_lt (by omega)]; exact p2
    · rw [rotk_add (by omega), Nat.mod_eq_of_lt (by omega)]; exact p3
    · rw [rotk_add (by omega)]
      have e : N + 2 + 2 = N + 4 := rfl
      rw [e, Nat.mod_self]; exact a0
    · rw [rotk_add (by omega)]
      have e : N + 3 + 2 = 1 + (N + 4) := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact a1
    · rw [rotk_add (by omega)]
      have e : N - 1 + 2 = N + 1 := by omega
      rw [e, Nat.mod_eq_of_lt (by omega)]; exact p1

/-! ## Helpers for the three extension rules -/

theorem exists_col (N : ℕ) (co : ℕ → ℕ) (ρ r a0 a1 a2 a3 : ℕ) (hρ : ρ < N) :
    ∃ c : ℕ → ℕ, c ρ = r ∧ (∀ x, x < N → x ≠ ρ → c x = co x) ∧ c N = a0 ∧ c (N + 1) = a1 ∧
      c (N + 2) = a2 ∧ c (N + 3) = a3 := by
  refine ⟨fun x => if x = ρ then r else if x < N then co x else if x = N then a0
    else if x = N + 1 then a1 else if x = N + 2 then a2 else a3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [ifp rfl]
  · intro x h1 h2; dsimp only; rw [ifn h2, ifp h1]
  · dsimp only; rw [ifn (by omega), ifn (by omega), ifp rfl]
  · dsimp only; rw [ifn (by omega), ifn (by omega), ifn (by omega), ifp rfl]
  · dsimp only; rw [ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega), ifp rfl]
  · dsimp only
    rw [ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega), ifn (by omega)]

theorem rb_old {N ρ : ℕ} {c co : ℕ → ℕ} {F : Finset ℕ} (hR : Rb c F)
    (hc : ∀ x, x < N → x ≠ ρ → c x = co x)
    (hρ : ρ ∈ F → ∃ w ∈ F, N ≤ w ∧ c w = co ρ) : Rb co (F.filter (· < N)) := by
  intro x hx y hy hxy
  rw [Finset.mem_filter] at hx hy
  by_cases hxρ : x = ρ
  · by_cases hyρ : y = ρ
    · rw [hxρ, hyρ]
    · exfalso
      obtain ⟨w, hw, hwN, hwc⟩ := hρ (hxρ ▸ hx.1)
      have := hR w hw y hy.1 (by rw [hwc, ← hxρ, hxy, hc y hy.2 hyρ])
      omega
  · by_cases hyρ : y = ρ
    · exfalso
      obtain ⟨w, hw, hwN, hwc⟩ := hρ (hyρ ▸ hy.1)
      have := hR w hw x hx.1 (by rw [hwc, ← hyρ, ← hxy, hc x hx.2 hxρ])
      omega
    · exact hR x hx.1 y hy.1 (by rw [hc x hx.2 hxρ, hc y hy.2 hyρ]; exact hxy)

theorem ext_block {N : ℕ} {F G : Finset ℕ} (hF : ∀ x ∈ F, x < N + 4) (hG : ∀ x ∈ G, x < N + 4)
    (h : F.filter (· < N) = G.filter (· < N)) (h0 : N ∈ F ↔ N ∈ G)
    (h1 : N + 1 ∈ F ↔ N + 1 ∈ G) (h2 : N + 2 ∈ F ↔ N + 2 ∈ G) (h3 : N + 3 ∈ F ↔ N + 3 ∈ G) :
    F = G := by
  ext x
  by_cases hx : x < N
  · simpa only [Finset.mem_filter, hx, and_true] using Finset.ext_iff.mp h x
  · by_cases hx4 : x < N + 4
    · have : x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by omega
      rcases this with e | e | e | e <;> rw [e] <;> assumption
    · constructor
      · intro hm; have := hF x hm; omega
      · intro hm; have := hG x hm; omega

theorem nosing_last {m D : ℕ} {F : Finset ℕ} (h : Gale (m + 2) D F) (hD : Even D)
    (hm : m ∉ F) (h0 : 0 ∉ F) : m + 1 ∉ F := by
  intro h1
  obtain ⟨k, hk⟩ := hD
  have e := cnt_add2 F m
  rw [ifn hm, ifp h1, h.2.1] at e
  have := h.par (x := 0) (y := m) (by omega) (by omega) h0 hm
  rw [cnt_zero] at this
  omega

theorem old_cp {N Do : ℕ} {τ σ : Finset ℕ} (h : CP (N + 4) (Do + 2) τ σ) (hp : Pat N τ σ) :
    CP N Do (τ.filter (· < N)) (σ.filter (· < N)) := by
  obtain ⟨pN, pN1, pN2, pN3⟩ := hp
  have e1 := cnt_add4 τ N
  rw [ifp pN, ifp pN1, ifn (fun hm => h.dis _ hm pN2), ifn (fun hm => h.dis _ hm pN3),
    h.τG.2.1] at e1
  have e2 := cnt_add4 σ N
  rw [ifn (h.dis _ pN), ifn (h.dis _ pN1), ifp pN2, ifp pN3, h.σG.2.1] at e2
  have g1 := h.τG.trunc (N := N) (by omega)
  have g2 := h.σG.trunc (N := N) (by omega)
  rw [show cnt τ N = Do by omega] at g1
  rw [show cnt σ N = Do by omega] at g2
  refine ⟨g1, g2, ?_, ?_⟩
  · intro x hx hx'
    rw [Finset.mem_filter] at hx hx'
    exact h.dis x hx.1 hx'.1
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter]
    rcases h.cov x (by omega) with h1 | h1
    · exact Or.inl ⟨h1, hx⟩
    · exact Or.inr ⟨h1, hx⟩

theorem pat_prop1 {a b c d e f : Prop} (fA : b ∨ c) (fB : ¬ (b ∧ c)) (fC : e ∨ a)
    (fC' : ¬ (e ∧ a)) (fD : ¬ (d ∧ f)) (n0 : ¬ f → ¬ b → ¬ a) (n1 : ¬ a → ¬ c → ¬ b)
    (n2 : ¬ b → ¬ d → ¬ c) (n3 : ¬ c → ¬ e → ¬ d) :
    (a ∧ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨ (¬ a ∧ ¬ b ∧ c ∧ d ∧ e) := by
  by_cases hb : b
  · left
    have hc : ¬ c := fun h => fB ⟨hb, h⟩
    have ha : a := by_contra fun h => n1 h hc hb
    have he : ¬ e := fun h => fC' ⟨h, ha⟩
    have hd : ¬ d := n3 hc he
    exact ⟨ha, hb, hc, hd, he⟩
  · right
    have hc : c := fA.resolve_left hb
    have hd : d := by_contra fun h => n2 hb h hc
    have hf : ¬ f := fun h => fD ⟨hd, h⟩
    have ha : ¬ a := n0 hf hb
    have he : e := fC.resolve_right ha
    exact ⟨ha, hb, hc, hd, he⟩

theorem pat_prop2 {a b c d e f : Prop} (fA : b ∨ c) (fB : ¬ (b ∧ c)) (fC : e ∨ d)
    (fC' : ¬ (e ∧ d)) (fD : ¬ (f ∧ a)) (n0 : ¬ f → ¬ b → ¬ a) (n1 : ¬ a → ¬ c → ¬ b)
    (n2 : ¬ b → ¬ d → ¬ c) (n3 : ¬ c → ¬ e → ¬ d) :
    (a ∧ b ∧ ¬ c ∧ ¬ d ∧ e) ∨ (¬ a ∧ ¬ b ∧ c ∧ d ∧ ¬ e) := by
  by_cases hb : b
  · left
    have hc : ¬ c := fun h => fB ⟨hb, h⟩
    have ha : a := by_contra fun h => n1 h hc hb
    have hd : ¬ d := fun h => n3 hc (fun he => fC' ⟨he, h⟩) h
    have he : e := fC.resolve_right hd
    exact ⟨ha, hb, hc, hd, he⟩
  · right
    have hc : c := fA.resolve_left hb
    have hd : d := by_contra fun h => n2 hb h hc
    have he : ¬ e := fun h => fC' ⟨h, hd⟩
    have ha : ¬ a := fun h => n0 (fun hf => fD ⟨hf, h⟩) hb h
    exact ⟨ha, hb, hc, hd, he⟩

theorem pat_prop3 {a b c d f : Prop} (fA : b ∨ c) (fB : ¬ (b ∧ c)) (fC : f ∨ a)
    (fC' : ¬ (f ∧ a)) (n0 : ¬ f → ¬ b → ¬ a) (n1 : ¬ a → ¬ c → ¬ b)
    (n2 : ¬ b → ¬ d → ¬ c) :
    (a ∧ b ∧ ¬ c ∧ ¬ f) ∨ (¬ a ∧ ¬ b ∧ c ∧ d ∧ f) := by
  by_cases hb : b
  · left
    have hc : ¬ c := fun h => fB ⟨hb, h⟩
    have ha : a := by_contra fun h => n1 h hc hb
    have hf : ¬ f := fun h => fC' ⟨h, ha⟩
    exact ⟨ha, hb, hc, hf⟩
  · right
    have hc : c := fA.resolve_left hb
    have hd : d := by_contra fun h => n2 hb h hc
    have ha : ¬ a := fun h => n0 (fun hf => fC' ⟨hf, h⟩) hb h
    have hf : f := fC.resolve_right ha
    exact ⟨ha, hb, hc, hd, hf⟩

/-- Rule 1: context `τ | τ τ σ σ | σ`. -/
theorem rule1 {N Do : ℕ} {τ σ : Finset ℕ} (hN : 2 ≤ N) (hDo : Even Do)
    (hcp : CP (N + 4) (Do + 2) τ σ) (hp : Pat N τ σ) (hc1 : N - 1 ∈ τ) (hc0 : 0 ∈ σ)
    (hold : DGoal N Do (τ.filter (· < N)) (σ.filter (· < N))) :
    DGoal (N + 4) (Do + 2) τ σ := by
  obtain ⟨hτ, hσ, hdis, hcov⟩ := hcp
  obtain ⟨pN, pN1, pN2, pN3⟩ := hp
  obtain ⟨co, ⟨hlt, hRτo, hRσo, huniq⟩, hmono⟩ := hold
  have hD2 : Even (Do + 2) := by obtain ⟨k, hk⟩ := hDo; exact ⟨k + 1, by omega⟩
  have qN : N ∉ σ := hdis _ pN
  have qN1 : N + 1 ∉ σ := hdis _ pN1
  have qN2 : N + 2 ∉ τ := fun h => hdis _ h pN2
  have qN3 : N + 3 ∉ τ := fun h => hdis _ h pN3
  have q0 : 0 ∉ τ := fun h => hdis _ h hc0
  have q1 : N - 1 ∉ σ := hdis _ hc1
  have mτo : ∀ x, x ∈ τ.filter (· < N) ↔ x ∈ τ ∧ x < N := fun x => Finset.mem_filter
  have mσo : ∀ x, x ∈ σ.filter (· < N) ↔ x ∈ σ ∧ x < N := fun x => Finset.mem_filter
  have hγ : co (N - 1) = co 0 := by
    have := hmono (N - 1) (by omega)
      (Or.inl ⟨(mτo _).mpr ⟨hc1, by omega⟩, by
        rw [sc_pred (by omega)]; exact (mσo _).mpr ⟨hc0, by omega⟩⟩)
    rwa [sc_pred (by omega)] at this
  have hγlt : co 0 < Do := hlt 0 (by omega)
  obtain ⟨c, c0, cold, cN, cN1, cN2, cN3⟩ :=
    exists_col N co 0 Do Do (Do + 1) (Do + 1) (co 0) (by omega)
  have cls : ∀ x, x < N + 4 →
      (x < N ∧ x ≠ 0) ∨ x = 0 ∨ x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by
    intro x hx; omega
  have hcb : ∀ x, x < N + 4 → c x < Do + 2 := by
    intro x hx
    rcases cls x hx with ⟨h1, h2⟩ | h | h | h | h | h
    · rw [cold x h1 h2]; have := hlt x h1; omega
    · rw [h, c0]; omega
    · rw [h, cN]; omega
    · rw [h, cN1]; omega
    · rw [h, cN2]; omega
    · rw [h, cN3]; omega
  have clsτ : ∀ x, x ∈ τ → (x < N ∧ x ∈ τ.filter (· < N) ∧ c x = co x ∧ co x < Do) ∨
      (x = N ∧ c x = Do) ∨ (x = N + 1 ∧ c x = Do + 1) := by
    intro x hx
    rcases cls x (hτ.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
    · exact Or.inl ⟨h1, (mτo x).mpr ⟨hx, h1⟩, cold x h1 h2, hlt x h1⟩
    · exact absurd (h ▸ hx) q0
    · exact Or.inr (Or.inl ⟨h, by rw [h, cN]⟩)
    · exact Or.inr (Or.inr ⟨h, by rw [h, cN1]⟩)
    · exact absurd (h ▸ hx) qN2
    · exact absurd (h ▸ hx) qN3
  have hRτ : Rb c τ := by
    intro x hx y hy hxy
    rcases clsτ x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases clsτ y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact hRτo x a2 y b2 (by omega)
        | omega
  have clsσ : ∀ x, x ∈ σ → (x = 0 ∧ c x = Do) ∨
      (x < N ∧ x ∈ σ.filter (· < N) ∧ c x = co x ∧ co x < Do ∧ co x ≠ co 0) ∨
      (x = N + 2 ∧ c x = Do + 1) ∨ (x = N + 3 ∧ c x = co 0) := by
    intro x hx
    rcases cls x (hσ.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
    · refine Or.inr (Or.inl ⟨h1, (mσo x).mpr ⟨hx, h1⟩, cold x h1 h2, hlt x h1, ?_⟩)
      intro e
      exact h2 (hRσo x ((mσo x).mpr ⟨hx, h1⟩) 0 ((mσo 0).mpr ⟨hc0, by omega⟩) e)
    · exact Or.inl ⟨h, by rw [h, c0]⟩
    · exact absurd (h ▸ hx) qN
    · exact absurd (h ▸ hx) qN1
    · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h, cN2]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [h, cN3]⟩))
  have hRσ : Rb c σ := by
    intro x hx y hy hxy
    rcases clsσ x hx with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases clsσ y hy with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact hRσo x a2 y b2 (by omega)
        | omega
  have s1 : 1 ∈ σ := by
    by_contra h1
    obtain ⟨k, hk⟩ := hDo
    have e : cnt σ (N + 4) = cnt σ (N + 1) + (if N + 1 ∈ σ then 1 else 0)
        + (if N + 2 ∈ σ then 1 else 0) + (if N + 3 ∈ σ then 1 else 0) := rfl
    rw [ifn qN1, ifp pN2, ifp pN3, hσ.2.1] at e
    have e1 : cnt σ 1 = 1 := cnt_succ_mem hc0
    have := hσ.par (x := 1) (y := N + 1) (by omega) (by omega) h1 qN1
    omega
  refine ⟨c, ⟨hcb, hRτ, hRσ, ?_⟩, ?_⟩
  · intro F hF hR
    have col := all_colors hF hcb hR
    have fA : N + 1 ∈ F ∨ N + 2 ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col (Do + 1) (by omega)
      rcases cls x (hF.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
      · rw [cold x h1 h2] at hxc; have := hlt x h1; omega
      · rw [h, c0] at hxc; omega
      · rw [h, cN] at hxc; omega
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
      · rw [h, cN3] at hxc; omega
    have fB : ¬ (N + 1 ∈ F ∧ N + 2 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [cN1, cN2])
      omega
    have fC : 0 ∈ F ∨ N ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col Do (by omega)
      rcases cls x (hF.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
      · rw [cold x h1 h2] at hxc; have := hlt x h1; omega
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
      · rw [h, cN1] at hxc; omega
      · rw [h, cN2] at hxc; omega
      · rw [h, cN3] at hxc; omega
    have fC' : ¬ (0 ∈ F ∧ N ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [c0, cN])
      omega
    have fD : ¬ (N + 3 ∈ F ∧ N - 1 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [cN3, cold (N - 1) (by omega) (by omega), hγ])
      omega
    have n0 : N - 1 ∉ F → N + 1 ∉ F → N ∉ F := by
      intro a b
      have := hF.nosing (x := N - 1) (by omega) a (by rwa [show N - 1 + 2 = N + 1 by omega])
      rwa [show N - 1 + 1 = N by omega] at this
    have n1 : N ∉ F → N + 2 ∉ F → N + 1 ∉ F := fun a b => hF.nosing (x := N) (by omega) a b
    have n2 : N + 1 ∉ F → N + 3 ∉ F → N + 2 ∉ F :=
      fun a b => hF.nosing (x := N + 1) (by omega) a b
    have n3 : N + 2 ∉ F → 0 ∉ F → N + 3 ∉ F :=
      fun a b => nosing_last (m := N + 2) hF hD2 a b
    have pat : (N ∈ F ∧ N + 1 ∈ F ∧ N + 2 ∉ F ∧ N + 3 ∉ F ∧ 0 ∉ F) ∨
        (N ∉ F ∧ N + 1 ∉ F ∧ N + 2 ∈ F ∧ N + 3 ∈ F ∧ 0 ∈ F) :=
      pat_prop1 fA fB fC fC' fD n0 n1 n2 n3
    have hG := hF.trunc (N := N) (by omega)
    have e4 := cnt_add4 F N
    rw [hF.2.1] at e4
    rcases pat with ⟨f0, f1, f2, f3, f00⟩ | ⟨f0, f1, f2, f3, f00⟩
    · rw [ifp f0, ifp f1, ifn f2, ifn f3] at e4
      rw [show cnt F N = Do by omega] at hG
      have hRo : Rb co (F.filter (· < N)) := rb_old hR cold (fun h => absurd h f00)
      rcases huniq _ hG hRo with h | h
      · left
        exact ext_block hF.1 hτ.1 h ⟨fun _ => pN, fun _ => f0⟩ ⟨fun _ => pN1, fun _ => f1⟩
          ⟨fun a => absurd a f2, fun a => absurd a qN2⟩
          ⟨fun a => absurd a f3, fun a => absurd a qN3⟩
      · exfalso
        have : 0 ∈ F.filter (· < N) := by rw [h]; exact (mσo 0).mpr ⟨hc0, by omega⟩
        exact f00 (Finset.mem_filter.mp this).1
    · rw [ifn f0, ifn f1, ifp f2, ifp f3] at e4
      rw [show cnt F N = Do by omega] at hG
      have hRo : Rb co (F.filter (· < N)) :=
        rb_old hR cold (fun _ => ⟨N + 3, f3, by omega, cN3⟩)
      rcases huniq _ hG hRo with h | h
      · exfalso
        have : 0 ∈ τ.filter (· < N) := by
          rw [← h]; exact Finset.mem_filter.mpr ⟨f00, by omega⟩
        exact q0 ((mτo 0).mp this).1
      · right
        exact ext_block hF.1 hσ.1 h ⟨fun a => absurd a f0, fun a => absurd a qN⟩
          ⟨fun a => absurd a f1, fun a => absurd a qN1⟩ ⟨fun _ => pN2, fun _ => f2⟩
          ⟨fun _ => pN3, fun _ => f3⟩
  · intro x hx hc
    have hx' : x + 1 < N ∨ x = N - 1 ∨ x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by omega
    rcases hx' with h | h | h | h | h | h
    · have e : sc (N + 4) x = x + 1 := sc_of_lt (by omega)
      rw [e] at hc ⊢
      by_cases hx0 : x = 0
      · exfalso
        rw [hx0] at hc
        rcases hc with ⟨a, _⟩ | ⟨_, b⟩
        · exact q0 a
        · exact hdis _ b s1
      · rw [cold x (by omega) hx0, cold (x + 1) h (by omega)]
        have eo : sc N x = x + 1 := sc_of_lt h
        have := hmono x (by omega) (by
          rw [eo]
          rcases hc with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨(mτo x).mpr ⟨a, by omega⟩, (mσo _).mpr ⟨b, h⟩⟩
          · exact Or.inr ⟨(mσo x).mpr ⟨a, by omega⟩, (mτo _).mpr ⟨b, h⟩⟩)
        rwa [eo] at this
    · have e : sc (N + 4) (N - 1) = N := by rw [sc_of_lt (by omega)]; omega
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨_, b⟩ | ⟨a, _⟩
      · exact qN b
      · exact q1 a
    · have e : sc (N + 4) N = N + 1 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨_, b⟩ | ⟨a, _⟩
      · exact qN1 b
      · exact qN a
    · have e : sc (N + 4) (N + 1) = N + 2 := sc_of_lt (by omega)
      rw [h, e, cN1, cN2]
    · have e : sc (N + 4) (N + 2) = N + 3 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨a, _⟩ | ⟨_, b⟩
      · exact qN2 a
      · exact qN3 b
    · have e : sc (N + 4) (N + 3) = 0 := sc_last (N + 3)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨a, _⟩ | ⟨_, b⟩
      · exact qN3 a
      · exact q0 b

/-- Rule 2: context `σ | τ τ σ σ | τ`. -/
theorem rule2 {N Do : ℕ} {τ σ : Finset ℕ} (hN : 2 ≤ N) (hDo : Even Do)
    (hcp : CP (N + 4) (Do + 2) τ σ) (hp : Pat N τ σ) (hc1 : N - 1 ∈ σ) (hc0 : 0 ∈ τ)
    (hold : DGoal N Do (τ.filter (· < N)) (σ.filter (· < N))) :
    DGoal (N + 4) (Do + 2) τ σ := by
  obtain ⟨hτ, hσ, hdis, hcov⟩ := hcp
  obtain ⟨pN, pN1, pN2, pN3⟩ := hp
  obtain ⟨co, ⟨hlt, hRτo, hRσo, huniq⟩, hmono⟩ := hold
  have hD2 : Even (Do + 2) := by obtain ⟨k, hk⟩ := hDo; exact ⟨k + 1, by omega⟩
  have qN : N ∉ σ := hdis _ pN
  have qN1 : N + 1 ∉ σ := hdis _ pN1
  have qN2 : N + 2 ∉ τ := fun h => hdis _ h pN2
  have qN3 : N + 3 ∉ τ := fun h => hdis _ h pN3
  have q0 : 0 ∉ σ := hdis _ hc0
  have q1 : N - 1 ∉ τ := fun h => hdis _ h hc1
  have mτo : ∀ x, x ∈ τ.filter (· < N) ↔ x ∈ τ ∧ x < N := fun x => Finset.mem_filter
  have mσo : ∀ x, x ∈ σ.filter (· < N) ↔ x ∈ σ ∧ x < N := fun x => Finset.mem_filter
  have hγ : co (N - 1) = co 0 := by
    have := hmono (N - 1) (by omega)
      (Or.inr ⟨(mσo _).mpr ⟨hc1, by omega⟩, by
        rw [sc_pred (by omega)]; exact (mτo _).mpr ⟨hc0, by omega⟩⟩)
    rwa [sc_pred (by omega)] at this
  have hγlt : co 0 < Do := hlt 0 (by omega)
  obtain ⟨c, c0, cold, cN, cN1, cN2, cN3⟩ :=
    exists_col N co 0 (Do + 1) (co 0) Do Do (Do + 1) (by omega)
  have cls : ∀ x, x < N + 4 →
      (x < N ∧ x ≠ 0) ∨ x = 0 ∨ x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by
    intro x hx; omega
  have hcb : ∀ x, x < N + 4 → c x < Do + 2 := by
    intro x hx
    rcases cls x hx with ⟨h1, h2⟩ | h | h | h | h | h
    · rw [cold x h1 h2]; have := hlt x h1; omega
    · rw [h, c0]; omega
    · rw [h, cN]; omega
    · rw [h, cN1]; omega
    · rw [h, cN2]; omega
    · rw [h, cN3]; omega
  have clsτ : ∀ x, x ∈ τ → (x = 0 ∧ c x = Do + 1) ∨
      (x < N ∧ x ∈ τ.filter (· < N) ∧ c x = co x ∧ co x < Do ∧ co x ≠ co 0) ∨
      (x = N ∧ c x = co 0) ∨ (x = N + 1 ∧ c x = Do) := by
    intro x hx
    rcases cls x (hτ.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
    · refine Or.inr (Or.inl ⟨h1, (mτo x).mpr ⟨hx, h1⟩, cold x h1 h2, hlt x h1, ?_⟩)
      intro e
      exact h2 (hRτo x ((mτo x).mpr ⟨hx, h1⟩) 0 ((mτo 0).mpr ⟨hc0, by omega⟩) e)
    · exact Or.inl ⟨h, by rw [h, c0]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h, cN]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [h, cN1]⟩))
    · exact absurd (h ▸ hx) qN2
    · exact absurd (h ▸ hx) qN3
  have hRτ : Rb c τ := by
    intro x hx y hy hxy
    rcases clsτ x hx with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases clsτ y hy with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact hRτo x a2 y b2 (by omega)
        | omega
  have clsσ : ∀ x, x ∈ σ → (x < N ∧ x ∈ σ.filter (· < N) ∧ c x = co x ∧ co x < Do) ∨
      (x = N + 2 ∧ c x = Do) ∨ (x = N + 3 ∧ c x = Do + 1) := by
    intro x hx
    rcases cls x (hσ.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
    · exact Or.inl ⟨h1, (mσo x).mpr ⟨hx, h1⟩, cold x h1 h2, hlt x h1⟩
    · exact absurd (h ▸ hx) q0
    · exact absurd (h ▸ hx) qN
    · exact absurd (h ▸ hx) qN1
    · exact Or.inr (Or.inl ⟨h, by rw [h, cN2]⟩)
    · exact Or.inr (Or.inr ⟨h, by rw [h, cN3]⟩)
  have hRσ : Rb c σ := by
    intro x hx y hy hxy
    rcases clsσ x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases clsσ y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact hRσo x a2 y b2 (by omega)
        | omega
  have t1 : 1 ∈ τ := by
    by_contra h1
    obtain ⟨k, hk⟩ := hDo
    have e : cnt τ (N + 4) = cnt τ (N + 2) + (if N + 2 ∈ τ then 1 else 0)
        + (if N + 3 ∈ τ then 1 else 0) := rfl
    rw [ifn qN2, ifn qN3, hτ.2.1] at e
    have e1 : cnt τ 1 = 1 := cnt_succ_mem hc0
    have := hτ.par (x := 1) (y := N + 2) (by omega) (by omega) h1 qN2
    omega
  refine ⟨c, ⟨hcb, hRτ, hRσ, ?_⟩, ?_⟩
  · intro F hF hR
    have col := all_colors hF hcb hR
    have fA : N + 1 ∈ F ∨ N + 2 ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col Do (by omega)
      rcases cls x (hF.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
      · rw [cold x h1 h2] at hxc; have := hlt x h1; omega
      · rw [h, c0] at hxc; omega
      · rw [h, cN] at hxc; omega
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
      · rw [h, cN3] at hxc; omega
    have fB : ¬ (N + 1 ∈ F ∧ N + 2 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [cN1, cN2])
      omega
    have fC : 0 ∈ F ∨ N + 3 ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col (Do + 1) (by omega)
      rcases cls x (hF.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
      · rw [cold x h1 h2] at hxc; have := hlt x h1; omega
      · exact Or.inl (h ▸ hx)
      · rw [h, cN] at hxc; omega
      · rw [h, cN1] at hxc; omega
      · rw [h, cN2] at hxc; omega
      · exact Or.inr (h ▸ hx)
    have fC' : ¬ (0 ∈ F ∧ N + 3 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [c0, cN3])
      omega
    have fD : ¬ (N - 1 ∈ F ∧ N ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [cold (N - 1) (by omega) (by omega), hγ, cN])
      omega
    have n0 : N - 1 ∉ F → N + 1 ∉ F → N ∉ F := by
      intro a b
      have := hF.nosing (x := N - 1) (by omega) a (by rwa [show N - 1 + 2 = N + 1 by omega])
      rwa [show N - 1 + 1 = N by omega] at this
    have n1 : N ∉ F → N + 2 ∉ F → N + 1 ∉ F := fun a b => hF.nosing (x := N) (by omega) a b
    have n2 : N + 1 ∉ F → N + 3 ∉ F → N + 2 ∉ F :=
      fun a b => hF.nosing (x := N + 1) (by omega) a b
    have n3 : N + 2 ∉ F → 0 ∉ F → N + 3 ∉ F :=
      fun a b => nosing_last (m := N + 2) hF hD2 a b
    have pat : (N ∈ F ∧ N + 1 ∈ F ∧ N + 2 ∉ F ∧ N + 3 ∉ F ∧ 0 ∈ F) ∨
        (N ∉ F ∧ N + 1 ∉ F ∧ N + 2 ∈ F ∧ N + 3 ∈ F ∧ 0 ∉ F) :=
      pat_prop2 fA fB fC fC' fD n0 n1 n2 n3
    have hG := hF.trunc (N := N) (by omega)
    have e4 := cnt_add4 F N
    rw [hF.2.1] at e4
    rcases pat with ⟨f0, f1, f2, f3, f00⟩ | ⟨f0, f1, f2, f3, f00⟩
    · rw [ifp f0, ifp f1, ifn f2, ifn f3] at e4
      rw [show cnt F N = Do by omega] at hG
      have hRo : Rb co (F.filter (· < N)) :=
        rb_old hR cold (fun _ => ⟨N, f0, le_rfl, cN⟩)
      rcases huniq _ hG hRo with h | h
      · left
        exact ext_block hF.1 hτ.1 h ⟨fun _ => pN, fun _ => f0⟩ ⟨fun _ => pN1, fun _ => f1⟩
          ⟨fun a => absurd a f2, fun a => absurd a qN2⟩
          ⟨fun a => absurd a f3, fun a => absurd a qN3⟩
      · exfalso
        have : 0 ∈ σ.filter (· < N) := by
          rw [← h]; exact Finset.mem_filter.mpr ⟨f00, by omega⟩
        exact q0 ((mσo 0).mp this).1
    · rw [ifn f0, ifn f1, ifp f2, ifp f3] at e4
      rw [show cnt F N = Do by omega] at hG
      have hRo : Rb co (F.filter (· < N)) := rb_old hR cold (fun h => absurd h f00)
      rcases huniq _ hG hRo with h | h
      · exfalso
        have : 0 ∈ F.filter (· < N) := by rw [h]; exact (mτo 0).mpr ⟨hc0, by omega⟩
        exact f00 (Finset.mem_filter.mp this).1
      · right
        exact ext_block hF.1 hσ.1 h ⟨fun a => absurd a f0, fun a => absurd a qN⟩
          ⟨fun a => absurd a f1, fun a => absurd a qN1⟩ ⟨fun _ => pN2, fun _ => f2⟩
          ⟨fun _ => pN3, fun _ => f3⟩
  · intro x hx hc
    have hx' : x + 1 < N ∨ x = N - 1 ∨ x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by omega
    rcases hx' with h | h | h | h | h | h
    · have e : sc (N + 4) x = x + 1 := sc_of_lt (by omega)
      rw [e] at hc ⊢
      by_cases hx0 : x = 0
      · exfalso
        rw [hx0] at hc
        rcases hc with ⟨_, b⟩ | ⟨a, _⟩
        · exact hdis _ t1 b
        · exact q0 a
      · rw [cold x (by omega) hx0, cold (x + 1) h (by omega)]
        have eo : sc N x = x + 1 := sc_of_lt h
        have := hmono x (by omega) (by
          rw [eo]
          rcases hc with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨(mτo x).mpr ⟨a, by omega⟩, (mσo _).mpr ⟨b, h⟩⟩
          · exact Or.inr ⟨(mσo x).mpr ⟨a, by omega⟩, (mτo _).mpr ⟨b, h⟩⟩)
        rwa [eo] at this
    · have e : sc (N + 4) (N - 1) = N := by rw [sc_of_lt (by omega)]; omega
      rw [h, e, cold (N - 1) (by omega) (by omega), hγ, cN]
    · have e : sc (N + 4) N = N + 1 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨_, b⟩ | ⟨a, _⟩
      · exact qN1 b
      · exact qN a
    · have e : sc (N + 4) (N + 1) = N + 2 := sc_of_lt (by omega)
      rw [h, e, cN1, cN2]
    · have e : sc (N + 4) (N + 2) = N + 3 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨a, _⟩ | ⟨_, b⟩
      · exact qN2 a
      · exact qN3 b
    · have e : sc (N + 4) (N + 3) = 0 := sc_last (N + 3)
      rw [h, e, cN3, c0]

/-- The exceptional sub-case of Rule 3. -/
theorem rule3_aux {N Do : ℕ} {τ σ F : Finset ℕ} {c co : ℕ → ℕ} (hN : 2 ≤ N)
    (hF : Gale (N + 4) (Do + 2) F) (hσ : Gale (N + 4) (Do + 2) σ) (hR : Rb c F)
    (cold : ∀ x, x < N → x ≠ N - 1 → c x = co x) (cN3 : c (N + 3) = co (N - 1))
    (huniq : ∀ G, Gale N Do G → Rb co G → G = τ.filter (· < N) ∨ G = σ.filter (· < N))
    (q1 : N - 1 ∉ τ) (hc1 : N - 1 ∈ σ) (qN : N ∉ σ) (zex : ∃ z, z < N ∧ z ∉ σ)
    (fρ : N - 1 ∉ F) (f0 : N ∈ F) (f1 : N + 1 ∈ F) (f2 : N + 2 ∉ F) (f3 : N + 3 ∈ F) : False := by
  have e4 := cnt_add4 F N
  rw [hF.2.1, ifp f0, ifp f1, ifn f2, ifp f3] at e4
  have eP := cnt_pred (by omega : 0 < N) F
  rw [ifn fρ] at eP
  obtain ⟨G, hGm⟩ : ∃ G : Finset ℕ, ∀ x, x ∈ G ↔ x = N - 1 ∨ (x ∈ F ∧ x < N) :=
    ⟨insert (N - 1) (F.filter (· < N)), by
      intro x; simp [Finset.mem_insert, Finset.mem_filter]⟩
  have hGc : ∀ y, y ≤ N - 1 → cnt G y = cnt F y := by
    intro y hy
    apply cnt_congr
    intro z hz
    rw [hGm]
    constructor
    · rintro (h | h)
      · omega
      · exact h.1
    · intro h; exact Or.inr ⟨h, by omega⟩
  have hGale : Gale N Do G := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hGm] at hx
      rcases hx with h | h
      · omega
      · exact h.2
    · have := cnt_pred (by omega : 0 < N) G
      rw [ifp ((hGm _).mpr (Or.inl rfl)), hGc _ le_rfl] at this
      omega
    · intro x y hx hy hxG hyG
      rw [hGm] at hxG hyG
      have hxF : x ∉ F := fun h => hxG (Or.inr ⟨h, hx⟩)
      have hyF : y ∉ F := fun h => hyG (Or.inr ⟨h, hy⟩)
      rw [hGc x (by omega), hGc y (by omega)]
      exact hF.par (by omega) (by omega) hxF hyF
  have hRG : Rb co G := by
    intro x hx y hy hxy
    rw [hGm] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy]
    · exfalso
      have hyρ : y ≠ N - 1 := fun e => fρ (e ▸ hy.1)
      have := hR (N + 3) f3 y hy.1 (by rw [cN3, cold y hy.2 hyρ, ← hxy, hx])
      omega
    · exfalso
      have hxρ : x ≠ N - 1 := fun e => fρ (e ▸ hx.1)
      have := hR (N + 3) f3 x hx.1 (by rw [cN3, cold x hx.2 hxρ, hxy, hy])
      omega
    · have hxρ : x ≠ N - 1 := fun e => fρ (e ▸ hx.1)
      have hyρ : y ≠ N - 1 := fun e => fρ (e ▸ hy.1)
      exact hR x hx.1 y hy.1 (by rw [cold x hx.2 hxρ, cold y hy.2 hyρ]; exact hxy)
  rcases huniq G hGale hRG with h | h
  · have : N - 1 ∈ τ.filter (· < N) := by rw [← h, hGm]; exact Or.inl rfl
    exact q1 (Finset.mem_filter.mp this).1
  · obtain ⟨z, hz, hzσ⟩ := zex
    have hag : ∀ x, x < N - 1 → (x ∈ F ↔ x ∈ σ) := by
      intro x hx
      have := Finset.ext_iff.mp h x
      rw [hGm, Finset.mem_filter] at this
      constructor
      · intro hxF; exact (this.mp (Or.inr ⟨hxF, by omega⟩)).1
      · intro hxσ
        rcases this.mpr ⟨hxσ, by omega⟩ with e | e
        · omega
        · exact e.1
    have hzρ : z ≠ N - 1 := fun e => hzσ (e ▸ hc1)
    have hzF : z ∉ F := fun hm => hzσ ((hag z (by omega)).mp hm)
    have e1 : cnt F z = cnt σ z := cnt_congr (fun w hw => hag w (by omega))
    have e2 : cnt F (N - 1) = cnt σ (N - 1) := cnt_congr hag
    have p1 := hF.par (x := z) (y := N - 1) (by omega) (by omega) hzF fρ
    have p2 := hσ.par (x := z) (y := N) (by omega) (by omega) hzσ qN
    have eS := cnt_pred (by omega : 0 < N) σ
    rw [ifp hc1] at eS
    omega

/-- Rule 3: context `σ | τ τ σ σ | σ`. -/
theorem rule3 {N Do : ℕ} {τ σ : Finset ℕ} (hN : 2 ≤ N) (hND : N = 2 * Do)
    (hcp : CP (N + 4) (Do + 2) τ σ) (hp : Pat N τ σ) (hc1 : N - 1 ∈ σ) (hc0 : 0 ∈ σ)
    (hold : DGoal N Do (τ.filter (· < N)) (σ.filter (· < N))) :
    DGoal (N + 4) (Do + 2) τ σ := by
  obtain ⟨hτ, hσ, hdis, hcov⟩ := hcp
  obtain ⟨pN, pN1, pN2, pN3⟩ := hp
  obtain ⟨co, ⟨hlt, hRτo, hRσo, huniq⟩, hmono⟩ := hold
  have qN : N ∉ σ := hdis _ pN
  have qN1 : N + 1 ∉ σ := hdis _ pN1
  have qN2 : N + 2 ∉ τ := fun h => hdis _ h pN2
  have qN3 : N + 3 ∉ τ := fun h => hdis _ h pN3
  have q0 : 0 ∉ τ := fun h => hdis _ h hc0
  have q1 : N - 1 ∉ τ := fun h => hdis _ h hc1
  have mτo : ∀ x, x ∈ τ.filter (· < N) ↔ x ∈ τ ∧ x < N := fun x => Finset.mem_filter
  have mσo : ∀ x, x ∈ σ.filter (· < N) ↔ x ∈ σ ∧ x < N := fun x => Finset.mem_filter
  have hblt : co (N - 1) < Do := hlt _ (by omega)
  obtain ⟨c, cρ, cold, cN, cN1, cN2, cN3⟩ :=
    exists_col N co (N - 1) Do Do (Do + 1) (Do + 1) (co (N - 1)) (by omega)
  have cls : ∀ x, x < N + 4 →
      (x < N ∧ x ≠ N - 1) ∨ x = N - 1 ∨ x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by
    intro x hx; omega
  have hcb : ∀ x, x < N + 4 → c x < Do + 2 := by
    intro x hx
    rcases cls x hx with ⟨h1, h2⟩ | h | h | h | h | h
    · rw [cold x h1 h2]; have := hlt x h1; omega
    · rw [h, cρ]; omega
    · rw [h, cN]; omega
    · rw [h, cN1]; omega
    · rw [h, cN2]; omega
    · rw [h, cN3]; omega
  have clsτ : ∀ x, x ∈ τ → (x < N ∧ x ∈ τ.filter (· < N) ∧ c x = co x ∧ co x < Do) ∨
      (x = N ∧ c x = Do) ∨ (x = N + 1 ∧ c x = Do + 1) := by
    intro x hx
    rcases cls x (hτ.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
    · exact Or.inl ⟨h1, (mτo x).mpr ⟨hx, h1⟩, cold x h1 h2, hlt x h1⟩
    · exact absurd (h ▸ hx) q1
    · exact Or.inr (Or.inl ⟨h, by rw [h, cN]⟩)
    · exact Or.inr (Or.inr ⟨h, by rw [h, cN1]⟩)
    · exact absurd (h ▸ hx) qN2
    · exact absurd (h ▸ hx) qN3
  have hRτ : Rb c τ := by
    intro x hx y hy hxy
    rcases clsτ x hx with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases clsτ y hy with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact hRτo x a2 y b2 (by omega)
        | omega
  have clsσ : ∀ x, x ∈ σ → (x = N - 1 ∧ c x = Do) ∨
      (x < N ∧ x ∈ σ.filter (· < N) ∧ c x = co x ∧ co x < Do ∧ co x ≠ co (N - 1)) ∨
      (x = N + 2 ∧ c x = Do + 1) ∨ (x = N + 3 ∧ c x = co (N - 1)) := by
    intro x hx
    rcases cls x (hσ.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
    · refine Or.inr (Or.inl ⟨h1, (mσo x).mpr ⟨hx, h1⟩, cold x h1 h2, hlt x h1, ?_⟩)
      intro e
      exact h2 (hRσo x ((mσo x).mpr ⟨hx, h1⟩) (N - 1) ((mσo _).mpr ⟨hc1, by omega⟩) e)
    · exact Or.inl ⟨h, by rw [h, cρ]⟩
    · exact absurd (h ▸ hx) qN
    · exact absurd (h ▸ hx) qN1
    · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [h, cN2]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [h, cN3]⟩))
  have hRσ : Rb c σ := by
    intro x hx y hy hxy
    rcases clsσ x hx with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases clsσ y hy with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first
        | exact hRσo x a2 y b2 (by omega)
        | omega
  have s2 : N - 2 ∈ σ := by
    by_contra h
    have := hσ.nosing (x := N - 2) (by omega) h (by rwa [show N - 2 + 2 = N by omega])
    rw [show N - 2 + 1 = N - 1 by omega] at this
    exact this hc1
  have zex : ∃ z, z < N ∧ z ∉ σ := by
    by_contra hcon
    push Not at hcon
    have e0 := cnt_full hcon
    have e := cnt_add4 σ N
    rw [ifn qN, ifn qN1, ifp pN2, ifp pN3, hσ.2.1] at e
    omega
  refine ⟨c, ⟨hcb, hRτ, hRσ, ?_⟩, ?_⟩
  · intro F hF hR
    have col := all_colors hF hcb hR
    have fA : N + 1 ∈ F ∨ N + 2 ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col (Do + 1) (by omega)
      rcases cls x (hF.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
      · rw [cold x h1 h2] at hxc; have := hlt x h1; omega
      · rw [h, cρ] at hxc; omega
      · rw [h, cN] at hxc; omega
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
      · rw [h, cN3] at hxc; omega
    have fB : ¬ (N + 1 ∈ F ∧ N + 2 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [cN1, cN2])
      omega
    have fC : N - 1 ∈ F ∨ N ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col Do (by omega)
      rcases cls x (hF.lt hx) with ⟨h1, h2⟩ | h | h | h | h | h
      · rw [cold x h1 h2] at hxc; have := hlt x h1; omega
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
      · rw [h, cN1] at hxc; omega
      · rw [h, cN2] at hxc; omega
      · rw [h, cN3] at hxc; omega
    have fC' : ¬ (N - 1 ∈ F ∧ N ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [cρ, cN])
      omega
    have n0 : N - 1 ∉ F → N + 1 ∉ F → N ∉ F := by
      intro a b
      have := hF.nosing (x := N - 1) (by omega) a (by rwa [show N - 1 + 2 = N + 1 by omega])
      rwa [show N - 1 + 1 = N by omega] at this
    have n1 : N ∉ F → N + 2 ∉ F → N + 1 ∉ F := fun a b => hF.nosing (x := N) (by omega) a b
    have n2 : N + 1 ∉ F → N + 3 ∉ F → N + 2 ∉ F :=
      fun a b => hF.nosing (x := N + 1) (by omega) a b
    have pat : (N ∈ F ∧ N + 1 ∈ F ∧ N + 2 ∉ F ∧ N - 1 ∉ F) ∨
        (N ∉ F ∧ N + 1 ∉ F ∧ N + 2 ∈ F ∧ N + 3 ∈ F ∧ N - 1 ∈ F) :=
      pat_prop3 fA fB fC fC' n0 n1 n2
    have hG := hF.trunc (N := N) (by omega)
    have e4 := cnt_add4 F N
    rw [hF.2.1] at e4
    rcases pat with ⟨f0, f1, f2, fρ⟩ | ⟨f0, f1, f2, f3, fρ⟩
    · by_cases f3 : N + 3 ∈ F
      · exact (rule3_aux hN hF hσ hR cold cN3 huniq q1 hc1 qN zex fρ f0 f1 f2 f3).elim
      · rw [ifp f0, ifp f1, ifn f2, ifn f3] at e4
        rw [show cnt F N = Do by omega] at hG
        have hRo : Rb co (F.filter (· < N)) := rb_old hR cold (fun h => absurd h fρ)
        rcases huniq _ hG hRo with h | h
        · left
          exact ext_block hF.1 hτ.1 h ⟨fun _ => pN, fun _ => f0⟩ ⟨fun _ => pN1, fun _ => f1⟩
            ⟨fun a => absurd a f2, fun a => absurd a qN2⟩
            ⟨fun a => absurd a f3, fun a => absurd a qN3⟩
        · exfalso
          have : N - 1 ∈ F.filter (· < N) := by rw [h]; exact (mσo _).mpr ⟨hc1, by omega⟩
          exact fρ (Finset.mem_filter.mp this).1
    · rw [ifn f0, ifn f1, ifp f2, ifp f3] at e4
      rw [show cnt F N = Do by omega] at hG
      have hRo : Rb co (F.filter (· < N)) :=
        rb_old hR cold (fun _ => ⟨N + 3, f3, by omega, cN3⟩)
      rcases huniq _ hG hRo with h | h
      · exfalso
        have : N - 1 ∈ τ.filter (· < N) := by
          rw [← h]; exact Finset.mem_filter.mpr ⟨fρ, by omega⟩
        exact q1 ((mτo _).mp this).1
      · right
        exact ext_block hF.1 hσ.1 h ⟨fun a => absurd a f0, fun a => absurd a qN⟩
          ⟨fun a => absurd a f1, fun a => absurd a qN1⟩ ⟨fun _ => pN2, fun _ => f2⟩
          ⟨fun _ => pN3, fun _ => f3⟩
  · intro x hx hc
    have hx' : x + 1 < N ∨ x = N - 1 ∨ x = N ∨ x = N + 1 ∨ x = N + 2 ∨ x = N + 3 := by omega
    rcases hx' with h | h | h | h | h | h
    · have e : sc (N + 4) x = x + 1 := sc_of_lt (by omega)
      rw [e] at hc ⊢
      by_cases hxρ : x + 1 = N - 1
      · exfalso
        have hx2 : x = N - 2 := by omega
        rw [hx2] at hc
        rcases hc with ⟨a, _⟩ | ⟨_, b⟩
        · exact hdis _ a s2
        · rw [show N - 2 + 1 = N - 1 by omega] at b
          exact q1 b
      · rw [cold x (by omega) (by omega), cold (x + 1) h hxρ]
        have eo : sc N x = x + 1 := sc_of_lt h
        have := hmono x (by omega) (by
          rw [eo]
          rcases hc with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨(mτo x).mpr ⟨a, by omega⟩, (mσo _).mpr ⟨b, h⟩⟩
          · exact Or.inr ⟨(mσo x).mpr ⟨a, by omega⟩, (mτo _).mpr ⟨b, h⟩⟩)
        rwa [eo] at this
    · have e : sc (N + 4) (N - 1) = N := by rw [sc_of_lt (by omega)]; omega
      rw [h, e, cρ, cN]
    · have e : sc (N + 4) N = N + 1 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨_, b⟩ | ⟨a, _⟩
      · exact qN1 b
      · exact qN a
    · have e : sc (N + 4) (N + 1) = N + 2 := sc_of_lt (by omega)
      rw [h, e, cN1, cN2]
    · have e : sc (N + 4) (N + 2) = N + 3 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨a, _⟩ | ⟨_, b⟩
      · exact qN2 a
      · exact qN3 b
    · have e : sc (N + 4) (N + 3) = 0 := sc_last (N + 3)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨a, _⟩ | ⟨_, b⟩
      · exact qN3 a
      · exact q0 b

theorem lemD_step {N Do : ℕ} {τ σ : Finset ℕ} (hN : 2 ≤ N) (hND : N = 2 * Do) (hDo : Even Do)
    (hcp : CP (N + 4) (Do + 2) τ σ) (hp : Pat N τ σ) (hctx : N - 1 ∈ σ ∨ 0 ∈ σ)
    (IH : ∀ τ σ : Finset ℕ, CP N Do τ σ → DGoal N Do τ σ) : DGoal (N + 4) (Do + 2) τ σ := by
  have hold := IH _ _ (old_cp hcp hp)
  by_cases h1 : N - 1 ∈ σ
  · by_cases h0 : 0 ∈ σ
    · exact rule3 hN hND hcp hp h1 h0 hold
    · exact rule2 hN hDo hcp hp h1 ((hcp.cov 0 (by omega)).resolve_right h0) hold
  · have h0 : 0 ∈ σ := hctx.resolve_left h1
    exact rule1 hN hDo hcp hp ((hcp.cov (N - 1) (by omega)).resolve_right h1) h0 hold

/-- Base case: `τ = {0, 1}`, `σ = {2, 3}` in `C(4, 2)`. -/
theorem lemD_base {τ σ : Finset ℕ} (hcp : CP 4 2 τ σ) (hp : Pat 0 τ σ) : DGoal 4 2 τ σ := by
  obtain ⟨hτ, hσ, hdis, hcov⟩ := hcp
  obtain ⟨p0, p1, p2, p3⟩ := hp
  have p1 : 1 ∈ τ := p1
  have p2 : 2 ∈ σ := p2
  have p3 : 3 ∈ σ := p3
  have q0 : 0 ∉ σ := hdis _ p0
  have q1 : 1 ∉ σ := hdis _ p1
  have q2 : 2 ∉ τ := fun h => hdis _ h p2
  have q3 : 3 ∉ τ := fun h => hdis _ h p3
  obtain ⟨c, c0, c1, c2, c3⟩ : ∃ c : ℕ → ℕ, c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 1 ∧ c 3 = 0 :=
    ⟨fun x => if x = 0 then 0 else if x = 3 then 0 else 1, rfl, rfl, rfl, rfl⟩
  have cls : ∀ x, x < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by intro x hx; omega
  have hcb : ∀ x, x < 4 → c x < 2 := by
    intro x hx
    rcases cls x hx with h | h | h | h <;> rw [h] <;> omega
  have hRτ : Rb c τ := by
    intro x hx y hy hxy
    have hx' : x = 0 ∨ x = 1 := by
      rcases cls x (hτ.lt hx) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hx) q2
      · exact absurd (h ▸ hx) q3
    have hy' : y = 0 ∨ y = 1 := by
      rcases cls y (hτ.lt hy) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hy) q2
      · exact absurd (h ▸ hy) q3
    rcases hx' with h | h <;> rcases hy' with h' | h' <;> rw [h, h'] at hxy <;> omega
  have hRσ : Rb c σ := by
    intro x hx y hy hxy
    have hx' : x = 2 ∨ x = 3 := by
      rcases cls x (hσ.lt hx) with h | h | h | h
      · exact absurd (h ▸ hx) q0
      · exact absurd (h ▸ hx) q1
      · exact Or.inl h
      · exact Or.inr h
    have hy' : y = 2 ∨ y = 3 := by
      rcases cls y (hσ.lt hy) with h | h | h | h
      · exact absurd (h ▸ hy) q0
      · exact absurd (h ▸ hy) q1
      · exact Or.inl h
      · exact Or.inr h
    rcases hx' with h | h <;> rcases hy' with h' | h' <;> rw [h, h'] at hxy <;> omega
  refine ⟨c, ⟨hcb, hRτ, hRσ, ?_⟩, ?_⟩
  · intro F hF hR
    have col := all_colors hF hcb hR
    have fA : 0 ∈ F ∨ 3 ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col 0 (by omega)
      rcases cls x (hF.lt hx) with h | h | h | h
      · exact Or.inl (h ▸ hx)
      · rw [h] at hxc; omega
      · rw [h] at hxc; omega
      · exact Or.inr (h ▸ hx)
    have fB : ¬ (0 ∈ F ∧ 3 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [c0, c3])
      omega
    have fC : 1 ∈ F ∨ 2 ∈ F := by
      obtain ⟨x, hx, hxc⟩ := col 1 (by omega)
      rcases cls x (hF.lt hx) with h | h | h | h
      · rw [h] at hxc; omega
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
      · rw [h] at hxc; omega
    have fD : ¬ (1 ∈ F ∧ 2 ∈ F) := by
      rintro ⟨a, b⟩
      have := hR _ a _ b (by rw [c1, c2])
      omega
    have hfil : ∀ G : Finset ℕ, F.filter (· < 0) = G.filter (· < 0) := by
      intro G; ext x; simp
    by_cases h0 : 0 ∈ F
    · have h3 : 3 ∉ F := fun h => fB ⟨h0, h⟩
      by_cases h1 : 1 ∈ F
      · have h2 : 2 ∉ F := fun h => fD ⟨h1, h⟩
        left
        exact ext_block (N := 0) hF.1 hτ.1 (hfil τ) ⟨fun _ => p0, fun _ => h0⟩
          ⟨fun _ => p1, fun _ => h1⟩ ⟨fun a => absurd a h2, fun a => absurd a q2⟩
          ⟨fun a => absurd a h3, fun a => absurd a q3⟩
      · exfalso
        have h2 : 2 ∈ F := fC.resolve_left h1
        have e1 : cnt F 1 = 1 := cnt_succ_mem h0
        have e2 : cnt F 2 = cnt F 1 := cnt_succ_not h1
        have e3 : cnt F 3 = cnt F 2 + 1 := cnt_succ_mem h2
        have := hF.par (x := 1) (y := 3) (by omega) (by omega) h1 h3
        omega
    · have h3 : 3 ∈ F := fA.resolve_left h0
      by_cases h1 : 1 ∈ F
      · exfalso
        have h2 : 2 ∉ F := fun h => fD ⟨h1, h⟩
        have e1 : cnt F 1 = 0 := cnt_succ_not h0
        have e2 : cnt F 2 = cnt F 1 + 1 := cnt_succ_mem h1
        have := hF.par (x := 0) (y := 2) (by omega) (by omega) h0 h2
        rw [cnt_zero] at this
        omega
      · have h2 : 2 ∈ F := fC.resolve_left h1
        right
        exact ext_block (N := 0) hF.1 hσ.1 (hfil σ) ⟨fun a => absurd a h0, fun a => absurd a q0⟩
          ⟨fun a => absurd a h1, fun a => absurd a q1⟩ ⟨fun _ => p2, fun _ => h2⟩
          ⟨fun _ => p3, fun _ => h3⟩
  · intro x hx hc
    rcases cls x hx with h | h | h | h
    · have e : sc 4 0 = 1 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨_, b⟩ | ⟨a, _⟩
      · exact q1 b
      · exact q0 a
    · have e : sc 4 1 = 2 := sc_of_lt (by omega)
      rw [h, e, c1, c2]
    · have e : sc 4 2 = 3 := sc_of_lt (by omega)
      rw [h, e] at hc
      exfalso
      rcases hc with ⟨a, _⟩ | ⟨_, b⟩
      · exact q2 a
      · exact q3 b
    · have e : sc 4 3 = 0 := sc_last 3
      rw [h, e, c3, c0]

theorem lemD_cp : ∀ D, Even D → 0 < D → ∀ τ σ : Finset ℕ, CP (2 * D) D τ σ →
    DGoal (2 * D) D τ σ := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD hpos τ σ hcp
    obtain ⟨Do, rfl⟩ : ∃ Do, D = Do + 2 := ⟨D - 2, by obtain ⟨k, hk⟩ := hD; omega⟩
    have hDo : Even Do := by obtain ⟨k, hk⟩ := hD; exact ⟨k - 1, by omega⟩
    have e : 2 * (Do + 2) = 2 * Do + 4 := by omega
    rw [e] at hcp ⊢
    have hτne : τ.Nonempty := by rw [← Finset.card_pos, hcp.τG.card]; omega
    have hσne : σ.Nonempty := by rw [← Finset.card_pos, hcp.σG.card]; omega
    rcases Nat.eq_zero_or_pos Do with rfl | hDopos
    · have hcp' : CP (0 + 4) 2 τ σ := hcp
      obtain ⟨r, hp⟩ := exists_pat ⟨1, rfl⟩ hcp' hτne hσne
      have := lemD_base (hcp'.rotk ⟨1, rfl⟩ r) hp
      exact dgoal_rotk (n := 4) (D := 2) ⟨1, rfl⟩ r hcp'.τG.1 hcp'.σG.1 this
    · have hN : 2 ≤ 2 * Do := by omega
      obtain ⟨r, hr⟩ := exists_pat_ctx (N := 2 * Do) (by omega) hD hcp hτne hσne
      have hcp' := hcp.rotk hD r
      have IH : ∀ τ σ : Finset ℕ, CP (2 * Do) Do τ σ → DGoal (2 * Do) Do τ σ :=
        fun τ σ h => ih Do (by omega) hDo hDopos τ σ h
      apply dgoal_rotk hD r hcp.τG.1 hcp.σG.1
      rcases hr with ⟨hp, hctx⟩ | ⟨hp, hctx⟩
      · exact lemD_step hN rfl hDo hcp' hp hctx IH
      · exact (lemD_step hN rfl hDo hcp'.symm hp hctx IH).symm

/-- **Lemma D.** A complementary pair of Gale facets of `C(2D, D)` (`D` even) admits a colouring
isolating the pair in which every cyclic transition edge is monochromatic. -/
theorem lemD {D : ℕ} (hD : Even D) (hpos : 0 < D) {τ σ : Finset ℕ} (hτ : Gale (2 * D) D τ)
    (hσ : Gale (2 * D) D σ) (hdis : ∀ x, x ∈ τ → x ∉ σ) : DGoal (2 * D) D τ σ := by
  apply lemD_cp D hD hpos τ σ
  refine ⟨hτ, hσ, hdis, ?_⟩
  have hsub : τ ∪ σ ⊆ Finset.range (2 * D) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with h | h
    · exact Finset.mem_range.mpr (hτ.lt h)
    · exact Finset.mem_range.mpr (hσ.lt h)
  have hcard : (τ ∪ σ).card = 2 * D := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hdis), hτ.card, hσ.card]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  intro x hx
  have hx' : x ∈ τ ∪ σ := by rw [heq]; exact Finset.mem_range.mpr hx
  exact Finset.mem_union.mp hx'

end KSS2301

end
