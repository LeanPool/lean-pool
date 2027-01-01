/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnOA

/-! # The part of Dudko-Lyubich that is used, stated without tuning data

`renPeriods c` (`MLC/Reduction.lean`) is the set of the periods of the simple renormalizations of
`f_c`; `Tun.Po n t t' r` says that `r` is the root of a copy of period `n`, with parameter rays `t
< t'`; `Tun.Co n t t' r` is Milnor's small copy
`P * M` [Mil00b, Section 8]; the copy is a satellite copy iff `t`, `t'` are on one orbit under
doubling (`LitRen.SameOrb`; [Mil00b, Lemma 2.7, Remark 6.4]).

* `SatFrom N c`: all small copies of period `≥ N` around `c` are satellite copies;
* `FeigFrom N b R`: from `N` on, the next element of `R` is at most `b` times larger;
* `SameCopies c c'`: `c'` is in every small copy that contains `c`;
* **`DLSat b`**: `M` is locally connected at `c` if `c` is infinitely renormalizable and from some
  period on all renormalizations are satellite with relative periods `≤ b`. This is a part of
  [Dudko-Lyubich 2026, Theorem B]: `dlSat_of_hDL`;
* **`DLFib b`**: if all renormalizations of `f_c` are satellite with relative periods `≤ b`, then
  `c` is the only point in all small copies around `c`. Not derived here from Theorem B. It is
  what a priori bounds should give.

`Wr.dich`: outside this case a parameter is alone in its small copies. -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC.Wr
open MLC.Tun (Po Co Tuned)
open MLC.LitRen (SameOrb)
open MLC.Tn (Sys TT)

/-- all small copies of period `≥ N` around `c` are satellite copies -/
def SatFrom (N : ℕ) (c : ℂ) : Prop :=
  ∀ n t t' r, N ≤ n → Po n t t' r → c ∈ Co n t t' r → SameOrb t t'

/-- from `N` on, the next element of `R` is at most `b` times larger -/
def FeigFrom (N b : ℕ) (R : Set ℕ) : Prop := ∀ m ∈ R, N ≤ m → ∃ m' ∈ R, m < m' ∧ m' ≤ b * m

/-- `c'` is in every small copy that contains `c` -/
def SameCopies (c c' : ℂ) : Prop := ∀ n t t' r, Po n t t' r → c ∈ Co n t t' r → c' ∈ Co n t t' r

/--
**Dudko-Lyubich for eventually satellite combinatorics with relative periods `≤ b`.** ACCEPTED: a
part of [Dudko-Lyubich 2026, Theorem B], see `dlSat_of_hDL`.
-/
def DLSat (b : ℕ) : Prop :=
  ∀ (c : M) (N : ℕ),
    (renPeriods c).Infinite → SatFrom N c → FeigFrom N b (renPeriods c) → LCAt c

/-- **Rigidity of satellite nests with relative periods `≤ b`.** -/
def DLFib (b : ℕ) : Prop :=
  ∀ c c' : M, SatFrom 0 c → TuningData.FeigType (renPeriods c) b → SameCopies c c' → c' = c

/-! ## 1. Comparison with Theorem B -/

lemma feigType_of_from {R : Set ℕ} {N b : ℕ} (hR : R.Infinite) (h1 : ∀ m ∈ R, 1 ≤ m)
    (h : FeigFrom N b R) : ∃ b', TuningData.FeigType R b' :=
  by
  obtain ⟨m₀, hm₀, hN⟩ := hR.exists_gt (N + 1)
  refine ⟨max b m₀, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by rcases hm with rfl | hm; exacts [le_rfl, h1 m hm]
  rcases lt_or_ge m (N + 1) with hlt | hge
  · exact
      ⟨m₀, hm₀, by omega, (le_max_right b m₀).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  · rcases hm with rfl | hm
    · exact
        ⟨m₀, hm₀, by omega,
          (le_max_right b m₀).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
    · obtain ⟨m', h2, h3, h4⟩ := h m hm (by omega)
      exact ⟨m', h2, h3, h4.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

/-- **`DLSat` is a part of Theorem B.** -/
theorem dlSat_of_hDL (h : ∀ (c : M) b, TuningData.FeigType (renPeriods c) b → LCAt c)
    (b : ℕ) : DLSat b := fun c N h1 _ h3 =>
  by
  obtain ⟨b', hb'⟩ := feigType_of_from h1 (fun _ hm => hm.1.le) h3
  exact h c b' hb'

/-- `DLSat` is true if `M` is locally connected: a refutation of `DLSat b` would refute MLC -/
theorem dlSat_of_mlc (h : LocallyConnectedSpace M) (b : ℕ) : DLSat b := fun c _ _ _ _ U hU => by
  obtain ⟨V, ⟨h1, h2, h3⟩, h4⟩ := (h.open_connected_basis c).mem_iff.1 hU
  exact ⟨V, h1.mem_nhds h2, h4, h3⟩

/-! ## 2. Milnor's copies are the levels -/

lemma lvl_mono {T : TuningData} (l : ℕ → T.P) : StrictMono (T.lvlPeriod l) :=
  strictMono_nat_of_lt_succ (T.lvlPeriod_lt l)

section
variable {T : TuningData} {a a' : T.P → ℝ} (S : Sys T a a') (hT : Tun.DHT) (L : Lit.LitRen T)
include S hT L

/-- every small copy of Milnor is the copy of a word -/
theorem word_of {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Po n t t' r) :
    ∃ w i,
      n = T.wordPeriod (w ++ [i]) ∧
        Co n t t' r = Subtype.val '' T.copy (w ++ [i]) ∧ (SameOrb t t' ↔ T.satellite i) :=
  by
  obtain ⟨τ, ht⟩ := hT _ _ _ _ P
  have hn := Tn.npos P
  have h0 :=
    Tn.hres_center hn
      (ht.cls ⟨0, zero_mem_M⟩
        (Or.inl fun e => by have h1 : (0 : ℂ) = 1 / 4 := congrArg Subtype.val e; norm_num at h1))
  have hc : ((τ ⟨0, zero_mem_M⟩ : M) : ℂ) ∈ Co n t t' r := by
    rw [← ht.img]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  obtain ⟨u, y, h1, h2, h3⟩ := Lit.ren_copy L (Tn.renorm_off P hc (Tn.center_ne hn h0 P))
  obtain ⟨w, i, rfl⟩ : ∃ w i, u = w ++ [i] := ⟨_, _, (List.dropLast_append_getLast h1).symm⟩
  obtain ⟨s, s', P', h', h4⟩ := S.word hT w i
  rw [h2] at P' h'
  have hc' : ((τ ⟨0, zero_mem_M⟩ : M) : ℂ) ∈ Co n s s' (T.root (w ++ [i])) := by
    rw [← h'.img, ← h3]; exact ⟨_, ⟨y, rfl⟩, rfl⟩
  obtain ⟨-, -, h5⟩ := Tn.nest _ _ _ _ _ _ _ _ P P' ⟨_, hc, hc'⟩ le_rfl
  obtain ⟨rfl, rfl, rfl⟩ := h5 rfl
  exact ⟨w, i, h2.symm, h'.img.symm, h4⟩

/-- the small copies around `c` are its levels -/
theorem level_of {c : M} {l : ℕ → T.P} (hl : T.Itin c l) {n : ℕ} {t t' : ℝ} {r : ℂ}
    (P : Po n t t' r) (hc : (c : ℂ) ∈ Co n t t' r) :
    ∃ k,
      n = T.lvlPeriod l (k + 1) ∧
        Co n t t' r = Subtype.val '' T.copy (T.pre l (k + 1)) ∧
          (SameOrb t t' ↔ T.satellite (l k)) :=
  by
  obtain ⟨w, i, h1, h2, h3⟩ := word_of S hT L P
  rw [h2] at hc
  have hc' : c ∈ T.copy (w ++ [i]) := by obtain ⟨x, hx, e⟩ := hc; rwa [← Subtype.ext e]
  have e : w ++ [i] = T.pre l (w.length + 1) :=
    by
    have hlen : (w ++ [i]).length = (T.pre l (w.length + 1)).length := by simp
    rcases T.prefix_or_prefix hc' (hl (w.length + 1)) with h | h
    · exact h.eq_of_length hlen
    · exact (h.eq_of_length hlen.symm).symm
  have hp : T.pre l (w.length + 1) = T.pre l w.length ++ [l w.length] := by
    simp [TuningData.pre, List.range_succ]
  have hi : i = l w.length :=
    by
    have := (List.append_inj' (e.trans hp) rfl).2
    simpa using this
  exact ⟨w.length, by rw [h1, e, Lit.lvl_eq], by rw [h2, e], by rw [h3, hi]⟩

omit L in
/-- the levels are small copies -/
theorem copy_of (l : ℕ → T.P) (k : ℕ) :
    ∃ t t' r,
      Po (T.lvlPeriod l (k + 1)) t t' r ∧
        Co (T.lvlPeriod l (k + 1)) t t' r = Subtype.val '' T.copy (T.pre l (k + 1)) ∧
          (SameOrb t t' ↔ T.satellite (l k)) :=
  by
  obtain ⟨s, s', P, h, h1⟩ := S.word hT (T.pre l k) (l k)
  have hp : T.pre l (k + 1) = T.pre l k ++ [l k] := by
    simp [TuningData.pre, List.range_succ]
  rw [← hp, ← Lit.lvl_eq] at P h
  exact ⟨s, s', _, P, h.img.symm, h1⟩

theorem sameCopies_iff {c c' : M} {l : ℕ → T.P} (hl : T.Itin c l) :
    SameCopies c c' ↔ T.Itin c' l := by
  constructor
  · intro h n
    cases n with
    | zero => exact ⟨c', rfl⟩
    | succ k =>
      obtain ⟨t, t', r, P, h1, -⟩ := copy_of S hT l k
      have h2 := h _ _ _ _ P (by rw [h1]; exact mem_image_of_mem _ (hl (k + 1)))
      rw [h1] at h2
      obtain ⟨x, hx, e⟩ := h2
      rwa [← Subtype.ext e]
  · intro h n t t' r P hc
    obtain ⟨k, -, h2, -⟩ := level_of S hT L hl P hc
    rw [h2]; exact mem_image_of_mem _ (h (k + 1))

theorem satFrom_of {c : M} {l : ℕ → T.P} (hl : T.Itin c l) {r : ℕ}
    (h : ∀ n, r ≤ n → T.satellite (l n)) : SatFrom (T.lvlPeriod l r + 1) c :=
  fun n t t' u hn P hc =>
  by
  obtain ⟨k, rfl, -, h3⟩ := level_of S hT L hl P hc
  exact h3.2 (h k (Nat.lt_succ_iff.1 ((lvl_mono l).lt_iff_lt.1 (Nat.lt_of_succ_le hn))))

theorem satFrom_zero {c : M} {l : ℕ → T.P} (hl : T.Itin c l) (h : ∀ n, T.satellite (l n)) :
    SatFrom 0 c := fun n t t' u _ P hc =>
  by
  obtain ⟨k, -, -, h3⟩ := level_of S hT L hl P hc
  exact h3.2 (h k)

omit S hT in
theorem infRen_of {c : M} (h : (renPeriods c).Infinite) : T.InfRen c := fun hfin =>
  h
    ((hfin.image T.wordPeriod).subset fun p hp =>
      by
      obtain ⟨u, y, -, h1, h2⟩ := Lit.ren_copy L hp
      exact ⟨u, ⟨y, Subtype.ext h2⟩, h1⟩)

end

theorem feigFrom_of {T : TuningData} {l : ℕ → T.P} {R : Set ℕ} {b r : ℕ}
    (hR : ∀ n, 1 ≤ n → T.lvlPeriod l n ∈ R) (hb : ∀ n, r ≤ n → T.period (l n) ≤ b) :
    FeigFrom (T.lvlPeriod l r) b R := by
  intro m _ hm
  have hmono := lvl_mono l
  have hex : ∃ n, m < T.lvlPeriod l n :=
    ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) (hmono.id_le _)⟩
  classical
  obtain ⟨n, hn, hmin⟩ : ∃ n, m < T.lvlPeriod l n ∧ ∀ k < n, T.lvlPeriod l k ≤ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_lt.1 (Nat.find_min hex hk)⟩
  have hrn : r < n := hmono.lt_iff_lt.1 (hm.trans_lt hn)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨_, hR (k + 1) (by omega), hn, ?_⟩
  rw [T.lvlPeriod_succ, mul_comm]
  exact Nat.mul_le_mul (hb k (by omega)) (hmin k (Nat.lt_succ_self k))

/-! ## 3. Outside the satellite case with small relative periods -/

lemma shift {T : TuningData} {l : ℕ → T.P} (s : ℕ) {c' : M} (hc' : T.Itin c' l) :
    ∃ d, T.comp (T.pre l s) d = c' ∧ T.Itin d fun k => l (s + k) :=
  by
  obtain ⟨d, hd⟩ := hc' s
  refine ⟨d, hd, fun n => ?_⟩
  obtain ⟨x, hx⟩ := hc' (s + n)
  rw [T.pre_add, T.comp_append] at hx
  exact ⟨x, T.comp_injective _ (hx.trans hd.symm)⟩

/-! ## 4. The reduction -/

/-! ## 5. The hypotheses are not empty -/

end MLC.Wr
