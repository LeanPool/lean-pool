/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.History
public import LeanPool.FactorComparisons.Window

/-!
# Alignment and joint feasibility

A threshold, an alignment level and two compressed divisibility records.
-/

@[expose] public section

namespace FactorBound.PowerTests
noncomputable section

variable {k s : ℕ}

lemma widen {a n L M : ℕ} (hm : 0 < M) (d : L ∣ M) (fit : fits L a n) :
    fits M a n := by
  have h : a%M < M := Nat.mod_lt _ hm
  have e : a%L ≡ a%M [MOD L] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd a d]
  have p := e.add_right (M - a%M)
  rw [Nat.add_sub_of_le h.le] at p
  have ok := (p.dvd_iff (dvd_refl _)).mpr d
  have := Nat.le_of_dvd (show 0 < a%L + (M-a%M) by omega) ok
  unfold fits at *
  omega

/-- Both intervals fit inside their current blocks. -/
def room (k : ℕ) (q : Query) (l : ℕ) : Prop :=
  fits (k^l) (q.pos false) q.len ∧ fits (k^l) (q.pos true) q.len

/-- Last level at which joint feasibility fails, defaulting to zero. -/
def cut (k s : ℕ) (q : Query) : Fin (s + 1) :=
  lastLevel s fun l => ¬ room k q l

/-- Last congruence level of the two starts. -/
def alignment (k s : ℕ) (q : Query) : Fin (s + 1) :=
  lastLevel s fun l => q.pos false % k^l = q.pos true % k^l

lemma cut_eq (hk : 2 ≤ k) (q : Query) {l : ℕ} (lo : 0 < l) (hi : l ≤ s) :
    (cut k s q).val + 1 ≤ l ↔ room k q l := by
  have mono : ∀ i j : ℕ, i ≤ j → ¬ room k q j → ¬ room k q i := by
    intro i j le h v
    have pos : 0 < k^j := Nat.pow_pos (by omega)
    have d := Nat.pow_dvd_pow k le
    exact h ⟨widen pos d v.1, widen pos d v.2⟩
  have e : l ≤ (cut k s q).val ↔ ¬ room k q l := lastLevel_iff mono lo hi
  exact (not_le.symm.trans ((not_congr e).trans not_not))

lemma align_eq (k : ℕ) (q : Query) {l : ℕ} (lo : 0 < l) (hi : l ≤ s) :
    l ≤ (alignment k s q).val ↔ q.pos false % k ^ l = q.pos true % k ^ l :=
  lastLevel_iff (fun _ _ le h => Nat.ModEq.of_dvd (Nat.pow_dvd_pow k le) h) lo hi

/-- A zero flag, two levels and one compressed record per address. -/
abbrev Summary (s : ℕ) := Bool × Fin (s+1) × Fin (s+1) × (Bool → Track s)

/-- All the information about a prefix used for future equality tests. -/
def describe (k s : ℕ) (q : Query) : Summary s :=
  (decide (q.len = 0), alignment k s q, cut k s q,
   fun b => history k s ((cut k s q).val+1) (q.pos b) q.len)

lemma fields {q r : Query} (e : describe k s q = describe k s r) :
    (q.len = 0 ↔ r.len = 0) ∧ alignment k s q = alignment k s r ∧ cut k s q = cut k s r ∧
      ∀ b : Bool, history k s ((cut k s q).val + 1) (q.pos b) q.len =
        history k s ((cut k s r).val + 1) (r.pos b) r.len := by
  simp only [describe, Prod.mk.injEq, decide_eq_decide, funext_iff] at e
  exact e

lemma transfer {q r : Query} (hk : 2 ≤ k) (e : describe k s q = describe k s r)
    {l Q x z : ℕ} (lo : 0 < l) (hi : l ≤ s) (hx : x < Q) (hz : z < Q)
    (hq : room k q l) (hr : room k r l) (b : Bool) :
    avoids (Q * k ^ l) (Q * q.pos b + x) (Q * q.len + z) ↔
      avoids (Q * k ^ l) (Q * r.pos b + x) (Q * r.len + z) := by
  obtain ⟨empty, _, cut_eqn, eq⟩ := fields e
  have start := (cut_eq hk q lo hi).mpr hq
  have size (u : Query) (h : room k u l) : u.len ≤ k^((cut k s u).val+1) := by
    have st := (cut_eq hk u lo hi).mpr h
    have possible := ((cut_eq hk u (Nat.succ_pos _) (st.trans hi)).mp le_rfl).1
    exact (Nat.le_add_left _ _).trans possible
  have ok (u : Query) (h : room k u l) : fits (k^l) (u.pos b) u.len := by
    cases b
    · exact h.1
    · exact h.2
  have big : 2 ≤ k^l := Nat.one_lt_pow (by omega) hk
  apply window big hx hz (ok q hq) (ok r hr) empty
  have capped := size r hr
  specialize eq b
  rw [←cut_eqn] at capped eq
  exact recover_history hk (Nat.succ_pos _) start hi (size q hq) capped eq

end
end FactorBound.PowerTests
