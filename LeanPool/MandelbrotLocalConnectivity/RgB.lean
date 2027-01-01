/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgA
public import LeanPool.MandelbrotLocalConnectivity.TnOB

/-! # Nested satellite levels, II: two levels

Paper proof: `notes-review/AL-proof.md`, 3.1.
* `Lv.deeper`: for `n < m` the base point `v` of the level of period `m` is in the sector of the
  level of period `n`, and not conversely; `sec_sub`: the sectors are nested; `no_orb`: no point
  of the orbit of `y` is in the inner sector;
* `Lv.in_strip`: `f^j(v)` is in the strip `j % n`;
* `Lv.co_of_per`: if `v` has period `d`, `2 ≤ d < m`, then `c` is in a copy of period `d`;
* `Lv.per_eq`, `Lv.per_one`: **(J1)**: if there is no level between, `v` has period `n`. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c y y' v v' : ℂ} {n m : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}

namespace Lv

/-- a ray that lands in a strip is in the strip -/
lemma ray_strip (L : Lv c n t t' y y' K) {i : ℕ} (hi : i ≤ n) {p : ℂ} {θ : ℝ}
    (hp : p ∈ fill c) (h : p ∈ Sp c n t t' y y' i) (hl : Ld (Rb c) θ p) :
    ry (Rb c) p θ ⊆ Sp c n t t' y y' i :=
  by
  have X := L.dyn
  have h1 : p ≠ (f c)^[i] y := fun e =>
    disjoint_left.1 (L.star_strip hi (L.ld_u i)) h (Or.inl e)
  have h2 : p ≠ (f c)^[i] y' := fun e =>
    by
    obtain ⟨z, hz, rfl⟩ := h
    have h3 := L.maps hz
    have h4 := congrArg (f c)^[n - i] e
    rw [iter_add, iter_add, Nat.sub_add_cancel hi, L.map'] at h4
    rw [h4] at h3; exact y_not h3
  have hy := X.mem_iter L.A.C.mem i
  have hy' := X.mem_iter (L.A.land_K L.A.l₃) i
  refine
    L.strip_sub (X.ry_conn hl) ⟨p, Or.inl rfl, h⟩ (X.ry_disj hp hy hl (L.ld_u i) h1)
      (X.ry_disj hp hy hl (X.ld_iter L.A.C.land' i) h1)
      (X.ry_disj hp hy' hl (X.ld_iter L.A.l₃ i) h2)
      (X.ry_disj hp hy' hl (X.ld_iter L.A.l₄ i) h2)

variable (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂)
include L L₂

theorem deeper (h : n < m) : v ∈ Sec (Rb c) y t t' ∧ v ∈ K ∧ y ∉ Sec (Rb c) v s s' := by
  have key : y ∈ Sec (Rb c) v s s' → y ∈ K₂ → False := fun h1 h2 => by
    have := Nat.le_of_dvd L.hn (L₂.deep _ _ _ _ L.A.C h1 h2).dvd
    omega
  rcases Tn.tri L.hc L.I L₂.I with h1 | ⟨h1, h2, -, h3⟩ | ⟨h1, -, -, h2⟩
  · omega
  · exact ⟨h1, h3, fun h4 => lt_asymm h2.1 (Tn.angs_in L.hc L₂.A.C L.A.C h4).1.1⟩
  · exact (key h1 h2).elim

lemma sec_sub (h : n < m) : Sec (Rb c) v s s' ⊆ Sec (Rb c) y t t' :=
  Tn.sub_sec L.hc L₂.A.C L.A.C (L.deeper L₂ h).2.2

/-- **no center in the sector** -/
theorem no_orb (h : n < m) (j : ℕ) : (f c)^[j] y ∉ Sec (Rb c) v s s' := fun h1 =>
  L.orb_not j (L.sec_sub L₂ h h1)

lemma isDeep (h : n < m) : Tn.Deep n t t' m s s' :=
  L.deep _ _ _ _ L₂.A.C (L.deeper L₂ h).1 (L.deeper L₂ h).2.1

/-- the two orbits are disjoint -/
lemma orb_ne (h : n < m) (i j : ℕ) : (f c)^[i] v ≠ (f c)^[j] y := fun e => by
  have h1 := congrArg (f c)^[m * i - i] e
  rw [iter_add, iter_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i L₂.hn), L₂.fix_mul] at h1
  exact L.orb_not _ (h1 ▸ (L.deeper L₂ h).1)

/-- **the orbit of `v` runs through the strips** -/
theorem in_strip (h : n < m) (j : ℕ) : (f c)^[j] v ∈ Sp c n t t' y y' (j % n) :=
  by
  obtain ⟨α, Q⟩ := L.Q
  refine ⟨(f c)^[n * (j / n)] v, ?_, by rw [iter_add, Nat.mod_add_div]⟩
  have h1 : (f c)^[n * (j / n)] v ∈ K := by
    rw [Function.iterate_mul]
    exact (L.I.maps.iterate _) (L.deeper L₂ h).2.1
  have h2 := h1; rw [L.kf] at h2
  rcases L.dyn.closure_K L.A.C Q (L.I.sub h1) (h2.2 0) with h3 | h3 | h3
  · exact h3
  · exact absurd h3 (L.orb_ne L₂ h _ 0)
  · refine absurd (congrArg (f c)^[n] h3) ?_
    rw [L.map', iter_add]; exact L.orb_ne L₂ h _ 0

omit L in
/-- a base point of smaller period gives a copy of that period -/
theorem co_of_per {d : ℕ} (hd : Function.minimalPeriod (f c) v = d) (h2 : 2 ≤ d)
    (hm : d < m) : ∃ a a' u, Po d a a' u ∧ c ∈ Co d a a' u :=
  by
  have hc := L₂.hc
  have X := L₂.dyn
  have C := L₂.A.C
  have hd0 : 0 < d := by omega
  have hdm : d ∣ m := by rw [← hd]; exact Function.IsPeriodicPt.minimalPeriod_dvd C.fix
  have hdv : (f c)^[d] v = v := by rw [← hd]; exact Function.iterate_minimalPeriod
  have hs : Simple c d := fun z hz h1 =>
    by
    have := Fbr.ren_repels L₂.ren hd0 hm hz
    rw [h1, norm_one] at this; exact lt_irrefl _ this
  have hno : ∀ θ : ℝ, (∃ k : ℤ, 2 ^ d * θ = θ + k) → ¬Pseudo.Lands Rb c θ v :=
    fun θ ⟨a, ha⟩ hθ =>
    by
    have h1 : ∃ k : ℤ, 2 ^ d * s = s + k :=
      by
      rcases Tn.hyps.port.cases c hc v d s hd0 hd ⟨m, C.hn, C.perAng⟩ C.land with ⟨h2, -⟩ |
        h2
      · exact h2 s C.land
      · obtain ⟨j, k, hk⟩ := orb_symm C.hn C.per (h2 θ hθ)
        refine ⟨2 ^ j * a + 2 ^ d * k - k, ?_⟩
        push_cast
        linear_combination (2 ^ d - 1 : ℝ) * hk + (2 : ℝ) ^ j * ha
    obtain ⟨k, hk⟩ := h1
    exact C.exact d hd0 hm k hk
  obtain ⟨a, α, i, ⟨y₂, a', y₂', U', U, e', D⟩, hi⟩ := Tn.hyps.exists_sector hc h2 hs hd hno
  have C₂ := D.crit; have Q := D.pull
  have hy₂ : y₂ ∉ K₂ := fun h => by
    obtain ⟨q, rfl⟩ := hdm
    have h1 := L₂.I.fix y₂ a (LitRen.fix_mul C₂.per q) C₂.land h
    exact hno a C₂.per (h1 ▸ C₂.land)
  have hvS : v ∈ Sec (Rb c) y₂ a a' :=
    Tn.in_sec hc C₂ L₂.I.conn (fun z hz => ⟨L₂.I.sub hz, fun h => hy₂ (h ▸ hz)⟩) L₂.I.cmem
      C₂.crit L₂.I.ymem
  have hα : v = α := by
    have h1 : Function.IsPeriodicPt (f c) d α := Q.αfix
    rw [← h1.iterate_mod_apply] at hi
    by_contra h2
    refine
      X.off Tn.hyps.jan C₂ Q (i := i % d)
        (Nat.pos_of_ne_zero fun h => h2 (by rw [hi, h]; rfl)) (Nat.mod_lt _ hd0) ?_
    rw [← hi]; exact hvS
  set A : ℕ → Set ℂ := fun k => (f c)^[d * k] '' K₂
  have hvA : ∀ k, v ∈ A k := fun k =>
    ⟨v, L₂.I.ymem, by rw [Function.iterate_mul]; exact Function.iterate_fixed hdv k⟩
  have hAK : ∀ k, ∀ z ∈ A k, z ∈ fill c ∧ z ≠ y₂ :=
    by
    rintro k _ ⟨w, hw, rfl⟩
    refine ⟨X.mem_iter (L₂.I.sub hw) _, fun h => hy₂ ?_⟩
    have h1 : (f c)^[m * (d * k)] w ∈ K₂ := by
      rw [Function.iterate_mul]
      exact (L₂.I.maps.iterate _) hw
    have h3 : m * (d * k) = d * (k * (m - 1)) + d * k :=
      by
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [h3, Function.iterate_add_apply, h, Function.iterate_mul,
      Function.iterate_fixed C₂.fix] at h1
    exact h1
  have hAc : ∀ k, IsPreconnected (A k) := fun k =>
    L₂.I.conn.image _ (Pseudo.f_iter_diff c _).continuous.continuousOn
  have hAU : ∀ k, A k ⊆ U := fun k z hz =>
    D.sub ⟨subset_closure (Tn.in_sec hc C₂ (hAc k) (hAK k) (hvA k) hvS hz), (hAK k z hz).1⟩
  have hA' : ∀ k, A k ⊆ U' := fun k =>
    by
    refine D.ql.conn (Pseudo.f_iter_diff c d).continuous (hAc k) ?_ ⟨v, hvA k, hα ▸ D.αmem⟩
    rintro _ ⟨w, hw, rfl⟩
    refine hAU (k + 1) ⟨w, hw, ?_⟩
    rw [← Function.iterate_add_apply]; congr 1; ring
  have hK : c ∈ Kf (f c)^[d] U' := fun k =>
    hA' k ⟨c, L₂.I.cmem, by rw [Function.iterate_mul]⟩
  rw [D.Kf] at hK
  obtain ⟨u, P, h⟩ := Tn.co_of_data hc D hK.2
  exact ⟨a, a', u, P, h⟩

omit L in
lemma per_lt (hs : SameOrb s s') : Function.minimalPeriod (f c) v < m :=
  lt_of_le_of_ne (Function.IsPeriodicPt.minimalPeriod_le L₂.hn L₂.A.C.fix) fun h =>
    not_same L₂.dyn L₂.A.C h hs

omit L in
lemma per_pos : 0 < Function.minimalPeriod (f c) v :=
  Function.IsPeriodicPt.minimalPeriod_pos L₂.hn L₂.A.C.fix

omit L in
/-- (J1) for the first level -/
theorem per_one (hs : SameOrb s s')
    (h : ∀ d a a' u, 1 < d → d < m → Po d a a' u → c ∉ Co d a a' u) :
    Function.minimalPeriod (f c) v = 1 :=
  by
  have h1 := L₂.per_lt hs
  have h2 := L₂.per_pos
  by_contra h3
  obtain ⟨a, a', u, P, h4⟩ := L₂.co_of_per rfl (by omega) h1
  exact h _ _ _ _ (by omega) h1 P h4

/-- **(J1)**: `v` has period `n` -/
theorem per_eq (hnm : n < m) (hs : SameOrb s s')
    (h : ∀ d a a' u, n < d → d < m → Po d a a' u → c ∉ Co d a a' u) :
    Function.minimalPeriod (f c) v = n :=
  by
  have h1 := L₂.per_lt hs
  have h2 := L₂.per_pos
  have hn := L.two
  rcases lt_trichotomy (Function.minimalPeriod (f c) v) n with h3 | h3 | h3
  · exfalso
    have h4 := L.in_strip L₂ hnm 0
    have h5 := L.in_strip L₂ hnm (Function.minimalPeriod (f c) v)
    rw [Function.iterate_minimalPeriod, Nat.mod_eq_of_lt h3] at h5
    exact
      disjoint_left.1
        (L.strip_disj (by rw [Nat.zero_mod]; omega) (by rw [Nat.zero_mod]; omega) h3) h4 h5
  · exact h3
  · obtain ⟨a, a', u, P, h4⟩ := L₂.co_of_per rfl (by omega) h1
    exact absurd h4 (h _ _ _ _ h3 h1 P)

end Lv
end MLC.Rg
