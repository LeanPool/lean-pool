/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtW

/-! # Bushes in the normal form: two levels of bushes, in the plane

Package B6 of `notes-review/PartB-blueprint.md`, the table of `Ptl` (section 4). A chain with
levels `N`, `N + 1`; `p = n (N-1)`, `m = n N = p q`. The bush `i`, `1 ≤ i ≤ p`, of level `N` is
the union of the petals
`Qp j = f^(i + p j) (Kn c m)`, `j : ZMod q`; `Yp j` is the bush of level `N + 1` in `Qp j`. The
critical petal is `j = -1`: `f^(p-i)` takes it to `Kn c m`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.CoverFacts MLC.Fl
open MLC.FinOrb (Gr Gr_nonneg)
open MLC.Delay (Om mem_Om isOpen_Om)
open MLC.Rg (Bsh lvl_facts mem_bsh mem_bsh' bsh_cont bsh_disj bsh_img bsh_zero bsh_mod
  lit_eq bsh_sub cusp_off chain_pred lit_meet image_mod)
open MLC.Tun (Kn)
open MLC.Nc (Chain)
open MLC.PBw (Lit)

noncomputable section
namespace MLC.Pt

/-- the index of the petal `j` -/
def kap (p i : ℕ) {q : ℕ} (j : ZMod q) : ℕ := i + p * j.val

section kap
variable {p i q : ℕ} [NeZero q]

omit [NeZero q] in
lemma kap_cast (l : ℕ) : kap p i (l : ZMod q) ≡ i + p * l [MOD p * q] := by
  refine Nat.ModEq.add_left _ (Nat.ModEq.mul_left' _ ?_)
  rw [ZMod.val_natCast]; exact Nat.mod_modEq _ _

lemma kap_succ (j : ZMod q) : kap p i (j + 1) ≡ kap p i j + p [MOD p * q] := by
  have h := kap_cast (p := p) (i := i) (q := q) (j.val + 1)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h
  rwa [mul_add, mul_one, ← add_assoc] at h

omit [NeZero q] in
lemma kap_mod (j : ZMod q) : kap p i j % p = i % p := by simp [kap]

lemma kap_inj (hp : 0 < p) {j l : ZMod q} (h : kap p i j ≡ kap p i l [MOD p * q]) : j = l := by
  have h1 : p * j.val ≡ p * l.val [MOD p * q] := Nat.ModEq.add_left_cancel' i h
  have h2 := Nat.ModEq.mul_left_cancel' hp.ne' h1
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  simpa using h3

lemma kap_surj (hp : 0 < p) {l : ℕ} (h : l % p = i % p) :
    ∃ j : ZMod q, kap p i j ≡ l [MOD p * q] :=
  by
  have hq : 0 < q := NeZero.pos q
  have hm : 0 < p * q := Nat.mul_pos hp hq
  have h1 : i ≤ l + p * q * i := (Nat.le_mul_of_pos_left i hm).trans (Nat.le_add_left _ _)
  have h2 : i ≡ l + p * q * i [MOD p] :=
    by
    have : l + p * q * i ≡ l + 0 [MOD p] :=
      Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 ⟨q * i, by ring⟩)
    exact (this.trans (by rw [add_zero]; exact h)).symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h1).1 h2
  refine ⟨(k : ZMod q), (kap_cast k).trans ?_⟩
  rw [← hk, Nat.add_sub_cancel' h1]
  have : l + p * q * i ≡ l + 0 [MOD p * q] :=
    Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 ⟨i, rfl⟩)
  exact this

lemma kap_neg (hi : i ≤ p) : kap p i (-1 : ZMod q) + (p - i) ≡ 0 [MOD p * q] := by
  have h := kap_succ (p := p) (i := i) (-1 : ZMod q)
  rw [neg_add_cancel] at h
  have h0 : kap p i (0 : ZMod q) = i := by simp [kap]
  rw [h0] at h
  have h1 : (kap p i (-1 : ZMod q) + (p - i)) + i ≡ 0 + i [MOD p * q] := by
    rw [add_assoc, Nat.sub_add_cancel hi, zero_add]; exact h.symm
  exact Nat.ModEq.add_right_cancel' i h1
end kap

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- the petals of the bush `i` -/
def Qp (c : ℂ) (p m i : ℕ) {q : ℕ} (j : ZMod q) : Set ℂ := (f c)^[kap p i j] '' Kn c m
/-- the bushes of the next level in the bush `i` -/
def Yp (c : ℂ) (p m m' i : ℕ) {q : ℕ} (j : ZMod q) : Set ℂ := Bsh c m m' (kap p i j)

section chain
variable (C : Chain c (N + 1) n t t' ρ y) (hN : 1 ≤ N)
include C hN

lemma pred' : Chain c N n t t' ρ y := chain_pred C (by omega)

variable {i q : ℕ} [NeZero q] (hq : n N = n (N - 1) * q)
include hq

omit [NeZero q] hq in
lemma qp_eq {k l : ℕ} (h : k ≡ l [MOD n N]) :
    (f c)^[k] '' Kn c (n N) = (f c)^[l] '' Kn c (n N) :=
  by
  obtain ⟨-, -, -, ⟨K, T⟩, -⟩ := lvl_facts (pred' C hN)
  rw [image_mod T.cyc k, h, ← image_mod T.cyc]

lemma two_le_q : 2 ≤ q := by
  have h := (C.lt (N - 1) (by omega)).1
  rw [Nat.sub_add_cancel hN, hq] at h
  by_contra! h2
  interval_cases q <;> omega

omit hN in
lemma yp_step (j : ZMod q) :
    (f c)^[n (N - 1)] '' Yp c (n (N - 1)) (n N) (n (N + 1)) i j =
      Yp c (n (N - 1)) (n N) (n (N + 1)) i (j + 1) :=
  by
  have := bsh_iter C (kap (n (N - 1)) i j) (n (N - 1))
  exact
    this.trans
      (bsh_congr
        (by have h := kap_succ (p := n (N - 1)) (i := i) j; rw [← hq] at h; exact h.symm))

lemma qp_step (j : ZMod q) :
    (f c)^[n (N - 1)] '' Qp c (n (N - 1)) (n N) i j = Qp c (n (N - 1)) (n N) i (j + 1) :=
  by
  rw [Qp, ← image_comp, ← Function.iterate_add, add_comm]
  exact
    qp_eq C hN
      (by have h := kap_succ (p := n (N - 1)) (i := i) j; rw [← hq] at h; exact h.symm)

omit [NeZero q] hq in
lemma yp_sub (j : ZMod q) : Yp c (n (N - 1)) (n N) (n (N + 1)) i j ⊆ Qp c (n (N - 1)) (n N) i j :=
  (bsh_sub C (by omega) _).trans (qp_eq C hN (Nat.mod_modEq _ _)).subset

omit [NeZero q] hq in
lemma qp_sub (j : ZMod q) : Qp c (n (N - 1)) (n N) i j ⊆ Bsh c (n (N - 1)) (n N) i :=
  fun _ hz => (mem_bsh' (pred' C hN)).2 ⟨_, kap_mod j, hz⟩

lemma yp_disj {j l : ZMod q} (h : j ≠ l) :
    Disjoint (Yp c (n (N - 1)) (n N) (n (N + 1)) i j)
      (Yp c (n (N - 1)) (n N) (n (N + 1)) i l) :=
  bsh_disj C fun e => h (kap_inj (p_pos (pred' C hN)) (by rw [← hq]; exact e))

omit hN [NeZero q] hq in
lemma yp_lit (j : ZMod q) : Yp c (n (N - 1)) (n N) (n (N + 1)) i j ⊆ Lit c (n (N + 1)) :=
  bsh_lit C _

omit hN [NeZero q] hq in
lemma yp_c (j : ZMod q) : Cont (Yp c (n (N - 1)) (n N) (n (N + 1)) i j) := bsh_c C _

omit [NeZero q] hq in
lemma cu_qp (j : ZMod q) : cu c (n N) (y N) i ∈ Qp c (n (N - 1)) (n N) i j := by
  rw [cu_eq (pred' C hN) (kap_mod (p := n (N - 1)) (i := i) j).symm]
  exact mem_image_of_mem _ (lvl_facts (pred' C hN)).2.2.2.2.1

omit [NeZero q] hq in
lemma cu_off (k : ℕ) : cu c (n N) (y N) k ∉ Lit c (n (N + 1)) := fun h => by
  obtain ⟨l, -, h⟩ := (lit_iff C).1 h
  obtain ⟨l', -, h⟩ := mem_bsh.1 h
  rw [cu, ← Function.iterate_add_apply] at h
  exact cusp_off C (by omega) _ _ h

omit [NeZero q] hq in
lemma qp_c (j : ZMod q) : Cont (Qp c (n (N - 1)) (n N) i j) :=
  by
  obtain ⟨-, -, hm, ⟨K, T⟩, -⟩ := lvl_facts (pred' C hN)
  have e : Qp c (n (N - 1)) (n N) i j = (f c)^[kap (n (N - 1)) i j % n N] '' Kn c (n N) :=
    image_mod T.cyc _
  exact
    ⟨T.cpt_i _, T.conn_i _, by rw [e]; exact T.full_i (Nat.mod_lt _ hm),
      (yp_c C j).ntr.mono (yp_sub C hN j)⟩

lemma qp_meet {j l : ZMod q} (h : j ≠ l) :
    Qp c (n (N - 1)) (n N) i j ∩ Qp c (n (N - 1)) (n N) i l ⊆ {cu c (n N) (y N) i} :=
  by
  have C' := pred' C hN
  have hp := p_pos C'
  obtain ⟨-, -, hm, -⟩ := lvl_facts C'
  rintro z ⟨h1, h2⟩
  have e :
    ∀ j : ZMod q,
      Qp c (n (N - 1)) (n N) i j = (f c)^[kap (n (N - 1)) i j % n N] '' Kn c (n N) :=
    fun j => qp_eq C hN (Nat.mod_modEq _ _).symm
  rw [e] at h1 h2
  obtain ⟨-, h3⟩ :=
    lit_meet C' (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (fun e' => h (kap_inj hp (by rw [← hq]; exact e'))) h1 h2
  have h4 : z = cu c (n N) (y N) (kap (n (N - 1)) i j % n N) := h3
  rw [mem_singleton_iff, h4]
  exact cu_eq C' (by rw [hq, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), kap_mod])

/-- the little sets of level `N + 1` in the bush `i` are in the `Yp j` -/
lemma lit_yp {z : ℂ} (h1 : z ∈ Lit c (n (N + 1))) (h2 : z ∈ Bsh c (n (N - 1)) (n N) i) :
    ∃ j : ZMod q, z ∈ Yp c (n (N - 1)) (n N) (n (N + 1)) i j :=
  by
  have C' := pred' C hN
  obtain ⟨l, -, h⟩ := (lit_iff C).1 h1
  have h3 := bsh_sub C (by omega) l h
  have h4 : z ∈ Bsh c (n (N - 1)) (n N) (l % n N) := (mem_bsh' C').2 ⟨_, rfl, h3⟩
  have h5 := (bsh_mem C' h4).1 h2
  rw [hq, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h5
  obtain ⟨j, hj⟩ := kap_surj (q := q) (p_pos C') h5
  exact ⟨j, (bsh_congr (by rw [← hq] at hj; exact hj)).symm.subset h⟩

omit [NeZero q] hq in
lemma lit_mono : Lit c (n (N + 1)) ⊆ Lit c (n N) := fun z hz => by
  obtain ⟨l, -, h⟩ := (lit_iff C).1 hz
  exact bsh_lit (pred' C hN) _ ((mem_bsh' (pred' C hN)).2 ⟨_, rfl, bsh_sub C (by omega) l h⟩)

omit hN [NeZero q] hq in
/-- the critical value -/
lemma crit_yp (h1 : 1 ≤ i) :
    (f c)^[i - 1] c ∈ Yp c (n (N - 1)) (n N) (n (N + 1)) i (0 : ZMod q) :=
  by
  have := orb_mem C (i - 1)
  rw [Nat.sub_add_cancel h1] at this
  have h0 : kap (n (N - 1)) i (0 : ZMod q) = i := by simp [kap]
  rw [Yp, h0]; exact this

/-- the critical petal is symmetric for the return map -/
lemma qp_sym (h1 : 1 ≤ i) (hi : i ≤ n (N - 1)) {u : ℂ}
    (hu : u ∈ Qp c (n (N - 1)) (n N) i (-1 : ZMod q)) :
    ∃ u' ∈ Qp c (n (N - 1)) (n N) i (-1 : ZMod q),
      (f c)^[n (N - 1)] u' = (f c)^[n (N - 1)] u ∧
        (u' = u → (f c)^[n (N - 1)] u = (f c)^[i - 1] c) :=
  by
  obtain ⟨-, -, hm, ⟨K, T⟩, -⟩ := lvl_facts (pred' C hN)
  set s := n (N - 1) - i with hs
  have e : (f c)^[s] '' Qp c (n (N - 1)) (n N) i (-1 : ZMod q) = Kn c (n N) := by
    rw [Qp, ← image_comp, ← Function.iterate_add, add_comm,
      qp_eq C hN (l := 0) (by rw [hq]; exact kap_neg hi)];
    simp
  have hps : ∀ z, (f c)^[n (N - 1)] z = (f c)^[i - 1] (f c ((f c)^[s] z)) := fun z => by
    rw [← Function.iterate_succ_apply, ← Function.iterate_add_apply]; congr 1; omega
  have h2 := T.neg (e ▸ mem_image_of_mem (f c)^[s] hu)
  rw [← e] at h2
  obtain ⟨u', hu', h3⟩ := h2
  refine ⟨u', hu', by rw [hps, hps, h3, Rg.f_neg], fun h => ?_⟩
  rw [h] at h3
  have h4 : (f c)^[s] u = 0 := by linear_combination h3 / 2
  rw [hps, h4]; simp [f]

end chain

end MLC.Pt
