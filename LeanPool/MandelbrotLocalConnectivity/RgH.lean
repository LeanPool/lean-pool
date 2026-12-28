/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgG

/-! # Nested satellite levels, VIII: the bushes

* `full_biUnion`: finitely many full compact sets with one common point have a full union;
* `PBw.Lit c m`, `PBw.Bu c m`: all little sets of period `m`; the bush of `0`;
* `Bsh c p m i`: the union of the little sets `f^k(Kn c m)`, `k < m`, `k ≡ i mod p`.
For two consecutive levels `p = n (N-1)`, `m = n N` of a chain: `Bsh c p m i` are the components
of `Lit c m` (`bsh_comp`, `bu_eq`), full continua with more than one point (`bsh_cont`), disjoint
(`bsh_disj`), permuted by `f` (`bsh_img`), `0` is in `Bsh 0` only (`bsh_zero`); each is in one
little set of level `p` and meets no other (`bsh_sub`, `bsh_only`); on the first level there is
one bush (`lit_first`).
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section

namespace MLC.PBw
/-- all little sets of period `p` -/
def Lit (c : ℂ) (p : ℕ) : Set ℂ := ⋃ i ∈ Finset.range p, (f c)^[i] '' Tun.Kn c p
/-- the bush that contains `0` -/
def Bu (c : ℂ) (p : ℕ) : Set ℂ := connectedComponentIn (Lit c p) 0
end MLC.PBw

namespace MLC.Rg
open MLC.HC MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co Kn)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (Chain Cen)

/-! ## 1. Full sets with a common point -/

theorem full_biUnion {ι : Type*} {K : ι → Set ℂ} {a : ℂ} (s : Finset ι)
    (h1 : ∀ i ∈ s, IsCompact (K i)) (h2 : ∀ i ∈ s, IsPreconnected (K i)ᶜ)
    (h3 : ∀ i ∈ s, a ∈ K i) (h4 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → K i ∩ K j ⊆ { a }) :
    IsPreconnected (⋃ i ∈ s, K i)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    have ih' :=
      ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
        (fun j hj => h2 j (Finset.mem_insert_of_mem hj))
        (fun j hj => h3 j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk =>
          h4 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have hi' := Finset.mem_insert_self i s
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simpa using h2 i hi'
    · refine
        Sides.full_union_pt (a := a) (h1 i hi')
          (s.isCompact_biUnion fun j hj => h1 j (Finset.mem_insert_of_mem hj)) (h2 i hi')
          ih' ?_
      rintro z ⟨hz, hz'⟩
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz'
      exact h4 i hi' k (Finset.mem_insert_of_mem hk) (fun e => hi (e ▸ hk)) ⟨hz, hzk⟩

/-! ## 2. The bushes of one level -/

/-- the bush `i` of period `m` over the period `p` -/
def Bsh (c : ℂ) (p m i : ℕ) : Set ℂ := ⋃ k ∈ {k | k < m ∧ k % p = i % p}, (f c)^[k] '' Kn c m

lemma bsh_mod (c : ℂ) (p m i : ℕ) : Bsh c p m (i % p) = Bsh c p m i := by
  simp only [Bsh, Nat.mod_mod]

lemma mem_bsh {c z : ℂ} {p m i : ℕ} :
    z ∈ Bsh c p m i ↔ ∃ k, (k < m ∧ k % p = i % p) ∧ z ∈ (f c)^[k] '' Kn c m := by
  simp only [Bsh, mem_iUnion, mem_ofPred_eq, exists_prop]

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- what is used of a chain in this section -/
lemma lvl_facts (C : Chain c N n t t' ρ y) :
    0 < n (N - 1) ∧
      n (N - 1) ∣ n N ∧
        0 < n N ∧
          (∃ K, Pet c (n N) (y N) K) ∧
            (f c)^[n N - 1] (y N) ∈ Kn c (n N) ∧
              (∀ i, (f c)^[i] (y N) ≠ 0) ∧
                ∀ i j,
                  (f c)^[i] ((f c)^[n N - 1] (y N)) = (f c)^[j] ((f c)^[n N - 1] (y N)) ↔
                    i % n (N - 1) = j % n (N - 1) :=
  by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := C.pos; omega⟩
  obtain ⟨y', K, S⟩ := exists_nst C
  have L := S.lv (M + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel]
  refine
    ⟨S.n_pos (by omega), S.dvd M (by omega), S.n_pos le_rfl,
      ⟨_, exists_pet (C.po M (by omega)) (C.mem M (by omega)).1 (C.mem M (by omega)).2 L⟩,
      by rw [L.kn]; exact mem_image_of_mem _ L.I.ymem, L.A.O.ne, fun i j => ?_⟩
  rw [iter_add, iter_add, S.eq_iff (Nat.lt_succ_self M)]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩

/-- two little sets of one level meet in the cusp only -/
lemma lit_meet (C : Chain c N n t t' ρ y) {i k : ℕ} (hi : i < n N) (hk : k < n N)
    (hik : i ≠ k) {z : ℂ} (h1 : z ∈ (f c)^[i] '' Kn c (n N))
    (h2 : z ∈ (f c)^[k] '' Kn c (n N)) :
    i % n (N - 1) = k % n (N - 1) ∧ z = (f c)^[i] ((f c)^[n N - 1] (y N)) :=
  by
  obtain ⟨-, -, -, ⟨K, T⟩, -, -, e⟩ := lvl_facts C
  rcases lt_or_gt_of_ne hik with h | h
  · obtain ⟨a1, a2⟩ := T.meet i k h hk z h1 h2; exact ⟨(e i k).1 (a1.symm.trans a2), a1⟩
  · obtain ⟨a1, a2⟩ := T.meet k i h hi z h2 h1; exact ⟨(e i k).1 (a2.symm.trans a1), a2⟩

/-- the bound `k < m` can be dropped -/
lemma mem_bsh' (C : Chain c N n t t' ρ y) {i : ℕ} {z : ℂ} :
    z ∈ Bsh c (n (N - 1)) (n N) i ↔
      ∃ k, k % n (N - 1) = i % n (N - 1) ∧ z ∈ (f c)^[k] '' Kn c (n N) :=
  by
  obtain ⟨-, hd, hm, ⟨K, T⟩, -⟩ := lvl_facts C
  rw [mem_bsh]; constructor
  · rintro ⟨k, ⟨-, h⟩, hz⟩; exact ⟨k, h, hz⟩
  · rintro ⟨k, h, hz⟩;
    exact
      ⟨k % n N, ⟨Nat.mod_lt _ hm, by rw [Nat.mod_mod_of_dvd _ hd, h]⟩, by
        rwa [← image_mod T.cyc]⟩

/-- **the bushes are the components** -/
theorem bsh_comp (C : Chain c N n t t' ρ y) {i : ℕ} {x : ℂ}
    (hx : x ∈ Bsh c (n (N - 1)) (n N) i) :
    connectedComponentIn (PBw.Lit c (n N)) x = Bsh c (n (N - 1)) (n N) i :=
  by
  obtain ⟨k, ⟨hk, hk'⟩, hx'⟩ := mem_bsh.1 hx
  refine (bush_comp C hk hx').trans ?_
  rw [Bsh, hk']

/-- **the bushes are full continua with more than one point** -/
theorem bsh_cont (C : Chain c N n t t' ρ y) (i : ℕ) :
    IsCompact (Bsh c (n (N - 1)) (n N) i) ∧
      IsConnected (Bsh c (n (N - 1)) (n N) i) ∧
        IsPreconnected (Bsh c (n (N - 1)) (n N) i)ᶜ ∧
          (Bsh c (n (N - 1)) (n N) i).Nontrivial :=
  by
  obtain ⟨hp, hd, hm, ⟨K, T⟩, hβ, h0, e⟩ := lvl_facts C
  set b := (f c)^[i] ((f c)^[n N - 1] (y N)) with hb
  set s := (Finset.range (n N)).filter fun k => k % n (N - 1) = i % n (N - 1) with hs
  have hB : Bsh c (n (N - 1)) (n N) i = ⋃ k ∈ s, (f c)^[k] '' Kn c (n N) := by
    ext z; simp only [Bsh, hs, mem_iUnion, mem_ofPred_eq, exists_prop, Finset.mem_filter,
      Finset.mem_range]
  have hs' : ∀ k ∈ s, k < n N ∧ k % n (N - 1) = i % n (N - 1) := fun k hk => by
    simpa [hs] using hk
  have hbk : ∀ k ∈ s, b ∈ (f c)^[k] '' Kn c (n N) := fun k hk => by
    rw [hb, (e i k).2 (hs' k hk).2.symm]; exact mem_image_of_mem _ hβ
  have hi : i % n (N - 1) ∈ s :=
    by
    simp only [hs, Finset.mem_filter, Finset.mem_range, Nat.mod_mod, and_true]
    exact (Nat.mod_lt _ hp).trans_le (Nat.le_of_dvd hm hd)
  rw [hB]
  refine
    ⟨s.isCompact_biUnion fun k _ => T.cpt_i k, ⟨⟨b, mem_biUnion hi (hbk _ hi)⟩, ?_⟩, ?_, ?_⟩
  · have :=
      isPreconnected_sUnion b ((fun k => (f c)^[k] '' Kn c (n N)) '' (s : Set ℕ))
        (by rintro _ ⟨k, hk, rfl⟩; exact hbk k hk)
        (by rintro _ ⟨k, -, rfl⟩; exact (T.conn_i k).isPreconnected)
    rw [sUnion_image] at this; simpa using this
  · refine
      full_biUnion (a := b) s (fun k _ => T.cpt_i k) (fun k hk => T.full_i (hs' k hk).1) hbk
        fun k hk l hl hkl z hz => ?_
    obtain ⟨-, a2⟩ := lit_meet C (hs' k hk).1 (hs' l hl).1 hkl hz.1 hz.2
    rw [mem_singleton_iff, a2, hb]; exact (e k i).2 (hs' k hk).2
  · refine
      Set.Nontrivial.mono ?_
        (subset_biUnion_of_mem (u := fun k => (f c)^[k] '' Kn c (n N)) hi)
    have hlt := (hs' _ hi).1
    by_contra h
    rw [not_nontrivial_iff] at h
    have h1 := h.image (f c)^[n N - i % n (N - 1)]
    rw [← image_comp, ← Function.iterate_add, Nat.sub_add_cancel hlt.le, T.cyc] at h1
    exact h0 _ (h1 hβ T.zero)

theorem bsh_disj (C : Chain c N n t t' ρ y) {i j : ℕ} (h : i % n (N - 1) ≠ j % n (N - 1)) :
    Disjoint (Bsh c (n (N - 1)) (n N) i) (Bsh c (n (N - 1)) (n N) j) :=
  disjoint_left.2 fun z h1 h2 =>
    by
    obtain ⟨k, ⟨hk, hk'⟩, hz⟩ := mem_bsh.1 h1
    obtain ⟨l, ⟨hl, hl'⟩, hz'⟩ := mem_bsh.1 h2
    have hkl : k % n (N - 1) ≠ l % n (N - 1) := by rwa [hk', hl']
    exact hkl (lit_meet C hk hl (fun e => hkl (by rw [e])) hz hz').1

/-- **`f` permutes the bushes** -/
theorem bsh_img (C : Chain c N n t t' ρ y) (i : ℕ) :
    f c '' Bsh c (n (N - 1)) (n N) i = Bsh c (n (N - 1)) (n N) (i + 1) :=
  by
  obtain ⟨hp, hd, hm, ⟨K, T⟩, -⟩ := lvl_facts C
  have hs : ∀ k, f c '' ((f c)^[k] '' Kn c (n N)) = (f c)^[k + 1] '' Kn c (n N) := fun k =>
    by rw [← image_comp, ← Function.iterate_succ']
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hx'⟩ := (mem_bsh' C).1 hx
    exact (mem_bsh' C).2 ⟨k + 1, Nat.ModEq.add_right 1 hk, hs k ▸ mem_image_of_mem _ hx'⟩
  · intro hz
    obtain ⟨k, hk, hz'⟩ := (mem_bsh' C).1 hz
    have hk1 : (k + n N) % n (N - 1) = (i + 1) % n (N - 1) := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod, hk]
    rw [image_mod T.cyc, ← Nat.add_mod_right, ← image_mod T.cyc,
      show k + n N = k + (n N - 1) + 1 by omega, ← hs] at hz'
    obtain ⟨x, hx, rfl⟩ := hz'
    exact
      ⟨x,
        (mem_bsh' C).2
          ⟨_,
            Nat.ModEq.add_right_cancel' 1
              (by rw [show k + (n N - 1) + 1 = k + n N by omega]; exact hk1),
            hx⟩,
        rfl⟩

theorem bsh_zero (C : Chain c N n t t' ρ y) (i : ℕ) :
    (0 : ℂ) ∈ Bsh c (n (N - 1)) (n N) i ↔ i % n (N - 1) = 0 :=
  by
  obtain ⟨hp, hd, hm, ⟨K, T⟩, -⟩ := lvl_facts C
  have h0 : (0 : ℂ) ∈ Bsh c (n (N - 1)) (n N) 0 :=
    mem_bsh.2 ⟨0, ⟨hm, rfl⟩, by simpa using T.zero⟩
  constructor
  · intro h
    by_contra h1
    exact disjoint_left.1 (bsh_disj C (i := i) (j := 0) (by rwa [Nat.zero_mod])) h h0
  · intro h
    rw [← bsh_mod, h]; exact h0

/-- **the bush of `0`** -/
theorem bu_eq (C : Chain c N n t t' ρ y) : PBw.Bu c (n N) = Bsh c (n (N - 1)) (n N) 0 :=
  bsh_comp C ((bsh_zero C 0).2 (Nat.zero_mod _))

/-- all bushes together -/
theorem lit_eq (C : Chain c N n t t' ρ y) :
    PBw.Lit c (n N) = ⋃ i ∈ Finset.range (n (N - 1)), Bsh c (n (N - 1)) (n N) i :=
  by
  obtain ⟨hp, -⟩ := lvl_facts C
  ext z; simp only [PBw.Lit, mem_iUnion, exists_prop, Finset.mem_range, mem_bsh];
  constructor
  · rintro ⟨k, hk, hz⟩;
    exact ⟨k % n (N - 1), Nat.mod_lt _ hp, k, ⟨hk, (Nat.mod_mod _ _).symm⟩, hz⟩
  · rintro ⟨-, -, k, ⟨hk, -⟩, hz⟩; exact ⟨k, hk, hz⟩

/-! ## 3. Two levels -/

/-- **the bush `i` is in the little set `i` of the level before** -/
theorem bsh_sub (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (i : ℕ) :
    Bsh c (n (N - 1)) (n N) i ⊆ (f c)^[i % n (N - 1)] '' Kn c (n (N - 1)) :=
  by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨y', K, S⟩ := exists_nst C
  rw [Nat.add_sub_cancel]
  intro z hz
  obtain ⟨k, ⟨-, hk⟩, hz'⟩ := mem_bsh.1 hz
  have L := S.lv M (by omega) (by omega)
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have T :=
    exists_pet (C.po M' (by omega)) (C.mem M' (by omega)).1 (C.mem M' (by omega)).2 L
  rw [← hk]
  exact
    petal_sub L T (S.lv (M' + 1 + 1) (by omega) le_rfl) (S.mono (Nat.lt_succ_self _) le_rfl)
      k hz'

/-- the chain without its last level -/
lemma chain_pred (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) : Chain c (N - 1) n t t' ρ y where
  pos := by omega
  zero := C.zero
  lt := fun k hk => C.lt k (by omega)
  po := fun k hk => C.po k (by omega)
  mem := fun k hk => C.mem k (by omega)
  sat := fun k hk => C.sat k (by omega)
  land := fun k hk => C.land k (by omega)
  next := fun k hk => C.next k (by omega)

/-- no cusp of the level before is in a little set of the last level -/
lemma cusp_off (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (j k : ℕ) :
    (f c)^[j] (y (N - 1)) ∉ (f c)^[k] '' Kn c (n N) := fun h =>
  by
  obtain ⟨hp, hd, hm, ⟨K, T⟩, -⟩ := lvl_facts C
  obtain ⟨q, hq⟩ := hd
  have : NeZero (n (N - 1)) := ⟨hp.ne'⟩
  have : NeZero q := ⟨fun h => by rw [h, mul_zero] at hq; omega⟩
  have hqm : q * n (N - 1) = n N := by rw [hq, mul_comm]
  obtain ⟨θ, H⟩ := nestEx c _ n t t' ρ y C (n (N - 1)) q rfl hqm
  refine H.z_off _ ⟨N - 1, by omega, by omega, j, rfl⟩ ((k : ℕ) : Nc.Pt (n (N - 1)) q) ?_
  rw [ZMod.val_natCast, congrArg (Kn c) hqm, congrArg (k % ·) hqm, ← image_mod T.cyc];
  exact h

/-- **and it meets no other little set of that level** -/
theorem bsh_only (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) {i j : ℕ} (hj : j < n (N - 1))
    (h : (Bsh c (n (N - 1)) (n N) i ∩ (f c)^[j] '' Kn c (n (N - 1))).Nonempty) :
    i % n (N - 1) = j := by
  obtain ⟨z, hz, hz'⟩ := h
  by_contra hij
  obtain ⟨hp, -⟩ := lvl_facts C
  obtain ⟨-, h1⟩ :=
    lit_meet (chain_pred C hN) (Nat.mod_lt i hp) hj hij (bsh_sub C hN i hz) hz'
  obtain ⟨k, -, hk⟩ := mem_bsh.1 hz
  rw [h1, iter_add] at hk
  exact cusp_off C hN _ k hk

end MLC.Rg
