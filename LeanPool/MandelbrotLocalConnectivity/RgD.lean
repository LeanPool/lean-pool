/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RgC

/-! # Nested satellite levels, IV: `NestAng`

Paper proof: `notes-review/AL-proof.md`, 3.1, 3.2. `Nst`: the levels of a `Nc.Chain` with the
facts of `Lv`; `exists_nst`.
* `Nst.per`: **(J1)**, the base point of level `k + 1` has period `n k`;
* `Nst.sepF`: two cusps are separated by the rays at a center;
* `Nst.sepZ`: two centers are separated by the rays at a cusp;
* **`nestAng : Nc.NestAng`**. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Nc (An InA SepA Chain Cen)

/-- levels `1, …, N` with their data -/
structure Nst (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ) : Prop where
  pos : 1 ≤ N
  zero : n 0 = 1
  lt : ∀ k < N, n k < n (k + 1)
  dvd : ∀ k < N, n k ∣ n (k + 1)
  lv : ∀ k, 1 ≤ k → k ≤ N → Lv c (n k) (t k) (t' k) (y k) (y' k) (K k)
  sat : ∀ k, 1 ≤ k → k ≤ N → SameOrb (t k) (t' k)
  per : ∀ k < N, Function.minimalPeriod (f c) (y (k + 1)) = n k

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}

theorem exists_nst (C : Chain c N n t t' ρ y) : ∃ y' K, Nst c N n t t' y y' K :=
  by
  have h :
    ∀ k, ∃ y' K, k < N → Lv c (n (k + 1)) (t (k + 1)) (t' (k + 1)) (y (k + 1)) y' K :=
    fun k => by
    by_cases hk : k < N
    · obtain ⟨y', K, L⟩ :=
        exists_lv (C.po k hk) (C.mem k hk).1 (C.mem k hk).2 (C.land k hk).1
      exact ⟨y', K, fun _ => L⟩
    · exact ⟨0, ∅, fun h => absurd h hk⟩
  choose y' K hL using h
  refine
    ⟨fun k => y' (k - 1), fun k => K (k - 1), C.pos, C.zero, fun k hk => (C.lt k hk).1,
      fun k hk => (C.lt k hk).2, fun k h1 h2 => ?_, fun k h1 h2 => ?_, fun k hk => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hL j (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact C.sat j (by omega)
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [C.zero]
      refine
        (hL 0 hk).per_one (C.sat 0 hk) fun d a a' u h1 h2 P =>
          C.next 0 hk d a a' u (by rw [C.zero]; exact h1) h2 P
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact
        (hL j (by omega)).per_eq (hL (j + 1) hk) (C.lt _ hk).1 (C.sat _ hk)
          fun d a a' u h1 h2 P => C.next _ hk d a a' u h1 h2 P

namespace Nst
variable (S : Nst c N n t t' y y' K)
include S

lemma mono {i j : ℕ} (h : i < j) (hj : j ≤ N) : n i < n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := S.lt j (by omega)
    rcases Nat.lt_or_ge i j with h2 | h2
    · exact (ih h2 (by omega)).trans h1
    · obtain rfl : i = j := by omega
      exact h1

lemma n_pos {k : ℕ} (hk : k ≤ N) : 0 < n k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [S.zero]; exact one_pos
  · exact (S.lv k h hk).hn

lemma fix {k : ℕ} (hk : k < N) : (f c)^[n k] (y (k + 1)) = y (k + 1) := by
  rw [← S.per k hk]; exact Function.iterate_minimalPeriod

/-- equal points of the orbit of `y (k + 1)` -/
lemma eq_iff {k : ℕ} (hk : k < N) (i j : ℕ) :
    (f c)^[i] (y (k + 1)) = (f c)^[j] (y (k + 1)) ↔ i % n k = j % n k :=
  by
  rw [← S.per k hk]
  have h : y (k + 1) ∈ Function.periodicPts (f c) :=
    Function.mk_mem_periodicPts (S.n_pos hk.le) (S.fix hk)
  have h0 := Function.minimalPeriod_pos_of_mem_periodicPts h
  rw [← Function.iterate_mod_minimalPeriod_eq (n := i), ←
    Function.iterate_mod_minimalPeriod_eq (n := j)]
  exact
    Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ h0) (Nat.mod_lt _ h0)

lemma y_fill {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N) (i : ℕ) : (f c)^[i] (y k) ∈ fill c :=
  (S.lv k h1 hk).dyn.mem_iter (S.lv k h1 hk).A.C.mem i

lemma an_ne {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ N) (i : ℕ) :
    (An (Rb c) ((f c)^[i] (y k))).Nonempty :=
  ⟨_, (S.lv k h1 hk).ld_u i⟩

/-- no center or cusp is in the sector of its own or a deeper level -/
lemma no_orb {j k : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ N) (i : ℕ) :
    (f c)^[i] (y j) ∉ Sec (Rb c) (y k) (t k) (t' k) :=
  by
  rcases hjk.lt_or_eq with h | rfl
  · exact (S.lv j h1 (by omega)).no_orb (S.lv k (by omega) hk) (S.mono h hk) i
  · exact (S.lv j h1 hk).orb_not i

/-- **no center in a strip** -/
lemma no_strip {j k : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ N) (i : ℕ) {l : ℕ}
    (hl : l < n k) : (f c)^[i] (y j) ∉ Sp c (n k) (t k) (t' k) (y k) (y' k) l :=
  (S.lv k (by omega) hk).strip_off (fun a => by rw [iter_add]; exact S.no_orb h1 hjk hk _)
    hl.le

/-- a center is not at the end of a strip -/
lemma no_end {j k : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ N) (i : ℕ) {l : ℕ}
    (hl : l < n k) : (f c)^[i] (y j) ≠ (f c)^[l] (y' k) := fun e =>
  by
  have L := S.lv k (by omega) hk
  have h2 := congrArg (f c)^[n k - l] e
  rw [iter_add, iter_add, Nat.sub_add_cancel hl.le, L.map'] at h2
  rcases hjk.lt_or_eq with h | rfl
  · exact (S.lv j h1 (by omega)).orb_ne L (S.mono h hk) 0 _ h2.symm
  · -- both are on the cycle of `y k`, so `f^l(y') = f^l(y)`
    obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    have h3 :
      (f c)^[n (p + 1) - l + i] (y (p + 1)) = (f c)^[n (p + 1) - l + l] (y (p + 1)) := by
      rw [h2, Nat.sub_add_cancel hl.le, L.fix]
    rw [S.eq_iff (by omega)] at h3
    have h4 : i % n p = l % n p := Nat.ModEq.add_left_cancel' _ h3
    rw [← S.eq_iff (by omega), e] at h4
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact L.ne' h4
    · exact L.A.ne₃ (k := l) (i := n (p + 1) - l) (by omega) (by omega) h4

/--
**two different cusps are separated by the rays at a center**; `y m` is the base point of any
deeper level
-/
theorem sepF {m : ℕ} (hm : 2 ≤ m) (hmN : m ≤ N) {i j : ℕ}
    (h : i % n (m - 1) ≠ j % n (m - 1)) :
    ∃ k,
      1 ≤ k ∧
        k < m ∧
          ∃ l,
            SepA (Rb c) ((f c)^[l] (y k)) (An (Rb c) ((f c)^[i] (y m)))
              (An (Rb c) ((f c)^[j] (y m))) :=
  by
  classical
  have hex : ∃ k, i % n k ≠ j % n k := ⟨_, h⟩
  have hk := Nat.find_spec hex
  have hmin := fun a => Nat.find_min hex (m := a)
  have hle : Nat.find hex ≤ m - 1 := Nat.find_min' hex h
  set k := Nat.find hex
  have h0 : k ≠ 0 := fun h0 => hk (by rw [h0, S.zero, Nat.mod_one, Nat.mod_one])
  obtain ⟨p, hp⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have h2 := not_not.1 (hmin p (by omega))
  have L := S.lv k (by omega) (by omega)
  have L₂ := S.lv m (by omega) hmN
  have hlt := S.mono (i := k) (j := m) (by omega) hmN
  have hd : n p ∣ n k := by rw [hp]; exact S.dvd p (by omega)
  refine
    ⟨k, by omega, by omega, i % n k,
      L.sep_strips (Nat.mod_lt _ L.hn) (Nat.mod_lt _ L.hn) hk ?_ (S.y_fill (by omega) hmN _)
        (S.y_fill (by omega) hmN _) (L.in_strip L₂ hlt i) (L.in_strip L₂ hlt j)⟩
  rw [hp, S.eq_iff (by omega), ← hp, Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd, h2]

lemma ld_add (θ : ℝ) (k : ℤ) (z : ℂ) (h : Ld (Rb c) θ z) : Ld (Rb c) (θ + k) z :=
  (S.lv 1 le_rfl S.pos).dyn.ld_add k h

/-- two centers, the first one of the same or an outer level -/
lemma sepZ_aux (d : ℕ) :
    ∀ k,
      1 ≤ k →
        k + d + 1 = N →
          ∀ j,
            1 ≤ j →
              j ≤ k →
                ∀ i i',
                  (f c)^[i] (y j) ≠ (f c)^[i'] (y k) →
                    ∃ l,
                      SepA (Rb c) ((f c)^[l] (y N)) (An (Rb c) ((f c)^[i] (y j)))
                        (An (Rb c) ((f c)^[i'] (y k))) :=
  by
  induction d with
  | zero =>
    intro k h1 hk j hj hjk i i' hne
    have L := S.lv k h1 (by omega)
    have L₂ := S.lv (k + 1) (by omega) (by omega)
    obtain ⟨l, hl⟩ :=
      L.sep_pt L₂ (S.lt k (by omega)) (S.fix (by omega)) (S.sat k h1 (by omega))
        (S.y_fill hj (by omega) i) hne (S.an_ne hj (by omega) i)
        (fun a ha => S.no_strip hj hjk (by omega) i ha)
        (fun a ha => S.no_end hj hjk (by omega) i ha)
    exact ⟨l, by rw [show N = k + 1 by omega]; exact hl⟩
  | succ d ih =>
    intro k h1 hk j hj hjk i i' hne
    have L := S.lv k h1 (by omega)
    have L₂ := S.lv (k + 1) (by omega) (by omega)
    obtain ⟨l, hl⟩ :=
      L.sep_pt L₂ (S.lt k (by omega)) (S.fix (by omega)) (S.sat k h1 (by omega))
        (S.y_fill hj (by omega) i) hne (S.an_ne hj (by omega) i)
        (fun a ha => S.no_strip hj hjk (by omega) i ha)
        (fun a ha => S.no_end hj hjk (by omega) i ha)
    obtain ⟨l', hl'⟩ :=
      ih (k + 1) (by omega) (by omega) k h1 (by omega) i' l
        (L.orb_ne L₂ (S.lt k (by omega)) l i').symm
    exact
      ⟨l', hl.trans (S.an_ne h1 (by omega) i') (hl'.symm fun θ m z h => S.ld_add θ m z h)⟩

/-- **two centers are separated by the rays at a cusp** -/
theorem sepZ {j k : ℕ} (hj : 1 ≤ j) (hjN : j < N) (hk : 1 ≤ k) (hkN : k < N) {i i' : ℕ}
    (hne : (f c)^[i] (y j) ≠ (f c)^[i'] (y k)) :
    ∃ l,
      SepA (Rb c) ((f c)^[l] (y N)) (An (Rb c) ((f c)^[i] (y j)))
        (An (Rb c) ((f c)^[i'] (y k))) :=
  by
  rcases le_total j k with h | h
  · exact S.sepZ_aux (N - k - 1) k hk (by omega) j hj h i i' hne
  · obtain ⟨l, hl⟩ := S.sepZ_aux (N - j - 1) j hj (by omega) k hk h i' i hne.symm
    exact ⟨l, hl.symm fun θ m z h => S.ld_add θ m z h⟩

/--
the sector of level `N - 1` contains the flower of the critical value and no ray of a center
-/
theorem char (hN : 2 ≤ N) :
    InA (An (Rb c) (y N)) (t (N - 1)) (t' (N - 1)) ∧
      ∀ z ∈ Cen c N y, ∀ x, Ld (Rb c) x z → x ∉ Ioo (t (N - 1)) (t' (N - 1)) :=
  by
  have L := S.lv (N - 1) (by omega) (by omega)
  have L₂ := S.lv N (by omega) le_rfl
  constructor
  · exact fun x hx =>
      L.dyn.ray_sec L.A.hJ L.A.C L₂.A.C.mem (L.deeper L₂ (S.mono (by omega) le_rfl)).1 hx
  · rintro _ ⟨k, h1, h2, i, rfl⟩ x hx hx'
    have h3 :=
      L.dyn.ry_sec L.A.hJ L.A.C.mem L.A.C.lt (by linarith [L.A.C.pos, L.A.C.lt_one])
        L.A.C.land L.A.C.land' (S.y_fill h1 h2.le i) (S.no_orb h1 (by omega) (by omega) i)
        hx fun _ => L.A.C.none
    exact
      disjoint_left.1 h3 (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
        (L.dyn.mem_sec L.A.C.mem L.A.C.lt (by linarith [L.A.C.pos, L.A.C.lt_one]) hx'
          one_pos)

end Nst

/-- **The angles of a chain of satellite levels.** -/
theorem nestAng : Nc.NestAng := fun c N n t t' ρ y C => by
  obtain ⟨y', K, S⟩ := exists_nst C
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := C.pos; omega⟩
  refine ⟨S.per, fun i j h => ?_, ?_, S.char⟩
  · have h1 : i % n M ≠ j % n M := fun h1 => h ((S.eq_iff (Nat.lt_succ_self M) i j).2 h1)
    have hM : 2 ≤ M + 1 := by
      by_contra h2
      obtain rfl : M = 0 := by omega
      rw [S.zero, Nat.mod_one, Nat.mod_one] at h1; exact h1 rfl
    obtain ⟨k, a1, a2, l, h2⟩ := S.sepF hM le_rfl (i := i) (j := j) h1
    exact ⟨_, ⟨k, a1, a2, l, rfl⟩, h2⟩
  · rintro _ ⟨j, a1, a2, i, rfl⟩ _ ⟨k, b1, b2, i', rfl⟩ h
    exact S.sepZ a1 a2 b1 b2 h

end MLC.Rg
