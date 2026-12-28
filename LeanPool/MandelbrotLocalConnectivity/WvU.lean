/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzC
public import LeanPool.MandelbrotLocalConnectivity.WvO
public import LeanPool.MandelbrotLocalConnectivity.WuC

/-!
# Waves, E5: the obstacles, the flower and the island are in the trees

`B = Bsh c (n (l-1)) (n l) (i+1)`, the bush of the petal `f^i (K l)`; `M = s n l`; the trees `Tre
… B` are those of `Case1` and `Case2`. All is in the plane.

* `strip_in`: the strips of a deeper level are in the strips of the level;
* `case_a`: an obstacle of the level `k` is mapped into every tree of the level `k` (used for the
  fat obstacles in the fat tree and for the thin ones in the thin tree);
* **`case_b`**: a fat obstacle at a place `j` that `q` does not divide is mapped into the thin tree;
* `flower_clos`, `case_d`, **`case_e`**: the flower is before the place 1; the flower, and every
  connected set over the level `l+1` that meets it, is mapped into every tree of the level `l+1`;
* `ends_ne`: the two rays of a side do not end at the same point.
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg MLC.PBw MLC.Wd MLC.Tun
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

section
variable {c y y' v v' : ℂ} {m n : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ}

/-- **The strips of a deeper level are in the strips of the level.** -/
theorem strip_in (L : Lv c n t t' y y' K) (L₂ : Lv c m s s' v v' K₂) (h : n < m) {i : ℕ}
    (hi : i < m) : Sp c m s s' v v' i ⊆ Sp c n t t' y y' (i % n) := by
  have X := L.dyn
  have hd := (L.isDeep L₂ h).dvd
  have hn := L.hn
  -- a ray whose end comes to `y` after the rest of the turn does not meet the deep strip
  have key : ∀ {p : ℂ} {θ : ℝ}, Ld (Rb c) θ p → (∃ j, (f c)^[m - i] p = (f c)^[j] y)
      → Disjoint (Sp c m s s' v v' i) (ry (Rb c) p θ) := fun {p θ} l ⟨j, e⟩ => disjoint_left.2 fun
      z hz hz' => by
    obtain ⟨w, hw, rfl⟩ := hz
    have h1 := X.map_ry (m - i) hz'
    have h2 := X.ld_iter l (m - i)
    rw [e] at h1 h2
    rw [iter_add, Nat.sub_add_cancel hi.le] at h1
    exact disjoint_left.1 (X.orbit_ry L.A.hJ L.A.C j h2) h1 (L.sec_sub L₂ h (L₂.maps hw))
  have e1 : ∃ j, (f c)^[m - i] ((f c)^[i % n] y) = (f c)^[j] y := ⟨_, iter_add _ _ _⟩
  have e2 : ∃ j, (f c)^[m - i] ((f c)^[i % n] y') = (f c)^[j] y := by
    have h1 := Nat.div_add_mod i n
    obtain ⟨q, hq⟩ := hd
    have h2 : i / n < q := Nat.div_lt_of_lt_mul (hq ▸ hi)
    obtain ⟨r, hr⟩ : ∃ r, q = i / n + r + 1 := ⟨q - i / n - 1, by omega⟩
    have h3 : m - i + i % n = n * r + n := by rw [hr, mul_add, mul_add, mul_one] at hq; omega
    exact ⟨n * r, by rw [iter_add, h3, ← iter_add, L.map']⟩
  have hco : Continuous (f c)^[i] := (Pseudo.f_iter_diff c i).continuous
  have h0 : (f c)^[i] c ∈ Sp c n t t' y y' (i % n) := by
    refine ⟨(f c)^[n * (i / n)] c, TnI.sec'_of L.A (K_clos L (K_mul L L.I.cmem _))
        (L.I.sub (K_mul L L.I.cmem _)) (fun e => crit_off L L₂ h _ 0 e) fun e => crit_off L L₂ h
        (n + n * (i / n)) 0 ?_, ?_⟩
    · rw [← iter_add, e]; exact L.map'
    · rw [iter_add, Nat.mod_add_div]
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 (K_clos L₂ L₂.I.cmem) _ (((L.strip_open
      _).preimage hco).mem_nhds h0)
  refine L.strip_sub (Lv.strip_conn i) ⟨(f c)^[i] w, mem_image_of_mem _ hw2, hw1⟩ (key (L.ld_u _)
      e1) (key (X.ld_iter L.A.C.land' _) e1) (key (X.ld_iter L.A.l₃ _) e2) (key (X.ld_iter L.A.l₄
      _) e2)

/-- a point of a petal is in the tree, if it is in the set `E` -/
lemma pet_tre (L₂ : Lv c m s s' v v' K₂) {E : Set ℂ} {w : ℂ} (hw : w ∈ K₂) {j : ℕ}
    (hE : (f c)^[j] w ∈ E) (M i₀ : ℕ) : (f c)^[j] w ∈ Tre c m s s' v v' M i₀ E :=
  ⟨hE, fun k i hi _ h => petal_dl L₂ hw (k * M + j) hi (by rwa [← iter_add])⟩

/-- **The two rays of a side do not end at the same point.** -/
theorem ends_ne (L : Lv c n t t' y y' K) {e M : ℕ} (he : e < n) {d : Bool} {X : ℝ × ℝ}
    (h : Onto M X (sd n t t' e d)) {z z' : ℂ} (l : Ld (Rb c) X.1 z)
    (l' : Ld (Rb c) X.2 z') : z ≠ z' := by
  rintro rfl
  obtain ⟨Φ, b, ε, N, X₁⟩ := L.X
  have Y := L.dyn
  obtain ⟨a, h1, h2⟩ := h
  have k1 := Y.ld_iter l M; have k2 := Y.ld_iter l' M
  rw [h1] at k1; rw [h2] at k2
  have hy' : y' ∈ K :=
    by
    refine K_back L ?_ (by rw [show (f c)^[n] y' = y from L.map']; exact L.I.ymem)
    obtain ⟨n1, n2, n3, n4, n5⟩ := nums L
    exact
      isClosed_closure.mem_of_tendsto L.A.l₃
        (by
          filter_upwards [self_mem_nhdsWithin] with v hv using
            four_clos L (Or.inl ⟨by linarith, le_rfl⟩) hv)
  have hne : (f c)^[e] y' ≠ (f c)^[e] y := fun h =>
    L.ne' (X₁.inj_i he (K_clos L hy') (K_clos L L.I.ymem) h)
  have l3 : Ld (Rb c) (hh t n t') y' := by have := L.A.l₃; rwa [show t + (t' - t) / 2 ^ n =
      hh t n t' from rfl] at this
  have l4 : Ld (Rb c) (hh t' n t) y' := by
    have := L.A.l₄
    rwa [show t' - (t' - t) / 2 ^ n = hh t' n t by unfold hh; ring] at this
  cases d
  · have g1 := Y.ld_add a (Y.ld_iter L.A.C.land e); have g2 := Y.ld_add a (Y.ld_iter l3 e)
    simp only [sd, Bool.false_eq_true, ite_false] at k1 k2
    exact hne ((tendsto_nhds_unique g2 k2).trans (tendsto_nhds_unique k1 g1))
  · have g1 := Y.ld_add a (Y.ld_iter l4 e); have g2 := Y.ld_add a (Y.ld_iter L.A.C.land' e)
    simp only [sd, ite_true] at k1 k2
    exact hne ((tendsto_nhds_unique g1 k1).trans (tendsto_nhds_unique k2 g2))
end

section
variable {b : ℕ} {c : ℂ} {l i : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {K : ℕ → Set ℂ} {x : ℕ → ℂ}

/-- the turns keep the petal in the bush -/
lemma turn_bush (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (s : ℕ) {w : ℂ} (hw : w ∈ K l) :
    (f c)^[s * n l] ((f c)^[i] w) ∈ Bsh c (n (l - 1)) (n l) (i + 1) :=
  by
  have L := S.lv l hl (by omega)
  refine petal_bsh H S hl (by omega) (i := i) rfl ⟨(f c)^[n l * s] w, K_mul L hw s, ?_⟩
  rw [iter_add, iter_add, show i + n l * s = s * n l + i by ring]

/-- the petal is in the component `Cmp` -/
lemma sub_cmp (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (M : ℕ) : (f c)^[i] '' K l ⊆ Cmp c n l (i + 1) M := fun z hz =>
  by
  have hB := petal_bsh H S hl (by omega) (i := i) (a := i + 1) rfl hz
  exact
    mem_iUnion₂.2
      ⟨z, hB,
        mem_connectedComponentIn (Pt.lit_inv (H.ch l hl) M (Pt.bsh_lit (H.ch l hl) _ hB))⟩

/--
the obstacle is mapped into the petals of its level, and is in the petal of the level `l` -/
lemma ob_pet (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) {k : ℕ} (hk : k = l + 1 ∨ k = l + 2) {s j : ℕ} (hj : j < s) {z : ℂ}
    (hz : z ∈ (f c)^[i] '' Ob c l n t t' K x k j) :
    z ∈ (f c)^[i] '' K l ∧ ∃ w ∈ K k, (f c)^[s * n l] z = (f c)^[i + (s - j - 1) * n l] w :=
  by
  obtain ⟨-, -, -, h1, -⟩ := obst (nst_cut S (by omega) (by omega)) hl C i hi k hk j _ rfl
  refine ⟨h1 hz, ?_⟩
  obtain ⟨u, hu, rfl⟩ := hz
  refine ⟨_, hu.2, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, s = j + 1 + r := ⟨s - j - 1, by omega⟩
  rw [iter_add, iter_add, show j + 1 + r - j - 1 = r by omega,
    show (j + 1 + r) * n l + i = i + r * n l + (j + 1) * n l by ring]

/-- **(a), (c)**: the obstacle is mapped into the trees of its level. -/
theorem case_a (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) {k : ℕ} (hk : k = l + 1 ∨ k = l + 2) {s j : ℕ}
    (hj : j < s) (M i₀ : ℕ) :
    (f c)^[i] '' Ob c l n t t' K x k j ⊆
      Cmp c n l (i + 1) (s * n l) ∩
        (f c)^[s * n l] ⁻¹'
          Tre c (n k) (t k) (t' k) (y k) (y' k) M i₀ (Bsh c (n (l - 1)) (n l) (i + 1)) :=
  fun z hz => by
  obtain ⟨h1, w, hw, e⟩ := ob_pet S hl C hi hk hj hz
  refine ⟨sub_cmp H S hl _ h1, ?_⟩
  obtain ⟨u, hu, rfl⟩ := h1
  have h2 := turn_bush H S hl s (i := i) hu
  rw [mem_preimage, e]; rw [e] at h2
  exact pet_tre (S.lv k (by omega) (by omega)) hw h2 M i₀

/-- **(b)**: a fat obstacle at a place that is not over the last petal is mapped into the thin
tree. -/
theorem case_b (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) {q s j : ℕ} (hq : q = n (l + 1) / n l) (hs : q ∣ s)
    (hj : j < s) (hqj : ¬ q ∣ j) :
    (f c)^[i] '' Ob c l n t t' K x (l + 1) j ⊆ (f c)^[s * n l] ⁻¹' Tre c (n (l + 2)) (t (l + 2))
        (t' (l + 2)) (y (l + 2)) (y' (l + 2)) (n (l + 1)) (i + (q - 1) * n l) (Bsh c (n (l - 1))
        (n l) (i + 1)) := fun z hz => by
  obtain ⟨h1, w, hw, e⟩ := ob_pet S hl C hi (Or.inl rfl) hj hz
  obtain ⟨u, hu, rfl⟩ := h1
  have h2 := turn_bush H S hl s (i := i) hu
  have L₂ := S.lv (l + 1) (by omega) (by omega)
  have L₃ := S.lv (l + 2) (by omega) (by omega)
  have hP : 0 < n l := H.pos l
  have hPq : n (l + 1) = n l * q := by rw [hq, Nat.mul_div_cancel' (S.dvd l (by omega))]
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by
    have := H.pos (l + 1)
    rw [hPq, h, mul_zero] at this
    omega
  refine ⟨h2, fun k i' hi' hii h => ?_⟩
  rw [e, iter_add] at h
  have h3 : (i + (q - 1) * n l) < n (l + 1) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hPq, Nat.add_sub_cancel, mul_add, mul_one, mul_comm q']; omega
  rw [Nat.mod_eq_of_lt h3] at hii
  have h4 := strip_in L₂ L₃ (S.mono (by omega) (by omega)) hi' (image_mono (inter_subset_left : Dl
      _ _ _ _ _ _ ⊆ _) h)
  rw [hii] at h4
  refine disjoint_left.1 (petal_strip L₂ h3 fun h5 => hqj ?_) (mem_image_of_mem _ hw) h4
  -- the index of the petal
  have h6 : k * n (l + 1) + (i + (s - j - 1) * n l) ≡ i + (q - 1) * n l [MOD n (l + 1)] :=
      by rw [Nat.ModEq, h5, Nat.mod_eq_of_lt h3]
  have h7 := h6.add_right ((j + 1) * n l)
  obtain ⟨g, rfl⟩ := hs
  have h8 : k * n (l + 1) + (i + (q * g - j - 1) * n l) + (j + 1) * n l = i + n (l + 1) * (k + g)
      := by
    obtain ⟨r, hr⟩ : ∃ r, q * g = j + 1 + r := ⟨q * g - j - 1, by omega⟩
    rw [hr, show j + 1 + r - j - 1 = r by omega]
    have : n (l + 1) * g = (j + 1 + r) * n l := by rw [← hr, hPq]; ring
    linear_combination -this
  have h9 : i + (q - 1) * n l + (j + 1) * n l = i + n l * (q + j) := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  rw [h8, h9] at h7
  have h10 : i + n (l + 1) * (k + g) ≡ i + 0 [MOD n (l + 1)] := by rw [Nat.ModEq,
      Nat.add_mul_mod_self_left, add_zero]
  have h11 := (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' i (h7.symm.trans h10)))
  rw [hPq] at h11
  exact (Nat.dvd_add_right dvd_rfl).1 (Nat.dvd_of_mul_dvd_mul_left hP h11)

/-- the places of the four fat obstacles, and of the two thin ones, of `Case1` -/
lemma places {q : ℕ} (hq : 2 ≤ q) :
    (∀ j ∈ ({q - 1, q + 1, 2 * q - 1, 2 * q + 1} : Set ℕ), j < s0 q ∧ ¬q ∣ j) ∧
      ∀ j ∈ ({q, 2 * q} : Set ℕ), j < s0 q ∧ q ∣ j :=
  by
  have h := (s0_spec (show 0 < q by omega)).2.1
  have h1 : ¬q ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  constructor
  · rintro j (rfl | rfl | rfl | rfl)
    · exact
        ⟨by omega, fun h => h1 (by
              have := Nat.dvd_sub (dvd_refl q) h
              rwa [show q - (q - 1) = 1 by omega] at this)⟩
    · exact ⟨by omega, fun h => h1 ((Nat.dvd_add_right dvd_rfl).1 h)⟩
    · exact
        ⟨by omega, fun h =>
          h1
            (by
              have hdiv := Nat.dvd_sub (Dvd.intro_left 2 rfl : q ∣ 2 * q) h
              rwa [show 2 * q - (2 * q - 1) = 1 by omega] at hdiv)⟩
    · exact
        ⟨by omega, fun h => h1 ((Nat.dvd_add_right (Dvd.intro_left 2 rfl : q ∣ 2 * q)).1 h)⟩
  · rintro j (rfl | rfl)
    exacts [⟨by omega, dvd_rfl⟩, ⟨by omega, Dvd.intro_left 2 rfl⟩]

/-- the flower is in the petal of the level `l` -/
lemma flower_pet (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) : Bsh c (n l) (n (l + 1)) (i + 1) ⊆ (f c)^[i] '' K l :=
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  rw [Hx.bsh_fr (q := n (l + 1) / n l) (Nat.mul_div_cancel' (S.dvd l (by omega))).symm hi]
  exact image_mono Hx.fr_sub

/-- **(d), first half**: the flower is before the place 1. -/
theorem flower_clos (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) :
    Bsh c (n l) (n (l + 1)) (i + 1) ⊆ closure (Gs c l n t t' x i 1) :=
  by
  have S₂ := nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)
  have Hx := cx_of S₂ hl C
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := obst S₂ hl C i hi (l + 1) (Or.inl rfl) 0 _ rfl
  rw [Hx.bsh_fr (q := n (l + 1) / n l) (Nat.mul_div_cancel' (S.dvd l (by omega))).symm hi]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, hr, u, hu, rfl⟩ := mem_iUnion₂.1 hw
  exact h r (Finset.mem_range.1 hr) ⟨u, hu, by rw [iter_add]⟩

/--
**(e)**: a connected set over the level `l + 1` that meets the flower is in the petal, and is
mapped into the trees of the level `l + 1`.
-/
theorem case_e (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) (s M i₀ : ℕ) {E : Set ℂ}
    (hE : IsPreconnected E) (hEl : E ⊆ (f c)^[s * n l] ⁻¹' PBw.Lit c (n (l + 1)))
    (hne : (E ∩ Bsh c (n l) (n (l + 1)) (i + 1)).Nonempty) :
    E ⊆ (f c)^[i] '' K l ∧
      E ⊆
        Cmp c n l (i + 1) (s * n l) ∩
          (f c)^[s * n l] ⁻¹'
            Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1)) M i₀
              (Bsh c (n (l - 1)) (n l) (i + 1)) :=
  by
  have L := S.lv l hl (by omega)
  have L₂ := S.lv (l + 1) (by omega) (by omega)
  have ho := fun u (hu : u ∈ E) => lit_off L L₂ (S.mono (by omega) (by omega)) (hEl hu)
  have h1 :=
    in_petal L hE (fun u hu => (ho u hu).1) (fun u hu => (ho u hu).2) hi
      (hne.mono (inter_subset_inter_right _ (flower_pet S hl C hi)))
  refine ⟨h1, fun z hz => ⟨sub_cmp H S hl _ (h1 hz), ?_⟩⟩
  obtain ⟨u, hu, rfl⟩ := h1 hz
  have h2 := turn_bush H S hl s (i := i) hu
  obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 (hEl hz)
  rw [L₂.kn, ← image_comp, ← Function.iterate_add] at hr
  obtain ⟨w, hw, e⟩ := hr
  rw [mem_preimage, ← e]; rw [← e] at h2
  exact pet_tre L₂ hw h2 M i₀

/-- **(d), second half**: the flower is mapped into the trees of the level `l + 1`. -/
theorem case_d (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) (s M i₀ : ℕ) :
    Bsh c (n l) (n (l + 1)) (i + 1) ⊆
      Cmp c n l (i + 1) (s * n l) ∩
        (f c)^[s * n l] ⁻¹'
          Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1)) M i₀
            (Bsh c (n (l - 1)) (n l) (i + 1)) :=
  fun z hz =>
  (case_e H S hl C hi s M i₀ isPreconnected_singleton
        (singleton_subset_iff.2
          (Pt.lit_inv (H.ch (l + 1) (by omega)) _
            (Pt.bsh_lit (H.ch (l + 1) (by omega)) (i + 1) hz)))
        ⟨z, rfl, hz⟩).2
    rfl
end

end MLC.Wv
