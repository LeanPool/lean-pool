/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcT
public import LeanPool.MandelbrotLocalConnectivity.GrE

/-!
# The inner stars of a chain: `Strs`

`notes-review/AL-blueprint-C.md`, section 3; `AL-proof.md`, 9.1 and (S2, inner). `C` is a chain
with last level `N ≥ 2`, `p = n (N - 1)`, `m = n (N - 2)`; the inner centers are the orbit of `y
(N - 1)`, of period `m`.

* `adj_of_no`: a center faces a flower if no center separates them (the converse of `Gr.adj_no`).
* `adj_iff`: `f^i (y (N - 1))` faces the flower `j` if and only if `i = j - 1` mod `m`.
* `gap_fl`: the flower `j` is in the gap at `f^(j-1) (y (N - 1))` that begins at the ray `2^(j-1)
  t`; this gap ends at the ray `2^(j-1) t'`.
* **The turn** `t₀`: `t' = 2^t₀ t` mod 1 (`SameOrb`). So the gap of the flower `j + t₀` is the
  next one. No rotation number is used.
* `deg_le`: a center faces at most as many flowers as it has rays, at most `b`.
* **`strs_chain`**.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Nc
open MLC.StarRot MLC.Prim MLC.Rg MLC.Tun MLC.Btt MLC.LitRen

section
variable {c : ℂ} {r : ℝ → ℝ → ℂ} {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ} {Z : Set ℂ}

/-- **a center faces a flower if no center separates them** -/
theorem adj_of_no (N : Nest c r p q K a θ Z) {z : ℂ} (hz : z ∈ Z) (hA : (An r z).Nonempty)
    {j : ZMod p} (hno : ∀ w ∈ Z, w ≠ z → ¬SepA r w (An r z) (An r (a j))) :
    Gr.Adj r a θ Z z j := by
  obtain ⟨g, X⟩ := N.dyn
  have E := N.ex
  obtain ⟨l, rfl⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j
  set α := θ l with hα
  have hαl : Ld r α (a (fl l)) := N.land l
  have hza : z ≠ a (fl l) := fun e =>
    N.z_off z hz l
      (e ▸ N.mem l)
        -- the last ray `x` of `z` before `α`
  obtain ⟨x₀, hx₀⟩ := hA
  have hx₀ : Ld r x₀ z := hx₀
  have f1 : {x | Ld r x z ∧ x ∈ Icc (α - 1) α}.Finite :=
    (Ga.th_fin N (α - 1) α).subset fun x hx => ⟨Or.inr ⟨z, hz, hx.1⟩, hx.2⟩
  obtain ⟨k, ⟨k1, k2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos x₀ (α - 1)
  rw [zsmul_eq_mul, mul_one] at k1 k2
  obtain ⟨x, ⟨hx, x1, x2⟩, x3⟩ :=
    f1.exists_maximalFor id _ ⟨x₀ + k, E.ld_add k hx₀, k1, by linarith⟩
  have x2 : x < α := lt_of_le_of_ne x2 fun e => hza (tendsto_nhds_unique hx (e ▸ hαl))
  have x4 : ∀ s, Ld r s z → x < s → s ≤ α → False := fun s hs h1 h2 =>
    absurd (x3 (j := s) ⟨hs, by linarith, h2⟩ h1.le)
      (not_le.2 h1)
        -- the next angle `s` in play
  have f2 : {s | s ∈ Th r a Z ∧ s ∈ Ioc x α}.Finite :=
    (Ga.th_fin N x α).subset fun s hs => ⟨hs.1, hs.2.1.le, hs.2.2⟩
  obtain ⟨s, ⟨hs, s1, s2⟩, s3⟩ := f2.exists_minimalFor id _ ⟨α, Or.inl ⟨_, hαl⟩, x2, le_rfl⟩
  have s4 : ∀ u ∈ Th r a Z, u ∉ Ioo x s := fun u hu h =>
    absurd (s3 (j := u) ⟨hu, h.1, h.2.le.trans s2⟩ h.2.le) (not_le.2 h.2)
  rcases hs with ⟨i, hs⟩ | ⟨w, hw, hs⟩
  · have hik : Gr.Adj r a θ Z z i :=
      by
      obtain ⟨i', rfl, n, hn⟩ := N.all s i hs
      refine ⟨x, i', hx, rfl, n, ?_⟩
      rw [← hn]
      intro u hu
      rw [min_eq_left s1.le, max_eq_right s1.le]
      exact s4 u hu
    by_cases h : i = fl l
    · exact h ▸ hik
    exfalso
    obtain ⟨w, hw, hsep⟩ := N.sepF _ _ h
    have hwz : w ≠ z := by
      rintro rfl
      obtain ⟨u, u1, u2⟩ := Gr.sep_btw E hsep (s := s) (t := α) hs hαl
      rw [min_eq_left s2, max_eq_right s2] at u2
      exact x4 u u1 (s1.trans u2.1) u2.2.le
    obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := hsep
    rcases Gr.coh_an X (N.z_sub hz) (N.z_sub hw) hwz.symm u v h1 h2 h3 h4 with h7 | h7
    · exact hno w hw hwz ⟨u, v, h1, h2, h3, h4, h7, h6⟩
    · obtain ⟨u', u1, u2⟩ :=
        Gr.sep_btw E (y := w) (A := An r (a i)) (B := An r z) ⟨u, v, h1, h2, h3, h4, h5, h7⟩
          (s := s) (t := x) hs hx
      rw [min_eq_right s1.le, max_eq_left s1.le] at u2
      exact s4 u' (Or.inr ⟨w, hw, u1⟩) u2
  · exfalso
    have hwz : z ≠ w := by rintro rfl; exact x4 s hs s1 s2
    obtain ⟨i, hi⟩ := N.sepZ z hz w hw hwz
    obtain ⟨u, u1, u2⟩ := Gr.sep_btw E hi (s := x) (t := s) hx hs
    rw [min_eq_left s1.le, max_eq_right s1.le] at u2
    exact s4 u (Or.inl ⟨i, u1⟩) u2
end

section
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- a residue class in an interval -/
lemma class_card {P m : ℕ} (hm : 0 < m) (hd : m ∣ P) (i : ℕ) :
    ((Finset.range P).filter fun e => e % m = i % m).card = P / m :=
  by
  obtain ⟨d, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm]
  have h1 := Nat.mod_lt i hm
  conv_rhs => rw [← Finset.card_range d]
  refine
    (Finset.card_bij (fun k _ => i % m + m * k) (fun k hk => ?_) (fun a _ b _ h => ?_)
        fun e he => ?_).symm
  · have h2 := Finset.mem_range.1 hk
    refine
      Finset.mem_filter.2
        ⟨Finset.mem_range.2 ?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_mod]⟩
    calc
      i % m + m * k < m + m * k := by omega
      _ = m * (k + 1) := by ring
      _ ≤ m * d := Nat.mul_le_mul_left m h2
  · exact Nat.eq_of_mul_eq_mul_left hm (by simpa using h)
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 he
    have h2 := Finset.mem_range.1 h2
    exact ⟨e / m, Finset.mem_range.2 (Nat.div_lt_of_lt_mul h2), by
      rw [← h3]
      exact Nat.mod_add_div e m⟩

/-- an inner center and its flower are in one little set of the level `N - 1` -/
lemma base_petal (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (e : ℕ) :
    ∃ l < n (N - 1),
      l = (e + 1) % n (N - 1) ∧
        (f c)^[e] (y (N - 1)) ∈ (f c)^[l] '' Kn c (n (N - 1)) ∧
          (f c)^[e] (y N) ∈ (f c)^[l] '' Kn c (n (N - 1)) :=
  by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 + 1 := ⟨N - 2, by omega⟩
  obtain ⟨y', K, S⟩ := exists_nst C
  simp only [Nat.add_sub_cancel]
  have L := S.lv (M + 1) (by omega) (by omega)
  have L₂ := S.lv (M + 1 + 1) (by omega) le_rfl
  have T : Pet c (n (M + 1)) (y (M + 1)) (K (M + 1)) :=
    exists_pet (C.po M (by omega)) (C.mem M (by omega)).1 (C.mem M (by omega)).2 L
  have h2 : (f c)^[(e + 1) % n (M + 1)] '' Kn c (n (M + 1)) = (f c)^[e] '' K (M + 1) := by
    rw [← image_mod T.cyc, T.succ]
  exact ⟨_, Nat.mod_lt _ L.hn, rfl, by rw [h2]; exact mem_image_of_mem _ L.I.ymem, by
    rw [h2]
    exact mem_image_of_mem _ ((L.K_sub L₂ (S.mono (Nat.lt_succ_self _) le_rfl)).1 L₂.I.ymem)⟩

variable {p q : ℕ} [NeZero p] [NeZero q] {K : Pt p q → Set ℂ} {θ : Pt p q → ℝ}

/-- **the flowers that an inner center faces** -/
theorem adj_iff (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (hp : p = n (N - 1))
    (H : Nest c (Rb c) p q K (fun j => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)) {i : ℕ}
    {j : ZMod p} :
    Gr.Adj (Rb c) (fun j : ZMod p => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)
        ((f c)^[i] (y (N - 1))) j ↔
      (f c)^[i] (y (N - 1)) = (f c)^[(j - 1).val] (y (N - 1)) :=
  by
  obtain ⟨g, X⟩ := H.dyn
  have C' := chain_pred C hN
  obtain ⟨y', K', S⟩ := exists_nst C
  have L := S.lv (N - 1) (by omega) (by omega)
  set e := (j - 1).val with he
  obtain ⟨l₀, h0, h0', z1, z2⟩ := base_petal C hN e
  have hZ : ∀ i, (f c)^[i] (y (N - 1)) ∈ Cen c N y := fun i =>
    ⟨N - 1, by omega, by omega, i, rfl⟩
  obtain ⟨lj, hlj⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j
  have ha : (f c)^[e] (y N) ∈ K lj := by have := H.mem lj; rwa [hlj] at this
  constructor
  · rintro ⟨x, l, hx, rfl, m, hm⟩
    obtain ⟨l', hl', w1, w2⟩ :=
      Gr.inner_petal C hN (i := i) (e := e)
        ⟨x, _, hx, X.ld_add m (H.land l), fun s ⟨e', he'⟩ =>
          hm s
            (Or.inl
              ⟨(e' : ZMod p) + 1,
                by
                obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
                have h1 :
                  (f c)^[((e' : ZMod p) + 1 - 1).val] (y (M + 1)) =
                    (f c)^[e'] (y (M + 1)) :=
                  by rw [S.cast_iff hp, ZMod.natCast_zmod_val]; ring
                beta_reduce; rw [h1]; exact he'⟩)⟩
          -- the cusp is in one little set only
    have h1 : l' = l₀ := by
      by_contra hne
      refine H.z_off _ (hZ (l' + (n (N - 1) - 1))) lj ?_
      rw [Function.iterate_add_apply, ← (lit_meet C' hl' h0 hne w2 z2).2]; exact ha
    subst h1
    obtain ⟨l₁, h1, h1', v1, -⟩ := base_petal C hN i
    have key :
      ∀ u, u = (l' + (n (N - 1) - 1)) → (f c)^[e] (y (N - 1)) = (f c)^[u] (y (N - 1)) :=
      fun u hu => by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 + 1 := ⟨N - 2, by omega⟩
      rw [hu, h0']; simp only [Nat.add_sub_cancel]
      rw [S.eq_iff (by omega)]
      have h3 : n M ∣ n (M + 1) := S.dvd M (by omega)
      have h4 : 0 < n (M + 1) := L.hn
      have h5 : ((e + 1) % n (M + 1) + (n (M + 1) - 1)) % n (M + 1) = e % n (M + 1) := by
        rw [Nat.mod_add_mod, show e + 1 + (n (M + 1) - 1) = e + n (M + 1) by omega,
          Nat.add_mod_right]
      exact
        (Nat.mod_mod_of_dvd _ h3).symm.trans
          ((congrArg (· % n M) h5.symm).trans (Nat.mod_mod_of_dvd _ h3))
    by_cases h2 : l₁ = l'
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 + 1 := ⟨N - 2, by omega⟩
      simp only [Nat.add_sub_cancel] at *
      rw [S.eq_iff (by omega)]
      have h3 : n M ∣ n (M + 1) := S.dvd M (by omega)
      have h4 : (i + 1) % n (M + 1) = (e + 1) % n (M + 1) := by rw [← h1', ← h0', h2]
      have h5 : i % n (M + 1) = e % n (M + 1) := Nat.ModEq.add_right_cancel' 1 h4
      rw [← Nat.mod_mod_of_dvd _ h3, h5, Nat.mod_mod_of_dvd _ h3]
    · rw [key _ rfl, Function.iterate_add_apply]
      exact (lit_meet C' hl' h1 (Ne.symm h2) w1 v1).2
  · intro h
    rw [h]
    refine adj_of_no H (hZ e) ⟨_, L.ld_u e⟩ fun w hw hwz => ?_
    have hPF : (f c)^[l₀] '' Kn c (n (N - 1)) ⊆ fill c :=
      by
      rintro _ ⟨u, hu, rfl⟩
      rw [L.kn] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      exact X.mem_iter (X.mem_iter (L.I.sub hv) _) _
    have hx := L.ld_u e
    have hα := (H.land lj)
    rw [hlj] at hα
    by_cases hwP : w ∈ (f c)^[l₀] '' Kn c (n (N - 1))
    · have hc : IsPreconnected ((f c)^[l₀] '' Kn c (n (N - 1)) \ { w }) :=
        by
        obtain ⟨k, h1, h2, e', he'⟩ := id hw
        rcases Nat.lt_or_ge k (N - 1) with h3 | h3
        · exact absurd hwP (Gr.cen_off C' ⟨k, h1, h3, e', he'⟩ l₀)
        · obtain rfl : k = N - 1 := by omega
          exact cut_pre C hN 0 h0 hwP ⟨e', he'⟩
      exact
        Gr.conn_no_sep X hc (sdiff_subset.trans hPF) (H.z_sub hw) (fun h => h.2 rfl)
          ⟨z1, hwz.symm⟩ ⟨z2, fun h => H.z_off _ hw lj (h ▸ ha)⟩ hx hα
    · obtain ⟨-, -, -, ⟨K₂, T⟩, -⟩ := lvl_facts C'
      exact Gr.conn_no_sep X (T.conn_i l₀).isPreconnected hPF (H.z_sub hw) hwP z1 z2 hx hα

/-- **a center faces at most `n k / n (k - 1)` flowers** -/
theorem deg_le (C : Chain c N n t t' ρ y)
    (H : Nest c (Rb c) p q K (fun j => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)) {k : ℕ}
    (hk : k + 1 < N) (i : ℕ) :
    {j |
          Gr.Adj (Rb c) (fun j : ZMod p => (f c)^[(j - 1).val] (y N)) θ (Cen c N y)
            ((f c)^[i] (y (k + 1))) j}.ncard ≤
      n (k + 1) / n k :=
  by
  classical
  obtain ⟨g, X⟩ := H.dyn
  obtain ⟨y', K', S⟩ := exists_nst C
  have L := S.lv (k + 1) (by omega) (by omega)
  set z := (f c)^[i] (y (k + 1)) with hz
  have hZ : z ∈ Cen c N y := ⟨k + 1, by omega, hk, i, rfl⟩
  have hg :
    ∀ j : ZMod p,
      ∃ e,
        e < n (k + 1) ∧
          (f c)^[e] (y (k + 1)) = z ∧
            InA (An (Rb c) ((f c)^[(j - 1).val] (y N))) (2 ^ e * t (k + 1))
              (2 ^ e * t (k + 1) + gp (t (k + 1)) (t' (k + 1)) e) :=
    fun j => by
    obtain ⟨l, hl⟩ : ∃ l : Pt p q, fl l = j := Ga.fl_surj j
    have h1 := H.mem l; have h2 := H.land l
    rw [hl] at h1 h2
    exact
      L.exists_gap (S.sat (k + 1) (by omega) (by omega)) (H.sub l h1)
        (fun h => H.z_off z hZ l (by rw [← show _ = z from h]; exact h1)) ⟨_, h2⟩
  choose e e1 e2 e3 using hg
  rw [← class_card (S.n_pos (by omega)) (S.dvd k (by omega)) i, ← ncard_coe_finset]
  refine
    ncard_le_ncard_of_injOn e (fun j _ => ?_) (fun j hj j' hj' h => ?_)
      (Finset.finite_toSet _)
  · exact
      Finset.mem_coe.2
        (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (e1 j), (S.eq_iff (by omega) _ _).1 (e2 j)⟩)
  · by_contra hne
    have h1 := sep_of_adj H hZ hne hj hj'
    have an : ∀ j : ZMod p, (An (Rb c) ((f c)^[(j - 1).val] (y N))).Nonempty := fun j =>
      S.an_ne (by omega) le_rfl _
    obtain ⟨x, hx⟩ := an j; obtain ⟨x', hx'⟩ := an j'
    obtain ⟨m, m1, m2⟩ := e3 j x hx; obtain ⟨m', m3, m4⟩ := e3 j' x' hx'
    rw [← h] at m3 m4
    obtain ⟨u, u1, u2, u3⟩ :=
      Gr.sep_btw X.toEx h1 (s := x + m) (t := x' + m') (X.ld_add m hx) (X.ld_add m' hx')
    exact
      L.gap (e1 j).le (by rw [e2 j]; exact u1)
        ⟨(lt_min m1 m3).trans u2, u3.trans (max_lt m2 m4)⟩

/-! ## The turn -/

/--
**the gap of a flower**: at `z = f^(j-1) (y (N - 1))` it goes from the ray `α j` to the next ray
at `z`; and that is the ray `α (j + t₀)`
-/
theorem gap_fl (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) (hp : p = n (N - 1)) :
    ∃ t₀ ≤ p,
      ∃ w : ZMod p → ℝ,
        ∀ j : ZMod p,
          (Ld (Rb c) (2 ^ (j - 1).val * t (N - 1)) ((f c)^[(j - 1).val] (y (N - 1))) ∧
              Ld (Rb c) (2 ^ (j - 1).val * t (N - 1) + w j)
                  ((f c)^[(j - 1).val] (y (N - 1))) ∧
                0 < w j ∧ w j < 1) ∧
            InA (An (Rb c) ((f c)^[(j - 1).val] (y N))) (2 ^ (j - 1).val * t (N - 1))
                (2 ^ (j - 1).val * t (N - 1) + w j) ∧
              (∀ x,
                  Ld (Rb c) x ((f c)^[(j - 1).val] (y (N - 1))) →
                    x ∉
                      Ioo (2 ^ (j - 1).val * t (N - 1))
                        (2 ^ (j - 1).val * t (N - 1) + w j)) ∧
                (∃ k : ℤ,
                    2 ^ (j - 1).val * t (N - 1) + w j =
                      2 ^ (j + t₀ - 1).val * t (N - 1) + k) ∧
                  ∀ (j' : ZMod p) (k : ℤ),
                    2 ^ (j - 1).val * t (N - 1) = 2 ^ (j' - 1).val * t (N - 1) + k →
                      j = j' :=
  by
  obtain ⟨y', K', S⟩ := exists_nst C
  have L := S.lv (N - 1) (by omega) (by omega)
  have L₂ := S.lv N (by omega) le_rfl
  have hlt : n (N - 1) < n N := S.mono (by omega) le_rfl
  have hn : 0 < n (N - 1) := L.hn
  obtain ⟨k₀, m₀, h0⟩ := S.sat (N - 1) (by omega) (by omega)
  have hv : ∀ j : ZMod p, (j - 1).val < n (N - 1) := fun j => hp ▸ ZMod.val_lt _
  refine
    ⟨k₀ % n (N - 1), by rw [hp]; exact (Nat.mod_lt _ hn).le, fun j =>
      gp (t (N - 1)) (t' (N - 1)) (j - 1).val, fun j => ?_⟩
  refine
    ⟨⟨L.ld_u _, L.ld_v _, L.gp_pos (hv j).le, Rg.Lv.gp_lt _⟩, fun x hx => ?_, fun x hx =>
      L.gap (hv j).le hx, ?_, fun j' k hk => ?_⟩
  · have h1 := L.in_strip L₂ hlt (j - 1).val
    rw [Nat.mod_eq_of_lt (hv j)] at h1
    exact
      L.ang_in (hv j) one_pos
        (L.ray_strip (hv j).le (S.y_fill (by omega) le_rfl _) h1 hx
          (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  · obtain ⟨k, hk⟩ := Rg.Lv.gp_eq (t := t (N - 1)) (t' := t' (N - 1)) (j - 1).val
    have h1 :
      ((j - 1).val + k₀) % n (N - 1) =
        (j + ((k₀ % n (N - 1) : ℕ) : ZMod p) - 1).val % n (N - 1) :=
      by
      rw [← hp, ← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_mod]; ring
    obtain ⟨k', hk'⟩ := pow_eq_mod L.A.C.perAng h1
    refine ⟨k' + 2 ^ (j - 1).val * m₀ + k, ?_⟩
    rw [hk, h0, mul_add, ← mul_assoc, ← pow_add, hk']
    push_cast
    ring
  · have h1 := pow_inj hn L.A.C.perAng hk
    rw [Nat.mod_eq_of_lt (hv j), Nat.mod_eq_of_lt (hv j')] at h1
    have := ZMod.val_injective p h1
    linear_combination this

/-- **The inner stars of a chain.** -/
theorem strs_chain (C : Chain c N n t t' ρ y) (hN : 2 ≤ N) {b : ℕ} (hb : ∀ k < N, n (k + 1)
    ≤ b * n k) (hp : p = n (N - 1)) (H : Nest c (Rb c) p q K (fun j => (f c)^[(j - 1).val] (y N))
    θ (Cen c N y)) :
    ∃ t₀, Strs c (Rb c) (fun j : ZMod p => (f c)^[(j - 1).val] (y N)) θ (Cen c N y) {z | ∃ i, z =
        (f c)^[i] (y (N - 1))} b (n (N - 1) / n (N - 2)) t₀ := by
  classical
  obtain ⟨g, X⟩ := H.dyn
  obtain ⟨t₀, ht, w, W⟩ := gap_fl C hN hp
  obtain ⟨y', K', S⟩ := exists_nst C
  have L := S.lv (N - 1) (by omega) (by omega)
  have hsub : {z | ∃ i, z = (f c)^[i] (y (N - 1))} ⊆ Cen c N y :=
      by rintro z ⟨i, rfl⟩; exact ⟨N - 1, by omega, by omega, i, rfl⟩
  have hq : ∀ k < N, n (k + 1) / n k ≤ b := fun k hk => Nat.div_le_of_le_mul
      (by rw [mul_comm]; exact hb k hk)
  have eM : N - 1 = N - 2 + 1 := by omega
  have m0 : 0 < n (N - 2) := S.n_pos (by omega)
  have hdv : n (N - 2) ∣ n (N - 1) := by have := S.dvd (N - 2) (by omega); rwa [← eM] at this
  have heq : ∀ i j, (f c)^[i] (y (N - 1)) = (f c)^[j] (y (N - 1)) ↔ i % n (N - 2) = j % n (N - 2)
      := fun i j => by have := S.eq_iff (k := N - 2) (by omega) i j; rwa [← eM] at this
  -- the next flower is at the same center
  have hnext : ∀ j : ZMod p, (f c)^[(j + t₀ - 1).val] (y (N - 1)) = (f c)^[(j - 1).val]
      (y (N - 1)) := fun j => by
    obtain ⟨⟨-, h1, -, -⟩, -, -, ⟨k, hk⟩, -⟩ := W j
    rw [hk] at h1
    exact tendsto_nhds_unique (X.ld_add k (W (j + t₀)).1.1) h1
  have hfix : ∀ i s, (f c)^[n (N - 2) * s] ((f c)^[i] (y (N - 1))) = (f c)^[i] (y (N - 1)) :=
      fun i s => by rw [iter_add, heq]; simp
  have ht₀ : n (N - 2) ∣ t₀ := by
    have h1 := hnext 1
    rw [sub_self, ZMod.val_zero, show (1 + (t₀ : ZMod p) - 1) = t₀ by ring, heq, ZMod.val_natCast,
        Nat.zero_mod, hp, Nat.mod_mod_of_dvd _ hdv] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  refine ⟨t₀, ⟨Nat.div_pos (Nat.le_of_dvd L.hn hdv) m0, by have := hq (N - 2) (by omega); rwa [←
      eM] at this, hsub, ?_, ?_, fun j => ?_, ?_, ht, ?_, ?_, ?_⟩⟩
  · rintro z ⟨k, h1, h2, i, rfl⟩ h3
    have h4 : k + 1 < N := by
      by_contra h
      obtain rfl : k = N - 1 := by omega
      exact h3 ⟨i, rfl⟩
    exact Gr.outer C hp h1 h4 i
  · rintro z ⟨k, h1, h2, i, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact (deg_le C H h2 i).trans (hq k (by omega))
  · exact ⟨_, ⟨⟨_, rfl⟩, (adj_iff C hN hp H).2 rfl⟩,
    by rintro z ⟨⟨i, rfl⟩, h⟩; exact (adj_iff C hN hp H).1 h⟩
  · rintro z ⟨i, rfl⟩
    rw [← class_card m0 hdv i, ← ncard_coe_finset]
    refine ncard_congr (fun j _ => (j - 1).val) (fun j hj => ?_) (fun j j' _ _ h => ?_)
        fun e he => ?_
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hp ▸ ZMod.val_lt _),
        ((heq _ _).1 ((adj_iff C hN hp H).1 hj)).symm⟩)
    · linear_combination ZMod.val_injective p h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
      have h3 : ((e : ZMod p) + 1 - 1).val = e := by rw [add_sub_cancel_right,
          ZMod.val_natCast_of_lt (hp ▸ Finset.mem_range.1 h1)]
      exact ⟨(e : ZMod p) + 1, (adj_iff C hN hp H).2 ((heq _ _).2 (by rw [h3, h2])), h3⟩
  · rintro z ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := ht₀; obtain ⟨d', hd'⟩ := hdv
    exact ⟨by rw [hd]; exact hfix i d, by rw [hp, hd']; exact hfix i d'⟩
  · rintro z ⟨i, rfl⟩ j hj w' s hs hne
    exact Gr.inner C hN hp H hj hne hs
  · rintro z ⟨e, rfl⟩ i j hi hj hij
    have hi := (adj_iff C hN hp H).1 hi; have hj := (adj_iff C hN hp H).1 hj
    set z := (f c)^[e] (y (N - 1))
    by_cases hc1 : j = i + t₀
    · exact .inl hc1
    by_cases hc2 : i = j + t₀
    · exact .inr (.inl hc2)
    refine .inr (.inr ?_)
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, ⟨k₁, a7⟩, a8⟩ := W i
    obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6, ⟨k₂, b7⟩, b8⟩ := W j
    obtain ⟨⟨c1, -, -, -⟩, c5, c6, -, c8⟩ := W (i + t₀)
    obtain ⟨⟨d1, -, -, -⟩, d5, d6, -, d8⟩ := W (j + t₀)
    rw [hnext i] at c1 c6; rw [hnext j] at d1 d6
    rw [← hi] at a1 a2 a6 c1 c6; rw [← hj] at b1 b2 b6 d1 d6
    set αi := 2 ^ (i - 1).val * t (N - 1); set αj := 2 ^ (j - 1).val * t (N - 1)
    set βi := 2 ^ (i + t₀ - 1).val * t (N - 1); set βj := 2 ^ (j + t₀ - 1).val * t (N - 1)
    obtain ⟨k, ⟨k1, k2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos αj αi
    rw [zsmul_eq_mul, mul_one] at k1 k2
    have r3 : Ld (Rb c) (αj + k) z := X.ld_add k b1
    have r1 : Ld (Rb c) (αi + 1) z := by simpa using X.ld_add 1 a1
    have h1 : αi < αj + k := lt_of_le_of_ne k1 fun h => hij (a8 j k h)
    have h2 : αi + w i < αj + k := by
      refine lt_of_le_of_ne (by by_contra! h; exact a6 _ r3 ⟨h1, h⟩) fun h => hc1 (b8 _ (k₁ - k)
          (by push_cast; linarith))
    have h3 : αj + k + w j < αi + 1 := by
      refine lt_of_le_of_ne ?_ fun h => hc2 (a8 _ (k₂ + k - 1) (by push_cast; linarith))
      by_contra! h
      have := b6 _ (X.ld_add (-k) r1)
      exact this ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h4 : βi + k₁ + w (i + t₀) ≤ αj + k := by
      by_contra! h
      exact c6 _ (X.ld_add (-k₁) r3) ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h5 : βj + (k₂ + k) + w (j + t₀) ≤ αi + 1 := by
      by_contra! h
      exact d6 _ (X.ld_add (-(k₂ + k)) r1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    refine ⟨αi, αi + w i, αj + k, αj + k + w j, a1, a2, r3, by have := X.ld_add k b2; rwa [show αj
        + w j + (k : ℝ) = αj + k + w j by ring] at this, by linarith, h2, by linarith, h3, a5, ?_,
        ?_, ?_⟩
    · exact (c5.shift k₁).mono (by linarith) (by linarith)
    · exact (b5.shift k).mono le_rfl (by linarith)
    · exact (d5.shift (k₂ + k)).mono (by push_cast; linarith) (by push_cast; linarith)
end
end MLC.Nc
