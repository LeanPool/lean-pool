/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvU
public import LeanPool.MandelbrotLocalConnectivity.WvT

/-!
# Waves, E6: the obstacle `P_0`, the island of time 1 and the region outside the two rays

`SS = f^i (Ob … (l+1) 0)`, the petal of the level `l+1` between `x 0` and `x 1`; `II = Il … i 1`,
the island of time 1; `X₂` = the angles of a side of `SS`, as in `Case2`.

* `ss_rg2`, `ss_flower`, `ss_isl`, `x1_ss`: `SS` with the two rays; it is in the flower and in the
  island, and contains `f^i (x 1)`;
* `x2_land`: the ray `e1` of the place 2 ends in the island, off `SS`;
* `e1_land`, `isl_facts`, `two_rays`, `isl_tree`: the ray `e1`; the island is a full continuum,
  two of its rays have one image, and it is mapped into the fat tree;
* `x2_ord`: `e1 ≤ X₂.1 < X₂.2 < e2 < e1 + 1`; for `q = 2` there can be equality;
* **`outside`**: what is not in the sector `Gs … i 1` is in the region outside the two rays of
  `X₂`, without `f^i (x 1)`, and without the ray `e1` if it is a ray of `X₂`; **`outside₂`**: for
  the sector `Gs … i 2` there is no exception;
-/

public section

open Set Filter Topology Metric Complex

namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg MLC.PBw MLC.Wd MLC.Tun
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- the first ray with its base point is in the closure of the sector -/
lemma ry_clos {c x : ℂ} {a a' : ℝ} (hc : c ∈ M) (hx : x ∈ fill c) (h0 : a < a')
    (h1 : a' < a + 1) (l : Ld (Rb c) a x) : ry (Rb c) x a ⊆ closure (Sec (Rb c) x a a') :=
  by
  have X := dynM hc
  have key : ∀ v > 0, Rb c a v ∈ closure (Sec (Rb c) x a a') := fun v hv =>
    by
    have h2 : ContinuousAt (fun θ' : ℝ => Rb c θ' v) a :=
      (X.cont.continuousAt
            ((isOpen_univ.prod isOpen_Ioi).mem_nhds (x := (a, v)) ⟨mem_univ _, hv⟩)).comp
        (f := fun θ' : ℝ => (θ', v)) (by fun_prop)
    refine
      h2.continuousWithinAt.mem_closure (s := Ioo a a') ?_ fun θ' h' =>
        X.mem_sec hx h0 h1 h' hv
    rw [closure_Ioo h0.ne]; exact ⟨le_rfl, h0.le⟩
  rintro w (rfl | ⟨v, hv, rfl⟩)
  · exact
      isClosed_closure.mem_of_tendsto l
        (by filter_upwards [self_mem_nhdsWithin] with v hv using key v hv)
  · exact key v hv

namespace Cx
variable {c y y' v v' : ℂ} {P m q : ℕ} {t t' s s' : ℝ} {K K₂ : Set ℂ} {x : ℕ → ℂ}
  (H : Cx c y y' v v' P m t t' s s' K K₂ x)
include H

/-- the point `x 1` is in the obstacle at the place 0 -/
lemma x1_obs : x 1 ∈ Obs c P t t' s s' x K₂ 0 :=
  by
  obtain ⟨n1, n2, n3, n4, n5⟩ := nums H.L
  have o := H.ord 0
  refine
    ⟨⟨ry_clos H.hc (H.xf 1) ((o.1.trans o.2.1).trans o.2.2)
          (by linarith [(H.l_io 0 H.hs).1.1, (H.l_io 0 H.hs').2.2]) (H.out 0).1
          (Or.inl rfl),
        fun h => ?_⟩,
      ?_⟩
  · exact
      connectedComponentIn_subset _ _ (H.cl_GO 0 (subset_closure h)) (Or.inl (Or.inl rfl))
  · rw [mem_preimage, zero_add, one_mul, H.step 0, H.zero]; exact H.L₂.I.ymem

/-- the obstacle at the place 0 is in the flower -/
lemma obs0_fr (hq : m = P * q) : Obs c P t t' s s' x K₂ 0 ⊆ Fr c P q K₂ := fun w hw =>
  by
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  have hP := H.L.hn
  have hq0 := H.q_pos hq
  have hwS := H.B_sub 0 hw.1
  have h1 : f c ((f c)^[P - 1] w) ∈ K₂ := by rw [Pb.Ctx.f_pred hP]; have := hw.2; rwa
      [mem_preimage, zero_add, one_mul] at this
  have h2 : (f c)^[P - 1] w ∈ (f c)^[m - 1] '' K₂ := by rw [kn_pre H.L₂]; exact h1
  obtain ⟨u, hu, e⟩ := h2
  have h3 : (f c)^[(q - 1) * P] u ∈ Fr c P q K₂ :=
    mem_iUnion₂.2 ⟨q - 1, Finset.mem_range.2 (by omega), u, hu, rfl⟩
  have h4 : (q - 1) * P + P = m := by
    rw [hq, Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left P hq0),
      mul_comm]
  have h5 : (f c)^[P - 1] w = (f c)^[P - 1] ((f c)^[(q - 1) * P] u) := by
    rw [iter_add, ← e]; congr 2; omega
  rw [X.inj_i (i := P - 1) (by omega) (subset_closure hwS) (K_clos H.L (H.fr_sub h3)) h5];
  exact h3

/-- the closed sector of a place is in the sector of the next place -/
lemma cl_gi {i : ℕ} (hi : i < P) (j : ℕ) :
    closure (Gi c P t t' s s' x i j) ⊆ Gi c P t t' s s' x i (j + 1) :=
  by
  have p : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨Φ, b, ε, N, X⟩ := H.ctx
  obtain ⟨κ, k0, k0', k1, k2, k3, k4, k5, k6⟩ := H.gi_ang hi j
  obtain ⟨κ', l0, l0', l1, l2, l3, l4, l5, l6⟩ := H.gi_ang hi (j + 1)
  obtain rfl : κ' = κ := l0'.trans k0'.symm
  obtain ⟨g0, g1, g2⟩ := H.gi_ld i j
  obtain ⟨g0', g1', g2'⟩ := H.gi_ld i (j + 1)
  have o := H.ord j; have o' := H.ord' j
  have m1 := mul_lt_mul_of_pos_left (o'.1.trans_lt o.1) p
  have m2 := mul_lt_mul_of_pos_left (o.2.2.trans_le o'.2) p
  unfold Gi
  rw [k0] at g2 ⊢; rw [l0] at g2' ⊢
  exact
    cl_grow H.hc g0 g0'
      (fun h => by
        have := H.inj (X.inj_i hi (K_clos H.L (H.mem _)) (K_clos H.L (H.mem _)) h); omega)
      m1 (by linarith) (by linarith) (by linarith) g1 g2 g1' g2'
end Cx

section
variable {b : ℕ} {c : ℂ} {l i : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {K : ℕ → Set ℂ} {x : ℕ → ℂ}

/-- **(a)** the obstacle with the two rays -/
theorem ss_rg2 (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) {X₂ : ℝ × ℝ} (lt : X₂.1 < X₂.2) (lt1 : X₂.2 < X₂.1 + 1) {z z' : ℂ}
    (hz : z ∈ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0)
    (hz' : z' ∈ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0) (lz : Ld (Rb c) X₂.1 z)
    (lz' : Ld (Rb c) X₂.2 z') :
    Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2 :=
  by
  have L := S.lv l hl (by omega)
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    obst (nst_cut S (by omega) (by omega)) hl C i hi (l + 1) (Or.inl rfl) 0 _ rfl
  exact
    ⟨L.hc, h1, h2.isPreconnected, h3,
      h4.trans (by rintro _ ⟨w, hw, rfl⟩; exact L.dyn.mem_iter (L.I.sub hw) i), hz, hz', lz,
      lz', lt, lt1⟩

/-- **(b)** the obstacle is in the flower -/
theorem ss_flower (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) :
    (f c)^[i] '' Ob c l n t t' K x (l + 1) 0 ⊆ Bsh c (n l) (n (l + 1)) (i + 1) :=
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  have hq := (Nat.mul_div_cancel' (S.dvd l (by omega))).symm
  rw [Hx.bsh_fr (q := n (l + 1) / n l) hq hi, ob_eq Hx]
  exact image_mono (Hx.obs0_fr hq)

/-- **(b)** the obstacle is in the island of time 1 -/
theorem ss_isl (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) :
    (f c)^[i] '' Ob c l n t t' K x (l + 1) 0 ⊆ Il c (n l) (n (l + 1)) (K l) i 1 :=
  fun z hz =>
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  have hq := (Nat.mul_div_cancel' (S.dvd l (by omega))).symm
  obtain ⟨h1, w, hw, e⟩ := ob_pet S hl C hi (Or.inl rfl) one_pos hz
  refine ⟨h1, ?_⟩
  rw [mem_preimage, e, Hx.bsh_fr (q := n (l + 1) / n l) hq hi,
    show i + (1 - 0 - 1) * n l = i by omega]
  exact mem_image_of_mem _ (Hx.K₂Fr hq hw)

/-- the point `f^i (x 1)` is in the obstacle -/
theorem x1_ss (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x) :
    (f c)^[i] (x 1) ∈ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0 :=
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  rw [ob_eq Hx]; exact mem_image_of_mem _ Hx.x1_obs

/-- **(d)** the ray `e1` of the place 1 ends in the flower -/
theorem e1_land (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) :
    Ld (Rb c) (e1 l n t t' i 1) ((f c)^[i] (x 1)) ∧
      (f c)^[i] (x 1) ∈ Bsh c (n l) (n (l + 1)) (i + 1) :=
  ⟨((cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C).gi_ld i 1).2.1,
    ss_flower S hl C hi (x1_ss S hl C)⟩

/-- **(d) at the place 2**: the ray `e1` ends in the island, off the obstacle -/
theorem x2_land (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) :
    Ld (Rb c) (e1 l n t t' i 2) ((f c)^[i] (x 2)) ∧
      (f c)^[i] (x 2) ∈ Il c (n l) (n (l + 1)) (K l) i 1 ∧
        (f c)^[i] (x 2) ∉ (f c)^[i] '' Ob c l n t t' K x (l + 1) 0 :=
  by
  have S₂ := nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)
  have Hx := cx_of S₂ hl C
  have hq := (Nat.mul_div_cancel' (S.dvd l (by omega))).symm
  refine ⟨(Hx.gi_ld i 2).2.1, by
    rw [Hx.isl_eq hq hi]
    exact mem_image_of_mem _ (Hx.x_es hq (by omega)), fun h => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h3, -⟩ := obst S₂ hl C i hi (l + 1) (Or.inl rfl) 0 _ rfl
  exact connectedComponentIn_subset _ _ (Hx.cl_gi hi 1 (h3 h)) (Or.inl (Or.inl rfl))

/-- **(e)** the island is a full continuum over the flower -/
theorem isl_facts (H : Lvs b c n t t' ρ y) (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) :
    IsCompact (Il c (n l) (n (l + 1)) (K l) i 1) ∧
      IsConnected (Il c (n l) (n (l + 1)) (K l) i 1) ∧
        IsPreconnected (Il c (n l) (n (l + 1)) (K l) i 1)ᶜ ∧
          (Il c (n l) (n (l + 1)) (K l) i 1).Nontrivial ∧
            Il c (n l) (n (l + 1)) (K l) i 1 ⊆ fill c ∧
              Il c (n l) (n (l + 1)) (K l) i 1 ⊆
                (f c)^[1 * n l] ⁻¹' Bsh c (n l) (n (l + 1)) (i + 1) :=
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  have hq := (Nat.mul_div_cancel' (S.dvd l (by omega))).symm
  have hC := H.ch (l + 1) (by omega)
  obtain ⟨h1, h2, h3⟩ := Hx.isl_conn hq hi 1
  refine
    ⟨h1, h2, Hx.isl_full hq hi 1 (lit_full hC) (_root_.MLC.Pt.lit_cpt hC), ?_, h3,
      fun z hz => hz.2⟩
  obtain ⟨Φ, b, ε, N, X⟩ := Hx.ctx
  have h4 : ∀ j ≤ 2, (f c)^[i] (x j) ∈ Il c (n l) (n (l + 1)) (K l) i 1 := fun j hj => by
    rw [Hx.isl_eq hq hi]; exact mem_image_of_mem _ (Hx.x_es hq (by omega))
  exact
    ⟨_, h4 0 (by omega), _, h4 1 (by omega), fun h => by
      have := Hx.inj (X.inj_i hi (K_clos Hx.L (Hx.mem 0)) (K_clos Hx.L (Hx.mem 1)) h);
      omega⟩

/-- **(f)** two different rays of the island have one image under `f^{n l}` -/
theorem two_rays (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l)
    (C : Chn c l n t t' y K x) (hi : i < n l) :
    ∃ α₀ α₁ p₀ p₁,
      p₀ ∈ Il c (n l) (n (l + 1)) (K l) i 1 ∧
        p₁ ∈ Il c (n l) (n (l + 1)) (K l) i 1 ∧
          Ld (Rb c) α₀ p₀ ∧
            Ld (Rb c) α₁ p₁ ∧
              (∀ k : ℤ, α₁ ≠ α₀ + k) ∧
                ∃ k : ℤ, 2 ^ (1 * n l) * α₁ = 2 ^ (1 * n l) * α₀ + k :=
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  have hq := (Nat.mul_div_cancel' (S.dvd l (by omega))).symm
  obtain ⟨p₀, h1, l1, -⟩ := (Hx.word_marks hq hi [false]).1
  obtain ⟨p₁, h2, l2, -⟩ := (Hx.word_marks hq hi [true]).1
  have hθ : hh (t l) (2 * n l) (t' (l + 1)) ∈ Ioo (t l) (t' l) := by
    rw [Nat.mul_comm]; exact (hh_all Hx.L 2 Hx.hs').1
  have i0 := hh_in Hx.L hθ
  refine ⟨_, _, p₀, p₁, h1, h2, l1, l2, fun k e => ?_, ?_⟩
  · have h3 :=
      Hx.ang_inj hi (Or.inr (by simpa [hw] using i0.2))
        (Or.inl (by simpa [hw] using i0.1)) e
    simp only [hw, Bool.false_eq_true, ite_false, ite_true] at h3
    have h4 := (nums Hx.L).2.2.2.2
    linarith [i0.1.2, i0.2.1]
  · obtain ⟨A, hA⟩ := hw_turn Hx.L [false]; obtain ⟨B, hB⟩ := hw_turn Hx.L [true]
    simp only [List.length_cons, List.length_nil, zero_add, mul_one] at hA hB
    refine ⟨2 ^ i * (B - A), ?_⟩
    rw [one_mul]; push_cast
    linear_combination
      2 ^ i * hB (hh (t l) (2 * n l) (t' (l + 1))) -
        2 ^ i * hA (hh (t l) (2 * n l) (t' (l + 1)))

/-- **The order of the angles.** For `q = 2` the first inequality can be an equality. -/
theorem x2_ord (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) {X₂ : ℝ × ℝ} (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) :
    e1 l n t t' i 1 ≤ 2 ^ i * hh (t l) (n l) (t (l + 1)) ∧
      X₂.2 < e2 l n t t' i 1 ∧
        e1 l n t t' i 1 < e2 l n t t' i 1 ∧ e2 l n t t' i 1 < e1 l n t t' i 1 + 1 :=
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  have p : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨κ, k0, k0', k1, k2, k3, k4, k5, k6⟩ := Hx.gi_ang hi 1
  obtain ⟨-, -, -, -, -, -, m4, -, -⟩ := Hx.gi_ang hi 0
  have o := mul_le_mul_of_nonneg_left (Hx.ord' 0).1 p.le
  rw [zero_add, mul_one] at m4 o
  unfold e1 e2
  rw [k0]
  exact ⟨o, by linarith, by linarith, by linarith⟩

/-- **(c) What is not in the sector is in the region outside the two rays.** -/
theorem outside (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1) (h2 : X₂.2 ≤ 2 ^
    i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) {w : ℂ}
        (hw : w ∉ Gs c l n t t' x i 1) (hw1 : w ≠ (f c)^[i] (x 1)) (hw2 : e1 l n t t' i 1 < X₂.1 ∨
        w ∉ ry (Rb c) ((f c)^[i] (x 1)) (e1 l n t t' i 1)) :
    w ∈ Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 := by
  have S₂ := nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)
  have Hx := cx_of S₂ hl C
  have Y := Hx.dy
  obtain ⟨o1, o2, o3, o4⟩ := x2_ord S hl C hi h2
  obtain ⟨g0, g1, g2⟩ := Hx.gi_ld i 1
  have R' : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 :=
    ⟨R.hc, R.cpt, R.conn, R.full, R.sub, R.hz', R.hz,
      by have := Y.ld_add (-1) R.l'; push_cast at this; rwa
      [sub_eq_add_neg], R.l, by linarith [R.lt1], by linarith [R.lt]⟩
  set q₀ := (f c)^[i] (x 1) with hq₀
  set E1 := e1 l n t t' i 1 with hE1
  set E2 := e2 l n t t' i 1 with hE2
  have g1 : Ld (Rb c) E1 q₀ := g1
  have g2 : Ld (Rb c) E2 q₀ := g2
  have hG : Gs c l n t t' x i 1 = Sec (Rb c) q₀ E1 E2 := rfl
  rw [hG] at hw
  by_cases c1 : w ∈ ry (Rb c) q₀ E1
  · rcases c1 with c1 | ⟨v, hv, rfl⟩
    · exact absurd c1 hw1
    · exact R'.ray_in ⟨by linarith, hw2.resolve_right fun h => h (Or.inr ⟨v, hv, rfl⟩)⟩ hv
  by_cases c2 : w ∈ ry (Rb c) q₀ E2
  · rcases c2 with c2 | ⟨v, hv, rfl⟩
    · exact absurd c2 hw1
    · have := R'.ray_in (θ := E2 - 1) (v := v) ⟨by linarith, by linarith⟩ hv
      rwa [show E2 - 1 = E2 + ((-1 : ℤ) : ℝ) by push_cast; ring, Y.add _ _ hv] at this
  -- off the two rays: the component
  set F := ry (Rb c) q₀ E1 ∪ ry (Rb c) q₀ E2 with hF
  have hRs : Rs c F := (Rs.ray Hx.hc g0 g1).union (Rs.ray Hx.hc g0 g2)
  have hwF : w ∉ F := fun h => h.elim c1 c2
  obtain ⟨θ, hθ⟩ := hRs.has Hx.hc hwF
  have hdis : Disjoint (connectedComponentIn Fᶜ w) (Sec (Rb c) q₀ E1 E2) := disjoint_left.2 fun u
      hu hu' => hw (by
    unfold Sec at hu' ⊢
    rw [connectedComponentIn_eq hu', ← connectedComponentIn_eq hu]; exact mem_connectedComponentIn
        (F := Fᶜ) hwF)
  -- the angle
  have hθ' : ∃ k : ℤ, θ + k ∈ Ioo (E2 - 1) E1 := by
    refine ⟨-⌊θ - (E2 - 1)⌋, ?_⟩
    set k : ℤ := -⌊θ - (E2 - 1)⌋ with hk
    have a1 : E2 - 1 ≤ θ + k := by have := Int.floor_le (θ - (E2 - 1)); rw [hk]; push_cast; linarith
    have a2 : θ + k < E2 := by
      have := Int.lt_floor_add_one (θ - (E2 - 1))
      rw [hk]
      push_cast
      linarith
    have hin : ∀ j : ℤ, Rb c (θ + j) 1 ∈ connectedComponentIn Fᶜ w :=
        fun j => by rw [Y.add _ _ one_pos]; exact hθ.2 1 one_pos
    refine ⟨lt_of_le_of_ne a1 fun h => ?_, ?_⟩
    · refine connectedComponentIn_subset _ _ (hin (k + 1)) (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos,
        ?_⟩))
      rw [show E2 = θ + ((k + 1 : ℤ) : ℝ) by push_cast; linarith]
    · by_contra! h
      rcases h.eq_or_lt with h | h
      · exact connectedComponentIn_subset _ _ (hin k) (Or.inl (Or.inr ⟨1, mem_Ioi.2 one_pos,
          by rw [h]⟩))
      · exact disjoint_left.1 hdis (hin k) (Y.mem_sec g0 o3 o4 ⟨h, a2⟩ one_pos)
  obtain ⟨k, hk⟩ := hθ'
  -- the component is off the boundary of the region
  have hsub : connectedComponentIn Fᶜ w ⊆ ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0 ∪ (ry (Rb c)
      z' (X₂.2 - 1) ∪ ry (Rb c) z X₂.1))ᶜ := by
    have hSS : Disjoint (connectedComponentIn Fᶜ w) ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) :=
        disjoint_left.2 fun u hu hu' => by
      obtain ⟨-, -, -, -, -, -, -, h3, -⟩ := obst S₂ hl C i hi (l + 1) (Or.inl rfl) 0 _ rfl
      rcases clos_comp F _ (h3 hu') with h4 | h4
      · exact disjoint_left.1 hdis hu h4
      · exact connectedComponentIn_subset _ _ hu h4
    have hray : ∀ α ∈ Ico E1 E2, ∀ v > 0, Rb c α v ∉ connectedComponentIn Fᶜ w :=
        fun α hα v hv hu => by
      rcases hα.1.eq_or_lt with h | h
      · exact connectedComponentIn_subset _ _ hu (Or.inl (Or.inr ⟨v, hv, by rw [h]⟩))
      · exact disjoint_left.1 hdis hu (Y.mem_sec g0 o3 o4 ⟨h, hα.2⟩ hv)
    rintro u hu (h | (rfl | ⟨v, hv, rfl⟩) | (rfl | ⟨v, hv, rfl⟩))
    · exact disjoint_left.1 hSS hu h
    · exact disjoint_left.1 hSS hu R.hz'
    · refine hray X₂.2 ⟨by linarith [R.lt], o2⟩ v hv ?_
      rwa [sub_eq_add_neg, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; ring, Y.add _ _ hv] at hu
    · exact disjoint_left.1 hSS hu R.hz
    · exact hray X₂.1 ⟨by linarith, by linarith [R.lt]⟩ v hv hu
  have h5 : Rb c (θ + k) 1 ∈ Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1)
      X₂.1 := R'.ray_in ⟨by linarith [hk.1], by linarith [hk.2]⟩ one_pos
  rw [Y.add _ _ one_pos] at h5
  unfold Rgn at h5 ⊢
  rw [connectedComponentIn_eq h5]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (hθ.2 1 one_pos)
      hsub (mem_connectedComponentIn (F := Fᶜ) hwF)

/-- **(c) at the place 2**: there is no exception. -/
theorem outside₂ (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    (hi : i < n l) {X₂ : ℝ × ℝ} (h1 : 2 ^ i * hh (t l) (n l) (t (l + 1)) ≤ X₂.1)
    (h2 : X₂.2 ≤ 2 ^ i * hh (t l) (n l) (t' (l + 1))) {z z' : ℂ}
    (R : Rg2 c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z z' X₂.1 X₂.2) :
    (Gs c l n t t' x i 2)ᶜ ⊆
      Rgn c ((f c)^[i] '' Ob c l n t t' K x (l + 1) 0) z' z (X₂.2 - 1) X₂.1 :=
  fun w hw =>
  by
  have Hx := cx_of (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) hl C
  obtain ⟨-, -, o3, o4⟩ := x2_ord S hl C hi h2
  have h3 : w ∉ closure (Gs c l n t t' x i 1) := fun h => hw (Hx.cl_gi hi 1 h)
  have h4 := ry_clos Hx.hc (Hx.gi_ld i 1).1 o3 o4 (e1_land S hl C hi).1
  exact
    outside S hl C hi h1 h2 R (fun h => h3 (subset_closure h)) (fun h => h3 (h4 (Or.inl h)))
      (Or.inr fun h => h3 (h4 h))

end

end MLC.Wv
