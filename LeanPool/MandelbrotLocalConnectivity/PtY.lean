/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtX
public import LeanPool.MandelbrotLocalConnectivity.WdE
public import LeanPool.MandelbrotLocalConnectivity.ReA
public import LeanPool.MandelbrotLocalConnectivity.PtU

/-! # Bushes in the normal form: the frame of a bush, and upper bounds of heights

Package B6 of `notes-review/PartB-blueprint.md`. A chain with levels `N + 1`, `N + 2`; `p = n N`,
`m = n (N+1)`, `m' = n (N+2)`, `m = p q`.

* `Wb`: the widths of the levels are bounded (from `PBw.WidLe`: `wb_of`);
* `Fr`, `exists_fr`: the filled cover at a bush, with the pair `(gg v, ι)` over the return map
  `f^p`;
* `exists_top`: if the widths are bounded, the heights at the bushes of level `≥ 2` are bounded
  from above, since a bush has a sibling of comparable size (`sizes_rel`, `distort`, `ring_sep`);
* `big_of`: so the bushes are not small in the filled covers (`ring_log`). -/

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
open MLC.PBw (Lit Bu Vg WidthAt WidLe)

noncomputable section
namespace MLC.Pt

/-- the widths at the bushes of `0` of the levels `1, …, M` are at most `K` -/
def Wb (c : ℂ) (n : ℕ → ℕ) (K : ℝ) (M : ℕ) : Prop :=
  ∀ k < M, ∃ w ≤ K, WidthAt (Vg c) (Lit c (n (k + 1))) (Bu c (n (k + 1))) w

lemma wb_of {c : ℂ} {n : ℕ → ℕ} {K : ℝ} (h : WidLe c K) (hn : ∀ k, n (k + 1) ∈ renPeriods c)
    (M : ℕ) : Wb c n K M := fun k _ => h _ (hn k)

lemma om_vg (c : ℂ) : Om c 0 = {z | Gr c z < 1} :=
  by ext z; rw [mem_Om, neg_zero, Real.rpow_zero]; rfl

/-- **the frame of a bush**: the filled cover, normalized, with the pair over the return map
-/
structure Fr (c : ℂ) (p m i : ℕ) (α : ℂ) (h : ℝ) (PX : ℂ → ℂ) (X' : Set ℂ) (σ E : ℂ → ℂ)
    (v a : ℂ) (ι e : ℂ → ℂ) : Prop where
  F : Filled (Om c 0) (Lit c m) (Bsh c p m i) h PX (ball 0 1) X' σ E
  z0 : (0 : ℂ) ∈ X'
  r0 : σ 0 = α
  rv : σ v = (f c)^[i - 1] c
  T : Dbl (f c)^[p] (Bsh c p m i) (Bsh c p m i) X' X' σ σ v a ι
  ce : Collar (Xt v X') e (h / 4)
  ed : DifferentiableOn ℂ e (S (h / 4))
  em : MapsTo e (S (h / 4)) (ball 0 1)
  ij : InjOn ι (Xt v X' ∪ e '' S (h / 4))

variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

section chain
variable (C : Chain c (N + 2) n t t' ρ y)
include C

theorem exists_fr {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n N) :
    ∃ h PX X' σ E v a ι e,
      Fr c (n N) (n (N + 1)) i (cu c (n (N + 1)) (y (N + 1)) i) h PX X' σ E v a ι e :=
  by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨h, PX, X', σ, E, F, a1, a2⟩ := exists_fill C' i
  have hne : σ 0 ≠ (f c)^[i - 1] c := fun e =>
    cu_off C (by omega) i (by rw [← a2, e]; exact bsh_lit C _ (orb_mem C (i - 1)))
  have hα : (f c)^[n N] (σ 0) = σ 0 := by rw [a2, cu_iter]; exact cu_eq C' (Nat.add_mod_right i _)
  obtain ⟨v, a, ι, e, b1, b2, b3, b4, b5, b6⟩ := pair_double (pl_bsh C' h1 hi) F F a1 hα hne
  exact ⟨h, PX, X', σ, E, v, a, ι, e, F, a1, a2, b1, b2, b3, b4, b5, b6⟩

/-- **the lower bounds of the heights**, from `Wd.width_chain` -/
lemma fr_height {K : ℝ} (K0 : 0 < K) (hW : Wb c n K (N + 2)) {i k : ℕ}
    (hk : k % n N = i % n N) {h h' : ℝ} {PX P' : ℂ → ℂ} {X' : Set ℂ} {σ E : ℂ → ℂ}
    (F :
      Filled (Om c 0) (Lit c (n (N + 1))) (Bsh c (n N) (n (N + 1)) i) h PX (ball 0 1) X' σ
        E)
    (A :
      Height.AnnularCover (ball 0 1) (X' ∩ σ ⁻¹' Lit c (n (N + 2)))
        (X' ∩ σ ⁻¹' Bsh c (n (N + 1)) (n (N + 2)) k) h' P') :
    1 / K ≤ h ∧ 1 / (2 * K) ≤ h' :=
  by
  obtain ⟨w₁, w1, h₁, P₁, A₁, rfl⟩ := hW N (by omega)
  obtain ⟨w₂, w2, h₂, P₂, A₂, rfl⟩ := hW (N + 1) (by omega)
  have hh := F.ac.h_pos
  have hh' := A.pos
  rw [om_vg] at F
  obtain ⟨-, h3, h4⟩ :=
    Wd.width_chain C (j := N) (l := N + 1) (by omega) (by omega) hk (w_l := 1 / h₂) (w_j :=
      1 / h₁) (by rw [one_div_one_div]; exact A₂) (by rw [one_div_one_div]; exact A₁) F A
  exact
    ⟨(one_div_le K0 hh).2 (h4.trans w1),
      (one_div_le (by positivity) hh').2 (h3.trans (by linarith))⟩

variable {i q : ℕ} [NeZero q] (hq : n (N + 1) = n N * q)
include hq

section fr
variable {h : ℝ} {PX : ℂ → ℂ} {X' : Set ℂ} {σ E : ℂ → ℂ} {v a : ℂ} {ι e : ℂ → ℂ}
  (G : Fr c (n N) (n (N + 1)) i (cu c (n (N + 1)) (y (N + 1)) i) h PX X' σ E v a ι e)
include G

omit [NeZero q] hq G in
lemma yp_x (j : ZMod q) :
    Yp c (n N) (n (N + 1)) (n (N + 2)) i j ⊆ Bsh c (n N) (n (N + 1)) i :=
  (yp_sub C (by omega) j).trans (qp_sub C (by omega) j)

lemma fr_step (j : ZMod q) :
    gg v '' Yt ι (X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i j) =
      X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i (j + 1) :=
  G.T.step (yp_x C j) (yp_step C hq j)

lemma fr_crit (h1 : 1 ≤ i) :
    ι 0 ∈ X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i (-1 : ZMod q) :=
  by
  have h2 :
    (f c)^[i - 1] c ∈ (f c)^[n N] '' Yp c (n N) (n (N + 1)) (n (N + 2)) i (-1 : ZMod q) :=
    by
    rw [show (f c)^[n N] '' Yp c (n N) (n (N + 1)) (n (N + 2)) i (-1 : ZMod q) = _ from
        yp_step C hq (-1),
      neg_add_cancel];
    exact crit_yp C h1
  obtain ⟨u, hu, e⟩ := h2
  obtain ⟨h3, h4⟩ := G.T.crit (yp_x C _ hu) (e.trans G.rv.symm)
  exact ⟨h3, by rw [mem_preimage, h4]; exact hu⟩

end fr

/-- the traces of the next bushes fill the trace of the next level -/
lemma yp_union {X' : Set ℂ} {σ : ℂ → ℂ} (hX : ∀ x ∈ X', σ x ∈ Bsh c (n N) (n (N + 1)) i) :
    ⋃ j : ZMod q, X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i j =
      X' ∩ σ ⁻¹' Lit c (n (N + 2)) :=
  by
  ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨j, h1, h2⟩; exact ⟨h1, bsh_lit C _ h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := lit_yp C (by omega) hq h2 (hX x h1)
    exact ⟨j, h1, hj⟩

end chain

/-- the four-point form of `distort` for the filled cover: distances between the next bushes in
the plane -/
theorem exists_sep (b : ℕ) {K : ℝ} (K0 : 0 < K) : ∃ A : ℝ, 0 < A ∧ ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ)
    (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Chain c (N + 2) n t t' ρ y → Wb c n K (N + 2) → n (N + 1)
    ≤ b * n N → ∀ i, 1 ≤ i → i ≤ n N → ∀ (q : ℕ) [NeZero q], n (N + 1) = n N * q →
    ∀ (j l : ZMod q), ∀ x ∈ Yp c (n N) (n (N + 1)) (n (N + 2)) i j, ∀ z ∈ Yp c (n N) (n (N + 1))
        (n (N + 2)) i l, ‖z - x‖ ≤ A * diam (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) := by
  have s0 : 0 < 1 / (4 * K) := by positivity
  obtain ⟨δ, d0, hδ⟩ := sizes_rel b _ s0
  obtain ⟨L, L1, hL⟩ := distort _ s0
  have L0 : 0 < L := by linarith
  refine ⟨2 * L / δ, by positivity, fun c N n t t' ρ y C hW hb i h1 hi q _ hq j l x hx z hz => ?_⟩
  obtain ⟨h, PX, X', σ, E, v, a, ι, e, G⟩ := exists_fr C h1 hi
  have hp : 0 < n N := p_pos (pred' C (by omega))
  have F := G.F
  have hh := F.ac.h_pos
  have CE := colE F
  have cX := fcont F
  -- the height
  have cY : ∀ j : ZMod q, Cont (X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i j) :=
      fun j => cont_pre F (yp_c C j) (yp_x C j)
  have dY : ∀ j l : ZMod q, j ≠ l → Disjoint (X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i j)
      (X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1)) (n (N + 2)) i l) := fun j l hjl =>
    disjoint_left.2 fun x h1 h2 => disjoint_left.1 (yp_disj C (by omega) hq hjl) h1.2 h2.2
  have hK : 1 / K ≤ h := by
    obtain ⟨h', P', A, -⟩ := Pw.exists_annular_family isOpen_ball ⟨⟨0, mem_ball_self one_pos⟩,
        (convex_ball _ _).isPreconnected⟩ isBounded_ball (fun j => (cY j).cpt) (fun j => (cY
        j).conn) (fun j => (cY j).full) (fun j => (cY j).ntr) dY
      (fun j => inter_subset_left.trans F.sub) j
    rw [yp_union C hq fun x hx => F.img ▸ mem_image_of_mem σ hx] at A
    exact (fr_height C K0 hW (kap_mod j) F A).1
  have hs4 : 1 / (4 * K) ≤ h / 4 := by rw [show 1 / (4 * K) = 1 / K / 4 by field_simp]; linarith
  have hsz := hδ q (f c)^[n N] _ X' σ E h v a ι e (fun j => X' ∩ σ ⁻¹' Yp c (n N) (n (N + 1))
      (n (N + 2)) i j) (-1) (by rw [hq, mul_comm b] at hb; exact Nat.le_of_mul_le_mul_left hb hp)
    (by rintro _ ⟨z, hz, rfl⟩; exact G.em (S_mono hs4 hz)) G.T cX F.sub G.z0 CE F.e_holo (fun z hz
        => (F.e_maps hz).1) (by linarith) (collar_mono G.ce hs4) (G.ed.mono (S_mono hs4))
        (G.ij.mono (union_subset_union_right _ (image_mono (S_mono hs4))))
    cY (fun j => inter_subset_left) (fr_step C hq G) (fr_crit C hq G h1) j
  have dX : 0 < diam X' := diam_pos cX.ntr cX.cpt.isBounded
  obtain ⟨x', hx', y', hy', hxy⟩ := exists_far_pair (mul_pos d0 dX) hsz
  obtain ⟨u, hu, rfl⟩ : x ∈ σ '' X' := F.img.symm ▸ yp_x C j hx
  obtain ⟨w, hw, rfl⟩ : z ∈ σ '' X' := F.img.symm ▸ yp_x C l hz
  have hsub : D X' E (1 / (4 * K)) ⊆ D X' E (h / 2) := union_subset_union_right _ (image_mono
      (S_mono (by linarith)))
  have hsub' : D X' E (1 / (4 * K)) ⊆ ball 0 1 := union_subset F.sub (by
      rintro _ ⟨z, hz, rfl⟩; exact (F.e_maps (S_mono (by linarith) hz)).1)
  have key := hL X' E h CE F.e_holo (by linarith) σ (F.holo.mono hsub') ((rho_inj F).mono hsub)
      w hw u hu x' hx'.1 y' hy'.1
  have g1 : ‖w - u‖ ≤ diam X' := by
    rw [← dist_eq_norm]
    exact dist_le_diam_of_mem cX.cpt.isBounded hw hu
  have g2 : ‖σ x' - σ y'‖ ≤ diam (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) :=
      by rw [← dist_eq_norm]; exact dist_le_diam_of_mem (yp_c C j).cpt.isBounded hx'.2 hy'.2
  have g3 : ‖σ w - σ u‖ * (δ * diam X' / 2) ≤ L * (diam X' * diam (Yp c (n N) (n (N + 1))
      (n (N + 2)) i j)) :=
    (mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _)).trans (key.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul g1 g2 (norm_nonneg _) dX.le) L0.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ d0]
  refine le_of_mul_le_mul_right ?_ dX
  linarith

/--
**upper bounds of the heights**: a bush of level `≥ 2` has a sibling at a comparable distance
-/
theorem exists_top (b : ℕ) {K : ℝ} (K0 : 0 < K) :
    ∃ M : ℝ,
      0 < M ∧
        ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
          Chain c (N + 2) n t t' ρ y →
            Wb c n K (N + 2) →
              n (N + 1) ≤ b * n N →
                ∀ (k : ℕ) (P : ℂ → ℂ) (h : ℝ),
                  AC (Bsh c (n (N + 1)) (n (N + 2)) k) (Om c 0 \ Lit c (n (N + 2))) P h →
                    h ≤ M :=
  by
  obtain ⟨A, A0, hA⟩ := exists_sep b K0
  set M := max (52 * π) (832 * π * A) with hM
  have M0 : 0 < M := lt_max_of_lt_left (by positivity)
  refine ⟨2 * M, by positivity, fun c N n t t' ρ y C hW hb k P h B => ?_⟩
  by_contra! hlt
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  have hp : 0 < n N := p_pos C'
  obtain ⟨q, hq⟩ : n N ∣ n (N + 1) := (C.lt N (by omega)).2
  have hq0 : NeZero q :=
    ⟨fun h0 => by have := (C.lt N (by omega)).1; rw [hq, h0] at this; omega⟩
      -- the bush that contains the bush `k`
  obtain ⟨i, h1, hi, hki⟩ : ∃ i, 1 ≤ i ∧ i ≤ n N ∧ k % n N = i % n N :=
    by
    rcases Nat.eq_zero_or_pos (k % n N) with h0 | h0
    · exact ⟨n N, hp, le_rfl, by rw [h0, Nat.mod_self]⟩
    · exact ⟨k % n N, h0, (Nat.mod_lt _ hp).le, (Nat.mod_mod _ _).symm⟩
  obtain ⟨j, hj⟩ := kap_surj (q := q) hp hki
  rw [← hq] at hj
  have e : Bsh c (n (N + 1)) (n (N + 2)) k = Yp c (n N) (n (N + 1)) (n (N + 2)) i j :=
    (bsh_congr hj).symm
  rw [e] at B
  have h2 := two_le_q C (by omega) hq
  have : Fact (1 < q) := ⟨h2⟩
  have hne : j ≠ j + 1 := fun h => one_ne_zero (left_eq_add.1 h)
  have cY : Cont (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) := yp_c C j
  obtain ⟨x, hx⟩ := cY.conn.nonempty
  obtain ⟨z, hz⟩ := (yp_c C (i := i) (j + 1)).conn.nonempty
  have dY : 0 < diam (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) :=
    diam_pos cY.ntr cY.cpt.isBounded
  have h3 := hA c N n t t' ρ y C hW hb i h1 hi q hq j (j + 1) x hx z hz
  obtain ⟨s, s1, s2⟩ := exists_between (show M < h / 2 by linarith)
  rcases
    ring_sep B cY (bsh_off C _) (bsh_nhd C _) (M0.trans s1) s2 hx (b := z)
      (by
        rintro (h | ⟨w, hw, h⟩)
        · exact disjoint_left.1 (yp_disj C (by omega) hq hne) h hz
        · exact (B.maps (S_mono (by linarith) hw)).2 (h ▸ bsh_lit C _ hz)) with
    h | h
  · exact absurd (h.trans (le_max_left _ _)) (not_le.2 s1)
  · have h4 :
      s * diam (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) ≤
        M * diam (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) :=
      by
      refine h.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dY.le
    exact absurd (le_of_mul_le_mul_right h4 dY) (not_le.2 s1)

/--
**`big`**: if the height is bounded from above, the bush is not small in the filled cover -/
theorem big_of {U 𝒦 X : Set ℂ} {h M : ℝ} {P : ℂ → ℂ} {X' : Set ℂ} {σ E : ℂ → ℂ}
    (F : Filled U 𝒦 X h P (ball 0 1) X' σ E) (z0 : (0 : ℂ) ∈ X') (hM : h ≤ M) :
    Real.exp (-(2 * π * M)) ≤ diam X' :=
  by
  have cX := fcont F
  have hh := F.ac.h_pos
  have dX : 0 < diam X' := diam_pos cX.ntr cX.cpt.isBounded
  rcases lt_or_ge (diam X') 1 with h1 | h1
  · have h2 :=
      ring_log (acE F) F.e_inj cX F.sub z0 dX h1 fun x hx => by
        have := dist_le_diam_of_mem cX.cpt.isBounded hx z0; rwa [dist_zero_right] at this
    rw [div_le_iff₀ (by positivity)] at h2
    rw [← Real.le_log_iff_exp_le dX]
    nlinarith [Real.pi_pos]
  · exact (Real.exp_le_one_iff.2 (by
              have := hh.trans_le hM
              have := Real.pi_pos
              simp only [Left.neg_nonpos_iff]; positivity)).trans
        h1

end MLC.Pt
