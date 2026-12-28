/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZG
public import LeanPool.MandelbrotLocalConnectivity.PtZ

/-! # Decay and separation of the bushes

Package B9 of `notes-review/PartB-blueprint.md`, for the fields `ρ_sib`, `nest`, `ρ_nest`, `size`
of `Re.Side` (MLC/ReB.lean). `X` = the bush `i` of the level `N`, `PX` = the cover of its ring, `D
X PX t` = the part of height `< t`, with `X`.

* `Fam`: the bushes of all levels of one `c`, in normal form, with one constant; `fam_of`,
  `fam_ren`: it exists;
* `Fam.sep`: **a point of another bush of the level has distance `≥ c₀ diam X` from `X`**;
* `Fam.step`: `diam X ≤ A diam Y` for the next bushes `Y` in `X`; `Fam.steps`: `l` levels;
* `Fam.decay`: **`diam Z ≤ ε diam X` for all bushes `Z` in `X`, `l ≥ l₀(ε)` levels deeper**. At
  each level between there is a point in a sibling; these `l` points of `X` have distances `≥ c₀
  diam Z`;
* `Fam.nest`: **`D Z PZ t₁ ⊆ D X PX t₂` for `l ≥ l₀(t₁, t₂)`**;
* `Fam.radii`: **the radii of the round holes**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.Fl MLC.CanonProof
open MLC.Delay (Om)
open MLC.Rg (Bsh lvl_facts bsh_sub mem_bsh')
open MLC.Nc (Chain)
open MLC.PBw (Lit)

noncomputable section
namespace MLC.Pt

/-- a bush is not larger than the next bushes in it, up to a factor; the proof is that of
`exists_sep` -/
theorem exists_size (b : ℕ) {K : ℝ} (K0 : 0 < K) : ∃ A : ℝ, 0 < A ∧ ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ)
    (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Chain c (N + 2) n t t' ρ y → Wb c n K (N + 2) → n (N + 1)
    ≤ b * n N → ∀ i, 1 ≤ i → i ≤ n N → ∀ (q : ℕ) [NeZero q], n (N + 1) = n N * q →
    ∀ (j : ZMod q), ∀ x ∈ Bsh c (n N) (n (N + 1)) i, ∀ z ∈ Bsh c (n N) (n (N + 1)) i,
        ‖z - x‖ ≤ A * diam (Yp c (n N) (n (N + 1)) (n (N + 2)) i j) := by
  have s0 : 0 < 1 / (4 * K) := by positivity
  obtain ⟨δ, d0, hδ⟩ := sizes_rel b _ s0
  obtain ⟨L, L1, hL⟩ := distort _ s0
  have L0 : 0 < L := by linarith
  refine ⟨2 * L / δ, by positivity, fun c N n t t' ρ y C hW hb i h1 hi q _ hq j x hx z hz => ?_⟩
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
  obtain ⟨u, hu, rfl⟩ : x ∈ σ '' X' := F.img.symm ▸ hx
  obtain ⟨w, hw, rfl⟩ : z ∈ σ '' X' := F.img.symm ▸ hz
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

/-- the bushes of all levels in normal form -/
structure Fam (K : ℝ) (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ) : Prop where
  chain : ∀ N, 1 ≤ N → Chain c N n t t' ρ y
  bdd : ∀ k, n (k + 1) ≤ b * n k
  wb : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ N, Wb c n K₀ N
  bush :
    ∀ (N i : ℕ),
      1 ≤ i →
        i ≤ n N →
          ∀ (q : ℕ) [NeZero q],
            n (N + 1) = n N * q →
              ∃ X' σ E hX PX h P h₀ P₀ u v a ι e,
                Bush K c (n N) (n (N + 1)) (n (N + 2)) i (cu c (n (N + 1)) (y (N + 1)) i) q
                  X' σ E hX PX h P h₀ P₀ u v a ι e

/-- `PX` is the cover of the ring of the bush `i` of the level `N` -/
def IsRing (c : ℂ) (n : ℕ → ℕ) (N i : ℕ) (PX : ℂ → ℂ) : Prop :=
  ∃ h, AC (Bsh c (n N) (n (N + 1)) i) (Om c 0 \ Lit c (n (N + 1))) PX h

/-- the bush `i` of the level `N` -/
abbrev Bs (c : ℂ) (n : ℕ → ℕ) (N i : ℕ) : Set ℂ := Bsh c (n N) (n (N + 1)) i

namespace Fam
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

lemma pos (N : ℕ) : 0 < n N := p_pos (F.chain (N + 1) (by omega))
lemma lt (N : ℕ) : n N < n (N + 1) := ((F.chain (N + 1) (by omega)).lt N (by omega)).1
lemma dvd (N : ℕ) : n N ∣ n (N + 1) := ((F.chain (N + 1) (by omega)).lt N (by omega)).2
lemma dvd' (N l : ℕ) : n N ∣ n (N + l) := by
  induction l with
  | zero => exact dvd_rfl
  | succ l ih => exact ih.trans (F.dvd _)

lemma cont (N i : ℕ) : Cont (Bs c n N i) := bsh_c (F.chain (N + 1) (by omega)) i
lemma lit (N i : ℕ) : Bs c n N i ⊆ Lit c (n (N + 1)) := bsh_lit (F.chain (N + 1) (by omega)) i
omit F in
lemma congr {N i j : ℕ} (h : i % n N = j % n N) : Bs c n N i = Bs c n N j := bsh_congr h
lemma mem {N i j : ℕ} {z : ℂ} (hz : z ∈ Bs c n N i) : z ∈ Bs c n N j ↔ i % n N = j % n N :=
  bsh_mem (F.chain (N + 1) (by omega)) hz
lemma diam_pos (N i : ℕ) : 0 < diam (Bs c n N i) :=
  Metric.diam_pos (F.cont N i).ntr (F.cont N i).cpt.isBounded

lemma sub (N i : ℕ) : Bs c n (N + 1) i ⊆ Bs c n N i := fun _ hz =>
  (mem_bsh' (F.chain (N + 1) (by omega))).2
    ⟨_, Nat.mod_mod_of_dvd _ (F.dvd N),
      bsh_sub (F.chain (N + 2) (by omega)) (by omega) i hz⟩
lemma sub' (N l i : ℕ) : Bs c n (N + l) i ⊆ Bs c n N i := by
  induction l with
  | zero => exact Subset.rfl
  | succ l ih => exact (F.sub (N + l) i).trans ih

lemma orb (N κ : ℕ) : (f c)^[κ] 0 ∈ Bs c n N κ := by
  have C := F.chain (N + 1) (by omega)
  have := bsh_iter C 0 κ ▸ mem_image_of_mem _ (zero_mem C)
  rwa [zero_add] at this

/-- the representative of an index in `[1, n N]` -/
lemma rep (N i : ℕ) : ∃ i', 1 ≤ i' ∧ i' ≤ n N ∧ i' % n N = i % n N := by
  rcases Nat.eq_zero_or_pos (i % n N) with h | h
  · exact ⟨n N, F.pos N, le_rfl, by rw [h, Nat.mod_self]⟩
  · exact ⟨_, h, (Nat.mod_lt _ (F.pos N)).le, Nat.mod_mod _ _⟩

lemma quot (N : ℕ) : ∃ q : ℕ, 0 < q ∧ n (N + 1) = n N * q := by
  obtain ⟨q, hq⟩ := F.dvd N
  exact ⟨q, Nat.pos_of_ne_zero fun h => (F.pos (N + 1)).ne' (by rw [hq, h, mul_zero]), hq⟩

/-- the filled cover of a bush, for any cover of the ring -/
lemma fill (N i : ℕ) :
    ∃ X' σ E hX PX,
      Filled (Om c 0) (Lit c (n (N + 1))) (Bs c n N i) hX PX (ball 0 1) X' σ E ∧
        0 < K ∧ 1 / K ≤ hX ∧ 1 / K ≤ diam X' :=
  by
  obtain ⟨i', h1, h2, h3⟩ := F.rep N i
  obtain ⟨q, q0, hq⟩ := F.quot N
  have : NeZero q := ⟨q0.ne'⟩
  obtain ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, B⟩ := F.bush N i' h1 h2 q hq
  exact ⟨X', σ, E, hX, PX, congr h3 ▸ B.fill, B.wd.Kpos, B.wd.ringh, B.wd.big⟩

lemma Kpos : 0 < K := by obtain ⟨-, -, -, -, -, -, h, -⟩ := F.fill 0 0; exact h

/-- the height of a ring -/
lemma ring_h {N i : ℕ} {PX : ℂ → ℂ} {h : ℝ}
    (A : AC (Bs c n N i) (Om c 0 \ Lit c (n (N + 1))) PX h) : 1 / K ≤ h :=
  by
  obtain ⟨X', σ, E, hX, PX', G, -, h1, -⟩ := F.fill N i
  exact h1.trans (height_uniq (F.chain (N + 1) (by omega)) rfl G.ac A)

/-- two covers of a ring have the same collars -/
lemma ring_eq {N i : ℕ} {P P' : ℂ → ℂ} {h h' s : ℝ}
    (A : AC (Bs c n N i) (Om c 0 \ Lit c (n (N + 1))) P h)
    (A' : AC (Bs c n N i) (Om c 0 \ Lit c (n (N + 1))) P' h') (hs : s ≤ h) :
    D (Bs c n N i) P s ⊆ D (Bs c n N i) P' s :=
  by
  have C := F.chain (N + 1) (by omega)
  obtain ⟨J, b', hJ, hP⟩ :=
    Wd.lift_near A A' (bsh_off C i) differentiableOn_id (mapsTo_id _) (bsh_nhd C i)
      subset_union_left (injOn_id _) differentiableOn_id (fun z _ => by simp) (image_id _)
  have hh := (height_uniq C rfl A' A)
  rintro x (hx | ⟨z, hz, rfl⟩)
  · exact .inl hx
  · have hz' : z ∈ S h := S_mono hs hz
    refine .inr ⟨J z, ⟨(hJ.hol.maps z hz').1, ?_⟩, hP z hz'⟩
    refine (hJ.hol.le_linear hz').trans_lt (lt_of_le_of_lt ?_ hz.2)
    exact mul_le_of_le_one_left hz.1.le ((div_le_one A.h_pos).2 hh)

/-! ## 1. Disks and collars -/

/-- `ball a (c₀ diam X) ⊆ D X PX t` for `a ∈ X` -/
theorem ball_sub {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) :
    ∃ c₀ : ℝ,
      0 < c₀ ∧
        ∀ (N i : ℕ) (PX : ℂ → ℂ),
          IsRing c n N i PX →
            ∀ a ∈ Bs c n N i, ball a (c₀ * diam (Bs c n N i)) ⊆ D (Bs c n N i) PX s :=
  by
  obtain ⟨c₀, c0, hc⟩ := ball_in s s0
  refine ⟨c₀, c0, fun N i PX ⟨h, A⟩ a ha => ?_⟩
  have hh := F.ring_h A
  have h2 : s < h / 2 :=
    hs.trans_le (by rw [show 1 / (2 * K) = 1 / K / 2 by field_simp]; linarith)
  have cX := F.cont N i
  exact
    hc _ PX (h / 2) (A.collar cX.cpt cX.conn (bsh_off (F.chain (N + 1) (by omega)) i))
      (A.diff.mono (S_mono (by linarith [A.h_pos]))) h2 a ha

/-- `D X PX t` is in a disk of radius `L diam X` -/
theorem sub_ball {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) :
    ∃ L : ℝ,
      1 ≤ L ∧
        ∀ (N i : ℕ) (PX : ℂ → ℂ),
          IsRing c n N i PX →
            ∀ a ∈ Bs c n N i, ∀ x ∈ D (Bs c n N i) PX s, ‖x - a‖ ≤ L * diam (Bs c n N i) :=
  by
  have K0 := F.Kpos
  set s₁ := (s + 1 / (2 * K)) / 2 with hs₁
  obtain ⟨L, L1, hL⟩ := in_ball s s₁ (1 / K) s0 (by rw [hs₁]; linarith) (by positivity)
  refine ⟨L, L1, fun N i PX ⟨h, A⟩ a ha x hx => ?_⟩
  obtain ⟨X', σ, E, hX, PX', G, -, h1, h2⟩ := F.fill N i
  have e2 : 1 / (2 * K) = 1 / K / 2 := by field_simp
  have h3 : s₁ < hX / 2 := by rw [hs₁]; linarith
  have h4 : 0 < hX := G.ac.h_pos
  have h5 : s ≤ h := by
    have := F.ring_h A; have : 0 < 1 / K := by positivity
    linarith
  have hsub : D X' E s₁ ⊆ D X' E (hX / 2) := D_mono h3.le
  have hin : D X' E (hX / 2) ⊆ ball 0 1 :=
    union_subset G.sub
      (by rintro _ ⟨z, hz, rfl⟩; exact (G.e_maps (S_mono (by linarith) hz)).1)
        -- the points in the filled cover
  have lift : ∀ x ∈ D (Bs c n N i) PX' s, ∃ x' ∈ D X' E s, σ x' = x :=
    by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · rw [← G.img] at hx; obtain ⟨x', h6, h7⟩ := hx; exact ⟨x', .inl h6, h7⟩
    · exact ⟨E z, .inr ⟨z, hz, rfl⟩, G.e_lift z (S_mono (by linarith) hz)⟩
  obtain ⟨x', x1, rfl⟩ := lift x (F.ring_eq A G.ac h5 hx)
  obtain ⟨a', a1, rfl⟩ : a ∈ σ '' X' := G.img.symm ▸ ha
  have :=
    hL X' E hX (colE G) G.e_holo (by linarith) (hsub.trans hin) h2 σ
      (G.holo.mono (hsub.trans hin)) ((rho_inj G).mono hsub) a' a1 x' x1
  rwa [G.img] at this

/-- **a point of another bush of the level is not close** -/
theorem sep :
    ∃ c₀ : ℝ,
      0 < c₀ ∧
        ∀ (N i : ℕ),
          ∀ a ∈ Bs c n N i,
            ∀ z ∈ Lit c (n (N + 1)), z ∉ Bs c n N i → c₀ * diam (Bs c n N i) ≤ ‖z - a‖ :=
  by
  have K0 := F.Kpos
  obtain ⟨c₀, c0, hc⟩ :=
    F.ball_sub (s := 1 / (4 * K)) (by positivity)
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  refine ⟨c₀, c0, fun N i a ha z hz hz' => ?_⟩
  by_contra! h
  obtain ⟨X', σ, E, hX, PX, G, -, -, -⟩ := F.fill N i
  rcases hc N i PX ⟨_, G.ac⟩ a ha (by rwa [mem_ball, dist_eq_norm]) with h1 | ⟨w, hw, rfl⟩
  · exact hz' h1
  · by_cases h2 : w.im < hX
    · exact (G.ac.maps ⟨hw.1, h2⟩).2 hz
    · have h3 := G.ac.h_pos
      have h4 := F.ring_h G.ac
      have h5 : 1 / (4 * K) < 1 / K := one_div_lt_one_div_of_lt K0 (by linarith)
      exact h2 (hw.2.trans (h5.trans_le h4))

/-! ## 2. Decay -/

/-- **the bushes `l` levels deeper are small** -/
theorem decay {ε : ℝ} (ε0 : 0 < ε) : ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ N i : ℕ, diam (Bs c n (N + l) i)
    ≤ ε * diam (Bs c n N i) := by
  obtain ⟨c₀, c0, hc⟩ := F.sep
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt ((1 + 2 * (1 / ε) / c₀) ^ 2)
  refine ⟨l₀, fun l hl N i => ?_⟩
  by_contra! hcon
  set X := Bs c n N i with hX
  set Z := Bs c n (N + l) i with hZ
  have dX : 0 < diam X := F.diam_pos N i
  have dZ : 0 < diam Z := F.diam_pos _ i
  -- a point in a sibling at each level
  have hpt : ∀ j : ℕ, ∃ w ∈ Bs c n (N + j) i, w ∈ Lit c (n (N + j + 1 + 1)) ∧ w ∉ Bs c n (N + j +
      1) i := fun j => by
    obtain ⟨w, hw⟩ := (F.cont (N + j + 1) (i + n (N + j))).ntr.nonempty
    refine ⟨w, ?_, F.lit _ _ hw, fun h => ?_⟩
    · exact congr (N := N + j) (Nat.add_mod_right i _) ▸ F.sub (N + j) _ hw
    · have h1 := (F.mem hw).1 h
      have h2 : n (N + j) ≡ 0 [MOD n (N + j + 1)] := Nat.ModEq.add_left_cancel' i (show i + n (N +
          j) ≡ i + 0 [MOD n (N + j + 1)] from h1)
      have h3 := Nat.le_of_dvd (F.pos _) ((Nat.modEq_zero_iff_dvd).1 h2)
      exact absurd (F.lt (N + j)) (not_lt.2 h3)
  choose w w1 w2 w3 using hpt
  have hsep : ∀ j j', j < j' → j' < l → c₀ * diam Z ≤ ‖w j - w j'‖ := fun j j' h1 h2 => by
    have h3 : w j' ∈ Bs c n (N + j + 1) i := by
      have := F.sub' (N + j + 1) (j' - (j + 1)) i
      rw [show N + j + 1 + (j' - (j + 1)) = N + j' by omega] at this
      exact this (w1 j')
    have h4 : Z ⊆ Bs c n (N + j + 1) i := by
      have := F.sub' (N + j + 1) (l - (j + 1)) i
      rwa [show N + j + 1 + (l - (j + 1)) = N + l by omega] at this
    refine le_trans ?_ (hc (N + j + 1) i (w j') h3 (w j) (w2 j) (w3 j))
    exact mul_le_mul_of_nonneg_left (diam_mono h4 (F.cont _ i).cpt.isBounded) c0.le
  have hX' : ∀ j, w j ∈ X := fun j => F.sub' N j i (w1 j)
  have e0 : 0 < c₀ * diam Z := mul_pos c0 dZ
  have hsep' : ∀ j < l, ∀ j' < l, j ≠ j' → c₀ * diam Z ≤ ‖w j - w j'‖ := fun j h1 j' h2 h3 => by
    rcases h3.lt_or_gt with h | h
    · exact hsep j j' h h2
    · rw [norm_sub_rev]; exact hsep j' j h h1
  have hinj : InjOn w (Finset.range l : Set ℕ) := fun j h1 j' h2 e => by
    by_contra h3
    have := hsep' j (Finset.mem_range.1 h1) j' (Finset.mem_range.1 h2) h3
    rw [e, sub_self, norm_zero] at this; linarith
  have hp := MLC.Quad.NT.packing (s := (Finset.range l).image w) (a := w 0) (R := diam X) (ε :=
      c₀ * diam Z) dX.le e0
    (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← dist_eq_norm]; exact dist_le_diam_of_mem (F.cont N i).cpt.isBounded (hX' j) (hX' 0))
    (fun x hx x' hx' hne => by
      obtain ⟨j, h1, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j', h2, rfl⟩ := Finset.mem_image.1 hx'
      exact hsep' j (Finset.mem_range.1 h1) j' (Finset.mem_range.1 h2) fun h => hne (by rw [h]))
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hp
  have h5 : 2 * diam X / (c₀ * diam Z) ≤ 2 * (1 / ε) / c₀ := by
    rw [div_le_div_iff₀ e0 c0]
    have : diam X ≤ 1 / ε * diam Z := by rw [one_div, inv_mul_eq_div, le_div_iff₀ ε0]; linarith
    calc 2 * diam X * c₀ ≤ 2 * (1 / ε * diam Z) * c₀ := by gcongr
      _ = _ := by ring
  have h6 : (l : ℝ) ≤ (1 + 2 * (1 / ε) / c₀) ^ 2 := hp.trans (by gcongr)
  have h7 : (l₀ : ℝ) ≤ l := by exact_mod_cast hl
  linarith

/-! ## 3. Sizes from below, and the radii of the round holes -/

/-- one level deeper -/
theorem step :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ N i k : ℕ, k % n N = i % n N → diam (Bs c n N i) ≤ A * diam (Bs c n (N + 1) k) :=
  by
  obtain ⟨K₀, k0, hW⟩ := F.wb
  obtain ⟨A, A0, hA⟩ := exists_size b k0
  refine ⟨max A 1, le_max_right _ _, fun N i k hk => ?_⟩
  obtain ⟨i', h1, h2, h3⟩ := F.rep N i
  obtain ⟨q, q0, hq⟩ := F.quot N
  have : NeZero q := ⟨q0.ne'⟩
  obtain ⟨j, hj⟩ := kap_surj (q := q) (i := i') (F.pos N) (l := k) (hk.trans h3.symm)
  have e1 : Bs c n (N + 1) k = Yp c (n N) (n (N + 1)) (n (N + 2)) i' j :=
    congr (N := N + 1) (by rw [hq]; exact hj.symm)
  have h4 : diam (Bs c n N i) ≤ A * diam (Bs c n (N + 1) k) :=
    by
    rw [← congr (N := N) h3, e1]
    exact
      diam_le_of_forall_dist_le (by positivity) fun z hz x hx => by
        rw [dist_eq_norm]
        exact
          hA c N n t t' ρ y (F.chain _ (by omega)) (hW _) (F.bdd N) i' h1 h2 q hq j x hx z
            hz
  exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)

/-- `l` levels deeper -/
theorem steps (l : ℕ) :
    ∃ A : ℝ,
      1 ≤ A ∧
        ∀ N i k : ℕ, k % n N = i % n N → diam (Bs c n N i) ≤ A * diam (Bs c n (N + l) k) :=
  by
  obtain ⟨A, A1, hA⟩ := F.step
  refine ⟨A ^ l, one_le_pow₀ A1, fun N i k hk => ?_⟩
  rw [← congr (N := N) hk]
  have A0 : 0 < A := by linarith
  induction l with
  | zero => simp
  | succ l ih =>
    refine ih.trans ?_
    calc
      A ^ l * diam (Bs c n (N + l) k) ≤ A ^ l * (A * diam (Bs c n (N + l + 1) k)) := by
        gcongr; exact hA _ _ _ rfl
      _ = _ := by rw [pow_succ]; ring_nf

/--
**the radii of the round holes** `c₁ diam (Bs c n (N + 1) κ)`: around the points `f^κ 0`, one in
each petal of the level `N + 1`. 1. the disks of radius `r ρ` are disjoint, also for petals of
different bushes; 2. they are in the collar of
their bush; 3. the radii are not small relative to the bush. -/
theorem radii {r s : ℝ} (r0 : 0 < r) (s0 : 0 < s) (hs : s < 1 / (2 * K)) :
    ∃ c₁ : ℝ,
      0 < c₁ ∧
        ∃ δ : ℝ,
          0 < δ ∧
            (∀ N κ κ' : ℕ,
                κ % n (N + 1) ≠ κ' % n (N + 1) →
                  ∀ z,
                    ‖z - (f c)^[κ] 0‖ < r * (c₁ * diam (Bs c n (N + 1) κ)) →
                      r * (c₁ * diam (Bs c n (N + 1) κ')) ≤ ‖z - (f c)^[κ'] 0‖) ∧
              (∀ (N i κ : ℕ) (PX : ℂ → ℂ),
                  κ % n N = i % n N →
                    IsRing c n N i PX →
                      ∀ z,
                        ‖z - (f c)^[κ] 0‖ < r * (c₁ * diam (Bs c n (N + 1) κ)) →
                          z ∈ D (Bs c n N i) PX s) ∧
                ∀ N i κ : ℕ,
                  κ % n N = i % n N →
                    δ * diam (Bs c n N i) ≤ c₁ * diam (Bs c n (N + 1) κ) :=
  by
  obtain ⟨a₁, a0, h1⟩ := F.sep
  obtain ⟨a₂, b0, h2⟩ := F.ball_sub s0 hs
  obtain ⟨A, A1, h3⟩ := F.step
  have A0 : 0 < A := by linarith
  set c₁ := min (a₁ / (2 * r)) (a₂ / r) with hc
  have c0 : 0 < c₁ := lt_min (by positivity) (by positivity)
  have e1 : 2 * (r * c₁) ≤ a₁ :=
    by
    have := min_le_left (a₁ / (2 * r)) (a₂ / r)
    rw [← hc, le_div_iff₀ (by positivity)] at this; linarith
  have e2 : r * c₁ ≤ a₂ :=
    by
    have := min_le_right (a₁ / (2 * r)) (a₂ / r)
    rw [← hc, le_div_iff₀ r0] at this; linarith
  refine
    ⟨c₁, c0, c₁ / A, by positivity, fun N κ κ' hne z hz => ?_, fun N i κ PX hk hX z hz =>
      ?_, fun N i κ hk => ?_⟩
  · have m := F.orb (N + 1) κ
    have m' := F.orb (N + 1) κ'
    have g1 := h1 (N + 1) κ _ m _ (F.lit _ _ m') fun h => hne ((F.mem m').1 h).symm
    have g2 := h1 (N + 1) κ' _ m' _ (F.lit _ _ m) fun h => hne ((F.mem m).1 h)
    rw [norm_sub_rev] at g1
    have d1 := mul_le_mul_of_nonneg_right e1 (F.diam_pos (N + 1) κ).le
    have d2 := mul_le_mul_of_nonneg_right e1 (F.diam_pos (N + 1) κ').le
    have g3 := norm_sub_le_norm_sub_add_norm_sub ((f c)^[κ] 0) z ((f c)^[κ'] 0)
    rw [norm_sub_rev ((f c)^[κ] 0) z] at g3
    nlinarith
  · have hsub : Bs c n (N + 1) κ ⊆ Bs c n N i := congr (N := N) hk ▸ F.sub N κ
    refine h2 N i PX hX _ (hsub (F.orb _ κ)) ?_
    rw [mem_ball, dist_eq_norm]
    refine hz.trans_le ?_
    rw [← mul_assoc]
    exact mul_le_mul e2 (diam_mono hsub (F.cont N i).cpt.isBounded) diam_nonneg b0.le
  · have := h3 N i κ hk
    calc
      c₁ / A * diam (Bs c n N i) ≤ c₁ / A * (A * diam (Bs c n (N + 1) κ)) := by gcongr
      _ = _ := by field_simp

end Fam

/--
**the family exists**, for a sequence of satellite levels with bounded widths and bounded relative
periods
-/
theorem fam_of (c : ℂ) (n : ℕ → ℕ) (b : ℕ) {K : ℝ} (K0 : 0 < K) (hW : ∀ N, Wb c n K N)
    (hb : ∀ k, n (k + 1) ≤ b * n k) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ)
    (C : ∀ N, 1 ≤ N → Chain c N n t t' ρ y) : ∃ K', Fam K' b c n t t' ρ y :=
  by
  obtain ⟨K', -, h2⟩ := exists_bush_at c n b K0 hW hb t t' ρ y C
  exact ⟨K', C, hb, ⟨K, K0, hW⟩, h2⟩

end MLC.Pt
