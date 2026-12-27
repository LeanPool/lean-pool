/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzH
public import LeanPool.MandelbrotLocalConnectivity.BuU
public import LeanPool.MandelbrotLocalConnectivity.BuV
public import LeanPool.MandelbrotLocalConnectivity.BuW
public import LeanPool.MandelbrotLocalConnectivity.PtZR
public import LeanPool.MandelbrotLocalConnectivity.RzE

/-! # The choice of the disks, with the rings around the bushes

`BuU` (`coll_lift`, `ext_strips`), `BuV` (`Mk.map`), `BuW` (`exists_acc_map`, `exists_tw`) with
more conclusions; the proofs are the same, with a few more lines. New:
* `ring_one`: a lift of the exterior ring of a bush to its disk that meets the ring around the
  bush in the disk is this ring;
* `ext_strips_cl`: the strip `T` is one of the strips `CL` of the hole, near its lower end;
* `Tw.Gd`: the rings `T`, and their images under the maps `G` of the accesses, are the rings
  around the bushes in the disks (not other lifts of them);
* `exists_tw_good`: **the disks exist, with `Tw.Gd`**. The input is `sheet_ends_at`: all accesses
  of a hole end in one strip. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Delay (Om)
open MLC.Rg (Bsh Sp)
open MLC.Nc (Chain)
open MLC.Btt (Rb)
open MLC.StarRot (Sec')
open MLC.Annul

noncomputable section
namespace MLC.Bus

/-- **a ring in the plane lifts to the annular cover**, near the hole onto a strip -/
theorem coll_lift_low {K Y Z U₀ : Set ℂ} {P σ Q : ℂ → ℂ} {h H : ℝ} (A : AC K Y P h)
    (hKY : Disjoint K Y) (hH : 0 < H) (C : Collar Z Q H) (hQ : DifferentiableOn ℂ Q (S H))
    (o : IsOpen U₀) (hK : K ⊆ U₀) (hσ : DifferentiableOn ℂ σ U₀) (hi : InjOn σ U₀)
    (hZ : σ '' K = Z) (hm : ∀ z ∈ S H, ∃ x ∈ U₀, x ∈ Y ∧ σ x = Q z) :
    ∃ V : ℂ → ℂ,
      DifferentiableOn ℂ V (S H) ∧
        MapsTo V (S H) (S h) ∧
          (∀ z ∈ S H, V (z + 1) = V z + 1) ∧
            (∀ z ∈ S H, σ (P (V z)) = Q z ∧ P (V z) ∈ U₀) ∧
              ∃ ε > 0, ∀ w ∈ S h, w.im < ε → ∃ z ∈ S H, V z = w :=
  by
  set g : ℂ → ℂ := fun z => Function.invFunOn σ U₀ (Q z) with hg
  have im : ∀ z ∈ S H, Q z ∈ σ '' U₀ := fun z hz => by
    obtain ⟨x, h1, -, h2⟩ := hm z hz
    exact ⟨x, h1, h2⟩
  have g1 : ∀ z ∈ S H, g z ∈ U₀ ∧ σ (g z) = Q z := fun z hz =>
    ⟨Function.invFunOn_mem (im z hz), Function.invFunOn_eq (im z hz)⟩
  have g2 : MapsTo g (S H) Y := fun z hz =>
    by
    obtain ⟨x, h1, h3, h2⟩ := hm z hz
    rwa [hi (g1 z hz).1 h1 ((g1 z hz).2.trans h2.symm)]
  have gd : DifferentiableOn ℂ g (S H) := (inv_holo hσ hi o).comp hQ im
  have io : ∀ O ⊆ U₀, IsOpen O → IsOpen (σ '' O) := fun O hO ho =>
    by
    have hO' := hσ.mono hO
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hO'.analyticAt (ho.mem_nhds hz)
    rw [←
      h1.hasStrictDerivAt.map_nhds_eq
        (Koebe.deriv_ne_zero_of_injOn ho hO' (hi.mono hO) hz)];
    exact image_mem_map (ho.mem_nhds hz)
  have lo : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S H, z.im < ε → g z ∈ O :=
    fun O hO hKO =>
    by
    obtain ⟨ε, e0, h1⟩ :=
      C.low (σ '' (O ∩ U₀)) (io _ inter_subset_right (hO.inter o))
        (by rw [← hZ]; exact image_mono (subset_inter hKO hK))
    refine ⟨ε, e0, fun z hz h2 => ?_⟩
    obtain ⟨x, hx, h3⟩ := h1 z hz h2
    rw [hi (g1 z hz).1 hx.2 ((g1 z hz).2.trans h3.symm)]; exact hx.1
  have on :
    ∀ t > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ u ∈ O, u ∉ K → ∃ z ∈ S H, z.im < t ∧ g z = u :=
    fun t ht => by
    set t' := min t (H / 2)
    have t0 : 0 < t' := lt_min ht (by positivity)
    have t1 : t' < H := (min_le_right _ _).trans_lt (by linarith)
    refine
      ⟨U₀ ∩ σ ⁻¹' (Z ∪ Q '' S t'), hσ.continuousOn.isOpen_inter_preimage o (C.nhd t' t0 t1),
        fun x hx => ⟨hK hx, .inl (hZ ▸ mem_image_of_mem _ hx)⟩, fun x hx hxK => ?_⟩
    rcases hx.2 with h1 | ⟨z, hz, h1⟩
    · rw [← hZ] at h1; obtain ⟨x', h2, h3⟩ := h1
      exact absurd (hi hx.1 (hK h2) h3.symm ▸ h2) hxK
    · have hz' : z ∈ S H := S_mono t1.le hz
      exact
        ⟨z, hz', hz.2.trans_le (min_le_left _ _),
          hi (g1 z hz').1 hx.1 ((g1 z hz').2.trans h1)⟩
  obtain ⟨V, hV, he⟩ :=
    A.lift_LM hKY hH (E := g) gd.continuousOn g2
      (fun z hz => by simp only [hg, C.period z hz]) lo
      ⟨1, one_pos, fun z hz w hw _ _ e =>
        C.inj z hz w hw (by rw [← (g1 z hz).2, e, (g1 w hw).2])⟩
      on ⟨1, one_pos, gd.mono inter_subset_left⟩
  refine
    ⟨V, A.lift_diff (isOpen_S H) gd hV.cont hV.maps he, hV.maps, hV.period, fun z hz => by
      rw [he z hz]; exact ⟨(g1 z hz).2, (g1 z hz).1⟩, ?_⟩
  obtain ⟨ε, e0, h1⟩ := hV.onto 1 one_pos
  exact ⟨ε, e0, fun w hw h2 => by obtain ⟨z, hz, -, h3⟩ := h1 w hw h2; exact ⟨z, hz, h3⟩⟩

section
variable {K : ℝ} {c : ℂ} {p m m' i : ℕ} {α : ℂ} {q : ℕ} [NeZero q] {X' : Set ℂ}
  {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ}
  {P₀ u : ℂ → ℂ} {v a : ℂ} {ι e : ℂ → ℂ}

lemma ring_low (K0 : 0 < K) : 1 / (4 * K) < 1 / K / 2 :=
  by rw [div_div]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- the ring around the bush in its disk -/
lemma ring_opn (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e) :
    IsOpen (D X' E (hX / 2)) ∧ D X' E (hX / 2) ⊆ ball 0 1 :=
  by
  have hh := B.fill.ac.h_pos
  exact
    ⟨(colE B.fill).nhd _ (by linarith) (by linarith),
      union_subset B.fill.sub
        (by rintro _ ⟨z, hz, rfl⟩; exact (B.fill.e_maps (S_mono (by linarith) hz)).1)⟩

/-- a lift of the ring that meets the ring around the bush is this ring -/
theorem ring_one (K0 : 0 < K) (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e)
    {θ : ℝ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ (S θ))
    (lo : D (Bsh c p m i) φ θ ⊆ D (Bsh c p m i) PX (1 / (4 * K))) {r : ℂ → ℂ}
    (r1 : ContinuousOn r (S θ)) (r2 : MapsTo r (S θ) (ball 0 1))
    (r3 : ∀ z ∈ S θ, σ (r z) = φ z) {z₀ : ℂ} (hz₀ : z₀ ∈ S θ)
    (r4 : r z₀ ∈ D X' E (hX / 2)) : ∀ z ∈ S θ, r z ∈ D X' E (hX / 2) :=
  by
  have hh := B.fill.ac.h_pos
  have q1 := ring_low K0
  have hXK : 1 / (4 * K) ≤ hX / 2 := by have := B.wd.ringh; linarith
  obtain ⟨o1, o2⟩ := ring_opn B
  have im : ∀ z ∈ S θ, φ z ∈ σ '' D X' E (hX / 2) := fun z hz =>
    by
    rcases lo (Or.inr ⟨z, hz, rfl⟩) with h2 | ⟨w, hw, h2⟩
    · rw [← B.fill.img] at h2; obtain ⟨x, hx, h3⟩ := h2
      exact ⟨x, .inl hx, h3⟩
    · exact
        ⟨E w, .inr ⟨w, S_mono hXK hw, rfl⟩, by
          rw [B.fill.e_lift _ (S_mono (by linarith) hw), h2]⟩
  have g1 :
    ∀ z ∈ S θ,
      Function.invFunOn σ (D X' E (hX / 2)) (φ z) ∈ D X' E (hX / 2) ∧
        σ (Function.invFunOn σ (D X' E (hX / 2)) (φ z)) = φ z :=
    fun z hz => ⟨Function.invFunOn_mem (im z hz), Function.invFunOn_eq (im z hz)⟩
  have key :=
    lift_eq (convex_S θ).isPreconnected (q := σ) (f := r) (g := fun z =>
      Function.invFunOn σ (D X' E (hX / 2)) (φ z)) r1
      ((inv_holo (B.fill.holo.mono o2) B.inj o1).continuousOn.comp hφ im)
      (fun z hz => inj_of_deriv B.fill.holo (mem_ball1.1 (r2 hz)) (B.fill.imm _ (r2 hz)))
      (fun z hz => by rw [r3 z hz, (g1 z hz).2]) hz₀
      (B.inj r4 (g1 z₀ hz₀).1 (by rw [r3 z₀ hz₀, (g1 z₀ hz₀).2]))
  exact fun z hz => by rw [key z hz]; exact (g1 z hz).1

lemma ring_nhd (_K0 : 0 < K) (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e) :
    ∃ O ∈ 𝓝 (0 : ℂ), ∀ x ∈ O, ‖x‖ < 1 ∧ u x ∈ D X' E (hX / 2) :=
  by
  have b0 := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)
  have h1 : u ⁻¹' D X' E (hX / 2) ∈ 𝓝 (0 : ℂ) :=
    (B.wd.bd.univ.diff.continuousOn.continuousAt b0).preimage_mem_nhds
      (by rw [B.wd.base]; exact (ring_opn B).1.mem_nhds (.inl B.wd.zero))
  exact ⟨_, inter_mem b0 h1, fun x hx => ⟨mem_ball1.1 hx.1, hx.2⟩⟩

/-- a self-map over the covering that fixes `0` is the identity -/
lemma same_inv (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a ι e) {r : ℂ → ℂ}
    (r1 : Self r) (r2 : r 0 = 0) (r3 : ∀ z, ‖z‖ < 1 → σ (u (r z)) = σ (u z)) {z : ℂ}
    (hz : ‖z‖ < 1) : r z = z :=
  by
  have ub := B.wd.bd.univ.maps
  have dg : DifferentiableOn ℂ (fun z => σ (u z)) (ball 0 1) :=
    B.fill.holo.comp B.wd.bd.univ.diff fun z hz => (ub hz).1
  refine
    lift_eq (convex_ball (0 : ℂ) 1).isPreconnected (q := fun z => σ (u z)) (f := r) (g :=
      id) r1.1.continuousOn continuousOn_id (fun x hx => ?_)
      (fun x hx => r3 x (mem_ball1.1 hx)) (mem_ball_self one_pos) r2 z (mem_ball1.2 hz)
  have hx := r1.2 hx
  refine inj_of_deriv dg (mem_ball1.1 hx) ?_
  have h1 :=
    (B.fill.holo.differentiableAt (isOpen_ball.mem_nhds (ub hx).1)).hasDerivAt.comp (r x)
      (B.wd.bd.univ.diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  rw [show deriv (fun w => σ (u w)) (r x) = _ from h1.deriv]
  exact mul_ne_zero (B.fill.imm _ (ub hx).1) (B.wd.bd.univ.deriv_ne _ hx)
end

section
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y)
include F

/-- **the exterior ring of each hole, lifted to the universal covering of the bush, near `0`**; it
is a strip of `CL` -/
theorem ext_strips_cl : ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ), (∀ N i,
    Annul.Ext (Bs c n N i) (φ N i) (Θ N i)) → ∀ (N i q : ℕ) [NeZero q], n (N + 1) = n N * q →
    ∀ (X' : Set ℂ) (σ E : ℂ → ℂ) (hX : ℝ) (PX : ℂ → ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ)
        (h₀ : ℝ) (P₀ u : ℂ → ℂ) (v a : ℂ) (ι e : ℂ → ℂ), Bush K c (n N) (n (N + 1)) (n (N + 2))
        i (cu c (n (N + 1)) (y (N + 1)) i) q X' σ E hX PX h P h₀ P₀ u v a ι e →
    (D (Bs c n N i) (Px (φ N i)) θ ⊆ D (Bs c n N i) PX (1 / (4 * K))) ∧ ∀ j : ZMod q, ∃ T : ℂ → ℂ,
        DifferentiableOn ℂ T (S θ) ∧ MapsTo T (S θ) (ball 0 1) ∧ (∀ z ∈ S θ, σ (u (T z)) =
        Px (φ (N + 1) (kap (n N) i j)) z) ∧ dd 0 (T ((θ / 2 : ℝ) * I)) ≤ C ∧
      (∀ z ∈ S θ, u (T z) ∈ D X' E (hX / 2)) ∧ ∃ l, CL (Ytr c (n N) (n (N + 1)) (n (N + 2))
          i X' σ) (Qtr c (n N) (n (N + 1)) i X' σ) h P u j l ∧ ∃ ε > 0, ∀ w ∈ S (h j),
          w.im < ε → l w ∈ T '' S θ := by
  have K0 := F.Kpos
  have kp : 0 < 1 / K := by positivity
  have q1 : 1 / (4 * K) < 1 / K / 2 := by
    rw [div_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨θ, θ0, hθ⟩ := ext_low (h₁ := 1 / K) (t := 1 / (4 * K)) (by positivity) q1
  obtain ⟨C₁, _, C10, -, -, hC₁⟩ := oneBush b K K0
  obtain ⟨C₂, hC₂⟩ := lines_near b K K0
  obtain ⟨C₃, hC₃⟩ := mid (π / θ) C₁
  refine ⟨θ, θ0, C₂ + π * K + C₃, fun φ Θ X N i q _ hq X' σ E hX PX h P h₀ P₀ u v a ι e B => ⟨hθ _
      _ _ (X N i) (F.cont N i).cpt (F.cont N i).conn _ _ _ B.fill.ac (bsh_off (F.chain (N + 1)
      (by omega)) i) B.wd.ringh, fun j => ?_⟩⟩
  have hqb : q ≤ b := by have := F.bdd N; rw [hq, mul_comm b] at this; exact
      Nat.le_of_mul_le_mul_left this (F.pos N)
  have C2 := F.chain (N + 2) (by omega)
  have C1 := F.chain (N + 1) (by omega)
  have fil := B.fill
  have hh := fil.ac.h_pos
  set κ := kap (n N) i j with hκ
  have YX : Bs c n (N + 1) κ ⊆ Bs c n N i := (F.sub N κ).trans (Fam.congr (kap_mod j)).le
  have cY := F.cont (N + 1) κ
  have cX := F.cont N i
  have CE := ext_coll (X (N + 1) κ) cY.cpt cY.conn θ
  -- the ring of the hole
  obtain ⟨_, _, _, _, PY, FY, -, hY, -⟩ := F.fill (N + 1) κ
  have low1 := hθ _ _ _ (X (N + 1) κ) cY.cpt cY.conn _ _ _ FY.ac (bsh_off C2 κ) hY
  have low2 := hθ _ _ _ (X N i) cX.cpt cX.conn _ _ _ fil.ac (bsh_off C1 i) B.wd.ringh
  have hXK : 1 / (4 * K) ≤ hX / 2 := by have := B.wd.ringh; linarith
  have off : ∀ z ∈ S θ, Px (φ (N + 1) κ) z ∉ Lit c (n (N + 2)) := fun z hz h1 => by
    rcases low1 (Or.inr ⟨z, hz, rfl⟩) with h2 | ⟨w, hw, h2⟩
    · exact CE.avoid z hz h2
    · exact (FY.ac.maps (S_mono (by linarith) hw : w ∈ S _)).2 (h2 ▸ h1)
  have U0 : IsOpen (D X' E (hX / 2)) := (colE fil).nhd _ (by linarith) (by linarith)
  have UB : D X' E (hX / 2) ⊆ ball 0 1 := union_subset fil.sub (by
    rintro _ ⟨z, hz, rfl⟩; exact (fil.e_maps (S_mono (by linarith) hz)).1)
  have inU : ∀ z ∈ S θ, ∃ x ∈ D X' E (hX / 2), x ∈ ball (0 : ℂ) 1 \ ⋃ j, Ytr c (n N) (n (N + 1))
      (n (N + 2)) i X' σ (q := q) j ∧ σ x = Px (φ (N + 1) κ) z := fun z hz => by
    have h1 : Px (φ (N + 1) κ) z ∈ D (Bs c n N i) (Px (φ N i)) θ := (mem_ext (X N i)).2 fun h2 =>
      (ext_schwarz (X (N + 1) κ) (X N i) cY.cpt.isClosed YX h2).trans_lt ((mem_ext (X (N + 1)
          κ)).1 (Or.inr ⟨z, hz, rfl⟩) (CE.avoid z hz))
    obtain ⟨x, hx, h2⟩ : ∃ x ∈ D X' E (hX / 2), σ x = Px (φ (N + 1) κ) z := by
      rcases low2 h1 with h2 | ⟨w, hw, h2⟩
      · obtain ⟨x, hx, h3⟩ : _ ∈ σ '' X' := by rw [fil.img]; exact h2
        exact ⟨x, .inl hx, h3⟩
      · exact ⟨E w, .inr ⟨w, S_mono hXK hw, rfl⟩, by rw [fil.e_lift _ (S_mono (by linarith) hw),
          h2]⟩
    exact ⟨x, hx, ⟨UB hx, fun h3 => off z hz (by rw [B.union] at h3; rw [← h2]; exact h3.2)⟩, h2⟩
  obtain ⟨V, v1, v2, v3, v4, ε, e0, v5⟩ := coll_lift_low (B.acY j) (disjoint_left.2 fun x hx h1 =>
      h1.2 (mem_iUnion.2 ⟨j, hx⟩)) θ0 CE (px_diff (X (N + 1) κ) θ) U0 ((B.wd.holes j).trans
      subset_union_left) (fil.holo.mono UB) B.inj (B.img j) inU
  -- the strip near `0`
  have T := B.wd
  have hj : 0 < h j := (T.bd.inner j).pos
  have hjC := ((hC₁ q X' _ h P h₀ P₀ u hX _ v a (-1) ι e hqb T).1 j).2
  obtain ⟨l, hl⟩ := exists_cl T B.ptl j
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, h0⟩ := hC₂ q X' _ _ h P h₀ P₀ u hX _ v a (-1) ι e hqb T B.ptl j l hl
  have hx₀ : x₀.im = h j / 2 := hx₀
  have sbl := hl.lf.1
  set μ : ℂ := (θ / 2 : ℝ) * I with hμ
  have mμ : μ ∈ S θ := mid_mem θ0
  set r : ℤ := round (x₀.re - (V μ).re) with hr
  set w : ℂ := V μ + r with hw
  have wS : w ∈ S (h j) := add_int_S (v2 mμ) r
  have dm : DifferentiableOn ℂ (fun z => l (V z + r)) (S θ) := sbl.1.comp (v1.add_const _)
      fun z hz => add_int_S (v2 hz) r
  have mm : MapsTo (fun z => l (V z + r)) (S θ) (ball 0 1) := fun z hz => mem_ball1.2 (sbl.lt
      (add_int_S (v2 hz) r))
  have up : ∀ z ∈ S θ, u (l (V z + r)) = P j (V z) := fun z hz => by rw [hl.lf.2 _ (add_int_S (v2
      hz) r), Pw.per_int (B.acY j).period r _ (v2 hz)]
  refine ⟨fun z => l (V z + r), dm, mm, fun z hz => ?_, ?_, fun z hz => ?_, l, hl, ε, e0,
      fun w hw h1 => ?_⟩
  · rw [up z hz, (v4 z hz).1]
  rotate_left
  · rw [up z hz]; exact (v4 z hz).2
  · obtain ⟨z, hz, h2⟩ := v5 (w - r) (by have := add_int_S hw (-r); rwa [Int.cast_neg,
      ← sub_eq_add_neg] at this) (by simpa using h1)
    exact ⟨z, hz, by beta_reduce; rw [h2, sub_add_cancel]⟩
  have mμ1 : μ + 1 ∈ S θ := by simpa using add_int_S mμ 1
  have e1 : dd (l w) (l (w + 1)) ≤ π / θ := by
    have h1 := hol_dd θ0 dm (fun z hz => mem_ball1.1 (mm hz)) mμ mμ1
    beta_reduce at h1
    rw [v3 μ mμ, show V μ + 1 + r = w + 1 by rw [hw]; ring, sd_mid θ0 (by simp [μ]) (by simp [μ])]
        at h1
    simpa using h1
  have e2 := hC₃ (h j) hj hjC l sbl w wS e1
  set w' : ℂ := w.re + h j / 2 * I with hw'
  have w'i : w'.im = h j / 2 := by simp [w']
  have w'S : w' ∈ S (h j) := mid_mem' hj w'i
  have x0S : x₀ ∈ S (h j) := mid_mem' hj hx₀
  have e3 : dd (l x₀) (l w') ≤ π * K := by
    have h1 := hol_dd hj sbl.1 (fun z hz => sbl.lt hz) x0S w'S
    rw [sd_mid hj hx₀ w'i] at h1
    have h2 : |x₀.re - w'.re| ≤ 1 := by
      have : x₀.re - w'.re = x₀.re - (V μ).re - r := by simp [w', w]; ring
      rw [this, hr]; exact (abs_sub_round _).trans (by norm_num)
    have h3 : π / h j ≤ π * K := by rw [div_le_iff₀ hj]; have := T.high j; rw
          [div_le_iff₀ K0] at this; nlinarith [Real.pi_pos]
    calc _ ≤ _ := h1
      _ ≤ π * K * 1 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have l1 := sbl.lt x0S; have l2 := sbl.lt w'S; have l3 := sbl.lt wS
  rw [dd_comm] at e2
  exact (dd_tri (by simp) l2 l3).trans (add_le_add ((dd_tri (by simp) l1 l2).trans (add_le_add h0
      e3)) e2)
end

/-- `Mk.map` with an eventual property of the lift of the sheet, and with the end in a given
neighbourhood of `0` -/
theorem Mk.map_ev {K K₂ C₀ : ℝ} {c : ℂ} {p m m' m₃ i κ a q q₂ : ℕ} [NeZero q] [NeZero q₂]
    {α α₂ : ℂ} {X' : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX : ℂ → ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ →
    ℂ} {h₀ : ℝ} {P₀ u : ℂ → ℂ} {v a' : ℂ} {ι e' : ℂ → ℂ}
    (B : Bush K c p m m' i α q X' σ E hX PX h P h₀ P₀ u v a' ι e') {X₂ : Set ℂ} {σ₂ E₂ : ℂ → ℂ}
        {hX₂ : ℝ} {PX₂ : ℂ → ℂ} {h₂ : ZMod q₂ → ℝ} {P₂ : ZMod q₂ → ℂ → ℂ} {g₂ : ℝ} {R₂ u₂ : ℂ → ℂ}
        {v₂ a₂ : ℂ} {ι₂ e₂ : ℂ → ℂ}
    (B₂ : Bush K₂ c m m' m₃ κ α₂ q₂ X₂ σ₂ E₂ hX₂ PX₂ h₂ P₂ g₂ R₂ u₂ v₂ a₂ ι₂ e₂) {ks : ZMod q₂ → ℝ
        → ℂ} {o : _} {s : _} {τ e w H x : ℝ} (hx : x ∈ Ico 0 w) (hH : 0 < H) (M : Mk C₀ c a τ e w
        H x σ u (B₂.dsk ks o s) σ₂)
    {R' : ℂ → Prop} (hR : ∀ L : ℂ → ℂ, ContinuousOn L (Kr w H) → (∀ z ∈ Kr w H, ‖L z‖ < 1 ∧ σ (u
        (L z)) = (f c)^[a] (shd c τ e z)) → Tendsto (fun s : ℝ => L ((0 : ℝ) + s * I)) (𝓝[>] 0)
        (𝓝 0) → ∀ᶠ s : ℝ in 𝓝[>] 0, R' (L (x + s * I))) {O : Set ℂ} (hO : O ∈ 𝓝 (0 : ℂ)) :
    ∃ G : ℂ → ℂ, Self G ∧ (∀ z, ‖z‖ < 1 → σ₂ (u₂ (G z)) = σ (u z)) ∧ dd 0 (G 0) ≤ 2 * C₀ ∧ ∃ (L :
        ℂ → ℂ) (β : ℝ → ℂ), ContinuousOn L (Kr w H) ∧ (∀ z ∈ Kr w H, ‖L z‖ < 1 ∧ σ (u (L z)) =
        (f c)^[a] (shd c τ e z)) ∧ Tendsto (fun s : ℝ => L ((0 : ℝ) + s * I)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ δ₁ δ : ℝ, δ ∈ Ioo 0 δ₁ ∧ δ < H / 2 ∧ ContinuousOn β (Ioo 0 δ₁) ∧ Tendsto β (𝓝[>] 0) (𝓝 0)
          ∧ (∀ s ∈ Ioo 0 δ₁, ‖β s‖ < 1 ∧ σ₂ (u₂ (β s)) = (f c)^[a] (shd c τ e (x + s * I)))
          ∧ G (L (x + δ * I)) = β δ ∧ R' (L (x + δ * I)) ∧ β δ ∈ O := by
  obtain ⟨L, β, L1, L2, L3, ⟨δ₁, d1, b1, b2, b3⟩, ev⟩ := M
  have ev' : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 δ₁ ∧ s ∈ Ioo 0 (H / 2) ∧ R' (L (x + s * I)) ∧ β s ∈ O :=
    by filter_upwards [hR L L1 L2 L3, b2 hO, Ioo_mem_nhdsGT d1, Ioo_mem_nhdsGT (half_pos hH)]
    with s k k' h h' using ⟨h, h', k, k'⟩
  obtain ⟨δ, ⟨hh, h0, A, B', a1, a2, a3, a4, a5, ⟨w₀, w1, w2, w3⟩, z₀, z1, z2, z3⟩, d2, d3, d4,
      d5⟩ := (ev.and ev').exists
  have ub : MapsTo u (ball 0 1) (ball 0 1 \ ⋃ j, Ytr c p m m' i X' σ (q := q) j) :=
      B.wd.bd.univ.maps
  have F := B₂.fill
  have hβ := b3 δ d2
  have hz₁ : (x + δ * I : ℂ) ∈ Kr w H := kr_mem hx ⟨d3.1, by linarith [d3.2]⟩
  have hL := L2 _ hz₁
  have eβ : σ (u (L (x + δ * I))) = σ₂ (u₂ (β δ)) := hL.2.trans hβ.2.symm
  have Tm : MapsTo (fun z => σ (u z)) (ball 0 1) (Om c 0 \ Lit c m') := B.off.comp ub
  have Td : DifferentiableOn ℂ (fun z => σ (u z)) (ball 0 1) := B.fill.holo.comp B.wd.bd.univ.diff
      fun z hz => (ub hz).1
  have ub₂ := B₂.wd.bd.univ.maps
  -- through the ring of `Y`
  have bβ := (ub₂ (mem_ball1.2 hβ.1)).1
  obtain ⟨ζ, hζ, eζ⟩ := F.e_onto' bβ fun h => (Tm (mem_ball1.2 hL.1)).2 (by
      beta_reduce; rw [eβ]; exact (show u₂ (β δ) ∈ ball 0 1 ∩ σ₂ ⁻¹' Lit c m'
      by rw [F.pre]; exact h).2)
  obtain ⟨V, V1, V2, V3, V4⟩ := F.ac.lift (ball 0 1) (convex_ball _ _) _ Td.continuousOn Tm _
      (mem_ball1.2 hL.1) ζ hζ (by rw [eβ]; exact ((congrArg σ₂ eζ).symm.trans
      (F.e_lift ζ hζ)).symm)
  have Vd := F.ac.lift_diff isOpen_ball Td V1 V2 V3
  obtain ⟨G, g1, g2, g3, g4⟩ := B₂.wd.bd.univ.lift (fun z => E₂ (V z)) (F.e_holo.comp Vd V2)
      (fun z hz => ⟨(F.e_maps (V2 hz)).1, fun h => (F.e_maps (V2 hz)).2 (iUnion_subset B₂.wd.holes
      h)⟩) _ (mem_ball1.2 hL.1) _ (mem_ball1.2 hβ.1) (by rw [V4]; exact eζ.symm)
  have sG : Self G := ⟨g1, g2⟩
  have GT : ∀ z, ‖z‖ < 1 → σ₂ (u₂ (G z)) = σ (u z) := fun z hz => by rw [g3 z (mem_ball1.2 hz),
      F.e_lift _ (V2 (mem_ball1.2 hz)), V3 z (mem_ball1.2 hz)]
  -- `G ∘ A = B`
  have inj : ∀ x ∈ ball (0 : ℂ) 1, ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (fun z => σ₂ (u₂ z)) V :=
      fun x hx => by
    have T2 : DifferentiableOn ℂ (fun z => σ₂ (u₂ z)) (ball 0 1) := F.holo.comp B₂.wd.bd.univ.diff
        fun z hz => (ub₂ hz).1
    refine inj_of_deriv T2 (mem_ball1.1 hx) ?_
    have h1 := (F.holo.differentiableAt (isOpen_ball.mem_nhds (ub₂ hx).1)).hasDerivAt.comp x
        (B₂.wd.bd.univ.diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
    rw [show deriv (fun w => σ₂ (u₂ w)) x = _ from h1.deriv]
    exact mul_ne_zero (F.imm _ (ub₂ hx).1) (B₂.wd.bd.univ.deriv_ne x hx)
  have GA := lift_eq (q := fun z => σ₂ (u₂ z)) (convex_S hh).isPreconnected (f :=
      fun z => G (A z)) (g := B') (g1.continuousOn.comp a1.continuousOn a2) a3.continuousOn (fun z
      hz => inj _ (g2 (a2 hz)))
    (fun z hz => by rw [GT _ (mem_ball1.1 (a2 hz))]; exact a5 z hz) w1 (by rw [w2,
        g4, w3])
  refine ⟨G, sG, GT, ?_, L, β, L1, L2, L3, δ₁, δ, d2, d3.2, b1, b2, b3, g4, d4, d5⟩
  have k0 : ‖(0 : ℂ)‖ < 1 := by simp
  have k1 := mem_ball1.1 (a2 z1)
  have k2 := sG.dd k1 k0
  rw [GA z₀ z1, dd_comm (A z₀)] at k2
  have := dd_tri k0 (mem_ball1.1 (a4 z1)) (sG.lt k0)
  linarith

/-- the lifts of all sheets of the hole `κ` end in the set `A` -/
def En (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y : ℕ → ℂ) (σ u : ℂ → ℂ) (N κ : ℕ) (A : Set ℂ) :
    Prop :=
  ∀ (τ e x : ℝ) (L : ℂ → ℂ),
    Dir (t (N + 1)) (t' (N + 1)) τ e →
      x ∈ Ico 0 (w₁ n N t t') →
        Tendsto (Rb c (τ + e * x)) (𝓝[>] 0) (𝓝 (y (N + 2))) →
          ContinuousOn L (Kr (w₁ n N t t') (H₁ n N)) →
            (∀ z ∈ Kr (w₁ n N t t') (H₁ n N),
                ‖L z‖ < 1 ∧ σ (u (L z)) = (f c)^[κ - 1] (shd c τ e z)) →
              Tendsto (fun s : ℝ => L ((0 : ℝ) + s * I)) (𝓝[>] 0) (𝓝 0) →
                ∀ᶠ s : ℝ in 𝓝[>] 0, L (x + s * I) ∈ A

/-- `x` is in the ring around the bush of the level `N` that contains `κ` -/
def Tw.On {K θ C : ℝ} {c : ℂ} {n : ℕ → ℕ} {y : ℕ → ℂ} {pr : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℝ}
    {φ : ℕ → ℕ → ℂ → ℂ} (W : Tw K θ C c n y pr a φ) (N κ : ℕ) (x : ℂ) : Prop :=
  W.u N (Rz.ptl (n N) κ) x ∈
    D (W.X N (Rz.ptl (n N) κ)) (W.E N (Rz.ptl (n N) κ)) (W.hX N (Rz.ptl (n N) κ) / 2)

/-- **the rings are the rings around the bushes in the disks** -/
structure Tw.Gd {K θ C : ℝ} {c : ℂ} {n : ℕ → ℕ} {y : ℕ → ℂ} {pr : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℝ}
    {φ : ℕ → ℕ → ℂ → ℂ} (W : Tw K θ C c n y pr a φ) : Prop where
  t : ∀ N, ∀ κ ∈ Icc 1 (n (N + 1)), ∀ z ∈ S θ, W.On N κ (W.T N κ z)
  g :
    ∀ N,
      ∀ lam ∈ Icc 1 (n (N + 2)),
        ∀ z ∈ S θ, W.On (N + 1) lam (W.G N lam (W.T N (Rz.ptl (n (N + 1)) lam) z))

section
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (F : Fam K b c n t t' ρ y)
include F

omit F in
lemma Nf.ub {N i : ℕ} {X : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX u : ℂ → ℂ}
    (H : Nf K c n y N i X σ E hX PX u) :
    DifferentiableOn ℂ u (ball 0 1) ∧ MapsTo u (ball 0 1) (ball 0 1) :=
  by
  obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, -, B⟩ := H
  exact ⟨B.wd.bd.univ.diff, fun z hz => (B.wd.bd.univ.maps hz).1⟩

omit F in
/-- the ray of an access, in the sector, lands at the base point -/
lemma acc_ld (CC : ∀ N, 1 ≤ N → Chain c N n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf)
    (A : Rz.Acc n t t' pr τ e x a) {N lam : ℕ} (hl : lam ∈ Icc 1 (n (N + 2))) :
    Tendsto (Rb c (τ N lam + e N lam * x N lam)) (𝓝[>] 0) (𝓝 (y (N + 2))) :=
  by
  have C3 := CC (N + 3) (by omega)
  have hm : 0 < n (N + 1) := (L.lv (N + 1) (by omega)).hn
  obtain ⟨q₂, hq₂⟩ : ∃ q₂, n (N + 2) = n (N + 1) * q₂ := (C3.lt (N + 1) (by omega)).2
  have : NeZero q₂ :=
    ⟨fun h => by have := hl.1; have := hl.2; rw [hq₂, h, mul_zero] at this; omega⟩
  have k1 := (Rz.ptl_mem hm lam).1
  obtain ⟨τ₁, e₁, x₁, k, z, d, x0, x1, hk, ha⟩ :=
    acc_split C3 (q₂ := q₂) k1 (((lam - 1) / n (N + 1) : ℕ) : ZMod q₂)
  have hll :
    kap (n (N + 1)) (Rz.ptl (n (N + 1)) lam) (((lam - 1) / n (N + 1) : ℕ) : ZMod q₂) =
      lam :=
    kap_ptl (hq₂ ▸ hl)
  obtain ⟨z₂, hz₂⟩ :=
    pow_ang (t_per (N := N + 1) C3) (a := lam + (n (N + 2) - 1)) (b := lam - 1)
      (by
        have : 0 < n (N + 2) := (L.lv (N + 2) (by omega)).hn; have := hl.1
        rw [show lam + (n (N + 2) - 1) = lam - 1 + n (N + 2) by omega];
        exact Nat.add_modEq_right)
  rw [ang, hll, hz₂] at ha
  obtain ⟨h1, h2, h3⟩ := acc_uq L A hl (z := z₂ - z) d x0 x1 (by push_cast; linarith)
  rw [← h1, ← h2, ← h3]
  exact acc_land (CC (N + 2) (by omega)) hk

/-- the map of one access -/
theorem exists_acc_map_ev {K₁ K₂ C₀ : ℝ} (L : Lvs c n t t' ρ y y' Kf)
    (A : Rz.Acc n t t' pr τ e x a) {N lam q q₂ : ℕ} [NeZero q] [NeZero q₂]
    (hq : n (N + 1) = n N * q) (hq₂ : n (N + 2) = n (N + 1) * q₂)
    (hl : lam ∈ Icc 1 (n (N + 2))) {Xa : Set ℂ} {σa Ea : ℂ → ℂ} {hXa : ℝ} {PXa : ℂ → ℂ}
    {ha' : ZMod q → ℝ} {Pa : ZMod q → ℂ → ℂ} {ga : ℝ} {Ra ua : ℂ → ℂ} {va aa : ℂ}
    {ιa ea : ℂ → ℂ}
    (Ba :
      Bush K₁ c (n N) (n (N + 1)) (n (N + 2)) (Rz.ptl (n N) lam)
        (cu c (n (N + 1)) (y (N + 1)) (Rz.ptl (n N) lam)) q Xa σa Ea hXa PXa ha' Pa ga Ra ua
        va aa ιa ea)
    {Xd : Set ℂ} {σd Ed : ℂ → ℂ} {hXd : ℝ} {PXd : ℂ → ℂ} {hd : ZMod q₂ → ℝ}
    {Pd : ZMod q₂ → ℂ → ℂ} {gd : ℝ} {Rd' ud : ℂ → ℂ} {vd ad : ℂ} {ιd ed : ℂ → ℂ}
    (Bd :
      Bush K₂ c (n (N + 1)) (n (N + 2)) (n (N + 3)) (Rz.ptl (n (N + 1)) lam)
        (cu c (n (N + 2)) (y (N + 2)) (Rz.ptl (n (N + 1)) lam)) q₂ Xd σd Ed hXd PXd hd Pd gd
        Rd' ud vd ad ιd ed)
    {ks : ZMod q₂ → ℝ → ℂ} {o : _} {s : _}
    (hmk :
      Mk C₀ c (Rz.ptl (n (N + 1)) lam - 1) (τ N lam) (e N lam) (w₁ n N t t') (H₁ n N)
        (x N lam) σa ua (Bd.dsk ks o s) σd)
    {R' : ℂ → Prop}
    (hR :
      ∀ L : ℂ → ℂ,
        ContinuousOn L (Kr (w₁ n N t t') (H₁ n N)) →
          (∀ z ∈ Kr (w₁ n N t t') (H₁ n N),
              ‖L z‖ < 1 ∧
                σa (ua (L z)) =
                  (f c)^[Rz.ptl (n (N + 1)) lam - 1] (shd c (τ N lam) (e N lam) z)) →
            Tendsto (fun s : ℝ => L ((0 : ℝ) + s * I)) (𝓝[>] 0) (𝓝 0) →
              ∀ᶠ s : ℝ in 𝓝[>] 0, R' (L (x N lam + s * I)))
    {O : Set ℂ} (hO : O ∈ 𝓝 (0 : ℂ)) :
    ∃ g : ℂ → ℂ,
      Self g ∧
        (∀ z, ‖z‖ < 1 → σd (ud (g z)) = σa (ua z)) ∧
          dd 0 (g 0) ≤ 2 * C₀ ∧
            (∃ p, ‖p‖ < 1 ∧ R' p ∧ g p ∈ O) ∧
              ∀ (z : ℂ) (γ γ' : ℝ → ℂ),
                Pth (ball 0 1) 0 z γ →
                  Pth (ball 0 1) 0 (g z) γ' →
                    Lnd (Orb c)ᶜ ((fun z => σa (ua z)) ∘ γ)
                      (cat (Rz.dd' c n y pr a N lam) ((fun z => σd (ud z)) ∘ γ')) :=
  by
  have C2 := F.chain (N + 2) (by omega)
  have C1 := F.chain (N + 1) (by omega)
  have hH : 0 < H₁ n N := H₁_pos
  obtain ⟨x0, x1⟩ := A.dist N lam hl
  have hx : x N lam ∈ Ico 0 (w₁ n N t t') := ⟨x0.le, x1⟩
  obtain ⟨g, g1, g2, g3, L', β, l1, l2, l3, δ₁, δ, d1, d2, b1, b2, b3, g4, g5, g6⟩ :=
    Mk.map_ev Ba Bd hx hH hmk hR hO
  refine
    ⟨g, g1, g2, g3, ⟨_, (l2 _ (kr_mem hx ⟨d1.1, by linarith⟩)).1, g5, g4 ▸ g6⟩,
      fun z γ γ' hγ hγ' => ?_⟩
  have Ma := Nf.maps F (N := N) (K₉ := K₁) ⟨q, ‹_›, _, _, _, _, _, _, _, _, hq, Ba⟩
  have Md := Nf.maps F (N := N + 1) (K₉ := K₂) ⟨q₂, ‹_›, _, _, _, _, _, _, _, _, hq₂, Bd⟩
  have dp := Rz.dd_fac F.chain L A hl
  have ea : cu c (n (N + 1)) (y (N + 1)) (Rz.ptl (n N) lam) = Rz.al c n y N (pr N lam) :=
    cu_eq C1 (by rw [Nat.add_sub_cancel, (A.mem N lam hl).2, Rz.ptl_mod hl.1])
  have ed' :
    cu c (n (N + 2)) (y (N + 2)) (Rz.ptl (n (N + 1)) lam) = Rz.al c n y (N + 1) lam :=
    cu_eq (N := N + 2) C2
      (by rw [show N + 2 - 1 = N + 1 by omega, Rz.ptl_mod hl.1])
        -- the two halves
  set H := H₁ n N with hHd
  set s₁ : ℝ := 1 - δ / (2 * H) with hs₁
  have hs34 : 3 / 4 ≤ s₁ :=
    by
    have : δ / (2 * H) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [d2]
    linarith
  have hs1 : s₁ < 1 := by have : 0 < δ / (2 * H) := div_pos d1.1 (by positivity); linarith
  have eq := fun {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) => Rz.dd'_form L A hl hs
  have zc :
    ContinuousOn (fun s : ℝ => L' ((Rz.zX (x N lam) s : ℝ) + (Rz.zV H s : ℝ) * I))
      (Ioo 0 1) :=
    l1.comp (f := fun s : ℝ => ((Rz.zX (x N lam) s : ℝ) : ℂ) + (Rz.zV H s : ℝ) * I)
      (by unfold Rz.zX Rz.zV; fun_prop) fun s hs => Rz.z_kr hH hx hs
  have mulr : ∀ {A : ℝ}, 0 < A → Tendsto (fun s : ℝ => A * s) (𝓝[>] 0) (𝓝[>] 0) :=
    fun {A} hA => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => A * s) (𝓝 0) (𝓝 (A * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hA hs
  have z0 :
    Tendsto (fun s : ℝ => L' ((Rz.zX (x N lam) s : ℝ) + (Rz.zV H s : ℝ) * I)) (𝓝[>] 0)
      (𝓝 0) :=
    by
    refine (l3.comp (mulr hH)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    have e1 : Rz.zX (x N lam) s = 0 := by
      rw [Rz.zX, max_eq_left ((min_le_right _ _).trans (by linarith [hs.2])), mul_zero]
    have e2 : Rz.zV H s = H * s := by
      rw [Rz.zV, min_eq_left (by linarith [hs.2] : 2 * s ≤ 1),
        min_eq_left (by linarith [hs.2])];
      ring
    simp only [Function.comp, e1, e2]
  have c0 := ext_zero zc z0
  have H2 : 0 < 2 * H := by positivity
  set k₀ : ℝ → ℂ := fun r => if r = 0 then 0 else β (2 * H * r) with hk₀
  have r2 : ∀ {r : ℝ}, r ∈ Ioo 0 (δ₁ / (2 * H)) → 2 * H * r ∈ Ioo 0 δ₁ := fun {r} hr =>
    ⟨mul_pos H2 hr.1, by have := hr.2; rw [lt_div_iff₀ H2] at this; linarith⟩
  have c1 : ContinuousOn k₀ (Ico 0 (δ₁ / (2 * H))) :=
    ext_zero (f := fun r => β (2 * H * r))
      (b1.comp (f := fun r : ℝ => 2 * H * r) (by fun_prop) fun r hr => r2 hr)
      (b2.comp (mulr H2))
  have r0 : ∀ s ∈ Icc s₁ 1, 1 - s ∈ Ico 0 (δ₁ / (2 * H)) := fun s hs =>
    ⟨by linarith [hs.2],
      by
      have h1 : δ / (2 * H) < δ₁ / (2 * H) := div_lt_div_of_pos_right d1.2 H2
      linarith [hs.1]⟩
  have r1 : ∀ s ∈ Icc s₁ 1, 1 - s ≠ 0 → 1 - s ∈ Ioo 0 (δ₁ / (2 * H)) := fun s hs h =>
    ⟨lt_of_le_of_ne (r0 s hs).1 (Ne.symm h), (r0 s hs).2⟩
  have r3 : ∀ s ∈ Icc 0 s₁, s ≠ 0 → s ∈ Ioo (0 : ℝ) 1 := fun s hs h =>
    ⟨lt_of_le_of_ne hs.1 (Ne.symm h), hs.2.trans_lt hs1⟩
  have ep :
    ∀ s,
      3 / 4 ≤ s →
        ((Rz.zX (x N lam) s : ℝ) : ℂ) + (Rz.zV H s : ℝ) * I =
          x N lam + (2 * H * (1 - s) : ℝ) * I :=
    fun s hs =>
    by
    have e1 : Rz.zX (x N lam) s = x N lam := by
      rw [Rz.zX, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    have e2 : Rz.zV H s = 2 * H * (1 - s) := by
      rw [Rz.zV, min_eq_right (by linarith : (1 : ℝ) ≤ 2 * s), min_eq_right (by linarith)];
      ring
    rw [e1, e2]
  have hδ : 2 * H * (1 - s₁) = δ := by rw [hs₁]; field_simp; ring
  refine
    arc_class (P := (Orb c)ᶜ) Ma.1.continuousOn Ma.2 Md.1.continuousOn Md.2 dp (s₁ := s₁)
      ⟨by linarith, hs1.le⟩ (g₀ := fun s =>
      if s = 0 then 0 else L' ((Rz.zX (x N lam) s : ℝ) + (Rz.zV H s : ℝ) * I)) (g₁ :=
      fun s => k₀ (1 - s)) (c0.mono fun s hs => ⟨hs.1, hs.2.trans_lt hs1⟩) (fun s hs => ?_)
      (by simp) (fun s hs => ?_) (c1.comp (f := fun s : ℝ => 1 - s) (by fun_prop) r0)
      (fun s hs => ?_) (by simp [hk₀]) (fun s hs => ?_) g1 g2 ?_ hγ hγ'
  · by_cases h0 : s = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact mem_ball1.2 (l2 _ (Rz.z_kr hH hx (r3 s hs h0))).1
  · by_cases h0 : s = 0
    · subst h0
      simp only [ite_true]; rw [dp.2.2.1, Ba.wd.base, Ba.cusp, ea]
    · simp only [h0, ite_false]
      rw [(l2 _ (Rz.z_kr hH hx (r3 s hs h0))).2, eq (r3 s hs h0)]
  · by_cases h0 : 1 - s = 0
    · simp [hk₀, h0]
    · simp only [hk₀, h0, ite_false]
      exact mem_ball1.2 (b3 _ (r2 (r1 s hs h0))).1
  · by_cases h0 : 1 - s = 0
    · obtain rfl : s = 1 := by linarith
      simp only [hk₀, h0, ite_true]; rw [dp.2.2.2, Bd.wd.base, Bd.cusp, ed']
    · simp only [hk₀, h0, ite_false]
      rw [(b3 _ (r2 (r1 s hs h0))).2, eq ⟨by linarith [hs.1], by linarith [(r1 s hs h0).1]⟩,
        ep s (by linarith [hs.1])]
  · have h0 : s₁ ≠ 0 := by linarith
    have h0' : 1 - s₁ ≠ 0 := by linarith
    simp only [h0, ite_false, hk₀, h0', ep s₁ hs34, hδ]; exact g4

/-- **the disks exist**, with the rings around the bushes -/
theorem exists_tw_good (L : Lvs c n t t' ρ y y' Kf) (A : Rz.Acc n t t' pr τ e x a) : ∃ θ : ℝ,
    0 < θ ∧ ∃ C : ℝ, ∀ (φ Θ : ℕ → ℕ → ℂ → ℂ), (∀ N i, Annul.Ext (Bs c n N i) (φ N i) (Θ N i))
    → ∃ W : Tw K θ C c n y pr a φ, Tw.Gd W ∧ ∀ N, ∀ i ∈ Icc 1 (n N), D (Bs c n N i) (Px (φ N i))
    θ ⊆ D (Bs c n N i) (W.PX N i) (1 / (4 * K)) := by
  have CC := F.chain
  obtain ⟨θ, θ0, C₁, hT⟩ := ext_strips_cl F
  obtain ⟨K₀, k0, hW⟩ := F.wb
  obtain ⟨K', C₀, k0', hM⟩ := all_marks c n b k0 hW F.bdd t t' ρ y CC
  refine ⟨θ, θ0, max C₁ (2 * C₀), fun φ Θ hφ => ?_⟩
  -- the choice of the disks
  have h1 : ∀ N i, ∃ (X : Set ℂ) (σ E : ℂ → ℂ) (hX : ℝ) (PX u : ℂ → ℂ), i ∈ Icc 1 (n N)
      → Nf K c n y N i X σ E hX PX u := fun N i => by
    by_cases hi : i ∈ Icc 1 (n N)
    · obtain ⟨q, q0, hq⟩ := F.quot N
      have : NeZero q := ⟨q0.ne'⟩
      obtain ⟨X', σ, E, hX, PX, h, P, h₀, P₀, u, v, a, ι, e, B⟩ := F.bush N i hi.1 hi.2 q hq
      exact ⟨X', σ, E, hX, PX, u, fun _ => ⟨q, this, h, P, h₀, P₀, v, a, ι, e, hq, B⟩⟩
    · exact ⟨∅, id, id, 0, id, id, fun h => absurd h hi⟩
  choose X σ E hX PX u nf using h1
  have pm : ∀ N κ, Rz.ptl (n N) κ ∈ Icc 1 (n N) := fun N κ => Rz.ptl_mem (F.pos N) κ
  have lo : ∀ N, ∀ i ∈ Icc 1 (n N), D (Bs c n N i) (Px (φ N i)) θ ⊆ D (Bs c n N i) (PX N i)
      (1 / (4 * K)) := fun N i hi => by
    obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, hq, B⟩ := nf N i hi
    exact (hT φ Θ hφ N _ q hq _ _ _ _ _ _ _ _ _ _ _ _ _ _ B).1
  have rg : ∀ N, ∀ i ∈ Icc 1 (n N), ∀ r : ℂ → ℂ, ContinuousOn r (S θ) → MapsTo r (S θ) (ball 0 1)
      → (∀ z ∈ S θ, σ N i (r z) = Px (φ N i) z) → ∀ z₀ ∈ S θ, r z₀ ∈ D (X N i) (E N i)
      (hX N i / 2) → ∀ z ∈ S θ, r z ∈ D (X N i) (E N i) (hX N i / 2) := fun N i hi r r1 r2 r3 z₀
      hz₀ r4 => by
    obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, hq, B⟩ := nf N i hi
    exact ring_one (F.Kpos) B (px_diff (hφ N i) θ).continuousOn (lo N i hi) r1 r2 r3 hz₀ r4
  have nz : ∀ N, ∀ i ∈ Icc 1 (n N), ∃ O ∈ 𝓝 (0 : ℂ), ∀ x ∈ O, ‖x‖ < 1 ∧ u N i x ∈ D (X N i)
      (E N i) (hX N i / 2) := fun N i hi => by
    obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, hq, B⟩ := nf N i hi
    exact ring_nhd (F.Kpos) B
  -- the rings
  have h2 : ∀ N κ, ∃ T : ℂ → ℂ, κ ∈ Icc 1 (n (N + 1)) → (DifferentiableOn ℂ T (S θ)
      ∧ MapsTo T (S θ) (ball 0 1)) ∧ (∀ z ∈ S θ, σ N (Rz.ptl (n N) κ) (u N (Rz.ptl (n N) κ) (T z))
      = Px (φ (N + 1) κ) z) ∧ dd 0 (T ((θ / 2 : ℝ) * I)) ≤ C₁ ∧ (∀ z ∈ S θ, u N (Rz.ptl (n N) κ)
      (T z) ∈ D (X N (Rz.ptl (n N) κ)) (E N (Rz.ptl (n N) κ)) (hX N (Rz.ptl (n N) κ) / 2))
      ∧ En c n t t' y (σ N (Rz.ptl (n N) κ)) (u N (Rz.ptl (n N) κ)) N κ (T '' S θ) := fun N κ => by
    by_cases hκ : κ ∈ Icc 1 (n (N + 1))
    · obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, hq, B⟩ := nf N _ (pm N κ)
      obtain ⟨T, t1, t2, t3, t4, t5, l, hl, ε, e0, t6⟩ := (hT φ Θ hφ N _ q hq _ _ _ _ _ _ _ _ _ _
          _ _ _ _ B).2 (((κ - 1) / n N : ℕ) : ZMod q)
      have ek := kap_ptl (hq ▸ hκ)
      rw [ek] at t3
      refine ⟨T, fun _ => ⟨⟨t1, t2⟩, t3, t4, t5, fun τ e x L d hx hll L1 L2 L3 => ?_⟩⟩
      have pk := pm N κ
      refine (sheet_ends_at (CC (N + 2) (by omega)) hq d B pk.1 pk.2 _ L1 (by rw [ek]; exact L2)
          L3 hx hll hl ε e0).mono ?_
      rintro s ⟨w, ⟨w1, w2⟩, w3⟩
      rw [← w3]; exact t6 w w1 w2
    · exact ⟨id, fun h => absurd h hκ⟩
  choose T hT' using h2
  -- the maps of the accesses
  have h3 : ∀ N lam, ∃ G : ℂ → ℂ, lam ∈ Icc 1 (n (N + 2)) → Self G ∧ (∀ z, ‖z‖ < 1 → σ (N + 1)
      (Rz.ptl (n (N + 1)) lam) (u (N + 1) (Rz.ptl (n (N + 1)) lam) (G z)) = σ N (Rz.ptl (n N) lam)
      (u N (Rz.ptl (n N) lam) z)) ∧ dd 0 (G 0) ≤ 2 * C₀ ∧
      (∃ p ∈ T N (Rz.ptl (n (N + 1)) lam) '' S θ, u (N + 1) (Rz.ptl (n (N + 1)) lam) (G p)
          ∈ D (X (N + 1) (Rz.ptl (n (N + 1)) lam)) (E (N + 1) (Rz.ptl (n (N + 1)) lam))
          (hX (N + 1) (Rz.ptl (n (N + 1)) lam) / 2)) ∧
      ∀ (z : ℂ) (γ γ' : ℝ → ℂ), Pth (ball 0 1) 0 z γ → Pth (ball 0 1) 0 (G z) γ' →
        Lnd (Orb c)ᶜ ((fun z => σ N (Rz.ptl (n N) lam) (u N (Rz.ptl (n N) lam) z)) ∘ γ)
            (cat (Rz.dd' c n y pr a N lam) ((fun z => σ (N + 1) (Rz.ptl (n (N + 1)) lam)
            (u (N + 1) (Rz.ptl (n (N + 1)) lam) z)) ∘ γ')) := fun N lam => by
    by_cases hl : lam ∈ Icc 1 (n (N + 2))
    swap
    · exact ⟨id, fun h => absurd h hl⟩
    have C3 := CC (N + 3) (by omega)
    have C2 := CC (N + 2) (by omega)
    have hkm := pm (N + 1) lam
    have him := pm N lam
    have pp := F.ptl_ptl (N := N) hl.1
    have M₂ := (nf (N + 1) _ hkm).maps F
    have en := (hT' N _ hkm).2.2.2.2
    rw [pp] at en
    obtain ⟨O, hO, hO'⟩ := nz (N + 1) _ hkm
    have dl := A.dir N lam hl
    obtain ⟨xl0, xl1⟩ := A.dist N lam hl
    obtain ⟨q, _, h, P, h₀, P₀, v, a₁, ι, e₁, hq, B⟩ := nf N _ him
    obtain ⟨q₂, _, h', P', h₀', P₀', v', a₁', ι', e₁', hq₂, B'⟩ := nf (N + 1) _ hkm
    obtain ⟨_, σa, _, _, _, _, _, _, _, ua, _, _, _, _, Ba, D, σ', _, hD, -, -, mk⟩ :=
        hM N _ him.1 him.2 q q₂ hq hq₂
    have hj : kap (n N) (Rz.ptl (n N) lam) (((Rz.ptl (n (N + 1)) lam - 1) / n N : ℕ) : ZMod q) =
        Rz.ptl (n (N + 1)) lam := by
      have := kap_ptl (p := n N) (q := q) (κ := Rz.ptl (n (N + 1)) lam) (hq ▸ hkm)
      rwa [pp] at this
    have hll : kap (n (N + 1)) (Rz.ptl (n (N + 1)) lam) (((lam - 1) / n (N + 1) : ℕ) : ZMod q₂) =
        lam := kap_ptl (hq₂ ▸ hl)
    replace hD := hD (((Rz.ptl (n (N + 1)) lam - 1) / n N : ℕ) : ZMod q)
    obtain ⟨τ₁, e₂, x₁, z₁, d, x0, x1, ha, hmk⟩ := mk (((Rz.ptl (n (N + 1)) lam - 1) / n N : ℕ)
        : ZMod q) (((lam - 1) / n (N + 1) : ℕ) : ZMod q₂)
    rw [hj] at hD hmk ha
    -- the numbers of the access
    obtain ⟨z₂, hz₂⟩ := pow_ang (t_per (N := N + 1) C3) (a := lam + (n (N + 2) - 1)) (b :=
        lam - 1) (by
      have := F.pos (N + 2); have := hl.1
      rw [show lam + (n (N + 2) - 1) = lam - 1 + n (N + 2) by omega]; exact Nat.add_modEq_right)
    rw [ang, hll, hz₂] at ha
    obtain ⟨rfl, rfl, rfl⟩ := acc_uq L A hl (z := z₂ - z₁) d x0 x1 (by push_cast; linarith)
    -- the map
    generalize D (((Rz.ptl (n (N + 1)) lam - 1) / n N : ℕ) : ZMod q) = D₀ at hD hmk
    generalize σ' (((Rz.ptl (n (N + 1)) lam - 1) / n N : ℕ) : ZMod q) = σd at hD hmk
    obtain ⟨Xd, Ed, hXd, PXd, hd, Pd, h₀d, P₀d, ud, vd, ad, ιd, ed, Bd, ks, o, s, -, rfl⟩ := hD
    obtain ⟨r₁, r1, r2, r3⟩ := bush_same C2 Ba B
    obtain ⟨r₂, s1, s2, s3⟩ := bush_same (N := N + 1) C3 B' Bd
    obtain ⟨r₀, q1', q2', q3'⟩ := bush_same C2 B Ba
    have r2' : r₂ ⁻¹' O ∈ 𝓝 (0 : ℂ) := (s1.1.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_self one_pos))).preimage_mem_nhds (by rw [s2]; exact hO)
    obtain ⟨g, g1, g2, g3, ⟨p₀, p1', p2', p3'⟩, g4⟩ := exists_acc_map_ev F L A hq hq₂ hl Ba Bd hmk
        (R' := fun p => r₀ p ∈ T N (Rz.ptl (n (N + 1)) lam) '' S θ) (fun L' L1 L2 L3 => by
      refine en _ _ _ (fun z => r₀ (L' z)) dl ⟨xl0.le, xl1⟩ (acc_ld CC L A hl)
          (q1'.1.continuousOn.comp L1 fun z hz => mem_ball1.2 (L2 z hz).1) (fun z hz => ⟨q1'.lt
          (L2 z hz).1, by rw [q3' _ (L2 z hz).1, (L2 z hz).2]⟩) ?_
      have := (q1'.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self
          one_pos))).tendsto.comp L3
      rwa [q2'] at this) r2'
    have inv : r₁ (r₀ p₀) = p₀ := same_inv Ba (r1.comp q1') (by rw [q2', r2])
        (fun z hz => by rw [r3 _ (q1'.lt hz), q3' z hz]) p1'
    have sG : Self fun z => r₂ (g (r₁ z)) := s1.comp (g1.comp r1)
    have Md := Nf.maps F (N := N + 1) (K₉ := K') ⟨q₂, ‹_›, _, _, _, _, _, _, _, _, hq₂, Bd⟩
    refine ⟨fun z => r₂ (g (r₁ z)), fun _ => ⟨sG, fun z hz => by rw [s3 _ (g1.lt (r1.lt hz)),
        g2 _ (r1.lt hz), r3 z hz], ?_, ⟨r₀ p₀, p2', by beta_reduce; rw [inv]; exact (hO' _
        p3').2⟩, fun z γ γ' hγ hγ' => ?_⟩⟩
    · beta_reduce; rw [r2]
      have := s1.dd (u := 0) (v := g 0) (by simp) (g1.lt (by simp))
      rw [s2] at this; exact this.trans g3
    have dp := Rz.dd_fac CC L A hl
    obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀, Pth (ball 0 1) 0 (g (r₁ z)) γ₀ := ⟨_, seg_pth (by simp)
        (g1.2 (r1.2 (hγ.2.2.2 ▸ hγ.2.1 i1)))⟩
    have q1 : Pth (ball 0 1) 0 (r₁ z) (r₁ ∘ γ) := ⟨r1.1.continuousOn.comp hγ.1 hγ.2.1,
        r1.2.comp hγ.2.1, by simp [hγ.2.2.1, r2], by simp [hγ.2.2.2]⟩
    have q2 : Pth (ball 0 1) 0 (r₂ (g (r₁ z))) (r₂ ∘ γ₀) := ⟨s1.1.continuousOn.comp hγ₀.1 hγ₀.2.1,
        s1.2.comp hγ₀.2.1, by simp [hγ₀.2.2.1, s2], by simp [hγ₀.2.2.2]⟩
    have a1 := g4 _ _ _ q1 hγ₀
    have a2 := lnd_ball (P := (Orb c)ᶜ) M₂.1.continuousOn M₂.2 q2 hγ'
    have a3 := a2.congr (γ := _) (α := (fun z => σd (ud z)) ∘ γ₀) (fun s hs => s3 _ (mem_ball1.1
        (hγ₀.2.1 hs))) fun _ _ => rfl
    have p1 := pth_map Md.1.continuousOn Md.2 hγ₀
    have e1 : σd (ud 0) = Rz.al c n y (N + 1) lam := by
      rw [Bd.wd.base, Bd.cusp]
      exact cu_eq (N := N + 2) C2 (by rw [show N + 2 - 1 = N + 1 by omega, Rz.ptl_mod hl.1])
    rw [e1] at p1
    exact (a1.congr (fun s hs => r3 _ (mem_ball1.1 (hγ.2.1 hs))) fun _ _ => rfl).trans (Rz.p_r dp
        p1 a3)
  choose G hG using h3
  refine ⟨⟨X, σ, E, hX, PX, u, nf, T, fun N κ h => (hT' N κ h).1, fun N κ h => (hT' N κ h).2.1,
      fun N κ h => (hT' N κ h).2.2.1.trans (le_max_left _ _), G, fun N lam h => (hG N lam h).1,
      fun N lam h => (hG N lam h).2.1, fun N lam h => (hG N lam h).2.2.1.trans (le_max_right _ _),
      fun N lam h => (hG N lam h).2.2.2.2⟩, ⟨fun N κ h z hz => (hT' N κ h).2.2.2.1 z hz,
      fun N lam h => ?_⟩, lo⟩
  have hk := pm (N + 1) lam
  obtain ⟨⟨t1, t2⟩, t3, -⟩ := hT' N _ hk
  obtain ⟨a1, a2, -, ⟨_, ⟨z₀, hz₀, rfl⟩, a4⟩, -⟩ := hG N lam h
  have ub := ((nf (N + 1) _ hk).ub)
  rw [F.ptl_ptl h.1] at t3
  exact rg (N + 1) _ hk (fun z => u (N + 1) (Rz.ptl (n (N + 1)) lam) (G N lam (T N (Rz.ptl (n (N +
      1)) lam) z))) (ub.1.continuousOn.comp (a1.1.continuousOn.comp t1.continuousOn t2)
      fun z hz => a1.2 (t2 hz)) (fun z hz => ub.2 (a1.2 (t2 hz))) (fun z hz => by rw
      [a2 _ (mem_ball1.1 (t2 hz)), t3 z hz]) z₀ hz₀ a4
end

end MLC.Bus
