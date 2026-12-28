/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzA
public import LeanPool.MandelbrotLocalConnectivity.WzC
public import LeanPool.MandelbrotLocalConnectivity.WvO
public import LeanPool.MandelbrotLocalConnectivity.WvK
public import LeanPool.MandelbrotLocalConnectivity.WvN

/-!
# Waves: the assembly

`notes-review/WaveBd-blueprint.md`, F2 and the last step.

* `stg_ex`: the setting `Stg` exists for each wave. `bsh_base`: the bush of the wave lies in the
  base.
* `side_ex`: the sides of the obstacles, with all that `Case1`, `Case2` and `OverW` ask of them
  (`OverW` also needs the class of the petal in the image).
* `esc_le`, `over_wd`: the widths of the families, in `U m`.
* `case1_arcs`, `case2_arcs`: **each good leaf contains, before `γ''`, a curve of a family of
  width `≤ Cb b · (max (w + v) w' + 1)`.**
* `waveArcs_of`, `waveBd_of`: `WaveBd` from `GapEx`, `EndPos`, `Case1`, `Case2`, `OverW`.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory Function
open scoped ENNReal

namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Surf MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open MLC.HC MLC.StarRot
open MLC.Prim (fill)
open MLC.Wz (Bf)

/-! ## 1. Sums of widths -/

lemma pw_add {Γ Γ' : Set Cv} {a a' : ℝ} (h : pw Γ ≤ ENNReal.ofReal a) (h' : pw Γ' ≤ ENNReal.ofReal
    a') (h0 : 0 ≤ a) (h0' : 0 ≤ a') : pw (Γ ∪ Γ') ≤ ENNReal.ofReal (a + a') := by
  rw [ENNReal.ofReal_add h0 h0']; exact (pw_union_le _ _).trans (add_le_add h h')

lemma pw_fin {ι : Type*} [Fintype ι] {Γ : ι → Set Cv} {a : ℝ}
    (h : ∀ i, pw (Γ i) ≤ ENNReal.ofReal a) :
    pw (⋃ i, Γ i) ≤ ENNReal.ofReal (Fintype.card ι * a) :=
  by
  refine (w2 _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

/-- the width of the arcs over one side -/
noncomputable def Db (b : ℕ) : ℝ :=
  2 ^ (2 * b ^ 3 + 1) + 24 * (2 * b ^ 3 : ℕ) + 52 + 6 * ((4 * b + 4) * b : ℕ)
/-- the constant of `WaveArcs` -/
noncomputable def Cb (b : ℕ) : ℝ := 24 * Db b + 2 ^ ((4 * b + 4) * b) + 4 * 2 ^ (4 * b + 4)

lemma db_pos (b : ℕ) : 0 < Db b := by unfold Db; positivity
lemma cb_pos (b : ℕ) : 0 < Cb b := by have := db_pos b; unfold Cb; positivity

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-! ## 2. The setting -/

/-- **the setting exists** -/
theorem stg_ex (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is)
    (A : ∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) (h1 : 0 < δ)
    (h2 : δ < 1 / 8) (h3 : 6 / δ ≤ W)
    (Hw : Wave U C L fs is a W δ (s0 (n (l + 1) / n l)) Φ X) :
    ∃ y' K x i, Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i :=
  by
  obtain ⟨y', K, S⟩ := exists_nst (H.ch (l + 3) (by omega))
  obtain ⟨x, hx⟩ :=
    marks c l n t t' y y' K (nst_cut S (by omega) (by omega : l + 2 ≤ l + 3)) Z.one_le
  have hn := H.pos l
  refine
    ⟨y', K, x, (n (J - 1) * a.e.val + (n l - 1)) % n l, H, S, hx, Z, A, h1, h2, h3, Hw,
      Nat.mod_lt _ hn, ?_⟩
  rw [Nat.mod_add_mod,
    show n (J - 1) * a.e.val + (n l - 1) + 1 = n (J - 1) * a.e.val + n l by omega,
    Nat.add_mod_right]

variable (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
include H

/-- the bush of the wave lies in the base -/
lemma bsh_base : Bsh c (n (l - 1)) (n l) (i + 1) ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 :=
  by
  have Z := H.stage
  have h1 := Z.one_le
  have Cl := H.lvs.ch l h1
  obtain ⟨z, hz, -⟩ := H.wave.meet
  rw [Z.li] at hz
  obtain ⟨g, Pg, Eg, F⟩ := Z.proj.cover 0
  have h2 : pr 0 z ∈ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 :=
    F.img ▸ mem_image_of_mem _ hz.1
  have h3 : pr 0 z ∈ Bsh c (n (l - 1)) (n l) (i + 1) :=
    (mem_bsh' Cl).2
      ⟨_, by
        rw [← Nat.mod_mod_of_dvd _ (H.lvs.dvd (Nat.sub_le l 1)), ← H.i_eq,
          Nat.mod_mod_of_dvd _ (H.lvs.dvd (Nat.sub_le l 1))],
        hz.2⟩
  have h4 :=
    comp_yk H.lvs (m := l - 1) (k := 0) (M := 0) (by simp) (by have := Z.le; omega) h2
  rw [Nat.sub_add_cancel h1, iterate_zero, preimage_id, bsh_comp Cl h3] at h4
  exact h4

lemma q_pos : 0 < n (l + 1) / n l := Nat.div_pos (H.lvs.mono (Nat.lt_succ_self l)).le (H.lvs.pos l)
lemma q_mul : n (l + 1) / n l * n l = n (l + 1) := Nat.div_mul_cancel (H.lvs.dvd (Nat.le_succ l))
lemma q_le : n (l + 1) / n l ≤ b := Nat.div_le_of_le_mul (by rw [mul_comm]; exact H.lvs.le l)
lemma b_pos : 0 < b := (q_pos H).trans_le (q_le H)

/-- the numbers of turns -/
lemma s_le {s : ℕ} (hs : s = 1 ∨ s = s0 (n (l + 1) / n l)) :
    s ≤ 4 * b + 4 ∧ s * n l / n (l - 1) ≤ (4 * b + 4) * b :=
  by
  have h1 : s ≤ 4 * b + 4 := by
    rcases hs with rfl | rfl
    · omega
    · have := q_le H
      exact (Nat.mul_div_le _ _).trans (by omega)
  refine ⟨h1, Nat.div_le_of_le_mul ?_⟩
  have := H.lvs.le (l - 1)
  rw [Nat.sub_add_cancel H.stage.one_le] at this
  calc
    s * n l ≤ (4 * b + 4) * (b * n (l - 1)) := Nat.mul_le_mul h1 this
    _ = _ := by ring

/-- **the bound for the arcs over a side**, in terms of `b` -/
lemma num_le {s k : ℕ} (hs : s = 1 ∨ s = s0 (n (l + 1) / n l)) (hk : k ≤ l + 2) {w m : ℝ}
    (hw : 0 ≤ w) (hm : w ≤ m) :
    2 ^ (2 * (n k / n (l - 1)) + 1) * w + 24 * (2 * (n k / n (l - 1)) : ℕ) + 52 +
        6 * (s * n l / n (l - 1) : ℕ) ≤
      Db b * (m + 1) :=
  by
  have h1 := H.stage.one_le
  have a1 : n k / n (l - 1) ≤ b ^ 3 :=
    by
    refine Nat.div_le_of_le_mul ?_
    have := H.lvs.le_pow (l - 1) 3
    rw [show l - 1 + 3 = l + 2 by omega] at this
    rw [mul_comm]; exact (H.lvs.mono.monotone hk).trans this
  have b1 : (2 : ℝ) ^ (2 * (n k / n (l - 1)) + 1) ≤ 2 ^ (2 * b ^ 3 + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : ((2 * (n k / n (l - 1)) : ℕ) : ℝ) ≤ (2 * b ^ 3 : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 a1
  have b3 : ((s * n l / n (l - 1) : ℕ) : ℝ) ≤ ((4 * b + 4) * b : ℕ) := by
    exact_mod_cast (s_le H hs).2
  have b6 : (2 : ℝ) ^ (2 * (n k / n (l - 1)) + 1) * w ≤ 2 ^ (2 * b ^ 3 + 1) * (m + 1) :=
    mul_le_mul b1 (by linarith) hw (by positivity)
  have b7 : (0 : ℝ) ≤ 24 * (2 * b ^ 3 : ℕ) + 52 + 6 * ((4 * b + 4) * b : ℕ) := by positivity
  have b8 := mul_le_mul_of_nonneg_left (show 1 ≤ m + 1 by linarith) b7
  rw [Db,
    show ∀ u v w' z q : ℝ, (u + v + w' + z) * q = u * q + (v + w' + z) * q from
      fun u v w' z q => by ring]
  linarith

/-! ## 3. The sides of the obstacles -/

/-- **a side of the obstacle at the place `j`** on the side `ε` of the chain -/
theorem side_ex {k M i₀ s j : ℕ} {T : Set ℂ} (hT : IsT c n t t' y y' l (i + 1) k M i₀ T)
    (hj : j < s) (hcl : (i + (s - j - 1) * n l) % M = i₀ % M) (ε : Bool) :
    ∃ I : ℝ × ℝ,
      (if ε then
          2 ^ i * hh (t' l) (n l * (j + 1)) (t k) ≤ I.1 ∧
            I.2 ≤ 2 ^ i * hh (t' l) (n l * (j + 1)) (t' k)
        else
          2 ^ i * hh (t l) (n l * (j + 1)) (t k) ≤ I.1 ∧
            I.2 ≤ 2 ^ i * hh (t l) (n l * (j + 1)) (t' k)) ∧
        (∃ e < n k, e % M = i₀ % M ∧ ∃ d, Onto (s * n l) I (sd (n k) (t k) (t' k) e d)) ∧
          Side c ((f c)^[i] '' Ob c l n t t' K x k j) ((f c)^[s * n l] ⁻¹' T) I.1 I.2 :=
  by
  have h1 := H.stage.one_le
  have hM : M ∣ n k ∧ 0 < M :=
    by
    rcases hT.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨H.lvs.dvd (by omega), H.lvs.pos _⟩, ⟨H.lvs.dvd (by omega), H.lvs.pos _⟩]
  obtain ⟨I, a1, a2, a3⟩ :=
    obstSide (nst_cut H.nst (by omega) (by omega)) h1 H.chn k (by have := hT.1; omega) M i₀
      (Bsh c (n (l - 1)) (n l) (i + 1)) hM.2 hM.1
      (bsh_sub_fill (H.nst.lv l h1 (by omega)) _ _) i H.i_lt j s hj hcl _ rfl T hT.2.2 false
      ε
  have h2 : (0 : ℝ) < 2 ^ i := by positivity
  refine
    ⟨(2 ^ i * I.1, 2 ^ i * I.2), ?_,
      ⟨_, Nat.mod_lt _ (H.lvs.pos k), by rw [Nat.mod_mod_of_dvd _ hM.1, hcl], false, a2⟩,
      a3⟩
  cases ε <;> simpa [mul_le_mul_iff_right₀ h2] using a1

/-! ## 4. The widths of the families -/

section widths
variable {s : ℕ} {h₃ : ℝ} {P₃ : ℂ → ℂ} {D K' : Set ℂ} {r E : ℂ → ℂ}
  (hS : Snd c n l (i + 1) (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
include hS

/-- the curves that leave the second cover -/
theorem esc_le (hs : s = 1 ∨ s = s0 (n (l + 1) / n l)) {w v : ℝ} (hw : Wat c n (l - 1) w)
    (hv : Out c n J U Y pr v) (hwv : 0 ≤ w + v) :
    pw {κ | ∃ κ', Img r κ' κ ∧ Nontriv E h₃ κ'} ≤
      ENNReal.ofReal (2 ^ ((4 * b + 4) * b) * (w + v)) :=
  by
  have hle :=
    escW b c n t t' ρ y J l p U C L Y pr fs is H.lvs H.stage (i + 1) s h₃ P₃ D K' r E
      (bsh_base H) hS w v hw hv
  have hED : ∀ z ∈ Funnel.S h₃, E z ∈ D := fun z hz => (hS.e_img ▸ mem_image_of_mem E hz).1
  have hE : ∀ z ∈ Funnel.S h₃, deriv E z ≠ 0 := fun z hz h0 =>
    hS.ac.deriv_ne z hz
      (by
        have a1 := (hS.holo.differentiableAt (hS.d_open.mem_nhds (hED z hz))).hasDerivAt
        have a2 := (hS.e_holo.differentiableAt ((isOpen_S h₃).mem_nhds hz)).hasDerivAt
        have a3 : HasDerivAt P₃ (deriv r (E z) * deriv E z) z :=
          (a1.comp z a2).congr_of_eventuallyEq
            (by
              filter_upwards [(isOpen_S h₃).mem_nhds hz] with u hu using
                (hS.e_lift u hu).symm)
        rw [a3.deriv, h0, mul_zero])
  have h1 := nontriv_le' hS.ac.h_pos hS.e_holo hE hS.e_per
  have hc : {z ∈ D | deriv r z = 0}.Countable := by
    rw [show {z ∈ D | deriv r z = 0} = ∅ from
        eq_empty_of_forall_notMem fun z hz => hS.imm z hz.1 hz.2];
    exact countable_empty
  refine
    (w3 (Γ' := {κ' | Nontriv E h₃ κ'}) hS.d_open hS.holo hc ?_ ?_).trans
      (h1.trans (ENNReal.ofReal_le_ofReal (hle.trans ?_)))
  · rintro κ' ⟨g, ⟨-, g2, -⟩, -⟩ τ hτ
    rw [← (g2 τ hτ).2]; exact hED _ (g2 τ hτ).1
  · rintro κ ⟨κ', h2, h3⟩; exact ⟨κ', h3, κ, h2, Part.refl κ⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (s_le H hs).2) hwv

/-- the arcs over a side -/
theorem over_wd (hO : OverW b c n t t' ρ y J l p U C L Y pr fs is)
    (hs : s = 1 ∨ s = s0 (n (l + 1) / n l)) {k M i₀ : ℕ} {T : Set ℂ}
    (hT : IsT c n t t' y y' l (i + 1) k M i₀ T) {h₄ : ℝ} {Q₄ : ℂ → ℂ}
    (A : AC (Ts c n l p pr s D K' r T) (D \ Ts c n l p pr s D K' r T) Q₄ h₄) {I : ℝ × ℝ}
    (hI : ∃ e < n k, e % M = i₀ % M ∧ ∃ d, Onto (s * n l) I (sd (n k) (t k) (t' k) e d))
    {w m : ℝ} (hw : Wat c n (l - 1) w) (h0 : 0 ≤ w) (hm : w ≤ m) :
    pw {κ | Ar c p pr s r Q₄ h₄ I κ} ≤ ENNReal.ofReal (2 * (Db b * (m + 1))) :=
  by
  obtain ⟨e, he, hec, d, hd⟩ := hI
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact
    ar_le H.stage hS inter_subset_left A fun u v m1 m2 h1 h2 =>
      (hO H.lvs H.stage y' K H.nst (i + 1) s h₃ P₃ D K' r E (bsh_base H) hS k M i₀ T hT h₄
            Q₄ A I e d he hec hd u v m1 m2 h1 h2 w hw).trans
        (ENNReal.ofReal_le_ofReal (num_le H hs (by have := hT.1; omega) h0 hm))
end widths

/-! ## 5. The two cases -/

/-- the lift `γ''`, in the strip of `P e`, starts at a point of the base -/
lemma start_lim {β : ℝ → ℝ}
    (hβ : ∀ x ∈ Ioo (-1) (W + 1), Tendsto Φ (𝓝[Qd W] (x : ℂ)) (𝓝 (β x : ℂ))) {Pt : ℂ → ℂ}
    {g : Cv} {u v : ℝ} (huv : u < v) (hB : Bf a W Φ Pt g u v) :
    ∃ k : ℝ → ℂ,
      ContinuousOn k (Ioo u v) ∧
        MapsTo k (Ioo u v) (Funnel.S (h a.e)) ∧
          (∀ y ∈ Ioo u v, g.γ y = Pt (k y)) ∧
            Tendsto (fun y => (a.T (k y)).im) (𝓝[<] v) (𝓝 0) ∧
              ∃ ξ ∈ Ioo 0 W, Tendsto k (𝓝[>] u) (𝓝 (β ξ : ℂ)) :=
  by
  obtain ⟨k, k1, k2, k3, kf, ξ, hξ, k4⟩ := hB
  have R := H.wave.rect
  refine
    ⟨fun y => Φ (k y), R.hol.continuousOn.comp k1 k2, fun y hy => R.bij.mapsTo (k2 hy), k3,
      kf, ξ, ⟨by linarith [hξ.1], by linarith [hξ.2]⟩, ?_⟩
  exact
    (hβ ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩).comp
      (tendsto_nhdsWithin_iff.2
        ⟨k4, by filter_upwards [Ioo_mem_nhdsGT huv] with y hy using k2 hy⟩)

omit H in
/-- the point where `γ''` starts -/
lemma start_pt {g : Cv} (hg : g.len (fun _ => 1) ≠ ⊤) {u : ℝ} (h1 : g.a ≤ u)
    (h2 : u < g.b) : ∃ z, Tendsto g.γ (𝓝[>] u) (𝓝 z) :=
  by
  rcases h1.eq_or_lt with rfl | h1
  · exact (g.lands hg).1
  · exact
      ⟨_, ((g.cont.continuousAt (Ioo_mem_nhds h1 h2)).tendsto).mono_left nhdsWithin_le_nhds⟩

/-- **Case 1**: the base is near the mark 0. -/
theorem case1_arcs (hE : EndPos b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (h1 : Case1 b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) (hO : OverW b c n t
    t' ρ y J l p U C L Y pr fs is)
    {β : ℝ → ℝ} (hβ : ∀ x ∈ Ioo (-1) (W + 1), Tendsto Φ (𝓝[Qd W] (x : ℂ)) (𝓝 (β x : ℂ))) {a₀ : ℝ}
        (hβ' : ∀ x ∈ Ioo 0 W, β x ∈ Icc (a₀ - 6) (a₀ + 6))
    {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s0 (n (l + 1) / n l) * p) a Pt)
    (hG : Gap c n t t' x l i a (pr (s0 (n (l + 1) / n l) * p)) Pt (s0 (n (l + 1) / n l) + 1) a₀)
    {w w' v : ℝ} (hw : Wat c n (l - 1) w) (hw' : Wat c n (l + 1) w') (hv : Out c n J U Y pr v)
        (w0 : 0 < w) (w0' : 0 < w') (v0 : 0 < v) :
    ∃ Γ : Set Cv, pw Γ ≤ ENNReal.ofReal (Cb b * (max (w + v) w' + 1)) ∧
      ∀ x ∈ X, ∀ c₁, Leaf (fun w => P a.e (Φ w)) x c₁ → ∀ g u v₁, g.len (fun _ => 1)
          ≠ ⊤ → Good U C fs is (s0 (n (l + 1) / n l) * p) a Pt c₁ g u v₁ → Bf a W Φ Pt g u v₁ → ∃
          l' ∈ Γ, Part l' g ∧ l'.b ≤ u := by
  obtain ⟨sq1, sq2, -⟩ := s0_spec (q_pos H)
  have hq0 := q_pos H
  have hqn := q_mul H
  have hsle := (s_le H (Or.inr rfl)).1
  set q := n (l + 1) / n l with hq
  set s := s0 q with hs
  have hl := H.stage.one_le
  have hd1 : n (l - 1) ∣ n l := H.lvs.dvd (Nat.sub_le l 1)
  have hbb := bsh_base H
  obtain ⟨h₃, P₃, D, K', r, E, hS⟩ := sndEx b c n t t' ρ y J l p U C L Y pr fs is H.lvs H.stage (i
      + 1) s hbb
  -- the two trees
  obtain ⟨T₂, hT₂⟩ : ∃ T, T = Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1))
      (n (l - 1)) i (Bsh c (n (l - 1)) (n l) (i + 1)) := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃⟩ : ∃ T, T = Tre c (n (l + 2)) (t (l + 2)) (t' (l + 2)) (y (l + 2)) (y' (l + 2))
      (n (l + 1)) (i + (q - 1) * n l) (Bsh c (n (l - 1)) (n l) (i + 1)) := ⟨_, rfl⟩
  have I₂ : IsT c n t t' y y' l (i + 1) (l + 1) (n (l - 1)) i T₂ := ⟨.inl ⟨rfl, rfl⟩, rfl, hT₂⟩
  have I₃ : IsT c n t t' y y' l (i + 1) (l + 2) (n (l + 1)) (i + (q - 1) * n l) T₃ := ⟨.inr ⟨rfl,
      rfl⟩, by
    obtain ⟨e, he⟩ := hd1
    rw [he, show i + (q - 1) * (n (l - 1) * e) + 1 = i + 1 + n (l - 1) * ((q - 1) * e) by ring,
        Nat.add_mul_mod_self_left], hT₃⟩
  obtain ⟨-, -, -, -, h₄, Q₄, A₄⟩ := tsEx H.lvs H.stage H.nst hbb hS I₂
  obtain ⟨-, -, -, -, h₅, Q₅, A₅⟩ := tsEx H.lvs H.stage H.nst hbb hS I₃
  -- the sides
  have side₂ : ∀ j (ε : Bool), ∃ I : ℝ × ℝ, j < s → (if ε then 2 ^ i * hh (t' l) (n l * (j + 1))
      (t (l + 1)) ≤ I.1 ∧ I.2 ≤ 2 ^ i * hh (t' l) (n l * (j + 1)) (t' (l + 1)) else 2 ^ i * hh (t
      l) (n l * (j + 1)) (t (l + 1)) ≤ I.1 ∧ I.2 ≤ 2 ^ i * hh (t l) (n l * (j + 1)) (t' (l + 1))) ∧
      (∃ e < n (l + 1), e % n (l - 1) = i % n (l - 1) ∧ ∃ d, Onto (s * n l) I (sd (n (l + 1))
          (t (l + 1)) (t' (l + 1)) e d)) ∧ Side c ((f c)^[i] '' Ob c l n t t' K x (l + 1) j)
          ((f c)^[s * n l] ⁻¹' T₂) I.1 I.2 := fun j ε => by
    by_cases hj : j < s
    · obtain ⟨I, hI⟩ := side_ex H I₂ hj (by
        obtain ⟨e, he⟩ := hd1
        rw [he, show (s - j - 1) * (n (l - 1) * e) = n (l - 1) * ((s - j - 1) * e) by ring,
            Nat.add_mul_mod_self_left]) ε
      exact ⟨I, fun _ => hI⟩
    · exact ⟨0, fun h => absurd h hj⟩
  have side₃ : ∀ j (ε : Bool), ∃ I : ℝ × ℝ, j < s → q ∣ j → (if ε then 2 ^ i * hh (t' l)
      (n l * (j + 1)) (t (l + 2)) ≤ I.1 ∧ I.2 ≤ 2 ^ i * hh (t' l) (n l * (j + 1)) (t' (l + 2))
      else 2 ^ i * hh (t l) (n l * (j + 1)) (t (l + 2)) ≤ I.1 ∧ I.2 ≤ 2 ^ i * hh (t l)
      (n l * (j + 1)) (t' (l + 2))) ∧
      (∃ e < n (l + 2), e % n (l + 1) = (i + (q - 1) * n l) % n (l + 1) ∧ ∃ d, Onto (s * n l)
          I (sd (n (l + 2)) (t (l + 2)) (t' (l + 2)) e d)) ∧ Side c ((f c)^[i] '' Ob c l n t t' K
          x (l + 2) j) ((f c)^[s * n l] ⁻¹' T₃) I.1 I.2 := fun j ε => by
    by_cases hj : j < s ∧ q ∣ j
    · obtain ⟨I, hI⟩ := side_ex H I₃ hj.1 (by
        obtain ⟨g, hg⟩ := Nat.dvd_sub sq1 hj.2
        have g0 : 0 < g := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hg
          have := hj.1
          omega
        obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        rw [hg, show q * (g' + 1) - 1 = q * g' + (q - 1) by rw [mul_add, mul_one]; omega, ← hqn,
          show i + (q * g' + (q - 1)) * n l = i + (q - 1) * n l + q * n l * g' by ring,
              Nat.add_mul_mod_self_left]) ε
      exact ⟨I, fun _ _ => hI⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hj⟩
  choose X₂ hX₂ using side₂
  choose X₃ hX₃ using side₃
  -- the island
  have S2 := nst_cut H.nst (by omega) (by omega : l + 2 ≤ l + 3)
  obtain ⟨-, o2, -, o4, o5, -⟩ := obst S2 hl H.chn i H.i_lt (l + 2) (Or.inr rfl) q _ rfl
  set O := (f c)^[i] '' Ob c l n t t' K x (l + 2) q with hOdef
  have Cl2 := H.lvs.ch (l + 2) (by omega)
  have hOL : O ⊆ (f c)^[s * n l] ⁻¹' Lit c (n (l + 2)) := fun z hz => by
    have a1 : (f c)^[(q + 1) * n l] z ∈ Lit c (n (l + 2)) := _root_.MLC.Pt.bsh_lit Cl2 (i + 1)
        (petal_bsh H.lvs H.nst (l := l + 2) (by omega) (by omega) rfl (o5 ▸ mem_image_of_mem _ hz))
    have a2 := _root_.MLC.Pt.lit_inv Cl2 ((s - (q + 1)) * n l) a1
    rwa [← iterate_add_apply, ← add_mul, Nat.sub_add_cancel (by omega)] at a2
  have hpY : (f c)^[i] '' K l ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0 := (petal_bsh H.lvs H.nst hl
      (by omega) rfl).trans hbb
  have hkn : (f c)^[i + 1] '' Tun.Kn c (n l) = (f c)^[i] '' K l := (pet_of H.lvs H.nst hl (by
      omega)).succ i
  obtain ⟨z₀, hz₀⟩ := o2.nonempty
  have hz₀Y := yk_le (base_inv H.lvs J _) (s * p) (hpY (o4 hz₀))
  obtain ⟨h₆, Q₆, A₆, -⟩ := stage_cover H.lvs H.stage (m := l + 1) (k := s * p) (M := s * n l)
      (by rw [← H.stage.per]; ring) (by have := H.stage.le; omega) (hOL hz₀) hz₀Y
  have hcomp : ∀ z ∈ O, connectedComponentIn ((f c)^[s * n l] ⁻¹' Lit c (n (l + 2))) z =
      connectedComponentIn ((f c)^[s * n l] ⁻¹' Lit c (n (l + 2))) z₀ := fun z hz =>
    (connectedComponentIn_eq (o2.isPreconnected.subset_connectedComponentIn hz₀ hOL hz)).symm
  have w6 : 1 / h₆ ≤ 2 ^ (4 * b + 4) * (w' + v) :=
    (islW b c n t t' ρ y J l p U C L Y pr fs is H.lvs H.stage s (i + 1) z₀ hz₀Y (hkn ▸ o4 hz₀)
        (hkn ▸ hpY) (hOL hz₀) h₆ Q₆ A₆ w' v hw' hv).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hsle) (by linarith))
  -- the family
  set m := max (w + v) w' with hm
  have m1 : w + v ≤ m := le_max_left _ _
  have m2 : w' ≤ m := le_max_right _ _
  have m0 : 0 < m := by linarith
  have dp := db_pos b
  have hD0 : 0 ≤ 2 * (Db b * (m + 1)) := by positivity
  have g1 := esc_le H hS (Or.inr rfl) hw hv (by linarith)
  have g2 : pw (⋃ e : Fin 4 × Bool, {κ | Ar c p pr s r Q₄ h₄ (X₂ (![q - 1, q + 1, 2 * q - 1,
      2 * q + 1] e.1) e.2) κ}) ≤ ENNReal.ofReal (8 * (2 * (Db b * (m + 1)))) := by
    have := pw_fin (Γ := fun e : Fin 4 × Bool => {κ | Ar c p pr s r Q₄ h₄ (X₂ (![q - 1, q + 1,
        2 * q - 1, 2 * q + 1] e.1) e.2) κ}) (fun e =>
      over_wd H hS hO (Or.inr rfl) I₂ A₄ (hX₂ _ e.2 (by obtain ⟨e, -⟩ := e; fin_cases e <;> simp
          <;> omega)).2.1 hw w0.le (by linarith : w ≤ m))
    refine this.trans (le_of_eq ?_); norm_num [Fintype.card_prod]
  have g3 : pw (⋃ e : Fin 2 × Bool, {κ | Ar c p pr s r Q₅ h₅ (X₃ (![q, 2 * q] e.1) e.2) κ})
      ≤ ENNReal.ofReal (4 * (2 * (Db b * (m + 1)))) := by
    have := pw_fin (Γ := fun e : Fin 2 × Bool => {κ | Ar c p pr s r Q₅ h₅ (X₃ (![q, 2 * q] e.1)
        e.2) κ}) (fun e =>
      over_wd H hS hO (Or.inr rfl) I₃ A₅ (hX₃ _ e.2 (by obtain ⟨e, -⟩ := e; fin_cases e <;> simp
          <;> omega) (by obtain ⟨e, -⟩ := e; fin_cases e <;> simp)).2.1 hw w0.le (by linarith : w
          ≤ m))
    refine this.trans (le_of_eq ?_); norm_num [Fintype.card_prod]
  have g4 : pw {κ | Nontriv Q₆ h₆ κ} ≤ ENNReal.ofReal (2 ^ (4 * b + 4) * (w' + v)) :=
      (nontriv_le A₆).trans (ENNReal.ofReal_le_ofReal w6)
  have g5 : pw {κ | Nontriv Q₆ h₆ (rev κ)} ≤ ENNReal.ofReal (2 ^ (4 * b + 4) * (w' + v)) :=
      (pw_rev fun κ hκ => hκ).trans g4
  have p1 : (0 : ℝ) ≤ 2 ^ ((4 * b + 4) * b) * (w + v) := by positivity
  have p2 : (0 : ℝ) ≤ 2 ^ (4 * b + 4) * (w' + v) := by positivity
  refine ⟨_, (pw_add (pw_add g1 (pw_add g2 g3 (by linarith) (by linarith)) p1 (by linarith))
      (pw_add g4 g5 p2 p2) (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have e1 : (2 : ℝ) ^ ((4 * b + 4) * b) * (w + v) ≤ 2 ^ ((4 * b + 4) * b) * (m + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : (2 : ℝ) ^ (4 * b + 4) * (w' + v) ≤ 2 ^ (4 * b + 4) * (2 * (m + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [Cb]; linarith
  -- the leaves
  intro x' hx' c₁ hc g u v₁ hlen hgood hB
  have hub : u < g.b := hgood.lt.trans_le hgood.v_le
  obtain ⟨z, hz⟩ := start_pt hlen hgood.le_u hub
  obtain ⟨k, k1, k2, k3, -, ξ, hξ, k4⟩ := start_lim H hβ hgood.lt hB
  have hpos := hE H Pt HP a₀ hG g u v₁ k hgood.le_u hgood.lt hgood.v_le k1 k2 k3 (β ξ) (hβ' ξ hξ)
      k4 z hz
  obtain ⟨κ, κ1, κ2, κ3⟩ := h1 H s q hq hs h₃ P₃ D K' r E hS T₂ T₃ hT₂ hT₃ h₄ Q₄ h₅ Q₅ A₄ A₅ X₂ X₃
      (by
    rintro k XX T (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) j hj ε hdv
    · obtain ⟨a1, ⟨e, e1, -, e2⟩, a3⟩ := hX₂ j ε hj; exact ⟨a1, ⟨e, e1, e2⟩, a3⟩
    · obtain ⟨a1, ⟨e, e1, -, e2⟩, a3⟩ := hX₃ j ε hj (hdv rfl); exact ⟨a1, ⟨e, e1, e2⟩, a3⟩)
        Pt HP x' hx' c₁ hc g u v₁ hlen hgood ⟨z, hz, hpos⟩
  refine ⟨κ, ?_, κ1, κ2⟩
  rcases κ3 with h4 | ⟨j, hj, ε, h4⟩ | ⟨j, hj, ε, h4⟩ | ⟨z₁, hz₁, h4⟩
  · exact .inl (.inl h4)
  · refine .inl (.inr (.inl ?_))
    rcases hj with rfl | rfl | rfl | rfl
    exacts [mem_iUnion.2 ⟨(0, ε), h4⟩, mem_iUnion.2 ⟨(1, ε), h4⟩, mem_iUnion.2 ⟨(2, ε), h4⟩,
        mem_iUnion.2 ⟨(3, ε), h4⟩]
  · refine .inl (.inr (.inr ?_))
    rcases hj with rfl | rfl
    exacts [mem_iUnion.2 ⟨(0, ε), h4⟩, mem_iUnion.2 ⟨(1, ε), h4⟩]
  · right
    obtain ⟨κ', h5, h6⟩ := h4 h₆ Q₆ (by rw [hcomp z₁ hz₁]; exact A₆)
    rcases h6 with rfl | ⟨h6, h7, h8⟩
    · exact .inl h5
    · right
      obtain ⟨g₀, ⟨b1, b2, b3⟩, b4⟩ := h5
      rw [h7, h8] at b1 b2
      rw [h7] at b3
      rw [h8] at b4
      refine ⟨g₀, ⟨b1, fun τ hτ => ⟨(b2 τ hτ).1, (b2 τ hτ).2.trans ?_⟩, b3⟩, b4⟩
      have hτ : κ.a < τ ∧ τ < κ.b := hτ
      have h9 := h6 (κ.a + κ.b - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [sub_sub_cancel] at h9; exact h9

/-- **Case 2**: the base is far from the mark 0. -/
theorem case2_arcs (h2 : Case2 b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (hO : OverW b c n t t' ρ y J l p U C L Y pr fs is) {β : ℝ → ℝ}
    (hβ : ∀ x ∈ Ioo (-1) (W + 1), Tendsto Φ (𝓝[Qd W] (x : ℂ)) (𝓝 (β x : ℂ))) {a₀ : ℝ}
    (hβ' : (∀ x ∈ Ioo 0 W, a₀ + 5 ≤ β x) ∨ ∀ x ∈ Ioo 0 W, β x ≤ a₀ - 5)
    (hβ1 : ∀ x ∈ Ioo 0 W, ∀ x' ∈ Ioo 0 W, β x' ≤ β x + 1)
    (hG0 : Gap c n t t' x l i a (pr 0) (P a.e) 1 a₀) {Pt : ℂ → ℂ}
    (HP : Lifted U C L fs (1 * p) a Pt) (hG : Gap c n t t' x l i a (pr (1 * p)) Pt 2 a₀)
    {w w' v : ℝ} (hw : Wat c n (l - 1) w) (hv : Out c n J U Y pr v) (w0 : 0 < w)
    (v0 : 0 < v) :
    ∃ Γ : Set Cv,
      pw Γ ≤ ENNReal.ofReal (Cb b * (max (w + v) w' + 1)) ∧
        ∀ x ∈ X,
          ∀ c₁,
            Leaf (fun w => P a.e (Φ w)) x c₁ →
              ∀ g u v₁,
                g.len (fun _ => 1) ≠ ⊤ →
                  Good U C fs is (1 * p) a Pt c₁ g u v₁ →
                    Bf a W Φ Pt g u v₁ → ∃ l' ∈ Γ, Part l' g ∧ l'.b ≤ u :=
  by
  have hbb := bsh_base H
  obtain ⟨h₃, P₃, D, K', r, E, hS⟩ :=
    sndEx b c n t t' ρ y J l p U C L Y pr fs is H.lvs H.stage (i + 1) 1 hbb
  obtain ⟨T₂, hT₂⟩ :
    ∃ T,
      T =
        Tre c (n (l + 1)) (t (l + 1)) (t' (l + 1)) (y (l + 1)) (y' (l + 1)) (n (l - 1)) i
          (Bsh c (n (l - 1)) (n l) (i + 1)) :=
    ⟨_, rfl⟩
  have I₂ : IsT c n t t' y y' l (i + 1) (l + 1) (n (l - 1)) i T₂ :=
    ⟨.inl ⟨rfl, rfl⟩, rfl, hT₂⟩
  obtain ⟨-, -, -, -, h₄, Q₄, A₄⟩ := tsEx H.lvs H.stage H.nst hbb hS I₂
  obtain ⟨X₂, a1, a2, a3⟩ := side_ex H (s := 1) (j := 0) I₂ one_pos (by simp) false
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_one] at a1
  set m := max (w + v) w' with hm
  have m1 : w + v ≤ m := le_max_left _ _
  have m0 : 0 < m := by linarith
  have dp := db_pos b
  have hD0 : 0 ≤ 2 * (Db b * (m + 1)) := by positivity
  have g1 := esc_le H hS (Or.inl rfl) hw hv (by linarith)
  have g2 := over_wd H hS hO (Or.inl rfl) I₂ A₄ a2 hw w0.le (by linarith : w ≤ m)
  refine ⟨_, (pw_add g1 g2 (by positivity) hD0).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have e1 : (2 : ℝ) ^ ((4 * b + 4) * b) * (w + v) ≤ 2 ^ ((4 * b + 4) * b) * (m + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : (0 : ℝ) ≤ 2 ^ (4 * b + 4) * (m + 1) := by positivity
    rw [Cb]; linarith
  intro x' hx' c₁ hc g u v₁ hlen hgood hB
  obtain ⟨k, k1, k2, k3, kf, ξ, hξ, k4⟩ := start_lim H hβ hgood.lt hB
  have hxW := H.wave.sub hx'
  have hξ₀ : Tendsto (fun y : ℝ => Φ (x' + y * I)) (𝓝[>] 0) (𝓝 (β x' : ℂ)) :=
    by
    refine
      (hβ x' ⟨by linarith [hxW.1], by linarith [hxW.2]⟩).comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun y : ℝ => (x' : ℂ) + y * I := by fun_prop
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
      exact ⟨by simpa using ⟨by linarith [hxW.1], by linarith [hxW.2]⟩, by simpa using hy⟩
  obtain ⟨e, he, -, d, hd⟩ := a2
  obtain ⟨κ, κ1, κ2, κ3⟩ :=
    h2 H h₃ P₃ D K' r E hS T₂ hT₂ h₄ Q₄ A₄ X₂ a1.1 a1.2 ⟨e, he, d, hd⟩ a3 Pt HP a₀ hG0 hG x'
      hx' c₁ hc g u v₁ hlen hgood (β x') (β ξ) hξ₀ ⟨k, k1, k2, k3, kf, k4⟩
      (abs_le.2 ⟨by linarith [hβ1 ξ hξ x' hxW], by linarith [hβ1 x' hxW ξ hξ]⟩)
      (hβ'.imp (fun h => ⟨h _ hxW, h _ hξ⟩) fun h => ⟨h _ hxW, h _ hξ⟩)
  exact ⟨κ, κ3, κ1, κ2⟩
end

/-! ## 6. The assembly -/

/--
**F2 = W6**: each good leaf contains, before `γ''`, a curve of a family of width `≤ C₀ (max (w +
v) w' + 1)`.
-/
def WaveArcs : Prop :=
  ∀ b : ℕ,
    ∃ C₀ : ℝ,
      0 < C₀ ∧
        ∀ (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ),
          Lvs b c n t t' ρ y →
            ∀ (J l p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C L : ℕ → ZMod p → Set ℂ)
              (Y : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ),
              Stage c n J l p U C L Y pr fs is →
                ∀ (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ),
                  (∀ i, Height.AnnularCover (U 0) (⋃ j, C 0 j) (C 0 i) (h i) (P i)) →
                    ∀ (a : Arc P h) (W δ : ℝ) (Φ : ℂ → ℂ) (X : Set ℝ),
                      0 < δ →
                        δ < 1 / 8 →
                          6 / δ ≤ W →
                            Wave U C L fs is a W δ (s0 (n (l + 1) / n l)) Φ X →
                              ∀ w w' v,
                                Wat c n (l - 1) w →
                                  Wat c n (l + 1) w' →
                                    Out c n J U Y pr v →
                                      ∃ s,
                                        (s = 1 ∨ s = s0 (n (l + 1) / n l)) ∧
                                          ∀ Pt,
                                            Lifted U C L fs (s * p) a Pt →
                                              ∃ Γ : Set Cv,
                                                pw Γ ≤
                                                    ENNReal.ofReal
                                                      (C₀ * (max (w + v) w' + 1)) ∧
                                                  ∀ x ∈ X,
                                                    ∀ c₁,
                                                      Leaf (fun w => P a.e (Φ w)) x c₁ →
                                                        ∀ g u v₁,
                                                          g.len (fun _ => 1) ≠ ⊤ →
                                                            Good U C fs is (s * p) a Pt c₁ g
                                                                u v₁ →
                                                              Bf a W Φ Pt g u v₁ →
                                                                ∃ l' ∈ Γ,
                                                                  Part l' g ∧ l'.b ≤ u

/-- a level has a positive width -/
lemma wat_pos {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {w : ℝ} (h : Wat c n l w) : 0 < w := by
  obtain ⟨h, P, A, rfl⟩ := h; exact one_div_pos.2 A.pos

/-- **F2.** -/
theorem waveArcs_of
    (hO :
      ∀ b c n t t' ρ y J l p [NeZero p] U C L Y pr fs is,
        OverW b c n t t' ρ y J l p U C L Y pr fs is)
    (hG :
      ∀ b c n t t' ρ y y' K x J l p [NeZero p] U C L Y pr fs is h P a W δ Φ X i,
        GapEx b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (hE :
      ∀ b c n t t' ρ y y' K x J l p [NeZero p] U C L Y pr fs is h P a W δ Φ X i,
        EndPos b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (h1 :
      ∀ b c n t t' ρ y y' K x J l p [NeZero p] U C L Y pr fs is h P a W δ Φ X i,
        Case1 b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (h2 :
      ∀ b c n t t' ρ y y' K x J l p [NeZero p] U C L Y pr fs is h P a W δ Φ X i,
        Case2 b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) :
    WaveArcs := fun b => by
  refine ⟨Cb b, cb_pos b, ?_⟩
  intro c n t t' ρ y Hl J l p _ U C L Y pr fs is Z h P A a W δ Φ X d0 d1 hW Hw w w' v hw hw'
    hv
  obtain ⟨y', K, x, i, H⟩ := stg_ex Hl Z A d0 d1 hW Hw
  obtain ⟨β, -, hβ, hβ1⟩ := baseLe H
  obtain ⟨a₀, g0, g1⟩ := hG b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i H
  have w0 := wat_pos hw
  have w0' := wat_pos hw'
  have v0 : 0 < v := by obtain ⟨g, Q, E, F, rfl⟩ := hv; exact one_div_pos.2 F.ac.h_pos
  have hO := hO b c n t t' ρ y J l p U C L Y pr fs is
  by_cases hn : ∀ x ∈ Ioo 0 W, β x ∈ Icc (a₀ - 6) (a₀ + 6)
  · have hs := (s0_spec (q_pos H)).2.1
    exact
      ⟨_, .inr rfl, fun Pt HP =>
        case1_arcs H (by apply hE) (by apply h1) hO hβ hn HP (g1 _ (by omega) Pt HP) hw hw'
          hv w0 w0' v0⟩
  · push Not at hn
    obtain ⟨x₀, hx₀, hx₁⟩ := hn
    refine
      ⟨1, .inl rfl, fun Pt HP =>
        case2_arcs H (by apply h2) hO hβ ?_ hβ1 g0 HP (g1 1 le_rfl Pt HP) hw hv w0 v0⟩
    by_cases h5 : a₀ - 6 ≤ β x₀
    · left; intro x hx
      have h6 : a₀ + 6 < β x₀ := by by_contra! h6; exact hx₁ ⟨h5, h6⟩
      linarith [hβ1 x hx x₀ hx₀]
    · right; intro x hx
      linarith [hβ1 x₀ hx₀ x hx, not_le.1 h5]

/-- **The last step, with `A = 1 / (200 C₀)`.** -/
theorem waveBd_of (hA : WaveArcs) : WaveBd := fun b =>
  by
  obtain ⟨C₀, hC, H⟩ := hA b
  refine ⟨1 / (200 * C₀), by positivity, ?_⟩
  intro c n t t' ρ y Hl J l p _ U C L Y pr fs is Z h P A a W δ Φ X h1 h2 h3 Hw w w' v hw hw'
    hv
  obtain ⟨s, hs, H1⟩ :=
    H c n t t' ρ y Hl J l p U C L Y pr fs is Z h P A a W δ Φ X h1 h2 h3 Hw w w' v hw hw' hv
  obtain ⟨Pt, HP, HG⟩ := Hw.good s hs
  obtain ⟨Γ, hΓ, H2⟩ := H1 Pt HP
  obtain ⟨k1, k2, k3, k4⟩ :=
    Wz.lem1 c n J l p U C L Y pr fs is h P a W δ Φ X Z A h1 h2 h3 Hw s hs Pt HP HG
  have hW : 48 ≤ W := le_trans (by rw [le_div_iff₀ h1]; linarith) h3
  have key :=
    series (K := W) (δ := 2 * δ) (q := fun w => Pt (Φ w)) (by linarith) (by linarith)
      (by linarith) k2 k3 (Γ := Γ) k1
      (by
        rintro g ⟨g1, x, hx, c₁, hc, u, v₁, g2, g3⟩
        obtain ⟨l', l1, l2, l3⟩ := H2 x hx c₁ hc g u v₁ g1 g2 g3
        have hau : g.a < u :=
          by
          have : g.a ≤ l'.a := ((Ioo_subset_Ioo_iff l'.lt).1 l2.1).1
          exact (this.trans_lt l'.lt).trans_le l3
        obtain ⟨m1, m2⟩ := k4 x hx c₁ hc g u v₁ g2 g3
        exact ⟨u, ⟨hau, g2.lt.trans_le g2.v_le⟩, m1 hau, ⟨l', l1, l2, l3⟩, m2⟩)
  have hm : 0 < max (w + v) w' := lt_max_of_lt_right (wat_pos hw')
  have h5 : W / (100 * (2 * δ)) ≤ C₀ * (max (w + v) w' + 1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (key.trans hΓ)
  have h6 : W / (100 * (2 * δ)) = C₀ * (1 / (200 * C₀) / δ * W) := by field_simp; ring
  rw [h6] at h5
  have h7 := le_of_mul_le_mul_left h5 hC
  linarith

end MLC.Wv
