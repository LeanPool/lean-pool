/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualD
public import LeanPool.MandelbrotLocalConnectivity.AlignProj
public import LeanPool.MandelbrotLocalConnectivity.SurfacePairC

/-!
# The prolonged run at time `0` joins the pair of ideal intervals of its arc

For a kept leaf `ℓ` that does not escape, the only time-`0` run `(0, N ℓ - 1)` has a lift `g` to
the strip `S(h s)` of the source end that starts
on the lower line, and `M' ∘ g`, its lift to the strip of the target end, ends on the lower line
(`run_joins`). So it joins the pair of ideal
intervals listed for `(ℓ.1, true)`, and by `AlignProj.is_hom` it is homotopic to the middle leaf
of its rectangle.

The tails lie in the collars of the ends (`tail_mem`, from `Fine.prim`), where a lift that is low
at one point stays low (`collar_low`).
The start of the leaf part is low by `Trim.start_low`. For its end, `true_end` gives the lowness
at `b`, but the run ends at `d (N - 1) ≤ b`.
The final passage over `[d, b]` lies in the end disk, up to excursions that are trivial in its
annular cover (`SegData.pass_last`, `SegData.triv`).
So its lift to the annular cover at the end disk ends low (`pass_low`). The annular cover maps to
the strip of the end, and a short path
in the low part joins the two ends there (`end_low`).
-/

public section

open Set Filter Topology Complex Metric

noncomputable section
namespace MLC.AlignActual
open MLC.Surf
open Funnel (S isOpen_S)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {n : ℕ}
  {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ}
  {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η τ : ℝ}
variable (Z : SegData R hn E t₀ η τ) (T : Strips R U h P) (H : Fine R hn U h P t₀ η τ)

lemma S_convex' (r : ℝ) : Convex ℝ (S r) := by
  have : S r = Complex.im ⁻¹' Ioo 0 r := by ext z; simp [Funnel.S]
  rw [this]; exact (convex_Ioo 0 r).linear_preimage Complex.imLm

lemma comb_mem' {r : ℝ} {z w : ℂ} (hz : z ∈ S r) (hw : w ∈ S r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ((1 - s : ℝ) : ℂ) * z + (s : ℂ) * w ∈ S r :=
  by
  have := S_convex' r hz hw (a := 1 - s) (b := s) (by linarith [hs.2]) hs.1 (by ring)
  simpa [real_smul] using this

omit [NeZero p] in
/-- the strips as annular covers of `U \ 𝒦` in the sense of `MLC/SurfacePairA.lean` -/
lemma acov (T : Strips R U h P) (i : ZMod p) : ACov U (⋃ j, K j) (K i) (P i) (h i) :=
  by
  obtain ⟨hm, hc⟩ := (T.cov i).cover
  have hp := (T.cov i).pos
  have C := (T.cov i).collar
  refine
    ⟨hp, (T.cov i).holo.continuousOn, hm, hc, (T.cov i).period, fun O hO hK => ?_,
      ⟨h i / 2, by linarith, fun z hz w hw hz' hw' e =>
        C.inj z ⟨hz.1, hz'⟩ w ⟨hw.1, hw'⟩ e⟩,
      fun t ht => ?_⟩
  · obtain ⟨ε, hε, h1⟩ := C.low O hO hK
    exact
      ⟨min ε (h i / 2), lt_min hε (by linarith), fun z hz hzε =>
        h1 z ⟨hz.1, lt_of_lt_of_le hzε (min_le_right _ _)⟩
          (lt_of_lt_of_le hzε (min_le_left _ _))⟩
  · refine
      ⟨K i ∪ P i '' S (min t (h i / 4)),
        C.nhd _ (lt_min ht (by linarith)) (by linarith [min_le_right t (h i / 4)]),
        subset_union_left, fun u hu hu' => ?_⟩
    rcases hu with h1 | ⟨z, hz, rfl⟩
    · exact absurd (mem_iUnion.2 ⟨i, h1⟩) hu'.2
    · exact
        ⟨z, ⟨hz.1, hz.2.trans_le ((min_le_right _ _).trans (by linarith))⟩,
          hz.2.trans_le (min_le_left _ _), rfl⟩

/-- **In a collar, a lift that is low at one point is low everywhere.** -/
lemma collar_low {Kc : Set ℂ} {ρ : ℂ → ℂ} {H' r : ℝ} (C : Funnel.Collar Kc ρ H')
    (hr : r < H') {J : Set ℝ} (hJ : IsPreconnected J) {f : ℝ → ℂ} (hf : ContinuousOn f J)
    (hpos : ∀ u ∈ J, 0 < (f u).im) (hm : ∀ u ∈ J, ρ (f u) ∈ ρ '' S r) {u₀ : ℝ}
    (hu₀ : u₀ ∈ J) (h0 : (f u₀).im < r) : ∀ u ∈ J, (f u).im < r :=
  by
  have dich : ∀ u ∈ J, (f u).im < r ∨ (r + H') / 2 < (f u).im := fun u hu =>
    by
    by_cases h1 : (f u).im < H'
    · obtain ⟨w, hw, he⟩ := hm u hu
      obtain ⟨k, hk⟩ := C.inj w ⟨hw.1, hw.2.trans hr⟩ (f u) ⟨hpos u hu, h1⟩ he
      left; rw [hk]; simpa using hw.2
    · right; push Not at h1; linarith
  rcases low_or_high hJ hf (by linarith) dich with h1 | h1
  · exact h1
  · exact absurd (h1 u₀ hu₀) (by linarith)

omit [NeZero p] in
include H in
lemma consts : 0 < τ ∧ 2 * τ ≤ η ∧ 0 < η ∧ η < t₀ ∧ ∀ i, η < h i / 2 ∧ 2 * τ < h i / 2 :=
  by
  have h1 := H.pos; have h2 := H.le_η; have h3 := H.η_le; have h4 := H.thin.pos
  exact
    ⟨h1, h2, by linarith, by linarith, fun i =>
      ⟨by linarith [H.thin.lt i], by linarith [H.thin.lt i]⟩⟩

include T H in
/--
**The tails lie in the collars**: the annular cover at a primary disk maps the low strip into the
collar of its end.
-/
lemma tail_mem (j : ZMod p) {z : ℂ} (hz : z ∈ S (2 * τ)) :
    Z.Q (R.prim hn j) z ∈ P j '' S η :=
  by
  have h1 := Q_mem_Od H Z.toCovers (Y := R.prim hn j) hz
  rcases H.prim j _ h1.1 h1.2 with hK | h2
  · exfalso
    have h3 := (Q_free T Z.toCovers (R.prim hn j) (S2_sub H _ hz)).2
    exact
      h3
        (Tn_mono R (Nat.zero_le n)
          (show Z.Q (R.prim hn j) z ∈ Tn F K 0 from mem_iUnion.2 ⟨j, hK⟩))
  · exact h2

/-- the leaf part of `zt` is continuous -/
lemma zt_cont {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) : ContinuousOn (E.zt ℓ) (Ioo 0 1) :=
  (E.hol (ℓ.1, true)).continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun _ hy =>
    Bx_sub_Qd _ (leaf_mem hℓ hy)

lemma zt_P {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    P (D.hs ℓ.1) (E.zt ℓ y) = lp D.qh (ℓ, y) :=
  E.base ℓ.1 _ (leaf_mem hℓ hy)

/-- a leaf that does not escape ends in the primary disk of its target -/
lemma end_disk {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) :
    F^[n] (lp D.qh (ℓ, Z.b ℓ)) ∈ U ∧ Z.tgt ℓ (Z.N ℓ - 1) = some (R.prim hn (D.ht ℓ.1)) := by
  classical
  have hN := Z.N_pos ℓ hℓ
  have hb : F^[n] (lp D.qh (ℓ, Z.b ℓ)) ∈ U := by
    by_contra hb
    have := Z.tgt_esc ℓ hℓ (Z.N ℓ - 1) (by omega) hb
    rw [this] at hor; simp at hor
  obtain ⟨h1, -⟩ := Z.true_end ℓ hℓ hb
  exact ⟨hb, Z.pass_last ℓ hℓ _ (by omega) _ ⟨Z.d_le ℓ hℓ _ (by omega), le_rfl⟩ _ h1⟩

omit [NeZero p] in
include H in
/-- a point over the closed thin disk lies in a thin disk -/
lemma disk_of {z : ℂ} {j : ZMod p} (hz : F^[n] z ∈ Vc K P τ j) :
    ∃ Y : R.Disk, Y.val.1 = j ∧ InDisk R P τ Y z :=
  by
  have hW : F^[n] z ∈ R.W j :=
    ((H.thin.sub j)
        (Strips.Vc_sub_Vt (K := K) (P := P)
          (by linarith [(consts H).1, (consts H).2.1, (consts H).2.2.2.1]) j hz)).1
  exact ⟨R.disk j z hW, rfl, mem_connectedComponentIn (F := F^[n] ⁻¹' R.W j) hW, hz⟩

lemma heights {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) :
    0 < Z.a ℓ ∧ Z.b ℓ < 1 ∧ Z.a ℓ ≤ Z.d ℓ (Z.N ℓ - 1) ∧ Z.d ℓ (Z.N ℓ - 1) ≤ Z.b ℓ :=
  by
  have hN := Z.N_pos ℓ hℓ
  exact
    ⟨(Z.trim ℓ hℓ).a_pos, (Z.trim ℓ hℓ).b_lt,
      (Z.le_c ℓ hℓ _ (by omega)).trans (Z.c_lt_d ℓ hℓ _ (by omega)).le,
      Z.d_le ℓ hℓ _ (by omega)⟩

include H in
/-- **the final passage avoids the holes** -/
lemma leaf_avoid {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome)
    {y : ℝ} (hy : y ∈ Icc (Z.d ℓ (Z.N ℓ - 1)) (Z.b ℓ)) :
    F^[n] (lp D.qh (ℓ, y)) ∈ U \ ⋃ j, K j :=
  by
  have hN := Z.N_pos ℓ hℓ
  obtain ⟨hb, htg⟩ := end_disk Z hℓ hor
  obtain ⟨k1, k2, k3, -⟩ := heights Z hℓ
  have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨?_, fun hK => ?_⟩
  · rcases hy.2.lt_or_eq with h1 | h1
    · exact (Z.trim ℓ hℓ).dom y ⟨hy1.1, h1⟩
    · rw [h1]; exact hb
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hK
    obtain ⟨Y, -, hY⟩ := disk_of H (z := lp D.qh (ℓ, y)) (j := j) (Or.inl hj)
    have h2 := Z.pass_last ℓ hℓ _ (by omega) y hy Y hY
    rw [htg] at h2
    have h3 : lp D.qh (ℓ, y) ∈ (R.prim hn (D.ht ℓ.1)).val.2 := by
        rw [Option.some.inj h2]; exact hY.1
    have h4 := (hole_sub (Nat.zero_le n) (prim_Ct R hn 0 (D.ht ℓ.1)) ⟨h3, hK⟩).2
    exact (leaf_U (Z.L_sub hℓ) hy1).2 h4

include T H in
/-- **The final passage lifts to the low part of the annular cover at the end disk.** Its lift
from the point `zend` over `d (N - 1)` ends below `2 τ`
at `b`: between two returns to the thin disk the lift is trivial (`SegData.triv`), and at a return
a lift is either low or high (`Collar.inj`). -/
theorem pass_low {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Icc (Z.d ℓ (Z.N ℓ - 1)) (Z.b ℓ)) ∧
      (∀ y ∈ Icc (Z.d ℓ (Z.N ℓ - 1)) (Z.b ℓ), w y ∈ S (h (D.ht ℓ.1)) ∧ Z.Q (R.prim hn (D.ht ℓ.1))
        (w y) = lp D.qh (ℓ, y)) ∧
      w (Z.d ℓ (Z.N ℓ - 1)) = zend Z ℓ (Z.N ℓ - 1) ∧ (w (Z.b ℓ)).im < 2 * τ := by
  have hN := Z.N_pos ℓ hℓ
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts H
  obtain ⟨hb, htg⟩ := end_disk Z hℓ hor
  obtain ⟨k1, k2, k3, k4⟩ := heights Z hℓ
  set d := Z.d ℓ (Z.N ℓ - 1)
  set b := Z.b ℓ
  set Y := R.prim hn (D.ht ℓ.1)
  obtain ⟨-, hz2, hz3, hz4⟩ := Z.zend_spec T H hℓ (j := Z.N ℓ - 1) (by omega) htg
  -- the lift
  let cl : ℝ → ℝ := fun y => max d (min b y)
  have cl_mem : ∀ y, cl y ∈ Icc d b := fun y => ⟨le_max_left _ _, max_le k4 (min_le_left _ _)⟩
  have cl_eq : ∀ y ∈ Icc d b, cl y = y := fun y hy => by simp only [cl]; rw [min_eq_right hy.2,
    max_eq_right hy.1]
  have hlc : ContinuousOn (fun y => lp D.qh (ℓ, y)) (Icc d b) := (Z.leaf_cont hℓ).mono
    (Icc_subset_Icc k3 le_rfl)
  have hγc : ContinuousOn (fun y => lp D.qh (ℓ, cl y)) univ :=
    (hlc.comp_continuous (f := cl) (by fun_prop) cl_mem).continuousOn
  obtain ⟨w, hw, hw0⟩ := lift_Q T Z.toCovers (γ := fun y => lp D.qh (ℓ, cl y)) convex_univ
    isOpen_univ hγc (fun y _ => leaf_avoid Z H hℓ hor (cl_mem y))
    (Y := Y) (mem_univ d) (S2_sub H _ hz2) (by rw [hz4]; simp only [cl_eq d ⟨le_rfl, k4⟩]; rfl)
  have wc : Continuous w := continuousOn_univ.1 hw.cont
  have wm : ∀ y, w y ∈ S (h (D.ht ℓ.1)) := fun y => hw.mem y trivial
  have wQ : ∀ y ∈ Icc d b, Z.Q Y (w y) = lp D.qh (ℓ, y) := fun y hy => by rw [hw.eq y trivial]; simp
    only [cl_eq y hy]
  have wP : ∀ y ∈ Icc d b, P (D.ht ℓ.1) (w y) = F^[n] (lp D.qh (ℓ, y)) :=
    fun y hy => by rw [← wQ y hy]; exact (Z.g_Q Y _ (wm y)).symm
  refine ⟨w, wc.continuousOn, fun y hy => ⟨wm y, wQ y hy⟩, hw0, ?_⟩
  -- at the returns to the thin disk, the lift is low or high
  have dich : ∀ y ∈ Icc d b, InDisk R P τ Y (lp D.qh (ℓ, y)) → (w y).im < 2 * τ ∨ h (D.ht ℓ.1)
    / 2 ≤ (w y).im := fun y hy hI => by
    by_contra hc
    push Not at hc
    have e2 : F^[n] (lp D.qh (ℓ, y)) ∈ Vt K P (2 * τ) (D.ht ℓ.1) := Strips.Vc_sub_Vt (by linarith)
      _ hI.2
    rcases e2 with hK | ⟨z, hz, hzP⟩
    · exact (leaf_avoid Z H hℓ hor hy).2 (mem_iUnion.2 ⟨_, hK⟩)
    · obtain ⟨k, hk⟩ := (T.cov (D.ht ℓ.1)).collar.inj z ⟨hz.1, hz.2.trans (c5 _).2⟩ (w y) ⟨(wm y).1,
      hc.2⟩ (hzP.trans (wP y hy).symm)
      have : (w y).im = z.im := by rw [hk]; simp
      linarith [hz.2, hc.1]
  -- the returns
  let A : Set ℝ := Icc d b ∩ (fun y => F^[n] (lp D.qh (ℓ, y))) ⁻¹' Vc K P τ (D.ht ℓ.1)
  have hAc : IsClosed A := ((R.dbl.cont.iterate n).comp_continuousOn
    hlc).preimage_isClosed_of_isClosed isClosed_Icc
    (T.compact_Vc H.thin c1 (by linarith) _).isClosed
  have hAI : ∀ y ∈ A, InDisk R P τ Y (lp D.qh (ℓ, y)) := fun y hy => by
    obtain ⟨Y', hY', hI⟩ := disk_of H hy.2
    have h2 := Z.pass_last ℓ hℓ _ (by omega) y hy.1 Y' hI
    rw [htg] at h2
    rw [Option.some.inj h2]; exact hI
  have hIA : ∀ y ∈ Icc d b, ∀ Y', InDisk R P τ Y' (lp D.qh (ℓ, y)) → y ∈ A := fun y hy Y' hI => by
    have h2 := Z.pass_last ℓ hℓ _ (by omega) y hy Y' hI
    rw [htg] at h2
    rw [← Option.some.inj h2] at hI
    exact ⟨hy, hI.2⟩
  have hdA : d ∈ A := hIA d ⟨le_rfl, k4⟩ _ (Z.tgt_mem ℓ hℓ _ (by omega) _ htg)
  have hbA : b ∈ A := hIA b ⟨k4, le_rfl⟩ _ (Z.true_end ℓ hℓ hb).1
  have hwd : (w d).im = τ := by rw [hw0, hz3]
  rcases dich b ⟨k4, le_rfl⟩ (hAI b hbA) with h1 | h1
  · exact h1
  exfalso
  let Ah : Set ℝ := A ∩ {y | h (D.ht ℓ.1) / 2 ≤ (w y).im}
  let Al : Set ℝ := A ∩ {y | (w y).im ≤ 2 * τ}
  have hAhc : IsClosed Ah := hAc.inter (isClosed_le continuous_const (continuous_im.comp wc))
  have hAlc : IsClosed Al := hAc.inter (isClosed_le (continuous_im.comp wc) continuous_const)
  have hbdd : BddBelow Ah := ⟨d, fun y hy => hy.1.1.1⟩
  have hne : Ah.Nonempty := ⟨b, hbA, h1⟩
  set v := sInf Ah
  have hv : v ∈ Ah := hAhc.csInf_mem hne hbdd
  have hdv : d < v := by
    rcases hv.1.1.1.lt_or_eq with h2 | h2
    · exact h2
    · exfalso; have := hv.2; rw [← h2] at this; simp only [mem_ofPred_eq] at this; linarith [(c5
      (D.ht ℓ.1)).2]
  let Sl : Set ℝ := Al ∩ Icc d v
  have hSc : IsClosed Sl := hAlc.inter isClosed_Icc
  have hSb : BddAbove Sl := ⟨v, fun y hy => hy.2.2⟩
  have hSn : Sl.Nonempty := ⟨d, ⟨hdA, by simp only [mem_ofPred_eq]; linarith⟩, le_rfl, hdv.le⟩
  set u := sSup Sl
  have hu : u ∈ Sl := hSc.csSup_mem hSn hSb
  have huv : u < v := by
    rcases hu.2.2.lt_or_eq with h2 | h2
    · exact h2
    · exfalso
      have e1 := hu.1.2; have e2 := hv.2
      rw [h2] at e1; simp only [mem_ofPred_eq] at e1 e2; linarith [(c5 (D.ht ℓ.1)).2]
  have hub : v ≤ b := hv.1.1.2
  have gap : ∀ y ∈ Ioo u v, ∀ Y', ¬ InDisk R P τ Y' (lp D.qh (ℓ, y)) := fun y hy Y' hI => by
    have hyI : y ∈ Icc d b := ⟨hu.2.1.trans hy.1.le, hy.2.le.trans hub⟩
    have hyA := hIA y hyI Y' hI
    rcases dich y hyI (hAI y hyA) with h2 | h2
    · exact absurd (le_csSup hSb ⟨⟨hyA, by simp only [mem_ofPred_eq]; linarith⟩, hyI.1,
      hy.2.le⟩) (not_le.2 hy.1)
    · exact absurd (csInf_le hbdd ⟨hyA, h2⟩) (not_le.2 hy.2)
  obtain ⟨ψ, hψ, hψu, hψv⟩ := Z.triv ℓ hℓ (Z.N ℓ - 1) (by omega) u v Y hu.2.1 huv
    (by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact hub)
    (hAI u hu.1.1) (hAI v hv.1) gap
  have hwu : (w u).im ≤ 2 * τ := hu.1.2
  obtain ⟨m, hm⟩ := Z.k_min Y (w u) ⟨(wm u).1, by linarith⟩ (ψ u) ⟨by rw [hψu]; exact c1,
    by rw [hψu]; linarith⟩
    (by rw [wQ u ⟨hu.2.1, huv.le.trans hub⟩, hψ.eq u ⟨le_rfl, huv.le⟩])
  let ψ' : ℝ → ℂ := fun y => ψ y - ((Z.k Y * m : ℤ) : ℂ)
  have hψ'm : ∀ y ∈ Icc u v, ψ' y ∈ S (h (D.ht ℓ.1)) := fun y hy => by
    have h' : ψ y ∈ S (h (D.ht ℓ.1)) := hψ.mem y hy
    exact ⟨by simpa [ψ'] using h'.1, by simpa [ψ'] using h'.2⟩
  have hψ'P : ∀ y ∈ Icc u v, P (D.ht ℓ.1) (ψ' y) = F^[n] (lp D.qh (ℓ, y)) := fun y hy => by
    refine (Z.g_Q Y _ (hψ'm y hy)).symm.trans ?_
    rw [← Q_add Z.toCovers Y (hψ'm y hy) m]
    simp only [ψ', sub_add_cancel]; rw [hψ.eq y hy]
  have huvI : Icc u v ⊆ Icc d b := Icc_subset_Icc hu.2.1 hub
  have e := (acov T (D.ht ℓ.1)).uniq (f := w) (g := ψ') isPreconnected_Icc (wc.continuousOn)
    (hψ.cont.sub continuousOn_const) (fun y _ => wm y) hψ'm
    (fun y hy => by rw [wP y (huvI hy), hψ'P y hy]) (x₀ := u) ⟨le_rfl, huv.le⟩
      (by simp only [ψ']; rw [hm]; push_cast; ring) v ⟨huv.le, le_rfl⟩
  have e2 : (w v).im = τ := by rw [e]; simp [ψ', hψv]
  have := hv.2; simp only [mem_ofPred_eq] at this; linarith [(c5 (D.ht ℓ.1)).2]

include T H in
/-- **The leaf part of the run ends low in the strip of the target end** ([Jas26a, Section 3.2]):
the lift `M' ∘ zt` is low at `d (N - 1)`. -/
theorem end_low {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) :
    (E.M' (ℓ.1, true) (E.zt ℓ (Z.d ℓ (Z.N ℓ - 1)))).im < η := by
  have hN := Z.N_pos ℓ hℓ
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts H
  obtain ⟨hb, htg⟩ := end_disk Z hℓ hor
  obtain ⟨k1, k2, k3, k4⟩ := heights Z hℓ
  obtain ⟨w, hwc, hwm, hw0, hwb⟩ := pass_low Z T H hℓ hor
  obtain ⟨-, hz2, hz3, hz4⟩ := Z.zend_spec T H hℓ (j := Z.N ℓ - 1) (by omega) htg
  have hℓ' := Z.L_sub hℓ
  set d := Z.d ℓ (Z.N ℓ - 1)
  set b := Z.b ℓ
  set Y := R.prim hn (D.ht ℓ.1)
  have hsub : Icc d b ⊆ Ioo (0 : ℝ) 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hM : ∀ y ∈ Ioo (0 : ℝ) 1, E.M' (ℓ.1, true) (E.zt ℓ y) ∈ S (h (D.ht ℓ.1)) :=
      fun y hy => E.M'_mem (ℓ.1, true) (zt_mem E hℓ' hy)
  have hMP : ∀ y ∈ Ioo (0 : ℝ) 1, P (D.ht ℓ.1) (E.M' (ℓ.1, true) (E.zt ℓ y)) = lp D.qh (ℓ, y) :=
      fun y hy => by
    rw [show D.ht ℓ.1 = D.tgt (ℓ.1, true) from rfl, E.P_M' (ℓ.1, true) (zt_mem E hℓ' hy)]; exact
        zt_P (E := E) hℓ' hy
  -- the annular cover at the end disk maps to the strip of the end
  obtain ⟨Θ, hΘc, hΘm, hΘP, hΘ0⟩ := T.lift_P (D.ht ℓ.1) (S_convex' _) (isOpen_S _) (Z.cont Y)
      (fun z hz => by
      have h1 := Q_free T Z.toCovers Y hz
      exact ⟨T.sub h1.1, fun hK => h1.2 (Tn_mono R (Nat.zero_le n) hK)⟩) (c := zend Z ℓ (Z.N ℓ -
          1)) (S2_sub H _ hz2)
    (hM d (hsub ⟨le_rfl, k4⟩)) (by rw [hMP d (hsub ⟨le_rfl, k4⟩), hz4])
  have e := (acov T (D.ht ℓ.1)).uniq (f := fun y => Θ (w y)) (g := fun y => E.M' (ℓ.1, true)
      (E.zt ℓ y)) isPreconnected_Icc
    (hΘc.comp hwc fun y hy => (hwm y hy).1) ((E.cont_M' (ℓ.1, true)).comp ((zt_cont hℓ').mono
        hsub) fun y hy => zt_mem E hℓ' (hsub hy))
    (fun y hy => hΘm _ (hwm y hy).1) (fun y hy => hM y (hsub hy)) (fun y hy => by
      show P (D.ht ℓ.1) (Θ (w y)) = _
      rw [hΘP _ (hwm y hy).1, (hwm y hy).2, hMP y (hsub hy)]) (x₀ := d) ⟨le_rfl, k4⟩
          (by show Θ (w d) = _; rw [hw0, hΘ0]) b ⟨k4, le_rfl⟩
  have htrue := (Z.true_end ℓ hℓ hb).2
  -- a path in the low part of the annular cover joins the two ends
  have hwb' : w b ∈ S (2 * τ) := ⟨(hwm b ⟨k4, le_rfl⟩).1.1, hwb⟩
  let σ : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * zend Z ℓ (Z.N ℓ - 1) + (s : ℂ) * w b
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ S (2 * τ) := fun s hs => comb_mem' hz2 hwb' hs
  have hσc : Continuous σ := by fun_prop
  have L := collar_low (T.cov (D.ht ℓ.1)).collar (c5 _).1 isPreconnected_Icc (f := fun s => Θ (σ s))
    (hΘc.comp hσc.continuousOn fun s hs => S2_sub H _ (hσ s hs)) (fun s hs => (hΘm _ (S2_sub H
        _ (hσ s hs))).1)
    (fun s hs => by rw [hΘP _ (S2_sub H _ (hσ s hs))]; exact tail_mem Z T H _ (hσ s hs)) (u₀ :=
        1) ⟨zero_le_one, le_rfl⟩
    (by
      simp only [σ, sub_self, ofReal_zero, zero_mul, ofReal_one, one_mul, zero_add]
      rw [e]
      exact htrue) 0 ⟨le_rfl, zero_le_one⟩
  simp only [σ, sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at L
  rw [← hΘ0]; exact L

lemma tend_lowS {φ : ℝ → ℂ} (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (φ u).im) (L : LowS φ) :
    Tendsto (fun t => (φ t).im) (𝓝[>] 0) (𝓝 0) :=
  by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := L ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos t ht')]
  exact h1 t ht' (ht.2.trans_le (min_le_left _ _))

lemma tend_lowE {φ : ℝ → ℂ} (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (φ u).im)
    (L : LowS fun u => φ (1 - u)) : Tendsto (fun t => (φ t).im) (𝓝[<] 1) (𝓝 0) :=
  by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := L ε hε
  filter_upwards [Ioo_mem_nhdsLT
      (show 1 - min δ 1 < 1 by linarith [lt_min hδ one_pos])] with
    t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1, min_le_right δ 1], ht.2⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hpos t ht')]
  have :=
    h1 (1 - t) ⟨by linarith [ht.2], by linarith [ht'.1]⟩
      (by linarith [ht.1, min_le_left δ 1])
  simpa using this

include T H in
/--
**The prolonged time-`0` run joins the pair of ideal intervals of its arc** `(ℓ.1, true)`: given
by an arc `b'` from the source end whose
change of strips is `M'` ([Jas26a, Section 3.2]). -/
theorem run_joins (hDC : Pseudo.DiskChart) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
    (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {b' : CanonProof.Arc P h} (hbe : b'.e = D.hs ℓ.1)
    (hT : ∀ z ∈ S (h (D.hs ℓ.1)), E.M' (ℓ.1, true) z = b'.T z) :
    b'.Joins (run Z ℓ 0 (Z.N ℓ - 1)) :=
  by
  have hN := Z.N_pos ℓ hℓ
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts H
  obtain ⟨hb, htg⟩ := end_disk Z hℓ hor
  obtain ⟨k1, k2, k3, k4⟩ := heights Z hℓ
  have hℓ' := Z.L_sub hℓ
  have hr0 : ((0 : ℕ), Z.N ℓ - 1) ∈ runs Z (Ct R 0) ℓ := by
    rw [runs_zero Z hℓ]
    exact List.mem_singleton_self _
  obtain ⟨hp, hV⟩ := Z.run_path T H hDC hℓ hor (Nat.zero_le n) hr0
  set γ := run Z ℓ 0 (Z.N ℓ - 1)
  have hp' : AlignM.OPath (⋃ j, K j) γ := hp
  have hU : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ U \ ⋃ j, K j := fun u hu =>
    ⟨T.sub (hV u hu), hp'.avoid u hu⟩
  have hc0 := Z.c_zero ℓ hℓ
  set a := Z.a ℓ
  set d := Z.d ℓ (Z.N ℓ - 1)
  let yy : ℝ → ℝ := fun u => Z.c ℓ 0 + (3 * u - 1) * (d - Z.c ℓ 0)
  have hyy : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), yy u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    by
    simp only [yy]; rw [hc0]
    have e1 : 0 ≤ (3 * u - 1) * (d - a) := mul_nonneg (by linarith [hu.1]) (by linarith)
    have e2 : (3 * u - 1) * (d - a) ≤ d - a :=
      mul_le_of_le_one_left (by linarith) (by linarith [hu.2])
    constructor <;> linarith
  have hmid : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), γ u = lp D.qh (ℓ, yy u) := fun u hu =>
    Z.run_mid hu hℓ hN
  let mid : ℝ → ℂ := fun u => E.zt ℓ (yy u)
  have hI : Icc (1 / 3 : ℝ) (2 / 3) ⊆ Ioo 0 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h12 : (1 / 2 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
    ⟨by norm_num, by norm_num⟩
      -- the lift through the middle leaf
  obtain ⟨g, hgc, hgm, hgP, hg0⟩ :=
    T.lift_P (D.hs ℓ.1) (convex_Ioo 0 1) isOpen_Ioo hp'.cont hU (c := 1 / 2) (hI h12)
      (zt_mem E hℓ' (hyy _ h12)) (by rw [zt_P (E := E) hℓ' (hyy _ h12), hmid _ h12])
  have hmidc : ContinuousOn mid (Icc (1 / 3 : ℝ) (2 / 3)) :=
    (zt_cont hℓ').comp (Continuous.continuousOn (by fun_prop)) hyy
  have hgm' :=
    (acov T (D.hs ℓ.1)).uniq (f := g) (g := mid) isPreconnected_Icc (hgc.mono hI) hmidc
      (fun u hu => hgm u (hI hu)) (fun u hu => zt_mem E hℓ' (hyy u hu))
      (fun u hu => by rw [hgP u (hI hu), zt_P (E := E) hℓ' (hyy u hu), hmid u hu]) h12 hg0
  have Lg : Lf (P (D.hs ℓ.1)) (h (D.hs ℓ.1)) γ g := ⟨hgc, hgm, hgP⟩
  have hη : ∀ i, η < h i := fun i => by
    linarith [(c5 i).1, (T.cov i).pos]
      -- the start
  have hsrc := Z.src_zero hℓ
  have hsI : Ioc (0 : ℝ) (1 / 3) ⊆ Ioo 0 1 := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have h13 : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨le_rfl, by norm_num⟩
  have h23 : (2 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := ⟨by norm_num, le_rfl⟩
  have Ls :=
    collar_low (T.cov (D.hs ℓ.1)).collar (c5 _).1 isPreconnected_Ioc (f := g) (hgc.mono hsI)
      (fun u hu => (hgm u (hsI hu)).1)
      (fun u hu => by
        rw [hgP u (hsI hu), show γ u = _ from Z.run_vr u hu, hsrc]
        exact tail_mem Z T H _ (vr_mem H hu))
      (u₀ := 1 / 3) ⟨by norm_num, le_rfl⟩
      (by
        rw [hgm' _ h13]
        simp only [mid, yy]
        norm_num
        rw [hc0]
        exact (Z.trim ℓ hℓ).start_low)
  have LS : LowS g :=
    (acov T (D.hs ℓ.1)).lowS_of hp' Lg (hη _) fun δ hδ =>
      ⟨min (δ / 2) (1 / 3),
        ⟨lt_min (by linarith) (by norm_num), by linarith [min_le_right (δ / 2) (1 / 3)]⟩, by
        linarith [min_le_left (δ / 2) (1 / 3)],
        Ls _ ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩⟩
        -- the end
  let ψf : ℝ → ℂ := fun u => E.M' (ℓ.1, true) (g (1 - u))
  have hfl : ∀ u ∈ Ioo (0 : ℝ) 1, 1 - u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have Lf' : Lf (P (D.ht ℓ.1)) (h (D.ht ℓ.1)) (AlignM.flip γ) ψf :=
    ⟨(E.cont_M' (ℓ.1, true)).comp (hgc.comp (Continuous.continuousOn (by fun_prop)) hfl)
        fun u hu => hgm _ (hfl u hu),
      fun u hu => E.M'_mem (ℓ.1, true) (hgm _ (hfl u hu)), fun u hu =>
      by
      change P (D.tgt (ℓ.1, true)) _ = _
      rw [E.P_M' (ℓ.1, true) (hgm _ (hfl u hu))]; exact hgP _ (hfl u hu)⟩
  have Le :=
    collar_low (T.cov (D.ht ℓ.1)).collar (c5 _).1 isPreconnected_Ioc (f := ψf)
      (Lf'.cont.mono hsI) (fun u hu => (Lf'.mem u (hsI hu)).1)
      (fun u hu => by
        rw [Lf'.eq u (hsI hu),
          show AlignM.flip γ u = _ from Z.run_vr_flip T H hℓ hN (by omega) htg u hu];
        exact tail_mem Z T H _ (vr_mem H hu))
      (u₀ := 1 / 3) ⟨by norm_num, le_rfl⟩
      (by
        change (E.M' (ℓ.1, true) (g (1 - 1 / 3))).im < η
        rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hgm' _ h23]; simp only [mid, yy];
        norm_num; exact end_low Z T H hℓ hor)
  have LE : LowS ψf :=
    (acov T (D.ht ℓ.1)).lowS_of hp'.flip Lf' (hη _) fun δ hδ =>
      ⟨min (δ / 2) (1 / 3),
        ⟨lt_min (by linarith) (by norm_num), by linarith [min_le_right (δ / 2) (1 / 3)]⟩, by
        linarith [min_le_left (δ / 2) (1 / 3)],
        Le _ ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩⟩
  unfold CanonProof.Arc.Joins
  rw [hbe]
  refine
    ⟨g, hgc, fun t ht => ⟨hgm t ht, hgP t ht⟩, tend_lowS (fun u hu => (hgm u hu).1) LS, ?_⟩
  have hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (b'.T (g u)).im := fun u hu => by
    rw [← hT _ (hgm u hu)]; exact (E.M'_mem (ℓ.1, true) (hgm u hu)).1
  refine tend_lowE hpos (LE.congr fun u hu => ?_)
  exact hT _ (hgm _ (hfl u hu))

namespace Act
variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

/--
**`LeafHom`** ([Jas26a, Section 3.2]): the prolonged time-`0` run is homotopic in `U \ 𝒦` to the
middle leaf of its rectangle. It joins the
pair of ideal intervals listed for its arc (`run_joins`), so `AlignProj.is_hom` applies. `Listed
X.E` is part of `FullC`.
-/
theorem leafHom (hDC : Pseudo.DiskChart) (hRM : Ident.RiemannMapping)
    (hU : CoverFacts.PlaneUnif) (hL : CanonProof.Listed X.E) : X.LeafHom :=
  by
  intro ℓ hℓ
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := hL (ℓ.val.1, true)
  have hI : CanonProof.Is X.E b (ℓ.val.1, true) :=
    ⟨b1.symm, b2.symm, by linarith [b4], 0, by simp [b3]⟩
  have hj := run_joins X.Z X.T X.H hDC ℓ.property (X.hor_some hℓ) (b' := b) b1 b5
  exact AlignProj.is_hom hRM hU (AlignProj.holes X) X.T.cov hL hI (X.ess ℓ.val.1).1 hj
end Act

end MLC.AlignActual
