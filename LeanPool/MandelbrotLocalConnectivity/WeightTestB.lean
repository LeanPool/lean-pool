/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WeightTestA
public import LeanPool.MandelbrotLocalConnectivity.AlignActualB
public import LeanPool.MandelbrotLocalConnectivity.SurfacePair
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTCov

/-! # The data of `test` at a time-`m` segment ([Jas26a, Sections 2.3, 4])

For the covers `G : S r → U_N \ A_m` (`TCov`) with the structure pulled back by `F^[n]`:
* `chg_lift`, `chg_nt`, `chg_cf`: the lift `Θ` of `SegData.test_pair` is a conformal isomorphism
  of strips over `F^[n] ∘ G`, `F^[n] ∘ G'`, it is nontrivial, and `J` is bounded: its Moebius form
  `CanonProof.Cf`.
* `TCov.deriv_ne`, `SegData.leaf_deriv_ne`: along kept leaves `F^[n] ∘ G` has no critical points.
* `SegData.leaf_speed`, `Act.len_eq`: the derivative of `F^[n]` along a leaf, and the length of a
  time-`t` piece in the flow of the base.

`Annul.ExtRiemann`: ACCEPTED (Riemann mapping theorem), used for the connectedness of `U_N \ A_m`
only. -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (OTriv OPath)
open AlignActual (Ct run runs nruns nrun tlen)
open CanonProof (Nt Cf)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : Frame F x₀ K n} {U : Set ℂ}

/-! ## 1. Local injectivity of the covers -/

lemma ACov.inj_near {V A B : Set ℂ} {G : ℂ → ℂ} {r : ℝ} (C : ACov V A B G r) {z : ℂ}
    (hz : z ∈ S r) : ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ S r ∧ InjOn G O :=
  by
  obtain ⟨e, he, hq⟩ := C.cov.isLocalHomeomorph ⟨z, hz⟩
  refine
    ⟨Subtype.val '' e.source, (isOpen_S r).isOpenMap_subtypeVal _ e.open_source,
      ⟨_, he, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact x.property
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    refine congrArg Subtype.val (e.injOn hx hy ?_)
    rw [← hq]; exact Subtype.ext hxy

section Cover
variable {m : ℕ} {Y Y' : R.Disk} {G G' : ℂ → ℂ} {r r' : ℝ} (C : TCov R U m Y G r)
  (C' : TCov R U m Y' G' r')
include C

omit [NeZero p] in
/-- **`F^[n] ∘ G` has no critical point over a regular value.** -/
theorem TCov.deriv_ne {z : ℂ} (hz : z ∈ S r) (h : F^[n] (G z) ∉ CV F x₀ n) :
    deriv (fun z => F^[n] (G z)) z ≠ 0 :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := C.inj_near hz
  obtain ⟨e, e1, e2⟩ := R.dbl.locHomeo_iter n (G z) h
  have h1 : IsOpen (O ∩ G ⁻¹' e.source) :=
    (C.cont.mono o3).isOpen_inter_preimage o1 e.open_source
  refine
    Koebe.deriv_ne_zero_of_injOn h1 (C.hol.mono (inter_subset_left.trans o3))
      (fun x hx y hy hxy => o4 hx.1 hy.1 (e.injOn hx.2 hy.2 ?_)) ⟨o2, e1⟩
  rw [← e2]; exact hxy

omit [NeZero p] in
/-- the critical points of `F^[n] ∘ G` are isolated -/
lemma TCov.crit_isolated {z₀ : ℂ} (hz₀ : z₀ ∈ S r) :
    ∀ᶠ z in 𝓝[≠] z₀, deriv (fun z => F^[n] (G z)) z ≠ 0 :=
  by
  refine
    ((C.hol.analyticAt
            ((isOpen_S r).mem_nhds
              hz₀)).deriv).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h0 => ?_
  obtain ⟨O, o1, o2, o3, o4⟩ := C.inj_near hz₀
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (o1.mem_nhds o2))
  have h2 : ∀ z ∈ ball z₀ ε, F^[n] (G z) = F^[n] (G z₀) := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (C.hol.mono fun w hw => o3 (h1 w hw).2) (fun w hw => (h1 w hw).1) hz
      (mem_ball_self hε)
  have h3 : (G '' ball z₀ ε).Finite :=
    (R.dbl.finite_pre (finite_singleton (F^[n] (G z₀))) n).subset
      (by rintro _ ⟨z, hz, rfl⟩; exact h2 z hz)
  exact
    (infinite_of_mem_nhds z₀ (ball_mem_nhds z₀ hε))
      (h3.of_finite_image (o4.mono fun w hw => (h1 w hw).2))

include C'

omit [NeZero p] in
/-- a lift of covers is holomorphic, across the critical points too -/
theorem chg_holo {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) : DifferentiableOn ℂ Θ (S r) :=
  fun z₀ hz₀ =>
  by
  have hc : ContinuousAt Θ z₀ := X.cont.continuousAt ((isOpen_S r).mem_nhds hz₀)
  refine
    (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        hc).differentiableAt.differentiableWithinAt
  have h1 := C.crit_isolated hz₀
  obtain ⟨ε, hε, h2⟩ :=
    Metric.eventually_nhds_iff_ball.1
      ((eventually_nhdsWithin_iff.1 h1).and ((isOpen_S r).mem_nhds hz₀))
  have hO : IsOpen (ball z₀ ε \ { z₀ }) := isOpen_ball.sdiff isClosed_singleton
  have hs : ball z₀ ε \ { z₀ } ⊆ S r := fun z hz => (h2 z hz.1).2
  have h3 :=
    holo_of_comp hO (isOpen_S r') (X.cont.mono hs) (fun z hz => X.maps (hs hz)) C'.hol
      (C.hol.mono hs) (fun z hz => (h2 z hz.1).1 hz.2) fun z hz => by rw [X.eq z (hs hz)]
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds z₀ hε] with z hz hne using
    h3.differentiableAt (hO.mem_nhds ⟨hz, hne⟩)

omit [NeZero p] in
/-- **(i)** `Θ` is a conformal isomorphism of the strips, over `F^[n] ∘ G` and `F^[n] ∘ G'`.
-/
theorem chg_lift {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) :
    ∃ Θ',
      CanonProof.Lift (fun z => F^[n] (G z)) (fun z => F^[n] (G' z)) r r' Θ Θ' ∧
        Chg G' r' G r Θ' :=
  by
  obtain ⟨Θ', X', h1, h2⟩ := chg_inv C.toACov C'.toACov X
  exact
    ⟨Θ',
      ⟨chg_holo C C' X, X.maps, chg_holo C' C X', X'.maps, h1, h2, fun z hz => by
        rw [X.eq z hz]⟩,
      X'⟩

omit [NeZero p] in
/-- **(ii)** `Θ` is nontrivial for the pair of a nontrivial segment. -/
theorem chg_nt {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) {γ φ : ℝ → ℂ} (J : Joins G r Θ γ φ)
    (hn : ¬OTriv (F^[n] ⁻¹' U) (Tn F K m) γ) : Nt r r' Θ :=
  by
  obtain ⟨Θ', L, -⟩ := chg_lift C C' X
  exact nt_of C.toACov C'.toACov inter_subset_right inter_subset_right X L J hn

omit C C' in
lemma conn_compl_Tn (R : Frame F x₀ K n) (hE : Annul.ExtRiemann) (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hKU : ∀ i, K i ⊆ U) (hKn : ∀ i, (K i).Nontrivial)
    (hKf : ∀ i, IsPreconnected (K i)ᶜ) {m : ℕ} (hm : m ≤ n) :
    IsPreconnected (F^[n] ⁻¹' U \ Tn F K m) :=
  by
  have : Finite R.Disk := finite_disk R
  have hVo : IsOpen (F^[n] ⁻¹' U) := hUo.preimage (R.dbl.cont.iterate n)
  have hTU : Tn F K n ⊆ F^[n] ⁻¹' U := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact hKU j hj
  have key :
    ∀ s : Set R.Disk,
      s.Finite → s ⊆ Ct R m → IsPreconnected (F^[n] ⁻¹' U \ ⋃ Y ∈ s, Y.val.2 ∩ Tn F K n) :=
    fun s hs => by
    induction s, hs using Set.Finite.induction_on with
    | empty => intro _; simpa using conn_UN R hUc hKU n
    | @insert Y s hY hs ih =>
      intro h1
      obtain ⟨φ, Θ, X⟩ :=
        hE _ (hole_compact Y) (hole_conn Y) (hole_full hKf Y) (hole_nontrivial hKn Y)
      have h2 :=
        CoverFacts.conn_sdiff X (hole_compact Y).isClosed
          (hVo.sdiff (hs.isClosed_biUnion fun Y _ => (hole_compact Y).isClosed))
          (ih ((subset_insert _ _).trans h1)) fun z hz =>
          ⟨hTU hz.2, fun h3 => by
            obtain ⟨Y', h4, h5⟩ := mem_iUnion₂.1 h3
            exact
              disjoint_left.1 (hole_disj (fun e : Y = Y' => hY (by rw [e]; exact h4)) _ _)
                hz h5⟩
      rw [biUnion_insert, union_comm, ← Set.sdiff_sdiff]; exact h2
  have h1 := key (Ct R m) (toFinite _) subset_rfl
  have hholes : ⋃ Y ∈ Ct R m, Y.val.2 ∩ Tn F K n = Tn F K m := by
    rw [← hole_union (R := R) hm]
    exact iUnion₂_congr fun Y hY => (hole_eq hm hY).symm
  rwa [hholes] at h1

/--
**(iii)** `J` is bounded: the Moebius form of `Θ`. `hE`: ACCEPTED (Riemann mapping theorem).
-/
theorem chg_cf (hE : Annul.ExtRiemann) (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hKU : ∀ i, K i ⊆ U) (hKn : ∀ i, (K i).Nontrivial) (hKf : ∀ i, IsPreconnected (K i)ᶜ)
    (hm : m ≤ n) (hY : Y ∈ Ct R m) (hY' : Y' ∈ Ct R m) {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ)
    {γ φ : ℝ → ℂ} (J : Joins G r Θ γ φ) (hn : ¬OTriv (F^[n] ⁻¹' U) (Tn F K m) γ) :
    ∃ Θ' a b c d,
      CanonProof.Lift (fun z => F^[n] (G z)) (fun z => F^[n] (G' z)) r r' Θ Θ' ∧
        Cf r r' Θ a b c d :=
  by
  obtain ⟨Θ', L, X'⟩ := chg_lift C C' X
  have hT : IsCompact (Tn F K m) :=
    (R.dbl.proper_iter m).isCompact_preimage (isCompact_iUnion R.cyc.compact)
  have hB : ∀ {Y : R.Disk}, Y ∈ Ct R m → IsCompact (Y.val.2 ∩ Tn F K m) := fun hY => by
    rw [hole_eq hm hY]; exact hole_compact _
  have hTU : Tn F K m ⊆ F^[n] ⁻¹' U :=
    (Tn_mono R hm).trans fun z hz => by obtain ⟨j, hj⟩ := mem_iUnion.1 hz; exact hKU j hj
  obtain ⟨a, b, c, d, h⟩ :=
    cf_of C.toACov C'.toACov X X' L (fun z hz => by simp only [C.period z hz])
      (chg_nt C C' X J hn) (hUo.preimage (R.dbl.cont.iterate n)) hT hTU (hB hY) (hB hY')
      inter_subset_right inter_subset_right (conn_compl_Tn R hE hUo hUc hKU hKn hKf hm)
  exact ⟨Θ', a, b, c, d, L, h⟩

end Cover

/-! ## 2. Along the leaves -/

namespace SegData
variable {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ}
  {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}
  (Z : SegData R hn E t₀ η t) {ℓ : Fin D.m × ℝ}
include Z

/--
**Along a kept leaf `F^[n] ∘ G` has no critical points**: kept leaves avoid the critical fibres.
-/
theorem leaf_deriv_ne {m : ℕ} {Y : R.Disk} {G : ℂ → ℂ} {r : ℝ} (C : TCov R U m Y G r)
    (hℓ : ℓ ∈ Z.L) {i j : ℕ} (hi : i < Z.N ℓ) (hj : j < Z.N ℓ) {w : ℝ → ℂ} {y : ℝ}
    (hy : y ∈ Icc (Z.c ℓ i) (Z.d ℓ j)) (hw : w y ∈ S r) (he : G (w y) = lp D.qh (ℓ, y)) :
    deriv (fun z => F^[n] (G z)) (w y) ≠ 0 :=
  C.deriv_ne hw
    (by rw [he]; exact Z.off ℓ hℓ y ⟨(Z.le_c ℓ hℓ i hi).trans hy.1, hy.2.trans (Z.d_le ℓ hℓ j hj)⟩)

/-- the heights of a run -/
lemma heights (hℓ : ℓ ∈ Z.L) {i j : ℕ} (hi : i < Z.N ℓ) (hj : j < Z.N ℓ) {y : ℝ}
    (hy : y ∈ Ioo (Z.c ℓ i) (Z.d ℓ j)) : y ∈ Ioo (0 : ℝ) 1 ∧ F^[n] (lp D.qh (ℓ, y)) ∈ U :=
  by
  have T := Z.trim ℓ hℓ
  have h1 := (T.a_pos.trans_le (Z.le_c ℓ hℓ i hi)).trans hy.1
  have h2 := hy.2.trans_le (Z.d_le ℓ hℓ j hj)
  exact ⟨⟨h1, h2.trans T.b_lt⟩, T.dom y ⟨h1, h2⟩⟩

/-- **The velocity of `F^[n]` along a leaf.** -/
theorem leaf_speed (hF : Differentiable ℝ F) (hℓ : ℓ ∈ Z.L) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => F^[n] (lp D.qh (ℓ, y)))
      (fderiv ℝ F^[n] (lp D.qh (ℓ, y)) (deriv (D.qh ℓ.1) (ℓ.2 + y * I) * I)) y :=
  by
  have h1 :
    HasDerivAt (fun y : ℝ => lp D.qh (ℓ, y)) (deriv (D.qh ℓ.1) (ℓ.2 + y * I) * I) y :=
    leaf_deriv
      ((D.rh.hol ℓ.1).differentiableAt ((isOpen_Bx _).mem_nhds (leaf_mem (Z.L_sub hℓ) hy)))
  exact ((hF.iterate n) (lp D.qh (ℓ, y))).hasFDerivAt.comp_hasDerivAt y h1

end SegData
end MLC.Surf

namespace MLC.AlignActual.Act
open MLC.Surf MLC.AmpFinal
variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

/-- the velocity of `F^{8p}` along the leaf `ℓ` -/
def vel (ℓ : Fin X.D.m × ℝ) (y : ℝ) : ℂ :=
  fderiv ℝ X.F^[8 * X.p] (lp X.D.qh (ℓ, y)) (deriv (X.D.qh ℓ.1) (ℓ.2 + y * I) * I)

theorem hasDerivAt_leaf (ℓ : X.B.Leaf) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => X.F^[8 * X.p] (lp X.D.qh (ℓ.val, y))) (X.vel ℓ.val y) y :=
  X.Z.leaf_speed (X.hF.differentiable (by simp)) ℓ.property hy

/-- position and speed of the flow of the base -/
theorem flow_eq (ℓ : X.B.Leaf) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hU : X.F^[8 * X.p] (lp X.D.qh (ℓ.val, y)) ∈ X.U) :
    X.B.flow.pos (ℓ, y) = lp X.D.qh (ℓ.val, y) ∧
      X.B.flow.speed (ℓ, y) = ENNReal.ofReal ‖X.vel ℓ.val y‖ :=
  (X.W.flow_ex X.hF X.hκ X.hd).choose_spec (ℓ.val, y) ⟨X.Z.L_sub ℓ.property, hy, hU⟩

/-- **The length of a time-`t` piece** in the flow of the base. -/
theorem len_eq (ρ : ℂ → ℝ≥0∞) {t : ℕ} (ℓ : X.B.Leaf) {j : ℕ} (hj : j < X.tl t ℓ) :
    X.B.flow.len ρ ℓ (X.tp t ℓ j) =
      ∫⁻ y in Ioo (X.Z.c ℓ.val (nrun X.Z t ℓ.val j).1) (X.Z.d ℓ.val (nrun X.Z t ℓ.val j).2),
        ρ (lp X.D.qh (ℓ.val, y)) * ENNReal.ofReal ‖X.vel ℓ.val y‖ :=
  by
  obtain ⟨h1, h2⟩ := runs_le X.Z (nrun_runs X.Z hj)
  have e :
    X.tp t ℓ j = Ioo (X.Z.c ℓ.val (nrun X.Z t ℓ.val j).1) (X.Z.d ℓ.val (nrun X.Z t ℓ.val j).2) :=
    ite_eq_left hj
  rw [e]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  obtain ⟨h3, h4⟩ := X.Z.heights ℓ.property (h1.trans_lt h2) h2 hy
  obtain ⟨h5, h6⟩ := X.flow_eq ℓ h3 h4
  simp only [h5, h6]

/-- **All data of `test` at the `j`-th time-`t` segment of `ℓ`**, `t ≤ 8p`, in the form of
`AlignWeight.test_surf`: the annular cover `G` of `U_N \ A_t` at its first hole, for the structure
pulled back by `F^{8p}`; the lift
`Θ` to the cover at its last hole, conformal, with `J` bounded (`Cf`); and for every segment
homotopic to it, up to reversal, a lift `w` over its heights, along which `F^{8p} ∘ G` has no
critical points, from relative height
`≤ 1/50` at `I` to relative height `≤ 1/50` at `J`, or back. `h1`, `h2`, `h3`: ACCEPTED
(uniformization, Riemann mapping, measurable Riemann mapping theorem). `hDC`: as in `Act.same`.
`Y`, `Y'` are the first and the last disk of the segment, and `Θ` belongs to its own lift `ψ`
(`Joins`, `HighE`), as `proj` needs it. -/
theorem test_data' (h1 : CoverFacts.PlaneUnif) (h2 : Annul.ExtRiemann) (h3 :
    CoverFacts.SmoothMRMT) (hDC : Pseudo.DiskChart) {t : ℕ} (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf}
    (hor : Hor X.B ℓ) {j : ℕ} (hj : j < X.tl t ℓ) :
    ∃ (Y Y' : X.R.Disk) (G G' Θ Θ' : ℂ → ℂ) (r r' a b c d : ℝ), X.Z.src ℓ.val
        (nrun X.Z t ℓ.val j).1 =
        Y ∧ X.Z.tgt ℓ.val (nrun X.Z t ℓ.val j).2 = some Y' ∧ Chg G r G' r' Θ ∧
      (∃ ψ, Joins G r Θ (run X.Z ℓ.val (nrun X.Z t ℓ.val j).1 (nrun X.Z t ℓ.val j).2) ψ ∧ HighE r ψ)
          ∧ TCov X.R X.U t Y G r ∧ TCov X.R X.U t Y' G' r' ∧
      CanonProof.Lift (fun z => X.F^[8 * X.p] (G z)) (fun z => X.F^[8 * X.p] (G' z))
          r r' Θ Θ' ∧ CanonProof.Cf r r' Θ a b c d ∧
      ∀ (ℓ' : X.B.Leaf) (j' : ℕ), Hor X.B ℓ' → j' < X.tl t ℓ' → HomU (X.M.Fl t) (X.ts t ℓ' j')
          (X.ts t ℓ j) → ∃ (c' d' : ℝ) (w : ℝ → ℂ), c' < d' ∧ X.tp t ℓ' j' = Ioo c' d' ∧
        ContinuousOn w (Icc c' d') ∧ (∀ y ∈ Icc c' d', w y ∈ Funnel.S r) ∧ (∀ y ∈ Icc c' d',
            G (w y) = lp X.D.qh (ℓ'.val, y)) ∧
        (∀ y ∈ Ioo c' d', HasDerivAt (fun y : ℝ => X.F^[8 * X.p] (lp X.D.qh (ℓ'.val, y)))
            (X.vel ℓ'.val y) y) ∧ (∀ y ∈ Icc c' d', deriv (fun z => X.F^[8 * X.p] (G z))
                (w y) ≠ 0) ∧
        ((w c').im / r ≤ 1 / 50 ∧ (Θ (w d')).im / r' ≤ 1 / 50 ∨ (Θ (w c')).im / r' ≤ 1 / 50 ∧ (w
            d').im / r ≤ 1 / 50) ∧
        ∀ ρ : ℂ → ℝ≥0∞, X.B.flow.len ρ ℓ' (X.tp t ℓ' j') = ∫⁻ y in Ioo c' d', ρ (G (w y))
            * ENNReal.ofReal ‖X.vel ℓ'.val y‖ := by
  have hq := nrun_runs X.Z hj
  obtain ⟨G, r, hG⟩ := exists_tcov_actual h1 h2 h3 X.pp X.pc X.hκ X.hd X.R (by
      have := X.two_le; omega) t ht
  obtain ⟨Y', k1, k2⟩ := X.Z.run_tgt ℓ.property (X.hor_some hor) hq
  obtain ⟨Y, hY⟩ : ∃ Y, X.Z.src ℓ.val (nrun X.Z t ℓ.val j).1 = Y := ⟨_, rfl⟩
  have k0 : Y ∈ Ct X.R t := hY ▸ (X.Z.mem_runs.1 hq).2.1
  have C := hG Y k0
  have C' := hG Y' k1
  obtain ⟨Θ, t1, ⟨ψ, t2, t2'⟩,
      t3⟩ := X.Z.test_pair X.T X.H hDC hS hBJ X.φ X.Mo ℓ.property (X.hor_some
      hor) ht (X.hmk.idn (8 * X.p) le_rfl t ht) (X.lands t) hj hY k2 C C'
  have hUc : IsPreconnected X.U := by
    obtain ⟨ψ, a, hψ⟩ := X.pp.disk
    rw [← hψ.image]; exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hψ.diff.continuousOn
  obtain ⟨Θ', a, b, c, d, L, hCf⟩ := chg_cf C C' h2 X.T.hU hUc X.T.KU (fun i => X.pc.nondeg _
      i.val_lt) (fun i => X.pc.full _ i.val_lt) ht k0 k1 t1 t2 (nrun_not_triv X.Z hj)
  refine ⟨Y, Y', G Y, G Y', Θ, Θ', r Y, r Y', a, b, c, d, hY, k2, t1, ⟨ψ, t2, t2'⟩, C, C', L, hCf,
      fun ℓ' j' hor' hj' e => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := t3 ℓ'.val ℓ'.property (X.hor_some hor') j' hj' e
  obtain ⟨e1, e2⟩ := runs_le X.Z (nrun_runs X.Z hj')
  have sm : ∀ i : ZMod X.p, X.τ / X.h i.val ≤ 1 / 50 := fun i => by
    have h4 := X.small i.val i.val_lt
    have h5 : 0 < X.h i.val := by linarith [X.H.pos]
    rw [div_le_iff₀ h5]; linarith
  refine ⟨_, _, w, X.Z.c_lt_d' ℓ'.property e1 e2, ite_eq_left hj', w1, fun y hy => (w2 y hy).1,
      fun y hy => (w2 y hy).2, fun y hy => X.hasDerivAt_leaf ℓ' (X.Z.heights ℓ'.property
          (e1.trans_lt e2)
      e2 hy).1,
    fun y hy => X.Z.leaf_deriv_ne C ℓ'.property (e1.trans_lt e2) e2 hy (w2 y hy).1 (w2 y hy).2, ?_,
        fun ρ => ?_⟩
  · rcases w3 with ⟨u1, u2⟩ | ⟨u1, u2⟩
    · exact .inl ⟨u1.trans (sm _), u2.trans (sm _)⟩
    · exact .inr ⟨u1.trans (sm _), u2.trans (sm _)⟩
  · rw [X.len_eq ρ ℓ' hj']
    exact setLIntegral_congr_fun measurableSet_Ioo fun y hy => by simp only [(w2 y
        (Ioo_subset_Icc_self hy)).2]

end MLC.AlignActual.Act
