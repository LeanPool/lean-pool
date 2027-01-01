/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtF
public import LeanPool.MandelbrotLocalConnectivity.CtN
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimD

/-!
# The flow and the push of a metric, for a map that is differentiable on an open set only

The flow is `Surf.exists_flowO` (Surface.lean), along parts `O a` of rectangles, without
differentiability of `g`; the push is `Surf.push` (SurfaceTrimA.lean), with differentiability at
the points of `W` only. Here:
`lift_derivO` (the speed of a lift to an annular cover), `fol_det` (a holomorphic, locally
injective `g` is 1-quasiregular with positive determinant; it replaces `det_iter`), and `Lifts.O`,
the part of the
rectangles where the lifts of the leaves are defined.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.Ct
open MLC.Surf
open Funnel (S isOpen_S)

/--
**The lift of a curve to an annular cover.** As `Surf.lift_deriv`; `g` is holomorphic on an open
set `V` that contains the curve `c`.
-/
theorem lift_derivO {g P Q : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) {r : ℝ} (hP : DifferentiableOn ℂ P (S r))
    (hP' : ∀ z ∈ S r, deriv P z ≠ 0) (hQ : ∀ z ∈ S r, g (Q z) = P z) {J : Set ℝ}
    (hJ : IsOpen J) {c c' : ℝ → ℂ} (hc : ∀ y ∈ J, HasDerivAt c (c' y) y)
    (hc' : ContinuousOn c' J) (hcV : ∀ y ∈ J, c y ∈ V) {ψ : ℝ → ℂ} (h1 : ContinuousOn ψ J)
    (h2 : ∀ y ∈ J, ψ y ∈ S r) (h3 : ∀ y ∈ J, Q (ψ y) = c y) :
    (∀ y ∈ J, HasDerivAt ψ (fderiv ℝ g (c y) (c' y) / deriv P (ψ y)) y) ∧
      ContinuousOn (fun y => fderiv ℝ g (c y) (c' y) / deriv P (ψ y)) J ∧
        ∀ y ∈ J,
          ENNReal.ofReal ‖deriv P (ψ y)‖ *
              ENNReal.ofReal ‖fderiv ℝ g (c y) (c' y) / deriv P (ψ y)‖ =
            ENNReal.ofReal ‖fderiv ℝ g (c y) (c' y)‖ :=
  by
  have hd : ∀ y ∈ J, DifferentiableAt ℂ g (c y) := fun y hy =>
    hg.differentiableAt (hV.mem_nhds (hcV y hy))
  refine ⟨fun y hy => ?_, ?_, fun y hy => ?_⟩
  · refine
      hasDerivAt_lift (μ := fun y => g (c y))
        (hP.analyticAt ((isOpen_S _).mem_nhds (h2 y hy))) (hP' _ (h2 y hy))
        (h1.continuousAt (hJ.mem_nhds hy)) ?_ ?_
    · exact ((hd y hy).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y (hc y hy)
    · filter_upwards [hJ.mem_nhds hy] with s hs
      rw [← hQ _ (h2 s hs), h3 s hs]
  · refine
      ContinuousOn.div ?_ (((hP.deriv (isOpen_S _)).continuousOn).comp h1 h2) fun y hy =>
        hP' _ (h2 y hy)
    have h4 : ContinuousOn (fun y => c' y * deriv g (c y)) J :=
      hc'.mul
        (((hg.deriv hV).continuousOn).comp
          (fun y hy => (hc y hy).continuousAt.continuousWithinAt) hcV)
    refine h4.congr fun y hy => ?_
    rw [(hd y hy).fderiv_restrictScalars ℝ]
    change fderiv ℂ g (c y) (c' y) = _
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  · rw [← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul,
      mul_div_cancel₀ _ (hP' _ (h2 y hy))]

/--
a holomorphic map is 1-quasiregular, with positive determinant where it is locally injective
-/
theorem fol_det {g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hg : DifferentiableOn ℂ g V)
    {z : ℂ} (hz : z ∈ V) :
    ‖fderiv ℝ g z‖ ^ 2 ≤ 1 * (fderiv ℝ g z).det ∧
      ((∃ N ∈ 𝓝 z, InjOn g N) → 0 < (fderiv ℝ g z).det) :=
  by
  have hd : DifferentiableAt ℂ g z := hg.differentiableAt (hV.mem_nhds hz)
  have h1 :
    fderiv ℝ g z = (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ :=
    (hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have h2 : (fderiv ℝ g z).det = ‖deriv g z‖ ^ 2 :=
    by
    rw [h1]
    have := SCov.comp_mul (ContinuousLinearMap.id ℝ ℂ) (deriv g z)
    rw [ContinuousLinearMap.id_comp] at this
    rw [this, ContinuousLinearMap.det]; simp
  rw [h2]
  refine ⟨?_, fun ⟨N, hN, hi⟩ => ?_⟩
  · rw [one_mul, h1]
    gcongr
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    change ‖w • deriv g z‖ ≤ _
    rw [norm_smul, mul_comm]
  · obtain ⟨N', h3, h4, h5⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hV.mem_nhds hz))
    have :=
      Koebe.deriv_ne_zero_of_injOn h4 (hg.mono fun w hw => (h3 hw).2)
        (hi.mono fun w hw => (h3 hw).1) h5
    have := norm_pos_iff.2 this
    positivity

/-- the speed of the flow of a `FolO`; as `SCov.Fol.flow_speed` -/
lemma FolO.flow_speed {m : ℕ} {X : Fin m → ℝ} {O : Fin m → Set ℂ} {q : Fin m → ℂ → ℂ}
    {L : Set (Fin m × ℝ)} {e : ℕ} {g : ℂ → ℂ} {κ : ℝ} {U : Set ℂ} {Sg : Type}
    [TopologicalSpace Sg] [PolishSpace Sg] [MeasurableSpace Sg] [BorelSpace Sg]
    {AS : Measure Sg} (Y : FolO X O q L e g κ U Sg AS) (hκ : 0 ≤ κ) {z : (L × Fin e) × ℝ}
    (hz : z ∈ Y.Dm) :
    (Y.flow hκ).speed z =
      ENNReal.ofReal
        ‖fderiv ℝ g (Y.vp (Y.pos z)) (deriv (q z.1.1.val.1) (SCov.Fol.pt z) * Complex.I)‖ :=
  by
    rw [← Y.qq_pos hz]
    exact indicator_of_mem hz fun z => ENNReal.ofReal (FolO.sp O q g z.1.1.val.1 (SCov.Fol.pt z))

/-! ## The domain of the lifted leaves -/

section Lifts
variable {p : ℕ} [NeZero p] {U : Set ℂ} {K : ZMod p → Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ}
  {D : Canon U K lw Ce} {φ : ℂ → ℂ} {V : Set ℂ} {K' : ZMod p → Set ℂ} (Γ : Lifts D φ V K')

/-- the points of the rectangle `a` below the height where the lift ends -/
def Lifts.O (a : Fin D.m) : Set ℂ := {w ∈ Bx (D.XH a) | w.im < Γ.s (a, w.re)}

/-- the lifted leaves as one map on `O a` -/
def Lifts.q (a : Fin D.m) (w : ℂ) : ℂ := Γ.γ ((a, w.re), w.im)

lemma Lifts.lp_q (z : (Fin D.m × ℝ) × ℝ) : Surf.lp Γ.q z = Γ.γ z := by simp [Surf.lp, Lifts.q]

lemma Lifts.O_sub (a : Fin D.m) : Γ.O a ⊆ Bx (D.XH a) := fun _ h => h.1

lemma Lifts.mem_O {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y : ℝ} (hy : y ∈ Ioo 0 (Γ.s ℓ)) :
    (ℓ.2 + y * I : ℂ) ∈ Γ.O ℓ.1 :=
  by
  have h1 := leaf_mem hℓ (y := y) ⟨hy.1, hy.2.trans_le (Γ.s_mem ℓ hℓ).2⟩
  refine ⟨h1, ?_⟩
  have : ((ℓ.2 + y * I : ℂ)).re = ℓ.2 := by simp
  rw [this]; simpa using hy.2

lemma Lifts.leaf_O {a : Fin D.m} {w : ℂ} (hw : w ∈ Γ.O a) :
    (a, w.re) ∈ Lv D.XH ∧ w.im ∈ Ioo 0 (Γ.s (a, w.re)) :=
  ⟨hw.1.1, hw.1.2.1, hw.2⟩

lemma Lifts.maps_q (a : Fin D.m) : MapsTo (Γ.q a) (Γ.O a) V := fun _ hw =>
  Γ.mem _ (Γ.leaf_O hw).1 _ (Γ.leaf_O hw).2

lemma Lifts.φ_q {a : Fin D.m} {w : ℂ} (hw : w ∈ Γ.O a) : φ (Γ.q a w) = D.qh a w := by
  rw [Lifts.q, Γ.lift _ (Γ.leaf_O hw).1 _ (Γ.leaf_O hw).2, Surf.lp]; simp only [re_add_im]

lemma Lifts.inj_q (a : Fin D.m) : InjOn (Γ.q a) (Γ.O a) := fun u hu v hv h =>
  D.rh.inj a hu.1 hv.1 (by rw [← Γ.φ_q hu, ← Γ.φ_q hv, h])

lemma Lifts.disj_q (a b : Fin D.m) (hab : a ≠ b) :
    Disjoint (Γ.q a '' Γ.O a) (Γ.q b '' Γ.O b) :=
  by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
  exact
    disjoint_left.1 (D.rh.disj a b hab) ⟨u, hu.1, rfl⟩
      ⟨v, hv.1, by rw [← Γ.φ_q hu, ← Γ.φ_q hv, h]⟩

lemma Lifts.q_vert (ℓ : Fin D.m × ℝ) (y : ℝ) : Γ.q ℓ.1 (ℓ.2 + y * I) = Γ.γ (ℓ, y) := Γ.lp_q (ℓ, y)

/-- the velocity of a lifted leaf -/
lemma Lifts.leaf_deriv {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y : ℝ}
    (hy : y ∈ Ioo 0 (Γ.s ℓ)) :
    HasDerivAt (fun y => Γ.γ (ℓ, y)) (deriv (Γ.q ℓ.1) (ℓ.2 + y * I) * I) y :=
  by
  have h0 : DifferentiableOn ℂ (Γ.q ℓ.1) (Γ.O ℓ.1) := Γ.hol ℓ.1
  have h1 := (h0.differentiableAt ((Γ.dom ℓ.1).mem_nhds (Γ.mem_O hℓ hy))).hasDerivAt
  have h2 := Surf.leaf_deriv h1.differentiableAt
  simp only [Γ.q_vert] at h2
  exact h2

lemma Lifts.leaf_deriv_cont {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) :
    ContinuousOn (fun y : ℝ => deriv (Γ.q ℓ.1) (ℓ.2 + y * I) * I) (Ioo 0 (Γ.s ℓ)) :=
  ((((show DifferentiableOn ℂ (Γ.q ℓ.1) (Γ.O ℓ.1) from Γ.hol ℓ.1).deriv
              (Γ.dom ℓ.1)).continuousOn).comp
        (by fun_prop) fun _ hy => Γ.mem_O hℓ hy).mul
    continuousOn_const

/-- **The flow along the lifted leaves**, for `g` holomorphic on an open `V`: `κ = 1`. -/
theorem Lifts.exists_flow {g : ℂ → ℂ} (hV : IsOpen V) (hg : DifferentiableOn ℂ g V)
    {E : Set ((Fin D.m × ℝ) × ℝ)} (hE : MeasurableSet E)
    (h1 : ∀ z ∈ E, z.1 ∈ Lv D.XH ∧ z.2 ∈ Ioo 0 (Γ.s z.1)) :
    ∃ Fl : Walks.Flow (lm D.XH) (AN g V) (ENNReal.ofReal 1),
      (∀ z ∈ E, Fl.pos z = Γ.γ z) ∧
        (∀ z ∈ E,
            Fl.speed z =
              ENNReal.ofReal
                ‖fderiv ℝ g (Γ.γ z) (deriv (Γ.q z.1.1) (z.1.2 + z.2 * I) * I)‖) ∧
          ∀ z ∉ E, Fl.speed z = 0 :=
  by
  have :=
    Surf.exists_flowO (O := Γ.O) (q := Γ.q) (V := V) (D := E) Γ.dom Γ.O_sub Γ.hol Γ.inj_q
      Γ.disj_q zero_le_one (fun z hz => (fol_det hV hg hz).1) hE
      (fun z hz => Γ.mem_O (h1 z hz).1 (h1 z hz).2) fun z hz => by
        rw [Γ.lp_q]
        exact Γ.mem z.1 (h1 z hz).1 z.2 (h1 z hz).2
  simpa only [Γ.lp_q] using this

end Lifts
end MLC.Ct
