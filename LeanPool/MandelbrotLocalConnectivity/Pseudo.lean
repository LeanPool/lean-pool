/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Tietze
public import LeanPool.MandelbrotLocalConnectivity.Sides
public import LeanPool.MandelbrotLocalConnectivity.Thurston
public import LeanPool.MandelbrotLocalConnectivity.Funnel
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import Mathlib.Analysis.Complex.CoveringMap

/-!
# The changed map and the class of a copy (primitive-copies paper, Section 7)

Source: `papers/jas26a.pdf`, Lemma 7.2, Section 7.3 (Proposition 7.4), Section 7.4 (Lemma 7.5),
and Appendix A.4 (Lemma A.4 and the motion of the ray graph over a copy). Lemmas 7.1 and 7.3 are
in `MLC/Thurston.lean`,
Proposition 6.1 in `MLC/Funnel.lean`. Appendix B is not used by these statements.

Main results
* `lemma_7_2`: Lemma 7.2; `classIn_of_copy`: the form used in Section 8.1 (a). `faces`,
  `graph_motion`, `lemma_A_4`: the parts of Appendix A.4 used for it.
* `lemma_7_5`: Lemma 7.5 (marking of the changed map on the whole plane).
* `normal_form`, `changed_map`: the diffeomorphism, the cycle and the hypotheses (a), (b), (c) of
  Section 6 in the proof of Proposition 7.4.
* `proposition_7_4`: Proposition 7.4. `adm_of_recovered`: the disks of Proposition 6.1 form an
  admissible pair.

Hypotheses (each is explained where it is defined)
* ACCEPTED: `DiskChart`, `CollapseFact` (plane topology), `Basin` (closed immediate basins of a
  primitive center), `Rays` (external rays and their stability), the fields of `SmallCopy` other
  than `disj`, `CoverFact` (covering surfaces, for `prop61_of_funnel` only).
* NEW: `SmallCopy.disj` (Lemma 5.1), `hA3` (Lemma A.3 and the choice of the graph after it),
  `Prop61` (Proposition 6.1), and in `prop61_of_funnel` Lemma 6.3 and the remark on planar pairs
  in Section 2.4 (`hMk`).

Constants: `κ*, m₀, b, D*` of `Prop61` are fixed before the sequence of parameters; no estimate
here depends on the period or on the copy. The threshold for `j` in `proposition_7_4` depends on
the sequence, as in the paper.
-/

@[expose] public section

open Set Filter Topology Complex Metric

open MLC.Thurston (z z_zero z_succ z_one continuous_z Xp PathSpace Cp constClass constPath
    rel_iff_homotopy mem_component_iff
  center_mem_Xp pathSetoid isOpen_Xp)

namespace MLC.Pseudo

/-! ## 1. Homotopies of maps between subsets of the plane -/

/-- `f` and `g` are homotopic as continuous maps `X → T`. -/
def Htp (X T : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  ∃ H : ℝ × ℂ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ X) ∧ (∀ z ∈ X, H (0, z) = f z) ∧ (∀ z ∈ X, H (1, z)
      = g z) ∧
    MapsTo H (Icc 0 1 ×ˢ X) T

namespace Htp
variable {X X' T T' : Set ℂ} {f g h k : ℂ → ℂ}

lemma refl (hf : ContinuousOn f X) (hm : MapsTo f X T) : Htp X T f f :=
  ⟨fun x => f x.2, hf.comp continuousOn_snd fun _ hx => hx.2, fun _ _ => rfl, fun _ _ => rfl,
    fun _ hx => hm hx.2⟩

lemma symm (h : Htp X T f g) : Htp X T g f := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have hm : MapsTo (fun x : ℝ × ℂ => (1 - x.1, x.2)) (Icc 0 1 ×ˢ X) (Icc 0 1 ×ˢ X) := fun x hx =>
    ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2⟩
  exact ⟨fun x => H (1 - x.1, x.2), h1.comp (by fun_prop) hm, fun z hz => by simpa using h3 z hz,
    fun z hz => by simpa using h2 z hz, h4.comp hm⟩

lemma trans (h : Htp X T f g) (h' : Htp X T g k) : Htp X T f k := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  obtain ⟨H', h1', h2', h3', h4'⟩ := h'
  have hm : MapsTo (fun x : ℝ × ℂ => (2 * x.1, x.2)) (Icc 0 1 ×ˢ X ∩ {x | x.1 ≤ 1 / 2})
      (Icc 0 1 ×ˢ X) := fun x hx =>
    ⟨⟨by linarith [hx.1.1.1], by linarith [mem_ofPred_eq ▸ hx.2]⟩, hx.1.2⟩
  have hm' : MapsTo (fun x : ℝ × ℂ => (2 * x.1 - 1, x.2)) (Icc 0 1 ×ˢ X ∩ {x | 1 / 2 ≤ x.1})
      (Icc 0 1 ×ˢ X) := fun x hx =>
    ⟨⟨by linarith [mem_ofPred_eq ▸ hx.2], by linarith [hx.1.1.2]⟩, hx.1.2⟩
  refine ⟨fun x => if x.1 ≤ 1 / 2 then H (2 * x.1, x.2) else H' (2 * x.1 - 1, x.2), ?_,
      fun z hz => ?_, fun z hz => ?_,
    fun x hx => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨t, z⟩ ⟨hz, hx⟩
      have : t = 1 / 2 := by
        have := frontier_le_subset_eq (f := fun x : ℝ × ℂ => x.1) (g := fun _ => (1 / 2 : ℝ))
            (by fun_prop) (by fun_prop) hx
        exact this
      subst this
      norm_num
      rw [h3 z hz.2, h2' z hz.2]
    · refine h1.comp (by fun_prop) fun x hx => hm ⟨hx.1, ?_⟩
      have := (isClosed_le (f := fun x : ℝ × ℂ => x.1) (g := fun _ => (1 / 2 : ℝ)) (by fun_prop)
          (by fun_prop)).closure_eq ▸ hx.2
      exact this
    · refine h1'.comp (by fun_prop) fun x hx => hm' ⟨hx.1, ?_⟩
      have : x ∈ closure {x : ℝ × ℂ | ¬ x.1 ≤ 1 / 2} := hx.2
      have h5 : {x : ℝ × ℂ | ¬ x.1 ≤ 1 / 2} ⊆ {x | 1 / 2 ≤ x.1} := fun x hx => (not_le.1 hx).le
      exact (isClosed_le (by fun_prop) (by fun_prop)).closure_subset_iff.2 h5 this
  · simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ite_true]; simpa using h2 z hz
  · simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ite_false]
    norm_num
    exact h3' z hz
  · dsimp only
    split_ifs with h5
    · exact h4 (hm ⟨hx, h5⟩)
    · exact h4' (hm' ⟨hx, (not_le.1 h5).le⟩)

lemma comp_left (h : Htp X T f g) {u : ℂ → ℂ} (hu : ContinuousOn u T) (hm : MapsTo u T T') :
    Htp X T' (fun z => u (f z)) (fun z => u (g z)) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨fun x => u (H x), hu.comp h1 h4, fun z hz => by simp only [h2 z hz], fun z hz => by simp
      only [h3 z hz], hm.comp h4⟩

lemma comp_right (h : Htp X T f g) {u : ℂ → ℂ} (hu : ContinuousOn u X') (hm : MapsTo u X' X) :
    Htp X' T (fun z => f (u z)) (fun z => g (u z)) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have hm' : MapsTo (fun x : ℝ × ℂ => (x.1, u x.2)) (Icc 0 1 ×ˢ X') (Icc 0 1 ×ˢ X) :=
      fun x hx => ⟨hx.1, hm hx.2⟩
  exact ⟨fun x => H (x.1, u x.2), h1.comp (continuousOn_fst.prodMk (hu.comp continuousOn_snd fun x
      hx => hx.2)) hm',
    fun z hz => h2 _ (hm hz), fun z hz => h3 _ (hm hz), h4.comp hm'⟩

lemma congr (h : Htp X T f g) {f' g' : ℂ → ℂ} (hf : ∀ z ∈ X, f' z = f z) (hg : ∀ z ∈ X, g' z =
    g z) : Htp X T f' g' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact ⟨H, h1, fun z hz => (h2 z hz).trans (hf z hz).symm, fun z hz => (h3 z hz).trans (hg z
      hz).symm, h4⟩

lemma mono (h : Htp X T f g) (hX : X' ⊆ X) (hT : T ⊆ T') : Htp X' T' f g := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  have := prod_mono_right (s := Icc (0 : ℝ) 1) hX
  exact ⟨H, h1.mono this, fun z hz => h2 z (hX hz), fun z hz => h3 z (hX hz), fun x hx => hT (h4
      (this hx))⟩

lemma contOn_right (h : Htp X T f g) : ContinuousOn g X := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact (h1.comp (f := fun z : ℂ => ((1 : ℝ), z)) (by fun_prop) fun z hz => ⟨by simp,
      hz⟩).congr fun z hz => (h3 z hz).symm

lemma maps_right (h : Htp X T f g) : MapsTo g X T := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  exact fun z hz => h3 z hz ▸ h4 ⟨by simp, hz⟩

lemma contOn_left (h : Htp X T f g) : ContinuousOn f X := h.symm.contOn_right

end Htp

/-- Lifting a homotopy through the squaring map. -/
lemma lift_sq {A : Set ℂ} {g : ℝ × ℂ → ℂ} (hg : ContinuousOn g (Icc 0 1 ×ˢ A)) (h0 : ∀ x ∈ Icc (0
    : ℝ) 1 ×ˢ A, g x ≠ 0)
    {r₀ : ℂ → ℂ} (hr : ContinuousOn r₀ A) (hr0 : ∀ z ∈ A, r₀ z ^ 2 = g (0, z)) :
    ∃ r : ℝ × ℂ → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧ (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ A, r x ^ 2 = g x)
        ∧ ∀ z ∈ A, r (0, z) = r₀ z := by
  have cov := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  let H : C(unitInterval × A, {x : ℂ // x ≠ 0}) := ⟨fun x => ⟨g (x.1.val, x.2.val),
      h0 _ ⟨x.1.property,
      x.2.property⟩⟩,
    Continuous.subtype_mk (hg.comp_continuous (by fun_prop) fun x => ⟨x.1.property,
        x.2.property⟩) _⟩
  have hrne : ∀ z ∈ A, r₀ z ≠ 0 := fun z hz h => h0 (0, z) ⟨z0, hz⟩ (by rw [← hr0 z hz, h]; ring)
  let f : C(A, {x : ℂ // x ≠ 0}) := ⟨fun a => ⟨r₀ a.val, hrne _ a.property⟩, Continuous.subtype_mk
      (hr.comp_continuous (by fun_prop) fun x => x.property) _⟩
  have H0 : ∀ a, H (0, a) = (fun x : {x : ℂ // x ≠ 0} ↦ (⟨x ^ 2, pow_ne_zero 2 x.property⟩
      : {x : ℂ // x ≠ 0})) (f a) := fun a =>
    Subtype.ext (hr0 _ a.property).symm
  set L := cov.liftHomotopy H f H0
  have L1 := cov.liftHomotopy_lifts H f H0
  have L2 := cov.liftHomotopy_zero H f H0
  classical
  refine ⟨fun x => if h : x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ A then (L (⟨x.1, h.1⟩, ⟨x.2,
      h.2⟩)).val else 0, ?_, fun x hx => ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : (Icc (0 : ℝ) 1 ×ˢ A : Set (ℝ × ℂ)) => (L (⟨x.val.1,
        x.property.1⟩, ⟨x.val.2,
        x.property.2⟩)).val := by fun_prop
    convert this with x
    simp only [Set.domRestrict_apply]
    rw [dite_eq_left (show x.val.1 ∈ Icc (0 : ℝ) 1 ∧ x.val.2 ∈ A from x.property)]
  · have h1 := congrArg Subtype.val (congrFun L1 (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩))
    simp only
    rw [dite_eq_left (show x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ A from hx)]
    exact h1
  · have h1 := congrArg Subtype.val (L2 ⟨z, hz⟩)
    simp only
    rw [dite_eq_left (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ z ∈ A from ⟨z0, hz⟩)]
    exact h1

/-- Two roots of one family that agree at time `0` agree. -/
lemma root_unique {A : Set ℂ} {r r' : ℝ × ℂ → ℂ} (hr : ContinuousOn r (Icc 0 1 ×ˢ A))
    (hr' : ContinuousOn r' (Icc 0 1 ×ˢ A))
    (h : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ A, r x ^ 2 = r' x ^ 2) (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ A, r' x ≠ 0)
    {z : ℂ} (hz : z ∈ A) (e : r (0, z) = r' (0, z)) : ∀ t ∈ Icc (0 : ℝ) 1, r (t, z) = r' (t, z) :=
        by
  intro t ht
  have hc : ∀ {q : ℝ × ℂ → ℂ}, ContinuousOn q (Icc 0 1 ×ˢ A) → ContinuousOn (fun t : ℝ => q (t,
      z)) (Icc 0 1) := fun hq =>
    hq.comp (by fun_prop) fun t ht => ⟨ht, hz⟩
  exact isPreconnected_Icc.eq_of_sq_eq (hc hr) (hc hr') (fun t ht => h (t, z) ⟨ht, hz⟩)
    (fun {t} ht => h0 (t, z) ⟨ht, hz⟩) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) e ht

/-! ## 2. Motions of finitely many points -/

section Motion
variable {E : Type*} [TopologicalSpace E] {m : ℕ}

/-- A family of homeomorphisms `Θ_b` of the plane, with inverses `Θ'_b`, jointly continuous, equal
to the identity near `∞`. -/
structure Mot (Θ Θ' : E × ℂ → ℂ) : Prop where
  cont : Continuous Θ
  cont' : Continuous Θ'
  left : ∀ b z, Θ' (b, Θ (b, z)) = z
  right : ∀ b z, Θ (b, Θ' (b, z)) = z
  far : ∃ R : ℝ, ∀ b z, R ≤ ‖z‖ → Θ (b, z) = z

lemma Mot.comp {Θ Θ' Ψ Ψ' : E × ℂ → ℂ} (h : Mot Θ Θ') (k : Mot Ψ Ψ') :
    Mot (fun x => Ψ (x.1, Θ x)) (fun x => Θ' (x.1, Ψ' x)) := by
  obtain ⟨R, hR⟩ := h.far
  obtain ⟨R', hR'⟩ := k.far
  exact ⟨k.cont.comp (continuous_fst.prodMk h.cont), h.cont'.comp (continuous_fst.prodMk k.cont'),
    fun b z => by simp only [k.left, h.left], fun b z => by simp only [k.right, h.right],
    max R R', fun b z hz => by simp only; rw [hR b z ((le_max_left _ _).trans hz),
        hR' b z ((le_max_right _ _).trans hz)]⟩

/-- A small perturbation of the identity, depending on a parameter. -/
lemma mot_of_lipschitz {g : E × ℂ → ℂ} (hg : Continuous g) (hl : ∀ b z w, ‖g (b, z) - g (b,
    w)‖ ≤ 1 / 2 * ‖z - w‖) {R : ℝ}
    (hR : ∀ b z, R ≤ ‖z‖ → g (b, z) = 0) : ∃ Θ', Mot (fun x : E × ℂ => x.2 + g x) Θ' := by
  have hap : ∀ b, ApproximatesLinearOn (fun z => z + g (b, z)) ((ContinuousLinearEquiv.refl ℂ ℂ :
      ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ) univ (1 / 2 : NNReal) := by
    intro b z _ w _
    have := hl b z w
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id]
    rw [show z + g (b, z) - (w + g (b, w)) - (z - w) = g (b, z) - g (b, w) by ring]
    simpa using this
  have hsurj : ∀ b, Function.Surjective fun z => z + g (b, z) := fun b => (hap b).surjective
      (Or.inr (by
    have h1 : ‖((ContinuousLinearEquiv.refl ℂ ℂ).symm : ℂ →L[ℂ] ℂ)‖₊ = 1 := by
      simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
      exact nnNorm_one
    rw [h1, inv_one, ← NNReal.coe_lt_coe]; push_cast; norm_num))
  have hanti : ∀ b z w, ‖z - w‖ ≤ 2 * ‖(z + g (b, z)) - (w + g (b, w))‖ := fun b z w => by
    have h1 := hl b z w
    have h2 : ‖z - w‖ ≤ ‖(z + g (b, z)) - (w + g (b, w))‖ + ‖g (b, z) - g (b, w)‖ := by
      have := norm_sub_le ((z + g (b, z)) - (w + g (b, w))) (g (b, z) - g (b, w))
      rwa [show (z + g (b, z)) - (w + g (b, w)) - (g (b, z) - g (b, w)) = z - w by ring] at this
    linarith
  choose Θ' hΘ' using fun x : E × ℂ => hsurj x.1 x.2
  simp only at hΘ'
  refine ⟨Θ', by fun_prop, ?_, fun b z => ?_, fun b z => hΘ' (b, z), R, fun b z hz => by simp [hR
      b z hz]⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨b, w⟩
    have h1 : Tendsto (fun x : E × ℂ => 2 * ‖(x.2 - (Θ' (b, w) + g (x.1, Θ' (b, w))))‖) (𝓝 (b, w))
        (𝓝 0) := by
      have : Continuous fun x : E × ℂ => 2 * ‖(x.2 - (Θ' (b, w) + g (x.1, Θ' (b, w))))‖ :=
          by fun_prop
      have h2 := this.tendsto (b, w)
      simp only [hΘ' (b, w), sub_self, norm_zero, mul_zero] at h2
      exact h2
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h1
    have := hanti x.1 (Θ' x) (Θ' (b, w))
    rwa [hΘ' x] at this
  · have h1 := hanti b (Θ' (b, z + g (b, z))) z
    rw [hΘ' (b, z + g (b, z))] at h1
    simp only [sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- a tent of height one and radius `ρ/2` about `y` -/
noncomputable def tent (ρ : ℝ) (y z : ℂ) : ℝ := max 0 (1 - 2 / ρ * ‖z - y‖)

lemma tent_lip {ρ : ℝ} (hρ : 0 < ρ) (y z w : ℂ) : |tent ρ y z - tent ρ y w| ≤ 2 / ρ * ‖z - w‖ := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), show (1 - 2 / ρ * ‖z - y‖)
      - (1 - 2 / ρ * ‖w - y‖) = 2 / ρ * (‖w - y‖ - ‖z - y‖) by ring, abs_mul,
    abs_of_pos (by positivity)]
  gcongr
  have := abs_norm_sub_norm_le (w - y) (z - y)
  rwa [show w - y - (z - y) = -(z - w) by ring, norm_neg] at this

lemma tent_self (ρ : ℝ) (y : ℂ) : tent ρ y y = 1 := by simp [tent]

lemma tent_far {ρ : ℝ} (hρ : 0 < ρ) {y z : ℂ} (h : ρ ≤ ‖z - y‖) : tent ρ y z = 0 := by
  unfold tent
  refine max_eq_left ?_
  have : 2 / ρ * ρ ≤ 2 / ρ * ‖z - y‖ := by gcongr
  rw [div_mul_cancel₀ _ hρ.ne'] at this
  linarith

/-- One short step of a motion. -/
lemma mot_step {y y' : E → Fin m → ℂ} (hy : Continuous y) (hy' : Continuous y') {ρ R : ℝ}
    (hρ : 0 < ρ)
    (hsep : ∀ b k l, k ≠ l → ρ ≤ ‖y b k - y b l‖) (hR : ∀ b k, ‖y b k‖ ≤ R)
    (hd : ∀ b k, ‖y' b k - y b k‖ ≤ ρ / (4 * (m + 1))) :
    ∃ Θ Θ' : E × ℂ → ℂ, Mot Θ Θ' ∧ (∀ b k, Θ (b, y b k) = y' b k) ∧ ∀ b, y b = y' b → ∀ z, Θ (b,
        z) = z := by
  set g : E × ℂ → ℂ := fun x => ∑ k, (tent ρ (y x.1 k) x.2 : ℂ) * (y' x.1 k - y x.1 k) with hgdef
  have hgc : Continuous g := by
    unfold g tent
    fun_prop
  obtain ⟨Θ', h⟩ := mot_of_lipschitz hgc (R := R + ρ) (fun b z w => by
    simp only [hgdef, ← Finset.sum_sub_distrib, ← sub_mul]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ k ∈ Finset.univ, ‖((tent ρ (y b k) z : ℂ) - (tent ρ (y b k) w : ℂ)) * (y' b k - y b
        k)‖ ≤
        2 / ρ * ‖z - w‖ * (ρ / (4 * (m + 1))) := fun k _ => by
      rw [norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      have := tent_lip hρ (y b k) z w
      have := hd b k
      gcongr
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : (m : ℝ) * (2 / ρ * ‖z - w‖ * (ρ / (4 * (m + 1)))) = (m / (m + 1)) * (1 / 2 * ‖z - w‖)
        := by
      field_simp; ring
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith) (fun b z hz => by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tent_far hρ, ofReal_zero, zero_mul]
    have := norm_sub_norm_le z (y b k)
    have := hR b k
    linarith)
  refine ⟨_, Θ', h, fun b k => ?_, fun b hb z => ?_⟩
  · simp only [hgdef]
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [tent_far hρ (hsep b k l hl.symm),
        ofReal_zero, zero_mul]) (by simp)]
    rw [tent_self]; push_cast; ring
  · simp only [hgdef, hb, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Isotopy extension for finitely many points**, with parameters in a convex set: here the
parameter space is a real normed
space and the motion factors through a compact set. -/
lemma motion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {y : F → Fin m → ℂ}
    (hy : Continuous y)
    (hinj : ∀ b, Function.Injective (y b)) {C : Set F} (hC : IsCompact C) (hCc : Convex ℝ C)
        {b₀ : F} (hb₀ : b₀ ∈ C) {q : F → F} (hq : Continuous q)
    (hqC : ∀ b, q b ∈ C) (hq1 : ∀ b ∈ C, q b = b) :
    ∃ Θ Θ' : F × ℂ → ℂ, Mot Θ Θ' ∧ (∀ b ∈ C, ∀ k, Θ (b, y b₀ k) = y b k) ∧ ∀ z, Θ (b₀, z) = z := by
  -- uniform separation, bound and continuity
  obtain ⟨ρ, hρ, hsep⟩ : ∃ ρ > 0, ∀ b ∈ C, ∀ k l, k ≠ l → ρ ≤ ‖y b k - y b l‖ := by
    have : ∀ k l : Fin m, ∃ ρ > 0, k ≠ l → ∀ b ∈ C, ρ ≤ ‖y b k - y b l‖ := by
      intro k l
      by_cases hkl : k = l
      · exact ⟨1, one_pos, fun h => absurd hkl h⟩
      · obtain ⟨b1, hb1, hmin⟩ := hC.exists_isMinOn ⟨b₀, hb₀⟩ (f := fun b => ‖y b k - y b l‖)
          (by fun_prop)
        exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => hkl (hinj b1 h)), fun _ b hb => hmin hb⟩
    choose r hr hr' using this
    by_cases hm : Nonempty (Fin m)
    · obtain ⟨x, -, hx⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m × Fin m))
        (fun x => r x.1 x.2) Finset.univ_nonempty
      exact ⟨r x.1 x.2, hr _ _, fun b hb k l hkl => (hx (k, l) (Finset.mem_univ _)).trans (hr' k l
          hkl b hb)⟩
    · exact ⟨1, one_pos, fun b hb k => absurd ⟨k⟩ hm⟩
  obtain ⟨R, hR⟩ : ∃ R, ∀ b ∈ C, ∀ k, ‖y b k‖ ≤ R := by
    obtain ⟨R, hR⟩ := (hC.image hy).isBounded.exists_norm_le
    exact ⟨R, fun b hb k => (norm_le_pi_norm (y b) k).trans (hR _ ⟨b, hb, rfl⟩)⟩
  have hu := hC.uniformContinuousOn_of_continuous hy.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (ρ / (4 * (m + 1))) (by positivity)
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ hb₀)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  -- the intermediate points
  let e : ℕ → F → F := fun j b => b₀ + ((j / n : ℝ)) • (q b - b₀)
  have hec : ∀ j, Continuous (e j) := fun j => by unfold e; fun_prop
  have heC : ∀ j ≤ n, ∀ b, e j b ∈ C := fun j hj b => by
    have h1 : (j / n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j / n := by positivity
    have := hCc hb₀ (hqC b) (sub_nonneg.2 h1) h2 (by ring)
    convert this using 1
    simp only [e]; module
  have key : ∀ j ≤ n, ∃ Θ Θ' : F × ℂ → ℂ, Mot Θ Θ' ∧ (∀ b k, Θ (b, y b₀ k) = y (e j b) k) ∧ ∀ z,
      Θ (b₀, z) = z := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨fun x => x.2, fun x => x.2, ⟨by fun_prop, by fun_prop,
        fun _ _ => rfl, fun _ _ => rfl, 0, fun _ _ _ => rfl⟩,
        fun b k => by simp [e], fun _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨Θ, Θ', h1, h2, h3⟩ := ih (by omega)
      obtain ⟨Ψ, Ψ', k1, k2, k3⟩ := mot_step (y := fun b => y (e j b)) (y' := fun b => y (e (j +
          1) b)) (hy.comp (hec _)) (hy.comp (hec _)) hρ
        (fun b => hsep _ (heC j (by omega) b)) (fun b => hR _ (heC j (by omega) b)) (fun b k => by
          have := hδ' _ (heC (j + 1) hj b) _ (heC j (by omega) b) (by
            rw [dist_eq_norm]
            have : e (j + 1) b - e j b = (1 / n : ℝ) • (q b - b₀) := by
              simp only [e]; push_cast; module
            rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
            have h4 := norm_sub_le (q b) b₀
            have h5 := hB _ (hqC b); have h6 := hB _ hb₀
            calc 1 / (n : ℝ) * ‖q b - b₀‖ ≤ 1 / n * (2 * B) := by gcongr; linarith
              _ < δ := by rw [div_lt_iff₀ hδ] at hn; rw [one_div, inv_mul_lt_iff₀ hn0]; exact hn)
          rw [dist_eq_norm] at this
          exact (norm_le_pi_norm (y (e (j + 1) b) - y (e j b)) k).trans this.le)
      refine ⟨_, _, h1.comp k1, fun b k => by simp only [h2, k2], fun z => ?_⟩
      simp only [h3]
      refine k3 b₀ ?_ z
      simp [e, hq1 b₀ hb₀]
  obtain ⟨Θ, Θ', h1, h2, h3⟩ := key n le_rfl
  refine ⟨Θ, Θ', h1, fun b hb k => ?_, h3⟩
  rw [h2]; congr 1
  simp [e, hq1 b hb, div_self hn0.ne']

end Motion

/-! ## 3. Accepted facts on plane topology, and the homotopies they give -/

/-- PROVED (`PlaneRest.diskChart`; Riemann mapping theorem, e.g. Ahlfors, *Complex Analysis*, Ch.
6, Thm 1, with Ch. 4, 4.2: a bounded open
connected set with connected complement is simply connected). A disk is homeomorphic to the plane,
with the image of `0`
prescribed. -/
def DiskChart : Prop := ∀ V : Set ℂ, Funnel.IsDisk V → Bornology.IsBounded V → ∀ x ∈ V,
  ∃ β : OpenPartialHomeomorph ℂ ℂ, β.source = univ ∧ β.target = V ∧ β 0 = x

/-- The full continuum `K` is collapsed to its point `x` inside the open set `O`: `π` maps `ℂ \ K`
homeomorphically onto
`ℂ \ {x}`, with inverse `σ`; both are the identity off the closed disk `β (closedBall 0 R)`, which
lies in the open disk
`β ℂ ⊆ O`; the end of `K` corresponds to the end of `x`. -/
structure Collapse (K O : Set ℂ) (x : ℂ) (β : OpenPartialHomeomorph ℂ ℂ) (R : ℝ) (π σ : ℂ → ℂ)
    : Prop where
  source : β.source = univ
  target : β.target ⊆ O
  base : β 0 = x
  inner : x ∈ K
  R_pos : 0 < R
  core : K ⊆ β '' ball 0 R
  cont : ContinuousOn π Kᶜ
  maps : ∀ z, z ∉ K → π z ≠ x
  cont' : ContinuousOn σ {x}ᶜ
  maps' : ∀ z, z ≠ x → σ z ∉ K
  left : ∀ z, z ∉ K → σ (π z) = z
  right : ∀ z, z ≠ x → π (σ z) = z
  off : ∀ z, z ∉ β '' closedBall 0 R → π z = z
  off' : ∀ z, z ∉ β '' closedBall 0 R → σ z = z
  toward : ∀ U, IsOpen U → x ∈ U → ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ w ∈ W, w ∉ K → π w ∈ U
  toward' : ∀ U, IsOpen U → K ⊆ U → ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ w ∈ W, w ≠ x → σ w ∈ U

/-- PROVED (`PlaneRest.collapseFact`; textbook): a full continuum `K` has arbitrarily small disk
neighborhoods `V`, and `V \ K` is an annulus with `K` at
one end, so `K` can be collapsed inside `V` to any of its points. (Riemann map of the complement
of `K` in the sphere,
together with the Riemann map of the disk `V` bounded by an equipotential of `K`, which extends to
the analytic boundary
curve; see [McM94, Theorem 5.2] or Milnor, *Dynamics in one complex variable*, Section 17.) -/
def CollapseFact : Prop := ∀ (K O : Set ℂ) (x : ℂ), IsCompact K → IsConnected K → IsPreconnected
    Kᶜ → x ∈ K → IsOpen O → K ⊆ O →
  ∃ β R π σ, Collapse K O x β R π σ

/-- Two maps `ℂ \ {0} → ℂ \ {y}` that are the identity near `∞` are homotopic, with the homotopy
the identity near `∞`. -/
lemma loc_plane {R : ℝ} (hR : 0 < R) {y : ℂ} {A B : ℂ → ℂ} (hA : ContinuousOn A {0}ᶜ)
    (hB : ContinuousOn B {0}ᶜ)
    (hAy : ∀ z, z ≠ 0 → A z ≠ y) (hBy : ∀ z, z ≠ 0 → B z ≠ y) (hAR : ∀ z, R ≤ ‖z‖ → A z = z)
        (hBR : ∀ z, R ≤ ‖z‖ → B z = z) :
    ∃ H : ℝ × ℂ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ {0}ᶜ) ∧ (∀ z ≠ 0, H (0, z) = A z) ∧ (∀ z ≠ 0,
        H (1, z) = B z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ≠ 0, H (t, z) ≠ y) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, R ≤ ‖z‖ → H (t, z)
          = z := by
  set q : ℂ → ℂ := fun w => (A w - y) / (B w - y) with hq
  have hBy' : ∀ z, z ≠ 0 → B z - y ≠ 0 := fun z hz => sub_ne_zero.2 (hBy z hz)
  have hqc : ContinuousOn q {0}ᶜ := (hA.sub continuousOn_const).div (hB.sub continuousOn_const) hBy'
  have hq1 : ∀ z, R ≤ ‖z‖ → q z = 1 := fun z hz => by
    have h0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have := hBy' z h0
    simp only [hq]; rw [hAR z hz]; rw [hBR z hz] at this ⊢; exact div_self this
  have hq0 : ∀ z, z ≠ 0 → q z ≠ 0 := fun z hz => div_ne_zero (sub_ne_zero.2 (hAy z hz)) (hBy' z hz)
  set H : ℝ × ℂ → ℂ := fun x => if x.1 < 1 then y + (B x.2 - y) * q (x.2 / ((1 - x.1 : ℝ) : ℂ))
      else B x.2 with hH
  have hfar : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, R * (1 - t) < ‖z‖ → H (t, z) = B z := by
    intro t ht z hz
    simp only [hH]
    split_ifs with h1
    · have h2 : (0 : ℝ) < 1 - t := by linarith
      rw [hq1 _ (by rw [norm_div, norm_real, Real.norm_of_nonneg h2.le, le_div_iff₀ h2]; exact
          hz.le)]; ring
    · rfl
  refine ⟨H, ?_, fun z hz => ?_, fun z hz => by simp [hH], fun t ht z hz => ?_, fun t ht z hz => ?_⟩
  · rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hz' : z ≠ 0 := hz
    have hB1 : ContinuousAt B z := hB.continuousAt (isOpen_compl_singleton.mem_nhds hz')
    have hBat : ContinuousAt (fun x : ℝ × ℂ => B x.2) (t, z) := hB1.comp_of_eq continuousAt_snd rfl
    rcases ht.2.lt_or_eq with h1 | h1
    · have h2 : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - t : ℝ) ≠ 0)
      have h3 : z / ((1 - t : ℝ) : ℂ) ≠ 0 := div_ne_zero hz' h2
      have hq2 : ContinuousAt q (z / ((1 - t : ℝ) : ℂ)) := hqc.continuousAt
          (isOpen_compl_singleton.mem_nhds h3)
      have h40 : ContinuousAt (fun x : ℝ × ℂ => x.2 / ((1 - x.1 : ℝ) : ℂ)) (t, z) :=
        ContinuousAt.div₀ (f := fun x : ℝ × ℂ => x.2) (g := fun x : ℝ × ℂ => ((1 - x.1 : ℝ) : ℂ))
            (by fun_prop) (by fun_prop) h2
      have h4 : ContinuousAt (fun x : ℝ × ℂ => q (x.2 / ((1 - x.1 : ℝ) : ℂ))) (t, z) := by
        have := ContinuousAt.comp (x := (t, z)) (f := fun x : ℝ × ℂ => x.2 / ((1 - x.1 : ℝ) : ℂ))
            (g := q) hq2 h40
        exact this
      have h5 : ContinuousAt (fun x : ℝ × ℂ => y + (B x.2 - y) * q (x.2 / ((1 - x.1 : ℝ) : ℂ)))
          (t, z) :=
        continuousAt_const.add ((hBat.sub continuousAt_const).mul h4)
      refine (h5.congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (show (t, z)
          ∈ {x : ℝ × ℂ | x.1 < 1} from h1)] with x hx
      simp only [hH]; rw [ite_eq_left (show x.1 < 1 from hx)]
    · subst h1
      have hev : ∀ᶠ x : ℝ × ℂ in 𝓝[Icc 0 1 ×ˢ {0}ᶜ] (1, z), H x = B x.2 := by
        have h6 : IsOpen {x : ℝ × ℂ | R * (1 - x.1) < ‖x.2‖} := isOpen_lt (by fun_prop)
            (by fun_prop)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h6.mem_nhds (show R * (1 - 1)
            < ‖z‖ by simpa using hz')), self_mem_nhdsWithin] with x hx hx'
        exact hfar x.1 hx'.1.1 x.2 hx
      exact hBat.continuousWithinAt.congr_of_eventuallyEq hev (by simp [hH])
  · have := hBy' z hz
    simp only [hH, zero_lt_one, ite_true, sub_zero, ofReal_one, div_one, hq]
    field_simp; ring
  · simp only [hH]
    split_ifs with h1
    · have h2 : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 - t : ℝ) ≠ 0)
      intro h
      have h3 : (B z - y) * q (z / ((1 - t : ℝ) : ℂ)) = 0 := by linear_combination h
      exact (mul_ne_zero (hBy' z hz) (hq0 _ (div_ne_zero hz h2))) h3
    · exact hBy z hz
  · rcases ht.1.eq_or_lt with h | h
    · subst h
      have h0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
      have := hBy' z h0
      have e : H (0, z) = A z := by
        simp only [hH, zero_lt_one, ite_true, sub_zero, ofReal_one, div_one, hq]
        field_simp; ring
      rw [e, hAR z hz]
    · rw [hfar t ht.1 z (by nlinarith), hBR z hz]

/-! ### Gluing maps that are the identity off compact subsets of disjoint open sets -/

open Classical in
/-- the map equal to `h i` on `V i`, `i < p`, and to the identity elsewhere -/
noncomputable def gl (p : ℕ) (V : ℕ → Set ℂ) (h : ℕ → ℂ → ℂ) (w : ℂ) : ℂ :=
  if H : ∃ i < p, w ∈ V i then h H.choose w else w

section Glue
variable {p : ℕ} {V : ℕ → Set ℂ}

lemma gl_mem (hd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (V i) (V j)) {h : ℕ → ℂ → ℂ} {i : ℕ}
    (hi : i < p) {w : ℂ} (hw : w ∈ V i) :
    gl p V h w = h i w := by
  have H : ∃ i < p, w ∈ V i := ⟨i, hi, hw⟩
  unfold gl
  rw [dite_eq_left H]
  have e : H.choose = i := by
    by_contra h1
    exact disjoint_left.1 (hd _ H.choose_spec.1 i hi h1) H.choose_spec.2 hw
  rw [e]

lemma gl_notMem {h : ℕ → ℂ → ℂ} {w : ℂ} (hw : ∀ i < p, w ∉ V i) : gl p V h w = w := by
  unfold gl
  rw [dite_eq_right]
  rintro ⟨i, hi, h1⟩; exact hw i hi h1

lemma gl_cont (hd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (V i) (V j)) (hV : ∀ i < p, IsOpen (V i))
    {C : ℕ → Set ℂ}
    (hC : ∀ i < p, IsClosed (C i)) (hCV : ∀ i < p, C i ⊆ V i) {h : ℕ → ℝ × ℂ → ℂ} {I : Set ℝ}
        {X : Set ℂ}
    (hh : ∀ i < p, ContinuousOn (h i) (I ×ˢ (X ∩ V i))) (hoff : ∀ i < p, ∀ t ∈ I, ∀ w ∈ V i,
        w ∉ C i → h i (t, w) = w) :
    ContinuousOn (fun x : ℝ × ℂ => gl p V (fun i w => h i (x.1, w)) x.2) (I ×ˢ X) := by
  rintro ⟨t, w⟩ ⟨ht, hw⟩
  by_cases H : ∃ i < p, w ∈ V i
  · obtain ⟨i, hi, hwi⟩ := H
    have ho : IsOpen {x : ℝ × ℂ | x.2 ∈ V i} := (hV i hi).preimage continuous_snd
    have h1 : ContinuousWithinAt (h i) (I ×ˢ X) (t, w) :=
      (hh i hi (t, w) ⟨ht, hw, hwi⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hwi)]
            with x h1 h2
        exact ⟨h1.1, h1.2, h2⟩)
    refine h1.congr_of_eventuallyEq ?_ (gl_mem hd hi hwi)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hwi)] with x hx
    exact gl_mem hd hi hx
  · push Not at H
    have ho : IsOpen {x : ℝ × ℂ | x.2 ∈ (⋃ i ∈ Finset.range p, C i)ᶜ} :=
      (isClosed_biUnion_finset fun i hi => hC i (Finset.mem_range.1 hi)).isOpen_compl.preimage
          continuous_snd
    have hwC : w ∈ (⋃ i ∈ Finset.range p, C i)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists, Finset.mem_range]
      exact fun i hi h1 => H i hi (hCV i hi h1)
    refine (continuousAt_snd.continuousWithinAt (s := I ×ˢ X) (x := (t, w))).congr_of_eventuallyEq
        ?_ (gl_notMem H)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hwC)] with x h1 h2
    by_cases H' : ∃ i < p, x.2 ∈ V i
    · obtain ⟨i, hi, hxi⟩ := H'
      rw [gl_mem hd hi hxi]
      refine hoff i hi _ h1.1 _ hxi fun h3 => ?_
      have h2' : x.2 ∉ ⋃ i ∈ Finset.range p, C i := h2
      simp only [mem_iUnion, not_exists, Finset.mem_range] at h2'
      exact h2' i hi h3
    · push Not at H'
      exact gl_notMem H'

/-- One map is a constant family. -/
lemma gl_cont' (hd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (V i) (V j)) (hV : ∀ i < p, IsOpen (V i))
    {C : ℕ → Set ℂ}
    (hC : ∀ i < p, IsClosed (C i)) (hCV : ∀ i < p, C i ⊆ V i) {h : ℕ → ℂ → ℂ} {X : Set ℂ}
    (hh : ∀ i < p, ContinuousOn (h i) (X ∩ V i)) (hoff : ∀ i < p, ∀ w ∈ V i, w ∉ C i → h i w = w) :
    ContinuousOn (gl p V h) X := by
  have := gl_cont hd hV hC hCV (h := fun i x => h i x.2) (I := {0}) (X := X)
    (fun i hi => (hh i hi).comp continuousOn_snd fun x hx => hx.2) (fun i hi t _ => hoff i hi)
  exact this.comp (f := fun w : ℂ => ((0 : ℝ), w)) (by fun_prop) fun w hw => ⟨rfl, hw⟩

end Glue

/-- Transport to a disk by a chart. -/
lemma loc_chart {β : OpenPartialHomeomorph ℂ ℂ} (hs : β.source = univ) {R : ℝ} (hR : 0 < R)
    {y : ℂ} (hy : y ∈ β.target) {A B : ℂ → ℂ}
    (hA : ContinuousOn A (β.target \ {β 0})) (hB : ContinuousOn B (β.target \ {β 0}))
    (hAm : ∀ w ∈ β.target, w ≠ β 0 → A w ∈ β.target ∧ A w ≠ y) (hBm : ∀ w ∈ β.target,
        w ≠ β 0 → B w ∈ β.target ∧ B w ≠ y)
    (hAR : ∀ w ∈ β.target, w ∉ β '' closedBall 0 R → A w = w) (hBR : ∀ w ∈ β.target,
        w ∉ β '' closedBall 0 R → B w = w) :
    ∃ H : ℝ × ℂ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ (β.target \ {β 0})) ∧ (∀ w ∈ β.target,
        w ≠ β 0 → H (0, w) = A w) ∧
      (∀ w ∈ β.target, w ≠ β 0 → H (1, w) = B w) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ β.target, w ≠ β 0 → H (t, w) ∈ β.target ∧ H (t, w) ≠ y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ β.target, w ∉ β '' closedBall 0 (R + 1) → H (t, w) = w := by
  have hbs : ∀ u, u ∈ β.source := fun u => hs ▸ mem_univ u
  have hbt : ∀ u, β u ∈ β.target := fun u => β.map_source (hbs u)
  have hbc : Continuous β := continuousOn_univ.1 (hs ▸ β.continuousOn)
  have hbi : ∀ u, β.symm (β u) = u := fun u => β.left_inv (hbs u)
  have hinj : ∀ {u v}, β u = β v → u = v := fun {u v} h => by rw [← hbi u, h, hbi]
  have hsne : ∀ w ∈ β.target, w ≠ β 0 → β.symm w ≠ 0 := fun w hw h h1 => h (by rw [← h1,
      β.right_inv hw])
  -- the maps in the chart
  have hc : ∀ {A : ℂ → ℂ}, ContinuousOn A (β.target \ {β 0}) → (∀ w ∈ β.target, w ≠ β 0 → A w ∈
      β.target ∧ A w ≠ y) →
      ContinuousOn (fun u => β.symm (A (β u))) {0}ᶜ := fun hA hAm =>
    β.continuousOn_symm.comp (hA.comp hbc.continuousOn fun u hu => ⟨hbt u, fun h => hu (hinj h)⟩)
      fun u hu => (hAm _ (hbt u) fun h => hu (hinj h)).1
  have hn : ∀ {A : ℂ → ℂ}, (∀ w ∈ β.target, w ≠ β 0 → A w ∈ β.target ∧ A w ≠ y) → ∀ u,
      u ≠ 0 → β.symm (A (β u)) ≠ β.symm y :=
    fun hAm u hu h => by
      have h1 := hAm _ (hbt u) fun h => hu (hinj h)
      exact h1.2 (β.symm.injOn h1.1 hy h)
  have hf : ∀ {A : ℂ → ℂ}, (∀ w ∈ β.target, w ∉ β '' closedBall 0 R → A w = w) → ∀ u,
      R + 1 ≤ ‖u‖ → β.symm (A (β u)) = u :=
    fun hAR u hu => by
      rw [hAR _ (hbt u), hbi]
      rintro ⟨v, hv, h⟩
      rw [hinj h, mem_closedBall_zero_iff] at hv; linarith
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := loc_plane (by linarith : 0 < R + 1) (y := β.symm y)
      (hc hA hAm) (hc hB hBm) (hn hAm) (hn hBm)
    (hf hAR) (hf hBR)
  refine ⟨fun x => β (H (x.1, β.symm x.2)), ?_, fun w hw h => ?_, fun w hw h => ?_,
      fun t ht w hw h => ⟨hbt _, fun h6 => ?_⟩,
    fun t ht w hw h => ?_⟩
  · refine hbc.comp_continuousOn (h1.comp (continuousOn_fst.prodMk (β.continuousOn_symm.comp
      continuousOn_snd fun x hx => hx.2.1)) ?_)
    exact fun x hx => ⟨hx.1, hsne _ hx.2.1 hx.2.2⟩
  · simp only [h2 _ (hsne w hw h), β.right_inv hw, β.right_inv (hAm w hw h).1]
  · simp only [h3 _ (hsne w hw h), β.right_inv hw, β.right_inv (hBm w hw h).1]
  · refine h4 t ht _ (hsne w hw h) ?_
    rw [← h6, hbi]
  · have : R + 1 ≤ ‖β.symm w‖ := by
      by_contra! h6
      exact h ⟨β.symm w, by rw [mem_closedBall_zero_iff]; exact h6.le, β.right_inv hw⟩
    simp only [h5 t ht _ this, β.right_inv hw]

/-! ### Collapsing finitely many disjoint continua at once -/

/-- `⋃_{i < p} K i` -/
def un (p : ℕ) (K : ℕ → Set ℂ) : Set ℂ := {w | ∃ i < p, w ∈ K i}

/-- `{x 0, …, x (p-1)}` -/
def pt (p : ℕ) (x : ℕ → ℂ) : Set ℂ := {w | ∃ i < p, w = x i}

/-- `h : X → Y` is a homeomorphism. -/
def HomeoOn (X Y : Set ℂ) (h : ℂ → ℂ) : Prop :=
  ContinuousOn h X ∧ MapsTo h X Y ∧ ∃ k : ℂ → ℂ, ContinuousOn k Y ∧ MapsTo k Y X ∧ (∀ z ∈ X,
      k (h z) = z) ∧ ∀ w ∈ Y, h (k w) = w

lemma HomeoOn.trans {X Y Z : Set ℂ} {h k : ℂ → ℂ} (H : HomeoOn X Y h) (H' : HomeoOn Y Z k)
    : HomeoOn X Z (fun z => k (h z)) := by
  obtain ⟨h1, h2, i, h3, h4, h5, h6⟩ := H
  obtain ⟨k1, k2, j, k3, k4, k5, k6⟩ := H'
  exact ⟨k1.comp h1 h2, k2.comp h2, fun w => i (j w), h3.comp k3 k4, h4.comp k4,
    fun z hz => by simp only [k5 _ (h2 hz), h5 z hz], fun w hw => by simp only [h6 _ (k4 hw),
        k6 w hw]⟩

/-- Disjoint disks around disjoint continua, with collapses. -/
structure Fam (p : ℕ) (K : ℕ → Set ℂ) (x : ℕ → ℂ) (β : ℕ → OpenPartialHomeomorph ℂ ℂ) (R : ℕ → ℝ)
    (π σ : ℕ → ℂ → ℂ) : Prop where
  col : ∀ i < p, Collapse (K i) (β i).target (x i) (β i) (R i) (π i) (σ i)
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (β i).target (β j).target

lemma exists_disj_nhds {p : ℕ} {K : ℕ → Set ℂ} (hK : ∀ i < p, IsCompact (K i)) (hd : ∀ i < p,
    ∀ j < p, i ≠ j → Disjoint (K i) (K j)) :
    ∃ O : ℕ → Set ℂ, (∀ i < p, IsOpen (O i) ∧ K i ⊆ O i) ∧ ∀ i < p, ∀ j < p, i ≠ j → Disjoint (O
        i) (O j) := by
  have : ∀ i j, ∃ U : Set ℂ × Set ℂ, i < p → j < p → i ≠ j → IsOpen U.1 ∧ IsOpen U.2 ∧ K i ⊆ U.1 ∧
      K j ⊆ U.2 ∧ Disjoint U.1 U.2 := by
    intro i j
    by_cases h : i < p ∧ j < p ∧ i ≠ j
    · obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := SeparatedNhds.of_isCompact_isCompact (hK i h.1)
        (hK j h.2.1) (hd i h.1 j h.2.1 h.2.2)
      exact ⟨(U, V), fun _ _ _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨(univ, univ), fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose U hU using this
  refine ⟨fun i => ⋂ j ∈ {j ∈ Finset.range p | j ≠ i}, (U i j).1 ∩ (U j i).2, fun i hi => ⟨?_,
      ?_⟩, fun i hi j hj hij => ?_⟩
  · refine isOpen_biInter_finset fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact (hU i j hi hj.1 hj.2.symm).1.inter (hU j i hj.1 hi hj.2).2.1
  · refine subset_iInter₂ fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact subset_inter (hU i j hi hj.1 hj.2.symm).2.2.1 (hU j i hj.1 hi hj.2).2.2.2.1
  · rw [disjoint_left]
    intro w h1 h2
    simp only [mem_iInter, Finset.mem_filter, Finset.mem_range] at h1 h2
    exact disjoint_left.1 (hU i j hi hj hij).2.2.2.2 (h1 j ⟨hj, hij.symm⟩).1 (h2 i ⟨hi, hij⟩).2

lemma exists_fam (hCF : CollapseFact) {p : ℕ} {K N : ℕ → Set ℂ} {x : ℕ → ℂ} (hK : ∀ i < p,
    IsCompact (K i)) (hKc : ∀ i < p, IsConnected (K i))
    (hKf : ∀ i < p, IsPreconnected (K i)ᶜ) (hx : ∀ i < p, x i ∈ K i) (hd : ∀ i < p, ∀ j < p,
        i ≠ j → Disjoint (K i) (K j))
    (hN : ∀ i < p, IsOpen (N i) ∧ K i ⊆ N i) :
    ∃ β R π σ, Fam p K x β R π σ ∧ ∀ i < p, (β i).target ⊆ N i := by
  obtain ⟨O, hO, hOd⟩ := exists_disj_nhds hK hd
  have : ∀ i, ∃ (β : OpenPartialHomeomorph ℂ ℂ) (R : ℝ) (π σ : ℂ → ℂ), i < p → Collapse (K i)
      (O i ∩ N i) (x i) β R π σ := fun i => by
    by_cases hi : i < p
    · obtain ⟨β, R, π, σ, h⟩ := hCF (K i) (O i ∩ N i) (x i) (hK i hi) (hKc i hi) (hKf i hi)
        (hx i hi) ((hO i hi).1.inter (hN i hi).1)
        (subset_inter (hO i hi).2 (hN i hi).2)
      exact ⟨β, R, π, σ, fun _ => h⟩
    · exact ⟨OpenPartialHomeomorph.refl ℂ, 0, id, id, fun h => absurd h hi⟩
  choose β R π σ h using this
  exact ⟨β, R, π, σ, ⟨fun i hi => { h i hi with target := Subset.rfl }, fun i hi j hj hij =>
    (hOd i hi j hj hij).mono ((h i hi).target.trans inter_subset_left) ((h j hj).target.trans
        inter_subset_left)⟩,
    fun i hi => (h i hi).target.trans inter_subset_right⟩

namespace Collapse
variable {K O : Set ℂ} {x : ℂ} {β : OpenPartialHomeomorph ℂ ℂ} {R : ℝ} {π σ : ℂ → ℂ}
    (H : Collapse K O x β R π σ)
include H

lemma cts : Continuous β := continuousOn_univ.1 (H.source ▸ β.continuousOn)
lemma mem (u : ℂ) : β u ∈ β.target := β.map_source (H.source ▸ mem_univ u)
lemma ball_sub (r : ℝ) : β '' closedBall 0 r ⊆ β.target := by rintro _ ⟨u, -, rfl⟩; exact H.mem u
lemma ball_closed (r : ℝ) : IsClosed (β '' closedBall 0 r) := ((isCompact_closedBall 0 r).image
    H.cts).isClosed
lemma sub : K ⊆ β.target := H.core.trans ((image_mono ball_subset_closedBall).trans (H.ball_sub R))
lemma x_mem : x ∈ β.target := H.base ▸ H.mem 0

lemma σ_mem {w : ℂ} (hw : w ∈ β.target) (h : w ≠ x) : σ w ∈ β.target := by
  by_contra h1
  have h2 := H.off _ fun h3 => h1 (H.ball_sub R h3)
  rw [H.right w h] at h2
  exact h1 (h2 ▸ hw)

lemma π_mem {w : ℂ} (hw : w ∈ β.target) (h : w ∉ K) : π w ∈ β.target := by
  by_contra h1
  have h2 := H.off' _ fun h3 => h1 (H.ball_sub R h3)
  rw [H.left w h] at h2
  exact h1 (h2 ▸ hw)

end Collapse

namespace Fam
variable {p : ℕ} {K : ℕ → Set ℂ} {x : ℕ → ℂ} {β : ℕ → OpenPartialHomeomorph ℂ ℂ} {R : ℕ → ℝ}
    {π σ : ℕ → ℂ → ℂ} (F : Fam p K x β R π σ)

/-- the disks -/
abbrev V (β : ℕ → OpenPartialHomeomorph ℂ ℂ) (i : ℕ) : Set ℂ := (β i).target

include F

lemma not_un {i : ℕ} (hi : i < p) {w : ℂ} (hw : w ∈ (β i).target) (h : w ∉ K i) : w ∉ un p K := by
  rintro ⟨j, hj, h1⟩
  by_cases hij : j = i
  · exact h (hij ▸ h1)
  · exact disjoint_left.1 (F.disj j hj i hi hij) ((F.col j hj).sub h1) hw

lemma not_pt {i : ℕ} (hi : i < p) {w : ℂ} (hw : w ∈ (β i).target) (h : w ≠ x i) : w ∉ pt p x := by
  rintro ⟨j, hj, h1⟩
  by_cases hij : j = i
  · exact h (hij ▸ h1)
  · exact disjoint_left.1 (F.disj j hj i hi hij) (h1 ▸ (F.col j hj).x_mem) hw

/-- the simultaneous collapse is a homeomorphism -/
lemma homeo : HomeoOn (un p K)ᶜ (pt p x)ᶜ (gl p (V β) π) ∧ HomeoOn (pt p x)ᶜ (un p K)ᶜ (gl p (V β)
    σ) ∧
    (∀ w ∉ un p K, gl p (V β) σ (gl p (V β) π w) = w) ∧ ∀ w ∉ pt p x, gl p (V β) π (gl p (V β)
        σ w) = w := by
  have ho : ∀ i < p, IsOpen (V β i) := fun i _ => (β i).open_target
  have c1 : ContinuousOn (gl p (V β) π) (un p K)ᶜ := gl_cont' F.disj ho (fun i hi => (F.col i
      hi).ball_closed (R i)) (fun i hi => (F.col i hi).ball_sub (R i))
    (fun i hi => (F.col i hi).cont.mono fun w hw h => hw.1 ⟨i, hi, h⟩) fun i hi w _ h => (F.col i
        hi).off w h
  have c2 : ContinuousOn (gl p (V β) σ) (pt p x)ᶜ := gl_cont' F.disj ho (fun i hi => (F.col i
      hi).ball_closed (R i)) (fun i hi => (F.col i hi).ball_sub (R i))
    (fun i hi => (F.col i hi).cont'.mono fun w hw h => hw.1 ⟨i, hi, h⟩) fun i hi w _ h => (F.col i
        hi).off' w h
  have m1 : MapsTo (gl p (V β) π) (un p K)ᶜ (pt p x)ᶜ := fun w hw => by
    by_cases H : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h⟩ := H
      have h1 : w ∉ K i := fun h1 => hw ⟨i, hi, h1⟩
      rw [gl_mem F.disj hi h]
      exact F.not_pt hi ((F.col i hi).π_mem h h1) ((F.col i hi).maps w h1)
    · push Not at H
      rw [gl_notMem H]
      rintro ⟨i, hi, rfl⟩
      exact H i hi (F.col i hi).x_mem
  have m2 : MapsTo (gl p (V β) σ) (pt p x)ᶜ (un p K)ᶜ := fun w hw => by
    by_cases H : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h⟩ := H
      have h1 : w ≠ x i := fun h1 => hw ⟨i, hi, h1⟩
      rw [gl_mem F.disj hi h]
      exact F.not_un hi ((F.col i hi).σ_mem h h1) ((F.col i hi).maps' w h1)
    · push Not at H
      rw [gl_notMem H]
      rintro ⟨i, hi, h⟩
      exact H i hi ((F.col i hi).sub h)
  have l1 : ∀ w ∉ un p K, gl p (V β) σ (gl p (V β) π w) = w := fun w hw => by
    by_cases H : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h⟩ := H
      have h1 : w ∉ K i := fun h1 => hw ⟨i, hi, h1⟩
      rw [gl_mem F.disj hi h, gl_mem F.disj hi ((F.col i hi).π_mem h h1), (F.col i hi).left w h1]
    · push Not at H
      rw [gl_notMem H, gl_notMem H]
  have l2 : ∀ w ∉ pt p x, gl p (V β) π (gl p (V β) σ w) = w := fun w hw => by
    by_cases H : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h⟩ := H
      have h1 : w ≠ x i := fun h1 => hw ⟨i, hi, h1⟩
      rw [gl_mem F.disj hi h, gl_mem F.disj hi ((F.col i hi).σ_mem h h1), (F.col i hi).right w h1]
    · push Not at H
      rw [gl_notMem H, gl_notMem H]
  exact ⟨⟨c1, m1, _, c2, m2, l1, l2⟩, ⟨c2, m2, _, c1, m1, l2, l1⟩, l1, l2⟩

/-- Two glued families of maps that avoid the points `y i` are homotopic. -/
lemma htp {y : ℕ → ℂ} (hy : ∀ i < p, y i ∈ (β i).target) {A B : ℕ → ℂ → ℂ}
    (hA : ∀ i < p, ContinuousOn (A i) ((β i).target \ {x i})) (hB : ∀ i < p, ContinuousOn (B i)
        ((β i).target \ {x i}))
    (hAm : ∀ i < p, ∀ w ∈ (β i).target, w ≠ x i → A i w ∈ (β i).target ∧ A i w ≠ y i)
    (hBm : ∀ i < p, ∀ w ∈ (β i).target, w ≠ x i → B i w ∈ (β i).target ∧ B i w ≠ y i)
    (hAR : ∀ i < p, ∀ w ∈ (β i).target, w ∉ β i '' closedBall 0 (R i) → A i w = w)
    (hBR : ∀ i < p, ∀ w ∈ (β i).target, w ∉ β i '' closedBall 0 (R i) → B i w = w) :
    Htp (pt p x)ᶜ (pt p y)ᶜ (gl p (V β) A) (gl p (V β) B) := by
  have : ∀ i, ∃ H : ℝ × ℂ → ℂ, i < p → ContinuousOn H (Icc 0 1 ×ˢ ((β i).target \ {x i}))
      ∧ (∀ w ∈ (β i).target, w ≠ x i → H (0, w) = A i w) ∧
      (∀ w ∈ (β i).target, w ≠ x i → H (1, w) = B i w) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ (β i).target, w ≠ x i → H (t, w) ∈ (β i).target ∧ H (t, w)
          ≠ y i) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ (β i).target, w ∉ β i '' closedBall 0 (R i + 1) → H (t, w) = w :=
          fun i => by
    by_cases hi : i < p
    · have hb := (F.col i hi).base
      obtain ⟨H, h⟩ := loc_chart (F.col i hi).source (F.col i hi).R_pos (hy i hi)
          (by rw [hb]; exact hA i hi) (by rw [hb]; exact hB i hi)
        (by rw [hb]; exact hAm i hi) (by rw [hb]; exact hBm i hi) (hAR i hi) (hBR i hi)
      rw [hb] at h
      exact ⟨H, fun _ => h⟩
    · exact ⟨fun x => x.2, fun h => absurd h hi⟩
  choose H h using this
  have hxne : ∀ i < p, ∀ w ∉ pt p x, w ≠ x i := fun i hi w hw h => hw ⟨i, hi, h⟩
  refine ⟨fun q => gl p (V β) (fun i w => H i (q.1, w)) q.2, ?_, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · refine gl_cont F.disj (fun i _ => (β i).open_target) (fun i hi => (F.col i hi).ball_closed (R
      i + 1)) (fun i hi => (F.col i hi).ball_sub (R i + 1))
      (fun i hi => (h i hi).1.mono ?_) (fun i hi => (h i hi).2.2.2.2)
    exact prod_mono_right fun w hw => ⟨hw.2, hxne i hi w hw.1⟩
  · by_cases h1 : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h2⟩ := h1
      simp only [gl_mem F.disj hi h2]
      exact (h i hi).2.1 w h2 (hxne i hi w hw)
    · push Not at h1
      simp only [gl_notMem h1]
  · by_cases h1 : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h2⟩ := h1
      simp only [gl_mem F.disj hi h2]
      exact (h i hi).2.2.1 w h2 (hxne i hi w hw)
    · push Not at h1
      simp only [gl_notMem h1]
  · rintro ⟨t, w⟩ ⟨ht, hw⟩
    have aux : ∀ i < p, ∀ v ∈ (β i).target, v ≠ y i → v ∉ pt p y := by
      rintro i hi v hv h1 ⟨j, hj, h2⟩
      by_cases hij : j = i
      · exact h1 (hij ▸ h2)
      · exact disjoint_left.1 (F.disj j hj i hi hij) (h2 ▸ hy j hj) hv
    by_cases h1 : ∃ i < p, w ∈ V β i
    · obtain ⟨i, hi, h2⟩ := h1
      simp only [gl_mem F.disj hi h2]
      have h3 := (h i hi).2.2.2.1 t ht w h2 (hxne i hi w hw)
      exact aux i hi _ h3.1 h3.2
    · push Not at h1
      simp only [gl_notMem h1]
      rintro ⟨j, hj, rfl⟩
      exact h1 j hj (hy j hj)

lemma gl_id : gl p (V β) (fun _ w => w) = fun w => w := by
  funext w
  by_cases h1 : ∃ i < p, w ∈ V β i
  · obtain ⟨i, hi, h2⟩ := h1
    exact gl_mem F.disj hi h2
  · push Not at h1
    exact gl_notMem h1

/-- The inverse collapse `σ` is homotopic to the identity in the complement of the points. -/
lemma htp_σ : Htp (pt p x)ᶜ (pt p x)ᶜ (fun w => w) (gl p (V β) σ) := by
  have h := F.htp (y := x) (A := fun _ w => w) (B := σ) (fun i hi => (F.col i hi).x_mem)
      (fun i _ => continuousOn_id)
    (fun i hi => (F.col i hi).cont'.mono fun w hw => hw.2) (fun i _ w hw h => ⟨hw, h⟩)
    (fun i hi w hw h => ⟨(F.col i hi).σ_mem hw h, fun h1 => (F.col i hi).maps' w h (h1 ▸ ?_)⟩)
        (fun i _ w _ _ => rfl) (fun i hi w _ h => (F.col i hi).off' w h)
  · rwa [F.gl_id] at h
  · exact (F.col i hi).inner

/-- The collapse is homotopic to the inclusion. -/
lemma htp_π : Htp (un p K)ᶜ (pt p x)ᶜ (fun w => w) (gl p (V β) π) := by
  obtain ⟨h1, h2, h3, h4⟩ := F.homeo
  exact ((F.htp_σ.comp_right h1.1 h1.2.1).congr (fun _ _ => rfl) (fun w hw => (h3 w hw).symm)).symm

/-- The end of `K i` goes to the end of `x i`, and conversely. -/
lemma toward {i : ℕ} (hi : i < p) {U : Set ℂ} (hU : IsOpen U) (hx : x i ∈ U) : ∃ W,
    IsOpen W ∧ K i ⊆ W ∧ ∀ w ∈ W, w ∉ un p K → gl p (V β) π w ∈ U := by
  obtain ⟨W, h1, h2, h3⟩ := (F.col i hi).toward U hU hx
  refine ⟨W ∩ (β i).target, h1.inter (β i).open_target, subset_inter h2 (F.col i hi).sub,
      fun w hw h => ?_⟩
  rw [gl_mem F.disj hi hw.2]
  exact h3 w hw.1 fun h4 => h ⟨i, hi, h4⟩

lemma toward' {i : ℕ} (hi : i < p) {U : Set ℂ} (hU : IsOpen U) (hx : K i ⊆ U) : ∃ W,
    IsOpen W ∧ x i ∈ W ∧ ∀ w ∈ W, w ∉ pt p x → gl p (V β) σ w ∈ U := by
  obtain ⟨W, h1, h2, h3⟩ := (F.col i hi).toward' U hU hx
  refine ⟨W ∩ (β i).target, h1.inter (β i).open_target, ⟨h2, (F.col i hi).x_mem⟩, fun w hw h => ?_⟩
  rw [gl_mem F.disj hi hw.2]
  exact h3 w hw.1 fun h4 => h ⟨i, hi, h4⟩

/-- Near `∞` nothing is changed. -/
lemma far {h : ℕ → ℂ → ℂ} (hh : ∀ i < p, ∀ w, w ∉ β i '' closedBall 0 (R i) → h i w = w)
    : ∃ r : ℝ, ∀ w, r ≤ ‖w‖ → gl p (V β) h w = w := by
  have : IsCompact (⋃ i ∈ Finset.range p, β i '' closedBall 0 (R i)) := (Finset.range
      p).isCompact_biUnion fun i hi =>
    (isCompact_closedBall 0 (R i)).image (F.col i (Finset.mem_range.1 hi)).cts
  obtain ⟨r, hr⟩ := this.isBounded.exists_norm_le
  refine ⟨r + 1, fun w hw => ?_⟩
  by_cases h1 : ∃ i < p, w ∈ V β i
  · obtain ⟨i, hi, h2⟩ := h1
    rw [gl_mem F.disj hi h2]
    refine hh i hi w fun h3 => ?_
    have := hr w (mem_biUnion (Finset.mem_range.2 hi) h3)
    linarith
  · push Not at h1
    exact gl_notMem h1

end Fam

/-! ## 4. Admissible pairs and the class of a disk (Section 7.3) -/

/-- **Admissible pair** `E ⋐ V` for `c` (Section 7.3): disks `E ⋐ V ⊂ 𝔻₈`, `f_c^p : E → V` proper
of degree two, `0, z_p ∈ E`, and the
sets `f_c^i(E)`, `1 ≤ i < p`, pairwise disjoint, disjoint from `V`, in `𝔻₈`. "Proper of degree
two" is stated as: onto, preimages
of compact sets are compact, and every value has two preimages counted with multiplicity, that is:
only `0` over the critical value
`z_p` (the critical point `0` counts twice), and exactly two points over every other value. -/
structure Adm (c : ℂ) (p : ℕ) (E V : Set ℂ) : Prop where
  disk : Funnel.IsDisk V
  disk' : Funnel.IsDisk E
  compact : IsCompact (closure E)
  sub : closure E ⊆ V
  sub8 : V ⊆ ball 0 8
  zero_mem : (0 : ℂ) ∈ E
  zp_mem : z c p ∈ E
  image : (f c)^[p] '' E = V
  proper : ∀ C ⊆ V, IsCompact C → IsCompact (E ∩ (f c)^[p] ⁻¹' C)
  crit : ∀ ζ ∈ E, (f c)^[p] ζ = z c p → ζ = 0
  two : ∀ w ∈ V, w ≠ z c p → (E ∩ (f c)^[p] ⁻¹' {w}).ncard = 2
  images8 : ∀ i, 1 ≤ i → i < p → (f c)^[i] '' E ⊆ ball 0 8
  disj : ∀ i, 1 ≤ i → i < p → Disjoint ((f c)^[i] '' E) V
  disj' : ∀ i j, 1 ≤ i → i < p → 1 ≤ j → j < p → i ≠ j → Disjoint ((f c)^[i] '' E) ((f c)^[j] '' E)

lemma Adm.sub' {c : ℂ} {p : ℕ} {E V : Set ℂ} (A : Adm c p E V) : E ⊆ V := subset_closure.trans A.sub

lemma z_mem_image {c : ℂ} {E : Set ℂ} (h : (0 : ℂ) ∈ E) (i : ℕ) : z c i ∈ (f c)^[i] '' E := ⟨0, h,
    rfl⟩

lemma Adm.z_notMem {c : ℂ} {p : ℕ} {E V : Set ℂ} (A : Adm c p E V) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i < p) : z c i ∉ V := fun h =>
  disjoint_left.1 (A.disj i h1 h2) (z_mem_image A.zero_mem i) h

/-- `c ∈ X_p` for every parameter with an admissible pair: the disjointness of the sets `f_c^i(E)`
gives it. -/
lemma Adm.mem_Xp {c : ℂ} {p : ℕ} {E V : Set ℂ} (A : Adm c p E V) : c ∈ Xp p := by
  have key : ∀ i j, i < j → j < p → z c i ≠ z c j := fun i j hij hj h => by
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact A.z_notMem (by omega) hj (h ▸ A.sub' A.zero_mem)
    · exact disjoint_left.1 (A.disj' i j h1 (by omega) (by omega) hj (by omega)) (z_mem_image
        A.zero_mem i) (h ▸ z_mem_image A.zero_mem j)
  refine ⟨fun i j hi hj h => ?_, fun i h1 h2 h => A.z_notMem h1 h2 (h ▸ A.sub' A.zp_mem)⟩
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1 hj)
  · exact h1
  · exact absurd h.symm (key j i h1 hi)

/-- "The class of `V` lies in the component of `𝒞_p` containing the constant class at `a`": some
path in `V` from `0` to `z_p(c)` has its
class there. By `path_unique` all paths in `V` have the same class. -/
def ClassIn (c : ℂ) (p : ℕ) (V : Set ℂ) (a : ℂ) : Prop :=
  ∃ (ha : a ∈ Xp p) (h0 : z a p = 0) (q : PathSpace p), q.val.1 = c ∧ (∀ t, q.val.2 t ∈ V) ∧
    (⟦q⟧ : Cp p) ∈ connectedComponent (constClass ha h0)

/-- "Paths in `V` from `0` to `z_p` have a single class." -/
lemma path_unique {p : ℕ} {q q' : PathSpace p} (h : q.val.1 = q'.val.1) {β : OpenPartialHomeomorph ℂ
    ℂ} (hs : β.source = univ)
    (hz : ∀ i, 1 ≤ i → i < p → z q.val.1 i ∉ β.target) (hq : ∀ t, q.val.2 t ∈ β.target) (hq' : ∀ t,
        q'.val.2 t ∈ β.target) : q ≈ q' := by
  have hbc : Continuous β := continuousOn_univ.1 (hs ▸ β.continuousOn)
  have h1 : Continuous fun t => β.symm (q.val.2 t) := β.continuousOn_symm.comp_continuous (by
      fun_prop) hq
  have h2 : Continuous fun t => β.symm (q'.val.2 t) := β.continuousOn_symm.comp_continuous (by
      fun_prop) hq'
  rw [rel_iff_homotopy]
  refine ⟨h, ⟨fun x => β ((1 - (x.1 : ℝ) : ℝ) * β.symm (q.val.2 x.2) + ((x.1 : ℝ) : ℂ)
      * β.symm (q'.val.2 x.2)),
    hbc.comp (((by fun_prop : Continuous fun x : unitInterval × unitInterval => ((1 - (x.1 : ℝ)
        : ℝ) : ℂ)).mul (h1.comp continuous_snd)).add
      ((by fun_prop : Continuous fun x : unitInterval × unitInterval => ((x.1 : ℝ)
          : ℂ)).mul (h2.comp continuous_snd)))⟩, fun t => ?_, fun t => ?_,
    fun s => ⟨?_, ?_, fun t i h3 h4 h5 => hz i h3 h4 ?_⟩⟩
  · simp [β.right_inv (hq t)]
  · simp [β.right_inv (hq' t)]
  · have e : (((1 - (s : ℝ) : ℝ) : ℂ) * β.symm 0 + ((s : ℝ) : ℂ) * β.symm 0) = β.symm 0 :=
      by push_cast; ring
    simp only [ContinuousMap.coe_mk, q.property.2.1, q'.property.2.1, e]
    exact β.right_inv (q.property.2.1 ▸ hq 0)
  · have e : (((1 - (s : ℝ) : ℝ) : ℂ) * β.symm (z q.val.1 p) + ((s : ℝ) : ℂ) *
        β.symm (z q.val.1 p)) =
      β.symm (z q.val.1 p) := by push_cast; ring
    have e2 : q'.val.2 1 = z q.val.1 p := by rw [h]; exact q'.property.2.2.1
    simp only [ContinuousMap.coe_mk, q.property.2.2.1, e2, e]
    exact β.right_inv (q.property.2.2.1 ▸ hq 1)
  · rw [← h5]; exact β.map_source (hs ▸ mem_univ _)

/-! ## 5. The marking of the changed map: Lemma 7.5 -/

/-- One stage of the lifting argument: along a homotopy `v` of maps `X → ℂ \ {z_1, …, z_p}(cc t)`
the lifts through `z ↦ z² + cc t` avoid
`{z_0, …, z_{p-1}}(cc t)`. -/
lemma stage {a : ℂ} {p : ℕ} (hp : 0 < p) {Ω X T : Set ℂ} (hΩ : ∀ w ∈ Ω, f a w ∈ X)
    (hneg : ∀ w ∈ Ω, -w ∈ Ω) {cc : ℝ → ℂ}
    (hcc : ContinuousOn cc (Icc 0 1)) {v : ℝ × ℂ → ℂ} (hv : ContinuousOn v (Icc 0 1 ×ˢ X))
    (hvz : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ X, ∀ i, 1 ≤ i → i ≤ p → v (t, w) ≠ z (cc t) i)
        {U : ℝ × ℂ → ℂ} (hU : ContinuousOn U (Icc 0 1 ×ˢ univ))
    (hUT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, (∀ i < p, w ≠ z (cc t) i) → U (t, w) ∈ T) {r₀ : ℂ → ℂ}
        (hr : ContinuousOn r₀ Ω)
    (hr2 : ∀ w ∈ Ω, r₀ w ^ 2 + cc 0 = v (0, f a w)) (hodd : ∀ w ∈ Ω, r₀ (-w) = -r₀ w) :
    ∃ r₁ : ℂ → ℂ, ContinuousOn r₁ Ω ∧ (∀ w ∈ Ω, r₁ w ^ 2 + cc 1 = v (1, f a w)) ∧ (∀ w ∈ Ω,
        r₁ (-w) = -r₁ w) ∧
      Htp Ω T (fun w => U (0, r₀ w)) (fun w => U (1, r₁ w)) := by
  have hfc : Continuous (f a) := by unfold f; fun_prop
  have hm : MapsTo (fun x : ℝ × ℂ => (x.1, f a x.2)) (Icc 0 1 ×ˢ Ω) (Icc 0 1 ×ˢ X) :=
      fun x hx => ⟨hx.1, hΩ _ hx.2⟩
  have hg : ContinuousOn (fun x : ℝ × ℂ => v (x.1, f a x.2) - cc x.1) (Icc 0 1 ×ˢ Ω) :=
    (hv.comp (by fun_prop) hm).sub (hcc.comp continuousOn_fst fun x hx => hx.1)
  have hg0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Ω, v (x.1, f a x.2) - cc x.1 ≠ 0 := fun x hx h =>
    hvz x.1 hx.1 _ (hΩ _ hx.2) 1 le_rfl hp (by rw [z_one]; exact sub_eq_zero.1 h)
  obtain ⟨r, r1, r2, r3⟩ := lift_sq hg hg0 hr (fun w hw => by simp only; rw [← hr2 w hw]; ring)
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hrne : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Ω, r x ≠ 0 := fun x hx h => hg0 x hx (by
      rw [← r2 x hx, h]; ring)
  have hrodd : ∀ w ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, r (t, -w) = -r (t, w) := by
    intro w hw
    have hm2 : MapsTo (fun x : ℝ × ℂ => (x.1, -x.2)) (Icc 0 1 ×ˢ Ω) (Icc 0 1 ×ˢ Ω) :=
        fun x hx => ⟨hx.1, hneg _ hx.2⟩
    refine root_unique (r := fun x => r (x.1, -x.2)) (r' := fun x => -r x) (r1.comp (by fun_prop)
        hm2) r1.neg (fun x hx => ?_)
      (fun x hx => neg_ne_zero.2 (hrne x hx)) hw ?_
    · rw [neg_sq, r2 _ (hm2 hx), r2 x hx]
      simp only [f, neg_sq]
    · simp only [r3 _ hw, r3 _ (hneg w hw), hodd w hw]
  refine ⟨fun w => r (1, w), r1.comp (by fun_prop) fun w hw => ⟨z1, hw⟩, fun w hw => ?_,
      fun w hw => hrodd w hw 1 z1,
    fun x => U (x.1, r x), hU.comp (continuousOn_fst.prodMk r1) fun x hx => ⟨hx.1, mem_univ _⟩,
        fun w hw => by simp only [r3 w hw], fun w _ => rfl,
    fun x hx => hUT x.1 hx.1 _ fun i hi h => ?_⟩
  · rw [r2 (1, w) ⟨z1, hw⟩]; ring
  · refine hvz x.1 hx.1 _ (hΩ _ hx.2) (i + 1) (by omega) (by omega) ?_
    rw [z_succ, ← h, r2 x hx]; ring

/-- A continuous odd root of `h ∘ P - c` is a homeomorphism if `h` is one. -/
lemma root_homeo {a c : ℂ} {X Y : Set ℂ} {h r : ℂ → ℂ} (hh : HomeoOn X Y h) (haX : a ∉ X)
    (hr : ContinuousOn r (f a ⁻¹' X))
    (hr2 : ∀ w ∈ f a ⁻¹' X, r w ^ 2 + c = h (f a w)) (hodd : ∀ w ∈ f a ⁻¹' X, r (-w) = -r w)
        (hcY : c ∉ Y) :
    HomeoOn (f a ⁻¹' X) (f c ⁻¹' Y) r := by
  obtain ⟨h1, h2, k, k1, k2, k3, k4⟩ := hh
  have hneg : ∀ w, w ∈ f a ⁻¹' X → -w ∈ f a ⁻¹' X := fun w hw => by
    rw [mem_preimage] at hw ⊢; unfold f at hw ⊢; rwa [neg_sq]
  have hrm : MapsTo r (f a ⁻¹' X) (f c ⁻¹' Y) := fun w hw => by
    rw [mem_preimage]; change r w ^ 2 + c ∈ Y; rw [hr2 w hw]; exact h2 hw
  have hr0 : ∀ w ∈ f a ⁻¹' X, r w ≠ 0 := fun w hw h => hcY (by
    have := hrm hw; rw [mem_preimage] at this; change r w ^ 2 + c ∈ Y at this; rw [h]
        at this; simpa using this)
  have hw0 : ∀ w ∈ f a ⁻¹' X, w ≠ 0 := by
    rintro w hw rfl; exact haX (by simpa [f] using hw)
  have hinj : ∀ w ∈ f a ⁻¹' X, ∀ w' ∈ f a ⁻¹' X, r w = r w' → w = w' := fun w hw w' hw' e => by
    have e1 : f a w = f a w' := by rw [← k3 _ hw, ← k3 _ hw', ← hr2 w hw, ← hr2 w' hw', e]
    have e2 : w ^ 2 = w' ^ 2 := by unfold f at e1; exact add_right_cancel e1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
    · exact h
    · exfalso
      rw [h, hodd w' hw'] at e
      exact hr0 w' hw' (by linear_combination (-1 / 2 : ℂ) * e)
  have hsurj : ∀ u ∈ f c ⁻¹' Y, ∃ w ∈ f a ⁻¹' X, r w = u := fun u hu => by
    obtain ⟨w, hw⟩ := IsSquare.exists_sq (k (f c u) - a) (IsAlgClosed.isSquare _)
    have e1 : f a w = k (f c u) := by unfold f at hw ⊢; rw [← hw]; ring
    have hwX : w ∈ f a ⁻¹' X := by rw [mem_preimage, e1]; exact k2 hu
    have e2 : r w ^ 2 = u ^ 2 := by
      have := hr2 w hwX
      rw [e1, k4 _ hu] at this; unfold f at this; exact add_right_cancel this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
    · exact ⟨w, hwX, h⟩
    · exact ⟨-w, hneg w hwX, by rw [hodd w hwX, h, neg_neg]⟩
  choose! ρ ρ1 ρ2 using hsurj
  refine ⟨hr, hrm, ρ, fun u hu => ?_, ρ1, fun w hw => hinj _ (ρ1 _ (hrm hw)) w hw (ρ2 _ (hrm hw)),
      ρ2⟩
  -- continuity of the inverse
  have hsq : ∀ u ∈ f c ⁻¹' Y, ρ u ^ 2 = k (f c u) - a := fun u hu => by
    have h3 := hr2 _ (ρ1 u hu)
    rw [ρ2 u hu] at h3
    have h4 : k (f c u) = f a (ρ u) := by
      change k (u ^ 2 + c) = _; rw [h3, k3 _ (ρ1 u hu)]
    rw [h4]; unfold f; ring
  have hsqc : ContinuousWithinAt (fun u => ρ u ^ 2) (f c ⁻¹' Y) u := by
    have : ContinuousOn (fun u => k (f c u) - a) (f c ⁻¹' Y) :=
      (k1.comp (f := f c) (by unfold f; fun_prop) fun u hu => hu).sub continuousOn_const
    exact (this u hu).congr (fun v hv => hsq v hv) (hsq u hu)
  have hne := hw0 _ (ρ1 u hu)
  have hrc : ContinuousWithinAt r (f a ⁻¹' X) (-ρ u) := hr _ (hneg _ (ρ1 u hu))
  have hrn : r (-ρ u) ≠ u := by
    rw [hodd _ (ρ1 u hu), ρ2 u hu]
    intro h
    have hu0 : u = 0 := by linear_combination (-1 / 2 : ℂ) * h
    exact hr0 _ (ρ1 u hu) ((ρ2 u hu).trans hu0)
  -- near `-ρ u` the values of `r` stay away from `u`
  obtain ⟨V₁, V₂, o1, o2, m1, m2, hV⟩ := t2_separation hrn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 (hrc (o1.mem_nhds m1))
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set η := min (min ε δ) ‖ρ u‖ with hη
  have hη0 : 0 < η := lt_min (lt_min hε hδ) (norm_pos_iff.2 hne)
  have e1 := Metric.tendsto_nhds.1 hsqc (η * η) (by positivity)
  filter_upwards [e1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (o2.mem_nhds m2)]
      with v hv hvY hv2
  rw [dist_eq_norm, show ρ v ^ 2 - ρ u ^ 2 = (ρ v - ρ u) * (ρ v + ρ u) by ring, norm_mul] at hv
  rw [dist_eq_norm]
  by_contra! h3
  have h4 : η ≤ ‖ρ v - ρ u‖ := ((min_le_left _ _).trans (min_le_left _ _)).trans h3
  have h5 : ‖ρ v + ρ u‖ < η := by
    by_contra! h6
    exact absurd hv (not_lt.2 (mul_le_mul h4 h6 hη0.le (norm_nonneg _)))
  have h6 : ρ v ∈ ball (-ρ u) δ ∩ f a ⁻¹' X := ⟨by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
    exact h5.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ρ1 v hvY⟩
  have h7 : r (ρ v) ∈ V₁ := hδ' h6
  rw [ρ2 v hvY] at h7
  exact disjoint_left.1 hV h7 hv2

/-- A map that is the identity off a compact subset of one disk, and fixes a point `x` of it, is
homotopic to the identity, in the
complement of `x` and of any set outside the disk. (In the paper: "`φ` is isotopic to the identity
relative to `O_c` by the Alexander
trick in `E` about `0`".) -/
lemma htp_one {β : OpenPartialHomeomorph ℂ ℂ} (hs : β.source = univ) {C : Set ℂ} (hC : IsCompact
    C) (hCE : C ⊆ β.target) {φ : ℂ ≃ₜ ℂ}
    (hφ : ∀ w ∉ C, φ w = w) (hφ0 : φ (β 0) = β 0) {S : Set ℂ} (hS : ∀ w ∈ S, w ∉ β.target) :
    Htp (insert (β 0) S)ᶜ (insert (β 0) S)ᶜ (fun w => w) φ := by
  have hbc : Continuous β := continuousOn_univ.1 (hs ▸ β.continuousOn)
  have hbt : ∀ u, β u ∈ β.target := fun u => β.map_source (hs ▸ mem_univ u)
  obtain ⟨R, hR⟩ := (hC.image_of_continuousOn (β.continuousOn_symm.mono
      hCE)).isBounded.exists_norm_le
  have hoff : ∀ w ∈ β.target, w ∉ β '' closedBall 0 (max R 1) → φ w = w := fun w hw h => hφ w fun
      h1 =>
    h ⟨β.symm w, by rw [mem_closedBall_zero_iff]; exact (hR _ ⟨w, h1, rfl⟩).trans (le_max_left _
        _), β.right_inv hw⟩
  have hφE : ∀ w ∈ β.target, φ w ∈ β.target := fun w hw => by
    by_contra h
    have h1 := hφ _ fun h2 => h (hCE h2)
    rw [φ.injective h1] at h; exact h hw
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := loc_chart hs (lt_max_of_lt_right one_pos : 0 < max R 1)
      (hbt 0) (A := fun w => w) (B := φ) continuousOn_id φ.continuous.continuousOn
    (fun w hw h => ⟨hw, h⟩) (fun w hw h => ⟨hφE w hw, fun h1 => h (φ.injective (h1.trans
        hφ0.symm))⟩) (fun _ _ _ => rfl) hoff
  have hd : ∀ i < 1, ∀ j < 1, i ≠ j → Disjoint ((fun _ : ℕ => β.target) i) ((fun _ : ℕ =>
      β.target) j) := fun i hi j hj hij => by omega
  have hne : ∀ w ∈ (insert (β 0) S)ᶜ, w ≠ β 0 := fun w hw h => hw (Or.inl h)
  refine ⟨fun q => gl 1 (fun _ => β.target) (fun _ w => H (q.1, w)) q.2, ?_, fun w hw => ?_,
      fun w hw => ?_, ?_⟩
  · refine gl_cont (h := fun _ => H) hd (fun _ _ => β.open_target) (C := fun _ => β '' closedBall
      0 (max R 1 + 1)) (fun _ _ => ((isCompact_closedBall _ _).image hbc).isClosed)
      (fun _ _ => by rintro _ ⟨u, -, rfl⟩; exact hbt u) (fun _ _ => h1.mono (prod_mono_right fun w
          hw => ⟨hw.2, hne w hw.1⟩)) (fun _ _ => h5)
  · by_cases hw' : w ∈ β.target
    · simp only [gl_mem hd one_pos hw']; exact h2 w hw' (hne w hw)
    · exact gl_notMem fun _ _ => hw'
  · by_cases hw' : w ∈ β.target
    · simp only [gl_mem hd one_pos hw']; exact h3 w hw' (hne w hw)
    · simp only [gl_notMem (V := fun _ : ℕ => β.target) (p := 1) fun _ _ => hw']
      exact (hφ w fun h => hw' (hCE h)).symm
  · rintro ⟨t, w⟩ ⟨ht, hw⟩
    by_cases hw' : w ∈ β.target
    · simp only [gl_mem hd one_pos hw']
      have := h4 t ht w hw' (hne w hw)
      rintro (h | h)
      · exact this.2 h
      · exact hS _ h this.1
    · simp only [gl_notMem (V := fun _ : ℕ => β.target) (p := 1) fun _ _ => hw']
      exact hw

/-- A **primitive cycle** `K 0, …, K (p-1)` of period `p` of a map `F` of the plane (Section 2.2),
with critical point `0 ∈ K 0`, and `F` holomorphic near the
cycle, as (a) of Section 6 asks. -/
structure PrimCyc (F : ℂ → ℂ) (p : ℕ) (K : ℕ → Set ℂ) : Prop where
  compact : ∀ i < p, IsCompact (K i)
  conn : ∀ i < p, IsConnected (K i)
  full : ∀ i < p, IsPreconnected (K i)ᶜ
  nondeg : ∀ i < p, (K i).Nontrivial
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (K i) (K j)
  step : ∀ i < p, F '' K i = K (i + 1)
  cyc : K p = K 0
  pre : F ⁻¹' K 1 = K 0
  inj : ∀ i, 1 ≤ i → i < p → InjOn F (K i)
  zero_mem : (0 : ℂ) ∈ K 0
  holo : ∀ i < p, ∀ w ∈ K i, AnalyticAt ℂ F w

/-- `D 0, …, D (p-1)` are the closures of the components of the immediate basin of the
superattracting cycle of `P = f_a` (`eq`), with what Lemma 7.5 uses about them (the other fields).
PROVED where used (`BasinDisj.exists_basin`) for primitive centers:
they are disjoint closed Jordan domains, `D i ∋ P^i(0)`, permuted by `P` [Kah06, §4.1].
(Disjointness is Lemma 5.1 of the paper at `c = a`.) -/
structure Basin (a : ℂ) (p : ℕ) (D : ℕ → Set ℂ) : Prop where
  eq : ∀ i < p, D i = closure (connectedComponentIn (interior {w | Tendsto (fun n => (f a)^[n * p]
      w) atTop (𝓝 (z a i))}) (z a i))
  compact : ∀ i < p, IsCompact (D i)
  conn : ∀ i < p, IsConnected (D i)
  full : ∀ i < p, IsPreconnected (D i)ᶜ
  mem : ∀ i < p, z a i ∈ D i
  disj : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (D i) (D j)
  maps : ∀ w ∈ un p D, f a w ∈ un p D

/-- **The marking** (conclusion of Lemma 7.5, and first conclusion of Theorem 2.5 for maps of the
whole plane): homeomorphisms
`h : ℂ \ D → ℂ \ K` and `h' : ℂ \ P⁻¹(D) → ℂ \ F⁻¹(K)` with `F ∘ h' = h ∘ P` and `h' ≃ h` as maps
into `ℂ \ K`, where `h` maps the end of `D i` to the end of `K i`.
Orientation: `h` is the identity near `∞`, which for a homeomorphism between connected plane
domains says more than "orientation preserving, with outer end mapped to
outer end"; `h'` is then orientation preserving, being a lift of `h ∘ P` through `F`. -/
structure Marks (P F : ℂ → ℂ) (p : ℕ) (D K : ℕ → Set ℂ) (h h' : ℂ → ℂ) : Prop where
  homeo : HomeoOn (un p D)ᶜ (un p K)ᶜ h
  homeo' : HomeoOn (P ⁻¹' (un p D)ᶜ) (F ⁻¹' (un p K)ᶜ) h'
  eq : ∀ w ∈ P ⁻¹' (un p D)ᶜ, F (h' w) = h (P w)
  htp : Htp (P ⁻¹' (un p D)ᶜ) (un p K)ᶜ h' h
  ends : ∀ i < p, ∀ U, IsOpen U → K i ⊆ U → ∃ W, IsOpen W ∧ D i ⊆ W ∧ ∀ w ∈ W, w ∉ un p D → h w ∈ U
  far : ∃ r : ℝ, ∀ w, r ≤ ‖w‖ → h w = w
private lemma exists_marking_motion {p : ℕ} (hp : 0 < p) {a c g1 : ℂ}
    {ha : a ∈ Xp p} {h0 : z a p = 0} {β : ℂ → ℂ} {q₀ : PathSpace p}
    (hJ : Joined (constPath ha h0) q₀) (hq₀c : q₀.val.1 = c)
    (hq₀path : ∀ t : unitInterval, q₀.val.2 t = β (((t : ℝ) : ℂ) * g1)) :
    ∃ (cs : ℝ → ℂ) (Γ : ℝ × ℝ → ℂ) (Θ Θ' : (ℝ × ℝ) × ℂ → ℂ),
      Continuous cs ∧ cs 0 = c ∧ cs 1 = a ∧ (∀ s, Γ (s, 0) = 0) ∧
      (∀ s, Γ (s, 1) = z (cs s) p) ∧ (∀ t, Γ (1, t) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Γ (0, t) = β ((t : ℂ) * g1)) ∧ Mot Θ Θ' ∧
      (∀ w, Θ ((1, 0), w) = w) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 1 ≤ i → i < p →
        Θ ((s, t), z a i) = z (cs s) i) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Θ ((s, t), 0) = Γ (s, t)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ (pt p (z a))ᶜ,
        Θ ((s, t), w) ≠ Γ (s, t) ∧ ∀ i, 1 ≤ i → i < p → Θ ((s, t), w) ≠ z (cs s) i) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, w ≠ Γ (s, t) →
        (∀ i, 1 ≤ i → i < p → w ≠ z (cs s) i) → Θ' ((s, t), w) ∈ (pt p (z a))ᶜ := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨g⟩ := hJ.symm
  -- the family `(c_s, γ_s)`
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hPc : Continuous P := continuous_projIcc
  have P0 : P 0 = 0 := projIcc_left _
  have P1 : P 1 = 1 := projIcc_right _
  have PI : ∀ t ∈ Icc (0 : ℝ) 1, (P t : ℝ) = t := fun t ht => by simp only [P, projIcc_of_mem _ ht]
  let cs : ℝ → ℂ := fun s => (g (P s)).val.1
  let Γ : ℝ × ℝ → ℂ := fun b => (g (P b.1)).val.2 (P b.2)
  have csc : Continuous cs := by fun_prop
  have Γc : Continuous Γ := by fun_prop
  have cs0 : cs 0 = c := by simpa only [cs, P0, g.source] using hq₀c
  have cs1 : cs 1 = a := by simp only [cs, P1, g.target]; rfl
  have csX : ∀ s, cs s ∈ Xp p := fun s => (g (P s)).property.1
  have Γ0 : ∀ s, Γ (s, 0) = 0 := fun s => by simp only [Γ, P0]; exact (g (P s)).property.2.1
  have Γ1 : ∀ s, Γ (s, 1) = z (cs s) p := fun s => by simp only [Γ,
                                                        P1]; exact (g (P s)).property.2.2.1
  have Γa : ∀ b i, 1 ≤ i → i < p → Γ b ≠ z (cs b.1) i :=
      fun b i h1 h2 => (g (P b.1)).property.2.2.2 _ i
      h1 h2
  have Γ1' : ∀ t, Γ (1, t) = 0 := fun t => by simp only [Γ, P1, g.target]; rfl
  have Γ0' : ∀ t ∈ Icc (0 : ℝ) 1, Γ (0, t) = β ((t : ℂ) * g1) := fun t ht => by
    have : Γ (0, t) = β (((P t : ℝ) : ℂ) * g1) := by
      simpa only [Γ, P0, g.source] using hq₀path (P t)
    rw [this, PI t ht]
  let y : ℝ × ℝ → Fin p → ℂ := fun b k => if k.val = 0 then Γ b else z (cs b.1) k.val
  have hyc : Continuous y := by
    refine continuous_pi fun k => ?_
    by_cases hk : k.val = 0
    · simp only [y, hk, ite_true]; exact Γc
    · simp only [y, hk, ite_false]; exact (continuous_z _).comp (csc.comp continuous_fst)
  have hyi : ∀ b, Function.Injective (y b) := by
    intro b k l hkl
    by_cases hk : k.val = 0 <;> by_cases hl : l.val = 0
    · exact Fin.ext (hk.trans hl.symm)
    · simp only [y, hk, hl, ite_true, ite_false] at hkl
      exact absurd hkl (Γa b l (by omega) l.isLt)
    · simp only [y, hk, hl, ite_true, ite_false] at hkl
      exact absurd hkl.symm (Γa b k (by omega) k.isLt)
    · simp only [y, hk, hl, ite_false] at hkl
      exact Fin.ext ((csX b.1).1 _ _ k.isLt l.isLt hkl)
  obtain ⟨Θ, Θ', hM, hΘ, hΘ0⟩ := motion hyc hyi (C := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    (b₀ := (1, 0)) ⟨I1, I0⟩ (q := fun b => ((P b.1 : ℝ), (P b.2 : ℝ))) (by fun_prop)
        (fun b => ⟨(P b.1).property, (P b.2).property⟩)
    (fun b hb => Prod.ext (PI _ hb.1) (PI _ hb.2))
  have hy0 : ∀ k : Fin p, y (1, 0) k = z a k := fun k => by
    by_cases hk : k.val = 0
    · simp only [y, hk, ite_true, Γ0, z_zero]
    · simp only [y, hk, ite_false, cs1]
  have hΘz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 1 ≤ i → i < p → Θ ((s, t), z a i) =
      z (cs s) i := fun s hs t ht i h1 h2 => by
    have := hΘ (s, t) ⟨hs, ht⟩ ⟨i, h2⟩
    rw [hy0] at this
    simpa [y, show i ≠ 0 by omega] using this
  have hΘg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Θ ((s, t), 0) = Γ (s, t) :=
      fun s hs t ht => by
    have := hΘ (s, t) ⟨hs, ht⟩ ⟨0, hp⟩
    rw [hy0] at this
    simpa [y] using this
  have hinj : ∀ b {u v}, Θ (b, u) = Θ (b, v) → u = v := fun b u v h => by rw [← hM.left b u, h,
      hM.left]
  set TD : Set ℂ := (pt p (z a))ᶜ with hTD
  have mTD : ∀ {w}, w ∈ TD ↔ ∀ i < p, w ≠ z a i := fun {w} => by simp [hTD, pt]
  -- `Θ_{(s,t)}` avoids the marked points
  have AV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ TD, Θ ((s, t), w) ≠ Γ (s, t) ∧ ∀ i,
      1 ≤ i → i < p → Θ ((s, t), w) ≠ z (cs s) i := by
    intro s hs t ht w hw
    refine ⟨fun h => mTD.1 hw 0 hp ?_, fun i h1 h2 h => mTD.1 hw i h2 ?_⟩
    · exact hinj (s, t) (h.trans (hΘg s hs t ht).symm)
    · exact hinj (s, t) (h.trans (hΘz s hs t ht i h1 h2).symm)
  have AV' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, w ≠ Γ (s, t) → (∀ i, 1 ≤ i → i < p → w
      ≠ z (cs s) i) → Θ' ((s, t), w) ∈ TD := by
    intro s hs t ht w h1 h2
    refine mTD.2 fun i hi h => ?_
    have h3 : w = Θ ((s, t), z a i) := by rw [← h, hM.right]
    rcases Nat.eq_zero_or_pos i with rfl | h4
    · exact h1 (h3.trans (hΘg s hs t ht))
    · exact h2 i h4 hi (h3.trans (hΘz s hs t ht i h4 hi))
  exact ⟨cs, Γ, Θ, Θ', csc, cs0, cs1, Γ0, Γ1, Γ1', Γ0', hM, hΘ0, hΘz, hΘg, AV, AV'⟩

private lemma marking_homotopy {p : ℕ} (hp : 0 < p) {a c g1 : ℂ}
    {βK : ℕ → OpenPartialHomeomorph ℂ ℂ} {RK : ℕ → ℝ} {K : ℕ → Set ℂ}
    {πK σK : ℕ → ℂ → ℂ} (FK : Fam p K (z c) βK RK πK σK)
    (hg1 : ‖g1‖ < RK 0) (hzp : z c p ∈ K 0) (hzK : ∀ i ≤ p, z c i ∈ K i)
    (hzV : ∀ i, 1 ≤ i → i < p → z c i ∉ (βK 0).target)
    {Γ : ℝ × ℝ → ℂ} {Θ Θ' : (ℝ × ℝ) × ℂ → ℂ}
    (hM : Mot Θ Θ') (Γ0' : ∀ t ∈ Icc (0 : ℝ) 1, Γ (0, t) = βK 0 ((t : ℂ) * g1))
    (hΓ1 : Γ (0, 1) = z c p)
    (hAvoid : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ w ∈ (pt p (z a))ᶜ,
      Θ ((0, t), w) ≠ Γ (0, t) ∧ ∀ i, 1 ≤ i → i < p → Θ ((0, t), w) ≠ z c i)
    (hInverseAvoid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, w ≠ Γ (0, t) →
      (∀ i, 1 ≤ i → i < p → w ≠ z c i) → Θ' ((0, t), w) ∈ (pt p (z a))ᶜ) :
    Htp (pt p (z c))ᶜ {w | ∀ i, 1 ≤ i → i ≤ p → w ≠ z c i}
      (fun w => Θ ((0, 1), Θ' ((0, 0), w))) (gl p (Fam.V βK) σK) := by
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hΘc : ∀ b, Continuous fun w => Θ (b, w) := fun b => hM.cont.comp (by fun_prop)
  let col0 := FK.col 0 hp
  set TC : Set ℂ := (pt p (z c))ᶜ with hTC
  have mTC : ∀ {w}, w ∈ TC ↔ ∀ i < p, w ≠ z c i := fun {w} => by simp [hTC, pt]
  let sK := gl p (Fam.V βK) σK
  set T4 : Set ℂ := {w | ∀ i, 1 ≤ i → i ≤ p → w ≠ z c i} with hT4
  have hzc : ∀ {w}, w ≠ z c p → (∀ i, 1 ≤ i → i < p → w ≠ z c i) → w ∈ T4 := fun {w}
      h1 h2 i h3 h4 => by
    rcases h4.lt_or_eq with h5 | h5
    · exact h2 i h3 h5
    · rw [h5]; exact h1
  let mt : ℝ × ℂ → ℂ := fun x => x.2 + ((x.1 : ℂ) * g1) * ((max 0 (1 - ‖x.2‖ / RK 0) : ℝ) : ℂ)
  have hRp := col0.R_pos
  have mtc : Continuous mt := by
    simp only [mt]; fun_prop
  have mtne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, u ≠ 0 → mt (t, u) ≠ (t : ℂ) * g1 := by
    intro t ht u hu h
    simp only [mt] at h
    have h1 : ‖(t : ℂ) * g1‖ < RK 0 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hg1
    by_cases h2 : ‖u‖ < RK 0
    · have h3 : 0 < 1 - ‖u‖ / RK 0 := by rw [sub_pos, div_lt_one hRp]; exact h2
      rw [max_eq_right h3.le] at h
      have h4 : u = ((t : ℂ) * g1) * ((‖u‖ / RK 0 : ℝ) : ℂ) :=
          by push_cast at h ⊢; linear_combination h
      have h5 := congrArg norm h4
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)] at h5
      have h6 : 0 < ‖u‖ := norm_pos_iff.2 hu
      have h7 : ‖u‖ * RK 0 = ‖(t : ℂ) * g1‖ * ‖u‖ := by field_simp at h5; linarith
      nlinarith
    · have h3 : 1 - ‖u‖ / RK 0 ≤ 0 := by rw [sub_nonpos, one_le_div hRp]; exact not_lt.1 h2
      rw [max_eq_left h3] at h
      have h4 : u = (t : ℂ) * g1 := by push_cast at h; linear_combination h
      rw [h4] at h2; exact h2 h1
  have mtfar : ∀ t : ℝ, ∀ u, RK 0 ≤ ‖u‖ → mt (t, u) = u := fun t u hu => by
    have h3 : 1 - ‖u‖ / RK 0 ≤ 0 := by rw [sub_nonpos, one_le_div hRp]; exact hu
    simp only [mt, max_eq_left h3]; simp
  let mm : ℕ → ℝ × ℂ → ℂ := fun i x => if i = 0 then βK 0 (mt (x.1, (βK 0).symm x.2)) else x.2
  let MM : ℝ × ℂ → ℂ := fun x => gl p (Fam.V βK) (fun i w => mm i (x.1, w)) x.2
  have symm_far : ∀ w ∈ (βK 0).target, w ∉ βK 0 '' closedBall 0 (RK 0) → RK 0 ≤ ‖(βK 0).symm w‖ :=
      fun w hw h => by
    by_contra! h6
    exact h ⟨_, by rw [mem_closedBall_zero_iff]; exact h6.le, (βK 0).right_inv hw⟩
  have hmm0 : ∀ t : ℝ, ∀ w ∈ (βK 0).target, w ∉ βK 0 '' closedBall 0 (RK 0) → mm 0 (t, w) = w :=
      fun t w hw h => by
    simp only [mm, ite_true, mtfar t _ (symm_far w hw h), (βK 0).right_inv hw]
  have hsymm0 : ∀ w ∈ (βK 0).target, w ≠ 0 → (βK 0).symm w ≠ 0 := fun w hw h h1 => h (by
    rw [← (βK 0).right_inv hw, h1, col0.base]; rfl)
  have hββ : ∀ u, (βK 0).symm (βK 0 u) = u := fun u => (βK 0).left_inv (col0.source ▸ mem_univ u)
  have hmmne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ (βK 0).target, w ≠ 0 → mm 0 (t, w) ≠ Γ (0, t) :=
      fun t ht w hw h h1 => by
    rw [Γ0' t ht] at h1
    simp only [mm, ite_true] at h1
    have h2 := congrArg (βK 0).symm h1
    rw [hββ, hββ] at h2
    exact mtne t ht _ (hsymm0 w hw h) h2
  have mmc : ∀ i < p, ContinuousOn (mm i) (Icc 0 1 ×ˢ (TC ∩ Fam.V βK i)) := fun i hi => by
    by_cases h : i = 0
    · subst h
      simp only [mm, ite_true]
      exact col0.cts.comp_continuousOn (mtc.comp_continuousOn (continuousOn_fst.prodMk ((βK
          0).continuousOn_symm.comp continuousOn_snd fun x hx => hx.2.2)))
    · simp only [mm, h, ite_false]; exact continuousOn_snd
  have MMc : ContinuousOn MM (Icc 0 1 ×ˢ TC) := gl_cont FK.disj (fun i _ => (βK i).open_target)
      (fun i hi => (FK.col i hi).ball_closed (RK i))
    (fun i hi => (FK.col i hi).ball_sub (RK i)) mmc (fun i hi t ht w hw h => by
      by_cases h1 : i = 0
      · subst h1; exact hmm0 t w hw h
      · simp only [mm, h1, ite_false])
  have MM0 : ∀ w, MM (0, w) = w := fun w => by
    by_cases h1 : ∃ i < p, w ∈ Fam.V βK i
    · obtain ⟨i, hi, h2⟩ := h1
      simp only [MM, gl_mem FK.disj hi h2]
      by_cases h : i = 0
      · subst h; simp [mm, mt, (βK 0).right_inv h2]
      · simp only [mm, h, ite_false]
    · push Not at h1
      simp only [MM, gl_notMem h1]
  have MMne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ TC, MM (t, w) ≠ Γ (0, t) ∧ ∀ i, 1 ≤ i → i < p → MM (t, w)
      ≠ z c i := by
    intro t ht w hw
    have hΓV : Γ (0, t) ∈ (βK 0).target := by rw [Γ0' t ht]; exact col0.mem _
    by_cases h1 : ∃ i < p, w ∈ Fam.V βK i
    · obtain ⟨i, hi, h2⟩ := h1
      simp only [MM, gl_mem FK.disj hi h2]
      by_cases h : i = 0
      · subst h
        refine ⟨hmmne t ht w h2 (mTC.1 hw 0 hp), fun j h3 h4 h5 => ?_⟩
        have h6 : z c j ∈ (βK 0).target := by rw [← h5]; simp only [mm, ite_true]; exact col0.mem _
        exact hzV j h3 h4 h6
      · simp only [mm, h, ite_false]
        exact ⟨fun h3 => disjoint_left.1 (FK.disj i hi 0 hp h) h2 (h3 ▸ hΓV), fun j _ h4 => mTC.1
            hw j h4⟩
    · push Not at h1
      simp only [MM, gl_notMem h1]
      exact ⟨fun h3 => h1 0 hp (h3 ▸ hΓV), fun j _ h4 => mTC.1 hw j h4⟩
  have G1 : Htp TC T4 (fun w => Θ ((0, 1), Θ' ((0, 0), w))) (fun w => MM (1, w)) := by
    refine ⟨fun x => Θ ((0, 1), Θ' ((0, x.1), MM x)), ?_, fun w hw => by simp only [MM0],
        fun w hw => by simp only [hM.right], ?_⟩
    · exact (hΘc _).comp_continuousOn (hM.cont'.comp_continuousOn ((by fun_prop : ContinuousOn
        (fun x : ℝ × ℂ => ((0 : ℝ), x.1)) _).prodMk MMc))
    · rintro ⟨t, w⟩ ⟨ht, hw⟩
      have h1 := MMne t ht w hw
      have h2 := hAvoid I1 _ (hInverseAvoid t ht _ h1.1 h1.2)
      rw [hΓ1] at h2
      exact hzc h2.1 h2.2
  have G2 : Htp TC T4 (fun w => MM (1, w)) sK := by
    have hy : ∀ i < p, (fun i => if i = 0 then z c p else z c i) i ∈ (βK i).target := fun i hi => by
      by_cases h : i = 0
      · simp only [h, ite_true]; exact col0.sub hzp
      · simp only [h, ite_false]; exact (FK.col i hi).x_mem
    have hσm : ∀ i < p, ∀ w ∈ (βK i).target, w ≠ z c i → σK i w ∈ (βK i).target ∧ σK i w ≠ (fun i
        => if i = 0 then z c p else z c i) i := fun i hi w hw h => by
      refine ⟨(FK.col i hi).σ_mem hw h, fun h1 => (FK.col i hi).maps' w h ?_⟩
      rw [h1]
      by_cases h : i = 0
      · simp only [h, ite_true]; exact hzp
      · simp only [h, ite_false]; exact hzK i hi.le
    have h1 := FK.htp (y := fun i => if i = 0 then z c p else z c i) hy (A := fun i w => mm i (1,
        w)) (B := σK)
      (fun i hi => ((mmc i hi).comp (f := fun w : ℂ => ((1 : ℝ), w)) (by fun_prop)
          fun w hw => ⟨I1, FK.not_pt hi hw.1 hw.2, hw.1⟩))
      (fun i hi => (FK.col i hi).cont'.mono fun w hw => hw.2) (fun i hi w hw h => by
        by_cases h1 : i = 0
        · subst h1
          refine ⟨by simp only [mm, ite_true]; exact col0.mem _, ?_⟩
          have := hmmne 1 I1 w hw h
          rw [hΓ1] at this
          simpa only [ite_true] using this
        · simp only [mm, h1, ite_false]; exact ⟨hw, h⟩) hσm (fun i hi w hw h => by
        by_cases h1 : i = 0
        · subst h1; exact hmm0 1 w hw h
        · simp only [mm, h1, ite_false]) (fun i hi w _ h => (FK.col i hi).off' w h)
    refine h1.mono Subset.rfl fun w hw i h3 h4 h5 => hw ?_
    rcases h4.lt_or_eq with h6 | h6
    · exact ⟨i, h6, by simp only [show i ≠ 0 by omega, ite_false]; exact h5⟩
    · exact ⟨0, hp, by simp only [ite_true]; rw [← h6]; exact h5⟩
  exact G1.trans G2

private lemma critical_orbit_mem_primitive_cycle {p : ℕ} {c : ℂ} {φ : ℂ → ℂ}
    {K : ℕ → Set ℂ} (hK : PrimCyc (fun w => f c (φ w)) p K) (hφ0 : φ 0 = 0)
    (hφ : ∀ i, 1 ≤ i → i < p → φ (z c i) = z c i) : ∀ i ≤ p, z c i ∈ K i := by
  intro i
  induction i with
  | zero => exact fun _ => hK.zero_mem
  | succ i ih =>
    intro hi
    rw [← hK.step i (by omega)]
    refine ⟨z c i, ih (by omega), ?_⟩
    have : φ (z c i) = z c i := by
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact hφ0
      · exact hφ i h1 (by omega)
    simp only [this]
    rw [z_succ]; rfl

private lemma marking_perturbation_homotopy (hDC : DiskChart) {p : ℕ} (hp : 0 < p)
    {c : ℂ} {E V C : Set ℂ} (A : Adm c p E V) {φ : ℂ ≃ₜ ℂ} (hC : IsCompact C)
    (hCE : C ⊆ E) (hφ0 : φ 0 = 0) (hsymmC : ∀ w ∉ C, φ.symm w = w) :
    Htp (pt p (z c))ᶜ (pt p (z c))ᶜ (fun w => w) φ.symm := by
  have hzE : ∀ i, 1 ≤ i → i < p → z c i ∉ E := fun i h1 h2 h => A.z_notMem h1 h2 (A.sub' h)
  set TC : Set ℂ := (pt p (z c))ᶜ with hTC
  obtain ⟨βE, sE, tE, bE⟩ := hDC E A.disk' (isBounded_ball.subset (A.sub'.trans A.sub8))
      0 A.zero_mem
  have s3 : Htp TC TC (fun w => w) φ.symm := by
    have h1 := htp_one sE hC (by rw [tE]; exact hCE) (φ := φ.symm)
        hsymmC (by rw [bE, Homeomorph.symm_apply_eq]; exact hφ0.symm)
      (S := {w | ∃ i, 1 ≤ i ∧ i < p ∧ w = z c i})
        (by rintro _ ⟨i, h1, h2, rfl⟩; rw [tE]; exact hzE i h1 h2)
    have e : (insert (βE 0) {w | ∃ i, 1 ≤ i ∧ i < p ∧ w = z c i})ᶜ = TC := by
      rw [hTC, bE]; congr 1; ext w; constructor
      · rintro (rfl | ⟨i, h1, h2, h3⟩)
        · exact ⟨0, hp, rfl⟩
        · exact ⟨i, h2, h3⟩
      · rintro ⟨i, h1, h2⟩
        rcases Nat.eq_zero_or_pos i with rfl | h3
        · exact Or.inl h2
        · exact Or.inr ⟨i, h3, h1, h2⟩
    rwa [e] at h1
  exact s3

/-- **Lemma 7.5** (first and main assertion). `E ⋐ V` is an admissible pair for `c` whose class
lies in the component of the constant class at `a`; `φ` is a homeomorphism of
the plane (the paper: an orientation preserving diffeomorphism; the support condition already
makes a homeomorphism orientation preserving) that fixes `0` and is the
identity off a compact subset of `E`; `F = f_c ∘ φ` has the primitive cycle `K` with `K 0 ⊆ E`.
Then `F` is marked by `P = f_a`. Hypotheses beyond the paper's:
the ACCEPTED topological facts `DiskChart`, `CollapseFact`. -/
theorem lemma_7_5 (hDC : DiskChart) (hCF : CollapseFact) {p : ℕ} (hp : 0 < p) {c a : ℂ}
    {E V : Set ℂ} (A : Adm c p E V) (hcl : ClassIn c p V a)
    {φ : ℂ ≃ₜ ℂ} (hφ0 : φ 0 = 0) {C : Set ℂ} (hC : IsCompact C) (hCE : C ⊆ E) (hφ : ∀ w ∉ C, φ w =
        w) {K : ℕ → Set ℂ}
    (hK : PrimCyc (fun w => f c (φ w)) p K) (hKE : K 0 ⊆ E) {D : ℕ → Set ℂ} (hD : Basin a p D) :
    ∃ h h' : ℂ → ℂ, Marks (f a) (fun w => f c (φ w)) p D K h h' := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hcX := A.mem_Xp
  have hzE : ∀ i, 1 ≤ i → i < p → z c i ∉ E := fun i h1 h2 h => A.z_notMem h1 h2 (A.sub' h)
  have hzK := critical_orbit_mem_primitive_cycle hK hφ0
    (fun i h1 h2 => hφ _ fun h => hzE i h1 h2 (hCE h))
  have hzp : z c p ∈ K 0 := hK.cyc ▸ hzK p le_rfl
  -- disks and collapses
  obtain ⟨βK, RK, πK, σK, FK, hN⟩ := exists_fam hCF hK.compact hK.conn hK.full (x := z c)
      (fun i hi => hzK i hi.le) hK.disj
    (N := fun i => if i = 0 then V else univ) (fun i hi => by
      by_cases h : i = 0
      · simp only [h, ite_true]; exact ⟨A.disk.1, hKE.trans A.sub'⟩
      · simp only [h, ite_false]; exact ⟨isOpen_univ, subset_univ _⟩)
  have hNV : (βK 0).target ⊆ V := by simpa using hN 0 hp
  obtain ⟨βD, RD, πD, σD, FD, -⟩ := exists_fam hCF hD.compact hD.conn hD.full (x := z a)
      hD.mem hD.disj
    (N := fun _ => univ) (fun i hi => ⟨isOpen_univ, subset_univ _⟩)
  have col0 := FK.col 0 hp
  obtain ⟨g1, hg1, hg1'⟩ := col0.core hzp
  rw [mem_ball_zero_iff] at hg1
  -- a path from `0` to `z_p` in the small disk about `K 0`
  let q₀ : PathSpace p := ⟨(c, ⟨fun t => βK 0 (((t : ℝ) : ℂ) * g1), col0.cts.comp (by fun_prop)⟩),
      hcX, by simp [col0.base],
    by simp [hg1'], fun t i h1 h2 h => A.z_notMem h1 h2 (hNV (h ▸ col0.mem _))⟩
  obtain ⟨ha, h0, q, hq1, hq2, hq3⟩ := hcl
  obtain ⟨βV, sV, tV, -⟩ := hDC V A.disk (isBounded_ball.subset A.sub8) 0 (A.sub' A.zero_mem)
  have hqq : q ≈ q₀ := path_unique hq1 sV (fun i h1 h2 => by rw [tV, hq1]; exact A.z_notMem h1 h2)
      (by rw [tV]; exact hq2)
    (by rw [tV]; exact fun t => hNV (col0.mem _))
  have hJ : Joined (constPath ha h0) q₀ := (mem_component_iff _ _).1 (Quotient.sound hqq ▸ hq3)
  obtain ⟨cs, Γ, Θ, Θ', csc, cs0, cs1, Γ0, Γ1, Γ1', Γ0', hM, hΘ0, hΘz, hΘg, AV, AV'⟩ :=
    exists_marking_motion (β := βK 0) (g1 := g1) hp hJ rfl (fun _ => rfl)
  have hΘc : ∀ b, Continuous fun w => Θ (b, w) := fun b => hM.cont.comp (by fun_prop)
  have hΘc' : ∀ b, Continuous fun w => Θ' (b, w) := fun b => hM.cont'.comp (by fun_prop)
  set TD : Set ℂ := (pt p (z a))ᶜ with hTD
  set TC : Set ℂ := (pt p (z c))ᶜ with hTC
  have mTD : ∀ {w}, w ∈ TD ↔ ∀ i < p, w ≠ z a i := fun {w} => by simp [hTD, pt]
  have mTC : ∀ {w}, w ∈ TC ↔ ∀ i < p, w ≠ z c i := fun {w} => by simp [hTC, pt]
  -- the sets
  set XD : Set ℂ := (un p D)ᶜ with hXD
  set XK : Set ℂ := (un p K)ᶜ with hXK
  set Ω : Set ℂ := f a ⁻¹' XD with hΩ
  obtain ⟨πDh, σDh, -, -⟩ := FD.homeo
  obtain ⟨πKh, σKh, hKl, hKr⟩ := FK.homeo
  set pD : ℂ → ℂ := gl p (Fam.V βD) πD with hpD
  set sK : ℂ → ℂ := gl p (Fam.V βK) σK with hsK
  set pK : ℂ → ℂ := gl p (Fam.V βK) πK with hpK
  have hneg : ∀ w ∈ Ω, -w ∈ Ω := fun w hw => by
    rw [hΩ, mem_preimage] at hw ⊢; unfold f at hw ⊢; rwa [neg_sq]
  have haX : a ∉ XD := fun h => h (by
    have := hD.maps (z a 0) ⟨0, hp, hD.mem 0 hp⟩
    simpa [f] using this)
  have hΩX : Ω ⊆ XD := fun w hw h => hw (hD.maps w h)
  have hza : ∀ i, 1 ≤ i → i ≤ p → ∀ {w}, w ∈ TD → w ≠ z a i := fun i h1 h2 w hw h => by
    rcases h2.lt_or_eq with h3 | h3
    · exact mTD.1 hw i h3 h
    · rw [h3, h0] at h; exact mTD.1 hw 0 hp h
  -- stage 1: from the inclusion to the collapse of `D`
  have HD := FD.htp_π
  obtain ⟨H1, a1, a2, a3, a4⟩ := id HD
  obtain ⟨r1, b1, b2, b3, b4⟩ := stage (a := a) (p := p) hp (Ω := Ω) (X := XD) (T := TD)
      (fun w hw => hw) hneg (cc := fun _ => a) continuousOn_const a1
    (fun t ht w hw i h1 h2 => hza i h1 h2 (a4 ⟨ht, hw⟩)) (U := fun x => x.2) continuousOn_snd (fun
        t ht w hw => mTD.2 hw) (r₀ := fun w => w) continuousOn_id
    (fun w hw => by simp only [a2 _ hw]; rfl) (fun w hw => rfl)
  simp only at b4
  -- stage 2: along the constant configuration at `a`
  have hpDc : ContinuousOn pD XD := πDh.1
  have hpDm : MapsTo pD XD TD := πDh.2.1
  obtain ⟨r2, d1, d2, d3, d4⟩ := stage (a := a) (p := p) hp (Ω := Ω) (X := XD) (T := TD)
      (fun w hw => hw) hneg (cc := fun _ => a) continuousOn_const
    (v := fun x => Θ ((1, x.1), pD x.2)) (hM.cont.comp_continuousOn ((by fun_prop : ContinuousOn
        (fun x : ℝ × ℂ => ((1 : ℝ), x.1)) _).prodMk
      (hpDc.comp continuousOn_snd fun x hx => hx.2)))
    (fun t ht w hw i h1 h2 => by
      have := AV 1 I1 t ht _ (hpDm hw)
      rw [Γ1', cs1] at this
      rcases h2.lt_or_eq with h3 | h3
      · exact this.2 i h1 h3
      · rw [h3, h0]; exact this.1) (U := fun x => x.2) continuousOn_snd (fun t ht w hw => mTD.2
          hw) (r₀ := r1) b1
    (fun w hw => by simp only [hΘ0]; rw [b2 w hw, a3 _ hw]) b3
  simp only at d4
  -- stage 3: along the path from `a` to `c`
  have hs1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2],
      by linarith [ht.1]⟩
  have hΘ0' : ∀ w, Θ' ((1, 0), w) = w := fun w => by
    have := hM.left (1, 0) w
    rwa [hΘ0] at this
  obtain ⟨r3, e1, e2, e3, e4⟩ := stage (a := a) (p := p) hp (Ω := Ω) (X := XD) (T := TD)
      (fun w hw => hw) hneg (cc := fun t => cs (1 - t))
    (csc.comp (by fun_prop)).continuousOn
    (v := fun x => Θ ((1 - x.1, 1), pD x.2)) (hM.cont.comp_continuousOn ((by fun_prop :
        ContinuousOn (fun x : ℝ × ℂ => ((1 - x.1 : ℝ), (1 : ℝ))) _).prodMk
      (hpDc.comp continuousOn_snd fun x hx => hx.2)))
    (fun t ht w hw i h1 h2 => by
      have := AV (1 - t) (hs1 t ht) 1 I1 _ (hpDm hw)
      rw [Γ1] at this
      rcases h2.lt_or_eq with h3 | h3
      · exact this.2 i h1 h3
      · rw [h3]; exact this.1) (U := fun x => Θ' ((1 - x.1, 0), x.2)) (hM.cont'.comp (by
          fun_prop)).continuousOn
    (fun t ht w hw => AV' (1 - t) (hs1 t ht) 0 I0 w (by rw [Γ0]; exact hw 0 hp) fun i h1 h2 => hw
        i h2) (r₀ := r2) d1
    (fun w hw => by simp only [sub_zero, cs1]; exact d2 w hw) d3
  simp only [sub_zero, sub_self, hΘ0'] at e4
  simp only [sub_self, cs0] at e2
  have hG := marking_homotopy hp FK hg1 hzp hzK
    (fun i h1 h2 hw => A.z_notMem h1 h2 (hNV hw)) hM Γ0'
    (by rw [Γ1, cs0]) (fun ht w hw => by simpa only [cs0] using AV 0 I0 _ ht w hw)
    (fun t ht w h1 h2 => AV' 0 I0 t ht w h1 (by simpa only [cs0] using h2))
  obtain ⟨G, g1', g2, g3, g4⟩ := hG
  -- stage 4: at `c`
  have hΘ00 : HomeoOn TD TC (fun w => Θ ((0, 0), w)) := by
    refine ⟨(hΘc _).continuousOn, fun w hw => ?_, fun w => Θ' ((0, 0), w), (hΘc' _).continuousOn,
        fun w hw => ?_, fun w _ => hM.left _ _, fun w _ => hM.right _ _⟩
    · have := AV 0 I0 0 I0 w hw
      rw [Γ0, cs0] at this
      refine mTC.2 fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact this.1
      · exact this.2 i h1 hi
    · exact AV' 0 I0 0 I0 w (by rw [Γ0]; exact mTC.1 hw 0 hp)
        (by rw [cs0]; exact fun i _ h2 => mTC.1 hw i h2)
  have hh := (πDh.trans hΘ00)
  obtain ⟨r, k1, k2, k3, k4⟩ := stage (a := a) (p := p) hp (Ω := Ω) (X := XD) (T := TD)
      (fun w hw => hw) hneg (cc := fun _ => c) continuousOn_const
    (v := fun x => G (x.1, Θ ((0, 0), pD x.2))) (g1'.comp (continuousOn_fst.prodMk (hh.1.comp
        continuousOn_snd fun x hx => hx.2)) fun x hx => ⟨hx.1, hh.2.1 hx.2⟩)
    (fun t ht w hw => g4 ⟨ht, hh.2.1 hw⟩) (U := fun x => Θ' ((0, 0), x.2)) (hM.cont'.comp (by
        fun_prop)).continuousOn
    (fun t ht w hw => AV' 0 I0 0 I0 w (by rw [Γ0]; exact hw 0 hp)
        (by rw [cs0]; exact fun i _ h2 => hw i h2)) (r₀ := r3) e1
    (fun w hw => by simp only [g2 _ (hh.2.1 hw), hM.left]; exact e2 w hw) e3
  simp only at k4
  set h : ℂ → ℂ := fun w => sK (Θ ((0, 0), pD w)) with hhdef
  have hhom : HomeoOn XD XK h := hh.trans σKh
  have hr2 : ∀ w ∈ Ω, r w ^ 2 + c = h (f a w) := fun w hw => by rw [k2 w hw, g3 _ (hh.2.1 hw)]
  have hcK : c ∉ XK := fun h => h (by
    by_cases h1 : 1 < p
    · exact ⟨1, h1, by simpa using hzK 1 h1.le⟩
    · obtain rfl : p = 1 := by omega
      exact ⟨0, hp, by simpa using hzp⟩)
  have hrh := root_homeo hhom haX k1 hr2 k3 hcK
  -- the lift `h'`
  have hsymmC : ∀ w ∉ C, φ.symm w = w := fun w hw => by
    rw [Homeomorph.symm_apply_eq]; exact (hφ w hw).symm
  have hFh : HomeoOn (f c ⁻¹' XK) ((fun w => f c (φ w)) ⁻¹' XK) φ.symm :=
    ⟨φ.symm.continuous.continuousOn, fun w hw => by simpa using hw, φ, φ.continuous.continuousOn,
        fun w hw => hw, fun w _ => by simp, fun w _ => by simp⟩
  have hFK : ∀ w ∈ un p K, f c (φ w) ∈ un p K := by
    rintro w ⟨i, hi, hw⟩
    have h1 : f c (φ w) ∈ K (i + 1) := by rw [← hK.step i hi]; exact ⟨w, hw, rfl⟩
    by_cases h2 : i + 1 < p
    · exact ⟨i + 1, h2, h1⟩
    · obtain rfl : p = i + 1 := by omega
      exact ⟨0, hp, hK.cyc ▸ h1⟩
  -- the homotopy in the complement of the marked points
  have s1 : Htp Ω TC (fun w => Θ ((0, 0), w)) r := by
    have t1 : Htp Ω TD (fun w => w) (fun w => Θ' ((0, 0), r w)) := ((b4.trans d4).trans e4).trans k4
    exact (t1.comp_left hΘ00.1 hΘ00.2.1).congr (fun _ _ => rfl) (fun w _ => (hM.right _ _).symm)
  have s2 : Htp Ω TC (fun w => Θ ((0, 0), w)) h :=
    ((HD.mono hΩX Subset.rfl).comp_left hΘ00.1 hΘ00.2.1).trans (FK.htp_σ.comp_right (hh.1.mono
        hΩX) (hh.2.1.mono_left hΩX))
  have s3 := marking_perturbation_homotopy hDC hp A hC hCE hφ0 hsymmC
  have s4 : Htp Ω TC (fun w => φ.symm (r w)) h :=
    ((s3.comp_right s1.contOn_right s1.maps_right).symm.trans s1.symm).trans s2
  -- and in the complement of the continua
  have hKT : XK ⊆ TC := fun w hw h => hw (by obtain ⟨i, h1, h2⟩ := h; exact ⟨i, h1,
      h2 ▸ hzK i h1.le⟩)
  have s5 : Htp XK XK (fun w => w) sK :=
    (((FK.htp_σ.comp_right πKh.1 πKh.2.1).comp_left σKh.1 σKh.2.1)).congr (fun w hw => (hKl w
        hw).symm) (fun w hw => (congrArg sK (hKl w hw)).symm)
  have hh'm : MapsTo (fun w => φ.symm (r w)) Ω XK := fun w hw h1 => (hFh.2.1 (hrh.2.1 hw))
      (hFK _ h1)
  have hhm : MapsTo h Ω XK := fun w hw => hhom.2.1 (hΩX hw)
  have s6 : Htp Ω XK (fun w => φ.symm (r w)) h :=
    ((s5.comp_right s4.contOn_left hh'm).trans (s4.comp_left σKh.1 σKh.2.1)).trans (s5.comp_right
        s4.contOn_right hhm).symm
  refine ⟨h, fun w => φ.symm (r w), hhom, hrh.trans hFh, fun w hw => ?_, s6, fun i hi U hU hKU =>
      ?_, ?_⟩
  · simp only [Homeomorph.apply_symm_apply]; exact hr2 w hw
  · obtain ⟨W, w1, w2, w3⟩ := FK.toward' hi hU hKU
    have w4 : IsOpen ((fun w => Θ ((0, 0), w)) ⁻¹' W) := w1.preimage (hΘc _)
    have w5 : z a i ∈ (fun w => Θ ((0, 0), w)) ⁻¹' W := by
      rw [mem_preimage]
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · rw [z_zero, hΘg 0 I0 0 I0, Γ0]; exact w2
      · rw [hΘz 0 I0 0 I0 i h1 hi, cs0]; exact w2
    obtain ⟨W', v1, v2, v3⟩ := FD.toward hi w4 w5
    exact ⟨W', v1, v2, fun w hw hwD => w3 _ (v3 w hw hwD) (hh.2.1 hwD)⟩
  · obtain ⟨r1, m1⟩ := FD.far (h := πD) fun i hi => (FD.col i hi).off
    obtain ⟨r2, m2⟩ := FK.far (h := σK) fun i hi => (FK.col i hi).off'
    obtain ⟨r3, m3⟩ := hM.far
    refine ⟨max r1 (max r2 r3), fun w hw => ?_⟩
    have n1 := (le_max_left _ _).trans hw
    have n2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
    have n3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
    simp only [hhdef, hpD, hsK]
    rw [m1 w n1, m3 _ w n3, m2 w n2]

/-! ## 6. Plane topology and quadratic-like restrictions -/

/-- If `W` is a neighborhood of the closed set `K` and `W \ K` is connected, then so is `ℂ \ K`. -/
lemma compl_preconn {K W : Set ℂ} (hK : IsClosed K) (hne : K.Nonempty) (hW : IsOpen W)
    (hKW : K ⊆ W) (hc : IsPreconnected (W \ K)) :
    IsPreconnected Kᶜ := by
  rcases (Kᶜ).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]; exact isPreconnected_empty
  have meet : ∀ x ∈ Kᶜ, ∃ y ∈ W \ K, y ∈ connectedComponentIn Kᶜ x := by
    intro x hx
    by_contra! hcon
    have ho : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
    have hcl : IsClosed (connectedComponentIn Kᶜ x) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      by_cases hyK : y ∈ K
      · obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hy W hW (hKW hyK)
        exact absurd hw2 (hcon w ⟨hw1, connectedComponentIn_subset _ _ hw2⟩)
      · obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hy _ (hK.isOpen_compl.connectedComponentIn (x :=
          y)) (mem_connectedComponentIn hyK)
        rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
        exact mem_connectedComponentIn hyK
    have := IsClopen.eq_univ ⟨hcl, ho⟩ ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨k, hk⟩ := hne
    exact connectedComponentIn_subset Kᶜ x (this ▸ mem_univ k) hk
  obtain ⟨y₀, hy₀, hy₀'⟩ := meet x₀ hx₀
  have key : ∀ x ∈ Kᶜ, x ∈ connectedComponentIn Kᶜ y₀ := fun x hx => by
    obtain ⟨y, hy, hy'⟩ := meet x hx
    have h1 : y ∈ connectedComponentIn Kᶜ y₀ := hc.subset_connectedComponentIn hy₀ (fun _ h =>
        h.2) hy
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq hy']
    exact mem_connectedComponentIn hx
  have : Kᶜ = connectedComponentIn Kᶜ y₀ := Subset.antisymm key (connectedComponentIn_subset _ _)
  rw [this]; exact isPreconnected_connectedComponentIn

/-- There is no continuous square root on a connected symmetric set without `0`. -/
lemma no_root {K : Set ℂ} (hKc : IsConnected K) (hs : ∀ w ∈ K, -w ∈ K) (h0 : (0 : ℂ) ∉ K)
    {r : ℂ → ℂ} (hqc : ContinuousOn r K) (hq : ∀ w ∈ K, r w ^ 2 = w) : False := by
  obtain ⟨w₀, hw₀⟩ := hKc.nonempty
  have hq0 : ∀ w ∈ K, r w ≠ 0 := fun w hw h => h0 (by have := hq w hw; rw [h] at this; simpa [←
      this] using hw)
  have hqc' : ContinuousOn (fun w => r (-w) / r w) K := (hqc.comp continuousOn_neg fun w hw => hs
      w hw).div hqc hq0
  have hsq : ∀ w ∈ K, (r (-w) / r w) ^ 2 = -1 := fun w hw => by
    have : w ≠ 0 := fun h => h0 (h ▸ hw)
    rw [div_pow, hq w hw, hq _ (hs w hw)]; field_simp
  have hconst := hKc.isPreconnected.eq_of_sq_eq hqc' (continuousOn_const (c := r (-w₀) / r w₀))
      (fun w hw => by
    simp only [Pi.pow_apply]; rw [hsq w hw, hsq w₀ hw₀]) (fun {w} _ h => by
    have := hsq w₀ hw₀; rw [h] at this; norm_num at this) hw₀ rfl (hs _ hw₀)
  simp only [neg_neg] at hconst
  have h1 := hq0 _ hw₀
  have h2 := hq0 _ (hs _ hw₀)
  have h3 := hsq w₀ hw₀
  rw [pow_two] at h3
  nth_rw 1 [← hconst] at h3
  rw [div_mul_div_cancel₀ h2, div_self h1] at h3
  norm_num at h3

/-- A symmetric full continuum contains `0`. -/
lemma zero_mem_of_symm {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hKf : IsPreconnected
    Kᶜ) (hs : ∀ w ∈ K, -w ∈ K) : (0 : ℂ) ∈ K := by
  by_contra h0
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨w₀, hw₀⟩ := hKc.nonempty
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hw₀)
  have hRK : ((R + 1 : ℝ) : ℂ) ∈ Kᶜ := fun h => by
    have := hR _ h
    rw [norm_real, Real.norm_of_nonneg (by linarith)] at this; linarith
  have hpc : IsPathConnected Kᶜ := (hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1
      ⟨⟨0, h0⟩, hKf⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hRK _ h0
  have hre : ∀ w ∈ K, ((R + 1 : ℝ) : ℂ) - w ∈ slitPlane := fun w hw => by
    left
    have := (Complex.re_le_norm w).trans (hR w hw)
    simp; linarith
  obtain ⟨r, r1, r2, -⟩ := lift_sq (A := K) (g := fun x => x.2 - γ.extend x.1)
      ((continuous_snd.sub (γ.continuous_extend.comp continuous_fst)).continuousOn)
    (fun x hx h => by
      have h1 : γ.extend x.1 ∈ Kᶜ := by
        rw [Path.extend_apply γ hx.1]; exact hγ _
      exact h1 (sub_eq_zero.1 h ▸ hx.2)) (r₀ := fun w => I * (((R + 1 : ℝ) : ℂ) - w) ^ (1 / 2 : ℂ))
    (continuousOn_const.mul (ContinuousOn.cpow (by fun_prop) continuousOn_const hre))
        (fun w hw => by
      have h1 : (((R + 1 : ℝ) : ℂ) - w) ≠ 0 := slitPlane_ne_zero (hre w hw)
      rw [mul_pow, I_sq, ← Complex.cpow_nat_mul]
      simp)
  exact no_root hKc hs h0 (r1.comp (f := fun w => ((1 : ℝ), w)) (by fun_prop) fun w hw => ⟨by
      simp, hw⟩) fun w hw => by
    change r (1, w) ^ 2 = w
    rw [r2 (1, w) ⟨by simp, hw⟩]; simp

/-- **Quadratic-like restriction** `g : U' → U` with connected filled Julia set `K`: disks `U' ⋐
U`, `g` holomorphic and proper of degree two on `U'` (one value `v`
has a double preimage, all others have two), and `K`, the set of points that never leave `U'`, is
connected. -/
structure QuadLike (g : ℂ → ℂ) (U' U K : Set ℂ) : Prop where
  disk' : Funnel.IsDisk U'
  disk : Funnel.IsDisk U
  compact : IsCompact (closure U')
  sub : closure U' ⊆ U
  holo : DifferentiableOn ℂ g U'
  image : g '' U' = U
  proper : ∀ C ⊆ U, IsCompact C → IsCompact (U' ∩ g ⁻¹' C)
  two : ∃ v ∈ U, (∃ ζ₀, U' ∩ g ⁻¹' {v} = {ζ₀}) ∧ ∀ w ∈ U, w ≠ v → (U' ∩ g ⁻¹' {w}).ncard = 2
  filled : K = {ζ | ∀ n, g^[n] ζ ∈ U'}
  conn : IsConnected K

namespace QuadLike
variable {g : ℂ → ℂ} {U' U K : Set ℂ} (H : QuadLike g U' U K)
include H

lemma sub_U : K ⊆ U' := fun ζ h => by rw [H.filled] at h; exact h 0

lemma maps {ζ : ℂ} (h : ζ ∈ K) : g ζ ∈ K := by
  rw [H.filled] at h ⊢
  exact fun n => by have := h (n + 1); rwa [Function.iterate_succ_apply] at this

lemma pull {ζ : ℂ} (h : ζ ∈ U') (h1 : g ζ ∈ K) : ζ ∈ K := by
  rw [H.filled] at h1 ⊢
  intro n
  cases n with
  | zero => exact h
  | succ n => rw [Function.iterate_succ_apply]; exact h1 n

lemma image_K : g '' K = K := by
  refine Subset.antisymm (by rintro _ ⟨ζ, h, rfl⟩; exact H.maps h) fun w hw => ?_
  obtain ⟨ζ, h1, rfl⟩ := H.image.symm.subset (H.sub (subset_closure (H.sub_U hw)))
  exact ⟨ζ, H.pull h1 hw, rfl⟩

lemma isCompact_K : IsCompact K := by
  have hL := H.proper (closure U') H.sub H.compact
  have hKL : K ⊆ U' ∩ g ⁻¹' closure U' := fun ζ h => ⟨H.sub_U h, subset_closure (H.sub_U (H.maps
      h))⟩
  have h1 : closure K ⊆ U' := (hL.isClosed.closure_subset_iff.2 hKL).trans inter_subset_left
  have h2 : ∀ ζ ∈ closure K, g ζ ∈ closure K := by
    have : MapsTo g (closure K) (closure K) := MapsTo.closure_of_continuousOn (fun ζ h => H.maps
        h) (H.holo.continuousOn.mono h1)
    exact this
  refine hL.of_isClosed_subset (isClosed_of_closure_subset fun ζ h => ?_) hKL
  rw [H.filled]
  intro n
  have : g^[n] ζ ∈ closure K := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact h2 _ ih
  exact h1 this

lemma finite {ζ : ℂ} (h : ζ ∈ U') : (U' ∩ g ⁻¹' {g ζ}).Finite := by
  obtain ⟨v, -, ⟨ζ₀, h1⟩, h2⟩ := H.two
  by_cases h3 : g ζ = v
  · rw [h3, h1]; exact finite_singleton _
  · exact finite_of_ncard_ne_zero (by rw [h2 _ (H.image ▸ ⟨ζ, h, rfl⟩) h3]; norm_num)

lemma not_const {ζ : ℂ} (h : ζ ∈ U') : ¬ ∀ᶠ ξ in 𝓝 ζ, g ξ = g ζ := fun h1 => by
  have h2 : U' ∩ g ⁻¹' {g ζ} ∈ 𝓝 ζ := by
    filter_upwards [h1, H.disk'.1.mem_nhds h] with ξ h3 h4 using ⟨h4, h3⟩
  exact (infinite_of_mem_nhds ζ h2) (H.finite h)

lemma analytic {ζ : ℂ} (h : ζ ∈ U') : AnalyticAt ℂ g ζ := H.holo.analyticAt (H.disk'.1.mem_nhds h)

/-- The filled Julia set is full. -/
lemma full : IsPreconnected Kᶜ := by
  have hKc := H.isCompact_K
  obtain ⟨R, hR⟩ := H.compact.isBounded.exists_norm_le
  have hun : ¬ U'ᶜ ⊆ closedBall 0 (max R 0) := fun h => by
    have h1 : (((max R 0) + 1 : ℝ) : ℂ) ∉ closedBall (0 : ℂ) (max R 0) := by
      rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have h2 : (((max R 0) + 1 : ℝ) : ℂ) ∉ U' := fun h3 => h1 (by
      rw [mem_closedBall_zero_iff]; exact (hR _ (subset_closure h3)).trans (le_max_left _ _))
    exact h1 (h h2)
  obtain ⟨o, ho⟩ : (U'ᶜ).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; exact hun (h ▸ empty_subset _)
  set W := connectedComponentIn Kᶜ o with hW
  have hoK : o ∈ Kᶜ := fun h => ho (H.sub_U h)
  have hUW : U'ᶜ ⊆ W := H.disk'.2.2.subset_connectedComponentIn ho fun x hx h => hx (H.sub_U h)
  have hWo : IsOpen W := hKc.isClosed.isOpen_compl.connectedComponentIn
  suffices h : Kᶜ ⊆ W by
    rw [Subset.antisymm h (connectedComponentIn_subset _ _)]; exact
        isPreconnected_connectedComponentIn
  -- a point outside `K ∪ W` is mapped outside `K ∪ W`
  have key : ∀ ξ, ξ ∉ K → ξ ∉ W → g ξ ∉ K ∧ g ξ ∉ W := by
    intro ξ h1 h2
    have hξU : ξ ∈ U' := by by_contra h; exact h2 (hUW h)
    refine ⟨fun h => h1 (H.pull hξU h), fun h3 => ?_⟩
    set C := connectedComponentIn Kᶜ ξ with hC
    have hCo : IsOpen C := hKc.isClosed.isOpen_compl.connectedComponentIn
    have hCW : ∀ x ∈ C, x ∉ W := fun x hx hxW => h2 (by
      rw [hW, connectedComponentIn_eq hxW, ← connectedComponentIn_eq hx]; exact
          mem_connectedComponentIn h1)
    have hCU : C ⊆ U' := fun x hx => by by_contra h; exact hCW x hx (hUW h)
    have hCcl : closure C ⊆ C ∪ K := fun x hx => by
      by_contra h
      rw [mem_union, not_or] at h
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _
          (hKc.isClosed.isOpen_compl.connectedComponentIn (x := x)) (mem_connectedComponentIn h.2)
      refine h.1 ?_
      rw [hC, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]; exact
          mem_connectedComponentIn h.2
    have hCc : IsCompact (closure C) := H.compact.of_isClosed_subset isClosed_closure
        (closure_mono hCU)
    have hCU' : closure C ⊆ U' := hCcl.trans (union_subset hCU H.sub_U)
    have hopen : IsOpen (g '' C) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      rcases (H.analytic (hCU hx)).eventually_constant_or_nhds_le_map_nhds with h | h
      · exact absurd h (H.not_const (hCU hx))
      · exact h (image_mem_map (hCo.mem_nhds hx))
    have hgc : IsCompact (g '' closure C) := hCc.image_of_continuousOn (H.holo.continuousOn.mono
        hCU')
    have hWC : W ⊆ g '' C := by
      have h5 : W ⊆ g '' C ∪ (g '' closure C)ᶜ := by
        intro w hw
        by_cases h : w ∈ g '' closure C
        · obtain ⟨x, hx, rfl⟩ := h
          rcases hCcl hx with h6 | h6
          · exact Or.inl ⟨x, h6, rfl⟩
          · exact absurd (H.maps h6) (connectedComponentIn_subset _ _ hw)
        · exact Or.inr h
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
          hgc.isClosed.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' (image_mono subset_closure hx)) h5 ⟨g ξ, h3, ξ,
            mem_connectedComponentIn h1, rfl⟩
    -- `W` is unbounded
    have hbd : Bornology.IsBounded U'ᶜ := hgc.isBounded.subset (hUW.trans (hWC.trans (image_mono
        subset_closure)))
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self U']; exact (H.compact.isBounded.subset subset_closure).union hbd
    exact NormedSpace.unbounded_univ ℂ ℂ this
  intro ξ h1
  by_contra h2
  refine h1 ?_
  rw [H.filled]
  intro n
  have : g^[n] ξ ∉ K ∧ g^[n] ξ ∉ W := by
    induction n with
    | zero => exact ⟨h1, h2⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact key _ ih.1 ih.2
  by_contra h; exact this.2 (hUW h)

/-- "`K(g)` is symmetric": if on a neighborhood `N` of `K` the map `g` identifies at most opposite
points, then `K = -K`. -/
lemma symm {N : Set ℂ} (hN : IsOpen N) (hKN : K ⊆ N) (hopp : ∀ x ∈ N, ∀ y ∈ N, g x = g y → y =
    x ∨ y = -x) : ∀ ζ ∈ K, -ζ ∈ K := by
  intro ζ hζ
  obtain ⟨v, hv, ⟨ζ₀, h1⟩, h2⟩ := H.two
  by_cases h3 : g ζ = v
  · -- the double point is `0`
    have hζ₀ : ζ = ζ₀ := by
      have : ζ ∈ U' ∩ g ⁻¹' {v} := ⟨H.sub_U hζ, h3⟩
      rw [h1] at this; exact this
    suffices h : ζ = 0 by rw [h] at hζ ⊢; simpa using hζ
    by_contra hne
    set δ := ‖ζ‖ with hδ
    have hδ0 : 0 < δ := norm_pos_iff.2 hne
    -- all preimages of values near `v` are near `ζ`
    set O := N ∩ ball ζ δ with hO
    have hOo : IsOpen O := hN.inter isOpen_ball
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (H.disk.1.mem_nhds hv)
    have hL := (H.proper _ hεU (isCompact_closedBall v ε)).diff hOo
    have hgL := hL.image_of_continuousOn (H.holo.continuousOn.mono fun x hx => hx.1.1)
    have hvL : v ∉ g '' ((U' ∩ g ⁻¹' closedBall v ε) \ O) := by
      rintro ⟨x, ⟨⟨hx1, -⟩, hx2⟩, hx3⟩
      have : x ∈ U' ∩ g ⁻¹' {v} := ⟨hx1, hx3⟩
      rw [h1, ← hζ₀] at this
      rw [mem_singleton_iff.1 this] at hx2
      exact hx2 ⟨hKN hζ, mem_ball_self hδ0⟩
    have hnb : closedBall v ε ∩ (g '' ((U' ∩ g ⁻¹' closedBall v ε) \ O))ᶜ ∈ 𝓝 v :=
      inter_mem (closedBall_mem_nhds v hε) (hgL.isClosed.isOpen_compl.mem_nhds hvL)
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ : ∃ w, w ∈ closedBall v ε ∩ (g '' ((U' ∩ g ⁻¹' closedBall v ε)
        \ O))ᶜ ∧ w ≠ v := by
      have := (mem_closure_iff_nhds.1 ((dense_compl_singleton v).closure_eq ▸ mem_univ v)) _ hnb
      obtain ⟨w, h5, h6⟩ := this
      exact ⟨w, h5, h6⟩
    obtain ⟨x, y, hxy, he⟩ := ncard_eq_two.1 (h2 w (hεU hw1) hw3)
    have hin : ∀ x, x ∈ U' ∩ g ⁻¹' {w} → x ∈ O := fun x hx => by
      by_contra h; exact hw2 ⟨x, ⟨⟨hx.1, by rw [mem_preimage, hx.2]; exact hw1⟩, h⟩, hx.2⟩
    have hx : x ∈ U' ∩ g ⁻¹' {w} := by rw [he]; simp
    have hy : y ∈ U' ∩ g ⁻¹' {w} := by rw [he]; simp
    have hx' := hin x hx
    have hy' := hin y hy
    rcases hopp x hx'.1 y hy'.1 (hx.2.trans hy.2.symm) with h | h
    · exact hxy h.symm
    · have a1 := hx'.2; have a2 := hy'.2
      rw [h] at a2
      rw [mem_ball, dist_eq_norm] at a1 a2
      have : ‖(2 : ℂ) * ζ‖ < δ + δ := by
        calc ‖(2 : ℂ) * ζ‖ = ‖(x - ζ) + (-x - ζ)‖ := by rw [← norm_neg]; congr 1; ring
          _ ≤ _ := norm_add_le _ _
          _ < _ := add_lt_add a1 a2
      rw [norm_mul] at this; norm_num at this; linarith
  · obtain ⟨x, y, hxy, he⟩ := ncard_eq_two.1 (h2 _ (H.image ▸ ⟨ζ, H.sub_U hζ, rfl⟩) h3)
    have hζm : ζ ∈ U' ∩ g ⁻¹' {g ζ} := ⟨H.sub_U hζ, rfl⟩
    obtain ⟨y, hy, hne⟩ : ∃ y ∈ U' ∩ g ⁻¹' {g ζ}, y ≠ ζ := by
      by_cases h : x = ζ
      · exact ⟨y, by rw [he]; simp, fun h4 => hxy (h.trans h4.symm)⟩
      · exact ⟨x, by rw [he]; simp, h⟩
    have hyK : y ∈ K := H.pull hy.1 (by rw [show g y = g ζ from hy.2]; exact H.maps hζ)
    rcases hopp ζ (hKN hζ) y (hKN hyK) hy.2.symm with h | h
    · exact absurd h hne
    · exact h ▸ hyK

end QuadLike

/-! ## 7. Inverting a convergent sequence of univalent maps -/

/-- Hurwitz, in the form used here: a value of the limit is taken nearby by the approximating
maps. -/
lemma hit {S : Set ℂ} {Φ : ℕ → ℂ → ℂ} {Ψ : ℂ → ℂ} (hconv : TendstoUniformlyOn Φ Ψ atTop S)
    (hΦ : ∀ j, DifferentiableOn ℂ (Φ j) S)
    {L : Set ℂ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hL : ∀ s ∈ L, closedBall s r ⊆ S)
        (hs : ∀ s ∈ L, ∀ t ∈ sphere s r, ε ≤ ‖Ψ t - Ψ s‖) :
    ∀ᶠ j in atTop, ∀ s ∈ L, ∃ t ∈ closedBall s r, Φ j t = Ψ s := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv (ε / 8) (by positivity)] with j hj s hsL
  have hc := hL s hsL
  have hsS : s ∈ S := hc (mem_closedBall_self hr.le)
  have h1 : ∀ t ∈ sphere s r, ε / 2 ≤ ‖Φ j t - Φ j s‖ := fun t ht => by
    have a1 := hj t (hc (sphere_subset_closedBall ht)); have a2 := hj s hsS
    have a3 := hs s hsL t ht
    rw [dist_eq_norm] at a1 a2
    have : ‖Ψ t - Ψ s‖ ≤ ‖Ψ t - Φ j t‖ + ‖Φ j t - Φ j s‖ + ‖Ψ s - Φ j s‖ := by
      calc ‖Ψ t - Ψ s‖ = ‖(Ψ t - Φ j t) + (Φ j t - Φ j s) - (Ψ s - Φ j s)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  have hd : DiffContOnCl ℂ (Φ j) (ball s r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball s hr.ne']; exact (hΦ j).mono hc
  have hnc : ∃ᶠ t in 𝓝 s, Φ j t ≠ Φ j s := by
    intro hev
    simp only [not_not] at hev
    have h2 : EqOn (Φ j) (fun _ => Φ j s) (closedBall s r) := by
      have h3 : EqOn (Φ j) (fun _ => Φ j s) (ball s r) := by
        have ha : AnalyticOnNhd ℂ (Φ j) (ball s r) := (hd.differentiableOn).analyticOnNhd
            isOpen_ball
        exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball s
            r).isPreconnected (mem_ball_self hr) hev
      rw [← closure_ball s hr.ne']
      refine h3.of_subset_closure ?_ continuousOn_const subset_closure Subset.rfl
      rw [closure_ball s hr.ne']; exact (hΦ j).continuousOn.mono hc
    obtain ⟨t, ht⟩ : (sphere s r).Nonempty := NormedSpace.sphere_nonempty.2 hr.le
    have h3 := h1 t ht
    rw [h2 (sphere_subset_closedBall ht), sub_self, norm_zero] at h3; linarith
  have h2 := hd.ball_subset_image_closedBall hr h1 hnc
  obtain ⟨t, ht, h3⟩ := h2 (show Ψ s ∈ ball (Φ j s) (ε / 2 / 2) by
    have := hj s hsS
    rw [mem_ball]; linarith)
  exact ⟨t, ht, h3⟩

/-- `Φ_j⁻¹ ∘ Ψ` near a compact set, for univalent `Φ_j → Ψ`. -/
lemma invert {S L : Set ℂ} (hS : IsOpen S) (hL : IsCompact L) (hLS : L ⊆ S) {Φ : ℕ → ℂ → ℂ}
    {Ψ : ℂ → ℂ} (hconv : TendstoUniformlyOn Φ Ψ atTop S)
    (hΦ : ∀ j, DifferentiableOn ℂ (Φ j) S) (hinj : ∀ j, InjOn (Φ j) S) (hΨ : DifferentiableOn ℂ Ψ
        S) (hΨi : InjOn Ψ S) :
    ∃ ψ : ℕ → ℂ → ℂ, ∀ η > 0, ∀ᶠ j in atTop, (∀ s ∈ L, ψ j s ∈ S ∧ Φ j (ψ j s) = Ψ s ∧ ‖ψ j s - s‖
        ≤ η) ∧
      ∀ O ⊆ L, IsOpen O → DifferentiableOn ℂ (ψ j) O := by
  obtain ⟨ρ, hρ, hρS⟩ := hL.exists_cthickening_subset_open hS hLS
  classical
  have hψ : ∀ j s, ∃ t, (∃ t' ∈ S, Φ j t' = Ψ s) → t ∈ S ∧ Φ j t = Ψ s := fun j s => by
    by_cases h : ∃ t' ∈ S, Φ j t' = Ψ s
    · obtain ⟨t, h1, h2⟩ := h; exact ⟨t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 => absurd h1 h⟩
  choose ψ hψ using hψ
  refine ⟨ψ, fun η hη => ?_⟩
  -- a uniform lower bound on circles of radius `r`
  have low : ∀ r, 0 < r → r ≤ ρ → ∀ᶠ j in atTop, ∀ s ∈ L, ψ j s ∈ S ∧ Φ j (ψ j s) =
      Ψ s ∧ ‖ψ j s - s‖ ≤ r := by
    intro r hr hrρ
    have hcb : ∀ s ∈ L, closedBall s r ⊆ S := fun s hs => (closedBall_subset_closedBall hrρ).trans
        ((closedBall_subset_cthickening hs ρ).trans hρS)
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun j s hs => absurd hs (notMem_empty s)
    have hcomp : IsCompact (L ×ˢ sphere (0 : ℂ) r) := hL.prod (isCompact_sphere 0 r)
    have hmem : ∀ x ∈ L ×ˢ sphere (0 : ℂ) r, x.1 + x.2 ∈ S := fun x hx => hcb x.1 hx.1 (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (mem_sphere_zero_iff_norm.1
          hx.2).le)
    have hcont : ContinuousOn (fun x : ℂ × ℂ => ‖Ψ (x.1 + x.2) - Ψ x.1‖) (L ×ˢ sphere (0 : ℂ) r) :=
      ((hΨ.continuousOn.comp (by fun_prop) hmem).sub (hΨ.continuousOn.comp continuousOn_fst fun x
          hx => hLS hx.1)).norm
    obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn (hne.prod (NormedSpace.sphere_nonempty.2 hr.le))
        hcont
    have hpos : 0 < ‖Ψ (x.1 + x.2) - Ψ x.1‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have := hΨi (hmem x hx) (hLS hx.1) h
      have h2 : x.2 = 0 := by linear_combination this
      have h3 := mem_sphere_zero_iff_norm.1 hx.2
      rw [h2, norm_zero] at h3; linarith
    filter_upwards [hit hconv hΦ hr hpos hcb fun s hs t ht => by
      have := hmin (show (s, t - s) ∈ L ×ˢ sphere (0 : ℂ) r from ⟨hs,
          by rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]; exact ht⟩)
      simpa using this] with j hj s hs
    obtain ⟨t, ht, h1⟩ := hj s hs
    have h2 := hψ j s ⟨t, hcb s hs ht, h1⟩
    have h3 : ψ j s = t := hinj j h2.1 (hcb s hs ht) (h2.2.trans h1.symm)
    refine ⟨h2.1, h2.2, ?_⟩
    rw [h3, ← dist_eq_norm]; exact ht
  have h1 := low (min η ρ) (lt_min hη hρ) (min_le_right _ _)
  filter_upwards [h1] with j hj
  refine ⟨fun s hs => ⟨(hj s hs).1, (hj s hs).2.1, (hj s hs).2.2.trans (min_le_left _ _)⟩,
      fun O hOL hO s hs => ?_⟩
  -- the inverse of a univalent map is holomorphic
  have h2 := hj s (hOL hs)
  have hd : HasStrictDerivAt (Φ j) (deriv (Φ j) (ψ j s)) (ψ j s) :=
    ((hΦ j).analyticAt (hS.mem_nhds h2.1)).hasStrictDerivAt
  have hne := Koebe.deriv_ne_zero_of_injOn hS (hΦ j) (hinj j) h2.1
  have hloc := (hd.hasStrictFDerivAt_equiv hne)
  set e := hloc.toOpenPartialHomeomorph (Φ j) with he
  have he1 : ψ j s ∈ e.source := hloc.mem_toOpenPartialHomeomorph_source
  have hinv : HasStrictDerivAt (hd.localInverse (Φ j) _ _ hne) (deriv (Φ j) (ψ j s))⁻¹ (Φ j (ψ j
      s)) := hd.to_localInverse hne
  have hΨs : DifferentiableAt ℂ Ψ s := hΨ.differentiableAt (hS.mem_nhds (hLS (hOL hs)))
  rw [h2.2.1] at hinv
  have hcomp : DifferentiableAt ℂ (fun t => hd.localInverse (Φ j) _ _ hne (Ψ t)) s :=
      (hinv.hasDerivAt.comp s hΨs.hasDerivAt).differentiableAt
  refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h4 : ∀ᶠ y in 𝓝 (Φ j (ψ j s)), Φ j (hd.localInverse (Φ j) _ _ hne y) = y :=
      hloc.eventually_right_inverse
  have h5 : Tendsto (hd.localInverse (Φ j) _ _ hne) (𝓝 (Φ j (ψ j s))) (𝓝 (ψ j s)) :=
      hloc.localInverse_tendsto
  rw [h2.2.1] at h4 h5
  filter_upwards [hΨs.continuousAt.eventually h4, (h5.comp hΨs.continuousAt.tendsto).eventually
      (hS.mem_nhds h2.1), hO.mem_nhds hs] with t h6 h7 h8
  exact hinj j (hj t (hOL h8)).1 h7 ((hj t (hOL h8)).2.1.trans h6.symm)

/-! ## 8. Dilatation -/

/-- The real linear map `A` is `κ`-quasiconformal or zero: `‖A‖² ≤ κ det A`. -/
def QR (κ : ℝ) (A : ℂ →L[ℝ] ℂ) : Prop := ‖A‖ ^ 2 ≤ κ * A.det

lemma det_eq (A : ℂ →L[ℝ] ℂ) : A.det = (A 1).re * (A I).im - (A I).re * (A 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma QR.comp {κ κ' : ℝ} {A B : ℂ →L[ℝ] ℂ} (hA : QR κ A) (hB : QR κ' B) : QR (κ * κ') (A.comp B)
    := by
  unfold QR at *
  have h1 : (A.comp B).det = A.det * B.det := by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  calc ‖A.comp B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by gcongr; exact A.opNorm_comp_le B
    _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by ring
    _ ≤ (κ * A.det) * (κ' * B.det) := mul_le_mul hA hB (by positivity) ((sq_nonneg _).trans hA)
    _ = _ := by rw [h1]; ring

lemma QR.mono {κ κ' : ℝ} {A : ℂ →L[ℝ] ℂ} (h : QR κ A) (h0 : 0 < κ) (hκ : κ ≤ κ') : QR κ' A := by
  have h1 : 0 ≤ A.det := by
    by_contra! h2
    have := (sq_nonneg _).trans h
    nlinarith
  exact h.trans (by gcongr)

lemma QR_one : QR 1 (ContinuousLinearMap.id ℝ ℂ) := by
  unfold QR
  rw [det_eq]
  have : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  simp only [ContinuousLinearMap.coe_id', id, one_re, I_im, I_re, one_im]
  nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℂ)]

/-- A complex linear map has dilatation one. -/
lemma QR_holo {A : ℂ →L[ℝ] ℂ} {a : ℂ} (hA : ∀ v, A v = a * v) : QR 1 A := by
  unfold QR
  rw [det_eq, hA, hA]
  have : ‖A‖ ≤ ‖a‖ := A.opNorm_le_bound (norm_nonneg _) fun v => by rw [hA, norm_mul]
  have h2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖A‖ ^ 2 ≤ ‖a‖ ^ 2 := by gcongr
  simp; nlinarith

/-- A real linear map near the identity has dilatation near one. -/
lemma QR_near {A : ℂ →L[ℝ] ℂ} {e : ℝ} (he : e < 1 / 2) (hA : ‖A - ContinuousLinearMap.id ℝ ℂ‖ ≤ e)
    : QR ((1 + e) ^ 2 / (1 - 2 * e)) A := by
  unfold QR
  have he0 : 0 ≤ e := (norm_nonneg _).trans hA
  have h1 : ‖A‖ ≤ 1 + e := by
    have := norm_add_le (A - ContinuousLinearMap.id ℝ ℂ) (ContinuousLinearMap.id ℝ ℂ)
    rw [sub_add_cancel] at this
    linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)]
  have hp : ‖A 1 - 1‖ ≤ e := by
    have := (A - ContinuousLinearMap.id ℝ ℂ).le_opNorm 1
    simp at this; linarith
  have hq : ‖A I - I‖ ≤ e := by
    have := (A - ContinuousLinearMap.id ℝ ℂ).le_opNorm I
    simp at this; linarith
  have b1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hp)
  have b2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hp)
  have b3 := abs_le.1 ((Complex.abs_re_le_norm _).trans hq)
  have b4 := abs_le.1 ((Complex.abs_im_le_norm _).trans hq)
  simp only [sub_re, sub_im, one_re, one_im, I_re, I_im, sub_zero] at b1 b2 b3 b4
  have hdet : 1 - 2 * e ≤ A.det := by
    rw [det_eq]
    have c1 : (1 - e) * (1 - e) ≤ (A 1).re * (A I).im := mul_le_mul (by linarith) (by linarith)
        (by linarith) (by linarith)
    have c2 : (A I).re * (A 1).im ≤ e * e := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 b3) (abs_le.2 b2) (abs_nonneg _) he0
    nlinarith
  have h2 : 0 < 1 - 2 * e := by linarith
  calc ‖A‖ ^ 2 ≤ (1 + e) ^ 2 := by gcongr
    _ = (1 + e) ^ 2 / (1 - 2 * e) * (1 - 2 * e) := (div_mul_cancel₀ _ h2.ne').symm
    _ ≤ _ := by gcongr

/-- "The dilatation of the planar pair `F : U' → U` up to time `n` is at most `κ`" (Section 2.1:
"the largest dilatation of `f^n` on `f^{-n}(U)`, `n ≤ N`"), for a
continuously differentiable `F`; `U' = F⁻¹(U)`. -/
def DilUpTo (F : ℂ → ℂ) (U' : Set ℂ) (n : ℕ) (κ : ℝ) : Prop :=
  ∀ m ≤ n, ∀ w, (∀ l < m, F^[l] w ∈ U') → DifferentiableAt ℝ F^[m] w ∧ QR κ (fderiv ℝ F^[m] w)

/-- At most eight of the first `8p` points of an orbit are in `E`, if a point of `E` does not
return to `E` before time `p`. -/
lemma card_visits {F : ℂ → ℂ} {E : Set ℂ} {p m : ℕ} (hp : 0 < p) (hE : ∀ w ∈ E, ∀ i,
    1 ≤ i → i < p → F^[i] w ∉ E) (hm : m ≤ 8 * p) (w : ℂ)
    [DecidablePred fun l => F^[l] w ∈ E] : ((Finset.range m).filter fun l => F^[l]
        w ∈ E).card ≤ 8 := by
  have key : ∀ l l', l < l' → F^[l] w ∈ E → F^[l'] w ∈ E → l / p ≠ l' / p := by
    intro l l' h1 h2 h3 h4
    have h5 : l' - l < p := by
      have a1 := Nat.div_add_mod l p; have a2 := Nat.div_add_mod l' p
      have a3 := Nat.mod_lt l hp; have a4 := Nat.mod_lt l' hp
      rw [h4] at a1; omega
    refine hE _ h2 (l' - l) (by omega) h5 ?_
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h1.le]
  have h : ((Finset.range m).filter fun l => F^[l] w ∈ E).card ≤ (Finset.range 8).card := by
    refine Finset.card_le_card_of_injOn (fun l => l / p) (fun l hl => ?_) fun l hl l' hl' h => ?_
    · simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hl
      simp only [Finset.coe_range, mem_Iio]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    · simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hl hl'
      rcases lt_trichotomy l l' with h1 | h1 | h1
      · exact absurd h (key l l' h1 hl.2 hl'.2)
      · exact h1
      · exact absurd h.symm (key l' l h1 hl'.2 hl.2)
  simpa using h

lemma f_iter_diff (c : ℂ) (n : ℕ) : Differentiable ℂ (f c)^[n] := by
  have : Differentiable ℂ (f c) := by unfold f; fun_prop
  exact this.iterate n

/-- The dilatation of `F^m`, `F = f_c ∘ φ`, is at most that of `φ` to the number of visits to the
support of `φ`. -/
lemma dil_iter {c : ℂ} {φ : ℂ → ℂ} {κ : ℝ} (hφ : Differentiable ℝ φ) (hq : ∀ w, QR κ (fderiv ℝ φ
    w)) {E : Set ℂ}
    (hE : ∀ w ∉ E, fderiv ℝ φ w = ContinuousLinearMap.id ℝ ℂ) (w : ℂ) [DecidablePred fun l => (fun
        w => f c (φ w))^[l] w ∈ E] (m : ℕ) :
    DifferentiableAt ℝ (fun w => f c (φ w))^[m] w ∧
      QR (κ ^ ((Finset.range m).filter fun l => (fun w => f c (φ w))^[l] w ∈ E).card)
          (fderiv ℝ (fun w => f c (φ w))^[m] w) := by
  set F : ℂ → ℂ := fun w => f c (φ w) with hF
  have hfd : Differentiable ℝ (f c) := (f_iter_diff c 1).restrictScalars ℝ
  have hFd : Differentiable ℝ F := hfd.comp hφ
  have hFit : ∀ m, Differentiable ℝ F^[m] := fun m => hFd.iterate m
  refine ⟨hFit m w, ?_⟩
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero,
        Function.iterate_zero]
    rw [fderiv_id]; exact QR_one
  | succ m ih =>
    have e1 : fderiv ℝ F^[m + 1] w = ((fderiv ℝ (f c) (φ (F^[m] w))).comp (fderiv ℝ φ (F^[m]
        w))).comp (fderiv ℝ F^[m] w) := by
      rw [Function.iterate_succ', fderiv_comp w (hFd _) (hFit m w), hF]
      congr 1
      exact fderiv_comp (F^[m] w) (hfd _) (hφ _)
    have h1 : QR 1 (fderiv ℝ (f c) (φ (F^[m] w))) := by
      have h2 : HasDerivAt (f c) (deriv (f c) (φ (F^[m] w))) (φ (F^[m] w)) := ((f_iter_diff c 1)
          _).hasDerivAt
      refine QR_holo (a := deriv (f c) (φ (F^[m] w))) fun v => ?_
      rw [(h2.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [mul_comm]
    rw [e1, Finset.range_add_one, Finset.filter_insert]
    by_cases h : F^[m] w ∈ E
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), pow_succ']
      have := (h1.comp (hq (F^[m] w))).comp ih
      rwa [one_mul] at this
    · rw [ite_eq_right h]
      have := (h1.comp (hE _ h ▸ QR_one)).comp ih
      rwa [one_mul, one_mul] at this

/-! ## 9. More on admissible pairs -/

lemma f_even (c w : ℂ) : f c (-w) = f c w := by unfold f; rw [neg_sq]

lemma f_iter_even (c w : ℂ) {n : ℕ} (hn : 0 < n) : (f c)^[n] (-w) = (f c)^[n] w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, f_even]

section AdmLemmas
variable {c : ℂ} {p : ℕ} {E V : Set ℂ}

/-- "The disk `E_j` is symmetric, being the component through `0` of the preimage of `V_j` under
the even map `f_c^p`." -/
lemma Adm.symm (A : Adm c p E V) (hp : 0 < p) : ∀ w ∈ E, -w ∈ E := by
  have hc : Continuous (f c)^[p] := (f_iter_diff c p).continuous
  have ho : IsOpen ((f c)^[p] ⁻¹' V \ E) := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq, hqE⟩
    obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (A.disk.1.mem_nhds hq)
    have hK := A.proper _ h1 (isCompact_closedBall _ ε)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hε),
        hK.isClosed.isOpen_compl.mem_nhds fun h => hqE h.1] with x h2 h3
    exact ⟨h1 h2, fun h4 => h3 ⟨h4, h2⟩⟩
  have hneg : IsPreconnected ((fun w : ℂ => -w) '' E) := A.disk'.2.1.isPreconnected.image _
      continuousOn_neg
  have hsub : (fun w : ℂ => -w) '' E ⊆ E ∪ ((f c)^[p] ⁻¹' V \ E) := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases h : -w ∈ E
    · exact Or.inl h
    · refine Or.inr ⟨?_, h⟩
      rw [mem_preimage, f_iter_even c w hp]; exact A.image ▸ ⟨w, hw, rfl⟩
  have := hneg.subset_left_of_subset_union A.disk'.1 ho (disjoint_left.2 fun x h1 h2 => h2.2 h1)
      hsub ⟨0, ⟨0, A.zero_mem, neg_zero⟩, A.zero_mem⟩
  exact fun w hw => this ⟨w, hw, rfl⟩

/-- `f_c^p` identifies exactly the opposite points of `E`. -/
lemma Adm.opp (A : Adm c p E V) (hp : 0 < p) {x y : ℂ} (hx : x ∈ E) (hy : y ∈ E) (h : (f c)^[p]
    x = (f c)^[p] y) : y = x ∨ y = -x := by
  by_cases h1 : (f c)^[p] x = z c p
  · rw [A.crit x hx h1, A.crit y hy (h ▸ h1)]; simp
  · have h2 := A.two _ (A.image ▸ ⟨x, hx, rfl⟩) h1
    have hx0 : x ≠ -x := fun h3 => h1 (by
      have : x = 0 := by linear_combination (1 / 2 : ℂ) * h3
      rw [this]; rfl)
    have h3 : ({x, -x} : Set ℂ) ⊆ E ∩ (f c)^[p] ⁻¹' {(f c)^[p] x} := by
      rintro _ (rfl | rfl)
      · exact ⟨hx, rfl⟩
      · exact ⟨A.symm hp _ hx, f_iter_even c x hp⟩
    have h4 := eq_of_subset_of_ncard_le h3 (by rw [h2, ncard_pair hx0]) (finite_of_ncard_ne_zero
        (by rw [h2]; norm_num))
    have : y ∈ ({x, -x} : Set ℂ) := by rw [h4]; exact ⟨hy, h.symm⟩
    exact this

/-- The maps `f_c^(p-i) : f_c^i(E) → V`, `1 ≤ i < p`, are injective. -/
lemma Adm.injOn (A : Adm c p E V) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) : InjOn (f c)^[p - i]
    ((f c)^[i] '' E) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hip.le] at h
  rcases A.opp (by omega) hx hy h with h1 | h1
  · rw [h1]
  · rw [h1, f_iter_even c x (by omega)]

lemma Adm.mem_iff (A : Adm c p E V) {i : ℕ} (hi : 1 ≤ i) (hip : i < p) {w : ℂ} (hw : w ∈ (f c)^[i]
    '' E) : w ∉ V := fun h =>
  disjoint_left.1 (A.disj i hi hip) hw h

lemma isOpenMap_iter (c : ℂ) : ∀ n, IsOpenMap (f c)^[n]
  | 0 => IsOpenMap.id
  | n + 1 => by
    rw [Function.iterate_succ']
    refine IsOpenMap.comp ?_ (isOpenMap_iter c n)
    have ha : AnalyticOnNhd ℂ (f c) univ := ((f_iter_diff c 1).differentiableOn).analyticOnNhd
        isOpen_univ
    rcases ha.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
    · have h1 := (hw 0).trans (hw 1).symm
      unfold f at h1; norm_num at h1
    · exact h

end AdmLemmas

/-! ## 10. Proposition 6.1 for concrete planar pairs -/

open scoped ContDiff in
/-- The hypotheses (a), (b), (c) of Section 6 on `F = f_c ∘ φ`, `F : F⁻¹(𝔻₈) → 𝔻₈`, with a
primitive cycle `K` of period `p`, dilatation at most `κ` up to time `8p`, marked by some `P =
f_a`
(first conclusion of Theorem 2.5 on the whole plane, which by the remark on planar pairs in
Section 2.4 gives the marking up to every time), and support within `ε diam K₀` of `K₀`. -/
structure PlanarPair (c : ℂ) (φ : ℂ ≃ₜ ℂ) (p : ℕ) (κ ε : ℝ) (K : ℕ → Set ℂ) : Prop where
  c_lt : ‖c‖ < 4
  smooth : ContDiff ℝ ∞ φ
  smooth' : ContDiff ℝ ∞ φ.symm
  fix : φ 0 = 0
  holo : AnalyticAt ℂ φ 0
  dom : closure ((fun w => f c (φ w)) ⁻¹' ball 0 8) ⊆ ball 0 8
  cycle : PrimCyc (fun w => f c (φ w)) p K
  sub5 : ∀ i < p, K i ⊆ ball 0 5
  dil : DilUpTo (fun w => f c (φ w)) ((fun w => f c (φ w)) ⁻¹' ball 0 8) (8 * p) κ
  marked : ∃ (a : ℂ) (D : ℕ → Set ℂ) (h h' : ℂ → ℂ),
    a ∈ Xp p ∧ z a p = 0 ∧ Basin a p D ∧ Marks (f a) (fun w => f c (φ w)) p D K h h'
  supp : ∀ w, φ w ≠ w → infDist w (K 0) ≤ ε * diam (K 0)

/-- **Proposition 6.1** as a statement, with its constants `κ*, m₀, b, D*`. NEW, proved in
`MLC/Funnel.lean` from Lemma 6.3 and the accepted facts on quasiconformal maps and covering
surfaces; `prop61_of_funnel` makes the connection. -/
def Prop61 (κs m₀ b Ds : ℝ) : Prop :=
  ∀ (c : ℂ) (φ : ℂ ≃ₜ ℂ) (p : ℕ) (κ ε : ℝ) (K : ℕ → Set ℂ),
    PlanarPair c φ p κ ε K → 2 ≤ p → 1 ≤ κ → κ ≤ κs → ε < b →
  ∃ V V', Funnel.Recovered c p (K 0) m₀ b Ds V V'

/-- PROVED where used (`CoverFacts.coverFact`; uniformization, annular covers and lifts of
covering maps, the measurable Riemann mapping theorem; the first paragraph of Section 6.2 and the
setting of Lemma 6.4): a planar pair has the
annular covers `Funnels` and the pullbacks `Pull` used in `MLC/Funnel.lean`. -/
def CoverFact (Q : ℝ → ℝ → ℝ → (ℂ → ℂ) → Prop) : Prop := ∀ (c : ℂ) (φ : ℂ ≃ₜ ℂ) (p : ℕ) (κ ε : ℝ)
    (K : ℕ → Set ℂ), PlanarPair c φ p κ ε K → 2 ≤ p → 1 ≤ κ →
  ∃ (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ),
    Funnel.Funnels (fun w => f c (φ w)) ((fun w => f c (φ w)) ⁻¹' ball 0 8) (ball 0 8) p K h P ∧
    Funnel.Pull Q (fun w => f c (φ w)) ((fun w => f c (φ w)) ⁻¹' ball 0 8) p h P κ χ J m

/-! ## 11. The odd map near `K(g)` -/

lemma sqrt_sq (s : ℂ) : (s ^ (1 / 2 : ℂ)) ^ 2 = s := by
  rw [← Complex.cpow_nat_mul]; simp

/-- Even holomorphic maps are holomorphic in the square: `g(ζ) = Φ(ζ²)` with `Φ s = g(√s)`. -/
lemma even_desc {N : Set ℂ} (hN : IsOpen N) (hs : ∀ w ∈ N, -w ∈ N) {g : ℂ → ℂ} (hg :
    DifferentiableOn ℂ g N) (he : ∀ w ∈ N, g (-w) = g w) :
    (∀ w ∈ N, g ((w ^ 2) ^ (1 / 2 : ℂ)) = g w) ∧ DifferentiableOn ℂ (fun s => g (s ^ (1 / 2 : ℂ)))
        {s | s ^ (1 / 2 : ℂ) ∈ N} := by
  have h1 : ∀ w v, v ^ 2 = w ^ 2 → w ∈ N → v ∈ N ∧ g v = g w := fun w v h hw => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · rw [h]; exact ⟨hw, rfl⟩
    · rw [h]; exact ⟨hs w hw, he w hw⟩
  have hne : ∀ s, s ^ (1 / 2 : ℂ) ∈ N → s ≠ 0 → DifferentiableAt ℂ (fun s => g (s ^ (1 / 2 : ℂ)))
      s := by
    intro s h h0
    by_cases h2 : s ∈ slitPlane
    · exact (hg.differentiableAt (hN.mem_nhds h)).comp s ((hasStrictDerivAt_id
        s).hasDerivAt.differentiableAt.cpow_const h2)
    · have h3 : -s ∈ slitPlane := (Complex.mem_slitPlane_or_neg_mem_slitPlane h0).resolve_left h2
      have hd : DifferentiableAt ℂ (fun t : ℂ => I * (-t) ^ (1 / 2 : ℂ)) s :=
        (differentiableAt_id.neg.cpow_const h3).const_mul I
      have hsq : ∀ t : ℂ, (I * (-t) ^ (1 / 2 : ℂ)) ^ 2 = t :=
          fun t => by rw [mul_pow, sqrt_sq, I_sq]; ring
      have h4 := h1 _ (I * (-s) ^ (1 / 2 : ℂ)) (by rw [hsq, sqrt_sq]) h
      refine ((hg.differentiableAt (hN.mem_nhds h4.1)).comp s hd).congr_of_eventuallyEq ?_
      filter_upwards [hd.continuousAt.preimage_mem_nhds (hN.mem_nhds h4.1)] with t ht
      exact (h1 _ (t ^ (1 / 2 : ℂ)) (by rw [hsq, sqrt_sq]) ht).2
  refine ⟨fun w hw => (h1 w _ (sqrt_sq _) hw).2, fun s h => ?_⟩
  by_cases h0 : s = 0
  · subst h0
    have h00 : (0 : ℂ) ^ (1 / 2 : ℂ) = 0 := by rw [zero_cpow]; norm_num
    have hc : ContinuousAt (fun s : ℂ => s ^ (1 / 2 : ℂ)) 0 := by
      have := Complex.continuousAt_cpow_zero_of_re_pos (z := 1 / 2) (by norm_num)
      exact this.comp (f := fun s : ℂ => (s, (1 / 2 : ℂ))) (by fun_prop)
    have hU : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ (1 / 2 : ℂ) ∈ N := hc.preimage_mem_nhds (hN.mem_nhds h)
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        ?_).differentiableAt.differentiableWithinAt
    · filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with s h2 h3 using hne s h2 h3
    · exact ContinuousAt.comp (g := g) (f := fun s : ℂ => s ^ (1 / 2 : ℂ))
        (hg.continuousOn.continuousAt (hN.mem_nhds h)) hc
  · exact (hne s h h0).differentiableWithinAt

/-- The principal root is near one, near one. -/
lemma root_near {u : ℂ} (hu : ‖u - 1‖ < 1) : u ∈ slitPlane ∧ ‖u ^ (1 / 2 : ℂ) - 1‖ ≤ ‖u - 1‖ := by
  have h1 : u ∈ slitPlane := by
    left
    have := (Complex.abs_re_le_norm (u - 1)).trans_lt hu
    rw [abs_lt] at this; simp at this; linarith
  refine ⟨h1, ?_⟩
  have h2 : 0 ≤ (u ^ (1 / 2 : ℂ)).re := by
    have h3 : (u ^ (1 / 2 : ℂ)) = exp (log u * (1 / 2)) := Complex.cpow_def_of_ne_zero
        (slitPlane_ne_zero h1) _
    rw [h3, Complex.exp_re]
    refine mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
    have e : (log u * (1 / 2)).im = arg u / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_mul_ofReal,
          Complex.log_im]; ring
    rw [e]
    constructor <;> linarith [Complex.neg_pi_lt_arg u, Complex.arg_le_pi u]
  have h4 : 1 ≤ ‖u ^ (1 / 2 : ℂ) + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [add_re, one_re]; linarith
  have h5 : u - 1 = (u ^ (1 / 2 : ℂ) - 1) * (u ^ (1 / 2 : ℂ) + 1) := by
    have := sqrt_sq u
    linear_combination -this
  rw [h5, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h4

/-- The odd root `φ̂(ζ) = ζ √(ψ(ζ²)/ζ²)` of `ψ(ζ²)`, for a map `ψ` near the identity with `ψ(0) =
0`. -/
lemma odd_root {O : Set ℂ} (hO : IsOpen O) {ρ η : ℝ} (hρ : 0 < ρ) (hρO : ball 0 ρ ⊆ O)
    (hη : η < ρ) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ O)
    (h0 : ψ 0 = 0) (hn : ∀ s ∈ O, ‖ψ s - s‖ ≤ η) :
    ∃ e : ℂ → ℂ, DifferentiableOn ℂ e {ζ | ζ ^ 2 ∈ O} ∧ (∀ ζ, e (-ζ) = -e ζ) ∧ (∀ ζ,
        ζ ^ 2 ∈ O → (ζ + e ζ) ^ 2 = ψ (ζ ^ 2)) ∧
      ∀ ζ, ζ ^ 2 ∈ O → ‖e ζ‖ ≤ η / ρ * ‖ζ‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hn 0 (hρO (mem_ball_self hρ)))
  have hr1 : η / ρ < 1 := (div_lt_one hρ).2 hη
  -- Schwarz's lemma
  have hS : ∀ s ∈ O, ‖ψ s - s‖ ≤ η / ρ * ‖s‖ := by
    intro s hs
    by_cases h : ‖s‖ < ρ
    · have hd : DifferentiableOn ℂ (fun s => ψ s - s) (ball 0 ρ) := (hψ.mono hρO).sub
        differentiableOn_id
      have hm : MapsTo (fun s => ψ s - s) (ball 0 ρ) (closedBall ((fun s => ψ s - s) 0) η) :=
          fun t ht => by
        simp only [h0, sub_zero, mem_closedBall_zero_iff]; exact hn t (hρO ht)
      have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (mem_ball_zero_iff.2 h)
      simpa [h0, dist_eq_norm] using this
    · refine (hn s hs).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left (not_lt.1 h) hη0
  have hu : ∀ s ∈ O, s ≠ 0 → ‖ψ s / s - 1‖ ≤ η / ρ := fun s hs h => by
    rw [div_sub_one h, norm_div, div_le_iff₀ (norm_pos_iff.2 h)]; exact hS s hs
  set e : ℂ → ℂ := fun ζ => ζ * (ψ (ζ ^ 2) / ζ ^ 2) ^ (1 / 2 : ℂ) - ζ with he
  have hb : ∀ ζ, ζ ^ 2 ∈ O → ‖e ζ‖ ≤ η / ρ * ‖ζ‖ := by
    intro ζ h
    by_cases h1 : ζ = 0
    · simp [he, h1]
    · have h2 := hu _ h (pow_ne_zero 2 h1)
      have h3 := (root_near (h2.trans_lt hr1)).2
      rw [he]
      simp only
      rw [show ∀ x : ℂ, ζ * x - ζ = (x - 1) * ζ from fun x => by ring, norm_mul]
      exact mul_le_mul_of_nonneg_right (h3.trans h2) (norm_nonneg _)
  have hO2 : IsOpen {ζ : ℂ | ζ ^ 2 ∈ O} := hO.preimage (by fun_prop)
  have hne : ∀ ζ, ζ ^ 2 ∈ O → ζ ≠ 0 → DifferentiableAt ℂ e ζ := fun ζ h h1 => by
    have h2 := hu _ h (pow_ne_zero 2 h1)
    have h3 := (root_near (h2.trans_lt hr1)).1
    have h4 : DifferentiableAt ℂ (fun ζ : ℂ => ψ (ζ ^ 2)) ζ := DifferentiableAt.comp (f :=
        fun ζ : ℂ => ζ ^ 2) ζ (hψ.differentiableAt (hO.mem_nhds h)) (by fun_prop)
    have h5 : DifferentiableAt ℂ (fun ζ : ℂ => ζ ^ 2) ζ := by fun_prop
    exact (differentiableAt_id.mul ((h4.div h5 (pow_ne_zero 2 h1)).cpow_const h3)).sub
        differentiableAt_id
  refine ⟨e, fun ζ h => ?_, fun ζ => by simp only [he, neg_sq]; ring, fun ζ h => ?_, hb⟩
  · by_cases h1 : ζ = 0
    · subst h1
      have e0 : e 0 = 0 := by simp [he]
      refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
          ?_).differentiableAt.differentiableWithinAt
      · filter_upwards [nhdsWithin_le_nhds (hO2.mem_nhds h), self_mem_nhdsWithin]
          with s h2 h3 using hne s h2 h3
      · rw [ContinuousAt, e0]
        refine squeeze_zero_norm' (a := fun ζ => η / ρ * ‖ζ‖) ?_ ?_
        · filter_upwards [hO2.mem_nhds h] with s hs using hb s hs
        · have : Continuous fun ζ : ℂ => η / ρ * ‖ζ‖ := by fun_prop
          simpa using this.tendsto 0
    · exact (hne ζ h h1).differentiableWithinAt
  · simp only [he]
    rw [add_sub_cancel, mul_pow, sqrt_sq]
    by_cases h1 : ζ = 0
    · simp [h1, h0]
    · field_simp

lemma isOpenMap_sq : IsOpenMap fun ζ : ℂ => ζ ^ 2 := by
  have hd : Differentiable ℂ fun ζ : ℂ => ζ ^ 2 := by fun_prop
  have ha : AnalyticOnNhd ℂ (fun ζ : ℂ => ζ ^ 2) univ := hd.differentiableOn.analyticOnNhd
      isOpen_univ
  rcases ha.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
  · have h1 := (hw 0).trans (hw 1).symm
    norm_num at h1
  · exact h

/-- Hurwitz at one point of a connected open set. -/
lemma hit_one {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N) {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hconv : TendstoUniformlyOn G g atTop N)
    (hG : ∀ j, DifferentiableOn ℂ (G j) N) (hnc : ∃ x₀ ∈ N, ¬ ∀ᶠ ξ in 𝓝 x₀, g ξ = g x₀) {x : ℂ}
        (hx : x ∈ N) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ j in atTop, ∃ t ∈ N, ‖t - x‖ ≤ R ∧ G j t = g x := by
  have hg : DifferentiableOn ℂ g N := hconv.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hG) hN
  have ha : AnalyticOnNhd ℂ g N := hg.analyticOnNhd hN
  have h1 : ∀ᶠ t in 𝓝[≠] x, g t ≠ g x := by
    rcases (ha x hx).eventually_eq_or_eventually_ne (analyticAt_const (v := g x)) with h | h
    · obtain ⟨x₀, hx₀, h2⟩ := hnc
      have h3 := ha.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := g x)) hNc hx h
      exact absurd (by filter_upwards [hN.mem_nhds hx₀] with ξ hξ using (h3 hξ).trans (h3
          hx₀).symm) h2
    · exact h
  obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨r₂, hr₂, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hN.mem_nhds hx)
  set r := min (min (r₁ / 2) r₂) R with hr
  have hr0 : 0 < r := by positivity
  have hrr₁ : r < r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hcb : closedBall x r ⊆ N := (closedBall_subset_closedBall ((min_le_left _ _).trans
      (min_le_right _ _))).trans h3
  have hcont : ContinuousOn (fun t => ‖g t - g x‖) (sphere x r) := ((hg.continuousOn.mono
      (sphere_subset_closedBall.trans hcb)).sub continuousOn_const).norm
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere x r).exists_isMinOn (NormedSpace.sphere_nonempty.2
      hr0.le) hcont
  have hpos : 0 < ‖g t₀ - g x‖ := norm_pos_iff.2 (sub_ne_zero.2 (h2
    ⟨by rw [mem_ball, mem_sphere.1 ht₀]; exact hrr₁, fun h => by
    rw [mem_singleton_iff.1 h] at ht₀; simp at ht₀; linarith⟩))
  filter_upwards [hit (L := {x}) hconv hG hr0 hpos (by rintro s rfl; exact hcb)
      (by rintro s rfl t ht; exact hmin ht)] with j hj
  obtain ⟨t, ht, h4⟩ := hj x rfl
  exact ⟨t, hcb ht, by rw [← dist_eq_norm]; exact (mem_closedBall.1 ht).trans (min_le_right _ _),
      h4⟩

/-- "`g` identifies exactly the opposite points", as a limit of maps with this property. -/
lemma opp_limit {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N) {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hconv : TendstoUniformlyOn G g atTop N)
    (hG : ∀ j, DifferentiableOn ℂ (G j) N) (hopp : ∀ j, ∀ x ∈ N, ∀ y ∈ N, G j x = G j y → y =
        x ∨ y = -x)
    (hnc : ∃ x₀ ∈ N, ¬ ∀ᶠ ξ in 𝓝 x₀, g ξ = g x₀) : ∀ x ∈ N, ∀ y ∈ N, g x = g y → y = x ∨ y = -x :=
        by
  intro x hx y hy h
  by_contra! hcon
  have h1 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hcon.1)
  have h2 : 0 < ‖y + x‖ := norm_pos_iff.2 fun h => hcon.2 (by linear_combination h)
  set d := min ‖y - x‖ ‖y + x‖ with hd
  have hd0 : 0 < d := lt_min h1 h2
  obtain ⟨j, ⟨t, ht, ht1, ht2⟩, t', ht', ht1', ht2'⟩ := ((hit_one hN hNc hconv hG hnc hx (R :=
      d / 3) (by positivity)).and
    (hit_one hN hNc hconv hG hnc hy (R := d / 3) (by positivity))).exists
  rcases hopp j t ht t' ht' (by rw [ht2, ht2', h]) with h3 | h3
  · rw [h3] at ht1'
    have : ‖y - x‖ ≤ d / 3 + d / 3 := by
      calc ‖y - x‖ = ‖(t - x) - (t - y)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ht1 ht1')
    linarith [min_le_left ‖y - x‖ ‖y + x‖]
  · rw [h3] at ht1'
    have : ‖y + x‖ ≤ d / 3 + d / 3 := by
      calc ‖y + x‖ = ‖(t - x) + (-t - y)‖ := by rw [← norm_neg]; congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ht1 ht1')
    linarith [min_le_right ‖y - x‖ ‖y + x‖]
/-- **The symmetry and the diffeomorphism of the proof of Proposition 7.4**, in the normalized
coordinate. `G_j → g` uniformly on a neighborhood `N` of `K = K(g)`, where the
`G_j` are even and identify only opposite points of `N`. Then `K` is symmetric and contains `0`;
and for every `b > 0` there are a compact `C ⊂ N` within `b` of `K` and a
neighborhood `W` of `K` such that for large `j` some odd smooth `q`, zero off `C` and small in
`C¹`, has `G_j(ζ + q(ζ)) = g(ζ)` for `ζ ∈ W`. (`φTilde_j = id + q`.) -/
theorem normal_form {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N) {G : ℕ → ℂ → ℂ}
    {g : ℂ → ℂ} (hconv : TendstoUniformlyOn G g atTop N)
    (hG : ∀ j, DifferentiableOn ℂ (G j) N) (hopp : ∀ j, ∀ x ∈ N, ∀ y ∈ N, G j x = G j y → y =
        x ∨ y = -x) (heven : ∀ j w, G j (-w) = G j w)
    {U' U K : Set ℂ} (H : QuadLike g U' U K) (hKN : K ⊆ N) (h1 : ∀ j, G j 0 = 1) (hg1 : g 0 = 1) :
    (∀ ζ ∈ K, -ζ ∈ K) ∧ (0 : ℂ) ∈ K ∧ (∀ x ∈ N, ∀ y ∈ N, g x = g y → y = x ∨ y = -x) ∧ ∀ b > 0,
        ∃ C, IsCompact C ∧ C ⊆ N ∧ (∀ ζ ∈ C, infDist ζ K ≤ b) ∧
      ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ C ∧ (∀ ζ ∈ W, -ζ ∈ W) ∧ (∀ ζ ∈ W, g (-ζ) = g ζ) ∧ ∀ ε > 0,
          ∀ᶠ j in atTop, ∃ q : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) q ∧ (∀ ζ, q (-ζ) = -q ζ) ∧
        (∀ ζ ∉ C, q ζ = 0) ∧ (∀ ζ, ‖fderiv ℝ q ζ‖ ≤ ε) ∧ (∀ ζ, ‖q ζ‖ ≤ ε) ∧ DifferentiableOn ℂ q W
            ∧ ∀ ζ ∈ W, G j (ζ + q ζ) = g ζ := by
  have hg : DifferentiableOn ℂ g N := hconv.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hG) hN
  obtain ⟨k₀, hk₀⟩ := H.conn.nonempty
  have hgopp := opp_limit hN hNc hconv hG hopp ⟨k₀, hKN hk₀, H.not_const (H.sub_U hk₀)⟩
  have hsymm := H.symm hN hKN hgopp
  have h0K : (0 : ℂ) ∈ K := zero_mem_of_symm H.isCompact_K H.conn H.full hsymm
  refine ⟨hsymm, h0K, hgopp, fun b hb => ?_⟩
  -- the symmetric neighborhood
  set N₂ : Set ℂ := N ∩ (fun w => -w) ⁻¹' N with hN₂
  have oN₂ : IsOpen N₂ := hN.inter (hN.preimage continuous_neg)
  have sN₂ : ∀ w ∈ N₂, -w ∈ N₂ := fun w hw => ⟨hw.2, by simpa using hw.1⟩
  have hKN₂ : K ⊆ N₂ := fun w hw => ⟨hKN hw, hKN (hsymm w hw)⟩
  have geven : ∀ w ∈ N₂, g (-w) = g w := fun w hw => by
    have a1 := hconv.tendsto_at hw.1; have a2 := hconv.tendsto_at hw.2
    simp only [heven] at a2
    exact tendsto_nhds_unique a2 a1
  set S : Set ℂ := {s | s ^ (1 / 2 : ℂ) ∈ N₂} with hS
  have hSeq : S = (fun ζ : ℂ => ζ ^ 2) '' N₂ := by
    ext s
    constructor
    · exact fun h => ⟨_, h, sqrt_sq s⟩
    · rintro ⟨ζ, hζ, rfl⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sqrt_sq (ζ ^ 2)) with h | h
      · change (ζ ^ 2) ^ (1 / 2 : ℂ) ∈ N₂; rw [h]; exact hζ
      · change (ζ ^ 2) ^ (1 / 2 : ℂ) ∈ N₂; rw [h]; exact sN₂ _ hζ
  have oS : IsOpen S := hSeq ▸ isOpenMap_sq _ oN₂
  have memS : ∀ ζ, ζ ^ 2 ∈ S → ζ ∈ N₂ := fun ζ h => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sqrt_sq (ζ ^ 2)) with h1 | h1
    · have h2 : (ζ ^ 2) ^ (1 / 2 : ℂ) ∈ N₂ := h
      rwa [h1] at h2
    · have h2 : (ζ ^ 2) ^ (1 / 2 : ℂ) ∈ N₂ := h
      rw [h1] at h2; simpa using sN₂ _ h2
  obtain ⟨d1, d2⟩ := even_desc oN₂ sN₂ (hg.mono inter_subset_left) geven
  have dG := fun j => even_desc oN₂ sN₂ ((hG j).mono inter_subset_left) fun w _ => heven j w
  have hrt : ∀ s t : ℂ, (t ^ (1 / 2 : ℂ) = s ^ (1 / 2 : ℂ) ∨ t ^ (1 / 2 : ℂ) = -s ^ (1 / 2 : ℂ))
      → s = t := fun s t h => by
    rw [← sqrt_sq s, ← sqrt_sq t]; exact (sq_eq_sq_iff_eq_or_eq_neg.2 h).symm
  -- a compact neighborhood of `K²`
  have cK2 : IsCompact ((fun ζ : ℂ => ζ ^ 2) '' K) := H.isCompact_K.image (by fun_prop)
  obtain ⟨L, cL, hL1, hL2⟩ := exists_compact_between cK2 oS (hSeq ▸ image_mono hKN₂)
  obtain ⟨ψ, hψ⟩ := invert (Φ := fun j s => G j (s ^ (1 / 2 : ℂ))) (Ψ := fun s => g (s ^ (1 / 2 :
      ℂ))) oS cL hL2
    (by
      rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
      intro ε hε
      filter_upwards [hconv ε hε] with j hj s hs using hj _ hs.1)
    (fun j => (dG j).2) (fun j s hs t ht h => hrt _ _ (hopp j _ hs.1 _ ht.1 h)) d2 (fun s hs t ht
        h => hrt _ _ (hgopp _ hs.1 _ ht.1 h))
  set O := interior L with hO
  have h0O : (0 : ℂ) ∈ O := hL1 ⟨0, h0K, by simp⟩
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0O
  set N₃ : Set ℂ := {ζ | ζ ^ 2 ∈ O} with hN₃
  have oN₃ : IsOpen N₃ := isOpen_interior.preimage (by fun_prop)
  have hKN₃ : K ⊆ N₃ := fun w hw => hL1 ⟨w, hw, rfl⟩
  have hN₃₂ : N₃ ⊆ N₂ := fun ζ h => memS ζ (hL2 (interior_subset h))
  obtain ⟨B₀, hB₀⟩ := cL.isBounded.exists_norm_le
  have hB : ∀ ζ ∈ N₃, ‖ζ‖ ≤ 1 + B₀ := fun ζ h => by
    have := hB₀ _ (interior_subset h)
    rw [norm_pow] at this
    nlinarith [sq_nonneg (‖ζ‖ - 1), norm_nonneg ζ]
  have hB0 : 0 < 1 + B₀ := by
    have := hB₀ _ (interior_subset h0O); rw [norm_zero] at this; linarith
  -- the cutoff
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := H.isCompact_K.exists_cthickening_subset_open oN₃ hKN₃
  set δ := min δ₀ b with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hb
  set C := cthickening δ K with hC
  have cC : IsCompact C := H.isCompact_K.cthickening
  have hCN₃ : C ⊆ N₃ := (cthickening_mono (min_le_left _ _) K).trans hδ₀'
  obtain ⟨ϑ, s1, s2, s3, s4⟩ := exists_contDiff_support_eq_eq_one_iff (E := ℂ) (n := (⊤ : ℕ∞))
      (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ0 (by linarith) K)
  have hW : thickening (δ / 2) K ⊆ C := (thickening_mono (by linarith) K).trans
      (thickening_subset_cthickening _ _)
  have sW : ∀ ζ ∈ thickening (δ / 2) K, -ζ ∈ thickening (δ / 2) K := fun ζ h => by
    rw [mem_thickening_iff] at h ⊢
    obtain ⟨k, hk, h2⟩ := h
    exact ⟨-k, hsymm k hk, by rwa [dist_neg_neg]⟩
  refine ⟨C, cC, hCN₃.trans (hN₃₂.trans inter_subset_left), fun ζ h => ?_, thickening (δ / 2) K,
      isOpen_thickening, self_subset_thickening (by positivity) K, hW, sW,
    fun ζ h => geven ζ (hN₃₂ (hCN₃ (hW h))), fun ε hε => ?_⟩
  · rw [hC, H.isCompact_K.cthickening_eq_biUnion_closedBall hδ0.le] at h
    obtain ⟨k, hk, h2⟩ := mem_iUnion₂.1 h
    exact (infDist_le_dist_of_mem hk).trans (h2.trans (min_le_right _ _))
  set χ : ℂ → ℝ := fun ζ => ϑ ζ * ϑ (-ζ) with hχ
  have χs : ContDiff ℝ (⊤ : ℕ∞) χ := s1.mul (s1.comp contDiff_neg)
  have χ0 : ∀ ζ ∉ C, χ ζ = 0 := fun ζ h => by
    have : ζ ∉ Function.support ϑ := by rw [s3]; exact fun h1 => h (thickening_subset_cthickening
        _ _ h1)
    simp only [hχ, Function.notMem_support.1 this, zero_mul]
  have χ1 : ∀ ζ, |χ ζ| ≤ 1 := fun ζ => by
    have a1 := s2 ⟨ζ, rfl⟩; have a2 := s2 ⟨-ζ, rfl⟩
    rw [hχ, abs_of_nonneg (mul_nonneg a1.1 a2.1)]
    exact (mul_le_mul a1.2 a2.2 a2.1 zero_le_one).trans (by rw [one_mul])
  have χW : ∀ ζ ∈ thickening (δ / 2) K, χ ζ = 1 := fun ζ h => by
    simp only [hχ, (s4 ζ).1 (thickening_subset_cthickening _ _ h), (s4 (-ζ)).1
        (thickening_subset_cthickening _ _ (sW ζ h)), mul_one]
  obtain ⟨M, hM⟩ := cC.exists_bound_of_continuousOn (χs.continuous_fderiv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (subset_closure.trans
      (closure_subset_cthickening _ _) h0K))
  obtain ⟨δ', hδ', hδ'N⟩ := cC.exists_cthickening_subset_open oN₃ hCN₃
  -- the size of the error
  set A := (1 + B₀) * (1 / δ' + M + 1) with hA
  have hA0 : 0 < A := by positivity
  set η := min (ρ / 2) (ε * ρ / A) with hη
  have hη0 : 0 < η := by positivity
  have hηA : η / ρ * A ≤ ε := by
    have : η ≤ ε * ρ / A := min_le_right _ _
    rw [le_div_iff₀ hA0] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]; exact this
  filter_upwards [hψ η hη0] with j hj
  have hψ0 : ψ j 0 = 0 := by
    have h2 := hj.1 0 (interior_subset h0O)
    have h00 : (0 : ℂ) ^ (1 / 2 : ℂ) = 0 := by rw [zero_cpow]; norm_num
    have h3 : G j ((ψ j 0) ^ (1 / 2 : ℂ)) = G j 0 := by
      have := h2.2.1; simp only [h00, hg1] at this; rw [this, h1]
    have h4 := hopp j _ (hKN h0K) _ (h2.1).1 h3.symm
    exact (hrt 0 _ (by rw [h00]; exact h4)).symm
  obtain ⟨e, e1, e2, e3, e4⟩ := odd_root isOpen_interior hρ hρO ((min_le_left _ _).trans_lt (by
      linarith) : η < ρ) (hj.2 O interior_subset isOpen_interior) hψ0
    fun s hs => (hj.1 s (interior_subset hs)).2.2
  have e5 : ∀ ζ ∈ N₃, ‖e ζ‖ ≤ η / ρ * (1 + B₀) := fun ζ h => (e4 ζ h).trans
      (mul_le_mul_of_nonneg_left (hB ζ h) (by positivity))
  have e6 : ∀ ζ ∈ C, ‖deriv e ζ‖ ≤ η / ρ * (1 + B₀) / δ' := fun ζ h => by
    have hcb : closedBall ζ δ' ⊆ N₃ := (closedBall_subset_cthickening h δ').trans hδ'N
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ' ?_ fun t ht => e5 t (hcb
        (sphere_subset_closedBall ht))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hδ'.ne']; exact e1.mono hcb
  have hzero : ∀ ζ ∉ C, (fun ζ => χ ζ • e ζ) =ᶠ[𝓝 ζ] fun _ => 0 := fun ζ h => by
    filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds h] with t ht
    simp only [χ0 t ht, zero_smul]
  have eN : ∀ ζ ∈ N₃, ContDiffAt ℝ (⊤ : ℕ∞) e ζ := fun ζ h =>
    ((e1.analyticAt (oN₃.mem_nhds h)).contDiffAt).restrict_scalars ℝ
  have qb : ∀ ζ ∈ C, η / ρ * (1 + B₀) ≤ ε := fun ζ _ => by
    refine le_trans ?_ hηA
    rw [hA, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by have : 0 < 1 / δ' := by positivity
                                                     linarith)
  refine ⟨fun ζ => χ ζ • e ζ, ?_, fun ζ => ?_, fun ζ h => by simp only [χ0 ζ h, zero_smul],
      fun ζ => ?_, fun ζ => ?_, ?_, fun ζ h => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases h : ζ ∈ C
    · exact χs.contDiffAt.smul (eN ζ (hCN₃ h))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero ζ h)
  · simp only [hχ, neg_neg, e2, smul_neg]; rw [mul_comm]
  · by_cases h : ζ ∈ C
    · have k1 : HasFDerivAt χ (fderiv ℝ χ ζ) ζ := ((χs.differentiable (by simp)) ζ).hasFDerivAt
      have k2 : HasFDerivAt e ((ContinuousLinearMap.toSpanSingleton ℂ (deriv e ζ)).restrictScalars
          ℝ) ζ :=
        ((e1.differentiableAt (oN₃.mem_nhds (hCN₃ h))).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have k3 : ‖(ContinuousLinearMap.toSpanSingleton ℂ (deriv e ζ)).restrictScalars ℝ‖ ≤ ‖deriv e
          ζ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simp [mul_comm]
      have k4 := (k1.smul k2).fderiv
      rw [show (fun ζ => χ ζ • e ζ) = χ • e from rfl, k4]
      calc _ ≤ ‖χ ζ • (ContinuousLinearMap.toSpanSingleton ℂ (deriv e ζ)).restrictScalars ℝ‖ +
          ‖(fderiv ℝ χ ζ).smulRight (e ζ)‖ := norm_add_le _ _
        _ ≤ 1 * (η / ρ * (1 + B₀) / δ') + M * (η / ρ * (1 + B₀)) := by
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add (mul_le_mul (χ1 ζ) (k3.trans (e6 ζ h)) (norm_nonneg _) zero_le_one)
              (mul_le_mul (hM ζ h) (e5 ζ (hCN₃ h)) (norm_nonneg _) hM0)
        _ = η / ρ * ((1 + B₀) * (1 / δ' + M)) := by ring
        _ ≤ η / ρ * A := by
          rw [hA]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB0.le)
              (by positivity)
        _ ≤ ε := hηA
    · rw [(hzero ζ h).fderiv_eq]; simp [hε.le]
  · by_cases h : ζ ∈ C
    · simp only [norm_smul]
      exact (mul_le_mul (χ1 ζ) ((e5 ζ (hCN₃ h)).trans (qb ζ h)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
    · simp only [χ0 ζ h, zero_smul, norm_zero, hε.le]
  · refine (e1.mono (hW.trans hCN₃)).congr fun ζ h => ?_
    simp only [χW ζ h, one_smul]
  · have h5 : ζ ^ 2 ∈ O := hCN₃ (hW h)
    simp only [χW ζ h, one_smul]
    have h6 := (hj.1 _ (interior_subset h5)).2.1
    rw [← e3 ζ h5] at h6
    have h7 : G j (((ζ + e ζ) ^ 2) ^ (1 / 2 : ℂ)) = G j (ζ + e ζ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sqrt_sq ((ζ + e ζ) ^ 2)) with h8 | h8
      · rw [h8]
      · rw [h8, heven]
    rw [← h7, h6]
    exact d1 ζ (hN₃₂ (hCN₃ (hW h)))

/-! ## 12. Perturbations of the identity, collars, and recovered disks -/

/-- `id + Q` is a diffeomorphism of the plane if `‖DQ‖ ≤ 1/2`. -/
lemma perturb_homeo {Q : ℂ → ℂ} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hD : ∀ w, ‖fderiv ℝ Q w‖ ≤ 1 / 2) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ w, φ w = w + Q w) ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ.symm := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by simp)
  have hlip : LipschitzWith (1 / 2 : NNReal) Q := lipschitzWith_of_nnNorm_fderiv_le hQd fun w => by
    rw [← NNReal.coe_le_coe]; simpa using hD w
  have ha : ApproximatesLinearOn (fun w => w + Q w) ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ)
      : ℂ →L[ℝ] ℂ) univ (1 / 2 : NNReal) := by
    intro x _ y _
    have := hlip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    simpa [add_sub_add_comm] using this
  have hc : Subsingleton ℂ ∨ (1 / 2 : NNReal) < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ]
      ℂ)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      have h : ‖ContinuousLinearMap.id ℝ ℂ‖₊ = 1 := by ext; simp
      exact h
    rw [this, inv_one]
    rw [← NNReal.coe_lt_coe]; norm_num
  set φ : ℂ ≃ₜ ℂ := ha.toHomeomorph _ hc with hφ
  have h1 : ∀ w, φ w = w + Q w := fun w => rfl
  have hcd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_id.add hQ
  refine ⟨φ, h1, hcd, ?_⟩
  have hinv : ∀ w, ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ Q w :=
      fun w => by
    have h2 : ‖-(fderiv ℝ Q w)‖ < 1 := by rw [norm_neg]; linarith [hD w]
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub (-(fderiv ℝ Q w)) h2), ?_⟩
    ext v; simp
  choose e he using hinv
  refine φ.contDiff_symm (f₀' := e) (fun w => ?_) hcd
  rw [he]
  exact (hasFDerivAt_id w).add (hQd w).hasFDerivAt

/-- The rescaled perturbation `Z q(z/Z)`. -/
lemma scale_fderiv {q : ℂ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) {Z : ℂ} (hZ : Z ≠ 0) {ε : ℝ}
    (h : ∀ w, ‖fderiv ℝ q w‖ ≤ ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => Z * q (w / Z)) ∧ ∀ w, ‖fderiv ℝ (fun w => Z * q (w / Z))
        w‖ ≤ ε := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => w / Z) := contDiff_id.div_const Z
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun w => Z * q (w / Z)) := contDiff_const.mul (hq.comp h1)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h 0)
  refine ⟨hc, fun w => ?_⟩
  have hqd : Differentiable ℝ q := hq.differentiable (by simp)
  have hlip : LipschitzWith ε.toNNReal q := lipschitzWith_of_nnNorm_fderiv_le hqd fun w => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal ε hε]; exact h w
  have hlip2 : LipschitzWith ε.toNNReal (fun w => Z * q (w / Z)) :=
      LipschitzWith.of_dist_le_mul fun x y => by
    have := hlip.dist_le_mul (x / Z) (y / Z)
    rw [Real.coe_toNNReal ε hε] at this ⊢
    rw [dist_eq_norm, dist_eq_norm] at this ⊢
    rw [← mul_sub, norm_mul]
    rw [← sub_div, norm_div] at this
    calc ‖Z‖ * ‖q (x / Z) - q (y / Z)‖ ≤ ‖Z‖ * (ε * (‖x - y‖ / ‖Z‖)) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = ε * ‖x - y‖ := by have := norm_ne_zero_iff.2 hZ
                            field_simp
  have := norm_fderiv_le_of_lipschitz ℝ hlip2 (x₀ := w)
  rwa [Real.coe_toNNReal ε hε] at this

/-- A full continuum has arbitrarily small disk neighborhoods with connected complement of the
continuum in the disk. -/
lemma Collapse.collar {K O : Set ℂ} {x : ℂ} {β : OpenPartialHomeomorph ℂ ℂ} {R : ℝ} {π σ : ℂ → ℂ}
    (H : Collapse K O x β R π σ) :
    IsPreconnected (β.target \ K) := by
  have h1 : IsPreconnected ({0}ᶜ : Set ℂ) := (isConnected_compl_singleton_of_one_lt_rank (by simp)
      0).isPreconnected
  have h2 : β.target \ K = (fun u => σ (β u)) '' {0}ᶜ := by
    ext w
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := H.π_mem h3 h4
      refine ⟨β.symm (π w), fun h => H.maps w h4 ?_, ?_⟩
      · rw [mem_singleton_iff] at h
        rw [← H.base, ← h, β.right_inv h5]
      · simp only [β.right_inv h5]; exact H.left w h4
    · rintro ⟨u, hu, rfl⟩
      have h3 : β u ≠ x := fun h => hu (by
        have hs : ∀ v, v ∈ β.source := fun v => H.source ▸ mem_univ v
        exact β.injOn (hs u) (hs 0) (h.trans H.base.symm))
      exact ⟨H.σ_mem (H.mem u) h3, H.maps' _ h3⟩
  rw [h2]
  refine h1.image _ (H.cont'.comp H.cts.continuousOn fun u hu h => hu ?_)
  have hs : ∀ v, v ∈ β.source := fun v => H.source ▸ mem_univ v
  exact β.injOn (hs u) (hs 0) (h.trans H.base.symm)

/-- Symmetry of a proper restriction of an even map. -/
lemma symm_of_proper {F : ℂ → ℂ} (hc : Continuous F) (he : ∀ w, F (-w) = F w) {E V : Set ℂ}
    (hV : IsOpen V) (hE : IsOpen E) (hEc : IsPreconnected E)
    (h0 : (0 : ℂ) ∈ E) (him : F '' E = V) (hp : ∀ C ⊆ V, IsCompact C → IsCompact (E ∩ F ⁻¹' C))
        : ∀ w ∈ E, -w ∈ E := by
  have ho : IsOpen (F ⁻¹' V \ E) := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq, hqE⟩
    obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hq)
    have hK := hp _ h1 (isCompact_closedBall _ ε)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hε),
        hK.isClosed.isOpen_compl.mem_nhds fun h => hqE h.1] with x h2 h3
    exact ⟨h1 h2, fun h4 => h3 ⟨h4, h2⟩⟩
  have hneg : IsPreconnected ((fun w : ℂ => -w) '' E) := hEc.image _ continuousOn_neg
  have hsub : (fun w : ℂ => -w) '' E ⊆ E ∪ (F ⁻¹' V \ E) := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases h : -w ∈ E
    · exact Or.inl h
    · refine Or.inr ⟨?_, h⟩
      rw [mem_preimage, he w]; exact him ▸ ⟨w, hw, rfl⟩
  have := hneg.subset_left_of_subset_union hE ho (disjoint_left.2 fun x h1 h2 => h2.2 h1) hsub ⟨0,
      ⟨0, h0, neg_zero⟩, h0⟩
  exact fun w hw => this ⟨w, hw, rfl⟩

/-- The derivative of `f_c^n` vanishes only where the orbit meets `0`. -/
lemma deriv_iter_ne (c : ℂ) : ∀ (n : ℕ) (w : ℂ), (∀ i < n, (f c)^[i] w ≠ 0) → deriv (f c)^[n] w ≠ 0
  | 0, w, _ => by simp
  | n + 1, w, h => by
    have h1 : HasDerivAt (f c) (2 * w) w := by
      have := ((hasDerivAt_id w).pow 2).add_const c
      have e : f c = fun x => x ^ 2 + c := rfl
      rw [e]; simpa using this
    have h2 : HasDerivAt (f c)^[n] (deriv (f c)^[n] (f c w)) (f c w) := ((f_iter_diff c n)
        _).hasDerivAt
    have h3 : HasDerivAt (f c)^[n + 1] (deriv (f c)^[n] (f c w) * (2 * w)) w := h2.comp w h1
    rw [h3.deriv]
    refine mul_ne_zero (deriv_iter_ne c n _ fun i hi => ?_) (mul_ne_zero two_ne_zero (h 0 (by
        omega)))
    have := h (i + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

/-- **The disks of Proposition 6.1 form an admissible pair** (used in Sections 7.3 and 8.1 without
comment). In `Recovered` the count of preimages is known off `K₀` only; since the critical points
of `f_c^p` other than `0` are not in
`V'`, the count extends to all of `V`. -/
theorem adm_of_recovered {c : ℂ} {p : ℕ} (hp : 0 < p) {K₀ : Set ℂ} {m₀ b Ds : ℝ} {V V' : Set ℂ}
    (hb : 0 ≤ b) (R : Funnel.Recovered c p K₀ m₀ b Ds V V')
    (h0 : (0 : ℂ) ∈ K₀) (hz : z c p ∈ K₀) : Adm c p V' V := by
  have hKV : K₀ ⊆ V' := fun w hw => R.nbhd (by
    change infDist w K₀ ≤ _
    rw [infDist_zero_of_mem hw]; exact mul_nonneg hb diam_nonneg)
  have hc : Continuous (f c)^[p] := (f_iter_diff c p).continuous
  have h0V : (0 : ℂ) ∈ V' := hKV h0
  have hV'V : V' ⊆ V := subset_closure.trans R.sub
  have hsymm := symm_of_proper hc (fun w => f_iter_even c w hp) R.disk.1 R.disk'.1
      R.disk'.2.1.isPreconnected h0V R.proper.image R.proper.proper
  have hcV : Continuous (f c) := (f_iter_diff c 1).continuous
  have hop1 : IsOpenMap (f c) := isOpenMap_iter c 1
  have hpe : ∀ w, (f c)^[p - 1] (f c w) = (f c)^[p] w := fun w => by
    rw [← Function.iterate_succ_apply]; congr 1; omega
  have hfV : IsOpen (f c '' V') := hop1 _ R.disk'.1
  -- `f_c^(p-1)` is a local homeomorphism on `f_c(V')`
  have hloc : ∀ u ∈ f c '' V', ∃ O ∈ 𝓝 u, InjOn (f c)^[p - 1] O := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : deriv (f c)^[p - 1] (f c w) ≠ 0 := deriv_iter_ne c _ _ fun i hi h => by
      rw [← Function.iterate_succ_apply] at h
      exact disjoint_left.1 (R.disj (i + 1) (by omega) (by omega)) ⟨w, hw, h⟩ (hV'V h0V)
    have h2 : HasStrictDerivAt (f c)^[p - 1] (deriv (f c)^[p - 1] (f c w)) (f c w) :=
      ((f_iter_diff c (p - 1)).analyticAt _).hasStrictDerivAt
    have h3 := h2.hasStrictFDerivAt_equiv h1
    exact ⟨_, (h3.toOpenPartialHomeomorph _).open_source.mem_nhds
        h3.mem_toOpenPartialHomeomorph_source, (h3.toOpenPartialHomeomorph _).injOn⟩
  set B : Set ℂ := {w | ∃ u ∈ f c '' V', ∃ v ∈ f c '' V', u ≠ v ∧ (f c)^[p - 1] u =
      w ∧ (f c)^[p - 1] v = w} with hB
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨u, hu, v, hv, huv, h1, h2⟩
    obtain ⟨O₁, O₂, o1, o2, m1, m2, hd⟩ := t2_separation huv
    have a1 := (isOpenMap_iter c (p - 1)) _ (o1.inter hfV)
    have a2 := (isOpenMap_iter c (p - 1)) _ (o2.inter hfV)
    filter_upwards [a1.mem_nhds ⟨u, ⟨m1, hu⟩, h1⟩, a2.mem_nhds ⟨v, ⟨m2, hv⟩, h2⟩] with t ht1 ht2
    obtain ⟨u', hu', h3⟩ := ht1
    obtain ⟨v', hv', h4⟩ := ht2
    exact ⟨u', hu'.2, v', hv'.2, fun h => disjoint_left.1 hd hu'.1 (h ▸ hv'.1), h3, h4⟩
  have hBc : IsOpen (V \ B) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, hwB⟩
    by_contra hcon
    have hfr : ∃ᶠ t in 𝓝 w, t ∈ B := by
      rw [Filter.Frequently]
      exact fun h => hcon (by filter_upwards [h, R.disk.1.mem_nhds hw] with t h1 h2 using ⟨h2, h1⟩)
    obtain ⟨s, hs, hsB⟩ := exists_seq_forall_of_frequently hfr
    choose u hu v hv huv h1 h2 using hsB
    obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (R.disk.1.mem_nhds hw)
    have hL := (R.proper.proper _ hεV (isCompact_closedBall w ε)).image hcV
    set L := f c '' (V' ∩ (f c)^[p] ⁻¹' closedBall w ε) with hLdef
    have hLV : L ⊆ f c '' V' := image_mono inter_subset_left
    have hin : ∀ x n, x ∈ f c '' V' → (f c)^[p - 1] x = s n → s n ∈ closedBall w ε → x ∈ L := by
      rintro _ n ⟨x, hx, rfl⟩ h3 h4
      exact ⟨x, ⟨hx, by rw [mem_preimage, ← hpe, h3]; exact h4⟩, rfl⟩
    have hev : ∀ᶠ n in atTop, s n ∈ closedBall w ε := hs (closedBall_mem_nhds w hε)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    obtain ⟨x, hx, k, hk, hkx⟩ := (hL.prod hL).tendsto_subseq (x := fun n => (u (n + n₀),
        v (n + n₀)))
      fun n => ⟨hin _ (n + n₀) (hu _) (h1 _) (hn₀ _ (by omega)), hin _ (n + n₀) (hv _) (h2 _)
          (hn₀ _ (by omega))⟩
    have hsk : Tendsto (fun n => s (k n + n₀)) atTop (𝓝 w) := hs.comp ((tendsto_add_atTop_nat
        n₀).comp hk.tendsto_atTop)
    have k1 : Tendsto (fun n => u (k n + n₀)) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hkx
    have k2 : Tendsto (fun n => v (k n + n₀)) atTop (𝓝 x.2) := (continuous_snd.tendsto x).comp hkx
    have hcp : Continuous (f c)^[p - 1] := (f_iter_diff c (p - 1)).continuous
    have e1 : (f c)^[p - 1] x.1 = w := tendsto_nhds_unique ((hcp.tendsto _).comp k1)
        (by simpa only [Function.comp_def, h1] using hsk)
    have e2 : (f c)^[p - 1] x.2 = w := tendsto_nhds_unique ((hcp.tendsto _).comp k2)
        (by simpa only [Function.comp_def, h2] using hsk)
    by_cases h3 : x.1 = x.2
    · obtain ⟨O, hO, hOi⟩ := hloc x.1 (hLV hx.1)
      obtain ⟨n, h4, h5⟩ := ((k1.eventually hO).and (k2.eventually (h3 ▸ hO))).exists
      exact huv _ (hOi h4 h5 ((h1 _).trans (h2 _).symm))
    · exact hwB ⟨x.1, hLV hx.1, x.2, hLV hx.2, h3, e1, e2⟩
  -- a value off `K₀`
  have hoff : ∀ w ∈ V, w ∉ K₀ → w ∉ B := by
    rintro w hw hwK ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, huv, h1, h2⟩
    rw [hpe] at h1 h2
    have hx0 : x ≠ -x := fun h3 => hwK (by
      have : x = 0 := by linear_combination (1 / 2 : ℂ) * h3
      rw [← h1, this]; exact hz)
    have h3 : ({x, -x} : Set ℂ) ⊆ V' ∩ (f c)^[p] ⁻¹' {w} := by
      rintro _ (rfl | rfl)
      · exact ⟨hx, h1⟩
      · exact ⟨hsymm _ hx, (f_iter_even c x hp).trans h1⟩
    have hct := R.proper.two w ⟨hw, hwK⟩
    have h4 := eq_of_subset_of_ncard_le h3 (by rw [hct, ncard_pair hx0]) (finite_of_ncard_ne_zero
        (by rw [hct]; norm_num))
    have : y ∈ ({x, -x} : Set ℂ) := by rw [h4]; exact ⟨hy, h2⟩
    rcases this with h | h
    · exact huv (by rw [h])
    · exact huv (by rw [mem_singleton_iff.1 h, f_even])
  obtain ⟨w₀, hw₀, hw₀K⟩ : ∃ w ∈ V, w ∉ K₀ := by
    by_contra! h
    have h1 : closure V' ⊆ V' := R.sub.trans (fun w hw => hKV (h w hw))
    have h2 : V' = univ := IsClopen.eq_univ ⟨isClosed_of_closure_subset h1, R.disk'.1⟩ ⟨0, h0V⟩
    have := R.compact
    rw [h2, closure_univ] at this
    exact noncompact_univ ℂ this
  have hBe : ∀ w ∈ V, w ∉ B := by
    have h1 : V ⊆ (V \ B) ∪ B := fun w hw => by
      by_cases h : w ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hw, h⟩
    have := R.disk.2.1.isPreconnected.subset_left_of_subset_union hBc hBo (disjoint_left.2 fun x
        h1 h2 => h1.2 h2) h1 ⟨w₀, hw₀, hw₀, hoff w₀ hw₀ hw₀K⟩
    exact fun w hw => (this hw).2
  have hmaps : ∀ x ∈ V', (f c)^[p] x ∈ V := fun x hx => R.proper.image ▸ ⟨x, hx, rfl⟩
  have hopp : ∀ x ∈ V', ∀ y ∈ V', (f c)^[p] x = (f c)^[p] y → y = x ∨ y = -x := fun x hx y hy h =>
      by
    by_contra hcon
    refine hBe _ (hmaps x hx) ⟨f c x, ⟨x, hx, rfl⟩, f c y, ⟨y, hy, rfl⟩, fun h1 => hcon ?_, hpe x,
        (hpe y).trans h.symm⟩
    unfold f at h1
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h1).symm
  refine ⟨R.disk, R.disk', R.compact, R.sub, R.sub8, h0V, hKV hz, R.proper.image, R.proper.proper,
      fun ζ hζ h => ?_, fun w hw hne => ?_, R.images8, R.disj, R.disj'⟩
  · rcases hopp 0 h0V ζ hζ h.symm with h1 | h1
    · exact h1
    · simpa using h1
  · obtain ⟨x, hx, rfl⟩ := R.proper.image.symm.subset hw
    have hx0 : x ≠ -x := fun h3 => hne (by
      have : x = 0 := by linear_combination (1 / 2 : ℂ) * h3
      rw [this]; rfl)
    rw [← ncard_pair hx0]
    congr 1
    ext y
    constructor
    · exact fun h => hopp x hx y h.1 h.2.symm
    · rintro (rfl | rfl)
      · exact ⟨hx, rfl⟩
      · exact ⟨hsymm _ hx, f_iter_even c x hp⟩

/-- "Both `V` and `V_j` are disks that miss `z_1, …, z_{p-1}` and contain `K₀`, so a small disk
about the full continuum `K₀` lies in both, and a path in it from `0` to
`z_p` represents both classes": there is one path in `V ∩ V₁`, and every path in `V` or in `V₁` is
equivalent to it. -/
lemma same_class (hDC : DiskChart) (hCF : CollapseFact) {c : ℂ} {p : ℕ} {V V₁ K₀ : Set ℂ}
    (hV : Funnel.IsDisk V) (hVb : Bornology.IsBounded V)
    (hm : ∀ i, 1 ≤ i → i < p → z c i ∉ V) (hV₁ : Funnel.IsDisk V₁) (hV₁b : Bornology.IsBounded
        V₁) (hm₁ : ∀ i, 1 ≤ i → i < p → z c i ∉ V₁)
    (hK : IsCompact K₀) (hKc : IsConnected K₀) (hKf : IsPreconnected K₀ᶜ) (h0 : (0 : ℂ) ∈ K₀)
        (hz : z c p ∈ K₀)
    (hKV : K₀ ⊆ V) (hKV₁ : K₀ ⊆ V₁) (hcX : c ∈ Xp p) :
    ∃ q₀ : PathSpace p, q₀.val.1 = c ∧ (∀ t, q₀.val.2 t ∈ V ∩ V₁) ∧ ∀ q : PathSpace p, q.val.1 =
        c → ((∀ t, q.val.2 t ∈ V) ∨ ∀ t, q.val.2 t ∈ V₁) → q ≈ q₀ := by
  obtain ⟨β, R, π, σ, col⟩ := hCF K₀ (V ∩ V₁) 0 hK hKc hKf h0 (hV.1.inter hV₁.1)
      (subset_inter hKV hKV₁)
  obtain ⟨g1, hg1, hg1'⟩ := col.core hz
  let q₀ : PathSpace p := ⟨(c, ⟨fun t => β (((t : ℝ) : ℂ) * g1), col.cts.comp (by fun_prop)⟩),
      hcX, by simp [col.base],
    by simp [hg1'], fun t i h1 h2 h => hm₁ i h1 h2 (col.target (h ▸ col.mem _)).2⟩
  have hin : ∀ t, q₀.val.2 t ∈ V ∩ V₁ := fun t => col.target (col.mem _)
  refine ⟨q₀, rfl, hin, fun q hq1 hq2 => ?_⟩
  rcases hq2 with hq2 | hq2
  · obtain ⟨βV, sV, tV, -⟩ := hDC V hV hVb 0 (hKV h0)
    exact path_unique hq1 sV (fun i h1 h2 => by rw [tV, hq1]; exact hm i h1 h2)
        (by rw [tV]; exact hq2) (by rw [tV]; exact fun t => (hin t).1)
  · obtain ⟨βV, sV, tV, -⟩ := hDC V₁ hV₁ hV₁b 0 (hKV₁ h0)
    exact path_unique hq1 sV (fun i h1 h2 => by rw [tV, hq1]; exact hm₁ i h1 h2)
        (by rw [tV]; exact hq2) (by rw [tV]; exact fun t => (hin t).2)

/-- "The class of `V` is the class of `V₁`": both contain paths from `0` to `z_p(c)`, and all of
these are equivalent. -/
def SameClass (c : ℂ) (p : ℕ) (V V₁ : Set ℂ) : Prop := ∃ q₀ : PathSpace p, q₀.val.1 = c ∧ (∀ t,
    q₀.val.2 t ∈ V ∩ V₁) ∧
  ∀ q : PathSpace p, q.val.1 = c → ((∀ t, q.val.2 t ∈ V) ∨ ∀ t, q.val.2 t ∈ V₁) → (⟦q⟧ : Cp p) =
      ⟦q₀⟧

lemma SameClass.classIn {c a : ℂ} {p : ℕ} {V V₁ : Set ℂ} (h : SameClass c p V V₁)
    (hcl : ClassIn c p V₁ a) : ClassIn c p V a := by
  obtain ⟨q₀, h1, h2, h3⟩ := h
  obtain ⟨ha, ha0, q, hq1, hq2, hq3⟩ := hcl
  exact ⟨ha, ha0, q₀, h1, fun t => (h2 t).1, h3 q hq1 (Or.inr hq2) ▸ hq3⟩

/-! ## 13. The changed map satisfies the hypotheses of Proposition 6.1 -/
private lemma changedCycle_full (hCF : CollapseFact) {c : ℂ} {p : ℕ} {E V K₀ : Set ℂ}
    (A : Adm c p E V) {F : ℂ → ℂ} {Kc : ℕ → Set ℂ}
    (hKc0 : Kc 0 = K₀) (hKcomp : ∀ i, IsCompact (Kc i)) (hKnonempty : ∀ i, (Kc i).Nonempty)
    (hK₀conn : IsConnected K₀)
    (hK₀full : IsPreconnected K₀ᶜ) (h0K₀ : (0 : ℂ) ∈ K₀) (hK₀E : K₀ ⊆ E)
    (hKi : ∀ i, 1 ≤ i → i < p → Kc i ⊆ (f c)^[i] '' E)
    (hFf' : ∀ i, 1 ≤ i → i < p → ∀ w ∈ (f c)^[i] '' E, ∀ n, i + n ≤ p →
      F^[n] w = (f c)^[n] w)
    (hstepn : ∀ n i, F^[n] '' Kc i = Kc (n + i)) (hcyc : Kc p = Kc 0) :
    ∀ i < p, IsPreconnected (Kc i)ᶜ := by
  have hEV := A.sub'
  have hEo := A.disk'.1
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · rw [hKc0]; exact hK₀full
  · obtain ⟨β, R, π, σ, col⟩ := hCF K₀ V 0 (hKc0 ▸ hKcomp 0) hK₀conn hK₀full h0K₀ A.disk.1
      (hK₀E.trans hEV)
    set X := (f c)^[i] '' E with hX
    have hXo : IsOpen X := isOpenMap_iter c i _ hEo
    have hinj := A.injOn h1 hi
    have hcont : Continuous (f c)^[p - i] := (f_iter_diff c (p - i)).continuous
    have himgX : (f c)^[p - i] '' X = V := by
      rw [hX, ← image_comp, ← Function.iterate_add, Nat.sub_add_cancel hi.le]; exact A.image
    set k := Function.invFunOn (f c)^[p - i] X with hk
    have k1 : ∀ v ∈ V, k v ∈ X ∧ (f c)^[p - i] (k v) = v := fun v hv => by
      rw [← himgX] at hv
      exact ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
    have k2 : ContinuousOn k V := by
      rw [_root_.continuousOn_iff']
      intro O hO
      refine ⟨(f c)^[p - i] '' (O ∩ X), isOpenMap_iter c _ _ (hO.inter hXo), ?_⟩
      ext v
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨⟨k v, ⟨h3, (k1 v h4).1⟩, (k1 v h4).2⟩, h4⟩
      · rintro ⟨⟨x, ⟨h3, h4⟩, rfl⟩, h5⟩
        refine ⟨?_, h5⟩
        rw [mem_preimage, hinj (k1 _ h5).1 h4 (k1 _ h5).2]; exact h3
    have hKiX := hKi i h1 hi
    have hback : ∀ x ∈ X, (f c)^[p - i] x ∈ K₀ ↔ x ∈ Kc i := fun x hx => by
      have h3 : F^[p - i] '' Kc i = K₀ := by rw [hstepn, Nat.sub_add_cancel hi.le, hcyc, hKc0]
      constructor
      · intro h4
        rw [← h3] at h4
        obtain ⟨y, hy, h5⟩ := h4
        rw [hFf' i h1 hi y (hKiX hy) _ (by omega)] at h5
        rw [← hinj (hKiX hy) hx h5]; exact hy
      · intro h4
        rw [← h3, ← hFf' i h1 hi x hx _ (by omega)]; exact ⟨x, h4, rfl⟩
    refine compl_preconn (W := X ∩ (f c)^[p - i] ⁻¹' β.target) (hKcomp i).isClosed
        (hKnonempty i) (hXo.inter (β.open_target.preimage hcont))
      (fun x hx => ⟨hKiX hx, col.sub ((hback x (hKiX hx)).2 hx)⟩) ?_
    have : (X ∩ (f c)^[p - i] ⁻¹' β.target) \ Kc i = k '' (β.target \ K₀) := by
      ext x
      constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨(f c)^[p - i] x, ⟨h4, fun h => h5 ((hback x h3).1 h)⟩, hinj (k1 _ (col.target
            h4)).1 h3 (k1 _ (col.target h4)).2⟩
      · rintro ⟨v, ⟨h3, h4⟩, rfl⟩
        have h5 := k1 v (col.target h3)
        exact ⟨⟨h5.1, by rw [mem_preimage, h5.2]; exact h3⟩, fun h => h4 (h5.2 ▸ (hback _
            h5.1).2 h)⟩
    rw [this]
    exact col.collar.image _ (k2.mono fun v hv => col.target hv.1)

private lemma mapsTo_of_eq_self_off {φ : ℂ → ℂ} (hφ : Function.Injective φ) {C E : Set ℂ}
    (hCE : C ⊆ E) (hoff : ∀ w ∉ C, φ w = w) : ∀ w ∈ E, φ w ∈ E := by
  intro w hw
  by_contra h
  have hn := hoff _ fun hn => h (hCE hn)
  rw [hφ hn] at h
  exact h hw

private lemma odd_apply_zero {q : ℂ → ℂ} (hodd : ∀ ζ, q (-ζ) = -q ζ) : q 0 = 0 := by
  have h := hodd 0
  rw [neg_zero] at h
  linear_combination (1 / 2 : ℂ) * h

/-- For `φ(w) = w + Z q(w/Z)` with `|Z| < 8` and `|q| ≤ 1/8`, the points which `f_c ∘ φ` sends
into the disk of radius `8` have modulus at most `9/2`. -/
private lemma norm_le_of_norm_changed_lt {c Z : ℂ} (hc4 : ‖c‖ < 4) (hZ8 : ‖Z‖ < 8) {q φ : ℂ → ℂ}
    (hφ : ∀ w, φ w = w + Z * q (w / Z)) {e : ℝ} (he : e ≤ 1 / 8) (hqn : ∀ ζ, ‖q ζ‖ ≤ e) {w : ℂ}
    (h : ‖f c (φ w)‖ < 8) : ‖w‖ ≤ 9 / 2 := by
  have h1 : ‖φ w‖ ^ 2 < 12 := by
    have : φ w ^ 2 = f c (φ w) - c := by change _ = (φ w ^ 2 + c) - c; ring
    rw [← norm_pow, this]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have h2 : ‖φ w‖ ≤ 7 / 2 := by nlinarith [norm_nonneg (φ w)]
  have h3 : ‖Z * q (w / Z)‖ ≤ 1 := by
    rw [norm_mul]
    have := mul_le_mul hZ8.le ((hqn (w / Z)).trans he) (norm_nonneg _) (by norm_num)
    linarith
  calc ‖w‖ = ‖φ w - Z * q (w / Z)‖ := by rw [hφ]; congr 1; ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 9 / 2 := by linarith

/-- **The cycle of `F` and the hypotheses of Proposition 6.1** (proof of Proposition 7.4, last
three paragraphs), for one index: from the odd perturbation `q` of `normal_form` with
`‖Dq‖, |q| ≤ e ≤ 1/8` one gets the diffeomorphism `φ(w) = w + z_p q(w/z_p)` such that `F = f_c ∘
φ` with the cycle `F^i(z_p K(g))` is a planar pair as in Section 6, with `ε = b/2` and dilatation
`((1+e)²/(1-2e))⁸` up to time `8p`. The bounds do not involve `p`. -/
theorem changed_map (hDC : DiskChart) (hCF : CollapseFact) {c a : ℂ} {p : ℕ} {E V : Set ℂ} (A :
    Adm c p E V) (hcl : ClassIn c p V a) (hp2 : 2 ≤ p) (hc4 : ‖c‖ < 4) (hZ : z c p ≠ 0) {D : ℕ →
    Set ℂ} (hD : Basin a p D) {g : ℂ → ℂ} {U' U K : Set ℂ} (H : QuadLike g U' U K) (hs : ∀ ζ ∈ K,
    -ζ ∈ K) (h0K : (0 : ℂ) ∈ K) (hg1 : g 0 = 1) {C W : Set ℂ} (hCc : IsCompact C) (hCE : ∀ ζ ∈ C,
    z c p * ζ ∈ E) (hWo : IsOpen W) (hKW : K ⊆ W) (hWC : W ⊆ C) {b : ℝ} (hCb : ∀ ζ ∈ C, infDist ζ
    K ≤ b / 2 * diam K) {q : ℂ → ℂ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hodd : ∀ ζ, q (-ζ) = -q ζ)
    (hoffq : ∀ ζ ∉ C, q ζ = 0) {e : ℝ} (he : e ≤ 1 / 8) (hDq : ∀ ζ, ‖fderiv ℝ q ζ‖ ≤ e) (hqn : ∀
    ζ, ‖q ζ‖ ≤ e) (hqh : DifferentiableOn ℂ q W) (heq : ∀ ζ ∈ W, (f c)^[p] (z c p * (ζ + q ζ)) / z
    c p = g ζ) : ∃ φ : ℂ ≃ₜ ℂ, PlanarPair c φ p (((1 + e) ^ 2 / (1 - 2 * e)) ^ 8) (b / 2) (fun i
    => (fun w => f c (φ w))^[i] '' ((fun ζ => z c p * ζ) '' K)) := by
  have hp : 0 < p := by omega
  have he0 : 0 ≤ e := (norm_nonneg _).trans (hqn 0)
  set Z := z c p with hZdef
  obtain ⟨hQ1, hQ2⟩ := scale_fderiv hq hZ hDq
  obtain ⟨φ, hφ, hφs, hφs'⟩ := perturb_homeo hQ1 fun w => (hQ2 w).trans (by linarith)
  refine ⟨φ, ?_⟩
  set F : ℂ → ℂ := fun w => f c (φ w) with hF
  set K₀ : Set ℂ := (fun ζ => Z * ζ) '' K with hK₀
  set Kc : ℕ → Set ℂ := fun i => F^[i] '' K₀ with hKc
  have hKc0 : Kc 0 = K₀ := by simp [hKc]
  -- the support of `φ`
  set C' : Set ℂ := (fun ζ => Z * ζ) '' C with hC'
  have cC' : IsCompact C' := hCc.image (by fun_prop)
  have hC'E : C' ⊆ E := by rintro _ ⟨ζ, h, rfl⟩; exact hCE ζ h
  have hKC : K ⊆ C := hKW.trans hWC
  have hK₀C : K₀ ⊆ C' := image_mono hKC
  have hK₀E : K₀ ⊆ E := hK₀C.trans hC'E
  have hEV := A.sub'
  have hoff : ∀ w ∉ C', φ w = w := fun w h => by
    rw [hφ, hoffq, mul_zero, add_zero]
    exact fun h1 => h ⟨w / Z, h1, mul_div_cancel₀ _ hZ⟩
  have hφE := mapsTo_of_eq_self_off φ.injective hC'E hoff
  have hφ0 : φ 0 = 0 := by rw [hφ, zero_div, odd_apply_zero hodd]; simp
  have hφodd : ∀ w, φ (-w) = -φ w := fun w => by rw [hφ, hφ, neg_div, hodd]; ring
  have hφZ : ∀ ζ, φ (Z * ζ) = Z * (ζ + q ζ) := fun ζ => by rw [hφ, mul_div_cancel_left₀ _ hZ]; ring
  have hφc : Continuous φ := φ.continuous
  have hfc : Continuous (f c) := (f_iter_diff c 1).continuous
  have hFc : Continuous F := hfc.comp hφc
  have himg : ∀ i, 1 ≤ i → i < p → ∀ w ∈ (f c)^[i] '' E, w ∉ C' := fun i h1 h2 w hw h =>
      disjoint_left.1 (A.disj i h1 h2) hw (hEV (hC'E h))
  have hFit : ∀ w ∈ E, ∀ i, 1 ≤ i → i ≤ p → F^[i] w = (f c)^[i] (φ w) := by
    intro w hw i h1
    induction i, h1 using Nat.le_induction with
    | base => intro _; rfl
    | succ i h1 ih =>
      intro h2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      change f c (φ _) = _
      rw [hoff _ (himg i h1 (by omega) _ ⟨_, hφE w hw, rfl⟩)]
  have hKi : ∀ i, 1 ≤ i → i < p → Kc i ⊆ (f c)^[i] '' E := by
    rintro i h1 h2 _ ⟨w, hw, rfl⟩
    exact ⟨φ w, hφE w (hK₀E hw), (hFit w (hK₀E hw) i h1 h2.le).symm⟩
  -- (7.1)
  have h71 : ∀ ζ ∈ W, F^[p] (Z * ζ) = Z * g ζ := fun ζ hζ => by
    rw [hFit _ (hCE ζ (hWC hζ)) p hp le_rfl, hφZ, ← heq ζ hζ, mul_div_cancel₀ _ hZ]
  have hcyc : Kc p = Kc 0 := by
    rw [hKc0]
    ext w
    constructor
    · rintro ⟨_, ⟨ζ, h, rfl⟩, rfl⟩
      exact ⟨g ζ, H.maps h, (h71 ζ (hKW h)).symm⟩
    · rintro ⟨ζ, h, rfl⟩
      obtain ⟨ξ, h1, rfl⟩ := H.image_K.symm.subset h
      exact ⟨Z * ξ, ⟨ξ, h1, rfl⟩, h71 ξ (hKW h1)⟩
  have hstep : ∀ i, F '' Kc i = Kc (i + 1) := fun i => by
    simp only [hKc, Function.iterate_succ', image_comp]
  have hstepn : ∀ n i, F^[n] '' Kc i = Kc (n + i) := fun n i => by
    simp only [hKc, Function.iterate_add, image_comp]
  have hzZ : Z ∈ K₀ := ⟨1, by rw [← hg1]; exact H.maps h0K, mul_one Z⟩
  have h0K₀ : (0 : ℂ) ∈ K₀ := ⟨0, h0K, mul_zero Z⟩
  have hKcomp : ∀ i, IsCompact (Kc i) := fun i => (H.isCompact_K.image (by fun_prop)).image
      (hFc.iterate i)
  have hK₀conn : IsConnected K₀ := H.conn.image _ (by fun_prop)
  have hK₀full : IsPreconnected K₀ᶜ := by
    have : K₀ᶜ = (fun ζ => Z * ζ) '' Kᶜ := (image_compl_eq (f := fun ζ => Z * ζ)
        (Homeomorph.mulLeft₀ Z hZ).bijective).symm
    rw [this]; exact H.full.image _ (by fun_prop)
  have hK₀nt : K₀.Nontrivial := ⟨0, h0K₀, Z, hzZ, hZ.symm⟩
  -- on `f_c^i(E)` the map `F` is `f_c`
  have hFf : ∀ i, 1 ≤ i → i < p → ∀ w ∈ (f c)^[i] '' E, F w = f c w := fun i h1 h2 w hw => by
    change f c (φ w) = _; rw [hoff _ (himg i h1 h2 w hw)]
  have hFf' : ∀ i, 1 ≤ i → i < p → ∀ w ∈ (f c)^[i] '' E, ∀ n, i + n ≤ p → F^[n] w = (f c)^[n] w :=
      by
    intro i h1 h2 w hw n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h3
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      refine hFf (n + i) (by omega) (by omega) _ ?_
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x, hx, by rw [Function.iterate_add_apply]⟩
  have hfull := changedCycle_full hCF A hKc0 hKcomp (fun i => hK₀conn.nonempty.image (F^[i]))
    hK₀conn hK₀full h0K₀ hK₀E hKi hFf' hstepn hcyc
  have hdisj : ∀ i < p, ∀ j < p, i < j → Disjoint (Kc i) (Kc j) := by
    intro i hi j hj hij
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hKc0]
      exact ((A.disj j (by omega) hj).mono (hKi j (by omega) hj) (hK₀E.trans hEV)).symm
    · exact (A.disj' i j h1 hi (by omega) hj hij.ne).mono (hKi i h1 hi) (hKi j (by omega) hj)
  have hqhol : ∀ ζ ∈ W, AnalyticAt ℂ φ (Z * ζ) := fun ζ hζ => by
    have h1 : AnalyticAt ℂ q (Z * ζ / Z) := by
      rw [mul_div_cancel_left₀ _ hZ]
      exact hqh.analyticAt (hWo.mem_nhds hζ)
    have h2 : AnalyticAt ℂ (fun w => w / Z) (Z * ζ) := analyticAt_id.div analyticAt_const hZ
    have h3 : AnalyticAt ℂ (fun w => w + Z * q (w / Z)) (Z * ζ) := analyticAt_id.add
        (analyticAt_const.mul (h1.comp_of_eq h2 rfl))
    exact h3.congr (Eventually.of_forall fun w => (hφ w).symm)
  have hfan : ∀ w, AnalyticAt ℂ (f c) w := fun w => (f_iter_diff c 1).analyticAt w
  have hprim : PrimCyc F p Kc := by
    refine ⟨fun i _ => hKcomp i, fun i _ => hK₀conn.image _ (hFc.iterate i).continuousOn, hfull,
        fun i hi => ?_, fun i hi j hj hij => ?_, fun i _ => hstep i, hcyc, ?_, fun i h1 h2 => ?_,
      hKc0 ▸ h0K₀, fun i hi w hw => ?_⟩
    · have h3 : F^[p - i] '' Kc i = K₀ := by rw [hstepn, Nat.sub_add_cancel hi.le, hcyc, hKc0]
      exact Set.nontrivial_of_image F^[p - i] _ (h3 ▸ hK₀nt)
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hdisj i hi j hj h
      · exact (hdisj j hj i hi h).symm
    · rw [hKc0]
      ext w
      constructor
      · rintro ⟨_, ⟨ζ, h, rfl⟩, h1⟩
        change f c (φ (Z * ζ)) = f c (φ w) at h1
        unfold f at h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel h1) with h2 | h2
        · exact ⟨ζ, h, φ.injective h2⟩
        · refine ⟨-ζ, hs ζ h, ?_⟩
          have h3 : φ w = φ (Z * -ζ) := by rw [mul_neg, hφodd, h2, neg_neg]
          exact (φ.injective h3).symm
      · exact fun h => ⟨w, h, rfl⟩
    · intro x hx y hy h
      have hx' := hKi i h1 h2 hx; have hy' := hKi i h1 h2 hy
      rw [hFf i h1 h2 x hx', hFf i h1 h2 y hy'] at h
      refine A.injOn h1 h2 hx' hy' ?_
      obtain ⟨n, hn⟩ : ∃ n, p - i = n + 1 := ⟨p - i - 1, by omega⟩
      rw [hn, Function.iterate_succ_apply, Function.iterate_succ_apply, h]
    · refine (hfan _).comp (f := φ) ?_
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · rw [hKc0] at hw
        obtain ⟨ζ, h, rfl⟩ := hw
        exact hqhol ζ (hKW h)
      · have h2 := himg i h1 hi w (hKi i h1 hi hw)
        refine analyticAt_id.congr ?_
        filter_upwards [cC'.isClosed.isOpen_compl.mem_nhds h2] with v hv using (hoff v hv).symm
  have hZ8 : ‖Z‖ < 8 := by simpa using A.sub8 (A.sub' A.zp_mem)
  have hsmall : ∀ w, ‖F w‖ < 8 → ‖w‖ ≤ 9 / 2 := fun w h =>
    norm_le_of_norm_changed_lt hc4 hZ8 (φ := φ) hφ he hqn h
  have hK8 : ∀ i ≤ p, ∀ w ∈ Kc i, ‖w‖ < 8 := by
    intro i hi w hw
    rw [← mem_ball_zero_iff]
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · rw [hKc0] at hw; exact A.sub8 (hEV (hK₀E hw))
    · rcases hi.lt_or_eq with h2 | rfl
      · exact A.images8 i h1 h2 (hKi i h1 h2 hw)
      · rw [hcyc, hKc0] at hw; exact A.sub8 (hEV (hK₀E hw))
  obtain ⟨ha, h0a, -⟩ := id hcl
  obtain ⟨h, h', hM⟩ := lemma_7_5 hDC hCF hp A hcl hφ0 cC' hC'E hoff hprim (by rw [hKc0]; exact
      hK₀E) hD
  refine ⟨hc4, hφs, hφs', hφ0, ?_, ?_, hprim, fun i hi w hw => ?_, ?_, ⟨a, D, h, h', ha, h0a, hD,
      hM⟩, fun w hw => ?_⟩
  · have := hqhol 0 (hKW h0K); rwa [mul_zero] at this
  · refine (closure_minimal (fun w hw => ?_) (isClosed_closedBall (x := (0 : ℂ)) (ε :=
      9 / 2))).trans (closedBall_subset_ball (by norm_num))
    rw [mem_closedBall_zero_iff]; exact hsmall w (by simpa using hw)
  · rw [mem_ball_zero_iff]
    exact (hsmall w (hK8 (i + 1) hi _ (hstep i ▸ ⟨w, hw, rfl⟩))).trans_lt (by norm_num)
  · -- the dilatation
    intro m hm w _
    classical
    set κ₀ := (1 + e) ^ 2 / (1 - 2 * e) with hκ₀
    have h12 : 0 < 1 - 2 * e := by linarith
    have hκ1 : 1 ≤ κ₀ := by rw [hκ₀, le_div_iff₀ h12]; nlinarith
    have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
    have hφD : ∀ v, fderiv ℝ φ v = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (fun w => Z * q (w / Z))
        v := fun v => by
      have : (φ : ℂ → ℂ) = fun w => w + Z * q (w / Z) := funext hφ
      rw [this]
      exact ((hasFDerivAt_id v).add ((hQ1.differentiable (by simp)) v).hasFDerivAt).fderiv
    have h1 := dil_iter (c := c) (κ := κ₀) hφd (fun v => QR_near (by linarith)
        (by rw [hφD, add_sub_cancel_left]; exact hQ2 v)) (E := E) (fun v hv => ?_) w m
    · refine ⟨h1.1, h1.2.mono (by positivity) (pow_le_pow_right₀ hκ1 ?_)⟩
      refine card_visits hp (fun v hv i h2 h3 h4 => ?_) hm w
      rw [hFit v hv i h2 h3.le] at h4
      exact disjoint_left.1 (A.disj i h2 h3) ⟨_, hφE v hv, rfl⟩ (hEV h4)
    · have h2 : (φ : ℂ → ℂ) =ᶠ[𝓝 v] id := by
        filter_upwards [cC'.isClosed.isOpen_compl.mem_nhds fun h => hv (hC'E h)] with x hx using
            hoff x hx
      rw [h2.fderiv_eq, fderiv_id]
  · have h1 : w ∈ C' := by by_contra h; exact hw (hoff w h)
    obtain ⟨ζ, hζ, rfl⟩ := h1
    rw [hKc0]
    obtain ⟨k, hk, h2⟩ := H.isCompact_K.exists_infDist_eq_dist H.conn.nonempty ζ
    have h3 : diam K₀ = ‖Z‖ * diam K := by rw [← diam_smul₀]; rfl
    calc infDist (Z * ζ) K₀ ≤ dist (Z * ζ) (Z * k) := infDist_le_dist_of_mem ⟨k, hk, rfl⟩
      _ = ‖Z‖ * infDist ζ K := by rw [h2, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
      _ ≤ ‖Z‖ * (b / 2 * diam K) := mul_le_mul_of_nonneg_left (hCb ζ hζ) (norm_nonneg _)
      _ = _ := by rw [h3]; ring
/-- **Proposition 7.4.** `a j` are the centers of primitive copies of periods `p j`; `c j ∈ X_p`
with `|c j| < 4` have admissible pairs `E j ⋐ V j` whose classes lie in the component of the
constant class at `a j`; `z_p(c j) ≠ 0`, and
the normalized returns `G_j(ζ) = f_c^p(z_p ζ)/z_p` converge uniformly on a neighborhood `N` of
`K(g)` with `z_p N ⊂ E j` to `g`, which has a quadratic-like restriction with connected filled
Julia set `K = K(g)`, and `g(0) = 1`.
Then for all large `j` there are disks `V' ⋐ V` as in Proposition 6.1 for `K₀ = z_p K(g)`, with
the constants `m₀, b, D*` of that proposition (which are fixed before the sequence, so they depend
neither on the periods nor on the copies),
`V' ⋐ V` is an admissible pair, and the class of `V` is the class of `V j`, hence in the same
component.

Hypotheses: `h61` is Proposition 6.1 (NEW; `PlanarPairs.prop61` gives it from linear
amplification), `DiskChart` and `CollapseFact` are ACCEPTED plane topology. The primitive copy
enters only through `hbas`: ACCEPTED [Kah06, §4.1] that the closed immediate basins
of the center are disjoint full continua; that `a j` is a center (`z_p(a j) = 0`) is contained in
`ClassIn`. `c j ∈ X_p` is not assumed, since it follows from the admissible pair (`Adm.mem_Xp`).
The paper has `p ≥ 3`; `p ≥ 2` is enough. -/
theorem proposition_7_4 (hDC : DiskChart) (hCF : CollapseFact) {κs m₀ b Ds : ℝ} (hκs : 1 < κs)
    (hb : 0 < b) (h61 : Prop61 κs m₀ b Ds)
    {p : ℕ → ℕ} (hp : ∀ j, 2 ≤ p j) {a c : ℕ → ℂ} (hbas : ∀ j, ∃ D, Basin (a j) (p j) D)
        (hc4 : ∀ j, ‖c j‖ < 4) {E Vj : ℕ → Set ℂ} (hA : ∀ j, Adm (c j) (p j) (E j) (Vj j))
    (hcl : ∀ j, ClassIn (c j) (p j) (Vj j) (a j)) (hz : ∀ j, z (c j) (p j) ≠ 0) {g : ℂ → ℂ}
        {U' U K N : Set ℂ} (H : QuadLike g U' U K) (hg1 : g 0 = 1) (hN : IsOpen N) (hKN : K ⊆ N)
    (hconv : TendstoUniformlyOn (fun j ζ => (f (c j))^[p j] (z (c j) (p j) * ζ) / z (c j) (p j))
        g atTop N) (hNE : ∀ j, ∀ ζ ∈ N, z (c j) (p j) * ζ ∈ E j) :
    ∀ᶠ j in atTop, ∃ V V', Funnel.Recovered (c j) (p j) ((fun ζ => z (c j) (p j) * ζ) '' K)
        m₀ b Ds V V' ∧ Adm (c j) (p j) V' V ∧ SameClass (c j) (p j) V (Vj j) ∧ ClassIn (c j) (p j)
        V (a j) := by
  -- restrict to the component of `N`
  obtain ⟨k₀, hk₀⟩ := H.conn.nonempty
  set N₀ := connectedComponentIn N k₀ with hN₀
  have hN₀N : N₀ ⊆ N := connectedComponentIn_subset _ _
  have hKN₀ : K ⊆ N₀ := H.conn.isPreconnected.subset_connectedComponentIn hk₀ hKN
  set G : ℕ → ℂ → ℂ := fun j ζ => (f (c j))^[p j] (z (c j) (p j) * ζ) / z (c j) (p j) with hG
  have hGd : ∀ j, Differentiable ℂ (G j) := fun j => by
    have := (f_iter_diff (c j) (p j)).comp (by fun_prop : Differentiable ℂ fun ζ => z (c j) (p j)
        * ζ)
    exact this.div_const _
  obtain ⟨hs, h0K, -, hnf⟩ := normal_form (hN.connectedComponentIn)
      isPreconnected_connectedComponentIn (hconv.mono hN₀N) (fun j => (hGd j).differentiableOn)
    (fun j x hx y hy h => by
      have h1 : (f (c j))^[p j] (z (c j) (p j) * x) = (f (c j))^[p j] (z (c j) (p j) * y) := by
        simp only [hG] at h; exact (div_left_inj₀ (hz j)).1 h
      rcases (hA j).opp (by have := hp j; omega) (hNE j x (hN₀N hx)) (hNE j y (hN₀N hy))
          h1 with h2 | h2
      · exact Or.inl (mul_left_cancel₀ (hz j) h2)
      · exact Or.inr (mul_left_cancel₀ (hz j) (h2.trans (by ring))))
    (fun j w => by simp only [hG]; rw [mul_neg, f_iter_even _ _ (by have := hp j; omega)])
    H hKN₀ (fun j => by
      simp only [hG, mul_zero]
      exact div_self (hz j)) hg1
  have h1K : (1 : ℂ) ∈ K := hg1 ▸ H.maps h0K
  have hdiam : 0 < diam K := diam_pos ⟨0, h0K, 1, h1K, zero_ne_one⟩ H.isCompact_K.isBounded
  obtain ⟨C, cC, hCN, hCb, W, oW, hKW, hWC, -, -, hq⟩ := hnf (b / 2 * diam K) (by positivity)
  -- choice of the size of the perturbation
  obtain ⟨e, he0, he8, heκ⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 8 ∧ ((1 + e) ^ 2 / (1 - 2 * e)) ^ 8 ≤ κs :=
      by
    have hcont : ContinuousAt (fun e : ℝ => ((1 + e) ^ 2 / (1 - 2 * e)) ^ 8) 0 :=
      ((by fun_prop : ContinuousAt (fun e : ℝ => (1 + e) ^ 2) 0).div (by fun_prop)
          (by norm_num)).pow 8
    have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), ((1 + e) ^ 2 / (1 - 2 * e)) ^ 8 < κs := hcont.eventually
        (gt_mem_nhds (by simpa using hκs))
    have h2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ((1 + e) ^ 2 / (1 - 2 * e)) ^ 8 < κs := nhdsWithin_le_nhds h1
    have h3 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) (1 / 8) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨e, h4, h5⟩ := (h2.and h3).exists
    exact ⟨e, h5.1, h5.2.le, h4.le⟩
  filter_upwards [hq e he0] with j hj
  obtain ⟨q, q1, q2, q3, q4, q5, q6, q7⟩ := hj
  obtain ⟨D, hD⟩ := hbas j
  have hCE : ∀ ζ ∈ C, z (c j) (p j) * ζ ∈ E j := fun ζ h => hNE j ζ (hN₀N (hCN h))
  obtain ⟨φ, hφ⟩ := changed_map hDC hCF (hA j) (hcl j) (hp j) (hc4 j) (hz j) hD H hs h0K hg1 cC
      hCE oW hKW hWC hCb q1 q2 q3 he8 q4 q5 q6 q7
  have h12 : 0 < 1 - 2 * e := by linarith
  have hκ1 : 1 ≤ (1 + e) ^ 2 / (1 - 2 * e) := by rw [le_div_iff₀ h12]; nlinarith
  obtain ⟨V, V', hR⟩ := h61 _ _ _ _ _ _ hφ (hp j) (one_le_pow₀ hκ1) heκ (by linarith)
  simp only [Function.iterate_zero, image_id_eq, id] at hR
  have h0 : (0 : ℂ) ∈ (fun ζ => z (c j) (p j) * ζ) '' K := ⟨0, h0K, mul_zero _⟩
  have hzp : z (c j) (p j) ∈ (fun ζ => z (c j) (p j) * ζ) '' K := ⟨1, h1K, mul_one _⟩
  have hAd := adm_of_recovered (by have := hp j; omega) hb.le hR h0 hzp
  have hKV : (fun ζ => z (c j) (p j) * ζ) '' K ⊆ V := fun w hw => hAd.sub' (hR.nbhd (by
    change infDist w _ ≤ _
    rw [infDist_zero_of_mem hw]; exact mul_nonneg hb.le diam_nonneg))
  have hKf : IsPreconnected ((fun ζ => z (c j) (p j) * ζ) '' K)ᶜ := by
    rw [← image_compl_eq (f := fun ζ => z (c j) (p j) * ζ) (Homeomorph.mulLeft₀ _ (hz j)).bijective]
    exact H.full.image _ (by fun_prop)
  have hSC : SameClass (c j) (p j) V (Vj j) := by
    obtain ⟨q₀, k1, k2, k3⟩ := same_class hDC hCF hR.disk (isBounded_ball.subset hR.sub8)
        (fun i h1 h2 => hAd.z_notMem h1 h2) (hA j).disk (isBounded_ball.subset (hA j).sub8)
      (fun i h1 h2 => (hA j).z_notMem h1 h2) (H.isCompact_K.image (by fun_prop)) (H.conn.image _
          (by fun_prop)) hKf h0 hzp hKV
      (by rintro _ ⟨ζ, h, rfl⟩; exact (hA j).sub' (hNE j ζ (hKN h))) (hA j).mem_Xp
    exact ⟨q₀, k1, k2, fun q h1 h2 => Quotient.sound (k3 q h1 h2)⟩
  exact ⟨V, V', hR, hAd, hSC, hSC.classIn (hcl j)⟩

/-! ## 14. Separation by a moving graph (for Lemma 7.2 and Appendix A.4) -/

/-- `g` has a continuous logarithm on `𝒢`, compatible with the identifications `r`. -/
def HasLog {𝒢 : Type*} [TopologicalSpace 𝒢] (r : 𝒢 → 𝒢 → Prop) (g : 𝒢 → ℂ) : Prop :=
  ∃ ℓ : 𝒢 → ℂ, Continuous ℓ ∧ (∀ x y, r x y → ℓ x = ℓ y) ∧ ∀ x, exp (ℓ x) = g x

/-- Homotopy invariance of the existence of a logarithm. -/
lemma hasLog_const {P 𝒢 : Type*} [TopologicalSpace P] [PreconnectedSpace P] [TopologicalSpace 𝒢]
    [CompactSpace 𝒢] {r : 𝒢 → 𝒢 → Prop} {q : P × 𝒢 → ℂ} (hq : Continuous q)
    (h0 : ∀ x, q x ≠ 0) (hr : ∀ s x y, r x y → q (s, x) = q (s, y)) {s₀ s : P} (h : HasLog r fun x
        => q (s₀, x)) : HasLog r fun x => q (s, x) := by
  have near : ∀ s₁, ∀ᶠ s₂ in 𝓝 s₁, ∀ x, ‖q (s₂, x) / q (s₁, x) - 1‖ < 1 := fun s₁ => by
    have hc : Continuous fun y : P × 𝒢 => ‖q (y.1, y.2) / q (s₁, y.2) - 1‖ :=
      ((hq.div (hq.comp (by fun_prop : Continuous fun y : P × 𝒢 => (s₁, y.2))) fun y => h0 _).sub
          continuous_const).norm
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s₁) (K := (univ : Set 𝒢))
        (P := fun s₂ x => ‖q (s₂, x) / q (s₁, x) - 1‖ < 1) (fun x _ => by
      refine (hc.tendsto (s₁, x)).eventually (gt_mem_nhds ?_)
      simp only [div_self (h0 _), sub_self, norm_zero]; exact one_pos)
    filter_upwards [this] with s₂ h2 x using h2 x (mem_univ x)
  have step : ∀ s₁ s₂, (∀ x, ‖q (s₂, x) / q (s₁, x) - 1‖ < 1) → ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → ∀ u v,
      (σ = 1 → u = s₁ ∧ v = s₂) → (σ = -1 → u = s₂ ∧ v = s₁) →
      HasLog r (fun x => q (u, x)) → HasLog r fun x => q (v, x) := by
    rintro s₁ s₂ h1 σ hσ u v e1 e2 ⟨ℓ, l1, l2, l3⟩
    have hsl : ∀ x, q (s₂, x) / q (s₁, x) ∈ slitPlane := fun x => (root_near (h1 x)).1
    refine ⟨fun x => ℓ x + σ * log (q (s₂, x) / q (s₁, x)), l1.add (continuous_const.mul
        (Continuous.clog ?_ hsl)), fun x y hxy => ?_, fun x => ?_⟩
    · exact (hq.comp (by fun_prop)).div (hq.comp (by fun_prop)) fun y => h0 _
    · simp only [l2 x y hxy, hr _ x y hxy]
    · rw [exp_add, l3]
      have hne := div_ne_zero (h0 (s₂, x)) (h0 (s₁, x))
      rcases hσ with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := e1 rfl
        rw [one_mul, exp_log hne, mul_div_cancel₀ _ (h0 _)]
      · obtain ⟨rfl, rfl⟩ := e2 rfl
        rw [neg_one_mul, exp_neg, exp_log hne, inv_div, mul_div_cancel₀ _ (h0 _)]
  have hclopen : IsClopen {s | HasLog r fun x => q (s, x)} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro s₁ h1
      filter_upwards [near s₁] with s₂ h2 h3
      exact h1 (step s₁ s₂ h2 (-1) (Or.inr rfl) s₂ s₁ (fun h => by norm_num at h) (fun _ => ⟨rfl,
          rfl⟩) h3)
    · rw [isOpen_iff_mem_nhds]
      intro s₁ h1
      filter_upwards [near s₁] with s₂ h2
      exact step s₁ s₂ h2 1 (Or.inl rfl) s₁ s₂ (fun _ => ⟨rfl, rfl⟩) (fun h => by norm_num at h) h1
  have h1 : s ∈ {s | HasLog r fun x => q (s, x)} :=
    by rw [hclopen.eq_univ ⟨s₀, h⟩]; exact mem_univ s
  exact h1

lemma conn_ext {R : ℝ} (_ : 0 < R) : IsConnected (closedBall (0 : ℂ) R)ᶜ := Sides.compl_closedBall
    0 R

section Sep
variable {𝒢 : Type*} [TopologicalSpace 𝒢] [CompactSpace 𝒢] {φ : 𝒢 → ℂ}

lemma closure_comp {G : Set ℂ} (hG : IsClosed G) (u : ℂ) : closure (connectedComponentIn Gᶜ u)
    ⊆ connectedComponentIn Gᶜ u ∪ G := fun x hx => by
  by_contra h
  rw [mem_union, not_or] at h
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ (hG.isOpen_compl.connectedComponentIn (x := x))
      (mem_connectedComponentIn h.2)
  refine h.1 ?_
  rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]; exact mem_connectedComponentIn
      h.2

/-- If a path avoids the graph, the function `(w - u)/(w - v)` of its endpoints has a logarithm on
the graph. -/
lemma log_of_same (hφ : Continuous φ) {u v : ℂ} (h : v ∈ connectedComponentIn (range φ)ᶜ u) :
    HasLog (fun x y => φ x = φ y) fun x => (φ x - u) / (φ x - v) :=
  let ⟨l, l1, l2⟩ := TauCeti.hasContinuousLogOn_iff.1 (TauCeti.hasContinuousLogOn_sub_div_sub
      (isCompact_range hφ).isClosed h)
  ⟨l ∘ φ, l1.comp_continuous hφ mem_range_self, fun _ _ e => congrArg l e, fun x => l2 _
      (mem_range_self x)⟩

/-- **Eilenberg's criterion** (Tau Ceti), for a graph with identifications: a logarithm of `(w -
u)/(w - v)` joins `u` and `v` in the complement. -/
lemma same_of_log (hφ : Continuous φ) {u v : ℂ} (h : HasLog (fun x y => φ x = φ y)
    fun x => (φ x - u) / (φ x - v)) :
    v ∈ connectedComponentIn (range φ)ᶜ u := by
  obtain ⟨ℓ, l1, l2, l3⟩ := h
  have hGc := isCompact_range hφ
  have hG := hGc.isClosed
  -- descend to the image and extend to the plane
  have : CompactSpace (range φ) := isCompact_iff_compactSpace.1 hGc
  let F : C(𝒢, range φ) := ⟨rangeFactorization φ, hφ.subtype_mk _⟩
  have hquot : Topology.IsQuotientMap F := Topology.IsQuotientMap.of_surjective_continuous
      rangeFactorization_surjective F.continuous
  have hF : ∀ x y, F x = F y → (⟨ℓ, l1⟩ : C(𝒢, ℂ)) x = (⟨ℓ, l1⟩ : C(𝒢, ℂ)) y := fun x y hxy => l2
      x y (congrArg Subtype.val hxy)
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : C(range φ, ℂ), ∀ x, L₀ (F x) = ℓ x :=
    ⟨hquot.lift ⟨ℓ, l1⟩ hF, fun x => congrArg (fun k : C(𝒢, ℂ) => k x) (hquot.lift_comp ⟨ℓ, l1⟩ hF)⟩
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hG L₀
  have hLφ : ∀ x, L (φ x) = ℓ x := fun x => by
    rw [← hL₀ x, ← hL]; rfl
  exact TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn hG hGc.isBounded
      (TauCeti.hasContinuousLogOn_iff.2 ⟨L, L.continuous.continuousOn,
      by rintro _ ⟨x, rfl⟩; rw [hLφ, l3]⟩)

/-- **Separation by a moving graph is constant**: if a compact graph moves continuously, with
constant identifications, and the points `u`, `v` move continuously without meeting it, then they
are separated
by the graph at all parameters of a connected space or at none. This replaces "faces correspond if
their boundaries do" and the last connectedness argument of Appendix A.4. -/
theorem separated_const {P : Type*} [TopologicalSpace P] [PreconnectedSpace P] {Φ : P × 𝒢 → ℂ}
    (hΦ : Continuous Φ) (hrel : ∀ s s' x y, Φ (s, x) = Φ (s, y) → Φ (s', x) = Φ (s', y))
    {u v : P → ℂ} (hu : Continuous u) (hv : Continuous v) (hu' : ∀ s x, Φ (s, x) ≠ u s)
        (hv' : ∀ s x, Φ (s, x) ≠ v s) {s₀ : P}
    (h : v s₀ ∉ connectedComponentIn (range fun x => Φ (s₀, x))ᶜ (u s₀)) (s : P) : v s ∉
        connectedComponentIn (range fun x => Φ (s, x))ᶜ (u s) := fun hs => by
  have hφ : ∀ s, Continuous fun x => Φ (s, x) := fun s => hΦ.comp (by fun_prop)
  obtain ⟨ℓ, l1, l2, l3⟩ := log_of_same (hφ s) hs
  obtain ⟨ℓ', l1', l2', l3'⟩ := hasLog_const (r := fun x y => Φ (s, x) = Φ (s, y)) (q :=
      fun x => (Φ x - u x.1) / (Φ x - v x.1)) (s₀ := s) (s := s₀)
    ((hΦ.sub (hu.comp continuous_fst)).div (hΦ.sub (hv.comp continuous_fst)) fun x =>
        sub_ne_zero.2 (hv' _ _))
    (fun x => div_ne_zero (sub_ne_zero.2 (hu' _ _)) (sub_ne_zero.2 (hv' _ _))) (fun s' x y hxy =>
        by simp only [hrel s s' x y hxy]) ⟨ℓ, l1, l2, l3⟩
  exact h (same_of_log (hφ s₀) ⟨ℓ', l1', fun x y hxy => l2' x y (hrel s₀ s x y hxy), l3'⟩)

end Sep

/-- The complement of a complementary component of a connected closed set is connected. -/
lemma compl_comp_preconn {G : Set ℂ} (hG : IsClosed G) (hGc : IsConnected G) (u : ℂ)
    : IsPreconnected (connectedComponentIn Gᶜ u)ᶜ := by
  obtain ⟨g₀, hg₀⟩ := hGc.nonempty
  set W := connectedComponentIn Gᶜ u with hW
  have hGW : G ⊆ Wᶜ := fun w hw h => connectedComponentIn_subset _ _ h hw
  refine isPreconnected_of_forall g₀ fun x hx => ?_
  by_cases hxG : x ∈ G
  · exact ⟨G, hGW, hg₀, hxG, hGc.isPreconnected⟩
  set C := connectedComponentIn Gᶜ x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hxG
  have hCW : C ⊆ Wᶜ := fun w hw h => hx (by
    rw [hW, connectedComponentIn_eq h, ← connectedComponentIn_eq hw]; exact
        mem_connectedComponentIn hxG)
  have hmeet : (closure C ∩ G).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : closure C ⊆ C := fun w hw => (closure_comp hG x hw).resolve_right fun h2 => by
      have : w ∈ closure C ∩ G := ⟨hw, h2⟩
      rw [h] at this; exact this
    have h2 : C = univ := IsClopen.eq_univ ⟨isClosed_of_closure_subset h1,
        hG.isOpen_compl.connectedComponentIn⟩ ⟨x, hxC⟩
    exact connectedComponentIn_subset _ _ (h2 ▸ mem_univ g₀ : g₀ ∈ C) hg₀
  obtain ⟨w, hw1, hw2⟩ := hmeet
  exact ⟨closure C ∪ G, union_subset ((closure_comp hG x).trans (union_subset hCW hGW)) hGW,
      Or.inr hg₀, Or.inl (subset_closure hxC),
    isPreconnected_connectedComponentIn.closure.union w hw1 hw2 hGc.isPreconnected⟩

/-! ## 15. The ray graph over a copy: Lemma A.4 and Appendix A.4 -/

/-- A primitive small copy `N` of period `p` with center `a`, and the small filled Julia sets `K
c`, `c ∈ N`, of period `p` containing `0`. PROVED where used (`Prim.smallCopy`): `conn` (`N` is
homeomorphic to `M` [Lyu97, §2.5], which is connected [Mil00b, Appendix A]) and the
fields on `K c` other than `disj` (definition of a simple renormalization). NEW: `disj`, which is
Lemma 5.1 of the paper. -/
structure SmallCopy (N : Set ℂ) (a : ℂ) (p : ℕ) (K : ℂ → Set ℂ) : Prop where
  pos : 0 < p
  sub : N ⊆ M
  conn : IsConnected N
  center : a ∈ N
  center' : z a p = 0
  compact : ∀ c ∈ N, IsCompact (K c)
  connK : ∀ c ∈ N, IsConnected (K c)
  full : ∀ c ∈ N, IsPreconnected (K c)ᶜ
  zero_mem : ∀ c ∈ N, (0 : ℂ) ∈ K c
  cyc : ∀ c ∈ N, (f c)^[p] '' K c = K c
  disj : ∀ c ∈ N, ∀ i < p, ∀ j < p, i ≠ j → Disjoint ((f c)^[i] '' K c) ((f c)^[j] '' K c)

/-- The ray of angle `θ` lands at `w`. -/
def Lands (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (θ : ℝ) (w : ℂ) : Prop := Tendsto (R c θ) (𝓝[>] 0) (𝓝 w)

/-- The ray `r` with its landing point `v`, parametrized by the potential `t ≥ 0`. -/
noncomputable def withEnd (v : ℂ) (r : ℝ → ℂ) (t : ℝ) : ℂ := if t = 0 then v else r t

lemma withEnd_zero (v : ℂ) (r : ℝ → ℂ) : withEnd v r 0 = v := ite_eq_left rfl
lemma withEnd_ne (v : ℂ) (r : ℝ → ℂ) {t : ℝ} (h : t ≠ 0) : withEnd v r t = r t := ite_eq_right h

/-- **External rays**: `R c θ t` is the point of the external ray of `f_c` of angle `θ` (in turns)
at potential `t > 0`, for `c ∈ M`. ALL FIELDS ARE PROVED where used (`Btt.rays`).
* `inj`, `step`, `cont`, `esc`, `eqpot`: the Böttcher coordinate of `f_c` at `∞`, a conjugacy to
  `w ↦ w²` on the complement of `K(f_c)`, holomorphic in `(c, w)` [Mil90, Theorem 17.3; DH];
  `eqpot`: the equipotential of level `1` is a Jordan curve around `K(f_c) ∋ 0`;
* `land`: rays with rational angles land [Mil90, §18];
* `land_per`: the ray of an angle `θ` with `2^k θ ≡ θ` lands at a fixed point of `f_c^k` that is
  repelling or parabolic [McM94, Theorem 6.8], and parabolic points lie in the closure of the
  critical orbit [McM94, Corollary 3.7];
* `stab`: stability of landing at preperiodic points whose orbit misses `0` and ends on a
  repelling cycle [Sch00, Lemma 2.2]: the ray with its landing point depends continuously on the
  parameter (needed in `M` only). -/
structure Rays (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  inj : ∀ c ∈ M, ∀ θ θ' t t', 0 < t → 0 < t' → (R c θ t = R c θ' t' ↔ t = t' ∧ ∃ n : ℤ, θ' = θ + n)
  step : ∀ c ∈ M, ∀ θ t, 0 < t → f c (R c θ t) = R c (2 * θ) (2 * t)
  cont : ContinuousOn (fun x : ℂ × ℝ × ℝ => R x.1 x.2.1 x.2.2) (M ×ˢ univ ×ˢ Ioi 0)
  esc : ∀ c ∈ M, ∀ θ t, 0 < t → ¬ Bornology.IsBounded (range fun n => (f c)^[n] (R c θ t))
  eqpot : ∀ c ∈ M, Bornology.IsBounded (connectedComponentIn (range fun θ => R c θ 1)ᶜ 0)
  land : ∀ c ∈ M, ∀ (θ : ℝ) (l k : ℕ), 0 < k → (∃ n : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + n) → ∃ w,
      Lands R c θ w
  land_per : ∀ c ∈ M, ∀ (θ : ℝ) (k : ℕ), 0 < k → (∃ n : ℤ, 2 ^ k * θ = θ + n) →
    ∃ w, Lands R c θ w ∧ (f c)^[k] w = w ∧ (1 < ‖deriv (f c)^[k] w‖ ∨ w ∈ closure (range fun n =>
        z c n))
  stab : ∀ c₀ ∈ M, ∀ (θ : ℝ) (l k : ℕ) (w : ℂ), 0 < k → (∃ n : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + n)
      → Lands R c₀ θ w → (f c₀)^[l + k] w = (f c₀)^[l] w →
    1 < ‖deriv (f c₀)^[k] ((f c₀)^[l] w)‖ → (∀ i, (f c₀)^[i] w ≠ 0) →
    ∃ B ∈ 𝓝 c₀, ∃ v : ℂ → ℂ, v c₀ = w ∧ (∀ c ∈ B ∩ M, Lands R c θ (v c)) ∧ ContinuousOn (fun x : ℂ
        × ℝ => withEnd (v x.1) (R x.1 θ) x.2) ((B ∩ M) ×ˢ Ici 0)

lemma Lands.unique {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ} {θ : ℝ} {w w' : ℂ} (h : Lands R c θ w)
    (h' : Lands R c θ w') : w = w' := tendsto_nhds_unique h h'

section
variable {N : Set ℂ} {a : ℂ} {p : ℕ} {K : ℂ → Set ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/-- `A = ⋃ f_c^i(K_c)` is forward invariant. -/
lemma SmallCopy.inv (S : SmallCopy N a p K) {c : ℂ} (hc : c ∈ N) {w : ℂ} (h : ∃ i < p,
    w ∈ (f c)^[i] '' K c) (n : ℕ) : ∃ i < p, (f c)^[n] w ∈ (f c)^[i] '' K c := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨i, hi, x, hx, h1⟩ := ih
    rw [Function.iterate_succ_apply', ← h1, ← Function.iterate_succ_apply' (f c)]
    rcases Nat.lt_or_ge (i + 1) p with h2 | h2
    · exact ⟨i + 1, h2, x, hx, rfl⟩
    · obtain rfl : p = i + 1 := by omega
      exact ⟨0, S.pos, (f c)^[i + 1] x, (S.cyc c hc).subset ⟨x, hx, rfl⟩, rfl⟩

lemma SmallCopy.compactA (S : SmallCopy N a p K) {c : ℂ} (hc : c ∈ N) : IsCompact {w | ∃ i < p,
    w ∈ (f c)^[i] '' K c} := by
  have : {w | ∃ i < p, w ∈ (f c)^[i] '' K c} = ⋃ i ∈ Iio p, (f c)^[i] '' K c := by ext w; simp
  rw [this]
  exact (finite_Iio p).isCompact_biUnion fun i _ => (S.compact c hc).image (f_iter_diff c
      i).continuous

lemma SmallCopy.z_mem (S : SmallCopy N a p K) {c : ℂ} (hc : c ∈ N) (i : ℕ) : z c i ∈ (f c)^[i]
    '' K c := ⟨0, S.zero_mem c hc, rfl⟩

lemma SmallCopy.zp_mem (S : SmallCopy N a p K) {c : ℂ} (hc : c ∈ N) : z c p ∈ K c :=
    (S.cyc c hc).subset (S.z_mem hc p)

/-- "For `c ∈ N` the disjoint sets `f_c^i(K_c)` contain the respective `z_i`, and `z_p ∈ K_c`, so
`c ∈ X_p`." -/
lemma SmallCopy.sub_Xp (S : SmallCopy N a p K) : N ⊆ Xp p := fun c hc => by
  refine ⟨fun i j hi hj h => ?_, fun i h1 h2 h => ?_⟩
  · by_contra hij
    exact disjoint_left.1 (S.disj c hc i hi j hj hij) (S.z_mem hc i) (h ▸ S.z_mem hc j)
  · exact disjoint_left.1 (S.disj c hc 0 S.pos i h2 (by omega)) (show z c p ∈ (f c)^[0]
      '' K c from ⟨_, S.zp_mem hc, rfl⟩) (h ▸ S.z_mem hc i)

/-- **Lemma A.4.** For `c ∈ N` and `θ` with `2^k θ ≡ θ`, `0 < k < p`, the ray of angle `θ` lands
at a repelling periodic point outside `A = ⋃ f_c^i(K_c)`. -/
theorem lemma_A_4 (S : SmallCopy N a p K) (hR : Rays R) {c : ℂ} (hc : c ∈ N) {θ : ℝ} {k : ℕ}
    (hk : 0 < k) (hkp : k < p) (hθ : ∃ n : ℤ, 2 ^ k * θ = θ + n) :
    ∃ y, Lands R c θ y ∧ (f c)^[k] y = y ∧ 1 < ‖deriv (f c)^[k] y‖ ∧ ¬ ∃ i < p, y ∈ (f c)^[i]
        '' K c := by
  obtain ⟨y, h1, h2, h3⟩ := hR.land_per c (S.sub hc) θ k hk hθ
  have hy : ¬ ∃ i < p, y ∈ (f c)^[i] '' K c := by
    rintro ⟨i, hi, x, hx, hxy⟩
    have h4 : y ∈ (f c)^[i + k] '' K c := ⟨x, hx, by rw [add_comm, Function.iterate_add_apply,
        hxy, h2]⟩
    rcases Nat.lt_or_ge (i + k) p with h5 | h5
    · exact disjoint_left.1 (S.disj c hc i hi (i + k) h5 (by omega)) ⟨x, hx, hxy⟩ h4
    · have h6 : (f c)^[i + k] '' K c = (f c)^[i + k - p] '' K c := by
        conv_lhs => rw [show i + k = (i + k - p) + p by omega, Function.iterate_add, image_comp,
            S.cyc c hc]
      rw [h6] at h4
      exact disjoint_left.1 (S.disj c hc i hi (i + k - p) (by omega) (by omega)) ⟨x, hx, hxy⟩ h4
  refine ⟨y, h1, h2, h3.resolve_right fun h4 => hy ?_, hy⟩
  refine closure_minimal ?_ (S.compactA hc).isClosed h4
  rintro _ ⟨n, rfl⟩
  exact S.inv hc ⟨0, S.pos, 0, S.zero_mem c hc, rfl⟩ n

/-- The angles of `Θ_{m+1}`: `2^l θ` is fixed by the `k`-th iterate of doubling, `0 < k < p`. -/
def Ang (p : ℕ) (θ : ℝ) (l k : ℕ) : Prop := 0 < k ∧ k < p ∧ ∃ n : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + n

lemma Rays.steps (hR : Rays R) {c : ℂ} (hc : c ∈ M) (θ : ℝ) {t : ℝ} (ht : 0 < t) (l : ℕ)
    : (f c)^[l] (R c θ t) = R c (2 ^ l * θ) (2 ^ l * t) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, hR.step c hc _ _ (by positivity)]; congr 1
      <;> ring

lemma Lands.image (hR : Rays R) {c : ℂ} (hc : c ∈ M) {θ : ℝ} {w : ℂ} (h : Lands R c θ w) (l : ℕ)
    : Lands R c (2 ^ l * θ) ((f c)^[l] w) := by
  have h1 : Tendsto (fun t => (f c)^[l] (R c θ t)) (𝓝[>] 0) (𝓝 ((f c)^[l] w)) := ((f_iter_diff c
      l).continuous.tendsto w).comp h
  have h2 : Tendsto (fun t : ℝ => t / 2 ^ l) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => t / 2 ^ l := by fun_prop
      have h3 := this.tendsto 0
      rw [zero_div] at h3; exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (show (0 : ℝ) < t from ht) (pow_pos two_pos l)
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  simp only [Function.comp]
  rw [hR.steps hc θ (by positivity), mul_div_cancel₀ _ (by positivity)]

/-- "The landing points below are of this kind: their orbits end on the repelling cycles of Lemma
A.4, outside `A`, and so miss `0 ∈ A`, as `A` is forward invariant." -/
lemma landing (S : SmallCopy N a p K) (hR : Rays R) {c : ℂ} (hc : c ∈ N) {θ : ℝ} {l k : ℕ}
    (hθ : Ang p θ l k) :
    ∃ w, Lands R c θ w ∧ (∀ i, (f c)^[i] w ≠ 0) ∧ (¬ ∃ i < p, w ∈ (f c)^[i] '' K c) ∧
      ∀ L ≥ l, ∀ m > 0, (f c)^[L + k * m] w = (f c)^[L] w ∧ 1 < ‖deriv (f c)^[k * m] ((f c)^[L]
          w)‖ := by
  obtain ⟨hk, hkp, n, hn⟩ := hθ
  have hcM := S.sub hc
  obtain ⟨w, hw⟩ := hR.land c hcM θ l k hk ⟨n, hn⟩
  have main : ∀ L ≥ l, (f c)^[k] ((f c)^[L] w) = (f c)^[L] w ∧ 1 < ‖deriv (f c)^[k] ((f c)^[L]
      w)‖ ∧ ¬ ∃ i < p, (f c)^[L] w ∈ (f c)^[i] '' K c := by
    intro L hL
    obtain ⟨y, h1, h2, h3, h4⟩ := lemma_A_4 S hR hc (θ := 2 ^ L * θ) hk hkp ⟨2 ^ (L - l) * n, by
      have e : (2 : ℝ) ^ L = 2 ^ (L - l) * 2 ^ l := by rw [← pow_add]; congr 1; omega
      push_cast
      calc (2 : ℝ) ^ k * (2 ^ L * θ) = 2 ^ (L - l) * (2 ^ (l + k) * θ) := by rw [e, pow_add]; ring
        _ = _ := by rw [hn, e]; ring⟩
    have h5 := h1.unique (hw.image hR hcM L)
    rw [h5] at h2 h3 h4
    exact ⟨h2, h3, h4⟩
  refine ⟨w, hw, fun i h => ?_, fun h => (main l le_rfl).2.2 (S.inv hc h l), fun L hL m hm => ?_⟩
  · refine (main (l + i) (by omega)).2.2 ?_
    rw [Function.iterate_add_apply, h]
    exact S.inv hc ⟨0, S.pos, 0, S.zero_mem c hc, rfl⟩ l
  · obtain ⟨h1, h2, -⟩ := main L hL
    constructor
    · rw [add_comm, Function.iterate_add_apply, Function.iterate_mul]
      exact Function.iterate_fixed h1 m
    · have h3 := HasDerivAt.iterate _ ((f_iter_diff c k) ((f c)^[L] w)).hasDerivAt h1 m
      rw [Function.iterate_mul, h3.deriv, norm_pow]
      exact one_lt_pow₀ h2 hm.ne'

/-- Local uniqueness of the continuation of a preperiodic point with multiplier `≠ 1` and orbit
missing `0` (the implicit function theorem). -/
lemma contin_unique {c₀ w : ℂ} {L k : ℕ} (hd : 1 < ‖deriv (f c₀)^[k] ((f c₀)^[L] w)‖) (h0 : ∀ i,
    (f c₀)^[i] w ≠ 0) :
    ∃ δ > 0, ∀ c w₁ w₂, ‖c - c₀‖ < δ → ‖w₁ - w‖ < δ → ‖w₂ - w‖ < δ → (f c)^[L + k] w₁ = (f c)^[L]
        w₁ → (f c)^[L + k] w₂ = (f c)^[L] w₂ → w₁ = w₂ := by
  have hit : ∀ n, ContDiff ℂ 1 fun x : ℂ × ℂ => (f x.1)^[n] x.2 := fun n => by
    induction n with
    | zero => exact contDiff_snd
    | succ n ih => simp only [Function.iterate_succ_apply', f]; exact (ih.pow 2).add contDiff_fst
  set F : ℂ × ℂ → ℂ := fun x => (f x.1)^[L + k] x.2 - (f x.1)^[L] x.2 with hF
  have hFc : ContDiff ℂ 1 F := (hit _).sub (hit _)
  have hs : HasStrictFDerivAt F (fderiv ℂ F (c₀, w)) (c₀, w) :=
      hFc.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  set d := deriv (f c₀)^[L] w * (deriv (f c₀)^[k] ((f c₀)^[L] w) - 1) with hd'
  have hd0 : d ≠ 0 := mul_ne_zero (deriv_iter_ne c₀ L w fun i _ => h0 i) (sub_ne_zero.2 fun h =>
      by rw [h, norm_one] at hd; exact lt_irrefl _ hd)
  have hD : ∀ v : ℂ, fderiv ℂ F (c₀, w) (0, v) = d * v := fun v => by
    have h1 : HasDerivAt (fun v => F (c₀, v)) d w := by
      have a1 := ((f_iter_diff c₀ L) w).hasDerivAt
      have a2 := ((f_iter_diff c₀ k) ((f c₀)^[L] w)).hasDerivAt.comp w a1
      have a3 := a2.sub a1
      have e : (fun v => F (c₀, v)) = (f c₀)^[k] ∘ (f c₀)^[L] - (f c₀)^[L] := by
        ext v; simp only [hF, Pi.sub_apply, Function.comp]; rw [add_comm L k,
            Function.iterate_add_apply]
      rw [e, hd']; convert a3 using 1; ring
    have h2 : HasFDerivAt (fun v : ℂ => (c₀, v)) (ContinuousLinearMap.inr ℂ ℂ ℂ) w :=
        hasFDerivAt_prodMk_right c₀ w
    have h3 := (hs.hasFDerivAt.comp w h2).hasDerivAt.unique h1
    have h4 : fderiv ℂ F (c₀, w) (0, 1) = d := by simpa using h3
    have h5 : ((0 : ℂ), v) = v • ((0 : ℂ), (1 : ℂ)) := by simp
    rw [h5, map_smul, h4, smul_eq_mul, mul_comm]
  have hO := hs.isLittleO.def (c := ‖d‖ / 2) (by have := norm_pos_iff.2 hd0; positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hO
  refine ⟨δ, hδ, fun c w₁ w₂ h1 h2 h3 h4 h5 => ?_⟩
  have h6 := hδ' (y := ((c, w₁), (c, w₂))) (by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    simp only [dist_eq_norm]
    exact max_lt (max_lt h1 h2) (max_lt h1 h3))
  have e1 : F (c, w₁) = 0 := sub_eq_zero.2 h4
  have e2 : F (c, w₂) = 0 := sub_eq_zero.2 h5
  have e3 : ((c, w₁) : ℂ × ℂ) - (c, w₂) = (0, w₁ - w₂) := by simp
  simp only [e1, e2, e3, hD, sub_zero, zero_sub, norm_neg, norm_mul] at h6
  have e4 : ‖((0 : ℂ), w₁ - w₂)‖ = ‖w₁ - w₂‖ := by simp [Prod.norm_def]
  rw [e4] at h6
  have h7 := norm_pos_iff.2 hd0
  have h8 : ‖w₁ - w₂‖ ≤ 0 := by nlinarith [norm_nonneg (w₁ - w₂)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h8)

end

/-! ## 16. The motion of the graph, its faces, and Lemma 7.2 -/

/-- The graph of Appendix A.4, cut off by the equipotential of level `1`: `{G_c = 1}`, and the
rays with angles in `Θ` up to this level with their landing points. -/
def graph (R : ℂ → ℝ → ℝ → ℂ) (Θ : Finset ℝ) (c : ℂ) : Set ℂ :=
  {w | (∃ θ, w = R c θ 1) ∨ ∃ θ ∈ Θ, (∃ t, 0 < t ∧ t ≤ 1 ∧ w = R c θ t) ∨ Lands R c θ w}

section
variable {N : Set ℂ} {a : ℂ} {p : ℕ} {K : ℂ → Set ℂ} {R : ℂ → ℝ → ℝ → ℂ} {Θ : Finset ℝ}
/-- **The motion of the graph** over a connected subset `N` of `M`, if at each parameter of `N`
the rays of `Θ` land at repelling preperiodic points whose orbits do not meet `0`. -/
theorem graph_motion_of (hN : IsPreconnected N) (hNM : N ⊆ M) (hR : Rays R) {l k : ℝ → ℕ}
    (hlk : ∀ θ ∈ Θ, 0 < k θ ∧ ∃ n : ℤ, 2 ^ (l θ + k θ) * θ = 2 ^ l θ * θ + n)
    (hL : ∀ θ ∈ Θ, ∀ c : N, ∃ w, Lands R c θ w ∧ (∀ i, (f c)^[i] w ≠ 0) ∧
      ∀ L ≥ l θ, ∀ m > 0, (f c)^[L + k θ * m] w = (f c)^[L] w ∧ 1 < ‖deriv (f c)^[k θ * m]
          ((f c)^[L] w)‖) :
    ∃ (𝒢 : Type) (_ : TopologicalSpace 𝒢) (_ : CompactSpace 𝒢) (Φ : N × 𝒢 → ℂ),
        Continuous Φ ∧ (∀ s s' x y, Φ (s, x) = Φ (s, y) → Φ (s', x) = Φ (s', y))
        ∧ ∀ s : N, (range fun x => Φ (s, x)) = graph R Θ s := by
  have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 hN
  choose! Y hY1 hY2 hY4 using hL
  -- the stability of landing, in terms of `Y`
  have stab : ∀ θ ∈ Θ, ∀ c₀ : N, ∃ B ∈ 𝓝 (c₀ : ℂ), ContinuousOn (fun x : N × ℝ => withEnd
      (Y θ x.1) (R x.1 θ) x.2) {x | (x.1 : ℂ) ∈ B ∧ 0 ≤ x.2} := by
    intro θ h c₀
    obtain ⟨hk, hn⟩ := hlk θ h
    have h4 := hY4 θ h c₀ (l θ) le_rfl 1 one_pos
    rw [mul_one] at h4
    obtain ⟨B, hB, v, -, v2, v3⟩ := hR.stab c₀ (hNM c₀.property) θ (l θ) (k θ) (Y θ c₀)
        hk hn (hY1 θ h c₀) h4.1 h4.2 (hY2 θ h c₀)
    refine ⟨B, hB, ?_⟩
    have h5 : MapsTo (fun x : N × ℝ => ((x.1 : ℂ), x.2)) {x | (x.1 : ℂ) ∈ B ∧ 0 ≤ x.2}
        ((B ∩ M) ×ˢ Ici 0) := fun x hx => ⟨⟨hx.1, hNM x.1.property⟩, hx.2⟩
    have h7 : ContinuousOn (fun x : N × ℝ => ((x.1 : ℂ), x.2)) {x | (x.1 : ℂ) ∈ B ∧ 0 ≤ x.2} :=
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).continuousOn
    refine (v3.comp h7 h5).congr fun x hx => ?_
    simp only [Function.comp]
    rw [(hY1 θ h x.1).unique (v2 x.1 ⟨hx.1, hNM x.1.property⟩)]
  have Ycont : ∀ θ ∈ Θ, Continuous (Y θ) := fun θ h => continuous_iff_continuousAt.2 fun c₀ => by
    obtain ⟨B, hB, h1⟩ := stab θ h c₀
    have h2 : ContinuousOn (Y θ) {c : N | (c : ℂ) ∈ B} := by
      have := h1.comp (f := fun c : N => (c, (0 : ℝ))) (s := {c : N | (c : ℂ) ∈ B})
          (Continuous.continuousOn (by fun_prop)) fun c hc => ⟨hc, le_rfl⟩
      exact this.congr fun c _ => (withEnd_zero _ _).symm
    exact h2.continuousAt (continuous_subtypeVal.continuousAt.preimage_mem_nhds hB)
  -- rays landing together at one parameter do so at all parameters
  have together : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ c c' : N, Y θ c = Y θ' c → Y θ' c' = Y θ c' := by
    intro θ h θ' h' c c' hcc
    have hcl : IsClosed {c | Y θ c = Y θ' c} := isClosed_eq (Ycont θ h) (Ycont θ' h')
    have hop : IsOpen {c | Y θ c = Y θ' c} := by
      rw [isOpen_iff_mem_nhds]
      intro c₀ h0
      have h0 : Y θ c₀ = Y θ' c₀ := h0
      have k0 := (hlk θ h).1; have k0' := (hlk θ' h').1
      set L := max (l θ) (l θ')
      have e : k θ' * k θ = k θ * k θ' := mul_comm _ _
      obtain ⟨δ, hδ, hu⟩ := contin_unique (hY4 θ h c₀ L (le_max_left _ _) (k θ') k0').2 (hY2 θ h c₀)
      have n1 : ∀ᶠ c : N in 𝓝 c₀, ‖(c : ℂ) - c₀‖ < δ := by
        have : Continuous fun c : N => ‖(c : ℂ) - c₀‖ := by fun_prop
        exact (this.tendsto c₀).eventually (gt_mem_nhds (by simpa using hδ))
      have n2 : ∀ᶠ c : N in 𝓝 c₀, ‖Y θ c - Y θ c₀‖ < δ :=
        ((((Ycont θ h).sub continuous_const).norm).tendsto c₀).eventually (gt_mem_nhds (by
            simpa using hδ))
      have n3 : ∀ᶠ c : N in 𝓝 c₀, ‖Y θ' c - Y θ c₀‖ < δ :=
        ((((Ycont θ' h').sub continuous_const).norm).tendsto c₀).eventually (gt_mem_nhds
            (by simpa [h0] using hδ))
      filter_upwards [n1, n2, n3] with c m1 m2 m3
      exact hu c _ _ m1 m2 m3 (hY4 θ h c L (le_max_left _ _) (k θ') k0').1 (e ▸ (hY4 θ' h'
          c L (le_max_right _ _) (k θ) k0).1)
    have hu := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨c, hcc⟩
    have : c' ∈ {c | Y θ c = Y θ' c} := by rw [hu]; exact mem_univ _
    exact this.symm
  -- landing points are not on rays
  have ne_ray : ∀ θ ∈ Θ, ∀ c : N, ∀ θ' t, 0 < t → Y θ c ≠ R c θ' t := by
    intro θ h c θ' t ht h1
    refine hR.esc c (hNM c.property) θ' t ht ?_
    rw [← h1]
    set w := Y θ c
    have h4 := (hY4 θ h c (l θ) le_rfl 1 one_pos).1
    rw [mul_one] at h4
    have h5 : ∀ n, (f c)^[n] w ∈ (fun i => (f c)^[i] w) '' Iio (l θ + k θ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases Nat.lt_or_ge n (l θ + k θ) with h6 | h6
        · exact ⟨n, h6, rfl⟩
        · have h7 := ih (n - k θ) (by have := (hlk θ h).1; omega)
          have h8 : (f c)^[n] w = (f c)^[n - k θ] w := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + (l θ + k θ) := ⟨n - (l θ + k θ), by omega⟩
            rw [Function.iterate_add_apply, h4, ← Function.iterate_add_apply]; congr 1; omega
          rw [h8]; exact h7
    exact ((finite_Iio (l θ + k θ)).image fun i => (f c)^[i] w).isBounded.subset (by
        rintro _ ⟨n, rfl⟩; exact h5 n)
  -- the motion
  let _ : TopologicalSpace (Option Θ) := ⊥
  have : DiscreteTopology (Option Θ) := ⟨rfl⟩
  have : CompactSpace (Option Θ) := Finite.compactSpace
  set Φ : N × (Option Θ × unitInterval) → ℂ := fun x => match x.2.1 with
    | none => R x.1 (x.2.2 : ℝ) 1
    | some θ => withEnd (Y θ x.1) (R x.1 θ) (x.2.2 : ℝ) with hΦ
  have hΦ0 : ∀ (s : N) (θ : Θ) (t : unitInterval), (t : ℝ) = 0 → Φ (s, (some θ, t)) =
      Y θ s := fun s θ t h => by simp only [hΦ, h, withEnd_zero]
  have hΦ1 : ∀ (s : N) (θ : Θ) (t : unitInterval), (t : ℝ) ≠ 0 → Φ (s, (some θ, t)) =
      R s θ t := fun s θ t h => by simp only [hΦ, withEnd_ne _ _ h]
  have hΦn : ∀ (s : N) (t : unitInterval), Φ (s, (none, t)) = R s (t : ℝ) 1 := fun s t => rfl
  have hpos : ∀ t : unitInterval, (t : ℝ) ≠ 0 → 0 < (t : ℝ) := fun t h => lt_of_le_of_ne
      t.property.1 (Ne.symm h)
  refine ⟨Option Θ × unitInterval, inferInstance, inferInstance, Φ, ?_, ?_, fun s => ?_⟩
  · -- continuity
    have hj : ∀ j : Option Θ, Continuous fun x : N × unitInterval => Φ (x.1, (j, x.2)) := by
      rintro (_ | θ)
      · have h1 : Continuous fun x : N × unitInterval => ((x.1 : ℂ), ((x.2 : ℝ), (1 : ℝ)))
          := by fun_prop
        exact hR.cont.comp_continuous h1 fun x => ⟨hNM x.1.property, mem_univ _, show (0 : ℝ)
            < 1 from one_pos⟩
      · rw [continuous_iff_continuousAt]
        rintro ⟨c₀, t₀⟩
        obtain ⟨B, hB, h1⟩ := stab θ θ.property c₀
        have h2 := h1.comp (f := fun x : N × unitInterval => (x.1, (x.2 : ℝ))) (s :=
            {x | (x.1 : ℂ) ∈ B}) (Continuous.continuousOn (by fun_prop)) fun x hx =>
                ⟨hx, x.2.property.1⟩
        exact h2.continuousAt ((continuous_subtypeVal.comp
            continuous_fst).continuousAt.preimage_mem_nhds hB)
    have h1 : Continuous fun x : Option Θ × (N × unitInterval) => Φ (x.2.1, (x.1, x.2.2))
        := continuous_prod_of_discrete_left.2 hj
    exact h1.comp (by fun_prop : Continuous fun x : N × (Option Θ × unitInterval)
        => (x.2.1, (x.1, x.2.2)))
  · rintro s s' ⟨j, t⟩ ⟨j', t'⟩ h
    have hs := hNM s.property; have hs' := hNM s'.property
    rcases j with _ | θ <;> rcases j' with _ | θ'
    · rw [hΦn, hΦn, hR.inj s hs _ _ _ _ one_pos one_pos] at h
      rwa [hΦn, hΦn, hR.inj s' hs' _ _ _ _ one_pos one_pos]
    · by_cases h1 : (t' : ℝ) = 0
      · rw [hΦn, hΦ0 _ _ _ h1] at h
        exact absurd h.symm (ne_ray θ' θ'.property s _ _ one_pos)
      · rw [hΦn, hΦ1 _ _ _ h1, hR.inj s hs _ _ _ _ one_pos (hpos _ h1)] at h
        rwa [hΦn, hΦ1 _ _ _ h1, hR.inj s' hs' _ _ _ _ one_pos (hpos _ h1)]
    · by_cases h1 : (t : ℝ) = 0
      · rw [hΦn, hΦ0 _ _ _ h1] at h
        exact absurd h (ne_ray θ θ.property s _ _ one_pos)
      · rw [hΦn, hΦ1 _ _ _ h1, hR.inj s hs _ _ _ _ (hpos _ h1) one_pos] at h
        rwa [hΦn, hΦ1 _ _ _ h1, hR.inj s' hs' _ _ _ _ (hpos _ h1) one_pos]
    · by_cases h1 : (t : ℝ) = 0 <;> by_cases h2 : (t' : ℝ) = 0
      · rw [hΦ0 _ _ _ h1, hΦ0 _ _ _ h2] at h ⊢
        exact (together θ θ.property θ' θ'.property s s' h).symm
      · rw [hΦ0 _ _ _ h1, hΦ1 _ _ _ h2] at h
        exact absurd h (ne_ray θ θ.property s _ _ (hpos _ h2))
      · rw [hΦ1 _ _ _ h1, hΦ0 _ _ _ h2] at h
        exact absurd h.symm (ne_ray θ' θ'.property s _ _ (hpos _ h1))
      · rw [hΦ1 _ _ _ h1, hΦ1 _ _ _ h2, hR.inj s hs _ _ _ _ (hpos _ h1) (hpos _ h2)] at h
        rwa [hΦ1 _ _ _ h1, hΦ1 _ _ _ h2, hR.inj s' hs' _ _ _ _ (hpos _ h1) (hpos _ h2)]
  · ext w
    constructor
    · rintro ⟨⟨_ | θ, t⟩, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · refine Or.inr ⟨θ, θ.property, ?_⟩
        by_cases h1 : (t : ℝ) = 0
        · right; change Lands R s θ (Φ (s, (some θ, t))); rw [hΦ0 _ _ _ h1]; exact hY1 θ θ.property
              s
        · left; exact ⟨t, hpos t h1, t.property.2, hΦ1 _ _ _ h1⟩
    · rintro (⟨θ, rfl⟩ | ⟨θ, h, ⟨t, h1, h2, rfl⟩ | h1⟩)
      · refine ⟨(none, ⟨Int.fract θ, Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩), ?_⟩
        exact (hR.inj s (hNM s.property) _ _ _ _ one_pos one_pos).2 ⟨rfl, ⌊θ⌋,
            (Int.fract_add_floor θ).symm⟩
      · refine ⟨(some ⟨θ, h⟩, ⟨t, h1.le, h2⟩), ?_⟩
        exact hΦ1 _ _ _ h1.ne'
      · refine ⟨(some ⟨θ, h⟩, 0), ?_⟩
        exact (hΦ0 s ⟨θ, h⟩ 0 rfl).trans ((hY1 θ h s).unique h1)

/-- **The motion of the graph over the copy** (Appendix A.4: "the partition of `Θ` by common
landing points is locally constant on `N`; `N` is connected, so the partition is constant", and
"matching points of rays and of `∂Δ_c` by angle and potential"). The graph
is parametrized by the compact space `𝒢 = (Option Θ) × [0,1]`: `(none, s)` is the point of angle
`s` on the equipotential, `(θ, t)` the point of potential `t` on the ray of angle `θ`. The
identifications do not depend on `c`, and the parametrization is continuous in `(c, x)`. -/
theorem graph_motion (S : SmallCopy N a p K) (hR : Rays R) (hΘ : ∀ θ ∈ Θ, ∃ l k, Ang p θ l k) :
    ∃ (𝒢 : Type) (_ : TopologicalSpace 𝒢) (_ : CompactSpace 𝒢) (Φ : N × 𝒢 → ℂ), Continuous Φ ∧ (∀
        s s' x y, Φ (s, x) = Φ (s, y) → Φ (s', x) = Φ (s', y)) ∧ ∀ s : N, (range fun x => Φ (s,
        x)) = graph R Θ s := by
  choose! l k hlk using hΘ
  exact graph_motion_of S.conn.isPreconnected S.sub hR (fun θ h => ⟨(hlk θ h).1, (hlk θ h).2.2⟩)
      fun θ h c =>
    let ⟨w, h1, h2, _, h3⟩ := landing S hR c.property (hlk θ h); ⟨w, h1, h2, h3⟩

/-- The graph misses the small filled Julia sets. -/
lemma graph_miss (S : SmallCopy N a p K) (hR : Rays R) (hΘ : ∀ θ ∈ Θ, ∃ l k, Ang p θ l k) {c : ℂ}
    (hc : c ∈ N) {i : ℕ} (hi : i < p) :
    (f c)^[i] '' K c ⊆ (graph R Θ c)ᶜ := by
  intro w hw hg
  have hray : ∀ θ t, 0 < t → w ≠ R c θ t := fun θ t ht h => hR.esc c (S.sub hc) θ t ht (by
    rw [← h]
    refine (S.compactA hc).isBounded.subset ?_
    rintro _ ⟨n, rfl⟩; exact S.inv hc ⟨i, hi, hw⟩ n)
  rcases hg with ⟨θ, h⟩ | ⟨θ, h, ⟨t, h1, -, h2⟩ | h1⟩
  · exact hray θ 1 one_pos h
  · exact hray θ t h1 h2
  · obtain ⟨l, k, hlk⟩ := hΘ θ h
    obtain ⟨w', h2, -, h3, -⟩ := landing S hR hc hlk
    exact h3 ⟨i, hi, h1.unique h2 ▸ hw⟩

lemma graph_conn (S : SmallCopy N a p K) (hR : Rays R) (hΘ : ∀ θ ∈ Θ, ∃ l k, Ang p θ l k) {c : ℂ}
    (hc : c ∈ N) : IsCompact (graph R Θ c) ∧ IsConnected (graph R Θ c) := by
  obtain ⟨𝒢, _, _, Φ, h1, -, h3⟩ := graph_motion S hR hΘ
  have h3 := h3 ⟨c, hc⟩
  have hφ : Continuous fun x => Φ (⟨c, hc⟩, x) := h1.comp (by fun_prop)
  refine ⟨h3 ▸ isCompact_range hφ, ⟨R c 0 1, Or.inl ⟨0, rfl⟩⟩, ?_⟩
  -- the equipotential is connected
  have hE : IsPreconnected (range fun θ => R c θ 1) := isPreconnected_range
      (hR.cont.comp_continuous (f := fun θ : ℝ => (c, θ, (1 : ℝ))) (by fun_prop) fun θ => ⟨S.sub
      hc, mem_univ _, show (0 : ℝ) < 1 from one_pos⟩)
  have hEg : (range fun θ => R c θ 1) ⊆ graph R Θ c := by rintro _ ⟨θ, rfl⟩; exact Or.inl ⟨θ, rfl⟩
  refine isPreconnected_of_forall (R c 0 1) fun w hw => ?_
  rcases hw with ⟨θ, rfl⟩ | ⟨θ, h, hw⟩
  · exact ⟨_, hEg, ⟨0, rfl⟩, ⟨θ, rfl⟩, hE⟩
  -- a ray up to the equipotential, with its landing point
  set T : Set ℂ := (fun t => R c θ t) '' Ioc 0 1 with hT
  have hTc : IsPreconnected T := isPreconnected_Ioc.image _ (hR.cont.comp (f := fun t : ℝ => (c,
      θ, t)) (by fun_prop) fun t ht => ⟨S.sub hc, mem_univ _, ht.1⟩)
  have hTw : T ⊆ insert w T := subset_insert _ _
  have hwT : insert w T ⊆ closure T := by
    refine insert_subset ?_ subset_closure
    rcases hw with ⟨t, k1, k2, rfl⟩ | h2
    · exact subset_closure ⟨t, ⟨k1, k2⟩, rfl⟩
    · refine mem_closure_of_tendsto h2 ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using ⟨t, ht, rfl⟩
  have h4 := hTc.subset_closure hTw hwT
  have h5 : R c θ 1 ∈ insert w T := Or.inr ⟨1, by simp, rfl⟩
  refine ⟨(range fun θ => R c θ 1) ∪ insert w T, union_subset hEg (insert_subset (Or.inr ⟨θ, h,
      hw⟩) ?_), Or.inl ⟨0, rfl⟩, Or.inr (mem_insert _ _), hE.union _ ⟨θ, rfl⟩ h5 h4⟩
  rintro _ ⟨t, ht, rfl⟩
  exact Or.inr ⟨θ, h, Or.inl ⟨t, ht.1, ht.2, rfl⟩⟩

/-- **Appendix A.4, as used in Lemma 7.2**: for every `c ∈ N` the `p` small filled Julia sets lie
in distinct faces of the ray graph cut off by the equipotential, and the face of `K_c` is a
bounded disk. `hA3` is Lemma A.3 with the choice of `Θ` after it (NEW, Appendix A.3): the
graph at the center separates the points of the critical cycle. -/
theorem faces (S : SmallCopy N a p K) (hR : Rays R) (hΘ : ∀ θ ∈ Θ, ∃ l k, Ang p θ l k)
    (hA3 : ∀ i < p, ∀ j < p, i ≠ j → z a j ∉ connectedComponentIn (graph R Θ a)ᶜ (z a i))
    {c : ℂ} (hc : c ∈ N) :
    (∀ i < p, (f c)^[i] '' K c ⊆ connectedComponentIn (graph R Θ c)ᶜ (z c i)) ∧
    (∀ i < p, ∀ j < p, i ≠ j → Disjoint (connectedComponentIn (graph R Θ c)ᶜ (z c i))
        (connectedComponentIn (graph R Θ c)ᶜ (z c j))) ∧
    Funnel.IsDisk (connectedComponentIn (graph R Θ c)ᶜ 0) ∧ Bornology.IsBounded
        (connectedComponentIn (graph R Θ c)ᶜ 0) := by
  have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 S.conn.isPreconnected
  obtain ⟨𝒢, _, _, Φ, h1, h2, h3⟩ := graph_motion S hR hΘ
  obtain ⟨g1, g2⟩ := graph_conn S hR hΘ hc
  have hzm : ∀ c ∈ N, ∀ i < p, z c i ∈ (graph R Θ c)ᶜ := fun c hc i hi => graph_miss S hR
      hΘ hc hi (S.z_mem hc i)
  have hzc : ∀ i, Continuous fun s : N => z (s : ℂ) i := fun i => (continuous_z i).comp
      continuous_subtypeVal
  have hzΦ : ∀ i < p, ∀ (s : N) x, Φ (s, x) ≠ z s i := fun i hi s x h => hzm s s.property i hi
      (by rw [← h3 s]; exact ⟨x, h⟩)
  have h0g : (0 : ℂ) ∈ (graph R Θ c)ᶜ := hzm c hc 0 S.pos
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_,
      ⟨g1.isClosed.isOpen_compl.connectedComponentIn, ⟨⟨0, mem_connectedComponentIn h0g⟩,
      isPreconnected_connectedComponentIn⟩, compl_comp_preconn g1.isClosed g2 0⟩, ?_⟩
  · exact (((S.connK c hc).image _ (f_iter_diff c
      i).continuous.continuousOn).isPreconnected).subset_connectedComponentIn (S.z_mem hc
      i) (graph_miss S hR hΘ hc hi)
  · have h4 := separated_const h1 h2 (hzc i) (hzc j) (hzΦ i hi) (hzΦ j hj) (s₀ := ⟨a,
      S.center⟩) (by rw [h3]; exact hA3 i hi j hj hij) ⟨c, hc⟩
    rw [h3] at h4
    refine disjoint_left.2 fun w hw hw' => h4 ?_
    rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']
    exact mem_connectedComponentIn (hzm c hc j hj)
  · refine (hR.eqpot c (S.sub hc)).subset (connectedComponentIn_mono 0 (compl_subset_compl.2 ?_))
    rintro _ ⟨θ, rfl⟩; exact Or.inl ⟨θ, rfl⟩
/-- **Lemma 7.2.** `N ⊂ X_p`, and there is a continuous map `c ↦ ℓ(c) ∈ 𝒞_p` over `N`, with values
in the component of the constant class at `a`, where `ℓ(c)` is the class of every path from `0` to
`z_p` in every bounded disk about `K_c` that misses `z_1, …, z_{p-1}`
(the paper: "in a sufficiently small disk"), and such paths exist.

Hypotheses: `SmallCopy` (ACCEPTED, with Lemma 5.1, NEW), `Rays`, `DiskChart`, `CollapseFact`
(ACCEPTED), and `hA3` (Lemma A.3 with the choice of `Θ` after it, NEW). -/
theorem lemma_7_2 (hDC : DiskChart) (hCF : CollapseFact) (S : SmallCopy N a p K) (hR : Rays R)
    (hΘ : ∀ θ ∈ Θ, ∃ l k, Ang p θ l k)
    (hA3 : ∀ i < p, ∀ j < p, i ≠ j → z a j ∉ connectedComponentIn (graph R Θ a)ᶜ (z a i)) :
    N ⊆ Xp p ∧ ∃ ℓ : N → Cp p, Continuous ℓ ∧ (∀ s : N, ∃ q : PathSpace p, q.val.1 = s ∧ ℓ s =
        ⟦q⟧) ∧
      (∀ s, ℓ s ∈ connectedComponent (constClass (S.sub_Xp S.center) S.center')) ∧ ℓ ⟨a, S.center⟩
          = constClass (S.sub_Xp S.center) S.center' ∧
      ∀ s : N, ∀ V, Funnel.IsDisk V → Bornology.IsBounded V → K s ⊆ V → (∀ i, 1 ≤ i → i < p → z s
          i ∉ V) →
        (∃ q : PathSpace p, q.val.1 = s ∧ ∀ t, q.val.2 t ∈ V) ∧ ∀ q : PathSpace p, q.val.1 = s →
            (∀ t,
            q.val.2 t ∈ V) → ℓ s = ⟦q⟧ := by
  refine ⟨S.sub_Xp, ?_⟩
  have ha := S.sub_Xp S.center
  have : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.1 S.conn.isPreconnected
  set W : ℂ → Set ℂ := fun c => connectedComponentIn (graph R Θ c)ᶜ 0 with hW
  have F := fun (s : N) => faces S hR hΘ hA3 s.property
  have hKW : ∀ s : N, K s ⊆ W s := fun s => by simpa using (F s).1 0 S.pos
  have hWm : ∀ s : N, ∀ i, 1 ≤ i → i < p → z (s : ℂ) i ∉ W s := fun s i h1 h2 h =>
    disjoint_left.1 ((F s).2.1 0 S.pos i h2 (by omega)) h ((F s).1 i h2 (S.z_mem s.property i))
  have hWd : ∀ s : N, Funnel.IsDisk (W s) := fun s => (F s).2.2.1
  have hWb : ∀ s : N, Bornology.IsBounded (W s) := fun s => (F s).2.2.2
  -- all disks give the same class as the face
  have hsame : ∀ s : N, ∀ V, Funnel.IsDisk V → Bornology.IsBounded V → K s ⊆ V → (∀ i,
      1 ≤ i → i < p → z (s : ℂ) i ∉ V) →
      ∃ q₀ : PathSpace p, q₀.val.1 = s ∧ (∀ t, q₀.val.2 t ∈ W s ∩ V) ∧ ∀ q : PathSpace p, q.val.1 =
          s → ((∀ t, q.val.2 t ∈ W s) ∨ ∀ t, q.val.2 t ∈ V) → q ≈ q₀ := fun s V h1 h2 h3 h4 =>
    same_class hDC hCF (hWd s) (hWb s) (hWm s) h1 h2 h4 (S.compact s s.property)
        (S.connK s s.property)
        (S.full s s.property) (S.zero_mem s s.property) (S.zp_mem s.property) (hKW s) h3
            (S.sub_Xp s.property)
  have hex : ∀ s : N, ∃ q₀ : PathSpace p, q₀.val.1 = s ∧ ∀ t, q₀.val.2 t ∈ W s := fun s => by
    obtain ⟨q₀, h1, h2, -⟩ := hsame s (W s) (hWd s) (hWb s) (hKW s) (hWm s)
    exact ⟨q₀, h1, fun t => (h2 t).1⟩
  choose Q hQ1 hQ2 using hex
  have huniq : ∀ s : N, ∀ q : PathSpace p, q.val.1 = s → (∀ t, q.val.2 t ∈ W s) → (⟦Q s⟧ : Cp p) =
      ⟦q⟧ := fun s q h1 h2 => by
    obtain ⟨q₀, -, -, h3⟩ := hsame s (W s) (hWd s) (hWb s) (hKW s) (hWm s)
    exact (Quotient.sound (h3 (Q s) (hQ1 s) (Or.inl (hQ2 s)))).trans (Quotient.sound (h3 q h1
        (Or.inl h2))).symm
  have hzc : Continuous fun s : N => z (s : ℂ) p := (continuous_z p).comp continuous_subtypeVal
  have hcont : Continuous fun s : N => (⟦Q s⟧ : Cp p) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    obtain ⟨𝒢, _, _, Φ, h1, -, h3⟩ := graph_motion S hR hΘ
    -- the path with a short segment appended
    set γ₀ : C(unitInterval, ℂ) := (Q s₀).val.2 with hγ₀
    let G : N → C(unitInterval, ℂ) := fun s => ⟨fun t => γ₀ t + ((t : ℝ) : ℂ) * (z (s : ℂ)
        p - z (s₀ : ℂ) p), by fun_prop⟩
    have hGc : Continuous G := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun x : N × unitInterval => γ₀ x.2 + ((x.2 : ℝ) : ℂ) * (z (x.1 : ℂ)
          p - z (s₀ : ℂ) p)
      exact (γ₀.continuous.comp continuous_snd).add ((by fun_prop : Continuous fun x : N ×
          unitInterval => ((x.2 : ℝ) : ℂ)).mul ((hzc.comp continuous_fst).sub continuous_const))
    have hG0 : ∀ s, G s 0 = 0 := fun s => by
      have : γ₀ 0 = 0 := (Q s₀).property.2.1
      simp [G, this]
    have hG1 : ∀ s, G s 1 = z (s : ℂ) p := fun s => by
      have : γ₀ 1 = z (s₀ : ℂ) p := by rw [← hQ1 s₀]; exact (Q s₀).property.2.2.1
      simp [G, this]
    have hGs : ∀ t, G s₀ t = γ₀ t := fun t => by simp [G]
    -- near `s₀` it stays in the face
    have hnear : ∀ᶠ s : N in 𝓝 s₀, ∀ t, G s t ∈ W s := by
      have hd : Continuous fun y : N × (unitInterval × 𝒢) => G y.1 y.2.1 - Φ (y.1, y.2.2) := by
        have e1 : Continuous fun y : N × (unitInterval × 𝒢) => G y.1 y.2.1 := by
          change Continuous fun y : N × (unitInterval × 𝒢) => γ₀ y.2.1 + ((y.2.1 : ℝ) : ℂ)
              * (z (y.1 : ℂ) p - z (s₀ : ℂ) p)
          exact (γ₀.continuous.comp (by fun_prop)).add ((by fun_prop : Continuous fun y : N ×
              (unitInterval × 𝒢) => ((y.2.1 : ℝ) : ℂ)).mul ((hzc.comp continuous_fst).sub
              continuous_const))
        exact e1.sub (h1.comp (by fun_prop))
      have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (s₀ : N)) (K :=
          (univ : Set (unitInterval × 𝒢)))
        (P := fun (s : N) y => G s y.1 - Φ (s, y.2) ≠ 0) (fun y _ => by
          refine (hd.tendsto (s₀, y)).eventually_ne ?_
          intro h4
          have h5 : G s₀ y.1 ∈ graph R Θ s₀ := by rw [← h3 s₀]; exact ⟨y.2, (sub_eq_zero.1 h4).symm⟩
          rw [hGs] at h5
          exact connectedComponentIn_subset _ _ (hQ2 s₀ y.1) h5)
      filter_upwards [this] with s hs t
      have h4 : range (G s) ⊆ (graph R Θ s)ᶜ := by
        rintro _ ⟨t, rfl⟩ h5
        rw [← h3 s] at h5
        obtain ⟨x, hx⟩ := h5
        exact hs (t, x) (mem_univ _) (sub_eq_zero.2 hx.symm)
      exact (isPreconnected_range (G s).continuous).subset_connectedComponentIn ⟨0, hG0 s⟩ h4 ⟨t,
          rfl⟩
    obtain ⟨O, hO, oO, h0O⟩ := _root_.eventually_nhds_iff.1 hnear
    let q : O → PathSpace p := fun s => ⟨((s : N), G s), S.sub_Xp (s : N).property, hG0 s, hG1 s,
        fun t i h4 h5 h6 => hWm s i h4 h5 (h6 ▸ hO s s.property t)⟩
    have hqc : Continuous q := Continuous.subtype_mk ((continuous_subtypeVal.comp
        continuous_subtypeVal).prodMk (hGc.comp continuous_subtypeVal)) _
    have h4 : ContinuousOn (fun s : N => (⟦Q s⟧ : Cp p)) O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h5 : O.domRestrict (fun s : N => (⟦Q s⟧ : Cp p)) = fun s => ⟦q s⟧ := by
        ext s
        exact huniq s (q s) rfl (hO s s.property)
      rw [h5]
      exact continuous_quotient_mk'.comp hqc
    exact h4.continuousAt (oO.mem_nhds h0O)
  have hatA : (⟦Q ⟨a, S.center⟩⟧ : Cp p) = constClass ha S.center' := by
    have h0 : (0 : ℂ) ∈ W a := hKW ⟨a, S.center⟩ (S.zero_mem a S.center)
    exact huniq ⟨a, S.center⟩ (constPath ha S.center') rfl fun t => h0
  refine ⟨fun s => ⟦Q s⟧, hcont, fun s => ⟨Q s, hQ1 s, rfl⟩, fun s => ?_, hatA, fun s V h1 h2 h3
      h4 => ?_⟩
  · have h1 := (isPreconnected_range hcont).subset_connectedComponent (x := constClass ha
      S.center') ⟨⟨a, S.center⟩, hatA⟩
    exact h1 ⟨s, rfl⟩
  · obtain ⟨q₀, k1, k2, k3⟩ := hsame s V h1 h2 h3 h4
    exact ⟨⟨q₀, k1, fun t => (k2 t).2⟩, fun q h5 h6 => (Quotient.sound (k3 (Q s) (hQ1 s)
        (Or.inl (hQ2 s)))).trans (Quotient.sound (k3 q h5 (Or.inr h6))).symm⟩

/-- The form in which Section 8.1 (a) uses Lemma 7.2: for `c ∈ N` the class of every bounded disk
about `K_c` missing `z_1, …, z_{p-1}` lies in the component of the constant class at `a`. -/
theorem classIn_of_copy (hDC : DiskChart) (hCF : CollapseFact) (S : SmallCopy N a p K)
    (hR : Rays R) (hΘ : ∀ θ ∈ Θ, ∃ l k, Ang p θ l k)
    (hA3 : ∀ i < p, ∀ j < p, i ≠ j → z a j ∉ connectedComponentIn (graph R Θ a)ᶜ (z a i)) {c : ℂ}
        (hc : c ∈ N) {V : Set ℂ}
    (hV : Funnel.IsDisk V) (hVb : Bornology.IsBounded V) (hKV : K c ⊆ V) (hm : ∀ i,
        1 ≤ i → i < p → z c i ∉ V) : ClassIn c p V a := by
  obtain ⟨-, ℓ, -, -, h2, -, h4⟩ := lemma_7_2 hDC hCF S hR hΘ hA3
  obtain ⟨⟨q, k1, k2⟩, k3⟩ := h4 ⟨c, hc⟩ V hV hVb hKV hm
  exact ⟨S.sub_Xp S.center, S.center', q, k1, k2, k3 q k1 k2 ▸ h2 ⟨c, hc⟩⟩

end

end MLC.Pseudo
