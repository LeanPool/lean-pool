/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Transport123
public import LeanPool.MandelbrotLocalConnectivity.ContainB
public import LeanPool.MandelbrotLocalConnectivity.MovingSat

/-! # Sections 12.1 to 12.3 of [Jas26b] for the actual satellite components

`motion123`: the hypothesis `ContainB.Motion123` of the assembly in `MLC/ContainB.lean` holds.

* `exists_labels` uses `Moving.Sat.track` for the holomorphic labels of `W`.
* `Labels.coords` uses Lemma 5.1(a) and `RecordWire.basin_label` for their basin coordinates.
* `obj_basic` and `obj_boett` use Lemma 4.1 and `RecordWire.Boe` for the critical orbit and rays.
* `obj_h71`, `disk_family`, and `obj_eq74` give (7.1), Lemma 7.3(a), and (7.4) from
  `Moving.Sat.eq_7_1` and `Moving.Sat.lemma_7_3`.
* `lemma_12_2_sat`, `hmarks_of`, and `vertex_out` give Lemma 12.2 and the distances to the vertex.
* `center_lift` applies Proposition 11.3(b), (c) and Lemma 11.2(b) at the center.
* `numbers`, `eps_facts`, and `dil_bound` give the constants, with `εₛ = ε'/(16 N²)`.

Hypotheses of `motion123`, all ACCEPTED: `F : CenterFacts` (`MLC/ArmWire.lean`); `hS`
(Słodkowski); `hExt : Centers.MotionExt` ([Sło91], [BR86]), used only for the dilatation; `hQC :
QcComp`; `hU`
(uniformization); `hQ`, `hMod`, `hDi` (`MLC/MovingC.lean`); `hY : Boe Y` (Böttcher coordinate). It
has no NEW hypothesis of its own. The NEW content of the setting is in the objects over which
`Motion123`
quantifies: the fields `core`, `par`, `comp` of `SatComp` (Theorem 2.1, Lemma 4.1(b) with `j = 2`)
and `input` of `Center113` (Propositions 10.7, 9.5(a), Lemma 9.3(a)). -/

@[expose] public section

section PartA

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb MLC.Moving MLC.AMap MLC.SatRoot

/-! ## 1. Labels of `W` over `𝔻 ∪ D(ζ, εₛ)` -/

/-- the labels of the cycle `W` over the parameter set of Section 12 -/
structure Labels {K : Consts} (H : Moving.Sat K) (Dm : Set ℂ) (w : ℤ → ℂ → ℂ) : Prop where
  diff : ∀ i, DifferentiableOn ℂ (w i) Dm
  dyn : ∀ i, ∀ μ ∈ Dm, f (H.ψ μ) (w i μ) = w (i + 1) μ
  per : ∀ i, w (i + (H.k * H.nm : ℕ)) = w i
  inj : ∀ i j, ∀ μ ∈ Dm, w i μ = w j μ → ((H.k * H.nm : ℕ) : ℤ) ∣ j - i
  ne : ∀ i j, ∀ μ ∈ Dm, w i μ ≠ H.V j μ
  range : ∀ μ ∈ Dm, (Set.range fun i => w i μ) = H.W μ

lemma Labels.congr {K : Consts} {H : Moving.Sat K} {Dm : Set ℂ} {w : ℤ → ℂ → ℂ}
    (L : Labels H Dm w) {i j : ℤ} (h : ((H.k * H.nm : ℕ) : ℤ) ∣ j - i) : w j = w i :=
  Center.Data.per_congr L.per h

/-- two labelings that agree at one index agree at all -/
lemma lab_ext {K : Consts} (H : Moving.Sat K) {μ : ℂ} {u v : ℤ → ℂ}
    (hu : ∀ i, f (H.ψ μ) (u i) = u (i + 1)) (hv : ∀ i, f (H.ψ μ) (v i) = v (i + 1))
    (pu : ∀ i, u (i + (H.k * H.nm : ℕ)) = u i) (pv : ∀ i, v (i + (H.k * H.nm : ℕ)) = v i)
    (h : u 0 = v 0) (i : ℤ) : u i = v i :=
  by
  have h1 : ∀ m : ℕ, u m = v m := fun m => by
    induction m with
    | zero => simpa using h
    | succ m ih => push_cast; rw [← hu, ← hv, ih]
  have hn : (0 : ℤ) < (H.k * H.nm : ℕ) := by exact_mod_cast H.n_pos
  have h2 : ((H.k * H.nm : ℕ) : ℤ) ∣ i - i % (H.k * H.nm : ℕ) := Int.dvd_self_sub_emod
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hn.ne')
  rw [Center.Data.per_congr pu h2, Center.Data.per_congr pv h2, hm]; exact h1 m

theorem exists_labels {K : Consts} (H : Moving.Sat K) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {εₛ : ℝ}
    (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hb : ball ζ εₛ ⊆ Moving.Sat.Dom K) {z₀ : ℂ}
    (hz₀ : z₀ ∈ H.W 0) : ∃ w, Labels H (ball 0 1 ∪ ball ζ εₛ) w ∧ w 0 0 = z₀ := by
  classical
  have hD : ∀ s ∈ ball (0 : ℂ) 1, s ∈ Moving.Sat.Dom K := fun s hs =>
    by
    rw [mem_ball_zero_iff] at hs
    exact ⟨by linarith [K.c₉_pos], fun h => by rw [h, norm_one] at hs; exact lt_irrefl _ hs⟩
  obtain ⟨u, T, hu⟩ := H.track (φ := fun s => s) differentiableOn_id hD
  have hεₛc : (εₛ : ℂ) ≠ 0 := by exact_mod_cast hεₛ.ne'
  have hφ : ∀ s ∈ ball (0 : ℂ) 1, ζ + εₛ * s ∈ ball ζ εₛ := fun s hs =>
    by
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hεₛ.le];
    nlinarith
  obtain ⟨v, T', hv⟩ :=
    H.track (φ := fun s => ζ + εₛ * s) (by fun_prop) fun s hs => hb (hφ s hs)
  set q : ℂ → ℂ := fun μ => (μ - ζ) / εₛ with hq
  have hqm : ∀ μ ∈ ball ζ εₛ, q μ ∈ ball (0 : ℂ) 1 := fun μ hμ =>
    by
    rw [mem_ball_iff_norm] at hμ
    rw [mem_ball_zero_iff, hq]; simp only
    rw [norm_div, norm_real, Real.norm_of_nonneg hεₛ.le, div_lt_one hεₛ]; exact hμ
  have hqe : ∀ μ, ζ + εₛ * q μ = μ := fun μ => by
    rw [hq]; simp only
    rw [mul_div_cancel₀ _ hεₛc]; ring
  set I := ball (0 : ℂ) 1 ∩ ball ζ εₛ with hI
  have hIo : IsOpen I := isOpen_ball.inter isOpen_ball
  have hIc : IsPreconnected I := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  set a : ℂ := ((1 - εₛ / 2 : ℝ) : ℂ) * ζ with ha
  have haI : a ∈ I := by
    constructor
    · rw [mem_ball_zero_iff, ha, norm_mul, hζ, norm_real,
        Real.norm_of_nonneg (by linarith)];
      linarith
    · rw [mem_ball_iff_norm, ha,
        show ((1 - εₛ / 2 : ℝ) : ℂ) * ζ - ζ = -(((εₛ / 2 : ℝ) : ℂ) * ζ) by push_cast; ring,
        norm_neg, norm_mul, hζ, norm_real, Real.norm_of_nonneg (by linarith)];
      linarith
        -- the label of `v 0` at the point `a`
  have hrv : ∀ μ ∈ ball ζ εₛ, (Set.range fun i => v i (q μ)) = H.W μ := fun μ hμ => by
    have := hv (q μ) (hqm μ hμ); rw [hqe] at this; exact this
  have hmem : ∀ μ ∈ I, ∃ i, u i μ = v 0 (q μ) := fun μ hμ =>
    by
    have h1 : v 0 (q μ) ∈ H.W μ := by rw [← hrv μ hμ.2]; exact ⟨0, rfl⟩
    rw [← hu μ hμ.1] at h1; exact h1
  obtain ⟨m, hm⟩ := hmem a haI
  have hn : (0 : ℤ) < (H.k * H.nm : ℕ) := by exact_mod_cast H.n_pos
  have hvd : ∀ i, DifferentiableOn ℂ (fun μ => v i (q μ)) (ball ζ εₛ) := fun i =>
    (T'.w_diff i).comp (by rw [hq]; fun_prop) hqm
  have hloc : ∀ᶠ μ in 𝓝 a, u m μ = v 0 (q μ) :=
    by
    have h1 :
      ∀ j ∈ Finset.Ico (0 : ℤ) (H.k * H.nm : ℕ),
        ∀ᶠ μ in 𝓝 a, ¬((H.k * H.nm : ℕ) : ℤ) ∣ m - j → u j μ ≠ v 0 (q μ) :=
      fun j _ => by
      by_cases hj : ((H.k * H.nm : ℕ) : ℤ) ∣ m - j
      · exact .of_forall fun _ h => absurd hj h
      · have h2 : u j a ≠ v 0 (q a) := by rw [← hm]; exact fun h => hj (T.w_inj j m a haI.1 h)
        have c1 := (T.w_diff j).continuousOn.continuousAt (isOpen_ball.mem_nhds haI.1)
        have c2 := (hvd 0).continuousOn.continuousAt (isOpen_ball.mem_nhds haI.2)
        exact (c1.ne_iff_eventually_ne c2 |>.1 h2).mono fun _ h _ => h
    filter_upwards [(Finset.eventually_all _).2 h1, hIo.mem_nhds haI] with μ h2 h3
    obtain ⟨i, hi⟩ := hmem μ h3
    have h4 : ((H.k * H.nm : ℕ) : ℤ) ∣ i - i % (H.k * H.nm : ℕ) := Int.dvd_self_sub_emod
    rw [T.w_congr h4] at hi
    by_contra h5
    have h6 := h2 _ (Finset.mem_Ico.2 ⟨Int.emod_nonneg i hn.ne', Int.emod_lt_of_pos i hn⟩)
    by_cases h7 : ((H.k * H.nm : ℕ) : ℤ) ∣ m - i % (H.k * H.nm : ℕ)
    · rw [T.w_congr h7] at h5; exact h5 hi
    · exact h6 h7 hi
  have h0 : EqOn (u m) (fun μ => v 0 (q μ)) I :=
    (((T.w_diff m).mono inter_subset_left).analyticOnNhd
          hIo).eqOn_of_preconnected_of_eventuallyEq
      (((hvd 0).mono inter_subset_right).analyticOnNhd hIo) hIc haI hloc
  have hall : ∀ i, ∀ μ ∈ I, u (i + m) μ = v i (q μ) := fun i μ hμ =>
    by
    refine
      lab_ext H (μ := μ) (u := fun i => u (i + m) μ) (v := fun i => v i (q μ)) (fun i => ?_)
        (fun i => ?_) (fun i => ?_) (fun i => ?_) (by simpa using h0 hμ) i
    · rw [T.w_dyn _ _ hμ.1]; ring_nf
    · have := T'.w_dyn i _ (hqm μ hμ.2); rwa [hqe] at this
    · rw [show i + ((H.k * H.nm : ℕ) : ℤ) + m = i + m + (H.k * H.nm : ℕ) by ring, T.w_per]
    · rw [T'.w_per]
  -- The glued labels have the label `0` at `z₀`.
  obtain ⟨t, ht⟩ : ∃ t, u t 0 = z₀ := by rw [← hu 0 zero_D] at hz₀; exact hz₀
  set W : ℤ → ℂ → ℂ := fun i μ =>
    if μ ∈ ball (0 : ℂ) 1 then u (i + t) μ else v (i + t - m) (q μ) with hW
  have e1 : ∀ i, EqOn (W i) (u (i + t)) (ball 0 1) := fun i μ hμ => by
    simp only [hW]
    rw [ite_eq_left hμ]
  have e2 : ∀ i, EqOn (W i) (fun μ => v (i + t - m) (q μ)) (ball ζ εₛ) := fun i μ hμ =>
    by
    simp only [hW]; split_ifs with h
    · rw [← hall _ μ ⟨h, hμ⟩, sub_add_cancel]
    · rfl
  refine
    ⟨W,
      ⟨fun i => ?_, fun i μ hμ => ?_, fun i => ?_, fun i j μ hμ h => ?_, fun i j μ hμ => ?_,
        fun μ hμ => ?_⟩,
      by rw [e1 0 zero_D, zero_add, ht]⟩
  · exact
      ((T.w_diff _).congr (e1 i)).union_of_isOpen ((hvd _).congr (e2 i)) isOpen_ball
        isOpen_ball
  · rcases hμ with hμ | hμ
    · rw [e1 i hμ, e1 (i + 1) hμ, T.w_dyn _ _ hμ]; ring_nf
    · rw [e2 i hμ, e2 (i + 1) hμ]
      have := T'.w_dyn (i + t - m) _ (hqm μ hμ); rw [hqe] at this
      simp only; rw [this]; ring_nf
  · funext μ; simp only [hW]
    rw [show i + ((H.k * H.nm : ℕ) : ℤ) + t = i + t + (H.k * H.nm : ℕ) by ring,
      show i + t + ((H.k * H.nm : ℕ) : ℤ) - m = i + t - m + (H.k * H.nm : ℕ) by ring,
      T.w_per, T'.w_per]
  · rcases hμ with hμ | hμ
    · rw [e1 i hμ, e1 j hμ] at h
      have := T.w_inj _ _ _ hμ h; rwa [add_sub_add_right_eq_sub] at this
    · rw [e2 i hμ, e2 j hμ] at h
      have := T'.w_inj _ _ _ (hqm μ hμ) h;
      rwa [show j + t - m - (i + t - m) = j - i by ring] at this
  · rcases hμ with hμ | hμ
    · rw [e1 i hμ]; exact T.ne _ _ _ hμ
    · rw [e2 i hμ]
      have := T'.ne (i + t - m) j _ (hqm μ hμ); rwa [hqe] at this
  · rcases hμ with hμ | hμ
    · rw [← hu μ hμ]; ext z; constructor
      · rintro ⟨i, rfl⟩; exact ⟨i + t, (e1 i hμ).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨i - t, by simp only; rw [e1 _ hμ, sub_add_cancel]⟩
    · rw [← hrv μ hμ]; ext z; constructor
      · rintro ⟨i, rfl⟩; exact ⟨i + t - m, (e2 i hμ).symm⟩
      · rintro ⟨i, rfl⟩
        refine ⟨i - t + m, ?_⟩
        simp only
        rw [e2 _ hμ]
        simp only
        rw [show i - t + m + t - m = i by ring]

/-- over the disk `W` is the attracting cycle, of multiplier `μ` -/
lemma Labels.cyc {K : Consts} {H : Moving.Sat K} {Dm : Set ℂ} {w : ℤ → ℂ → ℂ}
    (L : Labels H Dm w) {κ : ℝ} (hκ : 0 < κ) (hc : Comp κ H.ψ (H.k * H.nm))
    (hW : H.W = SatRoot.W H.ψ (H.k * H.nm)) {μ : ℂ} (hμ : μ ∈ Dm) (h1 : ‖μ‖ < 1) (i : ℤ) :
    IsCycle (H.ψ μ) (H.k * H.nm) (w i μ) μ :=
  by
  obtain ⟨z, hz⟩ := hc.att μ h1
  have h2 : w i μ ∈ H.W μ := by rw [← L.range μ hμ]; exact ⟨i, rfl⟩
  rw [hW, (lemma_4_1_c hc hκ).2 μ h1 z hz] at h2
  obtain ⟨j, hj⟩ := IsCycle.exists_of_mem (Finset.mem_coe.1 h2)
  rw [← hj]; exact isCycle_shift hz j

/--
**[Jas26b, Lemma 5.1(a)]** with the labels: the basin coordinates at `μ` are centered at the
points `w_j(μ)`, if `w_0(0) = 0` is the critical point
-/
theorem Labels.coords (hB : Vertex.BasinFact) {K : Consts} {H : Moving.Sat K} {Dm : Set ℂ}
    {w : ℤ → ℂ → ℂ} (L : Labels H Dm w) (hD : ball (0 : ℂ) 1 ⊆ Dm) {κ : ℝ} (hκ : 0 < κ)
    (hc : Comp κ H.ψ (H.k * H.nm)) (hW : H.W = SatRoot.W H.ψ (H.k * H.nm)) (h0 : w 0 0 = 0)
    {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∃ Φ, Coords (H.ψ μ) (H.k * H.nm) μ Φ ∧ ∀ j : ℕ, Φ (j % (H.k * H.nm)) 0 = w j μ :=
  by
  have hn := H.n_pos
  have hψ : DifferentiableOn ℂ H.ψ (ball 0 1) :=
    H.ψ_diff.mono (ball_subset_ball (by linarith [K.c₉_pos]))
  have hcyc :
    ∀ μ : ℂ,
      ‖μ‖ < 1 →
        ∃ z,
          Function.minimalPeriod (f (H.ψ μ)) z = H.k * H.nm ∧
            Vertex.m (H.k * H.nm) (H.ψ μ) z = μ :=
    fun μ hμ => by
    obtain ⟨z, hz⟩ := hc.att μ hμ
    exact ⟨z, hz.per, hz.mult⟩
  have hμb : μ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hμ
  obtain ⟨φ, h1, h2⟩ :=
    RecordWire.basin_label hB hn hψ hcyc ((L.diff 0).mono hD) h0 (r₀ := 1 / 2) (by norm_num)
      (by norm_num)
      (fun r hr hr1 =>
        by
        have hr' : ‖(r : ℂ)‖ < 1 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact hr1
        have h3 := L.cyc hκ hc hW (hD (mem_ball_zero_iff.2 hr')) hr' 0
        exact ⟨h3.fix, h3.mult⟩)
      μ hμb
  obtain ⟨Φ, h3, h4⟩ := h1.coords hn hμ
  obtain ⟨Φ', h5⟩ := lemma_5_1a hB hn hψ.continuousOn hcyc
  obtain ⟨-, -, -, h6, h7⟩ := h5 μ hμb
  have h8 : ∀ i < H.k * H.nm, Φ i 0 = Φ' μ i 0 := fun i hi => h7 Φ h3 i hi zero_D
  have hit : ∀ j : ℕ, (f (H.ψ μ))^[j] (w 0 μ) = w j μ := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, L.dyn _ _ (hD hμb)]; push_cast; rfl
  refine ⟨Φ, h3, fun j => ?_⟩
  have h9 := Nat.mod_lt j hn
  rw [h8 _ h9, (h6 _ h9).1, ← h8 0 hn, h4, h2, hit]
  refine congrFun (L.congr ?_) μ
  have : ((j : ℤ)) - (j % (H.k * H.nm) : ℕ) = j - (j : ℤ) % ((H.k * H.nm : ℕ) : ℤ) := by
    rw [Int.natCast_mod]
  rw [dvd_sub_comm, this]; exact Int.dvd_self_sub_emod

/-! ## 2. The points with given Böttcher coordinate -/

section boe
open MLC.RecordWire (Boe)
variable {Y : ℂ → ℂ → ℂ} (hY : Boe Y)

/-- the point of height `r` and angle `θ` -/
noncomputable def bp (Y : ℂ → ℂ → ℂ) (r θ : ℝ) (c : ℂ) : ℂ := Y (exp (r + 2 * π * θ * I)) c

lemma bp_norm (r θ : ℝ) : ‖exp (r + 2 * π * θ * I : ℂ)‖ = Real.exp r := by
  rw [norm_exp,
    show (r + 2 * π * θ * I : ℂ) = r + ((2 * π * θ : ℝ) : ℂ) * I by push_cast; ring, add_re,
    ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

lemma bp_dom {c : ℂ} {r : ℝ} (h : Gr c 0 < r) (θ : ℝ) : 1 < ‖exp (r + 2 * π * θ * I : ℂ)‖ ∧ Gr c 0
    < Real.log ‖exp (r + 2 * π * θ * I : ℂ)‖ := by
  rw [bp_norm, Real.log_exp]; exact ⟨Real.one_lt_exp_iff.2 ((Gr_nonneg c 0).trans_lt h), h⟩

include hY in
lemma bp_Gr {c : ℂ} {r : ℝ} (h : Gr c 0 < r) (θ : ℝ) : Gr c (bp Y r θ c) = r := by
  rw [bp, hY.gr _ _ (bp_dom h θ).1 (bp_dom h θ).2, bp_norm, Real.log_exp]

include hY in
lemma bp_cont {X : Type*} [TopologicalSpace X] {S : Set X} {r θ : X → ℝ} {c : X → ℂ}
    (hr : ContinuousOn r S) (hθ : ContinuousOn θ S) (hc : ContinuousOn c S)
    (h : ∀ x ∈ S, Gr (c x) 0 < r x) : ContinuousOn (fun x => bp Y (r x) (θ x) (c x)) S :=
  fun x hx =>
  by
  have h1 := (hY.an _ _ (bp_dom (h x hx) (θ x)).1 (bp_dom (h x hx) (θ x)).2).continuousAt
  have h2 :
    ContinuousWithinAt (fun x => (exp ((r x : ℂ) + 2 * π * (θ x : ℂ) * I), c x)) S x :=
    ContinuousWithinAt.prodMk
      (((continuous_ofReal.continuousAt.comp_continuousWithinAt (hr x hx)).add
          ((continuousWithinAt_const.mul
                (continuous_ofReal.continuousAt.comp_continuousWithinAt (hθ x hx))).mul
            continuousWithinAt_const)).cexp)
      (hc x hx)
  exact
    ContinuousAt.comp_continuousWithinAt (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun x =>
      (exp ((r x : ℂ) + 2 * π * (θ x : ℂ) * I), c x)) h1 h2

include hY in
lemma bp_diff {S : Set ℂ} {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c S) {r : ℝ} (θ : ℝ)
    (h : ∀ x ∈ S, Gr (c x) 0 < r) : DifferentiableOn ℂ (fun x => bp Y r θ (c x)) S :=
  fun x hx =>
  by
  have h1 := (hY.an _ _ (bp_dom (h x hx) θ).1 (bp_dom (h x hx) θ).2).differentiableAt
  exact
    DifferentiableAt.comp_differentiableWithinAt (g := fun p : ℂ × ℂ => Y p.1 p.2) (f :=
      fun x => (exp ((r : ℂ) + 2 * π * (θ : ℂ) * I), c x)) x h1
      ((differentiableWithinAt_const _).prodMk (hc x hx))

include hY in
lemma bp_iter {c : ℂ} {r : ℝ} (h : Gr c 0 < r) (θ : ℝ) (n : ℕ) :
    (f c)^[n] (bp Y r θ c) = bp Y (2 ^ n * r) (2 ^ n * θ) c := by
  induction n with
  | zero => simp
  | succ n
    ih =>
    have h1 : Gr c 0 < 2 ^ n * r :=
      h.trans_le
        (le_mul_of_one_le_left ((Gr_nonneg c 0).trans h.le) (one_le_pow₀ (by norm_num)))
    have h2 := bp_dom h1 (2 ^ n * θ)
    rw [Function.iterate_succ_apply', ih, bp, hY.dyn _ _ h2.1 h2.2, bp, ← exp_nat_mul]
    congr 2; push_cast; ring

lemma bp_int {r θ θ' : ℝ} {m : ℤ} (h : θ' = θ + m) (c : ℂ) : bp Y r θ' c = bp Y r θ c := by
  rw [bp, bp, h,
    show (r + 2 * π * ((θ + m : ℝ) : ℂ) * I : ℂ) = r + 2 * π * θ * I + m * (2 * π * I) by
      push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

include hY in
lemma bp_inj {c : ℂ} {r r' : ℝ} (h : Gr c 0 < r) (h' : Gr c 0 < r') {θ θ' : ℝ}
    (e : bp Y r θ c = bp Y r' θ' c) : r = r' ∧ ∃ m : ℤ, θ = θ' + m :=
  by
  have h1 := hY.inj _ _ c (bp_dom h θ).1 (bp_dom h θ).2 (bp_dom h' θ').1 (bp_dom h' θ').2 e
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  have hπ := Real.pi_ne_zero
  have h2 := congrArg re hm
  have h3 := congrArg im hm
  have e1 : ∀ r θ : ℝ, (r + 2 * π * θ * I : ℂ) = r + ((2 * π * θ : ℝ) : ℂ) * I := fun r θ =>
    by push_cast; ring
  rw [show (m * (2 * π * I) : ℂ) = ((m * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, e1,
    e1] at h2 h3
  simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
    im_ofReal_mul, I_im, mul_one, zero_add] at h2 h3
  refine ⟨h2, m, ?_⟩
  have h4 : 2 * π * θ = 2 * π * (θ' + m) := by linear_combination h3
  exact mul_left_cancel₀ (by positivity) h4

end boe

end MLC.Transport

end PartA

section PartB

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb MLC.Moving MLC.AMap MLC.SatRoot
open MLC.RecordWire (Boe)

/-! ## 3. The `Obj` of a satellite component -/

/-- the angles `ϑ₋ = a`, `ϑ₊ = b` of the two rays of `Γ_0`, fixed by `θ ↦ 2^n θ` -/
structure Angs (n : ℕ) (a b : ℝ) : Prop where
  lt : a < b
  lt' : b < a + 1
  fix_a : ∃ m : ℤ, (2 ^ n - 1) * a = m
  fix_b : ∃ m : ℤ, (2 ^ n - 1) * b = m

/-- the angle of the ray `σ` -/
noncomputable def ang (a b : ℝ) (σ : Bool) : ℝ := if σ then b else a

/--
the objects of Section 12 for the component `H`; the vertex `v_i` is `V_{i+s}`. The rays are used
down to depth `(N + 2) n` only.
-/
noncomputable def obj {K : Consts} (H : Moving.Sat K) (w : ℤ → ℂ → ℂ) (Y : ℂ → ℂ → ℂ)
    (a b : ℝ) (s : ℤ) (N : ℕ) : Obj where
  k := H.k
  nm := H.nm
  ψ := H.ψ
  w := w
  v i := H.V (i + s)
  y σ d
    μ :=
    if d ≤ ((N + 2) * (H.k * H.nm) : ℕ) then bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) (H.ψ μ)
    else if σ then 1 else 0

section
variable {K : Consts} {H : Moving.Sat K} {Dm : Set ℂ} {w : ℤ → ℂ → ℂ} {Y : ℂ → ℂ → ℂ}
  {a b : ℝ} {s : ℤ} {N : ℕ}

lemma Angs.fix {n : ℕ} (A : Angs n a b) (σ : Bool) :
    ∃ m : ℤ, 2 ^ n * ang a b σ = ang a b σ + m :=
  by
  cases σ
  · obtain ⟨m, hm⟩ := A.fix_a; exact ⟨m, by simp only [ang]; simp; linarith⟩
  · obtain ⟨m, hm⟩ := A.fix_b; exact ⟨m, by simp only [ang]; simp; linarith⟩

lemma Angs.inj {n : ℕ} (A : Angs n a b) {σ σ' : Bool} {m : ℤ}
    (h : ang a b σ = ang a b σ' + m) : σ = σ' :=
  by
  have h1 := A.lt
  have h2 := A.lt'
  cases σ <;> cases σ' <;> simp only [ang] at h ⊢ <;>
    simp only [ite_true, ite_false, Bool.false_eq_true] at h
  · have h3 : (m : ℝ) < 0 := by linarith
    have h4 : (-1 : ℝ) < m := by linarith
    have h5 : m < 0 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  · have h3 : (0 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    have h5 : 0 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega

lemma ray_low {n : ℕ} (hN : 1 ≤ N) {G d : ℝ} (hG : G < ((2 : ℝ) ^ (4 * N * n))⁻¹)
    (hd : d ≤ ((N + 2) * n : ℕ)) : G < (2 : ℝ) ^ (-d) :=
  by
  refine hG.trans_le ?_
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hd.trans ?_))
  exact_mod_cast Nat.mul_le_mul_right _ (by omega)

lemma two_pow_ray (n : ℕ) (d : ℝ) : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(d + n)) = (2 : ℝ) ^ (-d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; ring

theorem obj_basic (hY : Boe Y) (L : Labels H Dm w) (hDm : Dm ⊆ ball 0 (1 + K.c₉))
    (hN : 1 ≤ N) (A : Angs (H.k * H.nm) a b)
    (horb : ∀ μ ∈ Dm, Gr (H.ψ μ) 0 < ((2 : ℝ) ^ (4 * N * (H.k * H.nm)))⁻¹)
    (hinj :
      ∀ μ ∈ Dm,
        μ ≠ 0 → InjOn (fun i : ℕ => (f (H.ψ μ))^[i] 0) (Iic (4 * N * (H.k * H.nm)))) :
    Basic (obj H w Y a b s N) Dm N :=
  by
  have hψ : DifferentiableOn ℂ H.ψ Dm := H.ψ_diff.mono hDm
  have hlow :
    ∀ μ ∈ Dm, ∀ d : ℝ, d ≤ ((N + 2) * (H.k * H.nm) : ℕ) → Gr (H.ψ μ) 0 < (2 : ℝ) ^ (-d) :=
    fun μ hμ d hd => ray_low hN (horb μ hμ) hd
  have hyy :
    ∀ σ (d : ℝ) (μ : ℂ),
      d ≤ ((N + 2) * (H.k * H.nm) : ℕ) →
        (obj H w Y a b s N).y σ d μ = bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) (H.ψ μ) :=
    fun σ d μ hd => by simp only [obj]; rw [ite_eq_left hd]
  refine
    ⟨H.two_le, H.nm_pos, hψ, L.diff, fun i => (H.V_diff _).mono hDm, fun i μ hμ =>
      L.dyn i μ hμ, L.per, fun i μ hμ => ?_, fun i => ?_, fun i j μ hμ h μ' _ => ?_,
      fun i j μ hμ h μ' _ => ?_, fun i j μ hμ => L.ne _ _ μ hμ, fun σ d hd => ?_,
      fun σ μ hμ => ?_, fun σ d μ hμ h0 hd => ?_, fun σ d hd μ hμ => ?_,
      fun σ σ' d μ hμ h => ?_, horb, hinj⟩
  · have := H.V_dyn (i + s) μ (hDm hμ)
    rw [show i + s + 1 = i + 1 + s by ring] at this; exact this
  · have := H.V_per (i + s)
    rw [show i + s + (H.nm : ℤ) = i + H.nm + s by ring] at this; exact this
  · exact congrFun (L.congr (dvd_sub_comm.1 (L.inj i j μ hμ h))) μ'
  · have h1 := H.V_inj _ _ μ (hDm hμ) h
    exact congrFun (Center.Data.per_congr H.V_per (dvd_sub_comm.1 h1)) μ'
  · exact (bp_diff hY hψ _ fun μ hμ => hlow μ hμ d hd.2).congr fun μ _ => hyy σ d μ hd.2
  · refine
      (bp_cont hY (r := fun d : ℝ => (2 : ℝ) ^ (-d)) (θ := fun _ => ang a b σ) (c :=
            fun _ => H.ψ μ) ?_ continuousOn_const continuousOn_const
            fun d (hd : d ∈ Icc (0 : ℝ) ((N + 2) * (H.k * H.nm) : ℕ)) =>
            hlow μ hμ d hd.2).congr
        fun d hd => hyy σ d μ hd.2
    exact (continuous_const.rpow continuous_neg fun _ => Or.inl two_ne_zero).continuousOn
  · have h1 : d ≤ ((N + 2) * (H.k * H.nm) : ℕ) :=
      le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hd
    rw [hyy σ _ μ hd, hyy σ d μ h1]
    obtain ⟨m, hm⟩ := A.fix σ
    change (f (H.ψ μ))^[H.k * H.nm] _ = _
    rw [bp_iter hY (hlow μ hμ _ hd)]
    change bp Y (2 ^ (H.k * H.nm) * (2 : ℝ) ^ (-(d + (H.k * H.nm : ℕ)))) _ _ = _
    rw [two_pow_ray, bp_int hm]
  · rw [hyy σ d μ hd.2]; exact bp_Gr hY (hlow μ hμ d hd.2) _
  · by_cases hd : d ≤ ((N + 2) * (H.k * H.nm) : ℕ)
    · rw [hyy σ d μ hd, hyy σ' d μ hd] at h
      obtain ⟨-, m, hm⟩ := bp_inj hY (hlow μ hμ d hd) (hlow μ hμ d hd) h
      exact A.inj hm
    · simp only [obj] at h
      rw [ite_eq_right hd, ite_eq_right hd] at h
      cases σ <;> cases σ' <;> simp_all

theorem obj_boett (hY : Boe Y) (hψ : DifferentiableOn ℂ H.ψ Dm) (hN : 1 ≤ N)
    (A : Angs (H.k * H.nm) a b) (hD : ball (0 : ℂ) 1 ⊆ Dm)
    (horb : ∀ μ ∈ Dm, Gr (H.ψ μ) 0 < ((2 : ℝ) ^ (4 * N * (H.k * H.nm)))⁻¹)
    (hin : ∀ μ ∈ ball (0 : ℂ) 1, Gr (H.ψ μ) 0 = 0) :
    Boett (obj H w Y a b s N) Dm N (fun t μ => bp Y 1 (a + t * (b - a)) (H.ψ μ))
      (fun σ d μ => bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) (H.ψ μ)) :=
  by
  have hlow :
    ∀ μ ∈ Dm, ∀ d : ℝ, d ≤ ((N + 2) * (H.k * H.nm) : ℕ) → Gr (H.ψ μ) 0 < (2 : ℝ) ^ (-d) :=
    fun μ hμ d hd => ray_low hN (horb μ hμ) hd
  have h1 : ∀ μ ∈ Dm, Gr (H.ψ μ) 0 < 1 := fun μ hμ => by
    have := hlow μ hμ 0 (Nat.cast_nonneg _); simpa using this
  have hyy :
    ∀ σ (d : ℝ) (μ : ℂ),
      d ≤ ((N + 2) * (H.k * H.nm) : ℕ) →
        (obj H w Y a b s N).y σ d μ = bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) (H.ψ μ) :=
    fun σ d μ hd => by simp only [obj]; rw [ite_eq_left hd]
  have hrc : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) :=
    continuous_const.rpow continuous_neg fun _ => Or.inl two_ne_zero
  have hpos : ∀ μ ∈ ball (0 : ℂ) 1, ∀ d : ℝ, Gr (H.ψ μ) 0 < (2 : ℝ) ^ (-d) := fun μ hμ d =>
    by rw [hin μ hμ]; positivity
  refine
    ⟨fun t _ => bp_diff hY hψ _ h1, fun μ hμ => ?_, fun t _ μ hμ => bp_Gr hY (h1 μ hμ) _,
      fun μ hμ t ht t' ht' h => ?_, fun μ _ => ?_, fun μ _ => ?_, fun σ => ?_,
      fun σ μ _ d hd => (hyy σ d μ hd.2).symm, fun σ d _ =>
      bp_diff hY (hψ.mono hD) _ fun μ hμ => hpos μ hμ d, fun σ μ hμ => ?_, fun σ μ hμ d _ =>
      ?_⟩
  · exact
      bp_cont hY (r := fun _ => 1) (θ := fun t => a + t * (b - a)) (c := fun _ => H.ψ μ)
        continuousOn_const (by fun_prop) continuousOn_const fun _ _ => h1 μ hμ
  · obtain ⟨-, m, hm⟩ := bp_inj hY (h1 μ hμ) (h1 μ hμ) h
    have a1 := A.lt
    have a2 := A.lt'
    have h2 : (t - t') * (b - a) = m := by linarith
    have h3 : |(m : ℝ)| < 1 :=
      by
      rw [← h2, abs_mul, abs_of_pos (by linarith : 0 < b - a)]
      have h4 : |t - t'| ≤ 1 :=
        abs_le.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
      nlinarith [abs_nonneg (t - t')]
    have h5 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [h5, Int.cast_zero, mul_eq_zero] at h2
    rcases h2 with h2 | h2 <;> linarith
  · rw [hyy false 0 μ (Nat.cast_nonneg _)]; simp [ang]
  · rw [hyy true 0 μ (Nat.cast_nonneg _)]; simp [ang]
  · refine
      (bp_cont hY (r := fun q : ℂ × ℝ => (2 : ℝ) ^ (-q.2)) (θ := fun _ => ang a b σ) (c :=
            fun q : ℂ × ℝ => H.ψ q.1) (hrc.comp continuous_snd).continuousOn
            continuousOn_const
            (hψ.continuousOn.comp continuousOn_fst
              fun q (hq : q ∈ Dm ×ˢ Icc (0 : ℝ) ((N + 2) * (H.k * H.nm) : ℕ)) => hq.1)
            fun q (hq : q ∈ Dm ×ˢ Icc (0 : ℝ) ((N + 2) * (H.k * H.nm) : ℕ)) =>
            hlow q.1 hq.1 _ hq.2.2).congr
        fun q hq => hyy σ q.2 q.1 hq.2.2
  · exact
      bp_cont hY (r := fun d : ℝ => (2 : ℝ) ^ (-d)) (θ := fun _ => ang a b σ) (c := fun _ =>
        H.ψ μ) hrc.continuousOn continuousOn_const continuousOn_const fun d _ => hpos μ hμ d
  · obtain ⟨m, hm⟩ := A.fix σ
    change (f (H.ψ μ))^[H.k * H.nm] _ = _
    rw [bp_iter hY (hpos μ hμ _)]
    change bp Y (2 ^ (H.k * H.nm) * (2 : ℝ) ^ (-(d + (H.k * H.nm : ℕ)))) _ _ = _
    rw [two_pow_ray, bp_int hm]

end

end MLC.Transport

end PartB

section PartC

open Set Filter Topology Metric Complex
open scoped ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb MLC.Moving MLC.AMap MLC.SatRoot
open MLC.RecordWire (Boe)

/--
the structure `Motion` of `MLC/Transport.lean` and that of `MLC/MovingC.lean` have the same fields
-/
def Motion.mov (M : Transport.Motion) : Moving.Motion :=
  ⟨M.H, M.start, M.hol, M.cont, M.cont_symm⟩

theorem slodkowski_mov (h : Transport.Slodkowski) : Moving.Slodkowski := fun S m h0 h1 h2 => by
  obtain ⟨M, hM⟩ := h S m h0 h1 h2
  exact ⟨M.mov, hM⟩

/-- the dilatation of a motion of the plane, from `Centers.MotionExt` for the set `ℂ` -/
theorem motionQc_of_ext (h : Centers.MotionExt) : MotionQc := fun M s hs =>
  by
  obtain ⟨H, a1, -, -, -, a5⟩ :=
    h univ 0 1 (fun s z => M.H s z) one_pos (fun z _ => M.hol z)
      (fun s _ => (M.H s).injective.injOn) fun z _ => M.start z
  have h1 : M.H s = H s :=
    Homeomorph.ext fun z => (a1 z (mem_univ z) s (mem_ball_zero_iff.2 (by linarith))).symm
  rw [h1]; exact a5 s (by rwa [sub_zero])

/-! ## 4. Lemma 7.3 and (7.1) for the `Obj` -/

section
variable {K : Consts} {H : Moving.Sat K} {Dm : Set ℂ} {w : ℤ → ℂ → ℂ} {Y : ℂ → ℂ → ℂ}
  {a b : ℝ} {s : ℤ} {N : ℕ}

/-- **(7.1)** for the return `F = f^n` -/
lemma obj_h71 {μ : ℂ} (hμ : μ ∈ ball (0 : ℂ) (1 + K.c₉)) {t : ℝ}
    (h : t ≤ 1 - (‖deriv (f (H.ψ μ))^[H.nm] (H.V s μ)‖ ^ H.k)⁻¹) :
    ‖deriv ((obj H w Y a b s N).F μ) ((obj H w Y a b s N).α μ)‖⁻¹ ≤ 1 - t :=
  by
  have hfix : (f (H.ψ μ))^[H.nm] (H.V s μ) = H.V s μ :=
    by
    have h1 : ∀ m : ℕ, (f (H.ψ μ))^[m] (H.V s μ) = H.V (s + m) μ := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, H.V_dyn _ μ hμ]
        push_cast
        rw [add_assoc]
    rw [h1, H.V_per]
  have hd : HasDerivAt (f (H.ψ μ))^[H.nm] (deriv (f (H.ψ μ))^[H.nm] (H.V s μ)) (H.V s μ) :=
    ((differentiable_f (H.ψ μ)).iterate _ _).hasDerivAt
  have h2 := HasDerivAt.iterate _ hd hfix H.k
  have e1 : (obj H w Y a b s N).F μ = ((f (H.ψ μ))^[H.nm])^[H.k] :=
    by
    change (f (H.ψ μ))^[H.k * H.nm] = _
    rw [mul_comm, Function.iterate_mul]
  have e2 : (obj H w Y a b s N).α μ = H.V s μ := by change H.V (0 + s) μ = _; rw [zero_add]
  rw [e1, e2, h2.deriv, norm_pow]; linarith

lemma obj_diskAt {μ : ℂ} {π : ℤ → ℂ → ℂ} (hπ : H.Disks μ π) {A q : ℝ}
    (h1 : InjOn (π s) (ball 0 (1 - A / H.k)))
    (h2 :
      ∀ u ∈ ball (0 : ℂ) (1 - A / H.k),
        ∀ l, 1 ≤ l → l ≤ H.k * H.nm → π s u ≠ (f (H.ψ μ))^[l] 0)
    {I : ℂ → ℂ} (hI : ContinuousOn I (ball 0 (1 - A / H.k)))
    (hIe : ∀ u ∈ ball (0 : ℂ) (1 - A / H.k), (f (H.ψ μ))^[H.k * H.nm] (π s (I u)) = π s u)
    (hq : ∀ u ∈ ball (0 : ℂ) (1 - A / H.k), ‖I u‖ ≤ q * ‖u‖) :
    DiskAt (obj H w Y a b s N) μ (π s) I A q :=
  ⟨(hπ.based s).diff, by rw [(hπ.based s).zero]; change _ = H.V (0 + s) μ; rw [zero_add], h1,
    h2, hI, hIe, hq⟩

/-- **(7.4)** in the image form, from Lemma 7.3(b) -/
theorem obj_eq74 (L : Labels H Dm w) (hDm : Dm ⊆ Moving.Sat.Dom K)
    (hD : ball (0 : ℂ) 1 ⊆ Dm) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {c₈ δ Bδ : ℝ} {ζ : ℂ}
    {CE : ℕ} (hB : 1 ≤ Bδ)
    (h73 :
      ∀ (φ : ℂ → ℂ) (s₁ : ℂ),
        Moving.IsStep K r φ s₁ →
          φ 0 ∈ Moving.Sat.Pi c₈ ζ δ →
            ∀ M : Moving.Motion,
              H.MarkedOver φ M →
                ∀ π π' : ℤ → ℂ → ℂ,
                  H.Disks (φ 0) π →
                    H.Disks (φ s₁) π' →
                      ∀ (i : ℤ) (h : ℂ → ℂ),
                        IsLift (π i) (π' i) (M.H s₁) h →
                          ∀ a : ℝ,
                            1 ≤ a →
                              MapsTo h (ball 0 (1 - (Bδ * a) ^ CE / H.k))
                                  (ball 0 (1 - a / H.k)) ∧
                                ∀ u ∈ ball (0 : ℂ) 1,
                                  h u ∈ ball (0 : ℂ) (1 - (Bδ * a) ^ CE / H.k) →
                                    u ∈ ball (0 : ℂ) (1 - a / H.k))
    {ϖ : ℂ → ℤ → ℂ → ℂ} (hϖ : ∀ μ ∈ Dm, H.Disks μ (ϖ μ)) :
    Eq74 (obj H w Y a b s N) Dm (Pi c₈ ζ δ ∩ Dm) r Bδ CE fun μ => ϖ μ s :=
  by
  intro φ hφ h0 M hM s₁ hs₁ x hx
  have hst : Moving.IsStep K r φ s₁ :=
    ⟨hs₁, hφ.imp (fun h => ⟨h.1, fun s hs => ⟨hDm (h.2 s hs).1, (h.2 s hs).2⟩⟩) id⟩
  have hsb : s₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm := fun s hs =>
    by
    rcases hφ with h | rfl
    · exact (h.2 s hs).1
    · refine hD ?_
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg s]
  have hMk : H.MarkedOver φ M.mov :=
    by
    refine ⟨fun i s' hs' => ?_, fun s' hs' x hx => ?_⟩
    · have := hM.1 (i - s) s' hs'
      simp only [obj, sub_add_cancel] at this; exact this
    · rw [← L.range _ (hφm 0 zero_D)] at hx
      rw [← L.range _ (hφm s' hs')]; exact hM.2 s' hs' x hx
  have hπ := hϖ _ (hφm 0 zero_D)
  have hπ' := hϖ _ (hφm s₁ hsb)
  have hcompl : ∀ z ∈ (H.W (φ 0))ᶜ, M.H s₁ z ∈ (H.W (φ s₁))ᶜ :=
    by
    obtain ⟨u, T, hW⟩ := H.track hst.diff (hst.dom hr0 hr)
    have hMk' := hMk.marked T hW
    intro z hz
    rw [← hW 0 zero_D] at hz
    rw [← hW s₁ hsb]; exact (hMk'.compl hsb z).2 hz
  obtain ⟨h, hh⟩ :=
    exists_isLift (hπ.based s) (hπ'.based s) (M.H s₁) hcompl (hMk.V s s₁ hsb)
  obtain ⟨-, g, hg, -, hhg⟩ := Moving.Sat.lift_facts H hr0 hr hst hMk hπ hπ' hh
  obtain ⟨h1, h2⟩ := h73 φ s₁ hst h0.1 M.mov hMk _ _ hπ hπ' s h hh x hx
  have hsub : Dk H.k ((Bδ * x) ^ CE) ⊆ ball 0 1 :=
    ball_subset_ball (sub_le_self _ (by positivity))
  exact
    ⟨fun u hu => ⟨h u, h1 hu, hh.eq u (hsub hu)⟩, fun u hu =>
      ⟨g u, h2 _ (hg.maps u (hsub hu)) (by rw [hhg u (hsub hu)]; exact hu),
        hg.eq u (hsub hu)⟩⟩

/-- two inverse lifts at the center agree -/
lemma lift_unique {c : ℂ} {Ys : Set ℂ} {α : ℂ} {Q I I' : ℂ → ℂ} {n : ℕ} (hQ : Based Ys α Q)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hav : ∀ u ∈ ball (0 : ℂ) 1, ∀ l, 1 ≤ l → l ≤ n → Q u ≠ (f c)^[l] 0)
    (h1 : ContinuousOn I (ball 0 1)) (h2 : MapsTo I (ball 0 1) (ball 0 1)) (h3 : I 0 = 0)
    (h4 : ∀ u ∈ ball (0 : ℂ) 1, (f c)^[n] (Q (I u)) = Q u) (hI' : InvLift c Q Q n ρ I') :
    EqOn I I' (ball 0 ρ) :=
  by
  have hs : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball hρ1
  have hp : IsPreconnected (ball (0 : ℂ) ρ) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hc := hQ.diff.continuousOn
  have h5 : EqOn (fun u => Q (I u)) (fun u => Q (I' u)) (ball 0 ρ) :=
    root_uniq hp (c := fun _ => c) continuousOn_const n
      (hc.comp (h1.mono hs) fun u hu => h2 (hs hu)) (hc.comp hI'.diff.continuousOn hI'.maps)
      (fun u hu => by rw [h4 u (hs hu), hI'.eq u hu])
      (fun u hu l l1 l2 => by rw [h4 u (hs hu)]; exact hav u (hs hu) l l1 l2) h0
      (by simp only [h3, hI'.zero])
  exact
    hQ.lift_uniq hp (h1.mono hs) hI'.diff.continuousOn (fun u hu => h2 (hs hu))
      (fun u hu => h5 hu) h0 (by rw [h3, hI'.zero])

end

end MLC.Transport

end PartC

section PartD

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb MLC.AMap MLC.SatRoot MLC.ArmWire MLC.ArcOrder MLC.LoopLength
open MLC.RecordWire (Boe)

/-! ## 5. The data at the center: Proposition 11.3 and Lemma 11.2(b) -/

/--
the lifted rays `u^±` and the inverse lift `I` in the disk `Q` at the vertex, as `lemma_12_4`
needs them
-/
structure CenterLift (n k : ℕ) (c : ℂ) (L C₁₇ ρ₀ : ℝ) (Q I : ℂ → ℂ) (r : Bool → ℝ → ℂ)
    (u : Bool → ℝ → ℂ) : Prop where
  I_cont : ContinuousOn I (ball 0 1)
  I_maps : MapsTo I (ball 0 1) (ball 0 1)
  I_zero : I 0 = 0
  I_eq : ∀ v ∈ ball (0 : ℂ) 1, (MLC.f c)^[n] (Q (I v)) = Q v
  inj : InjOn Q (ball 0 ρ₀)
  lift : ∀ σ d, Q (u σ d) = r σ d
  disk :
    ∀ σ d (x : ℝ),
      1 ≤ x →
        x < k / 2 →
          n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * x) ≤ d → u σ d ∈ ball (0 : ℂ) (1 - x / k)
  small :
    ∀ σ d (x : ℝ),
      0 < x →
        x ≤ 1 / 4 →
          n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * k * Real.log (2 / x)) ≤ d → ‖u σ d‖ ≤ x
  step : ∀ σ d, u σ (d + n) = I (u σ d)

theorem center_lift (hU : _root_.MLC.Cusp.Uniformization) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C₁₇ ps : ℝ,
      1 ≤ C₁₇ ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : ArmLoop.Rays C p,
                G.Input →
                  G.Portrait →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∀ Q : ℂ → ℂ,
                            _root_.MLC.Cusp.Univ G.Wᶜ Q →
                              Q 0 = G.β 1 1 →
                                ∀ Y : ℂ → ℂ → ℂ,
                                  (∀ z : ℂ, 1 < ‖z‖ → G.ψ z = Y z G.c) →
                                    ∃ I u,
                                      CenterLift G.n G.D.k G.c (LoopLength.Lp p) C₁₇
                                        (1 / (4 * C)) Q I
                                        (fun σ d => bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) G.c)
                                        u :=
  by
  obtain ⟨C₁₇, ps, h1, h2, H⟩ := ArmLoop.Rays.prop_11_3 hU hC
  refine ⟨C₁₇, ps, h1, h2, fun p hp G hI hP a b hc hw Q hQ hQ0 Y hY => ?_⟩
  obtain ⟨ω, hω, hr⟩ := exists_rot G.pr_univ hQ (by rw [hQ0, G.pr_zero])
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (by rw [hω]; exact one_ne_zero)
  have hωi : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  have hσ : ∀ σ : Bool, ang a b σ = a ∨ ang a b σ = b := fun σ => by cases σ <;> simp [ang]
  have hland : ∀ σ : Bool, G.ψ (ArmLoop.ex (ang a b σ)) = G.β 1 1 := fun σ => by
    rcases hσ σ with h | h <;> rw [h]; exacts [hc.land_a, hc.land_b]
  have hend : ∀ (σ : Bool) (d : ℝ), ∃ u, G.IsEnd 0 (ang a b σ) ((2 : ℝ) ^ (-d)) u :=
    fun σ d => ArmLoop.Rays.exists_end (by rw [ArmLoop.ex_zero]; exact hland σ) _
  choose u hu using hend
  have hm : ∀ v ∈ ball (0 : ℂ) 1, ‖ω⁻¹ * v‖ < 1 := fun v hv => by
    rw [norm_mul, hωi, one_mul]; exact mem_ball_zero_iff.1 hv
  have hul : ∀ σ d, ‖u σ d‖ < 1 := fun σ d =>
    by
    obtain ⟨B, -, b2, -, -, e⟩ := hu σ d
    rw [e]; exact b2 _ (ArmLoop.Rays.ray_Hr (by positivity) _)
  have hn : ∀ v, ‖ω * v‖ = ‖v‖ := fun v => by rw [norm_mul, hω, one_mul]
  refine
    ⟨fun v => ω * G.D.R 1 (ω⁻¹ * v), fun σ d => ω * u σ d, ?_, fun v hv => ?_, ?_,
      fun v hv => ?_, ?_, fun σ d => ?_, fun σ d x h3 h4 h5 => ?_, fun σ d x h3 h4 h5 => ?_,
      fun σ d => ?_⟩
  · exact
      continuousOn_const.mul
        (ArmLoop.Rays.R_cont 1 |>.comp (by fun_prop) fun v hv =>
          mem_ball_zero_iff.2 (hm v hv))
  · rw [mem_ball_zero_iff, hn]; exact ArmLoop.Rays.R_lt 1 (hm v hv)
  · simp only [mul_zero]; rw [ArmLoop.Rays.R_zero, mul_zero]
  · rw [hr _ (ArmLoop.Rays.R_lt 1 (hm v hv))]
    refine (G.pr_R _ (hm v hv)).trans ?_
    rw [← hr _ (hm v hv), mul_inv_cancel_left₀ hω0]
  · exact G.inj_at_arm hC (Or.inr ⟨1, by norm_num, by simp⟩) hQ hQ0
  · obtain ⟨B, -, b2, b3, -, e⟩ := hu σ d
    rw [hr _ (hul σ d), e, b3 _ (ArmLoop.Rays.ray_Hr (by positivity) _), hY _ ?_, bp]
    rw [bp_norm]; exact Real.one_lt_exp_iff.2 (by positivity)
  · rw [mem_ball_zero_iff, hn]
    exact (H p hp G hI hP a b hc hw _ (hσ σ) d _ (hu σ d)).2.1 x h3 h4 h5
  · rw [hn]; exact (H p hp G hI hP a b hc hw _ (hσ σ) d _ (hu σ d)).2.2 x h3 h4 h5
  · rw [inv_mul_cancel_left₀ hω0]
    congr 1
    refine ArmLoop.Rays.IsEnd.unique (by positivity) (hu σ (d + G.n)) ?_
    have h3 := ArmLoop.Rays.lemma_11_2b hU hP (hland σ) (hu σ d)
    have e : (2 : ℝ) ^ (-(d + G.n)) = (2 : ℝ) ^ (-d) / 2 ^ G.n := by
      rw [eq_div_iff (by positivity), mul_comm]; exact two_pow_ray _ _
    rw [e]; exact h3

/-! ## 6. The transported curve for the actual rays -/

/-- the curve of `ContainB` over the center is a `Curve0` for the `Obj` -/
lemma curve0_of {C p : ℝ} {G : ArmLoop.Rays C p} {a b : ℝ} (hab : a < b) {l : ℕ}
    {J : ℝ → ℂ} {T : Set ℝ} (X : ContainB.CenterCurve G a b l J T) {O : Obj}
    (hc : O.ψ 0 = G.c) (hn : O.n = G.n) (hα : O.α 0 = G.β 1 1) {Y : ℂ → ℂ → ℂ}
    (hY : ∀ z : ℂ, 1 < ‖z‖ → G.ψ z = Y z G.c) :
    Curve0 O (fun t μ => bp Y 1 (a + t * (b - a)) (O.ψ μ))
      (fun σ d μ => bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) (O.ψ μ)) l J T :=
  by
  have hray :
    ∀ (σ : Bool) (d : ℝ),
      ContainB.rayPt G a b σ d = bp Y ((2 : ℝ) ^ (-d)) (ang a b σ) G.c :=
    fun σ d =>
    by
    have h1 :
      1 < ‖exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * (ang a b σ : ℂ) * I)‖ := by
      rw [bp_norm]; exact Real.one_lt_exp_iff.2 (by positivity)
    rw [ContainB.rayPt, bp, ← hY _ h1]; rfl
  refine
    ⟨X.cont, X.closed, X.fin, X.base, fun t ht hT => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩
  · rcases X.off t ht hT with ⟨θ, hθ, e⟩ | ⟨σ, d, hd, e⟩
    · have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      refine
        Or.inl
          ⟨(θ - a) / (b - a),
            ⟨div_nonneg (by linarith [hθ.1]) (by linarith),
              (div_le_one (by linarith)).2 (by linarith [hθ.2])⟩,
            ?_⟩
      have h1 : 1 < ‖exp (((1 : ℝ) : ℂ) + 2 * π * (θ : ℂ) * I)‖ := by
        rw [bp_norm]; exact Real.one_lt_exp_iff.2 one_pos
      rw [hc, hn, div_mul_cancel₀ _ hba, add_sub_cancel, bp, ← hY _ h1,
        ofReal_one];
      exact e
    · exact Or.inr ⟨σ, d, hd, by rw [hc, hn, ← hray]; exact e⟩
  · rw [hc, hn, hα]; exact X.on t ht
  · obtain ⟨σ, h⟩ := X.left t ht
    exact
      ⟨σ,
        h.mono fun s ⟨d, hd, e⟩ =>
          ⟨d, hd, by rw [hc, hn, ← hray]; exact e⟩⟩
  · obtain ⟨σ, h⟩ := X.right t ht
    exact
      ⟨σ,
        h.mono fun s ⟨d, hd, e⟩ =>
          ⟨d, hd, by rw [hc, hn, ← hray]; exact e⟩⟩

end MLC.Transport

end PartD

section PartE

open Set Filter Topology Metric Complex
open scoped ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb MLC.AMap MLC.SatRoot MLC.ArmWire MLC.ArcOrder MLC.Vertex MLC.SatConf MLC.SatAll
open MLC.RecordWire (Boe)

/-! ## 7. The component -/

/-- the structure `Moving.Sat` of a component, with the index `s` of the vertex of `D_1` -/
theorem exists_sat_center (F : CenterFacts) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ K₀ : Moving.Consts,
      ∀ {C₀ C₂ C : ℝ} {p : ℕ} (S : SatComp κ εF) (K : Config C₀) (th : ℤ → ℤ → ℝ)
        {D : Center.Data C₂} (Z : Short.Dyn D) (R : ArmLoop.Rays C p),
        Center113 S K th Z R →
          ∃ (H : Moving.Sat K₀) (s : ℤ),
            H.k = S.k ∧
              H.nm = S.nm ∧
                H.ψ = S.ψ ∧
                  H.W = SatRoot.W H.ψ (H.k * H.nm) ∧ H.W 0 = R.W ∧ H.V s 0 = R.β 1 1 :=
  by
  obtain ⟨C, hC, H⟩ :=
    exists_config F.schottky F.basin F.parabolic F.jordan F.cusp hκ hεF hFκ
  obtain ⟨K₀, H'⟩ :=
    MovSat.exists_movingSat F.schottky F.basin F.parabolic F.cusp F.unif F.gauss hκ hεF hFκ
      hC
  refine ⟨K₀, fun S K th D Z R X => ?_⟩
  obtain ⟨ν, ν', h1, -, h3⟩ := exists_ν S.core.two_le S.core.prim
  obtain ⟨E, s, a1, a2, a3, -, -, -, -, a8, -⟩ :=
    H S.ψp S.ψ S.nm S.k S.ξ S.V S.core ν ν' S.P h3 (S.rays ν h1)
  obtain ⟨T, b1, b2, b3, -, b5, b6, b7, -⟩ :=
    H' S.ψp S.ψ S.nm S.k S.ξ S.V S.core S.comp E s a1 a2 a3 a8
  obtain ⟨t, ht⟩ := X.v
  refine ⟨T, 1 + t - s, b1, b2, b3, by rw [b5, b1, b2, b3], ?_, ?_⟩
  · rw [b6, ArmLoop.Dyn.W, X.at_.w, range_w, range_w, a1, X.c]
  · rw [b7, a8, X.at_.v, ht]; congr 1; ring

/-- the largeness of `p` -/
theorem numbers (A : ℝ) :
    ∃ p₀ : ℕ,
      ∀ p : ℕ,
        p₀ ≤ p →
          A ≤ LoopLength.Bp p ∧
            LoopLength.Lp p ^ 2 ≤ LoopLength.Bp p ∧ 2 ≤ p ∧ 0 ≤ LoopLength.Lp p :=
  by
  have h1 : Tendsto (fun p : ℕ => LoopLength.Lp p) atTop atTop :=
    by
    unfold LoopLength.Lp
    exact
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun p : ℕ => √(LoopLength.Lp p)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  have h3 : ∀ᶠ x : ℝ in atTop, x ^ 4 ≤ Real.exp x :=
    by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).eventually_le_const one_pos
    filter_upwards [this] with x hx
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)] at hx
  obtain ⟨p₀, hp₀⟩ :=
    eventually_atTop.1
      ((h2.eventually h3).and
        ((h2.eventually (Real.tendsto_exp_atTop.eventually_ge_atTop A)).and
          ((eventually_ge_atTop 2).and (h1.eventually_ge_atTop 0))))
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hp₀ p hp
  refine ⟨a2, ?_, a3, a4⟩
  have e : √(LoopLength.Lp p) ^ 4 = LoopLength.Lp p ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt a4]
  rw [← e]; exact a1

/--
**The based disks and the inverse lifts** at all parameters, with the given lift at the center:
the hypotheses `DiskAt` of Lemma 12.4
-/
theorem disk_family {K : Moving.Consts} {H : Moving.Sat K} {Dm : Set ℂ} (_h0D : (0 : ℂ) ∈ Dm)
    {w : ℤ → ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {a b : ℝ} {s : ℤ} {N : ℕ} {ϖ : ℂ → ℤ → ℂ → ℂ}
    (hϖ : ∀ μ ∈ Dm, H.Disks μ (ϖ μ)) {c₇ c₈ δ A : ℝ} {ζ : ℂ} (h78 : c₈ ≤ c₇)
    (hPi : Pi c₈ ζ δ ⊆ Dm) (hA : 0 ≤ A)
    (h73 :
      A ≤ H.k →
        ∀ μ ∈ Moving.Sat.Pi c₇ ζ δ,
          ∀ a : ℝ,
            A ≤ a →
              ∀ ϖ : ℤ → ℂ → ℂ,
                H.Disks μ ϖ →
                  (∀ i, InjOn (ϖ i) (ball 0 (1 - a / H.k))) ∧
                    (∀ i j : ℤ,
                        ¬(H.nm : ℤ) ∣ j - i →
                          Disjoint (ϖ i '' ball 0 (1 - a / H.k))
                            (ϖ j '' ball 0 (1 - a / H.k))) ∧
                      (∀ i,
                          ∀ u ∈ ball (0 : ℂ) (1 - a / H.k),
                            ∀ l, 1 ≤ l → l ≤ H.k * H.nm → ϖ i u ≠ (f (H.ψ μ))^[l] 0) ∧
                        ∀ i,
                          ∃ I,
                            Moving.InvLift (H.ψ μ) (ϖ i) (ϖ i) (H.k * H.nm) (1 - a / H.k)
                                I ∧
                              ∀ u ∈ ball (0 : ℂ) (1 - a / H.k),
                                ‖I u‖ ≤ (1 - c₇ * δ ^ 2 / (2 * H.k)) * ‖u‖)
    {I₀ : ℂ → ℂ} (i1 : ContinuousOn I₀ (ball 0 1)) (i2 : MapsTo I₀ (ball 0 1) (ball 0 1))
    (i3 : I₀ 0 = 0)
    (i4 : ∀ u ∈ ball (0 : ℂ) 1, (f (H.ψ 0))^[H.k * H.nm] (ϖ 0 s (I₀ u)) = ϖ 0 s u)
    (hav : ∀ l : ℕ, (f (H.ψ 0))^[l] 0 ∈ H.W 0) :
    ∃ Is : ℂ → ℂ → ℂ,
      Is 0 = I₀ ∧
        (A ≤ H.k →
          ∀ μ ∈ Pi c₈ ζ δ,
            DiskAt (obj H w Y a b s N) μ (ϖ μ s) (Is μ) A (1 - c₈ * δ ^ 2 / (2 * H.k))) :=
  by
  have hPi' : Pi c₈ ζ δ ⊆ Moving.Sat.Pi c₇ ζ δ :=
    union_subset_union_right _ (ball_subset_ball (by gcongr))
  have key :
    ∀ μ,
      ∃ I : ℂ → ℂ,
        (μ = 0 → I = I₀) ∧
          (A ≤ H.k →
            μ ∈ Pi c₈ ζ δ →
              DiskAt (obj H w Y a b s N) μ (ϖ μ s) I A (1 - c₈ * δ ^ 2 / (2 * H.k))) :=
    fun μ => by
    by_cases hk : A ≤ H.k ∧ μ ∈ Pi c₈ ζ δ
    · have hμ := hϖ μ (hPi hk.2)
      obtain ⟨a1, -, a3, a4⟩ := h73 hk.1 μ (hPi' hk.2) A le_rfl _ hμ
      obtain ⟨I, b1, b2⟩ := a4 s
      have b3 :
        ∀ u ∈ ball (0 : ℂ) (1 - A / H.k), ‖I u‖ ≤ (1 - c₈ * δ ^ 2 / (2 * H.k)) * ‖u‖ :=
        fun u hu => (b2 u hu).trans (by gcongr)
      by_cases h0 : μ = 0
      · subst h0
        refine ⟨I₀, fun _ => rfl, fun _ _ => ?_⟩
        have hsub : ball (0 : ℂ) (1 - A / H.k) ⊆ ball 0 1 :=
          ball_subset_ball (sub_le_self _ (by positivity))
        have he : EqOn I₀ I (ball 0 (1 - A / H.k)) :=
          by
          rcases le_or_gt (1 - A / (H.k : ℝ)) 0 with h | h
          · rw [ball_eq_empty.2 h]; exact eqOn_empty _ _
          · exact
              lift_unique (hμ.based s) h (sub_le_self _ (by positivity))
                (fun u hu l _ _ e => (hμ.based s).maps u hu (by rw [e]; exact hav l)) i1 i2
                i3 i4 b1
        exact
          obj_diskAt hμ (a1 s) (a3 s) (i1.mono hsub) (fun u hu => i4 u (hsub hu))
            fun u hu => by rw [he hu]; exact b3 u hu
      · exact
          ⟨I, fun h => absurd h h0, fun _ _ =>
            obj_diskAt hμ (a1 s) (a3 s) b1.diff.continuousOn b1.eq b3⟩
    · exact ⟨I₀, fun _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose Is hIs using key
  exact ⟨Is, (hIs 0).1 rfl, fun h μ hμ => (hIs μ).2 h hμ⟩

end MLC.Transport

end PartE

section PartF

open Set Filter Topology Metric Complex
open scoped ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb MLC.AMap MLC.SatRoot MLC.ArmWire MLC.ArcOrder MLC.Vertex MLC.SatConf MLC.SatAll
open MLC.RecordWire (Boe)

/-! ## 8. The assembly -/

/-- the vertices lie in no basin of the attracting cycle -/
lemma vertex_out {K : Moving.Consts} (H : Moving.Sat K) {μ : ℂ} (hμ : ‖μ‖ < 1)
    {Φ : ℕ → ℂ → ℂ} (C : Coords (H.ψ μ) (H.k * H.nm) μ Φ) (s : ℤ) :
    ∀ i < H.k * H.nm, ∀ b ∈ ball (0 : ℂ) 1, Φ i b ≠ H.V s μ := fun i hi b hb e =>
  by
  have hμD : μ ∈ Moving.Sat.Dom K :=
    ⟨by have := K.c₉_pos; linarith, fun h => by
      rw [h, norm_one] at hμ
      exact lt_irrefl _ hμ⟩
  have h2 : ∀ m : ℕ, (f (H.ψ μ))^[m] (H.V s μ) = H.V (s + m) μ := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, H.V_dyn _ μ (Moving.Sat.mem_ball_of hμD)];
      push_cast; rw [add_assoc]
  have hn := H.n_pos
  obtain ⟨b', hb', -, h1⟩ := coords_iter C hn hμ hi hb (H.k * H.nm - i)
  rw [Nat.add_sub_cancel' hi.le, Nat.mod_self, e, h2] at h1
  have nb := C.nb hn hμ
  have h3 : (f (H.ψ μ))^[H.k * H.nm] (Φ 0 b') = Φ 0 b' :=
    by
    rw [← h1, ← h2, ← Function.iterate_add_apply, h2, h2]
    exact congrFun (Center.Data.per_congr H.V_per ⟨H.k, by push_cast; ring⟩) μ
  rw [nb.eqn b' hb'] at h3
  have h4 := Bl_fix hμ (mem_ball_zero_iff.1 hb') (nb.inj (Bl_mem hμ hb') hb' h3)
  refine H.V_notMem hμD (s + (H.k * H.nm - i : ℕ)) ?_
  rw [sat_W_eq H hμ C, h1, h4]; exact ⟨0, hn, rfl⟩

/-- the numbers of Section 12: `εₛ = ε'/(16 N²)` -/
lemma eps_facts {ε' c₈ δ : ℝ} {N : ℕ} (hε : 0 < ε') (hε1 : ε' ≤ 1) (hc : 0 < c₈)
    (hc1 : c₈ ≤ 1 / 8) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) (h : 1 / (c₈ * δ) ≤ N) :
    0 < ε' / (16 * (N : ℝ) ^ 2) ∧
      ε' / (16 * (N : ℝ) ^ 2) ≤ ε' / 16 ∧
        ε' / (16 * (N : ℝ) ^ 2) ≤ c₈ * δ ^ 2 ∧ ε' / (16 * (N : ℝ) ^ 2) < δ :=
  by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  have h1 : ε' / (16 * (N : ℝ) ^ 2) ≤ c₈ * δ ^ 2 :=
    by
    rw [div_le_iff₀ (by positivity)] at h ⊢
    have h2 : 1 ≤ (N * (c₈ * δ)) ^ 2 := one_le_pow₀ h
    have h3 : (N * (c₈ * δ)) ^ 2 ≤ N ^ 2 * (c₈ * δ ^ 2) := by
      calc
        _ = N ^ 2 * (c₈ * δ ^ 2) * c₈ := by ring
        _ ≤ N ^ 2 * (c₈ * δ ^ 2) * 1 := by gcongr; linarith
        _ = _ := mul_one _
    nlinarith
  refine ⟨by positivity, ?_, h1, h1.trans_lt ?_⟩
  · exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  · nlinarith [mul_pos hc hδ]

/-- the number of steps and the dilatation -/
lemma dil_bound {ε' ρ₃ : ℝ} {N m : ℕ} (hε : 0 < ε') (hε1 : ε' ≤ 1) (hρ : 0 < ρ₃)
    (hN : 1 ≤ N)
    (hm : (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / (ε' / (16 * (N : ℝ) ^ 2))))) :
    (3 : ℝ) ^ (m + 2) ≤
      (3 : ℝ) ^ ((3 + 8 / ρ₃ * (Real.log (256 / ε') + 2)) * (1 + Real.log N)) :=
  by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hE : 0 ≤ Real.log (256 / ε') := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have e :
    Real.log (16 / (ε' / (16 * (N : ℝ) ^ 2))) = Real.log (256 / ε') + 2 * Real.log N := by
    rw [show 16 / (ε' / (16 * (N : ℝ) ^ 2)) = 256 / ε' * (N : ℝ) ^ 2 by field_simp; norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow];
    push_cast; ring
  rw [e, max_eq_right (by positivity)] at hm
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  have h8 : 0 ≤ 8 / ρ₃ := by positivity
  nlinarith [mul_nonneg h8 (mul_nonneg hE hl), mul_nonneg h8 hl]

/-- `K_c` is connected over the component: `G_c(0) = 0` -/
lemma Gr_zero_of_bounds {c : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ∀ j : ℕ, 2 ≤ j → Gr c 0 < ((2 : ℝ) ^ (j * n))⁻¹) : Gr c 0 = 0 :=
  by
  refine le_antisymm ?_ (Gr_nonneg c 0)
  have h1 : Tendsto (fun j : ℕ => ((1 / 2 : ℝ)) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ge_of_tendsto h1 (eventually_atTop.2 ⟨2, fun j hj => (h j hj).le.trans ?_⟩)
  rw [one_div, inv_pow]
  exact
    inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right j hn))

/-- the point `r ζ` lies in `Π` -/
lemma ray_mem_Pi {c₈ δ r : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hδ : δ ≤ ‖1 - ζ‖) (hδ0 : 0 < δ) (h0 : 0 ≤ r)
    (h1 : r < 1) : (r : ℂ) * ζ ∈ Pi c₈ ζ δ := by
  have e : ‖(r : ℂ) * ζ‖ = r := by rw [norm_mul, hζ, norm_real, Real.norm_of_nonneg h0, mul_one]
  refine Or.inl ⟨by rw [e]; exact h1, ?_⟩
  have h2 : 1 - r ≤ ‖1 - (r : ℂ) * ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * ζ)
    rwa [norm_one, e] at this
  have h3 : ‖1 - ζ‖ ≤ ‖1 - (r : ℂ) * ζ‖ + (1 - r) := by
    calc _ = ‖(1 - (r : ℂ) * ζ) - ((1 - r : ℝ) : ℂ) * ζ‖ := by congr 1; push_cast; ring
      _ ≤ _ := norm_sub_le _ _
      _ = _ := by rw [norm_mul, hζ, norm_real, Real.norm_of_nonneg (by linarith), mul_one]
  linarith
private lemma motionDomains (K : Moving.Consts) {ζ : ℂ} {ε : ℝ}
    (hζ : ‖ζ‖ = 1) (hε : 0 < ε) (hε₁ : ε ≤ K.c₉) (hεζ : ε ≤ ‖1 - ζ‖) :
    (∀ μ ∈ ball (0 : ℂ) 1 ∪ ball ζ ε, ‖μ‖ < 1 + ε) ∧
      (ball (0 : ℂ) 1 ∪ ball ζ ε ⊆ ball 0 (1 + K.c₉)) ∧
      (ball ζ ε ⊆ Moving.Sat.Dom K) ∧
      (ball (0 : ℂ) 1 ∪ ball ζ ε ⊆ Moving.Sat.Dom K) := by
  have hnorm : ∀ μ ∈ ball (0 : ℂ) 1 ∪ ball ζ ε, ‖μ‖ < 1 + ε := by
    intro μ hμ
    rcases hμ with h | h
    · rw [mem_ball_zero_iff] at h
      linarith only [h, hε]
    · rw [mem_ball_iff_norm] at h
      calc
        ‖μ‖ = ‖(μ - ζ) + ζ‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ < _ := by rw [hζ]; linarith only [h]
  have hDm : ball (0 : ℂ) 1 ∪ ball ζ ε ⊆ ball 0 (1 + K.c₉) := by
    intro μ hμ
    rw [mem_ball_zero_iff]
    exact (hnorm μ hμ).trans_le (add_le_add_right hε₁ 1)
  have hbD : ball ζ ε ⊆ Moving.Sat.Dom K := by
    intro μ hμ
    refine ⟨mem_ball_zero_iff.1 (hDm (Or.inr hμ)), ?_⟩
    intro h
    rw [h, mem_ball_iff_norm] at hμ
    exact (not_lt_of_ge hεζ) hμ
  refine ⟨hnorm, hDm, hbD, union_subset (fun μ hμ => ?_) hbD⟩
  refine ⟨mem_ball_zero_iff.1 (hDm (Or.inl hμ)), ?_⟩
  intro h
  rw [h, mem_ball_zero_iff, norm_one] at hμ
  exact (lt_irrefl 1) hμ

private lemma lastStep_mem_Pi {c₈ δ εₛ : ℝ} {ζ s' : ℂ} (hζ : ‖ζ‖ = 1)
    (hεₛ : 0 < εₛ) (hεₛc : εₛ ≤ c₈ * δ ^ 2) (hs' : s' ∈ ball (0 : ℂ) (1 / 2)) :
    lastStep ζ εₛ s' ∈ Pi c₈ ζ δ := by
    refine Or.inr (mem_ball_iff_norm.2 ?_)
    rw [mem_ball_zero_iff] at hs'
    have e : lastStep ζ εₛ s' - ζ = -(((εₛ / 16 : ℝ) : ℂ) * ζ) + ((εₛ / 2 : ℝ) : ℂ) * s' :=
        by rw [lastStep]; push_cast; ring
    rw [e]
    calc _ ≤ ‖-(((εₛ / 16 : ℝ) : ℂ) * ζ)‖ + ‖((εₛ / 2 : ℝ) : ℂ) * s'‖ := norm_add_le _ _
      _ < c₈ * δ ^ 2 := by
        rw [norm_neg, norm_mul, norm_mul, hζ, norm_real, norm_real, Real.norm_of_nonneg (by
            positivity), Real.norm_of_nonneg (by positivity)]
        nlinarith only [hεₛ, hεₛc, hs', mul_lt_mul_of_pos_left hs' (half_pos hεₛ)]

private lemma exists_lastStep_preimage {εₛ : ℝ} {ζ μ : ℂ} (hζ : ‖ζ‖ = 1)
    (hεₛ : 0 < εₛ) (hμ : ‖μ - ζ‖ < εₛ / 16) :
    ∃ t : ℂ, ‖t‖ ≤ 1 / 4 ∧ lastStep ζ εₛ t = μ := by
  have hεₛc' : ((εₛ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : εₛ / 2 ≠ 0)
  refine ⟨(μ - ((1 - εₛ / 16 : ℝ) : ℂ) * ζ) / ((εₛ / 2 : ℝ) : ℂ), ?_,
      by rw [lastStep, mul_div_cancel₀ _ hεₛc']; ring⟩
  rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc _ = ‖(μ - ζ) + ((εₛ / 16 : ℝ) : ℂ) * ζ‖ := by congr 1; push_cast; ring
    _ ≤ ‖μ - ζ‖ + ‖((εₛ / 16 : ℝ) : ℂ) * ζ‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, hζ, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith only [hμ]

private lemma logarithm_epsilon_bound {ε' T B : ℝ} {N : ℕ} (hε' : 0 < ε')
    (hN1 : 1 ≤ N) (hB : 0 ≤ B) (hT : T = B + 1 + Real.log N)
    (h1 : Real.log (512 / ε') ≤ T) :
    Real.log (32 / (ε' / (16 * (N : ℝ) ^ 2))) ≤ 3 * T := by
  have hlN := Real.log_natCast_nonneg N
  have e : Real.log (32 / (ε' / (16 * (N : ℝ) ^ 2))) = Real.log (512 / ε') + 2 * Real.log N := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [show 32 / (ε' / (16 * (N : ℝ) ^ 2)) = 512 / ε' * (N : ℝ)
        ^ 2 by field_simp; norm_num, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]; push_cast; ring
  rw [e]; linarith only [hT, hB, hlN, h1]

private lemma satellite_log_nonneg {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ Real.log (256 / ε) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hε]
  linarith only [hε1]

private lemma satellite_power_le {B k : ℝ} {E : ℕ} (hB : 2 ≤ B)
    (hk : B ^ (E + 28) ≤ k) : B ^ E ≤ k :=
  (pow_le_pow_right₀ (by linarith only [hB]) (by omega)).trans hk

private lemma expanded_orbit_bound {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    N * n + (N + 2) * n ≤ 4 * N * n := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right n (by omega)

private lemma transport_scale_bounds {C : ℝ} (hC : 1 ≤ C) :
    0 < 1 / (4 * C) ∧ 1 / (4 * C) ≤ 1 := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hden : 0 < 4 * C := mul_pos (by norm_num) hC0
  exact ⟨div_pos one_pos hden, (div_le_one hden).2 (by linarith only [hC])⟩

private lemma inner_radial_point {ζ : ℂ} {ε : ℝ} (hζ : ‖ζ‖ = 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖((1 - ε / 16 : ℝ) : ℂ) * ζ‖ < 1 := by
  have h : 0 ≤ 1 - ε / 16 := by linarith only [hε₁]
  rw [norm_mul, hζ, norm_real, Real.norm_of_nonneg h, mul_one]
  linarith only [hε]

private lemma choose_satellite_disks {K : Moving.Consts} (H : Moving.Sat K)
    (hU : Moving.Uniformization) :
    ∃ ϖ : ℂ → ℤ → ℂ → ℂ, ∀ μ ∈ Moving.Sat.Dom K, H.Disks μ (ϖ μ) := by
  have hdisk : ∀ μ, ∃ ϖ, μ ∈ Moving.Sat.Dom K → H.Disks μ ϖ := fun μ => by
    by_cases h : μ ∈ Moving.Sat.Dom K
    · obtain ⟨ϖ, h'⟩ := H.exists_disks hU h
      exact ⟨ϖ, fun _ => h'⟩
    · exact ⟨fun _ => id, fun h' => absurd h' h⟩
  choose ϖ hϖ using hdisk
  exact ⟨ϖ, hϖ⟩

private lemma labeled_critical_orbit {O : Obj} {Dm : Set ℂ} {N : ℕ}
    (B : Basic O Dm N) (h0D : (0 : ℂ) ∈ Dm) (hw0 : O.w 0 0 = 0) (l : ℕ) :
    (f (O.ψ 0))^[l] 0 = O.w l 0 := by
  have heq := B.w_iter 0 l h0D
  rwa [zero_add, hw0] at heq

private lemma radial_mark_bound {K : Moving.Consts} {H : Moving.Sat K} {Dm : Set ℂ}
    {w : ℤ → ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {a b κ εₛ : ℝ} {ζ : ℂ} {s : ℤ} {N : ℕ}
    (L : Labels H Dm w) (hB : Vertex.BasinFact) (hD : ball (0 : ℂ) 1 ⊆ Dm) (hκ : 0 < κ)
    (hcomp : Comp κ H.ψ (H.k * H.nm)) (hHW : H.W = SatRoot.W H.ψ (H.k * H.nm))
    (hw0 : w 0 0 = 0) (hN : 1 ≤ N) (hζ : ‖ζ‖ = 1) (hεₛ : 0 < εₛ)
    (hεₛ₁ : εₛ ≤ 1 / 2) :
    εₛ ^ (40 : ℝ) * rad (obj H w Y a b s N) (H.k * H.nm) (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)
      ≤ rad (obj H w Y a b s N) (N * (H.k * H.nm)) (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) := by
  have hμs := inner_radial_point hζ hεₛ (hεₛ₁.trans (by norm_num))
  obtain ⟨Φ, hΦ, -⟩ := L.coords hB hD hκ hcomp hHW hw0 hμs
  refine hmarks_of (O := obj H w Y a b s N) H.n_pos hζ hεₛ hεₛ₁
    (Nat.le_mul_of_pos_left _ hN) hΦ fun i hi b' hb' => ?_
  have heq := vertex_out H hμs hΦ s i hi b' hb'
  change _ ≠ H.V (0 + s) _
  rwa [zero_add]

private lemma loop_length_bounds (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 ≤ LoopLength.Bd p δ ∧ LoopLength.Bp p ≤ LoopLength.Bd p δ ∧ 1 / δ ≤ LoopLength.Bd p δ := by
  have hBp := LoopLength.one_le_Bp p
  have h1δ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith only [hδ1]
  simp only [LoopLength.Bd]
  exact ⟨by linarith only [hBp, h1δ], by linarith only [h1δ], by linarith only [hBp]⟩

private lemma exclude_critical_orbit_on_radius {K : Moving.Consts} {H : Moving.Sat K}
    {Dm : Set ℂ} {w : ℤ → ℂ → ℂ} {ϖ : ℂ → ℤ → ℂ → ℂ} {κ Bδ : ℝ}
    {CE : ℕ} {ζ : ℂ} {s : ℤ} (L : Labels H Dm w)
    (hB : Vertex.BasinFact) (hD : ball (0 : ℂ) 1 ⊆ Dm) (hκ : 0 < κ)
    (hcomp : Comp κ H.ψ (H.k * H.nm)) (hHW : H.W = SatRoot.W H.ψ (H.k * H.nm))
    (hw0 : w 0 0 = 0) (hζ : ‖ζ‖ = 1) (hBδ2 : 2 ≤ Bδ)
    (hscale : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∃ A₀ : ℝ, 1 ≤ A₀ ∧ A₀ ≤ Bδ ^ CE ∧ H.Scale ((r : ℂ) * ζ) A₀)
    (hϖ : ∀ μ ∈ ball (0 : ℂ) 1, H.Disks μ (ϖ μ))
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (x : ℝ)
    (hx : Bδ ^ (CE + 28) * (1 + Real.log (2 / (1 - r))) ^ 2 ≤ x) (hxk : x < H.k)
    (v : ℂ) (hv : v ∈ Dk H.k x) (j : ℕ) :
    ϖ ((r : ℂ) * ζ) s v ≠ (f (H.ψ ((r : ℂ) * ζ)))^[j] 0 := by
  have e : ‖(r : ℂ) * ζ‖ = r := by rw [norm_mul, hζ, norm_real, Real.norm_of_nonneg h0, mul_one]
  have hr : ‖(r : ℂ) * ζ‖ < 1 := by rwa [e]
  obtain ⟨Φ, hΦ, -⟩ := L.coords hB hD hκ hcomp hHW hw0 hr
  exact lemma_12_2_sat CE H hr hBδ2 (hscale r h0 h1) hΦ
    (by rwa [e]) hxk (hϖ _ (mem_ball_zero_iff.2 hr)) s hv j

/-- **[Jas26b, Sections 12.1 to 12.3] for the actual satellite components**: the hypothesis
`Motion123` of `MLC/ContainB.lean`. -/
theorem motion123 (F : CenterFacts) (hS : Transport.Slodkowski) (hExt : Centers.MotionExt)
    (hQC : QcComp) (hU : Moving.Uniformization) (hQ : Moving.MotionQI) (hMod : Moving.MotionModulus)
    (hDi : Moving.Displacement) {Y : ℂ → ℂ → ℂ} (hY : Boe Y) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ)
        (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) : ContainB.Motion123 κ εF := by
  intro C₀ C₂ C hC
  obtain ⟨K₀, HK⟩ := exists_sat_center F hκ hεF hFκ
  obtain ⟨rs, c₇, CE, ⟨hrs0, hrs⟩, ⟨hc70, hc7⟩, hCE, H73⟩ := Moving.Sat.lemma_7_3 (slodkowski_mov
      hS) F.schottky hU hQ hMod hDi K₀
  obtain ⟨c₇', hc70', -, H71⟩ := Moving.Sat.eq_7_1 K₀
  obtain ⟨εA, cs, hεA, -, -, -, H4⟩ := section_4 F.cusp F.gauss hκ
  obtain ⟨ρΔ, hρΔ, -, H123⟩ := section_12_3 F.schottky hS (motionQc_of_ext hExt) hQC (2 * C)
      (by linarith only [hC])
  obtain ⟨C₁₇, ps, hC₁₇, hps, Hcen⟩ := center_lift F.unif hC
  have hc9 := K₀.c₉_le
  have hc9' := K₀.c₉_pos
  set c₈ := min c₇ c₇' with hc₈d
  have hc₈ : 0 < c₈ := lt_min hc70 hc70'
  have hc₈8 : c₈ ≤ 1 / 8 := (min_le_left _ _).trans (by linarith only [hc7, hc9])
  set ρ₃ := min ρΔ (rs / 4) with hρ₃d
  have hρ₃ : 0 < ρ₃ := lt_min hρΔ (div_pos hrs0 (by norm_num))
  obtain ⟨hρ₀, hρ₀₁⟩ := transport_scale_bounds hC
  obtain ⟨C₂₁, T₀, H124⟩ := lemma_12_4 F.schottky hS CE (CE + 28) hCE (C₁₇ := C₁₇) (c₈ := c₈)
      (rs := rs) (ρ₃ := ρ₃) (ρ₀ := 1 / (4 * C)) (Cm := 40)
      (by linarith only [hC₁₇]) hc₈ (by linarith only [hc₈8])
      hrs0 hrs hρ₃
    (min_le_right _ _) hρ₀ hρ₀₁ (by norm_num)
  set ε' := min εA K₀.c₉ with hε'd
  have hε' : 0 < ε' := lt_min hεA hc9'
  have hε'1 : ε' ≤ 1 := (min_le_right _ _).trans (by linarith only [hc9])
  have hE0 := satellite_log_nonneg hε' hε'1
  obtain ⟨p₀, hp₀⟩ := numbers (max T₀ (Real.log (512 / ε')))
  refine ⟨C₂₁, c₈, ε', 3 + 8 / ρ₃ * (Real.log (256 / ε') + 2), max p₀ ⌈ps⌉₊, hc₈, hε',
      by positivity, fun p hp S _ hkp K th D Z R X a b hc hw δ ζ hδp hδ1 hζ hζδ N hTN hlN hcN μ hμ
      _ => ?_⟩
  obtain ⟨n1, n2, n3, n4⟩ := hp₀ p ((le_max_left _ _).trans hp)
  have hpp : ps ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hδ : 0 < δ := (by positivity : (0 : ℝ) < 1 / p).trans_le hδp
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hεₛ, hεₛ16, hεₛc, hεₛδ⟩ := eps_facts hε' hε'1 hc₈ hc₈8 hδ hδ1 hN1 hcN
  set εₛ := ε' / (16 * (N : ℝ) ^ 2) with hεₛd
  have hεₛ1 : εₛ ≤ 1 := by linarith only [hεₛ16, hε'1]
  -- the component
  obtain ⟨H, s, e1, e2, e3, hHW, hHW0, hHV⟩ := HK S K th Z R X
  have hcomp : Comp κ H.ψ (H.k * H.nm) := by rw [e1, e2, e3]; exact S.comp
  have hn := H.n_pos
  have hRk : R.D.k = H.k := by rw [X.at_.k, X.k, e1]
  have hRn : R.n = H.k * H.nm := by rw [X.at_.n, X.k, X.nm, e1, e2]
  have hRc : R.c = H.ψ 0 := by rw [X.at_.c, X.c, e3]
  set Dm := ball (0 : ℂ) 1 ∪ ball ζ εₛ with hDmd
  have hD : ball (0 : ℂ) 1 ⊆ Dm := subset_union_left
  have hε9 : ε' ≤ K₀.c₉ := min_le_right _ _
  have hεₛ9 : εₛ ≤ K₀.c₉ := hεₛ16.trans
    ((div_le_self hε'.le (by norm_num)).trans hε9)
  obtain ⟨hnorm, hDm, hbD, hDD⟩ := motionDomains K₀ hζ hεₛ hεₛ9 (hεₛδ.le.trans hζδ)
  -- the labels
  have h00 : (0 : ℂ) ∈ H.W 0 := by rw [hHW0]; exact ⟨0, by rw [X.at_.w]; exact K.w_zero⟩
  obtain ⟨w, L, hw0⟩ := exists_labels H hζ hεₛ hεₛ1 hbD h00
  have h0D : (0 : ℂ) ∈ Dm := hD zero_D
  have hwR : ∀ i, w i 0 = R.w i := fun i => by
    refine lab_ext H (μ := 0) (u := fun i => w i 0) (v := R.w) (fun i => L.dyn i 0 h0D)
        (fun i => ?_) (fun i => by rw [L.per]) (fun i => ?_) (by rw [hw0, X.at_.w, K.w_zero]) i
    · rw [← hRc]; exact (R.w_succ i).symm
    · rw [R.w_eq, ← hRn]; exact ⟨1, by simp⟩
  -- the critical orbit
  have horb0 : ∀ μ ∈ Dm, Gr (H.ψ μ) 0 < ((2 : ℝ) ^ (4 * N * (H.k * H.nm)))⁻¹ ∧ (μ ≠ 0 → InjOn (fun
      i : ℕ => (f (H.ψ μ))^[i] 0) (Iic (4 * N * (H.k * H.nm)))) := fun μ hμ => by
    have h1 : ‖μ‖ < 1 + εA / ((4 * N : ℕ) : ℝ) ^ 2 := by
      refine (hnorm μ hμ).trans_le ?_
      have h2 : εₛ ≤ εA / ((4 * N : ℕ) : ℝ) ^ 2 := by
        rw [hεₛd]; push_cast; rw [mul_pow]; norm_num
        gcongr; exact min_le_left _ _
      exact add_le_add_right h2 1
    obtain ⟨a1, a2, -⟩ := (H4 H.ψ _ hcomp).1 (4 * N) μ (by omega) h1
    exact ⟨a1, a2⟩
  have hin : ∀ μ ∈ ball (0 : ℂ) 1, Gr (H.ψ μ) 0 = 0 := fun μ hμ =>
    Gr_zero_of_bounds hn fun j hj => ((H4 H.ψ _ hcomp).1 j μ hj (by
      rw [mem_ball_zero_iff] at hμ
      have hquot : 0 ≤ εA / (j : ℝ) ^ 2 := by positivity
      linarith only [hμ, hquot])).1
  -- the rays
  have hP := portrait X.at_ X.all (topo F.riemann F.index R)
  have A : Angs (H.k * H.nm) a b := ⟨hc.lt, hc.lt', by have := hP.fix 1 a hc.land_a; rwa [hRn]
      at this, by have := hP.fix 1 b hc.land_b; rwa [hRn] at this⟩
  have hYψ : ∀ z : ℂ, 1 < ‖z‖ → R.ψ z = Y z R.c := fun z hz => by
    have h1 : Gr K.c 0 = 0 := by rw [← X.at_.c, hRc]; exact hin 0 zero_D
    rw [X.at_.ext hz, X.at_.c]
    exact boettcher_unique X.at_.boett (boe_boettcher hY h1) hz
  set O := obj H w Y a b s N with hO
  have B : Basic O Dm N := obj_basic hY L hDm hN1 A (fun μ hμ => (horb0 μ hμ).1) fun μ hμ =>
      (horb0 μ hμ).2
  have Bo := obj_boett (w := w) (s := s) hY (H.ψ_diff.mono hDm) hN1 A hD (fun μ hμ => (horb0 μ
      hμ).1) hin
  rw [← hO] at Bo
  -- the disks
  obtain ⟨ϖ, hϖ⟩ := choose_satellite_disks H hU
  have h0E : (0 : ℂ) ∈ Moving.Sat.Dom K₀ := hDD h0D
  have hQ0 : ϖ 0 s 0 = R.β 1 1 := by rw [((hϖ 0 h0E).based s).zero, hHV]
  obtain ⟨I₀, u, CL⟩ := Hcen p hpp R X.input hP a b hc hw (ϖ 0 s)
      (by rw [← hHW0]; exact Based.univ ((hϖ 0 h0E).based s)) hQ0 Y hYψ
  rw [hRn, hRk, hRc] at CL
  set Bδ := LoopLength.Bd p δ with hBδ
  obtain ⟨hBδ2, hBpB, hδB⟩ := loop_length_bounds p hδ hδ1
  have hkp' : H.k ≤ p := by rw [e1]; exact hkp
  have H73' := H73 H p δ ζ (LoopLength.Bp p) Bδ n3 hkp' hδp hδ1 hζ hζδ rfl rfl
  have hPi7 : Pi c₈ ζ δ ⊆ Moving.Sat.Pi c₇ ζ δ := union_subset_union_right _ (ball_subset_ball (by
      have := min_le_left c₇ c₇'; gcongr))
  have hPiE : Pi c₈ ζ δ ⊆ Moving.Sat.Dom K₀ := fun μ hμ => by
    obtain ⟨b1, b2, -⟩ := H71 H ζ δ hζ hδ hδ1 hζδ μ (union_subset_union_right _ (ball_subset_ball
        (by have := min_le_right c₇ c₇'; gcongr)) hμ)
    exact ⟨by linarith only [b1, hc9'], fun h => by
      rw [h, sub_self, norm_zero] at b2
      linarith only [b2, hδ]⟩
  have hcrit (l : ℕ) : (f (H.ψ 0))^[l] 0 = w l 0 :=
    labeled_critical_orbit B h0D hw0 l
  obtain ⟨Is, hIs0, hDA⟩ := disk_family (w := w) (Y := Y) (a := a) (b := b) (s := s) (N := N)
      h0E hϖ (A := Bδ ^ CE) (min_le_left c₇ c₇') hPiE (by positivity) (fun h => (H73' h).1)
      CL.I_cont CL.I_maps CL.I_zero CL.I_eq
    fun l => by rw [hcrit, ← L.range 0 h0D]; exact ⟨_, rfl⟩
  rw [← hO] at hDA
  have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set T := Bδ + 1 + Real.log N with hT
  have hBT : Bδ ≤ T := by rw [hT]; linarith only [hlN]
  have hTB := hBpB.trans hBT
  have hOn : O.n = H.k * H.nm := rfl
  have hM : N * (H.k * H.nm) + (N + 2) * O.n ≤ 4 * N * O.n :=
    expanded_orbit_bound hN1 O.n
  have hz0 : ∀ i, 1 ≤ i → i ≤ O.n → ∃ j, O.z i 0 = O.w j 0 := fun i _ _ => ⟨i, hcrit i⟩
  have hlog : Real.log (32 / εₛ) ≤ 3 * T :=
    logarithm_epsilon_bound hε' hN1 (by linarith only [hBδ2]) hT
      (((le_max_right T₀ _).trans n1).trans hTB)
  have h112 (hk : Bδ ^ (CE + 28) ≤ O.k) :=
    exclude_critical_orbit_on_radius (s := s) (CE := CE) L F.basin hD hκ.1 hcomp hHW hw0 hζ hBδ2
      (fun r h0 h1 => by
        have hk' := satellite_power_le hBδ2 hk
        obtain ⟨A₀, b1, b2, b3⟩ :=
          (H73' hk').2.2 _ (hPi7 (ray_mem_Pi hζ hζδ hδ h0 h1))
        have hb : 0 ≤ LoopLength.Bp p := zero_le_one.trans (LoopLength.one_le_Bp p)
        exact ⟨A₀, (K₀.one_le_a₁.trans (le_max_left _ _)).trans b1,
          b2.trans (pow_le_pow_left₀ hb hBpB _), b3⟩)
      (fun μ hμ => hϖ μ (hDD (hD hμ)))
  have hmarks := radial_mark_bound (Y := Y) (a := a) (b := b) (s := s) L
    F.basin hD hκ.1 hcomp hHW hw0 hN1 hζ hεₛ (by linarith only [hεₛ16, hε'1])
  have h71 : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - c₈ * δ ^ 2 / O.k := fun μ hμ => by
    have h1 := (H71 H ζ δ hζ hδ hδ1 hζδ μ (union_subset_union_right _ (ball_subset_ball (by
        have := min_le_right c₇ c₇'; gcongr)) hμ)).2.2 s
    refine obj_h71 (mem_ball_zero_iff.2 (hPiE hμ).1) (le_trans ?_ h1)
    change c₈ * δ ^ 2 / (H.k : ℝ) ≤ _
    have := min_le_right c₇ c₇'
    gcongr
  have hρs : ball (0 : ℂ) (1 / (4 * C)) ⊆ ball 0 1 := ball_subset_ball hρ₀₁
  have hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ϖ 0 s (u σ d) = O.y σ d 0 :=
      fun σ d hd => by rw [CL.lift]; exact (ite_eq_left hd.2).symm
  obtain ⟨j, hj, hcap⟩ := H124 O Dm N B hN1 ζ δ εₛ Bδ (LoopLength.Lp p) T (N * (H.k * H.nm))
      (fun μ => ϖ μ s) Is u hζ hδ hδ1 hζδ hεₛ hεₛ1 hεₛc subset_rfl
    (((le_max_left _ _).trans n1).trans hTB) (by linarith only [hBδ2]) hBT
      (hδB.trans hBT) n4 (n2.trans hTB) hlog
        (Nat.le_mul_of_pos_left _ hN1)
    hM h71 (fun h => hDA h) (fun h => obj_eq74 L hDD hD hrs0 hrs
        (by linarith only [hBδ2]) (fun φ s₁ g1 g2 => (H73' h).2.1 φ s₁ g1 (hPi7 g2))
        fun μ hμ => hϖ μ (hDD hμ))
    (fun hk r hr0 hr1 x hx hxk v hv j => h112 hk r hr0 hr1 x hx hxk v hv (j + 1))
    ((hϖ 0 h0E).based s).diff (by change ϖ 0 s 0 = H.V (0 + s) 0; rw [zero_add]; exact ((hϖ 0
        h0E).based s).zero) CL.inj
    (fun v hv l _ _ e => ((hϖ 0 h0E).based s).maps v (hρs hv)
      (by rw [e]; change (f (H.ψ 0))^[l] 0 ∈ _; rw [hcrit, ← L.range 0 h0D]; exact ⟨_, rfl⟩))
    (by rw [hIs0]; exact CL.I_cont.mono hρs) (by rw [hIs0]; exact CL.I_maps.mono_left hρs)
        (by rw [hIs0]; exact CL.I_zero) (fun v hv => by rw [hIs0]; exact CL.I_eq v (hρs hv))
        hz0 hlift CL.disk CL.small (fun σ d _ => by rw [hIs0]; exact CL.step σ d) hmarks hTN
  -- Section 12.3
  have hj' : j ≤ N := by exact_mod_cast hj.trans hTN
  have hρ₃1 : ‖(ρ₃ : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, hζ, norm_real, Real.norm_of_nonneg hρ₃.le, mul_one]
    linarith only [min_le_right ρΔ (rs / 4), hrs]
  obtain ⟨Φ, hΦ, hΦ0⟩ := L.coords F.basin hD hκ.1 hcomp hHW hw0 hρ₃1
  set l := ⌈4 * LoopLength.Lp p ^ 2⌉₊ with hl
  have hℓM : (l + 1) * O.n ≤ N * (H.k * H.nm) :=
    Nat.mul_le_mul_right O.n (by omega)
  have hℓN := (Nat.add_le_add_right hℓM ((N + 2) * O.n)).trans hM
  have hq0 : 0 < c₈ * δ ^ 2 / (O.k : ℝ) := by
    have : (0 : ℝ) < O.k := by exact_mod_cast (by have := B.two_le; omega : 0 < O.k)
    positivity
  obtain ⟨m, hm, q, hq, Y', hh⟩ := H123 O Dm N B hN1 _ _ Bo l hℓN
      ζ εₛ ρ₃ hζ hεₛ hεₛ1 subset_rfl hin (hz0 1 le_rfl (by rw [hOn]; exact hn)) hρ₃ (min_le_left _
      _) Φ hΦ hΦ0
    (fun s' hs' => (h71 _ (lastStep_mem_Pi hζ hεₛ hεₛc hs')).trans_lt (sub_lt_self _ hq0))
    (N * (H.k * H.nm)) j hℓM hM hj' hcap
  -- the parameter
  obtain ⟨t, ht, rfl⟩ := exists_lastStep_preimage hζ hεₛ hμ
  obtain ⟨g1, g2, h, g3⟩ := hh t ht
  have hμD : lastStep ζ εₛ t ∈ Dm := by
    refine Or.inr (mem_ball_iff_norm.2 (hμ.trans ?_)); linarith only [hεₛ]
  refine ⟨3 ^ (m + 2), dil_bound hε' hε'1 hρ₃ hN1 hm, h, q, one_le_pow₀ (by norm_num), g3.qc,
      fun i i1 i2 => ?_, fun i i1 i2 => ?_, fun J₀ T' XJ K' hK' hKF hm' => ?_⟩
  · rw [← e3]; exact g3.marks i i1 (by rw [hOn, ← hRn]; exact i2)
  · have h1 := hq i (by rw [hOn, ← hRn]; exact i2)
    have e4 : O.W 0 = R.W := by
      change (Set.range fun i => w i 0) = _
      rw [L.range 0 h0D, hHW0]
    rw [e4] at h1
    have e5 : O.w i 0 = R.w i := hwR i
    rw [e5] at h1
    exact ball_subset_closedBall h1
  · have hC0 := curve0_of (O := O) hc.lt XJ hRc.symm (by rw [hOn, hRn])
      (by change H.V (0 + s) 0 = _; rw [zero_add, hHV]) hYψ
    have h1 := hC0.marked B.n_pos g3 g1 (fun s' hs' => Bo.κ_Gr s' hs' _ hμD) (B.Gr_v 0 hμD)
        g2 (K := K') (by rw [← e3] at hK'; exact hK') (by rw [hRn, ← e3] at hKF; exact hKF) hm'
    refine ⟨O.α (lastStep ζ εₛ t), fun b t' => Y' b (O.n * (t' + 1)) (lastStep ζ εₛ t), ?_⟩
    rw [hRn, ← e3]; exact h1

end MLC.Transport

end PartF
