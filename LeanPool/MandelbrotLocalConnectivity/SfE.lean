/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.UzA
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Blaschke products over the orbits of a group of automorphisms of the disk

`Act G ρ`: the group `G` acts on the unit disk by holomorphic maps, freely and with discrete
orbits. Let `bl ρ p z = ∏_g |T (g p) z|` be the product of the pseudohyperbolic distances of `z`
to the
points of the orbit of `p`. If there is an invariant bounded nonconstant holomorphic function, then:

* `Act.exists_B`: `bl ρ p` is the modulus of a holomorphic function `B`, whose zeros are the
  points of the orbit;
* `Act.symm`: `bl ρ p q = bl ρ q p`;
* `Act.exists_char`: `B (g z) = χ g * B z` with `|χ g| = 1`;
* **`Act.inj`**: if `B` is invariant (`χ = 1`), then it is injective modulo `G`;
* `Act.tendsto`: along a sequence `p k` the characters tend to `1`.

These are the classical facts on Green's function `-log bl`; only Mathlib and Tau Ceti are used.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Sf
open MLC.Uz

/-! ## 1. The Schwarz lemma and moduli -/

lemma T_comm (a z : ℂ) : ‖T a z‖ = ‖T z a‖ := by
  rw [T, T, norm_div, norm_div, norm_sub_rev]
  congr 1
  rw [← RCLike.norm_conj]; simp [mul_comm]

/-- **Schwarz-Pick** -/
lemma pick {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hm : MapsTo h (ball 0 1) (ball 0 1)) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖T (h a) (h z)‖ ≤ ‖T a z‖ :=
  by
  have hha : ‖h a‖ < 1 := mem_ball_zero_iff.1 (hm (mem_ball_zero_iff.2 ha))
  have m1 : MapsTo (T a) (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (T_mem ha (mem_ball_zero_iff.1 hw))
  have m2 : MapsTo (T (h a)) (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (T_mem hha (mem_ball_zero_iff.1 hw))
  have h1 :=
    norm_le_norm_of_mapsTo_ball (f := fun w => T (h a) (h (T a w))) (R := 1)
      ((T_diff hha).comp (hd.comp (T_diff ha) m1) (hm.comp m1))
      (fun w hw => ball_subset_closedBall (m2 (hm (m1 hw)))) (by simp only [T_zero, T_self])
      (z := T a z) (mem_ball_zero_iff.1 (m1 (mem_ball_zero_iff.2 hz)))
  simpa only [T_T ha hz] using h1

/-- division by a Blaschke factor -/
lemma div_factor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) {a : ℂ} (ha : ‖a‖ < 1) (h0 : f a = 0) :
    ∃ f₁ : ℂ → ℂ,
      DifferentiableOn ℂ f₁ (ball 0 1) ∧
        MapsTo f₁ (ball 0 1) (closedBall 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = T a z * f₁ z :=
  by
  have haD : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hd : DifferentiableOn ℂ (dslope f a) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds haD)).2 hf
  let f₁ : ℂ → ℂ := fun z => -(dslope f a z * (1 - (starRingEnd ℂ) a * z))
  have h1 : DifferentiableOn ℂ f₁ (ball 0 1) := (hd.mul (by fun_prop)).neg
  have h2 : ∀ z ∈ ball (0 : ℂ) 1, f z = T a z * f₁ z := fun z hz =>
    by
    have h3 := T_den ha (mem_ball_zero_iff.1 hz)
    have h4 : f z = (z - a) * dslope f a z := by have := sub_smul_dslope f a z; rw
            [h0, sub_zero, smul_eq_mul] at this; exact this.symm
    rw [h4, T, show f₁ z = -(dslope f a z * (1 - (starRingEnd ℂ) a * z)) from rfl,
      div_mul_eq_mul_div, eq_div_iff h3];
    ring
  have m1 : MapsTo (T a) (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (T_mem ha (mem_ball_zero_iff.1 hw))
  have h5 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ a → ‖f₁ z‖ ≤ 1 := fun z hz hza =>
    by
    have h6 :=
      norm_le_norm_of_mapsTo_ball (f := fun w => f (T a w)) (R := 1)
        (hf.comp (T_diff ha) m1) (hm.comp m1) (by simp only [T_zero, h0]) (z := T a z)
        (mem_ball_zero_iff.1 (m1 hz))
    simp only [T_T ha (mem_ball_zero_iff.1 hz)] at h6
    have h7 : 0 < ‖T a z‖ :=
      norm_pos_iff.2 fun h => hza (T_eq_zero ha (mem_ball_zero_iff.1 hz) h)
    rw [h2 z hz, norm_mul] at h6
    exact le_of_mul_le_mul_left (by rwa [mul_one]) h7
  refine ⟨f₁, h1, fun z hz => mem_closedBall_zero_iff.2 ?_, h2⟩
  by_cases hza : z = a
  · subst hza
    have h6 : Tendsto (fun w => ‖f₁ w‖) (𝓝[≠] z) (𝓝 ‖f₁ z‖) :=
      ((h1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).norm.tendsto).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto h6 ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with
      w hw hw' using h5 w hw' hw
  · exact h5 z hz hza

/-- a function with given zeros is at most the finite Blaschke product -/
lemma le_prod {ι : Type} (S : Finset ι) {a : ι → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (hai : Injective a) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h0 : ∀ i ∈ S, f (a i) = 0) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖f z‖ ≤ ∏ i ∈ S, ‖T (a i) z‖ := by
  classical
    induction S using Finset.induction_on generalizing f with
  | empty => simpa using hm (mem_ball_zero_iff.2 hz)
  | insert i S hi
    ih =>
    obtain ⟨f₁, h1, h2, h3⟩ := div_factor hf hm (ha i) (h0 i (Finset.mem_insert_self i S))
    rw [Finset.prod_insert hi, h3 z (mem_ball_zero_iff.2 hz), norm_mul]
    refine mul_le_mul_of_nonneg_left (ih h1 h2 fun j hj => ?_) (norm_nonneg _)
    have h4 := h0 j (Finset.mem_insert_of_mem hj)
    rw [h3 _ (mem_ball_zero_iff.2 (ha j))] at h4
    refine (mul_eq_zero.1 h4).resolve_left fun h => hi ?_
    rw [← hai (T_eq_zero (ha i) (ha j) h)]; exact hj

/-- if `|u| ≤ |v|` with equality at a point where `v ≠ 0`, then `u = c v` with `|c| = 1` -/
lemma const_ratio {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 1))
    (hv : DifferentiableOn ℂ v (ball 0 1)) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ ‖v z‖) {p : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1) (hvp : v p ≠ 0) (he : ‖u p‖ = ‖v p‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, u z = c * v z :=
  by
  have hD := isOpen_ball.mem_nhds hp
  have h1 : ∀ᶠ z in 𝓝 p, v z ≠ 0 := (hv.continuousOn.continuousAt hD).eventually_ne hvp
  have h2 : ∀ᶠ z in 𝓝 p, u z / v z = u p / v p :=
    by
    refine eventually_eq_of_isLocalMax_norm ?_ ?_
    · filter_upwards [h1, isOpen_ball.mem_nhds hp] with z h3 h4
      exact
        (hu.differentiableAt (isOpen_ball.mem_nhds h4)).div
          (hv.differentiableAt (isOpen_ball.mem_nhds h4)) h3
    · filter_upwards [h1, isOpen_ball.mem_nhds hp] with z h3 h4
      simp only [comp_apply, norm_div]
      rw [he, div_self (norm_ne_zero_iff.2 hvp)]
      exact div_le_one_of_le₀ (h z h4) (norm_nonneg _)
  refine ⟨u p / v p, by rw [norm_div, he, div_self (norm_ne_zero_iff.2 hvp)], ?_⟩
  refine
    (hu.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((hv.const_mul _).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hp ?_
  filter_upwards [h1, h2] with z h3 h4
  rw [← h4, div_mul_cancel₀ _ h3]

/-! ## 2. The products -/

/-- a free action on the disk by holomorphic maps with discrete orbits -/
structure Act (G : Type) [Group G] (ρ : G → ℂ → ℂ) : Prop where
  diff : ∀ g, DifferentiableOn ℂ (ρ g) (ball 0 1)
  maps : ∀ g, MapsTo (ρ g) (ball 0 1) (ball 0 1)
  one : ∀ z ∈ ball (0 : ℂ) 1, ρ 1 z = z
  mul : ∀ g h, ∀ z ∈ ball (0 : ℂ) 1, ρ (g * h) z = ρ g (ρ h z)
  free : ∀ g, ∀ z ∈ ball (0 : ℂ) 1, ρ g z = z → g = 1
  disc :
    ∀ p ∈ ball (0 : ℂ) 1,
      ∀ z ∈ ball (0 : ℂ) 1,
        (∀ g, ρ g p ≠ z) → ∃ r > 0, ball z r ⊆ ball 0 1 ∧ ∀ g, ρ g p ∉ ball z r

/-- the product of the pseudohyperbolic distances to the points of an orbit -/
noncomputable def bl {G : Type} (ρ : G → ℂ → ℂ) (p z : ℂ) : ℝ :=
  ⨅ S : Finset G, ∏ g ∈ S, ‖T (ρ g p) z‖

namespace Act
variable {G : Type} [Group G] {ρ : G → ℂ → ℂ} (A : Act G ρ)
include A

lemma lt (g : G) {z : ℂ} (hz : ‖z‖ < 1) : ‖ρ g z‖ < 1 :=
  mem_ball_zero_iff.1 (A.maps g (mem_ball_zero_iff.2 hz))

lemma inv_act (g : G) {z : ℂ} (hz : ‖z‖ < 1) : ρ g⁻¹ (ρ g z) = z := by
  rw [← A.mul _ _ z (mem_ball_zero_iff.2 hz), inv_mul_cancel, A.one z (mem_ball_zero_iff.2 hz)]

lemma orbit_inj {p : ℂ} (hp : ‖p‖ < 1) : Injective fun g => ρ g p := fun g h e => by
  have h1 : ρ (h⁻¹ * g) p = p := by
    rw [A.mul _ _ p (mem_ball_zero_iff.2 hp)]
    dsimp only at e; rw [e, A.inv_act h hp]
  exact (inv_mul_eq_one.1 (A.free _ p (mem_ball_zero_iff.2 hp) h1)).symm

/-- the action preserves the pseudohyperbolic distance -/
lemma isom (g : G) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖T (ρ g a) (ρ g z)‖ = ‖T a z‖ := by
  refine le_antisymm (pick (A.diff g) (A.maps g) ha hz) ?_
  have := pick (A.diff g⁻¹) (A.maps g⁻¹) (A.lt g ha) (A.lt g hz)
  rwa [A.inv_act g ha, A.inv_act g hz] at this

omit [Group G] A in
lemma bdd (p z : ℂ) : BddBelow (range fun S : Finset G => ∏ g ∈ S, ‖T (ρ g p) z‖) :=
  ⟨0, by rintro _ ⟨S, rfl⟩; exact Finset.prod_nonneg fun _ _ => norm_nonneg _⟩

omit [Group G] A in
lemma bl_le (p z : ℂ) (S : Finset G) : bl ρ p z ≤ ∏ g ∈ S, ‖T (ρ g p) z‖ := ciInf_le (bdd p z) S

omit [Group G] A in
lemma bl_nonneg (p z : ℂ) : 0 ≤ bl ρ p z :=
  le_ciInf fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _

lemma bl_lt {p z : ℂ} (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) : bl ρ p z < 1 := by
  refine (bl_le p z {1}).trans_lt ?_
  rw [Finset.prod_singleton]; exact T_mem (A.lt 1 hp) hz

/-- **Symmetry** -/
lemma symm {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : bl ρ p q = bl ρ q p := by
  classical
  have key : ∀ {p q : ℂ}, ‖p‖ < 1 → ‖q‖ < 1 → bl ρ p q ≤ bl ρ q p := fun {p q} hp hq => by
    refine le_ciInf fun S => (bl_le p q (S.image fun g => g⁻¹)).trans_eq ?_
    rw [Finset.prod_image fun g _ h _ e => inv_injective e]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [← A.isom g (A.lt g⁻¹ hp) hq, T_comm]
    have := A.inv_act g⁻¹ hp
    rw [inv_inv] at this; rw [this]
  exact (key hp hq).antisymm (key hq hp)

/-- **Invariance** -/
lemma bl_act {p z : ℂ} (h : G) (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) : bl ρ p (ρ h z) = bl ρ p z := by
  classical
  have key : ∀ (h : G) {z : ℂ}, ‖z‖ < 1 → bl ρ p (ρ h z) ≤ bl ρ p z := fun h {z} hz => by
    refine le_ciInf fun S => (bl_le p _ (S.image fun g => h * g)).trans_eq ?_
    rw [Finset.prod_image fun g _ h _ e => mul_right_injective _ e]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [A.mul h g p (mem_ball_zero_iff.2 hp), A.isom h (A.lt g hp) hz]
  refine (key h hz).antisymm ?_
  have := key h⁻¹ (A.lt h hz)
  rwa [A.inv_act h hz] at this

/-- **Domination**: functions that vanish on the orbit -/
lemma le_bl {p : ℂ} (hp : ‖p‖ < 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (closedBall 0 1)) (h0 : ∀ g, f (ρ g p) = 0) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖f z‖ ≤ bl ρ p z :=
  le_ciInf fun S =>
    le_prod S (fun g => A.lt g hp) (A.orbit_inj hp) hf hm (fun g _ => h0 g) hz

/-- **The Blaschke product as a holomorphic function** -/
theorem exists_B [Countable G] {p : ℂ} (hp : ‖p‖ < 1) (hne : ∃ z, ‖z‖ < 1 ∧ bl ρ p z ≠ 0) :
    ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ = bl ρ p z) ∧
          ∀ z ∈ ball (0 : ℂ) 1, B z = 0 → ∃ g, ρ g p = z :=
  by
  classical
  obtain ⟨S, hS, hS'⟩ : ∃ S : ℕ → Finset G, Monotone S ∧ ∀ g, ∃ n, g ∈ S n :=
    by
    obtain ⟨u, hu⟩ := exists_surjective_nat G
    refine
      ⟨fun n => (Finset.range n).image u, fun m n h =>
        Finset.image_subset_image (Finset.range_mono h), fun g => ?_⟩
    obtain ⟨n, rfl⟩ := hu g
    exact ⟨n + 1, Finset.mem_image_of_mem u (Finset.mem_range.2 n.lt_succ_self)⟩
  let F : ℕ → ℂ → ℂ := fun n z => ∏ g ∈ S n, T (ρ g p) z
  have hF : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1) := fun n =>
    DifferentiableOn.fun_finsetProd fun g _ => T_diff (A.lt g hp)
  have hF1 : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ‖F n z‖ ≤ 1 := fun n z hz =>
    by
    simp only [F, norm_prod]
    exact
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun g _ =>
        (T_mem (A.lt g hp) (mem_ball_zero_iff.1 hz)).le
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n => ‖F n z‖) atTop (𝓝 (bl ρ p z)) :=
    fun z hz =>
    by
    have h1 : ∀ s t : Finset G, s ⊆ t → ∏ g ∈ t, ‖T (ρ g p) z‖ ≤ ∏ g ∈ s, ‖T (ρ g p) z‖ :=
      fun s t hst =>
      Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun _ _ => norm_nonneg _) fun g _ _ =>
        (T_mem (A.lt g hp) (mem_ball_zero_iff.1 hz)).le
    refine
      tendsto_order.2
        ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le ?_, fun a ha => ?_⟩
    · simp only [F, norm_prod]; exact bl_le p z _
    · obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt ha
      have h2 : ∀ᶠ n in atTop, t ⊆ S n :=
        by
        have : ∀ g ∈ t, ∀ᶠ n in atTop, g ∈ S n := fun g _ =>
          by
          obtain ⟨n, hn⟩ := hS' g
          filter_upwards [eventually_ge_atTop n] with m hm using hS hm hn
        filter_upwards [(Finset.eventually_all t).2 this] with n hn using hn
      filter_upwards [h2] with n hn
      simp only [F, norm_prod]; exact (h1 _ _ hn).trans_lt ht
  obtain ⟨φ, B, hφ, hB, hc⟩ :=
    TauCeti.montel isOpen_ball hF
      (TauCeti.isLocallyBoundedOn_def.2 fun _ hK _ => ⟨1, fun n z hz => hF1 n z (hK hz)⟩)
  have hBn : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ = bl ρ p z := fun z hz =>
    tendsto_nhds_unique (hc.tendsto_at hz).norm ((hlim z hz).comp hφ.tendsto_atTop)
  refine ⟨B, hB, hBn, fun z hz h0 => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hrD, hr'⟩ := A.disc p (mem_ball_zero_iff.2 hp) z hz hcon
  have h1 : ∀ n, ∀ w ∈ ball z r, F (φ n) w ≠ 0 := fun n w hw h =>
    by
    obtain ⟨g, -, hg⟩ := Finset.prod_eq_zero_iff.1 h
    exact hr' g (T_eq_zero (A.lt g hp) (mem_ball_zero_iff.1 (hrD hw)) hg ▸ hw)
  rcases
    TauCeti.hurwitz_forall_ne_or_forall_eq isOpen_ball (convex_ball z r).isPreconnected
      (Eventually.of_forall fun n => (hF (φ n)).mono hrD) (hc.mono hrD) (v := 0)
      (Frequently.of_forall h1) with
    h2 | h2
  · exact h2 z (mem_ball_self hr) h0
  · obtain ⟨w, hw, hw'⟩ := hne
    refine hw' ?_
    rw [← hBn w (mem_ball_zero_iff.2 hw), norm_eq_zero]
    exact
      (hB.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hz
        (by filter_upwards [ball_mem_nhds z hr] with u hu using h2 u hu)
        (mem_ball_zero_iff.2 hw)

/-- **The character** -/
lemma exists_char {p : ℂ} (hp : ‖p‖ < 1) (hne : ∃ z, ‖z‖ < 1 ∧ bl ρ p z ≠ 0) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B (ball 0 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ = bl ρ p z) :
    ∃ χ : G →* ℂˣ,
      (∀ g, ‖(χ g : ℂ)‖ = 1) ∧ ∀ g, ∀ z ∈ ball (0 : ℂ) 1, B (ρ g z) = χ g * B z :=
  by
  obtain ⟨w, hw, hw0⟩ := hne
  have hwD := mem_ball_zero_iff.2 hw
  have hBw : B w ≠ 0 := norm_ne_zero_iff.1 (by rwa [hb w hwD])
  have h1 : ∀ g, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, B (ρ g z) = c * B z := fun g =>
    by
    have h2 : ∀ z ∈ ball (0 : ℂ) 1, ‖B (ρ g z)‖ = ‖B z‖ := fun z hz => by
      rw [hb _ (A.maps g hz), hb z hz, A.bl_act g hp (mem_ball_zero_iff.1 hz)]
    exact
      const_ratio (u := fun z => B (ρ g z)) (hB.comp (A.diff g) (A.maps g)) hB
        (fun z hz => (h2 z hz).le) hwD hBw (h2 w hwD)
  choose c hc hc' using h1
  have hc0 : ∀ g, c g ≠ 0 := fun g => norm_ne_zero_iff.1 (by rw [hc g]; exact one_ne_zero)
  refine ⟨MonoidHom.mk' (fun g => Units.mk0 (c g) (hc0 g)) fun g h => Units.ext ?_, hc, hc'⟩
  refine mul_right_cancel₀ hBw ?_
  change c (g * h) * B w = c g * c h * B w
  rw [← hc' _ w hwD, A.mul g h w hwD, hc' g _ (A.maps h hwD), hc' h w hwD, mul_assoc]

/-- **An invariant Blaschke product is injective** modulo the group. -/
theorem inj [Countable G] (hne : ∀ p, ‖p‖ < 1 → ∃ z, ‖z‖ < 1 ∧ bl ρ p z ≠ 0) {p : ℂ}
    (hp : ‖p‖ < 1) {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ = bl ρ p z)
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, B z = 0 → ∃ g, ρ g p = z)
    (hi : ∀ g, ∀ z ∈ ball (0 : ℂ) 1, B (ρ g z) = B z) {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) (e : B z = B q) : ∃ g, ρ g q = z :=
  by
  have hpD := mem_ball_zero_iff.2 hp
  have hqD := mem_ball_zero_iff.2 hq
  have hzD := mem_ball_zero_iff.2 hz
  by_cases hq0 : B q = 0
  · obtain ⟨g, rfl⟩ := h0 q hqD hq0
    obtain ⟨h, rfl⟩ := h0 z hzD (e.trans hq0)
    exact ⟨h * g⁻¹, by rw [A.mul _ _ _ (A.maps g hpD), A.inv_act g hp]⟩
  have hBm : MapsTo B (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (by rw [hb w hw]; exact A.bl_lt hp (mem_ball_zero_iff.1 hw))
  have hBq := mem_ball_zero_iff.1 (hBm hqD)
  obtain ⟨B', k1, k2, k3⟩ := A.exists_B hq (hne q hq)
  have hBp : B p = 0 := by
    rw [← norm_eq_zero, hb p hpD]
    refine le_antisymm ((bl_le p p { 1 }).trans_eq ?_) (bl_nonneg p p)
    rw [Finset.prod_singleton, A.one p hpD, T_self, norm_zero]
      -- `M = T_{B q} ∘ B`
  have m1 : DifferentiableOn ℂ (fun w => T (B q) (B w)) (ball 0 1) :=
    (T_diff hBq).comp hB hBm
  have m2 : MapsTo (fun w => T (B q) (B w)) (ball 0 1) (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.2 (T_mem hBq (mem_ball_zero_iff.1 (hBm hw))).le
  have m3 : ∀ w ∈ ball (0 : ℂ) 1, ‖T (B q) (B w)‖ ≤ ‖B' w‖ := fun w hw =>
    by
    rw [k2 w hw]
    exact
      A.le_bl hq m1 m2 (fun g => by simp only [hi g q hqD, T_self]) (mem_ball_zero_iff.1 hw)
  have m4 : ‖B' p‖ = ‖B q‖ := by rw [k2 p hpD, hb q hqD, A.symm hq hp]
  obtain ⟨c, hc, hc'⟩ :=
    const_ratio m1 k1 m3 hpD (norm_ne_zero_iff.1 (by rw [m4]; exact norm_ne_zero_iff.2 hq0))
      (by simp only [hBp, T_zero]; exact m4.symm)
  have h5 := hc' z hzD
  simp only [e, T_self] at h5
  exact
    k3 z hzD
      ((mul_eq_zero.1 h5.symm).resolve_left fun h => by
        rw [h, norm_zero] at hc
        exact zero_ne_one hc)

/-- the supremum of `bl ρ p` is `1` -/
lemma exists_near [Countable G] {p : ℂ} (hp : ‖p‖ < 1) (hne : ∃ z, ‖z‖ < 1 ∧ bl ρ p z ≠ 0)
    {s : ℝ} (hs : s < 1) : ∃ z, ‖z‖ < 1 ∧ s < bl ρ p z :=
  by
  by_contra! hcon
  obtain ⟨B, h1, h2, -⟩ := A.exists_B hp hne
  obtain ⟨w, hw, hw0⟩ := hne
  have hwp : 0 < bl ρ p w := (bl_nonneg p w).lt_of_ne' hw0
  have hs0 : 0 < s := hwp.trans_le (hcon w hw)
  have hpD := mem_ball_zero_iff.2 hp
  have hBp : ∀ g, B (ρ g p) = 0 := fun g =>
    by
    rw [← norm_eq_zero, h2 _ (A.maps g hpD), A.bl_act g hp hp]
    refine le_antisymm ((bl_le p p { 1 }).trans_eq ?_) (bl_nonneg p p)
    rw [Finset.prod_singleton, A.one p hpD, T_self, norm_zero]
  have h3 :=
    A.le_bl hp (f := fun z => (s : ℂ)⁻¹ * B z) (h1.const_mul _)
      (fun z hz =>
        by
        rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_real,
          Real.norm_of_nonneg hs0.le, h2 z hz, inv_mul_le_one₀ hs0]
        exact hcon z (mem_ball_zero_iff.1 hz))
      (fun g => by simp only [hBp g, mul_zero]) hw
  rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hs0.le,
    h2 w (mem_ball_zero_iff.2 hw), inv_mul_le_iff₀ hs0] at h3
  nlinarith

/-- **The characters tend to `1`** where `bl` tends to `1`. -/
lemma char_near {p : ℂ} (hp : ‖p‖ < 1) {B : ℂ → ℂ}
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ = bl ρ p z) (hB : DifferentiableOn ℂ B (ball 0 1))
    {c : ℂ} {g : G} (hc : ‖c‖ = 1) (h : B (ρ g 0) = c * B 0) :
    ‖1 - c‖ * (bl ρ p 0 - ‖ρ g 0‖) ≤ 1 - bl ρ p 0 ^ 2 :=
  by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hBm : MapsTo B (ball 0 1) (ball 0 1) := fun w hw =>
    mem_ball_zero_iff.2 (by rw [hb w hw]; exact A.bl_lt hp (mem_ball_zero_iff.1 hw))
  have h1 := pick hB hBm (a := 0) (z := ρ g 0) (by simp) (A.lt g (by simp))
  have h2 : ‖T 0 (ρ g 0)‖ = ‖ρ g 0‖ := by simp [T]
  have hu := mem_ball_zero_iff.1 (hBm h0)
  set u := B 0
  set ρ' := ‖ρ g 0‖ with hρ'
  have hρ1 : ρ' < 1 := A.lt g (by simp)
  have hu1 : ‖c * u‖ < 1 := by rwa [norm_mul, hc, one_mul]
  have h3 : ‖u - c * u‖ ≤ ρ' * ‖1 - (starRingEnd ℂ) u * (c * u)‖ := by
    rw [h2, h, T, norm_div, div_le_iff₀ (norm_pos_iff.2 (T_den hu hu1))] at h1; exact h1
  have h4 : ‖u - c * u‖ = ‖1 - c‖ * ‖u‖ := by rw [← norm_mul]; congr 1; ring
  have h5 : 1 - (starRingEnd ℂ) u * (c * u) = (1 - c) + c * (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) :=
    by
    have : (starRingEnd ℂ) u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    rw [← this]; ring
  have h6 : ‖1 - (starRingEnd ℂ) u * (c * u)‖ ≤ ‖1 - c‖ + (1 - ‖u‖ ^ 2) :=
    by
    rw [h5]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, hc, one_mul, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg u])]
  have h7 : ‖u‖ = bl ρ p 0 := hb 0 h0
  rw [← h7]
  rw [h4] at h3
  have h8 := h3.trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg (ρ g 0)))
  have h9 : ρ' * (1 - ‖u‖ ^ 2) ≤ 1 - ‖u‖ ^ 2 :=
    mul_le_of_le_one_left (by nlinarith [norm_nonneg u]) hρ1.le
  linarith

end Act
end MLC.Sf
