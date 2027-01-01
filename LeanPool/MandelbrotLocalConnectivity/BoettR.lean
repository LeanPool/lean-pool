/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BoettC
public import LeanPool.MandelbrotLocalConnectivity.BoettS
public import LeanPool.MandelbrotLocalConnectivity.ParaJF
public import LeanPool.MandelbrotLocalConnectivity.FlowD
public import LeanPool.MandelbrotLocalConnectivity.RayLD

/-!
# The external rays of `z² + c` for `c ∈ M`

`Rb c θ t`: the point of the external ray of angle `θ` at the potential `t`, by the Böttcher map
`Yb`.
**`rays : Pseudo.Rays Rb`**: the accepted structure `Pseudo.Rays` (coordinate, equipotential,
landing of rational rays, stability of landing) is proved, without hypotheses.
The landing theorem for periodic angles is `RayL.ray_lands`, `RayL.snail`; the critical orbit
accumulates at parabolic points by the flower theorem (`Flw.flower`, `ParaJ.crit_attr`).
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Btt
open MLC.FinOrb MLC.CoverFacts
open MLC.Crossing (rayG)

variable {c : ℂ} {θ t : ℝ}

/-- **The external rays.** -/
noncomputable def Rb (c : ℂ) : ℝ → ℝ → ℂ := rayG fun w => Yb w c

lemma boett (hc : c ∈ M) : ArcOrder.Boettcher c fun w => Yb w c :=
  ArmWire.boe_boettcher boe (Gr_M hc)

lemma ray_arg (θ : ℝ) (ht : 0 < t) :
    1 < ‖exp ((t : ℂ) + 2 * π * I * θ)‖ ∧ Real.log ‖exp ((t : ℂ) + 2 * π * I * θ)‖ = t :=
  by
  have h : ((t : ℂ) + 2 * π * I * θ).re = t := by simp
  rw [norm_exp, h, Real.log_exp]; exact ⟨Real.one_lt_exp_iff.2 ht, rfl⟩

lemma Rb_gr (hc : c ∈ M) (θ : ℝ) (ht : 0 < t) : Gr c (Rb c θ t) = t := by
  obtain ⟨h1, h2⟩ := ray_arg θ ht
  exact (Yb_gr h1 (by rw [Gr_M hc, h2]; exact ht)).trans h2

lemma Rb_step (hc : c ∈ M) (θ : ℝ) (ht : 0 < t) : f c (Rb c θ t) = Rb c (2 * θ) (2 * t) := by
  obtain ⟨h1, h2⟩ := ray_arg θ ht
  have h3 := boe.dyn (exp ((t : ℂ) + 2 * π * I * θ)) c h1 (by rw [Gr_M hc, h2]; exact ht)
  rw [Rb, rayG, h3, rayG, ← exp_natCast_mul]
  congr 2; push_cast; ring

lemma Rb_per (c : ℂ) (θ t : ℝ) : Rb c (θ + 1) t = Rb c θ t := by
  have := congrFun (Fib.rayG_add (Φ := fun w => Yb w c) θ 1) t
  rwa [Int.cast_one] at this

lemma Rb_cont :
    ContinuousOn (fun x : ℂ × ℝ × ℝ => Rb x.1 x.2.1 x.2.2) (M ×ˢ univ ×ˢ Ioi 0) :=
  by
  rintro ⟨c, θ, t⟩ ⟨hc, -, ht⟩
  have ht : 0 < t := ht
  obtain ⟨h1, h2⟩ := ray_arg θ ht
  have h3 : ContinuousAt (fun p : ℂ × ℂ => Yb p.1 p.2) (exp ((t : ℂ) + 2 * π * I * θ), c) :=
    (boe.an _ c h1 (by rw [Gr_M hc, h2]; exact ht)).continuousAt
  have h4 : Continuous fun x : ℂ × ℝ × ℝ => (exp ((x.2.2 : ℂ) + 2 * π * I * x.2.1), x.1) :=
    by fun_prop
  exact
    (ContinuousAt.comp (g := fun p : ℂ × ℂ => Yb p.1 p.2) (f := fun x : ℂ × ℝ × ℝ =>
        (exp ((x.2.2 : ℂ) + 2 * π * I * x.2.1), x.1)) (x := (c, θ, t)) h3
        h4.continuousAt).continuousWithinAt

lemma fam : RayFam M Rb :=
  ⟨fun _ hc θ _ ht => Rb_step hc θ ht, Rb_cont, fun c _ θ t _ => Rb_per c θ t⟩

lemma Rb_inj (hc : c ∈ M) {θ θ' t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    Rb c θ t = Rb c θ' t' ↔ t = t' ∧ ∃ n : ℤ, θ' = θ + n :=
  by
  constructor
  · intro h
    have e : t = t' := by rw [← Rb_gr hc θ ht, h, Rb_gr hc θ' ht']
    subst e
    obtain ⟨h1, h2⟩ := ray_arg θ ht
    obtain ⟨h3, h4⟩ := ray_arg θ' ht
    have h5 :=
      Yb_inj h1 (by rw [Gr_M hc, h2]; exact ht) h3 (by rw [Gr_M hc, h4]; exact ht) h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h5
    refine ⟨rfl, -n, ?_⟩
    have h6 : (2 * π * I : ℂ) * θ = (2 * π * I) * (θ' + n) := by linear_combination hn
    have h7 := mul_left_cancel₀ two_pi_I_ne_zero h6
    have h8 : θ = θ' + n := by exact_mod_cast h7
    push_cast; linarith
  · rintro ⟨rfl, n, rfl⟩
    exact (fam.add_int hc θ ht n).symm

/-- sublevel sets of the potential are bounded -/
lemma level_bdd (c : ℂ) (b : ℝ) : Bornology.IsBounded {z | Gr c z ≤ b} :=
  isBounded_iff_forall_norm_le.2
    ⟨Real.exp (b + Real.log (1 + ‖c‖)), fun z hz =>
      (norm_le_exp_Lp z).trans
        (Real.exp_le_exp.2 ((Lp_le c z).trans (by have : Gr c z ≤ b := hz; linarith)))⟩

lemma Rb_eqpot (hc : c ∈ M) :
    Bornology.IsBounded (connectedComponentIn (range fun θ => Rb c θ 1)ᶜ 0) :=
  by
  refine (level_bdd c 1).subset fun z hz => ?_
  set C := connectedComponentIn (range fun θ => Rb c θ 1)ᶜ 0
  have h0 : (0 : ℂ) ∈ C := mem_connectedComponentIn (by
        rintro ⟨θ, h⟩
        have := Rb_gr hc θ one_pos
        rw [show Rb c θ 1 = 0 from h, Gr_M hc] at this; exact zero_ne_one this)
  have hne : ∀ z ∈ C, Gr c z ≠ 1 := fun z hz h =>
    by
    obtain ⟨θ, h1⟩ := RayL.exists_ray (boett hc) (z := z) (by rw [h]; exact one_pos)
    rw [h] at h1
    exact connectedComponentIn_subset _ _ hz ⟨θ, h1.symm⟩
  by_contra h
  have h1 : 1 < Gr c z := not_le.1 h
  obtain ⟨u, hu, h2⟩ :=
    isPreconnected_connectedComponentIn.intermediate_value h0 hz
      (Delay.Gr_continuous c).continuousOn ⟨by rw [Gr_M hc]; exact zero_le_one, h1.le⟩
  exact hne u hu h2

lemma Rb_land (hc : c ∈ M) {l k : ℕ} (hk : 0 < k)
    (hθ : ∃ n : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + n) : ∃ w, Pseudo.Lands Rb c θ w :=
  by
  obtain ⟨n, hn⟩ := hθ
  obtain ⟨x, -, h1⟩ :=
    RayL.ray_lands (boett hc) hk (θ := 2 ^ l * θ) ⟨n, by rw [← hn, pow_add]; ring⟩
  obtain ⟨z, -, h2⟩ := RayL.ld_pre (boett hc) h1
  exact ⟨z, h2⟩

lemma Rb_land_per (hc : c ∈ M) {k : ℕ} (hk : 0 < k) (hθ : ∃ n : ℤ, 2 ^ k * θ = θ + n) :
    ∃ w, Pseudo.Lands Rb c θ w ∧ (f c)^[k] w = w ∧ (1 < ‖deriv (f c)^[k] w‖ ∨ w ∈ closure (range
        fun n => Thurston.z c n)) := by
  obtain ⟨x, h1, h2⟩ := RayL.ray_lands (boett hc) hk hθ
  refine ⟨x, h2, h1, ?_⟩
  rcases RayL.snail (boett hc) hk hθ h2 with h3 | h3
  · right
    have hd : HasDerivAt (f c)^[k] 1 x := h3 ▸ (((differentiable_f c).iterate k) x).hasDerivAt
    obtain ⟨a, ha, h4, -⟩ := ParaJ.crit_attr Flw.flower hk h1 hd 0 hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    -- go on from `f^j(x)` to `x`
    obtain ⟨i, hi⟩ : ∃ i, i + j = k * j := ⟨k * j - j, Nat.sub_add_cancel (Nat.le_mul_of_pos_left
        _ hk)⟩
    have h5 := (((differentiable_f c).iterate i).continuous.tendsto _).comp h4
    rw [← iterate_add_apply, hi, iterate_mul, iterate_fixed h1] at h5
    refine mem_closure_of_tendsto h5 (Eventually.of_forall fun n => ⟨i + (k * n + 1), ?_⟩)
    change (f c)^[i + (k * n + 1)] 0 = (f c)^[i] ((f c)^[k * n] c)
    rw [iterate_add_apply, iterate_succ_apply, show f c 0 = c by simp [f]]
  · exact Or.inl h3

/--
**The external rays of the quadratic polynomials `f_c`, `c ∈ M`**: all fields of `Pseudo.Rays` are
proved.
-/
theorem rays : Pseudo.Rays Rb
    where
  inj c hc θ θ' t t' ht ht' := Rb_inj hc ht ht'
  step c hc θ t ht := Rb_step hc θ ht
  cont := Rb_cont
  esc c hc θ t ht
    hb :=
    by
    have h : Rb c θ t ∈ {z | Gr c z = 0} := by rw [← RootActual.Kf_eq]; exact hb
    have h : Gr c (Rb c θ t) = 0 := h
    rw [Rb_gr hc θ ht] at h; exact ht.ne' h
  eqpot c hc := Rb_eqpot hc
  land c hc θ l k hk hθ := Rb_land hc hk hθ
  land_per c hc θ k hk hθ := Rb_land_per hc hk hθ
  stab c₀ hc₀ θ l k w hk hθ hl hw hrep
    _ := stab fam hc₀ hk hθ (fun c hc => Rb_land hc hk hθ) hl hw hrep

/-- `Rb` is given by `Yb` (the hypothesis `hRY` of the top theorems) -/
theorem hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → Rb c θ t = rayG (fun w => Yb w c) θ t :=
  fun _ _ _ _ _ => rfl

end MLC.Btt
