/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbO

/-! # Tools for the pull-back argument (`Tun.PullBack`), IV: the index in the strip

Proof: `notes-review/PullBack-proof.md`, 4.1. `K` is the little filled Julia set at the critical
value, `g = f_c^n`. A hybrid conjugacy of `g` near `K` to `f_{y₀}` gives a coordinate `s`, `Re s >
0` small, of a deleted neighborhood of `K`:
`Φ (2 s) = g (Φ s)`, and `Φ s = Φ s'` if and only if `s' - s ∈ 2πiℤ` (`Strip`; see `MLC/PbQ.lean`
for the construction). Here `Φ` is arbitrary with these properties. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)

/-! ## 1. Functions with values in `2πiℤ` -/

lemma int_of_exp {z : ℂ} (h : exp z = 1) : ∃ m : ℤ, z = 2 * π * I * m := by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h
  exact ⟨m, by rw [hm]; ring⟩

lemma exp_int (m : ℤ) : exp (2 * π * I * m) = 1 := exp_eq_one_iff.2 ⟨m, by ring⟩

/-- such a function is locally constant -/
lemma loc_const {A : Set ℂ} {F : ℂ → ℂ} (hF : ContinuousOn F A)
    (h1 : ∀ s ∈ A, exp (F s) = 1) {s : ℂ} (hs : s ∈ A) : ∀ᶠ x in 𝓝[A] s, F x = F s :=
  by
  have h2 := (Metric.tendsto_nhds.1 (hF s hs)) (2 * π) (by positivity)
  filter_upwards [h2, self_mem_nhdsWithin] with x hx hxA
  by_contra h
  have h3 :=
    ArmLoop.two_pi_le (z := F x - F s) (by rw [exp_sub, h1 x hxA, h1 s hs, div_one])
      (sub_ne_zero.2 h)
  rw [dist_eq_norm] at hx; linarith

/--
**clopen argument.** A function with values in `2πiℤ` on a relatively closed part `A` of a
connected open set `X` has its values in `V`, if this is so at one point of `X` (or this point is
not in `A`), and at the points where `A` is not a neighborhood
-/
theorem clop {X A V : Set ℂ} {F : ℂ → ℂ} (hX : IsPreconnected X) (hXo : IsOpen X)
    (hcl : ∀ s ∈ X, s ∈ closure A → s ∈ A) (hF : ContinuousOn F (A ∩ X))
    (h1 : ∀ s ∈ A ∩ X, exp (F s) = 1) (h0 : ∀ s ∈ A ∩ X, F s ∉ V → A ∈ 𝓝 s)
    (hne : ∃ s ∈ X, s ∈ A → F s ∈ V) : ∀ s ∈ A ∩ X, F s ∈ V :=
  by
  intro s hs
  by_contra hsV
  set Z := {x | x ∈ A ∩ X ∧ F x ∉ V} with hZ
  have hZo : IsOpen Z :=
    isOpen_iff_mem_nhds.2 fun x hx =>
      by
      have h2 : A ∩ X ∈ 𝓝 x := inter_mem (h0 x hx.1 hx.2) (hXo.mem_nhds hx.1.2)
      have h3 := loc_const hF h1 hx.1
      rw [nhdsWithin_eq_nhds.2 h2] at h3
      filter_upwards [h2, h3] with w hw hw' using ⟨hw, by rw [hw']; exact hx.2⟩
  have h2 : X ⊆ Z :=
    hX.subset_of_closure_inter_subset hZo ⟨s, hs.2, hs, hsV⟩ fun x hx =>
      by
      have hxA : x ∈ A ∩ X :=
        ⟨hcl x hx.2 (closure_mono (fun w (hw : w ∈ Z) => hw.1.1) hx.1), hx.2⟩
      obtain ⟨w, hw, hw'⟩ :=
        mem_closure_iff_nhdsWithin_neBot.1 hx.1 |>.nonempty_of_mem
          (inter_mem self_mem_nhdsWithin
            (nhdsWithin_mono x (fun w (hw : w ∈ Z) => hw.1) (loc_const hF h1 hxA)))
      exact ⟨hxA, by rw [← (hw' : F w = F x)]; exact hw.2⟩
  obtain ⟨x, hx, hx'⟩ := hne
  exact (h2 hx).2 (hx' (h2 hx).1.1)

/-- such a function is constant on connected sets -/
lemma const_on {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S)
    {F : T → ℂ} (hF : ContinuousOn F S) (h1 : ∀ s ∈ S, exp (F s) = 1) {a b : T} (ha : a ∈ S)
    (hb : b ∈ S) : F a = F b :=
  by
  have :=
    ArmLoop.log_unique hS (L₂ := fun _ => (0 : ℂ)) hF continuousOn_const
      (fun t ht => by rw [h1 t ht, exp_zero]) ha hb
  rw [sub_self, sub_eq_zero] at this; exact this.symm

lemma st_int {ε : ℝ} {s : ℂ} (hs : s ∈ St ε) (m : ℤ) : s + 2 * π * I * m ∈ St ε := by
  simpa [St] using hs

lemma shift_int {F : ℂ → ℂ} {ε : ℝ} (h : ∀ s ∈ St ε, F (s + 2 * π * I) = F s + 2 * π * I)
    (m : ℤ) : ∀ s ∈ St ε, F (s + 2 * π * I * m) = F s + 2 * π * I * m := by
  induction m using Int.induction_on with
  | zero => intro s _; simp
  | succ i ih =>
    intro s hs
    have := h _ (st_int hs (i : ℤ))
    rw [ih s hs] at this
    push_cast at this ⊢
    rw [show s + 2 * π * I * ((i : ℂ) + 1) = s + 2 * π * I * i + 2 * π * I by ring, this];
    ring
  | pred i ih =>
    intro s hs
    have := h _ (st_int hs (-(i : ℤ) - 1))
    rw [show
        s + 2 * π * I * ((-(i : ℤ) - 1 : ℤ) : ℂ) + 2 * π * I =
          s + 2 * π * I * ((-(i : ℤ) : ℤ) : ℂ)
        by push_cast; ring,
      ih s hs] at this
    have h2 :
      F (s + 2 * π * I * ((-(i : ℤ) - 1 : ℤ) : ℂ)) =
        F s + 2 * π * I * ((-(i : ℤ) : ℤ) : ℂ) - 2 * π * I :=
      by rw [this]; ring
    rw [h2]; push_cast; ring

/-! ## 2. The coordinate -/

/--
a logarithmic coordinate `s` of a deleted neighborhood of `K` in which `g` is `s ↦ 2 s`; `b` is
the inverse, `b (Φ s) = e^s`
-/
structure Strip (g : ℂ → ℂ) (K : Set ℂ) (y : ℂ) (Φ b : ℂ → ℂ) (ε : ℝ) (N : Set ℂ) :
    Prop where
  pos : 0 < ε
  opn : IsOpen N
  sub : K ⊆ N
  cont : ContinuousOn Φ (St ε)
  mem : ∀ s ∈ St ε, Φ s ∈ N \ K
  bc : ContinuousOn b (N \ K)
  bΦ : ∀ s ∈ St ε, b (Φ s) = exp s
  Φb : ∀ z ∈ N \ K, ∀ s ∈ St ε, exp s = b z → Φ s = z
  dyn : ∀ s ∈ St (ε / 2), g (Φ s) = Φ (2 * s)
  /-- `Φ s` is near `K` if `Re s` is small -/
  near : ∀ O, IsOpen O → K ⊆ O → ∃ δ > 0, ∀ s ∈ St δ, Φ s ∈ O
  /-- the points near `K` have small `Re s` -/
  back :
    ∀ δ > 0, ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ O \ K, z ∈ N ∧ 1 < ‖b z‖ ∧ Real.log ‖b z‖ < δ
  /-- `Φ s → y` for `s → 0` in a cone -/
  cone : ∀ C : ℝ, ∀ V ∈ 𝓝 y, ∃ δ > 0, ∀ s ∈ St δ, ‖s‖ ≤ C * s.re → Φ s ∈ V
  /-- `Φ` keeps the orientation -/
  log :
    ∀ q ∈ K,
      ∃ Ω : ℂ → ℂ,
        ContinuousOn Ω (St ε) ∧
          (∀ s ∈ St ε, exp (Ω s) = Φ s - q) ∧
            ∀ s ∈ St ε, Ω (s + 2 * π * I) = Ω s + 2 * π * I

/-- the situation of this file -/
structure Ctx (c : ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ) (y' : ℂ) (K : Set ℂ) (Φ b : ℂ → ℂ) (ε : ℝ)
    (N : Set ℂ) : Prop where
  A : SD c n y t t' y'
  hc : c ∈ M
  fil : K ⊆ fill c
  hy : y ∈ K
  hy' : y' ∈ K
  conn : IsPreconnected K
  cl : K ⊆ closure (Sec' (Rb c) n y y' t t')
  maps : MapsTo (f c)^[n] (Sec' (Rb c) n y y' t t') (Sec (Rb c) y t t')
  loc : ∀ᶠ z in 𝓝 y, (f c)^[n] z ∈ Sec (Rb c) y t t' → z ∈ Sec' (Rb c) n y y' t t'
  Z : Strip (f c)^[n] K y Φ b ε N

lemma St_mono {a b : ℝ} (h : a ≤ b) : St a ⊆ St b := fun _ hs => ⟨hs.1, hs.2.trans_le h⟩

lemma two_St {δ : ℝ} {s : ℂ} (hs : s ∈ St (δ / 2)) : 2 * s ∈ St δ := by
  have h1 := hs.1; have h2 := hs.2
  constructor <;> simp <;> linarith

namespace Ctx
variable {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
  (X : Ctx c n y t t' y' K Φ b ε N)
include X

lemma ovr {s s' : ℂ} (hs : s ∈ St ε) (hs' : s' ∈ St ε) (h : Φ s = Φ s') :
    ∃ m : ℤ, s' = s + 2 * π * I * m :=
  by
  have h1 := X.Z.bΦ s hs
  rw [h, X.Z.bΦ s' hs'] at h1
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h1
  exact ⟨m, by rw [hm]; ring⟩

lemma per {s : ℂ} (hs : s ∈ St ε) (m : ℤ) : Φ (s + 2 * π * I * m) = Φ s :=
  X.Z.Φb _ (X.Z.mem s hs) _ (st_int hs m) (by rw [exp_add, exp_int, mul_one, X.Z.bΦ s hs])

/-- the potential is small near `K` -/
lemma pot {u₁ : ℝ} (h : 0 < u₁) : ∃ δ > 0, ∀ s ∈ St δ, Gr c (Φ s) < u₁ :=
  X.Z.near _ (isOpen_lt X.A.X.gc continuous_const) fun z hz => by
    rw [mem_ofPred_eq, X.A.X.gK z (X.fil hz)]; exact h

/-- the points of a ray that lands on `K`, at small potentials -/
lemma ray_near {θ : ℝ} {x : ℂ} (hl : Ld (Rb c) θ x) (hx : x ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₁ > 0,
      ∀ u,
        0 < u →
          u < u₁ → Rb c θ u ∈ N \ K ∧ 1 < ‖b (Rb c θ u)‖ ∧ Real.log ‖b (Rb c θ u)‖ < δ :=
  by
  obtain ⟨O, h1, h2, h3⟩ := X.Z.back δ hδ
  obtain ⟨u₁, hu₁, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hl (h1.mem_nhds (h2 hx)))
  refine ⟨u₁, hu₁, fun u hu hu' => ?_⟩
  have h5 : Rb c θ u ∉ K := fun h => X.A.X.esc θ u hu (X.fil h)
  obtain ⟨a1, a2, a3⟩ := h3 _ ⟨h4 ⟨hu, hu'⟩, h5⟩
  exact ⟨⟨a1, h5⟩, a2, a3⟩

/-- every point of a ray that lands on `K` is reached, at small potentials -/
lemma reach {θ : ℝ} {x : ℂ} (hl : Ld (Rb c) θ x) (hx : x ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₁ > 0, ∀ u, 0 < u → u < u₁ → ∃ s ∈ St δ, Φ s = Rb c θ u :=
  by
  obtain ⟨u₁, hu₁, h1⟩ := X.ray_near hl hx (lt_min hδ X.Z.pos)
  refine ⟨u₁, hu₁, fun u hu hu' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 u hu hu'
  have hb0 : b (Rb c θ u) ≠ 0 := norm_pos_iff.1 (one_pos.trans a2)
  have h2 : log (b (Rb c θ u)) ∈ St (min δ ε) :=
    by constructor <;> rw [log_re]; exacts [Real.log_pos a2, a3]
  exact
    ⟨_, St_mono (min_le_left _ _) h2,
      X.Z.Φb _ a1 _ (St_mono (min_le_right _ _) h2) (exp_log hb0)⟩

/-- **The lift of a ray at `y`** that is fixed by `g`: `2 σ(u) = σ(2^n u)`, and `σ → 0` in a cone.
-/
theorem lift_ray {θ : ℝ} {m : ℤ} (hθ : 2 ^ n * θ = θ + m) (hl : Ld (Rb c) θ y) : ∃ (σ : ℝ → ℂ)
  (u₀ C : ℝ), 0 < u₀ ∧ ContinuousOn σ (Ioo 0 u₀) ∧
    (∀ u ∈ Ioo 0 u₀, σ u ∈ St (ε / 2) ∧ Φ (σ u) = Rb c θ u ∧ ‖σ u‖ ≤ C * (σ u).re) ∧ (∀ u,
      0 < u → 2 ^ n * u < u₀ → 2 * σ u = σ (2 ^ n * u)) ∧ ∀ δ > 0, ∃ u₁ > 0, ∀ u, 0 < u → u < u₁ →
      (σ u).re < δ := by
  have p : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have p0 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨u₂, hu₂, h1⟩ := X.ray_near hl X.hy (half_pos X.Z.pos)
  set x₁ := Real.log (u₂ / 2) with hx₁
  have hex : Real.exp x₁ = u₂ / 2 := Real.exp_log (by positivity)
  have hin : ∀ x : ℝ, 0 < Real.exp (min x x₁) ∧ Real.exp (min x x₁) < u₂ := fun x => ⟨Real.exp_pos
    _, by
    have := Real.exp_le_exp.2 (min_le_right x x₁); rw [hex] at this; linarith⟩
  have hH : Continuous fun x : ℝ => b (Rb c θ (Real.exp (min x x₁))) :=
    X.Z.bc.comp_continuous ((X.A.X.cray θ).comp_continuous (by fun_prop) fun x => (hin x).1)
      fun x => (h1 _ (hin x).1 (hin x).2).1
  obtain ⟨L, hL, hLe⟩ := ArcOrder.exists_log1 hH fun x => norm_pos_iff.1 (one_pos.trans (h1 _ (hin
    x).1 (hin x).2).2.1)
  set u₀ := u₂ / 2 with hu₀
  have hu₀p : 0 < u₀ := by positivity
  have hσe : ∀ u ∈ Ioo 0 u₀, exp (L (Real.log u)) = b (Rb c θ u) := fun u hu => by
    rw [hLe, min_eq_left (Real.log_le_log hu.1 hu.2.le), Real.exp_log hu.1]
  have hre : ∀ u ∈ Ioo 0 u₀, (L (Real.log u)).re = Real.log ‖b (Rb c θ u)‖ := fun u hu => by rw [←
    hσe u hu, norm_exp, Real.log_exp]
  have hB : ∀ u ∈ Ioo 0 u₀, Rb c θ u ∈ N \ K ∧ 1 < ‖b (Rb c θ u)‖ ∧ Real.log ‖b (Rb c θ u)‖ < ε / 2
    := fun u hu => h1 u hu.1 (by linarith [hu.2])
  have hSt : ∀ u ∈ Ioo 0 u₀, L (Real.log u) ∈ St (ε / 2) := fun u hu => ⟨by
    rw [hre u hu]; exact Real.log_pos (hB u hu).2.1, by rw [hre u hu]; exact (hB u hu).2.2⟩
  have hε2 : ε / 2 ≤ ε := by linarith [X.Z.pos]
  have hΦ : ∀ u ∈ Ioo 0 u₀, Φ (L (Real.log u)) = Rb c θ u := fun u hu => X.Z.Φb _ (hB u hu).1 _
    (St_mono hε2 (hSt u hu)) (hσe u hu)
  have hσc : ContinuousOn (fun u => L (Real.log u)) (Ioo 0 u₀) := hL.comp_continuousOn
    (Real.continuousOn_log.mono fun u hu => hu.1.ne')
  -- the constant
  set J := Ioo 0 (u₀ / 2 ^ n) with hJ
  have hJ1 : ∀ u ∈ J, u ∈ Ioo 0 u₀ ∧ 2 ^ n * u ∈ Ioo 0 u₀ := fun u hu => by
    have h2 := hu.2; rw [lt_div_iff₀ p0] at h2
    exact ⟨⟨hu.1, by nlinarith [hu.1]⟩, mul_pos p0 hu.1, by linarith⟩
  have hD : ∀ u ∈ J, exp (2 * L (Real.log u) - L (Real.log (2 ^ n * u))) = 1 := fun u hu => by
    obtain ⟨a1, a2⟩ := hJ1 u hu
    have h3 := X.Z.dyn _ (hSt u a1)
    rw [hΦ u a1, X.A.X.step_iter _ _ _ a1.1, hθ, X.A.X.add _ _ a2.1, ← hΦ _ a2] at h3
    have h4 := X.Z.bΦ _ (two_St (hSt u a1))
    rw [← h3, X.Z.bΦ _ (St_mono hε2 (hSt _ a2))] at h4
    rw [exp_sub, h4, div_self (exp_ne_zero _)]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, ∀ u ∈ J, 2 * L (Real.log u) - L (Real.log (2 ^ n * u)) =
    2 * π * I * κ := by
    have hj : u₀ / 2 ^ n / 2 ∈ J := ⟨by positivity, half_lt_self (by positivity)⟩
    obtain ⟨κ, hκ⟩ := int_of_exp (hD _ hj)
    refine ⟨κ, fun u hu => ?_⟩
    rw [← hκ]
    refine const_on isPreconnected_Ioo (F := fun u => 2 * L (Real.log u) - L (Real.log (2 ^ n * u)))
      ?_ hD hu hj
    exact (continuousOn_const.mul (hσc.mono fun u hu => (hJ1 u hu).1)).sub (hσc.comp (by fun_prop)
      fun u hu => (hJ1 u hu).2)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℂ, ∀ u, σ u = L (Real.log u) + 2 * π * I * ((-κ : ℤ) : ℂ) := ⟨_,
    fun _ => rfl⟩
  have hσre : ∀ u, (σ u).re = (L (Real.log u)).re := fun u => by rw [hσ]; simp
  have hσc' : ContinuousOn σ (Ioo 0 u₀) := (hσc.add continuousOn_const).congr fun u _ => hσ u
  have hσS : ∀ u ∈ Ioo 0 u₀, σ u ∈ St (ε / 2) := fun u hu => by rw [hσ]; exact st_int (hSt u hu) _
  have hdbl : ∀ u, 0 < u → 2 ^ n * u < u₀ → 2 * σ u = σ (2 ^ n * u) := fun u h2 h3 => by
    have := hκ u ⟨h2, by rw [lt_div_iff₀ p0]; linarith⟩
    rw [hσ, hσ]; push_cast; linear_combination this
  -- the cone
  have hKc : IsCompact (Icc (u₀ / 2 / 2 ^ n) (u₀ / 2)) := isCompact_Icc
  have hKs : Icc (u₀ / 2 / 2 ^ n) (u₀ / 2) ⊆ Ioo 0 u₀ := fun u hu => ⟨(by positivity : 0 < u₀ / 2 /
    2 ^ n).trans_le hu.1, by linarith [hu.2]⟩
  obtain ⟨C, hC⟩ := (hKc.image_of_continuousOn (f := fun u => ‖σ u‖ / (σ u).re) (((hσc'.mono
    hKs).norm).div (continuous_re.comp_continuousOn (hσc'.mono hKs)) fun u hu => (hσS u (hKs
    hu)).1.ne')).bddAbove
  have key : ∀ j : ℕ, ∀ u, u₀ / 2 / 2 ^ n / (2 ^ n) ^ j ≤ u → u ≤ u₀ / 2 → ‖σ u‖ ≤ C * (σ u).re :=
    fun j => by
    induction j with
    | zero =>
      intro u h2 h3
      rw [pow_zero, div_one] at h2
      have := hC ⟨u, ⟨h2, h3⟩, rfl⟩
      rwa [div_le_iff₀ (hσS u (hKs ⟨h2, h3⟩)).1] at this
    | succ j ih =>
      intro u h2 h3
      by_cases h4 : u₀ / 2 / 2 ^ n ≤ u
      · have := hC ⟨u, ⟨h4, h3⟩, rfl⟩
        rwa [div_le_iff₀ (hσS u (hKs ⟨h4, h3⟩)).1] at this
      · push Not at h4
        rw [lt_div_iff₀ p0] at h4
        have hu : 0 < u := (by positivity : 0 < u₀ / 2 / 2 ^ n / (2 ^ n) ^ (j + 1)).trans_le h2
        have h5 := ih (2 ^ n * u) (by rw [pow_succ, ← div_div, div_le_iff₀ p0] at h2; linarith)
          (by linarith)
        rw [← hdbl u hu (by linarith), norm_mul] at h5
        simp at h5; linarith
  refine ⟨σ, u₀ / 2, C, by positivity, hσc'.mono (Ioo_subset_Ioo_right (by linarith)),
    fun u hu => ?_, fun u h2 h3 => hdbl u h2 (by linarith), fun δ hδ => ?_⟩
  · have hu' : u ∈ Ioo 0 u₀ := ⟨hu.1, by linarith [hu.2]⟩
    refine ⟨hσS u hu', by rw [hσ, X.per (St_mono hε2 (hSt u hu')), hΦ u hu'], ?_⟩
    rcases (one_lt_two.trans_le (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) X.A.C.hn)
      : (1 : ℝ) < 2 ^ n) with h2
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hu.1 (by positivity : 0 < u₀ / 2 / 2 ^ n))
      (inv_lt_one_of_one_lt₀ h2)
    refine key j u ?_ hu.2.le
    rw [inv_pow, lt_div_iff₀ (by positivity)] at hj
    rw [div_eq_inv_mul]; exact hj.le
  · obtain ⟨u₁, h2, h3⟩ := X.ray_near hl X.hy hδ
    refine ⟨min u₁ u₀, lt_min h2 hu₀p, fun u h4 h5 => ?_⟩
    rw [hσre, hre u ⟨h4, h5.trans_le (min_le_right _ _)⟩]
    exact (h3 u h4 (h5.trans_le (min_le_left _ _))).2.2

end Ctx
end MLC.Pb
