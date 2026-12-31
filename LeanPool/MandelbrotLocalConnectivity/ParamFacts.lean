/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Fibers
public import LeanPool.MandelbrotLocalConnectivity.RecordWire

/-! # Parameter-plane facts from the statements of the cited sources

The hypotheses `RecordWire.Param`, `SatFam.SatLink`, `CopyWake` and the field `Fib.SchFacts.clo`
contain steps that [Jas26a], [Jas26b] argue on top of [Mil00b] (Milnor, *Periodic orbits,
externals rays and the
Mandelbrot set*, arXiv math/9905169). Here these steps are proved. All hypotheses are ACCEPTED:
* `HybHol` [DH85, Chapter I, §1]; `SatTuning` (the definition of the tuning maps of the
  satellites, and of `rot`); `AngleTuning` ([Dou86], and completeness of the list of satellites);
* `Mil00b`: one field for each cited statement, about parameters and rays only, with no tuning;
  `RootBoundary` is its Lemma 6.3;
* `SizeFacts`, `SatTextbook`, `Pseudo.Rays`, `Crossing.ExtMap`, as in the top theorem.

* `tuning_cycle`, `word_cycle`, and `chart_lim` show that tuning preserves internal angles
  ([Jas26b, proof of Lemma 2.8]).
* `satLink` uses the same argument and the uniqueness of the satellite (`SatRoot.exists_attached`).
* `clo` and `schFacts` give `SchFacts.clo` ([Jas26a, Lemma B.2]).
* `first` gives the ray `1/(2^q - 1)` ([Jas26b, proof of Proposition 14.1(b)]).
* `exists_words` gives the words `A` and `B` ([Jas26b, proof of Proposition 14.1(a)]).
* `copy_sub_wake` uses tuning to put a copy minus its root in its wake
  ([Jas26b, proof of Proposition 3.1(b)]).
* `param` and `copyWake` supply `Param` and `CopyWake`.
-/

@[expose] public section

section
/-! ## 1. Hybrid equivalences and attracting cycles -/

open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Fib MLC.Pseudo

/--
PROVED (`Gehr.hybHol`): a hybrid equivalence is holomorphic in the interior of the filled Julia
set. [DH85, Chapter I, §1, before Theorem 1]: the condition `∂Barφ = 0` on `K_f` means, if `J_f`
has measure `0`, "that `φ` is analytic on
the interior of `K_f`"; the implication used here needs no assumption on `J_f`, by Weyl's lemma (a
quasiconformal map with `∂Barφ = 0` almost everywhere on an open set is conformal there).
-/
def HybHol : Prop :=
  ∀ (ψ g : ℂ → ℂ) (K : Set ℂ) (y : ℂ), HybVia ψ g K y → DifferentiableOn ℂ ψ (interior K)

/-- points near an attracting periodic point have bounded orbits -/
lemma attr_nhds {y x l : ℂ} {k : ℕ} (h : IsCycle y k x l) (hl : ‖l‖ < 1) :
    ∀ᶠ z in 𝓝 x, Bornology.IsBounded (range fun n : ℕ => (f y)^[n] z) :=
  by
  have hd : HasDerivAt (f y)^[k] l x := by
    rw [← h.mult]; exact (((differentiable_f y).iterate k) x).hasDerivAt
  obtain ⟨κ, h1, h2⟩ := exists_between hl
  have h3 := hd.isLittleO.def (sub_pos.2 h1)
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have h5 : ∀ z ∈ ball x r, (f y)^[k] z ∈ ball x r := fun z hz =>
    by
    have := h4 z hz
    rw [h.fix] at this
    rw [mem_ball_iff_norm] at hz ⊢
    have h6 : ‖(f y)^[k] z - x‖ ≤ ‖(f y)^[k] z - x - (z - x) • l‖ + ‖(z - x) • l‖ := by
      simpa using norm_add_le ((f y)^[k] z - x - (z - x) • l) ((z - x) • l)
    rw [norm_smul] at h6
    nlinarith [norm_nonneg (z - x), norm_nonneg l]
  filter_upwards [ball_mem_nhds x hr] with z hz
  have h6 : ∀ n, ((f y)^[k])^[n] z ∈ ball x r := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih => rw [iterate_succ_apply']; exact h5 _ ih
  have h7 : Bornology.IsBounded (⋃ i ∈ Finset.range k, (f y)^[i] '' closedBall x r) :=
    by
    refine (Bornology.isBounded_biUnion_finset _).2 fun i _ => ?_
    exact
      ((isCompact_closedBall x r).image
          ((differentiable_f y).iterate i).continuous).isBounded
  refine h7.subset ?_
  rintro _ ⟨n, rfl⟩
  refine
    mem_iUnion₂.2
      ⟨n % k, Finset.mem_range.2 (Nat.mod_lt _ h.pos), ((f y)^[k])^[n / k] z,
        ball_subset_closedBall (h6 _), ?_⟩
  rw [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div]

/-- **A hybrid equivalence preserves the period and the multiplier of an attracting cycle.**
-/
lemma hyb_cycle (H : HybHol) {ψ g : ℂ → ℂ} {K : Set ℂ} {y : ℂ} (h : HybVia ψ g K y)
    (hK : ∀ z ∈ K, g z ∈ K) (hg : Differentiable ℂ g) {k : ℕ} {x l : ℂ}
    (hx : IsCycle y k x l) (hl : ‖l‖ < 1) :
    ∃ ζ ∈ K, ψ ζ = x ∧ minimalPeriod g ζ = k ∧ deriv g^[k] ζ = l :=
  by
  have hol := H ψ g K y h
  obtain ⟨N, C, hN, hKN, hc, hi, -, -, hconj, him, -⟩ := h
  have hB := attr_nhds hx hl
  have hxK : x ∈ ψ '' K := by rw [him]; exact hB.self_of_nhds
  obtain ⟨ζ, hζ, rfl⟩ := hxK
  have hit : ∀ n, ∀ z ∈ K, g^[n] z ∈ K ∧ ψ (g^[n] z) = (f y)^[n] (ψ z) := fun n => by
    induction n with
    | zero => exact fun z hz => ⟨hz, rfl⟩
    | succ n ih =>
      intro z hz
      obtain ⟨a, b⟩ := ih z hz
      rw [iterate_succ_apply', iterate_succ_apply', ← b]
      exact ⟨hK _ a, hconj _ (hKN a) (hKN (hK _ a))⟩
  have hper : ∀ n, IsPeriodicPt g n ζ ↔ IsPeriodicPt (f y) n (ψ ζ) := fun n =>
    by
    constructor
    · intro e; exact ((hit n ζ hζ).2.symm.trans (congrArg ψ e) : (f y)^[n] (ψ ζ) = ψ ζ)
    · intro e; exact hi (hKN (hit n ζ hζ).1) (hKN hζ) ((hit n ζ hζ).2.trans e)
  have hmin : minimalPeriod g ζ = k := by
    rw [← hx.per]
    exact
      Nat.dvd_antisymm (((hper _).2 (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd)
        (((hper _).1 (isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd)
  have hint : ζ ∈ interior K :=
    by
    rw [mem_interior_iff_mem_nhds]
    have h1 : ContinuousAt ψ ζ := hc.continuousAt (hN.mem_nhds (hKN hζ))
    filter_upwards [h1.eventually hB, hN.mem_nhds (hKN hζ)] with u hu huN
    have : ψ u ∈ ψ '' K := by rw [him]; exact hu
    obtain ⟨v, hv, e⟩ := this
    rwa [← hi (hKN hv) huN e]
  refine ⟨ζ, hζ, rfl, hmin, ?_⟩
  have hfix : g^[k] ζ = ζ := (hper k).2 hx.fix
  have d1 : DifferentiableAt ℂ ψ ζ := hol.differentiableAt (isOpen_interior.mem_nhds hint)
  have d0 : deriv ψ ζ ≠ 0 :=
    by
    have hi' : InjOn ψ (interior K) := hi.mono (interior_subset.trans hKN)
    exact Koebe.deriv_ne_zero_of_injOn isOpen_interior hol hi' hint
  have e1 : HasDerivAt (fun z => ψ (g^[k] z)) (deriv ψ ζ * deriv g^[k] ζ) ζ :=
    by
    have a : HasDerivAt ψ (deriv ψ ζ) (g^[k] ζ) := by rw [hfix]; exact d1.hasDerivAt
    exact a.comp ζ ((hg.iterate k) ζ).hasDerivAt
  have e2 : HasDerivAt (fun z => (f y)^[k] (ψ z)) (l * deriv ψ ζ) ζ :=
    by
    have a : HasDerivAt (f y)^[k] l (ψ ζ) := by rw [← hx.mult]; exact (((differentiable_f
        y).iterate k) _).hasDerivAt
    exact a.comp ζ d1.hasDerivAt
  have e3 : (fun z => ψ (g^[k] z)) =ᶠ[𝓝 ζ] fun z => (f y)^[k] (ψ z) := by
    filter_upwards [isOpen_interior.mem_nhds hint] with z hz using
      (hit k z (interior_subset hz)).2
  have e4 := e1.unique (e2.congr_of_eventuallyEq e3)
  exact mul_left_cancel₀ d0 (e4.trans (mul_comm _ _))

/-- no ray lands at an attracting periodic point -/
lemma not_lands {R : ℂ → ℝ → ℝ → ℂ} (hR : Rays R) {y x l : ℂ} (hy : y ∈ M) {k : ℕ}
    (h : IsCycle y k x l) (hl : ‖l‖ < 1) (θ : ℝ) : ¬Lands R y θ x := fun h1 =>
  by
  have h2 := h1.eventually (attr_nhds h hl)
  obtain ⟨t, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  exact hR.esc y hy θ t h4 h3

/-- **Tuning preserves internal angles**: a simple tuning of period `p` carries a parameter with
an attracting cycle of period `k` and multiplier `l` to one with a cycle of period `p k` and the
same multiplier. -/
theorem tuning_cycle (H : HybHol) {R : ℂ → ℝ → ℝ → ℂ} (hR : Rays R) {τ : M → M} {p : ℕ}
    (hτ : SimpleTuning R τ p) {y : M} (hy : (y : ℂ) ≠ 1 / 4) {k : ℕ} {x l : ℂ}
    (h : IsCycle y k x l) (hl : ‖l‖ < 1) : ∃ ζ, IsCycle (τ y) (p * k) ζ l := by
  obtain ⟨U', U, ψ, β, -, -, -, hψ, hβ, hland, hdis⟩ := hτ.ren y hy
  have hp := hτ.one_lt
  set c : ℂ := ((τ y : M) : ℂ)
  set g := (f c)^[p] with hg
  set K := HC.Kf g U'
  have hK : ∀ z ∈ K, g z ∈ K := fun z hz n => by rw [← iterate_succ_apply]; exact hz (n + 1)
  have hKn : ∀ n, ∀ z ∈ K, g^[n] z ∈ K := fun n => by
    induction n with
    | zero => exact fun z hz => hz
    | succ n ih => intro z hz; rw [iterate_succ_apply]; exact ih _ (hK z hz)
  obtain ⟨ζ, hζ, rfl, h1, h2⟩ := hyb_cycle H hψ hK ((differentiable_f c).iterate p) h hl
  have hne : ζ ≠ β := by rintro rfl; exact not_lands hR y.property h hl 0 hland
  have hk := h.pos
  have h3 : (f c)^[p * k] ζ = ζ := by
    have := iterate_minimalPeriod (f := g) (x := ζ)
    rwa [h1, hg, ← iterate_mul] at this
  set d := minimalPeriod (f c) ζ
  have hd : (f c)^[d] ζ = ζ := iterate_minimalPeriod
  -- `p` divides the period
  have hpd : p ∣ d := by
    by_contra hcon
    have h4 : 0 < d % p := Nat.pos_of_ne_zero fun e => hcon (Nat.dvd_of_mod_eq_zero e)
    have h5 : d % p < p := Nat.mod_lt _ (by omega)
    have h6 : ζ ∈ (f c)^[0] '' K ∩ (f c)^[d % p] '' K := by
      refine ⟨⟨ζ, hζ, rfl⟩, g^[d / p] ζ, hKn _ ζ hζ, ?_⟩
      rw [hg, ← iterate_mul, ← iterate_add_apply, Nat.mod_add_div, hd]
    rcases hdis 0 (d % p) (by omega) h5 h4.ne with h7 | ⟨h7, -⟩
    · rw [h7] at h6; exact h6
    · rw [h7] at h6; exact hne h6
  obtain ⟨e, he⟩ := hpd
  have h7 : d = p * k := by
    refine Nat.dvd_antisymm (show IsPeriodicPt (f c) (p * k) ζ from h3).minimalPeriod_dvd ?_
    rw [he]
    refine mul_dvd_mul_left p ?_
    rw [← h1]
    refine IsPeriodicPt.minimalPeriod_dvd ?_
    change g^[e] ζ = ζ
    rw [hg, ← iterate_mul, ← he, hd]
  exact ⟨ζ, Nat.mul_pos (by omega) hk, h7, by rw [iterate_mul]; exact h2⟩

/-- the same for words -/
theorem word_cycle (H : HybHol) {R : ℂ → ℝ → ℝ → ℂ} (hR : Rays R) {T : TuningData}
    [T.Quarter] (hT : ∀ i, T.satellite i → SimpleTuning R (T.τ i) (T.period i)) {y : M}
    (hy : (y : ℂ) ≠ 1 / 4) {k : ℕ} {x l : ℂ} (h : IsCycle y k x l) (hl : ‖l‖ < 1) :
    ∀ w : List T.P,
      (∀ j ∈ w, T.satellite j) → ∃ ζ, IsCycle (T.comp w y : M) (T.wordPeriod w * k) ζ l :=
  fun w => by
  induction w with
  | nil => exact fun _ => ⟨x, by simpa [TuningData.wordPeriod, TuningData.comp] using h⟩
  | cons i w ih =>
    intro hw
    obtain ⟨ζ, hζ⟩ := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have h1 : ((T.comp w y : M) : ℂ) ≠ 1 / 4 := by
      cases w with
      | nil => exact hy
      | cons j w => exact T.quarter_notMem j _
    obtain ⟨ξ, hξ⟩ := tuning_cycle H hR (hT i (hw i List.mem_cons_self)) h1 hζ hl
    refine ⟨ξ, ?_⟩
    have : T.wordPeriod (i :: w) * k = T.period i * (T.wordPeriod w * k) := by
      simp [TuningData.wordPeriod, mul_assoc]
    rw [this]; exact hξ

end MLC.ParamFacts
end

section
/-! ## 2. `SatLink` -/

open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Fib MLC.Pseudo MLC.Quad MLC.SatRoot MLC.SatFam

/-- **The satellite copies of the tuning data.** ALL FIELDS ARE PROVED where used
(`Tn.Sys.satTuning`).
* `simple`: the tuning map of a satellite of the main cardioid is a simple tuning
  (`Fib.SimpleTuning`: at `τ(c)`, `c ≠ 1/4`, the iterate `f^p` has a quadratic-like restriction
  hybrid equivalent to `f_c`, and
  the small Julia sets are disjoint or touch at the images of the `β`-fixed point) [DH85, Chapter
  V, §1], [Haï00], [Haï98, §§10.2-10.3], [Lyu99, §§5.1-5.2], as cited after [Jas26a, Definition
  B.1]; also [Mil00b, Section 8,
  before Theorem 8.2] for the hybrid equivalence, and [McM94, Theorems 7.3, 7.13] for the touching
  rule. Only letters are assumed; words are proved in `word_cycle`;
* `root_one`, `prim`: the definition of `rot`: the satellite `i` is the `(a/q)`-satellite of the
  main cardioid, attached at the point where the fixed point has the multiplier `e(rot i)`, a
  primitive root of unity of
  order `q`, the period of the satellite [Mil00b, Remark 6.4]. -/
structure SatTuning (T : TuningData) (rot : T.P → ℝ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  simple : ∀ i, T.satellite i → SimpleTuning R (T.τ i) (T.period i)
  root_one : ∀ i, T.satellite i → T.root [i] = Chart.cardioid (Chart.e (rot i))
  prim : ∀ i, T.satellite i → IsPrimitiveRoot (Chart.e (rot i)) (T.period i)

lemma cardioid_mem {l : ℂ} (hl : ‖l‖ ≤ 1) : Chart.cardioid l ∈ M :=
  by
  have h1 : Chart.cardioid '' closedBall 0 1 ⊆ M :=
    by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine
      (image_closure_subset_closure_image Chart.cardioid_diff.continuous).trans
        (closure_minimal ?_ isClosed_M)
    rintro _ ⟨x, hx, rfl⟩
    have : Chart.cardioid x ∈ Chart.cardioid '' ball 0 1 :=
      ⟨x, hx, rfl⟩
        -- the main cardioid lies in `M`
    let T₀ : TuningData :=
      ⟨Empty, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i =>
        i.elim, fun i => i.elim, fun i => i.elim⟩
    exact T₀.main_subset_M [] (by rw [SatFam.main_nil]; exact this)
  exact h1 ⟨l, mem_closedBall_zero_iff.2 hl, rfl⟩

lemma cardioid_cycle (l : ℂ) : IsCycle (Chart.cardioid l) 1 (l / 2) l := by
  have h : f (Chart.cardioid l) (l / 2) = l / 2 := by simp only [f, Chart.cardioid]; ring
  refine ⟨one_pos, minimalPeriod_eq_one_iff_isFixedPt.2 h, ?_⟩
  rw [iterate_one, (FinOrb.hasDerivAt_f _ _).deriv]; ring

lemma cardioid_ne {l : ℂ} (hl : ‖l‖ < 1) : Chart.cardioid l ≠ 1 / 4 := fun h => by
  have h1 : (l - 1) ^ 2 = 0 := by simp only [Chart.cardioid] at h; linear_combination -4 * h
  have h2 : l = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  rw [h2, norm_one] at hl; exact lt_irrefl _ hl

lemma continuous_comp (T : TuningData) (w : List T.P) : Continuous (T.comp w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact (T.cont i).comp ih

lemma multChart_of {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (ball 0 1))
    (h2 : InjOn ψ (ball 0 1)) (h3 : ∀ l ∈ ball (0 : ℂ) 1, ∃ ζ, IsCycle (ψ l) p ζ l) :
    MultChart p ψ :=
  ⟨h1, h2, fun l hl => by obtain ⟨ζ, hζ⟩ := h3 l hl; obtain ⟨B, -, hB,
    -⟩ := cycle_of_isCycle hζ; exact ⟨B, hB⟩⟩

lemma multChart_cycle {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} (h : MultChart p ψ) {l : ℂ}
    (hl : l ∈ ball (0 : ℂ) 1) : ∃ ζ, IsCycle (ψ l) p ζ l :=
  by
  obtain ⟨B, hB⟩ := h.mult l hl
  have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩

section
variable (H : HybHol) {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} (hR : Rays R)
  (S : SatTuning T rot R) (F : SizeFacts T)

/-- charts of `T.main w` agree with the inverse multiplier map -/
lemma chart_eq {w : List T.P} {ψ₀ χ : ℂ → ℂ}
    (h0 :
      ∀ c ∈ T.main w,
        ∀ ζ,
          (f c)^[T.wordPeriod w] ζ = ζ →
            ‖mult (T.wordPeriod w) c ζ‖ < 1 → ψ₀ (mult (T.wordPeriod w) c ζ) = c)
    (h1 : ∀ l ∈ ball (0 : ℂ) 1, χ l ∈ T.main w ∧ ∃ ζ, IsCycle (χ l) (T.wordPeriod w) ζ l) :
    EqOn χ ψ₀ (ball 0 1) := fun l hl =>
  by
  obtain ⟨h2, ζ, h3⟩ := h1 l hl
  have h4 : mult (T.wordPeriod w) (χ l) ζ = l :=
    (hasDerivAt_iterate _ _ _).deriv.symm.trans h3.mult
  have := h0 _ h2 ζ h3.fix (by rw [h4]; exact mem_ball_zero_iff.1 hl)
  rw [h4] at this; exact this.symm

include H hR S in
/-- the tuned parameter `τ_w(cardioid(l))` has a cycle of period `n` and multiplier `l` -/
lemma comp_cycle [T.Quarter] {w : List T.P} (hw : ∀ j ∈ w, T.satellite j) {l : ℂ}
    (hl : ‖l‖ < 1) {y : M} (hy : (y : ℂ) = Chart.cardioid l) :
    ((T.comp w y : M) : ℂ) ∈ T.main w ∧
      ∃ ζ, IsCycle (T.comp w y : M) (T.wordPeriod w) ζ l :=
  by
  constructor
  · have : (y : ℂ) ∈ T.main [] := by rw [SatFam.main_nil, hy]; exact ⟨l, mem_ball_zero_iff.2 hl,
      rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := this
    have hu' : u = y := Subtype.ext h
    exact ⟨_, ⟨y, hu' ▸ hu, rfl⟩, rfl⟩
  · have h1 := cardioid_cycle l
    rw [← hy] at h1
    obtain ⟨ζ, hζ⟩ := word_cycle H hR S.simple (hy ▸ cardioid_ne hl) h1 hl w hw
    exact ⟨ζ, by simpa using hζ⟩

include H hR S F in
/--
**A multiplier chart of `T.main w` has the boundary values given by the tuning map**: internal
angles are preserved.
-/
theorem chart_lim [T.Quarter] {w : List T.P} (hw : ∀ j ∈ w, T.satellite j) {χ : ℂ → ℂ}
    (h1 : ∀ l ∈ ball (0 : ℂ) 1, χ l ∈ T.main w ∧ ∃ ζ, IsCycle (χ l) (T.wordPeriod w) ζ l)
    {ξ : ℂ} {y : M} (hy : (y : ℂ) = Chart.cardioid ξ) :
    Tendsto χ (𝓝[ball 0 1] ξ) (𝓝 (T.comp w y : M)) := by
  classical
  obtain ⟨ψ₀, -, h0⟩ := F.mult w
  let g : ℂ → M := fun l => if h : Chart.cardioid l ∈ M then ⟨_, h⟩ else y
  have hg : ∀ l ∈ ball (0 : ℂ) 1, ((g l : M) : ℂ) = Chart.cardioid l := fun l hl => by
    simp only [g, cardioid_mem (mem_ball_zero_iff.1 hl).le, dite_true]
  have h2 : Tendsto g (𝓝[ball 0 1] ξ) (𝓝 y) :=
    by
    rw [tendsto_subtype_rng, hy]
    refine
      (Chart.cardioid_diff.continuous.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).congr'
        ?_
    filter_upwards [self_mem_nhdsWithin] with l hl using (hg l hl).symm
  have h3 :
    Tendsto (fun l => ((T.comp w (g l) : M) : ℂ)) (𝓝[ball 0 1] ξ) (𝓝 (T.comp w y : M)) :=
    (continuous_subtypeVal.tendsto _).comp (((continuous_comp T w).tendsto y).comp h2)
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have h4 :=
    chart_eq (χ := fun l => ((T.comp w (g l) : M) : ℂ)) h0
      (fun l hl => comp_cycle H hR S hw (mem_ball_zero_iff.1 hl) (hg l hl)) hl
  exact h4.trans (chart_eq h0 h1 hl).symm

include S in
lemma root_snoc (w : List T.P) {i : T.P} (hi : T.satellite i) :
    ∃ y : M,
      (y : ℂ) = Chart.cardioid (Chart.e (rot i)) ∧ T.root (w ++ [i]) = (T.comp w y : M) :=
  ⟨T.τ i ⟨1 / 4, quarter_mem_M⟩, S.root_one i hi,
    congrArg Subtype.val (Prim.comp_snoc w i _)⟩

/-- the parent near the attaching point -/
structure Par (p : ℕ) (ξ r : ℂ) (ψ Ψ : ℂ → ℂ) : Prop where
  val : Ψ ξ = r
  an : AnalyticAt ℂ Ψ ξ
  der : deriv Ψ ξ ≠ 0
  good : Good Ψ p ξ

/-- a multiplier chart extends over every root of unity `≠ 1`, with the cycle -/
lemma exists_par (hU : Cusp.Uniformization) (hS : Near.Schottky) (hDH : Quad.Charts) {p : ℕ}
    [NeZero p] {ψ : ℂ → ℂ} (h : MultChart p ψ) {ξ r : ℂ} (h1 : ‖ξ‖ = 1) (h2 : ξ ≠ 1)
    (hr : Tendsto ψ (𝓝[ball 0 1] ξ) (𝓝 r)) : ∃ Ψ, Par p ξ r ψ Ψ :=
  by
  have hδ : 0 < ‖ξ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  obtain ⟨ρ, hρ⟩ :=
    exists_rad_nine (Crit.prop26 hU) (Crit.cor42 hU hS) (Crit.prop44 hU hS) (Crit.prop51 hU)
      (Crit.prop52 hU) _ hδ
  obtain ⟨Ψ, h3, h4⟩ := (prop_9_2 hDH hρ p h1 le_rfl).2.2.2.2 ψ h
  have hξ : ξ ∈ ball ξ ρ := mem_ball_self hρ.pos
  have han : AnalyticAt ℂ Ψ ξ := h3.diff.analyticAt (isOpen_ball.mem_nhds hξ)
  refine
    ⟨Ψ, ?_, han, Koebe.deriv_ne_zero_of_injOn isOpen_ball h3.diff h3.inj hξ,
      good_of_frequently han h2 ?_⟩
  · have : (𝓝[ball (0 : ℂ) 1] ξ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
        mem_closedBall_zero_iff, h1]
    refine
      tendsto_nhds_unique
        ((han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_) hr
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hξ)] with
      l a b using h4 ⟨a, b⟩
  · refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hξ)] with y hy
    obtain ⟨B, hB⟩ := h3.mult y hy
    have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩

/-- the canonical chart of `T.main w` -/
lemma exists_chart [T.Quarter] (F : SizeFacts T) (H : HybHol) (hR : Rays R)
    (S : SatTuning T rot R) {w : List T.P} (hw : ∀ j ∈ w, T.satellite j)
    [NeZero (T.wordPeriod w)] :
    ∃ ψ, MultChart (T.wordPeriod w) ψ ∧ ψ '' ball 0 1 = T.main w ∧ ψ 0 = T.center w :=
  by
  obtain ⟨ψ₀, U, h0⟩ := F.mult w
  refine ⟨ψ₀, multChart_of U.diff U.inj fun l hl => ?_, U.image, U.zero⟩
  have h1 := mem_ball_zero_iff.1 hl
  obtain ⟨h2, ζ, h3⟩ := comp_cycle H hR S hw h1 (y := ⟨_, cardioid_mem h1.le⟩) rfl
  have h4 : mult (T.wordPeriod w) (T.comp w ⟨_, cardioid_mem h1.le⟩ : M) ζ = l :=
    (hasDerivAt_iterate _ _ _).deriv.symm.trans h3.mult
  have h5 := h0 _ h2 ζ h3.fix (by rw [h4]; exact h1)
  rw [h4] at h5
  exact ⟨ζ, h5 ▸ h3⟩

lemma chart_mem {w : List T.P} [NeZero (T.wordPeriod w)] {ψ : ℂ → ℂ}
    (h : MultChart (T.wordPeriod w) ψ) (hi : ψ '' ball 0 1 = T.main w) :
    ∀ l ∈ ball (0 : ℂ) 1, ψ l ∈ T.main w ∧ ∃ ζ, IsCycle (ψ l) (T.wordPeriod w) ζ l :=
  fun l hl => ⟨hi ▸ ⟨l, hl, rfl⟩, multChart_cycle h hl⟩

lemma neZero_word (T : TuningData) (w : List T.P) : NeZero (T.wordPeriod w) :=
  ⟨by have := T.one_le_wordPeriod w; omega⟩

/-- the chart of `T.main (w ++ [i])` is attached at the root -/
lemma exists_child [T.Quarter] (F : SizeFacts T) (H : HybHol) (hR : Rays R)
    (S : SatTuning T rot R) {w : List T.P} {i : T.P} (hw : ∀ j ∈ w ++ [i], T.satellite j)
    [NeZero (T.wordPeriod w * T.period i)] :
    ∃ ψ,
      Attached (T.wordPeriod w) (T.period i) (T.root (w ++ [i])) ψ ∧
        ψ '' ball 0 1 = T.main (w ++ [i]) ∧ ψ 0 = T.center (w ++ [i]) :=
  by
  have := neZero_word T (w ++ [i])
  obtain ⟨ψ, h1, h2, h3⟩ := exists_chart F H hR S hw
  have h4 :=
    chart_lim H hR S F hw (chart_mem h1 h2) (ξ := 1) (y := ⟨1 / 4, quarter_mem_M⟩)
      (by simp only [Chart.cardioid]; norm_num)
  have h5 : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
      mem_closedBall_zero_iff, norm_one]
  refine ⟨ψ, ⟨?_, h4.mapClusterPt⟩, h2, h3⟩
  refine multChart_of h1.diff h1.inj fun l hl => ?_
  have := multChart_cycle h1 hl
  rwa [Prim.wordPeriod_snoc] at this

/--
**`SatLink` from the definition of the tuning maps**: tuning preserves internal angles and takes
satellites to satellites.
-/
theorem satLink [T.Quarter] (B' : SatTextbook) (H : HybHol) (hR : Rays R)
    (S : SatTuning T rot R) (F : SizeFacts T) : SatLink T rot
    where
  prim := S.prim
  root := fun w i hw hi ψ _ h1 h2 =>
    by
    obtain ⟨y, h3, h4⟩ := root_snoc S w hi
    rw [h4]; exact chart_lim H hR S F hw (chart_mem h1 h2) h3
  image := fun w i hw hi ψ _ hA => by
    have := neZero_word T w
    obtain ⟨y, h3, h4⟩ := root_snoc S w hi
    obtain ⟨ψp, a1, a2, -⟩ := exists_chart F H hR S hw
    have hq := T.two_le_period i
    have hξ : ‖Chart.e (rot i)‖ = 1 := Chart.norm_e _
    obtain ⟨Ψ, P⟩ :=
      exists_par B'.unif B'.schottky B'.charts a1 hξ (ne_one_of_prim hq (S.prim i hi))
        (chart_lim H hR S F hw (chart_mem a1 a2) h3)
    obtain ⟨ψ', b1, b2, -⟩ := exists_child F H hR S (RecordWire.sat_snoc hw hi)
    rw [h4, ← P.val] at hA b1
    rw [← b2]
    exact
      ((exists_attached B'.leauFatou B'.charts hq (S.prim i hi) P.an P.der P.good).2 ψ ψ' hA
          b1).image_eq

end
end MLC.ParamFacts
end

section
/-! ## 3. Non-repelling cycles and closures of hyperbolic components -/

open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Fib MLC.Pseudo MLC.Quad MLC.SatRoot MLC.SatFam

/--
PROVED (`MilS.rootBoundary`): a parameter with a parabolic cycle of multiplier `1` and period `p`
(so of ray period `p`) lies on the boundary of a hyperbolic component of period `p`: "Every
parabolic point of ray period `n = rp` is
on the boundary of one and only one hyperbolic component of period `n`" [Mil00b, Lemma 6.3], here
for `r = 1`. The component is given by its multiplier chart [Mil00b, Theorem 6.5]. Uniqueness is
not used.
-/
def RootBoundary : Prop :=
  ∀ (c z : ℂ) (p : ℕ) [NeZero p],
    IsCycle c p z 1 → ∃ ψ, MultChart p ψ ∧ c ∈ closure (ψ '' ball 0 1)

lemma att_of_cycle {c z m : ℂ} {p : ℕ} (h : IsCycle c p z m) (hm : ‖m‖ < 1) : c ∈ Att :=
  ⟨p, h.pos, z, h.fix, by rw [h.mult]; exact hm⟩

lemma inHyp_of {S : Set ℂ} (hS : IsPreconnected S) (h : S ⊆ Att) {c : ℂ}
    (hc : c ∈ closure S) : InHyp c :=
  by
  obtain ⟨a, ha⟩ : S.Nonempty := closure_nonempty_iff.1 ⟨c, hc⟩
  exact ⟨a, h ha, closure_mono (hS.subset_connectedComponentIn ha h) hc⟩

/-- the parameters with an attracting cycle of exact period `p` -/
def AttP (p : ℕ) : Set ℂ := {c | ∃ z m, IsCycle c p z m ∧ ‖m‖ < 1}

lemma chart_sub {p : ℕ} [NeZero p] {ψ : ℂ → ℂ} (h : MultChart p ψ) : ψ '' ball 0 1 ⊆ AttP p := by
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨ζ, hζ⟩ := multChart_cycle h hl
  exact ⟨ζ, l, hζ, mem_ball_zero_iff.1 hl⟩

lemma attP_sub {p : ℕ} : AttP p ⊆ Att := fun _ ⟨_, _, h, hm⟩ => att_of_cycle h hm

lemma attP_open (hDH : Quad.Charts) (p : ℕ) : IsOpen (AttP p) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨z, m, h, hm⟩
  have : NeZero p := ⟨h.pos.ne'⟩
  obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle h
  obtain ⟨ψ, h1, h2⟩ := hDH p c B (by rw [hB]; exact hm)
  have h3 : B.mult ∈ ball (0 : ℂ) 1 := by rw [hB]; exact mem_ball_zero_iff.2 hm
  have h4 : AnalyticAt ℂ ψ B.mult := h1.diff.analyticAt (isOpen_ball.mem_nhds h3)
  have h5 : deriv ψ B.mult ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h1.diff h1.inj h3
  have h6 : map ψ (𝓝 B.mult) = 𝓝 (ψ B.mult) := (h4.hasStrictDerivAt).map_nhds_eq h5
  refine mem_of_superset ?_ (chart_sub h1)
  rw [← h2, ← h6]
  exact image_mem_map (isOpen_ball.mem_nhds h3)

lemma attP_unique {c : ℂ} {p q : ℕ} (h : c ∈ AttP p) (h' : c ∈ AttP q) : p = q := by
  obtain ⟨z, m, h, hm⟩ := h; obtain ⟨z', m', h', hm'⟩ := h'
  have : NeZero p := ⟨h.pos.ne'⟩
  have : NeZero q := ⟨h'.pos.ne'⟩
  obtain ⟨B, -, h1, h2⟩ := cycle_of_isCycle h
  obtain ⟨W, -, h3, h4⟩ := cycle_of_isCycle h'
  have h5 := attracting_unique B W (by rwa [h1]) (by rwa [h3])
  rw [h2, h4] at h5
  have h6 : cyc c p z = cyc c q z' := by exact_mod_cast h5
  rw [← h.card, h6, h'.card]

/--
a fixed point of `f^n` with multiplier of modulus `≤ 1` belongs to a cycle with multiplier of
modulus `≤ 1`
-/
lemma exists_cycle {c w : ℂ} {n : ℕ} (hn : 0 < n) (h : (f c)^[n] w = w)
    (hd : ‖deriv (f c)^[n] w‖ ≤ 1) : ∃ p m, IsCycle c p w m ∧ ‖m‖ ≤ 1 :=
  by
  have h1 : IsPeriodicPt (f c) n w := h
  obtain ⟨e, he⟩ := h1.minimalPeriod_dvd
  have hp := h1.minimalPeriod_pos hn
  have C : IsCycle c (minimalPeriod (f c) w) w (deriv (f c)^[minimalPeriod (f c) w] w) :=
    ⟨hp, rfl, rfl⟩
  refine ⟨_, _, C, ?_⟩
  have h2 :=
    HasDerivAt.iterate _
      (((FinOrb.differentiable_f c).iterate (minimalPeriod (f c) w)) w).hasDerivAt C.fix e
  rw [← iterate_mul, ← he] at h2
  rw [h2.deriv, norm_pow] at hd
  have he0 : e ≠ 0 := by rintro rfl; omega
  by_contra hcon
  exact absurd hd (not_le.2 (one_lt_pow₀ (not_le.1 hcon) he0))

/-- limits of attracting cycles of one period do not repel -/
lemma closure_attP {p : ℕ} {c : ℂ} (h : c ∈ closure (AttP p)) : ¬AllRep c := fun hA =>
  by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 h
  choose ζ m hζ hm using hu
  have hp := (hζ 0).pos
  obtain ⟨B, hB⟩ := (isBounded_range_of_tendsto _ hlim).exists_norm_le
  obtain ⟨z, -, φ, hφ, hz⟩ :=
    tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + B)) (x := ζ)
      (fun k => by
        rw [mem_closedBall_zero_iff]
        have := (hζ k).norm_le; have := hB _ ⟨k, rfl⟩
        linarith)
  have h1 : Tendsto (fun k => (u (φ k), ζ (φ k))) atTop (𝓝 (c, z)) :=
    (hlim.comp hφ.tendsto_atTop).prodMk_nhds hz
  have hc : ∀ n, Tendsto (fun k => (f (u (φ k)))^[n] (ζ (φ k))) atTop (𝓝 ((f c)^[n] z)) :=
    fun n => ((contDiff_iter n).continuous.tendsto (c, z)).comp h1
  have h2 : (f c)^[p] z = z :=
    tendsto_nhds_unique (hc p) (hz.congr fun k => ((hζ (φ k)).fix).symm)
  have h3 : Tendsto (fun k => m (φ k)) atTop (𝓝 (deriv (f c)^[p] z)) :=
    by
    rw [(iter_deriv c z p).deriv]
    refine
      (tendsto_finsetProd (Finset.range p) fun j _ => (hc j).const_mul 2).congr fun k => ?_
    rw [← (hζ (φ k)).mult, (iter_deriv _ _ p).deriv]
  have h4 : ‖deriv (f c)^[p] z‖ ≤ 1 :=
    le_of_tendsto h3.norm (Eventually.of_forall fun k => (hm (φ k)).le)
  exact absurd (hA p hp z h2) (not_lt.2 h4)

/--
**[Jas26a, Lemma B.2]**, and its converse: `c` has a non-repelling cycle iff it lies in the
closure of a hyperbolic component. This is the field `clo` of `Fib.SchFacts`.
-/
theorem clo (B' : SatTextbook) (hb : RootBoundary) (c : ℂ) : ¬AllRep c ↔ InHyp c :=
  by
  constructor
  · intro h
    simp only [AllRep, not_forall, not_lt] at h
    obtain ⟨n, hn, w, hw, hd⟩ := h
    obtain ⟨p, m, C, hm⟩ := exists_cycle hn hw hd
    have : NeZero p := ⟨C.pos.ne'⟩
    rcases hm.lt_or_eq with h1 | h1
    · exact
        inHyp_of isPreconnected_singleton (singleton_subset_iff.2 (att_of_cycle C h1))
          (subset_closure (mem_singleton c))
    by_cases h2 : m = 1
    · subst h2
      obtain ⟨ψ, h3, h4⟩ := hb c w p C
      exact
        inHyp_of ((convex_ball _ _).isPreconnected.image _ h3.diff.continuousOn)
          ((chart_sub h3).trans attP_sub) h4
    · have hδ : 0 < ‖m - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
      obtain ⟨ρ, hρ⟩ :=
        exists_rad_nine (Crit.prop26 B'.unif) (Crit.cor42 B'.unif B'.schottky)
          (Crit.prop44 B'.unif B'.schottky) (Crit.prop51 B'.unif) (Crit.prop52 B'.unif) _ hδ
      obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle C
      have hmρ : m ∈ ball m ρ := mem_ball_self hρ.pos
      have P := prop_9_2 B'.charts hρ p h1 le_rfl
      obtain ⟨Ψ, h3, h4⟩ := P.1 c B (by rw [hB]; exact hmρ)
      rw [hB] at h4
      have h5 : ContinuousWithinAt Ψ (ball m ρ ∩ ball 0 1) m :=
        (h3.diff.continuousOn m hmρ).mono inter_subset_left
      have h6 : m ∈ closure (ball m ρ ∩ ball (0 : ℂ) 1) :=
        isOpen_ball.inter_closure
          ⟨hmρ, by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hm⟩
      refine
        inHyp_of (S := Ψ '' (ball m ρ ∩ ball 0 1))
          (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _
            (h3.diff.continuousOn.mono inter_subset_left))
          ?_ (h4 ▸ h5.mem_closure_image h6)
      rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
      obtain ⟨W, hW⟩ := h3.mult y hy
      have := isCycle_of_cycle W 0; rw [hW] at this
      exact att_of_cycle this (mem_ball_zero_iff.1 hy1)
  · rintro ⟨a, ha, hc⟩
    obtain ⟨n, hn, w, hw, hd⟩ := ha
    have ha : a ∈ Att := ⟨n, hn, w, hw, hd⟩
    have key : ∀ x ∈ Att, ∃ p, x ∈ AttP p := fun x ⟨n, hn, w, hw, hd⟩ =>
      by
      have h1 : IsPeriodicPt (f x) n w := hw
      obtain ⟨e, he⟩ := h1.minimalPeriod_dvd
      have C :
        IsCycle x (minimalPeriod (f x) w) w (deriv (f x)^[minimalPeriod (f x) w] w) :=
        ⟨h1.minimalPeriod_pos hn, rfl, rfl⟩
      refine ⟨_, w, _, C, ?_⟩
      have h2 :=
        HasDerivAt.iterate _
          (((FinOrb.differentiable_f x).iterate (minimalPeriod (f x) w)) w).hasDerivAt C.fix
          e
      rw [← iterate_mul, ← he] at h2
      rw [h2.deriv, norm_pow] at hd
      by_contra hcon
      exact absurd hd (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))
    obtain ⟨p, hp⟩ := key a ha
    have hU : IsPreconnected (connectedComponentIn Att a) :=
      isPreconnected_connectedComponentIn
    have h1 :=
      isPreconnected_iff_subset_of_disjoint.1 hU (AttP p) (⋃ q ∈ {q | q ≠ p}, AttP q)
        (attP_open B'.charts p) (isOpen_biUnion fun q _ => attP_open B'.charts q)
        (fun x hx =>
          by
          obtain ⟨q, hq⟩ := key x (connectedComponentIn_subset _ _ hx)
          by_cases h : q = p
          · exact Or.inl (h ▸ hq)
          · exact Or.inr (mem_iUnion₂.2 ⟨q, h, hq⟩))
        (by
          ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          rintro - h2 h3
          obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 h3
          exact hq (attP_unique h4 h2))
    have h2 : connectedComponentIn Att a ⊆ AttP p :=
      h1.resolve_right fun h =>
        by
        obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn ha))
        exact hq (attP_unique h4 hp)
    exact closure_attP (closure_mono h2 hc)

end MLC.ParamFacts
end

section
/-! ## 4. The statements of [Mil00b], and the angle `1/(2^q - 1)` -/

open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Fib MLC.Pseudo MLC.Quad MLC.SatRoot MLC.SatFam MLC.RecordWire
open MLC.Crossing (rayG cut ExtMap)
open MLC.AMap (SatCore)
open MLC.SatAll (Wake)

/--
`c` is a satellite parabolic parameter: `z` has period `p` and multiplier `e(a/q)`, `a/q` in
lowest terms, `q ≥ 2`. The orbit of `z` has a portrait of orbit period `p` and ray period `p q`.
-/
structure SatPar (c : ℂ) (p q : ℕ) (z : ℂ) (a : ℕ) : Prop where
  cyc : IsCycle c p z (Chart.e ((a : ℝ) / q))
  cop : a.Coprime q
  lt : a < q
  two_le : 2 ≤ q

/-- `(t, t')` is the **characteristic arc** of the portrait of the orbit of `z`: the shortest of
the arcs between angles of dynamic rays that land at a common point of the orbit
[Mil00b, Lemma 2.6 and the definition after it; Theorem 1.1]. For landing angles `s < s'` in `[0,
1)` of one point the circle is cut into arcs of lengths `s' - s` and `1 - (s' - s)`, each a union
of
complementary arcs. -/
structure CharArc (R : ℂ → ℝ → ℝ → ℂ) (c : ℂ) (z : ℂ) (t t' : ℝ) : Prop where
  pos : 0 < t
  lt : t < t'
  lt_one : t' < 1
  pair : ∃ j, Lands R c t ((f c)^[j] z) ∧ Lands R c t' ((f c)^[j] z)
  short : ∀ j s s', 0 ≤ s → s < s' → s' < 1 → Lands R c s ((f c)^[j] z) → Lands R c s' ((f c)^[j]
      z) → t' - t ≤ s' - s ∧ t' - t ≤ 1 - (s' - s)

/--
**The wake `W_P`**: the component, in the complement of the two parameter rays that land at the
root, that contains the parameter rays with angles in the characteristic arc [Mil00b, Theorem 1.2
and the definitions after it].
-/
noncomputable def WP (Φ : ℂ → ℂ) (t t' : ℝ) (c : ℂ) : Set ℂ :=
  connectedComponentIn (cut Φ t t' c)ᶜ (rayG Φ ((t + t') / 2) 1)

/--
**Statements of [Mil00b]** (Milnor, *Periodic orbits, externals rays and the Mandelbrot set*,
arXiv math/9905169), for satellite portraits. ALL FIELDS ARE PROVED where used
(`Orbit.Mil00bL.full`), one for each cited statement.
`Φ` is the exterior map of `M`, `R c θ` the dynamic ray of angle `θ`. No field mentions tuning.
-/
structure Mil00b (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  /--
  Theorem 1.4 (parabolic portraits are non-trivial), Lemma 2.6 (there is a shortest arc); `0 < t₋
  < t₊ < 1` is stated before Theorem 1.2 and in the remark after Lemma 2.6
  -/
  arc : ∀ {c z p q a}, SatPar c p q z a → ∃ t t', CharArc R c z t t'
  /--
  Lemma 2.3(3) and Definition 2.12: all angles of the portrait have the exact period `r p` under
  doubling, `r` the denominator of the rotation number; `r = q`: Section 4, the lines before
  Theorem 4.1 (the multiplier is a primitive `r`-th root of unity, and the ray period is `r p`)
  -/
  period :
    ∀ {c z p q a},
      SatPar c p q z a →
        ∀ j θ,
          Lands R c θ ((f c)^[j] z) →
            (∃ m : ℤ, 2 ^ (p * q) * θ = θ + m) ∧
              ∀ k, 0 < k → k < p * q → ∀ m : ℤ, 2 ^ k * θ ≠ θ + m
  /--
  Lemma 2.7, satellite case (exactly `r = q` rays land at each point), and Definition 2.12 with
  Remark 6.4 (`f^p` moves them by `a` places if the multiplier is `e(a/q)`)
  -/
  rotation :
    ∀ {c z p q a},
      SatPar c p q z a →
        ∃ s : ℕ → ℝ,
          (∀ j < q, 0 ≤ s j ∧ s j < 1) ∧
            (∀ i j, i < j → j < q → s i < s j) ∧
              (∀ θ, 0 ≤ θ → θ < 1 → (Lands R c θ z ↔ ∃ j < q, θ = s j)) ∧
                ∀ j < q, ∃ m : ℤ, 2 ^ p * s j = s ((j + a) % q) + m
  /--
  Theorem 1.2: the parameter rays with the two characteristic angles land at the root, the
  parameter with a parabolic orbit with this portrait
  -/
  land :
    ∀ {c z p q a t t'}, SatPar c p q z a → CharArc R c z t t' → PLands Φ t c ∧ PLands Φ t' c
  /--
  Remark 9.4: exactly two parameter rays land at a satellite root point; here for the angles that
  are periodic or preperiodic under doubling
  -/
  only :
    ∀ {c z p q a t t'},
      SatPar c p q z a →
        CharArc R c z t t' →
          ∀ x : ℝ,
            (∃ l n : ℕ, 0 < n ∧ ∃ m : ℤ, 2 ^ (l + n) * x = 2 ^ l * x + m) →
              PLands Φ x c → ∃ m : ℤ, x = t + m ∨ x = t' + m
  /--
  the definitions after Theorem 1.2: the characteristic arc consists of all angles of parameter
  rays contained in `W_P`
  -/
  outside :
    ∀ {c z p q a t t'},
      SatPar c p q z a →
        CharArc R c z t t' → ∀ x ∈ Ioo t' (t + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ WP Φ t t' c
  /--
  Lemma 6.1: the hyperbolic component of period `r p` with the satellite root `c` on its boundary
  lies inside the wake
  -/
  inside :
    ∀ {c z p q a t t'} [NeZero (p * q)],
      SatPar c p q z a →
        CharArc R c z t t' → ∀ ψ, Attached p q c ψ → ψ '' ball 0 1 ⊆ WP Φ t t' c
  /--
  Corollary 9.2: the orbit that is attracting in the parent component continues holomorphically to
  the wake of the parent, and is repelling in the wake `W_Q` of the satellite. `SatCore` says that
  `ψ` is the chart of
    the satellite attached at internal angle `ξ` to the component with chart `ψp`; its root is `ψ
    1`. As `SatFam.PortraitFacts.wake`, with the wake named.
  -/
  orbit :
    ∀ {κ εF : ℝ} {ψp ψ : ℂ → ℂ} {p q : ℕ} {ξ : ℂ} {V : ℂ → ℂ} {z : ℂ} {a : ℕ} {t t' : ℝ},
      κ ∈ Ioo (0 : ℝ) (1 / 2) →
        SatCore κ εF ψp ψ p q ξ V →
          SatPar (ψ 1) p q z a →
            CharArc R (ψ 1) z t t' →
              ∃ mm, Wake ψp ψ mm (WP Φ t t' (ψ 1)) ∧ DifferentiableOn ℂ mm (WP Φ t t' (ψ 1))
  /--
  Corollary 9.3 for the zero portrait, whose limb is `M` and whose root is `1/4`: a limb without
  its root is connected
  -/
  limb : IsPreconnected (M \ {1 / 4})
  /-- Lemma 6.3 -/
  boundary : RootBoundary

/-- **Tuning of external angles, and completeness of the list of satellites.** ALL FIELDS ARE
PROVED where used (`Tn.Sys.angleTuning`).
* `tune`: [Dou86, Section 7, Theorem 2], as `RecordWire.Param.tune`: if the ray of angle `0.x x x
  ...` (binary) lands at `y ∈ M`, then the ray of the angle in which the digits `0`, `1` are
  replaced by the words `A`, `B`
  lands at the tuned point; here `A`, `B` are any numbers with `A/(2^n - 1)`, `B/(2^n - 1)` the
  characteristic angles at the root of the copy, of period `n`;
* `all`: every satellite of the main cardioid with internal angle `1/q` belongs to `T` (a property
  of the tuning data: `T` lists all prime copies). -/
structure AngleTuning (T : TuningData) (rot : T.P → ℝ) (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) : Prop where
  tune : ∀ v i, (∀ j ∈ v ++ [i], T.satellite j) → ∀ (z : ℂ) (a A B : ℕ), SatPar (T.root (v ++
      [i])) (T.wordPeriod v) (T.period i) z a →
    CharArc R (T.root (v ++ [i])) z (A / (2 ^ T.wordPeriod (v ++ [i]) - 1)) (B / (2 ^ T.wordPeriod
        (v ++ [i]) - 1)) →
    ∀ x : List ℕ, x ≠ [] → (∀ b ∈ x, b = 0 ∨ b = 1) → ∀ y : M, Tendsto (rayG Φ (Sib.ang 1 x))
        (𝓝[>] 0) (𝓝 (y : ℂ)) →
      Tendsto (rayG Φ (Sib.ang (T.wordPeriod (v ++ [i])) (x.map fun b => if b = 0 then A else B)))
          (𝓝[>] 0) (𝓝 ((T.comp (v ++ [i]) y : M) : ℂ))
  all : ∀ q : ℕ, 2 ≤ q → ∃ i, T.satellite i ∧ Chart.e (rot i) = Chart.e (1 / q)

/-! ### The angle `1/(2^q - 1)` -/

/--
the angles of a fixed point of rotation number `1/q` are `u, 2u, ..., 2^(q-1) u` with `u = 1/(2^q
- 1)`
-/
lemma angles_eq {q : ℕ} (hq : 2 ≤ q) {s : ℕ → ℝ} (h1 : ∀ j < q, 0 ≤ s j ∧ s j < 1)
    (h2 : ∀ i j, i < j → j < q → s i < s j)
    (h3 : ∀ j < q, ∃ m : ℤ, 2 ^ 1 * s j = s ((j + 1) % q) + m) :
    s 0 = 1 / (2 ^ q - 1) ∧ ∀ j < q, s j = 2 ^ j * s 0 :=
  by
  have step : ∀ j, j + 1 < q → s (j + 1) = 2 * s j := fun j hj =>
    by
    obtain ⟨m, hm⟩ := h3 j (by omega)
    rw [Nat.mod_eq_of_lt hj, pow_one] at hm
    have a1 := h1 j (by omega); have a2 := h1 (j + 1) hj;
    have a3 := h2 j (j + 1) (by omega) hj
    have b1 : (-1 : ℝ) < m := by linarith
    have b2 : (m : ℝ) < 1 := by linarith
    have b3 : m = 0 := by
      have c1 : (-1 : ℤ) < m := by exact_mod_cast b1
      have c2 : m < (1 : ℤ) := by exact_mod_cast b2
      omega
    rw [b3] at hm; push_cast at hm; linarith
  have all : ∀ j < q, s j = 2 ^ j * s 0 := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih => intro hj; rw [step j hj, ih (by omega), pow_succ]; ring
  refine ⟨?_, all⟩
  obtain ⟨m, hm⟩ := h3 (q - 1) (by omega)
  rw [show (q - 1 + 1) % q = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self], pow_one,
    all (q - 1) (by omega)] at hm
  have e : (2 : ℝ) * (2 ^ (q - 1) * s 0) = 2 ^ q * s 0 := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have a0 := h1 0 (by omega); have a1 := h1 (q - 1) (by omega);
  have a2 := h2 0 1 one_pos (by omega)
  have a3 := all 1 (by omega)
  rw [all (q - 1) (by omega)] at a1
  have hs : 0 < s 0 := by rw [a3] at a2; linarith
  have hpow : (4 : ℝ) ≤ 2 ^ q := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  rw [e] at hm
  have b0 : 0 < (m : ℝ) := by nlinarith
  have b1 : (m : ℝ) < 2 := by linarith
  have b3 : m = 1 := by
    have c1 : (0 : ℤ) < m := by exact_mod_cast b0
    have c2 : m < (2 : ℤ) := by exact_mod_cast b1
    omega
  rw [b3] at hm; push_cast at hm
  rw [eq_div_iff (by linarith)]; linarith

/--
**From the proof of [Jas26b, Proposition 14.1(b)]**: the ray of angle `1/(2^q - 1)` lands at the
point of internal angle `1/q` of the main cardioid.
-/
theorem first {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} (A : Mil00b Φ R) {q : ℕ} (hq : 2 ≤ q) :
    PLands Φ (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q))) :=
  by
  have P : SatPar (Chart.cardioid (Chart.e (1 / q))) 1 q (Chart.e (1 / q) / 2) 1 :=
    ⟨by simpa using cardioid_cycle (Chart.e (1 / q)), Nat.coprime_one_left q, by omega, hq⟩
  obtain ⟨t, t', C⟩ := A.arc P
  obtain ⟨s, h1, h2, h3, h4⟩ := A.rotation P
  obtain ⟨h5, h6⟩ := angles_eq hq h1 h2 h4
  have hfix :
    ∀ j,
      (f (Chart.cardioid (Chart.e (1 / q))))^[j] (Chart.e (1 / q) / 2) =
        Chart.e (1 / q) / 2 :=
    fun j => iterate_fixed P.cyc.fix j
  obtain ⟨j, h7, h8⟩ := C.pair
  rw [hfix] at h7 h8
  obtain ⟨i, hi, e1⟩ := (h3 t C.pos.le (C.lt.trans C.lt_one)).1 h7
  obtain ⟨k, hk, e2⟩ := (h3 t' (C.pos.trans C.lt).le C.lt_one).1 h8
  have l0 := (h3 (s 0) (h1 0 (by omega)).1 (h1 0 (by omega)).2).2 ⟨0, by omega, rfl⟩
  have l1 := (h3 (s 1) (h1 1 (by omega)).1 (h1 1 (by omega)).2).2 ⟨1, by omega, rfl⟩
  have h9 :=
    (C.short 0 (s 0) (s 1) (h1 0 (by omega)).1 (h2 0 1 one_pos (by omega))
        (h1 1 (by omega)).2 l0 l1).1
  have hik : i < k := by
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h | h
    · have := h2 k i h hi; rw [← e1, ← e2] at this; exact lt_asymm this C.lt
    · subst h; rw [e1, e2] at C; exact lt_irrefl _ C.lt
  have hs : 0 < s 0 := by have := h2 0 1 one_pos (by omega); rw [h6 1 (by omega)] at this; linarith
  have hi0 : i = 0 := by
    by_contra hne
    rw [e1, e2, h6 i hi, h6 k hk, h6 1 (by omega)] at h9
    have a1 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hik
    have a2 : (2 : ℝ) ^ 1 ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at a1
    nlinarith
  rw [← h5, show s 0 = t by rw [e1, hi0]]
  exact (A.land P C).1

end MLC.ParamFacts
end

section
/-! ## 5. `Param` and `CopyWake` -/

open Set Filter Topology Metric Complex Function

namespace MLC.ParamFacts
open MLC.FinOrb MLC.Fib MLC.Pseudo MLC.Quad MLC.SatRoot MLC.SatFam MLC.RecordWire
open MLC.Crossing (rayG cut ExtMap)
open MLC.AMap (SatCore)
open MLC.SatAll (Wake)

/-! ### The angles at the roots of satellite words -/

/--
`A w`, `B w` are the numbers with `A w/(2^n - 1)`, `B w/(2^n - 1)` the characteristic angles at
the root of `T.main w`, for all satellite words `w = v ++ [i]`
-/
def Words (T : TuningData) (R : ℂ → ℝ → ℝ → ℂ) (A B : List T.P → ℕ) : Prop :=
  ∀ v i,
    (∀ j ∈ v ++ [i], T.satellite j) →
      ∃ z a,
        SatPar (T.root (v ++ [i])) (T.wordPeriod v) (T.period i) z a ∧
          CharArc R (T.root (v ++ [i])) z (tA T A (v ++ [i])) (tA T B (v ++ [i]))

section
variable {T : TuningData} {rot : T.P → ℝ} {Φ : ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ}

/--
the root of a satellite word is a satellite parabolic parameter, of orbit period `n₋` and ray
period `n`
-/
theorem word_par [T.Quarter] (B' : SatTextbook) (H : HybHol) (hR : Rays R)
    (S : SatTuning T rot R) (F : SizeFacts T) {v : List T.P} {i : T.P}
    (hw : ∀ j ∈ v ++ [i], T.satellite j) :
    ∃ z a, SatPar (T.root (v ++ [i])) (T.wordPeriod v) (T.period i) z a :=
  by
  have hv : ∀ j ∈ v, T.satellite j := fun j hj => hw j (List.mem_append_left _ hj)
  have hi : T.satellite i := hw i (by simp)
  have hq := T.two_le_period i
  have := neZero_word T v
  obtain ⟨y, h3, h4⟩ := root_snoc S v hi
  obtain ⟨ψp, a1, a2, -⟩ := exists_chart F H hR S hv
  obtain ⟨Ψ, P⟩ :=
    exists_par B'.unif B'.schottky B'.charts a1 (Chart.norm_e _)
      (ne_one_of_prim hq (S.prim i hi)) (chart_lim H hR S F hv (chart_mem a1 a2) h3)
  obtain ⟨z, -, hz⟩ := P.good
  have h5 := hz.self_of_nhds
  rw [P.val, ← h4] at h5
  obtain ⟨a, ha, hc, he⟩ := (Complex.isPrimitiveRoot_iff _ _ (by omega)).1 (S.prim i hi)
  refine ⟨z (Chart.e (rot i)), a, ⟨?_, hc, ha, hq⟩⟩
  have : Chart.e ((a : ℝ) / T.period i) = Chart.e (rot i) := by rw [← he, Chart.e]; push_cast; rfl
  rw [this]; exact h5

/-- an angle in `(0, 1)` of period dividing `n` is `A/(2^n - 1)` -/
lemma exists_num {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (h : ∃ m : ℤ, 2 ^ n * t = t + m) : ∃ A : ℕ, t = A / ((2 : ℝ) ^ n - 1) :=
  by
  obtain ⟨m, hm⟩ := h
  have h1 : (2 : ℝ) ≤ 2 ^ n := by
    calc
      (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h2 : 0 < (m : ℝ) := by nlinarith
  have h3 : 0 < m := by exact_mod_cast h2
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le h3.le
  refine ⟨A, ?_⟩
  rw [eq_div_iff (by linarith)]
  push_cast at hm; linarith

/-- **The binary words exist** (the angles have period `n`, [Jas26b, Proposition 14.1(a)])
-/
theorem exists_words [T.Quarter] (A : Mil00b Φ R) (B' : SatTextbook) (H : HybHol)
    (hR : Rays R) (S : SatTuning T rot R) (F : SizeFacts T) : ∃ a b, Words T R a b :=
  by
  have key :
    ∀ w : List T.P,
      ∃ a b : ℕ,
        ∀ v i,
          w = v ++ [i] →
            (∀ j ∈ v ++ [i], T.satellite j) →
              ∃ z e,
                SatPar (T.root w) (T.wordPeriod v) (T.period i) z e ∧
                  CharArc R (T.root w) z (a / ((2 : ℝ) ^ T.wordPeriod w - 1))
                    (b / ((2 : ℝ) ^ T.wordPeriod w - 1)) :=
    fun w => by
    by_cases h : ∃ v i, w = v ++ [i] ∧ ∀ j ∈ v ++ [i], T.satellite j
    · obtain ⟨v, i, rfl, hw⟩ := h
      obtain ⟨z, e, P⟩ := word_par B' H hR S F hw
      obtain ⟨t, t', C⟩ := A.arc P
      obtain ⟨j, h1, h2⟩ := C.pair
      have hn := T.one_le_wordPeriod (v ++ [i])
      have p1 := (A.period P j t h1).1; have p2 := (A.period P j t' h2).1
      rw [← Prim.wordPeriod_snoc] at p1 p2
      obtain ⟨a, ha⟩ := exists_num hn C.pos p1
      obtain ⟨b, hb⟩ := exists_num hn (C.pos.trans C.lt) p2
      refine ⟨a, b, fun v' i' he _ => ?_⟩
      obtain ⟨rfl, h3⟩ := List.append_inj' he rfl
      obtain rfl : i = i' := by simpa using h3
      exact ⟨z, e, P, by rw [← ha, ← hb]; exact C⟩
    · exact ⟨0, 0, fun v i he hw => absurd ⟨v, i, he, hw⟩ h⟩
  choose a b hab using key
  exact ⟨a, b, fun v i hw => hab _ v i rfl hw⟩

/-- the wake of the component is the wake of the portrait -/
lemma wak_eq [T.Quarter] (A : Mil00b Φ R) (H : HybHol) (hR : Rays R) (S : SatTuning T rot R)
    (F : SizeFacts T) {a b : List T.P → ℕ} {v : List T.P} {i : T.P}
    (hw : ∀ j ∈ v ++ [i], T.satellite j) {z : ℂ} {e : ℕ}
    (P : SatPar (T.root (v ++ [i])) (T.wordPeriod v) (T.period i) z e)
    (C : CharArc R (T.root (v ++ [i])) z (tA T a (v ++ [i])) (tA T b (v ++ [i]))) :
    Wak T Φ a b (v ++ [i]) =
      WP Φ (tA T a (v ++ [i])) (tA T b (v ++ [i])) (T.root (v ++ [i])) :=
  by
  have hv := neZero_word T v
  have : NeZero (T.wordPeriod v * T.period i) :=
    ⟨mul_ne_zero hv.out (by have := T.two_le_period i; omega)⟩
  obtain ⟨ψ, h1, -, h3⟩ := exists_child F H hR S hw
  have h4 := A.inside P C ψ h1 ⟨0, mem_ball_self one_pos, rfl⟩
  rw [h3] at h4
  exact (connectedComponentIn_eq h4).symm

/--
**A copy without its root lies in the wake**: `M \ {1/4}` is connected, and so is its image under
the tuning map; the image does not meet the two rays, and it contains the center.
-/
theorem copy_sub_wake (hΦ : ExtMap Φ) (hM : IsPreconnected (M \ {1 / 4})) (w : List T.P)
    {t t' : ℝ} (h1 : PLands Φ t (T.root w)) (h2 : PLands Φ t' (T.root w)) :
    Subtype.val '' T.copy w ⊆
      insert (T.root w) (Crossing.wake Φ t t' (T.root w) (T.center w)) :=
  by
  set D : Set M := {y | (y : ℂ) ≠ 1 / 4}
  have hD : IsPreconnected D :=
    by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert hM using 1
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩
  have hI : IsPreconnected ((fun y => ((T.comp w y : M) : ℂ)) '' D) :=
    hD.image _ (continuous_subtypeVal.comp (continuous_comp T w)).continuousOn
  have hne : ∀ y ∈ D, ((T.comp w y : M) : ℂ) ≠ T.root w := fun y hy h =>
    hy (congrArg Subtype.val (T.comp_injective w (Subtype.ext h)))
  have hsub : (fun y => ((T.comp w y : M) : ℂ)) '' D ⊆ (cut Φ t t' (T.root w))ᶜ :=
    by
    rintro _ ⟨y, hy, rfl⟩ hc
    have h3 : ((T.comp w y : M) : ℂ) ∈ M ∩ cut Φ t t' (T.root w) := ⟨(T.comp w y).property, hc⟩
    have hrM : T.root w ∈ M := (T.comp w _).property
    rw [(line_cut hΦ hrM h1 h2).2] at h3
    exact hne y hy h3
  have h0 : T.center w ∈ (fun y => ((T.comp w y : M) : ℂ)) '' D :=
    ⟨⟨0, zero_mem_M⟩, by simp [D], rfl⟩
  have h5 := hI.subset_connectedComponentIn h0 hsub
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  by_cases hy : (y : ℂ) = 1 / 4
  · exact
      Or.inl
        (congrArg (fun u => ((T.comp w u : M) : ℂ))
          (Subtype.ext hy : y = ⟨1 / 4, quarter_mem_M⟩))
  · exact Or.inr (h5 ⟨y, hy, rfl⟩)

/--
**`Param` from [Mil00b], [Dou86] and the definition of tuning.** Together with `exists_words` this
proves the hypothesis `Param` of the top theorem.
-/
theorem param [T.Quarter] (A : Mil00b Φ R) (hΦ : ExtMap Φ) (H : HybHol) (hR : Rays R)
    (S : SatTuning T rot R) (D : AngleTuning T rot Φ R) (F : SizeFacts T)
    {a b : List T.P → ℕ} (W : Words T R a b) : RecordWire.Param T rot Φ a b :=
  by
  have split : ∀ w : List T.P, w ≠ [] → ∃ v i, w = v ++ [i] := fun w h =>
    ⟨w.dropLast, w.getLast h, (List.dropLast_append_getLast h).symm⟩
  have hpos : ∀ w : List T.P, (0 : ℝ) < 2 ^ T.wordPeriod w - 1 := fun w =>
    by
    have : (1 : ℝ) < 2 ^ T.wordPeriod w :=
      one_lt_pow₀ (by norm_num) (by have := T.one_le_wordPeriod w; omega)
    linarith
  have hland :
    ∀ w : List T.P,
      w ≠ [] →
        (∀ j ∈ w, T.satellite j) →
          PLands Φ (tA T a w) (T.root w) ∧ PLands Φ (tA T b w) (T.root w) :=
    fun w h0 hw => by
    obtain ⟨v, i, rfl⟩ := split w h0
    obtain ⟨z, e, P, C⟩ := W v i hw
    exact A.land P C
  refine
    ⟨?_, ?_, fun w h0 hw => (hland w h0 hw).1, fun w h0 hw => (hland w h0 hw).2, ?_, ?_, ?_,
      ?_, ?_, fun q hq => first A hq, D.all⟩
  · intro w h0 hw
    obtain ⟨v, i, rfl⟩ := split w h0
    obtain ⟨z, e, P, C⟩ := W v i hw
    have := C.lt
    rw [tA, tA, div_lt_div_iff_of_pos_right (hpos _)] at this
    exact_mod_cast this
  · intro w h0 hw
    obtain ⟨v, i, rfl⟩ := split w h0
    obtain ⟨z, e, P, C⟩ := W v i hw
    have := C.lt_one
    rw [tA, div_lt_one (hpos _)] at this
    have h1 : ((b (v ++ [i]) + 1 : ℕ) : ℝ) < ((2 ^ T.wordPeriod (v ++ [i]) : ℕ) : ℝ) := by
      push_cast; linarith
    have h2 : b (v ++ [i]) + 1 < 2 ^ T.wordPeriod (v ++ [i]) := by exact_mod_cast h1
    omega
  · intro w h0 hw x hr hx
    obtain ⟨v, i, rfl⟩ := split w h0
    obtain ⟨z, e, P, C⟩ := W v i hw
    exact A.only P C x hr hx
  · intro w h0 hw x hx G hG
    obtain ⟨v, i, rfl⟩ := split w h0
    obtain ⟨z, e, P, C⟩ := W v i hw
    rw [wak_eq A H hR S F hw P C]
    exact A.outside P C x hx G hG
  · intro w i hw hi κ εF ψp ψ ξ V hκ K h1 h2
    have hwi := sat_snoc hw hi
    obtain ⟨z, e, P, C⟩ := W w i hwi
    have hroot : ψ 1 = T.root (w ++ [i]) :=
      by
      have h3 :
        ∀ l ∈ ball (0 : ℂ) 1,
          ψ l ∈ T.main (w ++ [i]) ∧ ∃ ζ, IsCycle (ψ l) (T.wordPeriod (w ++ [i])) ζ l :=
        fun l hl => by
        obtain ⟨ζ, h4, h5⟩ := K.cyc l (mem_ball_zero_iff.1 hl)
        have hn : T.wordPeriod (w ++ [i]) = T.period i * T.wordPeriod w := by
          rw [Prim.wordPeriod_snoc, mul_comm]
        exact
          ⟨h2 ▸ ⟨l, hl, rfl⟩, ζ, by have := T.one_le_wordPeriod (w ++ [i]); omega, by
            rw [hn]; exact h4, by rw [hn]; exact h5⟩
      have h6 :=
        chart_lim H hR S F hwi h3 (ξ := 1) (y := ⟨1 / 4, quarter_mem_M⟩)
          (by simp only [Chart.cardioid]; norm_num)
      have h7 : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero,
          mem_closedBall_zero_iff, norm_one]
      have h8 : ContinuousAt ψ 1 :=
        (K.chart.diff.differentiableAt
            (isOpen_ball.mem_nhds
              (by rw [mem_ball_zero_iff, norm_one]; linarith [hκ.1]))).continuousAt
      exact tendsto_nhds_unique (h8.tendsto.mono_left nhdsWithin_le_nhds) h6
    rw [wak_eq A H hR S F hwi P C]
    rw [← hroot] at P C ⊢
    exact A.orbit hκ K P C
  · intro w i hw hi
    obtain ⟨h1, h2⟩ := hland (w ++ [i]) (by simp) (sat_snoc hw hi)
    exact copy_sub_wake hΦ A.limb (w ++ [i]) h1 h2
  · intro w h0 hw x hx hb y hy
    obtain ⟨v, i, rfl⟩ := split w h0
    obtain ⟨z, e, P, C⟩ := W v i hw
    exact D.tune v i hw z e _ _ P C x hx hb y hy

end
end MLC.ParamFacts
end
