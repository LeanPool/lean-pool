/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.JulExt
public import LeanPool.MandelbrotLocalConnectivity.StarRotC

/-!
# All external rays at a vertex

`allRays : Ident.RiemannMapping → ArmWire.AllRays`: if `k ≥ 2` rays that the return map permutes
with rotation number `ν / k`, `ν` prime to `k`, land at the periodic point `v`, no other ray lands
at `v`.
(compare [Mil00b, Lemma 2.7]).
* `fixed`: every ray at `v` is fixed by `f^{nk}`: its orbit is monotone in the gap between two of
  the `k` rays, and multiplication by `2^{nk}` is expanding.
* `two_cycles`: a further ray `θ` divides the gaps into two cycles of gaps, `A` and `B`. The
  shortest gap `I_A` of the first cycle is the image of a gap longer than `1/2`, and `I_B`
  similarly. If they are at the same
  point, their preimages are disjoint and longer than `1/2`. If they are at different points `x`,
  `x'`, the rays at `x'` are in one gap at `x`; if this gap is `I_A`, then one of the two disjoint
  `A`-gaps at `x'` is contained
  in `I_A`, a contradiction; similarly for `I_B`; and if `I_A`, `I_B` are disjoint, the rays that
  bound their preimages cross.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.HypJ
open MLC.StarRot MLC.FinOrb MLC.ArcOrder MLC.CoverFacts

/-! ## 1. The external rays of a Böttcher map -/

variable {c : ℂ} {Φ : ℂ → ℂ}

lemma boe_neg (hΦ : Boettcher c Φ) {w : ℂ} (hw : 1 < ‖w‖) : Φ (-w) = -Φ w := by
  have hw' : 1 < ‖-w‖ := by rwa [norm_neg]
  have h1 := hΦ.step (-w) hw'
  rw [neg_sq, ← hΦ.step w hw, f_eq_iff] at h1
  refine h1.resolve_left fun h => ?_
  have h2 : -w = w := hΦ.inj hw' hw h
  have h3 : (2 : ℂ) * w = 0 := by linear_combination -h2
  rw [(mul_eq_zero.1 h3).resolve_left two_ne_zero, norm_zero] at hw; linarith

lemma boe_open (hΦ : Boettcher c Φ) {V : Set ℂ} (hV : IsOpen V) (hV1 : ∀ w ∈ V, 1 < ‖w‖) :
    IsOpen (Φ '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  rw [←
    ((hΦ.diff.analyticAt (isOpen_out.mem_nhds (hV1 w hw))).hasStrictDerivAt).map_nhds_eq
      (Koebe.deriv_ne_zero_of_injOn isOpen_out hΦ.diff hΦ.inj (hV1 w hw))]
  exact image_mem_map (hV.mem_nhds hw)

/-- the external rays of `f_c` form a system `StarRot.Dyn`, without further hypotheses -/
theorem boe_dyn (hΦ : Boettcher c Φ) :
    Dyn (Crossing.rayG Φ) {z | Gr c z = 0} (f c) (Gr c) :=
  by
  have hn : ∀ θ t : ℝ, ‖exp (t + 2 * π * I * θ)‖ = Real.exp t := fun θ t =>
    Crossing.norm_exp_ray θ t
  have h1 : ∀ θ t : ℝ, 0 < t → 1 < ‖exp (t + 2 * π * I * θ)‖ := fun θ t ht => by
    rw [hn]
    exact Real.one_lt_exp_iff.2 ht
  have gr : ∀ θ t, 0 < t → Gr c (Crossing.rayG Φ θ t) = t := fun θ t ht => by
    rw [Crossing.rayG, Gr_boettcher hΦ (h1 θ t ht), hn, Real.log_exp]
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have he :
    ∀ θ t : ℝ, (t + 2 * π * I * θ : ℂ).re = t ∧ (t + 2 * π * I * θ : ℂ).im = 2 * π * θ :=
    fun θ t => by constructor <;> simp
  refine
    { cont := ?_, opn := fun O hO hOo => ?_, inj := fun θ θ' t t' ht ht' => ?_,
      inf := fun B hB => ?_, esc := fun θ t ht h => ?_, step := fun θ t ht => ?_,
      neg := fun θ t ht => ?_, Pc := f_cont c, gc := Delay.Gr_continuous c, gr := gr,
      gK := fun w hw => hw, PK := fun w hw => ?_, nK := fun w hw => ?_ }
  · exact
      hΦ.diff.continuousOn.comp (f := fun q : ℝ × ℝ => exp (q.2 + 2 * π * I * q.1))
        (by fun_prop) fun q hq => h1 _ _ hq.2
  · let O' : Set ℂ := {ζ | (ζ.im / (2 * π), ζ.re) ∈ O}
    have hO' : IsOpen O' :=
      hOo.preimage (f := fun ζ : ℂ => (ζ.im / (2 * π), ζ.re)) (by fun_prop)
    have e : (fun q : ℝ × ℝ => Crossing.rayG Φ q.1 q.2) '' O = Φ '' (exp '' O') :=
      by
      ext z; constructor
      · rintro ⟨⟨θ, t⟩, h, rfl⟩
        refine ⟨_, ⟨t + 2 * π * I * θ, ?_, rfl⟩, rfl⟩
        change (_, _) ∈ O
        rw [(he θ t).1, (he θ t).2, mul_div_cancel_left₀ _ hp]; exact h
      · rintro ⟨_, ⟨ζ, h, rfl⟩, rfl⟩
        refine ⟨_, h, ?_⟩
        simp only [Crossing.rayG]
        congr 2
        apply Complex.ext
        · rw [(he _ _).1]
        · rw [(he _ _).2]; field_simp
    rw [e]
    refine boe_open hΦ (isOpenMap_exp _ hO') ?_
    rintro _ ⟨ζ, h, rfl⟩; rw [norm_exp]; exact Real.one_lt_exp_iff.2 (hO h).2
  · constructor
    · intro h
      have h2 := hΦ.inj (h1 θ t ht) (h1 θ' t' ht') h
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h2
      have h3 := congrArg re hm; have h4 := congrArg im hm
      rw [(he θ t).1] at h3; rw [(he θ t).2] at h4
      have h5 : t = t' := by simpa using h3
      have h6 : 2 * π * θ = 2 * π * θ' + m * (2 * π) := by simpa using h4
      refine ⟨h5, -m, ?_⟩
      have h7 : 2 * π * θ' = 2 * π * (θ + ((-m : ℤ) : ℝ)) := by push_cast; linear_combination -h6
      exact mul_left_cancel₀ hp h7
    · rintro ⟨rfl, m, rfl⟩
      simp only [Crossing.rayG]; congr 1
      exact exp_eq_exp_iff_exists_int.2 ⟨-m, by push_cast; ring⟩
  · obtain ⟨C, hC⟩ := (hB.isCompact_closure.image (Delay.Gr_continuous c)).bddAbove
    refine ⟨C + 1, fun θ t h2 ht h3 => ?_⟩
    have := hC ⟨_, subset_closure h3, rfl⟩
    rw [gr θ t ht] at this; linarith
  · have h2 : Gr c (Crossing.rayG Φ θ t) = 0 := h
    rw [gr θ t ht] at h2; linarith
  · rw [Crossing.rayG, hΦ.step _ (h1 θ t ht), Crossing.rayG, ← exp_natCast_mul]; congr 2;
    push_cast; ring
  · rw [Crossing.rayG, Crossing.rayG, ← boe_neg hΦ (h1 θ t ht)]; congr 1
    rw [show ((t : ℂ) + 2 * π * I * ((θ + 1 / 2 : ℝ) : ℂ)) = (t + 2 * π * I * θ) + π * I by
        push_cast; ring,
      exp_add, exp_pi_mul_I];
    ring
  · change Gr c (f c w) = 0
    rw [Gr_f, show Gr c w = 0 from hw, mul_zero]
  · change Gr c (-w) = 0
    have h2 := Gr_f c (-w)
    rw [show f c (-w) = f c w by simp [f], Gr_f, show Gr c w = 0 from hw] at h2; linarith

/-! ## 2. Angles modulo 1 -/

/-- the arcs from `p` to `q` and from `p'` to `q'` are disjoint -/
def Dis (p q p' q' : ℝ) : Prop :=
  Int.fract (q - p) ≤ Int.fract (p' - p) ∧ Int.fract (q' - p') ≤ Int.fract (p - p')

lemma fr_congr {x y : ℝ} (h : ∃ m : ℤ, x = y + m) : Int.fract x = Int.fract y := by
  obtain ⟨m, rfl⟩ := h; exact Int.fract_add_intCast _ _

lemma Dis.congr {p q p' q' a b a' b' : ℝ} (h : Dis p q p' q') (h1 : ∃ m : ℤ, a = p + m)
    (h2 : ∃ m : ℤ, b = q + m) (h3 : ∃ m : ℤ, a' = p' + m) (h4 : ∃ m : ℤ, b' = q' + m) :
    Dis a b a' b' := by
  obtain ⟨m1, rfl⟩ := h1; obtain ⟨m2, rfl⟩ := h2; obtain ⟨m3, rfl⟩ := h3;
  obtain ⟨m4, rfl⟩ := h4
  refine ⟨?_, ?_⟩
  · rw [fr_congr (y := q - p) ⟨m2 - m1, by push_cast; ring⟩,
      fr_congr (x := p' + m3 - (p + m1)) (y := p' - p) ⟨m3 - m1, by push_cast; ring⟩];
    exact h.1
  · rw [fr_congr (y := q' - p') ⟨m4 - m3, by push_cast; ring⟩,
      fr_congr (x := p + m1 - (p' + m3)) (y := p - p') ⟨m1 - m3, by push_cast; ring⟩];
    exact h.2

lemma dis_of {p q p' q' : ℝ} (h1 : p < q) (h2 : q ≤ p') (h3 : p' < q') (h4 : q' ≤ p + 1) :
    Dis p q p' q' :=
  by
  have e1 : Int.fract (q - p) = q - p := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have e2 : Int.fract (p' - p) = p' - p := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have e3 : Int.fract (q' - p') = q' - p' := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have e4 : Int.fract (p - p') = p - p' + 1 :=
    by rw [← Int.fract_add_one]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  exact ⟨by rw [e1, e2]; linarith, by rw [e3, e4]; linarith⟩

lemma fr_neg {x : ℝ} (h : 0 < Int.fract x) : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg h.ne'

lemma Dis.sum {p q p' q' : ℝ} (h : Dis p q p' q') (h0 : 0 < Int.fract (q - p)) :
    Int.fract (q - p) + Int.fract (q' - p') ≤ 1 :=
  by
  have h1 := fr_neg (h0.trans_le h.1)
  rw [neg_sub] at h1
  have := h.1; have h2 := h.2; rw [h1] at h2; linarith

/-- a bounded monotone sequence is not an orbit of `x ↦ N x` modulo 1 -/
lemma no_mono {x : ℕ → ℝ} {N l : ℝ} (hN : 1 < N) (hx : Tendsto x atTop (𝓝 l))
    (h : ∀ j, ∃ b : ℤ, x (j + 1) = N * x j + b) : ∃ J, x (J + 1) = x J :=
  by
  have h1 : Tendsto (fun j => x (j + 1) - x j) atTop (𝓝 0) := by
    have := (hx.comp (tendsto_add_atTop_nat 1)).sub hx; rwa [sub_self] at this
  have hN0 : 0 < N := by linarith
  obtain ⟨J, hJ⟩ :=
    ((Metric.tendsto_nhds.1 h1) (1 / (2 * N)) (by positivity)).exists_forall_of_atTop
  have h2 : ∀ j ≥ J, x (j + 2) - x (j + 1) = N * (x (j + 1) - x j) := fun j hj =>
    by
    obtain ⟨b, hb⟩ := h j; obtain ⟨b', hb'⟩ := h (j + 1)
    have e1 := hJ j hj; have e2 := hJ (j + 1) (by omega)
    rw [Real.dist_eq, sub_zero] at e1 e2
    have e3 : x (j + 2) - x (j + 1) = N * (x (j + 1) - x j) + ((b' - b : ℤ) : ℝ) := by
      push_cast; rw [show j + 2 = j + 1 + 1 by ring, hb']; linear_combination -hb
    have e4 : |N * (x (j + 1) - x j)| < 1 / 2 :=
      by
      rw [abs_mul, abs_of_pos hN0]
      calc
        _ < N * (1 / (2 * N)) := by gcongr
        _ = 1 / 2 := by field_simp
    have e5 : 1 / (2 * N) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    have e6 : |((b' - b : ℤ) : ℝ)| < 1 := by
      have : ((b' - b : ℤ) : ℝ) = (x (j + 2) - x (j + 1)) - N * (x (j + 1) - x j) := by
        linarith
      rw [this]; refine (abs_sub _ _).trans_lt ?_
      have e2' : |x (j + 2) - x (j + 1)| < 1 / (2 * N) := e2
      linarith
    have e7 : b' - b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast e6)
    rw [e3, e7]; simp
  by_contra! hne
  have h3 : ∀ i, |x (J + 1) - x J| ≤ |x (J + i + 1) - x (J + i)| := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have := h2 (J + i) (by omega)
      rw [show J + (i + 1) + 1 = J + i + 2 by ring, show J + (i + 1) = J + i + 1 by ring,
        this, abs_mul, abs_of_pos hN0]
      exact ih.trans (le_mul_of_one_le_left (abs_nonneg _) hN.le)
  have h4 : 0 < |x (J + 1) - x J| := abs_pos.2 (sub_ne_zero.2 (hne J))
  obtain ⟨J', hJ'⟩ := ((Metric.tendsto_nhds.1 h1) _ h4).exists_forall_of_atTop
  have h5 := hJ' (J + J') (by omega)
  rw [Real.dist_eq, sub_zero] at h5
  exact absurd (h3 J') (not_le.2 h5)

/-! ## 3. Rays at a periodic point -/

section
variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ} (X : Dyn r K P g)
  (hJ : Fib.Janiszewski) {y : ℂ} {n : ℕ}
include X hJ

/-- the rays at two different points are not linked -/
lemma unl {y y' : ℂ} (hy : y ∈ K) (hy' : y' ∈ K) (hne : y ≠ y') {A B α β : ℝ}
    (hA : Ld r A y) (hB : Ld r B y) (hα : Ld r α y') (hβ : Ld r β y') (h1 : α ∈ Ioo A B)
    (h2 : β ∈ Ioo B (A + 1)) : False :=
  by
  have one : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  refine
    X.sep hJ hA hB (X.ray_ne hy) (h1.1.trans h1.2) (h2.1.trans h2.2) h1 h2 one_pos one_pos
      (C := ry r y' α ∪ ry r y' β)
      (IsPreconnected.union y' (Or.inl rfl) (Or.inl rfl) (X.ry_conn hα) (X.ry_conn hβ))
      (Or.inl (Or.inr ⟨1, one, rfl⟩)) (Or.inr (Or.inr ⟨1, one, rfl⟩)) ?_
  rintro z (hz | hz) (hz' | hz')
  exacts [disjoint_left.1 (X.ry_disj hy hy' hA hα hne) hz' hz,
    disjoint_left.1 (X.ry_disj hy hy' hB hα hne) hz' hz,
    disjoint_left.1 (X.ry_disj hy hy' hA hβ hne) hz' hz,
    disjoint_left.1 (X.ry_disj hy hy' hB hβ hne) hz' hz]

lemma order_le (hy : y ∈ K) (h0 : ∀ j, P^[j] y ≠ 0) (m : ℕ) {α β γ : ℝ} (ha : Ld r α y)
    (hb : Ld r β y) (hc : Ld r γ y) (h : Int.fract (β - α) ≤ Int.fract (γ - α)) :
    Int.fract (2 ^ m * β - 2 ^ m * α) ≤ Int.fract (2 ^ m * γ - 2 ^ m * α) :=
  by
  rcases h.lt_or_eq with h | h
  · exact (X.order_iter hJ hy (fun j _ => h0 j) ha hb hc h).le
  · obtain ⟨b, hb⟩ := Int.fract_eq_fract.1 h
    refine (fr_congr ⟨2 ^ m * b, ?_⟩).le
    push_cast; linear_combination 2 ^ m * hb

lemma dis_iter (hy : y ∈ K) (h0 : ∀ j, P^[j] y ≠ 0) (m : ℕ) {p q p' q' : ℝ} (h1 : Ld r p y)
    (h2 : Ld r q y) (h3 : Ld r p' y) (h4 : Ld r q' y) (h : Dis p q p' q') :
    Dis (2 ^ m * p) (2 ^ m * q) (2 ^ m * p') (2 ^ m * q') :=
  ⟨order_le X hJ hy h0 m h1 h2 h3 h.1, order_le X hJ hy h0 m h3 h4 h1 h.2⟩

/--
**Every ray at `y` is fixed**, if one ray is fixed: `StarRot.Dyn.all_fixed` without the hypothesis
that the rays are periodic
-/
theorem fixed (hy : y ∈ K) {N : ℕ} (hN : 0 < N) (hn : P^[N] y = y) (h0 : ∀ j, P^[j] y ≠ 0)
    {α : ℝ} (ha : Ld r α y) (hα : ∃ k : ℤ, 2 ^ N * α = α + k) {θ : ℝ} (hθ : Ld r θ y) :
    ∃ k : ℤ, 2 ^ N * θ = θ + k := by
  obtain ⟨k, hk⟩ := hα
  let x : ℝ → ℝ := fun θ => Int.fract (θ - α)
  have hl : ∀ θ, Ld r θ y → Ld r (2 ^ N * θ) y := fun θ h => by have := X.ld_iter h N; rwa [hn]
      at this
  have hx : ∀ θ, Int.fract (2 ^ N * θ - 2 ^ N * α) = x (2 ^ N * θ) := fun θ =>
    fr_congr ⟨-k, by rw [hk]; push_cast; ring⟩
  have mono : ∀ θ θ', Ld r θ y → Ld r θ' y → x θ < x θ' → x (2 ^ N * θ) < x (2 ^ N * θ') :=
    fun θ θ' h h' hlt => by
      rw [← hx, ← hx]
      exact X.order_iter hJ hy (fun j _ => h0 j) ha h h' hlt
  let q : ℕ → ℝ := fun j => (2 ^ N) ^ j * θ
  have qs : ∀ j, q (j + 1) = 2 ^ N * q j := fun j => by simp only [q]; ring
  have ql : ∀ j, Ld r (q j) y := fun j => by
    induction j with
    | zero => simpa [q] using hθ
    | succ j ih => rw [qs]; exact hl _ ih
  have hexp : ∀ j, ∃ b : ℤ, x (q (j + 1)) = 2 ^ N * x (q j) + b := fun j =>
    by
    rw [qs, ← hx]
    refine ⟨2 ^ N * ⌊q j - α⌋ - ⌊2 ^ N * q j - 2 ^ N * α⌋, ?_⟩
    simp only [x, Int.fract]; push_cast; ring
  have hb : ∀ j, x (q j) ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h2N : (1 : ℝ) < 2 ^ N := one_lt_pow₀ one_lt_two hN.ne'
  have heq : x (q 1) = x (q 0) :=
    by
    rcases lt_trichotomy (x (q 0)) (x (q 1)) with h | h | h
    · have h2 : ∀ j, x (q j) < x (q (j + 1)) := fun j => by
        induction j with
        | zero => exact h
        | succ j ih => rw [qs j, qs (j + 1)]; exact mono _ _ (ql _) (ql _) ih
      obtain ⟨J, hJ'⟩ :=
        no_mono (x := fun j => x (q j)) h2N
          (tendsto_atTop_ciSup (monotone_nat_of_le_succ fun j => (h2 j).le)
            ⟨1, by rintro _ ⟨j, rfl⟩; exact (hb j).2⟩)
          hexp
      exact absurd hJ' (h2 J).ne'
    · exact h.symm
    · have h2 : ∀ j, x (q (j + 1)) < x (q j) := fun j => by
        induction j with
        | zero => exact h
        | succ j ih => rw [qs j, qs (j + 1)]; exact mono _ _ (ql _) (ql _) ih
      obtain ⟨J, hJ'⟩ :=
        no_mono (x := fun j => x (q j)) h2N
          (tendsto_atTop_ciInf (antitone_nat_of_succ_le fun j => (h2 j).le)
            ⟨0, by rintro _ ⟨j, rfl⟩; exact (hb j).1⟩)
          hexp
      exact absurd hJ' (h2 J).ne
  rw [show q 0 = θ by simp [q], show q 1 = 2 ^ N * θ by simp [q]] at heq
  obtain ⟨b, hb⟩ := Int.fract_eq_fract.1 heq
  exact ⟨b, by linarith⟩

/--
if the rays at `y'` are in the gap from `a` to `a + ℓ` at `y`, one of two disjoint gaps at `y'` is
shorter than `ℓ`
-/
lemma inside {y y' : ℂ} (hy : y ∈ K) (hy' : y' ∈ K) (hne : y ≠ y') {a ℓ : ℝ} (hℓ : ℓ < 1)
    (h1 : Ld r a y) (h2 : Ld r (a + ℓ) y) {b : ℝ} (hb : Ld r b y')
    (hbi : Int.fract (b - a) < ℓ) {p q p' q' : ℝ} (hp : Ld r p y') (hq : Ld r q y')
    (hp' : Ld r p' y') (hq' : Ld r q' y') (hd : Dis p q p' q') (hl : ℓ ≤ Int.fract (q - p))
    (hl' : ℓ ≤ Int.fract (q' - p')) : False := by
  -- the representative in `[a, a + 1)`
  have rep : ∀ {x : ℝ} {z : ℂ}, Ld r x z → Ld r (a + Int.fract (x - a)) z := fun {x z} hx =>
    by
    have := X.ld_add (-⌊x - a⌋) hx
    rwa [show x + ((-⌊x - a⌋ : ℤ) : ℝ) = a + Int.fract (x - a) by rw [Int.fract]; push_cast; ring]
        at
      this
  have pos : ∀ {x : ℝ}, Ld r x y' → 0 < Int.fract (x - a) := fun {x} hx =>
    lt_of_le_of_ne (Int.fract_nonneg _) fun h => by
      have := rep hx
      rw [← h, add_zero] at this; exact hne (Dyn.ld_unique h1 this)
  have all : ∀ {x : ℝ}, Ld r x y' → Int.fract (x - a) < ℓ := fun {x} hx =>
    by
    by_contra! h
    rcases h.eq_or_lt with h | h
    · have := rep hx; rw [← h] at this; exact hne (Dyn.ld_unique h2 this)
    · exact
        unl X hJ hy hy' hne h1 h2 (rep hb) (rep hx) ⟨by linarith [pos hb], by linarith⟩
          ⟨by linarith, by linarith [Int.fract_lt_one (x - a)]⟩
            -- a gap that is not shorter than `ℓ` goes around
  have key :
    ∀ {x z : ℝ},
      Ld r x y' →
        Ld r z y' →
          ℓ ≤ Int.fract (z - x) →
            Int.fract (z - a) = Int.fract (x - a) + Int.fract (z - x) - 1 :=
    fun {x z} hx hz h =>
    by
    have e1 : Int.fract (z - a) = Int.fract (Int.fract (x - a) + Int.fract (z - x)) :=
      fr_congr ⟨⌊x - a⌋ + ⌊z - x⌋, by simp only [Int.fract]; push_cast; ring⟩
    have a1 := pos hx; have a2 := all hx; have a3 := all hz;
    have a4 := Int.fract_lt_one (z - x)
    rw [e1] at a3 ⊢
    rcases lt_or_ge (Int.fract (x - a) + Int.fract (z - x)) 1 with h3 | h3
    · rw [Int.fract_eq_self.2 ⟨by linarith, h3⟩] at a3; linarith
    · rw [← Int.fract_sub_one]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  have k1 := key hp hq hl; have k2 := key hp' hq' hl'
  have a1 := pos hq; have a2 := pos hq'; have a3 := all hp; have a4 := all hp';
  have a5 := pos hp; have a6 := pos hp'
  have d1 := hd.1; have d2 := hd.2
  have e1 : Int.fract (p' - p) = Int.fract (Int.fract (p' - a) - Int.fract (p - a)) :=
    fr_congr ⟨⌊p' - a⌋ - ⌊p - a⌋, by simp only [Int.fract]; push_cast; ring⟩
  have e2 : Int.fract (p - p') = Int.fract (Int.fract (p - a) - Int.fract (p' - a)) :=
    fr_congr ⟨⌊p - a⌋ - ⌊p' - a⌋, by simp only [Int.fract]; push_cast; ring⟩
  rcases le_total (Int.fract (p - a)) (Int.fract (p' - a)) with h | h
  · have e3 :
      Int.fract (Int.fract (p' - a) - Int.fract (p - a)) =
        Int.fract (p' - a) - Int.fract (p - a) :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [e1, e3] at d1; linarith
  · have e3 :
      Int.fract (Int.fract (p - a) - Int.fract (p' - a)) =
        Int.fract (p - a) - Int.fract (p' - a) :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [e2, e3] at d2; linarith

omit X hJ in
/-- the shortest gap in a cycle is the image of a gap longer than `1/2` -/
lemma shortest {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : ∃ m : ℤ, 2 ^ N * δ = δ + m)
    (h0 : 0 < Int.fract δ) :
    (∀ i, 0 < Int.fract (2 ^ i * δ)) ∧
      (∀ i t, Int.fract (2 ^ (i + N * t) * δ) = Int.fract (2 ^ i * δ)) ∧
        ∃ u,
          (∀ i, Int.fract (2 ^ (u + 1) * δ) ≤ Int.fract (2 ^ i * δ)) ∧
            Int.fract (2 ^ u * δ) = (1 + Int.fract (2 ^ (u + 1) * δ)) / 2 :=
  by
  have hit : ∀ t : ℕ, ∃ m : ℤ, 2 ^ (N * t) * δ = δ + m := fun t =>
    by
    obtain ⟨m, hm⟩ := hδ
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨m', h⟩ := ih
      refine ⟨m + 2 ^ N * m', ?_⟩
      rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc, h]
      push_cast
      linear_combination hm
  have hper : ∀ i t, Int.fract (2 ^ (i + N * t) * δ) = Int.fract (2 ^ i * δ) := fun i t =>
    by
    obtain ⟨m, hm⟩ := hit t
    exact fr_congr ⟨2 ^ i * m, by rw [pow_add, mul_assoc, hm]; push_cast; ring⟩
  have hpos : ∀ i, 0 < Int.fract (2 ^ i * δ) := fun i =>
    lt_of_le_of_ne (Int.fract_nonneg _) fun h =>
      by
      obtain ⟨m, hm⟩ := hit i
      have h1 : 2 ^ i * δ = ⌊2 ^ i * δ⌋ := by
        have heq := Int.fract_add_floor (2 ^ i * δ)
        rw [← h, zero_add] at heq
        exact heq.symm
      have h2 : i ≤ N * i := Nat.le_mul_of_pos_left _ hN
      have h3 : (2 : ℝ) ^ (N * i) = 2 ^ (N * i - i) * 2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel h2]
      rw [h3, mul_assoc, h1] at hm
      have h4 : δ = ((2 ^ (N * i - i) * ⌊2 ^ i * δ⌋ - m : ℤ) : ℝ) := by push_cast; linarith
      rw [h4, Int.fract_intCast] at h0; exact lt_irrefl _ h0
  refine ⟨hpos, hper, ?_⟩
  obtain ⟨i₀, -, hi₀⟩ :=
    (Finset.range N).exists_min_image (fun i => Int.fract (2 ^ i * δ))
      ⟨0, Finset.mem_range.2 hN⟩
  have hmin : ∀ i, Int.fract (2 ^ i₀ * δ) ≤ Int.fract (2 ^ i * δ) := fun i =>
    by
    have h1 := hi₀ (i % N) (Finset.mem_range.2 (Nat.mod_lt _ hN))
    have h2 := hper (i % N) (i / N)
    rw [Nat.mod_add_div] at h2; rwa [h2]
  obtain ⟨u, hu⟩ : ∃ u, i₀ + N * 1 = u + 1 := ⟨i₀ + N * 1 - 1, by omega⟩
  have h1 := hper i₀ 1
  rw [hu] at h1
  refine ⟨u, fun i => by rw [h1]; exact hmin i, ?_⟩
  have h2 := hmin u
  rw [← h1] at h2
  have h3 := hpos u
  have h4 : Int.fract (2 ^ (u + 1) * δ) = Int.fract (2 * Int.fract (2 ^ u * δ)) :=
    fr_congr ⟨2 * ⌊2 ^ u * δ⌋, by rw [Int.fract, pow_succ]; push_cast; ring⟩
  have h5 := Int.fract_lt_one (2 ^ u * δ)
  rcases lt_or_ge (Int.fract (2 ^ u * δ)) (1 / 2) with h | h
  · have h6 : Int.fract (2 * Int.fract (2 ^ u * δ)) = 2 * Int.fract (2 ^ u * δ) :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [h6] at h4; linarith
  · have h6 : Int.fract (2 * Int.fract (2 ^ u * δ)) = 2 * Int.fract (2 ^ u * δ) - 1 := by
      rw [← Int.fract_sub_one]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [h6] at h4; linarith

/-- **There are no two cycles of gaps.** -/
theorem two_cycles (hy : y ∈ K) (hn0 : 0 < n) (hn : P^[n] y = y)
    (hmin : ∀ m, 0 < m → m < n → P^[m] y ≠ y) (h0 : ∀ j, P^[j] y ≠ 0) {N : ℕ} (hN : 0 < N)
    (hnN : n ∣ N) {p q p' q' : ℝ} (hp : Ld r p y) (hq : Ld r q y) (hp' : Ld r p' y)
    (hq' : Ld r q' y) (fp : ∃ m : ℤ, 2 ^ N * p = p + m) (fq : ∃ m : ℤ, 2 ^ N * q = q + m)
    (fp' : ∃ m : ℤ, 2 ^ N * p' = p' + m) (fq' : ∃ m : ℤ, 2 ^ N * q' = q' + m)
    (l0 : 0 < Int.fract (q - p)) (l0' : 0 < Int.fract (q' - p'))
    (dA : Dis p q (2 ^ n * p) (2 ^ n * q)) (dB : Dis p' q' (2 ^ n * p') (2 ^ n * q'))
    (dAB : ∀ s : ℕ, Dis p q (2 ^ (n * s) * p') (2 ^ (n * s) * q')) : False :=
  by
  have hsub :
    ∀ {a b : ℝ},
      (∃ m : ℤ, 2 ^ N * a = a + m) →
        (∃ m : ℤ, 2 ^ N * b = b + m) → ∃ m : ℤ, 2 ^ N * (b - a) = b - a + m :=
    by
      rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
      exact ⟨m' - m, by push_cast; linear_combination hm' - hm⟩
  obtain ⟨A1, A2, u, A3, A4⟩ := shortest hN (hsub fp fq) l0
  obtain ⟨B1, B2, w, B3, B4⟩ := shortest hN (hsub fp' fq') l0'
  simp only [mul_sub] at A1 A2 A3 A4 B1 B2 B3 B4
  have hiter : ∀ i s, P^[i + n * s] y = P^[i] y := fun i s => by
    rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hn]
  have ld : ∀ {a : ℝ}, Ld r a y → ∀ i, Ld r (2 ^ i * a) (P^[i] y) := fun h i =>
    X.ld_iter h i
  set ℓ := Int.fract (2 ^ (u + 1) * q - 2 ^ (u + 1) * p) with hℓ
  set m := Int.fract (2 ^ (w + 1) * q' - 2 ^ (w + 1) * p') with hm
  have hℓ0 : 0 < ℓ := A1 _
  have hm0 : 0 < m := B1 _
  have hℓ1 : ℓ < 1 := Int.fract_lt_one _
  have hm1 : m < 1 :=
    Int.fract_lt_one
      _
        -- the end of a gap
  have ends : ∀ {a b : ℝ} {z : ℂ}, Ld r b z → Ld r (a + Int.fract (b - a)) z :=
    fun {a b z} hb => by
    have := X.ld_add (-⌊b - a⌋) hb
    have hangle : b + ((-⌊b - a⌋ : ℤ) : ℝ) = a + Int.fract (b - a) := by
      rw [Int.fract]
      push_cast
      ring
    rwa [hangle] at this
  by_cases huw : P^[u] y = P^[w] y
  · -- the long gaps are at the same point
    have hmod : (n : ℤ) ∣ (w : ℤ) - u :=
      by
      have hmp : Function.minimalPeriod P y = n :=
        by
        have h1 : Function.IsPeriodicPt P n y := hn
        refine
          le_antisymm (h1.minimalPeriod_le hn0)
            (not_lt.1 fun h =>
              hmin _ (h1.minimalPeriod_pos hn0) h Function.iterate_minimalPeriod)
      have h2 : ∀ i, P^[i % n] y = P^[i] y := fun i => by
        conv_rhs => rw [← Nat.mod_add_div i n, hiter]
      have h3 : u % n = w % n :=
        by
        have h4 := Function.iterate_injOn_Iio_minimalPeriod (f := P) (x := y)
        rw [hmp] at h4
        exact
          h4 (mem_Iio.2 (Nat.mod_lt _ hn0)) (mem_Iio.2 (Nat.mod_lt _ hn0))
            (by simp only [h2]; exact huw)
      exact (Nat.modEq_iff_dvd.1 h3)
    obtain ⟨s, hs⟩ : ∃ s : ℕ, u + n * s = w + N * u :=
      by
      have h1 : u ≤ N * u := Nat.le_mul_of_pos_left _ hN
      have h2 : (n : ℤ) ∣ ((w + N * u - u : ℕ) : ℤ) :=
        by
        rw [Nat.cast_sub (by omega)]; push_cast
        rw [show (w : ℤ) + N * u - u = (w - u) + N * u by ring]
        exact dvd_add hmod (Dvd.dvd.mul_right (by exact_mod_cast hnN) _)
      obtain ⟨s, hs⟩ := Int.natCast_dvd_natCast.1 h2
      exact ⟨s, by omega⟩
    have lq : ∀ {a : ℝ}, Ld r a y → Ld r (2 ^ (n * s) * a) y := fun h => by
      have := ld h (n * s); have e := hiter 0 s; rw [zero_add] at e; rwa [e] at this
    have h1 := dis_iter X hJ hy h0 u hp hq (lq hp') (lq hq') (dAB s)
    rw [← mul_assoc, ← mul_assoc, ← pow_add, hs] at h1
    have h2 := h1.sum (A1 u)
    rw [B2 w u, A4, B4] at h2
    linarith
  · have hyu := X.mem_iter hy u; have hyw := X.mem_iter hy w
    have hyu' := X.mem_iter hy (u + 1); have hyw' := X.mem_iter hy (w + 1)
    have hne' : P^[u + 1] y ≠ P^[w + 1] y := fun h =>
      huw
        (by
          have h1 := congrArg P^[n - 1] h
          rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            show n - 1 + (u + 1) = u + n * 1 by omega,
            show n - 1 + (w + 1) = w + n * 1 by omega, hiter, hiter] at h1)
    set a := 2 ^ (u + 1) * p with ha
    set b := 2 ^ (w + 1) * p' with hb
    have a1 : Ld r a (P^[u + 1] y) := ld hp _
    have a2 : Ld r (a + ℓ) (P^[u + 1] y) := ends (ld hq _)
    have b1 : Ld r b (P^[w + 1] y) := ld hp' _
    have b2 : Ld r (b + m) (P^[w + 1] y) := ends (ld hq' _)
    have up : ∀ {x : ℝ}, Ld r x y → ∀ i, Ld r (2 ^ i * (2 ^ n * x)) (P^[i] y) := fun h i =>
      by have h1 := ld h n; rw [hn] at h1; exact ld h1 i
    have ln :
      ∀ {x x' : ℝ} (i : ℕ),
        2 ^ i * (2 ^ n * x) - 2 ^ i * (2 ^ n * x') = 2 ^ (i + n) * x - 2 ^ (i + n) * x' :=
      fun i => by rw [pow_add]; ring
    set t := Int.fract (b - a) with ht
    have ht0 : 0 < t :=
      lt_of_le_of_ne (Int.fract_nonneg _) fun h => by
        have h1 := ends (a := a) b1
        rw [← ht, ← h, add_zero] at h1
        exact hne' (Dyn.ld_unique a1 h1)
    have ht1 : t < 1 :=
      Int.fract_lt_one
        _
          -- the rays at the second point are not in the first gap
    have c1 : ℓ < t := by
      by_contra! h
      rcases h.lt_or_eq with h | h
      · refine
          inside X hJ hyu' hyw' hne' hℓ1 a1 a2 b1 h (ld hp (w + 1)) (ld hq (w + 1))
            (up hp (w + 1)) (up hq (w + 1))
            (dis_iter X hJ hy h0 (w + 1) hp hq (by have := ld hp n; rwa [hn] at this)
              (by have := ld hq n; rwa [hn] at this) dA)
            (A3 _) ?_
        rw [ln]; exact A3 _
      · have h1 := ends (a := a) b1; rw [← ht, h] at h1;
        exact
          hne'
            (Dyn.ld_unique a2 h1)
              -- the rays at the first point are not in the second gap
    have e1 : Int.fract (a - b) = 1 - t := by rw [← neg_sub, fr_neg ht0]
    have c2 : m < 1 - t := by
      by_contra! h
      rcases h.lt_or_eq with h | h
      · refine
          inside X hJ hyw' hyu' hne'.symm hm1 b1 b2 a1 (by rw [e1]; exact h)
            (ld hp' (u + 1)) (ld hq' (u + 1)) (up hp' (u + 1)) (up hq' (u + 1))
            (dis_iter X hJ hy h0 (u + 1) hp' hq' (by have := ld hp' n; rwa [hn] at this)
              (by have := ld hq' n; rwa [hn] at this) dB)
            (B3 _) ?_
        rw [ln]; exact B3 _
      · have h1 := ends (a := b) a1; rw [e1, h] at h1;
        exact
          hne'
            (Dyn.ld_unique h1 b2)
              -- the preimages
    set a' := 2 ^ u * p with ha'
    set b' := 2 ^ w * p' with hb'
    have p1 : Ld r a' (P^[u] y) := ld hp u
    have p2 : Ld r (a' + (1 + ℓ) / 2) (P^[u] y) := by rw [← A4]; exact ends (ld hq u)
    have q1 : Ld r b' (P^[w] y) := ld hp' w
    have q2 : Ld r (b' + (1 + m) / 2) (P^[w] y) := by rw [← B4]; exact ends (ld hq' w)
    have e2 : b' - a' = t / 2 + (⌊b - a⌋ : ℝ) / 2 :=
      by
      have h1 : b = 2 * b' := by rw [hb, hb', pow_succ]; ring
      have h2 : a = 2 * a' := by rw [ha, ha', pow_succ]; ring
      have h3 := Int.fract_add_floor (b - a)
      rw [← ht] at h3; linarith
    rcases Int.even_or_odd' ⌊b - a⌋ with ⟨j, hj | hj⟩
    · rw [hj] at e2; push_cast at e2
      have r1 := X.ld_add (-j) q1; have r2 := X.ld_add (-j) q2
      push_cast at r1 r2
      exact
        unl X hJ hyu hyw huw p1 p2 r1 r2 ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩
    · rw [hj] at e2; push_cast at e2
      have r1 := X.ld_add (-j) q1; have r2 := X.ld_add (-j - 1) q2
      push_cast at r1 r2
      exact
        unl X hJ hyu hyw huw p1 p2 r2 r1 ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩

omit X hJ in
private lemma power_fixed_angle {N : ℕ} {θ : ℝ} (hθ : ∃ m : ℤ, 2 ^ N * θ = θ + m) :
    ∀ s : ℕ, ∃ m : ℤ, 2 ^ (N * s) * θ = θ + m := by
  obtain ⟨m, hm⟩ := hθ
  intro s
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
      obtain ⟨m', h⟩ := ih
      refine ⟨m + 2 ^ N * m', ?_⟩
      rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc, h]
      push_cast
      linear_combination hm

/-- **All rays at the vertex** -/
theorem all_rays (hy : y ∈ K) (hn0 : 0 < n) (hn : P^[n] y = y) (hmin : ∀ m, 0 < m → m < n → P^[m]
    y ≠ y) (h0 : ∀ j, P^[j] y ≠ 0) {k : ℕ} (hk : 2 ≤ k) {ν ν' : ℤ} (hν : (k : ℤ) ∣ ν * ν' - 1)
    {th : ℤ → ℝ} (mono : StrictMono th) (per : ∀ i, th (i + k) = th i + 1) (rot : ∀ i, ∃ m : ℤ, 2
        ^ n * th i = th (i + ν) + m) (land : ∀ i, Ld r (th i) y) {θ : ℝ} (hθ : Ld r θ y) : ∃ i, θ
        = th i := by
  by_contra! hno
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  have perz : ∀ (t i : ℤ), th (i + k * t) = th i + t := fun t i => by
    induction t using Int.induction_on with
    | zero => simp
    | succ t ih => rw [show i + k * ((t : ℤ) + 1) = i + k * t + k by ring, per, ih]; push_cast; ring
    | pred t ih =>
      have := per (i + k * (-(t : ℤ) - 1))
      rw [show i + k * (-(t : ℤ) - 1) + k = i + k * -(t : ℤ) by ring, ih] at this
      push_cast at this ⊢; linarith
  have rots : ∀ (s : ℕ) (i : ℤ), ∃ m : ℤ, 2 ^ (n * s) * th i = th (i + s * ν) + m := fun s => by
    induction s with
    | zero => exact fun i => ⟨0, by simp⟩
    | succ s ih =>
      intro i
      obtain ⟨m, h1⟩ := ih i
      obtain ⟨m', h2⟩ := rot (i + s * ν)
      refine ⟨m' + 2 ^ n * m, ?_⟩
      rw [Nat.mul_succ, Nat.add_comm, pow_add, mul_assoc, h1, show i + ((s + 1 : ℕ) : ℤ) * ν = i +
          s * ν + ν by push_cast; ring]
      push_cast; linear_combination h2
  -- every ray is fixed by `P^N`
  set N := n * k with hN
  have hN0 : 0 < N := Nat.mul_pos hn0 (by omega)
  have hNy : P^[N] y = y := by rw [hN, Function.iterate_mul, Function.iterate_fixed hn]
  have fth : ∀ i, ∃ m : ℤ, 2 ^ N * th i = th i + m := fun i => by
    obtain ⟨m, h1⟩ := rots k i
    exact ⟨ν + m, by rw [h1, perz]; push_cast; ring⟩
  have fθ := fixed X hJ hy hN0 hNy h0 (land 0) (fth 0) hθ
  -- the gap that contains `θ`
  obtain ⟨i₀, g1, g2⟩ : ∃ i₀, th i₀ < θ ∧ θ < th (i₀ + 1) := by
    obtain ⟨i₀, h1, h2⟩ := Int.exists_greatest_of_bdd (P := fun i => th i ≤ θ) ⟨k * (⌊θ - th 0⌋ +
        1), fun i hi => by
        by_contra! h
        have h3 := mono h
        have h4 := perz (⌊θ - th 0⌋ + 1) 0
        rw [zero_add] at h4
        rw [h4] at h3; push_cast at h3
        linarith [Int.lt_floor_add_one (θ - th 0)]⟩
      ⟨k * ⌊θ - th 0⌋, by
        have h4 := perz ⌊θ - th 0⌋ 0
        rw [zero_add] at h4
        rw [h4]; linarith [Int.floor_le (θ - th 0)]⟩
    exact ⟨i₀, lt_of_le_of_ne h1 (hno i₀).symm, not_le.1 fun h => by have := h2 _ h; omega⟩
  have gap : ∀ i, th i < th (i + 1) ∧ th (i + 1) < th i + 1 := by
    intro i
    refine ⟨mono (by omega), ?_⟩
    rw [← per]
    exact mono (by omega)
  have frg : ∀ i, Int.fract (th (i + 1) - th i) = th (i + 1) - th i := fun i =>
      Int.fract_eq_self.2 ⟨by linarith [(gap i).1], by linarith [(gap i).2]⟩
  have frθ : Int.fract (θ - th i₀) = θ - th i₀ := Int.fract_eq_self.2 ⟨by linarith, by linarith
      [(gap i₀).2]⟩
  have frθ' : Int.fract (th (i₀ + 1) - θ) = th (i₀ + 1) - θ := Int.fract_eq_self.2 ⟨by linarith,
      by linarith [(gap i₀).2]⟩
  -- the images of `θ`
  have im : ∀ s : ℕ, ∃ θ' : ℝ, (∃ m : ℤ, 2 ^ (n * s) * θ = θ' + m) ∧ th (i₀ + s * ν) < θ' ∧ θ' <
      th (i₀ + s * ν + 1) := fun s => by
    obtain ⟨m, h1⟩ := rots s i₀
    obtain ⟨m', h2⟩ := rots s (i₀ + 1)
    have e1 := X.order_iter hJ hy (m := n * s) (fun j _ => h0 j) (land i₀) hθ (land (i₀ + 1)) (by
        rw [frθ, frg]; linarith)
    have e2 := X.order_iter hJ hy (m := n * s) (fun j _ => h0 j) (land i₀) (land i₀) hθ (by
      rw [frθ, sub_self, Int.fract_zero]
      linarith)
    rw [sub_self, Int.fract_zero] at e2
    set i := i₀ + s * ν with hi
    have e3 : Int.fract (2 ^ (n * s) * th (i₀ + 1) - 2 ^ (n * s) * th i₀) = th (i + 1) - th i := by
      have hi' : i₀ + 1 + s * ν = i + 1 := by rw [hi]; ring
      rw [← frg]
      refine fr_congr ⟨m' - m, ?_⟩
      rw [h1, h2, hi']
      push_cast
      ring
    rw [e3] at e1
    refine ⟨th i + Int.fract (2 ^ (n * s) * θ - 2 ^ (n * s) * th i₀), ⟨⌊2 ^ (n * s) * θ - 2 ^ (n *
        s) * th i₀⌋ + m, ?_⟩, by linarith, by linarith⟩
    rw [Int.fract, h1]; push_cast; ring
  -- two subintervals of different gaps are disjoint
  have dis : ∀ (i : ℤ) (p q p' q' : ℝ), ¬ (k : ℤ) ∣ i - i₀ → th i₀ ≤ p → p < q → q ≤ th (i₀ + 1) →
      th i ≤ p' → p' < q' → q' ≤ th (i + 1) → Dis p q p' q' := fun i p q p' q' hi h1 h2 h3 h4 h5
      h6 => by
    set t := (i - i₀) / k with ht
    set j := (i - i₀) % k with hj
    have e1 : i = i₀ + j + k * t := by
      have := Int.emod_add_mul_ediv (i - i₀) k
      rw [← hj, ← ht] at this
      linarith
    have j1 : 0 < j := lt_of_le_of_ne (Int.emod_nonneg _ hk0.ne') fun h => hi
        (Int.dvd_of_emod_eq_zero h.symm)
    have j2 : j < k := Int.emod_lt_of_pos _ hk0
    rw [e1, perz] at h4
    rw [e1, show i₀ + j + k * t + 1 = i₀ + j + 1 + k * t by ring, perz] at h6
    have m1 : th (i₀ + 1) ≤ th (i₀ + j) := mono.monotone (by omega)
    have m2 : th (i₀ + j + 1) ≤ th i₀ + 1 := by rw [← per]; exact mono.monotone (by omega)
    have := dis_of (p := p) (q := q) (p' := p' - t) (q' := q' - t) h2 (by linarith) (by linarith)
        (by linarith)
    exact this.congr ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨t, by ring⟩ ⟨t, by ring⟩
  have hcop : ∀ s : ℤ, (k : ℤ) ∣ s * ν → (k : ℤ) ∣ s := fun s h => by
    have h1 : s = s * ν * ν' - s * (ν * ν' - 1) := by ring
    rw [h1]; exact dvd_sub (h.mul_right _) (hν.mul_left _)
  have hν1 : ¬ (k : ℤ) ∣ i₀ + (1 : ℕ) * ν - i₀ := fun h => by
    have h1 := hcop 1 (by rw [show (1 : ℤ) * ν = i₀ + (1 : ℕ) * ν - i₀ by push_cast; ring]; exact h)
    have := Int.le_of_dvd one_pos h1
    omega
  obtain ⟨θ₁, t1, t2, t3⟩ := im 1
  obtain ⟨m₁, r1⟩ := rots 1 i₀
  obtain ⟨m₂, r2⟩ := rots 1 (i₀ + 1)
  rw [show i₀ + 1 + ((1 : ℕ) : ℤ) * ν = i₀ + ((1 : ℕ) : ℤ) * ν + 1 by ring] at r2
  rw [mul_one] at t1 r1 r2
  refine two_cycles X hJ hy hn0 hn hmin h0 hN0 (Dvd.intro _ rfl) (land i₀) hθ hθ (land (i₀ + 1))
      (fth _) fθ fθ (fth _) (by rw [frθ]; linarith) (by rw [frθ']; linarith) ?_ ?_ fun s => ?_
  · exact (dis _ (th i₀) θ (th (i₀ + (1 : ℕ) * ν)) θ₁ hν1 le_rfl g1 g2.le le_rfl t2 t3.le).congr
      ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨m₁, r1⟩ t1
  · exact (dis _ θ (th (i₀ + 1)) θ₁ (th (i₀ + (1 : ℕ) * ν + 1)) hν1 g1.le g2 le_rfl t2.le t3
      le_rfl).congr ⟨0, by simp⟩ ⟨0, by simp⟩ t1 ⟨m₂, r2⟩
  · obtain ⟨θ', u1, u2, u3⟩ := im s
    obtain ⟨m', v1⟩ := rots s (i₀ + 1)
    rw [show i₀ + 1 + (s : ℤ) * ν = i₀ + s * ν + 1 by ring] at v1
    by_cases hs : (k : ℤ) ∣ i₀ + s * ν - i₀
    · -- the same gap: `θ'` is `θ`
      rw [add_sub_cancel_left] at hs
      obtain ⟨t, ht⟩ := hs
      obtain ⟨s', hs'⟩ : k ∣ s := by exact_mod_cast hcop s ⟨t, ht⟩
      rw [ht] at u2 u3 v1
      rw [perz] at u2
      rw [show i₀ + k * t + 1 = i₀ + 1 + k * t by ring, perz] at u3 v1
      have w1 : ∃ m : ℤ, 2 ^ (n * s) * θ = θ + m := by
        obtain ⟨m, hm⟩ := power_fixed_angle fθ s'
        exact ⟨m, by rwa [hN, mul_assoc, ← hs'] at hm⟩
      have heq : 2 ^ (n * s) * th (i₀ + 1) = th (i₀ + 1) + ((t + m' : ℤ) : ℝ) := by
        rw [v1]
        push_cast
        ring
      exact (dis_of g1 le_rfl g2 (gap i₀).2.le).congr
        ⟨0, by simp⟩ ⟨0, by simp⟩ w1 ⟨t + m', heq⟩
    · exact (dis _ (th i₀) θ θ' (th (i₀ + s * ν + 1)) hs le_rfl g1 g2.le u2.le u3 le_rfl).congr
        ⟨0, by simp⟩ ⟨0, by simp⟩ u1 ⟨m', v1⟩

end

/--
**`ArmWire.AllRays`** from the Riemann mapping theorem (which gives Janiszewski's theorem)
-/
theorem allRays (_hRM : Ident.RiemannMapping) : ArmWire.AllRays :=
  fun c k nm ν ν' v Φ th hk hn hν hΦ hv hmin V θ hθ =>
  by
  have X := boe_dyn hΦ
  have hK : Gr c v = 0 :=
    Gr_zero_of hn (B := ‖v‖) fun j => by
      rw [Function.iterate_mul, Function.iterate_fixed hv]
        -- `v` is not in the interior of the filled Julia set
  have hint : v ∉ Centers.intK c := fun h =>
    by
    have h1 := hθ.eventually ((Centers.isOpen_intK c).mem_nhds h)
    obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have h4 : Gr c (Crossing.rayG Φ θ t) = 0 := interior_subset h2
    rw [X.gr θ t h3] at h4
    exact absurd h4 (ne_of_gt h3)
  have hd : deriv (f c)^[nm] v ≠ 0 := fun h =>
    hint (attr_intK hn hv (by rw [h, norm_zero]; exact one_pos))
  have h0 : ∀ j, (f c)^[j] v ≠ 0 := fun j =>
    by
    have h1 := orbit_ne hd (j % nm) (Nat.mod_lt _ hn)
    rwa [← Nat.mod_add_div j nm, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed hv]
  exact all_rays X RayL.janiszewski hK hn hv hmin h0 hk hν V.mono V.per V.rot V.land hθ

end MLC.HypJ
