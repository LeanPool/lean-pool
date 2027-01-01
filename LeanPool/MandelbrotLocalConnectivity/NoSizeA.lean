/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PrimCopyA
public import LeanPool.MandelbrotLocalConnectivity.ParamFacts

/-!
# `SizeFacts` and `TuningFacts` follow from the other hypotheses

Lemmas of the review (`notes-review/Redundant.lean`), with two changes. The fact that `1/4` lies
in no small copy is an explicit argument `hq`; the class `TuningData.Quarter` is not used, so
`word_cycle` is a copy of `ParamFacts.word_cycle`
with `hq`. And the exact period (`transfer_exact`) does not use `Prim.lemma_5_1`: a common point
of two small Julia sets is repelling (`SmallJuliaSets.meet`), the cycle is attracting.

`sizeFacts_of`: the four fields of `SizeFacts`, from Douady-Hubbard's charts of hyperbolic
components (`Quad.Charts`), `HybHol`, `Pseudo.Rays`, `SatTuning`, `TuningClass`, `SmallJuliaSets`.
ALL ARE ACCEPTED.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.NoSize
open MLC.FinOrb MLC.Fib MLC.ParamFacts MLC.Primitive
open MLC.HC (isOpen_unif)

variable {T : TuningData}

/-- `RotFacts.rot_ne` follows from `SatTuning.prim`. -/
theorem rot_ne {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} (S : SatTuning T rot R) :
    ∀ i, T.satellite i → rot i ≠ 0 := by
  intro i hi h0
  have h := S.prim i hi
  have h1 : Chart.e (rot i) = 1 := by rw [h0]; simp [Chart.e]
  rw [h1] at h
  have := h.unique IsPrimitiveRoot.one
  have := T.two_le_period i; omega

theorem unif_of (h : ∀ w, MultiplierMap (T.main w) (T.center w) (T.wordPeriod w)) :
    ∀ w, ∃ ψ, Unif ψ (T.main w) (T.center w) := fun w =>
  let ⟨ψ, h1, _⟩ := h w;
  ⟨ψ, h1⟩

theorem open_of (h : ∀ w, MultiplierMap (T.main w) (T.center w) (T.wordPeriod w)) :
    ∀ w, IsOpen (T.main w) := fun w =>
  by
  obtain ⟨ψ, h1, _⟩ := h w
  exact isOpen_unif h1

lemma split (w : List T.P) :
    (∀ j ∈ w, T.satellite j) ∨
      ∃ u i v, w = u ++ [i] ++ v ∧ ¬T.satellite i ∧ ∀ j ∈ v, T.satellite j :=
  by
  induction w using List.reverseRecOn with
  | nil => left; simp
  | append_singleton w j ih =>
    by_cases hj : T.satellite j
    · rcases ih with h | ⟨u, i, v, rfl, hi, hv⟩
      · left; intro k hk; rcases List.mem_append.1 hk with h1 | h1
        · exact h k h1
        · rw [List.mem_singleton.1 h1]; exact hj
      · right; refine ⟨u, i, v ++ [j], by simp, hi, fun k hk => ?_⟩
        rcases List.mem_append.1 hk with h1 | h1
        · exact hv k h1
        · rw [List.mem_singleton.1 h1]; exact hj
    · right; exact ⟨w, j, [], by simp, hj, by simp⟩

lemma wp_append (u v : List T.P) :
    T.wordPeriod (u ++ v) = T.wordPeriod u * T.wordPeriod v := by
  simp [TuningData.wordPeriod]

/-- `ParamFacts.word_cycle` with `hq` in place of the class `TuningData.Quarter` -/
theorem word_cycle (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (H : HybHol)
    {R : ℂ → ℝ → ℝ → ℂ} (hR : Pseudo.Rays R)
    (hT : ∀ i, T.satellite i → SimpleTuning R (T.τ i) (T.period i)) {y : M}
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
      | cons j w => exact hq j _
    obtain ⟨ξ, hξ⟩ := tuning_cycle H hR (hT i (hw i List.mem_cons_self)) h1 hζ hl
    refine ⟨ξ, ?_⟩
    have : T.wordPeriod (i :: w) * k = T.period i * (T.wordPeriod w * k) := by
      simp [TuningData.wordPeriod, mul_assoc]
    rw [this]; exact hξ

/-- tuning preserves the multiplier of the attracting cycle, for ALL words -/
theorem transfer (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (H : HybHol) {R : ℂ → ℝ → ℝ → ℂ}
    (hR : Pseudo.Rays R) {rot : T.P → ℝ} (S : SatTuning T rot R) {𝒦 : List T.P → M → Set ℂ}
    (hT : TuningClass T 𝒦) (w : List T.P) {y : M} (hy : (y : ℂ) ≠ 1 / 4) {x l : ℂ}
    (h : IsCycle y 1 x l) (hl : ‖l‖ < 1) :
    ∃ ζ,
      (f (T.comp w y : M))^[T.wordPeriod w] ζ = ζ ∧
        deriv (f (T.comp w y : M))^[T.wordPeriod w] ζ = l :=
  by
  rcases split w with hw | ⟨u, i, v, rfl, hi, hv⟩
  · obtain ⟨ζ, hζ⟩ := word_cycle hq H hR S.simple hy h hl w hw
    rw [mul_one] at hζ
    refine ⟨ζ, ?_, hζ.mult⟩
    have := iterate_minimalPeriod (f := f (T.comp w y : M)) (x := ζ)
    rwa [hζ.per] at this
  · obtain ⟨ξ, hξ⟩ := word_cycle hq H hR S.simple hy h hl v hv
    rw [mul_one] at hξ
    obtain ⟨E, V, -, ⟨-, -, hh⟩, -⟩ := hT u i hi (T.comp v y)
    obtain ⟨ψ, hψ⟩ := hyb_iff.1 hh
    have hc : HC.pt T u i (T.comp v y) = (T.comp (u ++ [i] ++ v) y : M) := by
      rw [HC.pt, T.comp_append (u ++ [i]) v]; rfl
    rw [hc] at hψ
    obtain ⟨ζ, -, -, h1, h2⟩ :=
      hyb_cycle H hψ (fun z hz n => by rw [← iterate_succ_apply]; exact hz (n + 1))
        ((differentiable_f _).iterate _) hξ hl
    have h3 :=
      iterate_minimalPeriod (f := (f (T.comp (u ++ [i] ++ v) y : M))^[HC.per T u i]) (x :=
        ζ)
    rw [h1, ← iterate_mul] at h3
    rw [← iterate_mul] at h2
    rw [wp_append]
    exact ⟨ζ, h3, h2⟩

lemma zero_of_deriv {c ζ : ℂ} {p : ℕ} (h1 : (f c)^[p] ζ = ζ) (h2 : deriv (f c)^[p] ζ = 0) :
    (f c)^[p] 0 = 0 := by
  by_contra hne
  refine Pseudo.deriv_iter_ne c p ζ (fun i _ h0 => hne ?_) h2
  rw [← h0, ← iterate_add_apply, add_comm, iterate_add_apply, h1]

theorem center_per_of (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (H : HybHol)
    {R : ℂ → ℝ → ℝ → ℂ} (hR : Pseudo.Rays R) {rot : T.P → ℝ} (S : SatTuning T rot R)
    {𝒦 : List T.P → M → Set ℂ} (hT : TuningClass T 𝒦) :
    ∀ w, (f (T.center w))^[T.wordPeriod w] 0 = 0 := fun w =>
  by
  have h0 := cardioid_cycle 0
  have h1 : Chart.cardioid 0 = ((⟨0, zero_mem_M⟩ : M) : ℂ) := by simp [Chart.cardioid]
  rw [h1] at h0
  obtain ⟨ζ, a, b⟩ :=
    transfer hq H hR S hT w (y := ⟨0, zero_mem_M⟩) (by norm_num) h0 (by simp)
  exact zero_of_deriv a b

lemma mult_eq (p : ℕ) (c w : ℂ) : mult p c w = deriv (f c)^[p] w := by
  induction p with
  | zero => simp [mult]
  | succ p
    ih =>
    have hd : HasDerivAt (f c)^[p] (mult p c w) w := by rw [ih]; exact (((differentiable_f
        c).iterate p) w).hasDerivAt
    rw [iterate_succ', ((hasDerivAt_f' c _).comp w hd).deriv, mult, Finset.prod_range_succ,
      mul_comm];
    rfl

theorem holo_of (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (H : HybHol) {R : ℂ → ℝ → ℝ → ℂ}
    (hR : Pseudo.Rays R) {rot : T.P → ℝ} (S : SatTuning T rot R) {𝒦 : List T.P → M → Set ℂ}
    (hT : TuningClass T 𝒦)
    (hm : ∀ w, MultiplierMap (T.main w) (T.center w) (T.wordPeriod w)) :
    ∀ w,
      ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F (ball 0 (1 / 4)) ∧
          ∀ y : M, (y : ℂ) ∈ ball (0 : ℂ) (1 / 4) → F y = (T.comp w y : M) :=
  fun w => by
  obtain ⟨ψ, hψ, hψ'⟩ := hm w
  set s : ℂ → ℂ := fun z => (1 - 4 * z) ^ (1 / 2 : ℂ) with hs
  have hre : ∀ z ∈ ball (0 : ℂ) (1 / 4), 0 < (1 - 4 * z).re := fun z hz =>
    by
    have h1 := (abs_le.1 (Complex.abs_re_le_norm z)).2
    have h2 := mem_ball_zero_iff.1 hz
    simp; linarith
  have hsq : ∀ z, s z ^ 2 = 1 - 4 * z := fun z => by
    rw [hs]; simp only
    rw [← Complex.cpow_nat_mul]; norm_num
  have hsre : ∀ z ∈ ball (0 : ℂ) (1 / 4), 0 < (s z).re := fun z hz =>
    by
    have h1 := hre z hz
    have h0 : (1 - 4 * z) ≠ 0 := fun h => by rw [h] at h1; simp at h1
    rw [hs]; simp only; rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h2 : (Complex.log (1 - 4 * z) * (1 / 2)).im = Complex.arg (1 - 4 * z) / 2 := by
      rw [Complex.mul_im, Complex.log_im]; norm_num; ring
    rw [h2]
    have h3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    constructor <;> linarith [Real.pi_pos, h3.1, h3.2]
  have hlt : ∀ z ∈ ball (0 : ℂ) (1 / 4), ‖1 - s z‖ < 1 := fun z hz =>
    by
    have h1 := hsre z hz
    have h2 : ‖1 - s z‖ < ‖1 + s z‖ :=
      by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp; nlinarith
    have h3 : ‖1 - s z‖ * ‖1 + s z‖ < 1 :=
      by
      rw [← norm_mul, show (1 - s z) * (1 + s z) = 4 * z by linear_combination -hsq z,
        norm_mul]
      have := mem_ball_zero_iff.1 hz
      norm_num; linarith
    nlinarith [norm_nonneg (1 - s z)]
  refine ⟨fun z => ψ (1 - s z), ?_, fun y hy => ?_⟩
  · refine hψ.diff.comp (fun z hz => ?_) fun z hz => mem_ball_zero_iff.2 (hlt z hz)
    exact
      ((differentiableAt_const _).sub
          (((differentiableAt_const _).sub
                ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
            (Or.inl (hre z hz)))).differentiableWithinAt
  · have h1 := cardioid_cycle (1 - s y)
    have h2 : Chart.cardioid (1 - s y) = y := by
      simp only [Chart.cardioid]
      linear_combination (-1 / 4) * hsq y
    rw [h2] at h1
    have hy4 : (y : ℂ) ≠ 1 / 4 := fun h => by rw [h] at hy; simp at hy
    obtain ⟨ζ, a, b⟩ := transfer hq H hR S hT w hy4 h1 (hlt _ hy)
    have hC : (y : ℂ) ∈ Card := by
      refine ⟨(1 - s y) / 2, ?_, ?_⟩
      · have := iterate_minimalPeriod (f := f y) (x := (1 - s y) / 2)
        rwa [h1.per] at this
      · have := h1.mult
        rw [iterate_one] at this
        rw [this]
        exact hlt _ hy
    have :=
      hψ' (T.comp w y : M) ⟨_, ⟨y, hC, rfl⟩, rfl⟩ ζ a (by rw [mult_eq, b]; exact hlt _ hy)
    rw [mult_eq, b] at this; exact this


/-- as `transfer`, with the exact period -/
theorem transfer_exact (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (H : HybHol) {R : ℂ → ℝ → ℝ → ℂ}
    (hR : Pseudo.Rays R) {rot : T.P → ℝ} (S : SatTuning T rot R) {𝒦 : List T.P → M → Set ℂ}
    (hT : TuningClass T 𝒦)
    (hS : Prim.SmallJuliaSets T 𝒦) (w : List T.P) {y : M} (hy : (y : ℂ) ≠ 1 / 4) {x l : ℂ}
        (h : IsCycle y 1 x l) (hl : ‖l‖ < 1) :
    ∃ ζ, IsCycle (T.comp w y : M) (T.wordPeriod w) ζ l := by
  rcases split w with hw | ⟨u, i, v, rfl, hi, hv⟩
  · obtain ⟨ζ, hζ⟩ := word_cycle hq H hR S.simple hy h hl w hw
    rw [mul_one] at hζ
    exact ⟨ζ, hζ⟩
  · obtain ⟨ξ, hξ⟩ := word_cycle hq H hR S.simple hy h hl v hv
    rw [mul_one] at hξ
    obtain ⟨E, V, -, ⟨-, -, hh⟩, hKK⟩ := hT u i hi (T.comp v y)
    obtain ⟨ψ, hψ⟩ := hyb_iff.1 hh
    have hdis := hS.meet (u ++ [i]) (T.comp v y) (Or.inr (Or.inr ⟨u, i, rfl, hi⟩))
    rw [← hKK] at hdis
    have hc : ((T.comp (u ++ [i]) (T.comp v y) : M) : ℂ) = (T.comp (u ++ [i] ++ v) y : M) := by
      rw [T.comp_append (u ++ [i]) v]; rfl
    have hc' : HC.pt T u i (T.comp v y) = (T.comp (u ++ [i] ++ v) y : M) := hc
    rw [hc'] at hψ
    rw [hc, hc'] at hdis
    set c : ℂ := ((T.comp (u ++ [i] ++ v) y : M) : ℂ)
    have hp : 1 ≤ T.wordPeriod (u ++ [i]) := T.one_le_wordPeriod _
    change ∃ ζ, IsCycle c _ ζ l
    rw [wp_append]
    change HybVia ψ (f c)^[T.wordPeriod (u ++ [i])] (HC.Kf (f c)^[T.wordPeriod (u ++ [i])] E)
        _ at hψ
    change ∀ j < T.wordPeriod (u ++ [i]), ∀ k < T.wordPeriod (u ++ [i]), j ≠ k → ∀ z ∈ (f c)^[j]
        '' HC.Kf (f c)^[T.wordPeriod (u ++ [i])] E ∩ (f c)^[k] '' HC.Kf (f c)^[T.wordPeriod (u ++
        [i])] E,
      (f c)^[T.wordPeriod (u ++ [i])] z = z ∧ 1 < ‖deriv (f c)^[T.wordPeriod (u ++ [i])] z‖ at hdis
    generalize T.wordPeriod (u ++ [i]) = p at *
    generalize hk0 : T.wordPeriod v = k at *
    set g := (f c)^[p] with hg
    set K := HC.Kf g E
    have hK : ∀ z ∈ K, g z ∈ K := fun z hz n => by rw [← iterate_succ_apply]; exact hz (n + 1)
    have hKn : ∀ n, ∀ z ∈ K, g^[n] z ∈ K := fun n => by
      induction n with
      | zero => exact fun z hz => hz
      | succ n ih => intro z hz; rw [iterate_succ_apply]; exact ih _ (hK z hz)
    obtain ⟨ζ, hζ, -, h1, h2⟩ := hyb_cycle H hψ hK ((differentiable_f c).iterate p) hξ hl
    have hk := hξ.pos
    have h3 : (f c)^[p * k] ζ = ζ := by
      have := iterate_minimalPeriod (f := g) (x := ζ)
      rwa [h1, hg, ← iterate_mul] at this
    set d := minimalPeriod (f c) ζ with hddef
    have hd : (f c)^[d] ζ = ζ := iterate_minimalPeriod
    have hpd : p ∣ d := by
      by_contra hcon
      have h4 : 0 < d % p := Nat.pos_of_ne_zero fun e => hcon (Nat.dvd_of_mod_eq_zero e)
      have h5 : d % p < p := Nat.mod_lt _ (by omega)
      have h6 := hdis 0 (by omega) (d % p) h5 h4.ne
      -- a common point of two small Julia sets is repelling, but the cycle of `ζ` is attracting
      obtain ⟨r1, r2⟩ := h6 ζ ⟨⟨ζ, hζ, rfl⟩, g^[d / p] ζ, hKn _ ζ hζ, by rw [hg, ← iterate_mul,
          ← iterate_add_apply, Nat.mod_add_div, hd]⟩
      have r3 := HasDerivAt.iterate _ (((differentiable_f c).iterate p) ζ).hasDerivAt r1 k
      rw [← h2, r3.deriv, norm_pow] at hl
      exact absurd hl (not_lt.2 (one_le_pow₀ r2.le))
    obtain ⟨e, he⟩ := hpd
    have h7 : d = p * k := by
      refine Nat.dvd_antisymm (show IsPeriodicPt (f c) (p * k) ζ from h3).minimalPeriod_dvd ?_
      rw [he]
      refine mul_dvd_mul_left p ?_
      rw [← h1]
      have h8 : IsPeriodicPt g e ζ := by
        change g^[e] ζ = ζ
        rw [hg, ← iterate_mul, ← he, hd]
      exact h8.minimalPeriod_dvd
    exact ⟨ζ, Nat.mul_pos (by omega) hk, h7, by rw [iterate_mul]; exact h2⟩

/-- attracting cycles: same period and multiplier -/
lemma attr_eq {c z w m l : ℂ} {p q : ℕ} (h : IsCycle c p z m) (h' : IsCycle c q w l)
    (hm : ‖m‖ < 1) (hl : ‖l‖ < 1) : p = q ∧ m = l :=
  by
  have : NeZero p := ⟨h.pos.ne'⟩; have : NeZero q := ⟨h'.pos.ne'⟩
  obtain ⟨B, -, hB, -⟩ := SatRoot.cycle_of_isCycle h
  obtain ⟨W, -, hW, -⟩ := SatRoot.cycle_of_isCycle h'
  have hr := Quad.attracting_unique B W (by rw [hB]; exact hm) (by rw [hW]; exact hl)
  have hpq : p = q := by
    have h1 := congrArg Set.ncard hr
    rwa [← image_univ, ← image_univ, ncard_image_of_injective _ B.inj,
      ncard_image_of_injective _ W.inj, ncard_univ, ncard_univ, Nat.card_zmod,
      Nat.card_zmod] at h1
  subst hpq
  refine ⟨rfl, ?_⟩
  rw [← hB, ← hW, Quad.Cycle.mult, Quad.Cycle.mult]
  have key : ∀ C : Quad.Cycle c p, ∏ i, 2 * C.b i = ∏ᶠ x ∈ range C.b, 2 * x := fun C => by
    rw [finprod_mem_range C.inj, finprod_eq_prod_of_fintype]
  rw [key, key, hr]

theorem mult_of (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (hDH : Quad.Charts) (H : HybHol)
    {R : ℂ → ℝ → ℝ → ℂ} (hR : Pseudo.Rays R) {rot : T.P → ℝ} (S : SatTuning T rot R)
    {𝒦 : List T.P → M → Set ℂ}
    (hT : TuningClass T 𝒦) (hS : Prim.SmallJuliaSets T 𝒦) : ∀ w, MultiplierMap (T.main w)
        (T.center w) (T.wordPeriod w) := fun w => by
  set p := T.wordPeriod w with hpdef
  have : NeZero p := ⟨(Nat.lt_of_lt_of_le one_pos (T.one_le_wordPeriod w)).ne'⟩
  -- the parametrization of the main component by the multiplier
  have hM : ∀ μ ∈ ball (0 : ℂ) 1, Chart.cardioid μ ∈ M := fun μ h => cardioid_mem
      (mem_ball_zero_iff.1 h).le
  have hcyc : ∀ μ (h : μ ∈ ball (0 : ℂ) 1), ∃ ζ, IsCycle (T.comp w ⟨_, hM μ h⟩ : M) p ζ μ :=
      fun μ h =>
    transfer_exact hq H hR S hT hS w (y := ⟨_, hM μ h⟩) (cardioid_ne (mem_ball_zero_iff.1 h))
        (cardioid_cycle μ) (mem_ball_zero_iff.1 h)
  let g : ball (0 : ℂ) 1 → ℂ := fun μ => (T.comp w ⟨_, hM μ μ.property⟩ : M)
  have hcc : Continuous Chart.cardioid := by unfold Chart.cardioid; fun_prop
  have hg : Continuous g := continuous_subtypeVal.comp ((PrimCopy.continuous_comp w).comp
      (Continuous.subtype_mk (hcc.comp continuous_subtypeVal) _))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hg0 : g ⟨0, h0⟩ = T.center w := by
    simp only [g, TuningData.center]; congr 3; simp [Chart.cardioid]
  obtain ⟨ζ₀, hζ₀⟩ := hcyc 0 h0
  obtain ⟨B, -, hB, -⟩ := SatRoot.cycle_of_isCycle hζ₀
  obtain ⟨ψ, hψ, hψ0⟩ := hDH p _ B (by rw [hB]; simp)
  rw [hB] at hψ0
  change ψ 0 = g ⟨0, h0⟩ at hψ0
  have hopen : IsOpen (ψ '' ball 0 1) := HC.isOpen_unif (a := ψ 0) ⟨hψ.diff, hψ.inj, rfl, rfl⟩
  have hin : ∀ μ : ball (0 : ℂ) 1, g μ ∈ ψ '' ball 0 1 → ψ μ = g μ := fun μ ⟨l, hl, h⟩ => by
    obtain ⟨C, hC⟩ := hψ.mult l hl
    have h1 : ∃ z, IsCycle (ψ l) p z l := ⟨_, by have := SatRoot.isCycle_of_cycle C 0; rwa [hC]
        at this⟩
    rw [h] at h1
    obtain ⟨_, h1⟩ := h1
    obtain ⟨ζ, h2⟩ := hcyc μ μ.property
    rw [← (attr_eq h1 h2 (mem_ball_zero_iff.1 hl) (mem_ball_zero_iff.1 μ.property)).2, h]
  have hall : ∀ μ : ball (0 : ℂ) 1, ψ μ = g μ := by
    have : PreconnectedSpace (ball (0 : ℂ) 1) := Subtype.preconnectedSpace (convex_ball _
        _).isPreconnected
    have hcl : IsClosed {μ : ball (0 : ℂ) 1 | ψ μ = g μ} := isClosed_eq
        (continuousOn_iff_continuous_domRestrict.1 hψ.diff.continuousOn) hg
    have hop : IsOpen {μ : ball (0 : ℂ) 1 | ψ μ = g μ} := by
      have : {μ : ball (0 : ℂ) 1 | ψ μ = g μ} = g ⁻¹' (ψ '' ball 0 1) := by
        ext μ; exact ⟨fun h => ⟨μ, μ.property, h⟩, hin μ⟩
      rw [this]; exact hopen.preimage hg
    have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨0, h0⟩, hψ0⟩
    intro μ
    have h1 : μ ∈ {μ : ball (0 : ℂ) 1 | ψ μ = g μ} := by rw [this]; exact mem_univ μ
    exact h1
  refine ⟨ψ, ⟨hψ.diff, hψ.inj, ?_, hψ0.trans hg0⟩, ?_⟩
  · ext c; constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [hall ⟨μ, hμ⟩]
      exact ⟨_, ⟨⟨_, hM μ hμ⟩, by change Chart.cardioid μ ∈ Card; rw [PrimCopy.card_eq]; exact ⟨μ,
          hμ, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : (y : ℂ) ∈ Card := hy
      rw [PrimCopy.card_eq] at hy'
      obtain ⟨μ, hμ, h⟩ := hy'
      refine ⟨μ, hμ, ?_⟩
      rw [hall ⟨μ, hμ⟩]; simp only [g]; congr 3
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ z hz hm
    have hy' : (y : ℂ) ∈ Card := hy
    rw [PrimCopy.card_eq] at hy'
    obtain ⟨μ, hμ, h⟩ := hy'
    have hyy : (⟨_, hM μ hμ⟩ : M) = y := Subtype.ext h
    obtain ⟨ζ, h2⟩ := hcyc μ hμ
    rw [hyy] at h2
    -- `z` has minimal period `d ∣ p`, with an attracting cycle; by uniqueness `d = p`
    set c : ℂ := ((T.comp w y : M) : ℂ)
    have hz' : IsPeriodicPt (f c) p z := hz
    obtain ⟨e, he⟩ := hz'.minimalPeriod_dvd
    have C : IsCycle c (minimalPeriod (f c) z) z (deriv (f c)^[minimalPeriod (f c) z] z) :=
        ⟨hz'.minimalPeriod_pos (NeZero.pos p), rfl, rfl⟩
    rw [mult_eq] at hm ⊢
    have h3 := HasDerivAt.iterate _ (((FinOrb.differentiable_f c).iterate (minimalPeriod (f c) z))
        z).hasDerivAt C.fix e
    rw [← iterate_mul, ← he] at h3
    have hd : ‖deriv (f c)^[minimalPeriod (f c) z] z‖ < 1 := by
      rw [h3.deriv, norm_pow] at hm
      by_contra hcon
      exact absurd hm (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))
    obtain ⟨h4, h5⟩ := attr_eq C h2 hd (mem_ball_zero_iff.1 hμ)
    rw [h4] at h5
    rw [h5, hall ⟨μ, hμ⟩]; simp only [g]; rw [hyy]

/-- **`SizeFacts` follows.** -/
theorem sizeFacts_of (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (hDH : Quad.Charts)
    (H : HybHol) {R : ℂ → ℝ → ℝ → ℂ} (hR : Pseudo.Rays R) {rot : T.P → ℝ}
    (S : SatTuning T rot R) {𝒦 : List T.P → M → Set ℂ} (hT : TuningClass T 𝒦)
    (hS : Prim.SmallJuliaSets T 𝒦) : SizeFacts T :=
  have hm := mult_of hq hDH H hR S hT hS
  ⟨center_per_of hq H hR S hT, hm, open_of hm, holo_of hq H hR S hT hm⟩

lemma to_alpha {c a : ℂ} (h1 : f c a = a) (h2 : ‖deriv (f c) a‖ < 1) :
    Tendsto (fun n => (f c)^[n] 0) atTop (𝓝 a) :=
  by
  have hC : IsCycle c 1 a (deriv (f c) a) :=
    ⟨one_pos, minimalPeriod_eq_one_iff_isFixedPt.2 h1, by rw [iterate_one]⟩
  obtain ⟨B, h3, h4, -⟩ := SatRoot.cycle_of_isCycle hC
  obtain ⟨j, hj⟩ := Quad.attracts B (by rw [h4]; exact h2)
  have h5 : B.b 0 = a := by rw [h3]; simp
  rw [h5] at hj
  simp only [one_mul] at hj
  exact (tendsto_add_atTop_iff_nat j).1 hj

lemma alpha_mem {c a : ℂ} (h1 : f c a = a) (h2 : ‖deriv (f c) a‖ < 1) {p : ℕ} (hp : 1 ≤ p)
    {K : Set ℂ} (hK : IsCompact K) (h0 : (0 : ℂ) ∈ K) (hm : ∀ z ∈ K, (f c)^[p] z ∈ K) :
    a ∈ K :=
  by
  have h3 : Tendsto (fun n => (f c)^[p * n] 0) atTop (𝓝 a) :=
    (to_alpha h1 h2).comp (tendsto_id.const_mul_atTop' (by omega))
  refine hK.isClosed.mem_of_tendsto h3 (Eventually.of_forall fun n => ?_)
  rw [iterate_mul]
  induction n with
  | zero => exact h0
  | succ n ih => rw [iterate_succ_apply']; exact hm _ ih

end MLC.NoSize
