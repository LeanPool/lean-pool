/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnAB

/-! # The tuning data, package D: persistence of a quadratic-like restriction

Paper proof: `notes-review/TunPackages-proof.md`, D. `persist : Tun.Persist`.
* `inj_near`, `onto_near`: a map `z ↦ f_c^m(z)` that is injective on the open set `D` stays
  injective on a compact subset of `D` for parameters `b` near `c`, and continues to take given
  compact sets of values (Hurwitz);
* `persist`: with Riemann maps `f_c^n(ψ t) = φ(t²)` let `V' = φ(|t| < ρ)`; for `b` near `c` the
  inverse branch of `f_b^{n-1}` on `V'` gives the disk `D_b`, and `f_b^n : f_b⁻¹(D_b) → V'` is
  quadratic-like. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Tn
open MLC.HC MLC.Lit MLC.LitRen

variable {n m : ℕ} {c : ℂ}

lemma joint (m : ℕ) : Continuous fun p : ℂ × ℂ => (f p.1)^[m] p.2 :=
  continuous_iff_continuousAt.2 fun p => (DynR.iter_an m p).continuousAt

/-- injectivity on a compact set persists -/
lemma inj_near {D L : Set ℂ} (hD : IsOpen D) (hi : InjOn (f c)^[m] D) (hL : IsCompact L)
    (hLD : L ⊆ D) : ∀ᶠ b in 𝓝 c, InjOn (f b)^[m] L :=
  by
  have key : ∀ᶠ b in 𝓝 c, ∀ p ∈ L ×ˢ L, (f b)^[m] p.1 = (f b)^[m] p.2 → p.1 = p.2 :=
    by
    refine
      (hL.prod hL).eventually_forall_of_forall_eventually (P := fun b (p : ℂ × ℂ) =>
        (f b)^[m] p.1 = (f b)^[m] p.2 → p.1 = p.2) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases h : x = y
    · subst h
      have hd : deriv (f c)^[m] x ≠ 0 :=
        Koebe.deriv_ne_zero_of_injOn hD (Pseudo.f_iter_diff c m).differentiableOn hi
          (hLD hx)
      obtain ⟨ρ, hρ, h1⟩ :=
        DynR.lower (F := fun q : ℂ × ℂ => (f q.1)^[m] q.2) (DynR.iter_an m (c, x))
          (Pseudo.f_iter_diff c m x).hasDerivAt (half_lt_self (norm_pos_iff.2 hd))
      have h2 : ball c ρ ×ˢ (ball x ρ ×ˢ ball x ρ) ∈ 𝓝 (c, (x, x)) :=
        prod_mem_nhds (ball_mem_nhds _ hρ)
          (prod_mem_nhds (ball_mem_nhds _ hρ) (ball_mem_nhds _ hρ))
      filter_upwards [h2] with q hq e
      have h3 := h1 _ hq.1 _ hq.2.1 _ hq.2.2
      simp only at h3
      rw [e, sub_self, norm_zero] at h3
      have h4 : 0 < ‖deriv (f c)^[m] x‖ / 2 := half_pos (norm_pos_iff.2 hd)
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h3 h4))
    · have h1 : (f c)^[m] x ≠ (f c)^[m] y := fun e => h (hi (hLD hx) (hLD hy) e)
      have c1 : Continuous fun q : ℂ × ℂ × ℂ => (f q.1)^[m] q.2.1 :=
        (joint m).comp (by fun_prop : Continuous fun q : ℂ × ℂ × ℂ => (q.1, q.2.1))
      have c2 : Continuous fun q : ℂ × ℂ × ℂ => (f q.1)^[m] q.2.2 :=
        (joint m).comp (by fun_prop : Continuous fun q : ℂ × ℂ × ℂ => (q.1, q.2.2))
      filter_upwards [(isOpen_ne_fun c1 c2).mem_nhds
          (show (c, (x, y)) ∈ {q : ℂ × ℂ × ℂ | (f q.1)^[m] q.2.1 ≠ (f q.1)^[m] q.2.2} from
            h1)] with
        q hq e using absurd e hq
  filter_upwards [key] with b hb x hx y hy e using hb (x, y) ⟨hx, hy⟩ e

/-- values on a compact set persist -/
lemma onto_near {D E A : Set ℂ} (hD : IsOpen D) (hi : InjOn (f c)^[m] D) (hE : IsOpen E)
    (hED : E ⊆ D) (hA : IsCompact A) (h : A ⊆ (f c)^[m] '' E) :
    ∀ᶠ b in 𝓝 c, A ⊆ (f b)^[m] '' E :=
  by
  refine
    hA.eventually_forall_of_forall_eventually (P := fun b v => v ∈ (f b)^[m] '' E)
      fun v hv => ?_
  obtain ⟨x, hx, rfl⟩ := h hv
  obtain ⟨ε, hε, hεE⟩ := Metric.isOpen_iff.1 hE x hx
  have hd : deriv (f c)^[m] x ≠ 0 :=
    Koebe.deriv_ne_zero_of_injOn hD (Pseudo.f_iter_diff c m).differentiableOn hi (hED hx)
  have hu :=
    HC.hurwitz (l := 𝓝 (c, (f c)^[m] x)) (F := fun q z => (f q.1)^[m] z - q.2) (g :=
      fun z => (f c)^[m] z - (f c)^[m] x) (t₀ := x) one_pos
      (Eventually.of_forall fun q =>
        ((Pseudo.f_iter_diff q.1 m).sub_const _).differentiableOn)
      (fun t _ => by
        rw [← nhds_prod_eq]
        have h1 : Continuous fun q : (ℂ × ℂ) × ℂ => (f q.1.1)^[m] q.2 - q.1.2 :=
          ((joint m).comp
                (by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.2))).sub
            (by fun_prop)
        exact h1.tendsto ((c, (f c)^[m] x), t))
      ((Pseudo.f_iter_diff c m).sub_const _).differentiableOn (sub_self _) (fun h1 => ?_) hε
  · filter_upwards [hu] with q ⟨z, hz, h1⟩ using ⟨z, hεE hz, sub_eq_zero.1 h1⟩
  · refine hd ?_
    have h2 : (f c)^[m] =ᶠ[𝓝 x] fun _ => (f c)^[m] x := h1.mono fun z hz => sub_eq_zero.1 hz
    rw [h2.deriv_eq, deriv_const]

/--
closed conditions persist: `{z | f_b(z) ∈ L, f_b^n(z) ∈ A}` is upper semicontinuous in `b`
-/
lemma usc {L A O : Set ℂ} (hL : IsCompact L) (hA : IsClosed A) (hO : IsOpen O)
    (h : ∀ z, f c z ∈ L → (f c)^[n] z ∈ A → z ∈ O) :
    ∀ᶠ b in 𝓝 c, ∀ z, f b z ∈ L → (f b)^[n] z ∈ A → z ∈ O :=
  by
  obtain ⟨B, hB⟩ := hL.isBounded.exists_norm_le
  set R := B + ‖c‖ + 2
  have hf : Continuous fun q : ℂ × ℂ => f q.1 q.2 := by simpa using joint 1
  have h1 : ∀ᶠ b in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) R \ O, ¬(f b z ∈ L ∧ (f b)^[n] z ∈ A) :=
    by
    refine
      ((isCompact_closedBall (0 : ℂ) R).diff hO).eventually_forall_of_forall_eventually
        (P := fun b z => ¬(f b z ∈ L ∧ (f b)^[n] z ∈ A)) fun z hz => ?_
    have h2 : IsClosed {q : ℂ × ℂ | f q.1 q.2 ∈ L ∧ (f q.1)^[n] q.2 ∈ A} :=
      (hL.isClosed.preimage hf).inter (hA.preimage (joint n))
    exact h2.isOpen_compl.mem_nhds fun h3 => hz.2 (h z h3.1 h3.2)
  filter_upwards [h1, ball_mem_nhds c one_pos] with b hb hbc z hz hz'
  by_contra hzO
  refine hb z ⟨?_, hzO⟩ ⟨hz, hz'⟩
  have h2 : ‖z ^ 2 + b‖ ≤ B := hB _ hz
  have h3 : ‖b‖ ≤ ‖c‖ + 1 := by
    have h4 := norm_sub_norm_le b c
    rw [mem_ball, dist_eq_norm] at hbc; linarith
  have h4 : ‖z‖ ^ 2 ≤ B + ‖b‖ := by
    rw [← norm_pow, show z ^ 2 = z ^ 2 + b - b by ring]; exact (norm_sub_le _ _).trans (by linarith)
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- **Package D.** -/
theorem persist : Tun.Persist := fun c n U V hn hQ _ _ => by
  have hT : TopQL c n U V := topQL hQ
  have hUo : IsOpen U := hT.1
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := hQ
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hs' : ∀ b z, (f b)^[n - 1] (f b z) = (f b)^[n] z := fun b z => by rw [←
    Function.iterate_succ_apply, show (n - 1).succ = n by omega]
  have hψ : ∀ {t : ℂ}, t ∈ ball (0 : ℂ) 1 → ψ t ∈ U := fun ht => h1.image ▸ mem_image_of_mem _ ht
  -- `U` is symmetric
  have hsym : ∀ z ∈ U, -z ∈ U := fun z hz => by
    rw [← h1.image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have ht' : -t ∈ ball (0 : ℂ) 1 := by simpa using ht
    rcases LitRen.top_pm hn hT (hψ ht) (hψ ht') (by rw [h3 t ht, h3 _ ht', neg_sq]) with h | h
    · have h6 := h1.inj ht' ht h
      have h7 : t = 0 := self_eq_neg.1 h6.symm
      rw [h7, h1.zero, neg_zero]; rw [h7] at ht; simpa [h1.zero] using hψ ht
    · rw [← h]; exact hψ ht'
  have hsq : ∀ z u, u ∈ U → f c z = f c u → z ∈ U := fun z u hu e => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel (show z ^ 2 + c = u ^ 2 + c from e))
      with h | h
    · rwa [h]
    · rw [h]; exact hsym u hu
  -- `f^{n-1}` on `D = f(U)`
  set D := f c '' U
  have hfo : IsOpenMap (f c) := by simpa using Pseudo.isOpenMap_iter c 1
  have hDo : IsOpen D := hfo _ hUo
  have hDi : InjOn (f c)^[n - 1] D := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
    rw [hs', hs'] at e
    rcases LitRen.top_pm hn hT hu hv e with h | h
    · rw [h]
    · rw [h]; simp [f]
  -- the radii
  obtain ⟨ρ, hρ0, hρ1, hρU⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ closure U ⊆ φ '' ball 0 ρ := by
    have hop : ∀ r : ℝ, r ≤ 1 → IsOpen (φ '' ball 0 r) := fun r hr => Two.open_image' isOpen_ball
      h2.diff h2.inj isOpen_ball (ball_subset_ball hr)
    obtain ⟨T, hT2⟩ := h4.elim_finite_subcover (fun r : Ioo (0 : ℝ) 1 => φ '' ball 0 r.val)
      (fun r => hop _ r.property.2.le) fun z hz => by
      have h6 := h5 hz
      rw [← h2.image] at h6
      obtain ⟨t, ht, rfl⟩ := h6
      obtain ⟨r, hr1, hr2⟩ := exists_between (mem_ball_zero_iff.1 ht)
      exact mem_iUnion.2 ⟨⟨r, (norm_nonneg t).trans_lt hr1, hr2⟩, mem_image_of_mem _
        (mem_ball_zero_iff.2 hr1)⟩
    have h6 : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ r ∈ T, r.val ≤ ρ := by
      refine T.induction_on ⟨1 / 2, by norm_num, by norm_num, by simp⟩ ?_
      rintro a S - ⟨ρ, a1, a2, a3⟩
      refine ⟨max ρ a.val, lt_max_of_lt_left a1, max_lt a2 a.property.2, fun r hr => ?_⟩
      rcases Finset.mem_insert.1 hr with h | h
      · rw [h]; exact le_max_right _ _
      · exact (a3 r h).trans (le_max_left _ _)
    obtain ⟨ρ, a1, a2, a3⟩ := h6
    refine ⟨ρ, a1, a2, hT2.trans (iUnion₂_subset fun r hr => image_mono (ball_subset_ball (a3 r
      hr)))⟩
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, Real.sqrt ρ < s ∧ s < 1 :=
    exists_between (by rw [Real.sqrt_lt' one_pos]; simpa using hρ1)
  have hs0 : 0 < s := (Real.sqrt_nonneg ρ).trans_lt hs1
  have hsρ : ρ < s ^ 2 := (Real.sqrt_lt' hs0).1 hs1
  have bs : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs2
  have bρ : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  set V' := φ '' ball 0 ρ with hV'
  set A := φ '' closedBall 0 ρ with hA
  have hV'o : IsOpen V' := Two.open_image' isOpen_ball h2.diff h2.inj isOpen_ball (ball_subset_ball
    hρ1.le)
  have hAc : IsCompact A := (isCompact_closedBall _ _).image_of_continuousOn
    (h2.diff.continuousOn.mono bρ)
  have hVA : V' ⊆ A := image_mono ball_subset_closedBall
  have hV's : IsSimplyConnected V' := by
    refine simply_unif (ψ := fun t => φ (ρ * t)) (a := φ 0) ⟨h2.diff.comp (by fun_prop)
      fun t ht => ?_, fun x hx y hy e => ?_, ?_, by simp⟩
    · rw [mem_ball_zero_iff] at ht ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]; nlinarith [norm_nonneg t]
    · have key : ∀ t ∈ ball (0 : ℂ) 1, (ρ : ℂ) * t ∈ ball (0 : ℂ) 1 := fun t ht => by
        rw [mem_ball_zero_iff] at ht ⊢
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]; nlinarith [norm_nonneg t]
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hρ0.ne') (h2.inj (key x hx) (key y hy) e)
    · ext z; constructor
      · rintro ⟨t, ht, rfl⟩
        refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
        exact mul_lt_of_lt_one_right hρ0 (mem_ball_zero_iff.1 ht)
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t / ρ, mem_ball_zero_iff.2 ?_, by simp only; rw [mul_div_cancel₀ _ (ofReal_ne_zero.2
          hρ0.ne')]⟩
        rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, div_lt_one hρ0]; exact
          mem_ball_zero_iff.1 ht
  -- the compact part of `D`
  set L := f c '' (ψ '' closedBall 0 s)
  set E := f c '' (ψ '' ball 0 s)
  have hLc : IsCompact L := ((isCompact_closedBall _ _).image_of_continuousOn
    (h1.diff.continuousOn.mono bs)).image (f_diff c).continuous
  have hLD : L ⊆ D := by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact mem_image_of_mem _ (hψ (bs ht))
  have hEo : IsOpen E := hfo _ (Two.open_image' isOpen_ball h1.diff h1.inj isOpen_ball
    (ball_subset_ball hs2.le))
  have hEL : E ⊆ L := image_mono (image_mono ball_subset_closedBall)
  have hAE : A ⊆ (f c)^[n - 1] '' E := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
    have hts : ‖t‖ < s := by
      rw [← ht, mem_closedBall_zero_iff, norm_pow] at hw
      exact lt_of_pow_lt_pow_left₀ 2 hs0.le (hw.trans_lt hsρ)
    exact ⟨_, ⟨_, ⟨t, mem_ball_zero_iff.2 hts, rfl⟩, rfl⟩, by rw [hs', h3 t (mem_ball_zero_iff.2
      (hts.trans hs2)), ht]⟩
  let W : ℂ → Set ℂ := fun b => f b ⁻¹' (E ∩ (f b)^[n - 1] ⁻¹' V')
  have mW : ∀ {b z}, z ∈ W b ↔ f b z ∈ E ∧ (f b)^[n] z ∈ V' := fun {b z} => by rw [← hs' b z]; rfl
  -- the limit of the sets `W b`
  have hS : ∀ z, f c z ∈ L → (f c)^[n] z ∈ A → z ∈ closure (W c) := fun z a1 ⟨w, hw, e⟩ => by
    obtain ⟨u, hu, e1⟩ := hLD a1
    have hz := hsq z u hu e1.symm
    rw [← h1.image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [h3 t ht] at e
    have e2 : w = t ^ 2 := h2.inj (bρ hw) (Mod.sq_ball ht) e
    rw [e2, mem_closedBall_zero_iff, norm_pow] at hw
    have h6 : Tendsto (fun x : ℝ => ψ (x * t)) (𝓝[<] 1) (𝓝 (ψ t)) := by
      have h7 : ContinuousAt ψ t := h1.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)
      have h8 : Tendsto (fun x : ℝ => (x : ℂ) * t) (𝓝[<] 1) (𝓝 t) := by
        have h9 : Continuous fun x : ℝ => (x : ℂ) * t := by fun_prop
        have := h9.tendsto 1
        simp only [ofReal_one, one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h7.tendsto.comp h8
    refine mem_closure_of_tendsto h6 ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with x hx
    have h7 : ‖(x : ℂ) * t‖ ^ 2 < ρ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hx.1.le, mul_pow]
      have h8 : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hx.2 two_ne_zero
      rcases (sq_nonneg ‖t‖).eq_or_lt with h9 | h9
      · rw [← h9, mul_zero]; exact hρ0
      · nlinarith
    have h8 : ‖(x : ℂ) * t‖ < s := lt_of_pow_lt_pow_left₀ 2 hs0.le (h7.trans hsρ)
    refine mW.2 ⟨⟨_, ⟨_, mem_ball_zero_iff.2 h8, rfl⟩, rfl⟩, ?_⟩
    rw [h3 _ (mem_ball_zero_iff.2 (h8.trans hs2))]
    exact ⟨_, by rw [mem_ball_zero_iff, norm_pow]; exact h7, rfl⟩
  have hWU : W c ⊆ U := fun z hz => by
    obtain ⟨u, hu, e⟩ := hLD (hEL (mW.1 hz).1)
    exact hsq z u hu e.symm
  have hin : ∀ O, IsOpen O → closure (W c) ⊆ O → ∀ᶠ b in 𝓝 c, ∀ z, f b z ∈ L → (f b)^[n]
    z ∈ A → z ∈ O := fun O hO h => usc hLc hAc.isClosed hO fun z a1 a2 => h (hS z a1 a2)
  have hQL : ∀ᶠ b in 𝓝 c, QL (f b)^[n] (W b) V' := by
    have c1 : ∀ᶠ b in 𝓝 c, b ∈ E ∧ (f b)^[n - 1] b ∈ V' := by
      have k1 : c ∈ E := ⟨_, ⟨0, mem_ball_self hs0, rfl⟩, by rw [h1.zero]; simp [f]⟩
      have k2 : (f c)^[n - 1] c ∈ V' := by
        have := h3 0 b0
        rw [h1.zero, ← hs', zero_pow two_ne_zero] at this
        have e : f c 0 = c := by simp [f]
        rw [e] at this; rw [this]; exact ⟨0, mem_ball_self hρ0, rfl⟩
      exact Filter.Eventually.and (hEo.mem_nhds k1) ((((joint (n - 1)).comp (by fun_prop :
        Continuous fun b : ℂ => (b, b))).tendsto c).eventually (hV'o.mem_nhds k2))
    filter_upwards [c1, inj_near hDo hDi hLc hLD, onto_near hDo hDi hEo (hEL.trans hLD) hAc hAE,
      hin V' hV'o ((closure_mono hWU).trans hρU)] with b k1 k2 k3 k4
    have hDb : IsOpen (E ∩ (f b)^[n - 1] ⁻¹' V') := hEo.inter (hV'o.preimage (Pseudo.f_iter_diff b
      _).continuous)
    have hib : InjOn (f b)^[n - 1] (E ∩ (f b)^[n - 1] ⁻¹' V') := k2.mono (inter_subset_left.trans
      hEL)
    have him : (f b)^[n - 1] '' (E ∩ (f b)^[n - 1] ⁻¹' V') = V' := by
      refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) fun v hv => ?_
      obtain ⟨z, hz, rfl⟩ := k3 (hVA hv)
      exact ⟨z, ⟨hz, hv⟩, rfl⟩
    -- `D_b` is a disk
    obtain ⟨χ, hχ⟩ : ∃ χ, Unif χ (E ∩ (f b)^[n - 1] ⁻¹' V') b := by
      obtain ⟨ω, hω⟩ := riem hyps.riem hV'o hV's (fun h => by
        have := hAc.isBounded.subset hVA
        rw [h] at this; exact NormedSpace.unbounded_univ ℝ ℂ this) (a := φ 0) ⟨0, mem_ball_self hρ0,
          rfl⟩
      obtain ⟨g1, g2⟩ := Two.inv_holo hDb (Pseudo.f_iter_diff b (n - 1)).differentiableOn hib
      rw [him] at g1 g2
      have hωm : MapsTo ω (ball 0 1) V' := fun t ht => hω.image ▸ mem_image_of_mem _ ht
      have hu : Unif (fun t => Function.invFunOn (f b)^[n - 1] (E ∩ (f b)^[n - 1] ⁻¹' V') (ω t))
        (E ∩ (f b)^[n - 1] ⁻¹' V')
          (Function.invFunOn (f b)^[n - 1] (E ∩ (f b)^[n - 1] ⁻¹' V') (ω 0)) := by
        refine ⟨g2.comp hω.diff hωm, fun x hx y hy e => hω.inj hx hy ?_, ?_, rfl⟩
        · rw [← (g1 _ (hωm hx)).2, ← (g1 _ (hωm hy)).2]; exact congrArg _ e
        · ext z; constructor
          · rintro ⟨t, ht, rfl⟩; exact (g1 _ (hωm ht)).1
          · intro hz
            have h6 : (f b)^[n - 1] z ∈ V' := hz.2
            rw [← hω.image] at h6
            obtain ⟨t, ht, e⟩ := h6
            exact ⟨t, ht, hib (g1 _ (hωm ht)).1 hz (by rw [(g1 _ (hωm ht)).2, e])⟩
      exact riem hyps.riem hDb (simply_unif hu) (fun h => by
        have := hLc.isBounded.subset (inter_subset_left.trans hEL : E ∩ (f b)^[n - 1] ⁻¹' V' ⊆ L)
        rw [h] at this; exact NormedSpace.unbounded_univ ℝ ℂ this) k1
    have hcl : closure (W b) ⊆ {z | f b z ∈ L ∧ (f b)^[n] z ∈ A} := closure_minimal (fun z hz =>
      ⟨hEL (mW.1 hz).1, hVA (mW.1 hz).2⟩)
      ((hLc.isClosed.preimage (f_diff b).continuous).inter (hAc.isClosed.preimage
        (Pseudo.f_iter_diff b n).continuous))
    exact ql_of_sq hχ (Pseudo.f_iter_diff b _).differentiableOn hib him (fun z _ => (hs' b z).symm)
      ((pre_compact hLc).of_isClosed_subset isClosed_closure fun z hz => (hcl hz).1)
      fun z hz => k4 z (hcl hz).1 (hcl hz).2
  refine ⟨W c, V', W, hWU, hQL.self_of_nhds, hQL, fun C hC hCc => ?_, fun O hO h => ?_⟩
  · refine hCc.eventually_forall_of_forall_eventually (P := fun b z => z ∈ W b) fun z hz => ?_
    have hf : Continuous fun q : ℂ × ℂ => f q.1 q.2 := by simpa using joint 1
    filter_upwards [((hEo.preimage hf).inter (hV'o.preimage (joint n))).mem_nhds (show (c, z)
      ∈ _ from mW.1 (hC hz))] with q hq using mW.2 hq
  · filter_upwards [hin O hO h] with b hb z hz using hb z (hEL (mW.1 hz).1) (hVA (mW.1 hz).2)

end MLC.Tn
