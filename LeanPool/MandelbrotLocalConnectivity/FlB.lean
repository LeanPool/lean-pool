/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TwA
public import LeanPool.MandelbrotLocalConnectivity.UnifC
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB
public import LeanPool.MandelbrotLocalConnectivity.Shorten

/-!
# The annular cover of a disk without a full continuum is injective modulo `ℤ`

`notes-review/Bounds-blueprint.md`, package A6c. `ann`: let `O` be a bounded simply connected
domain, `K ⊆ O` a full continuum, `P : S h → O ∖ K` the annular cover at `K`. If `P z = P w`, then
`w - z ∈ ℤ`.

*Proof.* `Θ` = the exterior Riemann map of `K`, `Ã` = the points `ζ` with `Re ζ > 0` and `exp ζ ∈
Θ(O ∖ K)`. `Ã` is connected, and it is simply connected: from a point outside a path leads to `∞`
(`path_out`, lifted by `exp`). So `φ∘exp : Ã → O ∖ K` lifts to `S h`, and the lift `L : S h → Ã`
of `P` is injective. `L (z + 1) = L z + 2πi m`; the strip `0 < Re < ρ` is connected, so `m = ±1`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Fl
open MLC.Funnel MLC.Annul MLC.CoverFacts MLC.Tw MLC.Harnack MLC.ArmLoop
open MLC.Unif (Hull)

lemma exp_cov : ∃ hm : MapsTo exp univ {0}ᶜ, IsCoveringMap hm.restrict := by
  refine ⟨fun z _ => exp_ne_zero z, ?_⟩
  exact isCoveringMap_exp.comp_homeomorph (Homeomorph.Set.univ ℂ)

/-- in a simply connected domain every compact set is inside a full continuum -/
lemma exists_full {O Q : Set ℂ} (hO : IsOpen O) (hc : IsConnected O)
    (hb : Bornology.IsBounded O) (hH : Hull O) (hQ : IsCompact Q) (hQO : Q ⊆ O) :
    ∃ M, IsCompact M ∧ IsConnected M ∧ IsPreconnected Mᶜ ∧ M.Nontrivial ∧ Q ⊆ M ∧ M ⊆ O :=
  by
  obtain ⟨a, ha⟩ := hc.nonempty
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, -⟩ :=
    Unif.riemannMapping Uz.planeUnif schoenflies O hO hc.isPreconnected
      (fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)) hH a ha
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ χ '' Q ⊆ closedBall 0 r :=
    by
    have hc1 : IsCompact (χ '' Q) := hQ.image_of_continuousOn (h3.continuousOn.mono hQO)
    obtain ⟨r, hr, hr'⟩ :=
      exists_lt_subset_ball hc1.isClosed
        (by rintro _ ⟨x, hx, rfl⟩; exact h4 (hQO hx) : χ '' Q ⊆ ball 0 1)
    exact
      ⟨max r (1 / 2), by positivity, max_lt hr (by norm_num),
        hr'.trans
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _)))⟩
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hinj : InjOn ψ (ball 0 1) := fun x hx y hy e => by rw [← h5 x hx, e, h5 y hy]
  refine
    ⟨ψ '' closedBall 0 r,
      (isCompact_closedBall _ _).image_of_continuousOn (h1.continuousOn.mono hs),
      ⟨⟨_, 0, by simp [hr0.le], rfl⟩,
        (convex_closedBall _ _).isPreconnected.image _ (h1.continuousOn.mono hs)⟩,
      ?_, ?_, fun x hx => ⟨χ x, hr ⟨x, hx, rfl⟩, h6 x (hQO hx)⟩, ?_⟩
  · have hm : MapsTo (fun z : ℂ => (r : ℂ) * z) (closedBall 0 1) (closedBall 0 r) :=
      fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]; nlinarith
    have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have :=
      ParamFacts.disk_compl (B := fun z => ψ (r * z))
        (h1.continuousOn.comp (by fun_prop) (hm.mono_right hs)) fun x hx y hy e =>
        mul_left_cancel₀ hne (hinj (hs (hm hx)) (hs (hm hy)) e)
    convert this using 2
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z / r, ?_, by simp only []; congr 1; field_simp⟩
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le]; exact (div_le_one hr0).2 hz
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hm hz, rfl⟩
  · have hm : (r : ℂ) ∈ closedBall (0 : ℂ) r := by simp [abs_of_pos hr0]
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := by simp [hr0.le]
    refine ⟨_, ⟨_, h0, rfl⟩, _, ⟨_, hm, rfl⟩, fun e => hr0.ne ?_⟩
    exact_mod_cast hinj (hs h0) (hs hm) e
  · rintro _ ⟨z, hz, rfl⟩; exact h2 (hs hz)

/-- from a point outside a full continuum a path leads to infinity -/
lemma path_out {M : Set ℂ} (hM : IsCompact M) (hc : IsConnected M) (hf : IsPreconnected Mᶜ)
    (hn : M.Nontrivial) {y : ℂ} (hy : y ∉ M) :
    ∃ r : ℝ → ℂ,
      ContinuousOn r (Ici 1) ∧
        r 1 = y ∧ (∀ t ∈ Ici (1 : ℝ), r t ∉ M) ∧ Tendsto r atTop (Bornology.cobounded ℂ) :=
  by
  obtain ⟨φ, Θ, X⟩ :=
    extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies) M hM hc hf hn
  have h1 := X.Θ_norm y hy
  have hm : ∀ t ∈ Ici (1 : ℝ), 1 < ‖(t : ℂ) * Θ y‖ := fun t ht =>
    by
    have ht : 1 ≤ t := ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
  refine
    ⟨fun t => φ (t * Θ y), X.φ_diff.continuousOn.comp (by fun_prop) hm, by
      simp [X.φ_Θ y hy], fun t ht => X.φ_notMem _ (hm t ht), X.φ_inf.comp ?_⟩
  rw [← tendsto_norm_atTop_iff_cobounded]
  have : Tendsto (fun t : ℝ => t * ‖Θ y‖) atTop atTop :=
    tendsto_id.atTop_mul_const (by linarith)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht]

/-! ## The universal cover of `O ∖ K` in the coordinate `log Θ` -/

/-- the points `ζ` of the right half plane with `φ (exp ζ) ∈ O` -/
def At (φ : ℂ → ℂ) (O : Set ℂ) : Set ℂ := {ζ | 0 < ζ.re ∧ φ (exp ζ) ∈ O}

section
variable {O K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ)
include X

omit X in
lemma one_lt_exp {ζ : ℂ} (h : 0 < ζ.re) : 1 < ‖exp ζ‖ :=
  by rw [norm_exp]; exact Real.one_lt_exp_iff.2 h

lemma φexp_diff : DifferentiableOn ℂ (fun ζ => φ (exp ζ)) {ζ | 0 < ζ.re} :=
  X.φ_diff.comp differentiable_exp.differentiableOn fun _ h => one_lt_exp h

lemma At_open (hO : IsOpen O) : IsOpen (At φ O) :=
  (φexp_diff X).continuousOn.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_re) hO

/-- paths off `K` are lifted by `φ ∘ exp` -/
lemma lift_path {D : Set ℝ} (hD : Convex ℝ D) {r : ℝ → ℂ} (hr : ContinuousOn r D)
    (hK : ∀ t ∈ D, r t ∉ K) {t₀ : ℝ} (ht : t₀ ∈ D) {x : ℂ} (hx : 0 < x.re)
    (h : r t₀ = φ (exp x)) :
    ∃ G : ℝ → ℂ,
      ContinuousOn G D ∧
        (∀ t ∈ D, exp (G t) = Θ (r t) ∧ 0 < (G t).re ∧ φ (exp (G t)) = r t) ∧ G t₀ = x :=
  by
  obtain ⟨G, g1, -, g2, g3⟩ :=
    cov_lift exp_cov hD (g := fun t => Θ (r t)) (X.Θ_contOn.comp hr hK)
      (fun t ht => by
        have := X.Θ_norm _ (hK t ht)
        exact fun h0 => by
          have h0 : Θ (r t) = 0 := h0; rw [h0, norm_zero] at this
          linarith)
      ht (mem_univ x) (by simp only [h]; exact (X.Θ_φ _ (one_lt_exp hx)).symm)
  refine ⟨G, g1, fun t ht => ⟨g2 t ht, ?_, by rw [g2 t ht, X.φ_Θ _ (hK t ht)]⟩, g3⟩
  have := X.Θ_norm _ (hK t ht)
  rw [← g2 t ht, norm_exp] at this
  exact Real.one_lt_exp_iff.1 this

lemma At_conn (hO : IsOpen O) (hc : IsPreconnected O) (hK : IsClosed K) (hKO : K ⊆ O)
    {ρ : ℝ} (hρ : 0 < ρ) (hv : vstrip ρ ⊆ At φ O) : IsPreconnected (At φ O) :=
  by
  have hρ' : ((ρ / 2 : ℝ) : ℂ) ∈ vstrip ρ := by constructor <;> simp <;> linarith
  refine isPreconnected_of_forall ((ρ / 2 : ℝ) : ℂ) fun ζ hζ => ?_
  have hm : ∀ ζ ∈ At φ O, φ (exp ζ) ∈ O \ K := fun ζ h =>
    ⟨h.2, X.φ_notMem _ (one_lt_exp h.1)⟩
  have hpc : IsPathConnected (O \ K) :=
    (hO.sdiff hK).isConnected_iff_isPathConnected.1
      ⟨⟨_, hm ζ hζ⟩, conn_sdiff X hK hO hc hKO⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (hm ζ hζ) _ (hm _ (hv hρ'))
  have hγ' : ∀ t ∈ Icc (0 : ℝ) 1, γ.extend t ∈ O \ K := fun t ht => by
    rw [γ.extend_apply ht]; exact hγ _
  obtain ⟨G, g1, g2, g3⟩ :=
    lift_path X (convex_Icc 0 1) γ.continuous_extend.continuousOn (fun t ht => (hγ' t ht).2)
      (left_mem_Icc.2 zero_le_one) hζ.1 (by simp)
  have h1 := (g2 1 (right_mem_Icc.2 zero_le_one)).1
  have h2 : G 1 ∈ vstrip ρ :=
    by
    rw [γ.extend_one, X.Θ_φ _ (one_lt_exp (hv hρ').1)] at h1
    have := congrArg norm h1
    rw [norm_exp, norm_exp, Real.exp_eq_exp] at this
    change (G 1).re ∈ Ioo 0 ρ
    rw [this]; exact hρ'
  refine
    ⟨G '' Icc 0 1 ∪ vstrip ρ, union_subset ?_ hv, .inr hρ',
      .inl ⟨0, left_mem_Icc.2 zero_le_one, g3⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(g2 t ht).2.1, by rw [(g2 t ht).2.2]; exact (hγ' t ht).1⟩
  · exact
      (isPreconnected_Icc.image _ g1).union _ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ h2
        ((convex_Ioo 0 ρ).linear_preimage Complex.reLm).isPreconnected

lemma At_hull (hO : IsOpen O) (hc : IsConnected O) (hb : Bornology.IsBounded O)
    (hH : Hull O) (hK : IsCompact K) (hKO : K ⊆ O) : Hull (At φ O) :=
  by
  intro Q hQ hQc x hx hbd
  by_contra hxA
  by_cases h0 : 0 < x.re
  · have hy : φ (exp x) ∉ O := fun h => hxA ⟨h0, h⟩
    have hQ' : IsCompact ((fun ζ => φ (exp ζ)) '' Q) :=
      hQc.image_of_continuousOn ((φexp_diff X).continuousOn.mono fun ζ h => (hQ h).1)
    obtain ⟨M, m1, m2, m3, m4, m5, m6⟩ :=
      exists_full hO hc hb hH (hK.union hQ')
        (union_subset hKO (by rintro _ ⟨ζ, h, rfl⟩; exact (hQ h).2))
    obtain ⟨r, r1, r2, r3, r4⟩ := path_out m1 m2 m3 m4 fun h => hy (m6 h)
    obtain ⟨G, g1, g2, g3⟩ :=
      lift_path X (convex_Ici 1) r1 (fun t ht h => r3 t ht (m5 (.inl h))) self_mem_Ici h0 r2
    have h1 : G '' Ici 1 ⊆ connectedComponentIn Qᶜ x :=
      by
      refine
        (isPreconnected_Ici.image _ g1).subset_connectedComponentIn ⟨1, self_mem_Ici, g3⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ h
      exact r3 t ht (m5 (.inr ⟨_, h, (g2 t ht).2.2⟩))
    obtain ⟨R, hR⟩ := (hbd.subset h1).exists_norm_le
    have h2 : Tendsto (fun t => ‖Θ (r t)‖) atTop atTop :=
      tendsto_norm_cobounded_atTop.comp (X.Θ_inf.comp r4)
    obtain ⟨t, ht, ht'⟩ :=
      ((h2.eventually_gt_atTop (Real.exp R)).and (eventually_ge_atTop 1)).exists
    rw [← (g2 t ht').1, norm_exp, Real.exp_lt_exp] at ht
    exact absurd (hR _ ⟨t, ht', rfl⟩) (not_le.2 (ht.trans_le (re_le_norm _)))
  · have h1 : {ζ : ℂ | ζ.re ≤ 0} ⊆ connectedComponentIn Qᶜ x :=
      ((convex_Iic 0).linear_preimage
            Complex.reLm).isPreconnected.subset_connectedComponentIn
        (not_lt.1 h0) fun ζ h h' => absurd (hQ h').1 (not_lt.2 h)
    obtain ⟨R, hR⟩ := (hbd.subset h1).exists_norm_le
    have h2 :=
      hR ((-(|R| + 1) : ℝ) : ℂ)
        (by simp only [mem_ofPred_eq, ofReal_re]; linarith [abs_nonneg R])
    rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self R]
end

/-- **The annular cover at `K` of a disk without `K`** is injective modulo `ℤ`. -/
theorem ann {O K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (hO : IsOpen O) (hc : IsConnected O)
    (hb : Bornology.IsBounded O) (hH : Hull O) (hKO : K ⊆ O) (hK : IsCompact K) (hKc : IsConnected
    K)
    (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial) (A : AC K (O \ K) P h) : ∀ z ∈ S h, ∀ w ∈ S h,
        P z = P w → ∃ n : ℤ, w = z + n := by
  obtain ⟨φ, Θ, X⟩ := extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies) K hK hKc hKf hKn
  obtain ⟨ε, hε, hinj⟩ := A.inj
  obtain ⟨O', o1, o2, o3⟩ := A.onto ε hε
  obtain ⟨ρ, hρ, hfar⟩ := X.far (hO.inter o1) (subset_inter hKO o2)
  have hv' : ∀ ζ ∈ vstrip ρ, φ (exp ζ) ∈ O ∩ O' := fun ζ hζ => hfar _ (one_lt_exp_of hζ)
      (exp_lt_of hζ)
  have hv : vstrip ρ ⊆ At φ O := fun ζ hζ => ⟨hζ.1, (hv' ζ hζ).1⟩
  have hAo := At_open X hO
  have hAc := At_conn X hO hc.isPreconnected hK.isClosed hKO hρ hv
  -- the lift `L`
  set z₀ : ℂ := ((h / 2 : ℝ) : ℂ) * I
  have hz₀ : z₀ ∈ S h := by have := A.h_pos; constructor <;> simp [z₀] <;> linarith
  have hΘ0 : ∀ z ∈ S h, Θ (P z) ≠ 0 := fun z hz h0 => by
    have := X.Θ_norm _ (A.maps hz).2
    rw [h0, norm_zero] at this
    linarith
  obtain ⟨L, l1, -, l2, l3⟩ := cov_lift exp_cov (convex_S h) (g := fun z => Θ (P z))
      (X.Θ_contOn.comp A.diff.continuousOn fun z hz => (A.maps hz).2) hΘ0 hz₀ (mem_univ (log (Θ (P
      z₀))))
    (exp_log (hΘ0 _ hz₀))
  have hLP : ∀ z ∈ S h, φ (exp (L z)) = P z := fun z hz => by rw [l2 z hz, X.φ_Θ _ (A.maps hz).2]
  have hLA : MapsTo L (S h) (At φ O) := fun z hz => by
    refine ⟨?_, by rw [hLP z hz]; exact (A.maps hz).1⟩
    have := X.Θ_norm _ (A.maps hz).2
    rw [← l2 z hz, norm_exp] at this
    exact Real.one_lt_exp_iff.1 this
  -- `L` is injective
  have hLi : InjOn L (S h) := by
    obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7⟩ := Unif.riemannMapping Uz.planeUnif schoenflies (At
        φ O) hAo hAc (fun e => absurd (e ▸ mem_univ (0 : ℂ) : (0 : ℂ) ∈ At φ O).1 (by simp))
      (At_hull X hO hc hb hH hK hKO) (L z₀) (hLA hz₀)
    obtain ⟨G, g1, g2, g3, g4⟩ := A.lift (ball 0 1) (convex_ball _ _) (fun b => φ (exp (ψ b)))
        ((φexp_diff X).continuousOn.comp h1.continuousOn fun b hb => (h2 hb).1)
      (fun b hb => ⟨(h2 hb).2, X.φ_notMem _ (one_lt_exp (h2 hb).1)⟩) 0 (mem_ball_self one_pos)
          z₀ hz₀ (by rw [h7, hLP z₀ hz₀])
    have hc0 : χ (L z₀) = 0 := by rw [← h7, h5 0 (mem_ball_self one_pos)]
    have := A.uniq (convex_S h).isPreconnected (f := fun z => G (χ (L z))) (g := id)
        (g1.comp (h3.continuousOn.comp l1 hLA) fun z hz => h4 (hLA hz)) continuousOn_id
      (fun z hz => g2 (h4 (hLA hz))) (fun z hz => by rw [g3 _
            (h4 (hLA hz)), h6 _ (hLA hz), hLP z hz]; rfl) hz₀ (by rw [hc0, g4]; rfl)
    intro z hz w hw e
    have e1 := this z hz; have e2 := this w hw
    simp only [id] at e1 e2
    rw [← e1, ← e2, e]
  -- `L (z + n) = L z + 2 π i m n`
  have h2π : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hexp : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ k : ℤ, L w = L z + k * (2 * π * I) :=
      fun z hz w hw e => exp_eq_exp_iff_exists_int.1 (by rw [l2 z hz, l2 w hw, e])
  have hadd : ∀ z ∈ S h, ∀ n : ℤ, z + n ∈ S h := fun z hz n => CanonProof.add_mem hz n
  obtain ⟨m, hm⟩ := hexp z₀ hz₀ (z₀ + 1) (by exact_mod_cast hadd _ hz₀ 1) (A.period _ hz₀).symm
  have hexpu : ∀ ζ : ℂ, ∃ V, IsOpen V ∧ ζ ∈ V ∧ InjOn exp V := fun ζ => by
    have h1 := (hasStrictDerivAt_exp ζ).hasStrictFDerivAt_equiv (exp_ne_zero ζ)
    exact ⟨_, (h1.toOpenPartialHomeomorph _).open_source, h1.mem_toOpenPartialHomeomorph_source,
        (h1.toOpenPartialHomeomorph _).injOn⟩
  have hL1 : ∀ z ∈ S h, L (z + 1) = L z + m * (2 * π * I) := lift_eq (convex_S h).isPreconnected
      (l1.comp (by fun_prop) fun z hz => by exact_mod_cast hadd z hz 1)
    (l1.add continuousOn_const) (fun z _ => hexpu _) (fun z hz => by
      rw [exp_add_int_I, l2 z hz, l2 (z + 1) (by exact_mod_cast hadd z hz 1), A.period z hz]) hz₀ hm
  have hLn : ∀ (n : ℤ), ∀ z ∈ S h, L (z + n) = L z + (m * n : ℤ) * (2 * π * I) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      have := hL1 _ (hadd z hz n)
      push_cast at this ih ⊢
      rw [← add_assoc, this, ih z hz]; ring
    | pred n ih =>
      intro z hz
      have h1 := hL1 _ (hadd z hz (-n - 1))
      have h2 := ih z hz
      have h3 : z + ((-n - 1 : ℤ) : ℂ) + 1 = z + ((-n : ℤ) : ℂ) := by push_cast; ring
      rw [h3, h2] at h1
      push_cast at h1 ⊢
      linear_combination -h1
  -- the collar shows `m = ±1`
  let V : ℤ → Set ℂ := fun k => {ζ | ∃ z ∈ S h, z.im < ε ∧ ζ = L z + k * (2 * π * I)}
  have hLd : DifferentiableOn ℂ L (S h) := differentiableOn_of_lift (isOpen_S h) ((X.Θ_diff
      hK.isClosed).comp A.diff fun z hz => (A.maps hz).2) l1 l2
    fun z _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hVo : ∀ k, IsOpen (V k) := fun k => by
    have h1 : V k = (fun z => L z + k * (2 * π * I)) '' (S h ∩ {z | z.im < ε}) := by
      ext ζ; constructor
      · rintro ⟨z, hz, hz', rfl⟩; exact ⟨z, ⟨hz, hz'⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩; exact ⟨z, hz, hz', rfl⟩
    rw [h1]
    exact Short.isOpen_image ((isOpen_S h).inter (isOpen_lt continuous_im continuous_const))
        ((hLd.mono inter_subset_left).add_const _)
      fun z hz w hw e => hLi hz.1 hw.1 (add_right_cancel e)
  have hVc : vstrip ρ ⊆ ⋃ k, V k := fun ζ hζ => by
    obtain ⟨z, hz, hz', e⟩ := o3 _ (hv' ζ hζ).2 (X.φ_notMem _ (one_lt_exp hζ.1))
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (show exp ζ = exp (L z) by rw [l2 z hz, e,
        X.Θ_φ _ (one_lt_exp hζ.1)])
    exact mem_iUnion.2 ⟨k, z, hz, hz', hk⟩
  have hVd : ∀ k l, (V k ∩ V l).Nonempty → m ∣ k - l := by
    rintro k l ⟨ζ, ⟨z, hz, hz', e⟩, w, hw, hw', e'⟩
    have h1 : P z = P w := by
      rw [← hLP z hz, ← hLP w hw, ← exp_add_int_I (L z) k, ← exp_add_int_I (L w) l, ← e, ← e']
    obtain ⟨n, rfl⟩ := hinj z hz w hw hz' hw' h1
    rw [hLn n z hz, e] at e'
    have h2 : ((k : ℂ) - (m * n + l)) * (2 * π * I) = 0 := by push_cast at e'; linear_combination e'
    have h3 : (k : ℂ) = ((m * n + l : ℤ) : ℂ) := by push_cast; exact sub_eq_zero.1 ((mul_eq_zero.1
        h2).resolve_right h2π)
    exact ⟨n, by rw [Int.cast_inj.1 h3]; ring⟩
  have hm1 : m ∣ 1 := by
    by_contra hm1
    have hρ' : ((ρ / 2 : ℝ) : ℂ) ∈ vstrip ρ := by constructor <;> simp <;> linarith
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hVc hρ')
    have h1 : ((ρ / 2 : ℝ) : ℂ) + (1 : ℤ) * (2 * π * I) ∈ V (k₀ + 1) := by
      obtain ⟨z, hz, hz', e⟩ := hk₀
      exact ⟨z, hz, hz', by rw [e]; push_cast; ring⟩
    have hp : IsPreconnected (vstrip ρ) := ((convex_Ioo 0 ρ).linear_preimage
        Complex.reLm).isPreconnected
    obtain ⟨ζ, -, h2, h3⟩ := hp (⋃ k ∈ {k | m ∣ k - k₀}, V k) (⋃ k ∈ {k | ¬ m ∣ k - k₀}, V k)
        (isOpen_biUnion fun k _ => hVo k) (isOpen_biUnion fun k _ => hVo k)
      (fun ζ hζ => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hVc hζ)
        by_cases hd : m ∣ k - k₀
        exacts [.inl (mem_biUnion (s := {k | m ∣ k - k₀}) hd hk), .inr (mem_biUnion (s :=
            {k | ¬ m ∣ k - k₀}) hd hk)])
      ⟨_, hρ', mem_biUnion (s := {k | m ∣ k - k₀}) (by simp) hk₀⟩
      ⟨_, add_int_mem hρ' 1, mem_biUnion (s := {k | ¬ m ∣ k - k₀}) (by simpa using hm1) h1⟩
    obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h2
    obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h3
    refine hl ?_
    have := (dvd_sub hk (hVd k l ⟨ζ, hk', hl'⟩))
    simpa using this
  obtain ⟨m', hm'⟩ := hm1
  intro z hz w hw e
  obtain ⟨k, hk⟩ := hexp z hz w hw e
  refine ⟨m' * k, hLi hw (hadd z hz _) ?_⟩
  rw [hLn _ z hz, hk, show m * (m' * k) = k by rw [← mul_assoc, ← hm', one_mul]]

end MLC.Fl
