/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BdA
public import LeanPool.MandelbrotLocalConnectivity.BdC
public import LeanPool.MandelbrotLocalConnectivity.TnAA

/-!
# `M` is locally connected at the parameters with an irrationally indifferent cycle

Paper proof: `notes-review/Bdry-proof.md`, sections 2.1, 2.6, 3.
* `exists_sec`: near such a parameter the periodic point and the multiplier are functions of the
  parameter, and the multiplier is a coordinate;
* **`cik_irr`**: local connectivity;
* **`bdry`**: `M` is locally connected at all points of the closures of hyperbolic components
  without a parabolic cycle;
* `par_countable`, `mis_countable`: the parabolic and the Misiurewicz parameters are countable;
* **`off_countable`**: outside a countable set, only the parameters in `Mrep` (all cycles repel,
  infinite critical orbit) are left.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Bd
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.LitRen MLC.ParamFacts MLC.WakeD MLC.MilS
  MLC.StarRot MLC.SatRoot MLC.Quad MLC.Fib

variable {n : ℕ} {c₀ z₀ lam : ℂ}

lemma schottky : Near.Schottky := Near.schottky Uz.planeUnif

/-- the period does not drop near a point -/
lemma period_near {x : ℂ → ℂ} (xa : AnalyticAt ℂ x c₀)
    (h : Function.minimalPeriod (f c₀) (x c₀) = n) :
    ∀ᶠ c in 𝓝 c₀, ∀ j ∈ Finset.Ioo 0 n, (f c)^[j] (x c) ≠ x c :=
  by
  rw [Filter.eventually_all_finset]
  intro j hj
  obtain ⟨j0, jn⟩ := Finset.mem_Ioo.1 hj
  refine
    ((iter_comp_an j xa).continuousAt.ne_iff_eventually_ne xa.continuousAt).1 fun h1 => ?_
  have :=
    Function.IsPeriodicPt.minimalPeriod_le j0
      (show Function.IsPeriodicPt (f c₀) j (x c₀) from h1)
  omega

lemma period_eq {c w : ℂ} (hn : 0 < n) (h : (f c)^[n] w = w)
    (h1 : ∀ j ∈ Finset.Ioo 0 n, (f c)^[j] w ≠ w) : IsCycle c n w (deriv (f c)^[n] w) :=
  by
  refine ⟨hn, ?_, rfl⟩
  have h6 : Function.IsPeriodicPt (f c) n w := h
  by_contra hne
  exact
    h1 _
      (Finset.mem_Ioo.2
        ⟨h6.minimalPeriod_pos hn, lt_of_le_of_ne (h6.minimalPeriod_le hn) hne⟩)
      Function.iterate_minimalPeriod

/-- an injective holomorphic function takes disks to open sets -/
lemma open_image {Ψ : ℂ → ℂ} {s : ℝ} (hs0 : 0 < s) (h : DifferentiableOn ℂ Ψ (ball lam s))
    (hi : InjOn Ψ (ball lam s)) : IsOpen (Ψ '' ball lam s) :=
  by
  rcases
    (h.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball _ _).isPreconnected with
    ⟨w, hw⟩ | h7
  · exfalso
    have e1 : lam ∈ ball lam s := mem_ball_self hs0
    have e2 : lam + (s / 2 : ℝ) ∈ ball lam s := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (by positivity)];
      linarith
    have e3 := hi e1 e2 ((hw _ e1).trans (hw _ e2).symm)
    have e4 : ((s / 2 : ℝ) : ℂ) = 0 := by linear_combination -e3
    have e5 : s / 2 = 0 := by exact_mod_cast e4
    linarith
  · exact h7 _ Subset.rfl isOpen_ball

lemma mult_cont {x : ℂ → ℂ} (hx : ContinuousAt x c₀) :
    ContinuousAt (fun c => deriv (f c)^[n] (x c)) c₀ := by
  exact
    ContinuousAt.comp (g := fun p : ℂ × ℂ => deriv (f p.1)^[n] p.2) (f := fun c => (c, x c))
      (deriv_cont n).continuousAt (continuousAt_id.prodMk hx)

/-- the sheet of `prop_9_2`, with uniqueness of the multiplier near `lam` -/
lemma exists_sheet (D : IsCycle c₀ n z₀ lam) (h1 : ‖lam‖ = 1) (h2 : lam ≠ 1) :
    ∃ (ρ : ℝ) (Ψ : ℂ → ℂ),
      0 < ρ ∧
        DifferentiableOn ℂ Ψ (ball lam ρ) ∧
          InjOn Ψ (ball lam ρ) ∧
            Ψ lam = c₀ ∧
              ∀ l ∈ ball lam ρ, ∀ w m, IsCycle (Ψ l) n w m → m ∈ ball lam ρ → m = l :=
  by
  have : NeZero n := ⟨D.pos.ne'⟩
  have hδ : 0 < ‖lam - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  obtain ⟨ρ, hρ⟩ :=
    exists_rad_nine (Crit.prop26 Tn.cuspU) (Crit.cor42 Tn.cuspU schottky)
      (Crit.prop44 Tn.cuspU schottky) (Crit.prop51 Tn.cuspU) (Crit.prop52 Tn.cuspU) _ hδ
  obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle D
  have hl : B.mult ∈ ball lam ρ := by rw [hB]; exact mem_ball_self hρ.pos
  have P := prop_9_2 Qch.charts hρ n h1 le_rfl
  obtain ⟨Ψ, h3, h4⟩ := P.1 c₀ B hl
  rw [hB] at h4
  refine ⟨ρ, Ψ, hρ.pos, h3.diff, h3.inj, h4, fun l hl w m C hm => ?_⟩
  obtain ⟨W, W0, hW, -⟩ := cycle_of_isCycle C
  obtain ⟨B', hB'⟩ := h3.mult l hl
  have h7 := P.2.2.1 _ B' W (by rw [hB']; exact hl) (by rw [hW]; exact hm)
  obtain ⟨i, hi⟩ : W.b 0 ∈ range B'.b := by rw [h7]; exact ⟨0, rfl⟩
  have h8 := (isCycle_of_cycle B' i).mult
  have h9 := (isCycle_of_cycle W 0).mult
  rw [← hi, h8, hB', hW] at h9
  exact h9.symm

/-- **The coordinate.** `Ψ` is the inverse of the multiplier near `lam`. -/
lemma exists_sec (D : IsCycle c₀ n z₀ lam) (h1 : ‖lam‖ = 1) (h2 : lam ≠ 1) :
    ∃ (ρ : ℝ) (Ψ x m : ℂ → ℂ),
      0 < ρ ∧
        ContinuousOn Ψ (ball lam ρ) ∧
          Ψ lam = c₀ ∧
            (∀ l ∈ ball lam ρ, m (Ψ l) = l) ∧
              ∀ r ≤ ρ, 0 < r → Sec (Ψ '' ball lam r) n x m :=
  by
  obtain ⟨ρ, Ψ, hρ, h3, hi, h4, hu⟩ := exists_sheet D h1 h2
  have hl : lam ∈ ball lam ρ := mem_ball_self hρ
  have hc : Tendsto Ψ (𝓝 lam) (𝓝 c₀) := by
    have := (h3.continuousOn.continuousAt (isOpen_ball.mem_nhds hl)).tendsto;
    rwa [h4] at this
  have hd : HasDerivAt (f c₀)^[n] lam z₀ :=
    D.hasDerivAt (fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1) (D.mem 0)
  obtain ⟨x, xa, x0, hx, -⟩ := exists_cont D.fix hd h2
  have hp := period_near (n := n) xa (by rw [x0]; exact D.per)
  set m : ℂ → ℂ := fun c => deriv (f c)^[n] (x c) with hmd
  have hm : ContinuousAt m c₀ := mult_cont xa.continuousAt
  have hm0 : m c₀ = lam := by simp only [hmd]; rw [x0, D.mult]
  have hm' : ∀ᶠ c in 𝓝 c₀, m c ∈ ball lam ρ :=
    hm.preimage_mem_nhds (by rw [hm0]; exact ball_mem_nhds _ hρ)
  have hall : ∀ᶠ c in 𝓝 c₀, IsCycle c n (x c) (m c) ∧ m c ∈ ball lam ρ ∧ ContinuousAt x c :=
    by
    filter_upwards [hx, hp, hm', xa.eventually_analyticAt] with c a1 a2 a3 a4 using
      ⟨period_eq D.pos a1 a2, a3, a4.continuousAt⟩
  clear_value m
  obtain ⟨r, hr, hrs⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (hc.eventually hall) (ball_mem_nhds lam hρ))
  have hrρ : ball lam r ⊆ ball lam ρ := fun y hy => (hrs hy).2
  have key : ∀ l ∈ ball lam r, m (Ψ l) = l := fun l hl =>
    hu l (hrs hl).2 _ _ (hrs hl).1.1 (hrs hl).1.2.1
  refine ⟨r, Ψ, x, m, hr, h3.continuousOn.mono hrρ, h4, key, fun s hs hs0 => ?_⟩
  have h5 := (ball_subset_ball (x := lam) hs).trans hrρ
  refine ⟨open_image hs0 (h3.mono h5) (hi.mono h5), D.pos, ?_, ?_⟩
  · rintro _ ⟨l, hl, rfl⟩; exact (hrs (ball_subset_ball hs hl)).1.1
  · rintro _ ⟨l, hl, rfl⟩; exact (hrs (ball_subset_ball hs hl)).1.2.2

/-- **`M` is locally connected at a parameter with a cycle of multiplier `e(t)`, `t` irrational.**
-/
theorem cik_irr (hc₀ : c₀ ∈ M) (D : IsCycle c₀ n z₀ lam) (h1 : ‖lam‖ = 1) (h2 : ∀ k : ℕ,
    0 < k → lam ^ k ≠ 1) : Cik M c₀ := by
  intro δ hδ
  obtain ⟨ρ₀, Ψ, x, m, hρ₀, hΨ, Ψ0, hmΨ, hS⟩ := exists_sec D h1 (by simpa using h2 1 one_pos)
  have hl0 : lam ∈ ball lam ρ₀ := mem_ball_self hρ₀
  -- a smaller disk
  obtain ⟨r₁, hr₁, h3⟩ := Metric.mem_nhds_iff.1 (((hΨ.continuousAt (isOpen_ball.mem_nhds
      hl0)).preimage_mem_nhds (by rw [Ψ0]; exact ball_mem_nhds c₀ hδ)))
  set ρ := min ρ₀ r₁ with hρd
  have hρ : 0 < ρ := lt_min hρ₀ hr₁
  have hb : ball lam ρ ⊆ ball lam ρ₀ := ball_subset_ball (min_le_left _ _)
  have S := hS ρ (min_le_left _ _) hρ
  set N := Ψ '' ball lam ρ with hN
  have hNδ : N ⊆ ball c₀ δ := by rintro _ ⟨l, hl, rfl⟩; exact h3 (ball_subset_ball (min_le_right _
      _) hl)
  have hlρ : lam ∈ ball lam ρ := mem_ball_self hρ
  have hcN : c₀ ∈ N := ⟨lam, hlρ, Ψ0⟩
  -- the part of the closed unit disk
  have hin : ∀ l ∈ ball lam ρ, ‖l‖ < 1 → Ψ l ∈ M := fun l hl hl1 => by
    have C := S.cyc _ (mem_image_of_mem Ψ hl)
    rw [hmΨ l (hb hl)] at C
    exact mem_M_of_attr itf.riem C hl1
  have hin' : ∀ l ∈ ball lam ρ, ‖l‖ ≤ 1 → Ψ l ∈ M := fun l hl hl1 => by
    have h5 : l ∈ closure (ball lam ρ ∩ ball (0 : ℂ) 1) := isOpen_ball.inter_closure ⟨hl,
        by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hl1⟩
    have h6 : ContinuousWithinAt Ψ (ball lam ρ ∩ ball 0 1) l := (hΨ l (hb hl)).mono
        (inter_subset_left.trans hb)
    have h7 := h6.mem_closure_image h5
    refine (closure_minimal (t := M) ?_ MLC.isClosed_M) h7
    rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩; exact hin y hy (mem_ball_zero_iff.1 hy1)
  set A : Set ℂ := Ψ '' (ball lam ρ ∩ closedBall 0 1) with hA
  have hAc : IsPreconnected A := ((convex_ball _ _).inter (convex_closedBall _
      _)).isPreconnected.image _ (hΨ.mono (inter_subset_left.trans hb))
  have hAs : A ⊆ M ∩ N := by rintro _ ⟨l, ⟨hl, hl1⟩, rfl⟩; exact ⟨hin' l hl
      (mem_closedBall_zero_iff.1 hl1), mem_image_of_mem Ψ hl⟩
  have hcA : c₀ ∈ A := ⟨lam, ⟨hlρ, by rw [mem_closedBall_zero_iff, h1]⟩, Ψ0⟩
  set V := connectedComponentIn (M ∩ N) c₀ with hV
  have hAV : A ⊆ V := hAc.subset_connectedComponentIn hcA hAs
  have hmem : ∀ c ∈ N, ‖m c‖ ≤ 1 → c ∈ A := by
    rintro _ ⟨l, hl, rfl⟩ h
    rw [hmΨ l (hb hl)] at h
    exact ⟨l, ⟨hl, mem_closedBall_zero_iff.2 h⟩, rfl⟩
  refine ⟨V, fun c hc => ⟨(connectedComponentIn_subset _ _ hc).1, hNδ (connectedComponentIn_subset
      _ _ hc).2⟩, isPreconnected_connectedComponentIn, mem_connectedComponentIn ⟨hc₀, hcN⟩, ?_⟩
  -- a closed ball in `N`
  obtain ⟨η, hη, h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (S.opn.mem_nhds hcN)
  by_cases hout : ∃ b ∈ M, η ≤ dist b c₀
  swap
  · push Not at hout
    have h5 : M ⊆ M ∩ N := fun b hb => ⟨hb, h4 (mem_closedBall.2 (hout b hb).le)⟩
    exact mem_of_superset self_mem_nhdsWithin
        (Btt.conn_M.isPreconnected.subset_connectedComponentIn hc₀ h5)
  obtain ⟨b, hbM, hbη⟩ := hout
  obtain ⟨ε, hε, h5⟩ := Metric.mem_nhds_iff.1 (((hΨ.continuousAt (isOpen_ball.mem_nhds
      hl0)).preimage_mem_nhds (by rw [Ψ0]; exact ball_mem_nhds c₀ hη)))
  obtain ⟨δ', hδ', h6⟩ := small S h1 h2 hε
  -- parameters near `c₀`
  have hmc : ∀ᶠ c in 𝓝 c₀, ‖m c - lam‖ < δ' := by
    have h7 := hS (min ρ δ') ((min_le_left _ _).trans (min_le_left _ _)) (lt_min hρ hδ')
    filter_upwards [h7.opn.mem_nhds ⟨lam, mem_ball_self (lt_min hρ hδ'), Ψ0⟩] with c hc
    obtain ⟨l, hl, rfl⟩ := hc
    rw [hmΨ l (hb (ball_subset_ball (min_le_left _ _) hl))]
    exact mem_ball_iff_norm.1 (ball_subset_ball (min_le_right _ _) hl)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmc, nhdsWithin_le_nhds
      (closedBall_mem_nhds c₀ hη)] with c hcM hcm hcη
  by_cases hc1 : ‖m c‖ ≤ 1
  · exact hAV (hmem c (h4 hcη) hc1)
  obtain ⟨K, hKM, -, hKc, hcK, hKη, e, heK, he⟩ := Crossing.bump isCompact_M
      Btt.conn_M.isPreconnected (u := fun z => dist z c₀) (by fun_prop) hcM hbM (mem_closedBall.1
      hcη) hbη
  have hKN : K ⊆ N := fun z hz => h4 (mem_closedBall.2 (hKη z hz))
  by_cases hk : ∃ k ∈ K, ‖m k‖ ≤ 1
  · obtain ⟨k, hkK, hk1⟩ := hk
    have h8 := hAV (hmem k (hKN hkK) hk1)
    rw [hV, connectedComponentIn_eq h8]
    exact hKc.subset_connectedComponentIn hkK (subset_inter hKM hKN) hcK
  · push Not at hk
    exfalso
    have h8 := h6 K hKc hKM hKN hk ⟨c, hcK, hcm⟩ e heK
    obtain ⟨l, hl, rfl⟩ := hKN heK
    rw [hmΨ l (hb hl)] at h8
    have h9 : Ψ l ∈ ball c₀ η := h5 (mem_ball_iff_norm.2 h8)
    exact absurd he (mem_ball.1 h9).ne

/-! ## The closures of hyperbolic components -/

/-- the parameters with a parabolic cycle -/
def Par : Set ℂ := {c | ∃ n w, 0 < n ∧ (f c)^[n] w = w ∧ deriv (f c)^[n] w = 1}

theorem par_countable : Par.Countable := by
  have h : Par ⊆ ⋃ n : ℕ, {c : ℂ | ∃ w, (f c)^[n + 1] w = w ∧ deriv (f c)^[n + 1] w = 1} := by
    rintro c ⟨n, w, hn, h1, h2⟩
    exact mem_iUnion.2 ⟨n - 1, by rw [mem_ofPred_eq, Nat.sub_add_cancel hn]; exact ⟨w, h1, h2⟩⟩
  exact (countable_iUnion fun n => (par_finite n.succ_pos).countable).mono h

/-- a non-repelling cycle and no parabolic one -/
theorem bdry_rep (c : M) (h : ¬AllRep c) (hc : (c : ℂ) ∉ Par) : LCAt c :=
  by
  simp only [AllRep, not_forall, not_lt] at h
  obtain ⟨n, hn, w, hw, hd⟩ := h
  obtain ⟨p, m, C, hm⟩ := exists_cycle hn hw hd
  rcases hm.lt_or_eq with h1 | h1
  · -- an interior point
    have ho : (c : ℂ) ∈ AttP p := ⟨w, m, C, h1⟩
    refine (cik_iff c).1 fun δ hδ => ?_
    obtain ⟨r, hr, h2⟩ :=
      Metric.mem_nhds_iff.1
        (inter_mem ((attP_open Qch.charts p).mem_nhds ho) (ball_mem_nhds (c : ℂ) hδ))
    refine
      ⟨ball c r, fun b hb => ⟨?_, (h2 hb).2⟩, (convex_ball _ _).isPreconnected,
        mem_ball_self hr, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)⟩
    obtain ⟨z', m', C', h3⟩ := (h2 hb).1
    exact mem_M_of_attr itf.riem C' h3
  · refine
      (cik_iff c).1
        (cik_irr c.property C h1 fun k hk e => hc ⟨p * k, w, Nat.mul_pos C.pos hk, ?_, ?_⟩)
    · rw [Function.iterate_mul]; exact Function.iterate_fixed C.fix k
    · rw [RootP.mult_pow C.fix, C.mult, e]

/-! ## The Misiurewicz parameters -/

section
open Polynomial

/-- `f_c^k(0)` as a polynomial in `c` -/
def cr : ℕ → ℂ[X]
  | 0 => 0
  | k + 1 => cr k ^ 2 + X

lemma cr_eval (c : ℂ) (k : ℕ) : (cr k).eval c = (f c)^[k] 0 := by
  induction k with
  | zero => simp [cr]
  | succ k ih => rw [Function.iterate_succ_apply', cr, eval_add, eval_pow, ih, eval_X]; rfl

lemma cr_deg (k : ℕ) : (cr (k + 1)).natDegree = 2 ^ k := by
  induction k with
  | zero => simp [cr]
  | succ k ih =>
    have h : (cr (k + 1) ^ 2).natDegree = 2 ^ (k + 1) := by rw [natDegree_pow, ih]; ring
    rw [cr, natDegree_add_eq_left_of_natDegree_lt, h]
    rw [h, natDegree_X]; exact Nat.one_lt_two_pow (Nat.succ_ne_zero k)

lemma cr_ne {l k : ℕ} (hk : 0 < k) : cr (l + k) ≠ cr l := fun h => by
  have h1 := congrArg natDegree h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases l with - | l
  · rw [zero_add, cr_deg] at h1; simp [cr] at h1
  · rw [show l + 1 + (j + 1) = (l + 1 + j) + 1 by ring, cr_deg, cr_deg] at h1
    have := Nat.pow_right_injective le_rfl h1; omega

/-- the parameters with a finite critical orbit are countable -/
theorem mis_countable : {c : ℂ | Mis c}.Countable :=
  by
  have h :
    {c : ℂ | Mis c} ⊆ ⋃ p : ℕ × ℕ, {c : ℂ | (cr (p.1 + (p.2 + 1)) - cr p.1).IsRoot c} :=
    by
    rintro c ⟨⟨l, k, hk, e⟩, -⟩
    refine mem_iUnion.2 ⟨(l, k - 1), ?_⟩
    change IsRoot _ _
    rw [IsRoot, eval_sub, cr_eval, cr_eval, show l + (k - 1 + 1) = l + k by omega]
    exact sub_eq_zero.2 e
  exact
    (countable_iUnion fun p =>
          (finite_setOfPred_isRoot (sub_ne_zero.2 (cr_ne p.2.succ_pos))).countable).mono
      h

end

/--
**Only `Mrep` is left.** Outside a countable set `M` is locally connected at every parameter that
is not in `Mrep`, that is, that has a non-repelling cycle or a finite critical orbit.
-/
theorem off_countable : ∃ E : Set M, E.Countable ∧ ∀ c ∉ E, (c : ℂ) ∉ Mrep → LCAt c :=
  by
  refine
    ⟨Subtype.val ⁻¹' (Par ∪ {c | Mis c}),
      (par_countable.union mis_countable).preimage Subtype.val_injective, fun c hc h => ?_⟩
  by_cases hr : AllRep c
  · exact absurd (Or.inr (mis_of_not c.property h hr)) hc
  · exact bdry_rep c hr fun h' => hc (Or.inl h')

end MLC.Bd
