/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit
public import LeanPool.MandelbrotLocalConnectivity.LoopLength
public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.Delay

/-!
# [Jas26b, Sections 12.1-12.2]: following the fundamental arcs (Lemma 12.4)

| paper | here |
|---|---|
| Simple continuation and uniqueness of roots | `root_cont`, `root_uniq`, `root_hol` |
| Definition 12.3 (capture at turn `j`) | `Captures` |
| "capture at turn `j` gives capture at later turns" (for a smaller domain) | `Captures.shrink` |
| "the ends of the lifts … agree throughout" (the equation for `g` along a step) | `persist` |
| (2.8) on a half disk via Schottky's theorem | `half_disk_small` |
| Round inverse branch and contraction via (7.1) and Koebe | `round_branch`, `round_contract` |
| Large `k`, marks outside by (7.4) | `step_large`, `step_marks`, `trans_large` |
| interior step, small `k` | `step_small`, `trans_small` |
| the start at the center, large and small `k` | `center_large`, `center_small` |
| the steps of Section 12.2 along the radius, and their number | `radial_chain` |
| Lemma 12.4, large `k` / small `k` | `capture_large` / `capture_small` |
| the number of turns | `large_bound`, `small_bound` with `MLC.LoopLength.turn_count` |
| **Lemma 12.4** | `lemma_12_4` |

The geometric data at one parameter are fields of structures: `Obj` (the objects) and `Basic`
(their dynamics, NEW from
Lemmas 4.1 and 5.3, and the Böttcher rays, ACCEPTED), `DiskAt` (Lemma 7.3(a) at one parameter,
NEW), `RoundAt` (built here,
`exists_round`), `Eq74` ((7.4), NEW, the image form of `MLC.Moving.Sat.lemma_7_3` (b)).
Holomorphic motions enter through
`Slodkowski` (ACCEPTED) and `Near.Schottky` (ACCEPTED).

Not formalized here: the proof of Lemma 12.2 (it enters `lemma_12_4` as a hypothesis; the final
deduction is
`MLC.LoopLength.lemma_12_2`), the bound `s_M ≥ εₛ^{C_m} s_n` for the marks at `μ_*` (a hypothesis
of `lemma_12_4`), and
Sections 12.3-12.4 (the marked boundary, the motion `h`, containment, and the length transport).
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate ENNReal

namespace MLC.Transport
open MLC.FinOrb

/-! ## 1. Continuous roots of `f_c^n (y) = x` -/

section Lifting
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma f_eq (c z : ℂ) : f c z = z ^ 2 + c := rfl

/-- a square root through a given point -/
lemma exists_sqrt {S : Set V} (hS : IsOpen S) (hc : Convex ℝ S) {g : V → ℂ}
    (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) {a : V} (ha : a ∈ S) {b : ℂ}
    (hb : b ^ 2 = g a) : ∃ y : V → ℂ, ContinuousOn y S ∧ y a = b ∧ ∀ x ∈ S, y x ^ 2 = g x :=
  by
  have : ContractibleSpace S := hc.contractibleSpace ⟨a, ha⟩
  have hs : IsSimplyConnected S := by unfold IsSimplyConnected; infer_instance
  obtain ⟨L, h1, h2⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hs hS hg
      (by rintro ⟨x, hx, h⟩; exact h0 x hx h)
  refine ⟨fun x => b * exp ((L x - L a) / 2), ?_, by simp, fun x hx => ?_⟩
  · exact continuousOn_const.mul ((h1.sub continuousOn_const).div_const 2).cexp
  · have e1 : exp (L x) = g x := h2 hx
    have e2 : exp (L a) = g a := h2 ha
    rw [mul_pow, ← exp_natCast_mul, hb,
      show ((2 : ℕ) : ℂ) * ((L x - L a) / 2) = L x - L a by push_cast; ring, exp_sub, e1,
      e2, mul_div_cancel₀ _ (h0 a ha)]

/-- continuous roots of `f_c^n (y) = x`, as long as `x` is not a critical value of `f_c^n`
-/
lemma root_cont {S : Set V} (hS : IsOpen S) (hc : Convex ℝ S) {c : V → ℂ}
    (hcc : ContinuousOn c S) (n : ℕ) :
    ∀ {Γ : V → ℂ},
      ContinuousOn Γ S →
        (∀ x ∈ S, ∀ l, 1 ≤ l → l ≤ n → Γ x ≠ (f (c x))^[l] 0) →
          ∀ {a : V},
            a ∈ S →
              ∀ {b : ℂ},
                (f (c a))^[n] b = Γ a →
                  ∃ G : V → ℂ,
                    ContinuousOn G S ∧ G a = b ∧ ∀ x ∈ S, (f (c x))^[n] (G x) = Γ x :=
  by
  induction n with
  | zero => intro Γ hΓ _ a _ b hb; exact ⟨Γ, hΓ, hb.symm, fun _ _ => rfl⟩
  | succ n ih =>
    intro Γ hΓ hav a ha b hb
    obtain ⟨Y, hY, hYa, hYe⟩ :=
      ih hΓ (fun x hx l h1 h2 => hav x hx l h1 (by omega)) ha (b := f (c a) b)
        (by rw [← Function.iterate_succ_apply]; exact hb)
    have h0 : ∀ x ∈ S, (Y - c) x ≠ 0 := fun x hx h =>
      by
      refine hav x hx (n + 1) (by omega) le_rfl ?_
      rw [Function.iterate_succ_apply, f_eq, ← hYe x hx]
      congr 1
      rw [sub_eq_zero.1 h]; ring
    obtain ⟨G, hG, hGa, hGe⟩ :=
      exists_sqrt hS hc (hY.sub hcc) h0 ha (b := b)
        (by simp only [Pi.sub_apply, hYa, f_eq]; ring)
    refine ⟨G, hG, hGa, fun x hx => ?_⟩
    rw [Function.iterate_succ_apply, f_eq, hGe x hx, Pi.sub_apply, sub_add_cancel, hYe x hx]

/-- uniqueness of the continuous roots -/
lemma root_uniq {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {c : X → ℂ} (hcc : ContinuousOn c S) (n : ℕ) :
    ∀ {G₁ G₂ : X → ℂ},
      ContinuousOn G₁ S →
        ContinuousOn G₂ S →
          (∀ x ∈ S, (f (c x))^[n] (G₁ x) = (f (c x))^[n] (G₂ x)) →
            (∀ x ∈ S, ∀ l, 1 ≤ l → l ≤ n → (f (c x))^[n] (G₁ x) ≠ (f (c x))^[l] 0) →
              ∀ {a : X}, a ∈ S → G₁ a = G₂ a → EqOn G₁ G₂ S :=
  by
  induction n with
  | zero => intro G₁ G₂ _ _ h _ a _ _ x hx; exact h x hx
  | succ n ih =>
    intro G₁ G₂ h1 h2 he hav a ha h0
    have k1 : ∀ {G : X → ℂ}, ContinuousOn G S → ContinuousOn (fun x => f (c x) (G x)) S :=
      fun hG => (hG.pow 2).add hcc
    have h3 :=
      ih (k1 h1) (k1 h2)
        (fun x hx => by simpa only [Function.iterate_succ_apply] using he x hx)
        (fun x hx l hl hln => by
          simpa only [Function.iterate_succ_apply] using hav x hx l hl (by omega))
        ha (by simp only [h0])
    have h4 : EqOn (G₁ ^ 2) (G₂ ^ 2) S := fun x hx =>
      by
      have := h3 hx
      simp only [f_eq, add_left_inj] at this; simpa using this
    have h5 : ∀ {x}, x ∈ S → G₂ x ≠ 0 := fun {x} hx h =>
      by
      refine hav x hx (n + 1) (by omega) le_rfl ?_
      rw [he x hx, h]
    exact hS.eq_of_sq_eq h1 h2 h4 h5 ha h0

/-- A continuous solution of `q ∘ F = g` is holomorphic where `q' ≠ 0`. -/
lemma hol_of_comp {S : Set ℂ} (hS : IsOpen S) {F q g : ℂ → ℂ} (hF : ContinuousOn F S)
    (hg : DifferentiableOn ℂ g S) (hq : ∀ x ∈ S, ∃ d ≠ 0, HasDerivAt q d (F x))
    (h : ∀ x ∈ S, q (F x) = g x) : DifferentiableOn ℂ F S := fun x hx =>
  by
  obtain ⟨d, hd, hq⟩ := hq x hx
  refine
    (HasDerivAt.of_comp_left (hF.continuousAt (hS.mem_nhds hx)) hq
        (hg.differentiableAt (hS.mem_nhds hx)).hasDerivAt hd
        ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hS.mem_nhds hx] with y hy using h y hy

/-- continuous roots are holomorphic in the parameter -/
lemma root_hol {S : Set ℂ} (hS : IsOpen S) {c : ℂ → ℂ} (hcd : DifferentiableOn ℂ c S)
    (n : ℕ) :
    ∀ {G Γ : ℂ → ℂ},
      ContinuousOn G S →
        DifferentiableOn ℂ Γ S →
          (∀ x ∈ S, (f (c x))^[n] (G x) = Γ x) →
            (∀ x ∈ S, ∀ l, 1 ≤ l → l ≤ n → Γ x ≠ (f (c x))^[l] 0) →
              DifferentiableOn ℂ G S :=
  by
  induction n with
  | zero => intro G Γ _ hΓ h _; exact hΓ.congr h
  | succ n ih =>
    intro G Γ hG hΓ h hav
    have h1 :=
      ih (G := fun x => f (c x) (G x)) ((hG.pow 2).add hcd.continuousOn) hΓ
        (fun x hx => by simpa only [Function.iterate_succ_apply] using h x hx)
        (fun x hx l hl hln => hav x hx l hl (by omega))
    refine
      hol_of_comp hS (q := fun z => z ^ 2) hG (h1.sub hcd)
        (fun x hx => ⟨2 * G x, ?_, by simpa using hasDerivAt_pow 2 (G x)⟩) fun x hx => by
        simp [f_eq]
    refine mul_ne_zero two_ne_zero fun h0 => hav x hx (n + 1) (by omega) le_rfl ?_
    rw [← h x hx, h0]

/-- the holomorphic continuation of a root over a convex open set of parameters -/
lemma root_section {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {c : ℂ → ℂ}
    (hcd : DifferentiableOn ℂ c S) (n : ℕ) {Γ : ℂ → ℂ} (hΓ : DifferentiableOn ℂ Γ S)
    (hav : ∀ x ∈ S, ∀ l, 1 ≤ l → l ≤ n → Γ x ≠ (f (c x))^[l] 0) {a : ℂ} (ha : a ∈ S) {b : ℂ}
    (hb : (f (c a))^[n] b = Γ a) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G S ∧ G a = b ∧ ∀ x ∈ S, (f (c x))^[n] (G x) = Γ x :=
  by
  obtain ⟨G, h1, h2, h3⟩ := root_cont hS hc hcd.continuousOn n hΓ.continuousOn hav ha hb
  exact ⟨G, root_hol hS hcd n h1 hΓ h3 hav, h2, h3⟩

lemma hol_iter {S : Set ℂ} {c z : ℂ → ℂ} (hc : DifferentiableOn ℂ c S)
    (hz : DifferentiableOn ℂ z S) (j : ℕ) :
    DifferentiableOn ℂ (fun x => (f (c x))^[j] (z x)) S := by
  induction j with
  | zero => exact hz
  | succ j ih => simp only [Function.iterate_succ_apply']; exact (ih.pow 2).add hc

/-- `f_c^n` is locally injective at a point whose image is not a critical value of `f_c^n`
-/
lemma iter_ne {c y : ℂ} {n : ℕ} (h : ∀ l, 1 ≤ l → l ≤ n → (f c)^[n] y ≠ (f c)^[l] 0) :
    ∃ d ≠ 0, HasDerivAt (f c)^[n] d y :=
  by
  refine ⟨_, ?_, iter_deriv c y n⟩
  rw [Finset.prod_ne_zero_iff]
  intro i hi h0
  rw [Finset.mem_range] at hi
  have h1 : (f c)^[i] y = 0 := by simpa using h0
  refine h (n - i) (by omega) (by omega) ?_
  rw [← h1, ← Function.iterate_add_apply]; congr 1; omega

end Lifting

/-! ## 2. Capture of the sides, Definition 12.3 -/

section Capture

/-- **[Jas26b, Definition 12.3]**: the domain `U` about the vertex `α` *captures the sides at turn
`j`*, with the branch `g` of
`F⁻¹`: `g` fixes `α`, maps `U` into itself and its iterates contract to `α`; `U` contains the arcs
`y σ d`, `jn ≤ d ≤ (j+2)n`, of
both rays `σ`, and `g (y σ d) = y σ (d + n)` for `jn ≤ d ≤ (j+1)n`. -/
structure Captures (F : ℂ → ℂ) (n : ℕ) (α : ℂ) (y : Bool → ℝ → ℂ) (U : Set ℂ) (j : ℕ) (g : ℂ → ℂ)
    : Prop where
  mem : α ∈ U
  cont : ContinuousOn g U
  maps : MapsTo g U U
  inv : ∀ z ∈ U, F (g z) = z
  fix : g α = α
  contr : ∀ z ∈ U, Tendsto (fun m => g^[m] z) atTop (𝓝 α)
  arcs : ∀ σ, ∀ d ∈ Icc ((j * n : ℕ) : ℝ) ((j + 2) * n : ℕ), y σ d ∈ U
  eqn : ∀ σ, ∀ d ∈ Icc ((j * n : ℕ) : ℝ) ((j + 1) * n : ℕ), g (y σ d) = y σ (d + n)

/--
The rays at one parameter `c`, up to depth `D`: continuous arcs `y σ`, with `F (y σ (d + n)) = y σ
d`, and no point of
them is a critical value of `F = f_c^n` (they are not marks). -/
structure RaysAt (c : ℂ) (n : ℕ) (y : Bool → ℝ → ℂ) (D : ℝ) : Prop where
  cont : ∀ σ, ContinuousOn (y σ) (Icc 0 D)
  back : ∀ σ, ∀ d, 0 ≤ d → d + n ≤ D → (f c)^[n] (y σ (d + n)) = y σ d
  nocrit : ∀ σ, ∀ d ∈ Icc 0 D, ∀ l, 1 ≤ l → l ≤ n → y σ d ≠ (f c)^[l] 0

variable {c : ℂ} {n : ℕ} {y : Bool → ℝ → ℂ} {D : ℝ} {α : ℂ} {U V : Set ℂ} {g : ℂ → ℂ}

lemma Captures.succ (R : RaysAt c n y D) {j : ℕ} (h : Captures (f c)^[n] n α y U j g)
    (hD : (((j + 3) * n : ℕ) : ℝ) ≤ D) :
    Captures (f c)^[n] n α y U (j + 1) g := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at hD
  -- the equation on the next fundamental arc, by uniqueness of lifts
  have key : ∀ σ, ∀ d ∈ Icc (((j + 1) * n : ℕ) : ℝ) ((j + 2) * n : ℕ), g (y σ d) = y σ (d + n) := by
    intro σ
    push_cast
    have hsub : ∀ d ∈ Icc (((j : ℝ) + 1) * n) ((j + 2) * n), d ∈ Icc ((j * n : ℕ) : ℝ) ((j + 2)
        * n : ℕ) := fun d hd => by
      push_cast; constructor <;> nlinarith [hd.1, hd.2]
    have hc1 : ContinuousOn (fun d => g (y σ d)) (Icc (((j : ℝ) + 1) * n) ((j + 2) * n)) :=
      h.cont.comp ((R.cont σ).mono fun d hd => ⟨by nlinarith [hd.1], by nlinarith [hd.2]⟩)
          fun d hd => h.arcs σ d (hsub d hd)
    have hc2 : ContinuousOn (fun d => y σ (d + n)) (Icc (((j : ℝ) + 1) * n) ((j + 2) * n)) :=
      (R.cont σ).comp (continuousOn_id.add continuousOn_const) fun d hd => ⟨by nlinarith [hd.1],
          by nlinarith [hd.2]⟩
    refine root_uniq (c := fun _ => c) (isPreconnected_Icc) continuousOn_const n hc1 hc2 (fun d hd
        => ?_) (fun d hd l hl hln => ?_)
      (a := ((j : ℝ) + 1) * n) ⟨le_rfl, by nlinarith⟩ ?_
    · rw [h.inv _ (h.arcs σ d (hsub d hd)), R.back σ d (by nlinarith [hd.1]) (by nlinarith [hd.2])]
    · rw [h.inv _ (h.arcs σ d (hsub d hd))]
      exact R.nocrit σ d ⟨by nlinarith [hd.1], by nlinarith [hd.2]⟩ l hl hln
    · exact h.eqn σ _ (by push_cast; constructor <;> nlinarith)
  refine ⟨h.mem, h.cont, h.maps, h.inv, h.fix, h.contr, fun σ d hd => ?_, key⟩
  push_cast at hd
  by_cases hd2 : d ≤ ((j : ℝ) + 2) * n
  · exact h.arcs σ d (by push_cast; constructor <;> nlinarith [hd.1])
  · have h1 := key σ (d - n) (by push_cast; constructor <;> nlinarith [hd.2])
    rw [sub_add_cancel] at h1
    rw [← h1]
    exact h.maps (h.arcs σ _ (by push_cast; constructor <;> nlinarith [hd.2]))

lemma Captures.add (R : RaysAt c n y D) {j : ℕ} (h : Captures (f c)^[n] n α y U j g) :
    ∀ m : ℕ, (((j + m + 2) * n : ℕ) : ℝ) ≤ D → Captures (f c)^[n] n α y U (j + m) g := by
  intro m
  induction m with
  | zero => intro _; exact h
  | succ m ih =>
    intro hD
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at hD
    exact (ih (by push_cast; nlinarith)).succ R (by push_cast; nlinarith)

/-- capture at turn `j` determines the lower parts of the rays: `y (d + i n) = g^i (y d)` -/
lemma Captures.shift (R : RaysAt c n y D) {j : ℕ} (h : Captures (f c)^[n] n α y U j g)
    {N : ℕ} (hD : (((N + 2) * n : ℕ) : ℝ) ≤ D) (σ : Bool) :
    ∀ i : ℕ,
      j + i ≤ N →
        ∀ d ∈ Icc ((j * n : ℕ) : ℝ) ((j + 2) * n : ℕ), y σ (d + i * n) = g^[i] (y σ d) :=
  by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  intro i
  induction i with
  | zero => intro _ d _; simp
  | succ i ih =>
    intro hi d hd
    push_cast at hd hD
    rw [Function.iterate_succ_apply', ← ih (by omega) d (by push_cast; exact hd)]
    have hjN : ((j : ℝ) + i + 1) ≤ N := by exact_mod_cast hi
    by_cases h2 : d ≤ ((j : ℝ) + 1) * n
    · have hc := h.add R i (by push_cast; nlinarith)
      rw [hc.eqn σ (d + i * n) (by push_cast; constructor <;> nlinarith [hd.1])]
      push_cast; ring_nf
    · have hc := h.add R (i + 1) (by push_cast; nlinarith)
      rw [hc.eqn σ (d + i * n) (by push_cast; constructor <;> nlinarith [hd.2])]
      push_cast; ring_nf

/--
**Shrinking the capturing domain**: if `g^m` takes `U` into an invariant `V ∋ α`, capture by `U`
at turn `j` gives capture by
`V` at turn `j + m`. -/
lemma Captures.shrink (R : RaysAt c n y D) {j : ℕ} (h : Captures (f c)^[n] n α y U j g)
    {N : ℕ} (hD : (((N + 2) * n : ℕ) : ℝ) ≤ D) {m : ℕ} (hm : j + m ≤ N) (hVU : V ⊆ U)
    (hαV : α ∈ V) (hgV : MapsTo g V V) (hUV : ∀ z ∈ U, g^[m] z ∈ V) :
    Captures (f c)^[n] n α y V (j + m) g :=
  by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc :=
    h.add R m
      (by
        have : ((j + m + 2) * n : ℕ) ≤ (N + 2) * n := Nat.mul_le_mul_right _ (by omega)
        exact le_trans (by exact_mod_cast this) hD)
  refine
    ⟨hαV, hc.cont.mono hVU, hgV, fun z hz => hc.inv z (hVU hz), hc.fix, fun z hz =>
      hc.contr z (hVU hz), fun σ d hd => ?_, hc.eqn⟩
  push_cast at hd
  have e :=
    h.shift R hD σ m hm (d - m * n) (by push_cast; constructor <;> nlinarith [hd.1, hd.2])
  rw [sub_add_cancel] at e
  rw [e]
  exact hUV _ (h.arcs σ _ (by push_cast; constructor <;> nlinarith [hd.1, hd.2]))

end Capture

/-! ## 3. Capture persists over a parameter disk -/

section Persist

/-- **The equation for `g` persists** over a convex open set `S` of parameters [Jas26b, p. 60]. At
each parameter `s` the
branch `g s` of `F_s⁻¹` fixes `α s` on `U s`, which contains no critical value of `F_s`; `Γ s` is
a path in `U s` from `α s` to
`y d s`, continuous in both variables. If `g (y d) = y (d + n)` at `s₀`, then at every parameter. -/
theorem persist {S : Set ℂ} (hS : IsOpen S) (hSc : Convex ℝ S) {s₀ : ℂ} (hs₀ : s₀ ∈ S)
    {c α : ℂ → ℂ} (hc : ContinuousOn c S)
    (hα : ContinuousOn α S) {n : ℕ} (hαF : ∀ s ∈ S, (f (c s))^[n] (α s) = α s) {U : ℂ → Set ℂ}
        {g : ℂ → ℂ → ℂ}
    (hg : ∀ s ∈ S, ContinuousOn (g s) (U s)) (hgi : ∀ s ∈ S, ∀ z ∈ U s, (f (c s))^[n] (g s z) = z)
    (hgα : ∀ s ∈ S, g s (α s) = α s) (hav : ∀ s ∈ S, ∀ z ∈ U s, ∀ l, 1 ≤ l → l ≤ n → z ≠ (f (c
        s))^[l] 0)
    {y₁ y₂ : ℂ → ℂ} (hy₂ : ContinuousOn y₂ S) (hback : ∀ s ∈ S, (f (c s))^[n] (y₂ s) = y₁ s)
    {Γ : ℂ × ℝ → ℂ} (hΓ : ContinuousOn Γ (S ×ˢ univ)) (hΓU : ∀ s ∈ S, ∀ t, Γ (s, t) ∈ U s)
        (hΓ0 : ∀ s ∈ S, Γ (s, 0) = α s)
    (hΓ1 : ∀ s ∈ S, Γ (s, 1) = y₁ s) (h₀ : g s₀ (y₁ s₀) = y₂ s₀) : ∀ s ∈ S, g s (y₁ s) = y₂ s := by
  have hS' : IsOpen (S ×ˢ (univ : Set ℝ)) := hS.prod isOpen_univ
  have hSc' : Convex ℝ (S ×ˢ (univ : Set ℝ)) := hSc.prod convex_univ
  have hcc : ContinuousOn (fun p : ℂ × ℝ => c p.1) (S ×ˢ univ) := hc.comp continuousOn_fst fun p
      hp => hp.1
  obtain ⟨L, hL, hL0, hLe⟩ := root_cont hS' hSc' hcc n hΓ (fun p hp l hl hln => hav p.1 hp.1 _
      (hΓU p.1 hp.1 p.2) l hl hln)
    (a := (s₀, 0)) ⟨hs₀, trivial⟩ (b := α s₀) (by rw [hΓ0 s₀ hs₀]; exact hαF s₀ hs₀)
  -- the slice `t = 0`
  have hsl : ∀ s ∈ S, L (s, 0) = α s := by
    refine fun s hs => root_uniq (c := c) hSc.isPreconnected hc n (G₁ := fun s => L (s, 0)) (G₂ :=
        α)
      (hL.comp (by fun_prop) fun s hs => ⟨hs, trivial⟩) hα (fun s hs => by rw [hLe (s, 0) ⟨hs,
          trivial⟩, hΓ0 s hs, hαF s hs])
      (fun s hs l hl hln => by
        rw [hLe (s, 0) ⟨hs, trivial⟩]
        exact hav s hs _ (hΓU s hs 0) l hl hln) hs₀ hL0 hs
  -- the paths
  have hpath : ∀ s ∈ S, L (s, 1) = g s (y₁ s) := fun s hs => by
    have hΓs : ContinuousOn (fun t : ℝ => Γ (s, t)) univ := hΓ.comp (by fun_prop) fun t _ => ⟨hs,
        trivial⟩
    have := root_uniq (c := fun _ : ℝ => c s) isPreconnected_univ continuousOn_const n (G₁ :=
        fun t => L (s, t))
      (G₂ := fun t => g s (Γ (s, t))) (hL.comp (by fun_prop) fun t _ => ⟨hs, trivial⟩)
      ((hg s hs).comp hΓs fun t _ => hΓU s hs t)
      (fun t _ => by rw [hLe (s, t) ⟨hs, trivial⟩, hgi s hs _ (hΓU s hs t)])
      (fun t _ l hl hln => by rw [hLe (s, t) ⟨hs, trivial⟩]; exact hav s hs _ (hΓU s hs t) l hl hln)
        (a := 0) trivial
      (by simp only [hsl s hs, hΓ0 s hs, hgα s hs]) (mem_univ (1 : ℝ))
    simpa [hΓ1 s hs] using this
  -- the ends
  have hend : ContinuousOn (fun s => L (s, 1)) S := hL.comp (by fun_prop) fun s hs => ⟨hs, trivial⟩
  intro s hs
  rw [← hpath s hs]
  refine root_uniq (c := c) hSc.isPreconnected hc n hend hy₂ (fun s hs => ?_) (fun s hs l hl hln
      => ?_) hs₀
    (by rw [hpath s₀ hs₀, h₀]) hs
  · rw [hLe (s, 1) ⟨hs, trivial⟩, hΓ1 s hs, hback s hs]
  · rw [hLe (s, 1) ⟨hs, trivial⟩]; exact hav s hs _ (hΓU s hs 1) l hl hln

end Persist

/-! ## 4. Round disks (Lemma 12.4, small `k`) -/

section Round

/-- **(2.8) over a half disk**: there is an absolute exponent `E` such that a function on the unit
disk that omits `0` and `1`
and is at most `x^E` at `0` is less than `x` on the half disk, for `x ≤ 1/3`. (In the paper `E =
3` up to a constant factor,
from the sharp form of (2.8); here `(2.8)` comes from Schottky's theorem, `MLC.Delay.step`.) -/
theorem half_disk_small (hS : MLC.Near.Schottky) : ∃ E : ℝ, 3 ≤ E ∧ ∀ q : ℂ → ℂ, DifferentiableOn
    ℂ q (ball 0 1) →
    (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1) → ∀ x : ℝ, 0 < x → x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E →
    ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x := by
  obtain ⟨Λ, hΛ, hst⟩ := MLC.Delay.step hS
  refine ⟨2 * Λ ^ 2 + 3, by nlinarith, fun q hq h01 x hx0 hx hq0 => ?_⟩
  have hU : ∀ s ∈ ball (0 : ℂ) (1 / 2), MLC.Delay.U (q 0) ≤ Λ ^ 2 * MLC.Delay.U (q s) :=
      fun s hs => by
    rw [mem_ball_zero_iff] at hs
    have hs2 : ‖s / 2‖ < 1 / 4 := by rw [norm_div, RCLike.norm_ofNat]; linarith
    have hb1 : ball (s / 2) (1 / 2) ⊆ ball (0 : ℂ) 1 := fun z hz => by
      rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - s / 2) + s / 2‖ := by ring_nf
        _ ≤ ‖z - s / 2‖ + ‖s / 2‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hb2 : ball s (1 / 2) ⊆ ball (0 : ℂ) 1 := fun z hz => by
      rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
      calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
        _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
        _ < 1 := by linarith
    have e1 := hst q (s / 2) (1 / 2) (by norm_num) (hq.mono hb1) (fun z hz => h01 z (hb1 hz)) 0 (by
      rw [mem_ball_iff_norm, zero_sub, norm_neg]; linarith)
    have e2 := hst q s (1 / 2) (by norm_num) (hq.mono hb2) (fun z hz => h01 z (hb2 hz)) (s / 2) (by
      rw [mem_ball_iff_norm, show s / 2 - s = -(s / 2) by ring, norm_neg]; linarith)
    calc MLC.Delay.U (q 0) ≤ Λ * MLC.Delay.U (q (s / 2)) := e1
      _ ≤ Λ * (Λ * MLC.Delay.U (q s)) := by gcongr
      _ = Λ ^ 2 * MLC.Delay.U (q s) := by ring
  have hlx : 1 ≤ Real.log (1 / x) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hx0]
    have := Real.exp_one_lt_d9; nlinarith
  -- at `0`: `log |q 0| ≤ -E log (1/x)`
  have hq00 : 0 < ‖q 0‖ := norm_pos_iff.2 (h01 0 (mem_ball_self one_pos)).1
  have hlog0 : Real.log ‖q 0‖ ≤ -((2 * Λ ^ 2 + 3) * Real.log (1 / x)) := by
    have := Real.log_le_log hq00 hq0
    rw [Real.log_rpow hx0, one_div, Real.log_inv] at *; linarith
  -- everywhere on the half disk `|log |q s|| > log (1/x)`
  have hbig : ∀ s ∈ ball (0 : ℂ) (1 / 2), Real.log (1 / x) < |Real.log ‖q s‖| := fun s hs => by
    have h1 := hU s hs
    unfold MLC.Delay.U at h1
    rw [abs_of_nonpos (by nlinarith)] at h1
    by_contra hc; push Not at hc
    nlinarith
  -- the sign is constant, by connectedness
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hcont : ContinuousOn (fun s => Real.log ‖q s‖) (ball 0 (1 / 2)) :=
    ((hq.continuousOn.mono hsub).norm).log fun s hs => (norm_pos_iff.2 (h01 s (hsub hs)).1).ne'
  have hneg : ∀ s ∈ ball (0 : ℂ) (1 / 2), Real.log ‖q s‖ < 0 := by
    by_contra hc; push Not at hc
    obtain ⟨s, hs, hs0⟩ := hc
    have hconn : IsPreconnected (ball (0 : ℂ) (1 / 2)) := (convex_ball _ _).isPreconnected
    obtain ⟨t, ht, ht0⟩ := hconn.intermediate_value₂ (mem_ball_self (by norm_num))
        hs hcont continuousOn_const
      (show Real.log ‖q 0‖ ≤ 0 by nlinarith) hs0
    have := hbig t ht
    rw [ht0, abs_zero] at this; linarith
  intro s hs
  have h1 := hbig s hs
  rw [abs_of_neg (hneg s hs)] at h1
  have hqs : 0 < ‖q s‖ := norm_pos_iff.2 (h01 s (hsub hs)).1
  rw [one_div, Real.log_inv] at h1
  have : Real.log ‖q s‖ < Real.log x := by linarith
  exact (Real.log_lt_log_iff hqs hx0).1 this

variable {c α : ℂ} {n : ℕ} {r : ℝ}

/--
the branch of `F⁻¹` that fixes `α` on a round disk without critical values of `F = f_c^n` -/
lemma round_branch (hr : 0 < r) (hα : (f c)^[n] α = α)
    (hav : ∀ z ∈ ball α r, ∀ l, 1 ≤ l → l ≤ n → z ≠ (f c)^[l] 0) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball α r) ∧ g α = α ∧ ∀ z ∈ ball α r, (f c)^[n] (g z) = z :=
  by
  obtain ⟨G, h1, h2, h3⟩ :=
    root_section (c := fun _ => c) isOpen_ball (convex_ball α r) (differentiableOn_const c)
      n (Γ := id) differentiableOn_id (fun z hz l hl hln => hav z hz l hl hln)
      (mem_ball_self hr) (b := α) hα
  exact ⟨G, h1, h2, h3⟩

/-- **Koebe's growth theorem for the branch**, in the form used by `round_disk_contraction`
-/
lemma round_koebe (hr : 0 < r) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball α r))
    (hgα : g α = α) (hgi : ∀ z ∈ ball α r, (f c)^[n] (g z) = z) :
    deriv g α = (deriv (f c)^[n] α)⁻¹ ∧
      ∀ z, ‖z - α‖ < r → ‖g z - α‖ ≤ ‖deriv g α‖ * ‖z - α‖ / (1 - ‖z - α‖ / r) ^ 2 :=
  by
  have hαm : α ∈ ball α r := mem_ball_self hr
  have hgd : HasDerivAt g (deriv g α) α :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hαm)).hasDerivAt
  have hF : HasDerivAt (f c)^[n] (deriv (f c)^[n] α) (g α) := by
    rw [hgα]; exact (iter_deriv c α n).differentiableAt.hasDerivAt
  have hcomp := hF.comp α hgd
  have hid : HasDerivAt ((f c)^[n] ∘ g) 1 α :=
    by
    refine (hasDerivAt_id α).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hαm] with z hz using hgi z hz
  have h1 : deriv (f c)^[n] α * deriv g α = 1 := hcomp.unique hid
  have hne : deriv (f c)^[n] α ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine
    ⟨eq_inv_of_mul_eq_one_right h1, fun z hz => ?_⟩
      -- rescale to the unit disk
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ w ∈ ball (0 : ℂ) 1, α + r * w ∈ ball α r := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (by simpa using hw)
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → ℂ, φ = fun w => g (α + r * w) := ⟨_, rfl⟩
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := hφdef ▸ hg.comp (by fun_prop) hm
  have hφi : InjOn φ (ball 0 1) := fun u hu v hv h =>
    by
    have := congrArg (f c)^[n] h
    simp only [hφdef] at this
    rw [hgi _ (hm u hu), hgi _ (hm v hv)] at this
    exact mul_left_cancel₀ hr' (add_left_cancel this)
  have hφ0 : deriv φ 0 = r * deriv g α :=
    by
    have h3 : HasDerivAt (fun w : ℂ => α + r * w) (r * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add α
    have h2 := HasDerivAt.comp_of_eq (x := (0 : ℂ)) hgd h3 (by simp)
    rw [hφdef]; exact h2.deriv.trans (by ring)
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = (z - α) / r := ⟨_, rfl⟩
  have hw : ‖w‖ = ‖z - α‖ / r := by
    rw [hwdef, norm_div, norm_real, Real.norm_of_nonneg hr.le]
  have hw1 : ‖w‖ < 1 := by rw [hw, div_lt_one hr]; exact hz
  have hgr := MLC.Koebe.growth hφ hφi hw1
  have e1 : φ w = g z := by
    rw [hφdef, hwdef]; dsimp only; congr 1
    rw [mul_div_cancel₀ _ hr']; ring
  have e2 : φ 0 = α := by rw [hφdef]; simp [hgα]
  rw [e1, e2, hφ0, hw, norm_mul, norm_real, Real.norm_of_nonneg hr.le] at hgr
  calc
    ‖g z - α‖ ≤ r * ‖deriv g α‖ * (‖z - α‖ / r) / (1 - ‖z - α‖ / r) ^ 2 := hgr
    _ = ‖deriv g α‖ * ‖z - α‖ / (1 - ‖z - α‖ / r) ^ 2 := by
      rw [mul_assoc, mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']

/--
**The round disk captures**: with `(7.1)`, `|F'(α)|⁻¹ ≤ 1 - 2y`, the branch contracts distances to
`α` by `1 - y` on the
disk of radius `y r / 4` [Jas26b, p. 60]. -/
lemma round_contract (hr : 0 < r) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball α r))
    (hgα : g α = α) (hgi : ∀ z ∈ ball α r, (f c)^[n] (g z) = z) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2) (h71 : ‖deriv (f c)^[n] α‖⁻¹ ≤ 1 - 2 * y) :
    ∀ z, ‖z - α‖ ≤ y / 4 * r → ‖g z - α‖ ≤ (1 - y) * ‖z - α‖ :=
  by
  obtain ⟨hd, hk⟩ := round_koebe hr hg hgα hgi
  exact MLC.LoopLength.round_disk_contraction hr hy0 hy (by rw [hd, norm_inv]; exact h71) hk

/-- iterates of a contraction about `α` -/
lemma iter_contract {g : ℂ → ℂ} {q R : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hg : ∀ z, ‖z - α‖ ≤ R → ‖g z - α‖ ≤ q * ‖z - α‖) :
    ∀ m : ℕ, ∀ z, ‖z - α‖ ≤ R → ‖g^[m] z - α‖ ≤ q ^ m * ‖z - α‖ :=
  by
  intro m
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have h1 := ih z hz
    have h2 : ‖g^[m] z - α‖ ≤ R :=
      h1.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq0 hq1)).trans hz)
    calc
      ‖g (g^[m] z) - α‖ ≤ q * ‖g^[m] z - α‖ := hg _ h2
      _ ≤ q * (q ^ m * ‖z - α‖) := by gcongr
      _ = q ^ (m + 1) * ‖z - α‖ := by ring

end Round

/-! ## 5. Holomorphic motions and the objects of Section 12 -/

/-- a holomorphic motion of the plane over the unit disk (as in `MLC/MovingC.lean`) -/
structure Motion where
  /-- The family of homeomorphisms defining the holomorphic motion. -/
  H : ℂ → ℂ ≃ₜ ℂ
  start : ∀ z, H 0 z = z
  hol : ∀ z, DifferentiableOn ℂ (fun s => H s z) (ball 0 1)
  cont : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (ball 0 1 ×ˢ univ)
  cont_symm : ContinuousOn (fun p : ℂ × ℂ => (H p.1).symm p.2) (ball 0 1 ×ˢ univ)

/-- the constant motion -/
noncomputable def Motion.const : Motion where
  H _ := Homeomorph.refl ℂ
  start _ := rfl
  hol _ := differentiableOn_const _
  cont := continuous_snd.continuousOn
  cont_symm := continuous_snd.continuousOn

/--
PROVED (`Slod.transport`): Słodkowski's theorem [Sło91] (as `MLC.Moving.Slodkowski`). A
holomorphic motion over the unit disk of any set
`S ⊂ ℂ` extends to a holomorphic motion of the plane. -/
def Slodkowski : Prop :=
  ∀ (S : Set ℂ) (m : ℂ → ℂ → ℂ),
    (∀ p ∈ S, m 0 p = p) →
      (∀ p ∈ S, DifferentiableOn ℂ (fun s => m s p) (ball 0 1)) →
        (∀ s ∈ ball (0 : ℂ) 1, InjOn (m s) S) →
          ∃ M : Motion, ∀ s ∈ ball (0 : ℂ) 1, ∀ p ∈ S, M.H s p = m s p

lemma zero_D : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/-- Słodkowski's theorem for labelled points (as `MLC.Moving.labelled_motion`) -/
lemma labelled_motion (hS : Slodkowski) {ι : Type*} (p : ι → ℂ → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (p i) (ball 0 1))
    (heq :
      ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, p i s = p j s → ∀ t ∈ ball (0 : ℂ) 1, p i t = p j t) :
    ∃ M : Motion, ∀ i, ∀ s ∈ ball (0 : ℂ) 1, M.H s (p i 0) = p i s := by
  classical
  have hlab : ∀ y ∈ range fun i => p i 0, ∃ i, p i 0 = y := fun y hy => hy
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨Motion.const, fun i => h.elim i⟩
  choose! l hl using hlab
  obtain ⟨M, hM⟩ :=
    hS (range fun i => p i 0) (fun s y => p (l y) s) hl (fun y _ => hd _)
      (fun s hs y hy y' hy' h => by
        rw [← hl y hy, ← hl y' hy']
        exact heq _ _ s hs h 0 zero_D)
  exact
    ⟨M, fun i s hs => by
      rw [hM s hs _ ⟨i, rfl⟩]
      exact heq _ _ 0 zero_D (hl _ ⟨i, rfl⟩) s hs⟩

/--
The objects of Section 12 for one satellite component `H`, as functions of the multiplier `μ`: the
chart `ψ`, the labelled
cycle `w` of period `n = k n₋` (the set `W`), the labelled vertices `v` of period `n₋` (the set
`𝒱`), the vertex `α = v 0`
next to the arm of the critical value basin, and the points `y σ d` of depth `d` of the rays `R^±`
at `α`.
-/
structure Obj where
  /-- The satellite denominator of the component. -/
  k : ℕ
  /-- The period of its parent. -/
  nm : ℕ
  /-- The multiplier map from the parameter disk into the component. -/
  ψ : ℂ → ℂ
  /-- The labeled points of the moving satellite cycle. -/
  w : ℤ → ℂ → ℂ
  /-- The labeled moving vertices at which the arms land. -/
  v : ℤ → ℂ → ℂ
  /-- The points of the two selected rays, indexed by side and depth. -/
  y : Bool → ℝ → ℂ → ℂ

namespace Obj
variable (O : Obj)

/-- the period `n` -/
def n : ℕ := O.k * O.nm
/-- the return `F = f^n` -/
def F (μ : ℂ) : ℂ → ℂ := (f (O.ψ μ))^[O.n]
/-- the marks `z_j = f^j(0)` -/
def z (j : ℕ) (μ : ℂ) : ℂ := (f (O.ψ μ))^[j] 0
/-- the vertex `α` -/
def α : ℂ → ℂ := O.v 0
/-- the cycle `W` -/
def W (μ : ℂ) : Set ℂ := range fun i => O.w i μ

end Obj

/-- The basic properties of the objects on the parameter set `Dm` (`= 𝔻 ∪ D(ζ, εₛ)` below), for
rays down to depth
`D = (N + 2) n`; `N` is the number of the turns of Lemma 4.1 used, `j = 4N`.
* `w`, `v`: NEW, [Jas26b, Lemma 4.1(c) and Lemma 5.3(a)] (as `Sat.W_loc`, `Sat.V_*` in
  `MLC/Moving.lean`): the cycle `W` of
  period `n` and the vertices continue holomorphically, keep their labels, and are disjoint (they
  have periods `n` and `n₋`).
* `y`: ACCEPTED, Böttcher coordinates: `y σ d μ = β_c(exp(2^{-d} + 2πiϑ_σ))` with the Böttcher map
  `β_c` of `c = ψ(μ)`, which is
  holomorphic in both variables above the height of the critical point; `F(y(d + n)) = y(d)` as
  `2^n ϑ_σ = ϑ_σ`, `G_c(y(d)) = 2^{-d}`
  and the two angles differ. The angles `ϑ_±` and the fact that these are the rays `R^±` at the
  center enter only through
  Proposition 11.3 and Lemma 11.2(b) below.
* `orbit`: NEW, [Jas26b, Lemma 4.1(a),(b)] with `j = 4N` (proved as `MLC.FinOrb.section_4`, valid
  on `|μ| < 1 + ε_F/(4N)²`).
PROVED where used (`Transport.obj_basic`); the labels give the origin. -/
structure Basic (O : Obj) (Dm : Set ℂ) (N : ℕ) : Prop where
  two_le : 2 ≤ O.k
  nm_pos : 0 < O.nm
  ψ_diff : DifferentiableOn ℂ O.ψ Dm
  w_diff : ∀ i, DifferentiableOn ℂ (O.w i) Dm
  v_diff : ∀ i, DifferentiableOn ℂ (O.v i) Dm
  w_dyn : ∀ i, ∀ μ ∈ Dm, f (O.ψ μ) (O.w i μ) = O.w (i + 1) μ
  w_per : ∀ i, O.w (i + O.n) = O.w i
  v_dyn : ∀ i, ∀ μ ∈ Dm, f (O.ψ μ) (O.v i μ) = O.v (i + 1) μ
  v_per : ∀ i, O.v (i + O.nm) = O.v i
  w_inj : ∀ i j, ∀ μ ∈ Dm, O.w i μ = O.w j μ → ∀ μ' ∈ Dm, O.w i μ' = O.w j μ'
  v_inj : ∀ i j, ∀ μ ∈ Dm, O.v i μ = O.v j μ → ∀ μ' ∈ Dm, O.v i μ' = O.v j μ'
  wv : ∀ i j, ∀ μ ∈ Dm, O.w i μ ≠ O.v j μ
  y_diff : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), DifferentiableOn ℂ (O.y σ d) Dm
  y_cont : ∀ σ, ∀ μ ∈ Dm, ContinuousOn (fun d => O.y σ d μ) (Icc 0 ((N + 2) * O.n : ℕ))
  y_back : ∀ σ (d : ℝ), ∀ μ ∈ Dm, 0 ≤ d → d + O.n ≤ (((N + 2) * O.n : ℕ) : ℝ) → O.F μ (O.y σ (d +
      O.n) μ) = O.y σ d μ
  y_Gr : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ∀ μ ∈ Dm, Gr (O.ψ μ) (O.y σ d μ) = (2 : ℝ)
      ^ (-d)
  y_inj : ∀ σ σ' d, ∀ μ ∈ Dm, O.y σ d μ = O.y σ' d μ → σ = σ'
  orbit_Gr : ∀ μ ∈ Dm, Gr (O.ψ μ) 0 < ((2 : ℝ) ^ (4 * N * O.n))⁻¹
  orbit_inj : ∀ μ ∈ Dm, μ ≠ 0 → InjOn (fun i : ℕ => O.z i μ) (Iic (4 * N * O.n))

/-- points of cycles have height `0` -/
lemma Gr_periodic {c z : ℂ} {m : ℕ} (hm : 0 < m) (h : (f c)^[m] z = z) : Gr c z = 0 := by
  have h1 := Gr_iter c z m
  rw [h] at h1
  have h2 : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  nlinarith [Gr_nonneg c z]

namespace Basic
variable {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N)
include B

lemma n_pos : 0 < O.n := Nat.mul_pos (by have := B.two_le; omega) B.nm_pos

lemma w_iter (i : ℤ) (j : ℕ) {μ : ℂ} (hμ : μ ∈ Dm) : (f (O.ψ μ))^[j] (O.w i μ) = O.w (i + j) μ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, B.w_dyn _ _ hμ]; push_cast; rw [add_assoc]

lemma v_iter (i : ℤ) (j : ℕ) {μ : ℂ} (hμ : μ ∈ Dm) : (f (O.ψ μ))^[j] (O.v i μ) = O.v (i + j) μ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, B.v_dyn _ _ hμ]; push_cast; rw [add_assoc]

lemma v_per_mul (i : ℤ) (m : ℕ) : O.v (i + (m * O.nm : ℕ)) = O.v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show i + (((m + 1) * O.nm : ℕ) : ℤ) = (i + (m * O.nm : ℕ)) + O.nm by push_cast; ring,
      B.v_per, ih]

/-- the vertex is fixed by `F` -/
lemma F_α {μ : ℂ} (hμ : μ ∈ Dm) : O.F μ (O.α μ) = O.α μ := by
  unfold Obj.F Obj.α
  rw [B.v_iter 0 O.n hμ]; exact congrFun (B.v_per_mul 0 O.k) μ

lemma Gr_w (i : ℤ) {μ : ℂ} (hμ : μ ∈ Dm) : Gr (O.ψ μ) (O.w i μ) = 0 :=
  Gr_periodic B.n_pos (by rw [B.w_iter i O.n hμ, B.w_per])

lemma Gr_v (i : ℤ) {μ : ℂ} (hμ : μ ∈ Dm) : Gr (O.ψ μ) (O.v i μ) = 0 :=
  Gr_periodic B.nm_pos (by rw [B.v_iter i O.nm hμ, B.v_per])

lemma y_Gr_pos {σ : Bool} {d : ℝ} (hd : d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)) {μ : ℂ} (hμ : μ ∈ Dm) :
    0 < Gr (O.ψ μ) (O.y σ d μ) := by rw [B.y_Gr σ d hd μ hμ]; positivity

lemma y_ne_w {σ : Bool} {d : ℝ} (hd : d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)) {μ : ℂ}
    (hμ : μ ∈ Dm) (i : ℤ) : O.y σ d μ ≠ O.w i μ := fun h => by
  have := B.y_Gr_pos hd hμ (σ := σ); rw [h, B.Gr_w i hμ] at this; exact lt_irrefl _ this

lemma y_ne_v {σ : Bool} {d : ℝ} (hd : d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)) {μ : ℂ}
    (hμ : μ ∈ Dm) (i : ℤ) : O.y σ d μ ≠ O.v i μ := fun h => by
  have := B.y_Gr_pos hd hμ (σ := σ); rw [h, B.Gr_v i hμ] at this; exact lt_irrefl _ this

/--
the heights of the marks: `G_c(z_j) = 2^j G_c(0) < 2^{-(N+2)n} ≤ 2^{-d}` for `j + (N + 2)n ≤ 4Nn`
-/
lemma z_Gr_lt {j : ℕ} (hj : j + (N + 2) * O.n ≤ 4 * N * O.n) {d : ℝ}
    (hd : d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)) {μ : ℂ} (hμ : μ ∈ Dm) :
    Gr (O.ψ μ) (O.z j μ) < (2 : ℝ) ^ (-d) :=
  by
  unfold Obj.z
  rw [Gr_iter]
  have h1 := B.orbit_Gr μ hμ
  have h2 : (2 : ℝ) ^ j * ((2 : ℝ) ^ (4 * N * O.n))⁻¹ ≤ (2 : ℝ) ^ (-d) :=
    by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ←
      Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := hd.2
    have h3 : ((j : ℕ) : ℝ) + ((N + 2) * O.n : ℕ) ≤ ((4 * N * O.n : ℕ) : ℝ) := by
      exact_mod_cast hj
    push_cast at this h3 ⊢; linarith
  calc
    (2 : ℝ) ^ j * Gr (O.ψ μ) 0 < (2 : ℝ) ^ j * ((2 : ℝ) ^ (4 * N * O.n))⁻¹ := by gcongr
    _ ≤ _ := h2

lemma y_ne_z {σ : Bool} {d : ℝ} (hd : d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ)) {μ : ℂ}
    (hμ : μ ∈ Dm) {j : ℕ} (hj : j + (N + 2) * O.n ≤ 4 * N * O.n) : O.y σ d μ ≠ O.z j μ :=
  fun h => by
  have := B.z_Gr_lt hj hd hμ
  rw [← h, B.y_Gr σ d hd μ hμ] at this; exact lt_irrefl _ this

/--
the marks avoid `W` [Jas26b, p. 58]: otherwise the orbit would repeat after `n` more steps
-/
lemma z_ne_w {μ : ℂ} (hμ : μ ∈ Dm) (h0 : μ ≠ 0) {j : ℕ} (hj : j + O.n ≤ 4 * N * O.n)
    (i : ℤ) : O.z j μ ≠ O.w i μ := fun h =>
  by
  have h1 : O.z (j + O.n) μ = O.z j μ :=
    by
    unfold Obj.z at h ⊢
    rw [add_comm, Function.iterate_add_apply, h, B.w_iter i O.n hμ, B.w_per]
  have :=
    B.orbit_inj μ hμ h0 (show j + O.n ∈ Iic (4 * N * O.n) from hj)
      (show j ∈ Iic (4 * N * O.n) by simp only [mem_Iic]; omega) h1
  have := B.n_pos; omega

lemma z_ne_v {μ : ℂ} (hμ : μ ∈ Dm) (h0 : μ ≠ 0) {j : ℕ} (hj : j + O.n ≤ 4 * N * O.n)
    (i : ℤ) : O.z j μ ≠ O.v i μ := fun h =>
  by
  have h1 : O.z (j + O.nm) μ = O.z j μ :=
    by
    unfold Obj.z at h ⊢
    rw [add_comm, Function.iterate_add_apply, h, B.v_iter i O.nm hμ, B.v_per]
  have hnm : O.nm ≤ O.n := Nat.le_mul_of_pos_left _ (by have := B.two_le; omega)
  have :=
    B.orbit_inj μ hμ h0 (show j + O.nm ∈ Iic (4 * N * O.n) by simp only [mem_Iic]; omega)
      (show j ∈ Iic (4 * N * O.n) by simp only [mem_Iic]; omega) h1
  have := B.nm_pos; omega

lemma z_diff (j : ℕ) : DifferentiableOn ℂ (O.z j) Dm := by
  unfold Obj.z
  exact hol_iter B.ψ_diff (differentiableOn_const 0) j

/-- the rays are not critical values -/
lemma raysAt {μ : ℂ} (hμ : μ ∈ Dm) (hN : 1 ≤ N) :
    RaysAt (O.ψ μ) O.n (fun σ d => O.y σ d μ) ((N + 2) * O.n : ℕ) :=
  ⟨fun σ => B.y_cont σ μ hμ, fun σ d hd hdD => B.y_back σ d μ hμ hd hdD,
    fun σ d hd l hl hln =>
    B.y_ne_z hd hμ
      (by
        have := B.n_pos
        have : (N + 2) * O.n + O.n ≤ 4 * N * O.n := by nlinarith
        nlinarith)⟩

end Basic

/-! ## 6. The marked motion over a step, carrying the arcs (and the marks) -/

/-- the labels moved over a step: `W`, `𝒱`, the arcs down to depth `(N + 2)n`, and `M` marks -/
inductive Lab (D : ℝ) (M : ℕ)
  | w (i : ℤ)
  | v (i : ℤ)
  | y (σ : Bool) (d : Icc (0 : ℝ) D)
  | z (j : Fin M)

/-- the labelled points as functions of the multiplier -/
noncomputable def Lab.val {D : ℝ} {M : ℕ} (O : Obj) : Lab D M → ℂ → ℂ
  | .w i => O.w i
  | .v i => O.v i
  | .y σ d => O.y σ d
  | .z j => O.z (j + 1)

namespace Basic
variable {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N)
include B

/-- distinct labels have distinct values, up to the periods -/
lemma lab_eq {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n)
    (a b : Lab ((N + 2) * O.n : ℕ) M) {μ : ℂ} (hμ : μ ∈ Dm) (h0 : M = 0 ∨ μ ≠ 0)
    (h : Lab.val O a μ = Lab.val O b μ) : ∀ μ' ∈ Dm, Lab.val O a μ' = Lab.val O b μ' :=
  by
  have hn := B.n_pos
  have hzw : ∀ (j : Fin M) (i : ℤ), O.z (j + 1) μ ≠ O.w i μ := fun j i =>
    by
    rcases h0 with h0 | h0
    · exact absurd j.isLt (by omega)
    · exact B.z_ne_w hμ h0 (by have := j.isLt; nlinarith) i
  have hzv : ∀ (j : Fin M) (i : ℤ), O.z (j + 1) μ ≠ O.v i μ := fun j i =>
    by
    rcases h0 with h0 | h0
    · exact absurd j.isLt (by omega)
    · exact B.z_ne_v hμ h0 (by have := j.isLt; nlinarith) i
  have hzy :
    ∀ (j : Fin M) σ (d : Icc (0 : ℝ) ((N + 2) * O.n : ℕ)), O.z (j + 1) μ ≠ O.y σ d μ :=
    fun j σ d h => B.y_ne_z d.property hμ (j := j + 1) (by have := j.isLt; omega) h.symm
  cases a with
  | w i =>
    cases b with
    | w j => exact B.w_inj i j μ hμ h
    | v j => exact absurd h (B.wv i j μ hμ)
    | y σ d => exact absurd h.symm (B.y_ne_w d.property hμ i)
    | z j => exact absurd h.symm (hzw j i)
  | v i =>
    cases b with
    | w j => exact absurd h.symm (B.wv j i μ hμ)
    | v j => exact B.v_inj i j μ hμ h
    | y σ d => exact absurd h.symm (B.y_ne_v d.property hμ i)
    | z j => exact absurd h.symm (hzv j i)
  | y σ d =>
    cases b with
    | w j => exact absurd h (B.y_ne_w d.property hμ j)
    | v j => exact absurd h (B.y_ne_v d.property hμ j)
    | y σ' d' =>
      have hG := congrArg (Gr (O.ψ μ)) h
      simp only [Lab.val] at hG
      rw [B.y_Gr σ d d.property μ hμ, B.y_Gr σ' d' d'.property μ hμ] at hG
      have hdd : (d : ℝ) = d' :=
        by
        have := congrArg (Real.logb 2) hG
        rwa [Real.logb_rpow (by norm_num) (by norm_num),
          Real.logb_rpow (by norm_num) (by norm_num), neg_inj] at this
      have hd : d = d' := Subtype.ext hdd
      subst hd
      have := B.y_inj σ σ' d μ hμ h
      subst this
      exact fun _ _ => rfl
    | z j => exact absurd h.symm (hzy j σ d)
  | z i =>
    cases b with
    | w j => exact absurd h (hzw i j)
    | v j => exact absurd h (hzv i j)
    | y σ d => exact absurd h (hzy i σ d)
    | z j =>
      rcases h0 with h0 | h0
      · exact absurd i.isLt (by omega)
      have :=
        B.orbit_inj μ hμ h0
          (show (i : ℕ) + 1 ∈ Iic (4 * N * O.n) by simp only [mem_Iic]; have := i.isLt; nlinarith)
          (show (j : ℕ) + 1 ∈ Iic (4 * N * O.n) by
            simp only [mem_Iic]
            have := j.isLt
            nlinarith)
          h
      have hij : i = j := Fin.ext (by omega)
      subst hij
      exact fun _ _ => rfl

/--
**A marked motion over a step that carries the arcs of the rays and `M` marks** [Jas26b, pp. 60
and 61]: over every
holomorphic map `φ` of the disk into `Dm`, by Słodkowski's theorem. Marks are carried only off the
center.
-/
theorem exists_motion (hS : Slodkowski) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm) {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n)
    (h0 : M = 0 ∨ ∀ s ∈ ball (0 : ℂ) 1, φ s ≠ 0) :
    ∃ H : Motion,
      ∀ a : Lab ((N + 2) * O.n : ℕ) M,
        ∀ s ∈ ball (0 : ℂ) 1, H.H s (Lab.val O a (φ 0)) = Lab.val O a (φ s) :=
  by
  have hd : ∀ a : Lab ((N + 2) * O.n : ℕ) M, DifferentiableOn ℂ (Lab.val O a) Dm := fun a =>
    by
    cases a with
    | w i => exact B.w_diff i
    | v i => exact B.v_diff i
    | y σ d => exact B.y_diff σ d d.property
    | z j => exact B.z_diff _
  obtain ⟨H, hH⟩ :=
    labelled_motion hS (fun a s => Lab.val O a (φ s)) (fun a => (hd a).comp hφ hφm)
      (fun a b s hs h t ht =>
        B.lab_eq hM a b (hφm s hs) (h0.imp_right fun h => h s hs) h (φ t) (hφm t ht))
  exact ⟨H, hH⟩

end Basic

/-! ## 7. The capturing domains `ϖ(𝔻_a)` (large `k`) -/

/--
the inverse of a holomorphic injection of a ball is continuous on the image (open mapping theorem)
-/
lemma invFun_cont {ϖ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hϖ : DifferentiableOn ℂ ϖ (ball 0 ρ))
    (hi : InjOn ϖ (ball 0 ρ)) :
    ContinuousOn (Function.invFunOn ϖ (ball 0 ρ)) (ϖ '' ball 0 ρ) :=
  by
  have han : AnalyticOnNhd ℂ ϖ (ball 0 ρ) := hϖ.analyticOnNhd isOpen_ball
  have hopen : ∀ s ⊆ ball (0 : ℂ) ρ, IsOpen s → IsOpen (ϖ '' s) :=
    by
    refine (han.is_constant_or_isOpen (convex_ball _ _).isPreconnected).resolve_left ?_
    rintro ⟨w, hw⟩
    have h1 : (ρ / 2 : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_div, RCLike.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hρ.le];
      linarith
    have := hi h1 (mem_ball_self hρ) ((hw _ h1).trans (hw _ (mem_ball_self hρ)).symm)
    have : (ρ : ℂ) = 0 := by linear_combination 2 * this
    exact hρ.ne' (by exact_mod_cast this)
  have hinv : ∀ u ∈ ball (0 : ℂ) ρ, Function.invFunOn ϖ (ball 0 ρ) (ϖ u) = u := fun u hu =>
    hi (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  rw [Metric.continuousOn_iff]
  rintro _ ⟨u, hu, rfl⟩ ε hε
  obtain ⟨ε', hε', hε'b⟩ := Metric.isOpen_iff.1 isOpen_ball u hu
  set e := min ε ε'
  have he : 0 < e := lt_min hε hε'
  have hsub : ball u e ⊆ ball 0 ρ := (ball_subset_ball (min_le_right _ _)).trans hε'b
  obtain ⟨δ, hδ, hδb⟩ :=
    Metric.isOpen_iff.1 (hopen _ hsub isOpen_ball) (ϖ u) ⟨u, mem_ball_self he, rfl⟩
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ hd
  obtain ⟨v', hv', hvv'⟩ := hδb (mem_ball.2 hd)
  have : v' = v := hi (hsub hv') hv hvv'
  subst this
  rw [hinv _ hv, hinv u hu]
  exact lt_of_lt_of_le (mem_ball.1 hv') (min_le_left _ _)

/-- `𝔻_a = D(0, 1 - a/k)` -/
noncomputable def Dk (k : ℕ) (a : ℝ) : Set ℂ := ball 0 (1 - a / k)

/--
**The based disk and the inverse lift at one parameter** [Jas26b, Sections 6.1, 7.3]: `ϖ` is
holomorphic on `𝔻` with
`ϖ(0) = α` (from `Based`), and on `𝔻_{a₀}`: `ϖ` is injective and avoids `z_1, …, z_n`, the inverse
lift `Iv` satisfies
`F ∘ ϖ ∘ Iv = ϖ` (`InvLift`), and `|Iv(u)| ≤ q |u|`. This is the content of Lemma 7.3(a) at a
point of `Π` with
`a₀ = B_δ^{C_E}` and `q = 1 - c₈δ²/(2k)`. -/
structure DiskAt (O : Obj) (μ : ℂ) (ϖ Iv : ℂ → ℂ) (a₀ q : ℝ) : Prop where
  diff : DifferentiableOn ℂ ϖ (ball 0 1)
  zero : ϖ 0 = O.α μ
  inj : InjOn ϖ (Dk O.k a₀)
  avoid : ∀ u ∈ Dk O.k a₀, ∀ l, 1 ≤ l → l ≤ O.n → ϖ u ≠ O.z l μ
  I_cont : ContinuousOn Iv (Dk O.k a₀)
  I_eq : ∀ u ∈ Dk O.k a₀, O.F μ (ϖ (Iv u)) = ϖ u
  contr : ∀ u ∈ Dk O.k a₀, ‖Iv u‖ ≤ q * ‖u‖

/-- the branch `g = ϖ ∘ Iv ∘ ϖ⁻¹` of `F⁻¹` on `ϖ(𝔻_{a₀})` -/
noncomputable def gOf (k : ℕ) (ϖ Iv : ℂ → ℂ) (a₀ : ℝ) (z : ℂ) : ℂ :=
  ϖ (Iv (Function.invFunOn ϖ (Dk k a₀) z))

namespace DiskAt
variable {O : Obj} {μ : ℂ} {ϖ Iv : ℂ → ℂ} {a₀ q : ℝ} (P : DiskAt O μ ϖ Iv a₀ q)
lemma sub {a : ℝ} (ha : a₀ ≤ a) (hk : 0 < O.k) : Dk O.k a ⊆ Dk O.k a₀ :=
  ball_subset_ball
    (by have : a₀ / O.k ≤ a / O.k := div_le_div_of_nonneg_right ha (by positivity); linarith)

lemma sub1 (hk : 0 < O.k) (ha₀ : 0 ≤ a₀) {a : ℝ} (ha : a₀ ≤ a) : Dk O.k a ⊆ ball 0 1 :=
  (sub (O := O) ha hk).trans (ball_subset_ball (by
    have : 0 ≤ a₀ / O.k := by positivity
    linarith))

include P
lemma inv_pi {u : ℂ} (hu : u ∈ Dk O.k a₀) : Function.invFunOn ϖ (Dk O.k a₀) (ϖ u) = u :=
  P.inj (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)

lemma g_pi {u : ℂ} (hu : u ∈ Dk O.k a₀) : gOf O.k ϖ Iv a₀ (ϖ u) = ϖ (Iv u) := by
  unfold gOf; rw [P.inv_pi hu]

lemma I_maps (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a : ℝ} (ha : a₀ ≤ a) (hk : 0 < O.k) {u : ℂ}
    (hu : u ∈ Dk O.k a) : Iv u ∈ Dk O.k a :=
  by
  have h1 := P.contr u (sub (O := O) ha hk hu)
  unfold Dk at hu ⊢; rw [mem_ball_zero_iff] at hu ⊢
  calc
    ‖Iv u‖ ≤ q * ‖u‖ := h1
    _ ≤ 1 * ‖u‖ := by gcongr
    _ < _ := by rwa [one_mul]

lemma I_iter (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a : ℝ} (ha : a₀ ≤ a) (hk : 0 < O.k) (m : ℕ)
    {u : ℂ} (hu : u ∈ Dk O.k a) :
    Iv^[m] u ∈ Dk O.k a ∧
      ‖Iv^[m] u‖ ≤ q ^ m * ‖u‖ ∧ (gOf O.k ϖ Iv a₀)^[m] (ϖ u) = ϖ (Iv^[m] u) :=
  by
  induction m with
  | zero => simp [hu]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h3,
      P.g_pi (sub (O := O) ha hk h1)]
    refine ⟨P.I_maps hq0 hq1 ha hk h1, ?_, rfl⟩
    calc
      ‖Iv (Iv^[m] u)‖ ≤ q * ‖Iv^[m] u‖ := P.contr _ (sub (O := O) ha hk h1)
      _ ≤ q * (q ^ m * ‖u‖) := by gcongr
      _ = q ^ (m + 1) * ‖u‖ := by ring

/--
**`ϖ(𝔻_a)` is a domain for the capture**: `g = ϖ ∘ Iv ∘ ϖ⁻¹` is a continuous branch of `F⁻¹` on it
that fixes `α`, maps it
into itself, and whose iterates contract to `α` -/
lemma domain (hq0 : 0 ≤ q) (hq1 : q < 1) {a : ℝ} (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a)
    (hak : a < O.k) :
    O.α μ ∈ ϖ '' Dk O.k a ∧
      ContinuousOn (gOf O.k ϖ Iv a₀) (ϖ '' Dk O.k a) ∧
        MapsTo (gOf O.k ϖ Iv a₀) (ϖ '' Dk O.k a) (ϖ '' Dk O.k a) ∧
          (∀ z ∈ ϖ '' Dk O.k a, O.F μ (gOf O.k ϖ Iv a₀ z) = z) ∧
            gOf O.k ϖ Iv a₀ (O.α μ) = O.α μ ∧
              ∀ z ∈ ϖ '' Dk O.k a,
                Tendsto (fun m => (gOf O.k ϖ Iv a₀)^[m] z) atTop (𝓝 (O.α μ)) :=
  by
  have hk : 0 < O.k := by
    by_contra h; push Not at h
    have : O.k = 0 := by omega
    rw [this, Nat.cast_zero] at hak; linarith
  have hk' : (0 : ℝ) < O.k := by exact_mod_cast hk
  have h0 : (0 : ℂ) ∈ Dk O.k a := by
    unfold Dk; refine mem_ball_self ?_; rw [sub_pos, div_lt_one hk']; exact hak
  have hsub := sub (O := O) ha hk
  have hI0 : Iv 0 = 0 := by simpa using P.contr 0 (hsub h0)
  have hrad : 0 < 1 - a₀ / O.k :=
    by
    have : a₀ / O.k < 1 := by rw [div_lt_one hk']; linarith
    linarith
  refine ⟨⟨0, h0, P.zero⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    have h1 : ContinuousOn (Function.invFunOn ϖ (Dk O.k a₀)) (ϖ '' Dk O.k a₀) :=
      invFun_cont hrad (P.diff.mono (sub1 (O := O) hk ha₀ le_rfl)) P.inj
    have hmaps : MapsTo (Function.invFunOn ϖ (Dk O.k a₀)) (ϖ '' Dk O.k a) (Dk O.k a) := by
      rintro _ ⟨u, hu, rfl⟩; rw [P.inv_pi (hsub hu)]; exact hu
    exact
      (P.diff.continuousOn.mono (sub1 (O := O) hk ha₀ ha)).comp
        ((P.I_cont.mono hsub).comp (h1.mono (image_mono hsub)) hmaps) fun z hz =>
        P.I_maps hq0 hq1.le ha hk (hmaps hz)
  · rintro _ ⟨u, hu, rfl⟩
    rw [P.g_pi (hsub hu)]; exact ⟨Iv u, P.I_maps hq0 hq1.le ha hk hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [P.g_pi (hsub hu)]; exact P.I_eq u (hsub hu)
  · rw [← P.zero, P.g_pi (hsub h0), hI0]
  · rintro _ ⟨u, hu, rfl⟩
    have hcont : ContinuousAt ϖ 0 :=
      P.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    have hlim : Tendsto (fun m => Iv^[m] u) atTop (𝓝 0) :=
      by
      refine squeeze_zero_norm (fun m => (P.I_iter hq0 hq1.le ha hk m hu).2.1) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖u‖
    rw [← P.zero]
    exact (hcont.tendsto.comp hlim).congr fun m => (P.I_iter hq0 hq1.le ha hk m hu).2.2.symm

end DiskAt

/-! ## 8. Capture persists over a step -/

/-- `t ↦ min 1 (max 0 t)` -/
noncomputable def clamp (t : ℝ) : ℝ := min 1 (max 0 t)

lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
@[fun_prop] lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop
@[simp] lemma clamp_zero : clamp 0 = 0 := by simp [clamp]
@[simp] lemma clamp_one : clamp 1 = 1 := by simp [clamp]

lemma clamp_smul_mem {u : ℂ} {ρ : ℝ} (hu : u ∈ ball (0 : ℂ) ρ) (t : ℝ) :
    (clamp t : ℂ) * u ∈ ball (0 : ℂ) ρ :=
  by
  rw [mem_ball_zero_iff] at hu ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (clamp_mem t).1]
  calc
    clamp t * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact (clamp_mem t).2
    _ < ρ := by rwa [one_mul]

/-- a motion over a step `φ` that carries `W`, `𝒱`, the arcs, and `M` marks -/
def Carries (O : Obj) (N M : ℕ) (φ : ℂ → ℂ) (H : Motion) : Prop :=
  ∀ a : Lab ((N + 2) * O.n : ℕ) M,
    ∀ s ∈ ball (0 : ℂ) 1, H.H s (Lab.val O a (φ 0)) = Lab.val O a (φ s)

lemma half_sub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)

/-- **Lemma 12.4, an interior step, large `k`** [Jas26b, p. 60]: capture by `ϖ(𝔻_{a'})` at the
start of a step gives capture by
`ϖ(𝔻_a)` at every parameter of its half disk, by a holomorphic motion of `W`, `𝒱` and the arcs and
the first inclusion
of (7.4) (hypothesis `h74`). -/
theorem step_large {O : Obj} {Dm : Set ℂ} {N M : ℕ} (B : Basic O Dm N) (_hN : 1 ≤ N) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm) {H : Motion}
        (hH : Carries O N M φ H)
    {ϖs Is : ℂ → ℂ → ℂ} {a₀ q a a' : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a)
        (haa' : a ≤ a')
    (hak : a < O.k) (hdisk : ∀ s ∈ ball (0 : ℂ) (1 / 2), DiskAt O (φ s) (ϖs (φ s)) (Is (φ s)) a₀ q)
    (h74 : ∀ s ∈ ball (0 : ℂ) (1 / 2), ∀ u ∈ Dk O.k a', H.H s (ϖs (φ 0) u) ∈ ϖs (φ s) '' Dk O.k a)
        {j : ℕ}
    (hj : j ≤ N)
    (hcap : Captures (O.F (φ 0)) O.n (O.α (φ 0)) (fun σ d => O.y σ d (φ 0)) (ϖs (φ 0)
        '' Dk O.k a') j
      (gOf O.k (ϖs (φ 0)) (Is (φ 0)) a₀)) :
    ∀ s ∈ ball (0 : ℂ) (1 / 2), Captures (O.F (φ s)) O.n (O.α (φ s)) (fun σ d => O.y σ d (φ s))
        (ϖs (φ s) '' Dk O.k a) j
      (gOf O.k (ϖs (φ s)) (Is (φ s)) a₀) := by
  have hn := B.n_pos
  have hk : 0 < O.k := by have := B.two_le; omega
  have hmS : ∀ s ∈ ball (0 : ℂ) (1 / 2), φ s ∈ Dm := fun s hs => hφm s (half_sub hs)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hD0 := hdisk 0 h00
  have hdom := fun s hs => (hdisk s hs).domain hq0 hq1 ha₀ ha hak
  -- the moved vertex and arcs
  have hHα : ∀ s ∈ ball (0 : ℂ) 1, H.H s (O.α (φ 0)) = O.α (φ s) := fun s hs => hH (.v 0) s hs
  have hHy : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ∀ s ∈ ball (0 : ℂ) 1, H.H s (O.y σ d (φ
      0)) = O.y σ d (φ s) :=
    fun σ d hd s hs => hH (.y σ ⟨d, hd⟩) s hs
  have hDj : ∀ d ∈ Icc ((j * O.n : ℕ) : ℝ) ((j + 2) * O.n : ℕ), d ∈ Icc (0 : ℝ) ((N + 2)
      * O.n : ℕ) := fun d hd => by
    refine ⟨le_trans (Nat.cast_nonneg _) hd.1, hd.2.trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  -- the arcs lie in the moved domains
  have harcs : ∀ σ, ∀ d ∈ Icc ((j * O.n : ℕ) : ℝ) ((j + 2) * O.n : ℕ), ∀ s ∈ ball (0 : ℂ) (1 / 2),
      O.y σ d (φ s) ∈ ϖs (φ s) '' Dk O.k a := fun σ d hd s hs => by
    obtain ⟨u, hu, hue⟩ := hcap.arcs σ d hd
    rw [← hHy σ d (hDj d hd) s (half_sub hs), ← hue]
    exact h74 s hs u hu
  refine fun s hs => ⟨(hdom s hs).1, (hdom s hs).2.1, (hdom s hs).2.2.1, (hdom s hs).2.2.2.1,
      (hdom s hs).2.2.2.2.1,
    (hdom s hs).2.2.2.2.2, fun σ d hd => harcs σ d hd s hs, fun σ d hd => ?_⟩
  -- the equation for `g`, by `persist`
  have hd' : d ∈ Icc ((j * O.n : ℕ) : ℝ) ((j + 2) * O.n : ℕ) := ⟨hd.1, hd.2.trans (by
    exact_mod_cast Nat.mul_le_mul_right _ (by omega))⟩
  have hdn : d + O.n ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ) := by
    have := hDj _ hd'; refine ⟨by linarith [this.1, (Nat.cast_nonneg O.n : (0 : ℝ) ≤ O.n)], ?_⟩
    have h1 := hd.2; push_cast at h1 ⊢
    have : (j : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hj
    nlinarith
  obtain ⟨u₀, hu₀, hu₀e⟩ := hcap.arcs σ d hd'
  have hcφ : ContinuousOn (fun s => O.ψ (φ s)) (ball 0 (1 / 2)) :=
    (B.ψ_diff.continuousOn.comp hφ.continuousOn hφm).mono half_sub
  have hDa'1 : Dk O.k a' ⊆ ball 0 1 := DiskAt.sub1 (O := O) hk ha₀ (ha.trans haa')
  refine persist isOpen_ball (convex_ball _ _) h00 hcφ (((B.v_diff 0).continuousOn.comp
      hφ.continuousOn hφm).mono half_sub)
    (n := O.n) (fun s hs => B.F_α (hmS s hs)) (U := fun s => ϖs (φ s) '' Dk O.k a)
    (g := fun s => gOf O.k (ϖs (φ s)) (Is (φ s)) a₀) (fun s hs => (hdom s hs).2.1)
        (fun s hs => (hdom s hs).2.2.2.1)
    (fun s hs => (hdom s hs).2.2.2.2.1) (fun s hs z hz l hl hln => ?_)
    (y₁ := fun s => O.y σ d (φ s)) (y₂ := fun s => O.y σ (d + O.n) (φ s))
    (((B.y_diff σ _ hdn).continuousOn.comp hφ.continuousOn hφm).mono half_sub)
    (fun s hs => B.y_back σ d (φ s) (hmS s hs) (hDj d hd').1 (by have := hdn.2; linarith))
    (Γ := fun p => H.H p.1 (ϖs (φ 0) ((clamp p.2 : ℂ) * u₀))) ?_ (fun s hs t => h74 s hs _
        (clamp_smul_mem hu₀ t))
    (fun s hs => by simp only [clamp_zero, Complex.ofReal_zero, zero_mul]; rw
        [hD0.zero]; exact hHα s (half_sub hs))
    (fun s hs => by simp only [clamp_one, Complex.ofReal_one,
          one_mul]; rw [hu₀e]; exact hHy σ d (hDj d hd') s (half_sub hs))
    (hcap.eqn σ d hd) s hs
  · obtain ⟨u, hu, rfl⟩ := hz
    exact (hdisk s hs).avoid u (DiskAt.sub (O := O) ha hk hu) l hl hln
  · have h1 : ContinuousOn (fun p : ℂ × ℝ => (p.1, ϖs (φ 0) ((clamp p.2 : ℂ) * u₀)))
      (ball 0 (1 / 2) ×ˢ univ) := by
      refine continuousOn_fst.prodMk (hD0.diff.continuousOn.comp_continuous (by fun_prop)
          fun p => ?_).continuousOn
      exact hDa'1 (clamp_smul_mem hu₀ p.2)
    exact H.cont.comp h1 fun p hp => ⟨half_sub hp.1, trivial⟩

/--
**The marks stay outside** [Jas26b, p. 60]: by the inverse inclusion of (7.4) (hypothesis `h74'`),
for a motion that also
carries the marks. -/
theorem step_marks {O : Obj} {N M : ℕ} {φ : ℂ → ℂ} {H : Motion} (hH : Carries O N M φ H)
    {ϖs : ℂ → ℂ → ℂ} {a a' : ℝ}
    (h74' :
      ∀ s ∈ ball (0 : ℂ) (1 / 2),
        ∀ u ∈ Dk O.k a', (H.H s).symm (ϖs (φ s) u) ∈ ϖs (φ 0) '' Dk O.k a)
    (h122 : ∀ u ∈ Dk O.k a, ∀ j : Fin M, ϖs (φ 0) u ≠ O.z (j + 1) (φ 0)) :
    ∀ s ∈ ball (0 : ℂ) (1 / 2),
      ∀ u ∈ Dk O.k a', ∀ j : Fin M, ϖs (φ s) u ≠ O.z (j + 1) (φ s) :=
  by
  intro s hs u hu j h
  obtain ⟨u', hu', he⟩ := h74' s hs u hu
  have h1 := hH (.z j) s (half_sub hs)
  simp only [Lab.val] at h1
  rw [h, ← h1, Homeomorph.symm_apply_apply] at he
  exact h122 u' hu' j he

/-! ## 9. Round disks over a step (Lemma 12.4, small `k`) -/

/-- Koebe's growth theorem on a disk `D(a, r)` -/
lemma koebe_ball {g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball a r)) (hi : InjOn g (ball a r)) {z : ℂ}
    (hz : ‖z - a‖ < r) : ‖g z - g a‖ ≤ ‖deriv g a‖ * ‖z - a‖ / (1 - ‖z - a‖ / r) ^ 2 :=
  by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ∀ w ∈ ball (0 : ℂ) 1, a + r * w ∈ ball a r := fun w hw =>
    by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (by simpa using hw)
  have hgd : HasDerivAt g (deriv g a) a :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → ℂ, φ = fun w => g (a + r * w) := ⟨_, rfl⟩
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := hφdef ▸ hg.comp (by fun_prop) hm
  have hφi : InjOn φ (ball 0 1) := fun u hu v hv h =>
    by
    simp only [hφdef] at h
    exact mul_left_cancel₀ hr' (add_left_cancel (hi (hm u hu) (hm v hv) h))
  have hφ0 : deriv φ 0 = r * deriv g a :=
    by
    have h3 : HasDerivAt (fun w : ℂ => a + r * w) (r * 1) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add a
    have h2 := HasDerivAt.comp_of_eq (x := (0 : ℂ)) hgd h3 (by simp)
    rw [hφdef]; exact h2.deriv.trans (by ring)
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = (z - a) / r := ⟨_, rfl⟩
  have hw : ‖w‖ = ‖z - a‖ / r := by
    rw [hwdef, norm_div, norm_real, Real.norm_of_nonneg hr.le]
  have hw1 : ‖w‖ < 1 := by rw [hw, div_lt_one hr]; exact hz
  have hgr := MLC.Koebe.growth hφ hφi hw1
  have e1 : φ w = g z := by rw [hφdef, hwdef]; dsimp only; congr 1; rw [mul_div_cancel₀ _ hr']; ring
  have e2 : φ 0 = g a := by rw [hφdef]; simp
  rw [e1, e2, hφ0, hw, norm_mul, norm_real, Real.norm_of_nonneg hr.le] at hgr
  calc
    ‖g z - g a‖ ≤ r * ‖deriv g a‖ * (‖z - a‖ / r) / (1 - ‖z - a‖ / r) ^ 2 := hgr
    _ = ‖deriv g a‖ * ‖z - a‖ / (1 - ‖z - a‖ / r) ^ 2 := by
      rw [mul_assoc, mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hr.ne']

/--
**The round disk at one parameter** [Jas26b, p. 60]: `r` is the least distance from `α` to the
marks `z_1, …, z_{M}`,
`M ≥ n`, and `g` is a branch of `F⁻¹` on `D(α, r)` that fixes `α`; with (7.1), `|F'(α)|⁻¹ ≤ 1 - 2y`.
-/
structure RoundAt (O : Obj) (μ : ℂ) (M : ℕ) (r : ℝ) (g : ℂ → ℂ) (y : ℝ) : Prop where
  pos : 0 < r
  le : ∀ i, 1 ≤ i → i ≤ M → r ≤ ‖O.z i μ - O.α μ‖
  eq : ∃ i, 1 ≤ i ∧ i ≤ M ∧ r = ‖O.z i μ - O.α μ‖
  nM : O.n ≤ M
  diff : DifferentiableOn ℂ g (ball (O.α μ) r)
  fix : g (O.α μ) = O.α μ
  inv : ∀ z ∈ ball (O.α μ) r, O.F μ (g z) = z
  eq71 : ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - 2 * y

namespace RoundAt
variable {O : Obj} {μ : ℂ} {M : ℕ} {r : ℝ} {g : ℂ → ℂ} {y : ℝ} (R : RoundAt O μ M r g y)
include R

lemma avoid : ∀ z ∈ ball (O.α μ) r, ∀ l, 1 ≤ l → l ≤ O.n → z ≠ O.z l μ := fun z hz l hl hln h => by
  have := R.le l hl (hln.trans R.nM)
  rw [mem_ball_iff_norm, h] at hz; linarith

lemma contract (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    ∀ z, ‖z - O.α μ‖ ≤ y / 4 * r → ‖g z - O.α μ‖ ≤ (1 - y) * ‖z - O.α μ‖ :=
  round_contract R.pos R.diff R.fix R.inv hy0 hy R.eq71

/-- the round disk `D(α, x r)`, `x ≤ y/4`, is a domain for the capture -/
lemma domain (hy0 : 0 < y) (hy : y ≤ 1 / 2) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ y / 4) :
    O.α μ ∈ ball (O.α μ) (x * r) ∧
      ContinuousOn g (ball (O.α μ) (x * r)) ∧
        MapsTo g (ball (O.α μ) (x * r)) (ball (O.α μ) (x * r)) ∧
          (∀ z ∈ ball (O.α μ) (x * r), O.F μ (g z) = z) ∧
            g (O.α μ) = O.α μ ∧
              ∀ z ∈ ball (O.α μ) (x * r), Tendsto (fun m => g^[m] z) atTop (𝓝 (O.α μ)) :=
  by
  have hr := R.pos
  have hx1 : x < 1 := by linarith
  have hsub : ball (O.α μ) (x * r) ⊆ ball (O.α μ) r := ball_subset_ball (by nlinarith)
  have hc := R.contract hy0.le hy
  have hle : ∀ z ∈ ball (O.α μ) (x * r), ‖z - O.α μ‖ ≤ y / 4 * r := fun z hz => by
    rw [mem_ball_iff_norm] at hz; nlinarith
  refine
    ⟨mem_ball_self (by positivity), R.diff.continuousOn.mono hsub, fun z hz => ?_,
      fun z hz => R.inv z (hsub hz), R.fix, fun z hz => ?_⟩
  · have h1 := hc z (hle z hz)
    rw [mem_ball_iff_norm] at hz ⊢
    calc
      ‖g z - O.α μ‖ ≤ (1 - y) * ‖z - O.α μ‖ := h1
      _ ≤ 1 * ‖z - O.α μ‖ := by gcongr; linarith
      _ < x * r := by rwa [one_mul]
  · have h2 := iter_contract (α := O.α μ) (by linarith) (by linarith) hc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => h2 m z (hle z hz)) ?_
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - y)
            (by linarith)).mul_const
        ‖z - O.α μ‖

/-- the same branch serves a smaller radius, formed with more marks -/
lemma mono {M' : ℕ} {r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (hM : M ≤ M')
    (hle : ∀ i, 1 ≤ i → i ≤ M' → r' ≤ ‖O.z i μ - O.α μ‖)
    (heq : ∃ i, 1 ≤ i ∧ i ≤ M' ∧ r' = ‖O.z i μ - O.α μ‖) : RoundAt O μ M' r' g y :=
  ⟨hr', hle, heq, R.nM.trans hM, R.diff.mono (ball_subset_ball hrr), R.fix, fun z hz =>
    R.inv z (ball_subset_ball hrr hz), R.eq71⟩

end RoundAt

/--
capture by round disks: shrinking the radius from `x r` to `x' r` takes `m` turns if `(1 - y)^m x
≤ x'`
-/
theorem round_shrink {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {μ : ℂ}
    (hμ : μ ∈ Dm) {M : ℕ} {r : ℝ} {g : ℂ → ℂ} {y x x' : ℝ} (R : RoundAt O μ M r g y)
    (hy0 : 0 < y) (hy : y ≤ 1 / 2) (hx0 : 0 < x') (hx : x ≤ y / 4) (hxx : x' ≤ x) {j m : ℕ}
    (hjm : j + m ≤ N) (hm : (1 - y) ^ m * x ≤ x')
    (hcap :
      Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) (ball (O.α μ) (x * r)) j g) :
    Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) (ball (O.α μ) (x' * r)) (j + m) g :=
  by
  have hr := R.pos
  have hdom := R.domain hy0 hy hx0 (hxx.trans hx)
  have hc := R.contract hy0.le hy
  have h2 := iter_contract (α := O.α μ) (by linarith) (by linarith) hc
  refine
    hcap.shrink (B.raysAt hμ hN) le_rfl hjm (ball_subset_ball (by nlinarith)) hdom.1
      hdom.2.2.1 fun z hz => ?_
  rw [mem_ball_iff_norm] at hz ⊢
  have h3 := h2 m z (by nlinarith)
  calc
    ‖g^[m] z - O.α μ‖ ≤ (1 - y) ^ m * ‖z - O.α μ‖ := h3
    _ < (1 - y) ^ m * (x * r) :=
      by
      have : 0 < (1 - y) ^ m := pow_pos (by linarith) m
      gcongr
    _ ≤ x' * r := by nlinarith

/--
**Lemma 12.4, a step, small `k`** [Jas26b, p. 60]: if the arcs lie within `x^E r` of `α` at the
start of a step, they lie
within `x r` on its half disk, by (2.8) for the ratios `(y - α)/(z_i - α)`, which omit `0` and `1`
by the heights; and the
equation for `g` persists along the radial paths. `E` is the exponent of `half_disk_small`.
-/
theorem step_small {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (_hN : 1 ≤ N)
    {E : ℝ}
    (hE :
      ∀ q : ℂ → ℂ,
        DifferentiableOn ℂ q (ball 0 1) →
          (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1) →
            ∀ x : ℝ,
              0 < x →
                x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E → ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm) {M : ℕ}
    (hM : M + (N + 2) * O.n ≤ 4 * N * O.n)
    (hzα : ∀ s ∈ ball (0 : ℂ) 1, ∀ i, 1 ≤ i → i ≤ M → O.z i (φ s) ≠ O.α (φ s))
    {r : ℂ → ℝ} {g : ℂ → ℂ → ℂ} {y x : ℝ}
    (hround : ∀ s ∈ ball (0 : ℂ) (1 / 2), RoundAt O (φ s) M (r (φ s)) (g (φ s)) y)
    (hy0 : 0 < y) (hy : y ≤ 1 / 2) (hx0 : 0 < x) (hx : x ≤ y / 4) {j : ℕ} (hj : j ≤ N)
    (hcap :
      Captures (O.F (φ 0)) O.n (O.α (φ 0)) (fun σ d => O.y σ d (φ 0))
        (ball (O.α (φ 0)) (x ^ E * r (φ 0))) j (g (φ 0))) :
    ∀ s ∈ ball (0 : ℂ) (1 / 2),
      Captures (O.F (φ s)) O.n (O.α (φ s)) (fun σ d => O.y σ d (φ s))
        (ball (O.α (φ s)) (x * r (φ s))) j (g (φ s)) :=
  by
  have hn := B.n_pos
  have hmS : ∀ s ∈ ball (0 : ℂ) (1 / 2), φ s ∈ Dm := fun s hs => hφm s (half_sub hs)
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hdom := fun s hs => (hround s hs).domain hy0 hy hx0 hx
  have hDj :
    ∀ d ∈ Icc ((j * O.n : ℕ) : ℝ) ((j + 2) * O.n : ℕ),
      d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ) :=
    fun d hd =>
    by
    refine ⟨le_trans (Nat.cast_nonneg _) hd.1, hd.2.trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  have hx3 : x ≤ 1 / 3 := by
    linarith
      -- the arcs stay within `x r`, by (2.8)
  have harcs :
    ∀ σ,
      ∀ d ∈ Icc ((j * O.n : ℕ) : ℝ) ((j + 2) * O.n : ℕ),
        ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖O.y σ d (φ s) - O.α (φ s)‖ < x * r (φ s) :=
    fun σ d hd s hs =>
    by
    obtain ⟨i, hi1, hiM, hie⟩ := (hround s hs).eq
    have hd' := hDj d hd
    set q : ℂ → ℂ := fun t =>
      (O.y σ d (φ t) - O.α (φ t)) / (O.z i (φ t) - O.α (φ t)) with hq
    have hden : ∀ t ∈ ball (0 : ℂ) 1, O.z i (φ t) - O.α (φ t) ≠ 0 := fun t ht =>
      sub_ne_zero.2 (hzα t ht i hi1 hiM)
    have hqd : DifferentiableOn ℂ q (ball 0 1) :=
      ((((B.y_diff σ d hd').comp hφ hφm).sub ((B.v_diff 0).comp hφ hφm))).div
        (((B.z_diff i).comp hφ hφm).sub ((B.v_diff 0).comp hφ hφm)) hden
    have hq01 : ∀ t ∈ ball (0 : ℂ) 1, q t ≠ 0 ∧ q t ≠ 1 := fun t ht =>
      by
      refine
        ⟨div_ne_zero (sub_ne_zero.2 (B.y_ne_v hd' (hφm t ht) 0)) (hden t ht), fun h =>
          ?_⟩
      rw [hq, div_eq_one_iff_eq (hden t ht), sub_left_inj] at h
      exact B.y_ne_z hd' (hφm t ht) (j := i) (by omega) h
    have hq0 : ‖q 0‖ ≤ x ^ E :=
      by
      obtain ⟨i0, -, -, -⟩ := (hround 0 h00).eq
      have h1 := hcap.arcs σ d hd
      rw [mem_ball_iff_norm] at h1
      have h2 := (hround 0 h00).le i hi1 hiM
      have h3 : 0 < ‖O.z i (φ 0) - O.α (φ 0)‖ := norm_pos_iff.2 (hden 0 zero_D)
      rw [hq]; dsimp only; rw [norm_div, div_le_iff₀ h3]
      have : 0 ≤ x ^ E := Real.rpow_nonneg hx0.le E
      nlinarith
    have h4 := hE q hqd hq01 x hx0 hx3 hq0 s hs
    have h5 : 0 < ‖O.z i (φ s) - O.α (φ s)‖ := norm_pos_iff.2 (hden s (half_sub hs))
    rw [hq] at h4; dsimp only at h4; rw [norm_div, div_lt_iff₀ h5] at h4
    rw [hie]; exact h4
  refine fun s hs =>
    ⟨(hdom s hs).1, (hdom s hs).2.1, (hdom s hs).2.2.1, (hdom s hs).2.2.2.1,
      (hdom s hs).2.2.2.2.1, (hdom s hs).2.2.2.2.2, fun σ d hd =>
      mem_ball_iff_norm.2 (harcs σ d hd s hs), fun σ d hd => ?_⟩
  have hd' : d ∈ Icc ((j * O.n : ℕ) : ℝ) ((j + 2) * O.n : ℕ) :=
    ⟨hd.1, hd.2.trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))⟩
  have hdn : d + O.n ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ) :=
    by
    have := hDj _ hd';
    refine ⟨by linarith [this.1, (Nat.cast_nonneg O.n : (0 : ℝ) ≤ O.n)], ?_⟩
    have h1 := hd.2; push_cast at h1 ⊢
    have : (j : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hj
    nlinarith
  have hcφ : ContinuousOn (fun s => O.ψ (φ s)) (ball 0 (1 / 2)) :=
    (B.ψ_diff.continuousOn.comp hφ.continuousOn hφm).mono half_sub
  have hαc : ContinuousOn (fun s => O.α (φ s)) (ball 0 (1 / 2)) :=
    (((B.v_diff 0).continuousOn.comp hφ.continuousOn hφm).mono half_sub)
  have hyc : ContinuousOn (fun s => O.y σ d (φ s)) (ball 0 (1 / 2)) :=
    (((B.y_diff σ d (hDj d hd')).continuousOn.comp hφ.continuousOn hφm).mono half_sub)
  refine
    persist isOpen_ball (convex_ball _ _) h00 hcφ hαc (n := O.n)
      (fun s hs => B.F_α (hmS s hs)) (U := fun s => ball (O.α (φ s)) (r (φ s))) (g :=
      fun s => g (φ s)) (fun s hs => (hround s hs).diff.continuousOn)
      (fun s hs => (hround s hs).inv) (fun s hs => (hround s hs).fix)
      (fun s hs => (hround s hs).avoid) (y₁ := fun s => O.y σ d (φ s)) (y₂ := fun s =>
      O.y σ (d + O.n) (φ s))
      (((B.y_diff σ _ hdn).continuousOn.comp hφ.continuousOn hφm).mono half_sub)
      (fun s hs =>
        B.y_back σ d (φ s) (hmS s hs) (hDj d hd').1 (by have := hdn.2; linarith))
      (Γ := fun p => O.α (φ p.1) + (clamp p.2 : ℂ) * (O.y σ d (φ p.1) - O.α (φ p.1)))
      ?_ (fun s hs t => ?_) (fun s hs => by simp) (fun s hs => by simp)
      (hcap.eqn σ d hd) s hs
  · have hf :
      MapsTo Prod.fst (ball (0 : ℂ) (1 / 2) ×ˢ (univ : Set ℝ)) (ball 0 (1 / 2)) :=
      fun p hp => hp.1
    exact
      (hαc.comp continuousOn_fst hf).add
        ((continuous_ofReal.comp
              (continuous_clamp.comp continuous_snd)).continuousOn.mul
          ((hyc.comp continuousOn_fst hf).sub (hαc.comp continuousOn_fst hf)))
  · have h1 := harcs σ d hd' s hs
    have hr := (hround s hs).pos
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (clamp_mem t).1]
    calc
      clamp t * ‖O.y σ d (φ s) - O.α (φ s)‖ ≤ 1 * ‖O.y σ d (φ s) - O.α (φ s)‖ := by
        gcongr; exact (clamp_mem t).2
      _ < x * r (φ s) := by rwa [one_mul]
      _ ≤ r (φ s) := by nlinarith

/-! ## 10. The end of a step and the start at the center -/

/--
**Large `k`, the end of a step** [Jas26b, p. 60]: capture by `π(𝔻_a)` gives capture by `π(𝔻_{a'})`
after `m` more turns,
`m ≥ 4a'/(c₈δ²)`, "since multiplication by `1 - c₈δ²/(2k)` that many times takes `𝔻_a` into
`𝔻_{a'}`" (`capture_turns`).
-/
theorem disk_shrink {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {μ : ℂ}
    (hμ : μ ∈ Dm) {ϖ Iv : ℂ → ℂ} {a₀ a a' c₈ δ : ℝ} (hc₈ : 0 < c₈) (hδ : 0 < δ)
    (hy : c₈ * δ ^ 2 / (2 * O.k) ≤ 1) (P : DiskAt O μ ϖ Iv a₀ (1 - c₈ * δ ^ 2 / (2 * O.k)))
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (haa' : a ≤ a') (ha'k : a' ≤ O.k / 2) {j m : ℕ}
    (hjm : j + m ≤ N) (hm : 4 * a' / (c₈ * δ ^ 2) ≤ m)
    (hcap :
      Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) (ϖ '' Dk O.k a) j
        (gOf O.k ϖ Iv a₀)) :
    Captures (O.F μ) O.n (O.α μ) (fun σ d => O.y σ d μ) (ϖ '' Dk O.k a') (j + m)
      (gOf O.k ϖ Iv a₀) :=
  by
  have hk : 0 < O.k := by have := B.two_le; omega
  have hk' : (0 : ℝ) < O.k := by exact_mod_cast hk
  have hq0 : 0 ≤ 1 - c₈ * δ ^ 2 / (2 * O.k) := by linarith
  have hpos : 0 < c₈ * δ ^ 2 / (2 * O.k) := by positivity
  have hq1 : 1 - c₈ * δ ^ 2 / (2 * O.k) < 1 := by linarith
  have ha'k' : a' < O.k := by linarith
  have hdom := P.domain hq0 hq1 ha₀ (ha.trans haa') ha'k'
  have hct :=
    MLC.LoopLength.capture_turns hc₈ hδ hy hk' (ha₀.trans ha) (ha₀.trans (ha.trans haa'))
      ha'k (g := Iv)
      (fun u hu => P.contr u (DiskAt.sub (O := O) ha hk (by
        rw [Dk, mem_ball_zero_iff]
        exact hu))) hm
  refine
    hcap.shrink (B.raysAt hμ hN) le_rfl hjm
      (image_mono
        (ball_subset_ball
          (by
            have : a / O.k ≤ a' / O.k := div_le_div_of_nonneg_right haa' hk'.le
            linarith)))
      hdom.1 hdom.2.2.1 ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [(P.I_iter hq0 hq1.le ha hk m hu).2.2]
  refine ⟨_, ?_, rfl⟩
  rw [Dk, mem_ball_zero_iff]
  exact hct u (by rw [Dk, mem_ball_zero_iff] at hu; exact hu)

/-- **Large `k`, the start at the center** [Jas26b, p. 60]: "At `c_H` the domain `π(𝔻_{a'})`
captures the sides at turn
`⌈2L² + C₁₇√L + C₁₇a'⌉`, by Proposition 11.3(b), Lemma 11.2(b) and the injectivity of `π` on
`𝔻_{a'}`." Here `u σ d` are the
lifts of the rays to the based disk at the center (Section 11.2), `T₁ = 2L² + C₁₇√L + C₁₇a'`;
`h113` is Proposition 11.3(b) and
`h112` is Lemma 11.2(b). -/
theorem center_large {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (_h0 : (0 : ℂ) ∈ Dm)
    {ϖ Iv : ℂ → ℂ} {a₀ q a' : ℝ}
    (P : DiskAt O 0 ϖ Iv a₀ q) (hq0 : 0 ≤ q) (hq1 : q < 1) (ha₀ : 0 ≤ a₀) (ha' : a₀ ≤ a')
        (ha'k : a' < O.k)
    {u : Bool → ℝ → ℂ} (hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ϖ (u σ d) = O.y σ d 0)
        {T₁ : ℝ}
    (h113 : ∀ σ d, O.n * T₁ ≤ d → u σ d ∈ Dk O.k a') (h112 : ∀ σ d, O.n * T₁ ≤ d → u σ (d + O.n) =
        Iv (u σ d))
    (hT : ⌈T₁⌉₊ ≤ N) :
    Captures (O.F 0) O.n (O.α 0) (fun σ d => O.y σ d 0) (ϖ '' Dk O.k a') ⌈T₁⌉₊ (gOf O.k ϖ Iv a₀)
        := by
  have hn := B.n_pos
  have hk : 0 < O.k := by have := B.two_le; omega
  have hdom := P.domain hq0 hq1 ha₀ ha' ha'k
  have hn0 : (0 : ℝ) ≤ O.n := Nat.cast_nonneg _
  have hDj : ∀ d ∈ Icc ((⌈T₁⌉₊ * O.n : ℕ) : ℝ) ((⌈T₁⌉₊ + 2) * O.n : ℕ), d ∈ Icc (0 : ℝ) ((N + 2)
      * O.n : ℕ) := fun d hd => by
    refine ⟨le_trans (Nat.cast_nonneg _) hd.1, hd.2.trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  have hT1 : ∀ d ∈ Icc ((⌈T₁⌉₊ * O.n : ℕ) : ℝ) ((⌈T₁⌉₊ + 2) * O.n : ℕ), O.n * T₁ ≤ d :=
      fun d hd => by
    have h1 := hd.1; push_cast at h1
    have := Nat.le_ceil T₁
    nlinarith
  refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1, hdom.2.2.2.2.1, hdom.2.2.2.2.2,
      fun σ d hd => ?_, fun σ d hd => ?_⟩
  · exact ⟨u σ d, h113 σ d (hT1 d hd), hlift σ d (hDj d hd)⟩
  · have hd' : d ∈ Icc ((⌈T₁⌉₊ * O.n : ℕ) : ℝ) ((⌈T₁⌉₊ + 2) * O.n : ℕ) := ⟨hd.1, hd.2.trans (by
      exact_mod_cast Nat.mul_le_mul_right _ (by omega))⟩
    have hdn : d + O.n ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ) := by
      have := hDj _ hd'; refine ⟨by linarith [this.1], ?_⟩
      have h1 := hd.2; push_cast at h1 ⊢
      have : (⌈T₁⌉₊ : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hT
      nlinarith
    rw [← hlift σ d (hDj d hd'), P.g_pi (DiskAt.sub (O := O) ha' hk (h113 σ d (hT1 d hd'))),
      ← h112 σ d (hT1 d hd'), hlift σ _ hdn]

/-- **Small `k`, the start at the center** [Jas26b, p. 61]: "a small absolute disk about `0` in
the based disk embeds at the
center, by Lemma 6.9(d), and Koebe's theorem gives `|π(u) - α| ≤ C|u|s` near `0`, since the image
misses `z_1, …, z_n`. So
Proposition 11.3(c) gives capture by `D(α, x' s)` after at most `2L² + C√L + Ck log(2/x')` turns,
using the radial path in the
disk for the equation for `g`." Here `ρ₀` is the radius of Lemma 6.9(d), `Iv` the inverse lift at
the center on `D(0, ρ₀)`,
`h113` Proposition 11.3(c) with `x'' = ρ₀ X/32`, `h112` Lemma 11.2(b). -/
theorem center_small {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (_h0 : (0 : ℂ) ∈ Dm)
    {ϖ Iv : ℂ → ℂ} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (hϖ : DifferentiableOn ℂ ϖ (ball 0 1)) (hϖ0 : ϖ 0 = O.α 0)
        (h69 : InjOn ϖ (ball 0 ρ₀))
    (hϖz : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ l, 1 ≤ l → l ≤ O.n → ϖ u ≠ O.z l 0)
    (hIc : ContinuousOn Iv (ball 0 ρ₀)) (hIm : MapsTo Iv (ball 0 ρ₀) (ball 0 1)) (hI0 : Iv 0 = 0)
    (hIe : ∀ u ∈ ball (0 : ℂ) ρ₀, O.F 0 (ϖ (Iv u)) = ϖ u)
    {r : ℝ} {g : ℂ → ℂ} {y X : ℝ} (R : RoundAt O 0 O.n r g y) (hy0 : 0 < y) (hy : y ≤ 1 / 2)
        (hX0 : 0 < X) (hX : X ≤ y / 4)
    {u : Bool → ℝ → ℂ} (hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ϖ (u σ d) = O.y σ d 0)
        {T₁ : ℝ}
    (h113 : ∀ σ d, O.n * T₁ ≤ d → ‖u σ d‖ ≤ ρ₀ * X / 32) (h112 : ∀ σ d, O.n * T₁ ≤ d → u σ (d +
        O.n) = Iv (u σ d))
    (hT : ⌈T₁⌉₊ ≤ N) :
    Captures (O.F 0) O.n (O.α 0) (fun σ d => O.y σ d 0) (ball (O.α 0) (X * r)) ⌈T₁⌉₊ g := by
  have hn := B.n_pos
  have hdom := R.domain hy0 hy hX0 hX
  have hr := R.pos
  have hX1 : X ≤ 1 / 8 := by linarith
  -- Koebe: `|π(u) - α| ≤ 16 r |u| / ρ₀` for `|u| ≤ ρ₀/2`
  have hsub : ball (0 : ℂ) ρ₀ ⊆ ball 0 1 := ball_subset_ball hρ₁
  have hd0 : ‖deriv ϖ 0‖ ≤ 4 * r / ρ₀ := by
    have hq := MLC.Cusp.quarter' hρ₀ (hϖ.mono hsub) h69
    obtain ⟨i, hi1, hin, hie⟩ := R.eq
    have h1 : O.z i 0 ∉ ball (ϖ 0) (ρ₀ * ‖deriv ϖ 0‖ / 4) := fun h => by
      obtain ⟨v, hv, hve⟩ := hq h
      exact hϖz v hv i hi1 hin hve
    rw [mem_ball_iff_norm, not_lt, hϖ0, ← hie] at h1
    rw [le_div_iff₀ hρ₀]; linarith
  have hkb : ∀ v : ℂ, ‖v‖ ≤ ρ₀ / 2 → ‖ϖ v - O.α 0‖ ≤ 16 * r / ρ₀ * ‖v‖ := fun v hv => by
    have h1 := koebe_ball hρ₀ (hϖ.mono hsub) h69 (z := v) (a := 0) (by rw [sub_zero]; linarith)
    rw [sub_zero, hϖ0] at h1
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ (1 - ‖v‖ / ρ₀) ^ 2 := by
      have : ‖v‖ / ρ₀ ≤ 1 / 2 := by rw [div_le_iff₀ hρ₀]; linarith
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
    calc ‖ϖ v - O.α 0‖ ≤ ‖deriv ϖ 0‖ * ‖v‖ / (1 - ‖v‖ / ρ₀) ^ 2 := h1
      _ ≤ (4 * r / ρ₀) * ‖v‖ / (1 / 2) ^ 2 := by gcongr
      _ = 16 * r / ρ₀ * ‖v‖ := by ring
  -- the points `u σ d` with `d ≥ n T₁` lie in the small disk and project into `D(α, X r / 2)`
  have hsmall : ∀ σ d, O.n * T₁ ≤ d → ∀ t ∈ Icc (0 : ℝ) 1, ‖ϖ ((t : ℂ) * u σ d) - O.α 0‖ ≤ X * r /
      2 ∧
      (t : ℂ) * u σ d ∈ ball (0 : ℂ) ρ₀ := fun σ d hd t ht => by
    have h1 := h113 σ d hd
    have h2 : ‖(t : ℂ) * u σ d‖ ≤ ρ₀ * X / 32 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖u σ d‖ ≤ 1 * ‖u σ d‖ := by gcongr; exact ht.2
        _ ≤ _ := by rw [one_mul]; exact h1
    refine ⟨(hkb _ (by nlinarith)).trans ?_, mem_ball_zero_iff.2 (by nlinarith)⟩
    calc 16 * r / ρ₀ * ‖(t : ℂ) * u σ d‖ ≤ 16 * r / ρ₀ * (ρ₀ * X / 32) := by gcongr
      _ = X * r / 2 := by field_simp; ring
  have hDj : ∀ d ∈ Icc ((⌈T₁⌉₊ * O.n : ℕ) : ℝ) ((⌈T₁⌉₊ + 2) * O.n : ℕ), d ∈ Icc (0 : ℝ) ((N + 2)
      * O.n : ℕ) := fun d hd => by
    refine ⟨le_trans (Nat.cast_nonneg _) hd.1, hd.2.trans ?_⟩
    exact_mod_cast Nat.mul_le_mul_right _ (by omega)
  have hT1 : ∀ d ∈ Icc ((⌈T₁⌉₊ * O.n : ℕ) : ℝ) ((⌈T₁⌉₊ + 2) * O.n : ℕ), O.n * T₁ ≤ d :=
      fun d hd => by
    have h1 := hd.1; push_cast at h1
    have := Nat.le_ceil T₁
    have hn0 : (0 : ℝ) ≤ O.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1, hdom.2.2.2.2.1, hdom.2.2.2.2.2,
      fun σ d hd => ?_, fun σ d hd => ?_⟩
  · have h1 := (hsmall σ d (hT1 d hd) 1 ⟨zero_le_one, le_rfl⟩).1
    rw [Complex.ofReal_one, one_mul, hlift σ d (hDj d hd)] at h1
    rw [mem_ball_iff_norm]; nlinarith
  · have hd' : d ∈ Icc ((⌈T₁⌉₊ * O.n : ℕ) : ℝ) ((⌈T₁⌉₊ + 2) * O.n : ℕ) := ⟨hd.1, hd.2.trans (by
      exact_mod_cast Nat.mul_le_mul_right _ (by omega))⟩
    have hdn : d + O.n ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ) := by
      have := hDj _ hd'; refine ⟨by linarith [this.1, (Nat.cast_nonneg O.n : (0 : ℝ) ≤ O.n)], ?_⟩
      have h1 := hd.2; push_cast at h1 ⊢
      have : (⌈T₁⌉₊ : ℝ) + 1 ≤ N + 1 := by exact_mod_cast Nat.succ_le_succ hT
      nlinarith
    rw [← hlift σ d (hDj d hd'), ← hlift σ _ hdn, h112 σ d (hT1 d hd')]
    -- the radial path: both `t ↦ π(I(t u))` and `t ↦ g(π(t u))` lift `t ↦ π(t u)` from `α`
    have hsm := hsmall σ d (hT1 d hd')
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, ϖ ((t : ℂ) * u σ d) ∈ ball (O.α 0) r := fun t ht => by
      rw [mem_ball_iff_norm]; nlinarith [(hsm t ht).1]
    have hpath : ContinuousOn (fun t : ℝ => (t : ℂ) * u σ d) (Icc 0 1) := by fun_prop
    have hc1 : ContinuousOn (fun t : ℝ => g (ϖ ((t : ℂ) * u σ d))) (Icc 0 1) :=
      R.diff.continuousOn.comp (hϖ.continuousOn.comp hpath fun t ht => hsub (hsm t ht).2) hin
    have hc2 : ContinuousOn (fun t : ℝ => ϖ (Iv ((t : ℂ) * u σ d))) (Icc 0 1) :=
      hϖ.continuousOn.comp (hIc.comp hpath fun t ht => (hsm t ht).2) fun t ht => hIm (hsm t ht).2
    have := root_uniq (c := fun _ : ℝ => O.ψ 0) isPreconnected_Icc continuousOn_const O.n hc1 hc2
      (fun t ht => by
        change O.F 0 _ = O.F 0 _
        rw [R.inv _ (hin t ht), hIe _ (hsm t ht).2]) (fun t ht l hl hln => by
        change O.F 0 _ ≠ _
        rw [R.inv _ (hin t ht)]; exact R.avoid _ (hin t ht) l hl hln) (a := 0) ⟨le_rfl, zero_le_one⟩
      (by simp only [Complex.ofReal_zero, zero_mul, hI0, hϖ0, R.fix]) ⟨zero_le_one, le_rfl⟩
    simpa using this

/-! ## 11. Steps, (7.4), and the transitions from step to step -/

/-- the set `Π` of [Jas26b, 7.1] (as `MLC.Moving.Pi`) -/
noncomputable def Pi (c₈ : ℝ) (ζ : ℂ) (δ : ℝ) : Set ℂ :=
  {μ | ‖μ‖ < 1 ∧ δ / 4 ≤ ‖1 - μ‖} ∪ ball ζ (c₈ * δ ^ 2)

/--
`H` is a *marked motion* over the step `φ` [Jas26b, 7.2] (as `MLC.Moving.Sat.MarkedOver`) -/
def Marked (O : Obj) (φ : ℂ → ℂ) (H : Motion) : Prop :=
  (∀ i, ∀ s ∈ ball (0 : ℂ) 1, H.H s (O.v i (φ 0)) = O.v i (φ s)) ∧
    ∀ s ∈ ball (0 : ℂ) 1, ∀ x ∈ O.W (φ 0), H.H s x ∈ O.W (φ s)

lemma Carries.marked {O : Obj} {N M : ℕ} {φ : ℂ → ℂ} {H : Motion} (h : Carries O N M φ H) :
    Marked O φ H :=
  ⟨fun i s hs => h (.v i) s hs, fun s hs x hx =>
    by
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, (h (.w i) s hs).symm⟩⟩

/--
the steps of [Jas26b, 7.2] (as `MLC.Moving.IsStep`, with `Dm` for `Sat.Dom K`): holomorphic maps
of the disk into
`Dm ∖ {0}`, and the initial step `φ(s) = r_* s` -/
def IsStep (Dm : Set ℂ) (rs : ℝ) (φ : ℂ → ℂ) : Prop :=
  (DifferentiableOn ℂ φ (ball 0 1) ∧ ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm ∧ φ s ≠ 0) ∨
    φ = fun s => (rs : ℂ) * s

/--
**(7.4)**, NEW, PROVED where used (`Transport.obj_eq74`): [Jas26b, Lemma 7.3(b)] at the vertex
`α`, composed with the lift `h` (`π' ∘ h = H ∘ π`): for every step from
a point of `Π`, every marked motion over it, every `|s₁| ≤ 1/2` and `a ≥ 1`,
`H(π(𝔻_{a'})) ⊂ π'(𝔻_a)` and `H⁻¹(π'(𝔻_{a'})) ⊂ π(𝔻_a)`, `a' = (B_δ a)^{C_E}`.
(`MLC.Moving.Sat.lemma_7_3` states it for the lift
`h`: `h(𝔻_{a'}) ⊂ 𝔻_a` and `h⁻¹(𝔻_{a'}) ⊂ 𝔻_a`.) -/
def Eq74 (O : Obj) (Dm P : Set ℂ) (rs Bδ : ℝ) (CE : ℕ) (πs : ℂ → ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℂ,
    IsStep Dm rs φ →
      φ 0 ∈ P →
        ∀ H : Motion,
          Marked O φ H →
            ∀ s₁ : ℂ,
              ‖s₁‖ ≤ 1 / 2 →
                ∀ a : ℝ,
                  1 ≤ a →
                    (∀ u ∈ Dk O.k ((Bδ * a) ^ CE),
                        H.H s₁ (πs (φ 0) u) ∈ πs (φ s₁) '' Dk O.k a) ∧
                      ∀ u ∈ Dk O.k ((Bδ * a) ^ CE),
                        (H.H s₁).symm (πs (φ s₁) u) ∈ πs (φ 0) '' Dk O.k a

lemma IsStep.diff {Dm : Set ℂ} {rs : ℝ} {φ : ℂ → ℂ} (h : IsStep Dm rs φ) :
    DifferentiableOn ℂ φ (ball 0 1) :=
  by
  rcases h with h | rfl
  · exact h.1
  · fun_prop

/--
**A transition, large `k`** [Jas26b, p. 60]: capture by `π(𝔻_{a'})` at the start of a step gives
capture by `π(𝔻_{a'})` at
the end of the step, `m ≥ 4a'/(c₈δ²)` turns later. -/
theorem trans_large {O : Obj} {Dm P : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N)
    (hS : Slodkowski) {rs : ℝ} {φ : ℂ → ℂ} (hst : IsStep Dm rs φ)
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm) (hφ0 : φ 0 ∈ P)
    (hhalf : ∀ s ∈ ball (0 : ℂ) (1 / 2), φ s ∈ P) {πs Is : ℂ → ℂ → ℂ} {c₈ δ Bδ : ℝ} {CE : ℕ}
    (hc₈ : 0 < c₈) (hδ : 0 < δ) (hy : c₈ * δ ^ 2 / (2 * O.k) ≤ 1)
    (h73 : ∀ μ ∈ P, DiskAt O μ (πs μ) (Is μ) (Bδ ^ CE) (1 - c₈ * δ ^ 2 / (2 * O.k)))
    (h74 : Eq74 O Dm P rs Bδ CE πs) (hB : 0 ≤ Bδ) {a : ℝ} (ha1 : 1 ≤ a) (haCE : Bδ ^ CE ≤ a)
    (haa : a ≤ (Bδ * a) ^ CE) (ha'k : (Bδ * a) ^ CE ≤ O.k / 2) {s₁ : ℂ}
    (hs₁ : s₁ ∈ ball (0 : ℂ) (1 / 2)) {j m : ℕ} (hjm : j + m ≤ N)
    (hm : 4 * (Bδ * a) ^ CE / (c₈ * δ ^ 2) ≤ m)
    (hcap :
      Captures (O.F (φ 0)) O.n (O.α (φ 0)) (fun σ d => O.y σ d (φ 0))
        (πs (φ 0) '' Dk O.k ((Bδ * a) ^ CE)) j (gOf O.k (πs (φ 0)) (Is (φ 0)) (Bδ ^ CE))) :
    Captures (O.F (φ s₁)) O.n (O.α (φ s₁)) (fun σ d => O.y σ d (φ s₁))
      (πs (φ s₁) '' Dk O.k ((Bδ * a) ^ CE)) (j + m)
      (gOf O.k (πs (φ s₁)) (Is (φ s₁)) (Bδ ^ CE)) :=
  by
  have hk : 0 < O.k := by have := B.two_le; omega
  have hk' : (0 : ℝ) < O.k := by exact_mod_cast hk
  obtain ⟨H, hH⟩ :=
    B.exists_motion hS hst.diff hφm (M := 0) (by have := B.n_pos; nlinarith) (Or.inl rfl)
  have hmk := Carries.marked hH
  have hq0 : 0 ≤ 1 - c₈ * δ ^ 2 / (2 * O.k) := by linarith
  have hpos : 0 < c₈ * δ ^ 2 / (2 * O.k) := by positivity
  have hq1 : 1 - c₈ * δ ^ 2 / (2 * O.k) < 1 := by linarith
  have hCE0 : 0 ≤ Bδ ^ CE := by positivity
  have hak : a < O.k := by linarith
  have h1 :=
    step_large B hN hst.diff hφm hH (ϖs := πs) (Is := Is) hq0 hq1 hCE0 haCE haa hak
      (fun s hs => h73 _ (hhalf s hs))
      (fun s hs u hu =>
        (h74 φ hst hφ0 H hmk s (by rw [mem_ball_zero_iff] at hs; linarith) a ha1).1 u hu)
      (by omega) hcap s₁ hs₁
  exact
    disk_shrink B hN (hφm s₁ (half_sub hs₁)) hc₈ hδ hy (h73 _ (hhalf s₁ hs₁)) hCE0 haCE haa
      ha'k hjm hm h1

/-- the least distance from `α` to the marks `z_1, …, z_M` -/
noncomputable def rad (O : Obj) (M : ℕ) (μ : ℂ) : ℝ := ⨅ i : Fin M, ‖O.z (i + 1) μ - O.α μ‖

lemma rad_le (O : Obj) (M : ℕ) (μ : ℂ) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    rad O M μ ≤ ‖O.z i μ - O.α μ‖ :=
  by
  have :=
    ciInf_le (Set.finite_range fun i : Fin M => ‖O.z (i + 1) μ - O.α μ‖).bddBelow
      ⟨i - 1, by omega⟩
  simp only at this
  rwa [show i - 1 + 1 = i by omega] at this

lemma rad_eq (O : Obj) {M : ℕ} (hM : 1 ≤ M) (μ : ℂ) :
    ∃ i, 1 ≤ i ∧ i ≤ M ∧ rad O M μ = ‖O.z i μ - O.α μ‖ :=
  by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨i, hi⟩ :=
    exists_eq_ciInf_of_finite (f := fun i : Fin M => ‖O.z (i + 1) μ - O.α μ‖)
  exact ⟨i + 1, by omega, by have := i.isLt; omega, hi.symm⟩

lemma rad_pos (O : Obj) {M : ℕ} (hM : 1 ≤ M) {μ : ℂ}
    (h : ∀ i, 1 ≤ i → i ≤ M → O.z i μ ≠ O.α μ) : 0 < rad O M μ :=
  by
  obtain ⟨i, h1, h2, h3⟩ := rad_eq O hM μ
  rw [h3]; exact norm_pos_iff.2 (sub_ne_zero.2 (h i h1 h2))

lemma rad_anti (O : Obj) {M M' : ℕ} (hM : 1 ≤ M) (hMM : M ≤ M') (μ : ℂ) :
    rad O M' μ ≤ rad O M μ :=
  by
  obtain ⟨i, h1, h2, h3⟩ := rad_eq O hM μ
  rw [h3]; exact rad_le O M' μ h1 (h2.trans hMM)

/--
**the round disk exists** at every parameter where the marks `z_1, …, z_M` differ from `α` and
(7.1) holds
-/
lemma exists_round {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) {μ : ℂ} (hμ : μ ∈ Dm)
    {M : ℕ} (hM : O.n ≤ M) (hz : ∀ i, 1 ≤ i → i ≤ M → O.z i μ ≠ O.α μ) {y : ℝ}
    (h71 : ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - 2 * y) :
    ∃ g : ℂ → ℂ, RoundAt O μ M (rad O M μ) g y :=
  by
  have hn := B.n_pos
  have hpos := rad_pos O (by omega) hz
  obtain ⟨g, h1, h2, h3⟩ :=
    round_branch (c := O.ψ μ) (n := O.n) hpos (B.F_α hμ)
      (fun z hz l hl hln h =>
        by
        have := rad_le O M μ hl (hln.trans hM)
        rw [mem_ball_iff_norm, h] at hz; unfold Obj.z at this; linarith)
  exact
    ⟨g, hpos, fun i h1 h2 => rad_le O M μ h1 h2, rad_eq O (by omega) μ, hM, h1, h2, h3, h71⟩

/--
**A transition, small `k`** [Jas26b, pp. 60-61]: capture by `D(α, x^E s)` at the start of a step
gives capture by
`D(α, x^E s)` at the end of the step, `m` turns later, `(1 - y)^m x ≤ x^E`. -/
theorem trans_small {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {E : ℝ}
    (hE :
      ∀ q : ℂ → ℂ,
        DifferentiableOn ℂ q (ball 0 1) →
          (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1) →
            ∀ x : ℝ,
              0 < x → x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E → ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x)
    (hE1 : 1 ≤ E) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dm) {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n)
    (hzα : ∀ s ∈ ball (0 : ℂ) 1, ∀ i, 1 ≤ i → i ≤ M → O.z i (φ s) ≠ O.α (φ s))
    {g : ℂ → ℂ → ℂ} {y x : ℝ}
    (hround : ∀ s ∈ ball (0 : ℂ) (1 / 2), RoundAt O (φ s) M (rad O M (φ s)) (g (φ s)) y)
    (hy0 : 0 < y) (hy : y ≤ 1 / 2) (hx0 : 0 < x) (hx : x ≤ y / 4) {s₁ : ℂ}
    (hs₁ : s₁ ∈ ball (0 : ℂ) (1 / 2)) {j m : ℕ} (hjm : j + m ≤ N)
    (hm : (1 - y) ^ m * x ≤ x ^ E)
    (hcap :
      Captures (O.F (φ 0)) O.n (O.α (φ 0)) (fun σ d => O.y σ d (φ 0))
        (ball (O.α (φ 0)) (x ^ E * rad O M (φ 0))) j (g (φ 0))) :
    Captures (O.F (φ s₁)) O.n (O.α (φ s₁)) (fun σ d => O.y σ d (φ s₁))
      (ball (O.α (φ s₁)) (x ^ E * rad O M (φ s₁))) (j + m) (g (φ s₁)) :=
  by
  have h1 := step_small B hN hE hφ hφm hM hzα hround hy0 hy hx0 hx (by omega) hcap s₁ hs₁
  have hx1 : x ≤ 1 := by linarith
  have hxE : x ^ E ≤ x := by
    calc
      x ^ E ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hE1
      _ = x := Real.rpow_one x
  exact
    round_shrink B hN (hφm s₁ (half_sub hs₁)) (hround s₁ hs₁) hy0 hy
      (Real.rpow_pos_of_pos hx0 E) hx hxE hjm hm h1

/-! ## 12. Chains of steps -/

/--
a chain of `K` steps `φ_0, …, φ_{K-1}`, each starting where the previous one ends: `φ_{i+1}(0) =
φ_i(s_i)`,
`|s_i| < 1/2`, with the start of a further step `φ_K` at its end -/
structure Chain (Dm P : Set ℂ) (rs : ℝ) (K : ℕ) (φ : ℕ → ℂ → ℂ) (sq : ℕ → ℂ) : Prop where
  step : ∀ i, IsStep Dm rs (φ i)
  dom : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, φ i s ∈ Dm
  half : ∀ i, ∀ s ∈ ball (0 : ℂ) (1 / 2), φ i s ∈ P
  sq_mem : ∀ i, sq i ∈ ball (0 : ℂ) (1 / 2)
  link : ∀ i < K, φ (i + 1) 0 = φ i (sq i)

lemma Chain.start {Dm P : Set ℂ} {rs : ℝ} {K : ℕ} {φ : ℕ → ℂ → ℂ} {sq : ℕ → ℂ}
    (C : Chain Dm P rs K φ sq) (i : ℕ) : φ i 0 ∈ P :=
  C.half i 0 (mem_ball_self (by norm_num))

/-- **Lemma 12.4, the chain, large `k`**: `m` turns per step -/
theorem chain_large {O : Obj} {Dm P : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N)
    (hS : Slodkowski) {rs : ℝ} {K : ℕ} {φ : ℕ → ℂ → ℂ} {sq : ℕ → ℂ}
    (C : Chain Dm P rs K φ sq) {πs Is : ℂ → ℂ → ℂ} {c₈ δ Bδ : ℝ} {CE : ℕ} (hc₈ : 0 < c₈)
    (hδ : 0 < δ) (hy : c₈ * δ ^ 2 / (2 * O.k) ≤ 1)
    (h73 : ∀ μ ∈ P, DiskAt O μ (πs μ) (Is μ) (Bδ ^ CE) (1 - c₈ * δ ^ 2 / (2 * O.k)))
    (h74 : Eq74 O Dm P rs Bδ CE πs) (hB : 0 ≤ Bδ) {a : ℝ} (ha1 : 1 ≤ a) (haCE : Bδ ^ CE ≤ a)
    (haa : a ≤ (Bδ * a) ^ CE) (ha'k : (Bδ * a) ^ CE ≤ O.k / 2) {j m : ℕ}
    (hjm : j + K * m ≤ N) (hm : 4 * (Bδ * a) ^ CE / (c₈ * δ ^ 2) ≤ m)
    (hcap :
      Captures (O.F (φ 0 0)) O.n (O.α (φ 0 0)) (fun σ d => O.y σ d (φ 0 0))
        (πs (φ 0 0) '' Dk O.k ((Bδ * a) ^ CE)) j
        (gOf O.k (πs (φ 0 0)) (Is (φ 0 0)) (Bδ ^ CE))) :
    Captures (O.F (φ K 0)) O.n (O.α (φ K 0)) (fun σ d => O.y σ d (φ K 0))
      (πs (φ K 0) '' Dk O.k ((Bδ * a) ^ CE)) (j + K * m)
      (gOf O.k (πs (φ K 0)) (Is (φ K 0)) (Bδ ^ CE)) :=
  by
  have key :
    ∀ i ≤ K,
      Captures (O.F (φ i 0)) O.n (O.α (φ i 0)) (fun σ d => O.y σ d (φ i 0))
        (πs (φ i 0) '' Dk O.k ((Bδ * a) ^ CE)) (j + i * m)
        (gOf O.k (πs (φ i 0)) (Is (φ i 0)) (Bδ ^ CE)) :=
    by
    intro i
    induction i with
    | zero => intro _; simpa using hcap
    | succ i ih =>
      intro hi
      have h1 :=
        trans_large B hN hS (C.step i) (C.dom i) (C.start i) (C.half i) hc₈ hδ hy h73 h74 hB
          ha1 haCE haa ha'k (C.sq_mem i) (j := j + i * m) (m := m) (by nlinarith) hm
          (ih (by omega))
      rw [C.link i (by omega), show j + (i + 1) * m = j + i * m + m by ring]
      exact h1
  exact key K le_rfl

/--
**Lemma 12.4, the chain, small `k`**: the round disks `D(α, x^E s)`, `s` the least distance to
`z_1, …, z_n`, and `m`
turns per step -/
theorem chain_small {O : Obj} {Dm P : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {E : ℝ}
    (hE :
      ∀ q : ℂ → ℂ,
        DifferentiableOn ℂ q (ball 0 1) →
          (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1) →
            ∀ x : ℝ,
              0 < x → x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E → ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x)
    (hE1 : 1 ≤ E) {rs : ℝ} {K : ℕ} {φ : ℕ → ℂ → ℂ} {sq : ℕ → ℂ} (C : Chain Dm P rs K φ sq)
    {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n)
    (hzα : ∀ μ ∈ Dm, ∀ i, 1 ≤ i → i ≤ M → O.z i μ ≠ O.α μ) {g : ℂ → ℂ → ℂ} {y x : ℝ}
    (hround : ∀ μ ∈ P, RoundAt O μ M (rad O M μ) (g μ) y) (hy0 : 0 < y) (hy : y ≤ 1 / 2)
    (hx0 : 0 < x) (hx : x ≤ y / 4) {j m : ℕ} (hjm : j + K * m ≤ N)
    (hm : (1 - y) ^ m * x ≤ x ^ E)
    (hcap :
      Captures (O.F (φ 0 0)) O.n (O.α (φ 0 0)) (fun σ d => O.y σ d (φ 0 0))
        (ball (O.α (φ 0 0)) (x ^ E * rad O M (φ 0 0))) j (g (φ 0 0))) :
    Captures (O.F (φ K 0)) O.n (O.α (φ K 0)) (fun σ d => O.y σ d (φ K 0))
      (ball (O.α (φ K 0)) (x ^ E * rad O M (φ K 0))) (j + K * m) (g (φ K 0)) :=
  by
  have key :
    ∀ i ≤ K,
      Captures (O.F (φ i 0)) O.n (O.α (φ i 0)) (fun σ d => O.y σ d (φ i 0))
        (ball (O.α (φ i 0)) (x ^ E * rad O M (φ i 0))) (j + i * m) (g (φ i 0)) :=
    by
    intro i
    induction i with
    | zero => intro _; simpa using hcap
    | succ i ih =>
      intro hi
      have h1 :=
        trans_small B hN hE hE1 (C.step i).diff (C.dom i) hM
          (fun s hs => hzα _ (C.dom i s hs)) (fun s hs => hround _ (C.half i s hs)) hy0 hy
          hx0 hx (C.sq_mem i) (j := j + i * m) (m := m) (by nlinarith) hm (ih (by omega))
      rw [C.link i (by omega), show j + (i + 1) * m = j + i * m + m by ring]
      exact h1
  exact key K le_rfl

/-! ## 13. The steps along the radius [Jas26b, 12.2] -/

/--
the radii `r_0 = ρ₃`, `r_{i+1} = min (r_i + ρ₃(1 - r_i)/8) (1 - εₛ/16)` of the centers `μ_i = r_i ζ`
-/
noncomputable def rr (ρ₃ εₛ : ℝ) : ℕ → ℝ
  | 0 => ρ₃
  | i + 1 => min (rr ρ₃ εₛ i + ρ₃ * (1 - rr ρ₃ εₛ i) / 8) (1 - εₛ / 16)

lemma rr_bounds {ρ₃ εₛ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1 - εₛ / 16) (hεₛ : 0 < εₛ) (i : ℕ) :
    ρ₃ ≤ rr ρ₃ εₛ i ∧
      rr ρ₃ εₛ i ≤ 1 - εₛ / 16 ∧ 1 - rr ρ₃ εₛ i ≤ max ((1 - ρ₃ / 8) ^ i * (1 - ρ₃)) (εₛ / 16) :=
  by
  induction i with
  | zero => simp [rr, hρ1]
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h4 : 0 ≤ 1 - rr ρ₃ εₛ i := by linarith
    simp only [rr]
    refine ⟨le_min (by nlinarith) hρ1, min_le_right _ _, ?_⟩
    rcases min_cases (rr ρ₃ εₛ i + ρ₃ * (1 - rr ρ₃ εₛ i) / 8) (1 - εₛ / 16) with ⟨h, -⟩ |
        ⟨h, -⟩ <;>
      rw [h]
    · have hq : 0 ≤ 1 - ρ₃ / 8 := by linarith
      have : 1 - (rr ρ₃ εₛ i + ρ₃ * (1 - rr ρ₃ εₛ i) / 8) = (1 - ρ₃ / 8) * (1 - rr ρ₃ εₛ i) :=
        by ring
      rw [this]
      rcases le_max_iff.1 (le_refl (max ((1 - ρ₃ / 8) ^ i * (1 - ρ₃)) (εₛ / 16))) with h5 |
        h5
      · calc
          (1 - ρ₃ / 8) * (1 - rr ρ₃ εₛ i) ≤
              (1 - ρ₃ / 8) * max ((1 - ρ₃ / 8) ^ i * (1 - ρ₃)) (εₛ / 16) :=
            by gcongr
          _ ≤ max ((1 - ρ₃ / 8) ^ (i + 1) * (1 - ρ₃)) (εₛ / 16) :=
            by
            rw [mul_max_of_nonneg _ _ hq]
            refine max_le_max (le_of_eq (by ring)) ?_
            nlinarith
      · calc
          (1 - ρ₃ / 8) * (1 - rr ρ₃ εₛ i) ≤
              (1 - ρ₃ / 8) * max ((1 - ρ₃ / 8) ^ i * (1 - ρ₃)) (εₛ / 16) :=
            by gcongr
          _ ≤ max ((1 - ρ₃ / 8) ^ (i + 1) * (1 - ρ₃)) (εₛ / 16) :=
            by
            rw [mul_max_of_nonneg _ _ hq]
            refine max_le_max (le_of_eq (by ring)) ?_
            nlinarith
    · simp

lemma rr_succ_le {ρ₃ εₛ : ℝ} (i : ℕ) :
    rr ρ₃ εₛ (i + 1) ≤ rr ρ₃ εₛ i + ρ₃ * (1 - rr ρ₃ εₛ i) / 8 :=
  min_le_left _ _

lemma rr_le_succ {ρ₃ εₛ : ℝ} (hρ0 : 0 < ρ₃) (hρ1 : ρ₃ ≤ 1 - εₛ / 16) (hεₛ : 0 < εₛ) (i : ℕ) :
    rr ρ₃ εₛ i ≤ rr ρ₃ εₛ (i + 1) :=
  by
  obtain ⟨h1, h2, -⟩ := rr_bounds hρ0 hρ1 hεₛ i
  exact le_min (by nlinarith) h2

/-- the interior step at `r ζ`: `φ(s) = r ζ + ρ₃(1 - r)s/2` -/
noncomputable def radStep (ζ : ℂ) (ρ₃ r : ℝ) (s : ℂ) : ℂ :=
  (r : ℂ) * ζ + ((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s

/-- the last step `φ_*(s) = μ_* + εₛ s/2` -/
noncomputable def lastStep (ζ : ℂ) (εₛ : ℝ) (s : ℂ) : ℂ :=
  (((1 - εₛ / 16 : ℝ) : ℂ)) * ζ + ((εₛ / 2 : ℝ) : ℂ) * s

/-- the steps: the initial step, `m` interior steps, then the last step -/
noncomputable def steps (ζ : ℂ) (rs ρ₃ εₛ : ℝ) (m : ℕ) (i : ℕ) : ℂ → ℂ :=
  if i = 0 then fun s => (rs : ℂ) * s
  else if i ≤ m then radStep ζ ρ₃ (rr ρ₃ εₛ (i - 1)) else lastStep ζ εₛ

/-- the points `s_i` where the steps end -/
noncomputable def ends (ζ : ℂ) (rs ρ₃ εₛ : ℝ) (m : ℕ) (i : ℕ) : ℂ :=
  if i = 0 then ((ρ₃ / rs : ℝ) : ℂ) * ζ else if i ≤ m then
    (((rr ρ₃ εₛ i - rr ρ₃ εₛ (i - 1)) / (ρ₃ * (1 - rr ρ₃ εₛ (i - 1)) / 2) : ℝ) : ℂ) * ζ else 0

lemma norm_real_mul {t : ℝ} (ht : 0 ≤ t) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ‖(t : ℂ) * ζ‖ = t := by
  rw [norm_mul, hζ, Complex.norm_real, Real.norm_of_nonneg ht, mul_one]

/--
**The steps of Section 12.2** form a chain in `Π` from `0` to `μ_* = (1 - εₛ/16)ζ`, followed by
the last step; there are
`m + 1 ≤ 2 + (8/ρ₃) max 0 (log(16/εₛ))` steps before the last one. -/
theorem radial_chain {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ c₈ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hζδ : δ ≤ ‖1 - ζ‖) {Dm : Set ℂ} {εₛ : ℝ} (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1)
    (hεₛc : εₛ ≤ c₈ * δ ^ 2) (hDm : ball (0 : ℂ) 1 ∪ ball ζ εₛ ⊆ Dm) {rs ρ₃ : ℝ}
    (hrs0 : 0 < rs) (hrs : rs ≤ 1 / 2) (hρ0 : 0 < ρ₃) (hρ : ρ₃ ≤ rs / 4) :
    ∃ m : ℕ,
      (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ∧
        Chain Dm (Pi c₈ ζ δ) rs (m + 1) (steps ζ rs ρ₃ εₛ m) (ends ζ rs ρ₃ εₛ m) ∧
          steps ζ rs ρ₃ εₛ m 0 = (fun s => (rs : ℂ) * s) ∧
            steps ζ rs ρ₃ εₛ m (m + 1) = lastStep ζ εₛ :=
  by
  have hρ1 : ρ₃ ≤ 1 := by linarith
  have hρ8 : ρ₃ ≤ 1 / 8 := by linarith
  have hρε : ρ₃ ≤ 1 - εₛ / 16 := by linarith
  obtain ⟨m, hm1, hm2⟩ := MLC.LoopLength.radial_steps hρ0 hρ1 hεₛ
  have hB := rr_bounds hρ0 hρε hεₛ
  have hrrm : rr ρ₃ εₛ m = 1 - εₛ / 16 :=
    by
    refine le_antisymm (hB m).2.1 ?_
    have := (hB m).2.2
    have : max ((1 - ρ₃ / 8) ^ m * (1 - ρ₃)) (εₛ / 16) ≤ εₛ / 16 := max_le hm1 le_rfl
    linarith
      -- the interior steps
  have hrad :
    ∀ r,
      ρ₃ ≤ r →
        r ≤ 1 - εₛ / 16 →
          (∀ s ∈ ball (0 : ℂ) 1, radStep ζ ρ₃ r s ∈ ball (0 : ℂ) 1 ∧ radStep ζ ρ₃ r s ≠ 0) ∧
            ∀ s ∈ ball (0 : ℂ) (1 / 2), radStep ζ ρ₃ r s ∈ Pi c₈ ζ δ :=
    fun r hr1 hr2 => by
    have hr0 : 0 ≤ r := by linarith
    have hr1' : r < 1 := by linarith
    have hw :
      ∀ s : ℂ, ‖s‖ < 1 → ‖((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ ≤ ρ₃ * (1 - r) / 2 * ‖s‖ :=
      fun s hs => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [mem_ball_zero_iff] at hs
      have h1 := hw s hs
      have h2 : ρ₃ * (1 - r) / 2 * ‖s‖ ≤ ρ₃ * (1 - r) / 2 :=
        by
        have : 0 ≤ ρ₃ * (1 - r) / 2 := by nlinarith
        nlinarith [norm_nonneg s]
      have h3 := norm_real_mul hr0 hζ
      constructor
      · rw [mem_ball_zero_iff, radStep]
        calc
          ‖(r : ℂ) * ζ + ((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ ≤
              ‖(r : ℂ) * ζ‖ + ‖((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ :=
            norm_add_le _ _
          _ < 1 := by rw [h3]; nlinarith
      · intro h0
        rw [radStep] at h0
        have h4 : ‖(r : ℂ) * ζ‖ = ‖((ρ₃ * (1 - r) / 2 : ℝ) : ℂ) * s‖ := by
          rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
        rw [h3] at h4; nlinarith
    · rw [mem_ball_zero_iff] at hs
      have h1 := hw s (by linarith)
      left
      have h1r : 0 ≤ 1 - r := by linarith
      have h2 : ρ₃ * (1 - r) ≤ (1 - r) / 8 := by nlinarith
      have h3 : ρ₃ * (1 - r) / 2 * ‖s‖ ≤ (1 - r) / 8 :=
        by
        have : 0 ≤ ρ₃ * (1 - r) := by positivity
        nlinarith [norm_nonneg s]
      exact MLC.LoopLength.mem_Pi hζ hδ hδ1 hζδ hr0 hr1' (h1.trans h3)
  have hε16 : ∀ s : ℂ, ‖s‖ < 1 → ‖lastStep ζ εₛ s - ζ‖ < εₛ / 16 + εₛ / 2 * ‖s‖ + εₛ / 1000 :=
    fun s hs => by
    have h1 := (MLC.LoopLength.last_step hζ hεₛ).1
    have :
      lastStep ζ εₛ s - ζ = ((((1 - εₛ / 16 : ℝ) : ℂ)) * ζ - ζ) + ((εₛ / 2 : ℝ) : ℂ) * s := by
      rw [lastStep]; ring
    rw [this]
    calc
      _ ≤ ‖(((1 - εₛ / 16 : ℝ) : ℂ)) * ζ - ζ‖ + ‖((εₛ / 2 : ℝ) : ℂ) * s‖ := norm_add_le _ _
      _ < _ := by
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  refine
    ⟨m, hm2, ⟨fun i => ?_, fun i s hs => ?_, fun i s hs => ?_, fun i => ?_, fun i hi => ?_⟩,
      by simp [steps], ?_⟩
  · -- steps
    unfold IsStep steps
    split_ifs with h1 h2
    · exact Or.inr rfl
    · obtain ⟨h3, h4, -⟩ := hB (i - 1)
      refine
        Or.inl
          ⟨by unfold radStep; fun_prop, fun s hs =>
            ⟨hDm (Or.inl ((hrad _ h3 h4).1 s hs).1), ((hrad _ h3 h4).1 s hs).2⟩⟩
    · refine Or.inl ⟨by unfold lastStep; fun_prop, fun s hs => ⟨?_, ?_⟩⟩
      · refine hDm (Or.inr ?_)
        rw [mem_ball_iff_norm]
        rw [mem_ball_zero_iff] at hs
        have := hε16 s hs; nlinarith
      · intro h0
        rw [mem_ball_zero_iff] at hs
        have := hε16 s hs
        rw [h0, zero_sub, norm_neg, hζ] at this; nlinarith
  · -- the whole disks lie in `Dm`
    unfold steps
    split_ifs with h1 h2
    · refine hDm (Or.inl ?_)
      rw [mem_ball_zero_iff] at hs ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrs0.le]; nlinarith
    · obtain ⟨h3, h4, -⟩ := hB (i - 1)
      exact hDm (Or.inl ((hrad _ h3 h4).1 s hs).1)
    · refine hDm (Or.inr ?_)
      rw [mem_ball_iff_norm]
      rw [mem_ball_zero_iff] at hs
      have := hε16 s hs; nlinarith
  · -- the half disks lie in `Π`
    unfold steps
    split_ifs with h1 h2
    · left
      rw [mem_ball_zero_iff] at hs
      have h3 : ‖(rs : ℂ) * s‖ < 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrs0.le]; nlinarith
      refine ⟨by linarith, ?_⟩
      have := norm_sub_norm_le (1 : ℂ) ((rs : ℂ) * s)
      rw [norm_one] at this; linarith
    · obtain ⟨h3, h4, -⟩ := hB (i - 1)
      exact (hrad _ h3 h4).2 s hs
    · right
      rw [mem_ball_iff_norm]
      rw [mem_ball_zero_iff] at hs
      have := hε16 s (by linarith)
      have hc : 0 < c₈ * δ ^ 2 := lt_of_lt_of_le hεₛ hεₛc
      nlinarith
  · -- the ends
    unfold ends
    split_ifs with h1 h2
    · rw [mem_ball_zero_iff, norm_real_mul (by positivity) hζ, div_lt_iff₀ hrs0]; linarith
    · obtain ⟨h3, h4, -⟩ := hB (i - 1)
      have h5 : rr ρ₃ εₛ (i - 1) ≤ rr ρ₃ εₛ i := by
        have := rr_le_succ hρ0 hρε hεₛ (i - 1)
        rwa [show i - 1 + 1 = i by omega] at this
      have h6 : rr ρ₃ εₛ i ≤ rr ρ₃ εₛ (i - 1) + ρ₃ * (1 - rr ρ₃ εₛ (i - 1)) / 8 := by
        have := rr_succ_le (ρ₃ := ρ₃) (εₛ := εₛ) (i - 1);
        rwa [show i - 1 + 1 = i by omega] at this
      have h7 : 0 < ρ₃ * (1 - rr ρ₃ εₛ (i - 1)) / 2 :=
        by
        have : 0 < 1 - rr ρ₃ εₛ (i - 1) := by linarith
        positivity
      rw [mem_ball_zero_iff, norm_real_mul (div_nonneg (by linarith) h7.le) hζ,
        div_lt_iff₀ h7]
      nlinarith
    · simp
  · -- the links
    have hrs' : (rs : ℂ) ≠ 0 := by exact_mod_cast hrs0.ne'
    by_cases h0 : i = 0
    · subst h0
      have hs0 : steps ζ rs ρ₃ εₛ m 0 = fun s => (rs : ℂ) * s := by simp [steps]
      have he0 : ends ζ rs ρ₃ εₛ m 0 = ((ρ₃ / rs : ℝ) : ℂ) * ζ := by simp [ends]
      have h1 : steps ζ rs ρ₃ εₛ m (0 + 1) 0 = (ρ₃ : ℂ) * ζ :=
        by
        by_cases hm : 1 ≤ m
        · simp only [steps, zero_add, one_ne_zero, ite_false, hm, ite_true, radStep,
            Nat.sub_self]
          simp [rr]
        · have : m = 0 := by omega
          subst this
          have : rr ρ₃ εₛ 0 = ρ₃ := rfl
          simp only [steps, zero_add, one_ne_zero, ite_false, hm, lastStep]
          rw [← hrrm, this]; simp
      rw [hs0, he0, h1]; push_cast; field_simp
    · have hi1 : i ≤ m := by omega
      have hne : i + 1 ≠ 0 := by omega
      simp only [steps, ends, ite_eq_right h0, ite_eq_right hne, ite_eq_left hi1]
      have hr := hB (i - 1)
      have h7 : ρ₃ * (1 - rr ρ₃ εₛ (i - 1)) / 2 ≠ 0 :=
        by
        have : 0 < 1 - rr ρ₃ εₛ (i - 1) := by linarith [hr.2.1]
        positivity
      have e :
        radStep ζ ρ₃ (rr ρ₃ εₛ (i - 1))
            ((((rr ρ₃ εₛ i - rr ρ₃ εₛ (i - 1)) / (ρ₃ * (1 - rr ρ₃ εₛ (i - 1)) / 2) : ℝ) : ℂ) *
              ζ) =
          (rr ρ₃ εₛ i : ℂ) * ζ :=
        by
        rw [radStep, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h7]
        push_cast
        ring
      rw [e]
      by_cases hm : i + 1 ≤ m
      · simp only [hm, ite_true, radStep, show i + 1 - 1 = i by omega]; simp
      · simp only [hm, ite_false, lastStep]; rw [show i = m by omega, hrrm]; simp
  · simp [steps]

/-! ## 14. Lemma 12.4, large `k` -/

lemma Chain.inter {Dm P : Set ℂ} {rs : ℝ} {K : ℕ} {φ : ℕ → ℂ → ℂ} {sq : ℕ → ℂ}
    (C : Chain Dm P rs K φ sq) : Chain Dm (P ∩ Dm) rs K φ sq :=
  ⟨C.step, C.dom, fun i s hs => ⟨C.half i s hs, C.dom i s (half_sub hs)⟩, C.sq_mem, C.link⟩

lemma lastStep_zero (ζ : ℂ) (εₛ : ℝ) : lastStep ζ εₛ 0 = (((1 - εₛ / 16 : ℝ) : ℂ)) * ζ := by
  simp [lastStep]

lemma lastStep_ne {ζ : ℂ} (hζ : ‖ζ‖ = 1) {εₛ : ℝ} (_hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) {Dm : Set ℂ}
    {rs : ℝ}
    (h : IsStep Dm rs (lastStep ζ εₛ)) : ∀ s ∈ ball (0 : ℂ) 1, lastStep ζ εₛ s ≠ 0 := by
  rcases h with h | h
  · exact fun s hs => (h.2 s hs).2
  · exfalso
    have := congrFun h 0
    rw [lastStep_zero, mul_zero] at this
    have h2 := congrArg norm this
    rw [norm_real_mul (by linarith) hζ, norm_zero] at h2; linarith

lemma le_pow_mul {Bδ a : ℝ} (hB : 1 ≤ Bδ) (ha : 1 ≤ a) {CE : ℕ} (hCE : 1 ≤ CE) :
    a ≤ (Bδ * a) ^ CE ∧ 1 ≤ (Bδ * a) ^ CE :=
  by
  have h1 : 1 ≤ Bδ * a := by nlinarith
  have h2 : Bδ * a ≤ (Bδ * a) ^ CE := le_self_pow₀ h1 (by omega)
  constructor <;> nlinarith

/-- **Lemma 12.4, large `k`** [Jas26b, p. 60]: along the steps of Section 12.2 the domains
`π(𝔻_{a'})`, `a' = (B_δ B_δ^{C_E})^{C_E}`,
capture the sides, and on the half disk of the last step `π(𝔻_{a_L'})` captures them and misses
the marks, at the turn
`J = ⌈2L² + C₁₇√L + C₁₇a'⌉ + (m + 1)⌈4a'/(c₈δ²)⌉ + ⌈4a_L''/(c₈δ²)⌉`. Hypotheses: (7.3) and (7.4)
(`h73`, `h74`, NEW:
Lemma 7.3(a),(b)); the lifts `u` of the rays to the based disk at the center with Proposition
11.3(b) and Lemma 11.2(b)
(`hlift`, `h113`, `h112`, NEW); and Lemma 12.2 at `μ_*` for `a_L` (`h122`). -/
theorem capture_large {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N)
    (hS : Slodkowski)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ c₈ : ℝ} (hc₈ : 0 < c₈) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζδ : δ ≤ ‖1 - ζ‖)
    {εₛ : ℝ} (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hεₛc : εₛ ≤ c₈ * δ ^ 2) (hDm : ball (0 : ℂ)
        1 ∪ ball ζ εₛ ⊆ Dm)
    {rs ρ₃ : ℝ} (hrs0 : 0 < rs) (hrs : rs ≤ 1 / 2) (hρ0 : 0 < ρ₃) (hρ : ρ₃ ≤ rs / 4)
    {πs Is : ℂ → ℂ → ℂ} {Bδ : ℝ} {CE : ℕ} (hCE : 1 ≤ CE) (hB1 : 1 ≤ Bδ) (hy : c₈ * δ ^ 2 / (2 *
        O.k) ≤ 1)
    (h73 : ∀ μ ∈ Pi c₈ ζ δ, DiskAt O μ (πs μ) (Is μ) (Bδ ^ CE) (1 - c₈ * δ ^ 2 / (2 * O.k)))
    (h74 : Eq74 O Dm (Pi c₈ ζ δ ∩ Dm) rs Bδ CE πs)
    {L C₁₇ : ℝ} (hC₁₇ : 0 ≤ C₁₇) {u : Bool → ℝ → ℂ} (hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2)
        * O.n : ℕ), πs 0 (u σ d) = O.y σ d 0)
    (h113 : ∀ σ d (x : ℝ), 1 ≤ x → x < O.k / 2 → O.n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * x)
        ≤ d → u σ d ∈ Dk O.k x)
    (h112 : ∀ σ d, O.n * (2 * L ^ 2 + C₁₇ * √L) ≤ d → u σ (d + O.n) = Is 0 (u σ d))
    {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) {aL : ℝ}
    (h122 : ∀ u ∈ Dk O.k aL, ∀ j : Fin M, πs (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) u ≠ O.z (j + 1)
        (((1 - εₛ / 16 : ℝ) : ℂ) * ζ))
    (haL : Bδ ^ CE ≤ aL) (hk1 : 2 * (Bδ * Bδ ^ CE) ^ CE < O.k) (hk2 : 2 * (Bδ * (Bδ * aL) ^ CE)
        ^ CE < O.k) :
    ∃ m : ℕ, (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ∧
      ∀ J : ℕ, J = ⌈2 * L ^ 2 + C₁₇ * √L + C₁₇ * (Bδ * Bδ ^ CE) ^ CE⌉₊ + (m + 1) * ⌈4 * (Bδ * Bδ ^
          CE) ^ CE / (c₈ * δ ^ 2)⌉₊ +
        ⌈4 * (Bδ * (Bδ * aL) ^ CE) ^ CE / (c₈ * δ ^ 2)⌉₊ → J ≤ N →
      ∀ s ∈ ball (0 : ℂ) (1 / 2), ∃ (U : Set ℂ) (g : ℂ → ℂ), (∀ j : Fin M, O.z (j + 1)
          (lastStep ζ εₛ s) ∉ U) ∧
        Captures (O.F (lastStep ζ εₛ s)) O.n (O.α (lastStep ζ εₛ s)) (fun σ d => O.y σ d (lastStep
            ζ εₛ s)) U J g := by
  obtain ⟨m, hm, C, h0, hlast⟩ := radial_chain hζ hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hrs0 hrs hρ0 hρ
  have C' := C.inter
  refine ⟨m, hm, fun J hJ hJN s hs => ?_⟩
  have hk : 0 < O.k := by have := B.two_le; omega
  have hk' : (0 : ℝ) < O.k := by exact_mod_cast hk
  have hB0 : 0 ≤ Bδ := by linarith
  set a₁ := Bδ ^ CE with ha₁
  set a₁' := (Bδ * a₁) ^ CE with ha₁'
  set aL' := (Bδ * aL) ^ CE with haL'
  set aL'' := (Bδ * aL') ^ CE with haL''
  have e1 : 1 ≤ a₁ := one_le_pow₀ hB1
  obtain ⟨e2, e3⟩ := le_pow_mul hB1 e1 hCE
  have e4 : 1 ≤ aL := e1.trans haL
  obtain ⟨e5, e6⟩ := le_pow_mul hB1 e4 hCE
  obtain ⟨e7, e8⟩ := le_pow_mul hB1 e6 hCE
  have e9 : a₁' ≤ aL' := pow_le_pow_left₀ (by positivity) (by nlinarith) CE
  have hpos : 0 < c₈ * δ ^ 2 / (2 * O.k) := by positivity
  have hq0 : 0 ≤ 1 - c₈ * δ ^ 2 / (2 * O.k) := by linarith
  have hq1 : 1 - c₈ * δ ^ 2 / (2 * O.k) < 1 := by linarith
  have ha₀ : 0 ≤ a₁ := by linarith
  set T₁ := 2 * L ^ 2 + C₁₇ * √L + C₁₇ * a₁' with hT₁
  set ms := ⌈4 * a₁' / (c₈ * δ ^ 2)⌉₊ with hms
  set ml := ⌈4 * aL'' / (c₈ * δ ^ 2)⌉₊ with hml
  have hJ1 : ⌈T₁⌉₊ + (m + 1) * ms ≤ N := by omega
  -- the start at the center
  have h0Pi : (0 : ℂ) ∈ Pi c₈ ζ δ := Or.inl ⟨by simp, by simp; linarith⟩
  have h0D : (0 : ℂ) ∈ Dm := hDm (Or.inl (mem_ball_self one_pos))
  have hc0 := center_large B h0D (h73 0 h0Pi) hq0 hq1 ha₀ e2 (by linarith) hlift (T₁ := T₁)
    (fun σ d hd => h113 σ d a₁' e3 (by linarith) hd)
    (fun σ d hd => h112 σ d (le_trans (mul_le_mul_of_nonneg_left (by rw [hT₁]; nlinarith)
        (Nat.cast_nonneg _)) hd)) (by omega)
  have hs00 : steps ζ rs ρ₃ εₛ m 0 0 = 0 := by rw [h0]; simp
  rw [← hs00] at hc0
  -- along the chain
  have hch := chain_large B hN hS C' hc₈ hδ hy (fun μ hμ => h73 μ hμ.1) h74 hB0 e1 le_rfl e2 (by
      linarith) hJ1
    (Nat.le_ceil _) hc0
  have hμs : steps ζ rs ρ₃ εₛ m (m + 1) 0 = (((1 - εₛ / 16 : ℝ) : ℂ)) * ζ := by rw [hlast,
      lastStep_zero]
  have hμP := C'.start (m + 1)
  rw [hμs] at hch hμP
  -- more turns at `μ_*`
  have hsh := disk_shrink B hN hμP.2 hc₈ hδ hy (h73 _ hμP.1) ha₀ e2 (e9.trans e7) (by linarith)
    (j := ⌈T₁⌉₊ + (m + 1) * ms) (m := ml) (by omega) (Nat.le_ceil _) hch
  rw [show ⌈T₁⌉₊ + (m + 1) * ms + ml = J by omega] at hsh
  -- the last step
  have hst := C.step (m + 1)
  have hdom := C.dom (m + 1)
  have hhalf := C'.half (m + 1)
  rw [hlast] at hst hdom hhalf
  obtain ⟨H, hH⟩ := B.exists_motion hS hst.diff hdom hM (Or.inr (lastStep_ne hζ hεₛ hεₛ1 hst))
  have hstart : lastStep ζ εₛ 0 ∈ Pi c₈ ζ δ ∩ Dm := by rw [lastStep_zero]; exact hμP
  have h74s := h74 _ hst hstart H (Carries.marked hH)
  have hnorm : ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖s‖ ≤ 1 / 2 := fun s hs => (mem_ball_zero_iff.1 hs).le
  rw [← lastStep_zero] at hsh h122
  have hcap := step_large B hN hst.diff hdom hH (ϖs := πs) (Is := Is) hq0 hq1 ha₀ (e2.trans e9)
      e7 (by linarith)
    (fun s hs => h73 _ (hhalf s hs).1) (fun s hs u hu => (h74s s (hnorm s hs) aL' e6).1 u hu)
        hJN hsh s hs
  have hmk := step_marks hH (fun s hs u hu => (h74s s (hnorm s hs) aL e4).2 u hu) h122 s hs
  refine ⟨_, _, fun j hj => ?_, hcap⟩
  obtain ⟨v, hv, he⟩ := hj
  exact hmk v hv j he

/-! ## 15. Lemma 12.4, small `k` -/
/-- `capture_small`, part 1: the start at the center and the chain, up to `μ_*` -/
lemma small_chain {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {E : ℝ}
    (hE : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) → (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1)
        → ∀ x : ℝ, 0 < x →
      x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E → ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x) (hE1 : 1 ≤ E)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ c₈ : ℝ} (hc₈ : 0 < c₈) (hc₈1 : c₈ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
        (hζδ : δ ≤ ‖1 - ζ‖)
    {εₛ : ℝ} (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hεₛc : εₛ ≤ c₈ * δ ^ 2) (hDm : ball (0 : ℂ)
        1 ∪ ball ζ εₛ ⊆ Dm)
    {rs ρ₃ : ℝ} (hrs0 : 0 < rs) (hrs : rs ≤ 1 / 2) (hρ0 : 0 < ρ₃) (hρ : ρ₃ ≤ rs / 4)
    (h71 : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - c₈ * δ ^ 2 / O.k)
    (_hz0 : ∀ i, 1 ≤ i → i ≤ O.n → ∃ j, O.z i 0 = O.w j 0)
    {ϖ Iv : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (hϖ : DifferentiableOn ℂ ϖ (ball 0 1))
        (hϖ0 : ϖ 0 = O.α 0)
    (h69 : InjOn ϖ (ball 0 ρ₀)) (hϖz : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ l, 1 ≤ l → l ≤ O.n → ϖ u ≠ O.z l 0)
    (hIc : ContinuousOn Iv (ball 0 ρ₀)) (hIm : MapsTo Iv (ball 0 ρ₀) (ball 0 1)) (hI0 : Iv 0 = 0)
    (hIe : ∀ u ∈ ball (0 : ℂ) ρ₀, O.F 0 (ϖ (Iv u)) = ϖ u)
    {L C₁₇ : ℝ} {u : Bool → ℝ → ℂ} (hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ϖ (u σ d)
        = O.y σ d 0)
    (h113 : ∀ σ d (x : ℝ), 0 < x → x ≤ 1 / 4 → O.n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log
        (2 / x)) ≤ d →
      ‖u σ d‖ ≤ x)
    (h112 : ∀ σ d, O.n * (2 * L ^ 2 + C₁₇ * √L) ≤ d → u σ (d + O.n) = Iv (u σ d)) (hC₁₇ : 0 ≤ C₁₇)
    {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) (hnM : O.n ≤ M) {Cm : ℝ} (_hCm : 0 ≤ Cm)
    (_hmarks : εₛ ^ Cm * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) ≤ rad O M (((1 - εₛ / 16 : ℝ) : ℂ)
        * ζ))
    {g : ℂ → ℂ → ℂ} (hg : ∀ μ ∈ Pi c₈ ζ δ ∩ Dm, RoundAt O μ O.n (rad O O.n μ) (g μ)
        (c₈ * δ ^ 2 / (2 * O.k)))
    (hzα : ∀ μ ∈ Dm, ∀ i, 1 ≤ i → i ≤ M → (μ ≠ 0 ∨ i ≤ O.n) → O.z i μ ≠ O.α μ) :
    ∃ m : ℕ, (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ∧
      (⌈2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log (2 / (ρ₀ * (c₈ * δ ^ 2 / (8 * O.k))
          ^ E / 32))⌉₊ + (m + 1) * ⌈(E - 1) * Real.log (1 / (c₈ * δ ^ 2 / (8 * O.k)))
          / (c₈ * δ ^ 2 / (2 * O.k))⌉₊ ≤ N →
      Captures (O.F (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)) O.n (O.α (((1 - εₛ / 16 : ℝ) : ℂ) * ζ))
          (fun σ d => O.y σ d (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)) (ball (O.α (((1 - εₛ / 16 : ℝ) : ℂ)
          * ζ)) ((c₈ * δ ^ 2 / (8 * O.k)) ^ E * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)))
          (⌈2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log (2 / (ρ₀ * (c₈ * δ ^ 2 / (8 * O.k))
          ^ E / 32))⌉₊ + (m + 1) * ⌈(E - 1) * Real.log (1 / (c₈ * δ ^ 2 / (8 * O.k)))
          / (c₈ * δ ^ 2 / (2 * O.k))⌉₊) (g (((1 - εₛ / 16 : ℝ) : ℂ) * ζ))) := by
  obtain ⟨m, hm, C, h0, hlast⟩ := radial_chain hζ hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hrs0 hrs hρ0 hρ
  have C' := C.inter
  refine ⟨m, hm, fun hJN => ?_⟩
  have hn := B.n_pos
  have hk2 : (2 : ℝ) ≤ O.k := by exact_mod_cast B.two_le
  have hk' : (0 : ℝ) < O.k := by linarith
  set y := c₈ * δ ^ 2 / (2 * O.k) with hy
  set x := c₈ * δ ^ 2 / (8 * O.k) with hx
  have hy0 : 0 < y := by positivity
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hcδ : c₈ * δ ^ 2 ≤ 1 := by nlinarith
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ (by positivity)]; nlinarith
  have hx0 : 0 < x := by positivity
  have hxy : x = y / 4 := by rw [hx, hy]; field_simp; ring
  have hx1 : x ≤ 1 / 8 := by linarith
  set X := x ^ E with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hx0 E
  have hXx : X ≤ x := by
    calc x ^ E ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith) hE1
      _ = x := Real.rpow_one x
  have h71' : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - 2 * y := fun μ hμ => by
    have := h71 μ hμ
    have e : 2 * y = c₈ * δ ^ 2 / O.k := by rw [hy]; field_simp
    rw [e]; exact this
  -- the start at the center
  have h0Pi : (0 : ℂ) ∈ Pi c₈ ζ δ := Or.inl ⟨by simp, by simp; linarith⟩
  have h0D : (0 : ℂ) ∈ Dm := hDm (Or.inl (mem_ball_self one_pos))
  set x'' := ρ₀ * X / 32 with hx''
  have hx''0 : 0 < x'' := by positivity
  have hx''1 : x'' ≤ 1 / 4 := by
    rw [hx'']; have : ρ₀ * X ≤ 1 * 1 := by nlinarith
    linarith
  set T₁ := 2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log (2 / x'') with hT₁
  have hlog : 0 ≤ Real.log (2 / x'') := Real.log_nonneg (by rw [le_div_iff₀ hx''0]; linarith)
  set ms := ⌈(E - 1) * Real.log (1 / x) / y⌉₊ with hms
  have hT1N : ⌈T₁⌉₊ ≤ N := by omega
  have hXy : X ≤ y / 4 := by linarith
  have h113' : ∀ σ d, O.n * T₁ ≤ d → ‖u σ d‖ ≤ ρ₀ * X / 32 := fun σ d hd => h113 σ d x'' hx''0
      hx''1 hd
  have hT0 : O.n * (2 * L ^ 2 + C₁₇ * √L) ≤ O.n * T₁ := by
    have : 0 ≤ C₁₇ * O.k * Real.log (2 / x'') := by positivity
    exact mul_le_mul_of_nonneg_left (by rw [hT₁]; linarith) (Nat.cast_nonneg _)
  have h112' : ∀ σ d, O.n * T₁ ≤ d → u σ (d + O.n) = Iv (u σ d) := fun σ d hd => h112 σ d
      (hT0.trans hd)
  have hc0 := center_small B h0D hρ₀ hρ₁ hϖ hϖ0 h69 hϖz hIc hIm hI0 hIe (hg 0 ⟨h0Pi, h0D⟩)
      hy0 hy1 hX0 hXy
    hlift h113' h112' hT1N
  have hs00 : steps ζ rs ρ₃ εₛ m 0 0 = 0 := by rw [h0]; simp
  rw [← hs00] at hc0
  -- along the chain
  have hms' : (1 - y) ^ ms * x ≤ x ^ E := by
    have h1 := MLC.LoopLength.pow_le_exp_neg hy0 (by linarith) (Nat.le_ceil ((E - 1)
        * Real.log (1 / x) / y))
    have h2 : Real.exp (-((E - 1) * Real.log (1 / x))) * x = x ^ E := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_rpow hx0, Real.exp_log
          (Real.rpow_pos_of_pos hx0 _),
        ← Real.rpow_add_one hx0.ne']; ring_nf
    rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hx0.le
  have hch := chain_small B hN hE hE1 C' (M := O.n) (by nlinarith)
    (fun μ hμ i h1 h2 => hzα μ hμ i h1 (h2.trans hnM) (Or.inr h2)) (fun μ hμ => hg μ hμ)
        hy0 hy1 hx0 hxy.le
    (j := ⌈T₁⌉₊) (m := ms) (by omega) hms' hc0
  have hμs : steps ζ rs ρ₃ εₛ m (m + 1) 0 = (((1 - εₛ / 16 : ℝ) : ℂ)) * ζ := by rw [hlast,
      lastStep_zero]
  rw [hμs] at hch
  exact hch

/-- `capture_small`, part 2: more turns at `μ_*`, and the last step -/
lemma small_end {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {E : ℝ}
    (hE : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) → (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1)
        → ∀ x : ℝ, 0 < x →
      x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E → ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x) (hE1 : 1 ≤ E)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ c₈ : ℝ} (hc₈ : 0 < c₈) (hc₈1 : c₈ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
        (hζδ : δ ≤ ‖1 - ζ‖)
    {εₛ : ℝ} (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hεₛc : εₛ ≤ c₈ * δ ^ 2) (hDm : ball (0 : ℂ)
        1 ∪ ball ζ εₛ ⊆ Dm)
    {rs ρ₃ : ℝ} (hrs0 : 0 < rs) (hrs : rs ≤ 1 / 2) (hρ0 : 0 < ρ₃) (hρ : ρ₃ ≤ rs / 4)
    (h71 : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - c₈ * δ ^ 2 / O.k)
    (_hz0 : ∀ i, 1 ≤ i → i ≤ O.n → ∃ j, O.z i 0 = O.w j 0)
    {ϖ Iv : ℂ → ℂ} {ρ₀ : ℝ} (_hρ₀ : 0 < ρ₀) (_hρ₁ : ρ₀ ≤ 1) (_hϖ : DifferentiableOn ℂ ϖ (ball 0 1))
        (_hϖ0 : ϖ 0 = O.α 0)
    (_h69 : InjOn ϖ (ball 0 ρ₀))
    (_hϖz : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ l, 1 ≤ l → l ≤ O.n → ϖ u ≠ O.z l 0)
    (_hIc : ContinuousOn Iv (ball 0 ρ₀)) (_hIm : MapsTo Iv (ball 0 ρ₀) (ball 0 1)) (_hI0 : Iv 0 = 0)
    (_hIe : ∀ u ∈ ball (0 : ℂ) ρ₀, O.F 0 (ϖ (Iv u)) = ϖ u)
    {L C₁₇ : ℝ} {u : Bool → ℝ → ℂ} (_hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ϖ (u σ d)
        = O.y σ d 0)
    (_h113 : ∀ σ d (x : ℝ), 0 < x → x ≤ 1 / 4 → O.n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log
        (2 / x)) ≤ d →
      ‖u σ d‖ ≤ x)
    (_h112 : ∀ σ d, O.n * (2 * L ^ 2 + C₁₇ * √L) ≤ d → u σ (d + O.n) = Iv (u σ d)) (_hC₁₇ : 0 ≤ C₁₇)
    {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) (hnM : O.n ≤ M) {Cm : ℝ} (_hCm : 0 ≤ Cm)
    (hmarks : εₛ ^ Cm * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) ≤ rad O M (((1 - εₛ / 16 : ℝ) : ℂ)
        * ζ))
    {g : ℂ → ℂ → ℂ} (hg : ∀ μ ∈ Pi c₈ ζ δ ∩ Dm, RoundAt O μ O.n (rad O O.n μ) (g μ)
        (c₈ * δ ^ 2 / (2 * O.k)))
    (hzα : ∀ μ ∈ Dm, ∀ i, 1 ≤ i → i ≤ M → (μ ≠ 0 ∨ i ≤ O.n) → O.z i μ ≠ O.α μ) {j ml : ℕ}
        (hml : ml = ⌈Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * O.k))⌉₊) (hjN : j + ml ≤ N)
    (hch : Captures (O.F (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)) O.n (O.α (((1 - εₛ / 16 : ℝ) : ℂ) * ζ))
        (fun σ d => O.y σ d (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)) (ball (O.α (((1 - εₛ / 16 : ℝ) : ℂ)
        * ζ)) ((c₈ * δ ^ 2 / (8 * O.k)) ^ E * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ)))
        j (g (((1 - εₛ / 16 : ℝ) : ℂ) * ζ))) :
      ∀ s ∈ ball (0 : ℂ) (1 / 2), ∃ (U : Set ℂ) (g : ℂ → ℂ), (∀ j : Fin M, O.z (j + 1)
          (lastStep ζ εₛ s) ∉ U) ∧
        Captures (O.F (lastStep ζ εₛ s)) O.n (O.α (lastStep ζ εₛ s)) (fun σ d => O.y σ d (lastStep
            ζ εₛ s)) U (j + ml) g := by
  obtain ⟨m, -, C, -, hlast⟩ := radial_chain hζ hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hrs0 hrs hρ0 hρ
  have C' := C.inter
  intro s hs
  have hn := B.n_pos
  have hk2 : (2 : ℝ) ≤ O.k := by exact_mod_cast B.two_le
  have hk' : (0 : ℝ) < O.k := by linarith
  set y := c₈ * δ ^ 2 / (2 * O.k) with hy
  set x := c₈ * δ ^ 2 / (8 * O.k) with hx
  have hy0 : 0 < y := by positivity
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hcδ : c₈ * δ ^ 2 ≤ 1 := by nlinarith
  have hy1 : y ≤ 1 / 2 := by
    rw [hy, div_le_iff₀ (by positivity)]; nlinarith
  have hx0 : 0 < x := by positivity
  have hxy : x = y / 4 := by rw [hx, hy]; field_simp; ring
  have hx1 : x ≤ 1 / 8 := by linarith
  set X := x ^ E with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hx0 E
  have hXx : X ≤ x := by
    calc x ^ E ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 (by linarith) hE1
      _ = x := Real.rpow_one x
  have h71' : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - 2 * y := fun μ hμ => by
    have := h71 μ hμ
    have e : 2 * y = c₈ * δ ^ 2 / O.k := by rw [hy]; field_simp
    rw [e]; exact this
  have hμP := C'.start (m + 1)
  rw [hlast, lastStep_zero] at hμP
  set μs := (((1 - εₛ / 16 : ℝ) : ℂ)) * ζ with hμsdef
  have hμ0 : μs ≠ 0 := by
    intro h; have := congrArg norm h; rw [norm_real_mul (by linarith) hζ, norm_zero]
        at this; linarith
  -- more turns at `μ_*`
  have hrn := rad_pos O (M := O.n) (by omega) (fun i h1 h2 => hzα μs hμP.2 i h1 (h2.trans hnM)
      (Or.inl hμ0))
  have hrM := rad_pos O (M := M) (by omega) (fun i h1 h2 => hzα μs hμP.2 i h1 h2 (Or.inl hμ0))
  have hrMn := rad_anti O (by omega) hnM μs
  set x' := X * rad O M μs / rad O O.n μs with hx'
  have hx'0 : 0 < x' := by positivity
  have hx'X : x' ≤ X := by rw [hx', div_le_iff₀ hrn]; nlinarith
  have hml' : (1 - y) ^ ml * X ≤ x' := by
    have h1 := MLC.LoopLength.pow_le_exp_neg hy0 (by linarith) (show Cm * Real.log (1 / εₛ)
        / y ≤ ml by rw [hml]; exact Nat.le_ceil _)
    have h2 : Real.exp (-(Cm * Real.log (1 / εₛ))) = εₛ ^ Cm := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.log_rpow hεₛ, Real.exp_log
          (Real.rpow_pos_of_pos hεₛ _)]
    rw [h2] at h1
    have h3 : εₛ ^ Cm ≤ rad O M μs / rad O O.n μs := by rw [le_div_iff₀ hrn]; exact hmarks
    rw [hx', mul_div_assoc]
    calc (1 - y) ^ ml * X ≤ εₛ ^ Cm * X := mul_le_mul_of_nonneg_right h1 hX0.le
      _ ≤ (rad O M μs / rad O O.n μs) * X := mul_le_mul_of_nonneg_right h3 hX0.le
      _ = X * (rad O M μs / rad O O.n μs) := mul_comm _ _
  have hsh := round_shrink B hN hμP.2 (hg μs hμP) hy0 hy1 hx'0 (hXx.trans hxy.le) hx'X
    (j := j) (m := ml) hjN hml' hch
  rw [show x' * rad O O.n μs = X * rad O M μs by
    rw [hx']; field_simp] at hsh
  -- the last step
  have hst := C.step (m + 1)
  have hdom := C.dom (m + 1)
  have hhalf := C'.half (m + 1)
  rw [hlast] at hst hdom hhalf
  have hne := lastStep_ne hζ hεₛ hεₛ1 hst
  have hround : ∀ s ∈ ball (0 : ℂ) (1 / 2), RoundAt O (lastStep ζ εₛ s) M (rad O M (lastStep ζ εₛ
      s)) (g (lastStep ζ εₛ s)) y :=
    fun s hs => by
      have hμ := hhalf s hs
      have hz' := fun i h1 h2 => hzα _ hμ.2 i h1 h2 (Or.inl (hne s (half_sub hs)))
      exact (hg _ hμ).mono (rad_pos O (by omega) hz') (rad_anti O (by omega) hnM _) hnM
        (fun i h1 h2 => rad_le O M _ h1 h2) (rad_eq O (by omega) _)
  have hl0 : lastStep ζ εₛ 0 = μs := lastStep_zero ζ εₛ
  rw [← hl0] at hsh
  have hcap := step_small B hN hE hst.diff hdom hM
    (fun s hs i h1 h2 => hzα _ (hdom s hs) i h1 h2 (Or.inl (hne s hs))) hround hy0 hy1 hx0 hxy.le
        hjN hsh s hs
  refine ⟨_, _, fun j hj => ?_, hcap⟩
  rw [mem_ball_iff_norm] at hj
  have h1 := rad_le O M (lastStep ζ εₛ s) (i := j + 1) (by omega) (by have := j.isLt; omega)
  have h2 := (hround s hs).pos
  nlinarith

/-- **Lemma 12.4, small `k`** [Jas26b, pp. 60-61]: the round disks `D(α, x^E s)`, `x = y/4`, `y =
c₈δ²/(2k)`, capture the
sides along the steps, and on the half disk of the last step `D(α, x s')`, `s'` the least distance
to the `M` marks,
captures them, at the turn `J = ⌈T₁⌉ + (m + 1)⌈(E - 1) log(1/x)/y⌉ + ⌈C_m log(1/εₛ)/y⌉`.
Hypotheses: (7.1) (`h71`, NEW); at the
center the critical orbit is the cycle `W` (`hz0`, NEW: the center of `H`); the based disk at the
center with Lemma 6.9(d)
and the inverse lift on `D(0, ρ₀)` (`hϖ … hIe`, NEW); the lifts `u` with Proposition 11.3(c) and
Lemma 11.2(b) (`hlift`,
`h113`, `h112`, NEW); and the distance of the marks at `μ_*` (`hmarks`, see the report). -/
theorem capture_small {O : Obj} {Dm : Set ℂ} {N : ℕ} (B : Basic O Dm N) (hN : 1 ≤ N) {E : ℝ}
    (hE : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) → (∀ s ∈ ball (0 : ℂ) 1, q s ≠ 0 ∧ q s ≠ 1)
        → ∀ x : ℝ, 0 < x →
      x ≤ 1 / 3 → ‖q 0‖ ≤ x ^ E → ∀ s ∈ ball (0 : ℂ) (1 / 2), ‖q s‖ < x) (hE1 : 1 ≤ E)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {δ c₈ : ℝ} (hc₈ : 0 < c₈) (hc₈1 : c₈ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
        (hζδ : δ ≤ ‖1 - ζ‖)
    {εₛ : ℝ} (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hεₛc : εₛ ≤ c₈ * δ ^ 2) (hDm : ball (0 : ℂ)
        1 ∪ ball ζ εₛ ⊆ Dm)
    {rs ρ₃ : ℝ} (hrs0 : 0 < rs) (hrs : rs ≤ 1 / 2) (hρ0 : 0 < ρ₃) (hρ : ρ₃ ≤ rs / 4)
    (h71 : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - c₈ * δ ^ 2 / O.k)
    (hz0 : ∀ i, 1 ≤ i → i ≤ O.n → ∃ j, O.z i 0 = O.w j 0)
    {ϖ Iv : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (hϖ : DifferentiableOn ℂ ϖ (ball 0 1))
        (hϖ0 : ϖ 0 = O.α 0)
    (h69 : InjOn ϖ (ball 0 ρ₀)) (hϖz : ∀ u ∈ ball (0 : ℂ) ρ₀, ∀ l, 1 ≤ l → l ≤ O.n → ϖ u ≠ O.z l 0)
    (hIc : ContinuousOn Iv (ball 0 ρ₀)) (hIm : MapsTo Iv (ball 0 ρ₀) (ball 0 1)) (hI0 : Iv 0 = 0)
    (hIe : ∀ u ∈ ball (0 : ℂ) ρ₀, O.F 0 (ϖ (Iv u)) = ϖ u)
    {L C₁₇ : ℝ} {u : Bool → ℝ → ℂ} (hlift : ∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), ϖ (u σ d)
        = O.y σ d 0)
    (h113 : ∀ σ d (x : ℝ), 0 < x → x ≤ 1 / 4 → O.n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log
        (2 / x)) ≤ d →
      ‖u σ d‖ ≤ x)
    (h112 : ∀ σ d, O.n * (2 * L ^ 2 + C₁₇ * √L) ≤ d → u σ (d + O.n) = Iv (u σ d)) (hC₁₇ : 0 ≤ C₁₇)
    {M : ℕ} (hM : M + (N + 2) * O.n ≤ 4 * N * O.n) (hnM : O.n ≤ M) {Cm : ℝ} (hCm : 0 ≤ Cm)
    (hmarks : εₛ ^ Cm * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) ≤ rad O M (((1 - εₛ / 16 : ℝ) : ℂ)
        * ζ)) :
    ∃ m : ℕ, (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ∧
      ∀ J : ℕ, J = ⌈2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log (2 / (ρ₀ * (c₈ * δ ^ 2 / (8 *
          O.k)) ^ E / 32))⌉₊ +
        (m + 1) * ⌈(E - 1) * Real.log (1 / (c₈ * δ ^ 2 / (8 * O.k))) / (c₈ * δ ^ 2 / (2 * O.k))⌉₊ +
        ⌈Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * O.k))⌉₊ → J ≤ N →
      ∀ s ∈ ball (0 : ℂ) (1 / 2), ∃ (U : Set ℂ) (g : ℂ → ℂ), (∀ j : Fin M, O.z (j + 1)
          (lastStep ζ εₛ s) ∉ U) ∧
        Captures (O.F (lastStep ζ εₛ s)) O.n (O.α (lastStep ζ εₛ s)) (fun σ d => O.y σ d (lastStep
            ζ εₛ s)) U J g := by
  have hk2 : (2 : ℝ) ≤ O.k := by exact_mod_cast B.two_le
  have hy0 : 0 < c₈ * δ ^ 2 / (2 * O.k) := by positivity
  have hzα : ∀ μ ∈ Dm, ∀ i, 1 ≤ i → i ≤ M → (μ ≠ 0 ∨ i ≤ O.n) → O.z i μ ≠ O.α μ :=
      fun μ hμ i hi1 hiM h => by
    by_cases hμ0 : μ = 0
    · subst hμ0
      have hin : i ≤ O.n := h.resolve_left (not_not.2 rfl)
      obtain ⟨j, hj⟩ := hz0 i hi1 hin
      rw [hj]; exact B.wv j 0 0 hμ
    · exact B.z_ne_v hμ hμ0 (by nlinarith) 0
  have h71' : ∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - 2 * (c₈ * δ ^ 2 / (2 * O.k)) :=
      fun μ hμ => by
    have := h71 μ hμ
    have e : 2 * (c₈ * δ ^ 2 / (2 * O.k)) = c₈ * δ ^ 2 / O.k := by field_simp
    rw [e]; exact this
  have hex : ∀ μ, ∃ g : ℂ → ℂ, μ ∈ Pi c₈ ζ δ ∩ Dm → RoundAt O μ O.n (rad O O.n μ)
      g (c₈ * δ ^ 2 / (2 * O.k)) := fun μ => by
    by_cases h : μ ∈ Pi c₈ ζ δ ∩ Dm
    · obtain ⟨g, hg⟩ := exists_round B h.2 le_rfl (fun i h1 h2 => hzα μ h.2 i h1 (h2.trans hnM)
        (Or.inr h2)) (h71' μ h.1)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose g hg using hex
  obtain ⟨m, hm, hch⟩ := small_chain B hN hE hE1 hζ hc₈ hc₈1 hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hrs0 hrs
      hρ0 hρ h71 hz0 hρ₀ hρ₁ hϖ
    hϖ0 h69 hϖz hIc hIm hI0 hIe hlift h113 h112 hC₁₇ hM hnM hCm hmarks hg hzα
  refine ⟨m, hm, fun J hJ hJN => ?_⟩
  have h1 := hch (by omega)
  rw [hJ]
  exact small_end B hN hE hE1 hζ hc₈ hc₈1 hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hrs0 hrs hρ0 hρ h71 hz0 hρ₀
      hρ₁ hϖ
    hϖ0 h69 hϖz hIc hIm hI0 hIe hlift h113 h112 hC₁₇ hM hnM hCm hmarks hg hzα rfl (by omega) h1

/-! ## 16. The number of turns -/

lemma ceil_le' {t : ℝ} (ht : 0 ≤ t) : (⌈t⌉₊ : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le

/--
the constant `C_k` for small `k`, from `C₁₇`, `ρ₀` (Lemma 6.9(d)), the exponent `E` of (2.8) and
`c₈`
-/
noncomputable def Ck (C₁₇ ρ₀ E c₈ : ℝ) : ℝ :=
  C₁₇ + C₁₇ * (Real.log (64 / ρ₀) / Real.log 2 + E / 3) + 1 + 2 * E / (3 * c₈) + 2 / c₈

lemma Ck_nonneg {C₁₇ ρ₀ E c₈ : ℝ} (hC : 0 ≤ C₁₇) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (hE : 0 ≤ E)
    (hc₈ : 0 < c₈) : 0 ≤ Ck C₁₇ ρ₀ E c₈ :=
  by
  have : 0 ≤ Real.log (64 / ρ₀) := Real.log_nonneg (by rw [le_div_iff₀ hρ₀]; linarith)
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Ck; positivity

lemma ell_facts {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ Real.log (1 / x) ∧
      Real.log (2 / (1 * x ^ 3)) = Real.log 2 + 3 * Real.log (1 / x) ∧
        0 < Real.log 2 ∧ 1 / 2 < Real.log 2 :=
  by
  refine
    ⟨Real.log_nonneg (by rw [le_div_iff₀ hx0]; linarith), ?_, Real.log_pos (by norm_num), by
      have := Real.log_two_gt_d9; linarith⟩
  rw [one_mul, Real.log_div (by norm_num) (by positivity), Real.log_pow, one_div,
    Real.log_inv];
  push_cast; ring

lemma Ck_ge {C₁₇ ρ₀ E c₈ : ℝ} (hC : 0 ≤ C₁₇) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (hE : 0 ≤ E)
    (hc₈ : 0 < c₈) :
    C₁₇ ≤ Ck C₁₇ ρ₀ E c₈ ∧
      C₁₇ * (Real.log (64 / ρ₀) / Real.log 2 + E / 3) + 1 ≤ Ck C₁₇ ρ₀ E c₈ ∧
        2 * E / (3 * c₈) ≤ Ck C₁₇ ρ₀ E c₈ ∧ 2 / c₈ ≤ Ck C₁₇ ρ₀ E c₈ :=
  by
  have h1 : 0 ≤ Real.log (64 / ρ₀) := Real.log_nonneg (by rw [le_div_iff₀ hρ₀]; linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 ≤ C₁₇ * (Real.log (64 / ρ₀) / Real.log 2 + E / 3) := by positivity
  have h4 : 0 ≤ 2 * E / (3 * c₈) := by positivity
  have h5 : 0 ≤ 2 / c₈ := by positivity
  unfold Ck
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma sb_center {C₁₇ ρ₀ E c₈ k L x : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1)
    (hE : 1 ≤ E) (hc₈ : 0 < c₈) (hk : 2 ≤ k) (_hL : 0 ≤ L) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ 2 * L ^ 2 + C₁₇ * √L + C₁₇ * k * Real.log (2 / (ρ₀ * x ^ E / 32)) ∧
      2 * L ^ 2 + C₁₇ * √L + C₁₇ * k * Real.log (2 / (ρ₀ * x ^ E / 32)) + 1 ≤
        2 * L ^ 2 + Ck C₁₇ ρ₀ E c₈ * √L + Ck C₁₇ ρ₀ E c₈ * k * Real.log (2 / (1 * x ^ 3)) :=
  by
  obtain ⟨hlx0, hℓe, hl2, hl2'⟩ := ell_facts hx0 hx1
  obtain ⟨hK2, hK1, -, -⟩ := Ck_ge (E := E) hC₁₇ hρ₀ hρ₁ (by linarith) hc₈
  have h64 : 0 ≤ Real.log (64 / ρ₀) := Real.log_nonneg (by rw [le_div_iff₀ hρ₀]; linarith)
  have hc1 : Real.log (2 / (ρ₀ * x ^ E / 32)) = Real.log (64 / ρ₀) + E * Real.log (1 / x) :=
    by
    have : 2 / (ρ₀ * x ^ E / 32) = 64 / ρ₀ * (1 / x) ^ E := by
      rw [Real.div_rpow zero_le_one hx0.le, Real.one_rpow]; field_simp; ring
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)]
  rw [hc1, hℓe]
  set lx := Real.log (1 / x)
  set A := Real.log (64 / ρ₀) / Real.log 2 with hA
  set K := Ck C₁₇ ρ₀ E c₈
  have hA0 : 0 ≤ A := div_nonneg h64 hl2.le
  have hAe : Real.log (64 / ρ₀) = A * Real.log 2 := by rw [hA]; field_simp
  have hk0 : 0 < k := by linarith
  refine ⟨by positivity, ?_⟩
  have h1 : Real.log (64 / ρ₀) + E * lx ≤ (A + E / 3) * (Real.log 2 + 3 * lx) := by
    rw [hAe]; nlinarith
  have hkℓ : 1 ≤ k * (Real.log 2 + 3 * lx) := by nlinarith
  have e1 :
    C₁₇ * k * (Real.log (64 / ρ₀) + E * lx) ≤
      C₁₇ * (A + E / 3) * (k * (Real.log 2 + 3 * lx)) :=
    by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₁₇ hk0.le)
    linarith [show
        C₁₇ * k * ((A + E / 3) * (Real.log 2 + 3 * lx)) =
          C₁₇ * (A + E / 3) * (k * (Real.log 2 + 3 * lx))
        by ring]
  have hkℓ0 : 0 ≤ k * (Real.log 2 + 3 * lx) := by positivity
  have e2 :
    C₁₇ * (A + E / 3) * (k * (Real.log 2 + 3 * lx)) + 1 ≤ K * (k * (Real.log 2 + 3 * lx)) :=
    by
    have := mul_le_mul_of_nonneg_right hK1 hkℓ0
    nlinarith
  have e3 : C₁₇ * √L ≤ K * √L := mul_le_mul_of_nonneg_right hK2 (Real.sqrt_nonneg _)
  have e4 : K * (k * (Real.log 2 + 3 * lx)) = K * k * (Real.log 2 + 3 * lx) := by ring
  linarith

lemma sb_step {C₁₇ ρ₀ E c₈ k δ x : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1)
    (hE : 1 ≤ E) (hc₈ : 0 < c₈) (hk : 0 < k) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (_hx : x = c₈ * δ ^ 2 / (8 * k)) :
    0 ≤ (E - 1) * Real.log (1 / x) / (c₈ * δ ^ 2 / (2 * k)) ∧
      (E - 1) * Real.log (1 / x) / (c₈ * δ ^ 2 / (2 * k)) ≤
        Ck C₁₇ ρ₀ E c₈ * k * (1 / δ) ^ 2 * Real.log (2 / (1 * x ^ 3)) :=
  by
  obtain ⟨hlx0, hℓe, hl2, -⟩ := ell_facts hx0 hx1
  obtain ⟨-, -, hK3, -⟩ := Ck_ge (E := E) hC₁₇ hρ₀ hρ₁ (by linarith) hc₈
  rw [hℓe]
  set lx := Real.log (1 / x)
  set K := Ck C₁₇ ρ₀ E c₈
  have hE1 : 0 ≤ E - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  have e :
    (E - 1) * lx / (c₈ * δ ^ 2 / (2 * k)) = 2 / c₈ * ((E - 1) * lx) * (k * (1 / δ) ^ 2) :=
    by field_simp
  rw [e]
  have h1 : (E - 1) * lx ≤ E * ((Real.log 2 + 3 * lx) / 3) :=
    mul_le_mul (by linarith) (by linarith) hlx0 (by linarith)
  have h2 : 2 / c₈ * ((E - 1) * lx) ≤ 2 / c₈ * (E * ((Real.log 2 + 3 * lx) / 3)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 / c₈ * (E * ((Real.log 2 + 3 * lx) / 3)) ≤ K * (Real.log 2 + 3 * lx) :=
    by
    have :
      2 / c₈ * (E * ((Real.log 2 + 3 * lx) / 3)) =
        2 * E / (3 * c₈) * (Real.log 2 + 3 * lx) :=
      by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hK3 (by positivity)
  have hkd : 0 ≤ k * (1 / δ) ^ 2 := by positivity
  calc
    2 / c₈ * ((E - 1) * lx) * (k * (1 / δ) ^ 2) ≤
        (K * (Real.log 2 + 3 * lx)) * (k * (1 / δ) ^ 2) :=
      mul_le_mul_of_nonneg_right (h2.trans h3) hkd
    _ = _ := by ring

lemma sb_last {C₁₇ ρ₀ E c₈ Cm k δ x εₛ : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1)
    (hE : 1 ≤ E) (hc₈ : 0 < c₈) (hk : 0 < k) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hCm : 0 ≤ Cm) :
    0 ≤ Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * k)) ∧
      Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * k)) ≤
        Ck C₁₇ ρ₀ E c₈ * k * (1 / δ) ^ 2 *
          (Real.log (2 / (1 * x ^ 3)) + Cm * Real.log (2 / εₛ)) :=
  by
  obtain ⟨hlx0, hℓe, hl2, -⟩ := ell_facts hx0 hx1
  obtain ⟨-, -, -, hK4⟩ := Ck_ge (E := E) hC₁₇ hρ₀ hρ₁ (by linarith) hc₈
  have hle : Real.log (1 / εₛ) ≤ Real.log (2 / εₛ) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hle0 : 0 ≤ Real.log (1 / εₛ) := Real.log_nonneg (by rw [le_div_iff₀ hεₛ]; linarith)
  have hℓ0 : 0 ≤ Real.log (2 / (1 * x ^ 3)) := by rw [hℓe]; positivity
  refine ⟨by positivity, ?_⟩
  have e :
    Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * k)) =
      2 / c₈ * (Cm * Real.log (1 / εₛ)) * (k * (1 / δ) ^ 2) :=
    by field_simp
  rw [e]
  have hkd : 0 ≤ k * (1 / δ) ^ 2 := by positivity
  have h0 : 0 ≤ Cm * Real.log (1 / εₛ) := by positivity
  have h1 : Cm * Real.log (1 / εₛ) ≤ Real.log (2 / (1 * x ^ 3)) + Cm * Real.log (2 / εₛ) := by
    have := mul_le_mul_of_nonneg_left hle hCm; linarith
  have h2 :
    2 / c₈ * (Cm * Real.log (1 / εₛ)) ≤
      Ck C₁₇ ρ₀ E c₈ * (Real.log (2 / (1 * x ^ 3)) + Cm * Real.log (2 / εₛ)) :=
    mul_le_mul hK4 h1 h0 ((by positivity : (0 : ℝ) ≤ 2 / c₈).trans hK4)
  calc
    2 / c₈ * (Cm * Real.log (1 / εₛ)) * (k * (1 / δ) ^ 2) ≤
        (Ck C₁₇ ρ₀ E c₈ * (Real.log (2 / (1 * x ^ 3)) + Cm * Real.log (2 / εₛ))) *
          (k * (1 / δ) ^ 2) :=
      mul_le_mul_of_nonneg_right h2 hkd
    _ = _ := by ring

/--
the turns for small `k` (`capture_small`) against the form of `turn_count`, with `c₁₀ = 1`
-/
lemma small_bound {C₁₇ ρ₀ E c₈ Cm k δ L εₛ : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hρ₀ : 0 < ρ₀)
    (hρ₁ : ρ₀ ≤ 1) (hE : 1 ≤ E) (hc₈ : 0 < c₈) (hc₈1 : c₈ ≤ 1) (hk : 2 ≤ k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hL : 0 ≤ L) (hεₛ : 0 < εₛ) (hεₛ1 : εₛ ≤ 1) (hCm : 0 ≤ Cm) (m : ℕ) :
    ((⌈2 * L ^ 2 + C₁₇ * √L +
                  C₁₇ * k * Real.log (2 / (ρ₀ * (c₈ * δ ^ 2 / (8 * k)) ^ E / 32))⌉₊ +
              (m + 1) *
                ⌈(E - 1) * Real.log (1 / (c₈ * δ ^ 2 / (8 * k))) /
                    (c₈ * δ ^ 2 / (2 * k))⌉₊ +
            ⌈Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * k))⌉₊ :
          ℕ) :
        ℝ) ≤
      (2 * L ^ 2 + Ck C₁₇ ρ₀ E c₈ * √L +
            Ck C₁₇ ρ₀ E c₈ * k * Real.log (2 / (1 * (c₈ * δ ^ 2 / (8 * k)) ^ 3))) +
          ((m + 1 : ℕ) : ℝ) *
            (1 +
              Ck C₁₇ ρ₀ E c₈ * k * (1 / δ) ^ 2 *
                Real.log (2 / (1 * (c₈ * δ ^ 2 / (8 * k)) ^ 3))) +
        (1 +
          Ck C₁₇ ρ₀ E c₈ * k * (1 / δ) ^ 2 *
            (Real.log (2 / (1 * (c₈ * δ ^ 2 / (8 * k)) ^ 3)) + Cm * Real.log (2 / εₛ))) :=
  by
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < c₈ * δ ^ 2 / (8 * k) := by positivity
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hx1 : c₈ * δ ^ 2 / (8 * k) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨hc0, hcen⟩ := sb_center (c₈ := c₈) hC₁₇ hρ₀ hρ₁ hE hc₈ hk hL hx0 hx1
  obtain ⟨hms0, hms⟩ := sb_step hC₁₇ hρ₀ hρ₁ hE hc₈ hk0 hδ hx0 hx1 rfl
  obtain ⟨hml0, hml⟩ :=
    sb_last (C₁₇ := C₁₇) (ρ₀ := ρ₀) (E := E) hC₁₇ hρ₀ hρ₁ hE hc₈ hk0 hδ hx0 hx1 hεₛ hεₛ1 hCm
  have h1 := (ceil_le' hc0).trans hcen
  have h2 := ceil_le' hms0
  have h3 := ceil_le' hml0
  replace h2 :
    (⌈(E - 1) * Real.log (1 / (c₈ * δ ^ 2 / (8 * k))) / (c₈ * δ ^ 2 / (2 * k))⌉₊ : ℝ) ≤
      Ck C₁₇ ρ₀ E c₈ * k * (1 / δ) ^ 2 * Real.log (2 / (1 * (c₈ * δ ^ 2 / (8 * k)) ^ 3)) +
        1 :=
    by linarith
  replace h3 :
    (⌈Cm * Real.log (1 / εₛ) / (c₈ * δ ^ 2 / (2 * k))⌉₊ : ℝ) ≤
      Ck C₁₇ ρ₀ E c₈ * k * (1 / δ) ^ 2 *
          (Real.log (2 / (1 * (c₈ * δ ^ 2 / (8 * k)) ^ 3)) + Cm * Real.log (2 / εₛ)) +
        1 :=
    by linarith
  have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h2 hm0
  push_cast at h4 ⊢
  linarith

/--
the turns for large `k` (`capture_large`) against the form of `turn_count`, with `C_c = 4/c₈`
-/
lemma large_bound {C₁₇ c₈ δ L a₁' aL'' : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hc₈ : 0 < c₈) (hδ : 0 < δ)
    (_hL : 0 ≤ L) (ha₁ : 1 ≤ a₁') (haL : 0 ≤ aL'') (m : ℕ) :
    ((⌈2 * L ^ 2 + C₁₇ * √L + C₁₇ * a₁'⌉₊ + (m + 1) * ⌈4 * a₁' / (c₈ * δ ^ 2)⌉₊ +
            ⌈4 * aL'' / (c₈ * δ ^ 2)⌉₊ :
          ℕ) :
        ℝ) ≤
      (2 * L ^ 2 + C₁₇ * √L + C₁₇ * a₁' + 1) +
          ((m + 1 : ℕ) : ℝ) * (1 + 4 / c₈ * (1 / δ) ^ 2 * a₁') +
        (1 + 4 / c₈ * (1 / δ) ^ 2 * aL'') :=
  by
  have e1 : ∀ a : ℝ, 4 * a / (c₈ * δ ^ 2) = 4 / c₈ * (1 / δ) ^ 2 * a := fun a => by
    field_simp
  rw [e1, e1]
  have h1 := ceil_le' (show 0 ≤ 2 * L ^ 2 + C₁₇ * √L + C₁₇ * a₁' by positivity)
  have h2 := ceil_le' (show 0 ≤ 4 / c₈ * (1 / δ) ^ 2 * a₁' by positivity)
  have h3 := ceil_le' (show 0 ≤ 4 / c₈ * (1 / δ) ^ 2 * aL'' by positivity)
  push_cast
  have hm0 : (0 : ℝ) ≤ m + 1 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 hm0
  linarith

/-! ## 17. Lemma 12.4 -/

/-- **[Jas26b, Lemma 12.4]**. The absolute inputs: `C_E` (Lemma 7.3), `C₂₀` (Lemma 12.2), `C₁₇`
(Proposition 11.3), `c₈`
((7.1)), `r_*` (`rs`, the initial step of Lemma 7.3), `ρ₃ ≤ r_*/4`, `ρ₀` (Lemma 6.9(d)), `C_m`
(the marks at `μ_*`). Then there
are `C₂₁` and `T₀` such that for every instance with `T ≥ T₀` (`T` stands for `B_δ + 1 + log N`,
of which only `B_δ ≤ T`,
`1/δ ≤ T`, `L² ≤ T`, `log(32/εₛ) ≤ 3T` are used) and `T^{C₂₁} ≤ N`, some turn `j ≤ T^{C₂₁}` has
the property: at every
parameter `μ = φ_*(s)`, `|s| < 1/2`, of the half disk of the last step some domain `U` about `α`
that contains none of the
marks `z_1, …, z_M` (`M = (l + 1)n`) captures the sides at turn `j` (Definition 12.3, `Captures`).
The hypotheses, in order:
* `Basic` (NEW: Lemma 4.1 with `j = 4N`, Lemma 5.3(a), ACCEPTED: Böttcher coordinates), `Dm ⊇ 𝔻 ∪
  D(ζ, εₛ)`;
* (7.1), NEW;
* Lemma 7.3(a) and (7.4) for `k ≥ B_δ^{C_E}`, NEW;
* Lemma 12.2 for `k ≥ B_δ^{C₂₀}` (see the report: its (12.3) is not formalized);
* the based disk `π₀ = πs 0` at the center, Lemma 6.9(d) on `D(0, ρ₀)`, the inverse lift `I₀ = Is
  0` there, NEW;
  at the center the critical orbit is the cycle `W`, NEW;
* the lifts `u^±(d)` of the rays at the center: `π₀(u) = y`, Proposition 11.3(b),(c), Lemma
  11.2(b), NEW;
* the distance of the marks at `μ_*`: `s_M ≥ εₛ^{C_m} s_n` (see the report). -/
theorem lemma_12_4 (hSch : MLC.Near.Schottky) (hS : Slodkowski) (CE C₂₀ : ℕ) (hCE : 1 ≤ CE)
    {C₁₇ c₈ rs ρ₃ ρ₀ Cm : ℝ}
    (hC₁₇ : 0 ≤ C₁₇) (hc₈ : 0 < c₈) (hc₈1 : c₈ ≤ 1) (hrs0 : 0 < rs) (hrs : rs ≤ 1 / 2)
        (hρ0 : 0 < ρ₃) (hρ : ρ₃ ≤ rs / 4)
    (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ ≤ 1) (hCm : 0 ≤ Cm) :
    ∃ C₂₁ : ℕ, ∃ T₀ : ℝ, ∀ (O : Obj) (Dm : Set ℂ) (N : ℕ), Basic O Dm N → 1 ≤ N →
      ∀ (ζ : ℂ) (δ εₛ Bδ L T : ℝ) (M : ℕ) (πs Is : ℂ → ℂ → ℂ) (u : Bool → ℝ → ℂ),
      ‖ζ‖ = 1 → 0 < δ → δ ≤ 1 → δ ≤ ‖1 - ζ‖ → 0 < εₛ → εₛ ≤ 1 → εₛ ≤ c₈ * δ ^ 2 → ball (0 : ℂ)
          1 ∪ ball ζ εₛ ⊆ Dm →
      T₀ ≤ T → 1 ≤ Bδ → Bδ ≤ T → 1 / δ ≤ T → 0 ≤ L → L ^ 2 ≤ T → Real.log (32 / εₛ) ≤ 3 * T →
      O.n ≤ M → M + (N + 2) * O.n ≤ 4 * N * O.n →
      (∀ μ ∈ Pi c₈ ζ δ, ‖deriv (O.F μ) (O.α μ)‖⁻¹ ≤ 1 - c₈ * δ ^ 2 / O.k) →
      (Bδ ^ CE ≤ O.k → ∀ μ ∈ Pi c₈ ζ δ, DiskAt O μ (πs μ) (Is μ) (Bδ ^ CE) (1 - c₈ * δ ^ 2 / (2 *
          O.k))) →
      (Bδ ^ CE ≤ O.k → Eq74 O Dm (Pi c₈ ζ δ ∩ Dm) rs Bδ CE πs) →
      (Bδ ^ C₂₀ ≤ O.k → ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ a : ℝ, Bδ ^ C₂₀ * (1 + Real.log (2 / (1 - r)))
          ^ 2 ≤ a → a < O.k →
        ∀ v ∈ Dk O.k a, ∀ j : Fin M, πs ((r : ℂ) * ζ) v ≠ O.z (j + 1) ((r : ℂ) * ζ)) →
      DifferentiableOn ℂ (πs 0) (ball 0 1) → πs 0 0 = O.α 0 → InjOn (πs 0) (ball 0 ρ₀) →
      (∀ v ∈ ball (0 : ℂ) ρ₀, ∀ l, 1 ≤ l → l ≤ O.n → πs 0 v ≠ O.z l 0) →
      ContinuousOn (Is 0) (ball 0 ρ₀) → MapsTo (Is 0) (ball 0 ρ₀) (ball 0 1) → Is 0 0 = 0 →
      (∀ v ∈ ball (0 : ℂ) ρ₀, O.F 0 (πs 0 (Is 0 v)) = πs 0 v) →
      (∀ i, 1 ≤ i → i ≤ O.n → ∃ j, O.z i 0 = O.w j 0) →
      (∀ σ, ∀ d ∈ Icc (0 : ℝ) ((N + 2) * O.n : ℕ), πs 0 (u σ d) = O.y σ d 0) →
      (∀ σ d (x : ℝ), 1 ≤ x → x < O.k / 2 → O.n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * x)
          ≤ d → u σ d ∈ Dk O.k x) →
      (∀ σ d (x : ℝ), 0 < x → x ≤ 1 / 4 → O.n * (2 * L ^ 2 + C₁₇ * √L + C₁₇ * O.k * Real.log (2 /
          x)) ≤ d →
        ‖u σ d‖ ≤ x) →
      (∀ σ d, O.n * (2 * L ^ 2 + C₁₇ * √L) ≤ d → u σ (d + O.n) = Is 0 (u σ d)) →
      εₛ ^ Cm * rad O O.n (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) ≤ rad O M (((1 - εₛ / 16 : ℝ) : ℂ) * ζ) →
      T ^ C₂₁ ≤ N →
      ∃ j : ℕ, (j : ℝ) ≤ T ^ C₂₁ ∧ ∀ s ∈ ball (0 : ℂ) (1 / 2), ∃ (U : Set ℂ) (g : ℂ → ℂ),
        (∀ i : Fin M, O.z (i + 1) (lastStep ζ εₛ s) ∉ U) ∧
        Captures (O.F (lastStep ζ εₛ s)) O.n (O.α (lastStep ζ εₛ s)) (fun σ d => O.y σ d (lastStep
            ζ εₛ s)) U j g := by
  obtain ⟨E, hE3, hE⟩ := half_disk_small hSch
  have hK := Ck_nonneg hC₁₇ hρ₀ hρ₁ (by linarith : (0 : ℝ) ≤ E) hc₈
  obtain ⟨E₀, C₂₁, T₀, hT₀, htc⟩ := MLC.LoopLength.turn_count CE C₂₀ (Cc := 4 / c₈) (Cn :=
      2 + 24 / ρ₃)
    (Ck := Ck C₁₇ ρ₀ E c₈) (Cm := Cm) (c₁₀ := 1) hC₁₇ (by positivity) (by positivity)
        hK hCm hc₈ hc₈1 one_pos le_rfl
  refine ⟨C₂₁, T₀, fun O Dm N B hN ζ δ εₛ Bδ L T M πs Is u hζ hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hT hB1
      hBT hδT hL hLT hΛ hnM hM
    h71 h73 h74 h122 hπd hπ0 h69 hπz hIc hIm hI0 hIe hz0 hlift h113b h113c h112 hmarks hTN => ?_⟩
  have hk2 : (2 : ℝ) ≤ O.k := by exact_mod_cast B.two_le
  have hk1 : (1 : ℝ) ≤ O.k := by linarith
  have hΛ₂0 : 0 ≤ Real.log (2 / εₛ) := Real.log_nonneg (by rw [le_div_iff₀ hεₛ]; linarith)
  have hΛ₂ : Real.log (2 / εₛ) ≤ Real.log (32 / εₛ) := Real.log_le_log (by positivity)
      (by gcongr; norm_num)
  have hT0 : 0 ≤ T := by linarith
  have hSt : ∀ m : ℕ, (m : ℝ) ≤ 1 + 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) → ((m + 1 : ℕ) : ℝ)
      ≤ (2 + 24 / ρ₃) * (1 + T) := by
    intro m hm
    have h1 : max 0 (Real.log (16 / εₛ)) ≤ 3 * T :=
      max_le (by linarith) ((Real.log_le_log (by positivity) (by gcongr; norm_num)).trans hΛ)
    have h2 : 8 / ρ₃ * max 0 (Real.log (16 / εₛ)) ≤ 8 / ρ₃ * (3 * T) := mul_le_mul_of_nonneg_left
        h1 (by positivity)
    have h3 : 8 / ρ₃ * (3 * T) = 24 / ρ₃ * T := by ring
    have h4 : 0 ≤ 24 / ρ₃ := by positivity
    push_cast
    nlinarith
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hy : c₈ * δ ^ 2 / (2 * O.k) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  by_cases hk : T ^ E₀ ≤ (O.k : ℝ)
  · -- large `k`
    obtain ⟨hkCE, hkC20, h2a1, h2aL, haLk, -⟩ := (htc T Bδ δ L _ _ 0 O.k hT hB1 hBT hδ hδ1 hδT hL
        hLT hΛ₂0 hΛ₂ hΛ
      le_rfl (by positivity) hk1).1 hk _ _ _ _ _ rfl rfl rfl rfl rfl
    have e32 : 2 / (1 - (1 - εₛ / 16)) = 32 / εₛ :=
      by rw [sub_sub_cancel, div_div_eq_mul_div]; norm_num
    have h122' := h122 hkC20 (1 - εₛ / 16) (by linarith) (by linarith)
        _ (by rw [e32]; exact le_max_right _ _) haLk
    obtain ⟨m, hm, hcap⟩ := capture_large B hN hS hζ hc₈ hδ hδ1 hζδ hεₛ hεₛ1 hεₛc hDm hrs0 hrs hρ0
        hρ hCE hB1 hy
      (h73 hkCE) (h74 hkCE) hC₁₇ hlift h113b h112 hM h122' (le_max_left _ _) h2a1 h2aL
    have htc1 := (htc T Bδ δ L _ _ ((m + 1 : ℕ) : ℝ) O.k hT hB1 hBT hδ hδ1 hδT hL hLT hΛ₂0 hΛ₂ hΛ
        (by positivity)
      (hSt m hm) hk1).1 hk _ _ _ _ _ rfl rfl rfl rfl rfl
    have ha1 : 1 ≤ (Bδ * Bδ ^ CE) ^ CE := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hB1
        (one_le_pow₀ hB1))
    have hJ := large_bound hC₁₇ hc₈ hδ hL ha1
      (show 0 ≤ (Bδ * (Bδ * max (Bδ ^ CE) (Bδ ^ C₂₀ * (1 + Real.log (32 / εₛ)) ^ 2)) ^ CE)
          ^ CE by positivity) m
    refine ⟨_, hJ.trans htc1.2.2.2.2.2, hcap _ rfl ?_⟩
    exact_mod_cast (hJ.trans htc1.2.2.2.2.2).trans hTN
  · -- small `k`
    push Not at hk
    obtain ⟨m, hm, hcap⟩ := capture_small B hN hE (by linarith) hζ hc₈ hc₈1 hδ hδ1 hζδ hεₛ hεₛ1
        hεₛc hDm hrs0 hrs hρ0 hρ
      h71 hz0 hρ₀ hρ₁ hπd hπ0 h69 hπz hIc hIm hI0 hIe hlift h113c h112 hC₁₇ hM hnM hCm hmarks
    have htc1 := (htc T Bδ δ L _ _ ((m + 1 : ℕ) : ℝ) O.k hT hB1 hBT hδ hδ1 hδT hL hLT hΛ₂0 hΛ₂ hΛ
        (by positivity)
      (hSt m hm) hk1).2 hk _ _ rfl rfl
    have hJ := small_bound (k := O.k) (E := E) hC₁₇ hρ₀ hρ₁ (by linarith) hc₈ hc₈1 hk2 hδ hδ1 hL
        hεₛ hεₛ1 hCm m
    refine ⟨_, hJ.trans htc1, hcap _ rfl ?_⟩
    exact_mod_cast (hJ.trans htc1).trans hTN

end MLC.Transport
