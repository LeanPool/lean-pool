/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.MandelbrotLocalConnectivity.Mandelbrot
public import LeanPool.MandelbrotLocalConnectivity.SiblingAngles

/-! # The rays of the sibling at the center of `H`, [Jas26b, Lemma 14.2]

Everything is at one center `c = c_H`, of period `n`. The concrete objects are: the filled Julia
set `K c`, the immediate basins
`basin c i` of `w_i = f^i(0)`, the inverse Böttcher map `φ` of the exterior of `K c`, with the
external rays
`ray φ x = {φ(s e(x)) : s > 1}`, and the inverse internal coordinates `β i = b_i⁻¹` on the closed
disk. `sector φ s t v` is the
component, of the complement of the rays of angles `s < t` and of their landing point `v`, that
contains the rays between.

Main results: `rays_a` (Lemma 14.2(a)), `rays_bc` (Lemma 14.2(b), (c) and the last assertion);
`lemma_14_2` is their
conjunction. The proof is that of Appendix B.5. -/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRays

/-! ## Definitions -/

/-- `e(t) = e^{2πit}` -/
noncomputable def e (t : ℝ) : ℂ := exp (2 * π * I * t)

/-- the filled Julia set -/
def K (c : ℂ) : Set ℂ := {z | Bornology.IsBounded (range fun j : ℕ => (f c)^[j] z)}

/--
`D_i`, the immediate basin of `w_i = f^i(0)` at a center: the component of the interior of `K_c`
that contains `w_i`
-/
noncomputable def basin (c : ℂ) (i : ℕ) : Set ℂ :=
  connectedComponentIn (interior (K c)) ((f c)^[i] 0)

/-- the external ray `R_c(x)` -/
noncomputable def ray (φ : ℂ → ℂ) (x : ℝ) : Set ℂ := (fun s : ℝ => φ (s * e x)) '' Ioi 1

/-- `R_c(x)` lands at `p` -/
def Lands (φ : ℂ → ℂ) (x : ℝ) (p : ℂ) : Prop := Tendsto (fun s : ℝ => φ (s * e x)) (𝓝[>] 1) (𝓝 p)

/--
the internal ray of angle `y`, without the center; `b` is the inverse of the internal coordinate
-/
noncomputable def iray (b : ℂ → ℂ) (y : ℝ) : Set ℂ :=
  (fun s : ℝ => b (s * e y)) '' Ioo 0 1

/-- the arm of a basin, `{b_i ∈ [0, 1)}` -/
def arm (b : ℂ → ℂ) : Set ℂ := (fun r : ℝ => b r) '' Ico 0 1

/-- two rays with a point `v` -/
noncomputable def cut (φ : ℂ → ℂ) (s t : ℝ) (v : ℂ) : Set ℂ := ray φ s ∪ ray φ t ∪ {v}

/--
the component of the complement of `cut φ s t v` that contains the point `φ(2 e((s+t)/2))` of the
middle ray between
-/
noncomputable def sector (φ : ℂ → ℂ) (s t : ℝ) (v : ℂ) : Set ℂ :=
  connectedComponentIn (cut φ s t v)ᶜ (φ ((2 : ℝ) * e ((s + t) / 2)))

/--
`(s, t)` is a complementary arc of the set of angles of the rays that land at `v`. Angles are real
numbers here, and the set
of angles at `v` is invariant under `x ↦ x + 1`. -/
def Consec (φ : ℂ → ℂ) (s t : ℝ) (v : ℂ) : Prop :=
  s < t ∧ Lands φ s v ∧ Lands φ t v ∧ ∀ u ∈ Ioo s t, ¬Lands φ u v

/-- the angle `A/(2^n - 1)` -/
noncomputable def th (n A : ℕ) : ℝ := A / ((2 : ℝ) ^ n - 1)

/-- the cycle of `α` -/
def verts (c α : ℂ) : Set ℂ := range fun j : ℕ => (f c)^[j] α

/-- `Γ`, the arm of `D₁` with `c_H` and the vertex -/
def Gam (b : ℂ → ℂ) : Set ℂ := (fun r : ℝ => b r) '' Icc 0 1

/--
The dynamics at a center `c` of period `n`. All fields are PROVED where used (`SibRay.center_of`).
-/
structure Center (c : ℂ) (n : ℕ) (φ : ℂ → ℂ) (β : ℕ → ℂ → ℂ) : Prop where
  /-- definition of a center of period `n` -/
  per : minimalPeriod (f c) 0 = n
  /--
  Böttcher [Mil90, 6.7, 17.3]: `K_c` is connected, so `φ` is a conformal map of `|w| > 1` onto the
  complement of `K_c` …
  -/
  φ_cont : ContinuousOn φ {w | 1 < ‖w‖}
  φ_inj : InjOn φ {w | 1 < ‖w‖}
  φ_image : φ '' {w | 1 < ‖w‖} = (K c)ᶜ
  /-- … that fixes `∞` … -/
  φ_infty : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)
  /-- … and conjugates `w ↦ w²` to `f`. -/
  φ_conj : ∀ w, 1 < ‖w‖ → f c (φ w) = φ (w ^ 2)
  /--
  Carathéodory; the closed basins are Jordan disks [Mil00b, Lemma 4.6]: `b_i⁻¹` extends to a
  homeomorphism of the closed disk
    onto the closed basin. -/
  β_cont : ∀ i < n, ContinuousOn (β i) (closedBall 0 1)
  β_inj : ∀ i < n, InjOn (β i) (closedBall 0 1)
  /--
  Riemann mapping, Böttcher's theorem for the superattracting cycle [Mil90, 6.7] (Lemma 5.1(a) of
  the paper at a center)
  -/
  β_image : ∀ i < n, β i '' ball 0 1 = basin c i
  β_zero : ∀ i < n, β i 0 = (f c)^[i] 0
  /--
  `b_{i+1} ∘ f = b_i` for `i ≠ 0` and `b_1 ∘ f = b_0²`; the bases `b_i = 1` of the arms are fixed
  by this normalization
  -/
  β_step :
    ∀ i < n,
      ∀ z ∈ ball (0 : ℂ) 1, f c (β i z) = β ((i + 1) % n) (if i = 0 then z ^ 2 else z)

/-- The orbit portrait of the vertices at `c_H`, with characteristic arc `(ϑ₀, ϑ₁)`; `α` is the
vertex at which the rays of
angles `ϑ₀, ϑ₁` land. All fields are **ACCEPTED** [Mil00b]: the portrait of the root of `H`
persists at `c_H`, a point of the wake
(Theorem 1.2). -/
structure Portrait (c : ℂ) (n k A B : ℕ) (φ : ℂ → ℂ) (α : ℂ) : Prop where
  two_le : 2 ≤ k
  /-- Lemma 2.7, Remark 6.4: the angles have period `n` under doubling, `ϑ₀ = A/(2^n-1)`, `ϑ₁ =
  B/(2^n-1)`. (It is the part of
  Proposition 14.1(a) that the paper cites.) -/
  A_pos : 0 < A
  A_lt : A < B
  B_lt : B < 2 ^ n - 1
  /-- Theorem 1.2: the two rays land at one vertex -/
  land0 : Lands φ (th n A) α
  land1 : Lands φ (th n B) α
  /-- Lemma 2.7: exactly `k` rays land at each vertex -/
  card : ∀ v ∈ verts c α, {x ∈ Ico (0 : ℝ) 1 | Lands φ x v}.ncard = k
  /-- Lemma 2.6: `(ϑ₀, ϑ₁)` is the shortest complementary arc of all the sets of angles of the
  portrait -/
  short : ∀ v ∈ verts c α, ∀ s t, Consec φ s t v → th n B - th n A ≤ t - s
  /-- Theorem 1.1: the critical value lies in the sector that contains the rays with angles in
  `(ϑ₀, ϑ₁)` -/
  value : c ∈ sector φ (th n A) (th n B) α

/-- **NEW** [Jas26b, Lemma 5.2(a)], the parts used here. -/
structure Arms (c : ℂ) (n : ℕ) (φ : ℂ → ℂ) (β : ℕ → ℂ → ℂ) (α : ℂ) : Prop where
  /-- the arm of `D_i` lands at a vertex -/
  vertex : ∀ i < n, β i 1 ∈ verts c α
  /--
  arms and rays alternate at a vertex `v`: two arms that land at `v` do not lie between the same
  consecutive rays
  -/
  alternate :
    ∀ v ∈ verts c α,
      ∀ s t,
        Consec φ s t v →
          t < s + 1 →
            ∀ i < n,
              ∀ j < n,
                β i 1 = v →
                  β j 1 = v →
                    arm (β i) ⊆ sector φ s t v → arm (β j) ⊆ sector φ s t v → i = j

/-- Plane topology that Mathlib lacks. Both fields are **ACCEPTED** (textbook). -/
structure Plane (n A B : ℕ) (φ : ℂ → ℂ) (β : ℕ → ℂ → ℂ) (α : ℂ) : Prop where
  /--
  Jordan curve theorem on the sphere: the two rays with `α` and `∞` form a Jordan curve, and near
  `∞` the rays with angles in
    `(ϑ₀, ϑ₁)` and those with angles in `(ϑ₁, ϑ₀ + 1)` lie on different sides of it. So a ray that
    meets the side of the former
    is one of them, modulo `1`. (The converse is proved below.) -/
  sides :
    ∀ s x : ℝ,
      1 < s →
        φ (s * e x) ∈ sector φ (th n A) (th n B) α → ∃ m : ℤ, x + m ∈ Ioo (th n A) (th n B)
  /--
  One side of a Jordan curve on the sphere is a disk, and `Γ` is an arc in its closure with
  exactly one end, `α`, on the
    curve; without such an arc the disk is still simply connected. (That `Γ` lies in the sector
    except for `α`, its end, is
    proved below, `Hyp.vertex_eq`, `Hyp.b_mem`.) -/
  simply :
    β 1 1 = α →
      β 1 '' ball 0 1 ⊆ sector φ (th n A) (th n B) α →
        IsSimplyConnected (sector φ (th n A) (th n B) α \ Gam (β 1))

/-- **ACCEPTED** [Dou86, §7, Proposition 1]: tuning of angles at the boundary of the Fatou
component `D₁` of the critical value. If
`A/(2^n-1) < B/(2^n-1)` are the angles of the two rays adjacent to `D₁` at its root `b₁ = 1`, then
for digits `d`, not all equal, the
external ray of the angle `0.\overline{d}`, with `0` replaced by the word `A` and `1` by `B`,
lands where the internal ray of
angle `0.\overline{d}` does. The hypotheses that identify `A` and `B` are proved below (they are
Lemma 14.2(a)). -/
def Douady (n : ℕ) (φ : ℂ → ℂ) (β : ℕ → ℂ → ℂ) : Prop :=
  ∀ A B : ℕ, 0 < A → B < 2 ^ n - 1 → Consec φ (th n A) (th n B) (β 1 1) →
    β 1 '' ball 0 1 ⊆ sector φ (th n A) (th n B) (β 1 1) → ∀ d : List Bool, true ∈ d → false ∈ d →
      Lands φ (Sib.ang n (d.map fun b => if b then B else A)) (β 1 (e (Sib.ang 1 (d.map fun b =>
          if b then 1 else 0))))

/-! ## Elementary facts -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, show (2 * π * I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring];
  exact norm_exp_ofReal_mul_I _

lemma e_ne (t : ℝ) : e t ≠ 0 := exp_ne_zero _

@[fun_prop] lemma continuous_e : Continuous e := by unfold e; fun_prop

lemma e_pow (t : ℝ) (m : ℕ) : e t ^ m = e (m * t) := by
  rw [e, e, ← exp_natCast_mul]; congr 1; push_cast; ring

lemma e_eq {s t : ℝ} : e s = e t ↔ ∃ m : ℤ, s = t + m := by
  rw [e, e, exp_eq_exp_iff_exists_int]
  have h : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine exists_congr fun m => ?_
  rw [show (2 * π * I * t + m * (2 * π * I) : ℂ) = 2 * π * I * (t + m) by ring, mul_right_inj' h]
  exact_mod_cast Iff.rfl

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (t : ℝ) (m : ℤ) : e (t + m) = e t := e_eq.2 ⟨m, rfl⟩

lemma e_nat (t : ℝ) (m : ℕ) : e (m + t) = e t := e_eq.2 ⟨m, by push_cast; ring⟩

lemma norm_se {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : ‖(s : ℂ) * e x‖ = s := by
  rw [norm_mul, norm_e, mul_one, norm_real, Real.norm_of_nonneg hs]

lemma se_inj {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t) (h : (s : ℂ) * e x = t * e y) :
    s = t ∧ ∃ m : ℤ, x = y + m :=
  by
  have h1 := congrArg norm h
  rw [norm_se hs.le, norm_se ht.le] at h1
  subst h1
  exact ⟨rfl, e_eq.1 (mul_left_cancel₀ (by exact_mod_cast hs.ne') h)⟩

lemma lands_int {φ : ℂ → ℂ} {x : ℝ} {p : ℂ} (m : ℤ) : Lands φ (x + m) p ↔ Lands φ x p := by
  unfold Lands; rw [e_int]

lemma polar (w : ℂ) : ∃ t : ℝ, w = (‖w‖ : ℝ) * e t := by
  refine ⟨arg w / (2 * π), ?_⟩
  rw [e, show (2 * π * I * (arg w / (2 * π) : ℝ) : ℂ) = arg w * I by
    push_cast; field_simp [Real.pi_ne_zero]]
  exact (norm_mul_exp_arg_mul_I w).symm

lemma mem_K_of_per {c z : ℂ} {m : ℕ} (hm : 0 < m) (h : (f c)^[m] z = z) : z ∈ K c := by
  have h1 : (range fun j : ℕ => (f c)^[j] z) ⊆ (fun j => (f c)^[j] z) '' (Iio m) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨j % m, Nat.mod_lt _ hm, ?_⟩
    exact IsPeriodicPt.iterate_mod_apply (show IsPeriodicPt (f c) m z from h) j
  exact ((finite_Iio m).image _).isBounded.subset h1

lemma K_forward {c z : ℂ} (m : ℕ) (h : z ∈ K c) : (f c)^[m] z ∈ K c :=
  by
  refine
    Bornology.IsBounded.subset
      (show Bornology.IsBounded (range fun j : ℕ => (f c)^[j] z) from h) ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨j + m, by simp only [iterate_add_apply]⟩

lemma continuous_f (c : ℂ) : Continuous (f c) := by unfold f; fun_prop

lemma closure_comp {U : Set ℂ} {p z : ℂ} (hz : z ∈ closure (connectedComponentIn U p))
    (hU : z ∈ U) : z ∈ connectedComponentIn U p :=
  by
  have hp : p ∈ U := by
    by_contra h
    rw [connectedComponentIn_eq_empty h, closure_empty] at hz; exact hz
  have h1 : IsPreconnected (insert z (connectedComponentIn U p)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hz subset_closure)
  exact
    h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hp))
      (insert_subset hU (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-! ## The iterates away from the critical points -/

lemma f_inj {c q : ℂ} (hq : q ≠ 0) : ∃ U ∈ 𝓝 q, InjOn (f c) U :=
  by
  refine ⟨ball q ‖q‖, ball_mem_nhds _ (norm_pos_iff.2 hq), fun z hz w hw h => ?_⟩
  have h1 : (z - w) * (z + w) = 0 := by unfold f at h; linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · exfalso
    rw [mem_ball, dist_eq] at hz hw
    have h3 : 2 * ‖q‖ ≤ ‖z - q‖ + ‖w - q‖ := by
      calc
        2 * ‖q‖ = ‖(z - q) + (w - q)‖ := by
          rw [show (z - q) + (w - q) = -(2 * q) by linear_combination h2, norm_neg,
            norm_mul, Complex.norm_two]
        _ ≤ _ := norm_add_le _ _
    linarith

lemma iter_inj {c : ℂ} (m : ℕ) :
    ∀ q : ℂ, (∀ j < m, (f c)^[j] q ≠ 0) → ∃ U ∈ 𝓝 q, InjOn (f c)^[m] U := by
  induction m with
  | zero => exact fun q _ => ⟨univ, univ_mem, fun _ _ _ _ h => h⟩
  | succ m ih =>
    intro q h
    obtain ⟨U, hU, hUi⟩ := f_inj (c := c) (h 0 (by omega))
    obtain ⟨V, hV, hVi⟩ :=
      ih (f c q) fun j hj => by rw [← iterate_succ_apply]; exact h _ (by omega)
    refine
      ⟨U ∩ f c ⁻¹' V, inter_mem hU ((continuous_f c).continuousAt hV), fun z hz w hw e =>
        ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply] at e
    exact hUi hz.1 hw.1 (hVi hz.2 hw.2 e)

lemma iter_deriv {c : ℂ} (m : ℕ) :
    ∀ q : ℂ, (∀ j < m, (f c)^[j] q ≠ 0) → ∃ d ≠ 0, HasDerivAt (f c)^[m] d q := by
  induction m with
  | zero => exact fun q _ => ⟨1, one_ne_zero, by simpa using hasDerivAt_id q⟩
  | succ m ih =>
    intro q h
    obtain ⟨d, hd, h1⟩ :=
      ih (f c q) fun j hj => by rw [← iterate_succ_apply]; exact h _ (by omega)
    have h2 : HasDerivAt (f c) (2 * q) q := by
      unfold f
      simpa using (hasDerivAt_pow 2 q).add_const c
    exact
      ⟨d * (2 * q), mul_ne_zero hd (mul_ne_zero two_ne_zero (h 0 (by omega))), by
        rw [iterate_succ]; exact h1.comp q h2⟩

/-- uniqueness of lifts through `f^n`, over a set `Ω` without critical values -/
lemma lift_unique {c : ℂ} {n : ℕ} {Ω : Set ℂ}
    (hΩ : ∀ q, (f c)^[n] q ∈ Ω → ∀ j < n, (f c)^[j] q ≠ 0) {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) {u v : X → ℂ} (hu : ContinuousOn u S)
    (hv : ContinuousOn v S) (huv : ∀ x ∈ S, (f c)^[n] (u x) = (f c)^[n] (v x))
    (hm : ∀ x ∈ S, (f c)^[n] (u x) ∈ Ω) {a : X} (ha : a ∈ S) (hav : u a = v a) :
    EqOn u v S :=
  by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hu' : Continuous fun x : S => u x := continuousOn_iff_continuous_domRestrict.1 hu
  have hv' : Continuous fun x : S => v x := continuousOn_iff_continuous_domRestrict.1 hv
  have h1 : IsClopen {x : S | u x = v x} :=
    by
    refine ⟨isClosed_eq hu' hv', isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    obtain ⟨U, hU, hi⟩ := iter_inj n (u x) (hΩ _ (hm x x.property))
    have hx' : u x = v x := hx
    filter_upwards [hu'.continuousAt hU, hv'.continuousAt (hx' ▸ hU)] with y h1 h2
    exact hi h1 h2 (huv y y.property)
  have h2 := h1.eq_univ ⟨⟨a, ha⟩, hav⟩
  intro x hx
  have : (⟨x, hx⟩ : S) ∈ {x : S | u x = v x} := h2 ▸ mem_univ _
  exact this

/-- the same over a product of two intervals -/
lemma lift_strip {c : ℂ} {n : ℕ} {Ω : Set ℂ}
    (hΩ : ∀ q, (f c)^[n] q ∈ Ω → ∀ j < n, (f c)^[j] q ≠ 0) {S T : Set ℝ}
    (hS : IsPreconnected S) (hT : IsPreconnected T) (u v z : ℝ → ℝ → ℂ)
    (hu : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (S ×ˢ T))
    (hv : ContinuousOn (fun p : ℝ × ℝ => v p.1 p.2) (S ×ˢ T))
    (h1 : ∀ s ∈ S, ∀ x ∈ T, (f c)^[n] (u s x) = z s x)
    (h2 : ∀ s ∈ S, ∀ x ∈ T, (f c)^[n] (v s x) = z s x) (hz : ∀ s ∈ S, ∀ x ∈ T, z s x ∈ Ω)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ T) (hab : u a b = v a b) :
    ∀ s ∈ S, ∀ x ∈ T, u s x = v s x :=
  by
  have :=
    lift_unique hΩ (hS.prod hT) hu hv
      (fun p hp => (h1 _ hp.1 _ hp.2).trans (h2 _ hp.1 _ hp.2).symm)
      (fun p hp => by rw [h1 _ hp.1 _ hp.2]; exact hz _ hp.1 _ hp.2) (a := (a, b)) ⟨ha, hb⟩
      hab
  exact fun s hs x hx => this (x := (s, x)) ⟨hs, hx⟩

/--
branches of `f^{-m}` on a simply connected domain without critical values, by successive square
roots
-/
lemma branch_exists {c q : ℂ} {Ω : Set ℂ} (hO : IsOpen Ω) (hs : IsSimplyConnected Ω)
    (hΩ : ∀ j : ℕ, (f c)^[j] 0 ∉ Ω) (n : ℕ) (_hq : (f c)^[n] q ∈ Ω) :
    ∀ m ≤ n,
      ∃ g : ℂ → ℂ,
        ContinuousOn g Ω ∧
          (∀ z ∈ Ω, (f c)^[m] (g z) = z) ∧ g ((f c)^[n] q) = (f c)^[n - m] q :=
  by
  intro m
  induction m with
  | zero => exact fun _ => ⟨id, continuousOn_id, fun _ _ => rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨g, hg, hF, h0⟩ := ih (by omega)
    obtain ⟨r, hr, hr2⟩ :=
      exists_continuousOn_pow_eq hs hO (g := fun z => g z - c) (hg.sub continuousOn_const)
        (by
          rintro ⟨z, hz, h⟩
          have h1 : g z = c := sub_eq_zero.1 h
          have h2 := hF z hz
          have h4 : f c 0 = c := by simp [f]
          refine hΩ (m + 1) ?_
          have h5 : (f c)^[m] c = z := by rwa [h1] at h2
          rw [iterate_succ_apply, h4, h5]; exact hz)
        two_ne_zero
    have h3 : r ((f c)^[n] q) ^ 2 = ((f c)^[n - (m + 1)] q) ^ 2 := by
      rw [hr2, h0, show n - m = n - (m + 1) + 1 by omega, iterate_succ_apply', f]; ring
    have key : ∀ s : ℂ → ℂ, (∀ z, s z ^ 2 = g z - c) → ∀ z ∈ Ω, (f c)^[m + 1] (s z) = z :=
      fun s h z hz => by
      rw [iterate_succ_apply, show f c (s z) = g z by rw [f, h]; ring, hF z hz]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact ⟨r, hr, key r hr2, h4⟩
    · exact
        ⟨fun z => -r z, hr.neg, key _ fun z => by rw [neg_sq, hr2], by
          simp only [h4, neg_neg]⟩

/-! ## Landing rays -/

section
variable {c : ℂ} {n : ℕ} {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ} (hc : Center c n φ β)
include hc

lemma ray_cont : ContinuousOn (fun p : ℝ × ℝ => φ (p.1 * e p.2)) {p | 1 < p.1} := by
  refine hc.φ_cont.comp (by fun_prop) fun p hp => ?_
  have hp' : 1 < p.1 := hp
  rw [mem_ofPred_eq, norm_se (by linarith)]; exact hp'

lemma ray_notMem {s : ℝ} (hs : 1 < s) (x : ℝ) : φ (s * e x) ∉ K c :=
  by
  have h : φ (s * e x) ∈ φ '' {w | 1 < ‖w‖} :=
    mem_image_of_mem _ (by rw [mem_ofPred_eq, norm_se (by linarith)]; exact hs)
  rwa [hc.φ_image] at h

lemma ray_inj {s t x y : ℝ} (hs : 1 < s) (ht : 1 < t) (h : φ (s * e x) = φ (t * e y)) :
    s = t ∧ ∃ m : ℤ, x = y + m :=
  se_inj (by linarith) (by linarith)
    (hc.φ_inj (by rw [mem_ofPred_eq, norm_se (by linarith)]; exact hs)
      (by rw [mem_ofPred_eq, norm_se (by linarith)]; exact ht) h)

lemma φ_iter (m : ℕ) {w : ℂ} (hw : 1 < ‖w‖) : (f c)^[m] (φ w) = φ (w ^ 2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', ih,
      hc.φ_conj _ (by rw [norm_pow]; exact one_lt_pow₀ hw (by positivity)), ← pow_mul,
      pow_succ]

/-- `f^m` maps the point at `s` of `R_c(x)` to the point at `s^{2^m}` of `R_c(2^m x)` -/
lemma ray_iter (m : ℕ) {s : ℝ} (hs : 1 < s) (x : ℝ) :
    (f c)^[m] (φ (s * e x)) = φ ((s ^ 2 ^ m : ℝ) * e (2 ^ m * x)) := by
  rw [φ_iter hc m (by rw [norm_se (by linarith)]; exact hs), mul_pow, e_pow]; push_cast; rfl

lemma lands_iter (m : ℕ) {x : ℝ} {p : ℂ} (h : Lands φ x p) :
    Lands φ (2 ^ m * x) ((f c)^[m] p) :=
  by
  have hN : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : Tendsto (fun s : ℝ => s ^ (((2 ^ m : ℕ) : ℝ)⁻¹)) (𝓝[>] 1) (𝓝[>] 1) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun s : ℝ => s ^ (((2 ^ m : ℕ) : ℝ)⁻¹)) 1 :=
        Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
      have h2 := this.tendsto; rw [Real.one_rpow] at h2;
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.one_lt_rpow hs (by positivity)
  refine ((((continuous_f c).iterate m).tendsto p).comp (h.comp h1)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  simp only [comp_apply]
  rw [ray_iter hc m (Real.one_lt_rpow hs' (by positivity)),
    Real.rpow_inv_natCast_pow (by linarith) (by positivity)]

lemma lands_notInterior {x : ℝ} {p : ℂ} (h : Lands φ x p) : p ∉ interior (K c) := fun hp =>
  by
  obtain ⟨s, h1, h2⟩ :=
    ((h.eventually (isOpen_interior.mem_nhds hp)).and self_mem_nhdsWithin).exists
  exact ray_notMem hc h2 x (interior_subset h1)

lemma isClosed_ray {x : ℝ} {p : ℂ} (h : Lands φ x p) : IsClosed (ray φ x ∪ { p }) :=
  by
  let g : ℝ → ℂ := fun s => if 1 < s then φ (s * e x) else p
  let h' : ℝ → ℂ := fun t => g (1 + |t|)
  have hg : ContinuousOn g (Ici 1) := by
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.1 hs) with rfl | hs'
    · have h2 : ContinuousWithinAt g (Ioi 1) (1 : ℝ) :=
        by
        have : Tendsto g (𝓝[>] 1) (𝓝 p) :=
          h.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            simp only [g]
            rw [ite_eq_left (mem_Ioi.1 hs)])
        simpa [ContinuousWithinAt, g] using this
      rw [← insert_Ioi]; exact continuousWithinAt_insert_self.2 h2
    · have h1 : ContinuousAt (fun s : ℝ => φ (s * e x)) s :=
        by
        have :=
          (ray_cont hc).continuousAt
            ((isOpen_lt continuous_const continuous_fst).mem_nhds
              (show ((s, x) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 1 < p.1} from hs'))
        exact ContinuousAt.comp (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) this (by fun_prop)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hs'] with y hy; simp only [g];
      rw [ite_eq_left (mem_Ioi.1 hy)]
  have h1 : Continuous h' := hg.comp_continuous (by fun_prop) fun t => by simp
  have h2 : Tendsto h' (cocompact ℝ) (cocompact ℂ) :=
    by
    have a1 : Tendsto (fun t : ℝ => 1 + |t|) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_norm_cocompact_atTop (E := ℝ))
    have a2 : Tendsto (fun s : ℝ => φ (s * e x)) atTop (cocompact ℂ) :=
      by
      rw [← Metric.cobounded_eq_cocompact]
      refine hc.φ_infty.comp ?_
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs; rw [norm_se hs, id]
    refine (a2.comp a1).congr' ?_
    filter_upwards [a1.eventually (eventually_gt_atTop 1)] with t ht
    simp only [h', g, comp_apply]; rw [ite_eq_left ht]
  have h3 := (isProperMap_iff_tendsto_cocompact.2 ⟨h1, h2⟩).isClosedMap.isClosed_range
  have h4 : range h' = ray φ x ∪ { p } := by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : 1 < 1 + |t|
      · left; exact ⟨1 + |t|, ht, by simp only [h', g]; rw [ite_eq_left ht]⟩
      · right; simp only [h', g]; rw [ite_eq_right ht]; rfl
    · rintro (⟨s, hs, rfl⟩ | rfl)
      · have hs' : (1 : ℝ) < s := hs
        refine ⟨s - 1, ?_⟩
        have : 1 + |s - 1| = s := by rw [abs_of_pos (by linarith)]; ring
        simp only [h', this, g]; rw [ite_eq_left hs']
      · exact ⟨0, by simp [h', g]⟩
  rwa [h4] at h3

end

/-! ## Lemma 14.2(a) -/

/-- all the hypotheses but (c) -/
structure Hyp (c : ℂ) (n k A B : ℕ) (φ : ℂ → ℂ) (β : ℕ → ℂ → ℂ) (α : ℂ) : Prop where
  cen : Center c n φ β
  por : Portrait c n k A B φ α
  arms : Arms c n φ β α
  plane : Plane n A B φ β α

namespace Hyp
variable {c : ℂ} {n k A B : ℕ} {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ} {α : ℂ} (h : Hyp c n k A B φ β α)
include h

/-- `Σ` -/
local notation "Sg" => sector φ (th n A) (th n B) α
/-- its boundary -/
local notation "Ct" => cut φ (th n A) (th n B) α

lemma pow_bound : (1 : ℝ) ≤ A ∧ (A : ℝ) + 1 ≤ B ∧ (B : ℝ) + 2 ≤ 2 ^ n := by
  have h1 := h.por.A_pos
  have h2 := h.por.A_lt
  have h3 := h.por.B_lt
  have h4 : B + 2 ≤ 2 ^ n := by omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h4⟩

lemma n_pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have := h.por.B_lt; rw [h0] at this; simp at this
  · exact h0

lemma one_lt : 1 < n := by
  by_contra h1
  have h2 : n = 1 := by have := h.n_pos; omega
  have h3 := h.por.B_lt
  have h4 := h.por.A_pos
  have h5 := h.por.A_lt
  rw [h2] at h3; omega

lemma th_bounds : 0 < th n A ∧ th n A < th n B ∧ th n B < 1 := by
  obtain ⟨h1, h2, h3⟩ := h.pow_bound
  have h4 : (0 : ℝ) < 2 ^ n - 1 := by linarith
  unfold th
  exact ⟨by positivity, div_lt_div_of_pos_right (by linarith) h4, by rw [div_lt_one h4]; linarith⟩

omit h in
/-- `2^n ϑ ≡ ϑ` -/
lemma th_double (hn : 0 < n) (D : ℕ) : 2 ^ n * th n D = th n D + (D : ℤ) := by
  have h1 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  have h2 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  unfold th; push_cast; field_simp; ring

lemma α_fix : (f c)^[n] α = α := by
  have h1 := lands_iter h.cen n h.por.land0
  rw [th_double h.n_pos, lands_int] at h1
  exact tendsto_nhds_unique h1 h.por.land0

lemma vert_fix {v : ℂ} (hv : v ∈ verts c α) : (f c)^[n] v = v := by
  obtain ⟨j, rfl⟩ := hv
  simp only
  rw [← iterate_add_apply, add_comm, iterate_add_apply, h.α_fix]

lemma vert_K {v : ℂ} (hv : v ∈ verts c α) : v ∈ K c := mem_K_of_per h.n_pos (h.vert_fix hv)

omit h in
lemma α_mem : α ∈ verts c α := ⟨0, rfl⟩

lemma ray_K {z : ℂ} {x : ℝ} (hz : z ∈ ray φ x) : z ∉ K c := by
  obtain ⟨s, hs, rfl⟩ := hz; exact ray_notMem h.cen hs x

lemma cut_K {z : ℂ} (hz : z ∈ Ct) (hK : z ∈ K c) : z = α := by
  rcases hz with (hz | hz) | hz
  · exact absurd hK (h.ray_K hz)
  · exact absurd hK (h.ray_K hz)
  · exact hz

lemma cut_int {z : ℂ} (hz : z ∈ interior (K c)) : z ∉ Ct := fun h1 => by
  have h2 := h.cut_K h1 (interior_subset hz)
  exact lands_notInterior h.cen h.por.land0 (h2 ▸ hz)

lemma cut_closed : IsClosed Ct := by
  have h1 := (isClosed_ray h.cen h.por.land0).union (isClosed_ray h.cen h.por.land1)
  have h2 : ray φ (th n A) ∪ {α} ∪ (ray φ (th n B) ∪ {α}) = Ct := by
    unfold cut; rw [union_union_union_comm, union_self]
  rwa [h2] at h1

lemma Sg_open : IsOpen Sg := h.cut_closed.isOpen_compl.connectedComponentIn

omit h in
lemma Sg_cut {z : ℂ} (hz : z ∈ Sg) : z ∉ Ct := connectedComponentIn_subset _ _ hz

lemma Sg_conn : IsConnected Sg := ⟨⟨c, h.por.value⟩, isPreconnected_connectedComponentIn⟩

omit h in
lemma closure_Sg {z : ℂ} (hz : z ∈ closure Sg) : z ∈ Sg ∨ z ∈ Ct := by
  by_cases h1 : z ∈ Ct
  · exact Or.inr h1
  · exact Or.inl (closure_comp hz h1)

omit h in
/-- a connected set that meets `Σ` and misses its boundary lies in `Σ` -/
lemma conn_sub {S : Set ℂ} (hS : IsPreconnected S) (hd : ∀ z ∈ S, z ∉ Ct) {p : ℂ}
    (hp : p ∈ S) (hpS : p ∈ Sg) : S ⊆ Sg :=
  by
  unfold sector at hpS ⊢
  rw [connectedComponentIn_eq hpS]
  exact hS.subset_connectedComponentIn hp hd

/-- the rays with angles strictly between lie in `Σ` -/
lemma ray_mem {s x : ℝ} (hs : 1 < s) (hx : x ∈ Ioo (th n A) (th n B)) : φ (s * e x) ∈ Sg :=
  by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  have h1 :
    IsPreconnected
      ((fun p : ℝ × ℝ => φ (p.1 * e p.2)) '' (Ioi 1 ×ˢ Ioo (th n A) (th n B))) :=
    (isPreconnected_Ioi.prod isPreconnected_Ioo).image _
      ((ray_cont h.cen).mono fun p hp => hp.1)
  have hno : ∀ t : ℝ, 1 < t → ∀ y ∈ Ioo (th n A) (th n B), φ (t * e y) ∉ Ct :=
    by
    rintro t ht y hy ((⟨r, hr, h2⟩ | ⟨r, hr, h2⟩) | h2)
    · obtain ⟨-, m, hm⟩ := ray_inj h.cen hr ht h2
      have a1 : (m : ℝ) < 0 := by linarith [hy.1]
      have a2 : (-1 : ℝ) < m := by linarith [hy.2]
      have a3 : m < 0 := by exact_mod_cast a1
      have a4 : -1 < m := by exact_mod_cast a2
      omega
    · obtain ⟨-, m, hm⟩ := ray_inj h.cen hr ht h2
      have a1 : (0 : ℝ) < m := by linarith [hy.2]
      have a2 : (m : ℝ) < 1 := by linarith [hy.1]
      have a3 : 0 < m := by exact_mod_cast a1
      have a4 : m < 1 := by exact_mod_cast a2
      omega
    · exact ray_notMem h.cen ht y (by rw [mem_singleton_iff.1 h2]; exact h.vert_K α_mem)
  have hmid : (th n A + th n B) / 2 ∈ Ioo (th n A) (th n B) := ⟨by linarith, by linarith⟩
  have h2 : φ ((2 : ℝ) * e ((th n A + th n B) / 2)) ∈ Sg :=
    mem_connectedComponentIn (hno 2 (by norm_num) _ hmid)
  refine
    conn_sub h1 ?_ ⟨(2, (th n A + th n B) / 2), ⟨by norm_num [mem_Ioi], hmid⟩, rfl⟩ h2
      ⟨(s, x), ⟨hs, hx⟩, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hno _ hp.1 _ hp.2

/-- two rays at one vertex, with angles in `[0, 1)`, are at least `ϑ₁ - ϑ₀` apart -/
lemma gap {v : ℂ} (hv : v ∈ verts c α) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hst : s < t)
    (h1 : Lands φ s v) (h2 : Lands φ t v) : th n B - th n A ≤ t - s := by
  set T := {x ∈ Ico (0 : ℝ) 1 | Lands φ x v} with hT
  have hTf : T.Finite := by
    refine finite_of_ncard_ne_zero ?_
    rw [h.por.card v hv]; have := h.por.two_le; omega
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := Set.exists_min_image {x ∈ T | s < x} id (hTf.subset (sep_subset _
      _)) ⟨t, ⟨ht, h2⟩, hst⟩
  have h3 := h.por.short v hv s u ⟨hu2, h1, hu1.2, fun w hw hwv => by
    have := hu3 w ⟨⟨⟨hs.1.trans hw.1.le, hw.2.trans hu1.1.2⟩, hwv⟩, hw.1⟩
    exact absurd hw.2 (not_lt.2 this)⟩
  have h4 := hu3 t ⟨⟨ht, h2⟩, hst⟩
  simp only [id] at h4
  linarith

/-- `(ϑ₀, ϑ₁)` is a complementary arc at `α` -/
lemma consec : Consec φ (th n A) (th n B) α := by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  refine ⟨b2, h.por.land0, h.por.land1, fun u hu hl => ?_⟩
  have := h.gap α_mem ⟨b1.le, b2.trans b3⟩ ⟨(b1.trans hu.1).le, hu.2.trans b3⟩ hu.1 h.por.land0 hl
  linarith [hu.2]

/-- **no vertex lies in `Σ`** -/
lemma vert_notMem {v : ℂ} (hv : v ∈ verts c α) : v ∉ Sg := fun hS =>
  by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  have key :
    ∀ x ∈ {x ∈ Ico (0 : ℝ) 1 | Lands φ x v}, x ∈ Ioo (th n A) (th n B) :=
    by
    rintro x ⟨hx, hl⟩
    obtain ⟨s, h1, h2⟩ :=
      ((hl.eventually (h.Sg_open.mem_nhds hS)).and self_mem_nhdsWithin).exists
    obtain ⟨m, hm⟩ := h.plane.sides s x h2 h1
    have a1 : (-1 : ℝ) < m := by linarith [hm.1, hx.2]
    have a2 : (m : ℝ) < 1 := by linarith [hm.2, hx.1]
    have a3 : -1 < m := by exact_mod_cast a1
    have a4 : m < 1 := by exact_mod_cast a2
    have a5 : m = 0 := by omega
    simpa [a5] using hm
  have h2 : 1 < {x ∈ Ico (0 : ℝ) 1 | Lands φ x v}.ncard := by
    rw [h.por.card v hv]; exact h.por.two_le
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    (one_lt_ncard_iff (finite_of_ncard_ne_zero (by omega))).1 h2
  have k1 := key x hx
  have k2 := key y hy
  rcases lt_or_gt_of_ne hxy with h3 | h3
  · linarith [h.gap hv hx.1 hy.1 h3 hx.2 hy.2, k1.1, k2.2]
  · linarith [h.gap hv hy.1 hx.1 h3 hy.2 hx.2, k1.2, k2.1]

/-- a basin whose center lies in `Σ` lies in `Σ` -/
lemma basin_sub {i : ℕ} (hi : i < n) (hw : (f c)^[i] 0 ∈ Sg) : β i '' ball 0 1 ⊆ Sg :=
  by
  have h0 : (f c)^[i] 0 ∈ β i '' ball 0 1 := ⟨0, by simp, h.cen.β_zero i hi⟩
  rw [h.cen.β_image i hi] at h0 ⊢
  exact
    conn_sub isPreconnected_connectedComponentIn
      (fun z hz => h.cut_int (connectedComponentIn_subset _ _ hz)) h0 hw

lemma β_closure {i : ℕ} (hi : i < n) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    β i z ∈ closure (β i '' ball 0 1) :=
  by
  have h1 : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
  exact ((h.cen.β_cont i hi z hz).mono ball_subset_closedBall).mem_closure_image h1

/-- … and its arm lands at `α` -/
lemma vertex_eq {i : ℕ} (hi : i < n) (hw : (f c)^[i] 0 ∈ Sg) : β i 1 = α :=
  by
  have h1 := h.arms.vertex i hi
  rcases
    closure_Sg (closure_mono (h.basin_sub hi hw) (h.β_closure (z := 1) hi (by simp))) with
    h2 | h2
  · exact absurd h2 (h.vert_notMem h1)
  · exact h.cut_K h2 (h.vert_K h1)

omit h in
lemma c_eq : (f c)^[1] 0 = c := by simp [f]

lemma w1 : (f c)^[1] 0 ∈ Sg := by rw [c_eq]; exact h.por.value

lemma arm_sub {i : ℕ} (hi : i < n) (hw : (f c)^[i] 0 ∈ Sg) : arm (β i) ⊆ Sg :=
  by
  rintro _ ⟨r, hr, rfl⟩
  exact
    h.basin_sub hi hw
      ⟨r, by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2, rfl⟩

/-- `Σ` contains no point of the critical orbit but `c` -/
lemma crit {j : ℕ} (hj : (f c)^[j] 0 ∈ Sg) : (f c)^[j] 0 = c := by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  have h1 : (f c)^[j] 0 = (f c)^[j % n] 0 := by rw [← h.cen.per, iterate_mod_minimalPeriod_eq]
  rw [h1] at hj ⊢
  have hi := Nat.mod_lt j h.n_pos
  have h2 := h.arms.alternate α α_mem _ _ h.consec (by linarith) _ hi 1 h.one_lt (h.vertex_eq hi hj)
    (h.vertex_eq h.one_lt h.w1) (h.arm_sub hi hj) (h.arm_sub h.one_lt h.w1)
  rw [h2, c_eq]

/-- the rays with `α` are the whole boundary of `Σ` -/
lemma frontier_eq : frontier Sg = Ct :=
  by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  have hray : ∀ x ∈ Icc (th n A) (th n B), ∀ s : ℝ, 1 < s → φ (s * e x) ∈ closure Sg :=
    by
    intro x hx s hs
    have h1 : ContinuousAt (fun p : ℝ × ℝ => φ (p.1 * e p.2)) (s, x) :=
      (ray_cont h.cen).continuousAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hs)
    have h2 : ContinuousAt (fun y : ℝ => φ (s * e y)) x :=
      ContinuousAt.comp (f := fun y : ℝ => ((s, y) : ℝ × ℝ)) h1 (by fun_prop)
    have h3 : x ∈ closure (Ioo (th n A) (th n B)) := by rwa [closure_Ioo b2.ne]
    exact
      closure_mono (image_subset_iff.2 fun y hy => h.ray_mem hs hy)
        (h2.continuousWithinAt.mem_closure_image h3)
  rw [h.Sg_open.frontier_eq]
  ext z; constructor
  · rintro ⟨h1, h2⟩; exact (closure_Sg h1).resolve_left h2
  · intro hz
    refine ⟨?_, fun h1 => Sg_cut h1 hz⟩
    rcases hz with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hz
    · exact hray _ ⟨le_rfl, b2.le⟩ s hs
    · exact hray _ ⟨b2.le, le_rfl⟩ s hs
    · rw [mem_singleton_iff.1 hz]
      refine isClosed_closure.mem_of_tendsto h.por.land0 ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using hray _ ⟨le_rfl, b2.le⟩ s hs

/-- **Lemma 14.2(a).** `α₁ = b₁⁻¹(1)`. -/
theorem rays_a :
    (Lands φ (th n A) (β 1 1) ∧ Lands φ (th n B) (β 1 1)) ∧
      (IsOpen (sector φ (th n A) (th n B) (β 1 1)) ∧
          IsConnected (sector φ (th n A) (th n B) (β 1 1)) ∧
            frontier (sector φ (th n A) (th n B) (β 1 1)) =
              ray φ (th n A) ∪ ray φ (th n B) ∪ {β 1 1}) ∧
        basin c 1 ⊆ sector φ (th n A) (th n B) (β 1 1) ∧
          (∀ j : ℕ, (f c)^[j] 0 ∈ sector φ (th n A) (th n B) (β 1 1) ↔ (f c)^[j] 0 = c) ∧
            ∀ x ∈ Ico (0 : ℝ) 1,
              ray φ x ⊆ sector φ (th n A) (th n B) (β 1 1) ↔ th n A < x ∧ x < th n B :=
  by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  rw [h.vertex_eq h.one_lt h.w1]
  refine
    ⟨⟨h.por.land0, h.por.land1⟩, ⟨h.Sg_open, h.Sg_conn, h.frontier_eq⟩, ?_, fun j =>
      ⟨h.crit, fun h1 => by rw [h1]; exact h.por.value⟩, ?_⟩
  · rw [← h.cen.β_image 1 h.one_lt]; exact h.basin_sub h.one_lt h.w1
  · intro x hx
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · obtain ⟨m, hm⟩ := h.plane.sides 2 x (by norm_num) (h1 ⟨2, by norm_num [mem_Ioi], rfl⟩)
      have a1 : (-1 : ℝ) < m := by linarith [hm.1, hx.2]
      have a2 : (m : ℝ) < 1 := by linarith [hm.2, hx.1]
      have a3 : -1 < m := by exact_mod_cast a1
      have a4 : m < 1 := by exact_mod_cast a2
      have a5 : m = 0 := by omega
      simpa [a5] using hm
    · rintro _ ⟨s, hs, rfl⟩; exact h.ray_mem hs h1

/-! ## Lemma 14.2(b): the branches -/

/-- `Ω = Σ \ Γ` -/
local notation "Om" => sector φ (th n A) (th n B) α \ Gam (β 1)

/-- in the coordinate `b₁` the return is `b ↦ b²`, on the closed disk -/
lemma β_ret {z : ℂ} (hz : ‖z‖ ≤ 1) : (f c)^[n] (β 1 z) = β 1 (z ^ 2) :=
  by
  have h1n := h.one_lt
  have h1 : EqOn (fun z => (f c)^[n] (β 1 z)) (fun z => β 1 (z ^ 2)) (ball 0 1) :=
    by
    intro z hz
    have hj : ∀ j, j + 1 < n → (f c)^[j] (β 1 z) = β (j + 1) z :=
      by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro h2
        rw [iterate_succ_apply', ih (by omega), h.cen.β_step _ (by omega) z hz,
          ite_eq_right (by omega), Nat.mod_eq_of_lt h2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only
    rw [iterate_succ_apply', iterate_succ_apply', hj m (by omega),
      h.cen.β_step _ (by omega) z hz, ite_eq_right (by omega), Nat.mod_self,
      h.cen.β_step 0 (by omega) z hz, ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]
  have hsq : MapsTo (fun z : ℂ => z ^ 2) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢; rw [norm_pow];
    exact pow_le_one₀ (norm_nonneg _) hz
  have hb := h.cen.β_cont 1 h1n
  exact
    h1.of_subset_closure (((continuous_f c).iterate n).comp_continuousOn hb)
      (hb.comp (by fun_prop) hsq) ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero]) (mem_closedBall_zero_iff.2 hz)

lemma α_eq : β 1 1 = α := h.vertex_eq h.one_lt h.w1

lemma Gam_compact : IsCompact (Gam (β 1)) :=
  by
  refine
    isCompact_Icc.image_of_continuousOn
      ((h.cen.β_cont 1 h.one_lt).comp (by fun_prop) fun r hr => ?_)
  rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2

lemma Om_open : IsOpen Om := h.Sg_open.sdiff h.Gam_compact.isClosed

/-- `Ω` contains no critical value of `F` -/
lemma no_crit (j : ℕ) : (f c)^[j] 0 ∉ Om := fun hj => by
  refine hj.2 ?_
  rw [h.crit hj.1]
  exact ⟨0, by simp, by simp only [ofReal_zero]; rw [h.cen.β_zero 1 h.one_lt, c_eq]⟩

lemma noncrit (q : ℂ) (hq : (f c)^[n] q ∈ Om) : ∀ j < n, (f c)^[j] q ≠ 0 := fun j hj h0 =>
  by
  have h1 : (f c)^[n] q = (f c)^[n - j] ((f c)^[j] q) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hj.le]
  rw [h1, h0] at hq
  exact h.no_crit _ hq

lemma Om_simply : IsSimplyConnected Om :=
  h.plane.simply h.α_eq (h.basin_sub h.one_lt h.w1)

lemma b_Gam {s y : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    β 1 (s * e y) ∉ Gam (β 1) := by
  rintro ⟨r, hr, h1⟩
  have h2 :=
    h.cen.β_inj 1 h.one_lt
      (by rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact hr.2)
      (by rw [mem_closedBall_zero_iff, norm_se hs.le]; exact hs1) h1
  have hr0 : 0 < r := by
    rcases eq_or_lt_of_le hr.1 with h3 | h3
    · rw [← h3, ofReal_zero] at h2
      exact absurd h2.symm (mul_ne_zero (by exact_mod_cast hs.ne') (e_ne y))
    · exact h3
  obtain ⟨-, m, hm⟩ :=
    se_inj hr0 hs (show (r : ℂ) * e 0 = s * e y by rw [e_zero, mul_one]; exact h2)
  have a1 : (-1 : ℝ) < m := by linarith [hy.2]
  have a2 : (m : ℝ) < 0 := by linarith [hy.1]
  have a3 : -1 < m := by exact_mod_cast a1
  have a4 : m < 0 := by exact_mod_cast a2
  omega

lemma b_mem {s y : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    β 1 (s * e y) ∈ Om :=
  ⟨h.basin_sub h.one_lt h.w1
      ⟨_, by rw [mem_ball_zero_iff, norm_se hs.1.le]; exact hs.2, rfl⟩,
    h.b_Gam hs.1 hs.2.le hy⟩

/-- the points of `∂D₁` that are periodic under `F`, except `α₁`, lie in `Ω` -/
lemma bd_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) {m : ℕ} (hm : 0 < m)
    (hp : (f c)^[m] (β 1 (e y)) = β 1 (e y)) : β 1 (e y) ∈ Om :=
  by
  have h0 := h.b_Gam one_pos le_rfl hy
  rw [ofReal_one, one_mul] at h0
  refine ⟨?_, h0⟩
  rcases
    closure_Sg
      (closure_mono (h.basin_sub h.one_lt h.w1)
        (h.β_closure (z := e y) h.one_lt (by simp [norm_e]))) with
    h2 | h2
  · exact h2
  · refine absurd ?_ h0
    rw [h.cut_K h2 (mem_K_of_per hm hp), ← h.α_eq]
    exact ⟨1, by simp, by simp⟩

/-- half of the angle and the square root of the modulus: a preimage in `D₁` -/
lemma ret_half {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) (i : ℕ) :
    (f c)^[n] (β 1 (√s * e ((i + y) / 2))) = β 1 (s * e y) := by
  rw [h.β_ret (by rw [norm_se (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 hs.2),
    mul_pow, e_pow, show ((2 : ℕ) : ℝ) * ((i + y) / 2) = i + y by push_cast; ring, e_nat, ←
    ofReal_pow, Real.sq_sqrt hs.1]

/--
**the branch `g_i`** of `F^{-1}` on `Ω`: it maps `Ω` into itself, and acts on the internal rays as
stated
-/
lemma branch (i : ℕ) :
    ∃ g : ℂ → ℂ,
      ContinuousOn g Om ∧
        (∀ z ∈ Om, (f c)^[n] (g z) = z) ∧
          MapsTo g Om Om ∧
            ∀ s ∈ Ioo (0 : ℝ) 1,
              ∀ y ∈ Ioo (0 : ℝ) 1, g (β 1 (s * e y)) = β 1 (√s * e ((i + y) / 2)) :=
  by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hq := h.ret_half (Ioo_subset_Icc_self hh) (1 / 2) i
  set q := β 1 (√(1 / 2) * e ((i + 1 / 2) / 2)) with hqdef
  have hqO : (f c)^[n] q ∈ Om := by rw [hq]; exact h.b_mem hh hh
  obtain ⟨g, g1, g2, g3⟩ := branch_exists h.Om_open h.Om_simply h.no_crit n hqO n le_rfl
  rw [Nat.sub_self, iterate_zero, id] at g3
  have hsq : ∀ s ∈ Ioo (0 : ℝ) 1, √s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨Real.sqrt_pos.2 hs.1, by rw [Real.sqrt_lt' one_pos]; simpa using hs.2⟩
  have hqS : q ∈ Sg :=
    h.basin_sub h.one_lt h.w1
      ⟨_, by rw [mem_ball_zero_iff, norm_se (Real.sqrt_nonneg _)]; exact (hsq _ hh).2, rfl⟩
  refine ⟨g, g1, g2, ?_, ?_⟩
  · -- `F` maps the boundary of `Σ` into itself, and `Γ` into itself
    have k1 : ∀ z ∈ Ct, (f c)^[n] z ∈ Ct :=
      by
      have k0 : ∀ D : ℕ, ∀ z ∈ ray φ (th n D), (f c)^[n] z ∈ ray φ (th n D) :=
        by
        rintro D _ ⟨s, hs, rfl⟩
        have hs' : (1 : ℝ) < s := hs
        refine ⟨s ^ 2 ^ n, one_lt_pow₀ hs' (by positivity), ?_⟩
        simp only
        rw [ray_iter h.cen n hs', th_double h.n_pos, e_int]
      rintro z ((hz | hz) | hz)
      · exact Or.inl (Or.inl (k0 A z hz))
      · exact Or.inl (Or.inr (k0 B z hz))
      · right; rw [mem_singleton_iff.1 hz, h.α_fix]; rfl
    have k2 : ∀ z ∈ Gam (β 1), (f c)^[n] z ∈ Gam (β 1) :=
      by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨r ^ 2, ⟨by positivity, pow_le_one₀ hr.1 hr.2⟩, ?_⟩
      simp only
      rw [h.β_ret (by rw [norm_real, Real.norm_of_nonneg hr.1]; exact hr.2), ofReal_pow]
    have k3 : g '' Om ⊆ Sg :=
      by
      refine
        conn_sub (h.Om_simply.isPathConnected.isConnected.isPreconnected.image _ g1) ?_
          ⟨_, hqO, g3⟩ hqS
      rintro _ ⟨z, hz, rfl⟩ hgz
      have := k1 _ hgz
      rw [g2 z hz] at this
      exact Sg_cut hz.1 this
    intro z hz
    refine ⟨k3 ⟨z, hz, rfl⟩, fun hgz => ?_⟩
    have := k2 _ hgz
    rw [g2 z hz] at this
    exact hz.2 this
  · have hb := h.cen.β_cont 1 h.one_lt
    have k1 :
      ContinuousOn (fun p : ℝ × ℝ => β 1 (p.1 * e p.2)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      hb.comp (by fun_prop) fun p hp => by
        rw [mem_closedBall_zero_iff, norm_se hp.1.1.le]
        exact hp.1.2.le
    have k2 :
      ContinuousOn (fun p : ℝ × ℝ => β 1 (√p.1 * e ((i + p.2) / 2)))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      hb.comp (by fun_prop) fun p hp => by
        rw [mem_closedBall_zero_iff, norm_se (Real.sqrt_nonneg _)]; exact (hsq _ hp.1).2.le
    refine
      lift_strip h.noncrit isPreconnected_Ioo isPreconnected_Ioo
        (fun s y => g (β 1 (s * e y))) (fun s y => β 1 (√s * e ((i + y) / 2)))
        (fun s y => β 1 (s * e y)) (g1.comp k1 fun p hp => h.b_mem hp.1 hp.2) k2
        (fun s hs y hy => g2 _ (h.b_mem hs hy))
        (fun s hs y hy => h.ret_half (Ioo_subset_Icc_self hs) y i)
        (fun s hs y hy => h.b_mem hs hy) hh hh ?_
    change g (β 1 ((1 / 2 : ℝ) * e (1 / 2))) = q
    rw [← hq, g3]

/-- the branches are holomorphic -/
lemma branch_diff {g : ℂ → ℂ} (g1 : ContinuousOn g Om)
    (g2 : ∀ z ∈ Om, (f c)^[n] (g z) = z) : DifferentiableOn ℂ g Om :=
  by
  intro z hz
  obtain ⟨d, hd, h1⟩ := iter_deriv n (g z) (h.noncrit _ (by rw [g2 z hz]; exact hz))
  exact
    (HasDerivAt.of_local_left_inverse (g1.continuousAt (h.Om_open.mem_nhds hz)) h1 hd
        (by
          filter_upwards [h.Om_open.mem_nhds hz] with w hw using
            g2 w hw)).differentiableAt.differentiableWithinAt

/-! ## The action on the external rays -/

lemma ray_Om {s x : ℝ} (hs : 1 < s) (hx : x ∈ Ioo (th n A) (th n B)) : φ (s * e x) ∈ Om :=
  by
  refine ⟨h.ray_mem hs hx, ?_⟩
  rintro ⟨r, hr, h1⟩
  refine ray_notMem h.cen hs x ?_
  rw [← h1]
  rcases eq_or_lt_of_le hr.2 with h2 | h2
  · simp only [h2, ofReal_one]; rw [h.α_eq]; exact h.vert_K α_mem
  · have h3 : β 1 (r : ℂ) ∈ β 1 '' ball 0 1 :=
      ⟨r, by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr.1]; exact h2, rfl⟩
    rw [h.cen.β_image 1 h.one_lt] at h3
    exact interior_subset (connectedComponentIn_subset _ _ h3)

omit h in
lemma root_gt {s : ℝ} (hs : 1 < s) : 1 < s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) :=
  Real.one_lt_rpow hs (by positivity)

omit h in
lemma root_pow {s : ℝ} (hs : 1 < s) : (s ^ (((2 ^ n : ℕ) : ℝ)⁻¹)) ^ 2 ^ n = s :=
  Real.rpow_inv_natCast_pow (by linarith) (by positivity)

/-- `F` maps the ray of angle `(j + x)/2^n` to that of angle `x` -/
lemma ret_ray {s : ℝ} (hs : 1 < s) (x : ℝ) (j : ℕ) :
    (f c)^[n] (φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((j + x) / 2 ^ n))) = φ (s * e x) := by
  rw [ray_iter h.cen n (root_gt hs), root_pow hs, mul_div_cancel₀ _ (by positivity), e_nat]

/--
a branch of `F^{-1}` that maps `Ω` into itself is a branch of `w ↦ w^{1/2^n}` in the Böttcher
coordinate
-/
lemma ext_action {g : ℂ → ℂ} (g1 : ContinuousOn g Om) (g2 : ∀ z ∈ Om, (f c)^[n] (g z) = z) :
    ∃ j : ℕ,
      j < 2 ^ n ∧
        ∀ s : ℝ,
          1 < s →
            ∀ x ∈ Ioo (th n A) (th n B),
              g (φ (s * e x)) = φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((j + x) / 2 ^ n)) :=
  by
  obtain ⟨b1, b2, b3⟩ := h.th_bounds
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ Ioo (th n A) (th n B) := nonempty_Ioo.2 b2
  have h2 : (1 : ℝ) < 2 := by norm_num
  set z₀ := φ ((2 : ℝ) * e x₀) with hz₀
  have hz : z₀ ∈ Om := h.ray_Om h2 hx₀
  have h3 : g z₀ ∉ K c := fun h4 =>
    by
    have := K_forward n h4
    rw [g2 _ hz] at this
    exact ray_notMem h.cen h2 x₀ this
  obtain ⟨w, hw, hw2⟩ : g z₀ ∈ φ '' {w | 1 < ‖w‖} := by rw [h.cen.φ_image]; exact h3
  have hw1 : 1 < ‖w‖ := hw
  obtain ⟨t, ht⟩ := polar w
  have h4 : (f c)^[n] (g z₀) = φ ((‖w‖ ^ 2 ^ n : ℝ) * e (2 ^ n * t)) := by
    rw [← hw2, ← ray_iter h.cen n hw1, ← ht]
  rw [g2 _ hz] at h4
  obtain ⟨h5, m, hm⟩ := ray_inj h.cen h2 (one_lt_pow₀ hw1 (by positivity)) h4
  have hN : (0 : ℤ) < 2 ^ n := by positivity
  have hN' : (2 : ℝ) ^ n ≠ 0 := by positivity
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-m) hN.ne')
  have hj2 : (j : ℤ) < 2 ^ n := hj ▸ Int.emod_lt_of_pos _ hN
  have hdiv := Int.emod_add_mul_ediv (-m) (2 ^ n)
  rw [hj] at hdiv
  have hdiv' : (j : ℝ) + 2 ^ n * ((-m / 2 ^ n : ℤ) : ℝ) = -m := by exact_mod_cast hdiv
  have h6 : e t = e ((j + x₀) / 2 ^ n) := e_eq.2 ⟨-m / 2 ^ n, by field_simp; linarith⟩
  have h7 : (2 : ℝ) ^ (((2 ^ n : ℕ) : ℝ)⁻¹) = ‖w‖ := by
    rw [h5]
    exact Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity)
  refine ⟨j, by exact_mod_cast hj2, ?_⟩
  have k1 :
    ContinuousOn
      (fun p : ℝ × ℝ => ((p.1 ^ (((2 ^ n : ℕ) : ℝ)⁻¹), (j + p.2) / 2 ^ n) : ℝ × ℝ))
      (Ioi (1 : ℝ) ×ˢ Ioo (th n A) (th n B)) :=
    (continuous_fst.continuousOn.rpow_const fun p hp =>
          Or.inl
            (by
              have : (1 : ℝ) < p.1 := hp.1
              linarith)).prodMk
      (by fun_prop)
  have k2 := (ray_cont h.cen).comp k1 fun p hp => root_gt hp.1
  have k3 :
    ContinuousOn (fun p : ℝ × ℝ => φ (p.1 * e p.2))
      (Ioi (1 : ℝ) ×ˢ Ioo (th n A) (th n B)) :=
    (ray_cont h.cen).mono fun p hp => hp.1
  refine
    lift_strip h.noncrit isPreconnected_Ioi isPreconnected_Ioo (fun s x => g (φ (s * e x)))
      (fun s x => φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((j + x) / 2 ^ n)))
      (fun s x => φ (s * e x)) (g1.comp k3 fun p hp => h.ray_Om hp.1 hp.2) k2
      (fun s hs x hx => g2 _ (h.ray_Om hs hx)) (fun s hs x _ => h.ret_ray hs x j)
      (fun s hs x hx => h.ray_Om hs hx) (mem_Ioi.2 h2) hx₀ ?_
  change g z₀ = φ (((2 : ℝ) ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((j + x₀) / 2 ^ n))
  rw [h7, ← h6, ← ht, hw2]

/-- the integer `j_i` is found from one pair of rays that land together -/
lemma ident {g : ℂ → ℂ} (g1 : ContinuousOn g Om) {i j C : ℕ} (hj : j < 2 ^ n) (hC : C < 2 ^ n)
    (g3 : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, g (β 1 (s * e y)) = β 1 (√s * e ((i + y) / 2)))
    (g4 : ∀ s : ℝ, 1 < s → ∀ x ∈ Ioo (th n A) (th n B),
      g (φ (s * e x)) = φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((j + x) / 2 ^ n)))
    {x y : ℝ} (hx : x ∈ Ioo (th n A) (th n B)) (hy : y ∈ Ioo (0 : ℝ) 1) (hP : β 1 (e y) ∈ Om)
    (h1 : Lands φ x (β 1 (e y))) (h2 : Lands φ ((C + x) / 2 ^ n) (β 1 (e ((i + y) / 2)))) : j =
        C := by
  have hb := h.cen.β_cont 1 h.one_lt
  have hgc : ContinuousAt g (β 1 (e y)) := g1.continuousAt (h.Om_open.mem_nhds hP)
  -- radial limits in `D₁`
  have rad : ∀ y : ℝ, Tendsto (fun s : ℝ => β 1 (s * e y)) (𝓝[<] 1) (𝓝 (β 1 (e y))) := fun y => by
    have k1 : ContinuousWithinAt (β 1) (closedBall 0 1) ((1 : ℝ) * e y) :=
      hb _ (by rw [mem_closedBall_zero_iff, norm_se one_pos.le])
    have k2 : Tendsto (fun s : ℝ => (s : ℂ) * e y) (𝓝[<] 1) (𝓝[closedBall 0 1] ((1 : ℝ) * e y)) :=
        by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun s : ℝ => (s : ℂ)
          * e y).tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one'
          ℝ))] with s hs hs0
      rw [mem_closedBall_zero_iff, norm_se (mem_Ioi.1 hs0).le]; exact (mem_Iio.1 hs).le
    have := k1.tendsto.comp k2
    rwa [ofReal_one, one_mul] at this
  have hsqrt : Tendsto (fun s : ℝ => √s) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      rwa [Real.sqrt_one] at this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [mem_Iio, Real.sqrt_lt' one_pos]; simpa using hs
  have hgP : g (β 1 (e y)) = β 1 (e ((i + y) / 2)) := by
    refine tendsto_nhds_unique (hgc.tendsto.comp (rad y)) (((rad ((i + y) / 2)).comp hsqrt).congr'
        ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one'
        ℝ))] with s hs hs0
    exact (g3 s ⟨hs0, hs⟩ y hy).symm
  -- both rays land at `P' = g(P)`
  have hroot : Tendsto (fun s : ℝ => s ^ (((2 ^ n : ℕ) : ℝ)⁻¹)) (𝓝[>] 1) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuousAt_rpow_const 1 (((2 ^ n : ℕ) : ℝ)⁻¹) (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using root_gt hs
  have l1 : Tendsto (fun s : ℝ => φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((j + x) / 2 ^ n))) (𝓝[>]
      1) (𝓝 (β 1 (e ((i + y) / 2)))) := by
    rw [← hgP]
    refine (hgc.tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using g4 s hs x hx
  have l2 := h2.comp hroot
  -- `F` is injective near `P'`
  have hF : (f c)^[n] (β 1 (e ((i + y) / 2))) ∈ Om := by
    have := h.ret_half (s := 1) (by simp) y i
    rw [Real.sqrt_one, ofReal_one, one_mul, one_mul] at this
    rw [this]; exact hP
  obtain ⟨U, hU, hi⟩ := iter_inj n _ (h.noncrit _ hF)
  obtain ⟨s, ⟨s1, s2⟩, hs⟩ := (((l1.eventually hU).and (l2.eventually hU)).and
      self_mem_nhdsWithin).exists
  have hs' : (1 : ℝ) < s := hs
  have h5 := hi s1 s2 (by simp only [comp_apply]; rw [h.ret_ray hs', h.ret_ray hs'])
  obtain ⟨-, m, hm⟩ := ray_inj h.cen (root_gt hs') (root_gt hs') h5
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h6 : (j : ℝ) = C + 2 ^ n * m := by field_simp at hm; linarith
  have h7 : (j : ℤ) = C + 2 ^ n * m := by exact_mod_cast h6
  have h8 : (j : ℤ) % 2 ^ n = C % 2 ^ n := by rw [h7, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj), Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast hC)] at h8
  exact_mod_cast h8

/-! ## Lemma 14.2(c), the integers `j₀ = A`, `j₁ = B`, and the last assertion -/

omit h in
/-- `γ_j = 0.\overline{A^{j-1} B A^{q-j}}` (Proposition 14.1(c)) -/
lemma gam_ang (hn : 1 ≤ n) (A B : ℕ) {q j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q) :
    Sib.ang n (List.replicate (j - 1) A ++ B :: List.replicate (q - j) A) = Sib.gam n A B q j := by
  have := Sib.ang_sub (A := A) (B := B) hn h1 hj
  unfold Sib.gam; linarith

omit h in
/-- `0.\overline{0^{j-1} 1 0^{q-j}} = 2^{q-j}/(2^q - 1)` -/
lemma int_ang {q j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ q) :
    Sib.ang 1 (List.replicate (j - 1) 0 ++ 1 :: List.replicate (q - j) 0) =
      2 ^ (q - j) / (2 ^ q - 1) :=
  by
  have := Sib.ang_sub (n := 1) (A := 0) (B := 1) le_rfl h1 hj
  simpa using this

/-- **Lemma 14.2(c)**, from Douady's theorem and (a) -/
theorem rays_c (hD : Douady n φ β) (d : List Bool) (h1 : true ∈ d) (h0 : false ∈ d) :
    Lands φ (Sib.ang n (d.map fun b => if b then B else A))
      (β 1 (e (Sib.ang 1 (d.map fun b => if b then 1 else 0)))) := by
  refine hD A B h.por.A_pos h.por.B_lt ?_ ?_ d h1 h0
  · rw [h.α_eq]; exact h.consec
  · rw [h.α_eq]; exact h.basin_sub h.one_lt h.w1

/-- the ray of angle `γ_j` lands at the point of `∂D₁` of internal angle `2^{q-j}/(2^q-1)`
-/
lemma land_gam (hD : Douady n φ β) {q j : ℕ} (hq : 2 ≤ q) (h1 : 1 ≤ j) (hj : j ≤ q) :
    Lands φ (Sib.gam n A B q j) (β 1 (e (2 ^ (q - j) / (2 ^ q - 1)))) :=
  by
  have :=
    h.rays_c hD (List.replicate (j - 1) false ++ true :: List.replicate (q - j) false)
      (by simp)
      (by
        simp only [List.mem_append, List.mem_cons, List.mem_replicate]
        rcases Nat.lt_or_ge j 2 with h2 | h2
        · right; right; exact ⟨by omega, trivial⟩
        · left; exact ⟨by omega, trivial⟩)
  simp only [List.map_append, List.map_cons, List.map_replicate, Bool.false_eq_true,
    ite_false, ite_true] at this
  rwa [gam_ang h.n_pos A B h1 hj, int_ang h1 hj] at this

lemma gam_mem {q j : ℕ} (hq : 2 ≤ q) (h1 : 1 ≤ j) (hj : j ≤ q) :
    Sib.gam n A B q j ∈ Ioo (th n A) (th n B) :=
  by
  obtain ⟨a, -, b⟩ := Sib.gam_bounds h.n_pos h.por.A_lt h.por.B_lt hq h1 hj
  exact ⟨by unfold th; linarith, b⟩

/-- `0.\overline{BA} = (B + 0.\overline{AB})/2^n` -/
lemma gam_BA : (B + Sib.gam n A B 2 2) / 2 ^ n = Sib.gam n A B 2 1 := by
  obtain ⟨h1, h2, h3⟩ := h.pow_bound
  have e1 : (2 : ℝ) ^ (n * 2) = 2 ^ n * 2 ^ n := by rw [mul_two, pow_add]
  have h4 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have h5 : ((2 : ℝ) ^ n) ^ 2 - 1 ≠ 0 := by nlinarith
  have h6 : (2 : ℝ) ^ n ≠ 0 := by positivity
  unfold Sib.gam
  rw [show n * (2 - 2) = 0 by simp, show n * (2 - 1) = n by simp, e1]
  generalize (2 : ℝ) ^ n = N at *
  rw [← sq, pow_zero]; field_simp; ring

/-- `P_{1/3}`, `P_{2/3}` have period two under `F` -/
lemma per_two {y : ℝ} (m : ℕ) (hm : 4 * y = y + m) :
    (f c)^[n + n] (β 1 (e y)) = β 1 (e y) := by
  rw [iterate_add_apply, h.β_ret (norm_e y).le, h.β_ret (by rw [norm_pow, norm_e, one_pow]),
    e_pow, e_pow, show ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * y) = m + y by push_cast; linarith,
    e_nat]

/-- **the integers `j_i`**: `j₀ = A`, `j₁ = B` -/
lemma ext_i (hD : Douady n φ β) {g : ℂ → ℂ} (g1 : ContinuousOn g Om)
    (g2 : ∀ z ∈ Om, (f c)^[n] (g z) = z) {i C : ℕ} (hi : (i = 0 ∧ C = A) ∨ (i = 1 ∧ C = B))
    (g3 :
      ∀ s ∈ Ioo (0 : ℝ) 1,
        ∀ y ∈ Ioo (0 : ℝ) 1, g (β 1 (s * e y)) = β 1 (√s * e ((i + y) / 2))) :
    ∀ s : ℝ,
      1 < s →
        ∀ x ∈ Ioo (th n A) (th n B),
          g (φ (s * e x)) = φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e ((C + x) / 2 ^ n)) :=
  by
  obtain ⟨j, hj, g4⟩ := h.ext_action g1 g2
  have hA := h.por.A_lt
  have hB := h.por.B_lt
  have l1 := h.land_gam hD (q := 2) (j := 1) le_rfl le_rfl (by omega)
  have l2 := h.land_gam hD (q := 2) (j := 2) le_rfl (by omega) le_rfl
  rw [show ((2 : ℝ) ^ (2 - 1) / (2 ^ 2 - 1)) = 2 / 3 by norm_num] at l1
  rw [show ((2 : ℝ) ^ (2 - 2) / (2 ^ 2 - 1)) = 1 / 3 by norm_num] at l2
  have hn := h.n_pos
  have key : j = C := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine
        h.ident g1 hj (by omega) g3 g4 (h.gam_mem le_rfl le_rfl (by omega))
          (by norm_num : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1)
          (h.bd_mem (by norm_num) (by omega) (h.per_two 2 (by norm_num))) l1 ?_
      rw [← Sib.gam_succ h.n_pos (by omega),
        show (((0 : ℕ) : ℝ) + 2 / 3) / 2 = 1 / 3 by norm_num];
      exact l2
    · refine
        h.ident g1 hj (by omega) g3 g4 (h.gam_mem le_rfl (by omega) le_rfl)
          (by norm_num : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1)
          (h.bd_mem (by norm_num) (by omega) (h.per_two 1 (by norm_num))) l2 ?_
      rw [h.gam_BA, show (((1 : ℕ) : ℝ) + 1 / 3) / 2 = 2 / 3 by norm_num]; exact l1
  rw [← key]; exact g4

omit h in
/-- the pointwise formula gives the image of the external ray -/
lemma image_ray {g : ℂ → ℂ} {x x' : ℝ}
    (hg : ∀ s : ℝ, 1 < s → g (φ (s * e x)) = φ ((s ^ (((2 ^ n : ℕ) : ℝ)⁻¹) : ℝ) * e x')) :
    g '' ray φ x = ray φ x' := by
  ext z; constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨_, root_gt hs, (hg s hs).symm⟩
  · rintro ⟨s, hs, rfl⟩
    have hs' : (1 : ℝ) < s := hs
    have h1 : 1 < s ^ 2 ^ n := one_lt_pow₀ hs' (by positivity)
    refine ⟨_, ⟨s ^ 2 ^ n, h1, rfl⟩, ?_⟩
    simp only
    rw [hg _ h1, Real.pow_rpow_inv_natCast (by linarith) (by positivity)]

omit h in
/-- … and of the internal ray -/
lemma image_iray {g b : ℂ → ℂ} {y y' : ℝ}
    (hg : ∀ s ∈ Ioo (0 : ℝ) 1, g (b (s * e y)) = b (√s * e y')) :
    g '' iray b y = iray b y' := by
  ext z; constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact
      ⟨√s, ⟨Real.sqrt_pos.2 hs.1, by rw [Real.sqrt_lt' one_pos]; simpa using hs.2⟩,
        (hg s hs).symm⟩
  · rintro ⟨s, hs, rfl⟩
    have h1 : s ^ 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by have := hs.1; positivity, pow_lt_one₀ hs.1.le hs.2 two_ne_zero⟩
    refine ⟨_, ⟨s ^ 2, h1, rfl⟩, ?_⟩
    simp only
    rw [hg _ h1, Real.sqrt_sq hs.1.le]

/--
**Lemma 14.2(b), (c) and the last assertion.** `Ω = Σ \ Γ`. The branches are holomorphic. The
angle in (c) is given by its
word; `Sib.gam n A B q j` is `γ_j`, see `gam_ang`. -/
theorem rays_bc (hD : Douady n φ β) :
    (∃ g₀ g₁ : ℂ → ℂ,
        (DifferentiableOn ℂ g₀ (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ∧
            DifferentiableOn ℂ g₁ (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1))) ∧
          (∀ z ∈ sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1),
              (f c)^[n] (g₀ z) = z ∧ (f c)^[n] (g₁ z) = z) ∧
            (g₀ '' (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ∪
                  g₁ '' (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ⊆
                sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ∧
              (∀ s ∈ Ioo (0 : ℝ) 1,
                  ∀ y ∈ Ioo (0 : ℝ) 1,
                    g₀ (β 1 (s * e y)) = β 1 (√s * e (y / 2)) ∧
                      g₁ (β 1 (s * e y)) = β 1 (√s * e ((1 + y) / 2))) ∧
                (∀ x,
                    th n A < x →
                      x < th n B →
                        g₀ '' ray φ x = ray φ ((A + x) / 2 ^ n) ∧
                          g₁ '' ray φ x = ray φ ((B + x) / 2 ^ n)) ∧
                  ∀ q,
                    2 ≤ q →
                      ∀ j,
                        1 ≤ j →
                          j < q →
                            g₀ '' ray φ (Sib.gam n A B q j) =
                                ray φ (Sib.gam n A B q (j + 1)) ∧
                              g₀ '' iray (β 1) (2 ^ (q - j) / (2 ^ q - 1)) =
                                iray (β 1) (2 ^ (q - j - 1) / (2 ^ q - 1))) ∧
      (∀ d : List Bool,
          true ∈ d →
            false ∈ d →
              Lands φ (Sib.ang n (d.map fun b => if b then B else A))
                (β 1 (e (Sib.ang 1 (d.map fun b => if b then 1 else 0))))) ∧
        ∀ q,
          2 ≤ q →
            ∀ j,
              1 ≤ j →
                j ≤ q → Lands φ (Sib.gam n A B q j) (β 1 (e (2 ^ (q - j) / (2 ^ q - 1)))) :=
  by
  refine ⟨?_, h.rays_c hD, fun q hq j h1 hj => h.land_gam hD hq h1 hj⟩
  rw [h.α_eq]
  obtain ⟨g₀, a1, a2, a3, a4⟩ := h.branch 0
  obtain ⟨g₁, b1, b2, b3, b4⟩ := h.branch 1
  have a5 := h.ext_i hD a1 a2 (Or.inl ⟨rfl, rfl⟩) a4
  have b5 := h.ext_i hD b1 b2 (Or.inr ⟨rfl, rfl⟩) b4
  have a4' :
    ∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, g₀ (β 1 (s * e y)) = β 1 (√s * e (y / 2)) :=
    fun s hs y hy => by rw [a4 s hs y hy, Nat.cast_zero, zero_add]
  have a6 : ∀ x ∈ Ioo (th n A) (th n B), g₀ '' ray φ x = ray φ ((A + x) / 2 ^ n) :=
    fun x hx => image_ray fun s hs => a5 s hs x hx
  refine
    ⟨g₀, g₁, ⟨h.branch_diff a1 a2, h.branch_diff b1 b2⟩, fun z hz => ⟨a2 z hz, b2 z hz⟩,
      union_subset a3.image_subset b3.image_subset, fun s hs y hy => ⟨a4' s hs y hy, ?_⟩,
      fun x hx hx' => ⟨a6 x ⟨hx, hx'⟩, image_ray fun s hs => b5 s hs x ⟨hx, hx'⟩⟩,
      fun q hq j h1 hj => ⟨?_, ?_⟩⟩
  · rw [b4 s hs y hy, Nat.cast_one]
  · rw [a6 _ (h.gam_mem hq h1 hj.le), ← Sib.gam_succ h.n_pos hj]
  · have hq0 : (2 : ℝ) ^ (q - j) < 2 ^ q - 1 :=
      by
      have k1 : (2 : ℝ) ^ q = 2 ^ (q - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
      have k2 : (2 : ℝ) ≤ 2 ^ j := by
        simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h1
      have k3 : (2 : ℝ) ≤ 2 ^ (q - j) := by
        simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show 1 ≤ q - j by omega)
      rw [k1]; nlinarith
    have hq1 : (0 : ℝ) < 2 ^ q - 1 := lt_trans (by positivity) hq0
    refine image_iray fun s hs => ?_
    rw [a4' s hs _ ⟨by positivity, by rw [div_lt_one hq1]; exact hq0⟩]
    congr 3
    rw [show q - j = q - j - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]; field_simp

end Hyp

/-- **[Jas26b, Lemma 14.2]**, all parts, at a center `c` of period `n` of a satellite component.
The hypotheses: `Center`,
`Portrait`, `Plane`, `Douady` are ACCEPTED, `Arms` (Lemma 5.2(a)) is NEW. Here `ϑ₀ = th n A`, `ϑ₁
= th n B`, `α₁ = β 1 1`,
`Σ = sector φ ϑ₀ ϑ₁ α₁`, `D₁ = basin c 1`, `Γ = Gam (β 1)`. -/
theorem lemma_14_2 {c : ℂ} {n k A B : ℕ} {φ : ℂ → ℂ} {β : ℕ → ℂ → ℂ} {α : ℂ} (hc : Center c n φ β)
    (hp : Portrait c n k A B φ α) (ha : Arms c n φ β α) (ht : Plane n A B φ β α) (hD : Douady n φ
        β) :
    -- (a)
    ((Lands φ (th n A) (β 1 1) ∧ Lands φ (th n B) (β 1 1)) ∧
      (IsOpen (sector φ (th n A) (th n B) (β 1 1)) ∧ IsConnected (sector φ (th n A) (th n B)
          (β 1 1)) ∧
        frontier (sector φ (th n A) (th n B) (β 1 1)) = ray φ (th n A) ∪ ray φ (th n B) ∪ {β 1 1}) ∧
      basin c 1 ⊆ sector φ (th n A) (th n B) (β 1 1) ∧
      (∀ j : ℕ, (f c)^[j] 0 ∈ sector φ (th n A) (th n B) (β 1 1) ↔ (f c)^[j] 0 = c) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ray φ x ⊆ sector φ (th n A) (th n B) (β 1 1) ↔ th n A < x ∧ x < th n B) ∧
    -- (b), with the last assertion for `g₀`
    (∃ g₀ g₁ : ℂ → ℂ,
      (DifferentiableOn ℂ g₀ (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ∧
        DifferentiableOn ℂ g₁ (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1))) ∧
      (∀ z ∈ sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1), (f c)^[n] (g₀ z) = z ∧ (f c)^[n]
          (g₁ z) = z) ∧
      (g₀ '' (sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ∪ g₁ '' (sector φ (th n A) (th n B)
          (β 1 1) \ Gam (β 1)) ⊆
        sector φ (th n A) (th n B) (β 1 1) \ Gam (β 1)) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, g₀ (β 1 (s * e y)) = β 1 (√s * e (y / 2)) ∧
        g₁ (β 1 (s * e y)) = β 1 (√s * e ((1 + y) / 2))) ∧
      (∀ x, th n A < x → x < th n B → g₀ '' ray φ x = ray φ ((A + x) / 2 ^ n) ∧ g₁ '' ray φ x =
          ray φ ((B + x) / 2 ^ n)) ∧
      ∀ q, 2 ≤ q → ∀ j, 1 ≤ j → j < q → g₀ '' ray φ (Sib.gam n A B q j) = ray φ (Sib.gam n A B q
          (j + 1)) ∧
        g₀ '' iray (β 1) (2 ^ (q - j) / (2 ^ q - 1)) = iray (β 1) (2 ^ (q - j - 1) / (2 ^ q - 1))) ∧
    -- (c)
    (∀ d : List Bool, true ∈ d → false ∈ d → Lands φ (Sib.ang n (d.map fun b => if b then B else A))
      (β 1 (e (Sib.ang 1 (d.map fun b => if b then 1 else 0))))) ∧
    -- the last assertion, landing points
    ∀ q, 2 ≤ q → ∀ j, 1 ≤ j → j ≤ q → Lands φ (Sib.gam n A B q j) (β 1 (e (2 ^ (q - j)
        / (2 ^ q - 1)))) :=
  have h : Hyp c n k A B φ β α := ⟨hc, hp, ha, ht⟩
  ⟨h.rays_a, h.rays_bc hD⟩

end MLC.SibRays
