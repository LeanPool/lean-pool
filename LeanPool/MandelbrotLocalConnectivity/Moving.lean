/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MovingC
public import LeanPool.MandelbrotLocalConnectivity.Center
public import LeanPool.MandelbrotLocalConnectivity.FiniteOrbit

/-!
# [Jas26b, Section 7]: moving the inverse disks

Sections 1-3 of this development are in `MLC/MovingA.lean` (hyperbolic distance),
`MLC/MovingB.lean` (based disks and lifts) and
`MLC/MovingC.lean` (holomorphic motions, Lemma 7.1); the rest is here.

| paper | here |
|---|---|
| (7.1) | `Sat.eq_7_1` |
| Lemma 7.1(a) | contained in the ACCEPTED input `MotionQI`, only for lifts of holomorphic motions |
| Lemma 7.1(b) | `lemma_7_1b` (in `MLC/MovingC.lean`) |
| step, marked motion, scale | `IsStep`, `Sat.MarkedOver`, `ScaleAt` |
| scale `A_c` at the center | `Sat.scale_center` |
| the moved disks avoid the critical values | `Sat.avoid_step`, `Sat.avoid_initial` |
| (7.2) | `StepData.transfer` |
| the net, the circles | `Conf.net`, `circles` |
| Lemma 7.2 | `Sat.lemma_7_2` |
| the number of steps | `number_of_steps` |
| Lemma 7.3, with (7.3) and (7.4) | `Sat.lemma_7_3` |

Mathlib has no quasiconformal maps. The literature enters through five statements about concrete
objects, all ACCEPTED: `Slodkowski`,
`MotionQI`, `MotionModulus`, `Displacement` (in `MLC/MovingC.lean`), `Uniformization`; and through
Schottky's theorem `Near.Schottky`.
What is NEW from earlier sections of the paper (Theorem 2.1, Lemmas 4.1, 5.3, 6.4, 6.5,
Proposition A.9) is collected, with labels, in the
structure `Sat`; its constants are the structure `Consts`. All constants of the theorems depend
only on `Consts`. `Example.sat`
shows that `Sat` is satisfiable.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace MLC.Moving
open MLC.Pick MLC.FinOrb

/-! ## 4. Roots of `f^j`, continued holomorphically -/

lemma locInj_of_deriv {q : ℂ → ℂ} {a d : ℂ} (h : HasStrictDerivAt q d a) (hd : d ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn q U :=
  by
  have h3 := h.hasStrictFDerivAt_equiv hd
  set e := h3.toOpenPartialHomeomorph _
  exact ⟨e.source, e.open_source.mem_nhds h3.mem_toOpenPartialHomeomorph_source, e.injOn⟩

lemma locInj_sq {a : ℂ} (ha : a ≠ 0) : ∃ U ∈ 𝓝 a, InjOn (fun z : ℂ => z ^ 2) U :=
  by
  have h : HasStrictDerivAt (fun z : ℂ => z ^ 2) (2 * a) a := by
    simpa using hasStrictDerivAt_pow 2 a
  exact locInj_of_deriv h (mul_ne_zero two_ne_zero ha)

lemma f_sq (c z w : ℂ) (h : f c z = w) : z ^ 2 = w - c := by rw [← h]; simp [f]

/-- `(f^j)' ≠ 0` at the preimages of a point that is not a critical value of `f^j` -/
lemma iter_ne {c y : ℂ} {j : ℕ} (h : ∀ l, 1 ≤ l → l ≤ j → (f c)^[j] y ≠ (f c)^[l] 0) :
    ∃ d ≠ 0, HasDerivAt (f c)^[j] d y := by
  refine ⟨_, ?_, iter_deriv c y j⟩
  rw [Finset.prod_ne_zero_iff]
  intro i hi h0
  rw [Finset.mem_range] at hi
  have h1 : (f c)^[i] y = 0 := by simpa using h0
  refine h (j - i) (by omega) (by omega) ?_
  rw [← h1, ← Function.iterate_add_apply]; congr 1; omega

/-- a square root through a given point -/
lemma sqrt_section {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (h0 : ∀ s ∈ ball (0 : ℂ) ρ, g s ≠ 0) {y₀ : ℂ} (hy : y₀ ^ 2 = g 0) :
    ∃ y : ℂ → ℂ,
      DifferentiableOn ℂ y (ball 0 ρ) ∧ y 0 = y₀ ∧ ∀ s ∈ ball (0 : ℂ) ρ, y s ^ 2 = g s :=
  by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hin : ∀ z ∈ ball (0 : ℂ) 1, (ρ : ℂ) * z ∈ ball (0 : ℂ) ρ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le];
    nlinarith
  have hin' : ∀ s ∈ ball (0 : ℂ) ρ, s / ρ ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢;
    rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hz
  obtain ⟨l, hl0, hld, hle⟩ :=
    MLC.Koebe.exists_log (q := fun z => g (ρ * z)) (hg.comp (by fun_prop) hin)
      (fun z hz => h0 _ (hin z hz))
  refine ⟨fun s => y₀ * exp (l (s / ρ) / 2), ?_, by simp [hl0], fun s hs => ?_⟩
  · have h1 : DifferentiableOn ℂ (fun s => l (s / ρ)) (ball 0 ρ) :=
      DifferentiableOn.comp (t := ball 0 1)
        (fun z hz => (hld z hz).differentiableAt.differentiableWithinAt) (by fun_prop) hin'
    exact ((h1.div_const 2).cexp).const_mul _
  · have h1 := hle _ (hin' s hs)
    rw [mul_div_cancel₀ _ hρc, mul_zero] at h1
    have h2 : g 0 ≠ 0 := h0 0 (mem_ball_self hρ)
    rw [mul_pow, ← exp_natCast_mul, hy,
      show ((2 : ℕ) : ℂ) * (l (s / ρ) / 2) = l (s / ρ) by push_cast; ring, h1,
      mul_div_cancel₀ _ h2]

/--
the holomorphic continuation of a solution of `f_{c(s)}^j (y) = x(s)`, as long as `x(s)` is not a
critical value
-/
lemma root_section {ρ : ℝ} (hρ : 0 < ρ) {c : ℂ → ℂ} (hc : DifferentiableOn ℂ c (ball 0 ρ)) :
    ∀ (j : ℕ) {x : ℂ → ℂ},
      DifferentiableOn ℂ x (ball 0 ρ) →
        (∀ s ∈ ball (0 : ℂ) ρ, ∀ l, 1 ≤ l → l ≤ j → x s ≠ (f (c s))^[l] 0) →
          ∀ {y₀ : ℂ},
            (f (c 0))^[j] y₀ = x 0 →
              ∃ y : ℂ → ℂ,
                DifferentiableOn ℂ y (ball 0 ρ) ∧
                  y 0 = y₀ ∧ ∀ s ∈ ball (0 : ℂ) ρ, (f (c s))^[j] (y s) = x s
  | 0, x, hx, _, y₀, hy => ⟨x, hx, hy.symm, fun s _ => rfl⟩
  | j + 1, x, hx, hcv, y₀, hy =>
    by
    obtain ⟨x₁, h1, h2, h3⟩ :=
      sqrt_section hρ (g := fun s => x s - c s) (hx.sub hc)
        (fun s hs h => hcv s hs 1 le_rfl (by omega) (by simpa [f] using sub_eq_zero.1 h))
        (y₀ := (f (c 0))^[j] y₀)
        (by rw [Function.iterate_succ_apply'] at hy; exact f_sq _ _ _ hy)
    have h4 : ∀ s ∈ ball (0 : ℂ) ρ, f (c s) (x₁ s) = x s := fun s hs => by
      simp only [f]
      rw [h3 s hs]; ring
    obtain ⟨y, a1, a2, a3⟩ :=
      root_section hρ hc j h1
        (fun s hs l hl hlj h =>
          hcv s hs (l + 1) (by omega) (by omega)
            (by rw [Function.iterate_succ_apply', ← h, h4 s hs]))
        h2.symm
    exact ⟨y, a1, a2, fun s hs => by rw [Function.iterate_succ_apply', a3 s hs, h4 s hs]⟩

lemma preconn_ball (ρ : ℝ) : IsPreconnected (ball (0 : ℂ) ρ) := (convex_ball _ _).isPreconnected

lemma cont_iter {S : Set ℂ} {c z : ℂ → ℂ} (hc : ContinuousOn c S) (hz : ContinuousOn z S) (j : ℕ) :
    ContinuousOn (fun s => (f (c s))^[j] (z s)) S := by
  have h1 : Continuous fun u : ℂ × ℂ => (f u.1)^[j] u.2 := (contDiff_iter j).continuous
  exact h1.comp_continuousOn (f := fun s => (c s, z s)) (hc.prodMk hz)

/-- uniqueness of this continuation -/
lemma root_uniq {ρ : ℝ} {c : ℂ → ℂ} (hc : ContinuousOn c (ball 0 ρ)) :
    ∀ (j : ℕ) {x y y' : ℂ → ℂ},
      (∀ s ∈ ball (0 : ℂ) ρ, ∀ l, 1 ≤ l → l ≤ j → x s ≠ (f (c s))^[l] 0) →
        ContinuousOn y (ball 0 ρ) →
          ContinuousOn y' (ball 0 ρ) →
            (∀ s ∈ ball (0 : ℂ) ρ, (f (c s))^[j] (y s) = x s) →
              (∀ s ∈ ball (0 : ℂ) ρ, (f (c s))^[j] (y' s) = x s) →
                ∀ {t : ℂ}, t ∈ ball (0 : ℂ) ρ → y t = y' t → EqOn y y' (ball 0 ρ)
  | 0, x, y, y', _, _, _, h, h', t, _, _ => fun s hs => (h s hs).trans (h' s hs).symm
  | j + 1, x, y, y', hcv, hy, hy', h, h', t, ht, hyt =>
    by
    have h1 :
      EqOn (fun s => (f (c s))^[j] (y s)) (fun s => (f (c s))^[j] (y' s)) (ball 0 ρ) :=
      by
      refine
        uniq (F := fun s => (f (c s))^[j] (y s)) (G := fun s => (f (c s))^[j] (y' s)) (q :=
          fun z => z ^ 2) (preconn_ball ρ) (cont_iter hc hy j) (cont_iter hc hy' j)
          (fun s hs _ => ?_) (fun s hs => ?_) ht (by rw [hyt])
      · refine locInj_sq fun h0 => ?_
        have := h s hs
        rw [Function.iterate_succ_apply', h0] at this
        exact hcv s hs 1 le_rfl (by omega) this.symm
      · have a := h s hs; have b := h' s hs
        rw [Function.iterate_succ_apply'] at a b
        simp only [f_sq _ _ _ a, f_sq _ _ _ b]
    refine
      root_uniq hc j (x := fun s => (f (c s))^[j] (y s)) (fun s hs l hl hlj h2 => ?_) hy hy'
        (fun s hs => rfl) (fun s hs => (h1 hs).symm) ht hyt
    refine hcv s hs (l + 1) (by omega) (by omega) ?_
    rw [Function.iterate_succ_apply', ← h2, ← h s hs, Function.iterate_succ_apply']

/-! ## 5. The labelled cycles over a step, and the lifted motions -/

/--
The two cycles `W` and `𝒱` over a step, with labels: `w i s` are the points of `W`, of period `k
n₋`, and `a i s` the vertices,
of period `n₋`, of `z² + c s`, `|s| < 1`. All of this holds over a holomorphic map of the disk
into `Ω₀`, see `Sat.track`.
-/
structure Track (k nm : ℕ) (c : ℂ → ℂ) (w a : ℤ → ℂ → ℂ) : Prop where
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  c_diff : DifferentiableOn ℂ c (ball 0 1)
  w_diff : ∀ i, DifferentiableOn ℂ (w i) (ball 0 1)
  a_diff : ∀ i, DifferentiableOn ℂ (a i) (ball 0 1)
  w_dyn : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, f (c s) (w i s) = w (i + 1) s
  a_dyn : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, f (c s) (a i s) = a (i + 1) s
  w_per : ∀ i, w (i + (k * nm : ℕ)) = w i
  a_per : ∀ i, a (i + nm) = a i
  w_inj : ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, w i s = w j s → ((k * nm : ℕ) : ℤ) ∣ j - i
  a_inj : ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, a i s = a j s → (nm : ℤ) ∣ j - i
  ne : ∀ i j, ∀ s ∈ ball (0 : ℂ) 1, w i s ≠ a j s

/-- `M` is a *marked motion* over the step, [Jas26b, 7.2] -/
structure Marked (w a : ℤ → ℂ → ℂ) (M : Motion) : Prop where
  w : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, M.H s (w i 0) = w i s
  a : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, M.H s (a i 0) = a i s

namespace Track
variable {k nm : ℕ} {c : ℂ → ℂ} {w a : ℤ → ℂ → ℂ} (T : Track k nm c w a)
include T

lemma n_pos : 0 < k * nm := Nat.mul_pos (by have := T.two_le; omega) T.nm_pos

lemma w_iter (i : ℤ) (j : ℕ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    (f (c s))^[j] (w i s) = w (i + j) s := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, T.w_dyn _ s hs]; push_cast; rw [add_assoc]

lemma a_iter (i : ℤ) (j : ℕ) {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    (f (c s))^[j] (a i s) = a (i + j) s := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, T.a_dyn _ s hs]; push_cast; rw [add_assoc]

lemma w_congr {i j : ℤ} (h : ((k * nm : ℕ) : ℤ) ∣ j - i) : w j = w i :=
  Center.Data.per_congr T.w_per h

lemma a_congr {i j : ℤ} (h : (nm : ℤ) ∣ j - i) : a j = a i := Center.Data.per_congr T.a_per h

/-- if an iterate lies in `W`, so does the point -/
lemma mem_w_of_iter {s y : ℂ} {j : ℕ} (hs : s ∈ ball (0 : ℂ) 1) (h : y ∈ range fun i => w i s) :
    (f (c s))^[j] y ∈ range fun i => w i s := by
  obtain ⟨i, rfl⟩ := h; exact ⟨i + j, (T.w_iter i j hs).symm⟩

/-- **The lifted motions** `G^{(j)}` in the proof of [Jas26b, Lemma 7.2]: a marked motion that
avoids the critical values of `f^j`
on the set `O` lifts to a marked motion on `f^{-j}(O)`, which extends to the sphere. -/
theorem lifted_motion (hS : Slodkowski) {M : Motion} (hM : Marked w a M) {O : Set ℂ}
    (hO : ∀ x ∈ O, ∀ i, x ≠ w i 0)
    (haO : ∀ i, a i 0 ∈ O) {j : ℕ} (hav : ∀ s ∈ ball (0 : ℂ) 1, ∀ x ∈ O, ∀ l, 1 ≤ l → l ≤ j → M.H
        s x ≠ (f (c s))^[l] 0) :
    ∃ G : Motion, Marked w a G ∧ ∀ s ∈ ball (0 : ℂ) 1, ∀ y, (f (c 0))^[j] y ∈ O →
      (f (c s))^[j] (G.H s y) = M.H s ((f (c 0))^[j] y) := by
  classical
  have hsec : ∀ y : ℂ, ∃ g : ℂ → ℂ, (f (c 0))^[j] y ∈ O → (DifferentiableOn ℂ g (ball 0 1) ∧ g 0 =
      y ∧
      ∀ s ∈ ball (0 : ℂ) 1, (f (c s))^[j] (g s) = M.H s ((f (c 0))^[j] y)) := fun y => by
    by_cases hy : (f (c 0))^[j] y ∈ O
    · obtain ⟨g, hg⟩ := root_section one_pos T.c_diff j (M.hol ((f (c 0))^[j] y))
        (fun s hs => hav s hs _ hy) (y₀ := y)
        (M.start _).symm
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hsec
  have hlab : ∀ p ∈ range fun i => w i 0, ∃ i, w i 0 = p := fun p hp => hp
  choose! lab hlab using hlab
  -- `W` does not meet `f^{-j}(O)`
  have hdisj : ∀ y, (f (c 0))^[j] y ∈ O → y ∉ range fun i => w i 0 := fun y hy hw => by
    obtain ⟨i, hi⟩ := T.mem_w_of_iter (j := j) zero_D hw
    exact hO _ hy i hi.symm
  set m : ℂ → ℂ → ℂ := fun s y => if (f (c 0))^[j] y ∈ O then g y s else w (lab y) s with hm
  have hm1 : ∀ y s, (f (c 0))^[j] y ∈ O → m s y = g y s := fun y s h => by simp only [hm]; rw
      [ite_eq_left h]
  have hm2 : ∀ y s, y ∈ (range fun i => w i 0) → m s y = w (lab y) s := fun y s h => by
    simp only [hm]; rw [ite_eq_right fun h' => hdisj y h' h]
  have k1 : ∀ p ∈ ({y | (f (c 0))^[j] y ∈ O} ∪ range fun i => w i 0), m 0 p = p := by
    rintro p (hp | hp)
    · rw [hm1 _ _ hp]; exact (hg p hp).2.1
    · rw [hm2 _ _ hp]; exact hlab p hp
  have k2 : ∀ p ∈ ({y | (f (c 0))^[j] y ∈ O} ∪ range fun i => w i 0), DifferentiableOn ℂ (fun s =>
      m s p) (ball 0 1) := by
    rintro p (hp | hp)
    · exact (hg p hp).1.congr fun s _ => hm1 _ _ hp
    · exact (T.w_diff _).congr fun s _ => hm2 _ _ hp
  have k3 : ∀ s ∈ ball (0 : ℂ) 1, InjOn (m s) ({y | (f (c 0))^[j] y ∈ O} ∪ range fun i => w i 0)
      := by
    have hmix : ∀ s ∈ ball (0 : ℂ) 1, ∀ p q, (f (c 0))^[j] p ∈ O → q ∈ (range fun i => w i 0)
        → m s p ≠ m s q := by
      intro s hs p q hp hq h
      rw [hm1 _ _ hp, hm2 _ _ hq] at h
      have h1 := (hg p hp).2.2 s hs
      rw [h, T.w_iter _ _ hs, ← hM.w _ s hs] at h1
      exact hO _ hp _ ((M.H s).injective h1).symm
    rintro s hs p (hp | hp) q (hq | hq) h
    · rw [hm1 _ _ hp, hm1 _ _ hq] at h
      obtain ⟨a1, a2, a3⟩ := hg p hp
      obtain ⟨b1, b2, b3⟩ := hg q hq
      have h1 : (f (c 0))^[j] p = (f (c 0))^[j] q := (M.H s).injective (by rw [← a3 s hs,
          ← b3 s hs, h])
      rw [← a2, ← b2]
      exact root_uniq T.c_diff.continuousOn j (x := fun s => M.H s ((f (c 0))^[j] p))
          (fun s hs => hav s hs _ hp)
        a1.continuousOn b1.continuousOn a3 (fun s hs => by rw [b3 s hs, h1]) hs h zero_D
    · exact absurd h (hmix s hs p q hp hq)
    · exact absurd h.symm (hmix s hs q p hq hp)
    · rw [hm2 _ _ hp, hm2 _ _ hq] at h
      rw [← hlab p hp, ← hlab q hq]
      exact (congrFun (T.w_congr (T.w_inj _ _ s hs h)) 0).symm
  obtain ⟨G, hG⟩ := hS _ m k1 k2 k3
  · refine ⟨G, ⟨fun i s hs => ?_, fun i s hs => ?_⟩, fun s hs y hy => ?_⟩
    · rw [hG s hs _ (Or.inr ⟨i, rfl⟩), hm2 _ _ ⟨i, rfl⟩]
      exact congrFun (T.w_congr (T.w_inj _ _ 0 zero_D (hlab _ ⟨i, rfl⟩).symm)) s
    · have h1 : (f (c 0))^[j] (a i 0) ∈ O := by rw [T.a_iter i j zero_D]; exact haO _
      rw [hG s hs _ (Or.inl h1), hm1 _ _ h1]
      obtain ⟨a1, a2, a3⟩ := hg _ h1
      refine root_uniq T.c_diff.continuousOn j (x := fun s => M.H s ((f (c 0))^[j] (a i 0)))
          (fun s hs => hav s hs _ h1)
        a1.continuousOn (T.a_diff i).continuousOn a3 (fun s hs => ?_) zero_D a2 hs
      rw [T.a_iter i j hs, T.a_iter i j zero_D, hM.a _ s hs]
    · rw [hG s hs y (Or.inl hy), hm1 y s hy]; exact (hg y hy).2.2 s hs

end Track

/-! ## 6. Inverse lifts at one parameter -/

/--
[Jas26b, 7.3]: `I` is the *inverse lift* of order `j` on `|u| < ρ`, from the based disk `π` to the
based disk `π'`
-/
structure InvLift (c : ℂ) (π π' : ℂ → ℂ) (j : ℕ) (ρ : ℝ) (I : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ I (ball 0 ρ)
  maps : MapsTo I (ball 0 ρ) (ball 0 1)
  zero : I 0 = 0
  eq : ∀ u ∈ ball (0 : ℂ) ρ, (f c)^[j] (π' (I u)) = π u

lemma InvLift.mono {c : ℂ} {π π' I : ℂ → ℂ} {j : ℕ} {ρ ρ' : ℝ} (h : InvLift c π π' j ρ I)
    (hρ : ρ' ≤ ρ) : InvLift c π π' j ρ' I :=
  have := ball_subset_ball (x := (0 : ℂ)) hρ
  ⟨h.diff.mono this, h.maps.mono_left this, h.zero, fun u hu => h.eq u (this hu)⟩

/--
the based disks at the vertices `a i` at one parameter `c`; on `|u| < 1 - ε` they avoid the
critical values of `f^n`
-/
structure Conf (k nm : ℕ) (c : ℂ) (W : Set ℂ) (a : ℤ → ℂ) (π : ℤ → ℂ → ℂ) (ε : ℝ) :
    Prop where
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  a_dyn : ∀ i, f c (a i) = a (i + 1)
  W_dyn : ∀ z ∈ W, f c z ∈ W
  π_per : ∀ i, π (i + nm) = π i
  based : ∀ i, Based Wᶜ (a i) (π i)
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 32
  avoid : ∀ i, ∀ u ∈ ball (0 : ℂ) (1 - ε), ∀ l, 1 ≤ l → l ≤ k * nm → π i u ≠ (f c)^[l] 0

namespace Conf
variable {k nm : ℕ} {c : ℂ} {W : Set ℂ} {a : ℤ → ℂ} {π : ℤ → ℂ → ℂ} {ε : ℝ}
  (T : Conf k nm c W a π ε)
include T

lemma n_pos : 0 < k * nm := Nat.mul_pos (by have := T.two_le; omega) T.nm_pos

lemma a_iter (i : ℤ) (j : ℕ) : (f c)^[j] (a i) = a (i + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, T.a_dyn]; push_cast; rw [add_assoc]

lemma W_iter {z : ℂ} (hz : z ∈ W) (j : ℕ) : (f c)^[j] z ∈ W := by
  induction j with
  | zero => exact hz
  | succ j ih => rw [Function.iterate_succ_apply']; exact T.W_dyn _ ih

lemma π_congr {i j : ℤ} (h : (nm : ℤ) ∣ j - i) : π j = π i := Center.Data.per_congr T.π_per h

lemma sub_D : ball (0 : ℂ) (1 - ε) ⊆ ball 0 1 := ball_subset_ball (by linarith [T.ε_pos])

/-- existence of the inverse lifts -/
lemma exists_inv (i : ℤ) {j : ℕ} (hj : j ≤ k * nm) :
    ∃ I, InvLift c (π i) (π (i - j)) j (1 - ε) I :=
  by
  have h1 := T.ε_pos; have h2 := T.ε_le
  have hρ : 0 < 1 - ε := by linarith
  obtain ⟨y, y1, y2, y3⟩ :=
    root_section hρ (c := fun _ => c) (differentiableOn_const _) j (x := π i)
      ((T.based i).diff.mono T.sub_D)
      (fun s hs l hl hlj => T.avoid i s hs l hl (hlj.trans hj)) (y₀ := a (i - j))
      (by rw [T.a_iter, (T.based i).zero]; congr 1; ring)
  have hyW : ∀ u ∈ ball (0 : ℂ) (1 - ε), y u ∈ Wᶜ := fun u hu hw =>
    by
    have := T.W_iter hw j
    rw [y3 u hu] at this
    exact (T.based i).maps u (T.sub_D hu) this
  have B := T.based (i - j)
  obtain ⟨F, F1, F2, F3, F4⟩ :=
    B.lift isOpen_ball (convex_ball (0 : ℂ) (1 - ε)) y1.continuousOn hyW (mem_ball_self hρ)
      zero_D (by rw [B.zero, y2])
  exact
    ⟨F,
      hol_of_comp isOpen_ball F1 y1
        (fun x hx => ⟨_, B.deriv_ne (F2 x hx), B.hasDerivAt (F2 x hx)⟩) F3,
      F2, F4, fun u hu => by rw [F3 u hu, y3 u hu]⟩

/-- uniqueness of the inverse lifts -/
lemma inv_uniq {i i' : ℤ} {j : ℕ} (hj : j ≤ k * nm) {ρ : ℝ} (hρ : ρ ≤ 1 - ε) {I I' : ℂ → ℂ}
    (h : InvLift c (π i) (π i') j ρ I) (h' : InvLift c (π i) (π i') j ρ I') :
    EqOn I I' (ball 0 ρ) := by
  rcases le_or_gt ρ 0 with h0 | h0
  · rw [ball_eq_empty.2 h0]; exact fun x hx => hx.elim
  refine
    uniq (q := fun u => (f c)^[j] (π i' u)) (preconn_ball ρ) h.diff.continuousOn
      h'.diff.continuousOn (fun u hu _ => ?_) (fun u hu => by rw [h.eq u hu, h'.eq u hu])
      (mem_ball_self h0) (by rw [h.zero, h'.zero])
  have hu' := h.maps hu
  obtain ⟨U, hU, hUi⟩ := (T.based i').locInj hu'
  have hcr : ∀ l, 1 ≤ l → l ≤ j → (f c)^[j] (π i' (I u)) ≠ (f c)^[l] 0 := fun l hl hlj => by
    rw [h.eq u hu]; exact T.avoid i u (ball_subset_ball hρ hu) l hl (hlj.trans hj)
  obtain ⟨d, hd, hd'⟩ := iter_ne hcr
  have han : AnalyticAt ℂ (f c)^[j] (π i' (I u)) :=
    ((differentiable_f c).iterate j).analyticAt _
  have hst : HasStrictDerivAt (f c)^[j] d (π i' (I u)) := by
    have := han.hasStrictDerivAt; rwa [hd'.deriv] at this
  obtain ⟨V, hV, hVi⟩ := locInj_of_deriv hst hd
  refine
    ⟨U ∩ π i' ⁻¹' V,
      inter_mem hU (((T.based i').hasDerivAt hu').continuousAt.preimage_mem_nhds hV), ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
  exact hUi hx hy (hVi hx' hy' hxy)

omit T in
/-- composition of inverse lifts -/
lemma comp {π₁ π₂ π₃ I I' : ℂ → ℂ} {j j' : ℕ} {ρ ρ' : ℝ} (h : InvLift c π₁ π₂ j ρ I)
    (h' : InvLift c π₂ π₃ j' ρ' I') (hm : MapsTo I (ball 0 ρ) (ball 0 ρ')) :
    InvLift c π₁ π₃ (j + j') ρ (fun u => I' (I u)) :=
  ⟨h'.diff.comp h.diff hm, fun u hu => h'.maps (hm hu), by rw [h.zero, h'.zero], fun u hu =>
    by rw [Function.iterate_add_apply, h'.eq _ (hm hu), h.eq u hu]⟩

omit T in
lemma inv_zero (π₁ : ℂ → ℂ) {ρ : ℝ} (hρ : ρ ≤ 1) : InvLift c π₁ π₁ 0 ρ id :=
  ⟨differentiableOn_id, fun _ hu => ball_subset_ball hρ hu, rfl, fun _ _ => rfl⟩

/-- the Schwarz lemma for inverse lifts -/
lemma inv_le {π₁ π₂ I : ℂ → ℂ} {j : ℕ} (h : InvLift c π₁ π₂ j (1 - ε) I) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) (1 - ε)) : ‖I u‖ ≤ (1 + 2 * ε) * ‖u‖ :=
  by
  have h1 := T.ε_pos; have h2 := T.ε_le
  have h3 :=
    dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) h.diff
      (by rw [h.zero]; exact h.maps.mono_right ball_subset_closedBall) (z := u)
      (by simpa using hu)
  rw [h.zero, dist_zero_right, dist_zero_right] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- the derivative at the vertex -/
lemma inv_deriv {i i' : ℤ} {j : ℕ} {I : ℂ → ℂ} (h : InvLift c (π i) (π i') j (1 - ε) I)
    (hii : π i' = π i) : deriv I 0 = (deriv (f c)^[j] (a i'))⁻¹ :=
  by
  have h1 := T.ε_pos; have h2 := T.ε_le
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 - ε) := mem_ball_self (by linarith)
  have B := T.based i'
  have e1 : HasDerivAt I (deriv I 0) 0 :=
    (h.diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have e2 : HasDerivAt (π i') (deriv (π i') 0) (I 0) := by rw [h.zero]; exact B.hasDerivAt zero_D
  have e3 : HasDerivAt (f c)^[j] (deriv (f c)^[j] (a i')) (π i' (I 0)) := by
    rw [h.zero, B.zero]; exact (((differentiable_f c).iterate j) _).hasDerivAt
  have e4 : HasDerivAt (π i') (deriv (f c)^[j] (a i') * (deriv (π i') 0 * deriv I 0)) 0 :=
    by
    refine (e3.comp 0 (e2.comp 0 e1)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with u hu
    rw [hii]; have := h.eq u hu; rw [hii] at this; exact this.symm
  have e5 := e4.unique (B.hasDerivAt zero_D)
  have e6 := B.deriv_ne zero_D
  have e7 : deriv (f c)^[j] (a i') * deriv I 0 = 1 := by
    apply mul_right_cancel₀ e6
    linear_combination e5
  exact eq_inv_of_mul_eq_one_right e7

/-- **Lemma 6.6 applies** at every vertex -/
lemma data {A Cξ L : ℝ} {ζ : ℂ} (hA : 1 ≤ A) (hε : ε = A / k) (hL : Real.log (10 * k) ≤ L)
    (hζ : IsPrimitiveRoot ζ k) (hm : ∀ i, ‖(deriv (f c)^[nm] (a i))⁻¹ - ζ‖ ≤ Cξ / k ^ 2)
    (i : ℤ) {I : ℂ → ℂ} (hI : InvLift c (π i) (π i) (k * nm) (1 - ε) I)
    (hn : ∀ u ∈ ball (0 : ℂ) (1 - ε), ‖I u - u‖ ≤ ε) :
    ∃ J : ℕ → ℂ → ℂ,
      Disk.Data k A Cξ L ζ J ∧
        (∀ m ≤ k, InvLift c (π i) (π i) (m * nm) (1 - ε) (J m)) ∧
          ∀ u ∈ ball (0 : ℂ) (1 - ε), J k u = I u :=
  by
  have h1 := T.ε_pos; have h2 := T.ε_le
  have hex :
    ∀ m : ℕ, ∃ J, m ≤ k → (InvLift c (π i) (π i) (m * nm) (1 - ε) J ∧ (m = 0 → J = id)) :=
    fun m => by
    by_cases hmk : m ≤ k
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact
          ⟨id, fun _ => ⟨by rw [zero_mul]; exact inv_zero _ (by linarith), fun _ => rfl⟩⟩
      · obtain ⟨J, hJ⟩ := T.exists_inv i (j := m * nm) (Nat.mul_le_mul_right _ hmk)
        rw [T.π_congr (j := i - (m * nm : ℕ)) (i := i) ⟨-m, by push_cast; ring⟩] at hJ
        exact ⟨J, fun _ => ⟨hJ, fun h => by omega⟩⟩
    · exact ⟨id, fun h => absurd h hmk⟩
  choose J hJ using hex
  have hJI := T.inv_uniq le_rfl le_rfl (hJ k le_rfl).1 hI
  have hd := T.inv_deriv (hJ 1 (by have := T.two_le; omega)).1 rfl
  rw [one_mul] at hd
  refine
    ⟨J,
      ⟨T.two_le, hA, hε ▸ h2, hL, hζ, fun u => by rw [(hJ 0 (Nat.zero_le _)).2 rfl]; rfl,
        fun m hm => hε ▸ (hJ m hm).1.diff, fun m hm => hε ▸ (hJ m hm).1.maps, fun m hm =>
        (hJ m hm).1.zero, fun m m' hmm => ?_, fun u hu => ?_, ?_⟩,
      fun m hm => (hJ m hm).1, hJI⟩
  · have a1 := (hJ m (by omega)).1
    have a2 := (hJ m' (by omega)).1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 - ε) := mem_ball_self (by linarith)
    have hc : ContinuousAt (J m') 0 :=
      a2.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
    have h3 := hc.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [a2.zero]; exact h0))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 h3
    have a3 :=
      comp (a2.mono (min_le_right ρ (1 - ε))) a1 fun u hu =>
        hρs (ball_subset_ball (min_le_left _ _) hu)
    rw [show m' * nm + m * nm = (m + m') * nm by ring] at a3
    filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hρ (by linarith : 0 < 1 - ε))] with u hu
    exact
      T.inv_uniq (Nat.mul_le_mul_right _ hmm) (min_le_right _ _) a3
        ((hJ _ hmm).1.mono (min_le_right _ _)) hu
  · rw [← hε] at hu ⊢; rw [hJI hu]; exact hn u hu
  · rw [hd]; exact hm i

end Conf

/-! ## 7. The net from the inverse lifts -/

namespace Conf

/--
the inverse lift `I = I_n` is close to the identity, the last clause in the definition of a scale
-/
def Near (k nm : ℕ) (c : ℂ) (π : ℤ → ℂ → ℂ) (ε : ℝ) : Prop :=
  ∀ i,
    ∃ I,
      InvLift c (π i) (π i) (k * nm) (1 - ε) I ∧ ∀ u ∈ ball (0 : ℂ) (1 - ε), ‖I u - u‖ ≤ ε

/--
**The net**, proof of [Jas26b, Lemma 7.2]: the images of one point of a circle `|u| = 1 - b` under
the inverse lifts `I_j`,
`0 ≤ j < n`, come within distance `1` of every point of these circles at all vertices. The
constants depend only on `Cξ`.
-/
theorem net {Cξ : ℝ} (hC : 1 ≤ Cξ) :
    ∃ c₀ K : ℝ,
      0 < c₀ ∧
        1 ≤ K ∧
          ∀ (k nm : ℕ) (c : ℂ) (W : Set ℂ) (a : ℤ → ℂ) (π : ℤ → ℂ → ℂ) (ε A L : ℝ) (ζ : ℂ),
            Conf k nm c W a π ε →
              1 ≤ A →
                ε = A / k →
                  Real.log (10 * k) ≤ L →
                    IsPrimitiveRoot ζ k →
                      (∀ i, ‖(deriv (f c)^[nm] (a i))⁻¹ - ζ‖ ≤ Cξ / k ^ 2) →
                        Near k nm c π ε →
                          ε * L ≤ c₀ →
                            ∀ b : ℝ,
                              K * (ε * L) ≤ b →
                                b ≤ 1 / 2 →
                                  ∀ (i i' : ℤ) (u w : ℂ),
                                    ‖u‖ = 1 - b →
                                      ‖w‖ = 1 - b →
                                        ∃ j < k * nm,
                                          (nm : ℤ) ∣ i' - (i - j) ∧
                                            ∀ I,
                                              InvLift c (π i) (π (i - j)) j (1 - ε) I →
                                                dD (I u) w ≤ 1 :=
  by
  obtain ⟨c₆, C₆, hc₆, -, hC₆, H⟩ := Disk.lemma_6_6 hC
  refine ⟨c₆, 4 * (C₆ + 16), hc₆, by linarith, ?_⟩
  intro k nm c W a π ε A L ζ T hA hεA hL hζ hm hnear hεL b hb hb2 i i' u w hu hw
  have h1 := T.ε_pos; have h2 := T.ε_le
  have hpi := Real.pi_lt_d2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by have := T.two_le; omega : 0 < k)
  have hkε : 1 / (k : ℝ) ≤ ε := by rw [hεA]; gcongr
      -- the order that reaches the vertex `i'`
  have hnm : (0 : ℤ) < nm := by exact_mod_cast T.nm_pos
  obtain ⟨a₀, ha₀⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (i - i') hnm.ne')
  have ha₀' : a₀ < nm := by
    have := Int.emod_lt_of_pos (i - i') hnm; rw [ha₀] at this
    exact_mod_cast this
  have ha₀d : (nm : ℤ) ∣ i' - (i - a₀) :=
    by
    have h3 := Int.emod_add_mul_ediv (i - i') nm
    exact ⟨-((i - i') / nm), by rw [← ha₀]; linear_combination h3⟩
  have hkpos : 0 < k := by have := T.two_le; omega
  have ha₀n : a₀ ≤ k * nm := ha₀'.le.trans (Nat.le_mul_of_pos_left _ hkpos)
  obtain ⟨Ia, hIa⟩ := T.exists_inv i ha₀n
  obtain ⟨Ib, hIb⟩ := T.exists_inv (i - a₀) (j := k * nm - a₀) (by omega)
  obtain ⟨In, hIn, hInn⟩ := hnear i
  obtain ⟨I₁, hI₁, hI₁n⟩ := hnear (i - a₀)
  obtain ⟨J, D, hJ, hJk⟩ := T.data hA hεA hL hζ hm (i - a₀) hI₁ hI₁n
  have hL1 := D.one_le_L
  have hε1 : ε ≤ ε * L := le_mul_of_one_le_right h1.le hL1
  have hbε : (C₆ + 16) * (ε * L) ≤ b / 4 := by linarith
  have hC6ε : 0 < C₆ * (ε * L) := by positivity
  have hb16 : 16 * ε ≤ b / 4 := by nlinarith
  have hsub : ball (0 : ℂ) (1 - 4 * ε) ⊆ ball 0 (1 - ε) := ball_subset_ball (by linarith)
  have hu4 : u ∈ ball (0 : ℂ) (1 - 4 * ε) := by rw [mem_ball_zero_iff, hu]; linarith
  have hIam : MapsTo Ia (ball 0 (1 - 4 * ε)) (ball 0 (1 - ε)) := fun v hv =>
    by
    have h3 := T.inv_le hIa (hsub hv)
    rw [mem_ball_zero_iff] at hv ⊢
    nlinarith [norm_nonneg v]
  -- the modulus of `Ia u`
  set v := Ia u with hv
  have hv1 : ‖v‖ ≤ 1 - b + 2 * ε := by
    have h3 := T.inv_le hIa (hsub hu4); rw [hu] at h3
    rw [hv]; nlinarith
  have hv2 : 1 - b - 3 * ε ≤ ‖v‖ :=
    by
    have e1 : π (i - a₀ - (k * nm - a₀ : ℕ)) = π i :=
      T.π_congr ⟨-k, by push_cast [ha₀n]; ring⟩
    have e2 := comp (hIa.mono (by linarith : 1 - 4 * ε ≤ 1 - ε)) hIb hIam
    rw [e1, show a₀ + (k * nm - a₀) = k * nm by omega] at e2
    have e3 : Ib v = In u := T.inv_uniq le_rfl (by linarith) e2 (hIn.mono (by linarith)) hu4
    have e4 := T.inv_le hIb (hIam hu4)
    rw [← hv, e3] at e4
    have e5 := hInn u (hsub hu4)
    have e6 := norm_sub_norm_le u (In u)
    rw [norm_sub_rev, hu] at e6
    by_contra! hcon
    nlinarith [norm_nonneg v]
  -- the rotation
  have hb1 : (0 : ℝ) < 1 - b := by linarith
  set w₀ : ℂ := ((‖v‖ / (1 - b) : ℝ) : ℂ) * w with hw₀
  have hw₀n : ‖w₀‖ = ‖v‖ := by
    rw [hw₀, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hw,
      div_mul_cancel₀ _ hb1.ne']
  have hww : ‖w - w₀‖ ≤ 3 * ε :=
    by
    have e1 : w - w₀ = ((1 - ‖v‖ / (1 - b) : ℝ) : ℂ) * w := by rw [hw₀]; push_cast; ring
    have e2 : (1 - ‖v‖ / (1 - b)) * (1 - b) = 1 - b - ‖v‖ := by
      rw [sub_mul, div_mul_cancel₀ _ hb1.ne']; ring
    have e3 : |1 - b| = 1 - b := abs_of_pos hb1
    rw [e1, norm_mul, norm_real, hw, Real.norm_eq_abs, ← e3, ← abs_mul, e3, e2, abs_le]
    constructor <;> linarith
  obtain ⟨m₀, hm₀⟩ := Disk.Data.exists_root T.two_le hζ hw₀n (by linarith)
  set m := m₀ % k with hmdef
  have hmk : m < k := Nat.mod_lt _ hkpos
  have hζm : ζ ^ m₀ = ζ ^ m := by
    conv_lhs =>
      rw [← Nat.mod_add_div m₀ k, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  rw [hζm] at hm₀
  have hrot :=
    (H k A L ζ J D (by rw [← hεA]; exact hεL) v (by rw [← hεA]; linarith)).1 m hmk.le
  rw [← hεA] at hrot
  refine ⟨a₀ + m * nm, ?_, ?_, fun I hI => ?_⟩
  · calc
      a₀ + m * nm < nm + m * nm := by omega
      _ = (m + 1) * nm := by ring
      _ ≤ k * nm := Nat.mul_le_mul_right _ hmk
  · obtain ⟨q, hq⟩ := ha₀d
    exact ⟨q + m, by push_cast; linear_combination hq⟩
  · have hjn : a₀ + m * nm ≤ k * nm := by
      calc
        a₀ + m * nm ≤ nm + m * nm := by omega
        _ = (m + 1) * nm := by ring
        _ ≤ k * nm := Nat.mul_le_mul_right _ hmk
    have e1 : π (i - (a₀ + m * nm : ℕ)) = π (i - a₀) := T.π_congr ⟨-m, by push_cast; ring⟩
    rw [e1] at hI
    have e2 := comp (hIa.mono (by linarith : 1 - 4 * ε ≤ 1 - ε)) (hJ m hmk.le) hIam
    have e3 : I u = J m v := T.inv_uniq hjn (by linarith) (hI.mono (by linarith)) e2 hu4
    have hdist : ‖J m v - w‖ ≤ 1 / 4 * (1 - ‖w‖) :=
      by
      have e4 : J m v - w = (J m v - ζ ^ m * v) - (w₀ - ζ ^ m * v) - (w - w₀) := by ring
      have e5 : 2 * Real.pi / k ≤ 7 * ε := by rw [← mul_one_div]; nlinarith [Real.pi_pos]
      rw [e4, hw]
      calc
        _ ≤ ‖J m v - ζ ^ m * v‖ + ‖w₀ - ζ ^ m * v‖ + ‖w - w₀‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ C₆ * (ε * L) + 7 * ε + 3 * ε := by linarith
        _ ≤ _ := by nlinarith
    rw [e3]
    have hJD := (hJ m hmk.le).maps (hIam hu4)
    exact dD_of_near (mem_D.1 hJD) (by rw [hw]; linarith) le_rfl hdist

end Conf

/-! ## 8. The moved circles -/

/-- The situation of [Jas26b, Lemma 7.2] after the lifts have been taken: `h i` are the lifts of a
marked motion, `g i` their inverses;
`net` combines the net with (7.2) and Lemma 7.1. -/
structure Circles (C C₁ ε b : ℝ) (nm : ℕ) (h g : ℤ → ℂ → ℂ) : Prop where
  nm_pos : 0 < nm
  cont : ∀ i, ContinuousOn (h i) (ball 0 1)
  maps : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, h i u ∈ ball (0 : ℂ) 1
  gcont : ∀ i, ContinuousOn (g i) (ball 0 1)
  gmaps : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, g i u ∈ ball (0 : ℂ) 1
  hg : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, h i (g i u) = u
  gh : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, g i (h i u) = u
  zero : ∀ i, h i 0 = 0
  per : ∀ i i', (nm : ℤ) ∣ i' - i → EqOn (h i) (h i') (ball 0 1)
  qi : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
    dD (h i u) (h i v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (h i u) (h i v))
  modulus : ∀ i, ∀ ρ t : ℝ, 0 < ρ → ρ < 1 → 0 < t → t < 1 →
    ((∀ u : ℂ, ‖u‖ = ρ → t ≤ ‖h i u‖) → Real.log (1 / ρ) ≤ 3 * Real.log (1 / t)) ∧
    ((∀ u : ℂ, ‖u‖ = ρ → ‖h i u‖ ≤ t) → Real.log (1 / t) ≤ 3 * Real.log (1 / ρ))
  net : ∀ (i i' : ℤ) (u w : ℂ), ‖u‖ = 1 - b → ‖w‖ = 1 - b → ∃ (j : ℤ) (I I' : ℂ → ℂ), (nm : ℤ)
      ∣ i' - j ∧ dD (I u) w ≤ 1 ∧
    DifferentiableOn ℂ I (ball 0 (1 - ε)) ∧ MapsTo I (ball 0 (1 - ε)) (ball 0 1) ∧
    DifferentiableOn ℂ I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} ∧
    MapsTo I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} (ball 0 1) ∧ I' 0 = 0 ∧
    (∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h j (I x)) ≤ C₁) ∧
    ∀ x ∈ ball (0 : ℂ) (1 - ε), ∀ y ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (I' (h i y))
        ≤ C * (1 + dD (I x) (I y))

namespace Circles
variable {C C₁ ε b : ℝ} {nm : ℕ} {h g : ℤ → ℂ → ℂ} (T : Circles C C₁ ε b nm h g)
include T

lemma g_zero (i : ℤ) : g i 0 = 0 := by
  have := T.gh i 0 zero_D; rwa [T.zero] at this

/-- the circle point nearest to the origin -/
lemma exists_min (hb : 0 < b) (hb1 : b ≤ 1 / 2) :
    ∃ (i₀ : ℤ) (u₀ : ℂ), ‖u₀‖ = 1 - b ∧ ∀ i u, ‖u‖ = 1 - b → ‖h i₀ u₀‖ ≤ ‖h i u‖ :=
  by
  have hsub : sphere (0 : ℂ) (1 - b) ⊆ ball 0 1 := fun u hu => by
    rw [mem_sphere_zero_iff_norm] at hu; rw [mem_ball_zero_iff, hu]; linarith
  have h1 :
    ∀ i : ℤ,
      ∃ u ∈ sphere (0 : ℂ) (1 - b), ∀ v ∈ sphere (0 : ℂ) (1 - b), ‖h i u‖ ≤ ‖h i v‖ :=
    fun i =>
    by
    obtain ⟨u, hu, hmin⟩ :=
      (isCompact_sphere (0 : ℂ) (1 - b)).exists_isMinOn
        (NormedSpace.sphere_nonempty.2 (by linarith)) ((T.cont i).mono hsub).norm
    exact ⟨u, hu, fun v hv => hmin hv⟩
  choose m hm hmin using h1
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image (Finset.range nm) (fun i => ‖h i (m i)‖)
      ⟨0, Finset.mem_range.2 T.nm_pos⟩
  refine ⟨i₀, m i₀, by simpa using hm i₀, fun i u hu => ?_⟩
  have hnm : (0 : ℤ) < nm := by exact_mod_cast T.nm_pos
  obtain ⟨i', hi'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hnm.ne')
  have hi1 : i' < nm := by have := Int.emod_lt_of_pos i hnm; rw [hi'] at this; exact_mod_cast this
  have hu' : u ∈ sphere (0 : ℂ) (1 - b) := by simpa using hu
  have h3 :=
    T.per i i'
      ⟨-(i / nm), by
        have := Int.emod_add_mul_ediv i nm
        rw [← hi']
        linear_combination this⟩
      (hsub hu')
  rw [h3]
  exact (hi₀ i' (Finset.mem_range.2 hi1)).trans (hmin i' u hu')

/-- the disk inside the nearest point is covered by the moved disks -/
lemma inside (_hb1 : b ≤ 1 / 2) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) (i : ℤ)
    (hmin : ∀ u : ℂ, ‖u‖ = 1 - b → R ≤ ‖h i u‖) {v : ℂ} (hv : ‖v‖ < R) : ‖g i v‖ < 1 - b :=
  by
  by_contra! hcon
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have h1 : IsPreconnected ((fun v => ‖g i v‖) '' ball 0 R) :=
    (preconn_ball R).image _ ((T.gcont i).mono hsub).norm
  obtain ⟨x, hx, hx1⟩ :=
    h1.Icc_subset ⟨0, mem_ball_self hR, by simp [T.g_zero]⟩ ⟨v, by simpa using hv, rfl⟩
      (show 1 - b ∈ Icc (0 : ℝ) ‖g i v‖ from ⟨by linarith, hcon⟩)
  have h2 := hmin _ hx1
  rw [T.hg i x (hsub hx)] at h2
  rw [mem_ball_zero_iff] at hx; linarith

/-- **The maximum principle**, proof of [Jas26b, Lemma 7.2(b)] -/
lemma near_id {i : ℤ} {R C₂ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hεb : ε < b) (_hb1 : b ≤ 1 / 2)
    (hR : ∀ u, ‖u‖ = 1 - b → R ≤ ‖h i u‖) (hRb : 1 - R ≤ C₂ * b) (hins : ∀ v, ‖v‖ < R → ‖g i v‖ <
        1 - b) {I I' : ℂ → ℂ}
    (hI : ∀ x, ‖x‖ = 1 - b → I x ∈ ball (0 : ℂ) 1 ∧ dD (I x) x ≤ 1)
    (hd : DifferentiableOn ℂ I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)})
    (hm : MapsTo I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} (ball 0 1))
    (hII : ∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h i (I x)) ≤ C₁) {v : ℂ} (hv : ‖v‖ < R)
        (hv1 : ‖v‖ < 1) :
    ‖I' v - v‖ ≤ (4 + 8 * Real.exp (C₁ + C * 2)) * C₂ * b := by
  set Ω : Set ℂ := {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - b)} with hΩ
  set K : Set ℂ := h i '' closedBall 0 (1 - b) with hK
  have hcb : closedBall (0 : ℂ) (1 - b) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn ((T.cont i).mono hcb)
  have hΩK : Ω ⊆ K := fun y hy => ⟨g i y, ball_subset_closedBall hy.2, T.hg i y hy.1⟩
  have hclK : closure Ω ⊆ K := closure_minimal hΩK hKc.isClosed
  have hKU : K ⊆ {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T.maps i x (hcb hx), ?_⟩
    rw [T.gh i x (hcb hx)]; exact closedBall_subset_ball (by linarith) hx
  have hΩo : IsOpen Ω := (T.gcont i).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hdc : DiffContOnCl ℂ (fun v => I' v - v) Ω :=
    ⟨(hd.mono (hΩK.trans hKU)).sub differentiableOn_id, (hd.continuousOn.mono (hclK.trans
        hKU)).sub continuousOn_id⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (hKc.isBounded.subset hΩK)
      hdc (fun y hy => ?_)
    (subset_closure ⟨mem_D.2 hv1, by simpa using hins v hv⟩)
  rw [frontier, hΩo.interior_eq] at hy
  obtain ⟨x, hx, rfl⟩ := hclK hy.1
  have hxD := hcb hx
  have hxn : ‖x‖ = 1 - b := by
    refine le_antisymm (by simpa using hx) ?_
    by_contra! hcon
    exact hy.2 ⟨T.maps i x hxD, by rw [T.gh i x hxD]; simpa using hcon⟩
  obtain ⟨a1, a2⟩ := hI x hxn
  have hxε : x ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff]; linarith
  have h1 := T.maps i x hxD
  have h2 := T.maps i _ a1
  have h3 : I' (h i x) ∈ ball (0 : ℂ) 1 := hm ⟨h1, by rw [T.gh i x hxD]; exact hxε⟩
  have h4 := dD_tri (mem_D.1 h3) (mem_D.1 h2) (mem_D.1 h1)
  have h5 := (T.qi i _ a1 x hxD).1
  have h6 : C * (1 + dD (I x) x) ≤ C * 2 := by gcongr; linarith
  have h7 := dD_norm (mem_D.1 h3) (mem_D.1 h1) (h4.trans (add_le_add (hII x hxε) (h5.trans h6)))
  refine h7.trans ?_
  rw [mul_assoc]
  gcongr
  linarith [hR x hxn]

end Circles

/-- **The circles**, proof of [Jas26b, Lemma 7.2(a)]: all moved circles lie at comparable depth,
comparable to `b`. The constants
`C₂`, `b₀` depend only on the constants `C`, `C₁` of Lemma 7.1. -/
theorem circles {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 ≤ C₁) : ∃ C₂ b₀ : ℝ, 1 ≤ C₂ ∧ 0 < b₀ ∧ b₀ ≤ 1 / 2 ∧
    ∀ (ε b : ℝ) (nm : ℕ) (h g : ℤ → ℂ → ℂ), Circles C C₁ ε b nm h g → 0 < ε → 2 * ε ≤ b → b ≤ b₀ →
      ∃ R : ℝ, 1 / 2 ≤ R ∧ R < 1 ∧ b ≤ C₂ * (1 - R) ∧ 1 - R ≤ C₂ * b ∧
        (∀ i u, ‖u‖ = 1 - b → R ≤ ‖h i u‖ ∧ 1 - R ≤ C₂ * (1 - ‖h i u‖)) ∧ ∀ i v, ‖v‖ < R → ‖g i v‖
            < 1 - b := by
  set C₃ := Real.log (4 * (1 + 64 * Real.exp (2 * C))) with hC₃
  set C₄ := 8 * Real.exp (C * 2 + C₁ + C * (1 + C₃)) with hC₄
  have hC₃0 : 0 ≤ C₃ := Real.log_nonneg (by linarith [Real.exp_pos (2 * C)])
  have hC₄1 : 8 ≤ C₄ := by
    have := Real.one_le_exp (show 0 ≤ C * 2 + C₁ + C * (1 + C₃) by positivity)
    linarith
  refine ⟨6 * C₄, 1 / (12 * C₄), by linarith, by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  intro ε b nm h g T hε hεb hb
  have hbC : b * (12 * C₄) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hb
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 1 / 2 := by nlinarith
  obtain ⟨i₀, u₀, hu₀, hmin⟩ := T.exists_min hb0 hb1
  set R := ‖h i₀ u₀‖ with hRdef
  have hu₀D : u₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu₀]; linarith
  have hR1 : R < 1 := mem_D.1 (T.maps i₀ u₀ hu₀D)
  have hR0 : 0 < R := norm_pos_iff.2 fun h0 => by
    have h1 := T.gh i₀ u₀ hu₀D
    rw [h0, T.g_zero] at h1
    rw [← h1, norm_zero] at hu₀; linarith
  have hins : ∀ i v, ‖v‖ < R → ‖g i v‖ < 1 - b := fun i v hv => T.inside hb1 hR0 hR1 i (fun u hu
      => hmin i u hu) hv
  -- the point one unit closer to the origin
  set q : ℝ := 1 - (1 - R) / 4 with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  set v : ℂ := (q : ℂ) * h i₀ u₀ with hv
  have hvn : ‖v‖ = q * R := by rw [hv, norm_mul, norm_real, Real.norm_of_nonneg hq0.le]
  have hvR : ‖v‖ < R := by rw [hvn]; nlinarith
  have hvD : v ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have d1 : dD v (h i₀ u₀) ≤ 1 := by
    refine dD_of_near (mem_D.1 hvD) hR1 le_rfl ?_
    have e1 : v - h i₀ u₀ = ((q - 1 : ℝ) : ℂ) * h i₀ u₀ := by rw [hv]; push_cast; ring
    rw [e1, norm_mul, norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), ← hRdef]
    nlinarith
  set x := g i₀ v with hx
  have hxn : ‖x‖ < 1 - b := hins i₀ v hvR
  have hxD : x ∈ ball (0 : ℂ) 1 := T.gmaps i₀ v hvD
  have hhx : h i₀ x = v := T.hg i₀ v hvD
  have d2 : dD x u₀ ≤ 2 * C := by
    have := (T.qi i₀ x hxD u₀ hu₀D).2
    rw [hhx] at this
    nlinarith
  have hxε : x ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff]; linarith
  have hu₀ε : u₀ ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff]; linarith
  -- all circles lie outside `r` and inside `r + C`
  have hall : ∀ i w, ‖w‖ = 1 - b → 1 - R ≤ C₄ * (1 - ‖h i w‖) := by
    intro i w hw
    have hwD : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw]; linarith
    obtain ⟨j, I, I', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := T.net i₀ i u₀ w hu₀ hw
    have e1 : dD (I x) (I u₀) ≤ C₃ := dD_pick_sub hε (by linarith) a3 a4 (by linarith)
        (by rw [hu₀]; linarith) d2
    have hIu : I u₀ ∈ ball (0 : ℂ) 1 := a4 hu₀ε
    have hsub : ball (0 : ℂ) R ⊆ {v ∈ ball (0 : ℂ) 1 | g i₀ v ∈ ball (0 : ℂ) (1 - ε)} :=
        fun y hy => by
      rw [mem_ball_zero_iff] at hy
      exact ⟨by rw [mem_ball_zero_iff]; linarith,
        by rw [mem_ball_zero_iff]; linarith [hins i₀ y hy]⟩
    have e2 : ‖I' v‖ ≤ q := by
      have e3 := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) (a5.mono hsub)
        (by rw [a7]; exact (a6.mono_left hsub).mono_right ball_subset_closedBall) (z := v)
            (by simpa using hvR)
      rw [a7, dist_zero_right, dist_zero_right, hvn] at e3
      calc _ ≤ _ := e3
        _ = q := by field_simp
    have hI'v : I' v ∈ ball (0 : ℂ) 1 := a6 (hsub (by simpa using hvR))
    have hhu₀ : h i₀ u₀ ∈ {v ∈ ball (0 : ℂ) 1 | g i₀ v ∈ ball (0 : ℂ) (1 - ε)} :=
      ⟨T.maps _ _ hu₀D, by rw [T.gh _ _ hu₀D]; exact hu₀ε⟩
    have hI'h := a6 hhu₀
    have e4 := (dD_zero_bounds (mem_D.1 hI'v)).2
    have e5 : Real.log (2 / (1 - ‖I' v‖)) ≤ Real.log (8 / (1 - R)) := by
      have := mem_D.1 hI'v
      apply Real.log_le_log (div_pos two_pos (by linarith))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have e6 := a9 u₀ hu₀ε x hxε
    rw [hhx, dD_comm (I u₀)] at e6
    have e7 := a8 u₀ hu₀ε
    rw [dD_comm] at e7
    have hhj : h j (I u₀) ∈ ball (0 : ℂ) 1 := T.maps _ _ hIu
    have e8 := (T.qi j w hwD (I u₀) hIu).1
    rw [dD_comm w] at e8
    have hhw := T.maps j w hwD
    have e9 : h i w = h j w := (T.per j i a1 hwD).symm
    have t1 := dD_tri (mem_D.1 hhw) (mem_D.1 hhj) (show ‖(0 : ℂ)‖ < 1 by simp)
    have t2 := dD_tri (mem_D.1 hhj) (mem_D.1 hI'h) (show ‖(0 : ℂ)‖ < 1 by simp)
    have t3 := dD_tri (mem_D.1 hI'h) (mem_D.1 hI'v) (show ‖(0 : ℂ)‖ < 1 by simp)
    have t4 := (dD_zero_bounds (mem_D.1 hhw)).1
    have hC0 : 0 ≤ C := by linarith
    have t5 : Real.log (1 / (1 - ‖h j w‖)) ≤ (C * 2 + C₁ + C * (1 + C₃)) + Real.log (8 / (1 - R))
        := by
      have b1 : C * (1 + dD (I u₀) w) ≤ C * 2 := by gcongr; linarith
      have b2 : C * (1 + dD (I x) (I u₀)) ≤ C * (1 + C₃) := by gcongr
      linarith
    have hpos : 0 < 1 - ‖h j w‖ := by have := mem_D.1 hhw; linarith
    have hRpos : 0 < 1 - R := by linarith
    rw [← Real.log_exp (C * 2 + C₁ + C * (1 + C₃)), ← Real.log_mul (Real.exp_pos _).ne' (by
        positivity),
      Real.log_le_log_iff (by positivity) (by positivity), ← mul_div_assoc, div_le_div_iff₀ hpos
          hRpos] at t5
    rw [e9, hC₄]; linarith
  -- the modulus
  have hbpos : (0 : ℝ) < 1 - b := by linarith
  have m1 := (T.modulus i₀ (1 - b) R hbpos (by linarith) hR0 hR1).1 fun u hu => hmin i₀ u hu
  set t := 1 - (1 - R) / C₄ with ht
  have htq : (1 - R) / C₄ ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htq0 : 0 < (1 - R) / C₄ := div_pos (by linarith) (by positivity)
  have m2 := (T.modulus i₀ (1 - b) t hbpos (by linarith) (by linarith) (by linarith)).2 fun u hu
      => by
    have := hall i₀ u hu
    rw [ht, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]; linarith
  have l1 : ∀ y : ℝ, 0 < y → 1 - y ≤ Real.log (1 / y) := fun y hy => by
    rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hy]
  have l2 : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ 1 → Real.log (1 / y) ≤ 2 * (1 - y) := fun y hy hy1 => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / y by positivity)
    refine h1.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; nlinarith
  have hRb : 1 - R ≤ 6 * C₄ * b := by
    have h1 := l1 t (by linarith)
    have h2 := l2 (1 - b) (by linarith) (by linarith)
    have h3 : (1 - R) / C₄ ≤ 6 * b := by linarith
    rw [div_le_iff₀ (by positivity)] at h3; linarith
  have hR2 : 1 / 2 ≤ R := by nlinarith
  refine ⟨R, hR2, hR1, ?_, hRb, fun i u hu => ⟨hmin i u hu, ?_⟩, hins⟩
  · have h1 := l1 (1 - b) hbpos
    have h2 := l2 R hR2 hR1.le
    nlinarith
  · have h1 := hall i u hu
    have h2 : 0 < 1 - R := by linarith
    nlinarith

/-! ## 9. The relation (7.2) and the core of Lemma 7.2 -/

/-- the points of `W` at the time `s` -/
def Wof (w : ℤ → ℂ → ℂ) (s : ℂ) : Set ℂ := range fun i => w i s

lemma Marked.image {w a : ℤ → ℂ → ℂ} {M : Motion} (hM : Marked w a M) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) : M.H s '' Wof w 0 = Wof w s :=
  by
  ext z; constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hM.w i s hs).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hM.w i s hs⟩

lemma Marked.compl {w a : ℤ → ℂ → ℂ} {M : Motion} (hM : Marked w a M) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) 1) (z : ℂ) : M.H s z ∈ (Wof w s)ᶜ ↔ z ∈ (Wof w 0)ᶜ := by
  rw [← hM.image hs, mem_compl_iff, mem_compl_iff, (M.H s).injective.mem_set_image]

/-- `W` as a finite set -/
lemma Track.exists_finset {k nm : ℕ} {c : ℂ → ℂ} {w a : ℤ → ℂ → ℂ} (T : Track k nm c w a)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    ∃ S : Finset ℂ, (S : Set ℂ) = Wof w s ∧ 2 ≤ S.card := by
  classical
  have hn : (0 : ℤ) < (k * nm : ℕ) := by exact_mod_cast T.n_pos
  refine ⟨(Finset.range (k * nm)).image fun i : ℕ => w i s, ?_, ?_⟩
  · ext z
    simp only [Finset.coe_image, Finset.coe_range, mem_image, mem_Iio, Wof, mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨i', hi'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hn.ne')
      have hi1 : i' < k * nm := by have := Int.emod_lt_of_pos i hn; rw [hi'] at this; exact_mod_cast
        this
      refine ⟨i', hi1, congrFun (T.w_congr (i := i) (j := i') ⟨-(i / (k * nm : ℕ)), ?_⟩) s⟩
      have := Int.emod_add_mul_ediv i (k * nm : ℕ); rw [← hi']; linear_combination this
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · have := T.two_le; have := T.nm_pos; nlinarith
    · intro i hi j hj hij
      rw [Finset.coe_range, mem_Iio] at hi hj
      obtain ⟨q, hq⟩ := T.w_inj i j s hs hij
      have h1 : |(j : ℤ) - i| < (k * nm : ℕ) := by rw [abs_lt]; constructor <;> omega
      have h2 : (j : ℤ) - i = 0 := Int.eq_zero_of_abs_lt_dvd ⟨q, hq⟩ h1
      omega

/--
The data of [Jas26b, Lemma 7.2] on a step, with one motion `M` that avoids the critical values: `π
i` and `π' i` are the based disks at
the vertices at the two ends of the step. -/
structure StepData (k nm : ℕ) (c : ℂ → ℂ) (w a : ℤ → ℂ → ℂ) (s₁ : ℂ) (π π' : ℤ → ℂ → ℂ)
    (ε : ℝ) (M : Motion) : Prop where
  T : Track k nm c w a
  hs : ‖s₁‖ ≤ 1 / 2
  cf : Conf k nm (c 0) (Wof w 0) (fun i => a i 0) π ε
  based' : ∀ i, Based (Wof w s₁)ᶜ (a i s₁) (π' i)
  per' : ∀ i, π' (i + nm) = π' i
  marked : Marked w a M
  /-- the moved disks avoid the critical values -/
  avoid :
    ∀ s ∈ ball (0 : ℂ) 1,
      ∀ i,
        ∀ u ∈ ball (0 : ℂ) (1 - ε),
          ∀ l, 1 ≤ l → l ≤ k * nm → M.H s (π i u) ≠ (f (c s))^[l] 0

/-- the constant `C₁` of Lemma 7.1(b), as a property -/
def Close (C₁ : ℝ) : Prop :=
  ∀ (M M' : Motion) (W : Finset ℂ) (s α α' : ℂ) (π π' h h' : ℂ → ℂ),
    2 ≤ W.card →
      ‖s‖ ≤ 1 / 2 →
        (∀ t ∈ ball (0 : ℂ) 1, ∀ w ∈ W, M.H t w = M'.H t w) →
          (∀ t ∈ ball (0 : ℂ) 1, M.H t α = M'.H t α) →
            M.H s α = α' →
              Based (W : Set ℂ)ᶜ α π →
                Based (M.H s '' W)ᶜ α' π' →
                  IsLift π π' (M.H s) h →
                    IsLift π π' (M'.H s) h' → ∀ u ∈ ball (0 : ℂ) 1, dD (h u) (h' u) ≤ C₁

/-- the constant `C` of Lemma 7.1(a), as a property -/
def QI (C : ℝ) : Prop := ∀ h, LiftedMotion h → ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
  dD (h u) (h v) ≤ C * (1 + dD u v) ∧ dD u v ≤ C * (1 + dD (h u) (h v))

namespace StepData
variable {k nm : ℕ} {c : ℂ → ℂ} {w a : ℤ → ℂ → ℂ} {s₁ : ℂ} {π π' : ℤ → ℂ → ℂ} {ε : ℝ} {M : Motion}
  (D : StepData k nm c w a s₁ π π' ε M)
include D

lemma s_mem : s₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith [D.hs]

lemma π'_congr {i j : ℤ} (h : (nm : ℤ) ∣ j - i) : π' j = π' i := Center.Data.per_congr D.per' h

/-- the lift of a marked motion at a vertex -/
lemma exists_lift {G : Motion} (hG : Marked w a G) (i : ℤ) :
    ∃ h, IsLift (π i) (π' i) (G.H s₁) h :=
  exists_isLift (D.cf.based i) (D.based' i) _ (fun z hz => (hG.compl D.s_mem z).2 hz)
    (hG.a i _ D.s_mem)

lemma lifted {G : Motion} (hG : Marked w a G) {i : ℤ} {h : ℂ → ℂ}
    (hh : IsLift (π i) (π' i) (G.H s₁) h) : LiftedMotion h :=
  by
  obtain ⟨S, hS, hS2⟩ := D.T.exists_finset zero_D
  exact ⟨G, S, s₁, _, _, π i, π' i, hS2, D.hs, hS ▸ D.cf.based i, by
    rw [hS, hG.image D.s_mem]
    exact D.based' i, hh⟩

lemma close {C₁ : ℝ} (h1 : Close C₁) {G G' : Motion} (hG : Marked w a G)
    (hG' : Marked w a G') {i : ℤ} {h h' : ℂ → ℂ} (hh : IsLift (π i) (π' i) (G.H s₁) h)
    (hh' : IsLift (π i) (π' i) (G'.H s₁) h') : ∀ u ∈ ball (0 : ℂ) 1, dD (h u) (h' u) ≤ C₁ :=
  by
  obtain ⟨S, hS, hS2⟩ := D.T.exists_finset zero_D
  refine
    h1 G G' S s₁ _ _ (π i) (π' i) h h' hS2 D.hs (fun t ht z hz => ?_) (fun t ht => ?_)
      (hG.a i _ D.s_mem) (hS ▸ D.cf.based i)
      (by rw [hS, hG.image D.s_mem]; exact D.based' i) hh hh'
  · have : z ∈ Wof w 0 := hS ▸ hz
    obtain ⟨j, rfl⟩ := this
    rw [hG.w j t ht, hG'.w j t ht]
  · rw [hG.a i t ht, hG'.a i t ht]

/-- **(7.2)**, with the inverse lift `I'` at the end of the step constructed from that at the
start and from the lifts of `M` and of
`G^{(j)}`. -/
lemma transfer (hS : Slodkowski) {C C₁ : ℝ} (hQ : QI C) (h1 : Close C₁) {h g : ℤ → ℂ → ℂ}
    (hh : ∀ i, IsLift (π i) (π' i) (M.H s₁) (h i)) (hgc : ∀ i, ContinuousOn (g i) (ball 0 1))
    (hgh : ∀ i, ∀ u ∈ ball (0 : ℂ) 1, g i (h i u) = u) (hhg : ∀ i, ∀ u ∈ ball (0 : ℂ) 1,
        h i (g i u) = u)
    (hg0 : ∀ i, g i 0 = 0) (i : ℤ) {j : ℕ} (hj : j ≤ k * nm) {I : ℂ → ℂ} (hI : InvLift (c 0) (π i)
        (π (i - j)) j (1 - ε) I) :
    ∃ I' : ℂ → ℂ, DifferentiableOn ℂ I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} ∧
      MapsTo I' {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} (ball 0 1) ∧ I' 0 = 0 ∧
      (∀ v ∈ {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)}, (f (c s₁))^[j] (π' (i - j)
          (I' v)) = π' i v) ∧
      (∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h (i - j) (I x)) ≤ C₁) ∧
      ∀ x ∈ ball (0 : ℂ) (1 - ε), ∀ y ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (I' (h i y))
          ≤ C * (1 + dD (I x) (I y)) := by
  have hs := D.s_mem
  have hsub := D.cf.sub_D
  set O : Set ℂ := ⋃ i, π i '' ball 0 (1 - ε) with hO
  have hε : 0 < 1 - ε := by linarith [D.cf.ε_le]
  obtain ⟨G, hG, hGj⟩ := D.T.lifted_motion hS D.marked (O := O) (j := j)
    (fun x hx l hxl => by
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
      exact (D.cf.based i).maps u (hsub hu) ⟨l, hxl.symm⟩)
    (fun i => mem_iUnion.2 ⟨i, 0, mem_ball_self hε, (D.cf.based i).zero⟩)
    (fun s hs x hx l hl hlj => by
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
      exact D.avoid s hs i u hu l hl (hlj.trans hj))
  obtain ⟨γ, hγ⟩ := D.exists_lift hG (i - j)
  set U : Set ℂ := {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} with hU
  have hUo : IsOpen U := (hgc i).isOpen_inter_preimage isOpen_ball isOpen_ball
  have hgU : ∀ v ∈ U, g i v ∈ ball (0 : ℂ) (1 - ε) := fun v hv => hv.2
  have hm : ∀ v ∈ U, γ (I (g i v)) ∈ ball (0 : ℂ) 1 := fun v hv => hγ.maps _ (hI.maps (hgU v hv))
  have heq : ∀ v ∈ U, (f (c s₁))^[j] (π' (i - j) (γ (I (g i v)))) = π' i v := fun v hv => by
    have e1 := hI.eq _ (hgU v hv)
    rw [hγ.eq _ (hI.maps (hgU v hv)), hGj s₁ hs _ (by rw [e1]; exact mem_iUnion.2 ⟨i, _, hgU v hv,
        rfl⟩), e1,
      ← (hh i).eq _ (hsub (hgU v hv)), hhg i v hv.1]
  have hUh : ∀ x ∈ ball (0 : ℂ) (1 - ε), g i (h i x) = x := fun x hx => hgh i x (hsub hx)
  refine ⟨fun v => γ (I (g i v)), ?_, hm, by simp only [hg0, hI.zero, hγ.zero], heq,
      fun x hx => ?_, fun x hx y hy => ?_⟩
  · have hc : ContinuousOn (fun v => γ (I (g i v))) U :=
      hγ.cont.comp (hI.diff.continuousOn.comp ((hgc i).mono fun v hv => hv.1) hgU)
          fun v hv => hI.maps (hgU v hv)
    have hB := D.based' (i - j)
    refine hol_of_comp (q := fun u => (f (c s₁))^[j] (π' (i - j) u)) hUo hc ((D.based'
        i).diff.mono fun v hv => hv.1) (fun v hv => ?_) heq
    obtain ⟨d, hd, hd'⟩ := iter_ne (c := c s₁) (y := π' (i - j) (γ (I (g i v)))) (j := j)
        fun l hl hlj => by
      rw [heq v hv, ← hhg i v hv.1, (hh i).eq _ (hsub (hgU v hv))]
      exact D.avoid s₁ hs i _ (hgU v hv) l hl (hlj.trans hj)
    exact ⟨_, mul_ne_zero hd (hB.deriv_ne (hm v hv)), hd'.comp _ (hB.hasDerivAt (hm v hv))⟩
  · simp only [hUh x hx]
    exact D.close h1 hG D.marked hγ (hh _) _ (hI.maps hx)
  · simp only [hUh x hx, hUh y hy]
    exact (hQ γ (D.lifted hG hγ) _ (hI.maps hx) _ (hI.maps hy)).1

end StepData

/--
[Jas26b, 7.3]: *scale `A` holds* at the parameter `c`, with the cycle `W` and the vertices `a i`.
On `𝔻_A = {|u| < 1 - A / k}` the
based disks at all vertices are injective, their images at different vertices are disjoint and
contain none of the points
`z_1, …, z_n`, and the inverse lift `I = I_n` satisfies `|I(u) - u| ≤ A / k`. By `Conf.exists_inv`
and `Conf.inv_uniq` the inverse
lifts exist and are unique, so "there is an inverse lift with" is the same as "the inverse lift
has".
-/
def ScaleAt (k nm : ℕ) (c : ℂ) (W : Set ℂ) (a : ℤ → ℂ) (A : ℝ) : Prop :=
  ∀ π : ℤ → ℂ → ℂ,
    (∀ i, π (i + nm) = π i) →
      (∀ i, Based Wᶜ (a i) (π i)) →
        (∀ i, InjOn (π i) (ball 0 (1 - A / k))) ∧
          (∀ i j : ℤ,
              ¬(nm : ℤ) ∣ j - i →
                Disjoint (π i '' ball 0 (1 - A / k)) (π j '' ball 0 (1 - A / k))) ∧
            (∀ i,
                ∀ u ∈ ball (0 : ℂ) (1 - A / k),
                  ∀ l, 1 ≤ l → l ≤ k * nm → π i u ≠ (f c)^[l] 0) ∧
              Conf.Near k nm c π (A / k)

/--
the moved circles over a step: the lifts `h i` of the motion with their inverses `g i`, and the
radius `R`
-/
structure Moved (C C₁ C₂ ε b R : ℝ) (k nm : ℕ) (c : ℂ → ℂ) (w a : ℤ → ℂ → ℂ) (s₁ : ℂ)
    (π π' : ℤ → ℂ → ℂ) (M : Motion) (h g : ℤ → ℂ → ℂ) : Prop where
  lift : ∀ i, IsLift (π i) (π' i) (M.H s₁) (h i)
  circ : Circles C C₁ ε b nm h g
  g0 : ∀ i, g i 0 = 0
  b_pos : 0 < b
  b_le : b ≤ 1 / 2
  εb : 4 * ε ≤ b
  R_pos : 1 / 2 ≤ R
  R_lt : R < 1
  bR : b ≤ C₂ * (1 - R)
  Rb : 1 - R ≤ C₂ * b
  out : ∀ i u, ‖u‖ = 1 - b → R ≤ ‖h i u‖ ∧ 1 - R ≤ C₂ * (1 - ‖h i u‖)
  ins : ∀ i v, ‖v‖ < R → ‖g i v‖ < 1 - b

/-- the moved circles exist, with constants that depend only on `C`, `C₁`, `Cξ` -/
theorem exists_moved {C C₁ Cξ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 ≤ C₁) (hCξ : 1 ≤ Cξ)
    (hS : Slodkowski) (hQ : QI C) (h1 : Close C₁) (hMod : MotionModulus) :
    ∃ Q₀ C' C₂ : ℝ,
      2 ≤ Q₀ ∧
        32 ≤ C' ∧
          2 * Q₀ ≤ C' ∧
            1 ≤ C₂ ∧
              ∀ (k nm : ℕ) (c : ℂ → ℂ) (w a : ℤ → ℂ → ℂ) (s₁ : ℂ) (π π' : ℤ → ℂ → ℂ) (ε : ℝ)
                (M : Motion),
                StepData k nm c w a s₁ π π' ε M →
                  ∀ (A L : ℝ) (ζ : ℂ),
                    1 ≤ A →
                      ε = A / k →
                        Real.log (10 * k) ≤ L →
                          IsPrimitiveRoot ζ k →
                            (∀ i, ‖(deriv (f (c 0))^[nm] (a i 0))⁻¹ - ζ‖ ≤ Cξ / k ^ 2) →
                              Conf.Near k nm (c 0) π ε →
                                C' * (L * A) ≤ k →
                                  ∃ h g R,
                                    Moved C C₁ C₂ ε (Q₀ * L * A / k) R k nm c w a s₁ π π' M
                                      h g :=
  by
  obtain ⟨c₀, K₀, hc₀, hK₀, hnet⟩ := Conf.net hCξ
  obtain ⟨C₂, b₀, hC₂, hb₀, hb₀2, hcirc⟩ := circles hC hC₁
  set Q₀ := K₀ + 4 with hQ₀
  set C' := 32 + 1 / c₀ + Q₀ / b₀ with hC'
  have hQb : 0 < Q₀ / b₀ := by positivity
  have hQb2 : 2 * Q₀ ≤ Q₀ / b₀ := by rw [le_div_iff₀ hb₀]; nlinarith
  have hcp : 0 < 1 / c₀ := by positivity
  refine ⟨Q₀, C', C₂, by linarith, by linarith, by linarith, hC₂, ?_⟩
  intro k nm c w a s₁ π π' ε M D A L ζ hA hεA hL hζ hm hnear hk
  have hs := D.s_mem
  have hε0 := D.cf.ε_pos; have hε1 := D.cf.ε_le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by have := D.T.two_le; omega : 0 < k)
  have hL1 : 1 ≤ L := by
    refine le_trans ?_ hL
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast D.T.two_le
    linarith [Real.exp_one_lt_d9]
  have hεL : ε * L = L * A / k := by rw [hεA]; ring
  have hεLC : C' * (ε * L) ≤ 1 := by rw [hεL, ← mul_div_assoc, div_le_one hk0]; exact hk
  have hεL0 : 0 < ε * L := by positivity
  have hεε : ε ≤ ε * L := le_mul_of_one_le_right hε0.le hL1
  set b := Q₀ * L * A / k with hb
  have hbε : b = Q₀ * (ε * L) := by rw [hεL, hb]; ring
  have hb0 : 0 < b := by rw [hbε]; positivity
  have hbb : b ≤ b₀ := by
    have h2 : Q₀ / b₀ * (ε * L) ≤ 1 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_one hb₀] at h2
    rw [hbε]; exact h2
  have hcc : ε * L ≤ c₀ :=
    by
    have h2 : 1 / c₀ * (ε * L) ≤ 1 := by nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_one hc₀] at h2; exact h2
  have h2ε : 4 * ε ≤ b := by rw [hbε]; nlinarith
      -- the lifts
  have hex :
    ∀ i,
      ∃ h g,
        IsLift (π i) (π' i) (M.H s₁) h ∧
          ContinuousOn g (ball 0 1) ∧
            (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1) ∧
              g 0 = 0 ∧
                (∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) ∧ ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u :=
    fun i => by
    obtain ⟨h, hh⟩ := D.exists_lift D.marked i
    obtain ⟨g, hg, h2, h3⟩ :=
      hh.inverse (D.cf.based i) (D.based' i) (D.marked.compl hs) (D.marked.a i _ hs)
    exact ⟨h, g, hh, hg.cont, hg.maps, hg.zero, h2, h3⟩
  choose h g hh hgc hgm hg0 hgh hhg using hex
  have TT : Circles C C₁ ε b nm h g :=
    by
    refine
      ⟨D.T.nm_pos, fun i => (hh i).cont, fun i => (hh i).maps, hgc, hgm, hhg, hgh, fun i =>
        (hh i).zero, fun i i' hii => ?_, fun i => hQ _ (D.lifted D.marked (hh i)), fun i =>
        hMod _ (D.lifted D.marked (hh i)), fun i i' u z hu hz => ?_⟩
    · have h2 := hh i'
      rw [D.cf.π_congr hii, D.π'_congr hii] at h2
      exact (hh i).uniq (D.based' i) h2
    · obtain ⟨j, hj, hji, hjI⟩ :=
        hnet k nm (c 0) _ _ π ε A L ζ D.cf hA hεA hL hζ hm hnear hcc b
          (by rw [hbε]; nlinarith) (hbb.trans hb₀2) i i' u z hu hz
      obtain ⟨I, hI⟩ := D.cf.exists_inv i hj.le
      obtain ⟨I', a1, a2, a3, a4, a5, a6⟩ :=
        D.transfer hS hQ h1 hh hgc hgh hhg hg0 i hj.le hI
      exact ⟨i - j, I, I', hji, hjI I hI, hI.diff, hI.maps, a1, a2, a3, a5, a6⟩
  obtain ⟨R, hR1, hR2, hR3, hR4, hR5, hR6⟩ := hcirc ε b nm h g TT hε0 (by linarith) hbb
  exact ⟨h, g, R, hh, TT, hg0, hb0, hbb.trans hb₀2, h2ε, hR1, hR2, hR3, hR4, hR5, hR6⟩

/-- **[Jas26b, Lemma 7.2(a)]** for given based disks: one can take `e^{-r} = b` -/
theorem partA {C C₁ C₂ ε b R : ℝ} (h1 : Close C₁) (hC₂ : 1 ≤ C₂) {k nm : ℕ} {c : ℂ → ℂ}
    {w a : ℤ → ℂ → ℂ} {s₁ : ℂ} {π π' : ℤ → ℂ → ℂ} {M : Motion} {h g : ℤ → ℂ → ℂ}
    (D : StepData k nm c w a s₁ π π' ε M) (T : Moved C C₁ C₂ ε b R k nm c w a s₁ π π' M h g)
    {M' : Motion} (hM' : Marked w a M') {i : ℤ} {h' : ℂ → ℂ}
    (hh' : IsLift (π i) (π' i) (M'.H s₁) h') {u : ℂ} (hu : ‖u‖ = 1 - b) :
    |dD (h' u) 0 - Real.log (1 / b)| ≤ C₁ + Real.log (2 * C₂ ^ 2) :=
  by
  have hR2 := T.R_lt
  have hb0' := T.b_pos
  have huD : u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu]; linarith
  have hzD : ‖(0 : ℂ)‖ < 1 := by simp
  have c1 := D.close h1 hM' D.marked hh' (T.lift i) u huD
  have hu1 := mem_D.1 (hh'.maps u huD)
  have hu2 := mem_D.1 ((T.lift i).maps u huD)
  have c2 := dD_tri hu1 hu2 hzD
  have c3 := dD_tri hu2 hu1 hzD
  rw [dD_comm (h i u) (h' u)] at c3
  obtain ⟨c4, c5⟩ := dD_zero_bounds hu2
  obtain ⟨r1, r2⟩ := T.out i u hu
  have hpos : 0 < 1 - ‖h i u‖ := by linarith
  have c6 : Real.log (2 / (1 - ‖h i u‖)) ≤ Real.log (1 / b) + Real.log (2 * C₂ ^ 2) :=
    by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [one_div_mul_eq_div, div_le_div_iff₀ hpos T.b_pos]
    have : b ≤ C₂ * (C₂ * (1 - ‖h i u‖)) := T.bR.trans (by gcongr)
    nlinarith
  have c7 : Real.log (1 / b) - Real.log (2 * C₂ ^ 2) ≤ Real.log (1 / (1 - ‖h i u‖)) :=
    by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_div, div_le_div_iff₀ (by positivity) hpos]
    have h3 : 1 - ‖h i u‖ ≤ C₂ * b := by linarith [T.Rb]
    nlinarith [mul_pos T.b_pos (show 0 < C₂ by linarith)]
  rw [abs_le]; constructor <;> linarith

/-- **[Jas26b, Lemma 7.2(b)]** for given based disks -/
theorem partB {C C₁ C₂ ε b R : ℝ} (hC : 1 ≤ C) (hS : Slodkowski) (hQ : QI C) (h1 : Close C₁)
    (hC₂ : 1 ≤ C₂) {k nm : ℕ} {c : ℂ → ℂ} {w a : ℤ → ℂ → ℂ} {s₁ : ℂ} {π π' : ℤ → ℂ → ℂ}
    {M : Motion} {h g : ℤ → ℂ → ℂ} (D : StepData k nm c w a s₁ π π' ε M)
    (T : Moved C C₁ C₂ ε b R k nm c w a s₁ π π' M h g) (hnear : Conf.Near k nm (c 0) π ε)
    (hinj : ∀ i, InjOn (π i) (ball 0 (1 - ε)))
    (hdisj :
      ∀ i j : ℤ,
        ¬(nm : ℤ) ∣ j - i → Disjoint (π i '' ball 0 (1 - ε)) (π j '' ball 0 (1 - ε)))
    {x₁ : ℝ} (hA₁ : (4 + 8 * Real.exp (C₁ + C * 2)) * C₂ * b ≤ x₁) :
    (∀ i, InjOn (π' i) (ball 0 (1 - x₁))) ∧
      (∀ i j : ℤ,
          ¬(nm : ℤ) ∣ j - i →
            Disjoint (π' i '' ball 0 (1 - x₁)) (π' j '' ball 0 (1 - x₁))) ∧
        (∀ i,
            ∀ u ∈ ball (0 : ℂ) (1 - x₁),
              ∀ l, 1 ≤ l → l ≤ k * nm → π' i u ≠ (f (c s₁))^[l] 0) ∧
          Conf.Near k nm (c s₁) π' x₁ :=
  by
  have hs := D.s_mem
  have hR2 := T.R_lt
  have hb0' := T.b_pos
  have hεb := T.εb
  have hble := T.b_le
  have hε0 := D.cf.ε_pos
  have hK₁1 : C₂ ≤ (4 + 8 * Real.exp (C₁ + C * 2)) * C₂ := by
    nlinarith [Real.exp_pos (C₁ + C * 2)]
  have hρ : 1 - x₁ ≤ R := by nlinarith [T.Rb, T.b_pos]
  have hin :
    ∀ i,
      ∀ v ∈ ball (0 : ℂ) (1 - x₁),
        ‖v‖ < R ∧ v ∈ ball (0 : ℂ) 1 ∧ g i v ∈ ball (0 : ℂ) (1 - ε) :=
    fun i v hv => by
    have h2 : ‖v‖ < R := (mem_ball_zero_iff.1 hv).trans_le hρ
    refine ⟨h2, by rw [mem_ball_zero_iff]; linarith, ?_⟩
    rw [mem_ball_zero_iff]
    linarith [T.ins i v h2]
  have hπ' : ∀ i, ∀ v ∈ ball (0 : ℂ) (1 - x₁), π' i v = M.H s₁ (π i (g i v)) :=
    fun i v hv => by
    have h2 := (hin i v hv).2.1
    rw [← (T.lift i).eq _ (T.circ.gmaps i v h2), T.circ.hg i v h2]
  refine
    ⟨fun i x hx y hy hxy => ?_, fun i j hij => ?_, fun i u hu l hl hln => ?_, fun i => ?_⟩
  · rw [hπ' i x hx, hπ' i y hy] at hxy
    have h2 := hinj i (hin i x hx).2.2 (hin i y hy).2.2 ((M.H s₁).injective hxy)
    rw [← T.circ.hg i x (hin i x hx).2.1, h2, T.circ.hg i y (hin i y hy).2.1]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [hπ' i x hx, hπ' j y hy] at hxy
    have h2 := (M.H s₁).injective hxy
    exact
      Set.disjoint_left.1 (hdisj i j hij) ⟨_, (hin i x hx).2.2, rfl⟩
        ⟨_, (hin j y hy).2.2, h2⟩
  · rw [hπ' i u hu]; exact D.avoid s₁ hs i _ (hin i u hu).2.2 l hl hln
  · obtain ⟨I, hI, hIn⟩ := hnear i
    have hii : (nm : ℤ) ∣ i - (k * nm : ℕ) - i := ⟨-k, by push_cast; ring⟩
    have e1 : π (i - (k * nm : ℕ)) = π i := D.cf.π_congr hii
    have e2 : π' (i - (k * nm : ℕ)) = π' i := D.π'_congr hii
    obtain ⟨I', a1, a2, a3, a4, a5, -⟩ :=
      D.transfer hS hQ h1 T.lift T.circ.gcont T.circ.gh T.circ.hg T.g0 i (j := k * nm)
        le_rfl (I := I) (by rw [e1]; exact hI)
    rw [e2] at a4
    have hsub :
      ball (0 : ℂ) (1 - x₁) ⊆ {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} :=
      fun v hv => (hin i v hv).2
    refine
      ⟨I', ⟨a1.mono hsub, a2.mono_left hsub, a3, fun v hv => a4 v (hsub hv)⟩, fun v hv =>
        ?_⟩
    refine le_trans ?_ hA₁
    have a5' : ∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h i (I x)) ≤ C₁ := fun x hx =>
      by
      have h2 := a5 x hx
      rwa [T.circ.per i _ hii (hI.maps hx)]
    refine
      T.circ.near_id (by linarith) D.cf.ε_pos (by linarith) T.b_le
        (fun u hu => (T.out i u hu).1) T.Rb (T.ins i) (I := I) (fun x hx => ?_) a1 a2 a5'
        (hin i v hv).1 (mem_D.1 (hin i v hv).2.1)
    have hxε : x ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff, hx]; linarith
    refine
      ⟨hI.maps hxε, dD_of_near (mem_D.1 (hI.maps hxε)) (by rw [hx]; linarith) le_rfl ?_⟩
    rw [hx]
    refine (hIn x hxε).trans ?_
    linarith

/-! ## 10. Labels over a step -/

lemma isEvenlyCovered_of_sheets {n : ℕ} {S : ℂ → Set ℂ} {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) 1)
    {v : Fin n → ℂ → ℂ} (hv : ∀ i, AnalyticAt ℂ (v i) s₀)
    (hS : ∀ᶠ s in 𝓝 s₀, Function.Injective (fun i => v i s) ∧ S s = range fun i => v i s) :
    IsEvenlyCovered (fun e : {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ S p.1} => e.val.1) s₀
      (Fin n) :=
  by
  classical
  have h1 :
    ∀ᶠ s in 𝓝 s₀,
      (Function.Injective (fun i => v i s) ∧ S s = range fun i => v i s) ∧
        (∀ i, ContinuousAt (v i) s) ∧ s ∈ ball (0 : ℂ) 1 :=
    hS.and
      ((eventually_all.2 fun i =>
            (hv i).eventually_analyticAt.mono fun _ h => h.continuousAt).and
        (isOpen_ball.mem_nhds hs₀))
  obtain ⟨U, hU, hUo, hs₀U⟩ := _root_.mem_nhds_iff.1 h1
  set E := {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ S p.1} with hE
  set P : E → ℂ := fun e => e.val.1 with hP
  have hPc : Continuous P := continuous_fst.comp continuous_subtypeVal
  have hex : ∀ e : P ⁻¹' U, ∃ i, v i e.val.val.1 = e.val.val.2 := fun e =>
    by
    have h2 := e.val.property.2
    rw [(hU e.property).1.2] at h2; exact h2
  choose ix hix using hex
  have hixc : Continuous ix :=
    by
    rw [continuous_iff_continuousAt]
    intro e
    refine tendsto_pure.2 ?_ |>.mono_right (pure_le_nhds _)
    have h2 : ∀ j, ∀ᶠ e' : P ⁻¹' U in 𝓝 e, j ≠ ix e → e'.val.val.2 ≠ v j e'.val.val.1 := fun j =>
      by
      by_cases hj : j = ix e
      · exact .of_forall fun _ h => absurd hj h
      · have c1 : ContinuousAt (fun e' : P ⁻¹' U => e'.val.val.2) e :=
          (continuous_snd.comp
              (continuous_subtypeVal.comp continuous_subtypeVal)).continuousAt
        have c2 : ContinuousAt (fun e' : P ⁻¹' U => v j e'.val.val.1) e :=
          ((hU e.property).2.1 j).comp (f := fun e' : P ⁻¹' U => e'.val.val.1)
            (continuous_fst.comp
                (continuous_subtypeVal.comp continuous_subtypeVal)).continuousAt
        have h3 : e.val.val.2 - v j e.val.val.1 ≠ 0 := by
          rw [← hix e, sub_ne_zero]
          exact fun h => hj ((hU e.property).1.1 h).symm
        exact ((c1.sub c2).eventually_ne h3).mono fun e' he' _ => sub_ne_zero.1 he'
    filter_upwards [eventually_all.2 h2] with e' he'
    by_contra hcon
    exact he' _ hcon (hix e').symm
  refine
    ⟨inferInstance, U, hs₀U, hUo, hUo.preimage hPc,
      ⟨⟨fun e => (⟨P e.val, e.property⟩, ix e), fun q =>
          ⟨⟨(q.1.val, v q.2 q.1.val), (hU q.1.property).2.2,
              by change _ ∈ S q.1.val; rw [(hU q.1.property).1.2]; exact
            ⟨q.2, rfl⟩⟩,
            q.1.property⟩,
          ?_, ?_⟩,
        ?_, ?_⟩,
      fun _ => rfl⟩
  · intro e
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext rfl (hix e)
  · rintro ⟨s, i⟩
    refine Prod.ext rfl ?_
    exact (hU s.property).1.1 (hix ⟨⟨(s.val, v i s.val), _⟩, s.property⟩)
  · exact (Continuous.subtype_mk (hPc.comp continuous_subtypeVal) _).prodMk hixc
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine (continuous_subtypeVal.comp continuous_fst).prodMk ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨s, i⟩
    have h2 : ContinuousAt (fun q : U × Fin n => v i q.1.val) (s, i) :=
      ((hU s.property).2.1 i).comp (f := fun q : U × Fin n => q.1.val)
        (continuous_subtypeVal.comp continuous_fst).continuousAt
    refine h2.congr ?_
    have h4 : ∀ᶠ x in 𝓝 i, x = i := by rw [nhds_discrete]; exact rfl
    have h3 : ∀ᶠ q : U × Fin n in 𝓝 (s, i), q.2 = i :=
      (continuous_snd.tendsto (s, i)).eventually h4
    filter_upwards [h3] with q hq; rw [hq]

/-- A set of `n` points that moves holomorphically over the disk contains a point that does.
-/
lemma exists_section {n : ℕ} (hn : 0 < n) {S : ℂ → Set ℂ}
    (hloc :
      ∀ s₀ ∈ ball (0 : ℂ) 1,
        ∃ v : Fin n → ℂ → ℂ,
          (∀ i, AnalyticAt ℂ (v i) s₀) ∧
            ∀ᶠ s in 𝓝 s₀,
              Function.Injective (fun i => v i s) ∧ S s = range fun i => v i s) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 1) ∧ ∀ s ∈ ball (0 : ℂ) 1, y s ∈ S s := by
  classical
  set E := {p : ℂ × ℂ | p.1 ∈ ball (0 : ℂ) 1 ∧ p.2 ∈ S p.1} with hE
  have hcov : IsCoveringMapOn (fun e : E => e.val.1) (ball (0 : ℂ) 1) := fun s₀ hs₀ =>
    by
    obtain ⟨v, hv, hS⟩ := hloc s₀ hs₀
    exact (isEvenlyCovered_of_sheets hs₀ hv hS).to_isEvenlyCovered_preimage
  obtain ⟨v₀, -, hS₀⟩ := hloc 0 zero_D
  have he : v₀ ⟨0, hn⟩ 0 ∈ S 0 := by rw [hS₀.self_of_nhds.2]; exact ⟨_, rfl⟩
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, zero_D⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, h2⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts
      (⟨fun s : ball (0 : ℂ) 1 => s.val, continuous_subtypeVal⟩ : C(ball (0 : ℂ) 1, ℂ))
      (a₀ := ⟨0, zero_D⟩) (e₀ := ⟨(0, v₀ ⟨0, hn⟩ 0), zero_D, he⟩) rfl fun s => s.property
  let y : ℂ → ℂ := fun s => if h : s ∈ ball (0 : ℂ) 1 then (F ⟨s, h⟩).val.2 else 0
  have hy : ∀ s (h : s ∈ ball (0 : ℂ) 1), y s = (F ⟨s, h⟩).val.2 := fun s h => dite_eq_left h
  have hyS : ∀ s ∈ ball (0 : ℂ) 1, y s ∈ S s := fun s h =>
    by
    have h3 := (F ⟨s, h⟩).property.2
    have h4 : (F ⟨s, h⟩).val.1 = s := congrFun h2 ⟨s, h⟩
    rw [hy s h]; rwa [h4] at h3
  have hyc : ContinuousOn y (ball 0 1) :=
    by
    rw [continuousOn_iff_continuous_domRestrict]
    refine
      (continuous_snd.comp (continuous_subtypeVal.comp F.continuous)).congr fun s => ?_
    rw [domRestrict_apply, hy _ s.property]; rfl
  refine ⟨y, fun s₀ hs₀ => ?_, hyS⟩
  obtain ⟨v, hv, hS⟩ := hloc s₀ hs₀
  have h3 := hyS s₀ hs₀
  rw [hS.self_of_nhds.2] at h3
  obtain ⟨i, hi⟩ := h3
  have hyc₀ := hyc.continuousAt (isOpen_ball.mem_nhds hs₀)
  have h4 : ∀ j, ∀ᶠ s in 𝓝 s₀, j ≠ i → y s ≠ v j s := fun j =>
    by
    by_cases hj : j = i
    · exact .of_forall fun _ h => absurd hj h
    · have h5 : y s₀ - v j s₀ ≠ 0 := by
        rw [← hi, sub_ne_zero]
        exact fun h => hj (hS.self_of_nhds.1 h).symm
      exact
        ((hyc₀.sub (hv j).continuousAt).eventually_ne h5).mono fun _ h _ => sub_ne_zero.1 h
  have h6 : v i =ᶠ[𝓝 s₀] y :=
    by
    filter_upwards [eventually_all.2 h4, hS, isOpen_ball.mem_nhds hs₀] with s a b d
    have h7 := hyS s d
    rw [b.2] at h7
    obtain ⟨j, hj⟩ := h7
    by_cases hji : j = i
    · rw [← hji]; exact hj
    · exact absurd hj.symm (a j hji)
  exact ((hv i).congr h6).differentiableAt.differentiableWithinAt

/-- labels `w i`, `i ∈ ℤ`, for a cycle that contains `y` -/
noncomputable def lab (n : ℕ) (c y : ℂ → ℂ) (i : ℤ) (s : ℂ) : ℂ := (f (c s))^[(i % n).toNat] (y s)

lemma toNat_succ {n : ℕ} (hn : 0 < n) (i : ℤ) : ((i + 1) % n).toNat = ((i % n).toNat + 1) % n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg i hn'.ne'
  have h2 := Int.emod_nonneg (i + 1) hn'.ne'
  zify
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.emod_add_emod]

lemma toNat_lt {n : ℕ} (hn : 0 < n) (i : ℤ) : (i % n).toNat < n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 := Int.emod_nonneg i hn'.ne'
  have h2 := Int.emod_lt_of_pos i hn'
  omega

/-- a point of the cycle generates it -/
lemma cyc_facts {c w m : ℂ} {n : ℕ} (h : IsCycle c n w m) {y : ℂ}
    (hy : y ∈ (cyc c n w : Set ℂ)) :
    Function.minimalPeriod (f c) y = n ∧
      (cyc c n w : Set ℂ) = range fun i : ℤ => (f c)^[(i % n).toNat] y :=
  by
  obtain ⟨i, rfl⟩ := IsCycle.exists_of_mem hy
  have hper : Function.minimalPeriod (f c) ((f c)^[i] w) = n :=
    by
    rw [Function.minimalPeriod_apply_iterate, h.per]
    exact Function.mk_mem_periodicPts h.pos h.fix
  have hn := h.pos
  refine ⟨hper, Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨j, rfl⟩ := IsCycle.exists_of_mem hz
    refine ⟨(j + i * (n - 1) : ℕ), ?_⟩
    have h1 :=
      Function.iterate_mod_minimalPeriod_eq (f := f c) (x := (f c)^[i] w) (n :=
        j + i * (n - 1))
    rw [hper] at h1
    have h2 : (((j + i * (n - 1) : ℕ) : ℤ) % n).toNat = (j + i * (n - 1)) % n := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    simp only [h2]
    rw [h1, ← Function.iterate_add_apply]
    have h3 : j + i * (n - 1) + i = j + n * i :=
      by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have h4 : Function.IsPeriodicPt (f c) n w := h.fix
    rw [h3, Function.iterate_add_apply, (h4.mul_const i).eq]
  · rintro _ ⟨j, rfl⟩
    simp only [← Function.iterate_add_apply]
    exact h.mem _

/--
[Jas26b, Section 7.1] The constants of the paper: `c₉ = min(c_V / 2, ε_F / 4)`; `cV`, `CZ` are
those of Lemma 5.3, `a₁`, `k₁` those of
Lemma 6.5 and `C₅` that of Lemma 6.4. All are absolute. -/
structure Consts where
  /-- The smaller margin selected from the vertex and motion bounds. -/
  c₉ : ℝ
  /-- The lower constant in the vertex estimate of Lemma 5.3. -/
  cV : ℝ
  /-- The upper constant in the cycle estimate of Lemma 5.3. -/
  CZ : ℝ
  /-- The threshold for the estimates of Lemma 6.5. -/
  a₁ : ℝ
  /-- The denominator threshold in Lemma 6.5. -/
  k₁ : ℝ
  /-- The bound supplied by Lemma 6.4. -/
  C₅ : ℝ
  c₉_pos : 0 < c₉
  c₉_le : c₉ ≤ 1 / 4
  cV_pos : 0 < cV
  cV_le : cV ≤ 1 / 2
  one_le_CZ : 1 ≤ CZ
  one_le_a₁ : 1 ≤ a₁

/-- A satellite component `H` in a chain, with what Section 7 of [Jas26b] uses about it. -/
structure Sat (K : Consts) where
  /-- The ratio of the component period to the parent period. -/
  k : ℕ
  /-- the period `n₋` of the parent; the period of `H` is `n = k n₋` -/
  nm : ℕ
  /--
  the parameter with multiplier `μ`; Theorem 2.1 of the paper extends it over the unit circle
  -/
  ψ : ℂ → ℂ
  /-- The parent multiplier at the root of the satellite component. -/
  ξ : ℂ
  /-- the vertices, labelled along their cycle -/
  V : ℤ → ℂ → ℂ
  /-- the cycle `W(μ)` of period `n` and multiplier `μ` -/
  W : ℂ → Set ℂ
  /-- The marked point of the moving satellite orbit. -/
  Z : ℂ → ℂ
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  prim : IsPrimitiveRoot ξ k
  /-- NEW: [Jas26b, Theorem 2.1], extension of the chart -/
  ψ_diff : DifferentiableOn ℂ ψ (ball 0 (1 + K.c₉))
  /--
  `W(μ)` is a cycle of period `n` with multiplier `μ` that moves holomorphically with `μ ≠ 1`. For
  `|μ| < 1` ACCEPTED
    (Douady-Hubbard); NEW: [Jas26b, Lemma 4.1(c)] (continuation, proved in `MLC/FiniteOrbit.lean`)
    and [Jas26b, Proposition A.9]
    (`W` returns to itself around `μ = 1`, so that it is a function of `μ`) -/
  W_loc :
    ∀ μ₀ : ℂ,
      ‖μ₀‖ < 1 + K.c₉ →
        μ₀ ≠ 1 →
          ∃ w : ℂ → ℂ,
            AnalyticAt ℂ w μ₀ ∧
              ∀ᶠ μ in 𝓝 μ₀, IsCycle (ψ μ) (k * nm) (w μ) μ ∧ W μ = cyc (ψ μ) (k * nm) (w μ)
  /--
  NEW: [Jas26b, Lemma 5.3(a)], the vertices continue holomorphically (`V_diff`, `V_dyn`, `V_per`,
  `V_inj`)
  -/
  V_diff : ∀ i, DifferentiableOn ℂ (V i) (ball 0 (1 + K.c₉))
  V_dyn : ∀ i, ∀ μ ∈ ball (0 : ℂ) (1 + K.c₉), f (ψ μ) (V i μ) = V (i + 1) μ
  V_per : ∀ i, V (i + nm) = V i
  V_inj : ∀ i j, ∀ μ ∈ ball (0 : ℂ) (1 + K.c₉), V i μ = V j μ → (nm : ℤ) ∣ j - i
  /--
  NEW: [Jas26b, Lemma 5.3(a)], `μ₋ = ξ e^{Z / k²}`, with (5.3) (`Z_diff`, `Z_le`, `Z_re`) -/
  mult :
    ∀ i, ∀ μ ∈ ball (0 : ℂ) (1 + K.c₉), deriv (f (ψ μ))^[nm] (V i μ) = ξ * exp (Z μ / k ^ 2)
  Z_diff : DifferentiableOn ℂ Z (ball 0 (1 + K.c₉))
  Z_le : ∀ μ ∈ ball (0 : ℂ) (1 + K.c₉), ‖Z μ‖ ≤ K.CZ
  Z_re : ∀ μ : ℂ, ‖μ‖ ≤ 1 → K.cV * (1 - μ.re) ≤ (Z μ).re
  /-- NEW: [Jas26b, Lemma 4.1(b)] with `j = 2` -/
  dist :
    ∀ μ : ℂ,
      ‖μ‖ < 1 + K.c₉ →
        μ ≠ 0 →
          μ ≠ 1 → ∀ i j : ℕ, i < j → j ≤ 2 * (k * nm) → (f (ψ μ))^[i] 0 ≠ (f (ψ μ))^[j] 0
  /--
  NEW: [Jas26b, Lemma 6.4], at the center; proved in `MLC/Center.lean` from the data collected there
  -/
  lemma64 :
    ∀ π : ℤ → ℂ → ℂ,
      (∀ i, π (i + nm) = π i) →
        (∀ i, Based (W 0)ᶜ (V i 0) (π i)) →
          ∀ i I,
            InvLift (ψ 0) (π i) (π i) (k * nm) (1 - 1 / k) I →
              ∀ u ∈ ball (0 : ℂ) (1 - 1 / k), ‖I u - u‖ ≤ K.C₅ / k
  /--
  NEW: [Jas26b, Lemma 6.5], at the center: if `k ≥ k₁` and `a ≥ a₁`, every deck transformation
  other than the identity moves
    every point of `𝔻_a` by at least `1/10` -/
  lemma65 :
    K.k₁ ≤ k →
      ∀ π : ℤ → ℂ → ℂ,
        (∀ i, π (i + nm) = π i) →
          (∀ i, Based (W 0)ᶜ (V i 0) (π i)) →
            ∀ a : ℝ,
              K.a₁ ≤ a →
                ∀ i,
                  ∀ u ∈ ball (0 : ℂ) (1 - a / k),
                    ∀ u' ∈ ball (0 : ℂ) 1, π i u = π i u' → u ≠ u' → 1 / 10 ≤ dD u u'
  /-- NEW: [Jas26b, Lemma 6.5], at the center: `π` is injective on `𝔻_a` -/
  lemma65_inj :
    K.k₁ ≤ k →
      ∀ π : ℤ → ℂ → ℂ,
        (∀ i, π (i + nm) = π i) →
          (∀ i, Based (W 0)ᶜ (V i 0) (π i)) →
            ∀ a : ℝ, K.a₁ ≤ a → ∀ i, InjOn (π i) (ball 0 (1 - a / k))
  /--
  NEW: [Jas26b, Lemma 6.5], at the center: the images of `𝔻_a` at different vertices are disjoint
  -/
  lemma65' :
    K.k₁ ≤ k →
      ∀ π : ℤ → ℂ → ℂ,
        (∀ i, π (i + nm) = π i) →
          (∀ i, Based (W 0)ᶜ (V i 0) (π i)) →
            ∀ a : ℝ,
              K.a₁ ≤ a →
                ∀ i j : ℤ,
                  ¬(nm : ℤ) ∣ j - i →
                    Disjoint (π i '' ball 0 (1 - a / k)) (π j '' ball 0 (1 - a / k))

namespace Sat
variable {K : Consts} (H : Sat K)

/-- the parameters where `W` is defined, `Ω₀ ∪ {0}` -/
def Dom (K : Consts) : Set ℂ := {μ | ‖μ‖ < 1 + K.c₉ ∧ μ ≠ 1}

lemma n_pos : 0 < H.k * H.nm := Nat.mul_pos (by have := H.two_le; omega) H.nm_pos

lemma mem_ball_of {μ : ℂ} (h : μ ∈ Dom K) : μ ∈ ball (0 : ℂ) (1 + K.c₉) := by simpa using h.1

/--
**Labels over a step**: `W` and `𝒱` satisfy `Track` over every holomorphic map of the disk into
`Ω₀ ∪ {0}`.
-/
theorem track {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dom K) :
    ∃ w : ℤ → ℂ → ℂ,
      Track H.k H.nm (fun s => H.ψ (φ s)) w (fun i s => H.V i (φ s)) ∧
        ∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W (φ s) :=
  by
  have hn := H.n_pos
  have hφb : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ ball (0 : ℂ) (1 + K.c₉) := fun s hs =>
    mem_ball_of (hφm s hs)
  have hc : DifferentiableOn ℂ (fun s => H.ψ (φ s)) (ball 0 1) := H.ψ_diff.comp hφ hφb
  have hW :
    ∀ s ∈ ball (0 : ℂ) 1,
      ∃ w m,
        IsCycle (H.ψ (φ s)) (H.k * H.nm) w m ∧ H.W (φ s) = cyc (H.ψ (φ s)) (H.k * H.nm) w :=
    fun s hs => by
    obtain ⟨w, -, h2⟩ := H.W_loc _ (hφm s hs).1 (hφm s hs).2
    exact ⟨_, _, h2.self_of_nhds⟩
  obtain ⟨y, hy, hyW⟩ :=
    exists_section (S := fun s => H.W (φ s)) hn
      (fun s₀ hs₀ =>
        by
        obtain ⟨w, h1, h2⟩ := H.W_loc _ (hφm s₀ hs₀).1 (hφm s₀ hs₀).2
        have hφa : AnalyticAt ℂ φ s₀ := hφ.analyticAt (isOpen_ball.mem_nhds hs₀)
        have hca : AnalyticAt ℂ (fun s => H.ψ (φ s)) s₀ :=
          hc.analyticAt (isOpen_ball.mem_nhds hs₀)
        have hwa : AnalyticAt ℂ (fun s => w (φ s)) s₀ := h1.comp hφa
        refine ⟨fun i s => (f (H.ψ (φ s)))^[i] (w (φ s)), fun i => ?_, ?_⟩
        · have h3 : ContDiffAt ℂ ⊤ (fun s => (f (H.ψ (φ s)))^[i] (w (φ s))) s₀ :=
            ContDiffAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[i] u.2) (f := fun s =>
              (H.ψ (φ s), w (φ s))) s₀ (contDiff_iter i).contDiffAt
              (hca.contDiffAt.prodMk hwa.contDiffAt)
          exact h3.analyticAt
        · filter_upwards [hφa.continuousAt.eventually h2] with s hs
          constructor
          · intro i j hij
            have h3 :=
              Function.iterate_injOn_Iio_minimalPeriod (f := f (H.ψ (φ s))) (x := w (φ s))
            rw [hs.1.per] at h3
            exact Fin.ext (h3 i.isLt j.isLt hij)
          · rw [hs.2]; ext z
            simp only [cyc, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio,
              mem_range]
            exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩)
  have hcy :
    ∀ s ∈ ball (0 : ℂ) 1,
      Function.minimalPeriod (f (H.ψ (φ s))) (y s) = H.k * H.nm ∧
        H.W (φ s) = range fun i => lab (H.k * H.nm) (fun s => H.ψ (φ s)) y i s :=
    fun s hs => by
    obtain ⟨w, m, h1, h2⟩ := hW s hs
    have h3 := cyc_facts h1 (y := y s) (h2 ▸ hyW s hs)
    exact ⟨h3.1, h2.trans h3.2⟩
  have hdyn :
    ∀ i,
      ∀ s ∈ ball (0 : ℂ) 1,
        f (H.ψ (φ s)) (lab (H.k * H.nm) (fun s => H.ψ (φ s)) y i s) =
          lab (H.k * H.nm) (fun s => H.ψ (φ s)) y (i + 1) s :=
    fun i s hs =>
    by
    have h1 :=
      Function.iterate_mod_minimalPeriod_eq (f := f (H.ψ (φ s))) (x := y s) (n :=
        (i % (H.k * H.nm : ℕ)).toNat + 1)
    rw [(hcy s hs).1] at h1
    rw [lab, lab, toNat_succ hn, h1, Function.iterate_succ_apply']
  have hinj :
    ∀ i j,
      ∀ s ∈ ball (0 : ℂ) 1,
        lab (H.k * H.nm) (fun s => H.ψ (φ s)) y i s =
            lab (H.k * H.nm) (fun s => H.ψ (φ s)) y j s →
          ((H.k * H.nm : ℕ) : ℤ) ∣ j - i :=
    fun i j s hs hij =>
    by
    have h3 := Function.iterate_injOn_Iio_minimalPeriod (f := f (H.ψ (φ s))) (x := y s)
    rw [(hcy s hs).1] at h3
    have h4 := h3 (toNat_lt hn i) (toNat_lt hn j) hij
    have hn' : ((H.k * H.nm : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    have h5 : i % (H.k * H.nm : ℕ) = j % (H.k * H.nm : ℕ) := by
      rw [← Int.toNat_of_nonneg (Int.emod_nonneg i hn'), h4,
        Int.toNat_of_nonneg (Int.emod_nonneg j hn')]
    exact Int.ModEq.dvd h5
  have hper :
    ∀ i,
      lab (H.k * H.nm) (fun s => H.ψ (φ s)) y (i + (H.k * H.nm : ℕ)) =
        lab (H.k * H.nm) (fun s => H.ψ (φ s)) y i :=
    fun i => by funext s; rw [lab, lab, Int.add_emod_right]
  have hVd : ∀ i, DifferentiableOn ℂ (fun s => H.V i (φ s)) (ball 0 1) := fun i =>
    (H.V_diff i).comp hφ hφb
  refine
    ⟨lab (H.k * H.nm) (fun s => H.ψ (φ s)) y,
      ⟨H.two_le, H.nm_pos, hc, fun i => ?_, hVd, hdyn, fun i s hs => H.V_dyn i _ (hφb s hs),
        hper, fun i => by funext s; simp only [H.V_per], hinj, fun i j s hs h =>
        H.V_inj i j _ (hφb s hs) h, fun i j s hs h => ?_⟩,
      fun s hs => (hcy s hs).2.symm⟩
  · intro s hs
    have h3 :
      ContDiffAt ℂ ⊤ (fun s => (f (H.ψ (φ s)))^[(i % (H.k * H.nm : ℕ)).toNat] (y s)) s :=
      ContDiffAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[(i % (H.k * H.nm : ℕ)).toNat] u.2)
        (f := fun s => (H.ψ (φ s), y s)) s (contDiff_iter _).contDiffAt
        ((hc.analyticAt (isOpen_ball.mem_nhds hs)).contDiffAt.prodMk
          (hy.analyticAt (isOpen_ball.mem_nhds hs)).contDiffAt)
    exact h3.analyticAt.differentiableAt.differentiableWithinAt
  · -- the periods differ
    have e1 :
      ∀ m : ℕ,
        (f (H.ψ (φ s)))^[m] (lab (H.k * H.nm) (fun s => H.ψ (φ s)) y i s) =
          lab (H.k * H.nm) (fun s => H.ψ (φ s)) y (i + m) s :=
      fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hdyn _ s hs]
        push_cast
        rw [add_assoc]
    have e2 : ∀ m : ℕ, (f (H.ψ (φ s)))^[m] (H.V j (φ s)) = H.V (j + m) (φ s) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, H.V_dyn _ _ (hφb s hs)]
        push_cast
        rw [add_assoc]
    have e3 := e1 H.nm
    rw [h, e2 H.nm, H.V_per, ← h] at e3
    have e4 := hinj _ _ s hs e3
    rw [add_sub_cancel_left, Int.natCast_dvd_natCast] at e4
    have e5 := Nat.le_of_dvd H.nm_pos e4
    have := H.two_le; have := H.nm_pos; nlinarith

end Sat

/-! ## 11. The moved disks avoid the critical values -/

/--
A point of the plane without `W` that is very close to a point `w` of `W`, compared with the
distance from `w` to the rest of `W`, is
moved by less than `1/10` by some deck transformation: the circle about `w` through the point is
short.
-/
lemma short_loop {W : Set ℂ} {α w : ℂ} {π : ℂ → ℂ} (B : Based Wᶜ α π) (hw : w ∈ W) {σ : ℝ}
    (hσ : 0 < σ) (hsub : ball w σ \ { w } ⊆ Wᶜ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (h1 : ‖π u - w‖ < Real.exp (-200) * σ) :
    ∃ u' ∈ ball (0 : ℂ) 1, π u = π u' ∧ u ≠ u' ∧ dD u u' < 1 / 10 :=
  by
  set P : Set ℂ := {z | z.re < Real.log σ} with hP
  have hPo : IsOpen P := isOpen_lt continuous_re continuous_const
  have hPc : Convex ℝ P := convex_halfSpace_re_lt _
  have hexp : ∀ z ∈ P, w + exp z ∈ ball w σ \ { w } := fun z hz =>
    by
    refine ⟨?_, fun h => exp_ne_zero z (by simp at h)⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp]
    exact (Real.lt_log_iff_exp_lt hσ).1 hz
  have hne : π u - w ≠ 0 := fun h => B.maps u hu (by rw [sub_eq_zero.1 h]; exact hw)
  set z₀ := log (π u - w) with hz₀
  have hez : exp z₀ = π u - w := exp_log hne
  have hz₀re : z₀.re < Real.log σ - 200 :=
    by
    rw [hz₀, log_re]
    have := Real.log_lt_log (norm_pos_iff.2 hne) h1
    rw [Real.log_mul (Real.exp_pos _).ne' hσ.ne', Real.log_exp] at this; linarith
  have hz₀P : z₀ ∈ P := by change z₀.re < Real.log σ; linarith
  obtain ⟨Φ, F1, F2, F3, F4⟩ :=
    B.lift hPo hPc (g := fun z => w + exp z) (by fun_prop) (fun z hz => hsub (hexp z hz))
      hz₀P hu (by rw [hez]; ring)
  have hΦd : DifferentiableOn ℂ Φ P :=
    hol_of_comp hPo F1 (g := fun z => w + exp z) (by fun_prop)
      (fun x hx => ⟨_, B.deriv_ne (F2 x hx), B.hasDerivAt (F2 x hx)⟩) F3
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hPper : ∀ z ∈ P, z + 2 * Real.pi * I ∈ P := fun z hz =>
    by
    change (z + 2 * Real.pi * I).re < Real.log σ
    have : (z + 2 * Real.pi * I).re = z.re := by simp
    rw [this]; exact hz
  refine ⟨Φ (z₀ + 2 * Real.pi * I), F2 _ (hPper _ hz₀P), ?_, ?_, ?_⟩
  · rw [F3 _ (hPper _ hz₀P), exp_add, exp_two_pi_mul_I, mul_one, hez]; ring
  · -- otherwise the covering would extend over `w`
    intro hcon
    have hper : ∀ z ∈ P, Φ (z + 2 * Real.pi * I) = Φ z :=
      B.lift_uniq hPc.isPreconnected (F1.comp (by fun_prop) hPper) F1
        (fun z hz => F2 _ (hPper z hz))
        (fun z hz => by rw [F3 _ (hPper _ hz), F3 _ hz, exp_add, exp_two_pi_mul_I, mul_one])
        hz₀P (by rw [F4]; exact hcon.symm)
    have hperN :
      ∀ (n : ℕ),
        ∀ z ∈ P, Φ (z + n * (2 * Real.pi * I)) = Φ z ∧ z + n * (2 * Real.pi * I) ∈ P :=
      fun n => by
      induction n with
      | zero => intro z hz; simpa using hz
      | succ n ih =>
        intro z hz
        obtain ⟨a1, a2⟩ := ih z hz
        have e1 :
          z + (n + 1 : ℕ) * (2 * Real.pi * I) =
            z + n * (2 * Real.pi * I) + 2 * Real.pi * I :=
          by push_cast; ring
        rw [e1, hper _ a2, a1]; exact ⟨rfl, hPper _ a2⟩
    have hexpeq : ∀ z ∈ P, ∀ z' ∈ P, exp z = exp z' → Φ z = Φ z' := fun z hz z' hz' h =>
      by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [hn]; push_cast; exact (hperN m z' hz').1
      · have : z' = z + m * (2 * Real.pi * I) := by rw [hn]; push_cast; ring
        rw [this]; exact ((hperN m z hz).1).symm
    have hlogP : ∀ y ∈ ball w σ \ { w }, log (y - w) ∈ P := fun y hy =>
      by
      change (log (y - w)).re < Real.log σ
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hy.2)) (mem_ball_iff_norm.1 hy.1)
    set Ψ : ℂ → ℂ := fun y => Φ (log (y - w)) with hΨ
    have hΨd : DifferentiableOn ℂ Ψ (ball w σ \ { w }) := fun y hy =>
      by
      have hy0 : y - w ≠ 0 := sub_ne_zero.2 hy.2
      set Lg : ℂ → ℂ := fun x => log ((x - w) / (y - w)) + log (y - w) with hLg
      have hLy : Lg y = log (y - w) := by simp [hLg, div_self hy0]
      have hLd : DifferentiableAt ℂ Lg y :=
        by
        refine DifferentiableAt.add_const _ (DifferentiableAt.clog (by fun_prop) ?_)
        rw [div_self hy0]; exact one_mem_slitPlane
      have hΦy : DifferentiableAt ℂ Φ (Lg y) := by
        rw [hLy]
        exact hΦd.differentiableAt (hPo.mem_nhds (hlogP y hy))
      refine
        DifferentiableAt.differentiableWithinAt ((hΦy.comp y hLd).congr_of_eventuallyEq ?_)
      have hopen : IsOpen (ball w σ \ {w}) := isOpen_ball.sdiff isClosed_singleton
      have hpre : Lg ⁻¹' P ∈ 𝓝 y := hLd.continuousAt.preimage_mem_nhds (by
        rw [hLy]
        exact hPo.mem_nhds (hlogP y hy))
      filter_upwards [hopen.mem_nhds hy, hpre]
        with
        x hx hx'
      refine hexpeq _ (hlogP x hx) _ hx' ?_
      rw [exp_log (sub_ne_zero.2 hx.2), hLg, exp_add, exp_log hy0,
        exp_log (div_ne_zero (sub_ne_zero.2 hx.2) hy0), div_mul_cancel₀ _ hy0]
    have hΨD : ∀ y ∈ ball w σ \ { w }, Ψ y ∈ ball (0 : ℂ) 1 := fun y hy => F2 _ (hlogP y hy)
    have hΨπ : ∀ y ∈ ball w σ \ { w }, π (Ψ y) = y := fun y hy => by
      rw [hΨ, F3 _ (hlogP y hy), exp_log (sub_ne_zero.2 hy.2)]; ring
    have hrem :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds w hσ) hΨd
        ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (mem_D.1 (hΨD y hy)).le⟩
    set Ψ' := Function.update Ψ w (limUnder (𝓝[≠] w) Ψ) with hΨ'
    have hwb : w ∈ ball w σ := mem_ball_self hσ
    have hΨ'ne : ∀ y, y ≠ w → Ψ' y = Ψ y := fun y hy => Function.update_of_ne hy _ _
    have hcw : ContinuousAt Ψ' w :=
      hrem.continuousOn.continuousAt (isOpen_ball.mem_nhds hwb)
    have hpun : ∀ᶠ y in 𝓝[≠] w, y ∈ ball w σ \ { w } := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hwb)] with y a b using ⟨b, a⟩
    have hw1 : ‖Ψ' w‖ ≤ 1 :=
      by
      refine
        le_of_tendsto (hcw.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := { w }ᶜ))) ?_
      filter_upwards [hpun] with y hy
      rw [hΨ'ne y hy.2]; exact (mem_D.1 (hΨD y hy)).le
    have hin : ∀ t ∈ ball (0 : ℂ) 1, w + σ * t ∈ ball w σ := fun t ht =>
      by
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg hσ.le];
      nlinarith
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hle : ∀ y ∈ ball w σ, ‖Ψ' y‖ ≤ 1 := fun y hy =>
      by
      by_cases h : y = w
      · rw [h]; exact hw1
      · rw [hΨ'ne y h]; exact (mem_D.1 (hΨD y ⟨hy, h⟩)).le
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hw2 : ‖Ψ' w‖ < 1 :=
      by
      have h2 :=
        lt_of_le (f := fun t => Ψ' (w + σ * t)) (hrem.comp (by fun_prop) hin)
          (fun t ht => hle _ (hin t (mem_D.2 ht))) (v := 1 / 2) (mem_D.1 hhalf)
          (by
            have h3 : w + σ * (1 / 2) ≠ w := by simpa using hσc
            rw [hΨ'ne _ h3]; exact mem_D.1 (hΨD _ ⟨hin _ hhalf, h3⟩))
          (u := 0) (by simp)
      simpa using h2
    have hlim : Tendsto (fun y => π (Ψ' y)) (𝓝[≠] w) (𝓝 (π (Ψ' w))) :=
      ((B.hasDerivAt (mem_D.2 hw2)).continuousAt.tendsto.comp hcw.tendsto).mono_left
        nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun y => π (Ψ' y)) (𝓝[≠] w) (𝓝 w) :=
      by
      refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [hpun] with y hy
      rw [hΨ'ne y hy.2, hΨπ y hy]; rfl
    have h4 := tendsto_nhds_unique hlim hlim2
    exact B.maps _ (mem_D.2 hw2) (by rw [h4]; exact hw)
  · -- the length
    have hin : ∀ t ∈ ball (0 : ℂ) 1, z₀ + 200 * t ∈ P := fun t ht =>
      by
      rw [mem_ball_zero_iff] at ht
      change (z₀ + 200 * t).re < Real.log σ
      have h2 : (z₀ + 200 * t).re = z₀.re + 200 * t.re := by simp
      rw [h2]; have := (le_abs_self _).trans (abs_re_le_norm t); linarith
    set t₁ : ℂ := ((2 * Real.pi / 200 : ℝ) : ℂ) * I with ht₁
    have ht₁n : ‖t₁‖ = 2 * Real.pi / 200 := by
      rw [ht₁, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    have ht₁D : ‖t₁‖ < 1 := by rw [ht₁n]; linarith
    have h2 :=
      dD_pick (f := fun t => Φ (z₀ + 200 * t)) (hΦd.comp (by fun_prop) hin)
        (fun t ht => mem_D.1 (F2 _ (hin t (mem_D.2 ht)))) ht₁D (v := 0) (by simp)
    have h3 : z₀ + 200 * t₁ = z₀ + 2 * Real.pi * I := by rw [ht₁]; push_cast; ring
    simp only [h3, mul_zero, add_zero, F4] at h2
    rw [dD_comm]
    refine h2.trans_lt ?_
    rw [dD_zero, E, ht₁n]
    have h5 : (1 + 2 * Real.pi / 200) / (1 - 2 * Real.pi / 200) ≤ 1.07 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h6 :=
      Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (1 + 2 * Real.pi / 200) / (1 - 2 * Real.pi / 200) from
          div_pos (by positivity) (by linarith))
    linarith

/-- Słodkowski's theorem for finitely (or arbitrarily) many labelled points -/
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

lemma omit_lower (hSch : Near.Schottky) {e : ℝ} (he : 0 < e) :
    ∃ m : ℝ,
      0 < m ∧
        ∀ T : ℂ → ℂ,
          DifferentiableOn ℂ T (ball 0 1) →
            (∀ z ∈ ball (0 : ℂ) 1, T z ≠ 0 ∧ T z ≠ 1) →
              e ≤ ‖T 0‖ → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → m ≤ ‖T z‖ :=
  by
  obtain ⟨S, hS⟩ := hSch (1 / e)
  refine ⟨1 / max S 1, by positivity, fun T hT h01 h0 z hz => ?_⟩
  have hzD : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have h1 :=
    hS (fun z => (T z)⁻¹) (hT.inv fun z hz => (h01 z hz).1)
      (fun z hz => ⟨inv_ne_zero (h01 z hz).1, fun h => (h01 z hz).2 (inv_eq_one.1 h)⟩)
      (by rw [norm_inv, one_div]; exact inv_anti₀ he h0) z hz
  have h2 := norm_pos_iff.2 (h01 z hzD).1
  rw [norm_inv] at h1
  rw [one_div, inv_le_comm₀ (by positivity) h2]
  exact h1.trans (le_max_left _ _)

/-- Schottky's theorem along the circle `|μ| = 1/2`, for functions on the punctured disk -/
lemma around (hSch : Near.Schottky) (n : ℕ) :
    ∃ S : ℝ,
      ∀ q : ℂ → ℂ,
        DifferentiableOn ℂ q (ball 0 1) →
          (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → q z ≠ 0) →
            (∀ z ∈ ball (0 : ℂ) 1, q z ≠ 1) →
              ∀ z₀ : ℂ,
                ‖z₀‖ = 1 / 2 →
                  ‖q z₀‖ ≤ 1 → ∀ θ : ℝ, |θ| ≤ n / 2 → ‖q (z₀ * exp (θ * I))‖ ≤ S :=
  by
  induction n with
  | zero =>
    refine ⟨1, fun q _ _ _ z₀ _ h θ hθ => ?_⟩
    have : θ = 0 := by simpa using hθ
    rw [this]; simpa using h
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨S', hS'⟩ := hSch S
    refine ⟨S', fun q hq h0 h1 z₀ hz₀ hqz θ hθ => ?_⟩
    obtain ⟨θ', hθ', hδ⟩ : ∃ θ' : ℝ, |θ'| ≤ n / 2 ∧ |θ - θ'| ≤ 1 / 2 :=
      by
      push_cast at hθ
      obtain ⟨a1, a2⟩ := abs_le.1 hθ
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rcases le_or_gt θ 0 with h | h
      · refine ⟨min 0 (θ + 1 / 2), ?_, ?_⟩ <;>
                rcases min_cases 0 (θ + 1 / 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [h1, abs_le] <;>
            constructor <;>
          linarith
      · refine ⟨max 0 (θ - 1 / 2), ?_, ?_⟩ <;>
                rcases max_cases 0 (θ - 1 / 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              rw [h1, abs_le] <;>
            constructor <;>
          linarith
    set c := z₀ * exp (θ' * I) with hc
    have hcn : ‖c‖ = 1 / 2 := by rw [hc, norm_mul, norm_exp_ofReal_mul_I, mul_one, hz₀]
    have hin : ∀ t ∈ ball (0 : ℂ) 1, c + 1 / 2 * t ∈ ball (0 : ℂ) 1 ∧ c + 1 / 2 * t ≠ 0 :=
      fun t ht => by
      rw [mem_ball_zero_iff] at ht
      have h2 : ‖(1 / 2 : ℂ) * t‖ < 1 / 2 := by rw [norm_mul]; norm_num; linarith
      refine ⟨by rw [mem_ball_zero_iff]; linarith [norm_add_le c (1 / 2 * t)], fun h => ?_⟩
      have h3 : c = -(1 / 2 * t) := eq_neg_of_add_eq_zero_left h
      rw [h3, norm_neg] at hcn; linarith
    have h2 :=
      hS' (fun t => q (c + 1 / 2 * t)) (hq.comp (by fun_prop) fun t ht => (hin t ht).1)
        (fun t ht => ⟨h0 _ (hin t ht).1 (hin t ht).2, h1 _ (hin t ht).1⟩)
        (by simpa using hS q hq h0 h1 z₀ hz₀ hqz θ' hθ') (2 * (z₀ * exp (θ * I) - c))
        (by
          have e1 : z₀ * exp (θ * I) - c = c * (exp (I * ((θ - θ' : ℝ) : ℂ)) - 1) :=
            by
            have e0 : exp (θ * I) = exp (θ' * I) * exp (I * ((θ - θ' : ℝ) : ℂ)) := by
              rw [← exp_add]; congr 1; push_cast; ring
            rw [hc, e0]; ring
          have e2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ')
          rw [Real.norm_eq_abs] at e2
          rw [e1, norm_mul, norm_mul, hcn, show ‖(2 : ℂ)‖ = 2 by simp]; linarith)
    have e3 : c + 1 / 2 * (2 * (z₀ * exp (θ * I) - c)) = z₀ * exp (θ * I) := by ring
    simpa only [e3] using h2

/--
a function on the disk that omits `1` and vanishes only at `0` is `O(|μ|)` near `0`, with an
absolute constant
-/
lemma omit_upper (hSch : Near.Schottky) :
    ∃ S : ℝ,
      0 < S ∧
        ∀ q : ℂ → ℂ,
          DifferentiableOn ℂ q (ball 0 1) →
            q 0 = 0 →
              (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → q z ≠ 0) →
                (∀ z ∈ ball (0 : ℂ) 1, q z ≠ 1) → ∀ z : ℂ, ‖z‖ < 1 / 2 → ‖q z‖ ≤ S * ‖z‖ :=
  by
  obtain ⟨S₀, hS₀⟩ := around hSch 7
  set S := max S₀ 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  refine ⟨2 * S, by linarith, fun q hq hq0 h0 h1 z hz => ?_⟩
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc :
    ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (ball 0 1) → DiffContOnCl ℂ F (ball 0 (1 / 2)) :=
    fun hF => (hF.mono hsub).diffContOnCl_ball subset_rfl
  have hfr : frontier (ball (0 : ℂ) (1 / 2)) = sphere 0 (1 / 2) :=
    frontier_ball _
      (by norm_num)
        -- a point of the circle with `|q| ≤ 1`
  obtain ⟨z₀, hz₀, hqz⟩ : ∃ z₀ : ℂ, ‖z₀‖ = 1 / 2 ∧ ‖q z₀‖ ≤ 1 :=
    by
    by_contra! hcon
    have hd : DifferentiableOn ℂ (fun z => exp ((1 - q z)⁻¹)) (ball 0 1) :=
      ((hq.const_sub 1).inv fun z hz h => h1 z hz (sub_eq_zero.1 h).symm).cexp
    have h2 :=
      Complex.norm_le_of_forall_mem_frontier_norm_le (C := Real.exp (1 / 2)) isBounded_ball
        (hdc hd)
        (fun y hy => by
          rw [hfr, mem_sphere_zero_iff_norm] at hy
          have h3 := hcon y hy
          rw [norm_exp]
          refine Real.exp_le_exp.2 ?_
          have h4 : normSq (1 - q y) = 1 - 2 * (q y).re + ‖q y‖ ^ 2 := by
            rw [Complex.sq_norm, normSq_apply, normSq_apply]; simp; ring
          have h5 : 1 - q y ≠ 0 := fun h =>
            h1 y (hsub (by simp [hy])) (sub_eq_zero.1 h).symm
          rw [inv_re, div_le_iff₀ (normSq_pos.2 h5), h4]
          simp only [sub_re, one_re]; nlinarith)
        (subset_closure (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
    rw [hq0, sub_zero, inv_one, norm_exp, one_re, Real.exp_le_exp] at h2
    norm_num at h2
  have hcirc : ∀ y ∈ sphere (0 : ℂ) (1 / 2), ‖q y‖ ≤ S := fun y hy =>
    by
    rw [mem_sphere_zero_iff_norm] at hy
    have hz₀0 : z₀ ≠ 0 := norm_pos_iff.1 (by rw [hz₀]; norm_num)
    have e1 : y = z₀ * exp (arg (y / z₀) * I) :=
      by
      have h2 := norm_mul_exp_arg_mul_I (y / z₀)
      rw [norm_div, hy, hz₀, div_self (by norm_num), ofReal_one, one_mul] at h2
      rw [h2, mul_div_cancel₀ _ hz₀0]
    rw [e1]
    refine (hS₀ q hq h0 h1 z₀ hz₀ hqz _ ?_).trans (le_max_left _ _)
    have := abs_arg_le_pi (y / z₀); have := Real.pi_lt_d2; push_cast; linarith
  have hb : ∀ y ∈ ball (0 : ℂ) (1 / 2), ‖q y‖ ≤ S := fun y hy =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hdc hq)
      (by rw [hfr]; exact hcirc) (subset_closure hy)
  have h3 :=
    dist_le_div_mul_dist_of_mapsTo_ball (R₂ := S)
      (hq.mono (ball_subset_closedBall.trans hsub))
      (fun y hy => by rw [hq0]; simpa using hb y hy) (z := z) (by simpa using hz)
  rw [hq0, dist_zero_right, dist_zero_right] at h3
  refine h3.trans (le_of_eq ?_); ring

namespace Sat
variable {K : Consts} (H : Sat K)

lemma z_notMem_W {μ : ℂ} (hμ : μ ∈ Dom K) (h0 : μ ≠ 0) {l : ℕ} (hl : l ≤ H.k * H.nm) :
    (f (H.ψ μ))^[l] 0 ∉ H.W μ := fun h =>
  by
  obtain ⟨w, -, h2⟩ := H.W_loc μ hμ.1 hμ.2
  obtain ⟨h3, h4⟩ := h2.self_of_nhds
  rw [h4] at h
  have h5 := h3.fix_of_mem h
  rw [← Function.iterate_add_apply] at h5
  have := H.n_pos
  exact H.dist μ hμ.1 h0 hμ.2 l (H.k * H.nm + l) (by omega) (by omega) h5.symm

lemma V_iter (i : ℤ) (j : ℕ) {μ : ℂ} (hμ : μ ∈ ball (0 : ℂ) (1 + K.c₉)) :
    (f (H.ψ μ))^[j] (H.V i μ) = H.V (i + j) μ := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, H.V_dyn _ _ hμ]; push_cast; rw [add_assoc]

lemma z_ne_V {μ : ℂ} (hμ : μ ∈ Dom K) (h0 : μ ≠ 0) {l : ℕ} (hl : l ≤ H.k * H.nm) (i : ℤ) :
    (f (H.ψ μ))^[l] 0 ≠ H.V i μ := fun h =>
  by
  have h5 := H.V_iter i H.nm (mem_ball_of hμ)
  rw [H.V_per, ← h, ← Function.iterate_add_apply] at h5
  have := H.nm_pos
  have : H.nm ≤ H.k * H.nm := Nat.le_mul_of_pos_left _ (by have := H.two_le; omega)
  exact H.dist μ hμ.1 h0 hμ.2 l (H.nm + l) (by omega) (by omega) h5.symm

/-- at the center the critical orbit is `W` -/
lemma z_mem_W (l : ℕ) : (f (H.ψ 0))^[l] 0 ∈ H.W 0 := by
  have hc := K.c₉_pos
  obtain ⟨w, -, h2⟩ := H.W_loc 0 (by rw [norm_zero]; linarith) (by norm_num)
  obtain ⟨h3, h4⟩ := h2.self_of_nhds
  rw [h4]
  have h5 := h3.mult
  rw [(iter_deriv _ _ _).deriv, Finset.prod_eq_zero_iff] at h5
  obtain ⟨j, -, hj⟩ := h5
  have h6 : (f (H.ψ 0))^[j] (w 0) = 0 := by simpa using hj
  have h7 := h3.mem (l + j)
  rw [Function.iterate_add_apply, h6] at h7
  exact h7

lemma z_diff {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dom K) (l : ℕ) :
    DifferentiableOn ℂ (fun s => (f (H.ψ (φ s)))^[l] 0) (ball 0 1) := fun s hs =>
  by
  have hc : AnalyticAt ℂ (fun s => H.ψ (φ s)) s :=
    (H.ψ_diff.comp hφ fun s hs => mem_ball_of (hφm s hs)).analyticAt
      (isOpen_ball.mem_nhds hs)
  have h3 : ContDiffAt ℂ ⊤ (fun s => (f (H.ψ (φ s)))^[l] 0) s :=
    ContDiffAt.comp (g := fun u : ℂ × ℂ => (f u.1)^[l] u.2) (f := fun s =>
      (H.ψ (φ s), (0 : ℂ))) s (contDiff_iter l).contDiffAt
      (hc.contDiffAt.prodMk contDiffAt_const)
  exact h3.analyticAt.differentiableAt.differentiableWithinAt

/-- a marked motion exists over every step, also over the initial one -/
lemma exists_marked (hS : Slodkowski) {k nm : ℕ} {c : ℂ → ℂ} {w a : ℤ → ℂ → ℂ}
    (T : Track k nm c w a) : ∃ M : Motion, Marked w a M :=
  by
  obtain ⟨M, hM⟩ :=
    labelled_motion hS (Sum.elim w a) (by rintro (i | i); exacts [T.w_diff i, T.a_diff i])
      (by
        rintro (i | i) (j | j) s hs h t ht
        · exact (congrFun (T.w_congr (T.w_inj i j s hs h)) t).symm
        · exact absurd h (T.ne i j s hs)
        · exact absurd h.symm (T.ne j i s hs)
        · exact (congrFun (T.a_congr (T.a_inj i j s hs h)) t).symm)
  exact ⟨M, fun i => hM (Sum.inl i), fun i => hM (Sum.inr i)⟩

/-- **The moved disks avoid the critical values**, for a step in `Ω₀` -/
lemma avoid_step (hS : Slodkowski) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hφm : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Dom K) (h0 : ∀ s ∈ ball (0 : ℂ) 1, φ s ≠ 0)
    {w : ℤ → ℂ → ℂ} (T : Track H.k H.nm (fun s => H.ψ (φ s)) w (fun i s => H.V i (φ s)))
    (hW : ∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W (φ s)) :
    ∃ M : Motion,
      Marked w (fun i s => H.V i (φ s)) M ∧
        ∀ s ∈ ball (0 : ℂ) 1,
          ∀ x,
            (∀ l, 1 ≤ l → l ≤ H.k * H.nm → x ≠ (f (H.ψ (φ 0)))^[l] 0) →
              ∀ l, 1 ≤ l → l ≤ H.k * H.nm → M.H s x ≠ (f (H.ψ (φ s)))^[l] 0 :=
  by
  have hz :
    ∀ s ∈ ball (0 : ℂ) 1,
      ∀ (l : Fin (H.k * H.nm)) (i : ℤ), w i s ≠ (f (H.ψ (φ s)))^[(l : ℕ) + 1] 0 :=
    fun s hs l i h =>
    H.z_notMem_W (hφm s hs) (h0 s hs) (l := l + 1) (by have := l.isLt; omega)
      (by rw [← hW s hs, ← h]; exact ⟨i, rfl⟩)
  have hzV :
    ∀ s ∈ ball (0 : ℂ) 1,
      ∀ (l : Fin (H.k * H.nm)) (i : ℤ), H.V i (φ s) ≠ (f (H.ψ (φ s)))^[(l : ℕ) + 1] 0 :=
    fun s hs l i h =>
    H.z_ne_V (hφm s hs) (h0 s hs) (l := l + 1) (by have := l.isLt; omega) i h.symm
  obtain ⟨M, hM⟩ :=
    labelled_motion hS
      (Sum.elim (Sum.elim w fun i s => H.V i (φ s)) fun (l : Fin (H.k * H.nm)) s =>
        (f (H.ψ (φ s)))^[(l : ℕ) + 1] 0)
      (by rintro ((i | i) | l); exacts [T.w_diff i, T.a_diff i, H.z_diff hφ hφm _])
      (by
        rintro ((i | i) | l) ((j | j) | l') s hs h t ht
        · exact (congrFun (T.w_congr (T.w_inj i j s hs h)) t).symm
        · exact absurd h (T.ne i j s hs)
        · exact absurd h (hz s hs l' i)
        · exact absurd h.symm (T.ne j i s hs)
        · exact (congrFun (T.a_congr (T.a_inj i j s hs h)) t).symm
        · exact absurd h (hzV s hs l' i)
        · exact absurd h.symm (hz s hs l j)
        · exact absurd h.symm (hzV s hs l j)
        · have h2 : l = l' :=
            by
            have hd := H.dist _ (hφm s hs).1 (h0 s hs) (hφm s hs).2
            have := l.isLt; have := l'.isLt
            rcases lt_trichotomy (l : ℕ) l' with h3 | h3 | h3
            · exact absurd h (hd _ _ (by omega) (by omega))
            · exact Fin.ext h3
            · exact absurd h.symm (hd _ _ (by omega) (by omega))
          rw [h2])
  refine
    ⟨M, ⟨fun i => hM (Sum.inl (Sum.inl i)), fun i => hM (Sum.inl (Sum.inr i))⟩,
      fun s hs x hx l hl hln h => ?_⟩
  have h2 := hM (Sum.inr ⟨l - 1, by omega⟩) s hs
  simp only [Sum.elim_inr, Nat.sub_add_cancel hl] at h2
  rw [← h2] at h
  exact hx l hl hln ((M.H s).injective h)

end Sat

/--
Two continuous functions that agree near every point where they agree, and agree at one point, are
equal.
-/
lemma uniq_loc {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {F G : X → ℂ} (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (heq : ∀ x ∈ S, F x = G x → ∀ᶠ y in 𝓝[S] x, F y = G y) {x₀ : X} (h₀ : x₀ ∈ S)
    (h1 : F x₀ = G x₀) : EqOn F G S :=
  by
  have hne : ∀ x ∈ S, F x ≠ G x → ∀ᶠ y in 𝓝[S] x, F y ≠ G y := fun x hx hxy =>
    by
    have h2 := (hF x hx).sub (hG x hx)
    have h3 := h2.eventually_ne (sub_ne_zero.2 hxy)
    exact h3.mono fun y hy => sub_ne_zero.1 hy
  by_contra hcon
  simp only [EqOn, not_forall] at hcon
  obtain ⟨x₁, hx₁, hne₁⟩ := hcon
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hcl : IsClopen {x : S | F x = G x} :=
    by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      have := hne x x.property hx
      rw [nhdsWithin_eq_map_subtypeVal x.property] at this
      exact this
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      have := heq x x.property hx
      rw [nhdsWithin_eq_map_subtypeVal x.property] at this
      exact this
  rcases isClopen_iff.1 hcl with h2 | h2
  · have : (⟨x₀, h₀⟩ : S) ∈ {x : S | F x = G x} := h1
    rw [h2] at this; exact this
  · have : (⟨x₁, hx₁⟩ : S) ∈ {x : S | F x = G x} := by rw [h2]; trivial
    exact hne₁ this

namespace Track
variable {k nm : ℕ} {c : ℂ → ℂ} {w a : ℤ → ℂ → ℂ} (T : Track k nm c w a)
include T

/-- reparametrization -/
lemma comp {χ : ℂ → ℂ} (hχ : DifferentiableOn ℂ χ (ball 0 1))
    (hm : ∀ s ∈ ball (0 : ℂ) 1, χ s ∈ ball (0 : ℂ) 1) :
    Track k nm (fun s => c (χ s)) (fun i s => w i (χ s)) (fun i s => a i (χ s)) :=
  ⟨T.two_le, T.nm_pos, T.c_diff.comp hχ hm, fun i => (T.w_diff i).comp hχ hm, fun i =>
    (T.a_diff i).comp hχ hm, fun i s hs => T.w_dyn i _ (hm s hs), fun i s hs =>
    T.a_dyn i _ (hm s hs), fun i => by simp only [T.w_per], fun i => by simp only [T.a_per],
    fun i j s hs h => T.w_inj i j _ (hm s hs) h, fun i j s hs h =>
    T.a_inj i j _ (hm s hs) h, fun i j s hs => T.ne i j _ (hm s hs)⟩

/-- a point that moves continuously inside `W` keeps its label -/
lemma follow {g : ℂ → ℂ} (hg : ContinuousOn g (ball 0 1))
    (hgW : ∀ s ∈ ball (0 : ℂ) 1, g s ∈ Wof w s) {i : ℤ} (h0 : g 0 = w i 0) :
    EqOn g (w i) (ball 0 1) :=
  by
  refine uniq_loc preconn_D hg (T.w_diff i).continuousOn (fun s₀ hs₀ h => ?_) zero_D h0
  have hn : (0 : ℤ) < (k * nm : ℕ) := by exact_mod_cast T.n_pos
  have h4 :
    ∀ j : Fin (k * nm),
      ∀ᶠ s in 𝓝[ball 0 1] s₀, ¬((k * nm : ℕ) : ℤ) ∣ (j : ℤ) - i → g s ≠ w j s :=
    fun j => by
    by_cases hj : ((k * nm : ℕ) : ℤ) ∣ (j : ℤ) - i
    · exact .of_forall fun _ h => absurd hj h
    · have h5 : g s₀ - w j s₀ ≠ 0 := by
        rw [h, sub_ne_zero]
        exact fun h => hj (T.w_inj _ _ s₀ hs₀ h)
      exact
        (((hg s₀ hs₀).sub ((T.w_diff j).continuousOn s₀ hs₀)).eventually_ne h5).mono
          fun _ h _ => sub_ne_zero.1 h
  filter_upwards [eventually_all.2 h4, self_mem_nhdsWithin] with s a b
  obtain ⟨j, hj⟩ := hgW s b
  obtain ⟨j', hj'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hn.ne')
  have hj1 : j' < k * nm := by
    have := Int.emod_lt_of_pos j hn
    rw [hj'] at this
    exact_mod_cast this
  have hd : ((k * nm : ℕ) : ℤ) ∣ (j' : ℤ) - j :=
    ⟨-(j / (k * nm : ℕ)), by
      have := Int.emod_add_mul_ediv j (k * nm : ℕ)
      rw [← hj']
      linear_combination this⟩
  have hjj : w j' = w j := T.w_congr hd
  by_cases h6 : ((k * nm : ℕ) : ℤ) ∣ (j' : ℤ) - i
  · rw [← hj]; simp only [← hjj, T.w_congr h6]
  · exact absurd (by rw [← hj]; simp only [hjj]) (a ⟨j', hj1⟩ h6)

end Track

namespace Sat
variable {K : Consts} (H : Sat K)

/--
`M` is a *marked motion* over the step `φ`, [Jas26b, 7.2]. The points of `W` move inside `W`; by
continuity each keeps its label,
see `Track.follow`. -/
structure MarkedOver (φ : ℂ → ℂ) (M : Motion) : Prop where
  V : ∀ i, ∀ s ∈ ball (0 : ℂ) 1, M.H s (H.V i (φ 0)) = H.V i (φ s)
  W : ∀ s ∈ ball (0 : ℂ) 1, ∀ x ∈ H.W (φ 0), M.H s x ∈ H.W (φ s)

lemma MarkedOver.marked {H : Sat K} {φ : ℂ → ℂ} {M : Motion} (hM : H.MarkedOver φ M)
    {w : ℤ → ℂ → ℂ} (T : Track H.k H.nm (fun s => H.ψ (φ s)) w (fun i s => H.V i (φ s)))
    (hW : ∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W (φ s)) :
    Marked w (fun i s => H.V i (φ s)) M :=
  ⟨fun i =>
    T.follow (M.hol _).continuousOn
      (fun s hs => by
        rw [hW s hs]
        exact hM.W s hs _ (by rw [← hW 0 zero_D]; exact ⟨i, rfl⟩))
      (M.start _),
    fun i s hs => hM.V i s hs⟩

/-- **The moved disks avoid the critical values**, for the initial step. The paper uses Koebe's
theorem and the compactness of
normalized quasiconformal maps; here both are replaced by Schottky's theorem. The constant depends
only on `K` (in fact it is
absolute). -/
theorem avoid_initial (hSch : Near.Schottky) (hS : Slodkowski) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∀ (K
    : Consts) (H : Sat K), K.k₁ ≤ H.k →
    ∀ (w : ℤ → ℂ → ℂ), Track H.k H.nm H.ψ w H.V → (∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W s) →
    ∃ M : Motion, Marked w H.V M ∧ ∀ A : ℝ, K.a₁ ≤ A → ∀ π : ℤ → ℂ → ℂ, (∀ i, π (i + H.nm) = π i) →
      (∀ i, Based (H.W 0)ᶜ (H.V i 0) (π i)) → 0 < A → ∀ μ : ℂ, ‖μ‖ < r → ∀ i, ∀ u ∈ ball (0 : ℂ)
          (1 - A / H.k), ∀ l, 1 ≤ l → l ≤ H.k * H.nm →
        M.H μ (π i u) ≠ (f (H.ψ μ))^[l] 0 := by
  obtain ⟨m, hm0, hm⟩ := omit_lower hSch (Real.exp_pos (-200))
  obtain ⟨S, hS0, hSq⟩ := omit_upper hSch
  refine ⟨min (1 / 2) (m / S), by positivity, min_le_left _ _, fun K H hk w T hW => ?_⟩
  obtain ⟨M, hM⟩ := exists_marked hS T
  refine ⟨M, hM, fun A hA π hπp hπ hA0 μ hμ i u hu l hl hln he => ?_⟩
  have hμ1 : ‖μ‖ < 1 / 2 := hμ.trans_le (min_le_left _ _)
  have hμ2 : S * ‖μ‖ < m := by have := hμ.trans_le (min_le_right _ _); rwa [lt_div_iff₀ hS0,
      mul_comm] at this
  have hμD : μ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hDom : ∀ s ∈ ball (0 : ℂ) 1, s ∈ Dom K := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    exact ⟨by linarith [K.c₉_pos], fun h => by rw [h, norm_one] at hs; exact lt_irrefl _ hs⟩
  have hk0 : (0 : ℝ) < H.k := by exact_mod_cast (by have := H.two_le; omega : 0 < H.k)
  have huD : u ∈ ball (0 : ℂ) 1 := ball_subset_ball (by have := div_pos hA0 hk0; linarith) hu
  set x := π i u with hx
  have hxW : x ∉ H.W 0 := (hπ i).maps u huD
  -- the label of `z_l`
  have hzl := H.z_mem_W l
  rw [← hW 0 zero_D] at hzl
  obtain ⟨i₁, hi₁⟩ := hzl
  simp only at hi₁
  -- the nearest other point of `W`
  obtain ⟨F, hF, hF2⟩ := T.exists_finset zero_D
  have hwF : w i₁ 0 ∈ F := by rw [← Finset.mem_coe, hF]; exact ⟨i₁, rfl⟩
  classical
  obtain ⟨y, hy, hymin⟩ := (F.erase (w i₁ 0)).exists_min_image (fun y => ‖y - w i₁ 0‖) (by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hwF]; omega)
  rw [Finset.mem_erase, ← Finset.mem_coe, hF] at hy
  obtain ⟨hy1, j, hj⟩ := hy
  simp only at hj
  subst hj
  have hne : ∀ s ∈ ball (0 : ℂ) 1, w j s - w i₁ s ≠ 0 := fun s hs h => by
    have := T.w_inj i₁ j s hs (sub_eq_zero.1 h).symm
    exact hy1 (congrFun (T.w_congr this) 0)
  have hzd : DifferentiableOn ℂ (fun s => (f (H.ψ s))^[l] 0) (ball 0 1) := H.z_diff
      differentiableOn_id hDom l
  have hdd : DifferentiableOn ℂ (fun s => w j s - w i₁ s) (ball 0 1) := (T.w_diff j).sub (T.w_diff
      i₁)
  -- the two functions of the parameter
  have h1 := hSq (fun s => ((f (H.ψ s))^[l] 0 - w i₁ s) / (w j s - w i₁ s)) ((hzd.sub (T.w_diff
      i₁)).div hdd hne)
    (by simp only [← hi₁]; simp) (fun s hs h0 h => by
      rw [div_eq_zero_iff, or_iff_left (hne s hs), sub_eq_zero] at h
      exact H.z_notMem_W (hDom s hs) h0 hln (by rw [← hW s hs, h]; exact ⟨i₁, rfl⟩))
          (fun s hs h => by
      rw [div_eq_one_iff_eq (hne s hs), sub_left_inj] at h
      by_cases h0 : s = 0
      · rw [h0, ← hi₁] at h; exact hy1 h.symm
      · exact H.z_notMem_W (hDom s hs) h0 hln (by rw [← hW s hs, h]; exact ⟨j, rfl⟩)) μ hμ1
  have hMx : ∀ s ∈ ball (0 : ℂ) 1, ∀ q, M.H s x ≠ w q s := fun s hs q h => by
    rw [← hM.w q s hs] at h
    exact hxW (by rw [← hW 0 zero_D, (M.H s).injective h]; exact ⟨q, rfl⟩)
  have h2 := hm (fun s => (M.H s x - w i₁ s) / (w j s - w i₁ s)) (((M.hol x).sub (T.w_diff
      i₁)).div hdd hne) (fun s hs =>
    ⟨div_ne_zero (sub_ne_zero.2 (hMx s hs i₁)) (hne s hs), fun h => by
      rw [div_eq_one_iff_eq (hne s hs), sub_left_inj] at h; exact hMx s hs j h⟩)
  simp only [M.start] at h2
  have hσ : 0 < ‖w j 0 - w i₁ 0‖ := norm_pos_iff.2 (hne 0 zero_D)
  have h3 : ‖x - w i₁ 0‖ < Real.exp (-200) * ‖w j 0 - w i₁ 0‖ := by
    by_contra! hcon
    have h4 := h2 (by rw [norm_div, le_div_iff₀ hσ]; exact hcon) μ hμ1.le
    rw [he] at h4
    linarith
  obtain ⟨u', hu', e1, e2, e3⟩ := short_loop (hπ i) (w := w i₁ 0) (by rw [← hW 0 zero_D]; exact
      ⟨i₁, rfl⟩) hσ (fun z hz hzW => by
    rw [← hW 0 zero_D, ← hF, Finset.mem_coe] at hzW
    have := hymin z (Finset.mem_erase.2 ⟨hz.2, hzW⟩)
    have h5 := mem_ball_iff_norm.1 hz.1
    linarith) huD h3
  have := H.lemma65 hk π hπp hπ A hA i u hu u' hu' e1 e2
  linarith

end Sat

/-! ## 12. Lemma 7.2 -/

/--
PROVED (`PlaneRest.movingUniformization`): the uniformization theorem, for the plane without a
finite set of at least two points.
-/
def Uniformization : Prop :=
  ∀ (W : Finset ℂ) (α : ℂ), 2 ≤ W.card → α ∉ W → ∃ π, Based (W : Set ℂ)ᶜ α π

/--
[Jas26b, 7.2]: a *step* is a holomorphic map `φ` of the disk into `Ω₀` with a point `s₁`, `|s₁| ≤
1/2`; it goes from `φ 0` to
`φ s₁`. The *initial step* is `φ(s) = r s`, from `0`. -/
def IsStep (K : Consts) (r : ℝ) (φ : ℂ → ℂ) (s₁ : ℂ) : Prop :=
  ‖s₁‖ ≤ 1 / 2 ∧
    ((DifferentiableOn ℂ φ (ball 0 1) ∧ ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Sat.Dom K ∧ φ s ≠ 0) ∨
      φ = fun s => (r : ℂ) * s)

lemma IsStep.diff {K : Consts} {r : ℝ} {φ : ℂ → ℂ} {s₁ : ℂ} (h : IsStep K r φ s₁) :
    DifferentiableOn ℂ φ (ball 0 1) :=
  by
  rcases h.2 with h | rfl
  · exact h.1
  · fun_prop

lemma IsStep.dom {K : Consts} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {φ : ℂ → ℂ} {s₁ : ℂ}
    (h : IsStep K r φ s₁) : ∀ s ∈ ball (0 : ℂ) 1, φ s ∈ Sat.Dom K :=
  by
  rcases h.2 with h | rfl
  · exact fun s hs => (h.2 s hs).1
  · intro s hs
    rw [mem_ball_zero_iff] at hs
    have h1 : ‖(r : ℂ) * s‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]; nlinarith [norm_nonneg s]
    exact
      ⟨by linarith [K.c₉_pos], fun h => by
        have h2 : (r : ℂ) * s = 1 := h
        rw [h2, norm_one] at h1; exact lt_irrefl _ h1⟩

namespace Sat
variable {K : Consts} (H : Sat K)

/-- scale `A` holds at the parameter with multiplier `μ` -/
def Scale (μ : ℂ) (A : ℝ) : Prop := ScaleAt H.k H.nm (H.ψ μ) (H.W μ) (fun i => H.V i μ) A

/-- the based disks at all the vertices, at the parameter with multiplier `μ` -/
structure Disks (μ : ℂ) (π : ℤ → ℂ → ℂ) : Prop where
  per : ∀ i, π (i + H.nm) = π i
  based : ∀ i, Based (H.W μ)ᶜ (H.V i μ) (π i)

lemma W_finset {μ : ℂ} (hμ : μ ∈ Dom K) : ∃ S : Finset ℂ, (S : Set ℂ) = H.W μ ∧ 2 ≤ S.card := by
  obtain ⟨w, T, hW⟩ := H.track (φ := fun _ => μ) (differentiableOn_const _) fun _ _ => hμ
  obtain ⟨S, h1, h2⟩ := T.exists_finset zero_D
  exact ⟨S, h1.trans (hW 0 zero_D), h2⟩

lemma V_notMem {μ : ℂ} (hμ : μ ∈ Dom K) (i : ℤ) : H.V i μ ∉ H.W μ := by
  obtain ⟨w, T, hW⟩ := H.track (φ := fun _ => μ) (differentiableOn_const _) fun _ _ => hμ
  rw [← hW 0 zero_D]
  rintro ⟨j, hj⟩
  exact T.ne j i 0 zero_D hj

lemma exists_disks (hU : Uniformization) {μ : ℂ} (hμ : μ ∈ Dom K) : ∃ π, H.Disks μ π := by
  obtain ⟨S, h1, h2⟩ := H.W_finset hμ
  have h3 : ∀ α, ∃ π, α ∉ H.W μ → Based (H.W μ)ᶜ α π := fun α => by
    by_cases h : α ∈ H.W μ
    · exact ⟨id, fun h' => absurd h h'⟩
    · obtain ⟨π, hπ⟩ := hU S α h2 (by rw [← Finset.mem_coe, h1]; exact h)
      exact ⟨π, fun _ => h1 ▸ hπ⟩
  choose P hP using h3
  exact ⟨fun i => P (H.V i μ), fun i => by simp only [H.V_per], fun i => hP _ (H.V_notMem hμ i)⟩

/-- the multiplier of the vertices, in the form used by Lemma 6.6 -/
lemma mult_inv {μ : ℂ} (hμ : μ ∈ Dom K) (i : ℤ) :
    ‖(deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ - H.ξ⁻¹‖ ≤ K.CZ * Real.exp K.CZ / H.k ^ 2 :=
  by
  have hb := mem_ball_of hμ
  have hk : (1 : ℝ) ≤ (H.k : ℝ) ^ 2 :=
    by
    have : (2 : ℝ) ≤ H.k := by exact_mod_cast H.two_le
    nlinarith
  have h1 : ‖-(H.Z μ / H.k ^ 2)‖ ≤ K.CZ / H.k ^ 2 :=
    by
    rw [norm_neg, norm_div, norm_pow, norm_natCast]
    exact div_le_div_of_nonneg_right (H.Z_le μ hb) (by positivity)
  have hC := K.one_le_CZ
  have h2 : ‖-(H.Z μ / H.k ^ 2)‖ ≤ K.CZ := h1.trans (div_le_self (by linarith) hk)
  have hξ : ‖H.ξ⁻¹‖ = 1 := by
    rw [norm_inv, H.prim.norm'_eq_one (by have := H.two_le; omega), inv_one]
  have e1 :
    (deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ - H.ξ⁻¹ =
      H.ξ⁻¹ * (exp (-(H.Z μ / H.k ^ 2)) - 1) :=
    by rw [H.mult i μ hb, mul_inv, exp_neg]; ring
  have h3 :
    ‖exp (-(H.Z μ / H.k ^ 2)) - 1‖ ≤ ‖-(H.Z μ / H.k ^ 2)‖ * Real.exp ‖-(H.Z μ / H.k ^ 2)‖ :=
    by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(H.Z μ / H.k ^ 2)) 1
    simpa using this
  rw [e1, norm_mul, hξ, one_mul]
  refine h3.trans ?_
  calc
    _ ≤ K.CZ / H.k ^ 2 * Real.exp K.CZ := by gcongr
    _ = _ := by ring

/-- the data of a step -/
theorem exists_stepData (hS : Slodkowski) (hSch : Near.Schottky) :
    ∃ r : ℝ,
      0 < r ∧
        r ≤ 1 / 2 ∧
          ∀ (K : Consts) (H : Sat K) (φ : ℂ → ℂ) (s₁ : ℂ),
            IsStep K r φ s₁ →
              K.k₁ ≤ H.k →
                ∀ A : ℝ,
                  1 ≤ A →
                    K.a₁ ≤ A →
                      32 * A ≤ H.k →
                        H.Scale (φ 0) A →
                          ∀ π π' : ℤ → ℂ → ℂ,
                            H.Disks (φ 0) π →
                              H.Disks (φ s₁) π' →
                                ∃ w M,
                                  StepData H.k H.nm (fun s => H.ψ (φ s)) w
                                      (fun i s => H.V i (φ s)) s₁ π π' (A / H.k) M ∧
                                    ∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W (φ s) :=
  by
  obtain ⟨r, hr0, hr, hav⟩ := avoid_initial hSch hS
  refine ⟨r, hr0, hr, fun K H φ s₁ hst hk₁ A hA hAa hAk hsc π π' hπ hπ' => ?_⟩
  have hk0 : (0 : ℝ) < H.k := by exact_mod_cast (by have := H.two_le; omega : 0 < H.k)
  have hs₁ : s₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith [hst.1]
  have hz :=
    (hsc π hπ.per hπ.based).2.2.1
      -- it suffices to find the labels and the motion
  suffices h :
    ∃ w M,
      Track H.k H.nm (fun s => H.ψ (φ s)) w (fun i s => H.V i (φ s)) ∧
        (∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W (φ s)) ∧
          Marked w (fun i s => H.V i (φ s)) M ∧
            ∀ s ∈ ball (0 : ℂ) 1,
              ∀ i,
                ∀ u ∈ ball (0 : ℂ) (1 - A / H.k),
                  ∀ l, 1 ≤ l → l ≤ H.k * H.nm → M.H s (π i u) ≠ (f (H.ψ (φ s)))^[l] 0
    by
    obtain ⟨w, M, T, hW, hM, hMa⟩ := h
    refine
      ⟨w, M,
        ⟨T, hst.1,
          ⟨H.two_le, H.nm_pos, fun i => T.a_dyn i 0 zero_D, ?_, hπ.per, fun i => ?_, by
            positivity, ?_, hz⟩,
          fun i => ?_, hπ'.per, hM, hMa⟩,
        hW⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨i + 1, (T.w_dyn i 0 zero_D).symm⟩
    · rw [hW 0 zero_D]; exact hπ.based i
    · rw [div_le_iff₀ hk0]; linarith
    · rw [hW s₁ hs₁]; exact hπ'.based i
  rcases hst.2 with h | rfl
  · obtain ⟨w, T, hW⟩ := H.track h.1 fun s hs => (h.2 s hs).1
    obtain ⟨M, hM, hMa⟩ :=
      H.avoid_step hS h.1 (fun s hs => (h.2 s hs).1) (fun s hs => (h.2 s hs).2) T hW
    exact ⟨w, M, T, hW, hM, fun s hs i u hu l hl hln => hMa s hs _ (hz i u hu) l hl hln⟩
  · have hid : ∀ s ∈ ball (0 : ℂ) 1, s ∈ Dom K := fun s hs =>
      by
      rw [mem_ball_zero_iff] at hs
      exact
        ⟨by linarith [K.c₉_pos], fun h => by rw [h, norm_one] at hs; exact lt_irrefl _ hs⟩
    obtain ⟨w, T, hW⟩ := H.track (φ := fun s => s) differentiableOn_id hid
    obtain ⟨M, hM, hMa⟩ := hav K H hk₁ w T hW
    have hrs : ∀ s ∈ ball (0 : ℂ) 1, ‖(r : ℂ) * s‖ < r := fun s hs =>
      by
      rw [mem_ball_zero_iff] at hs
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le]; nlinarith
    have hrD : ∀ s ∈ ball (0 : ℂ) 1, (r : ℂ) * s ∈ ball (0 : ℂ) 1 := fun s hs => by
      rw [mem_ball_zero_iff]; linarith [hrs s hs]
    have hπ0 : H.Disks 0 π := by simpa using hπ
    refine
      ⟨fun i s => w i (r * s), M.restrict r hr0.le (by linarith),
        T.comp (χ := fun s => (r : ℂ) * s) (by fun_prop) hrD, fun s hs => hW _ (hrD s hs),
        ⟨fun i s hs => ?_, fun i s hs => ?_⟩, fun s hs i u hu l hl hln =>
        hMa A hAa π hπ0.per hπ0.based (by linarith) _ (hrs s hs) i u hu l hl hln⟩
    · simp only [mul_zero]; exact hM.w i _ (hrD s hs)
    · simp only [mul_zero]; exact hM.a i _ (hrD s hs)

/--
**[Jas26b, Lemma 7.2]**. All constants depend only on `K`; the order is `∃ r Q₀ C C', ∀ H, ∀ step,
∀ A₀, …`. The paper has
`L = log(10 p)` with `p ≥ k`; here `L` is any number with `L ≥ log(10 k)`. In (a) the number `ρ`
(the `r` of the paper) serves all
vertices and all marked motions over the step, and all choices of the based disks. -/
theorem lemma_7_2 (hS : Slodkowski) (hSch : Near.Schottky) (hU : Uniformization)
    (hQ : MotionQI) (hMod : MotionModulus) (hD : Displacement) (K : Consts) :
    ∃ r Q₀ C C' : ℝ,
      (0 < r ∧ r ≤ 1 / 2) ∧
        1 ≤ Q₀ ∧
          1 ≤ C ∧
            32 ≤ C' ∧
              ∀ (H : Sat K) (φ : ℂ → ℂ) (s₁ : ℂ),
                IsStep K r φ s₁ →
                  ∀ A₀ L : ℝ,
                    Real.log (10 * H.k) ≤ L →
                      max K.a₁ K.C₅ ≤ A₀ →
                        C' * (L * A₀) ≤ H.k →
                          H.Scale (φ 0) A₀ →
                            (Q₀ * L * A₀ / H.k ≤ 1 / 2 ∧
                                ∃ ρ : ℝ,
                                  Real.exp (-ρ) / C ≤ Q₀ * L * A₀ / H.k ∧
                                    Q₀ * L * A₀ / H.k ≤ C * Real.exp (-ρ) ∧
                                      ∀ M : Motion,
                                        H.MarkedOver φ M →
                                          ∀ π π' : ℤ → ℂ → ℂ,
                                            H.Disks (φ 0) π →
                                              H.Disks (φ s₁) π' →
                                                ∀ (i : ℤ) (h : ℂ → ℂ),
                                                  IsLift (π i) (π' i) (M.H s₁) h →
                                                    ∀ u : ℂ,
                                                      ‖u‖ = 1 - Q₀ * L * A₀ / H.k →
                                                        ρ - C ≤ dD (h u) 0 ∧
                                                          dD (h u) 0 ≤ ρ + C) ∧
                              H.Scale (φ s₁) (C * (L * A₀)) :=
  by
  obtain ⟨C₁, hC₁, h1⟩ := lemma_7_1b hQ hD
  obtain ⟨C, hC, hQ'⟩ := hQ
  have hCZ := K.one_le_CZ
  have hCξ : 1 ≤ K.CZ * Real.exp K.CZ := by
    nlinarith [Real.one_le_exp (x := K.CZ) (by linarith)]
  obtain ⟨Q₀, C', C₂, hQ₀, hC', hQC, hC₂, HM⟩ := exists_moved hC hC₁ hCξ hS hQ' h1 hMod
  obtain ⟨r, hr0, hr, hst⟩ := exists_stepData hS hSch
  set Cb := (4 + 8 * Real.exp (C₁ + C * 2)) * C₂ * Q₀ with hCb
  set Ca := C₁ + Real.log (2 * C₂ ^ 2) with hCa
  have hCa0 : 0 ≤ Ca := by have := Real.log_nonneg (show 1 ≤ 2 * C₂ ^ 2 by nlinarith); positivity
  have hCb0 : 0 < Cb := by positivity
  refine
    ⟨r, Q₀, 1 + Ca + Cb, max C' K.k₁, ⟨hr0, hr⟩, by linarith, by linarith,
      hC'.trans (le_max_left _ _), ?_⟩
  intro H φ s₁ hs A₀ L hL hA hk hsc
  have hA1 : 1 ≤ A₀ := K.one_le_a₁.trans ((le_max_left _ _).trans hA)
  have hAa : K.a₁ ≤ A₀ := (le_max_left _ _).trans hA
  have hk2 : (2 : ℝ) ≤ H.k := by exact_mod_cast H.two_le
  have hk0 : (0 : ℝ) < H.k := by linarith
  have hL1 : 1 ≤ L := by
    refine le_trans ?_ hL
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hLA : 1 ≤ L * A₀ := by nlinarith
  have hkC : C' * (L * A₀) ≤ H.k := le_trans (by gcongr; exact le_max_left _ _) hk
  have hk₁ : K.k₁ ≤ H.k :=
    by
    have h2 : (max C' K.k₁) * 1 ≤ max C' K.k₁ * (L * A₀) := by gcongr
    linarith [le_max_right C' K.k₁]
  have hAk : 32 * A₀ ≤ H.k := by nlinarith
  have hs₁ : s₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith [hs.1]
  have hdom := hs.dom hr0 hr
  have key :
    ∀ π π' : ℤ → ℂ → ℂ,
      H.Disks (φ 0) π →
        H.Disks (φ s₁) π' →
          ∃ w M h g R,
            StepData H.k H.nm (fun s => H.ψ (φ s)) w (fun i s => H.V i (φ s)) s₁ π π'
                (A₀ / H.k) M ∧
              (∀ s ∈ ball (0 : ℂ) 1, Wof w s = H.W (φ s)) ∧
                Moved C C₁ C₂ (A₀ / H.k) (Q₀ * L * A₀ / H.k) R H.k H.nm (fun s => H.ψ (φ s))
                  w (fun i s => H.V i (φ s)) s₁ π π' M h g :=
    fun π π' hπ hπ' =>
    by
    obtain ⟨w, M, D, hW⟩ := hst K H φ s₁ hs hk₁ A₀ hA1 hAa hAk hsc π π' hπ hπ'
    obtain ⟨h, g, R, T⟩ :=
      HM H.k H.nm _ w _ s₁ π π' (A₀ / H.k) M D A₀ L H.ξ⁻¹ hA1 rfl hL H.prim.inv
        (fun i => H.mult_inv (hdom 0 zero_D) i) (hsc π hπ.per hπ.based).2.2.2 hkC
    exact ⟨w, M, h, g, R, D, hW, T⟩
  have hb0 : 0 < Q₀ * L * A₀ / H.k := by positivity
  refine
    ⟨⟨?_, Real.log (1 / (Q₀ * L * A₀ / H.k)), ?_, ?_,
        fun M' hM' π π' hπ hπ' i h' hh' u hu => ?_⟩,
      ?_⟩
  · rw [div_le_iff₀ hk0]; nlinarith
  · rw [one_div, Real.log_inv, neg_neg, Real.exp_log hb0];
    exact div_le_self hb0.le (by linarith)
  · rw [one_div, Real.log_inv, neg_neg, Real.exp_log hb0];
    exact le_mul_of_one_le_left hb0.le (by linarith)
  · obtain ⟨w, M, h, g, R, D, hW, T⟩ := key π π' hπ hπ'
    have h3 := abs_le.1 (partA h1 hC₂ D T (hM'.marked D.T hW) hh' hu)
    constructor <;> linarith [h3.1, h3.2]
  · intro π' hπ'p hπ'
    obtain ⟨π, hπ⟩ := H.exists_disks hU (hdom 0 zero_D)
    obtain ⟨w, M, h, g, R, D, hW, T⟩ := key π π' hπ ⟨hπ'p, hπ'⟩
    obtain ⟨a1, a2, -, a4⟩ := hsc π hπ.per hπ.based
    refine partB hC hS hQ' h1 hC₂ D T a4 a1 a2 ?_
    have e1 :
      (4 + 8 * Real.exp (C₁ + C * 2)) * C₂ * (Q₀ * L * A₀ / H.k) = Cb * (L * A₀) / H.k := by
      rw [hCb]; ring
    rw [e1]; gcongr; linarith

end Sat

/-! ## 13. The parameters, (7.1), and the scale at the center -/

namespace Sat
variable {K : Consts} (H : Sat K)

lemma zero_dom (K : Consts) : (0 : ℂ) ∈ Dom K :=
  ⟨by rw [norm_zero]; linarith [K.c₉_pos], by norm_num⟩

/--
[Jas26b, 7.3], the remark before Lemma 7.2: scale `A_c = max(a₁, C₅)` holds at the center if `k ≥
k₁`
-/
theorem scale_center (hk : K.k₁ ≤ H.k) (hA : 32 * max K.a₁ K.C₅ ≤ H.k) :
    H.Scale 0 (max K.a₁ K.C₅) := by
  intro π hπp hπ
  set A := max K.a₁ K.C₅ with hAdef
  have hAa : K.a₁ ≤ A := le_max_left _ _
  have hA1 : 1 ≤ A := K.one_le_a₁.trans hAa
  have hk2 : (2 : ℝ) ≤ H.k := by exact_mod_cast H.two_le
  have hk0 : (0 : ℝ) < H.k := by linarith
  have hε0 : 0 < A / H.k := by positivity
  have hkε : 1 / (H.k : ℝ) ≤ A / H.k := by gcongr
  have hε : A / H.k ≤ 1 / 32 := by rw [div_le_iff₀ hk0]; linarith
  have hsub : ball (0 : ℂ) (1 - A / H.k) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have hav :
    ∀ i, ∀ u ∈ ball (0 : ℂ) 1, ∀ l, 1 ≤ l → l ≤ H.k * H.nm → π i u ≠ (f (H.ψ 0))^[l] 0 :=
    fun i u hu l _ _ h => (hπ i).maps u hu (by rw [h]; exact H.z_mem_W l)
  refine
    ⟨H.lemma65_inj hk π hπp hπ A hAa, H.lemma65' hk π hπp hπ A hAa, fun i u hu =>
      hav i u (hsub hu), fun i => ?_⟩
      -- the inverse lift on the larger disk `𝔻₁`
  obtain ⟨w, T, hW⟩ :=
    H.track (φ := fun _ => 0) (differentiableOn_const _) fun _ _ => zero_dom K
  have hk32 : (32 : ℝ) ≤ H.k := by linarith
  have cf : Conf H.k H.nm (H.ψ 0) (H.W 0) (fun i => H.V i 0) π (1 / H.k) :=
    by
    refine
      ⟨H.two_le, H.nm_pos, fun i => T.a_dyn i 0 zero_D, ?_, hπp, hπ, by positivity, ?_,
        fun i u hu => hav i u ?_⟩
    · rw [← hW 0 zero_D]; rintro _ ⟨j, rfl⟩; exact ⟨j + 1, (T.w_dyn j 0 zero_D).symm⟩
    · exact one_div_le_one_div_of_le (by norm_num) hk32
    · exact
        ball_subset_ball
          (by
            have : 0 < 1 / (H.k : ℝ) := by positivity
            linarith)
          hu
  obtain ⟨I, hI⟩ := cf.exists_inv i le_rfl
  rw [cf.π_congr (i := i) (j := i - (H.k * H.nm : ℕ)) ⟨-H.k, by push_cast; ring⟩] at hI
  refine
    ⟨I, hI.mono (by linarith), fun u hu =>
      (H.lemma64 π hπp hπ i I hI u (ball_subset_ball (by linarith) hu)).trans ?_⟩
  gcongr; exact le_max_right _ _

/-- [Jas26b, 7.1]: the set `Π(ζ, δ)` -/
noncomputable def Pi (c₈ : ℝ) (ζ : ℂ) (δ : ℝ) : Set ℂ :=
  {μ | ‖μ‖ < 1 ∧ δ / 4 ≤ ‖1 - μ‖} ∪ ball ζ (c₈ * δ ^ 2)

/--
**[Jas26b, (7.1)]**, with the facts about `Π` that are used later. The constant `c₈` depends only
on `K`. The paper has
`1/p ≤ δ`; this is not needed here. -/
theorem eq_7_1 (K : Consts) :
    ∃ c₈ : ℝ,
      0 < c₈ ∧
        c₈ ≤ K.c₉ / 2 ∧
          ∀ (H : Sat K) (ζ : ℂ) (δ : ℝ),
            ‖ζ‖ = 1 →
              0 < δ →
                δ ≤ 1 →
                  δ ≤ ‖1 - ζ‖ →
                    ∀ μ ∈ Pi c₈ ζ δ,
                      ‖μ‖ < 1 + K.c₉ / 2 ∧
                        δ / 4 ≤ ‖1 - μ‖ ∧
                          ∀ i,
                            c₈ * δ ^ 2 / H.k ≤
                              1 - (‖deriv (f (H.ψ μ))^[H.nm] (H.V i μ)‖ ^ H.k)⁻¹ :=
  by
  have h9 := K.c₉_pos; have h9' := K.c₉_le; have hV := K.cV_pos; have hV' := K.cV_le;
  have hZ := K.one_le_CZ
  set c₈ := min (K.c₉ / 2) (min (K.cV * K.c₉ / (4 * (2 * K.CZ + 1))) (K.cV / 64)) with hc₈
  have e1 : c₈ ≤ K.c₉ / 2 := min_le_left _ _
  have e2 : c₈ ≤ K.cV * K.c₉ / (4 * (2 * K.CZ + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have e3 : c₈ ≤ K.cV / 64 := (min_le_right _ _).trans (min_le_right _ _)
  have h8 : 0 < c₈ := by positivity
  refine ⟨c₈, h8, e1, fun H ζ δ hζ hδ hδ1 hζδ μ hμ => ?_⟩
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hδ0 : 0 < δ ^ 2 := by positivity
  have hsq : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ ^ 2 ≤ 2 * (1 - z.re) := fun z hz =>
    by
    have h4 : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]; simp; ring
    rw [h4]; nlinarith [norm_nonneg z]
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → K.cV / 2 * ‖1 - z‖ ^ 2 ≤ (H.Z z).re := fun z hz =>
    by
    refine le_trans ?_ (H.Z_re z hz)
    nlinarith [hsq z hz]
  have h1 : ‖μ‖ < 1 + K.c₉ / 2 ∧ δ / 4 ≤ ‖1 - μ‖ ∧ K.cV * δ ^ 2 / 32 ≤ (H.Z μ).re :=
    by
    rcases hμ with ⟨h1, h2⟩ | h1
    · refine ⟨by linarith, h2, le_trans ?_ (hre μ h1.le)⟩
      have : (δ / 4) ^ 2 ≤ ‖1 - μ‖ ^ 2 := by gcongr
      nlinarith
    · rw [mem_ball_iff_norm] at h1
      have h2 : ‖μ‖ ≤ ‖ζ‖ + ‖μ - ζ‖ := by simpa using norm_add_le ζ (μ - ζ)
      have h3 : ‖1 - ζ‖ ≤ ‖1 - μ‖ + ‖μ - ζ‖ := by simpa using norm_add_le (1 - μ) (μ - ζ)
      have h4 : c₈ * δ ^ 2 ≤ c₈ := by nlinarith
      have h5 : c₈ * δ ^ 2 ≤ δ / 4 := by nlinarith
      refine ⟨by linarith, by linarith, ?_⟩
      have hsub : ball ζ K.c₉ ⊆ ball 0 (1 + K.c₉) :=
        ball_subset_ball' (by rw [dist_zero_right, hζ]; linarith)
      have h6 :=
        dist_le_div_mul_dist_of_mapsTo_ball (f := H.Z) (c := ζ) (R₁ := K.c₉) (R₂ :=
          2 * K.CZ + 1) (H.Z_diff.mono hsub)
          (fun z hz => by
            rw [mem_closedBall_iff_norm]
            linarith [norm_sub_le (H.Z z) (H.Z ζ), H.Z_le z (hsub hz),
              H.Z_le ζ (hsub (mem_ball_self h9))])
          (z := μ) (by rw [mem_ball_iff_norm]; linarith)
      rw [dist_eq_norm, dist_eq_norm] at h6
      have h7 : ‖H.Z μ - H.Z ζ‖ ≤ K.cV * δ ^ 2 / 4 :=
        by
        refine h6.trans ?_
        calc
          _ ≤ (2 * K.CZ + 1) / K.c₉ * (K.cV * K.c₉ / (4 * (2 * K.CZ + 1)) * δ ^ 2) := by
            gcongr; exact h1.le.trans (by gcongr)
          _ = _ := by field_simp
      have h8' := (abs_le.1 ((abs_re_le_norm (H.Z μ - H.Z ζ)).trans h7)).1
      rw [sub_re] at h8'
      have h9'' := hre ζ hζ.le
      have h10 : δ ^ 2 ≤ ‖1 - ζ‖ ^ 2 := by gcongr
      nlinarith
  refine ⟨h1.1, h1.2.1, fun i => ?_⟩
  have hb : μ ∈ ball (0 : ℂ) (1 + K.c₉) := by rw [mem_ball_zero_iff]; linarith [h1.1]
  have hk2 : (2 : ℝ) ≤ H.k := by exact_mod_cast H.two_le
  have hk0 : (0 : ℝ) < H.k := by linarith
  have hm :
    (‖deriv (f (H.ψ μ))^[H.nm] (H.V i μ)‖ ^ H.k)⁻¹ = Real.exp (-((H.Z μ).re / H.k)) :=
    by
    rw [H.mult i μ hb, norm_mul, H.prim.norm'_eq_one (by have := H.two_le; omega), one_mul,
      norm_exp, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 2
    have : (H.Z μ / (H.k : ℂ) ^ 2).re = (H.Z μ).re / (H.k : ℝ) ^ 2 := by
      rw [show ((H.k : ℂ) ^ 2) = (((H.k : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]
    rw [this]; field_simp
  set x := K.cV * δ ^ 2 / 32 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx]; nlinarith
  have hy1 : x / H.k ≤ 1 := by rw [div_le_one hk0]; linarith
  have hy0 : 0 < x / H.k := by positivity
  have h2 : Real.exp (-((H.Z μ).re / H.k)) ≤ Real.exp (-(x / H.k)) := by
    apply Real.exp_le_exp.2; apply neg_le_neg; gcongr; exact h1.2.2
  have h3 : Real.exp (-(x / H.k)) ≤ 1 - x / H.k / 2 :=
    by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have h4 : c₈ * δ ^ 2 / H.k ≤ x / H.k / 2 :=
    by
    rw [div_div, mul_comm (H.k : ℝ) 2, ← div_div]
    gcongr
    rw [hx]; nlinarith
  rw [hm]; linarith

end Sat

/-! ## 14. The number of steps -/

/-- `μ` is reached from `0` by `N` steps -/
inductive Steps (K : Consts) (r : ℝ) : ℕ → ℂ → Prop
  | zero : Steps K r 0 0
  |
  succ {N : ℕ} {φ : ℂ → ℂ} {s₁ : ℂ} :
    Steps K r N (φ 0) → IsStep K r φ s₁ → Steps K r (N + 1) (φ s₁)

/-- the domain `Ω₀` -/
def Om (K : Consts) : Set ℂ := {μ | ‖μ‖ < 1 + K.c₉ ∧ μ ≠ 0 ∧ μ ≠ 1}

lemma Om_eq (K : Consts) : Om K = ball 0 (1 + K.c₉) \ (({0, 1} : Finset ℂ) : Set ℂ) := by
  ext μ; simp [Om]

lemma isOpen_Om (K : Consts) : IsOpen (Om K) := by
  rw [Om_eq]; exact isOpen_ball.sdiff (Finset.finite_toSet _).isClosed

lemma Steps.disk {K : Consts} {r : ℝ} {N : ℕ} {x y : ℂ} {ρ : ℝ} (h : Steps K r N x)
    (hρ : 0 < ρ) (hb : ball x ρ ⊆ Om K) (hy : ‖y - x‖ ≤ ρ / 2) : Steps K r (N + 1) y :=
  by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have h1 : IsStep K r (fun s => x + ρ * s) ((y - x) / ρ) :=
    by
    refine ⟨?_, Or.inl ⟨by fun_prop, fun s hs => ?_⟩⟩
    · rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]; linarith
    · have h2 : x + ρ * s ∈ Om K :=
        hb
          (by
            rw [mem_ball_zero_iff] at hs
            rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
              Real.norm_of_nonneg hρ.le];
            nlinarith)
      exact ⟨⟨h2.1, h2.2.2⟩, h2.2.1⟩
  have h2 := Steps.succ (φ := fun s => x + ρ * s) (N := N) (by simpa using h) h1
  have h3 : x + ρ * ((y - x) / ρ) = y := by rw [mul_div_cancel₀ _ hρc]; ring
  simpa only [h3] using h2

lemma Steps.initial {K : Consts} {r : ℝ} (hr : 0 < r) {μ : ℂ} (h : ‖μ‖ ≤ r / 2) :
    Steps K r 1 μ :=
  by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : IsStep K r (fun s => (r : ℂ) * s) (μ / r) :=
    by
    refine ⟨?_, Or.inr rfl⟩
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]; linarith
  have h2 := Steps.succ (φ := fun s => (r : ℂ) * s) (N := 0) (by simpa using Steps.zero) h1
  simpa only [mul_div_cancel₀ _ hrc] using h2

/-- every parameter of `Ω₀` is reached -/
lemma exists_steps {K : Consts} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∀ μ ∈ Om K, ∃ N, Steps K r N μ :=
  by
  have h9 := K.c₉_pos
  have hconn : IsPreconnected (Om K) := by rw [Om_eq]; exact (isConnected_ball_diff _ (by
      linarith)).isPreconnected
  set U := {μ ∈ Om K | ∃ N, Steps K r N μ} with hU
  have hball : ∀ x ∈ Om K, ∃ ρ > 0, ball x ρ ⊆ Om K := fun x hx =>
    Metric.isOpen_iff.1 (isOpen_Om K) x hx
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, N, hN⟩
    obtain ⟨ρ, hρ, hb⟩ := hball x hx
    refine
      ⟨ρ / 2, by positivity, fun y hy =>
        ⟨hb (ball_subset_ball (by linarith) hy), N + 1, hN.disk hρ hb ?_⟩⟩
    exact (mem_ball_iff_norm.1 hy).le
  have h0 : ((r / 2 : ℝ) : ℂ) ∈ U :=
    by
    have hn : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    refine
      ⟨⟨by rw [hn]; linarith, by exact_mod_cast (by positivity : r / 2 ≠ 0), fun h => ?_⟩,
        1, Steps.initial hr hn.le⟩
    rw [h, norm_one] at hn; linarith
  have hcl : closure U ∩ Om K ⊆ U := by
    rintro x ⟨hxc, hx⟩
    obtain ⟨ρ, hρ, hb⟩ := hball x hx
    obtain ⟨y, ⟨hy, N, hN⟩, hxy⟩ := Metric.mem_closure_iff.1 hxc (ρ / 4) (by positivity)
    rw [dist_eq_norm] at hxy
    refine
      ⟨hx, N + 1, hN.disk (ρ := ρ / 2) (by positivity) (fun z hz => hb ?_) (by linarith)⟩
    rw [mem_ball_iff_norm] at hz ⊢
    have := norm_add_le (z - y) (y - x)
    rw [sub_add_sub_cancel, norm_sub_rev y x] at this; linarith
  intro μ hμ
  exact (hconn.subset_of_closure_inter_subset hUo ⟨_, h0.1, h0⟩ hcl hμ).2

/-- the bounded part of the parameters is reached by a bounded number of steps -/
lemma steps_compact {K : Consts} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) {S : Set ℂ}
    (hS : IsCompact S) (hSO : S ⊆ Om K) : ∃ N₀ : ℕ, ∀ μ ∈ S, ∃ N ≤ N₀, Steps K r N μ :=
  by
  refine
    hS.induction_on (p := fun S => ∃ N₀ : ℕ, ∀ μ ∈ S, ∃ N ≤ N₀, Steps K r N μ)
      ⟨0, fun μ h => absurd h (notMem_empty _)⟩
      (fun s t hst ⟨N₀, h⟩ => ⟨N₀, fun μ hμ => h μ (hst hμ)⟩)
      (fun s t ⟨N₀, h⟩ ⟨N₁, h'⟩ => ⟨max N₀ N₁, ?_⟩) fun x hx => ?_
  · rintro μ (hμ | hμ)
    · obtain ⟨N, a, b⟩ := h μ hμ; exact ⟨N, a.trans (le_max_left _ _), b⟩
    · obtain ⟨N, a, b⟩ := h' μ hμ; exact ⟨N, a.trans (le_max_right _ _), b⟩
  · obtain ⟨N, hN⟩ := exists_steps hr hr1 x (hSO hx)
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (isOpen_Om K) x (hSO hx)
    exact
      ⟨ball x (ρ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), N + 1,
        fun y hy => ⟨N + 1, le_rfl, hN.disk hρ hb (mem_ball_iff_norm.1 hy).le⟩⟩

/--
**The number of steps**, proof of [Jas26b, Lemma 7.3]. The constant `N₀` depends only on `K` and
`r`.
-/
theorem number_of_steps (K : Consts) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∃ N₀ : ℕ,
      ∀ δ L : ℝ,
        0 < δ →
          1 ≤ L →
            Real.log (1 / δ) ≤ L →
              ∀ μ : ℂ,
                ‖μ‖ ≤ 1 + K.c₉ / 2 →
                  δ / 4 ≤ ‖1 - μ‖ →
                    ∃ N : ℕ, (N : ℝ) ≤ N₀ + 3 * Real.log L ∧ Steps K r N μ :=
  by
  have h9 := K.c₉_pos; have h9' := K.c₉_le
  set S : Set ℂ := {μ | ‖μ‖ ≤ 1 + K.c₉ / 2 ∧ r / 2 ≤ ‖μ‖ ∧ K.c₉ / 4 ≤ ‖μ - 1‖} with hSdef
  have hS : IsCompact S :=
    by
    refine
      (isCompact_closedBall (0 : ℂ) (1 + K.c₉ / 2)).of_isClosed_subset ?_ fun μ hμ => by
        simpa using hμ.1
    exact
      (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  obtain ⟨N₀, hN₀⟩ :=
    steps_compact (K := K) hr hr1 hS fun μ hμ =>
      by
      refine ⟨by linarith [hμ.1], fun h => ?_, fun h => ?_⟩
      · have := hμ.2.1; rw [h, norm_zero] at this; linarith
      · have := hμ.2.2; rw [h, sub_self, norm_zero] at this; linarith
  have h1p : ∀ μ : ℂ, ‖μ - 1‖ ≤ K.c₉ / 2 → ‖μ‖ ≤ 1 + K.c₉ / 2 ∧ r / 2 ≤ ‖μ‖ := fun μ hμ =>
    by
    have a1 : ‖μ‖ ≤ 1 + ‖μ - 1‖ := by simpa using norm_add_le 1 (μ - 1)
    have a2 : 1 ≤ ‖μ‖ + ‖μ - 1‖ := by simpa using norm_sub_le μ (μ - 1)
    constructor <;> linarith
  have hlog4 : 1 ≤ Real.log 4 := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith
      [Real.exp_one_lt_d9]
      -- near `1` each step multiplies the depth by `3 / 2`
  have hnear :
    ∀ (n : ℕ) (μ : ℂ),
      0 < ‖μ - 1‖ →
        ‖μ - 1‖ ≤ K.c₉ / 2 →
          Real.log (K.c₉ / ‖μ - 1‖) ≤ (3 / 2) ^ n * Real.log 4 →
            ∃ N ≤ N₀ + n, Steps K r N μ :=
    fun n => by
    induction n with
    | zero =>
      intro μ h0 h1 h2
      refine hN₀ μ ⟨(h1p μ h1).1, (h1p μ h1).2, ?_⟩
      rw [pow_zero, one_mul, Real.log_le_log_iff (by positivity) (by norm_num),
        div_le_iff₀ h0] at h2
      linarith
    | succ n ih =>
      intro μ h0 h1 h2
      rcases le_or_gt (K.c₉ / 4) ‖μ - 1‖ with h3 | h3
      · obtain ⟨N, a, b⟩ := hN₀ μ ⟨(h1p μ h1).1, (h1p μ h1).2, h3⟩
        exact ⟨N, by omega, b⟩
      set D := Real.log (K.c₉ / ‖μ - 1‖) with hD
      have hDe : D = Real.log K.c₉ - Real.log ‖μ - 1‖ := Real.log_div h9.ne' h0.ne'
      have hD4 : Real.log 4 < D := by
        apply Real.log_lt_log (by norm_num)
        rw [lt_div_iff₀ h0]
        linarith
      set ℓ : ℂ := log (μ - 1) + (D / 3 : ℝ) with hℓ
      have hμ1 : μ - 1 ≠ 0 := norm_pos_iff.1 h0
      set φ : ℂ → ℂ := fun s => 1 + exp (ℓ + (2 * D / 3 : ℝ) * s) with hφ
      have hφn : ∀ s, ‖φ s - 1‖ = K.c₉ * Real.exp (2 * D / 3 * (s.re - 1)) := fun s =>
        by
        simp only [hφ, add_sub_cancel_left, norm_exp]
        have : (ℓ + (2 * D / 3 : ℝ) * s).re = Real.log K.c₉ + 2 * D / 3 * (s.re - 1) := by
          rw [add_re, re_ofReal_mul, hℓ, add_re, log_re, ofReal_re]; linarith
        rw [this, Real.exp_add, Real.exp_log h9]
      have hφ0 : ‖φ 0 - 1‖ = K.c₉ * Real.exp (-(2 * D / 3)) := by rw [hφn]; simp
      have hs1 : φ (-(1 / 2)) = μ :=
        by
        have : ℓ + (2 * D / 3 : ℝ) * (-(1 / 2) : ℂ) = log (μ - 1) := by
          rw [hℓ]; push_cast
          ring
        simp only [hφ, this, exp_log hμ1]; ring
      have hst : IsStep K r φ (-(1 / 2)) :=
        by
        refine
          ⟨by rw [norm_neg]; norm_num, Or.inl ⟨by simp only [hφ]; fun_prop, fun s hs => ?_⟩⟩
        have h4 : s.re < 1 :=
          (le_abs_self _).trans_lt ((abs_re_le_norm s).trans_lt (mem_ball_zero_iff.1 hs))
        have h5 : ‖φ s - 1‖ < K.c₉ := by
          rw [hφn]
          have : Real.exp (2 * D / 3 * (s.re - 1)) < 1 := by
            rw [Real.exp_lt_one_iff]
            nlinarith
          nlinarith
        have h6 : φ s ≠ 1 := fun h =>
          exp_ne_zero (ℓ + (2 * D / 3 : ℝ) * s) (by simp [hφ] at h)
        have a1 : ‖φ s‖ ≤ 1 + ‖φ s - 1‖ := by simpa using norm_add_le 1 (φ s - 1)
        exact
          ⟨⟨by linarith, h6⟩, fun h => by
            rw [h, zero_sub, norm_neg, norm_one] at h5
            linarith⟩
      have hh : Real.exp (-(2 * D / 3)) ≤ 1 / 2 :=
        by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h5 : Real.log 2 ≤ 2 * D / 3 :=
          by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
        have := (Real.log_le_iff_le_exp (by norm_num)).1 h5
        norm_num; linarith
      obtain ⟨N, a, b⟩ :=
        ih (φ 0) (by rw [hφ0]; positivity) (by rw [hφ0]; nlinarith)
          (by
            rw [hφ0, ← div_div, div_self h9.ne', one_div, Real.log_inv, Real.log_exp,
              neg_neg]
            rw [pow_succ] at h2; linarith)
      exact ⟨N + 1, by omega, hs1 ▸ b.succ hst⟩
  refine ⟨N₀ + 2, fun δ L hδ hL hδL μ hμ hμδ => ?_⟩
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  push_cast
  rcases le_or_gt ‖μ‖ (r / 2) with h1 | h1
  · exact ⟨1, by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N₀], Steps.initial hr h1⟩
  rcases le_or_gt (K.c₉ / 4) ‖μ - 1‖ with h3 | h3
  · obtain ⟨N, a, b⟩ := hN₀ μ ⟨hμ, h1.le, h3⟩
    have : (N : ℝ) ≤ N₀ := by exact_mod_cast a
    exact ⟨N, by linarith, b⟩
  rw [norm_sub_rev] at hμδ
  have h0 : 0 < ‖μ - 1‖ := by linarith
  set n := ⌈3 * Real.log L⌉₊ with hn
  have hn1 : (n : ℝ) < 3 * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨N, a, b⟩ :=
    hnear n μ h0 (by linarith)
      (by
        have h4 : Real.log (K.c₉ / ‖μ - 1‖) ≤ Real.log (1 / δ) := by
          apply Real.log_le_log (by positivity); rw [div_le_div_iff₀ h0 hδ]; nlinarith
        have h5 : L ≤ (3 / 2) ^ n :=
          by
          have h6 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) :=
            by
            rw [Real.le_log_iff_exp_le (by norm_num)]
            have h7 : Real.exp (1 / 3) ^ 3 ≤ (3 / 2) ^ 3 := by
              rw [← Real.exp_natCast_mul]
              norm_num
              linarith [Real.exp_one_lt_d9]
            exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7
          rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow]
          have := Nat.le_ceil (3 * Real.log L)
          nlinarith
        calc
          _ ≤ L := h4.trans hδL
          _ ≤ (3 / 2) ^ n := h5
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog4)
  have : (N : ℝ) ≤ N₀ + n := by exact_mod_cast a
  exact ⟨N, by linarith, b⟩

/-! ## 15. Images of circles, for (7.4) -/

/-- points on one radius -/
lemma dD_ray {e : ℂ} (he : ‖e‖ = 1) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s < 1) :
    dD (s * e) (t * e) = dD (s * e) 0 - dD (t * e) 0 :=
  by
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * e‖ = x := fun x hx => by
    rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hx]
  have hs0 := ht.trans hts
  have hst : 0 < 1 - s * t := by nlinarith
  have h1 : ‖φ (t * e) (s * e)‖ = (s - t) / (1 - s * t) :=
    by
    have e1 : (s : ℂ) * e - t * e = ((s - t : ℝ) : ℂ) * e := by push_cast; ring
    have e2 : 1 - conj ((t : ℂ) * e) * (s * e) = ((1 - s * t : ℝ) : ℂ) :=
      by
      have : conj e * e = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, he]; norm_num
      rw [map_mul, conj_ofReal]; push_cast; linear_combination (-(t : ℂ) * s) * this
    rw [φ, e1, e2, norm_div, hn _ (by linarith), norm_real, Real.norm_of_nonneg hst.le]
  rw [dD_zero, dD_zero, E, E, hn s hs0, hn t ht, ←
    Real.log_div (by apply ne_of_gt; apply div_pos <;> linarith)
      (by apply ne_of_gt; apply div_pos <;> linarith),
    dD, h1]
  congr 1
  have h2 : 1 - s ≠ 0 := by linarith
  have h3 : 1 - t ≠ 0 := by linarith
  have h4 : 1 + t ≠ 0 := by linarith
  have h5 : 1 - s * t - (s - t) ≠ 0 :=
    by
    have : 0 < (1 - s) * (1 + t) := by apply mul_pos <;> linarith
    apply ne_of_gt; linarith
  have h6 := hst.ne'
  rw [show 1 + (s - t) / (1 - s * t) = (1 - s * t + (s - t)) / (1 - s * t) by field_simp,
    show 1 - (s - t) / (1 - s * t) = (1 - s * t - (s - t)) / (1 - s * t) by field_simp,
    div_div_div_cancel_right₀ h6, div_div_div_eq, div_eq_div_iff h5 (mul_ne_zero h2 h4)]
  ring

lemma dD_ray_le {e : ℂ} (he : ‖e‖ = 1) {s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ht1 : t < 1)
    (hs1 : s < 1) : dD (s * e) (t * e) ≤ |dD (s * e) 0 - dD (t * e) 0| :=
  by
  rcases le_total t s with h | h
  · rw [dD_ray he ht h hs1]; exact le_abs_self _
  · rw [dD_comm, dD_ray he hs h ht1, abs_sub_comm]; exact le_abs_self _

lemma ray_ivt {F : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1)) (h0 : F 0 = 0) {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) 1) {c : ℝ} (hc : 0 ≤ c) (hcv : c ≤ ‖F v‖) :
    ∃ t ∈ Icc (0 : ℝ) 1, ‖F (t * v)‖ = c :=
  by
  have h1 : ContinuousOn (fun t : ℝ => ‖F (t * v)‖) (Icc 0 1) :=
    by
    refine (hF.comp (f := fun t : ℝ => (t : ℂ) * v) (by fun_prop) fun t ht => ?_).norm
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1];
    nlinarith [ht.2, ht.1, norm_nonneg v]
  exact intermediate_value_Icc zero_le_one h1 ⟨by simpa [h0] using hc, by simpa using hcv⟩

/--
**(7.4)**, the hyperbolic part: a circle `|u| = 1 - α` and its image are compared with the circle
`|u| = 1 - b` along radii. The
constant depends only on `q` and `C`. -/
lemma circle_compare (q : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ,
      1 ≤ K ∧
        ∀ (h g : ℂ → ℂ) (b ρ : ℝ),
          ContinuousOn g (ball 0 1) →
            (∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1) →
              (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1) →
                (∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) →
                  (∀ u ∈ ball (0 : ℂ) 1, h (g u) = u) →
                    h 0 = 0 →
                      g 0 = 0 →
                        (∀ u ∈ ball (0 : ℂ) 1,
                            ∀ v ∈ ball (0 : ℂ) 1,
                              dD (h u) (h v) ≤ q * (1 + dD u v) ∧
                                dD u v ≤ q * (1 + dD (h u) (h v))) →
                          0 < b →
                            b ≤ 1 / 2 →
                              Real.exp (-ρ) / C ≤ b →
                                b ≤ C * Real.exp (-ρ) →
                                  (∀ u : ℂ,
                                      ‖u‖ = 1 - b →
                                        ρ - C ≤ dD (h u) 0 ∧ dD (h u) 0 ≤ ρ + C) →
                                    ∀ α : ℝ,
                                      0 < α →
                                        α < 1 →
                                          ∀ u ∈ ball (0 : ℂ) 1,
                                            (‖u‖ = 1 - α →
                                                1 - ‖h u‖ ≤
                                                  K * b *
                                                    Real.exp (q * |Real.log (b / α)|)) ∧
                                              (‖h u‖ = 1 - α →
                                                1 - ‖u‖ ≤
                                                  K * b *
                                                    Real.exp (q * |Real.log (b / α)|)) :=
  by
  have hlC := Real.log_nonneg hC
  set D₀ := 1 + C + Real.log C with hD₀
  set K := 2 * C ^ 2 * Real.exp (C + q * (1 + D₀)) with hK
  have hK1 : 1 ≤ K :=
    by
    have : 1 ≤ Real.exp (C + q * (1 + D₀)) := Real.one_le_exp (by positivity)
    nlinarith
  refine
    ⟨K, hK1, fun h g b ρ hgc hhm hgm hgh hhg h0 hg0 hq hb hb2 hρ1 hρ2 hcirc α hα hα1 u hu =>
      ?_⟩
  have hC0 : 0 < C := by linarith
  have hzD : ‖(0 : ℂ)‖ < 1 := by
    simp
      -- the logarithms
  have l1 : -ρ ≤ Real.log C + Real.log b :=
    by
    rw [div_le_iff₀ hC0] at hρ1
    have := Real.log_le_log (Real.exp_pos _) hρ1
    rwa [Real.log_exp, Real.log_mul hb.ne' hC0.ne', add_comm] at this
  have l2 : Real.log b ≤ Real.log C - ρ :=
    by
    have := Real.log_le_log hb hρ2
    rwa [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have l3 : Real.log (b / α) = Real.log b - Real.log α := Real.log_div hb.ne' hα.ne'
  set X := |Real.log (b / α)| with hX
  have x1 : Real.log b - Real.log α ≤ X := l3 ▸ le_abs_self _
  have x2 : -(Real.log b - Real.log α) ≤ X := l3 ▸ neg_le_abs _
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_two_lt_d9]
      -- distances from the origin
  have o1 :
    ∀ (y : ℂ) (β : ℝ),
      0 < β → ‖y‖ = 1 - β → -Real.log β ≤ dD y 0 ∧ dD y 0 ≤ -Real.log β + 1 :=
    fun y β hβ hy => by
    have h1 := dD_zero_bounds (u := y) (by linarith)
    rw [hy, sub_sub_cancel, one_div, Real.log_inv, Real.log_div two_ne_zero hβ.ne'] at h1
    constructor <;>
      linarith [h1.1, h1.2]
        -- the conclusion from a lower bound of the distance
  have o2 :
    ∀ y : ℂ,
      ‖y‖ < 1 →
        ρ - (C + Real.log C) - q * (1 + (D₀ + X)) ≤ dD y 0 →
          1 - ‖y‖ ≤ K * b * Real.exp (q * X) :=
    fun y hy hd => by
    have h1 := hd.trans (dD_zero_bounds hy).2
    have hp : 0 < 1 - ‖y‖ := by linarith
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hp] at h1
    have e1 :
      Real.exp (ρ - (C + Real.log C) - q * (1 + (D₀ + X))) *
          (Real.exp (Real.log C) * Real.exp (C + q * (1 + D₀)) * Real.exp (q * X) *
            Real.exp (-ρ)) =
        1 :=
      by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        Real.exp_eq_one_iff];
      ring
    rw [Real.exp_log hC0] at e1
    set P := C * Real.exp (C + q * (1 + D₀)) * Real.exp (q * X) * Real.exp (-ρ) with hP
    have hP0 : 0 < P := by positivity
    have h2 : 1 - ‖y‖ ≤ 2 * P := by
      calc
        1 - ‖y‖ = Real.exp (ρ - (C + Real.log C) - q * (1 + (D₀ + X))) * (1 - ‖y‖) * P := by
          linear_combination (-(1 - ‖y‖)) * e1
        _ ≤ 2 * P := by gcongr
    refine h2.trans ?_
    have h3 : Real.exp (-ρ) ≤ b * C := by rwa [div_le_iff₀ hC0] at hρ1
    calc
      2 * P ≤ 2 * (C * Real.exp (C + q * (1 + D₀)) * Real.exp (q * X) * (b * C)) := by
        rw [hP]; gcongr
      _ = K * b * Real.exp (q * X) := by rw [hK]; ring
  have hu1 := mem_D.1 hu
  constructor
  · intro hun
    have hu0 : 0 < ‖u‖ := by linarith
    set e : ℂ := u / ‖u‖ with he
    have hne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hen : ‖e‖ = 1 := by rw [he, norm_div, norm_real, norm_norm, div_self hu0.ne']
    have hue : ((1 - α : ℝ) : ℂ) * e = u := by rw [← hun, he, mul_div_cancel₀ _ hne]
    set y : ℂ := ((1 - b : ℝ) : ℂ) * e with hy
    have hyn : ‖y‖ = 1 - b := by
      rw [hy, norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    have hyD : y ∈ ball (0 : ℂ) 1 := mem_D.2 (by linarith)
    have d1 : dD u y ≤ D₀ + X :=
      by
      have :=
        dD_ray_le hen (s := 1 - α) (t := 1 - b) (by linarith) (by linarith) (by linarith)
          (by linarith)
      rw [hue, ← hy] at this
      refine this.trans (abs_le.2 ?_)
      have a1 := o1 u α hα hun; have a2 := o1 y b hb hyn
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have d2 : dD (h u) (h y) ≤ q * (1 + (D₀ + X)) := (hq u hu y hyD).1.trans (by gcongr)
    have d3 := dD_tri (mem_D.1 (hhm y hyD)) (mem_D.1 (hhm u hu)) hzD
    rw [dD_comm (h y) (h u)] at d3
    exact o2 _ (mem_D.1 (hhm u hu)) (by linarith [(hcirc y hyn).1])
  · intro hun
    have hu0 : 0 < ‖h u‖ := by linarith
    set e : ℂ := h u / ‖h u‖ with he
    have hne : (‖h u‖ : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hen : ‖e‖ = 1 := by rw [he, norm_div, norm_real, norm_norm, div_self hu0.ne']
    have hue : ((1 - α : ℝ) : ℂ) * e = h u := by rw [← hun, he, mul_div_cancel₀ _ hne]
    have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * e‖ = x := fun x hx => by
      rw [norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg hx]
        -- a point of the image circle on the radius through `h u`
    obtain ⟨t, ht0, ht1, htn⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ‖g (t * e)‖ = 1 - b :=
      by
      set β := Real.exp (-(q * (1 + (-Real.log b + 1)) + 1)) with hβ
      have hlb : Real.log b ≤ 0 := Real.log_nonpos hb.le (by linarith)
      have hβ0 : 0 < β := Real.exp_pos _
      have hq0 : (0 : ℝ) ≤ q * (1 + (-Real.log b + 1)) := by
        apply mul_nonneg (Nat.cast_nonneg q); linarith
      have hβ1 : β < 1 := by rw [hβ, Real.exp_lt_one_iff]; linarith
      have hvn := hn (1 - β) (by linarith)
      have hvD : ((1 - β : ℝ) : ℂ) * e ∈ ball (0 : ℂ) 1 := mem_D.2 (by rw [hvn]; linarith)
      have h2 : 1 - b ≤ ‖g (((1 - β : ℝ) : ℂ) * e)‖ :=
        by
        by_contra! hcon
        have h3 := (hq _ (hgm _ hvD) 0 zero_D).1
        rw [hhg _ hvD, h0] at h3
        have h4 := (o1 _ β hβ0 hvn).1
        rw [hβ, Real.log_exp] at h4
        have h5 : dD (g (((1 - β : ℝ) : ℂ) * e)) 0 ≤ -Real.log b + 1 :=
          by
          refine (dD_zero_bounds (mem_D.1 (hgm _ hvD))).2.trans ?_
          have : Real.log (2 / (1 - ‖g (((1 - β : ℝ) : ℂ) * e)‖)) ≤ Real.log (2 / b) :=
            Real.log_le_log (div_pos two_pos (by linarith [mem_D.1 (hgm _ hvD)]))
              (by gcongr; linarith)
          rw [Real.log_div two_ne_zero hb.ne'] at this; linarith
        have h6 :
          (q : ℝ) * (1 + dD (g (((1 - β : ℝ) : ℂ) * e)) 0) ≤ q * (1 + (-Real.log b + 1)) :=
          by gcongr
        linarith
      obtain ⟨t, ht, htn⟩ := ray_ivt hgc hg0 hvD (by linarith) h2
      refine ⟨t * (1 - β), mul_nonneg ht.1 (by linarith), by nlinarith [ht.1, ht.2], ?_⟩
      rw [← htn]; congr 2; push_cast; ring
    set y := g (t * e) with hy
    have hvn := hn t ht0
    have hvD : (t : ℂ) * e ∈ ball (0 : ℂ) 1 := mem_D.2 (by rw [hvn]; exact ht1)
    have hyD : y ∈ ball (0 : ℂ) 1 := hgm _ hvD
    have hhy : h y = t * e := hhg _ hvD
    have d1 : dD (h u) (h y) ≤ D₀ + X :=
      by
      have := dD_ray_le hen (s := 1 - α) (t := t) ht0 (by linarith) ht1 (by linarith)
      rw [hue, ← hhy] at this
      refine this.trans (abs_le.2 ?_)
      have a1 := o1 (h u) α hα hun; have a2 := hcirc y htn
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have d2 : dD u y ≤ q * (1 + (D₀ + X)) := (hq u hu y hyD).2.trans (by gcongr)
    have d3 := dD_tri (mem_D.1 hyD) hu1 hzD
    rw [dD_comm y u] at d3
    exact o2 _ hu1 (by linarith [(o1 y b hb htn).1])

/-- **(7.4)** from the comparison of circles, by connectedness -/
lemma inclusions {h g : ℂ → ℂ} (hhc : ContinuousOn h (ball 0 1))
    (hgc : ContinuousOn g (ball 0 1)) (hhm : ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1)
    (hgm : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1)
    (hgh : ∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) (hhg : ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u)
    (h0 : h 0 = 0) (hg0 : g 0 = 0) {α α' : ℝ} (hα : 0 < α) (hαα : α ≤ α')
    (H :
      α < 1 →
        ∀ u ∈ ball (0 : ℂ) 1,
          (‖u‖ = 1 - α → 1 - ‖h u‖ ≤ α') ∧ (‖h u‖ = 1 - α → 1 - ‖u‖ ≤ α')) :
    MapsTo h (ball 0 (1 - α')) (ball 0 (1 - α)) ∧
      ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) (1 - α') → u ∈ ball (0 : ℂ) (1 - α) :=
  by
  have hsm :
    ∀ {v : ℂ} {t : ℝ}, v ∈ ball (0 : ℂ) 1 → t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) * v‖ ≤ ‖v‖ :=
    fun {v t} _ ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  constructor
  · intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    by_contra! hcon
    have hα1 : α < 1 := by linarith [norm_nonneg u]
    have huD : u ∈ ball (0 : ℂ) 1 := mem_D.2 (by linarith)
    obtain ⟨t, ht, htn⟩ := ray_ivt hhc h0 huD (by linarith) hcon
    have h1 := hsm huD ht
    have := (H hα1 _ (mem_D.2 (h1.trans_lt (mem_D.1 huD)))).2 htn
    linarith
  · intro u huD hu
    rw [mem_ball_zero_iff] at hu ⊢
    by_contra! hcon
    have hα1 : α < 1 := by linarith [norm_nonneg (h u)]
    have hvD := hhm u huD
    obtain ⟨t, ht, htn⟩ :=
      ray_ivt hgc hg0 hvD (c := 1 - α) (by linarith) (by rw [hgh u huD]; exact hcon)
    have h1 := hsm hvD ht
    have htD : (t : ℂ) * h u ∈ ball (0 : ℂ) 1 := mem_D.2 (h1.trans_lt (mem_D.1 hvD))
    have := (H hα1 _ (hgm _ htD)).1 htn
    rw [hhg _ htD] at this
    linarith

/-! ## 16. Lemma 7.3 -/

/--
the growth of the scale: `A (C L)^N L ≤ B^M` for `N ≤ N₀ + 3 log L` and `B = exp √L`, with `M`
independent of `L`
-/
lemma growth (N₀ : ℕ) {C A : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ M : ℕ,
      ∀ L : ℝ,
        1 ≤ L →
          ∀ N : ℕ, (N : ℝ) ≤ N₀ + 3 * Real.log L → (C * L) ^ N * A * L ≤ Real.exp √L ^ M :=
  by
  have hc := Real.log_nonneg hC
  have ha := Real.log_nonneg hA
  obtain ⟨M, hM⟩ :=
    exists_nat_ge ((N₀ : ℝ) * Real.log C + 6 * Real.log C + 2 * N₀ + 48 + Real.log A + 2)
  refine ⟨M, fun L hL N hN => ?_⟩
  have hL0 : 0 < L := by linarith
  set ℓ := Real.log L with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hL
  set s := √L with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hL
  have hss : s * s = L := Real.mul_self_sqrt hL0.le
  have h1 : ℓ ≤ 2 * s :=
    by
    have : ℓ = 2 * Real.log s := by
      rw [hℓ, ← hss, Real.log_mul (by positivity) (by positivity)]; ring
    linarith [Real.log_le_sub_one_of_pos (show 0 < s by linarith)]
  have h2 : ℓ ^ 2 ≤ 16 * s := by
    set t := √s with ht
    have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hs1
    have htt : t * t = s := Real.mul_self_sqrt (by linarith)
    have : ℓ = 4 * Real.log t := by
      rw [hℓ, ← hss, ← htt, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)];
      ring
    have h3 : ℓ ≤ 4 * t := by linarith [Real.log_le_sub_one_of_pos (show 0 < t by linarith)]
    nlinarith
  have h4 : (N : ℝ) * (Real.log C + ℓ) + Real.log A + ℓ ≤ M * s :=
    by
    have a1 : (N : ℝ) * (Real.log C + ℓ) ≤ (N₀ + 3 * ℓ) * (Real.log C + ℓ) := by gcongr
    have a2 :
      ((N₀ : ℝ) * Real.log C + 6 * Real.log C + 2 * N₀ + 48 + Real.log A + 2) * s ≤ M * s :=
      by gcongr
    have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    nlinarith [mul_nonneg hN0 hc, mul_nonneg hN0 (sub_nonneg.2 h1),
      mul_nonneg hc (sub_nonneg.2 h1), mul_nonneg ha (sub_nonneg.2 hs1),
      mul_nonneg (mul_nonneg hN0 hc) (sub_nonneg.2 hs1)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_mul (by positivity) (by positivity)]
  exact h4

namespace Sat
variable {K : Consts} (H : Sat K)

lemma conf {μ : ℂ} (hμ : μ ∈ Dom K) {A : ℝ} (hA : 1 ≤ A) (hAk : 32 * A ≤ H.k)
    (hsc : H.Scale μ A) {π : ℤ → ℂ → ℂ} (hπ : H.Disks μ π) :
    Conf H.k H.nm (H.ψ μ) (H.W μ) (fun i => H.V i μ) π (A / H.k) :=
  by
  have hk0 : (0 : ℝ) < H.k := by exact_mod_cast (by have := H.two_le; omega : 0 < H.k)
  obtain ⟨w, T, hW⟩ := H.track (φ := fun _ => μ) (differentiableOn_const _) fun _ _ => hμ
  refine
    ⟨H.two_le, H.nm_pos, fun i => T.a_dyn i 0 zero_D, ?_, hπ.per, hπ.based, by positivity,
      ?_, (hsc π hπ.per hπ.based).2.2.1⟩
  · rw [← hW 0 zero_D]; rintro _ ⟨j, rfl⟩; exact ⟨j + 1, (T.w_dyn j 0 zero_D).symm⟩
  · rw [div_le_iff₀ hk0]; linarith

/-- the scales over a sequence of steps, if one step multiplies the scale by `C L` -/
lemma scale_steps {r C C' : ℝ} (hC : 1 ≤ C) (hC' : 32 ≤ C')
    (hstep :
      ∀ (φ : ℂ → ℂ) (s₁ : ℂ),
        IsStep K r φ s₁ →
          ∀ A₀ L : ℝ,
            Real.log (10 * H.k) ≤ L →
              max K.a₁ K.C₅ ≤ A₀ →
                C' * (L * A₀) ≤ H.k → H.Scale (φ 0) A₀ → H.Scale (φ s₁) (C * (L * A₀)))
    {L : ℝ} (hL1 : 1 ≤ L) (hL : Real.log (10 * H.k) ≤ L) (hk₁ : K.k₁ ≤ H.k) {N : ℕ} {μ : ℂ}
    (h : Steps K r N μ) :
    C' * (L * ((C * L) ^ N * max K.a₁ K.C₅)) ≤ H.k →
      H.Scale μ ((C * L) ^ N * max K.a₁ K.C₅) :=
  by
  have hA1 : 1 ≤ max K.a₁ K.C₅ := K.one_le_a₁.trans (le_max_left _ _)
  have hCL : 1 ≤ C * L := by nlinarith
  induction h with
  | zero =>
    intro hk
    rw [pow_zero, one_mul] at hk ⊢
    refine H.scale_center hk₁ (le_trans ?_ hk)
    have : max K.a₁ K.C₅ ≤ L * max K.a₁ K.C₅ := le_mul_of_one_le_left (by linarith) hL1
    nlinarith
  | @succ N φ s₁ _ hs ih =>
    intro hk
    have hp : 1 ≤ (C * L) ^ N := one_le_pow₀ hCL
    have h1 : (C * L) ^ N * max K.a₁ K.C₅ ≤ (C * L) ^ (N + 1) * max K.a₁ K.C₅ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCL (Nat.le_succ N)) (by linarith)
    have h2 : C' * (L * ((C * L) ^ N * max K.a₁ K.C₅)) ≤ H.k := le_trans (by gcongr) hk
    have h3 := hstep φ s₁ hs _ L hL (le_mul_of_one_le_left (by linarith) hp) h2 (ih h2)
    rwa [show C * (L * ((C * L) ^ N * max K.a₁ K.C₅)) = (C * L) ^ (N + 1) * max K.a₁ K.C₅ by
        rw [pow_succ]; ring] at
      h3

/-- **(7.3)** from a scale and (7.1) -/
lemma contraction (K : Consts) :
    ∃ c₆ C₆ : ℝ,
      0 < c₆ ∧
        0 < C₆ ∧
          ∀ (H : Sat K) (μ : ℂ),
            μ ∈ Dom K →
              ∀ (A₀ L a x : ℝ) (π : ℤ → ℂ → ℂ),
                1 ≤ A₀ →
                  32 * A₀ ≤ H.k →
                    Real.log (10 * H.k) ≤ L →
                      H.Scale μ A₀ →
                        H.Disks μ π →
                          A₀ ≤ a →
                            A₀ * L ≤ c₆ * H.k →
                              C₆ * (A₀ * L) ≤ a →
                                2 * C₆ * (A₀ ^ 2 * L) ≤ a * x →
                                  (∀ i,
                                      x / H.k ≤
                                        1 -
                                          (‖deriv (f (H.ψ μ))^[H.nm] (H.V i μ)‖ ^ H.k)⁻¹) →
                                    ∀ i,
                                      ∃ I,
                                        InvLift (H.ψ μ) (π i) (π i) (H.k * H.nm)
                                            (1 - a / H.k) I ∧
                                          ∀ u ∈ ball (0 : ℂ) (1 - a / H.k),
                                            ‖I u‖ ≤ (1 - x / (2 * H.k)) * ‖u‖ :=
  by
  have hCZ := K.one_le_CZ
  have hCξ : 1 ≤ K.CZ * Real.exp K.CZ := by
    nlinarith [Real.one_le_exp (x := K.CZ) (by linarith)]
  obtain ⟨c₆, C₆, hc₆, -, hC₆, h66⟩ := Disk.lemma_6_6 hCξ
  refine ⟨c₆, C₆, hc₆, hC₆, fun H μ hμ A₀ L a x π hA hAk hL hsc hπ haA h1 h2 h3 hx i => ?_⟩
  have hk0 : (0 : ℝ) < H.k := by exact_mod_cast (by have := H.two_le; omega : 0 < H.k)
  have ha0 : 0 < a := by linarith
  have cf := H.conf hμ hA hAk hsc hπ
  obtain ⟨I, hI, hIn⟩ := (hsc π hπ.per hπ.based).2.2.2 i
  obtain ⟨J, D, hJ, hJk⟩ := cf.data hA rfl hL H.prim.inv (H.mult_inv hμ) i hI hIn
  have hsub : ball (0 : ℂ) (1 - a / H.k) ⊆ ball 0 (1 - A₀ / H.k) :=
    ball_subset_ball
      (by
        have : A₀ / H.k ≤ a / H.k := by gcongr
        linarith)
  refine
    ⟨I,
      hI.mono
        (by
          have : A₀ / H.k ≤ a / H.k := by gcongr
          linarith),
      fun u hu => ?_⟩
  have hd := cf.inv_deriv (hJ 1 (by have := H.two_le; omega)) rfl
  rw [one_mul] at hd
  have hu1 : a / H.k < 1 - ‖u‖ := by have := mem_ball_zero_iff.1 hu; linarith
  have hu0 : 0 < 1 - ‖u‖ := lt_trans (by positivity) hu1
  have hn0 := norm_nonneg u
  have h4 :=
    (h66 H.k A₀ L _ J D (by rw [div_mul_eq_mul_div, div_le_iff₀ hk0]; exact h1) u
        (by
          refine le_trans ?_ hu1.le
          rw [div_mul_eq_mul_div, ← mul_div_assoc]; gcongr)).2
  rw [hJk u (hsub hu), hd] at h4
  have hL0 : 0 < L := by linarith [D.one_le_L]
  have h5 : C₆ * ((A₀ / H.k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖)) ≤ x / (2 * H.k) * ‖u‖ :=
    by
    have h6 :
      (A₀ / H.k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖) ≤ (A₀ / H.k) ^ 2 * L * ‖u‖ / (a / H.k) :=
      by
      gcongr ?_ / ?_
      · have : ‖u‖ ^ 2 ≤ ‖u‖ := by nlinarith
        gcongr
    calc
      _ ≤ C₆ * ((A₀ / H.k) ^ 2 * L * ‖u‖ / (a / H.k)) := by gcongr
      _ = 2 * C₆ * (A₀ ^ 2 * L) / a / (2 * H.k) * ‖u‖ := by field_simp
      _ ≤ _ := by gcongr; rw [div_le_iff₀ ha0]; linarith
  have h7 : ‖(deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ ^ H.k * u‖ ≤ (1 - x / H.k) * ‖u‖ := by
    rw [norm_mul, norm_pow, norm_inv, inv_pow]; gcongr; linarith [hx i]
  have h8 :
    ‖I u‖ ≤
      ‖I u - (deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ ^ H.k * u‖ +
        ‖(deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ ^ H.k * u‖ :=
    by
    simpa using
      norm_add_le (I u - (deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ ^ H.k * u)
        ((deriv (f (H.ψ μ))^[H.nm] (H.V i μ))⁻¹ ^ H.k * u)
  have h9 : (1 - x / (2 * H.k)) * ‖u‖ = (1 - x / H.k) * ‖u‖ + x / (2 * H.k) * ‖u‖ := by
    field_simp; ring
  rw [h9]; linarith

end Sat

namespace Sat
variable {K : Consts} (H : Sat K)

/-- one part of (7.4): the inclusions for one lift -/
lemma lift_inclusions {q : ℕ} {C Kc Q₀ A₀ L b ρ a P : ℝ}
    (hKc :
      ∀ (h g : ℂ → ℂ) (b ρ : ℝ),
        ContinuousOn g (ball 0 1) →
          (∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1) →
            (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1) →
              (∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) →
                (∀ u ∈ ball (0 : ℂ) 1, h (g u) = u) →
                  h 0 = 0 →
                    g 0 = 0 →
                      (∀ u ∈ ball (0 : ℂ) 1,
                          ∀ v ∈ ball (0 : ℂ) 1,
                            dD (h u) (h v) ≤ q * (1 + dD u v) ∧
                              dD u v ≤ q * (1 + dD (h u) (h v))) →
                        0 < b →
                          b ≤ 1 / 2 →
                            Real.exp (-ρ) / C ≤ b →
                              b ≤ C * Real.exp (-ρ) →
                                (∀ u : ℂ,
                                    ‖u‖ = 1 - b → ρ - C ≤ dD (h u) 0 ∧ dD (h u) 0 ≤ ρ + C) →
                                  ∀ α : ℝ,
                                    0 < α →
                                      α < 1 →
                                        ∀ u ∈ ball (0 : ℂ) 1,
                                          (‖u‖ = 1 - α →
                                              1 - ‖h u‖ ≤
                                                Kc * b *
                                                  Real.exp (q * |Real.log (b / α)|)) ∧
                                            (‖h u‖ = 1 - α →
                                              1 - ‖u‖ ≤
                                                Kc * b * Real.exp (q * |Real.log (b / α)|)))
    (hK0 : 0 ≤ Kc) {k : ℝ} (hk : 0 < k) (hb : b = Q₀ * L * A₀ / k) (hβ : 1 ≤ Q₀ * L * A₀)
    (ha : 1 ≤ a) (haP : a ≤ P) (hP : Kc * (Q₀ * L * A₀) ^ (q + 1) * a ^ q ≤ P) {h g : ℂ → ℂ}
    (hhc : ContinuousOn h (ball 0 1)) (hgc : ContinuousOn g (ball 0 1))
    (hhm : ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1)
    (hgm : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1)
    (hgh : ∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) (hhg : ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u)
    (h0 : h 0 = 0) (hg0 : g 0 = 0)
    (hq :
      ∀ u ∈ ball (0 : ℂ) 1,
        ∀ v ∈ ball (0 : ℂ) 1,
          dD (h u) (h v) ≤ q * (1 + dD u v) ∧ dD u v ≤ q * (1 + dD (h u) (h v)))
    (hb2 : b ≤ 1 / 2) (hρ1 : Real.exp (-ρ) / C ≤ b) (hρ2 : b ≤ C * Real.exp (-ρ))
    (hcirc : ∀ u : ℂ, ‖u‖ = 1 - b → ρ - C ≤ dD (h u) 0 ∧ dD (h u) 0 ≤ ρ + C) :
    MapsTo h (ball 0 (1 - P / k)) (ball 0 (1 - a / k)) ∧
      ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) (1 - P / k) → u ∈ ball (0 : ℂ) (1 - a / k) :=
  by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hα : 0 < a / k := by positivity
  refine inclusions hhc hgc hhm hgm hgh hhg h0 hg0 hα (by gcongr) fun hα1 u hu => ?_
  have key : Kc * b * Real.exp (q * |Real.log (b / (a / k))|) ≤ P / k :=
    by
    have h1 : b / (a / k) = Q₀ * L * A₀ / a := by rw [hb]; field_simp
    have h2 : |Real.log (b / (a / k))| ≤ Real.log (Q₀ * L * A₀ * a) :=
      by
      rw [h1, Real.log_div (by positivity) ha0.ne', Real.log_mul (by positivity) ha0.ne',
        abs_le]
      constructor <;> linarith [Real.log_nonneg hβ, Real.log_nonneg ha]
    have h3 : Real.exp (q * |Real.log (b / (a / k))|) ≤ (Q₀ * L * A₀ * a) ^ q :=
      by
      rw [← Real.exp_log (show 0 < (Q₀ * L * A₀ * a) ^ q by positivity), Real.log_pow]
      exact Real.exp_le_exp.2 (by gcongr)
    calc
      _ ≤ Kc * b * (Q₀ * L * A₀ * a) ^ q := by gcongr
      _ = Kc * (Q₀ * L * A₀) ^ (q + 1) * a ^ q / k := by rw [hb, mul_pow, pow_succ]; ring
      _ ≤ P / k := by gcongr
  have h4 :=
    hKc h g b ρ hgc hhm hgm hgh hhg h0 hg0 hq hb0 hb2 hρ1 hρ2 hcirc (a / k) hα hα1 u hu
  exact ⟨fun h => (h4.1 h).trans key, fun h => (h4.2 h).trans key⟩

/-- the numbers in (7.4) -/
lemma power_bound {q m M CE : ℕ} {Kc Q₀ L A₀ a B Bδ : ℝ}
    (hCE : CE = m + M * (q + 2) + 2 + q) (_hK : 0 ≤ Kc) (_hQ : 0 ≤ Q₀) (hLA : 0 ≤ L * A₀)
    (hB : 1 ≤ B) (hBB : B ≤ Bδ) (hD : Kc * Q₀ ^ (q + 1) ≤ B ^ m) (hG : L * A₀ ≤ B ^ M)
    (ha : 1 ≤ a) : Kc * (Q₀ * L * A₀) ^ (q + 1) * a ^ q ≤ (Bδ * a) ^ CE :=
  by
  have hBδ1 : 1 ≤ Bδ := hB.trans hBB
  have hB0 : 0 ≤ B := by linarith
  have h1 : Kc * Q₀ ^ (q + 1) ≤ Bδ ^ m := hD.trans (pow_le_pow_left₀ hB0 hBB m)
  have h2 : (L * A₀) ^ (q + 1) ≤ (Bδ ^ M) ^ (q + 1) :=
    pow_le_pow_left₀ hLA (hG.trans (pow_le_pow_left₀ hB0 hBB M)) _
  have h3 : a ^ q ≤ a ^ CE := pow_le_pow_right₀ ha (by omega)
  have h4 : Bδ ^ (m + M * (q + 1)) ≤ Bδ ^ CE :=
    pow_le_pow_right₀ hBδ1 (by rw [hCE]; nlinarith [Nat.zero_le M])
  have e1 :
    Kc * (Q₀ * L * A₀) ^ (q + 1) * a ^ q =
      (Kc * Q₀ ^ (q + 1)) * (L * A₀) ^ (q + 1) * a ^ q :=
    by rw [mul_assoc Q₀, mul_pow]; ring
  rw [e1, mul_pow Bδ]
  have h5 : 0 ≤ Bδ ^ CE := by positivity
  refine mul_le_mul (c := a ^ q) (d := a ^ CE) (b := Bδ ^ CE) ?_ h3 (by positivity) h5
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq_of_le ?_ h4)
  rw [← pow_mul, ← pow_add]

/-- the lift of a marked motion over a step, with its inverse -/
lemma lift_facts {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {φ : ℂ → ℂ} {s₁ : ℂ}
    (hs : IsStep K r φ s₁) {M' : Motion} (hM' : H.MarkedOver φ M') {π π' : ℤ → ℂ → ℂ}
    (hπ : H.Disks (φ 0) π) (hπ' : H.Disks (φ s₁) π') {i : ℤ} {h : ℂ → ℂ}
    (hh : IsLift (π i) (π' i) (M'.H s₁) h) :
    LiftedMotion h ∧
      ∃ g,
        IsLift (π' i) (π i) (M'.H s₁).symm g ∧
          (∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) ∧ ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u :=
  by
  have hs₁ : s₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith [hs.1]
  obtain ⟨w, T, hW⟩ := H.track hs.diff (hs.dom hr0 hr)
  have hMk := hM'.marked T hW
  have hcompl : ∀ z, M'.H s₁ z ∈ (H.W (φ s₁))ᶜ ↔ z ∈ (H.W (φ 0))ᶜ := fun z => by
    rw [← hW 0 zero_D, ← hW s₁ hs₁]; exact hMk.compl hs₁ z
  refine ⟨?_, hh.inverse (hπ.based i) (hπ'.based i) hcompl (hMk.a i s₁ hs₁)⟩
  obtain ⟨S, hS', hS2⟩ := T.exists_finset zero_D
  exact
    ⟨M', S, s₁, _, _, π i, π' i, hS2, hs.1, by rw [hS', hW 0 zero_D]; exact hπ.based i, by
      rw [hS', hMk.image hs₁, hW s₁ hs₁]; exact hπ'.based i, hh⟩

/-- **[Jas26b, Lemma 7.3]**. The constants `r` (the `r_*` of a step), `c₈` and `C_E` depend only
on `K`: the order is
`∃ r c₈ C_E, ∀ H p δ ζ, …`. The exponent `C_E` is a natural number. In (b) the images are taken
inside the disk, and the second inclusion of
(7.4) is written without `h⁻¹`. `B = exp √L`, `L = log(10 p)`, `B_δ = B + 1/δ`. -/
theorem lemma_7_3 (hS : Slodkowski) (hSch : Near.Schottky) (hU : Uniformization) (hQ : MotionQI)
    (hMod : MotionModulus)
    (hD : Displacement) (K : Consts) : ∃ (r c₈ : ℝ) (CE : ℕ), (0 < r ∧ r ≤ 1 / 2)
        ∧ (0 < c₈ ∧ c₈ ≤ K.c₉ / 2) ∧ 1 ≤ CE ∧
    ∀ (H : Sat K) (p : ℕ) (δ : ℝ) (ζ : ℂ) (B Bδ : ℝ), 2 ≤ p → H.k ≤ p → 1 / p ≤ δ → δ ≤ 1 → ‖ζ‖ =
        1 → δ ≤ ‖1 - ζ‖ →
      B = Real.exp √(Real.log (10 * p)) → Bδ = B + 1 / δ → Bδ ^ CE ≤ H.k →
    -- (a)
    (∀ μ ∈ Pi c₈ ζ δ, ∀ a : ℝ, Bδ ^ CE ≤ a → ∀ π : ℤ → ℂ → ℂ, H.Disks μ π →
      (∀ i, InjOn (π i) (ball 0 (1 - a / H.k))) ∧
      (∀ i j : ℤ, ¬ (H.nm : ℤ) ∣ j - i → Disjoint (π i '' ball 0 (1 - a / H.k)) (π j '' ball 0 (1
          - a / H.k))) ∧
      (∀ i, ∀ u ∈ ball (0 : ℂ) (1 - a / H.k), ∀ l, 1 ≤ l → l ≤ H.k * H.nm → π i u ≠ (f (H.ψ
          μ))^[l] 0) ∧
      ∀ i, ∃ I, InvLift (H.ψ μ) (π i) (π i) (H.k * H.nm) (1 - a / H.k) I ∧
        ∀ u ∈ ball (0 : ℂ) (1 - a / H.k), ‖I u‖ ≤ (1 - c₈ * δ ^ 2 / (2 * H.k)) * ‖u‖) ∧
    -- (b)
    (∀ (φ : ℂ → ℂ) (s₁ : ℂ), IsStep K r φ s₁ → φ 0 ∈ Pi c₈ ζ δ → ∀ M : Motion, H.MarkedOver φ M →
        ∀ π π' : ℤ → ℂ → ℂ,
      H.Disks (φ 0) π → H.Disks (φ s₁) π' → ∀ (i : ℤ) (h : ℂ → ℂ), IsLift (π i) (π' i) (M.H s₁)
          h → ∀ a : ℝ, 1 ≤ a →
      MapsTo h (ball 0 (1 - (Bδ * a) ^ CE / H.k)) (ball 0 (1 - a / H.k)) ∧
      ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) (1 - (Bδ * a) ^ CE / H.k) → u ∈ ball (0 : ℂ)
          (1 - a / H.k)) ∧
    -- (c)
    ∀ μ ∈ Pi c₈ ζ δ, ∃ A₀ : ℝ, max K.a₁ K.C₅ ≤ A₀ ∧ A₀ ≤ B ^ CE ∧ H.Scale μ A₀ := by
  obtain ⟨r, Q₀, C, C', ⟨hr0, hr⟩, hQ₀, hC, hC', h72⟩ := lemma_7_2 hS hSch hU hQ hMod hD K
  obtain ⟨Cq, hCq, hQ'⟩ := hQ
  obtain ⟨q, hq⟩ := exists_nat_ge Cq
  obtain ⟨Kc, hKc1, hKc⟩ := circle_compare q hC
  obtain ⟨N₀, hN₀⟩ := number_of_steps K hr0 hr
  obtain ⟨c₈, hc₈, hc₈9, h71⟩ := eq_7_1 K
  obtain ⟨c₆, C₆, hc₆, hC₆, hcon⟩ := contraction K
  have hAc : 1 ≤ max K.a₁ K.C₅ := K.one_le_a₁.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := growth N₀ hC (show 1 ≤ C' * max K.a₁ K.C₅ by nlinarith)
  set D := max (max (max K.k₁ (1 / c₆)) (max C₆ (2 * C₆ / c₈))) (Kc * Q₀ ^ (q + 1)) with hDdef
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt D (one_lt_two (α := ℝ))
  set CE := m + M * (q + 2) + 2 + q with hCE
  refine ⟨r, c₈, CE, ⟨hr0, hr⟩, ⟨hc₈, hc₈9⟩, by omega, ?_⟩
  intro H p δ ζ B Bδ hp hkp hpδ hδ1 hζ hζδ hB hBδ hk
  have d1 : K.k₁ ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have d2 : 1 / c₆ ≤ D := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have d3 : C₆ ≤ D := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have d4 : 2 * C₆ / c₈ ≤ D := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have d5 : Kc * Q₀ ^ (q + 1) ≤ D := le_max_right _ _
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hk2 : (2 : ℝ) ≤ H.k := by exact_mod_cast H.two_le
  have hkp' : (H.k : ℝ) ≤ p := by exact_mod_cast hkp
  have hk0 : (0 : ℝ) < H.k := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hpδ
  set L := Real.log (10 * p) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hLk : Real.log (10 * H.k) ≤ L := Real.log_le_log (by positivity) (by linarith)
  have hLδ : Real.log (1 / δ) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδ0]
    rw [div_le_iff₀ (by linarith)] at hpδ
    nlinarith
  have hB2 : 2 ≤ B := by
    rw [hB]
    have h1 : 1 ≤ √L := Real.one_le_sqrt.2 hL1
    linarith [Real.add_one_le_exp √L]
  have hδi : 0 < 1 / δ := by positivity
  have hBB : B ≤ Bδ := by linarith
  have hδB : 1 / δ ≤ Bδ := by linarith
  have hBδ1 : 1 ≤ Bδ := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hDB : D ≤ B ^ m := hm.le.trans (by gcongr)
  have hpow : ∀ n ≤ CE, B ^ n ≤ Bδ ^ CE := fun n hn => (pow_le_pow_left₀ (by linarith)
      hBB n).trans (pow_le_pow_right₀ hBδ1 hn)
  have hMq : M * (q + 2) = M * q + 2 * M := by ring
  have hMm : m + M ≤ CE := by rw [hCE, hMq]; have := Nat.zero_le (M * q); omega
  have hk₁ : K.k₁ ≤ H.k := d1.trans (hDB.trans ((hpow m (by omega)).trans hk))
  have hD0 : 0 < D := lt_of_lt_of_le hC₆ d3
  clear_value L D CE
  -- the scales
  have hsc : ∀ μ ∈ Pi c₈ ζ δ, ∃ A₀ : ℝ, max K.a₁ K.C₅ ≤ A₀ ∧ C' * (L * A₀) ≤ B ^ M ∧ H.Scale μ A₀
      := fun μ hμ => by
    obtain ⟨m1, m2, -⟩ := h71 H ζ δ hζ hδ0 hδ1 hζδ μ hμ
    obtain ⟨N, hN, hst⟩ := hN₀ δ L hδ0 hL1 hLδ μ m1.le m2
    have h1 := hM L hL1 N hN
    rw [← hB] at h1
    have h2 : C' * (L * ((C * L) ^ N * max K.a₁ K.C₅)) ≤ B ^ M := by
      refine le_of_eq_of_le ?_ h1; ring
    refine ⟨(C * L) ^ N * max K.a₁ K.C₅, le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by
        nlinarith)), h2, ?_⟩
    exact H.scale_steps hC hC' (fun φ s₁ hs A₀ L' a1 a2 a3 a4 => (h72 H φ s₁ hs A₀ L' a1 a2 a3
        a4).2) hL1 hLk hk₁ hst
      (h2.trans ((hpow M (by omega)).trans hk))
  have hfacts : ∀ A₀ : ℝ, max K.a₁ K.C₅ ≤ A₀ → C' * (L * A₀) ≤ B ^ M → 1 ≤ A₀ ∧ L * A₀ ≤ B ^ M ∧
      A₀ ≤ B ^ M ∧ 32 * A₀ ≤ B ^ M ∧
      C' * (L * A₀) ≤ H.k := fun A₀ h1 h2 => by
    have a1 : 1 ≤ A₀ := hAc.trans h1
    have a2 : A₀ ≤ L * A₀ := le_mul_of_one_le_left (by linarith) hL1
    have a3 : 32 * (L * A₀) ≤ C' * (L * A₀) := by gcongr
    exact ⟨a1, by linarith, by linarith, by linarith, h2.trans ((hpow M (by omega)).trans hk)⟩
  refine ⟨fun μ hμ a ha π hπ => ?_, fun φ s₁ hs hφ0 M' hM' π π' hπ hπ' i h hh a ha => ?_,
      fun μ hμ => ?_⟩
  · -- (a)
    obtain ⟨A₀, h1, h2, h3⟩ := hsc μ hμ
    obtain ⟨a1, a2, a3, a4, -⟩ := hfacts A₀ h1 h2
    obtain ⟨m1, m2, m3⟩ := h71 H ζ δ hζ hδ0 hδ1 hζδ μ hμ
    have hdom : μ ∈ Dom K := ⟨by linarith [K.c₉_pos],
      fun h => by rw [h, sub_self, norm_zero] at m2; linarith⟩
    have hBM : B ^ M ≤ Bδ ^ CE := hpow M (by omega)
    have haA : A₀ ≤ a := by linarith
    have hsub : ball (0 : ℂ) (1 - a / H.k) ⊆ ball 0 (1 - A₀ / H.k) := ball_subset_ball (by
      have : A₀ / H.k ≤ a / H.k := by gcongr
      linarith)
    obtain ⟨b1, b2, b3, -⟩ := h3 π hπ.per hπ.based
    refine ⟨fun i => (b1 i).mono hsub, fun i j hij => (b2 i j hij).mono (image_mono hsub)
        (image_mono hsub),
      fun i u hu => b3 i u (hsub hu), ?_⟩
    have hBm0 : 0 < B ^ M := by positivity
    have e1 : D * B ^ M ≤ Bδ ^ CE := by
      refine le_trans ?_ (hpow (m + M) hMm)
      rw [pow_add]; gcongr
    refine hcon H μ hdom A₀ L a (c₈ * δ ^ 2) π a1 (by linarith) hLk h3 hπ haA ?_ ?_ ?_ m3
    · have h4 : 1 / c₆ * (A₀ * L) ≤ H.k := by
        calc _ ≤ D * B ^ M := by rw [mul_comm A₀]; gcongr
          _ ≤ H.k := e1.trans hk
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc₆] at h4; linarith
    · calc _ ≤ D * B ^ M := by rw [mul_comm A₀]; gcongr
        _ ≤ a := e1.trans ha
    · have h4 : 2 * C₆ / c₈ * (A₀ ^ 2 * L) * (1 / δ) ^ 2 ≤ a := by
        calc _ ≤ D * (B ^ M * B ^ M) * Bδ ^ 2 := by
              have h6 : A₀ ^ 2 * L ≤ B ^ M * B ^ M := by
                calc A₀ ^ 2 * L = A₀ * (L * A₀) := by ring
                  _ ≤ B ^ M * B ^ M := by gcongr
              gcongr ?_ * ?_ * ?_ ^ 2
          _ ≤ Bδ ^ m * (Bδ ^ M * Bδ ^ M) * Bδ ^ 2 := by
              gcongr; exact hDB.trans (by gcongr)
          _ = Bδ ^ (m + 2 * M + 2) := by ring
          _ ≤ Bδ ^ CE := pow_le_pow_right₀ hBδ1 (by
            rw [hCE, hMq]
            have := Nat.zero_le (M * q)
            omega)
          _ ≤ a := ha
      have h5 : 2 * C₆ * (A₀ ^ 2 * L) =
          2 * C₆ / c₈ * (A₀ ^ 2 * L) * (1 / δ) ^ 2 * (c₈ * δ ^ 2) := by field_simp
      rw [h5]; gcongr
  · -- (b)
    obtain ⟨A₀, h1, h2, h3⟩ := hsc _ hφ0
    obtain ⟨a1, a2, a3, a4, a5⟩ := hfacts A₀ h1 h2
    obtain ⟨⟨hb2, ρ, hρ1, hρ2, hcirc⟩, -⟩ := h72 H φ s₁ hs A₀ L hLk h1 a5 h3
    obtain ⟨hLift, g, hg, hgh, hhg⟩ := H.lift_facts hr0 hr hs hM' hπ hπ' hh
    have hβ : 1 ≤ Q₀ * L * A₀ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        hQ₀ hL1) a1
    have ha0 : 0 < a := by linarith
    refine lift_inclusions hKc (by linarith) hk0 rfl hβ ha ?_ ?_ hh.cont hg.cont hh.maps hg.maps
        hgh hhg hh.zero hg.zero (fun u hu v hv => ?_)
      hb2 hρ1 hρ2 (fun u hu => hcirc M' hM' π π' hπ hπ' i h hh u hu)
    · have h5 : a ≤ Bδ * a := le_mul_of_one_le_left ha0.le hBδ1
      exact h5.trans (le_self_pow₀ (ha.trans h5) (by omega))
    · exact power_bound hCE (by linarith) (by linarith) (by positivity) hB1 hBB (d5.trans hDB) a2 ha
    · have h5 := hQ' h hLift u hu v hv
      have h6 := dD_nonneg (mem_D.1 hu) (mem_D.1 hv)
      have h7 := dD_nonneg (mem_D.1 (hh.maps u hu)) (mem_D.1 (hh.maps v hv))
      exact ⟨h5.1.trans (by gcongr), h5.2.trans (by gcongr)⟩
  · -- (c)
    obtain ⟨A₀, h1, h2, h3⟩ := hsc μ hμ
    exact ⟨A₀, h1, (hfacts A₀ h1 h2).2.2.1.trans (pow_le_pow_right₀ hB1 (by omega)), h3⟩

end Sat

/-! ## 17. An example: the hypotheses collected in `Sat` can be satisfied

The component of period `2`, attached to the main cardioid at `-3/4`, with `ψ(μ) = μ/4 - 1`, is a
`Sat` for suitable constants. Here
`k = 2 < k₁`, so that the fields from Lemma 6.5 say nothing, and the bound of Lemma 6.4 is trivial
for `C₅ = 4`; the other fields are
proved. -/

namespace Example

/-- the square root of `5 - μ` -/
noncomputable def q (μ : ℂ) : ℂ := exp (log (5 - μ) / 2)

/-- the constants of the example -/
noncomputable def K : Consts where
  c₉ := 1 / 20
  cV := 1 / 2
  CZ := 30
  a₁ := 1
  k₁ := 3
  C₅ := 4
  c₉_pos := by norm_num
  c₉_le := by norm_num
  cV_pos := by norm_num
  cV_le := le_rfl
  one_le_CZ := by norm_num
  one_le_a₁ := le_rfl

end Example

end MLC.Moving
