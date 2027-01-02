/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Chart
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Dither

/-! # Token weights and funded yields on charts -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Window MeasureTheory

namespace Chart

variable {D : Dial} (C : Chart D) (d : Recipe) (χ : Color)

/-- Lane-conditional polar floor. -/
def floor {t : ℝ} (V : Vane t) (a : D.Arc) (n : ℤ) (i u : ℝ) :=
  C.q.D d * C.r.D d +
    ∫ z, C.q.paint d i u (C.x n a) (axis t n z) *
         C.r.paint d (hue χ C.p*i) u (C.y n a) (axis t (n+ppow C.p) z) ∂V.μ

/-- Scale for collision arc length, lens dimension and α factors
(omits arc width and register j²). -/
def rate (a : D.Arc) (n : ℤ) :=
  C.q.m * C.q.s * (C.r.m*C.r.s) * (logp C.p.1 * exp (- C.y n a))

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

/-- The prime weight over `N^2` times the pairing of the two slots at a rail point and its shift,
twisted by hue and angle. -/
def token (θ : Nat.Primes → ℝ) (z : RailPoint) :=
  Window.weight C.p / d.N^2 *
    C.q.pay C.r d (C.q.σ*C.r.σ*hue χ C.p) z.1 (z.1+shift C.p)
      z.2.1 (rot (ppAngle θ C.p) z.2).1

lemma continuous_token : Continuous (C.token d χ θ) := by
  unfold token Strip.pay Strip.f Strip.bankAt Strip.clipAt
  fun_prop

lemma bounded_token : ∃ M, ∀ z, z.1 ∈ Set.Ioc C.start C.stop → |C.token d χ θ z| ≤ M := by
  let h := C.q.σ*C.r.σ*hue χ C.p
  let g (x : ℝ) :=
    let y := x+shift C.p
    |Window.weight C.p / d.N^2| * (|C.q.f x * C.r.f y| *
      (|C.q.bankAt x * C.r.bankAt y| +
        |h| * (|C.q.clipAt x| * |C.r.clipAt y|) +
        |d.η^2/3| * (|C.q.clipAt x / d.η| * |C.r.clipAt y / d.η|)))
  have hg : Continuous g := by
    unfold g Strip.f Strip.bankAt Strip.clipAt; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=C.start) (b:=C.stop)).bddAbove_image hg.continuousOn
  refine ⟨M,fun z hz => le_trans ?_ (hM ⟨z.1, Set.Ioc_subset_Icc_self hz,rfl⟩)⟩
  dsimp only [token,Strip.pay,g,h]
  rw [abs_mul,abs_mul (C.q.f _ * _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add le_rfl ?_)) ?_)
  all_goals
    rw [abs_mul,abs_mul (Window.clip ..)]
    gcongr 2 <;> apply clip_le_left

variable (F : Fleet D S θ) (hp : C.p.1 ∈ S)

lemma floor_moments (n : ℤ) (a : D.Arc) :
    ∃ X Y, ∀ i u, (i = 1 ∨ i = -1) →
      C.rate a n * C.floor d χ ((F.rib _ hp).wind a) a n i u =
        (F.rib _ hp).sample (C.token d χ θ) n a + i*u*X + (u^2-1/3)*Y := by
  unfold Rib.sample token
  simp_rw [integral_const_mul, rot_rot, show ppAngle θ C.p + n*θ C.p.1 =
      ((↑(n+ppow C.p : ℤ)):ℝ)*θ C.p.1 by simp [ppAngle,add_mul,add_comm]]
  exact C.q.polar_paint d C.r C.p (hue χ C.p) (C.x n a) (C.y n a) rfl
    (axis_measurable (θ C.p.1) n) (axis_measurable (θ C.p.1) (n+ppow C.p))

variable {G : Scale} {J : Obj}

/-- Condition that the legal weight `W` pays at least the chart floor for the dither sign and noise
at each index. -/
structure Funded (U : Dither G J) (a : D.Arc) (n : ℤ)
    (W : (J → G.R)) : Prop where
  legal : Legal W
  paid : ∀ j i u, (i = 1 ∨ i = -1) → |u| ≤ 1 →
    U.sign j = G.ofReal i → HasSt (U.u j) u →
    G.ofReal (C.floor d χ ((F.rib _ hp).wind a) a n i u) ≤ₐ[2] W j

variable [Testable J]

lemma Funded.yield {U : Dither G J} {a : D.Arc} {n : ℤ}
    {W : (J → G.R)} (h : C.Funded d χ F hp U a n W)
    (r : G.R) (hr : HasSt r (C.rate a n)) :
    G.ofReal ((F.rib _ hp).sample (C.token d χ θ) n a) ≤ₐ[2] r * rexpect U.P W := by
  have hl := h.legal
  rw [rexpect, ← reval_mul _ _ hl]
  refine U.lower (by legal) _ _ (C.floor_moments d χ F hp n a)
    (fun j i u hi hu hs ht => ?_)
  have pos : 0 < C.rate a n := by
    have := C.q.weight; have := C.r.weight
    have := C.q.s_pos; have := C.r.s_pos; have := logp_pos C.p.1
    unfold rate; positivity
  shadow_part G.R [hr] at pos
  have h₁ := h.paid j i u hi hu hs ht
  generalize C.floor d χ _ _ _ i u = z at *
  refine AlmostLE.trans (y:=r * G.ofReal z) ?_ ?_
  · exact (hr.mul (HasSt.ofReal G z)).symm.le
  · trop +ring only [h₁,pos,hr,r*(G.ofReal z - W j)]

lemma harvest (A : D.Arc → G.R) (hA : Legal A) (hn : ∀ a, 0 ≤ₐ[2] A a)
    (h : ∀ a n, C.Hit a → C.rise a = std n → HasSt (C.lo a) (C.x n a) →
      HasSt (C.hi a) (C.y n a) →
      G.ofReal ((F.rib _ hp).sample (C.token d χ θ) n a) ≤ₐ[2] A a) :
    G.ofReal (C.q.reward C.r d F.tracks χ C.p / d.N^2) ≤ₐ[2] reval C.mesh.measure A := by
  obtain ⟨M,hM⟩ := C.bounded_token (θ:=θ) d χ
  have k := (F.rib _ hp).pin _ _ C.short.le (C.token d χ θ) (C.continuous_token d χ)
    hM A hA hn (fun n a ha => by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := C.interior ha
      exact h _ _ h₁ h₂ h₃ h₄)
  rw [Strip.reward,Tracks.strip,dite_eq_left hp,C.meet,mul_div_right_comm]
  unfold token at k
  rw [integral_const_mul] at k
  exact k

end Chart
end OAI.NumberTheory.RankCircuits.Assembly
