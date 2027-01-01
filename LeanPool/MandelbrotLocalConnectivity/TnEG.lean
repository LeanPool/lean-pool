/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnEC
public import LeanPool.MandelbrotLocalConnectivity.PullA

/-! # Continuity of the straightening, IV: the motion of the backward orbit of a fixed point

Paper proof: `notes-review/TunCont-proof.md`, Lemma 6.2. In the linear family `p + λ (q - p)`,
`|λ| < r`, `r > 1`, suppose that the critical orbit never meets the fixed point `β(λ)²`. Then all
chains of preimages of the fixed point are holomorphic functions of `λ` (`Lf`), and two of them
that meet are equal. So the backward orbit moves holomorphically, and the motion extends to a
homeomorphism of the plane with dilatation bound `1/r` that takes `Kp p` into `Kp q` (`mot`).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.TnE
open MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Fib MLC.Lit NoWanderingDomains

variable {p q : ℂ → ℂ} {R ρ r K K₁ : ℝ} {h h₁ : ℂ ≃ₜ ℂ} {y y₁ : ℂ} {β : ℂ → ℂ}

/-- the linear family through two pairs -/
def Li (p q : ℂ → ℂ) (l : ℂ) (w : ℂ) : ℂ := p w + l * (q w - p w)

/--
the hypotheses of the motion lemma: a family of pairs over `|λ| < r` with a holomorphic fixed
point that the critical orbit does not meet
-/
structure Mh (p q : ℂ → ℂ) (R ρ r : ℝ) (β : ℂ → ℂ) : Prop where
  one_lt : 1 < r
  pair : ∀ l ∈ ball (0 : ℂ) r, Pair (Li p q l) R ρ
  mem : ∀ l ∈ ball (0 : ℂ) r, β l ∈ ball (0 : ℂ) 1
  fix : ∀ l ∈ ball (0 : ℂ) r, Li p q l (β l) = β l ^ 2
  diff : DifferentiableOn ℂ β (ball 0 r)
  no : ∀ l ∈ ball (0 : ℂ) r, ¬Hit (Li p q l) (β l ^ 2)

/--
`ω` is a chain of `J` preimages that ends at the fixed point, as a function of the parameter
-/
def Lf (p q : ℂ → ℂ) (r : ℝ) (β : ℂ → ℂ) : ℕ → (ℂ → ℂ) → Prop
  | 0, ω => ω = β
  | J + 1, ω =>
    DifferentiableOn ℂ ω (ball 0 r) ∧
      (∀ l ∈ ball (0 : ℂ) r, ω l ∈ ball (0 : ℂ) 1) ∧
        ∃ ω', Lf p q r β J ω' ∧ ∀ l ∈ ball (0 : ℂ) r, Li p q l (ω' l) = ω l ^ 2

namespace Mh

lemma zero_mem (S : Mh p q R ρ r β) : (0 : ℂ) ∈ ball (0 : ℂ) r :=
  mem_ball_self (one_pos.trans S.one_lt)
lemma one_mem (S : Mh p q R ρ r β) : (1 : ℂ) ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_one]; exact S.one_lt
lemma li_zero : Li p q 0 = p := by funext w; simp [Li]
lemma li_one : Li p q 1 = q := by funext w; simp [Li]
lemma pp (S : Mh p q R ρ r β) : Pair p R ρ := by have := S.pair 0 S.zero_mem; rwa [li_zero] at this
lemma pq (S : Mh p q R ρ r β) : Pair q R ρ := by have := S.pair 1 S.one_mem; rwa [li_one] at this
lemma sub (S : Mh p q R ρ r β) : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball S.pp.one_lt.le

lemma basic (S : Mh p q R ρ r β) {J : ℕ} {ω : ℂ → ℂ} (hω : Lf p q r β J ω) :
    DifferentiableOn ℂ ω (ball 0 r) ∧ ∀ l ∈ ball (0 : ℂ) r, ω l ∈ ball (0 : ℂ) 1 := by
  cases J with
  | zero => rw [show ω = β from hω]; exact ⟨S.diff, S.mem⟩
  | succ J => exact ⟨hω.1, hω.2.1⟩

lemma succ (S : Mh p q R ρ r β) {J : ℕ} : ∀ {ω : ℂ → ℂ}, Lf p q r β J ω → Lf p q r β (J + 1) ω := by
  induction J with
  | zero => intro ω hω; have h1 : ω = β := hω; subst h1; exact ⟨S.diff, S.mem, ω, rfl, S.fix⟩
  | succ J ih => rintro ω ⟨a1, a2, ω', a3, a4⟩; exact ⟨a1, a2, ω', ih a3, a4⟩

lemma mono (S : Mh p q R ρ r β) {J J' : ℕ} (hJ : J ≤ J') {ω : ℂ → ℂ} (hω : Lf p q r β J ω) :
    Lf p q r β J' ω := by
  induction hJ with
  | refl => exact hω
  | step _ ih => exact S.succ ih

/-- the chain at one parameter -/
lemma chain (S : Mh p q R ρ r β) {l : ℂ} (hl : l ∈ ball (0 : ℂ) r) {J : ℕ} :
    ∀ {ω : ℂ → ℂ},
      Lf p q r β J ω →
        ∃ u : ℕ → ℂ,
          (∀ i ≤ J, u i ∈ ball (0 : ℂ) 1) ∧
            u 0 = ω l ∧ (∀ i < J, Li p q l (u (i + 1)) = u i ^ 2) ∧ u J = β l :=
  by
  induction J with
  | zero =>
    intro ω hω
    exact ⟨fun _ => β l, fun _ _ => S.mem l hl, by rw [show ω = β from hω],
      fun i hi => absurd hi (by omega), rfl⟩
  | succ J ih =>
    rintro ω ⟨-, a2, ω', a3, a4⟩
    obtain ⟨u, u1, u2, u3, u4⟩ := ih a3
    refine ⟨fun i => Nat.casesOn i (ω l) u, fun i hi => ?_, rfl, fun i hi => ?_, u4⟩
    · cases i with
      | zero => exact a2 l hl
      | succ i => exact u1 i (by omega)
    · cases i with
      | zero => change Li p q l (u 0) = ω l ^ 2; rw [u2]; exact a4 l hl
      | succ i => exact u3 i (by omega)

/-- the points of the chain are in the filled Julia set -/
lemma code (S : Mh p q R ρ r β) {l : ℂ} (hl : l ∈ ball (0 : ℂ) r) {J : ℕ} {ω : ℂ → ℂ}
    (hω : Lf p q r β J ω) : Li p q l (ω l) ∈ Kp (Li p q l) :=
  by
  obtain ⟨u, u1, u2, u3, u4⟩ := S.chain hl hω
  have hf := S.fix l hl
  refine ⟨fun i => if i ≤ J then u i else β l, fun i => ⟨?_, ?_⟩, by simp [u2]⟩
  · dsimp only; split_ifs with h
    · exact u1 i h
    · exact S.mem l hl
  · dsimp only
    rcases lt_trichotomy i J with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact u3 i h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), h, u4]; exact hf
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hf

/-- the points of the chain are not critical values -/
lemma ne_zero (S : Mh p q R ρ r β) {l : ℂ} (hl : l ∈ ball (0 : ℂ) r) {J : ℕ} {ω : ℂ → ℂ}
    (hω : Lf p q r β J ω) : Li p q l (ω l) ≠ 0 := fun h0 =>
  by
  obtain ⟨u, u1, u2, u3, u4⟩ := S.chain hl hω
  refine
    S.no l hl
      ⟨J + 1, fun i => Nat.casesOn i 0 u, fun i hi => ?_, rfl, fun i hi => ?_, by
        change u J ^ 2 = _; rw [u4]⟩
  · cases i with
    | zero => exact mem_ball_self one_pos
    | succ i => exact u1 i (by omega)
  · cases i with
    | zero => change Li p q l (u 0) = 0 ^ 2; rw [u2, h0]; norm_num
    | succ i => exact u3 i (by omega)

lemma li_diff (S : Mh p q R ρ r β) {ω : ℂ → ℂ} (h1 : DifferentiableOn ℂ ω (ball 0 r))
    (h2 : ∀ l ∈ ball (0 : ℂ) r, ω l ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun l => Li p q l (ω l)) (ball 0 r) :=
  by
  have a1 : DifferentiableOn ℂ (fun l => p (ω l)) (ball 0 r) :=
    S.pp.diff.comp h1 fun l hl => S.sub (h2 l hl)
  have a2 : DifferentiableOn ℂ (fun l => q (ω l)) (ball 0 r) :=
    S.pq.diff.comp h1 fun l hl => S.sub (h2 l hl)
  exact a1.add (differentiableOn_id.mul (a2.sub a1))

/-- chains can be continued backwards -/
lemma lift (S : Mh p q R ρ r β) {J : ℕ} {ω' : ℂ → ℂ} (hω : Lf p q r β J ω') {w : ℂ}
    (hw : p (ω' 0) = w ^ 2) : ∃ ω, Lf p q r β (J + 1) ω ∧ ω 0 = w :=
  by
  obtain ⟨b1, b2⟩ := S.basic hω
  have hr : 0 < r := one_pos.trans S.one_lt
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hm : MapsTo (fun t : ℂ => r * t) (ball 0 1) (ball 0 r) := fun t ht =>
    by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]; exact mul_lt_of_lt_one_right hr ht
  have hm' : MapsTo (fun l : ℂ => l / r) (ball 0 r) (ball 0 1) := fun l hl =>
    by
    rw [mem_ball_zero_iff] at hl ⊢
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]; exact hl
  obtain ⟨s, s1, s2⟩ :=
    LitRen.Mod.sqrt_ball ((S.li_diff b1 b2).comp (by fun_prop) hm) fun t ht =>
      S.ne_zero (hm ht) hω
  have key :
    ∀ s : ℂ → ℂ,
      DifferentiableOn ℂ s (ball 0 1) →
        (∀ t ∈ ball (0 : ℂ) 1, s t ^ 2 = Li p q (r * t) (ω' (r * t))) →
          Lf p q r β (J + 1) fun l => s (l / r) :=
    fun s s1 s2 =>
    by
    have e : ∀ l ∈ ball (0 : ℂ) r, Li p q l (ω' l) = s (l / r) ^ 2 := fun l hl => by
      rw [s2 _ (hm' hl), mul_div_cancel₀ _ hrc]
    refine ⟨s1.comp (by fun_prop) hm', fun l hl => ?_, ω', hω, e⟩
    have h1 := (S.pair l hl).code (b2 l hl) (e l hl)
    rw [mem_ball_zero_iff]
    nlinarith [(S.pair l hl).lt_one, norm_nonneg (s (l / r))]
  have h0 := s2 0 (mem_ball_self one_pos)
  simp only [Function.comp, mul_zero, li_zero, hw] at h0
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with h | h
  · exact ⟨_, key s s1 s2, by simpa using h⟩
  · exact
      ⟨_, key (-s) s1.neg fun t ht => by rw [Pi.neg_apply, neg_sq]; exact s2 t ht, by
        simp [h]⟩

/-- chains that meet are equal -/
lemma eqOn (S : Mh p q R ρ r β) {J : ℕ} :
    ∀ {ω₁ ω₂ : ℂ → ℂ},
      Lf p q r β J ω₁ →
        Lf p q r β J ω₂ →
          ∀ {l : ℂ}, l ∈ ball (0 : ℂ) r → ω₁ l = ω₂ l → EqOn ω₁ ω₂ (ball 0 r) :=
  by
  induction J with
  | zero => intro ω₁ ω₂ h1 h2 l _ _; rw [show ω₁ = β from h1, show ω₂ = β from h2]; exact fun _ _
      => rfl
  | succ J ih =>
    rintro ω₁ ω₂ ⟨a1, a2, ω₁', a3, a4⟩ ⟨b1, b2, ω₂', b3, b4⟩ l hl e
    have h1 : ω₁' l = ω₂' l :=
      (S.pair l hl).inj (S.sub ((S.basic a3).2 l hl)) (S.sub ((S.basic b3).2 l hl))
        (by rw [a4 l hl, b4 l hl, e])
    have h2 := ih a3 b3 hl h1
    refine
      (convex_ball (0 : ℂ) r).isPreconnected.eq_of_sq_eq a1.continuousOn b1.continuousOn
        (fun t ht => ?_) (fun {t} ht h0 => ?_) hl e
    · rw [Pi.pow_apply, Pi.pow_apply, ← a4 t ht, ← b4 t ht, h2 ht]
    · exact S.ne_zero ht b3 (by rw [b4 t ht, h0]; norm_num)

/-- **the motion of the backward orbit of the fixed point, extended to the plane** -/
theorem mot (S : Mh p q R ρ r β) (hβ : β 0 ≠ 0) (C : Cj p ρ K h y) (C₁ : Cj q ρ K₁ h₁ y₁) :
    ∃ (H : ℂ ≃ₜ ℂ) (b : BeltramiCoeff), IsQCAnalytic H b ∧ b.normInf ≤ 1 / r ∧ (∀ z,
        1 ≤ ‖z‖ → H z = z) ∧ H '' Kp p ⊆ Kp q := by
  have hr : 0 < r := one_pos.trans S.one_lt
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hm : MapsTo (fun t : ℂ => r * t) (ball 0 1) (ball 0 r) := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]; exact mul_lt_of_lt_one_right hr ht
  set E : Set ℂ := {x | ∃ J ω, Lf p q r β J ω ∧ p (ω 0) = x} with hE
  have hch : ∀ x, ∃ ω : ℂ → ℂ, x ∈ E → ∃ J, Lf p q r β J ω ∧ p (ω 0) = x := fun x => by
    by_cases hx : x ∈ E
    · obtain ⟨J, ω, h1⟩ := hx; exact ⟨ω, fun _ => ⟨J, h1⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose W hW using hch
  have h1r : ((1 / r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity), div_lt_one hr]; exact
        S.one_lt
  obtain ⟨H, ⟨b, hb, hHb⟩, h2, h3⟩ := mot_ext' (D := E) (F := fun s x => Li p q (r * s)
      (W x (r * s))) (ρ := 1) (fun x hx => by
      obtain ⟨J, -, e⟩ := hW x hx
      simp only [mul_zero, li_zero]; exact e) (fun x hx => by
      obtain ⟨J, a, -⟩ := hW x hx
      exact (S.li_diff (S.basic a).1 (S.basic a).2).comp (by fun_prop) hm) (fun s hs x hx x' hx' e
          => by
      obtain ⟨J, a, e1⟩ := hW x hx
      obtain ⟨J', a', e1'⟩ := hW x' hx'
      have e2 := (S.pair _ (hm hs)).inj (S.sub ((S.basic a).2 _ (hm hs))) (S.sub ((S.basic a').2 _
          (hm hs))) e
      rw [← e1, ← e1', S.eqOn (S.mono (le_max_left J J') a) (S.mono (le_max_right J J') a')
          (hm hs) e2 S.zero_mem]) (fun s hs x hx => by
      obtain ⟨J, a, -⟩ := hW x hx
      exact ((S.pair _ (hm hs)).bd _ (S.sub ((S.basic a).2 _ (hm hs)))).trans_lt S.pp.lt_one) h1r
  rw [norm_real, Real.norm_of_nonneg (by positivity)] at hb
  refine ⟨H, b, hHb, hb, h3, ?_⟩
  -- the images of the points of the backward orbit
  have h4 : ∀ x ∈ E, H x ∈ Kp q := fun x hx => by
    obtain ⟨J, a, -⟩ := hW x hx
    have e1 : (r : ℂ) * ((1 / r : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [h2 x hx]
    simp only [e1, li_one]
    have := S.code S.one_mem a
    rwa [li_one] at this
  -- density
  have hf0 := S.fix 0 S.zero_mem
  rw [li_zero] at hf0
  have hβ1 := S.mem 0 S.zero_mem
  have hβd : β 0 ∈ Dk ρ := S.pp.dkc hβ1 hf0
  have hbf : f y (h (p (β 0))) = h (p (β 0)) := by rw [← C.dyn _ hβd, ← hf0]
  have hb0 : h (p (β 0)) ≠ 0 := fun e => hβ (S.pp.inj (S.sub hβ1) (S.sub (mem_ball_self one_pos))
      (h.injective (e.trans C.zero.symm)))
  have hEK : h '' E ⊆ FJ y := by
    rw [← C.img]; refine image_mono ?_
    rintro _ ⟨J, ω, a, rfl⟩
    have := S.code S.zero_mem a
    rwa [li_zero] at this
  have h5 := front (E := h '' E) hbf hb0 (mem_image_of_mem h ⟨0, β, rfl, rfl⟩) fun z hz => by
    obtain ⟨x, ⟨J, ω, a1, rfl⟩, e⟩ := hz
    have hz1 : z ∈ FJ y := fj_iff.1 (hEK ⟨_, ⟨J, ω, a1, rfl⟩, e⟩)
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := (C.nb S.pp).2 hz1
    rw [← C.dyn w hw] at e
    obtain ⟨ω', c1, c2⟩ := S.lift a1 (h.injective e)
    exact mem_image_of_mem h ⟨J + 1, ω', c1, by rw [c2]⟩
  rw [← C.img, ← h.image_frontier, ← h.image_closure, image_subset_image_iff h.injective] at h5
  have hQ := C₁.compact
  have h6 : closure E ⊆ H ⁻¹' Kp q := closure_minimal h4 (hQ.isClosed.preimage H.continuous)
  rw [image_subset_iff]
  have h7 : H ⁻¹' Kp q = H.symm '' Kp q := by rw [H.symm.image_eq_preimage_symm]; rfl
  refine hull' C.compact (by rw [h7]; exact hQ.image H.symm.continuous) ?_ (h5.trans h6)
  rw [h7, ← H.symm.image_compl]; exact C₁.full.image _ H.symm.continuous.continuousOn

end Mh
end MLC.TnE
