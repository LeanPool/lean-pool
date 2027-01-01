/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PullB
public import LeanPool.MandelbrotLocalConnectivity.SectA

/-! # The thickened sector and its preimages along the orbit

Third part of the proof of `LitRen.Mil00bS.pull`; see notes-review/Pull-proof.md, 1 to 4.

* `Dat`: the data; `y₃`, `y₄` are the landing points of the rays `t + ℓ/2^n`, `t' - ℓ/2^n` (that
  they agree is proved);
* `Dom`: the thickened sector, below the potential `1`; `Par`: the conditions on its parameters;
* `Lev`: the level `k` of the chain, `W → U` by `f^i`, `k + i = n`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.StarRot

/-! ## General lemmas -/

/-- small connected sets over a small disk -/
lemma iso {G : ℂ → ℂ} (hG : Continuous G) {y x : ℂ} (hf : (G ⁻¹' { y }).Finite) {O : Set ℂ}
    (hO : O ∈ 𝓝 x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ C, IsPreconnected C → x ∈ C → MapsTo G C (ball y ρ) → C ⊆ O :=
  by
  have h1 : O ∩ (G ⁻¹' { y } \ { x })ᶜ ∈ 𝓝 x :=
    inter_mem hO ((hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  obtain ⟨m, hm, h3⟩ : ∃ m > 0, ∀ z ∈ sphere x δ, m ≤ ‖G z - y‖ :=
    by
    obtain ⟨z₀, hz₀, hmin⟩ :=
      (isCompact_sphere x δ).exists_isMinOn (NormedSpace.sphere_nonempty.2 hδ.le)
        ((hG.sub continuous_const).norm.continuousOn (s := sphere x δ) (f := fun z =>
          ‖G z - y‖))
    refine
      ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_), fun z hz => isMinOn_iff.1 hmin z hz⟩
    have h4 := (h2 (sphere_subset_closedBall hz₀)).2
    have h5 : z₀ ≠ x := by rintro rfl; rw [mem_sphere, dist_self] at hz₀; exact hδ.ne hz₀
    exact h4 ⟨h, h5⟩
  filter_upwards [Ioo_mem_nhdsGT hm] with ρ hρ C hC hxC hCm
  refine
    (hC.subset_of_closure_inter_subset isOpen_ball ⟨x, hxC, mem_ball_self hδ⟩ ?_ :
          C ⊆ ball x δ).trans
      fun z hz => (h2 (ball_subset_closedBall hz)).1
  rintro z ⟨hz, hzC⟩
  rcases (mem_closedBall.1 (closure_ball_subset_closedBall hz)).lt_or_eq with h | h
  · exact h
  · have h4 := h3 z h
    have h5 := mem_ball_iff_norm.1 (hCm hzC)
    linarith [hρ.2]

/-- the same at a repelling fixed point, with a contracted disk -/
lemma iso_exp {G : ℂ → ℂ} {y : ℂ} {κ ρ₁ ρ : ℝ} (hκ : 1 < κ)
    (h : ∀ z, ‖z - y‖ ≤ ρ₁ → κ * ‖z - y‖ ≤ ‖G z - y‖) (h0 : 0 < ρ) (hρ : ρ / κ ≤ ρ₁)
    {C : Set ℂ} (hC : IsPreconnected C) (hy : y ∈ C) (hCm : MapsTo G C (ball y ρ)) :
    C ⊆ ball y (ρ / κ) := by
  have hκ0 : 0 < κ := by linarith
  refine
    hC.subset_of_closure_inter_subset isOpen_ball ⟨y, hy, mem_ball_self (by positivity)⟩ ?_
  rintro z ⟨hz, hzC⟩
  have h1 := mem_closedBall_iff_norm.1 (closure_ball_subset_closedBall hz)
  have h2 := h z (h1.trans hρ)
  have h3 := mem_ball_iff_norm.1 (hCm hzC)
  rw [mem_ball_iff_norm, lt_div_iff₀ hκ0]; linarith

variable {r : ℝ → ℝ → ℂ} {K : Set ℂ} {g : ℂ → ℝ} {c y y₃ y₄ : ℂ} {n : ℕ} {t t' : ℝ}

/-- rays near a compact piece of a ray in an open set -/
lemma tube (E : Ex r K) {O : Set ℂ} (hO : IsOpen O) {θ a b : ℝ} (ha : 0 < a)
    (h : ∀ s ∈ Icc a b, r θ s ∈ O) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, |x| < η → ∀ s ∈ Icc a b, r (θ + x) s ∈ O :=
  by
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ s ∈ Icc a b, r (θ + x) s ∈ O :=
    by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h2 : ContinuousAt (fun q : ℝ × ℝ => r q.1 q.2) (θ, s) :=
      E.cont.continuousAt
        ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, mem_Ioi.2 (ha.trans_le hs.1)⟩)
    have h3 : Tendsto (fun q : ℝ × ℝ => (θ + q.1, q.2)) (𝓝 (0, s)) (𝓝 (θ, s)) :=
      by
      have : Continuous fun q : ℝ × ℝ => (θ + q.1, q.2) := by fun_prop
      simpa using this.tendsto (0, s)
    have h4 : (fun q : ℝ × ℝ => r (θ + q.1) q.2) ⁻¹' O ∈ 𝓝 ((0 : ℝ), s) :=
      (h2.tendsto.comp h3) (hO.mem_nhds (h s hs))
    exact h4
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη x hx
  exact h2 (by rw [Real.dist_eq, sub_zero]; exact hx.trans hη.2)

/--
a union of components of the complement of finitely many rays is connected if its points on rays
lie in a connected subset
-/
lemma cut_conn {P : ℂ → ℂ} (X : Dyn r K P g) (hsur : ∀ z ∉ K, ∃ θ t, 0 < t ∧ z = r θ t)
    {Q F T E : Set ℂ} (hF : F.Finite) (hFK : F ⊆ K) (hQ : IsClosed Q)
    (hQr : ∀ z ∈ Q, z ∈ F ∨ ∃ θ t, 0 < t ∧ z = r θ t) (hTQ : T ⊆ Qᶜ)
    (hT : ∀ z ∈ T, connectedComponentIn Qᶜ z ⊆ T) (hE : IsPreconnected E) (hET : E ⊆ T)
    (hr : ∀ α s, 0 < s → r α s ∈ T → r α s ∈ E) : IsPreconnected T :=
  by
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact isPreconnected_empty
  have key : ∀ z ∈ T, ∃ p ∈ connectedComponentIn Qᶜ z, p ∈ E := fun z hz =>
    by
    obtain ⟨α, s, hs, h⟩ := X.comp_ray hsur hF hFK hQ hQr (hTQ hz)
    exact ⟨_, h, hr α s hs (hT z hz h)⟩
  obtain ⟨p, -, hp⟩ := key z₀ hz₀
  refine isPreconnected_of_forall p fun z hz => ?_
  obtain ⟨q, hq, hqE⟩ := key z hz
  exact
    ⟨_, union_subset (hT z hz) hET, Or.inr hp, Or.inl (mem_connectedComponentIn (hTQ hz)),
      isPreconnected_connectedComponentIn.union q hq hqE hE⟩

/-! ## The data -/

/--
the critical value sector `(t, t')` at `y`, which is also a shortest pair of the orbit, and the
landing points of the two new rays
-/
structure Dat (r : ℝ → ℝ → ℂ) (K : Set ℂ) (g : ℂ → ℝ) (c : ℂ) (n : ℕ) (y : ℂ) (t t' : ℝ)
    (y₃ y₄ : ℂ) : Prop where
  X : Dyn r K (f c) g
  hJ : Fib.Janiszewski
  O : Orb r K (f c) n y t t'
  C : Crit r K (f c) n c y t t'
  cK : c ∈ K
  sur : ∀ z ∉ K, ∃ θ s, 0 < s ∧ z = r θ s
  cpt : IsCompact K
  bd : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 1 ≤ g z
  l₃ : Ld r (t + (t' - t) / 2 ^ n) y₃
  l₄ : Ld r (t' - (t' - t) / 2 ^ n) y₄

namespace Dat
variable (A : Dat r K g c n y t t' y₃ y₄)
include A

lemma ell : 0 < t' - t ∧ t' - t < 1 := ⟨by linarith [A.C.lt], by linarith [A.C.pos, A.C.lt_one]⟩

lemma frl : Int.fract (t' - t) = t' - t := Int.fract_eq_self.2 ⟨A.ell.1.le, A.ell.2⟩

lemma g_iter (i : ℕ) (z : ℂ) : g ((f c)^[i] z) = 2 ^ i * g z := by
  by_cases h : z ∈ K
  · rw [A.X.gK _ h, A.X.gK _ (A.X.mem_iter h i), mul_zero]
  · obtain ⟨θ, s, hs, rfl⟩ := A.sur z h
    rw [A.X.step_iter _ _ _ hs, A.X.gr _ _ hs, A.X.gr _ _ (by positivity)]

lemma g_nonneg (z : ℂ) : 0 ≤ g z := by
  by_cases h : z ∈ K
  · rw [A.X.gK _ h]
  · obtain ⟨θ, s, hs, rfl⟩ := A.sur z h; rw [A.X.gr _ _ hs]; exact hs.le

lemma mem_K {z : ℂ} (h : g z = 0) : z ∈ K := by
  by_contra h1
  obtain ⟨θ, s, hs, rfl⟩ := A.sur z h1; rw [A.X.gr _ _ hs] at h; exact hs.ne' h

lemma land_K {θ : ℝ} {x : ℂ} (h : Ld r θ x) : x ∈ K :=
  by
  refine A.mem_K (tendsto_nhds_unique ((A.X.gc.tendsto x).comp h) ?_)
  exact
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (A.X.gr θ s hs).symm)

lemma map₃ : (f c)^[n] y₃ = y := by
  obtain ⟨m, hm⟩ := A.C.per
  have h1 := A.X.ld_iter A.l₃ n
  rw [show (2 : ℝ) ^ n * (t + (t' - t) / 2 ^ n) = t' + m by
      rw [mul_add, hm, mul_div_cancel₀ _ (by positivity)]; ring] at h1
  exact tendsto_nhds_unique h1 (A.X.ld_add m A.C.land')

lemma map₄ : (f c)^[n] y₄ = y :=
  by
  obtain ⟨m, hm⟩ := A.C.per'
  have h1 := A.X.ld_iter A.l₄ n
  rw [show (2 : ℝ) ^ n * (t' - (t' - t) / 2 ^ n) = t + m by
      rw [mul_sub, hm, mul_div_cancel₀ _ (by positivity)]; ring] at h1
  exact tendsto_nhds_unique h1 (A.X.ld_add m A.C.land)

/-- no angle of the orbit is in the arc -/
lemma noarc {k : ℕ} {θ : ℝ} (h : Ld r θ ((f c)^[k] y)) : θ ∉ Ioo t t' := fun h1 =>
  disjoint_left.1 (A.X.orbit_ry A.hJ A.C k h) (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
    (A.X.mem_sec A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one]) h1 one_pos)

variable {k i : ℕ} (hki : k + i = n)
include hki

omit A in
lemma two_pow : (2 : ℝ) ^ i * 2 ^ k = 2 ^ n := by rw [← pow_add, add_comm, hki]

omit A in
lemma ang₃ : (2 : ℝ) ^ k * (t + (t' - t) / 2 ^ n) = 2 ^ k * t + (t' - t) / 2 ^ i := by
  rw [← two_pow hki]; field_simp

omit A in
lemma ang₄ : (2 : ℝ) ^ k * (t' - (t' - t) / 2 ^ n) = 2 ^ k * t' - (t' - t) / 2 ^ i := by
  rw [← two_pow hki]; field_simp

lemma ld₃ : Ld r (2 ^ k * t + (t' - t) / 2 ^ i) ((f c)^[k] y₃) := by
  rw [← ang₃ hki]; exact A.X.ld_iter A.l₃ k

lemma ld₄ : Ld r (2 ^ k * t' - (t' - t) / 2 ^ i) ((f c)^[k] y₄) := by
  rw [← ang₄ hki]; exact A.X.ld_iter A.l₄ k

omit hki in
lemma small (hi : 0 < i) : 0 < (t' - t) / 2 ^ i ∧ 2 * ((t' - t) / 2 ^ i) ≤ t' - t :=
  by
  obtain ⟨h1, h2⟩ := A.ell
  refine ⟨by positivity, ?_⟩
  have h3 : (2 : ℝ) ≤ 2 ^ i := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ i from hi)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

lemma ne₃ (hi : 0 < i) : (f c)^[k] y₃ ≠ (f c)^[k] y := fun h => by
  obtain ⟨h1, h2⟩ := A.small hi
  have h3 := A.O.min k _ _ (A.X.ld_iter A.C.land k) (h ▸ A.ld₃ hki)
  rw [add_sub_cancel_left, Int.fract_eq_self.2 ⟨h1.le, by linarith [A.ell.2]⟩, A.frl] at h3
  linarith [h3 h1, A.ell.1]

lemma ne₄ (hi : 0 < i) : (f c)^[k] y₄ ≠ (f c)^[k] y := fun h => by
  obtain ⟨h1, h2⟩ := A.small hi
  have h3 := A.O.min k _ _ (h ▸ A.ld₄ hki) (A.X.ld_iter A.C.land' k)
  rw [sub_sub_cancel, Int.fract_eq_self.2 ⟨h1.le, by linarith [A.ell.2]⟩, A.frl] at h3
  linarith [h3 h1, A.ell.1]

lemma ne_ang (hi : 0 < i) (j : ℤ) : 2 ^ k * t' - (t' - t) / 2 ^ i ≠ 2 ^ k * t + j := fun h =>
  A.ne₄ hki hi (tendsto_nhds_unique (A.ld₄ hki) (h ▸ A.X.ld_add j (A.X.ld_iter A.C.land k)))

/-- the points of rays to the right of `2^k t` are not in the sector -/
lemma off₃ (hk : 0 < k) (hi : 0 < i) {x s : ℝ} (h0 : 0 < x) (h1 : x ≤ (t' - t) / 2 ^ i)
    (hs : 0 < s) : r (2 ^ k * t + x) s ∉ Sec r y t t' := fun h =>
  by
  obtain ⟨j, h2, h3⟩ :=
    A.X.angle_sec A.hJ A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one]) A.C.land A.C.land'
      hs h
  obtain ⟨m, hm⟩ := A.C.per
  have h4 := A.noarc (A.X.ld_add j (A.X.ld_iter A.C.land k))
  have h5 : 2 ^ k * t + j ≠ t := fun e =>
    A.C.exact k hk (by omega) (-j) (by push_cast; linarith)
  have h6 : 2 ^ k * t + j < t :=
    lt_of_le_of_ne (by by_contra! h6; exact h4 ⟨h6, by linarith⟩) h5
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have h7 := mul_lt_mul_of_pos_left h6 p
  have h8 :=
    mul_lt_mul_of_pos_left (show t < 2 ^ k * t + j + (t' - t) / 2 ^ i by linarith) p
  rw [mul_add _ _ ((t' - t) / 2 ^ i), mul_div_cancel₀ _ p.ne'] at h8
  have h9 : (2 : ℝ) ^ i * (2 ^ k * t + j) = t + m + 2 ^ i * j := by
    rw [mul_add, ← mul_assoc, two_pow hki, hm]
  rw [h9] at h7 h8
  exact
    A.noarc (A.X.ld_add (-(m + 2 ^ i * j)) (A.X.ld_iter A.C.land i))
      ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma off₄ (hk : 0 < k) (hi : 0 < i) {x s : ℝ} (h0 : 0 < x) (h1 : x ≤ (t' - t) / 2 ^ i)
    (hs : 0 < s) : r (2 ^ k * t' - x) s ∉ Sec r y t t' := fun h =>
  by
  obtain ⟨j, h2, h3⟩ :=
    A.X.angle_sec A.hJ A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one]) A.C.land A.C.land'
      hs h
  obtain ⟨m, hm⟩ := A.C.per'
  have h4 := A.noarc (A.X.ld_add j (A.X.ld_iter A.C.land' k))
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have h9 : (2 : ℝ) ^ i * (2 ^ k * t' + j) = t' + m + 2 ^ i * j := by
    rw [mul_add, ← mul_assoc, two_pow hki, hm]
  have h5 : 2 ^ k * t' + j ≠ t' := fun e => by
    -- then `f^k(y) = y`, and the ray `2^k t` is at `y`; the distance of the angles is less than `1`
    have e1 : (f c)^[k] y = y := tendsto_nhds_unique (A.X.ld_iter A.C.land' k) (by
          have := A.X.ld_add (-j) A.C.land'
          rwa [show t' + ((-j : ℤ) : ℝ) = 2 ^ k * t' by push_cast; linarith] at this)
    obtain ⟨b, hb⟩ :=
      A.X.all_fixed A.hJ A.C.mem e1 (fun j _ => A.O.ne j)
        (fun x hx => by obtain ⟨b, hb⟩ := A.O.fx 0 x hx; exact ⟨n, A.C.hn, b, by linarith⟩)
        A.C.land' ⟨-j, by push_cast; linarith⟩ A.C.land
    exact A.C.exact k hk (by omega) b hb
  have h6 : t' < 2 ^ k * t' + j :=
    lt_of_le_of_ne (by by_contra! h6; exact h4 ⟨by linarith, h6⟩) h5.symm
  have h7 := mul_lt_mul_of_pos_left h6 p
  have h8 :=
    mul_lt_mul_of_pos_left (show 2 ^ k * t' + j - (t' - t) / 2 ^ i < t' by linarith) p
  rw [mul_sub _ _ ((t' - t) / 2 ^ i), mul_div_cancel₀ _ p.ne'] at h8
  rw [h9] at h7 h8
  exact
    A.noarc (A.X.ld_add (-(m + 2 ^ i * j)) (A.X.ld_iter A.C.land' i))
      ⟨by push_cast; linarith, by push_cast; linarith⟩

omit hki in
lemma secO : IsOpen (Sec r y t t') :=
  ((A.X.ry_closed A.C.land).union
      (A.X.ry_closed A.C.land')).isOpen_compl.connectedComponentIn

omit hki in
/-- a landing point of a ray outside the sector is outside -/
lemma off_land {θ : ℝ} {x : ℂ} (h : Ld r θ x) (h1 : ∀ s, 0 < s → r θ s ∉ Sec r y t t') :
    x ∉ Sec r y t t' := fun h2 =>
  by
  obtain ⟨s, h3, h4⟩ := ((h.eventually (A.secO.mem_nhds h2)).and self_mem_nhdsWithin).exists
  exact h1 s h4 h3

end Dat

/-! ## The thickened sector -/

/-- the angles and potentials of the thickened sector, from `t` -/
def Comb (ℓ s₀ η : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ q.2 < 1 ∧ ((0 ≤ q.1 ∧ q.1 ≤ ℓ) ∨ (s₀ < q.2 ∧ -η < q.1 ∧ q.1 < ℓ + η))}

lemma comb_conn {ℓ s₀ η : ℝ} (h0 : 0 < ℓ) (h1 : 0 < s₀) (h2 : s₀ < 1) (h3 : 0 < η) :
    IsPreconnected (Comb ℓ s₀ η) :=
  by
  have e : Comb ℓ s₀ η = Icc 0 ℓ ×ˢ Ioo 0 1 ∪ Ioo (-η) (ℓ + η) ×ˢ Ioo s₀ 1 :=
    by
    ext ⟨x, s⟩; simp only [Comb, mem_ofPred_eq, mem_union, mem_prod, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨a, b, c | c⟩
      · exact Or.inl ⟨c, a, b⟩
      · exact Or.inr ⟨c.2, c.1, b⟩
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨b, c, Or.inl a⟩
      · exact ⟨h1.trans b, c, Or.inr ⟨b, a⟩⟩
  rw [e]
  exact
    ((convex_Icc _ _).prod (convex_Ioo _ _)).isPreconnected.union (0, (s₀ + 1) / 2)
      ⟨⟨le_rfl, h0.le⟩, by simp only; linarith, by simp only; linarith⟩
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith, by
        simp only; linarith⟩
      ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected

/--
the sector, two thin sectors about its boundary rays, a disk about its vertex; all below the
potential `1`
-/
def Dom (r : ℝ → ℝ → ℂ) (g : ℂ → ℝ) (y : ℂ) (t t' ρ s₀ η : ℝ) : Set ℂ :=
  {z | z ∈ Sec r y t t' ∧ g z < 1} ∪
      (fun q : ℝ × ℝ => r (t + q.1) q.2) '' (Ioo (-η) (t' - t + η) ×ˢ Ioo s₀ 1) ∪
    ball y ρ

/-- the conditions on the parameters -/
structure Par (r : ℝ → ℝ → ℂ) (g : ℂ → ℝ) (y : ℂ) (t t' ρ s₀ η : ℝ) : Prop where
  ρ0 : 0 < ρ
  s0 : 0 < s₀
  s1 : s₀ < 1
  η0 : 0 < η
  ηl : η < t' - t
  low : ∀ z ∈ ball y ρ, g z < 1
  ray : ∀ s, 0 < s → s ≤ s₀ → r t s ∈ ball y ρ ∧ r t' s ∈ ball y ρ

namespace Dat
variable (A : Dat r K g c n y t t' y₃ y₄) {ρ s₀ η : ℝ} (B : Par r g y t t' ρ s₀ η)
include A B

lemma comb_dom {q : ℝ × ℝ} (h : q ∈ Comb (t' - t) s₀ η) :
    r (t + q.1) q.2 ∈ Dom r g y t t' ρ s₀ η :=
  by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases h4 : s₀ < q.2
  · refine Or.inl (Or.inr ⟨q, ⟨?_, h4, h2⟩, rfl⟩)
    rcases h3 with h3 | h3
    · exact ⟨by linarith [B.η0], by linarith [B.η0]⟩
    · exact h3.2
  · have h3 := h3.resolve_right fun h => h4 h.1
    have h5 := B.ray q.2 h1 (not_lt.1 h4)
    rcases h3.1.eq_or_lt with h6 | h6
    · exact Or.inr (by rw [← h6, add_zero]; exact h5.1)
    · rcases h3.2.eq_or_lt with h7 | h7
      · exact Or.inr (by rw [h7, add_sub_cancel]; exact h5.2)
      · exact
          Or.inl
            (Or.inl
              ⟨A.X.mem_sec A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one])
                  ⟨by linarith, by linarith⟩ h1,
                by rw [A.X.gr _ _ h1]; exact h2⟩)

omit B in
lemma sec_low : IsPreconnected {z | z ∈ Sec r y t t' ∧ g z < 1} :=
  by
  have X := A.X
  have h1 : t' < t + 1 := by linarith [A.C.pos, A.C.lt_one]
  have hyK := A.C.mem
  refine
    cut_conn X A.sur (Q := ry r y t ∪ ry r y t' ∪ {z | g z = 1}) (F := { y }) (E :=
      (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo t t' ×ˢ Ioo 0 1)) (by simp) (by simpa using hyK)
      (((X.ry_closed A.C.land).union (X.ry_closed A.C.land')).union
        (isClosed_eq X.gc continuous_const))
      ?_ ?_ ?_ ?_ ?_ ?_
  · rintro z ((h | h) | h)
    · rcases h with h | ⟨s, hs, rfl⟩; exacts [Or.inl h, Or.inr ⟨_, s, hs, rfl⟩]
    · rcases h with h | ⟨s, hs, rfl⟩; exacts [Or.inl h, Or.inr ⟨_, s, hs, rfl⟩]
    · exact
        Or.inr
          (A.sur z fun hz => by rw [mem_ofPred_eq, X.gK z hz] at h; exact zero_ne_one h)
  · rintro z ⟨h2, h3⟩ (h4 | h4)
    · exact connectedComponentIn_subset _ _ h2 h4
    · exact h3.ne h4
  · rintro z ⟨h2, h3⟩ w hw
    have hz := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩)
    refine
      ⟨comp_sub (X.avoid hyK h1 ⟨by linarith [A.C.lt], by linarith [A.C.lt]⟩ one_pos)
          isPreconnected_connectedComponentIn
          (fun v hv h => (connectedComponentIn_subset _ _ hv : v ∈ (_ : Set ℂ)ᶜ) (Or.inl h))
          hz h2 hw,
        ?_⟩
    by_contra! h4
    obtain ⟨v, hv, hv'⟩ :=
      isPreconnected_connectedComponentIn.intermediate_value hz hw X.gc.continuousOn
        ⟨h3.le, h4⟩
    exact connectedComponentIn_subset _ _ hv (Or.inr hv')
  · exact
      ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
        (X.cont.mono fun q hq => ⟨mem_univ _, hq.2.1⟩)
  · rintro _ ⟨q, ⟨h2, h3⟩, rfl⟩
    exact ⟨X.mem_sec hyK A.C.lt h1 h2 h3.1, by rw [X.gr _ _ h3.1]; exact h3.2⟩
  · rintro α s hs ⟨h2, h3⟩
    obtain ⟨j, hj⟩ := X.angle_sec A.hJ hyK A.C.lt h1 A.C.land A.C.land' hs h2
    exact ⟨(α + j, s), ⟨hj, hs, by rwa [X.gr _ _ hs] at h3⟩, X.add _ _ hs⟩

lemma dom_open : IsOpen (Dom r g y t t' ρ s₀ η) :=
  by
  refine ((A.secO.inter (isOpen_lt A.X.gc continuous_const)).union ?_).union isOpen_ball
  have h1 :
    (fun q : ℝ × ℝ => r (t + q.1) q.2) '' (Ioo (-η) (t' - t + η) ×ˢ Ioo s₀ 1) =
      (fun q : ℝ × ℝ => r q.1 q.2) '' (Ioo (t - η) (t' + η) ×ˢ Ioo s₀ 1) :=
    by
    ext z; constructor
    · rintro ⟨q, ⟨⟨a, b⟩, c⟩, rfl⟩;
      exact ⟨(t + q.1, q.2), ⟨⟨by simp only; linarith, by simp only; linarith⟩, c⟩, rfl⟩
    · rintro ⟨q, ⟨⟨a, b⟩, c⟩, rfl⟩;
      exact ⟨(q.1 - t, q.2), ⟨⟨by simp only; linarith, by simp only; linarith⟩, c⟩, by simp⟩
  rw [h1]
  exact
    A.X.opn _ (fun q hq => ⟨mem_univ _, mem_Ioi.2 (B.s0.trans hq.2.1)⟩)
      (isOpen_Ioo.prod isOpen_Ioo)

lemma dom_low {z : ℂ} (h : z ∈ Dom r g y t t' ρ s₀ η) : g z < 1 := by
  rcases h with (h | ⟨q, hq, rfl⟩) | h
  · exact h.2
  · simp only; rw [A.X.gr _ _ (B.s0.trans hq.2.1)]; exact hq.2.2
  · exact B.low z h

lemma dom_conn : IsPreconnected (Dom r g y t t' ρ s₀ η) :=
  by
  have h0 := A.ell.1
  have hc :=
    (comb_conn h0 B.s0 B.s1 B.η0).image (fun q : ℝ × ℝ => r (t + q.1) q.2)
      (A.X.cont.comp (f := fun q : ℝ × ℝ => (t + q.1, q.2)) (by fun_prop) fun q hq =>
        ⟨mem_univ _, hq.1⟩)
  have e :
    Dom r g y t t' ρ s₀ η =
      {z | z ∈ Sec r y t t' ∧ g z < 1} ∪
          (fun q : ℝ × ℝ => r (t + q.1) q.2) '' Comb (t' - t) s₀ η ∪
        ball y ρ :=
    by
    refine
      Subset.antisymm ?_
        (union_subset (union_subset (fun z hz => Or.inl (Or.inl hz)) ?_) fun z hz =>
          Or.inr hz)
    · rintro z ((h | ⟨q, hq, rfl⟩) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨q, ⟨B.s0.trans hq.2.1, hq.2.2, Or.inr ⟨hq.2.1, hq.1⟩⟩, rfl⟩)
      · exact Or.inr h
    · rintro _ ⟨q, hq, rfl⟩; exact A.comb_dom B hq
  have s2 : s₀ / 2 < 1 := by linarith [B.s1, B.s0]
  have s3 : 0 < s₀ / 2 := by linarith [B.s0]
  rw [e]
  have hm : r (t + (t' - t) / 2) (s₀ / 2) ∈ {z | z ∈ Sec r y t t' ∧ g z < 1} :=
    ⟨A.X.mem_sec A.C.mem A.C.lt (by linarith [A.C.pos, A.C.lt_one])
        ⟨by linarith, by linarith⟩ s3,
      by rw [A.X.gr _ _ s3]; exact s2⟩
  have hm' :
    r (t + (t' - t) / 2) (s₀ / 2) ∈
      (fun q : ℝ × ℝ => r (t + q.1) q.2) '' Comb (t' - t) s₀ η :=
    ⟨((t' - t) / 2, s₀ / 2),
      ⟨s3, s2, Or.inl ⟨by simp only; linarith, by simp only; linarith⟩⟩, rfl⟩
  have h1 : r (t + 0) (s₀ / 2) ∈ (fun q : ℝ × ℝ => r (t + q.1) q.2) '' Comb (t' - t) s₀ η :=
    ⟨(0, s₀ / 2), ⟨s3, s2, Or.inl ⟨le_rfl, h0.le⟩⟩, rfl⟩
  exact
    (A.sec_low.union _ hm hm' hc).union _ (Or.inr h1)
      (by rw [add_zero]; exact (B.ray _ s3 (by linarith [B.s0])).1)
      (convex_ball _ _).isPreconnected

lemma dom_fill : ∃ N R, Fill (Dom r g y t t' ρ s₀ η) N y R ∧ ∀ z, 1 ≤ g z → z ∈ N :=
  by
  obtain ⟨R, hR⟩ := A.bd
  have h1 : ∀ z, 1 ≤ g z → z ∈ (Dom r g y t t' ρ s₀ η)ᶜ := fun z hz h =>
    (A.dom_low B h).not_ge hz
  have h2 : ∀ z, 1 ≤ g z → z ∈ (fun q : ℝ × ℝ => r q.1 q.2) '' (univ ×ˢ Ici 1) :=
    fun z hz =>
    by
    obtain ⟨θ, s, hs, rfl⟩ := A.sur z fun h => by rw [A.X.gK z h] at hz; linarith
    rw [A.X.gr _ _ hs] at hz; exact ⟨(θ, s), ⟨mem_univ _, hz⟩, rfl⟩
  have h3 : ∀ q ∈ (univ : Set ℝ) ×ˢ Ici (1 : ℝ), 1 ≤ g (r q.1 q.2) := fun q hq => by
    rw [A.X.gr _ _ (one_pos.trans_le hq.2)]; exact hq.2
  have h4 : ∀ z, 1 ≤ g z → z ∈ connectedComponentIn (Dom r g y t t' ρ s₀ η)ᶜ (r 0 1) :=
    fun z hz =>
    by
    refine
      ((isPreconnected_univ.prod isPreconnected_Ici).image (fun q : ℝ × ℝ => r q.1 q.2)
            (A.X.cont.mono fun q hq =>
              ⟨mem_univ _, one_pos.trans_le hq.2⟩)).subset_connectedComponentIn
        ⟨(0, 1), ⟨mem_univ _, self_mem_Ici⟩, rfl⟩ ?_ (h2 z hz)
    rintro _ ⟨q, hq, rfl⟩; exact h1 _ (h3 q hq)
  exact
    ⟨_, R,
      ⟨A.dom_open B, A.dom_conn B, Or.inr (mem_ball_self B.ρ0),
        ⟨r 0 1, h1 _ (by rw [A.X.gr _ _ one_pos]), rfl⟩, fun z hz => h4 z (hR z hz)⟩,
      h4⟩

end Dat
end MLC.LitRen
