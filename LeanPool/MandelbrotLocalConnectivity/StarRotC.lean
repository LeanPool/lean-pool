/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.StarRotB
public import LeanPool.MandelbrotLocalConnectivity.ParamFactsB
public import LeanPool.MandelbrotLocalConnectivity.PrimModel
public import LeanPool.MandelbrotLocalConnectivity.Collars
public import LeanPool.MandelbrotLocalConnectivity.CoverF

/-!
# `Prim.StarFacts.rot` is a theorem

`rot`: the field `rot` of `Prim.StarFacts`, word for word, for every `a ∈ M`. `starFacts`:
`Prim.StarFacts R a` from its other field `sep`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.StarRot
open MLC.FinOrb (Gr Gr_f Gr_nonneg)
open MLC.Prim (fill star)

variable {R : ℂ → ℝ → ℝ → ℂ} {Y : ℂ → ℂ → ℂ} {a : ℂ}

lemma Gr_fill {w : ℂ} (h : w ∈ fill a) : Gr a w = 0 := by
  have h' : Bornology.IsBounded (range fun n : ℕ => (f a)^[n] w) := h
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 h'
  exact CoverFacts.Gr_zero_of one_pos (B := B) fun j => hB _ ⟨1 * j, rfl⟩

lemma zero_fill (ha : a ∈ M) : (0 : ℂ) ∈ fill a := ha

/-- the angle and the potential are open coordinates outside `K` -/
lemma rayG_open (hY : RecordWire.Boe Y) (h0 : Gr a 0 = 0) {O : Set (ℝ × ℝ)}
    (hO : O ⊆ univ ×ˢ Ioi (0 : ℝ)) (hOo : IsOpen O) :
    IsOpen ((fun q : ℝ × ℝ => Crossing.rayG (fun w => Y w a) q.1 q.2) '' O) :=
  by
  let e : ℝ × ℝ → ℂ := fun q => q.2 + 2 * π * I * q.1
  let O' : Set ℂ := {ζ | (ζ.im / (2 * π), ζ.re) ∈ O}
  have hO' : IsOpen O' :=
    hOo.preimage (f := fun ζ : ℂ => (ζ.im / (2 * π), ζ.re)) (by fun_prop)
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  have he :
    ∀ θ t : ℝ, (t + 2 * π * I * θ : ℂ).re = t ∧ (t + 2 * π * I * θ : ℂ).im = 2 * π * θ :=
    fun θ t => by constructor <;> simp
  have h1 :
    (fun q : ℝ × ℝ => Crossing.rayG (fun w => Y w a) q.1 q.2) '' O =
      (fun ζ => Y (exp ζ) a) '' O' :=
    by
    ext z; constructor
    · rintro ⟨⟨θ, t⟩, h, rfl⟩
      refine ⟨t + 2 * π * I * θ, ?_, rfl⟩
      change (_, _) ∈ O
      rw [(he θ t).1, (he θ t).2, mul_div_cancel_left₀ _ hp]; exact h
    · rintro ⟨ζ, h, rfl⟩
      refine ⟨_, h, ?_⟩
      simp only [Crossing.rayG]
      congr 2
      apply Complex.ext
      · rw [(he _ _).1]
      · rw [(he _ _).2]; field_simp
  have hre : ∀ ζ ∈ O', 0 < ζ.re := fun ζ h => (hO h).2
  have hw : ∀ w ∈ exp '' O', 1 < ‖w‖ := by
    rintro _ ⟨ζ, h, rfl⟩
    rw [norm_exp]
    exact Real.one_lt_exp_iff.2 (hre ζ h)
  let U : Set ℂ := (closedBall (0 : ℂ) 1)ᶜ
  have hUm : ∀ w ∈ U, 1 < ‖w‖ := fun w h => by simpa [U] using h
  have hdom : ∀ w ∈ U, Gr a 0 < Real.log ‖w‖ := fun w h => by
    rw [h0]
    exact Real.log_pos (hUm w h)
  have han : AnalyticOnNhd ℂ (fun w => Y w a) U := fun w h =>
    AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun w : ℂ => (w, a))
      (hY.an w a (hUm w h) (hdom w h)) (analyticAt_id.prod analyticAt_const)
  rw [h1,
    show (fun ζ => Y (exp ζ) a) '' O' = (fun w => Y w a) '' (exp '' O') by rw [image_image]]
  rcases han.is_constant_or_isOpen (Pseudo.conn_ext one_pos).isPreconnected with ⟨v, h2⟩ |
    h2
  · exfalso
    have m2 : (2 : ℂ) ∈ U := by simp [U]
    have m3 : (3 : ℂ) ∈ U := by simp [U]
    have :=
      hY.inj 2 3 a (hUm _ m2) (hdom _ m2) (hUm _ m3) (hdom _ m3)
        ((h2 _ m2).trans (h2 _ m3).symm)
    norm_num at this
  · exact h2 _ (fun w h => by have := hw w h; simpa [U] using this) (isOpenMap_exp _ hO')

/-- the external rays of `f_a`, `a ∈ M`, form a system `Dyn` -/
theorem dyn (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (ha : a ∈ M) : Dyn (R a) (fill a) (f a) (Gr a) :=
  by
  have h0 : Gr a 0 = 0 := Gr_fill (zero_fill ha)
  have gc : Continuous (Gr a) := Delay.Gr_continuous a
  have gr : ∀ θ t, 0 < t → Gr a (R a θ t) = t := fun θ t ht =>
    by
    have h1 : ‖exp (t + 2 * π * I * θ)‖ = Real.exp t := Crossing.norm_exp_ray θ t
    rw [hRY a ha θ t ht, Crossing.rayG,
      hY.gr _ _ (by rw [h1]; exact Real.one_lt_exp_iff.2 ht)
        (by rw [h1, Real.log_exp, h0]; exact ht),
      h1, Real.log_exp]
  refine
    { cont := ?_, opn := fun O hO hOo => ?_, inj := hR.inj a ha, inf := fun B hB => ?_,
      esc := fun θ t ht => hR.esc a ha θ t ht, step := hR.step a ha,
      neg := fun θ t ht => ?_, Pc := Prim.f_cont a, gc := gc, gr := gr,
      gK := fun w hw => Gr_fill hw, PK := fun w hw => Prim.fill_iff.2 hw,
      nK := fun w hw => Prim.fill_neg hw }
  · exact
      hR.cont.comp (f := fun q : ℝ × ℝ => (a, q.1, q.2)) (by fun_prop) fun q hq =>
        ⟨ha, mem_univ _, hq.2⟩
  · rw [show
        (fun q : ℝ × ℝ => R a q.1 q.2) '' O =
          (fun q : ℝ × ℝ => Crossing.rayG (fun w => Y w a) q.1 q.2) '' O
        from image_congr fun q hq => hRY a ha _ _ (hO hq).2]
    exact rayG_open hY h0 hO hOo
  · obtain ⟨C, hC⟩ := (hB.isCompact_closure.image gc).bddAbove
    refine ⟨C + 1, fun θ t h1 ht h2 => ?_⟩
    have := hC ⟨_, subset_closure h2, rfl⟩
    rw [gr θ t ht] at this; linarith
  · have := Prim.ray_half hR ha (2 * θ) ht
    rwa [show (2 * θ + 1) / 2 = θ + 1 / 2 by ring, show 2 * θ / 2 = θ by ring] at this

/-- landing in the two parametrizations -/
lemma lands_iff
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (ha : a ∈ M) {θ : ℝ} {y : ℂ} (h : Pseudo.Lands R a θ y) : Centers.Lands Y a θ y :=
  by
  have h1 : Tendsto (fun d : ℝ => (2 : ℝ) ^ (-d)) atTop (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun d => Real.rpow_pos_of_pos two_pos _⟩
    exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp tendsto_neg_atTop_atBot
  refine (Tendsto.comp h h1).congr fun d => ?_
  simp only [Function.comp]
  rw [hRY a ha θ _ (Real.rpow_pos_of_pos two_pos _), Crossing.rayG, Centers.ray, Centers.wd,
    Centers.uc, Complex.exp_add, Complex.ofReal_exp]

/--
the orbit of a fixed point of `P^n` with nonzero multiplier does not meet the critical point
-/
lemma orbit_ne {n : ℕ} {y : ℂ} (h : deriv (f a)^[n] y ≠ 0) : ∀ j < n, (f a)^[j] y ≠ 0 :=
  fun j hj h1 => by
  refine h ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + (1 + j) := ⟨n - (1 + j), by omega⟩
  have h2 : HasDerivAt (f a) 0 ((f a)^[j] y) :=
    by
    rw [h1]
    have : HasDerivAt (fun w : ℂ => w ^ 2 + a) (2 * (0 : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).pow 2).add_const a
    rw [mul_zero] at this; exact this
  have h3 := h2.comp y (Pseudo.f_iter_diff a j y).hasDerivAt
  have h4 := (Pseudo.f_iter_diff a k (f a ((f a)^[j] y))).hasDerivAt.comp y h3
  have e : (f a)^[k + (1 + j)] = (f a)^[k] ∘ (f a ∘ (f a)^[j]) := by
    rw [Function.iterate_add, Function.iterate_add]; rfl
  rw [e, h4.deriv]; ring

/--
**The field `rot` of `Prim.StarFacts` for every `a ∈ M`** ([Jas26a, proof of Lemma A.3]). -/
theorem rot (_hRM : Ident.RiemannMapping) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (ha : a ∈ M) :
    ∀ y ∈ fill a,
      ∀ n,
        0 < n →
          (f a)^[n] y = y →
            1 < ‖deriv (f a)^[n] y‖ →
              ∃ N ∈ 𝓝 y,
                ∀ u ∈ N,
                  u ∈ fill a →
                    u ≠ y →
                      (f a)^[n] u ∈ connectedComponentIn (star R a y)ᶜ u →
                        ∀ θ, Pseudo.Lands R a θ y → ∃ k : ℤ, 2 ^ n * θ = θ + k :=
  by
  intro y hy n hn hyn hrep
  have h0 :=
    orbit_ne (a := a) (n := n) (y := y) (fun h => by rw [h, norm_zero] at hrep; linarith)
  exact
    (dyn hR hY hRY ha).rot RayL.janiszewski hy hyn (Near.iter_locInj a n h0) h0 fun θ hθ =>
      ((hRL Y (ParamFacts.ext_of_boe hY) a (Gr_fill (zero_fill ha)) θ).2 y n hn hyn
        (Or.inl hrep) (lands_iff hRY ha hθ))

/--
**PROVED where used** (`TnN.sepFact`) [McM94, Corollary 6.7 and its proof] (the statement counts
the components of `K − {x}`, one for each of the `n` rays at `x`; that different components lie in
different sectors is its proof: "The n rays separate K − {x} into n pieces"): the field `sep` of
`Prim.StarFacts`, unchanged. If `x, w ∈ K(P) \ {v}` lie in different components of
`K(P) \ {v}`, they lie in different sectors of the star at `v`, for `v` that `P^l` maps to a
repelling periodic point.
-/
def SepFact (R : ℂ → ℝ → ℝ → ℂ) (a : ℂ) : Prop :=
  ∀ v ∈ fill a,
    v ∉ interior (fill a) →
      ∀ l n,
        0 < n →
          (f a)^[n] ((f a)^[l] v) = (f a)^[l] v →
            1 < ‖deriv (f a)^[n] ((f a)^[l] v)‖ →
              ∀ x ∈ fill a \ { v },
                ∀ w ∈ fill a \ { v },
                  w ∉ connectedComponentIn (fill a \ { v }) x →
                    w ∉ connectedComponentIn (star R a v)ᶜ x

/-- **`Prim.StarFacts` from its field `sep` alone.** -/
theorem starFacts (hRM : Ident.RiemannMapping) (hR : Pseudo.Rays R) (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (ha : a ∈ M) (hsep : SepFact R a) : Prim.StarFacts R a :=
  ⟨hsep, rot hRM hR hY hRY hRL ha⟩

/-- the field `star` of `PrimRest` from `SepFact` at the centers of the primitive copies -/
theorem star_cen {T : TuningData} (hRM : Ident.RiemannMapping) (hR : Pseudo.Rays R)
    (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hRL : Centers.RaysLand) (hsep : ∀ w i, ¬T.satellite i → SepFact R (HC.cen T w i)) :
    ∀ w i, ¬T.satellite i → Prim.StarFacts R (HC.cen T w i) := fun w i hi =>
  starFacts hRM hR hY hRY hRL (T.comp (w ++ [i]) ⟨0, zero_mem_M⟩).property (hsep w i hi)

end MLC.StarRot
