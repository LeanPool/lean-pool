/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlB
public import LeanPool.MandelbrotLocalConnectivity.TnJA
public import LeanPool.MandelbrotLocalConnectivity.PtJ
public import LeanPool.MandelbrotLocalConnectivity.PwE

/-! # Which strip does an arc end in? (Part B, package B7/B8, the cycle of lines, I)

`Y` = a full continuum, `W ⊇ Y` = a bounded simply connected domain (`Nd`), `p` = the universal
covering of `Ω ⊇ W \ Y`, `P : S h → Ω` = the annular covering at `Y`, `l : S h → 𝔻` a lift of `P`
(`Lfs`).
`W \ Y` is an annulus. So the arcs in `W \ Y` that start at a given point and tend to `Y` all end
in one lifted strip, up to `z ↦ z + n`. No homotopies are needed.

* `Cv`: the covering `M` of `W \ Y` by a strip, with its lift `Λ` to the disk; `exists_cv`;
  `Cv.sub`: `Λ` is onto a component of `p⁻¹(W \ Y)`;
* `Can p P h Y W u₀ l`: `l` is the strip that is reached from `u₀` in `p⁻¹(W \ Y)`; `exists_can`,
  `can_unique`, `can_two`; `arc_end`: arcs in `W \ Y` from `u₀` to `Y` end in it;
* `follow`: if `G` maps the component for `Y₁` into that for `Y₂` and the degree is right, then
  `Foll G l₁ l₂`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

/-! ## 1. Simply connected neighbourhoods -/

/-- bounded simply connected domains -/
structure Nd (W : Set ℂ) : Prop where
  opn : IsOpen W
  conn : IsConnected W
  bdd : Bornology.IsBounded W
  sc : IsSimplyConnected W

variable {Y W Ω : Set ℂ} {p P M Λ l l' : ℂ → ℂ} {h m : ℝ} {u₀ z₀ : ℂ}

lemma Nd.hull (H : Nd W) : Unif.Hull W := fun K hK hc x hx hb =>
  by
  by_contra hxW
  obtain ⟨l, l1, l2⟩ :=
    exists_continuousOn_eqOn_exp_comp H.sc H.opn (g := fun z => z - x) (by fun_prop)
      (by rintro ⟨z, hz, e⟩; exact hxW ((sub_eq_zero.1 e : z = x) ▸ hz))
  exact Sides.unbounded_of_log hc hx (l := l) (l1.mono hK) (fun z hz => l2 (hK hz)) hb

lemma Nd.exists_log (H : Nd W) {g : ℂ → ℂ} (hg : ContinuousOn g W) (h0 : ∀ z ∈ W, g z ≠ 0) :
    ∃ l : ℂ → ℂ, ContinuousOn l W ∧ ∀ z ∈ W, exp (l z) = g z :=
  by
  obtain ⟨l, l1, l2⟩ :=
    exists_continuousOn_eqOn_exp_comp H.sc H.opn hg (by rintro ⟨z, hz, e⟩; exact h0 z hz e)
  exact ⟨l, l1, fun z hz => l2 hz⟩

/-- a full continuum has small simply connected neighbourhoods -/
lemma exists_nd {Q U : Set ℂ} (hQ : Cont Q) (hU : IsOpen U) (h : Q ⊆ U) :
    ∃ W, Nd W ∧ Q ⊆ W ∧ W ⊆ U :=
  by
  obtain ⟨R, hR⟩ := hQ.cpt.isBounded.subset_ball (0 : ℂ)
  obtain ⟨W, w1, w2, w3, w4⟩ :=
    Tn.nbhd hQ.cpt hQ.full (hU.inter (isOpen_ball (x := (0 : ℂ)) (ε := R)))
      (subset_inter h hR)
  obtain ⟨x, hx⟩ := hQ.conn.nonempty
  exact
    ⟨connectedComponentIn W x,
      ⟨w1.connectedComponentIn, isConnected_connectedComponentIn_iff.2 (w2 hx),
        isBounded_ball.subset
          ((connectedComponentIn_subset _ _).trans (w3.trans inter_subset_right)),
        w4 x (w2 hx)⟩,
      hQ.conn.isPreconnected.subset_connectedComponentIn hx w2,
      (connectedComponentIn_subset _ _).trans (w3.trans inter_subset_left)⟩

/-! ## 2. The covering of the annulus -/

/-- the covering `M` of `W \ Y` by a strip and its lift `Λ` to the disk -/
structure Cv (p : ℂ → ℂ) (Y W : Set ℂ) (u₀ : ℂ) (m : ℝ) (M Λ : ℂ → ℂ) (z₀ : ℂ) : Prop where
  ac : AC Y (W \ Y) M m
  inj : ∀ z ∈ S m, ∀ w ∈ S m, M z = M w → ∃ n : ℤ, w = z + n
  cont : ContinuousOn Λ (S m)
  lt : ∀ z ∈ S m, ‖Λ z‖ < 1
  eq : ∀ z ∈ S m, p (Λ z) = M z
  mem : z₀ ∈ S m
  base : Λ z₀ = u₀

lemma exists_cv (hp : Univ Ω p) (hΩ : IsOpen Ω) (hW : Nd W) (hY : Cont Y) (hYW : Y ⊆ W)
    (hWΩ : W \ Y ⊆ Ω) (hu : ‖u₀‖ < 1) (hu' : p u₀ ∈ W \ Y) :
    ∃ m M Λ z₀, Cv p Y W u₀ m M Λ z₀ :=
  by
  obtain ⟨m, M, -, A⟩ :=
    Pw.exists_annular_family hW.opn hW.conn hW.bdd (K := fun _ : Unit => Y)
      (fun _ => hY.cpt) (fun _ => hY.conn) (fun _ => hY.full) (fun _ => hY.ntr)
      (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => hYW) ()
  rw [iUnion_const] at A
  obtain ⟨z₀, hz, e⟩ := A.surj _ hu'
  obtain ⟨Λ, h1, h2, h3, h4⟩ :=
    hp.lift_convex hΩ (convex_S m) A.diff.continuousOn (A.maps.mono_right hWΩ) hz hu e.symm
  exact
    ⟨m, M, Λ, z₀, A,
      Fl.ann hW.opn hW.conn hW.bdd hW.hull hYW hY.cpt hY.conn hY.full hY.ntr A, h1, h2, h3,
      hz, h4⟩

namespace Cv
variable (C : Cv p Y W u₀ m M Λ z₀)
include C

/-- `Λ` is onto a component of `p⁻¹(W \ Y)` -/
lemma sub (hp : Univ Ω p) (hW : IsOpen (W \ Y)) {A : Set ℂ} (hA : IsPreconnected A)
    (h1 : ∀ x ∈ A, ‖x‖ < 1) (h2 : MapsTo p A (W \ Y)) (h3 : (A ∩ Λ '' S m).Nonempty) :
    A ⊆ Λ '' S m :=
  by
  have key :
    ∀ x,
      ‖x‖ < 1 → p x ∈ W \ Y → ∃ r > 0, ∀ y ∈ ball x r, y ∈ Λ '' S m → ball x r ⊆ Λ '' S m :=
    fun x hx hpx =>
    by
    have hO : IsOpen (ball (0 : ℂ) 1 ∩ p ⁻¹' (W \ Y)) :=
      hp.diff.continuousOn.isOpen_inter_preimage isOpen_ball hW
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hO x ⟨mem_ball1.2 hx, hpx⟩
    refine ⟨r, hr, fun y hy ⟨w, hw, e⟩ => ?_⟩
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      C.ac.lift (ball x r) (convex_ball _ _) p
        (hp.diff.continuousOn.mono fun z hz => (hs hz).1) (fun z hz => (hs hz).2) y hy w hw
        (by rw [← C.eq w hw, e])
    have :=
      lift_eq (convex_ball x r).isPreconnected (q := p) (f := fun z => Λ (G z)) (g := id)
        (C.cont.comp g1 g2) continuousOn_id (fun z hz => hp.inj_near (C.lt _ (g2 hz)))
        (fun z hz => by rw [C.eq _ (g2 hz), g3 z hz]; rfl) hy (by simp only [g4, e]; rfl)
    exact fun z hz => ⟨G z, g2 hz, this z hz⟩
  have hpm : ∀ w ∈ S m, p (Λ w) ∈ W \ Y := fun w hw => by rw [C.eq w hw]; exact C.ac.maps hw
  have hop : IsOpen (Λ '' S m) :=
    Metric.isOpen_iff.2
      (by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨r, hr, h⟩ := key _ (C.lt w hw) (hpm w hw)
        exact ⟨r, hr, h _ (mem_ball_self hr) (mem_image_of_mem _ hw)⟩)
  refine hA.subset_of_closure_inter_subset hop h3 ?_
  rintro x ⟨hx, hxA⟩
  obtain ⟨r, hr, h⟩ := key x (h1 x hxA) (h2 hxA)
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.1 hx r hr
  exact h y (by rwa [mem_ball, dist_comm]) hy (mem_ball_self hr)

end Cv

/-! ## 3. Turns -/

/-- the turn of an annular covering, by a logarithm -/
lemma ac_log {Z : Set ℂ} (A : AC Y Z P h) (hY : Cont Y) (hd : Disjoint Y Z)
    (ho : IsOpen (Y ∪ Z)) {y : ℂ} (hy : y ∈ Y) :
    ∃ L : ℂ → ℂ,
      ContinuousOn L (S h) ∧
        (∀ z ∈ S h, exp (L z) = P z - y) ∧ ∀ z ∈ S h, L (z + 1) = L z - 2 * π * I :=
  by
  obtain ⟨φ, Θ, E⟩ := hER _ hY.cpt hY.conn hY.full hY.ntr
  obtain ⟨F, f1, f2, f3⟩ := FunnelFacts.AC_turn A E hd ho hy
  exact
    ⟨fun z => -(2 * π * I) * F z, continuousOn_const.mul f1, f2, fun z hz => by
      simp only [f3 z hz]; ring⟩

lemma exp_near (x : ℂ) : ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn exp V :=
  by
  refine ⟨ball x 1, isOpen_ball, mem_ball_self one_pos, fun a ha b hb e => ?_⟩
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e
  have h1 : dist a b < 2 := by
    have htriangle := dist_triangle_right a b x
    have ha' := mem_ball.1 ha
    have hb' := mem_ball.1 hb
    linarith
  rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast,
    Complex.norm_mul, Complex.norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at h1
  norm_num at h1
  have : |(n : ℝ)| < 1 := by
    have := Real.pi_gt_three; have h0 := abs_nonneg (n : ℝ)
    nlinarith
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn, this]; simp

/-- two logarithms of one function have the same increments -/
lemma log_incr {T : Set ℂ} (hT : IsPreconnected T) {L L' : ℂ → ℂ} (h1 : ContinuousOn L T)
    (h2 : ContinuousOn L' T) (he : ∀ z ∈ T, exp (L z) = exp (L' z)) {z w : ℂ} (hz : z ∈ T)
    (hw : w ∈ T) : L w - L z = L' w - L' z :=
  by
  have :=
    lift_eq hT (q := exp) (f := L) (g := fun x => L' x + (L z - L' z)) h1
      (h2.add continuousOn_const) (fun x _ => exp_near _)
      (fun x hx => by
        rw [exp_add, exp_sub, he z hz, div_self (exp_ne_zero _), mul_one, he x hx])
      hz (by ring) w hw
  rw [this]; ring

lemma low_mem {t : ℝ} (ht : 0 < t) : (t / 2 * I : ℂ) ∈ S t ∧ (t / 2 * I : ℂ).im = t / 2 := by
  have h : (t / 2 * I : ℂ).im = t / 2 := by simp
  exact ⟨⟨by rw [h]; linarith, by rw [h]; linarith⟩, h⟩

lemma shift_int {m : ℝ} {L : ℂ → ℂ} {c : ℂ} (h : ∀ z ∈ S m, L (z + 1) = L z + c) (n : ℤ) :
    ∀ z ∈ S m, L (z + n) = L z + n * c := by
  induction n using Int.induction_on with
  | zero => intro z _; simp
  | succ n ih => intro z hz; have := h _ (add_int_S hz n); have e := ih z hz; push_cast
    at this e ⊢; rw [← add_assoc, this, e]; ring
  | pred n ih =>
    intro z hz
    have := h _ (add_int_S hz (-n - 1)); push_cast at this ⊢
    have e := ih z hz; push_cast at e
    rw [show z + (-(n : ℂ) - 1) + 1 = z + -(n : ℂ) by ring, e] at this
    linear_combination -this

/--
a lift through a covering that is injective modulo `ℤ` commutes with the turns, if the winding
numbers agree
-/
lemma shift_one {m m' : ℝ} {Q B Θ L LB : ℂ → ℂ} {y : ℂ} {d : ℕ}
    (hi : ∀ z ∈ S m', ∀ w ∈ S m', Q z = Q w → ∃ n : ℤ, w = z + n)
    (hL : ContinuousOn L (S m')) (hLe : ∀ z ∈ S m', exp (L z) = Q z - y)
    (hLs : ∀ z ∈ S m', L (z + 1) = L z - 2 * π * I) (hΘ : ContinuousOn Θ (S m))
    (hΘm : MapsTo Θ (S m) (S m')) (hΘe : ∀ z ∈ S m, Q (Θ z) = B z)
    (hBd : ∀ z ∈ S m, B (z + d) = B z) (hLB : ContinuousOn LB (S m))
    (hLBe : ∀ z ∈ S m, exp (LB z) = B z - y)
    (hLBs : ∀ z ∈ S m, LB (z + d) = LB z - 2 * π * I) : ∀ z ∈ S m, Θ (z + d) = Θ z + 1 :=
  fun z hz => by
  have hzd : z + d ∈ S m := by simpa using add_int_S hz (d : ℤ)
  obtain ⟨n, hn⟩ := hi _ (hΘm hz) _ (hΘm hzd) (by rw [hΘe _ hz, hΘe _ hzd, hBd _ hz])
  have h1 :=
    log_incr (convex_S m).isPreconnected (L := fun z => L (Θ z)) (L' := LB) (hL.comp hΘ hΘm)
      hLB (fun x hx => by rw [hLe _ (hΘm hx), hΘe x hx, hLBe x hx]) hz hzd
  rw [hn,
    shift_int (L := L) (c := -(2 * π * I)) (fun z hz => by rw [hLs z hz]; ring) n _
      (hΘm hz),
    hLBs z hz] at h1
  have h2 : ((n : ℂ) - 1) * (2 * π * I) = 0 := by linear_combination -h1
  have h3 : (n : ℂ) = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right two_pi_I_ne)
  rw [hn, h3]

/-! ## 4. The strip that is reached -/

/-- `l` is the strip at `Y` that is reached from `u₀` inside `p⁻¹(W \ Y)` -/
def Can (p P : ℂ → ℂ) (h : ℝ) (Y W : Set ℂ) (u₀ : ℂ) (l : ℂ → ℂ) : Prop :=
  l ∈ Lfs p P h ∧
    ∃ A,
      IsPreconnected A ∧
        (∀ x ∈ A, ‖x‖ < 1) ∧
          u₀ ∈ A ∧ MapsTo p A (W \ Y) ∧ ∀ ε > 0, ∃ z ∈ S h, z.im < ε ∧ l z ∈ A

lemma Can.mono {W' : Set ℂ} (H : Can p P h Y W u₀ l) (hW : W ⊆ W') : Can p P h Y W' u₀ l := by
  obtain ⟨h1, A, a1, a2, a3, a4, a5⟩ := H
  exact ⟨h1, A, a1, a2, a3, a4.mono_right (sdiff_subset_sdiff_left hW), a5⟩

section
variable (hp : Univ Ω p) (hW : Nd W) (hY : Cont Y) (hYW : Y ⊆ W) (A : AC Y Ω P h)
  (hd : Disjoint Y Ω) (ho : IsOpen (Y ∪ Ω)) (C : Cv p Y W u₀ m M Λ z₀)
include hp hW hY hYW A hd ho C

/-- low in the strip, `l` factors through `Λ` -/
lemma can_low (H : Can p P h Y W u₀ l) :
    ∃ ε,
      0 < ε ∧
        ε ≤ h ∧
          ∃ Θ : ℂ → ℂ,
            ContinuousOn Θ (S ε) ∧
              MapsTo Θ (S ε) (S m) ∧
                ∀ z ∈ S ε, l z = Λ (Θ z) ∧ M (Θ z) = P z ∧ Θ (z + 1) = Θ z + 1 :=
  by
  obtain ⟨hl, B, b1, b2, b3, b4, b5⟩ := H
  have hh := A.h_pos
  have hWo : IsOpen (W \ Y) := hW.opn.sdiff hY.cpt.isClosed
  obtain ⟨ε', e1, e2⟩ := A.low W hW.opn hYW
  set ε := min ε' h with hε
  have ε0 : 0 < ε := lt_min e1 hh
  have hs : S ε ⊆ S h := S_mono (min_le_right _ _)
  have PW : MapsTo P (S ε) (W \ Y) := fun z hz =>
    ⟨e2 z (hs hz) (hz.2.trans_le (min_le_left _ _)), fun h =>
      disjoint_left.1 hd h (A.maps (hs hz))⟩
  have hBs := C.sub hp hWo b1 b2 b4 ⟨u₀, b3, z₀, C.mem, C.base⟩
  have lc : ContinuousOn l (S ε) := hl.1.1.continuousOn.mono hs
  obtain ⟨z₁, k1, k2, k3⟩ := b5 ε ε0
  have hz₁ : z₁ ∈ S ε := ⟨k1.1, k2⟩
  have hls : l '' S ε ⊆ Λ '' S m :=
    C.sub hp hWo ((convex_S ε).isPreconnected.image _ lc)
      (by rintro _ ⟨z, hz, rfl⟩; exact hl.1.lt (hs hz))
      (by rintro _ ⟨z, hz, rfl⟩; rw [hl.2 z (hs hz)]; exact PW hz)
      ⟨l z₁, mem_image_of_mem _ hz₁, hBs k3⟩
  obtain ⟨w₁, w1, w2⟩ := hls (mem_image_of_mem _ hz₁)
  obtain ⟨Θ, t1, t2, t3, t4⟩ :=
    C.ac.lift (S ε) (convex_S ε) P (A.diff.continuousOn.mono hs) PW z₁ hz₁ w₁ w1
      (by rw [← C.eq w₁ w1, w2, hl.2 _ (hs hz₁)])
  have t5 :=
    lift_eq (convex_S ε).isPreconnected (q := p) (f := l) (g := fun z => Λ (Θ z)) lc
      (C.cont.comp t1 t2) (fun z hz => hp.inj_near (hl.1.lt (hs hz)))
      (fun z hz => by rw [hl.2 z (hs hz), C.eq _ (t2 hz), t3 z hz]) hz₁ (by rw [t4, w2])
  obtain ⟨y, hy⟩ := hY.conn.nonempty
  obtain ⟨L, l1, l2, l3⟩ := ac_log A hY hd ho hy
  obtain ⟨L', l1', l2', l3'⟩ :=
    ac_log C.ac hY disjoint_sdiff_right (by rw [union_sdiff_cancel hYW]; exact hW.opn) hy
  have t6 :=
    shift_one (d := 1) C.inj l1' l2' l3' t1 t2 t3
      (fun z hz => by simpa using A.period z (hs hz)) (l1.mono hs)
      (fun z hz => l2 z (hs hz)) (fun z hz => by simpa using l3 z (hs hz))
  exact
    ⟨ε, ε0, min_le_right _ _, Θ, t1, t2, fun z hz =>
      ⟨t5 z hz, t3 z hz, by simpa using t6 z hz⟩⟩

/-- the turns of the strip `l` and of `Λ` are the same deck map -/
lemma can_next (H : Can p P h Y W u₀ l) {ζ w : ℂ} (hζ : ζ ∈ S h) (hw : w ∈ S m)
    (e : l ζ = Λ w) : l (ζ + 1) = Λ (w + 1) :=
  by
  obtain ⟨ε, ε0, εh, Θ, t1, t2, t3⟩ := can_low hp hW hY hYW A hd ho C H
  have hl := H.1
  have hz₁ : (ε / 2 * I : ℂ) ∈ S ε := by constructor <;> simp <;> linarith
  set z₁ : ℂ := ε / 2 * I
  set Φ : ℂ → ℂ := fun w => Function.invFunOn l (S h) (Λ w) with hΦ
  have im : ∀ w ∈ S m, Λ w ∈ l '' S h := fun w hw => by
    rw [hl.1.2.2]
    exact mem_ball1.2 (C.lt w hw)
  have Φm : MapsTo Φ (S m) (S h) := fun w hw => Function.invFunOn_mem (im w hw)
  have Φe : ∀ w ∈ S m, l (Φ w) = Λ w := fun w hw => Function.invFunOn_eq (im w hw)
  have Φc : ContinuousOn Φ (S m) :=
    (inv_holo hl.1.1 hl.1.2.1 (isOpen_S h)).continuousOn.comp C.cont im
  have a1 : MapsTo (fun z : ℂ => z + 1) (S h) (S h) := fun z hz => by
    simpa using add_int_S hz 1
  have a2 : MapsTo (fun z : ℂ => z + 1) (S m) (S m) := fun z hz => by
    simpa using add_int_S hz 1
  have key :=
    lift_eq (convex_S m).isPreconnected (q := p) (f := fun w => Λ (w + 1)) (g := fun w =>
      l (Φ w + 1)) (C.cont.comp (by fun_prop) a2)
      (hl.1.1.continuousOn.comp (Φc.add continuousOn_const) fun w hw => a1 (Φm hw))
      (fun w hw => hp.inj_near (C.lt _ (a2 hw)))
      (fun w hw => by
        rw [C.eq _ (a2 hw), C.ac.period w hw, hl.2 _ (a1 (Φm hw)), A.period _ (Φm hw), ←
          hl.2 _ (Φm hw), Φe w hw, C.eq w hw])
      (t2 hz₁)
      (by
        have h1 : Φ (Θ z₁) = z₁ :=
          hl.1.2.1 (Φm (t2 hz₁)) (S_mono εh hz₁) (by rw [Φe _ (t2 hz₁), (t3 _ hz₁).1])
        simp only [h1]
        rw [← (t3 _ hz₁).2.2]
        have : z₁ + 1 ∈ S ε := by simpa using add_int_S hz₁ 1
        exact ((t3 _ this).1).symm)
  have h2 : Φ w = ζ := hl.1.2.1 (Φm hw) hζ (by rw [Φe w hw, e])
  have := key w hw
  simp only [h2] at this
  exact this.symm

/-- **the strip that is reached is unique up to `z ↦ z + n`** -/
theorem can_unique (H : Can p P h Y W u₀ l) (H' : Can p P h Y W u₀ l') :
    ∃ n : ℤ, ∀ z ∈ S h, l' z = l (z + n) :=
  by
  obtain ⟨ε, ε0, εh, Θ, t1, t2, t3⟩ := can_low hp hW hY hYW A hd ho C H
  obtain ⟨ε', ε0', εh', Θ', t1', t2', t3'⟩ := can_low hp hW hY hYW A hd ho C H'
  set δ := min ε ε'
  have δ0 : 0 < δ := lt_min ε0 ε0'
  have hz₁ : (δ / 2 * I : ℂ) ∈ S δ := by constructor <;> simp <;> linarith
  set z₁ : ℂ := δ / 2 * I
  have k1 := S_mono (min_le_left _ _) hz₁
  have k2 := S_mono (min_le_right _ _) hz₁
  obtain ⟨n, hn⟩ := C.inj _ (t2 k1) _ (t2' k2) (by rw [(t3 _ k1).2.1, (t3' _ k2).2.1])
  have ad : MapsTo (fun z : ℂ => z + n) (S h) (S h) := fun z hz => add_int_S hz n
  refine
    ⟨n,
      lift_eq (convex_S h).isPreconnected (q := p) (f := l') (g := fun z => l (z + n))
        H'.1.1.1.continuousOn (H.1.1.1.continuousOn.comp (by fun_prop) ad)
        (fun z hz => hp.inj_near (H'.1.1.lt hz))
        (fun z hz => by
          rw [H'.1.2 z hz, H.1.2 _ (ad hz),
            shift_int (L := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero]) n z
              hz,
            mul_zero, add_zero])
        (S_mono εh k1) ?_⟩
  have k3 := add_int_S k1 n
  rw [(t3' _ k2).1, hn, (t3 _ k3).1, shift_int (c := 1) (fun z hz => (t3 z hz).2.2) n _ k1,
    mul_one]

/--
**Arcs end in the strip that is reached**: if `γ` starts at `u₀`, stays in `p⁻¹(W \ Y)` and `p ∘
γ` tends to `Y`, then `γ` ends in `l`, below every height
-/
theorem arc_end (H : Can p P h Y W u₀ l) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ico 0 1))
    (h0 : γ 0 = u₀) (h1 : ∀ t ∈ Ico (0 : ℝ) 1, ‖γ t‖ < 1 ∧ p (γ t) ∈ W \ Y)
    (h2 : ∀ O, IsOpen O → Y ⊆ O → ∃ t₀ < 1, ∀ t ∈ Ico t₀ 1, p (γ t) ∈ O) :
    ∀ ε > 0, ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico t₀ 1, γ t ∈ l '' (S h ∩ {z | z.im < ε}) :=
  fun ε hε =>
  by
  obtain ⟨ε', ε0, εh, Θ, t1, t2, t3⟩ := can_low hp hW hY hYW A hd ho C H
  obtain ⟨O, o1, o2, o3⟩ := A.onto (min ε ε') (lt_min hε ε0)
  obtain ⟨t₀, a1, a2⟩ := h2 O o1 o2
  have hs :=
    C.sub hp (hW.opn.sdiff hY.cpt.isClosed) (isPreconnected_Ico.image _ hγ)
      (by rintro _ ⟨t, ht, rfl⟩; exact (h1 t ht).1)
      (by rintro _ ⟨t, ht, rfl⟩; exact (h1 t ht).2)
      ⟨u₀, ⟨0, ⟨le_rfl, one_pos⟩, h0⟩, z₀, C.mem, C.base⟩
  refine ⟨max t₀ 0, ⟨le_max_right _ _, max_lt a1 one_pos⟩, fun t ht => ?_⟩
  have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨(le_max_right _ _).trans ht.1, ht.2⟩
  obtain ⟨z, hz, hz', e⟩ := o3 _ (a2 t ⟨(le_max_left _ _).trans ht.1, ht.2⟩) (h1 t ht0).2.2
  have hzε : z ∈ S ε' := ⟨hz.1, hz'.trans_le (min_le_right _ _)⟩
  obtain ⟨w, hw, e'⟩ := hs (mem_image_of_mem _ ht0)
  obtain ⟨n, hn⟩ := C.inj _ (t2 hzε) w hw (by rw [(t3 z hzε).2.1, e, ← e', C.eq w hw])
  have hzn := add_int_S hzε n
  refine ⟨z + n, ⟨S_mono εh hzn, ?_⟩, ?_⟩
  · have : (z + (n : ℂ)).im = z.im := by simp
    change (z + (n : ℂ)).im < ε; rw [this]; exact hz'.trans_le (min_le_left _ _)
  · rw [(t3 _ hzn).1, shift_int (L := Θ) (c := 1) (fun z hz => (t3 z hz).2.2) n z hzε,
      mul_one, ← hn, e']

omit ho in
/-- there is one -/
theorem exists_can {F : Filter ℂ} (F : AF Ω F P h) : ∃ l, Can p P h Y W u₀ l :=
  by
  have hh := A.h_pos
  have hWo : IsOpen (W \ Y) := hW.opn.sdiff hY.cpt.isClosed
  obtain ⟨ε', e1, e2⟩ := A.low W hW.opn hYW
  set ε := min ε' h with hε
  have ε0 : 0 < ε := lt_min e1 hh
  have hs : S ε ⊆ S h := S_mono (min_le_right _ _)
  have PW : MapsTo P (S ε) (W \ Y) := fun z hz =>
    ⟨e2 z (hs hz) (hz.2.trans_le (min_le_left _ _)), fun h =>
      disjoint_left.1 hd h (A.maps (hs hz))⟩
  obtain ⟨O, o1, o2, o3⟩ := A.onto ε ε0
  obtain ⟨δ, d1, d2⟩ := C.ac.low O o1 o2
  have hm := C.ac.h_pos
  obtain ⟨t, t0, tδ, tm⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ δ ∧ t ≤ m :=
    ⟨min δ m, lt_min d1 hm, min_le_left _ _, min_le_right _ _⟩
  have hw : (t / 2 * I : ℂ) ∈ S m ∧ (t / 2 * I : ℂ).im < δ :=
    ⟨S_mono tm (low_mem t0).1, by rw [(low_mem t0).2]; linarith⟩
  set w : ℂ := t / 2 * I
  obtain ⟨z, hz, hz', e⟩ := o3 _ (d2 w hw.1 hw.2) (C.ac.maps hw.1).2
  obtain ⟨l, hl, hl'⟩ := exists_lf F hp hz (C.lt w hw.1) (by rw [C.eq w hw.1, e])
  have hzε : z ∈ S ε := ⟨hz.1, hz'⟩
  have hls : l '' S ε ⊆ Λ '' S m :=
    C.sub hp hWo ((convex_S ε).isPreconnected.image _ (hl.1.1.continuousOn.mono hs))
      (by rintro _ ⟨z, hz, rfl⟩; exact hl.1.lt (hs hz))
      (by rintro _ ⟨z, hz, rfl⟩; rw [hl.2 z (hs hz)]; exact PW hz)
      ⟨l z, mem_image_of_mem _ hzε, w, hw.1, hl'.symm⟩
  refine ⟨l, hl, Λ '' S m, (convex_S m).isPreconnected.image _ C.cont, ?_,
    ⟨z₀, C.mem, C.base⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact C.lt z hz
  · rintro _ ⟨z, hz, rfl⟩
    rw [C.eq z hz]
    exact C.ac.maps hz
  intro η hη
  obtain ⟨t, t0, tδ, tm⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ η ∧ t ≤ ε :=
    ⟨min η ε, lt_min hη ε0, min_le_left _ _, min_le_right _ _⟩
  have h1 := S_mono tm (low_mem t0).1
  exact ⟨_, hs h1, by rw [(low_mem t0).2]; linarith, hls (mem_image_of_mem _ h1)⟩

end

/--
**the strip does not depend on `W`**, as long as `W` contains a fixed full continuum `Q ⊇ Y`
through the base point
-/
theorem can_two {Q W' : Set ℂ} {F : Filter ℂ} (hp : Univ Ω p) (hΩ : IsOpen Ω) (hQ : Cont Q)
    (hu : ‖u₀‖ < 1) (huQ : p u₀ ∈ Q \ Y) (hY : Cont Y) (hYQ : Y ⊆ Q) (F : AF Ω F P h)
    (A : AC Y Ω P h) (hd : Disjoint Y Ω) (ho : IsOpen (Y ∪ Ω)) (hW : Nd W) (hW' : Nd W')
    (h1 : Q ⊆ W) (h2 : Q ⊆ W') (hWΩ : W \ Y ⊆ Ω) (hWΩ' : W' \ Y ⊆ Ω)
    (H : Can p P h Y W u₀ l) (H' : Can p P h Y W' u₀ l') :
    ∃ n : ℤ, ∀ z ∈ S h, l' z = l (z + n) :=
  by
  obtain ⟨V, v1, v2, v3⟩ := exists_nd hQ (hW.opn.inter hW'.opn) (subset_inter h1 h2)
  have v4 := v3.trans inter_subset_left
  obtain ⟨m, M, Λ, z₀, C⟩ :=
    exists_cv hp hΩ v1 hY (hYQ.trans v2) ((sdiff_subset_sdiff_left v4).trans hWΩ) hu
      ⟨v2 huQ.1, huQ.2⟩
  obtain ⟨m₁, M₁, Λ₁, z₁, C₁⟩ :=
    exists_cv hp hΩ hW hY (hYQ.trans h1) hWΩ hu ⟨h1 huQ.1, huQ.2⟩
  obtain ⟨m₂, M₂, Λ₂, z₂, C₂⟩ :=
    exists_cv hp hΩ hW' hY (hYQ.trans h2) hWΩ' hu ⟨h2 huQ.1, huQ.2⟩
  obtain ⟨l₀, H₀⟩ := exists_can hp v1 hY (hYQ.trans v2) A hd C F
  obtain ⟨n, hn⟩ := can_unique hp hW hY (hYQ.trans h1) A hd ho C₁ H (H₀.mono v4)
  obtain ⟨n', hn'⟩ :=
    can_unique hp hW' hY (hYQ.trans h2) A hd ho C₂ (H₀.mono (v3.trans inter_subset_right))
      H'
  exact
    ⟨n' + n, fun z hz => by
      rw [hn' z hz, hn _ (add_int_S hz n')]; push_cast
      rw [add_assoc]⟩

/-! ## 5. The strips follow each other -/

/-- `B` = the map `p ∘ G` in the coordinate of the first annulus -/
theorem follow (hp : Univ Ω p) {Y₁ W₁ Y₂ W₂ : Set ℂ} {P₁ P₂ M₁ M₂ Λ₁ Λ₂ l₁ l₂ G LB : ℂ → ℂ}
    {h₁ h₂ m₁ m₂ : ℝ} {z₁ z₂ u₁ u₂ y : ℂ} {d : ℕ} (hd₁ : Disjoint Y₁ Ω)
    (hd₂ : Disjoint Y₂ Ω) (ho₁ : IsOpen (Y₁ ∪ Ω)) (ho₂ : IsOpen (Y₂ ∪ Ω)) (hW₁ : Nd W₁)
    (hW₂ : Nd W₂) (hY₁ : Cont Y₁) (hY₂ : Cont Y₂) (s₁ : Y₁ ⊆ W₁) (s₂ : Y₂ ⊆ W₂)
    (A₁ : AC Y₁ Ω P₁ h₁) (A₂ : AC Y₂ Ω P₂ h₂) (C₁ : Cv p Y₁ W₁ u₁ m₁ M₁ Λ₁ z₁)
    (C₂ : Cv p Y₂ W₂ u₂ m₂ M₂ Λ₂ z₂) (H₁ : Can p P₁ h₁ Y₁ W₁ u₁ l₁)
    (H₂ : Can p P₂ h₂ Y₂ W₂ u₂ l₂) (hG : Self G) (hGu : G u₁ = u₂) (hy : y ∈ Y₂)
    (hB : ∀ z ∈ S m₁, p (G (Λ₁ z)) ∈ W₂ \ Y₂)
    (hBd : ∀ z ∈ S m₁, p (G (Λ₁ (z + d))) = p (G (Λ₁ z))) (hL : ContinuousOn LB (S m₁))
    (hLe : ∀ z ∈ S m₁, exp (LB z) = p (G (Λ₁ z)) - y)
    (hLs : ∀ z ∈ S m₁, LB (z + d) = LB z - 2 * π * I) : Foll G l₁ l₂ h₁ h₂ d :=
  by
  have GΛ : ∀ z ∈ S m₁, ‖G (Λ₁ z)‖ < 1 := fun z hz => hG.lt (C₁.lt z hz)
  have GΛc : ContinuousOn (fun z => G (Λ₁ z)) (S m₁) :=
    hG.1.continuousOn.comp C₁.cont fun z hz => mem_ball1.2 (C₁.lt z hz)
  have Bc : ContinuousOn (fun z => p (G (Λ₁ z))) (S m₁) :=
    hp.diff.continuousOn.comp GΛc fun z hz => mem_ball1.2 (GΛ z hz)
  obtain ⟨Θ, t1, t2, t3, t4⟩ :=
    C₂.ac.lift (S m₁) (convex_S m₁) _ Bc hB z₁ C₁.mem z₂ C₂.mem
      (by rw [C₁.base, hGu, ← C₂.eq z₂ C₂.mem, C₂.base])
  have t5 :=
    lift_eq (convex_S m₁).isPreconnected (q := p) (f := fun z => G (Λ₁ z)) (g := fun z =>
      Λ₂ (Θ z)) GΛc (C₂.cont.comp t1 t2) (fun z hz => hp.inj_near (GΛ z hz))
      (fun z hz => by rw [C₂.eq _ (t2 hz), t3 z hz]) C₁.mem
      (by simp only [t4, C₁.base, C₂.base, hGu])
  obtain ⟨L, l1, l2, l3⟩ :=
    ac_log C₂.ac hY₂ disjoint_sdiff_right (by rw [union_sdiff_cancel s₂]; exact hW₂.opn) hy
  have t6 := shift_one (d := d) C₂.inj l1 l2 l3 t1 t2 t3 hBd hL hLe hLs
  obtain ⟨ε, ε0, εh, Θ₁, r1, r2, r3⟩ := can_low hp hW₁ hY₁ s₁ A₁ hd₁ ho₁ C₁ H₁
  refine foll_ext hG H₁.1.1 H₂.1.1 (isOpen_S ε) (S_mono εh) ⟨_, mid_mem ε0⟩ fun z hz => ?_
  have hzd : z + d ∈ S ε := by simpa using add_int_S hz (d : ℤ)
  have e1 : Θ₁ (z + d) = Θ₁ z + d := by
    simpa using shift_int (c := 1) (fun z hz => (r3 z hz).2.2) (d : ℤ) z hz
  have hw := r2 hz
  have hwd : Θ₁ z + d ∈ S m₁ := e1 ▸ r2 hzd
  obtain ⟨ζ, z1, z2⟩ : G (l₁ z) ∈ l₂ '' S h₂ := by rw [H₂.1.1.2.2]; exact mem_ball1.2 (hG.lt
      (H₁.1.1.lt (S_mono εh hz)))
  refine ⟨ζ, z1, z2, ?_⟩
  have e2 : l₂ ζ = Λ₂ (Θ (Θ₁ z)) := by rw [z2, (r3 z hz).1]; exact t5 _ hw
  rw [can_next hp hW₂ hY₂ s₂ A₂ hd₂ ho₂ C₂ H₂ z1 (t2 hw) e2, ← t6 _ hw, (r3 _ hzd).1, e1]
  exact (t5 _ hwd).symm

end MLC.Bus
