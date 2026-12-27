/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuF

/-! # Rounds, III: the chain of arcs from its points

`rounds` (MLC/BuF.lean) asks for the lifts `A i`, `B i` of a chain of arcs. Here they are
constructed: it is enough to know, for each arc of the chain, one point `γ i` near its end, seen
from the side of `X`, and the same point `β i` seen from the side of `Y j`.

* `PStep`: the pair map `D j → D (j + 1)` takes accesses to accesses;
* `side_step`: the lift for the next arc on the second side;
* `rounds_arc`: **the theorem on rounds for a chain that is given by points**. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt

noncomputable section
namespace MLC.Bus

/--
**the pair map takes accesses to accesses**: `G'` = the lift of the inverse branch from `D₀` to
`D₁` (it maps the universal covering for `D₀` to that for `D₁`). A point outside the bush of `D₀`
has its image outside that of `D₁`, and the lift `g` from `0` of each access is mapped over an
access.
-/
structure PStep {K : ℝ} (D₀ D₁ : Dsk K) (G' : ℂ → ℂ) : Prop where
  self : Self G'
  zero : G' 0 = 0
  pull : ∀ u, ‖u‖ < 1 → D₁.p (G' u) ∈ D₁.X → D₀.p u ∈ D₀.X
  acc :
    ∀ i,
      ∃ i',
        ∃ δ > 0,
          ∃ (g : ℝ → ℂ) (σ : ℝ → ℝ),
            ContinuousOn g (Ico 0 δ) ∧
              g 0 = 0 ∧
                ContinuousOn σ (Ico 0 δ) ∧
                  σ 0 = 0 ∧
                    ∀ t ∈ Ioo 0 δ,
                      0 < σ t ∧
                        ‖g t‖ < 1 ∧ D₀.p (g t) = D₀.κ i t ∧ D₁.p (G' (g t)) = D₁.κ i' (σ t)

/-- **the step on the second side** -/
theorem side_step {K : ℝ} {D₀ D₁ : Dsk K} {G' : ℂ → ℂ} (S' : PStep D₀ D₁ G') {i : ZMod D₀.r}
    {l₀ : ℂ → ℂ} (hl : Acs D₀.p D₀.R D₀.hX (D₀.κ i) l₀) {z w : ℂ} (hz : z ∈ S D₀.hX)
    (hw : w ∈ S D₁.hX) (he : D₁.R w = D₁.p (G' (l₀ z))) :
    ∃ i' l₁, Acs D₁.p D₁.R D₁.hX (D₁.κ i') l₁ ∧ l₁ w = G' (l₀ z) :=
  by
  have H₀ := D₀.wd; have H₁ := D₁.wd
  have Q₀ := H₀.aX hER; have Q₁ := H₁.aX hER
  have lb : MapsTo l₀ (S D₀.hX) (ball 0 1) := fun z hz => mem_ball1.2 (hl.maps z hz)
  have gb : ∀ z ∈ S D₀.hX, ‖G' (l₀ z)‖ < 1 := fun z hz => S'.self.lt (hl.maps z hz)
  have gd : DifferentiableOn ℂ (fun z => G' (l₀ z)) (S D₀.hX) := S'.self.1.comp hl.holo lb
  have m : MapsTo (fun z => D₁.p (G' (l₀ z))) (S D₀.hX) (ball 0 1 \ D₁.X) := fun z hz =>
    ⟨(H₁.bd.univ.maps (mem_ball1.2 (gb z hz))).1, fun h =>
      (Q₀.maps hz).2 (by rw [← hl.eq z hz]; exact S'.pull _ (hl.maps z hz) h)⟩
  obtain ⟨Φ, f1, f2, f3, f4⟩ :=
    Q₁.lift _ (isOpen_S _) (convex_S _) (fun z => D₁.p (G' (l₀ z)))
      (H₁.bd.univ.diff.comp gd fun z hz => mem_ball1.2 (gb z hz)) m _ hz w hw he
  obtain ⟨l₁, a1, a2, a3, a4⟩ := exists_rl H₁ hw (gb z hz) he.symm
  have key : ∀ z ∈ S D₀.hX, l₁ (Φ z) = G' (l₀ z) :=
    lift_eq (convex_S _).isPreconnected (a1.continuousOn.comp f1.continuousOn f2)
      gd.continuousOn (fun z hz => H₁.bd.univ.inj_near (a2 _ (f2 hz)))
      (fun z hz => by rw [a3 _ (f2 hz), f3 z hz]) hz (by rw [f4, a4])
  obtain ⟨i', δ, δ0, g, σ, x1, x0, s1, s0, s2⟩ := S'.acc i
  obtain ⟨ε₂, e2, c, b1, b2, b3⟩ := hl.arc
  set r := min δ ε₂ with hr
  have r0 : 0 < r := lt_min δ0 e2
  have rd : ∀ t ∈ Ioo 0 r, t ∈ Ioo 0 δ ∧ t ∈ Ioo 0 ε₂ := fun t ht =>
    ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩
  have F :=
    ext_zero
      ((hl.holo.continuousOn.comp b1 fun t ht => (b2 t ht).1).mono fun t ht => (rd t ht).2)
      b3
  have xe :=
    lift_eq isPreconnected_Ico (f := g) (g := fun t => if t = 0 then 0 else l₀ (c t)) (q :=
      D₀.p) (x1.mono fun t ht => ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩) F
      (fun t ht =>
        H₀.bd.univ.inj_near
          (by
            rcases ht.1.eq_or_lt with rfl | h0
            · simp [x0]
            · exact (s2 t (rd t ⟨h0, ht.2⟩).1).2.1))
      (fun t ht => by
        rcases ht.1.eq_or_lt with rfl | h0
        · simp [x0]
        · have hh := rd t ⟨h0, ht.2⟩
          rw [ite_eq_right h0.ne', hl.eq _ (b2 t hh.2).1, (b2 t hh.2).2, (s2 t hh.1).2.2.1])
      (t₀ := 0) ⟨le_rfl, r0⟩ (by simp [x0])
  have A₁ : Acs D₁.p D₁.R D₁.hX (fun t => D₁.κ i' (σ t)) l₁ :=
    by
    refine
      ⟨a1, a2, a3, r, r0, fun t => Φ (c t),
        f1.continuousOn.comp (b1.mono fun t ht => (rd t ht).2) fun t ht =>
          (b2 t (rd t ht).2).1,
        fun t ht => ?_, ?_⟩
    · have hh := rd t ht
      have := xe t ⟨ht.1.le, ht.2⟩
      rw [ite_eq_right ht.1.ne'] at this
      exact ⟨f2 (b2 t hh.2).1, by rw [f3 _ (b2 t hh.2).1, ← this]; exact (s2 t hh.1).2.2.2⟩
    · have := (S'.self.at (u := 0) (by simp)).continuousAt.tendsto.comp b3
      rw [S'.zero] at this
      exact
        this.congr'
          (by filter_upwards [Ioo_mem_nhdsGT e2] with t ht; exact (key _ (b2 t ht).1).symm)
  obtain ⟨ε, e0, O⟩ := D₁.out i'
  obtain ⟨m', hm⟩ := exists_acs H₁ e0 O
  obtain ⟨n, hn⟩ := acs_shift H₁ δ0 s1 s0 (fun t ht => (s2 t ht).1) hm A₁
  exact ⟨i', _, hm.add (fun z hz n => ap_int Q₁ n hz) n, by rw [← hn _ hw, a4]⟩

/--
**Rounds, for a chain of arcs that is given by points.** `γ i` = a point near the end of the arc
number `i`, lifted from the base point of `X`; `β i` = the same point, lifted from the base point
of `Y (J i)` along the access. The points of the next arc are the images under the lifts `G`, `G'`
of the inverse branch (`γ (i + 1) = G (γ i)`, `β (i + 1) = G' (β i)`).
`syn` says that they are one point: *the lift of the arc ends at the base point of the next bush,
not at another preimage*. After one cycle there is an arc `γ q` to the same bush; `turn`: compared
with the first arc it makes a turn with winding number `≤ m` about one point `y₀`.
Conclusion, for every arc: there is a mark `y` in its annulus with a bounded path to it on both
sides.
-/
theorem rounds_arc (b : ℕ) (K m : ℝ) (hK : 0 < K) (hm : 0 ≤ m) :
    ∃ C : ℝ,
      ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ)
        (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ)
        (k : ZMod q) (ι e : ℂ → ℂ),
        q ≤ b →
          Wd K X Y h P h₀ P₀ p hX R v a k ι e →
            Ptl X Y v k ι Q →
              ∀ G pr : ℂ → ℂ,
                Self G →
                  G 0 = 0 →
                    Self pr →
                      pr 0 = a →
                        (∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) →
                          ∀ D : ZMod q → Dsk K,
                            (∀ j, (D j).q ≤ b) →
                              ∀ (ρX F : ℂ → ℂ) (ρ ξ G' : ZMod q → ℂ → ℂ),
                                (∀ j, Link ρX (P j) (h j) (D j) (ρ j) (ξ j)) →
                                  (∀ x, ‖x‖ < 1 → ρX (gg v x) = F (ρX (ι x))) →
                                    (∀ j,
                                        PStep (D (j + 1)) (D j) (G' j) ∧
                                          ∀ u,
                                            ‖u‖ < 1 →
                                              F (ρ j ((D j).p (G' j u))) =
                                                ρ (j + 1) ((D (j + 1)).p u)) →
                                      Differentiable ℂ F →
                                        (∀ j,
                                            DifferentiableOn ℂ (ρ j) (ball 0 1) ∧
                                              ∀ x ∈ ball (0 : ℂ) 1, deriv (ρ j) x ≠ 0) →
                                          ∀ (J : ℕ → ZMod q) (γ β : ℕ → ℂ),
                                            (∀ i, J i = J (i + 1) + 1) →
                                              (∀ i < q,
                                                  γ (i + 1) = G (γ i) ∧
                                                    β (i + 1) = G' (J (i + 1)) (β i)) →
                                                (syn :
                                                    ∀ i ≤ q,
                                                      ∃ A,
                                                        CL Y Q h P p (J i) A ∧
                                                          ∃ w ∈ S (h (J i)),
                                                            A w = γ i ∧
                                                              (D (J i)).R (ξ (J i) w) =
                                                                (D (J i)).p (β i)) →
                                                  ∀ A₀ B₀ : ℂ → ℂ,
                                                    CL Y Q h P p (J 0) A₀ →
                                                      Side (D (J 0)) (h (J 0)) (ξ (J 0))
                                                          B₀ →
                                                        (∃ w ∈ S (h (J 0)),
                                                            A₀ w = γ 0 ∧ B₀ w = β 0) →
                                                          (turn :
                                                              ∃ w ∈ S (h (J 0)),
                                                                A₀ w = γ q ∧
                                                                  ∃ y₀ ∈ ⋃ j, (D (J 0)).Y j,
                                                                    ∃ N : ℂ → ℂ,
                                                                      DifferentiableOn ℂ N
                                                                          (ball 0 1) ∧
                                                                        (∀
                                                                            u ∈
                                                                              ball (0 : ℂ)
                                                                                1,
                                                                            exp (N u) =
                                                                              (D (J 0)).p
                                                                                  u -
                                                                                y₀) ∧
                                                                          ‖N (β q) -
                                                                                N (B₀ w)‖ ≤
                                                                            2 * π * m) →
                                                            ∀ i ≤ q,
                                                              ∃ (A B : ℂ → ℂ),
                                                                CL Y Q h P p (J i) A ∧
                                                                  Side (D (J i)) (h (J i))
                                                                      (ξ (J i)) B ∧
                                                                    (∃ w ∈ S (h (J i)),
                                                                        A w = γ i ∧
                                                                          B w = β i) ∧
                                                                      ∃ y : ℂ,
                                                                        y.im = h (J i) / 2 ∧
                                                                          dd 0 (A y) ≤ C ∧
                                                                            dd 0 (B y) ≤
                                                                              C :=
  by
  obtain ⟨C, hC⟩ := rounds b K m hK hm
  refine
    ⟨C,
      fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H T G pr g1 g0 p1 p0 gp D hD ρX F ρ ξ G'
        hL hF hG' Fd hρ J γ β hJ hγ syn A₀ B₀ hA₀ hB₀ ⟨w₀, hw₀, wA, wB⟩
        ⟨w₁, hw₁, wA', y₀, hy₀, N, N1, N2, N3⟩ =>
      ?_⟩
  have hJq : J q = J 0 :=
    by
    have hJ' : ∀ i : ℕ, J i = J 0 - i := fun i => by
      induction i with
      | zero => simp
      | succ i ih => have := hJ i; rw [ih] at this; push_cast; linear_combination -this
    rw [hJ' q];
    simp
      -- the lifts on the second side, through the points `β i`
  have hB :
    ∀ i ≤ q,
      ∃ (A B : ℂ → ℂ) (w : ℂ),
        CL Y Q h P p (J i) A ∧
          Side (D (J i)) (h (J i)) (ξ (J i)) B ∧
            w ∈ S (h (J i)) ∧ A w = γ i ∧ B w = β i ∧ (i = 0 → A = A₀ ∧ B = B₀) :=
    fun i => by
    induction i with
    | zero => exact fun _ => ⟨A₀, B₀, w₀, hA₀, hB₀, hw₀, wA, wB, fun _ => ⟨rfl, rfl⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨-, B, w, -, ⟨i₀, l₀, l1, l2⟩, hw, -, w2, -⟩ := ih (by omega)
      obtain ⟨A', hA', w', hw', e1, e2⟩ := syn (i + 1) hi
      have st := (hG' (J (i + 1))).1
      rw [← hJ i] at st
      obtain ⟨i', l₁, l1', l2'⟩ :=
        side_step st l1 ((hL (J i)).maps hw) ((hL _).maps hw')
          (by rw [e2, (hγ i hi).2, ← w2, l2 w hw])
      exact
        ⟨A', fun z => l₁ (ξ (J (i + 1)) z), w', hA', ⟨i', l₁, l1', fun z _ => rfl⟩, hw', e1,
          by beta_reduce; rw [l2', ← l2 w hw, w2, (hγ i hi).2], fun h =>
          absurd h (Nat.succ_ne_zero i)⟩
  choose! A B w hA hBs hw wγ wβ h0 using hB
  have q0 := Nat.zero_le q
  obtain ⟨a0, b0⟩ := h0 0 q0 rfl
  have hAq := hA q le_rfl
  have hwq := hw q le_rfl
  rw [hJq] at hAq hwq
  obtain ⟨n, hn⟩ := cl_shift H T hA₀ hAq
  have w1 : w₁ = w q + n :=
    (CL.lf hA₀).1.2.1 hw₁ (add_int_S hwq n) (by rw [wA', ← hn _ hwq, wγ q le_rfl])
  have :=
    hC q X Y Q h P h₀ P₀ p hX R v a k ι e hq H T G pr g1 g0 p1 p0 gp D hD ρX F ρ ξ G' hL hF
      (fun j => ⟨(hG' j).1.self, (hG' j).1.zero, (hG' j).2⟩) Fd hρ J A B hJ
      (fun i hi => ⟨hA i hi, hBs i hi⟩)
      (fun i hi =>
        ⟨w i, hw i hi.le, w (i + 1), hw _ hi, by rw [wγ _ hi, wγ i hi.le, (hγ i hi).1], by
          rw [wβ _ hi, wβ i hi.le, (hγ i hi).2]⟩)
      ⟨n, by rw [a0]; exact hn, y₀, hy₀, N, N1, N2, w q, hwq,
        by rw [wβ q le_rfl, b0, ← w1]; exact N3⟩
  exact fun i hi =>
    ⟨A i, B i, hA i hi, hBs i hi, ⟨w i, hw i hi, wγ i hi, wβ i hi⟩, this i hi⟩

end MLC.Bus
