/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassWeak

/-! # The local mechanism on a single compact cylinder

A bounded set need not have compact closure. For the time integral only sets
whose closures are already inside the chosen compact spatial window occur.
No kernel, intrinsic metric identity or completeness of X is used.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (hd₀ : D.IsDirichlet) (d₀ : hd₀.EnergyDominant)

private def IsDirichlet.windowClass {L : Set X} (kL : IsCompact L) : SolClass X where
  μ := μ
  Γ := hd₀.localGamma d₀
  Γ_nonneg := hd₀.localGamma_nonneg d₀
  Sol := fun K v vt => (∀ z ∈ K, z.2 ∈ L) ∧ D.LocalSol K v vt
  sol_mono := by
    rintro K K' v vt ⟨k,I,U,hi,ho,hk,h⟩ hs
    exact ⟨fun z hz => k z (hs hz),I,U,hi,ho,hs.trans hk,h⟩
  sol_cont := by
    rintro K v vt ⟨_,I,U,_,_,hk,h⟩
    exact ⟨h.cont.1.mono hk, h.cont.2.1.mono hk,fun q hq => h.cont.2.2 _ (hk hq).1 _ (hk hq).2⟩
  sol_affine := by
    rintro K v vt ⟨k,I,U,hi,ho,hk,h⟩ a c
    exact ⟨k,I,U,hi,ho,hk,h.affine hd₀ hi a c⟩
  sol_add := by
    rintro K v vt w wt ⟨k,I,U,hi,hu,hk,h⟩ ⟨_,J,V,hj,hv,hl,h'⟩
    exact ⟨k,I ∩ J,U ∩ V,hi.inter hj,hu.inter hv,
      fun q hq => ⟨⟨(hk hq).1,(hl hq).1⟩,⟨(hk hq).2,(hl hq).2⟩⟩,
      (h.mono inter_subset_left inter_subset_left).add
        (h'.mono inter_subset_right inter_subset_right) (hi.inter hj)⟩
  sol_dt := by
    rintro K v vt ⟨k,I,U,hi,ho,hk,h⟩
    obtain ⟨w,hw⟩ := h.dt hi
    exact ⟨w,k,I,U,hi,ho,hk,hw⟩
  Poisson := D.WeakPoisson
  slice := fun h t B _ hs => h.2.spatial t B hs
  Floc := D.LocalDomain
  Floc_zero B := hd₀.local_const B 0
  Floc_add := fun hf hg => by simpa using hf.linear hg 1 1
  Floc_smul := fun a hf => (hd₀.localGamma_smul d₀ hf a).1
  Γ_meas := hd₀.localGamma_measurable d₀
  Γ_add_le := fun _ hf hg => hd₀.localGamma_add d₀ hf hg
  Γ_smul := fun a _ hf => (hd₀.localGamma_smul d₀ hf a).2
  sol_Floc := fun h t B o hs => (h.2.spatial t B hs).localDomain o
  riemann := by
    rintro K u ut ⟨k,I,U,hi,_,hk,h⟩ B θ s r ho _ hr hs
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hB : closure B ⊆ U := fun y hy =>
      (hk (hs (a := (s,y)) ⟨⟨by linarith,le_rfl⟩,hy⟩)).2
    have hI : Icc (s-r) s ⊆ I := fun t ht => (hk (hs (a := (t,x)) ⟨ht,subset_closure hx⟩)).1
    have compact : IsCompact (closure B) :=
      kL.of_isClosed_subset isClosed_closure fun y hy =>
        k (s,y) (hs ⟨⟨by linarith,le_rfl⟩,hy⟩)
    obtain ⟨g,hg⟩ := h.2 B ho compact hB
    have hd := hg.dt hi ho (vt:=ut) (fun t ht y hy => h.cont.2.2 t ht y (hB (subset_closure hy)))
    exact weighted_sums hd₀ d₀ hi ho hg.smooth hg.matches_on hd.matches_on θ s r hr hI
  chain_log := by
    intro K u ut h hp s B ho hs
    apply hd₀.log_open d₀ ho ((h.2.spatial s B hs).localDomain ho)
    · obtain ⟨_,I,U,_,_,hk,hr⟩ := h
      exact (hr.cont.1.mono hk).comp (f := fun y => (s,y)) (by fun_prop) (fun y hy => hs ⟨rfl,hy⟩)
    exact fun y hy => hp (s,y) (hs ⟨rfl,hy⟩)

variable {I : Set ℝ} {U : Set X} {v vt : ℝ → X → ℝ}

omit [CompleteSpace F] [μ.Regular] [SigmaFinite μ] in
/-- Differentiating a cutoff is legitimate even without any global
Lipschitz multiplier theorem. Differentiate its given smooth lift in F. -/
theorem RegularOn.shift (h : D.RegularOn I U v vt) (hd : D.IsDirichlet)
    (hi : IsOpen I) (ho : IsOpen U) (m : ℝ) :
    ∃ wt, D.RegularOn I U (fun t x => vt t x + m * v t x) wt := by
  have a := h.classical hd hi ho
  obtain ⟨vtt,b⟩ := a.dt hi
  have p := b.add (a.affine hd hi m 0) hi
  simp only [add_zero] at p
  refine ⟨_,p.weak hi ho,p.1,?_⟩
  intro χ l hl hk hs
  obtain ⟨g,c,e⟩ := h.2.2 χ l hl hk hs
  have j : ∀ t ∈ I, D.Matches univ (g t) (fun x => χ x * v t x) := by
    simp only [Matches,Measure.restrict_univ]
    exact e
  have dc : ContDiffOn ℝ ∞ (deriv g) I := c.deriv_of_isOpen hi (by simp)
  refine ⟨fun t => deriv g t + m • g t,dc.add (contDiffOn_const.smul c),?_⟩
  intro t ht
  have d : D.Matches univ (deriv g t) (fun x => χ x * vt t x) := by
    apply Matches.derivative hi isOpen_univ ht c j
    intro x _
    by_cases hx : x ∈ U
    · exact (a.cont.2.2 t ht x hx).const_mul _
    have z := image_eq_zero_of_notMem_tsupport (f := χ) (mt (@hs x) hx)
    simp only [z,zero_mul]
    exact hasDerivAt_const _ _
  have g' := d.add ((j t ht).smul m)
  simp only [Matches,Measure.restrict_univ] at g'
  filter_upwards [g'] with x hx
  rw [hx]
  ring

/-- prop:local-mechanism for the cutoff definition of regularity.
H and G are needed only on subcylinders of the given compact cylinder. -/
theorem IsDirichlet.compact_mechanism {b H G η R t : ℝ} {o : X}
    (hb : 1 ≤ b) (hH : 1 ≤ H) (hG : 0 ≤ G) (hη : 0 < η) (hR : 0 < R)
    (k : IsCompact (cyl t o R))
    (est : ∀ (s : ℝ) (z : X) (r : ℝ), 0 < r → cyl s z (b * √r) ⊆ cyl t o R →
      ∀ (J : Set ℝ) (V : Set X), IsOpen J → IsOpen V → cyl s z (b * √r) ⊆ J ×ˢ V →
      ∀ u ut, D.RegularOn J V u ut → (∀ q ∈ cyl s z (b * √r), 0 ≤ u q.1 q.2) →
      u (s - r) z ≤ H * u s z ∧ ∀ᵐ y ∂μ.restrict (ball z (η * √r)),
        √(hd₀.localGamma d₀ (u (s - r)) y) ≤ G / √r * u s y)
    (hi : IsOpen I) (ho : IsOpen U) (sub : cyl t o R ⊆ I ×ˢ U)
    (h : D.RegularOn I U v vt) (hp : ∀ q ∈ cyl t o R, 0 < v q.1 q.2)
    {s : ℝ} (a : t - R ^ 2 / 16 < s) (j : s ≤ t) :
    ∀ᵐ y ∂μ.restrict (ball o (R/4)),
      hd₀.localGamma d₀ (fun y => Real.log (v s y)) y - max 1 (9*G^2) * (vt s y / v s y) ≤
        max 1 (9*G^2) * (4*theta0 b H + 16*b^2) / R^2 := by
  let S := hd₀.windowClass d₀ (k.image continuous_snd)
  have u : S.Sol (cyl t o R) v vt :=
    ⟨fun z hz => ⟨z,hz,rfl⟩,I,U,hi,ho,sub,h.classical hd₀ hi ho⟩
  obtain ⟨c,d,l⟩ := S.sol_cont u
  refine local_mechanism_compact μ _ (hd₀.localGamma_nonneg d₀) hb hH hG hη hR k hp c d l
    ?_ ?_ ?_ ?_ a j ?_ ?_
  · intro y z r p i
    exact (est y z r p i I U hi ho (i.trans sub) _ _ h (fun q hq => (hp q (i hq)).le)).1
  · intro m y z r p i w
    obtain ⟨_,e⟩ := h.shift hd₀ hi ho m
    exact (est y z r p i I U hi ho (i.trans sub) _ _ e w).1
  · intro y z r p i
    exact (est y z r p i I U hi ho (i.trans sub) _ _ h (fun q hq => (hp q (i hq)).le)).2
  · intro m y z r p i w
    obtain ⟨_,e⟩ := h.shift hd₀ hi ho m
    exact (est y z r p i I U hi ho (i.trans sub) _ _ e w).2
  · intro θ r hθ hr hs φ hφ hn ha hw hg
    refine S.time_int u (ball o (R/4)) θ s r isOpen_ball isBounded_ball hθ hr ?_ φ hφ hn ha hw hg
    rintro ⟨z,y⟩ ⟨⟨h₁,h₂⟩,h₃⟩
    have e := mem_closedBall.mp (closure_ball_subset_closedBall h₃)
    exact ⟨⟨by nlinarith,by linarith⟩,mem_closedBall.mpr (by linarith)⟩
  · refine S.chain_log u hp s (ball o (R/4)) isOpen_ball ?_
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    rw [mem_singleton_iff] at hz
    change z = s at hz
    subst z
    exact ⟨⟨by nlinarith,j⟩,mem_closedBall.mpr (by linarith [mem_ball.mp hy])⟩

end
end LiYau.FormData
