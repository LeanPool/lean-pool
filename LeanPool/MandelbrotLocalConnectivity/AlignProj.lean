/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignProjA
public import LeanPool.MandelbrotLocalConnectivity.AlignActualB
public import LeanPool.MandelbrotLocalConnectivity.CanonK
public import LeanPool.MandelbrotLocalConnectivity.CanonL

/-!
# The pushed-forward segments and the marks of the canonical arcs

For the field `proj` of `AmpFinal.Align` ([Jas26a, 2.3 and Lemma 3.4 (b)]).

* `joins_leaf`: the middle leaf of a canonical rectangle joins the pair of ideal intervals that is
  listed for it, in both orientations.
* `is_hom`: a path that joins the pair listed as `α` is homotopic in `U \ 𝒦` to the leaf of `α`.
* `mark_of_is`: its class under the marking is `X.mark α`.
* `seg_mark`, `seg_mark'`: if `F^t ∘ (time-t segment)` joins the pair listed as `α`, then `P^t`
  takes the class of the segment to `X.mark α`.

Hypotheses: `Ident.RiemannMapping` and `CoverFacts.PlaneUnif` (both ACCEPTED), which give the
annular cover at the outer end; it serves as the third end in `CanonProof.Sys` (for `p = 2`).
`Listed X.E` is a part of
the conclusion of `CanonProof.canonicalComplete`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.AlignProj
open MLC.Funnel MLC.Surf MLC.CanonProof
open AlignM (OHtp OHomV OPath)

section
variable {U : Set ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {h : ZMod p → ℝ}
  {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/-- the middle leaf with the orientation of `α` -/
def oleaf (D : Canon U K lw Cerr) (α : Fin D.m × Bool) (y : ℝ) : ℂ :=
  if α.2 then AlignM.leaf D α.1 y else AlignM.leaf D α.1 (1 - y)

/-- in the quadrilateral of `α`, the middle vertical line lies over the oriented leaf -/
lemma quad_leaf (E : D.Quads h P) (α : Fin D.m × Bool) (hX : 0 < D.XH α.1) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    P (D.src α) (E.Φ α (((D.XH α.1 / 2 : ℝ) : ℂ) + y * I)) = oleaf D α y :=
  by
  have hB : ∀ y ∈ Ioo (0 : ℝ) 1, (((D.XH α.1 / 2 : ℝ) : ℂ) + y * I) ∈ Bx (D.XH α.1) :=
    fun y hy => bx_pt ⟨by linarith, by linarith⟩ hy
  obtain ⟨i, _ | _⟩ := α
  · have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 := E.turn (i, true) _ (Bx_sub_Qd _ (hB _ hy'))
    have h2 := E.base i _ (hB _ hy')
    have e :
      rot (D.XH i) (((D.XH i / 2 : ℝ) : ℂ) + ((1 - y : ℝ) : ℂ) * I) =
        ((D.XH i / 2 : ℝ) : ℂ) + y * I :=
      by simp only [rot]; push_cast; ring
    change P (D.ht i) (E.Φ (i, false) _) = AlignM.leaf D i (1 - y)
    change P (D.ht i) (E.Φ (i, false) (rot (D.XH i) _)) = P (D.hs i) (E.Φ (i, true) _) at h1
    dsimp only at h2 ⊢
    rw [e] at h1
    exact h1.trans h2
  · exact E.base i _ (hB y hy)

/-- **The leaf of `α` joins the pair of ideal intervals that is listed for `α`.** -/
theorem joins_leaf {E : D.Quads h P} (L : Listed E) (α : Fin D.m × Bool)
    (hX : 0 < D.XH α.1) :
    ∃ b : Arc P h,
      b.e = D.src α ∧ b.f = D.tgt α ∧ b.J = Ioo (E.lo α) (E.hi α) ∧ b.Joins (oleaf D α) :=
  by
  obtain ⟨b, b1, b2, b3, -, b5⟩ := L α
  have hx' : D.XH α.1 / 2 ∈ Ioo (-1) (D.XH α.1 + 1) := ⟨by linarith, by linarith⟩
  have hB : ∀ y ∈ Ioo (0 : ℝ) 1, (((D.XH α.1 / 2 : ℝ) : ℂ) + y * I) ∈ Qd (D.XH α.1) :=
    fun y hy => Bx_sub_Qd _ (bx_pt ⟨by linarith, by linarith⟩ hy)
  have hm :
    ∀ y ∈ Ioo (0 : ℝ) 1, E.Φ α (((D.XH α.1 / 2 : ℝ) : ℂ) + y * I) ∈ S (h (D.src α)) :=
    fun y hy => (E.bij α).mapsTo (hB y hy)
  refine
    ⟨b, b1, b2, b3, fun y => E.Φ α (((D.XH α.1 / 2 : ℝ) : ℂ) + y * I),
      (E.hol α).continuousOn.comp (by fun_prop) fun y hy => hB y hy, fun y hy => ⟨?_, ?_⟩,
      E.leaf_start α _ hx', ?_⟩
  · rw [b1]; exact hm y hy
  · rw [b1]; exact quad_leaf E α hX hy
  · refine ((E.leaf_start (D.bar α) _ hx').comp one_sub_lt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
    rw [← b5 _ (hm y hy)]
    refine congrArg Complex.im ?_
    change _ = E.Φ (D.bar α) (rot (D.XH α.1) (E.Ψ α (E.Φ α _)))
    rw [E.Ψ_Φ α (hB y hy)]
    refine congrArg _ ?_
    simp only [rot]; push_cast; ring

/-- **A path that joins the pair listed as `α` is homotopic to the leaf of `α`** in `U \ 𝒦`.
-/
theorem is_hom (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif) (H : Holes U K)
    (hA : ∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i)) {E : D.Quads h P}
    (L : Listed E) {b : Arc P h} {α : Fin D.m × Bool} (hI : Is E b α) (hX : 0 < D.XH α.1)
    {γ : ℝ → ℂ} (j : b.Joins γ) : OHomV U (⋃ i, K i) γ (oleaf D α) :=
  by
  obtain ⟨c, c1, c2, c3, c4⟩ := joins_leaf L α hX
  have hOE : OuterCoverExists := outerCoverExists hU hRM
  obtain ⟨h₀, P₀, hO⟩ := hOE U p K H
  obtain ⟨i1, i2, -, n, i4⟩ := hI
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 (E.lt α)
  have E1 : (up P₀ h₀ c).Eqv (up P₀ h₀ b) :=
    Arc.eqv_of_meet (sys H (extRiemann hRM) hA hO) (x := x) (n := n)
      (congrArg some (c1.trans i1)) (show x ∈ c.J by rw [c3]; exact hx)
      (show x + n ∈ b.J by rw [i4]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨e1, e2, e3⟩ := E1
  exact (eqv_hom hA c4 j ⟨Option.some.inj e1, Option.some.inj e2, e3⟩).symm
end

section act
open MLC.AmpFinal MLC.AlignActual unitInterval
variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

lemma holes : Holes X.U (KK X.K X.p) :=
  ⟨X.two_le, X.pp.disk, fun i => X.pc.compact _ i.val_lt, fun i => X.pc.conn _ i.val_lt,
    fun i => X.pc.nondeg _ i.val_lt, X.T.full, X.T.KU, fun i j hij =>
    X.pc.disj _ i.val_lt _ j.val_lt fun e => hij (ZMod.val_injective _ e)⟩

/-- **The marking takes a path that joins the pair listed as `α` to the mark of `α`.** -/
theorem mark_of_is (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif)
    (hL : Listed X.E) {b : Arc (fun i : ZMod X.p => X.P i.val) fun i => X.h i.val}
    {α : Fin X.D.m × Bool} (hI : Is X.E b α) {γ : ℝ → ℂ} (j : b.Joins γ) {y : C(I, ℂ)}
    (hy : AlignM.Rd X.mkk (AlignM.DT X.a X.p 0) γ y) :
    Hom (X.M.Fl 0) (AlignM.inc.comp y) (X.mark α) :=
  by
  have e := is_hom hRM hU (holes X) X.T.cov hL hI (X.ess α.1).1 j
  obtain ⟨i, _ | _⟩ := α
  · have h1 : Hom (AlignM.DT X.a X.p 0) y (revp (X.x i)) :=
      AlignM.Rd.same X.hmk.base (X.lands 0) e hy (X.hx.read i).rev
    exact AlignM.hom_inc hS hBJ X.φ X.Mo h1
  · have h1 : Hom (AlignM.DT X.a X.p 0) y (X.x i) :=
      AlignM.Rd.same X.hmk.base (X.lands 0) e hy (X.hx.read i)
    exact AlignM.hom_inc hS hBJ X.φ X.Mo h1

/--
**The pushed-forward segment is read by the marking of `U \ 𝒦`** as the image of its class under
`P^t`.
-/
theorem push_rd (hDC : Pseudo.DiskChart) {t : ℕ} (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf}
    (hℓ : Hor X.B ℓ) {r : ℕ × ℕ} (hr : r ∈ runs X.Z (Ct X.R t) ℓ.val)
    (hγ : OPath (⋃ i, KK X.K X.p i) fun u => X.F^[t] (run X.Z ℓ.val r.1 r.2 u)) :
    AlignM.Rd X.mkk (AlignM.DT X.a X.p 0) (fun u => X.F^[t] (run X.Z ℓ.val r.1 r.2 u))
      ((⟨(MLC.f X.a)^[t], (Prim.f_cont X.a).iterate t⟩ : C(ℂ, ℂ)).comp
        (rep (X.kk (8 * X.p) t) (AlignM.DT X.a X.p t) (run X.Z ℓ.val r.1 r.2))) :=
  by
  obtain ⟨h1, h2⟩ := X.Z.run_path X.T X.H hDC ℓ.property (X.hor_some hℓ) ht hr
  have h3 :=
    Act.rep_spec (AlignM.Rd.exists_ (X.hmk.idn (8 * X.p) le_rfl t ht) (X.lands t) h1 h2)
  have h4 := X.hmk.push le_rfl ht le_rfl h1.avoid h2 h3
  rw [Nat.sub_self] at h4
  have h5 :=
    X.hmk.near (8 * X.p - t) (Nat.sub_le _ _) _ hγ fun u hu =>
      (AlignM.Mk.it_U ht _).2 (h2 u hu)
  exact ⟨h4.proper, h5.symm.trans h4.hom⟩

/--
**The step to the marking for `proj`**: if the pushed-forward segment is homotopic in `U \ 𝒦` to a
path that joins the pair listed as `α`, then `P^t` takes the class of the segment to the mark of
`α`.
-/
theorem seg_mark' (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif)
    (hDC : Pseudo.DiskChart) (hL : Listed X.E) {t : ℕ} (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf}
    (hℓ : Hor X.B ℓ) {n : ℕ} (hn : n < X.tl t ℓ)
    {b : Arc (fun i : ZMod X.p => X.P i.val) fun i => X.h i.val} {α : Fin X.D.m × Bool}
    (hI : Is X.E b α) {γ : ℝ → ℂ} (hb : b.Joins γ)
    (hγ :
      OHomV X.U (⋃ i, KK X.K X.p i)
        (fun u => X.F^[t] (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2 u)) γ) :
    Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) :=
  by
  have h1 := push_rd X hDC ht hℓ (nrun_runs X.Z hn) hγ.ohom.left
  have h2 := mark_of_is X hRM hU hL hI hb (h1.congr X.hmk.base hγ)
  have e :
    (X.M.it t).comp (X.ts t ℓ n) =
      AlignM.inc.comp
        ((⟨(MLC.f X.a)^[t], (Prim.f_cont X.a).iterate t⟩ : C(ℂ, ℂ)).comp
          (rep (X.kk (8 * X.p) t) (AlignM.DT X.a X.p t)
            (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2))) :=
    ContinuousMap.ext fun u => AlignM.it_coe X.a t _
  exact e ▸ h2

/-- `seg_mark'` for the pushed-forward segment itself -/
theorem seg_mark (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif)
    (hDC : Pseudo.DiskChart) (hL : Listed X.E) {t : ℕ} (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf}
    (hℓ : Hor X.B ℓ) {n : ℕ} (hn : n < X.tl t ℓ)
    {b : Arc (fun i : ZMod X.p => X.P i.val) fun i => X.h i.val} {α : Fin X.D.m × Bool}
    (hI : Is X.E b α) {γ : ℝ → ℂ} (hb : b.Joins γ)
    (hγ :
      ∀ u ∈ Ioo (0 : ℝ) 1,
        γ u = X.F^[t] (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2 u)) :
    Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) :=
  seg_mark' X hRM hU hDC hL ht hℓ hn hI hb
    ((eqv_hom X.T.cov hb hb (Arc.Eqv.refl b)).congr hγ fun _ _ => rfl)

end act
end MLC.AlignProj
