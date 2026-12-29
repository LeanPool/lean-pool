/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignProj
public import LeanPool.MandelbrotLocalConnectivity.WeightWidthA
public import LeanPool.MandelbrotLocalConnectivity.WeightInjB
public import LeanPool.MandelbrotLocalConnectivity.AlignWeightZ
public import LeanPool.MandelbrotLocalConnectivity.AlignActualZ
public import LeanPool.MandelbrotLocalConnectivity.SurfacePair
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTCovA

/-!
# The field `proj` of `Align` for actual maps

[Jas26a, 2.3 (b), (c), 4.1], [Kah06, Lemmas 2.5, 2.6], proved. The `n`-th non-trivial time-`t`
segment of a leaf that does not escape has a pair of ideal intervals `(I, J)`, given by the
annular covers
`G : S r → U_N \ A_t`, `G' : S r' → U_N \ A_t` at its first and its last hole and the change `Θ`
of the covers; `a` is its width. The lift `χ : S r → S (h i)` of `F^t` is injective, with
dilatation at most `κ`, and
takes `(I, J)` to a pair `b` of `U \ 𝒦`, which the pushed-forward segment `F^t ∘ run` joins
(`WeightInj.far_arc`).

* `width_le_arc`: the length-area comparison `a ≤ κ W(b)`; for the source only the Moebius form
  `Cf` of `Θ` is used, not a system of ends.
* `image`: `b` exists, the pushed-forward segment joins it, and `a ≤ κ W(b)`. That `F^t ∘ run` is
  not trivial in `U \ 𝒦` is not a hypothesis: it follows from the non-triviality at time `t`.
* `listed`: if `W(b) > 2`, the pair `b` is an arc `α` of the diagram (`CanonProof.Complete`),
  `W(b) = X α + 2`, and `P^t` takes the class of the segment to the mark of `α`
  (`AlignProj.seg_mark`).
* `proj_seg'`, `proj_seg`: the fields `a'`, `comp`, `listed` of `AlignActual.SegQ`, with `a' =
  W(b)`; for `FullC` completeness is a field of `Act`.

Hypotheses: `Ident.RiemannMapping`, `CoverFacts.PlaneUnif`, `CanonProof.QuadMap`,
`Pseudo.DiskChart`, all ACCEPTED (see their docstrings).
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.WeightProj
open MLC.Funnel MLC.Surf MLC.AmpFinal MLC.AlignActual
open MLC.CanonProof (Arc allP allh allF Cf Jv QU QuadMap)

/-! ## 1. The width comparison -/

/--
**`a ≤ κ W(b)`** for the image pair `b` under `χ`: `b.T ∘ χ = χ' ∘ Θ`. As
`WeightWidth.wid_le_lifts`, without a system of ends for the source.
-/
theorem width_le_arc {ι : Type*} {Y : Set ℂ} {Fl : ι → Filter ℂ} {P : ι → ℂ → ℂ} {h : ι → ℝ}
    (Sy : CanonProof.Sys Y Fl P h) (hQ : QuadMap) (b : Arc P h) {r r' : ℝ} {Θ χ χ' : ℂ → ℂ}
    {α β γ δ : ℝ} (Cf₀ : Cf r r' Θ α β γ δ) (hΘ : MapsTo Θ (S r) (S r')) {κ : ℝ}
    (hκ : 0 ≤ κ) {C : Set ℂ} (hC : C.Countable) (hm : MapsTo χ (S r) (S (h b.e)))
    (hi : InjOn χ (S r)) (hχc : ContinuousOn χ (S r))
    (hd : ∀ z ∈ S r \ C, WeightWidth.Dil κ χ z) (hm' : MapsTo χ' (S r') (S (h b.f)))
    (hlow : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S r, z.im < δ → (χ z).im < ε)
    (hlow' : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ S r', z.im < δ → (χ' z).im < ε)
    (hb : ∀ z ∈ S r, χ' (Θ z) = b.T (χ z)) {lo hi' a : ℝ} {Φ Ψ : ℂ → ℂ}
    (hJ : Jv r r' Θ = Ioo lo hi') (q : QU r lo hi' a Φ Ψ) : a ≤ κ * b.wid :=
  by
  obtain ⟨R'⟩ := CanonProof.exists_rec Sy hQ b
  obtain ⟨_, _, _, _, M⟩ := Sy.cf b.L b.N
  have hh := Sy.pos b.e
  rw [R'.wid]
  have mem : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo (0 : ℝ) 1, χ (Φ (x + y * I)) ∈ S (h b.e) :=
    fun x hx y hy => hm (q.m (CanonProof.bx_pt hx hy))
  refine
    WeightWidth.width_le q R'.q hκ hC hm hi hχc (fun z hz => (hd z hz).1)
      (fun z hz => (hd z hz).2) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨u, hu⟩ := q.start' hx
    have k1 : Tendsto (fun y : ℝ => (χ (Φ (x + y * I))).im / h b.e) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((WeightWidth.low_of_uniform hlow (fun z hz => (hm hz).1) u).comp hu).div_const
          (h b.e)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k1 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using
        (AlignWeight.qu_im_mem R'.q (mem x hx y hy)).1.le
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using
        AlignWeight.qu_im_le R'.q hh (mem x hx y hy)
  · obtain ⟨u, hu, h2⟩ := q.fin' hx
    obtain ⟨v, hv⟩ := Cf₀.lim_up hΘ (x := u) (by rw [hJ]; exact hu)
    have hv' : Tendsto Θ (𝓝[S r] ((u : ℂ) + r * I)) (𝓝[S r'] (v : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hv, eventually_mem_nhdsWithin.mono fun z hz => hΘ hz⟩
    have k0 : Tendsto (fun y : ℝ => (b.T (χ (Φ (x + y * I)))).im) (𝓝[<] 1) (𝓝 0) :=
      by
      refine
        (((WeightWidth.low_of_uniform hlow' (fun z hz => (hm' hz).1) v).comp hv').comp
              h2).congr'
          ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      simp only [comp_apply, hb _ (q.m (CanonProof.bx_pt hx hy))]
    have k1 :
      Tendsto (fun y : ℝ => 1 - (b.T (χ (Φ (x + y * I)))).im / h b.f) (𝓝[<] 1) (𝓝 1) := by
      simpa using (k0.div_const (h b.f)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' k1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      have := AlignWeight.qu_high_strip R'.q M b.L R'.J_eq (b.L.m (mem x hx y hy))
      rw [b.L.l _ (mem x hx y hy)] at this; linarith
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using
        (AlignWeight.qu_im_mem R'.q (mem x hx y hy)).2.le

/-! ## 2. The image pair -/

variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

/-- the pushed-forward segment -/
def prun (t : ℕ) (ℓ : X.B.Leaf) (n : ℕ) (u : ℝ) : ℂ :=
  X.F^[t] (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2 u)

/-- `F^t` takes a hole of time `t` into one of the `K i` -/
lemma hole_maps {t : ℕ} (ht : t ≤ 8 * X.p) {Y : X.R.Disk} (hY : Y ∈ Ct X.R t) :
    ∃ i, MapsTo X.F^[t] (Y.val.2 ∩ Tn X.F (KK X.K X.p) t) (KK X.K X.p i) :=
  by
  have hcn : IsConnected (Y.val.2 ∩ Tn X.F (KK X.K X.p) t) := by
      rw [hole_eq ht hY]; exact hole_conn Y
  obtain ⟨z, hz⟩ := hcn.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (show X.F^[t] z ∈ ⋃ i, KK X.K X.p i from hz.2)
  have Cy := X.R.cyc
  have h1 :=
    stay (A := KK X.K X.p i) (B := ⋃ j ∈ {j | j ≠ i}, KK X.K X.p j) (Cy.compact i).isClosed
      ((toFinite _).isClosed_biUnion fun j _ => (Cy.compact j).isClosed)
      (disjoint_iUnion₂_right.2 fun j hj => Cy.disj _ _ (Ne.symm hj))
      (hcn.isPreconnected.image _ (X.R.dbl.cont.iterate t).continuousOn)
      (by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (show X.F^[t] w ∈ ⋃ i, KK X.K X.p i from hw.2)
        by_cases e : j = i
        · exact Or.inl (e ▸ hj)
        · exact Or.inr (mem_iUnion₂.2 ⟨j, e, hj⟩))
      ⟨_, ⟨z, hz, rfl⟩, hi⟩
  exact ⟨i, fun w hw => h1 ⟨w, hw, rfl⟩⟩

/-- the lift of `F^t` to the annular covers, at a hole of time `t` -/
lemma setup {t : ℕ} (ht : t ≤ 8 * X.p) {Y : X.R.Disk} {G : ℂ → ℂ} {r : ℝ}
    (C : TCov X.R X.U t Y G r) {i : ZMod X.p}
    (hi : MapsTo X.F^[t] (Y.val.2 ∩ Tn X.F (KK X.K X.p) t) (KK X.K X.p i)) :
    WeightInj.Setup X.F^[t] X.U (X.F^[8 * X.p - t] ⁻¹' X.U) (⋃ j, KK X.K X.p j)
      (Y.val.2 ∩ Tn X.F (KK X.K X.p) t) (KK X.K X.p i) G (X.P i.val) r (X.h i.val) :=
  WeightInj.setup_iter X.R.dbl X.R.cyc ht X.T.hU (subset_closure.trans X.pp.sub)
    (iUnion_subset X.T.KU)
    (fun n h1 h2 => by rw [AlignM.un_KK]; exact X.marked.second n h1 h2) C.toACov
    (X.T.cov i) hi

/--
**The image pair.** The pushed-forward segment joins a pair `b` of ideal intervals of `U \ 𝒦` over
two holes, and `a ≤ κ W(b)`.
-/
theorem image (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif) (hQ : QuadMap)
    {t : ℕ} (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf} {n : ℕ} {Y Y' : X.R.Disk} (hY : Y ∈ Ct X.R t)
    (hY' : Y' ∈ Ct X.R t) {G G' Θ Φ Ψ : ℂ → ℂ} {r r' lo hi a cA cB cC cD : ℝ}
    (C : TCov X.R X.U t Y G r) (C' : TCov X.R X.U t Y' G' r') (T : Chg G r G' r' Θ)
    {ψ : ℝ → ℂ} (J : Joins G r Θ (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2) ψ)
    (hE : HighE r ψ) (cf : Cf r r' Θ cA cB cC cD) (hJ : Jv r r' Θ = Ioo lo hi)
    (q : QU r lo hi a Φ Ψ) :
    ∃ b : Arc (fun i : ZMod X.p => X.P i.val) fun i => X.h i.val,
      b.Joins (prun X t ℓ n) ∧ a ≤ X.κ * b.wid :=
  by
  have hR := extRiemann hRM
  have hOE : CanonProof.OuterCoverExists := CanonProof.outerCoverExists hU hRM
  obtain ⟨h₀, P₀, hO⟩ := hOE X.U X.p (KK X.K X.p) (AlignProj.holes X)
  have Sy := CanonProof.sys (AlignProj.holes X) hR X.T.cov hO
  obtain ⟨i, hi₁⟩ := hole_maps X ht hY
  obtain ⟨j, hj⟩ := hole_maps X ht hY'
  have S₁ := setup X ht C hi₁
  have S₂ := setup X ht C' hj
  obtain ⟨χ, c, hlow⟩ := S₁.exists_chi
  obtain ⟨χ', c', hlow'⟩ := S₂.exists_chi
  obtain ⟨b, rfl, rfl, hb, -, hbj⟩ := WeightInj.far_arc Sy S₁ S₂ c c' hlow hlow' T J hE
  refine ⟨b, hbj, ?_⟩
  obtain ⟨Z, hZ, -, hd⟩ :=
    WeightInj.chi_dil_iter X.pp X.hκ X.hd le_rfl ht S₁ c C.hol (X.T.cov b.e).holo
      (Sy.af (some b.e)).deriv_ne
  exact
    width_le_arc Sy hQ (CanonProof.up P₀ h₀ b) cf T.maps (zero_le_one.trans X.hκ) hZ c.maps
      (S₁.chi_inj c) c.cont hd c'.maps hlow hlow' hb hJ q

/-- **A wide image pair is listed**: the case `W(b) > 2` of `proj`. -/
theorem listed (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif)
    (hDC : Pseudo.DiskChart) (hL : CanonProof.Listed X.E) (hC : CanonProof.Complete X.E)
    {t : ℕ} {ℓ : X.B.Leaf} {n : ℕ} (hs : X.Seg t ℓ n)
    {b : Arc (fun i : ZMod X.p => X.P i.val) fun i => X.h i.val}
    (hb : b.Joins (prun X t ℓ n)) (h2 : 2 < b.wid) :
    ∃ α, Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) ∧ b.wid ≤ X.B.X α + 2 :=
  by
  obtain ⟨α, hα, -⟩ := hC b h2
  have h3 : X.B.X α = b.wid - 2 := hα.2.2.1
  exact
    ⟨α, AlignProj.seg_mark X hRM hU hDC hL hs.1 hs.2.1 hs.2.2 hα hb fun _ _ => rfl, by
      rw [h3]; linarith⟩

/--
**The field `proj` at one segment**, from the pair `(I, J)` of the segment and its rectangle of
width `a`: the fields `a'`, `comp`, `listed` of `AlignActual.SegQ`. Completeness is a hypothesis.
-/
theorem proj_seg' (hRM : Ident.RiemannMapping) (hU : CoverFacts.PlaneUnif) (hQ : QuadMap)
    (hDC : Pseudo.DiskChart) (hL : CanonProof.Listed X.E) (hCo : CanonProof.Complete X.E)
    {t : ℕ} {ℓ : X.B.Leaf} {n : ℕ} (hs : X.Seg t ℓ n) {Y Y' : X.R.Disk}
    (h1 : X.Z.src ℓ.val (nrun X.Z t ℓ.val n).1 = Y)
    (h2 : X.Z.tgt ℓ.val (nrun X.Z t ℓ.val n).2 = some Y') {G G' Θ Φ Ψ : ℂ → ℂ}
    {r r' lo hi a cA cB cC cD : ℝ} (C : TCov X.R X.U t Y G r) (C' : TCov X.R X.U t Y' G' r')
    (T : Chg G r G' r' Θ) {ψ : ℝ → ℂ}
    (J : Joins G r Θ (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2) ψ)
    (hE : HighE r ψ) (cf : Cf r r' Θ cA cB cC cD) (hJ : Jv r r' Θ = Ioo lo hi)
    (q : QU r lo hi a Φ Ψ) :
    ∃ a' : ℝ,
      a ≤ X.κ * a' ∧
        (2 < a' →
          ∃ α,
            Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) ∧ a' ≤ X.B.X α + 2) :=
  by
  have hq := nrun_runs X.Z hs.2.2
  have hY : Y ∈ Ct X.R t := h1 ▸ (X.Z.mem_runs.1 hq).2.1
  obtain ⟨Y₁, k1, k2⟩ := X.Z.run_tgt ℓ.property (X.hor_some hs.2.1) hq
  have hY' : Y' ∈ Ct X.R t := Option.some.inj (k2.symm.trans h2) ▸ k1
  obtain ⟨b, h3, h4⟩ := image X hRM hU hQ hs.1 hY hY' C C' T J hE cf hJ q
  exact ⟨b.wid, h4, listed X hRM hU hDC hL hCo hs h3⟩

/-- `proj_seg'` for the complete diagram `FullC` -/
theorem proj_seg (X : Act hS hBJ 53 FullC) (hRM : Ident.RiemannMapping)
    (hU : CoverFacts.PlaneUnif) (hQ : QuadMap) (hDC : Pseudo.DiskChart) {t : ℕ}
    {ℓ : X.B.Leaf} {n : ℕ} (hs : X.Seg t ℓ n) {Y Y' : X.R.Disk}
    (h1 : X.Z.src ℓ.val (nrun X.Z t ℓ.val n).1 = Y)
    (h2 : X.Z.tgt ℓ.val (nrun X.Z t ℓ.val n).2 = some Y') {G G' Θ Φ Ψ : ℂ → ℂ}
    {r r' lo hi a cA cB cC cD : ℝ} (C : TCov X.R X.U t Y G r) (C' : TCov X.R X.U t Y' G' r')
    (T : Chg G r G' r' Θ) {ψ : ℝ → ℂ}
    (J : Joins G r Θ (run X.Z ℓ.val (nrun X.Z t ℓ.val n).1 (nrun X.Z t ℓ.val n).2) ψ)
    (hE : HighE r ψ) (cf : Cf r r' Θ cA cB cC cD) (hJ : Jv r r' Θ = Ioo lo hi)
    (q : QU r lo hi a Φ Ψ) :
    ∃ a' : ℝ,
      a ≤ X.κ * a' ∧
        (2 < a' →
          ∃ α,
            Hom (X.M.Fl 0) ((X.M.it t).comp (X.ts t ℓ n)) (X.mark α) ∧ a' ≤ X.B.X α + 2) :=
  proj_seg' X hRM hU hQ hDC X.full.2 X.full.1 hs h1 h2 C C' T J hE cf hJ q

end MLC.WeightProj
