/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyO
public import LeanPool.MandelbrotLocalConnectivity.WxH
public import LeanPool.MandelbrotLocalConnectivity.WxI
public import LeanPool.MandelbrotLocalConnectivity.Wr5F

/-!
# The place of the boundary values of `η` over a side (C2)

For the Wave Lemma (`Wy.Place` of `MLC/WyN.lean`). `η` maps the strip of the cover of `D ∖ A'`
univalently to that of `D ∖ A`, with `P ∘ η = E`. Over the arc
`(a, b)` between the marks of a side `X` of `A'` at a petal `W`, `η` has boundary values in one
interval `[u + j, v + j]` of the marks of a larger side `I` of `A`.

* `Btw`: the statement of `Wr5.between` (a657b64315b06de2b): near the arc between the marks of two
  rays, `r ∘ P` lies in the region between the rays.
* `to_inner`: over the arc of `X`, `E` goes to `A`: its limit points are in `A'` and in the
  closure of the region, so in `W ⊆ r '' A`.
* `near_low`: near `A`, the strip of `A` is low. So `Im η → 0` over the arc, and `loc_vals` (by
  `base_vals`) gives continuous real boundary values.
* `rgn_disj`: the regions of `X` and of the complementary side `(I.2, I.1 + 1)` are disjoint. So
  no boundary value is in a gap `(v + j, u + j + 1)`.
* `place_of`: **`Place` from `Btw`**: the values form an interval, which lies in one `[u + j, v +
  j]`. `place`: with `Wr5.between`.
* `ord`: `Ord` from `order_of` and `Wr5.marks`; **`waveLem`: C2**, by `Wy.waveLem_of`.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.Rg MLC.Wy
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

/--
the statement of `between`: over the arc between the marks `u < v` of the rays `θ' > θ` that land
on `W ⊆ r '' A`, `r ∘ P` is in the region between them
-/
def Btw : Prop :=
  ∀ (c : ℂ) (D : Set ℂ) (r : ℂ → ℂ) (A : Set ℂ) (P : ℂ → ℂ) (h : ℝ),
    c ∈ M →
      Dsk c D r A P h →
        ∀ W : Set ℂ,
          IsClosed W →
            W ⊆ r '' A →
              ∀ (z z' : ℂ) (θ θ' : ℝ),
                z ∈ W →
                  z' ∈ W →
                    Ld (Rb c) θ z →
                      Ld (Rb c) θ' z' →
                        θ < θ' →
                          θ' < θ + 1 →
                            ∀ u v : ℝ,
                              Rm c r P h θ' u →
                                Rm c r P h θ v →
                                  u < v →
                                    v < u + 1 →
                                      ∀ s ∈ Ioo u v,
                                        ∀ᶠ w in 𝓝[S h] (s : ℂ), r (P w) ∈ Rgn c W z z' θ θ'

lemma int01 {k : ℤ} (h : (0 : ℝ) < k) (h' : (k : ℝ) < 1) : False :=
  int_no (k := k - 1) (by push_cast; linarith) (by push_cast; linarith)

/--
**local boundary values**: over an interval of the base where `Im η → 0`, `η` has continuous real
boundary values
-/
lemma loc_vals {η : ℂ → ℂ} {h h' a b : ℝ} (hh : 0 < h) (hd : DifferentiableOn ℂ η (S h))
    (hm : MapsTo η (S h) (S h'))
    (hl : ∀ s ∈ Ioo a b, Tendsto (fun z => (η z).im) (𝓝[S h] (s : ℂ)) (𝓝 0)) :
    ∃ β : ℝ → ℝ,
      ContinuousOn β (Ioo a b) ∧ ∀ s ∈ Ioo a b, Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (β s : ℂ)) :=
  by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hS : ∀ w : ℂ, w.im ∈ Ioo 0 1 → (h : ℂ) * w ∈ S h := fun w hw =>
    by
    change ((h : ℂ) * w).im ∈ Ioo 0 h
    rw [im_ofReal_mul]; exact ⟨mul_pos hh hw.1, by nlinarith [hw.2]⟩
  have hdΦ : DifferentiableOn ℂ (fun w => η (h * w)) (Ioo (a / h) (b / h) ×ℂ Ioo 0 1) :=
    hd.comp (by fun_prop : Differentiable ℂ fun w : ℂ => (h : ℂ) * w).differentiableOn
      fun w hw => hS w hw.2
  have hx : ∀ x ∈ Ioo (a / h) (b / h), x * h ∈ Ioo a b := fun x hx =>
    ⟨(div_lt_iff₀ hh).1 hx.1, (lt_div_iff₀ hh).1 hx.2⟩
  have hlΦ :
    ∀ x ∈ Ioo (a / h) (b / h),
      Tendsto (fun y : ℝ => (η (h * (x + y * I))).im) (𝓝[>] 0) (𝓝 0) :=
    fun x hx' =>
    by
    have h1 :
      Tendsto (fun y : ℝ => (h : ℂ) * (x + y * I)) (𝓝[>] 0) (𝓝[S h] ((x * h : ℝ) : ℂ)) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun y : ℝ => (h : ℂ) * (x + y * I) := by fun_prop
        exact (this.tendsto' _ _ (by push_cast; ring)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
        exact hS _ (by simpa using hy)
    exact (hl _ (hx x hx')).comp h1
  obtain ⟨β, -, b2, b3, -⟩ := base_vals hdΦ (fun w hw => hm (hS w hw.2)) hlΦ
  have hx' : ∀ s ∈ Ioo a b, s / h ∈ Ioo (a / h) (b / h) := fun s hs =>
    ⟨div_lt_div_of_pos_right hs.1 hh, div_lt_div_of_pos_right hs.2 hh⟩
  have hη : ∀ z, η z = η (h * (z / h)) := fun z => by rw [mul_div_cancel₀ _ hh0]
  have hdiv :
    ∀ x : ℝ,
      Tendsto (fun z : ℂ => z / h) (𝓝[S h] (x : ℂ))
        (𝓝[{w : ℂ | 0 < w.im}] ((x / h : ℝ) : ℂ)) :=
    fun x => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun z : ℂ => z / h := by fun_prop
      exact (this.tendsto' _ _ (by push_cast; rfl)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [div_ofReal_im]; exact div_pos hz.1 hh
  refine
    ⟨fun s => β (s / h), b2.comp (continuousOn_id.div_const h) fun s hs => hx' s hs,
      fun s hs => ?_⟩
  exact ((b3 _ (hx' s hs)).comp (hdiv s)).congr fun z => (hη z).symm

/-- **near `A` the strip is low** -/
lemma near_low {A D : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (hD : IsOpen D) (hA : IsCompact A)
    (hAD : A ⊆ D) (C : AC A (D \ A) P h)
    (fib : ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ i : ℤ, w = z + i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, IsOpen N ∧ A ⊆ N ∧ ∀ z ∈ S h, P z ∈ N → z.im < δ :=
  by
  obtain ⟨ρ, hρ, hρD⟩ := hA.exists_cthickening_subset_open hD hAD
  obtain ⟨ε, hε, hup⟩ := Wr5.up C fib (hA.cthickening (r := ρ)) hρD
  set B := Icc (0 : ℝ) 1 ×ℂ Icc δ (h - ε)
  have hBS : B ⊆ S h := fun z hz => ⟨hδ.trans_le hz.2.1, by linarith [hz.2.2]⟩
  have hPB : IsCompact (P '' B) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (C.diff.continuousOn.mono hBS)
  refine
    ⟨thickening ρ A ∩ (P '' B)ᶜ, isOpen_thickening.inter hPB.isClosed.isOpen_compl,
      fun x hx => ⟨self_subset_thickening hρ A hx, ?_⟩, fun z hz hP => ?_⟩
  · rintro ⟨w, hw, e⟩; exact (C.maps (hBS hw)).2 (e ▸ hx)
  · by_contra hlt
    push Not at hlt
    have h1 := hup z hz (thickening_subset_cthickening _ _ hP.1)
    apply hP.2
    have e : P (z + ((-⌊z.re⌋ : ℤ) : ℂ)) = P z := Pw.per_int C.period _ z hz
    refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨⟨?_, ?_⟩, ?_, ?_⟩, e⟩
    · simp only [add_re, intCast_re]; push_cast; linarith [Int.floor_le z.re]
    · simp only [add_re, intCast_re]; push_cast; linarith [Int.lt_floor_add_one z.re]
    · simpa using hlt
    · simpa using h1

variable {c : ℂ}

/-- **over the arc of the side, `E` goes to `A`** -/
lemma to_inner {D r A A' E h} (B : Dsk c D r A' E h) (hAA : A ⊆ A') {R : Set ℂ} {s : ℝ}
    (hev : ∀ᶠ w in 𝓝[S h] (s : ℂ), r (E w) ∈ R)
    (hR : ∀ p ∈ A', r p ∈ closure R → r p ∈ r '' A) {N : Set ℂ} (hN : IsOpen N)
    (hAN : A ⊆ N) : ∀ᶠ w in 𝓝[S h] (s : ℂ), E w ∈ N :=
  by
  by_contra hno
  rw [not_eventually] at hno
  have hK : IsCompact (closure D ∩ Nᶜ) :=
    B.bdd.isCompact_closure.inter_right hN.isClosed_compl
  have hfr : ∃ᶠ w in 𝓝[S h] (s : ℂ), E w ∈ closure D ∩ Nᶜ :=
    (hno.and_eventually self_mem_nhdsWithin).mono fun w h =>
      ⟨subset_closure (B.ac.maps h.2).1, h.1⟩
  obtain ⟨p, ⟨-, hpN⟩, hp⟩ := hK.exists_mapClusterPt_of_frequently hfr
  obtain ⟨O, -, hO1, hO2, hO3⟩ := B.near
  have clos : ∀ T : Set ℂ, (∀ᶠ w in 𝓝[S h] (s : ℂ), E w ∈ T) → p ∈ closure T := fun T hT =>
    mem_closure_iff_clusterPt.2 (ClusterPt.mono hp (tendsto_principal.2 hT))
  have hpA' : p ∈ A' := by
    by_contra hpA
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 B.cpt.isClosed.isOpen_compl p hpA
    have hAO : A' ⊆ (closedBall p (ε / 2))ᶜ := fun x hx hx' =>
      hb (closedBall_subset_ball (by linarith) hx') hx
    obtain ⟨δ, hδ, hlow⟩ := B.ac.low _ isClosed_closedBall.isOpen_compl hAO
    have him : ∀ᶠ w in 𝓝 (s : ℂ), w.im < δ :=
      continuous_im.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
    have :=
      clos _
        ((Filter.Eventually.and
              (mem_nhdsWithin_of_mem_nhds him : ∀ᶠ w in 𝓝[S h] (s : ℂ), w.im < δ)
              self_mem_nhdsWithin).mono
          fun w hw => hlow w hw.2 hw.1)
    rw [closure_compl] at this
    exact this (ball_subset_interior_closedBall (mem_ball_self (by linarith)))
  have hrp : r p ∈ closure R :=
    by
    have hc : ContinuousAt r p :=
      (B.holo.differentiableAt (B.opn.mem_nhds (hO2 (hO1 hpA')))).continuousAt
    exact
      mem_closure_iff_clusterPt.2
        (ClusterPt.mono (hp.continuousAt_comp hc) (tendsto_principal.2 hev))
  obtain ⟨q, hq, e⟩ := hR p hpA' hrp
  have := hO3 (hO1 (hAA hq)) (hO1 hpA') e
  exact hpN (this ▸ hAN hq)

section
variable {S : Set ℂ} {z z' : ℂ} {u u' : ℝ}

/-- a point of the filled Julia set in the closure of the region and not in it is in `S` -/
lemma Rg2.front (R : Rg2 c S z z' u u') {x : ℂ} (hx : x ∈ fill c)
    (hcl : x ∈ closure (Rgn c S z z' u u')) (hn : x ∉ Rgn c S z z' u u') : x ∈ S :=
  by
  have hF : IsClosed (S ∪ (ry (Rb c) z u ∪ ry (Rb c) z' u')) :=
    R.cpt.isClosed.union (((dynM R.hc).ry_closed R.l).union ((dynM R.hc).ry_closed R.l'))
  have h1 :=
    frontier_comp_subset hF (Rb c ((u + u') / 2) 1) ⟨hcl, fun h => hn (interior_subset h)⟩
  rcases h1 with h1 | (h1 | ⟨t, ht, e⟩) | (h1 | ⟨t, ht, e⟩)
  · exact h1
  · exact (mem_singleton_iff.1 h1) ▸ R.hz
  · exact absurd (e ▸ hx) ((dynM R.hc).esc _ _ ht)
  · exact (mem_singleton_iff.1 h1) ▸ R.hz'
  · exact absurd (e ▸ hx) ((dynM R.hc).esc _ _ ht)
end

/-- **the regions of a side and of the complementary side of a larger side are disjoint** -/
lemma rgn_disj {W : Set ℂ} {z₁ z₁' z₂ z₂' : ℂ} {X I : ℝ × ℝ} (R1 : Rg2 c W z₁ z₁' X.1 X.2)
    (R2 : Rg2 c W z₂' z₂ I.2 (I.1 + 1)) (h1 : I.1 ≤ X.1) (h2 : X.2 ≤ I.2) :
    Disjoint (Rgn c W z₁ z₁' X.1 X.2) (Rgn c W z₂' z₂ I.2 (I.1 + 1)) :=
  by
  have a1 := R1.lt; have a2 := R2.lt
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨q, hq1, hq2⟩
  have e :
    Rgn c W z₁ z₁' X.1 X.2 =
      connectedComponentIn (W ∪ (ry (Rb c) z₁ X.1 ∪ ry (Rb c) z₁' X.2))ᶜ q :=
    connectedComponentIn_eq hq1
  have hsub : Rgn c W z₂' z₂ I.2 (I.1 + 1) ⊆ Rgn c W z₁ z₁' X.1 X.2 :=
    by
    rw [e]
    refine
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hq2 fun w hw hw' => ?_
    rcases hw' with h | h | h
    · exact connectedComponentIn_subset _ _ hw (Or.inl h)
    · exact
        disjoint_left.1
          (R2.rys R1.l fun k hk => int01 (k := k) (by linarith [hk.1]) (by linarith [hk.2]))
          hw h
    · exact
        disjoint_left.1
          (R2.rys R1.l' fun k hk =>
            int01 (k := k) (by linarith [hk.1]) (by linarith [hk.2]))
          hw h
  exact
    R1.ray (θ := (I.2 + (I.1 + 1)) / 2) (v := 1)
      (fun k hk => int_no (k := k) (by linarith [hk.1]) (by linarith [hk.2])) one_pos
      (hsub R2.mid)

/-- a gap between two intervals of marks -/
lemma gap {u v : ℝ} (_huv : u < v) (hvu : v < u + 1) {j k : ℤ} (hjk : j < k) {y y' : ℝ}
    (hy : y ∈ Icc (u + j) (v + j)) (hy' : y' ∈ Icc (u + k) (v + k)) :
    ∃ g ∈ Icc y y', ∀ m : ℤ, g ∉ Icc (u + m) (v + m) :=
  by
  have hk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  refine
    ⟨(v + u + 1) / 2 + j, ⟨by linarith [hy.2], by linarith [hy'.1]⟩, fun m hm =>
      int01 (k := m - j) ?_ ?_⟩
  · push_cast; linarith [hm.2]
  · push_cast; linarith [hm.1]

/-- **`Place` from `between`** -/
theorem place_of (hB : Btw) : ∀ (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (K : Set ℂ) (D : Set ℂ)
    (r : ℂ → ℂ) (A A' : Set ℂ) (E P η : ℂ → ℂ) (h h' : ℝ), c ∈ M → Rg.Lv c n t t' y y' K → Dsk c D
    r A' E h → Dsk c D r A P h' → A ⊆ A' →
    Et η h h' 1 → (∀ z ∈ S h, P (η z) = E z) → ∀ i < n, (f c)^[i] '' K ⊆ r '' A → ∀ X I : ℝ × ℝ,
        Side c ((f c)^[i] '' K) (r '' A') X.1 X.2 → Side c ((f c)^[i] '' K) (r '' A)
        I.1 I.2 → I.1 ≤ X.1 → X.2 ≤ I.2 →
    ∀ a b u v : ℝ, Rm c r E h X.2 a → Rm c r E h X.1 b → a < b → b < a + 1 → Rm c r P h' I.2 u →
        Rm c r P h' I.1 v → u < v → v < u + 1 →
    ∃ j : ℤ, ∀ s ∈ Ioo a b, ∃ s' ∈ Icc (u + j) (v + j), Tendsto η (𝓝[S h] (s : ℂ)) (𝓝 (s' : ℂ)) :=
        by
  intro c n t t' y y' K D r A A' E P η h h' hc L B C hAA ET hPE i hi hW X I SX SI hI1 hI2 a b u v
      hma hmb hab hba hmu hmv huv hvu
  obtain ⟨hX, hX', z₁, hz₁, z₁', hz₁', l₁, l₁', hdis⟩ := SX
  obtain ⟨hI, hI', z₂, hz₂, z₂', hz₂', l₂, l₂', -⟩ := SI
  have hper : Rb c (I.1 + 1) = Rb c I.1 := funext (Btt.Rb_per c I.1)
  have l₂p : Ld (Rb c) (I.1 + 1) z₂ := by rw [Ld, hper]; exact l₂
  have R1 := petal_rg2 L hi hz₁ hz₁' l₁ l₁' hX hX'
  have R2 := petal_rg2 L hi hz₂' hz₂ l₂' l₂p hI' (by linarith)
  have hWc : IsClosed ((f c)^[i] '' K) := R1.cpt.isClosed
  have bB := hB c D r A' E h hc B _ hWc (hW.trans (image_mono hAA)) z₁ z₁' X.1 X.2 hz₁ hz₁' l₁ l₁'
      hX hX' a b hma hmb hab hba
  have bC : ∀ j : ℤ, ∀ s ∈ Ioo (v + j) (u + j + 1), ∀ᶠ w in 𝓝[S h'] (s : ℂ), r (P w)
      ∈ Rgn c ((f c)^[i] '' K) z₂' z₂ I.2 (I.1 + 1) := fun j => by
    have m1 : Rm c r P h' (I.1 + 1) (v + j) :=
      by simp only [Rm, Btt.Rb_per]; exact Rm.shift C.ac.period hmv j
    have m2 : Rm c r P h' I.2 (u + j + 1) := by
      have := Rm.shift C.ac.period hmu (j + 1)
      push_cast at this
      rwa [← add_assoc] at this
    exact hB c D r A P h' hc C _ hWc hW z₂' z₂ I.2 (I.1 + 1) hz₂' hz₂ l₂' l₂p hI' (by linarith)
        (v + j) (u + j + 1) m1 m2 (by linarith) (by linarith)
  obtain ⟨O, -, hO1, hO2, -⟩ := C.near
  -- `Im η → 0` over the arc
  have him : ∀ s ∈ Ioo a b, Tendsto (fun z => (η z).im) (𝓝[S h] (s : ℂ)) (𝓝 0) := fun s hs => by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨N, hN, hAN, hNl⟩ := near_low C.opn C.cpt (hO1.trans hO2) C.ac C.fib hδ
    have hR : ∀ p ∈ A', r p ∈ closure (Rgn c ((f c)^[i] '' K) z₁ z₁' X.1 X.2) → r p ∈ r '' A :=
        fun p hp hcl =>
      hW (R1.front (B.fill ⟨p, hp, rfl⟩) hcl fun h => disjoint_left.1 hdis ⟨p, hp, rfl⟩ h)
    filter_upwards [to_inner B hAA (bB s hs) hR hN hAN, self_mem_nhdsWithin] with w h1 h2
    have h3 := ET.maps h2
    rw [Real.dist_eq, sub_zero, abs_of_pos h3.1]
    exact hNl _ h3 (by rw [hPE w h2]; exact h1)
  obtain ⟨β, hβc, hβ⟩ := loc_vals ET.h0 ET.hol ET.maps him
  -- every boundary value is in an interval of marks
  have hin : ∀ s ∈ Ioo a b, ∃ j : ℤ, β s ∈ Icc (u + j) (v + j) := fun s hs => by
    refine ⟨⌊β s - u⌋, ⟨by linarith [Int.floor_le (β s - u)], ?_⟩⟩
    by_contra hg
    push Not at hg
    have ht : Tendsto η (𝓝[S h] (s : ℂ)) (𝓝[S h'] (β s : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hβ s hs,
        eventually_mem_nhdsWithin.mono fun w hw => ET.maps hw⟩
    have h1 := ht.eventually (bC ⌊β s - u⌋ (β s) ⟨hg, by linarith [Int.lt_floor_add_one (β s - u)]⟩)
    have := neBot_S ET.h0 s
    obtain ⟨w, hw1, hw2, hw3⟩ := (h1.and ((bB s hs).and self_mem_nhdsWithin)).exists
    rw [hPE w hw3] at hw1
    exact disjoint_left.1 (rgn_disj R1 R2 hI1 hI2) hw2 hw1
  -- the values form an interval
  have hs₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨j₀, hj₀⟩ := hin _ hs₀
  have hpre : IsPreconnected (β '' Ioo a b) := isPreconnected_Ioo.image β hβc
  refine ⟨j₀, fun s hs => ⟨β s, ?_, hβ s hs⟩⟩
  obtain ⟨k, hk⟩ := hin s hs
  rcases lt_trichotomy j₀ k with h3 | rfl | h3
  · obtain ⟨g, hg, hgn⟩ := gap huv hvu h3 hj₀ hk
    obtain ⟨s', hs', e⟩ := hpre.Icc_subset (mem_image_of_mem β hs₀) (mem_image_of_mem β hs) hg
    obtain ⟨m, hm⟩ := hin s' hs'
    exact absurd (e ▸ hm) (hgn m)
  · exact hk
  · obtain ⟨g, hg, hgn⟩ := gap huv hvu h3 hk hj₀
    obtain ⟨s', hs', e⟩ := hpre.Icc_subset (mem_image_of_mem β hs) (mem_image_of_mem β hs₀) hg
    obtain ⟨m, hm⟩ := hin s' hs'
    exact absurd (e ▸ hm) (hgn m)

/-- **`Place`** -/
theorem place : Wy.Place :=
  place_of fun _ _ _ _ _ _ hc C _ _ hW _ _ _ _ hz hz' _ _ h1 h2 _ _ Hu Hv h3 h4 =>
    Wr5.between hc C hW hz hz' h1 h2 Hu Hv h3 h4

/-- **`Ord`: the order of three marks** -/
theorem ord : Wy.Ord := fun _ _ _ _ _ _ hc C _ _ _ _ _ _ h1 h2 hu hv huv hvu hx hxu hxv => by
  obtain ⟨L, L1, L2, L3, -⟩ := Wr5.marks hc C
  exact order_of L L1 L2 L3 h1 h2 hu hv huv hvu hx hxu hxv

/-- **C2: the Wave Lemma** -/
theorem waveLem : WaveLem := Wy.waveLem_of Wy.etEx ord place

end MLC.Wv
