/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RectFactB
public import LeanPool.MandelbrotLocalConnectivity.RectFactC
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverCountD
public import LeanPool.MandelbrotLocalConnectivity.SfG

/-!
# Counting disjoint arcs, part A: the interior of a surface over a surface with boundary circles

`Inn Y Yo`: `Yo` is an open set of `Y` with a bounded local homeomorphism to `ℂ` (`Sf.Hyp`), and
every compact subset of `Y` can be moved into `Yo` by a homotopy of `Y` that preserves `Yo` and
ends with an injective map.

* `inn_cover`: a covering `Y` of a path component of a surface `S` with boundary circles, with
  `Yo` the points over the interior of `S`.
* `Inn.bij`: the fundamental groups of `Yo` and `Y` are the same.
-/

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval

noncomputable section
namespace MLC.ArcCnt
open MLC.SCov MLC.RectF

/-! ## 1. The push as an isotopy -/

section iso
variable {X : Type} [TopologicalSpace X] {S : Set X}

/-- the profiles: the identity for `t = 0`, `RectF.prof` for `t = 1` -/
def pf (t r : ℝ) : ℝ := r + t * max 0 (1 / 4 - |r| / 2)

lemma pf_cont : Continuous fun z : ℝ × ℝ => pf z.1 z.2 := by unfold pf; fun_prop

lemma pf_out (t r : ℝ) (h : 1 / 2 ≤ |r|) : pf t r = r := by
  rw [pf, max_eq_left (by linarith), mul_zero, add_zero]

lemma pf_mono {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : StrictMono (pf t) := fun a b h => by
  have h2 := prof_mono h
  have e : ∀ r, pf t r = (1 - t) * r + t * prof r := fun r => by unfold pf prof; ring
  rw [e, e]
  rcases h0.eq_or_lt with rfl | h0
  · simpa using h
  · nlinarith

lemma pf_maps {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : MapsTo (pf t) (Ioo (-1) 1) (Ioo (-1) 1) :=
  fun r hr => by
  have a1 : pf t 1 = 1 := pf_out t 1 (by norm_num)
  have a2 : pf t (-1) = -1 := pf_out t (-1) (by norm_num)
  exact ⟨a2 ▸ pf_mono h0 h1 hr.1, a1 ▸ pf_mono h0 h1 hr.2⟩

lemma le_pf {t : ℝ} (h0 : 0 ≤ t) (r : ℝ) : r ≤ pf t r :=
  le_add_of_nonneg_right (mul_nonneg h0 (le_max_left _ _))

variable {ι : Type} (F : Fam S ι)

lemma push_inj {φ : ℝ → ℝ} (hφ : MapsTo φ (Ioo (-1) 1) (Ioo (-1) 1)) (hi : Injective φ) :
    Injective (push F φ) :=
  by
  have hout :
    ∀ x,
      (¬∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2) → push F φ x = x :=
    fun x hx => by rw [push, dite_eq_right hx]
  intro x y h
  by_cases hx : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2 <;>
    by_cases hy : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ y = (F.R q.1).E q.2
  · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := hx
    obtain ⟨⟨j, s', r'⟩, hr', rfl⟩ := hy
    rw [push_E F hφ i s hr, push_E F hφ j s' hr'] at h
    obtain rfl := F.disj _ _ _ _ _ (hφ hr) _ (hφ hr') h
    obtain ⟨h1, m, rfl⟩ := (F.R i).inj _ _ _ (hφ hr) _ (hφ hr') h
    obtain rfl := hi h1
    exact (per_int _ _ hr m).symm
  · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := hx
    rw [push_E F hφ i s hr, hout y hy] at h
    exact absurd ⟨(i, s, φ r), hφ hr, h.symm⟩ hy
  · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := hy
    rw [push_E F hφ i s hr, hout x hx] at h
    exact absurd ⟨(i, s, φ r), hφ hr, h⟩ hx
  · rwa [hout x hx, hout y hy] at h

lemma pushes_cont [T2Space X] [Finite ι] :
    Continuous fun z : I × X => push F (pf z.1) z.2 :=
  by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  have hm : ∀ t : I, MapsTo (pf t) (Ioo (-1) 1) (Ioo (-1) 1) :=
      fun t => pf_maps t.property.1 t.property.2
  by_cases hx : ∀ i, x ∉ (F.R i).E '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
  · have h2 : IsClosed (⋃ i, (F.R i).E '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) :=
      isClosed_iUnion_of_finite fun i =>
        (E_compact _ (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            isCompact_Icc).isClosed
    have h3 : (fun z : I × X => push F (pf z.1) z.2) =ᶠ[𝓝 (t, x)] Prod.snd :=
      by
      have h4 :
        (t, x) ∈
          (Prod.snd : I × X → X) ⁻¹'
            (⋃ i, (F.R i).E '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)))ᶜ :=
        fun h => by obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact hx i hi
      filter_upwards [(h2.isOpen_compl.preimage continuous_snd).mem_nhds h4] with y hy
      exact push_out F (hm y.1) (pf_out y.1) fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)
    exact continuousAt_snd.congr h3.symm
  · push Not at hx
    obtain ⟨i, ⟨s, r⟩, ⟨-, hr⟩, rfl⟩ := hx
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 : 𝓝 (t, (F.R i).E (s, r)) ≤ map (Prod.map id (F.R i).E) (𝓝 (t, (s, r))) :=
      by
      rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq', map_id]
      exact Filter.prod_mono le_rfl (E_nhds (F.R i) (z := (s, r)) hr')
    refine Tendsto.mono_left ?_ h1
    rw [tendsto_map'_iff]
    change Tendsto _ _ (𝓝 (push F (pf t) ((F.R i).E (s, r))))
    rw [push_E F (hm t) i s hr']
    have h3 :
      Tendsto (fun z : I × ℝ × ℝ => (F.R i).E (z.2.1, pf z.1 z.2.2)) (𝓝 (t, (s, r)))
        (𝓝 ((F.R i).E (s, pf t r))) :=
      by
      have hc : Continuous fun z : I × ℝ × ℝ => (z.2.1, pf z.1 z.2.2) :=
        (continuous_fst.comp continuous_snd).prodMk
          (pf_cont.comp
            ((continuous_subtypeVal.comp continuous_fst).prodMk
              (continuous_snd.comp continuous_snd)))
      exact
        (E_contAt (F.R i) (z := (s, pf t r)) (hm t hr')).tendsto.comp
          hc.continuousAt.tendsto
    refine h3.congr' ?_
    filter_upwards [(Dm_open.preimage continuous_snd).mem_nhds
        (show ((t, (s, r)) : I × ℝ × ℝ).2 ∈ Dm from ⟨trivial, hr'⟩)] with
      z hz using (push_E F (hm z.1) i z.2.1 hz.2).symm

/-- **The isotopy.** -/
theorem exists_iso [T2Space X] (hS : Surf S) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ G : I × X → X,
      Continuous G ∧
        (∀ x, G (0, x) = x) ∧
          (∀ t, ∀ x ∈ S, G (t, x) ∈ S) ∧
            (∀ t, ∀ x ∈ interior S, G (t, x) ∈ interior S) ∧
              (∀ x ∈ K, G (1, x) ∈ interior S) ∧ ∀ t, Injective fun x => G (t, x) :=
  by
  obtain ⟨ι, _, F, hF⟩ := exists_fam hS hK hKS
  have hm : ∀ t : I, MapsTo (pf t) (Ioo (-1) 1) (Ioo (-1) 1) :=
      fun t => pf_maps t.property.1 t.property.2
  have hout :
    ∀ (t : I) x,
      (¬∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2) →
        push F (pf t) x = x :=
    fun t x hx => by rw [push, dite_eq_right hx]
  have hint : ∀ (t : I), ∀ x ∈ interior S, push F (pf t) x ∈ interior S := fun t x hx =>
    by
    by_cases h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
    · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := h
      rw [push_E F (hm t) i s hr]
      have h1 : 0 ≤ r := (F.side i s r hr).1 (interior_subset hx)
      have h2 : r ≠ 0 := by rintro rfl; exact (side_bd (F.side i) s).2 hx
      exact
        side_int (F.side i) s
          ⟨(lt_of_le_of_ne h1 h2.symm).trans_le (le_pf t.property.1 r), (hm t hr).2⟩
    · rw [hout t x h]; exact hx
  refine
    ⟨fun z => push F (pf z.1) z.2, pushes_cont F, fun x => ?_, fun t x hx => ?_, hint,
      fun x hx => ?_, fun t => push_inj F (hm t) (pf_mono t.property.1 t.property.2).injective⟩
  · by_cases h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
    · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := h
      change push F (pf (0 : I)) _ = _
      rw [push_E F (hm 0) i s hr]; simp [pf]
    · exact hout 0 x h
  · by_cases h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
    · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := h
      change push F (pf t) _ ∈ S
      rw [push_E F (hm t) i s hr]
      exact (F.side i s _ (hm t hr)).2 (((F.side i s r hr).1 hx).trans (le_pf t.property.1 r))
    · change push F (pf t) x ∈ S
      rw [hout t x h]; exact hx
  · by_cases h : x ∈ interior S
    · exact hint 1 x h
    · obtain ⟨i, s, rfl⟩ := hF x hx h
      change push F (pf (1 : I)) ((F.R i).E (s, 0)) ∈ _
      rw [push_E F (hm 1) i s (by norm_num)]
      exact side_int (F.side i) s (by norm_num [pf])

end iso

/-! ## 2. The interior -/

/-- `Yo` is an interior of `Y`: see the head of the file -/
structure Inn (Y : Type) [TopologicalSpace Y] (Yo : Set Y) : Prop where
  opn : IsOpen Yo
  hyp : Sf.Hyp Yo
  psh :
    ∀ K : Set Y,
      IsCompact K →
        ∃ G : I × Y → Y,
          Continuous G ∧
            (∀ x, G (0, x) = x) ∧
              (∀ t, ∀ x ∈ Yo, G (t, x) ∈ Yo) ∧
                (∀ x ∈ K, G (1, x) ∈ Yo) ∧ Injective fun x => G (1, x)

/-- **Coverings of surfaces with boundary circles.** -/
theorem inn_cover {X : Type} [TopologicalSpace X] [T2Space X] (hX : Sf.Hyp X) {π : X → ℂ}
    (hπ : IsLocalHomeomorph π) {S : Set X} (hS : Surf S) {x₁ : X} {Z : Type} [TopologicalSpace Z]
    {p : Z → pathComponentIn S x₁} (hp : IsCoveringMap p) : Inn Z {z | (p z : X) ∈ interior S} := by
  have hc : Continuous fun z => (p z : X) := continuous_subtypeVal.comp hp.continuous
  have hO : IsOpen {z | (p z : X) ∈ interior S} := isOpen_interior.preimage hc
  have hPS : pathComponentIn S x₁ ⊆ S := pathComponentIn_subset
  refine ⟨hO, ?_, fun K hK => ?_⟩
  · have lpc : LocallyPathConnectedSpace X := (hsurf_plane.of_loc hπ).lpc
    -- the part of the component in the interior is open in `X`
    have h1 : IsOpen (pathComponentIn S x₁ ∩ interior S) := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hx, hxi⟩
      filter_upwards [(isOpen_interior.pathComponentIn (x := x)).mem_nhds
          (mem_pathComponentIn_self hxi)] with y hy
      refine ⟨?_, pathComponentIn_subset hy⟩
      rw [← pathComponentIn_congr hx]; exact pathComponentIn_mono interior_subset hy
    let U : Set (pathComponentIn S x₁) := {y | (y : X) ∈ interior S}
    have hU : IsOpen U := isOpen_interior.preimage continuous_subtypeVal
    have h2 : IsOpenEmbedding fun y : U => ((y : pathComponentIn S x₁) : X) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      convert h1
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact ⟨y.val.property, y.property⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨⟨x, h⟩, h'⟩, rfl⟩
    exact (hX.emb h2).cover (hp.restrictPreimage U)
  · obtain ⟨G, G1, G2, G3, G4, G5, G6⟩ := exists_iso hS (hK.image hc)
      (by rintro _ ⟨z, -, rfl⟩; exact hPS (p z).property)
    have hG : ∀ t (z : pathComponentIn S x₁), G (t, z) ∈ pathComponentIn S x₁ := fun t z =>
      stay (a := fun t => G (t, z)) (by fun_prop) (fun t => G3 t _ (hPS z.property)) (y₀ := 0)
          (by rw [G2]; exact z.property) t
    let H : C(I × Z, pathComponentIn S x₁) := ⟨fun w => ⟨G (w.1, p w.2), hG _ _⟩,
        (G1.comp (continuous_fst.prodMk (hc.comp continuous_snd))).subtype_mk _⟩
    have H0 : ∀ z, H (0, z) = p (ContinuousMap.id Z z) := fun z => Subtype.ext (G2 _)
    let L := hp.liftHomotopy H (ContinuousMap.id Z) H0
    have L1 : ∀ w, p (L w) = H w := fun w => congrFun (hp.liftHomotopy_lifts H (ContinuousMap.id
        Z) H0) w
    have L0 : ∀ z, L (0, z) = z := fun z => hp.liftHomotopy_zero H (ContinuousMap.id Z) H0 z
    have L2 : ∀ w, (p (L w) : X) = G (w.1, p w.2) := fun w => congrArg Subtype.val (L1 w)
    refine ⟨L, L.continuous, L0, fun t z hz => ?_, fun z hz => ?_, fun z w h => ?_⟩
    · change (p (L (t, z)) : X) ∈ interior S; rw [L2]; exact G4 t _ hz
    · change (p (L (1, z)) : X) ∈ interior S; rw [L2]; exact G5 _ (mem_image_of_mem _ hz)
    · have h1 : (p z : X) = p w := G6 1 (by
        change G (1, _) = G (1, _)
        rw [← L2 (1, z), ← L2 (1, w)]
        exact congrArg (fun z => (p z : X)) h)
      have h2 : (fun t : I => L (t, z)) = fun t => L (t, w) := hp.eq_of_comp_eq (by fun_prop)
          (by fun_prop)
        (funext fun t => Subtype.ext (by simp only [comp_apply]; rw [L2, L2, h1])) 1 h
      have h3 := congrFun h2 0
      simpa only [L0] using h3

/-! ## 3. The fundamental group -/

/-- **A square**: base, then right side, is homotopic to left side, then roof. -/
lemma square {T : Type} [TopologicalSpace T] {x y z w : T} {F : I × I → T}
    (hF : Continuous F) {b : Path x y} {r : Path y w} {l : Path x z} {t : Path z w}
    (hb : ∀ s, F (s, 0) = b s) (hr : ∀ s, F (1, s) = r s) (hl : ∀ s, F (0, s) = l s)
    (ht : ∀ s, F (s, 1) = t s) : (b.trans r).Homotopic (l.trans t) :=
  by
  have e1 : F (0, 0) = x := (hb 0).trans b.source
  have e2 : F (1, 0) = y := (hb 1).trans b.target
  have e3 : F (0, 1) = z := (ht 0).trans t.source
  have e4 : F (1, 1) = w := (ht 1).trans t.target
  subst e1 e2 e3 e4
  let b' : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let r' : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s => (1, s), by fun_prop⟩, rfl, rfl⟩
  let l' : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s => (0, s), by fun_prop⟩, rfl, rfl⟩
  let t' : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have h := (SimplyConnectedSpace.paths_homotopic (b'.trans r') (l'.trans t')).map ⟨F, hF⟩
  have h1 : (b'.trans r').map hF = b.trans r :=
    by rw [Path.map_trans]; congr 1 <;> ext s; exacts [hb s, hr s]
  have h2 : (l'.trans t').map hF = l.trans t := by
    rw [Path.map_trans]
    congr 1 <;> ext s
    exacts [hl s, ht s]
  rw [← h1, ← h2]; exact h

section pi
variable {Y : Type} [TopologicalSpace Y] {Yo : Set Y} (h : Inn Y Yo)
include h

/-- the interior is path connected -/
lemma Inn.pc [PathConnectedSpace Y] : PathConnectedSpace Yo :=
  by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  refine ⟨?_, fun x x' => ?_⟩
  · obtain ⟨G, -, -, -, h4, -⟩ := h.psh { y } isCompact_singleton
    exact ⟨⟨_, h4 y rfl⟩⟩
  · let γ := PathConnectedSpace.somePath (x : Y) x'
    obtain ⟨G, h1, h2, h3, h4, -⟩ := h.psh (range γ) (isCompact_range γ.continuous)
    have j : ∀ x : Yo, Joined x ⟨G (1, x), h3 1 _ x.property⟩ := fun x =>
      ⟨⟨⟨fun t => ⟨G (t, x), h3 t _ x.property⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
          Subtype.ext (h2 _), rfl⟩⟩
    have k : Joined (⟨G (1, x), h3 1 _ x.property⟩ : Yo) ⟨G (1, x'), h3 1 _ x'.property⟩ :=
      ⟨⟨⟨fun t => ⟨G (1, γ t), h4 _ ⟨t, rfl⟩⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
          Subtype.ext (by simp), Subtype.ext (by simp)⟩⟩
    exact ((j x).trans k).trans (j x').symm

/-- the inclusion -/
def inc (Yo : Set Y) : C(Yo, Y) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- **The interior has the same fundamental group.** -/
theorem Inn.bij (x : Yo) : Bijective (FundamentalGroup.map (inc Yo) x) :=
  by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have h0 : (γ.map (inc Yo).continuous).Homotopic (Path.refl (inc Yo x)) :=
      by
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [Path.Homotopic.Quotient.mk_map, hγ]; exact congrArg FundamentalGroup.toPath hg
    obtain ⟨H⟩ := h0
    obtain ⟨G, h1, h2, h3, h4, -⟩ := h.psh (range H) (isCompact_range H.continuous)
    let τ : Path x ⟨G (1, x), h3 1 _ x.property⟩ :=
      ⟨⟨fun t => ⟨G (t, x), h3 t _ x.property⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
        Subtype.ext (h2 _), rfl⟩
    let γ₁ : Path (⟨G (1, x), h3 1 _ x.property⟩ : Yo) ⟨G (1, x), h3 1 _ x.property⟩ :=
      ⟨⟨fun t => ⟨G (1, γ t), h3 1 _ (γ t).property⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
        Subtype.ext (by change G (1, γ 0) = _; rw [γ.source]),
        Subtype.ext (by change G (1, γ 1) = _; rw [γ.target])⟩
    have k1 : (γ.trans τ).Homotopic (τ.trans γ₁) :=
      square (F := fun z => ⟨G (z.2, γ z.1), h3 _ _ (γ z.1).property⟩)
        ((h1.comp (by fun_prop)).subtype_mk _) (fun s => Subtype.ext (h2 _))
        (fun s => Subtype.ext (by simp [τ])) (fun s => Subtype.ext (by simp [τ])) fun s =>
        rfl
    have k2 : γ₁.Homotopic (Path.refl _) :=
      by
      refine
        ⟨⟨⟨⟨fun z => ⟨G (1, H z), h4 _ ⟨z, rfl⟩⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
              fun s => Subtype.ext (congrArg (fun y => G (1, y)) (H.apply_zero s)), fun s =>
              Subtype.ext (congrArg (fun y => G (1, y)) (H.apply_one s))⟩,
            ?_⟩⟩
      · rintro t s (rfl | rfl)
        · exact
            Subtype.ext
              (congrArg (fun y => G (1, y))
                ((H.source t).trans (congrArg Subtype.val γ.source).symm))
        · exact
            Subtype.ext
              (congrArg (fun y => G (1, y))
                ((H.target t).trans (congrArg Subtype.val γ.target).symm))
    have k3 : g.toPath = Path.Homotopic.Quotient.refl x :=
      by
      rw [← Path.Homotopic.Quotient.eq] at k1 k2
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, k2,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at k1
      rw [← hγ]
      calc
        Path.Homotopic.Quotient.mk γ =
            ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk τ)).trans
              (Path.Homotopic.Quotient.mk τ).symm :=
          by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.trans_refl]
        _ = _ := by rw [k1, Path.Homotopic.Quotient.trans_symm]
    exact congrArg FundamentalGroup.fromPath k3
  · intro g
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    obtain ⟨G, h1, h2, h3, h4, -⟩ := h.psh (range γ) (isCompact_range γ.continuous)
    let τ : Path x ⟨G (1, x), h3 1 _ x.property⟩ :=
      ⟨⟨fun t => ⟨G (t, x), h3 t _ x.property⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
        Subtype.ext (h2 _), rfl⟩
    let γ₁ : Path (⟨G (1, x), h3 1 _ x.property⟩ : Yo) ⟨G (1, x), h3 1 _ x.property⟩ :=
      ⟨⟨fun t => ⟨G (1, γ t), h4 _ ⟨t, rfl⟩⟩, (h1.comp (by fun_prop)).subtype_mk _⟩,
        Subtype.ext (by change G (1, γ 0) = _; rw [γ.source]; rfl),
        Subtype.ext (by change G (1, γ 1) = _; rw [γ.target]; rfl)⟩
    have k1 :
      (γ.trans (τ.map (inc Yo).continuous)).Homotopic
        ((τ.map (inc Yo).continuous).trans (γ₁.map (inc Yo).continuous)) :=
      square (F := fun z => G (z.2, γ z.1)) (h1.comp (by fun_prop)) (fun s => h2 _)
        (fun s => by change G (s, γ 1) = _; rw [γ.target]; rfl)
        (fun s => by change G (s, γ 0) = _; rw [γ.source]; rfl) fun s => rfl
    refine
      ⟨.fromPath (Path.Homotopic.Quotient.mk ((τ.trans γ₁).trans τ.symm)),
        congrArg FundamentalGroup.fromPath (a₂ := g.toPath) ?_⟩
    change
      Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk ((τ.trans γ₁).trans τ.symm))
          (inc Yo) =
        _
    rw [← hγ, ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq]
    rw [← Path.Homotopic.Quotient.eq] at k1 ⊢
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← k1,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc, ←
      Path.map_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]

end pi

end MLC.ArcCnt
