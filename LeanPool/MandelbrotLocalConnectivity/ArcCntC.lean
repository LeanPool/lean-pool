/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcCntA

/-!
# Counting disjoint arcs, part C: collars and three-piece paths

* `Col.exists_disj`: two disjoint boundary circles have disjoint collars. `Col.exists_push`: the
  push into the collar.
* `Hom.of_htp`, `Hom.sand`, `Hom.slide`: homotopies with fixed ends, with ends in the collars, and
  with ends on the circles.
* `iso_cancel`: an isotopy does not change homotopy classes.
-/

@[expose] public section

open Set Filter Topology Function
open scoped unitInterval

noncomputable section
namespace MLC.ArcCnt
open MLC.SCov MLC.RectF

/-! ## 1. Collars -/

section
variable {Y : Type} [TopologicalSpace Y]

/-- the collar without the radius of the forbidden point -/
def strip (C : Col Y) : Set Y := C.E '' (Ioo 0 1 ×ˢ univ)

lemma strip_inj (C : Col Y) {s s' : ℝ} {r r' : Ico (0 : ℝ) 1} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : C.E (s, r) = C.E (s', r')) : s = s' ∧ r = r' :=
  by
  obtain ⟨h1, m, h2⟩ := C.inj _ _ _ _ h
  have h3 : (m : ℝ) < 1 := by linarith [hs.1, hs'.2]
  have h4 : (-1 : ℝ) < m := by linarith [hs.2, hs'.1]
  have h5 : m = 0 := by
    have : m < 1 := by exact_mod_cast h3
    have : -1 < m := by exact_mod_cast h4
    omega
  exact ⟨by rw [h2, h5]; simp, h1⟩

lemma per_z (C : Col Y) (s : ℝ) (r : Ico (0 : ℝ) 1) (m : ℤ) : C.E (s + m, r) = C.E (s, r) := by
  have h : Periodic (fun s => C.E (s, r)) 1 := fun s => C.per s r
  simpa using h.int_mul m s

/-- multiplication in `[0, 1)` -/
def sml (d : I) (r : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨d * r, mul_nonneg d.property.1 r.property.1,
      (mul_le_of_le_one_left r.property.1 d.property.2).trans_lt r.property.2⟩

/-- a thinner collar -/
def shrink (C : Col Y) (d : I) (hd : 0 < (d : ℝ)) : Col Y
    where
  E z := C.E (z.1, sml d z.2)
  cont := C.cont.comp (by unfold sml; fun_prop)
  opn := by
    refine C.opn.comp (IsOpenMap.prodMap IsOpenMap.id ?_)
    intro V hV
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
    have h :
      sml d '' (Subtype.val ⁻¹' U) =
        Subtype.val ⁻¹' ((fun x : ℝ => x / d) ⁻¹' (U ∩ Iio 1)) :=
      by
      ext x; constructor
      · rintro ⟨r, hr, rfl⟩
        have e : (d * r : ℝ) / d = r := by field_simp
        exact ⟨by change (d * r : ℝ) / d ∈ U; rw [e]; exact hr, by
          change (d * r : ℝ) / d < 1
          rw [e]
          exact r.property.2⟩
      · exact fun hx =>
          ⟨⟨x / d, div_nonneg x.property.1 hd.le, hx.2⟩, hx.1,
            Subtype.ext (by change (d : ℝ) * (x / d) = x; field_simp)⟩
    rw [h]
    exact ((hU.inter isOpen_Iio).preimage (by fun_prop)).preimage continuous_subtypeVal
  per s r := C.per s _
  inj s s' r r'
    h := by
    obtain ⟨h1, h2⟩ := C.inj _ _ _ _ h
    exact ⟨Subtype.ext (mul_left_cancel₀ hd.ne' (congrArg Subtype.val h1)), h2⟩

lemma shrink_c (C : Col Y) (d : I) (hd : 0 < (d : ℝ)) : (shrink C d hd).c = C.c :=
  funext fun s => congrArg (fun r => C.E (s, r)) (Subtype.ext (by simp [sml, z0]))

/-- a collar in a neighborhood of the circle -/
lemma exists_thin (C : Col Y) {U : Set Y} (hU : IsOpen U) (h : range C.c ⊆ U) :
    ∃ D : Col Y, D.c = C.c ∧ range D.E ⊆ U :=
  by
  obtain ⟨u, v, -, hv, hu, hzv, huv⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (isCompact_singleton (x := z0)) (hU.preimage C.cont)
      (by rintro ⟨s, r⟩ ⟨-, rfl⟩; exact h ⟨s, rfl⟩)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hv z0 (hzv rfl)
  have hd : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨shrink C ⟨min ε 1, hd.le, min_le_right _ _⟩ hd, shrink_c _ _ _, ?_⟩
  rintro _ ⟨⟨s, r⟩, rfl⟩
  change C.E (s, _) ∈ U
  rw [← Int.fract_add_floor s, per_z]
  refine huv ⟨hu ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hb ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |min ε 1 * (r : ℝ) - 0| < ε
  rw [sub_zero, abs_of_nonneg (mul_nonneg hd.le r.property.1)]
  exact (mul_lt_of_lt_one_right hd r.property.2).trans_le (min_le_left _ _)

lemma c_range_compact (C : Col Y) : IsCompact (range C.c) := by
  have : range C.c = C.c '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have := per_z C (Int.fract s) z0 ⌊s⌋
    rw [Int.fract_add_floor] at this; exact this.symm
  rw [this]; exact isCompact_Icc.image (C.cont.comp (by fun_prop))

lemma exists_disj [T2Space Y] (C C' : Col Y) (h : Disjoint (range C.c) (range C'.c)) :
    ∃ D D' : Col Y, D.c = C.c ∧ D'.c = C'.c ∧ Disjoint (range D.E) (range D'.E) :=
  by
  obtain ⟨U, V, hU, hV, h1, h2, h3⟩ :=
    SeparatedNhds.of_isCompact_isCompact (c_range_compact C) (c_range_compact C') h
  obtain ⟨D, h4, h5⟩ := exists_thin C hU h1
  obtain ⟨D', h6, h7⟩ := exists_thin C' hV h2
  exact ⟨D, D', h4, h6, h3.mono h5 h7⟩

/-! ## 2. The push -/

/-- the profiles on `[0, 1)` -/
def pI (t : I) (r : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨pf t r, r.property.1.trans (le_pf t.property.1 r),
    (pf_maps t.property.1 t.property.2 ⟨by linarith [r.property.1], r.property.2⟩).2⟩

lemma pI_cont : Continuous fun z : I × Ico (0 : ℝ) 1 => pI z.1 z.2 :=
  (pf_cont.comp
        (by fun_prop :
          Continuous fun z : I × Ico (0 : ℝ) 1 => ((z.1 : ℝ), (z.2 : ℝ)))).subtype_mk
    _

/-- **The push into a collar**, by at least a quarter. -/
lemma exists_push1 [T2Space Y] (C : Col Y) :
    ∃ Φ : I × Y → Y,
      Continuous Φ ∧
        (∀ y, Φ (0, y) = y) ∧
          (∀ t s r, Φ (t, C.E (s, r)) = C.E (s, pI t r)) ∧
            (∀ t, ∀ y ∉ range C.E, Φ (t, y) = y) ∧ ∀ t, Injective fun y => Φ (t, y) :=
  by
  classical
  let Φ : I × Y → Y := fun z =>
    if h : ∃ x, C.E x = z.2 then C.E (h.choose.1, pI z.1 h.choose.2) else z.2
  have h1 : ∀ t s r, Φ (t, C.E (s, r)) = C.E (s, pI t r) := fun t s r =>
    by
    have h : ∃ x, C.E x = C.E (s, r) := ⟨_, rfl⟩
    obtain ⟨q, hq, e⟩ : ∃ q, C.E q = C.E (s, r) ∧ Φ (t, C.E (s, r)) = C.E (q.1, pI t q.2) :=
      ⟨h.choose, h.choose_spec, dite_eq_left h⟩
    obtain ⟨h2, m, h3⟩ := C.inj q.1 s q.2 r hq
    rw [e, h3, per_z, h2]
  have h2 : ∀ t, ∀ y ∉ range C.E, Φ (t, y) = y := fun t y hy => dite_eq_right hy
  have h3 : ∀ y, Φ (0, y) = y := fun y =>
    by
    by_cases h : y ∈ range C.E
    · obtain ⟨⟨s, r⟩, rfl⟩ := h
      rw [h1]; exact congrArg (fun r => C.E (s, r)) (Subtype.ext (by simp [pI, pf]))
    · exact h2 _ _ h
  refine ⟨Φ, ?_, h3, h1, h2, fun t y y' h => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ range C.E
    · obtain ⟨x, rfl⟩ := hy
      have k1 : 𝓝 (t, C.E x) ≤ map (Prod.map id C.E) (𝓝 (t, x)) := by
        rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq', map_id];
        exact Filter.prod_mono le_rfl (C.opn.nhds_le x)
      refine Tendsto.mono_left ?_ k1
      rw [tendsto_map'_iff]
      have k2 :
        Φ ∘ Prod.map id C.E = fun z : I × ℝ × Ico (0 : ℝ) 1 => C.E (z.2.1, pI z.1 z.2.2) :=
        funext fun z => h1 _ _ _
      change Tendsto (Φ ∘ Prod.map id C.E) _ (𝓝 ((Φ ∘ Prod.map id C.E) (t, x)))
      rw [k2]
      exact
        (C.cont.comp
            ((continuous_fst.comp continuous_snd).prodMk
              (pI_cont.comp
                (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).continuousAt
    · let K : Set Y := C.E '' (Icc (0 : ℝ) 1 ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ 1 / 2})
      have k1 : IsCompact {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ 1 / 2} :=
        by
        rw [Subtype.isCompact_iff]
        convert isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)
        ext x; constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨r.property.1, hr⟩
        · exact fun hx => ⟨⟨x, hx.1, by linarith [hx.2]⟩, hx.2, rfl⟩
      have k2 : IsClosed K := ((isCompact_Icc.prod k1).image C.cont).isClosed
      have k3 : ∀ z : I × Y, z.2 ∉ K → Φ z = z.2 := fun ⟨t, y⟩ hz =>
        by
        by_cases h : y ∈ range C.E
        · obtain ⟨⟨s, r⟩, rfl⟩ := h
          have k4 : 1 / 2 < (r : ℝ) := by
            by_contra h;
            refine
              hz
                ⟨(Int.fract s, r),
                  ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, not_lt.1 h⟩, ?_⟩
            have := per_z C (Int.fract s) r ⌊s⌋
            rw [Int.fract_add_floor] at this; exact this.symm
          rw [h1];
          exact
            congrArg (fun r => C.E (s, r))
              (Subtype.ext (pf_out t r (by rw [abs_of_nonneg r.property.1]; exact k4.le)))
        · exact h2 _ _ h
      refine continuousAt_snd.congr ?_
      have k5 : (t, y) ∈ (Prod.snd : I × Y → Y) ⁻¹' Kᶜ := fun h =>
        hy (image_subset_range _ _ h)
      filter_upwards [(k2.isOpen_compl.preimage continuous_snd).mem_nhds k5] with z hz using
        (k3 z hz).symm
  · dsimp only at h
    by_cases hy : y ∈ range C.E <;> by_cases hy' : y' ∈ range C.E
    · obtain ⟨⟨s, r⟩, rfl⟩ := hy
      obtain ⟨⟨s', r'⟩, rfl⟩ := hy'
      rw [h1, h1] at h
      obtain ⟨k1, m, rfl⟩ := C.inj _ _ _ _ h
      rw [per_z, Subtype.ext ((pf_mono t.property.1 t.property.2).injective
          (congrArg Subtype.val k1))]
    · obtain ⟨⟨s, r⟩, rfl⟩ := hy
      rw [h1, h2 _ _ hy'] at h; exact absurd ⟨_, h⟩ hy'
    · obtain ⟨⟨s, r⟩, rfl⟩ := hy'
      rw [h1, h2 _ _ hy] at h; exact absurd ⟨_, h.symm⟩ hy
    · rwa [h2 _ _ hy, h2 _ _ hy'] at h

/-- the push into two disjoint collars -/
lemma exists_push2 [T2Space Y] (C C' : Col Y) (hd : Disjoint (range C.E) (range C'.E)) :
    ∃ Ψ : I × Y → Y,
      Continuous Ψ ∧
        (∀ y, Ψ (0, y) = y) ∧
          (∀ t s r, Ψ (t, C.E (s, r)) = C.E (s, pI t r)) ∧
            (∀ t s r, Ψ (t, C'.E (s, r)) = C'.E (s, pI t r)) ∧
              (∀ t, Injective fun y => Ψ (t, y)) ∧
                (∀ y s r,
                    Ψ (1, y) = C.E (s, r) →
                      1 / 4 ≤ (r : ℝ) ∧ ((r : ℝ) = 1 / 4 → y ∈ range C.c)) ∧
                  ∀ y s r,
                    Ψ (1, y) = C'.E (s, r) →
                      1 / 4 ≤ (r : ℝ) ∧ ((r : ℝ) = 1 / 4 → y ∈ range C'.c) :=
  by
  obtain ⟨Φ, a1, a2, a3, a4, a5⟩ := exists_push1 C
  obtain ⟨Φ', b1, b2, b3, b4, b5⟩ := exists_push1 C'
  have hn : ∀ x, C.E x ∉ range C'.E := fun x h => disjoint_left.1 hd ⟨x, rfl⟩ h
  have hn' : ∀ x, C'.E x ∉ range C.E := fun x h => disjoint_left.1 hd h ⟨x, rfl⟩
  have e1 : ∀ t s r, Φ (t, Φ' (t, C.E (s, r))) = C.E (s, pI t r) := fun t s r => by
    rw [b4 _ _ (hn _), a3]
  have e2 : ∀ t s r, Φ (t, Φ' (t, C'.E (s, r))) = C'.E (s, pI t r) := fun t s r => by
    rw [b3, a4 _ _ (hn' _)]
  have e3 : ∀ t y, y ∉ range C.E → y ∉ range C'.E → Φ (t, Φ' (t, y)) = y := fun t y h h' =>
    by rw [b4 _ _ h', a4 _ _ h]
  have q : ∀ r : Ico (0 : ℝ) 1, 1 / 4 ≤ (pI 1 r : ℝ) ∧ ((pI 1 r : ℝ) = 1 / 4 → r = z0) :=
    fun r =>
    by
    have h : (pI 1 r : ℝ) = r + 1 * max 0 (1 / 4 - |(r : ℝ)| / 2) := rfl
    have h1 := le_max_right 0 (1 / 4 - |(r : ℝ)| / 2)
    have h2 := r.property.1
    rw [abs_of_nonneg h2] at h h1
    refine ⟨by linarith, fun h3 => Subtype.ext (show (r : ℝ) = 0 by linarith)⟩
  refine
    ⟨fun z => Φ (z.1, Φ' z), a1.comp (continuous_fst.prodMk b1), fun y => by
      dsimp only
      rw [b2, a2], e1, e2, fun t y y' h => b5 t (a5 t h), fun y s r h => ?_, fun y s r h =>
      ?_⟩
  · dsimp only at h
    by_cases hy : y ∈ range C.E
    · obtain ⟨⟨s', r'⟩, rfl⟩ := hy
      rw [e1] at h
      obtain ⟨rfl, -⟩ := C.inj _ _ _ _ h
      exact ⟨(q r').1, fun h => ⟨s', by rw [(q r').2 h]; rfl⟩⟩
    · by_cases hy' : y ∈ range C'.E
      · obtain ⟨⟨s', r'⟩, rfl⟩ := hy'
        rw [e2] at h; exact absurd ⟨_, h.symm⟩ (hn' _)
      · rw [e3 _ _ hy hy'] at h; exact absurd ⟨_, h.symm⟩ hy
  · dsimp only at h
    by_cases hy : y ∈ range C'.E
    · obtain ⟨⟨s', r'⟩, rfl⟩ := hy
      rw [e2] at h
      obtain ⟨rfl, -⟩ := C'.inj _ _ _ _ h
      exact ⟨(q r').1, fun h => ⟨s', by rw [(q r').2 h]; rfl⟩⟩
    · by_cases hy' : y ∈ range C.E
      · obtain ⟨⟨s', r'⟩, rfl⟩ := hy'
        rw [e1] at h; exact absurd ⟨_, h.symm⟩ (hn _)
      · rw [e3 _ _ hy' hy] at h; exact absurd ⟨_, h.symm⟩ hy

end

/-! ## 3. Three-piece paths -/

section
variable {Y : Type} [TopologicalSpace Y] {x y z w : Y}

lemma pieces (l : Path x y) (m : Path y z) (d : Path z w) (t : I) :
    (∃ u : I, ((l.trans m).trans d) t = l u ∧ (t : ℝ) = u / 4) ∨
      (∃ u : I, ((l.trans m).trans d) t = m u ∧ (t : ℝ) = 1 / 4 + u / 4) ∨
        ∃ u : I, ((l.trans m).trans d) t = d u ∧ (t : ℝ) = 1 / 2 + u / 2 :=
  by
  rw [Path.trans_apply]
  split_ifs with h
  · rw [Path.trans_apply]
    split_ifs with h'
    · exact .inl ⟨_, rfl, by change (t : ℝ) = 2 * (2 * t) / 4; ring⟩
    · exact .inr (.inl ⟨_, rfl, by change (t : ℝ) = 1 / 4 + (2 * (2 * t) - 1) / 4; ring⟩)
  · exact .inr (.inr ⟨_, rfl, by change (t : ℝ) = 1 / 2 + (2 * t - 1) / 2; ring⟩)

lemma of_htp {a b : Path x y} (h : a.Homotopic b) {B B' : Set Y} (hx : x ∈ B)
    (hy : y ∈ B') : Hom univ B B' a b :=
  by
  obtain ⟨H⟩ := h
  have :=
    Hom.of_map (S := univ) (B := B) (B' := B') (H := H) H.continuous (fun _ => trivial)
      (fun s => by rw [H.source]; exact hx) fun s => by rw [H.target]; exact hy
  rwa [show (fun y => H (0, y)) = a from funext H.apply_zero,
    show (fun y => H (1, y)) = b from funext H.apply_one] at this

/-- the ends of a path can be pulled off -/
lemma sand (l : Path x y) (m : Path y z) (d : Path z w) {B B' : Set Y} (hl : ∀ u, l u ∈ B)
    (hd : ∀ u, d u ∈ B') : Hom univ B B' ((l.trans m).trans d) m :=
  by
  let f : I × I → I := fun q =>
    ⟨(1 - (q.1 : ℝ)) * q.2 + q.1 * (1 / 4 + q.2 / 4),
      by
      have := q.1.property.1; have := q.1.property.2; have := q.2.property.1; have := q.2.property.2
      exact
        ⟨by nlinarith [mul_nonneg (sub_nonneg.2 q.1.property.2) q.2.property.1], by
          nlinarith [mul_nonneg (sub_nonneg.2 q.1.property.2) (sub_nonneg.2 q.2.property.2),
            mul_nonneg q.1.property.1 (sub_nonneg.2 q.2.property.2)]⟩⟩
  have hf : Continuous f := by unfold f; fun_prop
  have :=
    Hom.of_map (S := univ) (B := B) (B' := B') (H := fun q => ((l.trans m).trans d) (f q))
      (((l.trans m).trans d).continuous.comp hf) (fun _ => trivial) (fun s => ?_)
      (fun s => ?_)
  · have e0 : ∀ t, f (0, t) = t := fun t => Subtype.ext (by simp [f])
    have e1 : ∀ t, ((l.trans m).trans d) (f (1, t)) = m t := fun t =>
      by
      have h : (f (1, t) : ℝ) = 1 / 4 + t / 4 := by simp [f]
      rcases pieces l m d (f (1, t)) with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
      · obtain rfl : u = 1 := Subtype.ext (by change (u : ℝ) = 1; linarith [u.property.2,
                                                t.property.1])
        obtain rfl : t = 0 :=
          Subtype.ext (by change (t : ℝ) = 0; have : ((1 : I) : ℝ) = 1 := rfl; linarith)
        rw [h1, l.target, m.source]
      · rw [h1]; exact congrArg m (Subtype.ext (by linarith))
      · obtain rfl : u = 0 := Subtype.ext (by change (u : ℝ) = 0; linarith [u.property.1,
                                                t.property.2])
        obtain rfl : t = 1 :=
          Subtype.ext (by change (t : ℝ) = 1; have : ((0 : I) : ℝ) = 0 := rfl; linarith)
        rw [h1, d.source, m.target]
    simpa only [e0, e1] using this
  · have h : (f (s, 0) : ℝ) = s / 4 := by simp [f]; ring
    rcases pieces l m d (f (s, 0)) with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
    · change _ ∈ B; rw [h1]; exact hl u
    · obtain rfl : u = 0 := Subtype.ext (by change (u : ℝ) = 0; linarith [u.property.1,
                                              s.property.2])
      change _ ∈ B; rw [h1, m.source, ← l.target]; exact hl 1
    · linarith [u.property.1, s.property.2]
  · have h : (f (s, 1) : ℝ) = 1 - s / 2 := by simp [f]; ring
    rcases pieces l m d (f (s, 1)) with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
    · linarith [u.property.2, s.property.2]
    · obtain rfl : u = 1 := Subtype.ext (by change (u : ℝ) = 1; linarith [u.property.2,
                                              s.property.2])
      change _ ∈ B'; rw [h1, m.target, ← d.source]; exact hd 0
    · change _ ∈ B'; rw [h1]; exact hd u

/-- **A path in the strip with ends on the circle** can be moved to the circle. -/
lemma strip_path (C : Col Y) (α : Path x y) (hα : ∀ s, α s ∈ strip C) (hx : x ∈ C.o)
    (hy : y ∈ C.o) : ∃ β : Path x y, α.Homotopic β ∧ ∀ s, β s ∈ C.o :=
  by
  let e : Ioo (0 : ℝ) 1 × Ico (0 : ℝ) 1 → Y := fun z => C.E (z.1, z.2)
  have he : IsOpenEmbedding e :=
    by
    refine
      .of_continuous_injective_isOpenMap (C.cont.comp (by fun_prop)) (fun z z' h => ?_)
        (C.opn.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap.prodMap IsOpenMap.id))
    obtain ⟨h1, h2⟩ := strip_inj C z.1.property z'.1.property h
    exact Prod.ext (Subtype.ext h1) h2
  have h : ∀ s, ∃ q, e q = α s := fun s => by
    obtain ⟨⟨u, r⟩, ⟨hu, -⟩, h⟩ := hα s
    exact ⟨(⟨u, hu⟩, r), h⟩
  choose q hq using h
  have hqc : Continuous q :=
    he.isEmbedding.continuous_iff.2
      (by rw [show e ∘ q = α from funext hq]; exact α.continuous)
  have hz : ∀ s, α s ∈ C.o → (q s).2 = z0 := fun s hs =>
    by
    obtain ⟨u, hu, h⟩ := hs
    rw [← hq] at h; exact (strip_inj C hu (q s).1.property h).2.symm
  have h0 : (q 0).2 = z0 := hz 0 (by rw [α.source]; exact hx)
  have h1 : (q 1).2 = z0 := hz 1 (by rw [α.target]; exact hy)
  have hs0 : ∀ d, sml d z0 = z0 := fun d => Subtype.ext (by simp [sml, z0])
  let F : I × I → Y := fun z => e ((q z.2).1, sml (unitInterval.symm z.1) (q z.2).2)
  have hF : Continuous F :=
    he.continuous.comp
      ((continuous_fst.comp (hqc.comp continuous_snd)).prodMk
        (Continuous.subtype_mk (by fun_prop) _))
  have f0 : ∀ s, F (0, s) = α s := fun s => by
    rw [← hq]
    exact congrArg e (Prod.ext rfl (Subtype.ext (by simp [sml])))
  have f1 : ∀ s, F (1, s) = C.c (q s).1 := fun s =>
    congrArg (fun r => C.E ((q s).1, r)) (Subtype.ext (by simp [sml, z0]))
  have f2 : ∀ t, F (t, 0) = x := fun t => by
    rw [← α.source, ← hq]
    exact congrArg e (Prod.ext rfl (by change sml _ (q 0).2 = _; rw [h0, hs0]))
  have f3 : ∀ t, F (t, 1) = y := fun t => by
    rw [← α.target, ← hq]
    exact congrArg e (Prod.ext rfl (by change sml _ (q 1).2 = _; rw [h1, hs0]))
  refine
    ⟨⟨⟨fun s => F (1, s), hF.comp (by fun_prop)⟩, f2 1, f3 1⟩,
      ⟨⟨⟨⟨F, hF⟩, f0, fun s => rfl⟩, ?_⟩⟩, fun s => ?_⟩
  · rintro t s (rfl | rfl)
    · exact (f2 t).trans α.source.symm
    · exact (f3 t).trans α.target.symm
  · change F (1, s) ∈ _; rw [f1]; exact ⟨_, (q s).1.property, rfl⟩

/-- **Ends in the strips can be moved to the circles.** -/
theorem slide {C C' : Col Y} {a b : I → Y} (h : Hom univ (strip C) (strip C') a b)
    (a0 : a 0 ∈ C.o) (a1 : a 1 ∈ C'.o) (b0 : b 0 ∈ C.o) (b1 : b 1 ∈ C'.o) :
    Hom univ C.o C'.o a b :=
  by
  obtain ⟨H, h1, -, h3, h4, h5, h6⟩ := h.exists_map
  let α : Path (a 0) (b 0) := ⟨⟨fun s => H (s, 0), h1.comp (by fun_prop)⟩, h5 0, h6 0⟩
  let β : Path (a 1) (b 1) := ⟨⟨fun s => H (s, 1), h1.comp (by fun_prop)⟩, h5 1, h6 1⟩
  let A : Path (a 0) (a 1) := ⟨⟨a, by
        rw [← show (fun y => H (0, y)) = a from funext h5]
        exact h1.comp (by fun_prop)⟩,
      rfl, rfl⟩
  let B : Path (b 0) (b 1) :=
    ⟨⟨b, by
        rw [← show (fun y => H (1, y)) = b from funext h6]
        exact h1.comp (by fun_prop)⟩,
      rfl, rfl⟩
  obtain ⟨α', k1, k2⟩ := strip_path C α h3 a0 b0
  obtain ⟨β', k3, k4⟩ := strip_path C' β h4 a1 b1
  have k5 : (A.trans β).Homotopic (α.trans B) :=
    square (F := fun z => H (z.2, z.1)) (h1.comp (by fun_prop)) h5 (fun _ => rfl)
      (fun _ => rfl) h6
  have k6 : A.Homotopic ((α'.trans B).trans β'.symm) :=
    by
    rw [← Path.Homotopic.Quotient.eq] at k1 k3 k5 ⊢
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, k1, k3] at k5
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← k5,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  exact (of_htp k6 a0 a1).trans (sand α' B β'.symm k2 fun u => k4 _)

/-- **An isotopy does not change homotopy classes.** -/
lemma iso_cancel {G : I × Y → Y} (hG : Continuous G) (h0 : ∀ x, G (0, x) = x)
    {c c' : Path x y} {d d' : Path (G (1, x)) (G (1, y))} (hd : ∀ t, d t = G (1, c t))
    (hd' : ∀ t, d' t = G (1, c' t)) (h : d.Homotopic d') : c.Homotopic c' :=
  by
  let τ : ∀ x, Path x (G (1, x)) := fun x =>
    ⟨⟨fun t => G (t, x), hG.comp (by fun_prop)⟩, h0 x, rfl⟩
  have k :
    ∀ {c : Path x y} {d : Path (G (1, x)) (G (1, y))},
      (∀ t, d t = G (1, c t)) → (c.trans (τ y)).Homotopic ((τ x).trans d) :=
    fun {c d} hd =>
    square (F := fun z => G (z.2, c z.1)) (hG.comp (by fun_prop)) (fun s => h0 _)
      (fun s => by change G (s, c 1) = _; rw [c.target]; rfl)
      (fun s => by change G (s, c 0) = _; rw [c.source]; rfl) fun s => (hd s).symm
  have k1 := k hd
  have k2 := k hd'
  rw [← Path.Homotopic.Quotient.eq] at k1 k2 h ⊢
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at k1 k2
  rw [h, ← k2] at k1
  have := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk (τ y)).symm) k1
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using this

end

end MLC.ArcCnt
