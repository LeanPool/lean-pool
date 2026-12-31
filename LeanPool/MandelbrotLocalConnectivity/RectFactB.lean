/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverC

/-!
# Rectangles between homotopic arcs, part B: pushing a surface off its boundary

`exists_push`: let `S` be a surface with boundary circles, and `K ⊆ S` compact. There is a
homeomorphism `g` of the ambient space with `g(S) ⊆ S` and `g(K)` in the interior of `S`, such
that
every point of the interior outside `g(S)` lies in a connected set outside `g(S)` that leaves the
interior. (Only finitely many circles meet `K`; `g` moves them inwards in disjoint collars.)
-/

@[expose] public section

open Set Filter Topology Function

noncomputable section
namespace MLC.RectF
open MLC.SCov

variable {X : Type} [TopologicalSpace X]

/-- the domain of the collars -/
abbrev Dm : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1) 1
lemma Dm_open : IsOpen Dm := isOpen_univ.prod isOpen_Ioo

/-! ## 1. Rings -/

lemma per_int (C : SCov.Ring X) (s : ℝ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (m : ℤ) :
    C.E (s + m, r) = C.E (s, r) :=
  by
  have h1 : ∀ (n : ℕ) (s : ℝ), C.E (s + n, r) = C.E (s, r) := fun n => by
    induction n with
    | zero => intro s; simp
    | succ n ih => intro s; rw [Nat.cast_succ, ← add_assoc, C.per _ r hr, ih]
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact_mod_cast h1 n s
  · have := h1 n (s - n); rw [sub_add_cancel] at this; rw [this]; congr 2; push_cast; ring

lemma E_contAt (C : SCov.Ring X) {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    ContinuousAt C.E z :=
  C.cont.continuousAt (Dm_open.mem_nhds ⟨trivial, hz⟩)

lemma E_nhds (C : SCov.Ring X) {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    𝓝 (C.E z) ≤ map C.E (𝓝 z) := by
  intro V hV
  obtain ⟨O, hO, hOo, hzO⟩ :=
    mem_nhds_iff.1 (inter_mem (mem_map.1 hV) (Dm_open.mem_nhds (⟨trivial, hz⟩ : z ∈ Dm)))
  filter_upwards [(C.opn O (fun w hw => (hO hw).2) hOo).mem_nhds
      (mem_image_of_mem _ hzO)] with
    y hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact (hO hw).1

/-- the closed collars are images of compact sets -/
lemma E_image (C : SCov.Ring X) {I : Set ℝ} (hI : I ⊆ Ioo (-1) 1) :
    C.E '' (univ ×ˢ I) = C.E '' (Icc 0 1 ×ˢ I) :=
  by
  refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
  rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
  refine ⟨(Int.fract s, r), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hr⟩, ?_⟩
  have := per_int C (Int.fract s) (hI hr) ⌊s⌋
  rw [Int.fract_add_floor] at this; exact this.symm

lemma E_compact (C : SCov.Ring X) {I : Set ℝ} (hI : I ⊆ Ioo (-1) 1) (hc : IsCompact I)
    : IsCompact (C.E '' (univ ×ˢ I)) := by
  rw [E_image C hI]; exact
    (isCompact_Icc.prod hc).image_of_continuousOn
      (C.cont.mono (prod_mono (subset_univ _) hI))

lemma range_c (C : SCov.Ring X) : range C.c = C.E '' (univ ×ˢ {0}) := by
  ext x; constructor
  · rintro ⟨s, rfl⟩; exact ⟨(s, 0), ⟨trivial, rfl⟩, rfl⟩
  · rintro ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩; exact ⟨s, by rw [show r = 0 from hr]; rfl⟩

lemma c_compact (C : SCov.Ring X) : IsCompact (range C.c) := by
  rw [range_c]; exact E_compact C (by rintro _ rfl; norm_num) isCompact_singleton

lemma c_cont (C : SCov.Ring X) : Continuous C.c := by
  rw [continuous_iff_continuousAt]; intro s
  exact (E_contAt C (z := (s, 0)) (by norm_num)).comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)

/-! ## 2. The boundary -/

variable {S : Set X}

lemma side_int {C : SCov.Ring X} (h : Side S C) (s : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    C.E (s, r) ∈ interior S :=
  by
  refine
    mem_interior.2
      ⟨C.E '' (univ ×ˢ Ioo 0 1), ?_,
        C.opn _ (prod_mono subset_rfl (Ioo_subset_Ioo_left (by norm_num)))
          (isOpen_univ.prod isOpen_Ioo),
        ⟨_, ⟨trivial, hr⟩, rfl⟩⟩
  rintro _ ⟨⟨s', r'⟩, ⟨-, h'⟩, rfl⟩
  exact (h s' r' ⟨by linarith [h'.1], h'.2⟩).2 h'.1.le

lemma side_bd {C : SCov.Ring X} (h : Side S C) (s : ℝ) : C.c s ∈ S ∧ C.c s ∉ interior S :=
  by
  refine ⟨(h s 0 (by norm_num)).2 le_rfl, fun h' => ?_⟩
  have h1 : Tendsto (fun r : ℝ => C.E (s, r)) (𝓝[<] 0) (𝓝 (C.c s)) :=
    ((E_contAt C (z := (s, 0)) (by norm_num)).comp (f := fun r : ℝ => (s, r))
          (by fun_prop)).tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 := h1 (isOpen_interior.mem_nhds h')
  obtain ⟨r, h3, h4⟩ :=
    ((mem_map.1 h2 : _ ∈ 𝓝[<] (0 : ℝ)) |> fun h =>
        (Filter.inter_mem h (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)))) |>
      Filter.nonempty_of_mem
  have := (h s r ⟨h4.1, by linarith [h4.2]⟩).1 (interior_subset h3)
  linarith [h4.2]

/-- in the collar the boundary of `S` is the circle -/
lemma side_only {C : SCov.Ring X} (h : Side S C) {s r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (h1 : C.E (s, r) ∈ S) (h2 : C.E (s, r) ∉ interior S) : r = 0 :=
  ((h s r hr).1 h1).antisymm' (not_lt.1 fun h' => h2 (side_int h s ⟨h', hr.2⟩))

variable [T2Space X]

lemma same_circle {C D : SCov.Ring X} (hC : Side S C) (hD : Side S D)
    (hne : ¬Disjoint (range C.c) (range D.c)) : range C.c ⊆ range D.c :=
  by
  have h1 :=
    isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range (c_cont C)) (D.E '' Dm)
      (range D.c)ᶜ (D.opn _ subset_rfl Dm_open) (c_compact D).isClosed.isOpen_compl
      (fun x _ => by
        by_cases hx : x ∈ range D.c
        · obtain ⟨s, rfl⟩ := hx; exact .inl ⟨(s, 0), ⟨trivial, by norm_num⟩, rfl⟩
        · exact .inr hx)
      (by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨⟨t, rfl⟩, ⟨⟨s, r⟩, ⟨-, hr⟩, h⟩, h2⟩
        have h3 := side_bd hC t
        rw [← h] at h3 h2
        exact h2 ⟨s, by rw [show r = 0 from side_only hD hr h3.1 h3.2]; rfl⟩)
  rcases h1 with h1 | h1
  · rintro _ ⟨t, rfl⟩
    obtain ⟨⟨s, r⟩, ⟨-, hr⟩, h⟩ := h1 ⟨t, rfl⟩
    have h3 := side_bd hC t
    rw [← h] at h3 ⊢
    exact ⟨s, by rw [show r = 0 from side_only hD hr h3.1 h3.2]; rfl⟩
  · exact absurd (disjoint_left.2 fun x hx hx' => h1 hx hx') hne

/-! ## 3. Disjoint collars -/

/-- a thinner collar -/
def shrink (C : SCov.Ring X) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) : SCov.Ring X
    where
  E z := C.E (z.1, δ * z.2)
  cont :=
    C.cont.comp (by fun_prop) fun z hz =>
      ⟨trivial, by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩
  opn O hO
    hOo :=
    by
    have h2 :
      (fun z => C.E (z.1, δ * z.2)) '' O =
        C.E '' ((fun z : ℝ × ℝ => (z.1, δ * z.2)) '' O) :=
      by rw [image_image]
    rw [h2]
    refine
      C.opn _
        (by rintro _ ⟨z, hz, rfl⟩; exact ⟨trivial, by nlinarith [(hO hz).2.1], by nlinarith [(hO
            hz).2.2]⟩)
        ?_
    exact ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ δ h0.ne')).isOpenMap _ hOo
  per s r hr := C.per s _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  inj s s' r hr r' hr'
    h :=
    by
    obtain ⟨h2, h3⟩ :=
      C.inj s s' _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ _
        ⟨by nlinarith [hr'.1], by nlinarith [hr'.2]⟩ h
    exact ⟨mul_left_cancel₀ h0.ne' h2, h3⟩

omit [T2Space X] in
lemma shrink_c (C : SCov.Ring X) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    (shrink C δ h0 h1).c = C.c := by funext s; simp [Ring.c, shrink]

omit [T2Space X] in
lemma shrink_side {C : SCov.Ring X} (h : Side S C) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    Side S (shrink C δ h0 h1) := fun s r hr =>
  (h s (δ * r) ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩).trans
    (mul_nonneg_iff_of_pos_left h0)

omit [T2Space X] in
lemma thin (C : SCov.Ring X) {U : Set X} (hU : IsOpen U) (h : range C.c ⊆ U) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ s, ∀ r, |r| < δ → C.E (s, r) ∈ U :=
  by
  have h1 : IsOpen (Dm ∩ C.E ⁻¹' U) := C.cont.isOpen_inter_preimage Dm_open hU
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ :=
    generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (isCompact_singleton (x := (0 : ℝ))) h1
      (by rintro ⟨s, r⟩ ⟨-, hr⟩; rw [show r = 0 from hr]; exact ⟨⟨trivial, by norm_num⟩, h ⟨s,
          rfl⟩⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  refine ⟨min δ 1, by positivity, min_le_right _ _, fun s r hr => ?_⟩
  have h3 : r ∈ v :=
    h2 (by rw [Metric.mem_ball, Real.dist_0_eq_abs]; exact hr.trans_le (min_le_left _ _))
  have h4 :=
    huv
      (show (Int.fract s, r) ∈ u ×ˢ v from
        ⟨hu ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, h3⟩)
  have h5 := per_int C (Int.fract s) h4.1.2 ⌊s⌋
  rw [Int.fract_add_floor] at h5
  rw [h5]; exact h4.2

/-- a finite family of circles with disjoint collars -/
structure Fam (S : Set X) (ι : Type) where
  /-- The collar parametrization of each circle in the family. -/
  R : ι → SCov.Ring X
  side : ∀ i, Side S (R i)
  disj :
    ∀ i j s s',
      ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ r' ∈ Ioo (-1 : ℝ) 1, (R i).E (s, r) = (R j).E (s', r') → i = j

lemma exists_fam (hS : Surf S) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (ι : Type) (_ : Finite ι) (F : Fam S ι),
      ∀ x ∈ K, x ∉ interior S → ∃ i s, x = (F.R i).c s :=
  by
  let L : Set X := K ∩ (interior S)ᶜ
  have hL : IsCompact L := hK.inter_right isOpen_interior.isClosed_compl
  have h1 : ∀ x : L, ∃ C : SCov.Ring X, Side S C ∧ ∃ s, x.val = C.c s := fun x =>
    (hS x (hKS x.property.1)).resolve_left fun h => x.property.2 (mem_interior_iff_mem_nhds.2 h)
  choose C hC hCs using h1
  obtain ⟨t, ht⟩ :=
    hL.elim_nhds_subcover' (fun x hx => (C ⟨x, hx⟩).E '' Dm) fun x hx =>
      by
      obtain ⟨s, hs⟩ := hCs ⟨x, hx⟩
      exact
        ((C ⟨x, hx⟩).opn _ subset_rfl Dm_open).mem_nhds
          ⟨(s, 0), ⟨trivial, by norm_num⟩, hs.symm⟩
  let ι : Type := { A : Set X // A ∈ (fun x : L => range (C x).c) '' (t : Set L) }
  have hfin : Finite ι := (t.finite_toSet.image _).to_subtype
  have hι : ∀ A : ι, ∃ D : SCov.Ring X, Side S D ∧ range D.c = A.val := fun A => by
    obtain ⟨x, -, h⟩ := A.property; exact ⟨C x, hC x, h⟩
  choose D hD hDA using hι
  have hdis : ∀ A B : ι, A ≠ B → Disjoint (range (D A).c) (range (D B).c) := fun A B hne =>
    by
    by_contra h
    refine hne (Subtype.ext ?_)
    rw [← hDA A, ← hDA B]
    exact
      (same_circle (hD A) (hD B) h).antisymm
        (same_circle (hD B) (hD A) fun h' => h h'.symm)
          -- one thickness for all pairs
  have h2 :
    ∀ q : ι × ι,
      ∃ δ > 0,
        δ ≤ 1 ∧
          (q.1 ≠ q.2 →
            ∀ s s' r r', |r| < δ → |r'| < δ → (D q.1).E (s, r) ≠ (D q.2).E (s', r')) :=
    fun q => by
    by_cases hq : q.1 = q.2
    · exact ⟨1, one_pos, le_rfl, fun h => absurd hq h⟩
    · obtain ⟨U, V, hU, hV, hU', hV', hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (c_compact (D q.1)) (c_compact (D q.2))
          (hdis _ _ hq)
      obtain ⟨δ, d0, d1, d2⟩ := thin (D q.1) hU hU'
      obtain ⟨δ', d0', d1', d2'⟩ := thin (D q.2) hV hV'
      refine
        ⟨min δ δ', lt_min d0 d0', (min_le_left _ _).trans d1, fun _ s s' r r' hr hr' h =>
          ?_⟩
      exact
        disjoint_left.1 hUV (d2 s r (hr.trans_le (min_le_left _ _)))
          (h ▸ d2' s' r' (hr'.trans_le (min_le_right _ _)))
  choose δ d0 d1 d2 using h2
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ q, ε ≤ δ q :=
    by
    rcases isEmpty_or_nonempty (ι × ι) with h | h
    · exact ⟨1, one_pos, le_rfl, fun q => h.elim q⟩
    · obtain ⟨q₀, h0⟩ := Finite.exists_min δ
      exact ⟨δ q₀, d0 q₀, d1 q₀, h0⟩
  refine
    ⟨ι, hfin,
      ⟨fun A => shrink (D A) ε e0 e1, fun A => shrink_side (hD A) e0 e1,
        fun A B s s' r hr r' hr' h => ?_⟩,
      fun x hx hxi => ?_⟩
  · by_contra hne
    have hb : ∀ {r : ℝ}, r ∈ Ioo (-1 : ℝ) 1 → |ε * r| < δ (A, B) := fun {r} hr =>
      by
      rw [abs_mul, abs_of_pos e0]
      have := abs_lt.2 hr
      nlinarith [e2 (A, B)]
    exact d2 (A, B) hne s s' _ _ (hb hr) (hb hr') h
  · obtain ⟨y, hy, h3⟩ := mem_iUnion₂.1 (ht ⟨hx, hxi⟩)
    obtain ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩ := h3
    have h4 := side_only (hC y) hr (hKS hx) hxi
    subst h4
    obtain ⟨s', hs'⟩ : (C y).E (s, 0) ∈ range (D ⟨_, y, hy, rfl⟩).c := by rw [hDA]; exact ⟨s, rfl⟩
    exact ⟨⟨_, y, hy, rfl⟩, s', by rw [shrink_c]; exact hs'.symm⟩

/-! ## 4. The push -/

section push
variable {ι : Type} [Finite ι] (F : Fam S ι)

open Classical in
/-- `E_i (s, r) ↦ E_i (s, φ r)`, and the identity elsewhere -/
def push (φ : ℝ → ℝ) (x : X) : X :=
  if h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2 then
    (F.R h.choose.1).E (h.choose.2.1, φ h.choose.2.2)
  else x

omit [T2Space X] [Finite ι] in
lemma push_E {φ : ℝ → ℝ} (hφ : MapsTo φ (Ioo (-1) 1) (Ioo (-1) 1)) (i : ι) (s : ℝ) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) : push F φ ((F.R i).E (s, r)) = (F.R i).E (s, φ r) :=
  by
  have h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ (F.R i).E (s, r) = (F.R q.1).E q.2 :=
    ⟨(i, s, r), hr, rfl⟩
  rw [push, dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = q at h1 h2
  obtain ⟨j, s', r'⟩ := q
  obtain rfl := F.disj _ _ _ _ _ hr _ h1 h2
  obtain ⟨rfl, m, rfl⟩ := (F.R i).inj _ _ _ hr _ h1 h2
  exact per_int _ _ (hφ hr) m

omit [T2Space X] [Finite ι] in
lemma push_out {φ : ℝ → ℝ} (hφ : MapsTo φ (Ioo (-1) 1) (Ioo (-1) 1))
    (h1 : ∀ r, 1 / 2 ≤ |r| → φ r = r) {x : X}
    (hx : ∀ i, x ∉ (F.R i).E '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) : push F φ x = x :=
  by
  by_cases h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
  · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := h
    rw [push_E F hφ i s hr, h1 r]
    by_contra! hlt
    exact hx i ⟨(s, r), ⟨trivial, (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩, rfl⟩
  · rw [push, dite_eq_right h]

lemma push_cont {φ : ℝ → ℝ} (hφ : MapsTo φ (Ioo (-1) 1) (Ioo (-1) 1))
    (h1 : ∀ r, 1 / 2 ≤ |r| → φ r = r) (hc : Continuous φ) : Continuous (push F φ) :=
  by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ∀ i, x ∉ (F.R i).E '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
  · have h2 : IsClosed (⋃ i, (F.R i).E '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) :=
      isClosed_iUnion_of_finite fun i =>
        (E_compact _ (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            isCompact_Icc).isClosed
    have h3 : (push F φ) =ᶠ[𝓝 x] id :=
      by
      filter_upwards [h2.isOpen_compl.mem_nhds (by simpa using hx)] with y hy
      exact push_out F hφ h1 fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)
    exact continuousAt_id.congr h3.symm
  · push Not at hx
    obtain ⟨i, ⟨s, r⟩, ⟨-, hr⟩, rfl⟩ := hx
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine Tendsto.mono_left ?_ (E_nhds (F.R i) (z := (s, r)) hr')
    rw [tendsto_map'_iff, push_E F hφ i s hr']
    have h3 :
      Tendsto (fun z : ℝ × ℝ => (F.R i).E (z.1, φ z.2)) (𝓝 (s, r))
        (𝓝 ((F.R i).E (s, φ r))) :=
      (E_contAt (F.R i) (z := (s, φ r)) (hφ hr')).comp (f := fun z : ℝ × ℝ => (z.1, φ z.2))
        (x := (s, r)) (by fun_prop)
    refine h3.congr' ?_
    filter_upwards [Dm_open.mem_nhds (⟨trivial, hr'⟩ : (s, r) ∈ Dm)] with z hz using
      (push_E F hφ i z.1 hz.2).symm

omit [T2Space X] [Finite ι] in
lemma push_push {φ φ' : ℝ → ℝ} (hφ : MapsTo φ (Ioo (-1) 1) (Ioo (-1) 1))
    (hφ' : MapsTo φ' (Ioo (-1) 1) (Ioo (-1) 1)) (h : ∀ r, φ' (φ r) = r) (x : X) :
    push F φ' (push F φ x) = x :=
  by
  by_cases hx : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
  · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := hx
    rw [push_E F hφ i s hr, push_E F hφ' i s (hφ hr), h]
  · have h1 : ∀ ψ : ℝ → ℝ, push F ψ x = x := fun ψ => by rw [push, dite_eq_right hx]
    rw [h1, h1]

end push

/-- the profile: `0 ↦ 1/4`, fixed for `|r| ≥ 1/2` -/
def prof (r : ℝ) : ℝ := r + max 0 (1 / 4 - |r| / 2)

lemma prof_cont : Continuous prof := by unfold prof; fun_prop

lemma prof_mono : StrictMono prof := fun a b h =>
  by
  have h1 : |b| ≤ |a| + (b - a) := by have := abs_add_le a (b - a); rwa [add_sub_cancel,
      abs_of_pos (sub_pos.2 h)] at this
  unfold prof
  rcases max_cases 0 (1 / 4 - |a| / 2) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
        rcases max_cases 0 (1 / 4 - |b| / 2) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      rw [h2, h4] <;>
    linarith

lemma prof_out (r : ℝ) (h : 1 / 2 ≤ |r|) : prof r = r := by
  rw [prof, max_eq_left (by linarith), add_zero]

lemma prof_surj : Surjective prof :=
  by
  refine prof_cont.surjective ?_ ?_
  · exact tendsto_atTop_mono (fun r => le_add_of_nonneg_right (le_max_left _ _)) tendsto_id
  · have h1 : Tendsto (fun r : ℝ => r + 1 / 4) atBot atBot :=
      tendsto_atBot_add_const_right _ _ tendsto_id
    have h2 : ∀ r : ℝ, prof r ≤ r + 1 / 4 := fun r =>
      by
      have : max 0 (1 / 4 - |r| / 2) ≤ 1 / 4 :=
        max_le (by norm_num) (by linarith [abs_nonneg r])
      unfold prof; linarith
    exact tendsto_atBot_mono h2 h1

/-- **Pushing off the boundary.** -/
theorem exists_push (hS : Surf S) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ g : X ≃ₜ X,
      (∀ x ∈ S, g x ∈ S) ∧
        (∀ x ∈ K, g x ∈ interior S) ∧
          ∀ m ∈ interior S,
            m ∉ g '' S →
              ∃ A : Set X,
                IsPreconnected A ∧
                  m ∈ A ∧
                    A ⊆ interior S ∧
                      Disjoint A (g '' S) ∧ ∃ q ∈ closure A, q ∉ interior S :=
  by
  obtain ⟨ι, _, F, hF⟩ := exists_fam hS hK hKS
  let ψ := prof_mono.orderIsoOfSurjective prof prof_surj
  have a1 : prof 1 = 1 := prof_out 1 (by norm_num)
  have a2 : prof (-1) = -1 := prof_out (-1) (by norm_num)
  have m1 : MapsTo prof (Ioo (-1) 1) (Ioo (-1) 1) := fun r hr =>
    ⟨a2 ▸ prof_mono hr.1, a1 ▸ prof_mono hr.2⟩
  have s1 : ∀ r, ψ.symm (prof r) = r := fun r => ψ.symm_apply_apply r
  have s2 : ∀ r, prof (ψ.symm r) = r := fun r => ψ.apply_symm_apply r
  have m2 : MapsTo ψ.symm (Ioo (-1) 1) (Ioo (-1) 1) := fun r hr =>
    ⟨prof_mono.lt_iff_lt.1 (by rw [a2, s2]; exact hr.1),
      prof_mono.lt_iff_lt.1 (by rw [a1, s2]; exact hr.2)⟩
  have o2 : ∀ r, 1 / 2 ≤ |r| → ψ.symm r = r := fun r hr =>
    prof_mono.injective (by rw [s2, prof_out r hr])
  let g : X ≃ₜ X :=
    ⟨⟨push F prof, push F ψ.symm, push_push F m1 m2 s1, push_push F m2 m1 s2⟩,
      push_cont F m1 prof_out prof_cont, push_cont F m2 o2 ψ.symm.toHomeomorph.continuous⟩
  have hg : ∀ i s, ∀ r ∈ Ioo (-1 : ℝ) 1, g ((F.R i).E (s, r)) = (F.R i).E (s, prof r) :=
    fun i s r hr => push_E F m1 i s hr
  have p0 : prof 0 = 1 / 4 := by norm_num [prof]
  have hpos : ∀ r, 0 ≤ r → 0 < prof r := fun r hr =>
    lt_of_lt_of_le (by rw [p0]; norm_num) (prof_mono.monotone hr)
  have hout :
    ∀ x, (¬∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2) → g x = x :=
    fun x hx => by
    change push F prof x = x
    rw [push, dite_eq_right hx]
  have key : ∀ x ∈ S, g x ∈ interior S ∨ g x = x ∧ ∀ i s, x ≠ (F.R i).c s := fun x hx =>
    by
    by_cases h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
    · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := h
      left; rw [hg i s r hr]
      exact side_int (F.side i) s ⟨hpos r ((F.side i s r hr).1 hx), (m1 hr).2⟩
    · exact .inr ⟨hout x h, fun i s hs => h ⟨(i, s, 0), by norm_num, hs⟩⟩
  refine ⟨g, fun x hx => ?_, fun x hx => ?_, fun m hm hmg => ?_⟩
  · rcases key x hx with h | h
    · exact interior_subset h
    · rw [h.1]; exact hx
  · rcases key x (hKS hx) with h | ⟨h, h'⟩
    · exact h
    · rw [h]; by_contra hxi
      obtain ⟨i, s, hs⟩ := hF x hx hxi
      exact h' i s hs
  · obtain ⟨x, rfl⟩ := g.surjective m
    have hxS : x ∉ S := fun h => hmg (mem_image_of_mem _ h)
    by_cases h : ∃ q : ι × ℝ × ℝ, q.2.2 ∈ Ioo (-1 : ℝ) 1 ∧ x = (F.R q.1).E q.2
    · obtain ⟨⟨i, s, r⟩, hr, rfl⟩ := h
      have hr' : r < 0 := not_le.1 fun h => hxS ((F.side i s r hr).2 h)
      rw [hg i s r hr] at hm ⊢
      have h1 : 0 ≤ prof r := (F.side i s _ (m1 hr)).1 (interior_subset hm)
      have h2 : 0 < prof r :=
        h1.lt_of_ne fun h => (side_bd (F.side i) s).2 (by rw [← h] at hm; exact hm)
      have hline : ContinuousOn (fun r : ℝ => (F.R i).E (s, r)) (Ioo (-1) 1) :=
        (F.R i).cont.comp (by fun_prop) fun r hr => ⟨trivial, hr⟩
      have hsub : Ioc 0 (prof r) ⊆ Ioo (-1) 1 := fun t ht =>
        ⟨by linarith [ht.1], ht.2.trans_lt (m1 hr).2⟩
      refine
        ⟨(fun r : ℝ => (F.R i).E (s, r)) '' Ioc 0 (prof r),
          isPreconnected_Ioc.image _ (hline.mono hsub), ⟨_, ⟨h2, le_rfl⟩, rfl⟩, ?_, ?_,
          (F.R i).c s, ?_, (side_bd (F.side i) s).2⟩
      · rintro _ ⟨t, ht, rfl⟩; exact side_int (F.side i) s ⟨ht.1, (hsub ht).2⟩
      · rw [disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ ⟨y, hy, he⟩
        have h3 : g ((F.R i).E (s, ψ.symm t)) = (F.R i).E (s, t) := by
          rw [hg i s _ (m2 (hsub ht)), s2]
        have h4 := g.injective (he.trans h3.symm)
        rw [h4] at hy
        have h5 := (F.side i s _ (m2 (hsub ht))).1 hy
        have h6 := prof_mono.monotone h5
        rw [s2] at h6
        exact absurd (h6.trans ht.2) (not_le.2 (prof_mono hr'))
      · have h7 : Tendsto (fun r : ℝ => (F.R i).E (s, r)) (𝓝[>] 0) (𝓝 ((F.R i).c s)) :=
          (hline.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))).tendsto.mono_left
            nhdsWithin_le_nhds
        refine mem_closure_of_tendsto h7 ?_
        filter_upwards [Ioc_mem_nhdsGT h2] with t ht using mem_image_of_mem _ ht
    · rw [hout x h] at hm; exact absurd (interior_subset hm) hxS

end MLC.RectF
