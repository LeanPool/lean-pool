/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part6PBSeed
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part2Chain
public import LeanPool.AbstractElementaryCategoricity.Section10.Infra10Part7StUniqSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section4.StableDiagramConstruction
public import LeanPool.AbstractElementaryCategoricity.Section4.ClosedLevels
public import LeanPool.AbstractElementaryCategoricity.Section7.ChainEngine

/-!
- result: Theorem 10.9 (Large point sets)
- source: source/openai-tex/build/sections/10-geometry.tex:427-434
- step: Above a pointed model of size μ there is one of size μ with more than λ points.
- excerpt: The type $p^{N}$ over $N$ is nonalgebraic, so realizing it repeatedly in a continuous
  chain of extensions at the level μ adds new points of $P$.
- note: the last step of the paper's contradiction compares the colimit, whose point set has size
  at most λ, with a pointed model of the same size and the same copy diagram whose point set is
  larger. This file builds that second model: a continuous chain of length `λ⁺ ≤ μ` on the
  fixed carrier of size `μ`, each successor stage realizing `p₀` over the carried copy of `M₀`
  outside the previous stage (`infra_10_6_pB_seed`), unions at limits (Definition 1.1).
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

namespace Tower109

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K} {μ : Cardinal.{u}}

/-- A stage of the tower: a structure on the fixed carrier of size `μ` and the carried copy of
`M₀`. -/
abbrev Stage (K : AbstractElementaryClass.{u}) (D : MinimalData K) (μ : Cardinal.{u}) : Type u :=
  K.τ.Structure (TCar μ) × (D.M0.carrier → TCar μ)

/-- The stage is a model of `K` and its carried copy is a strong embedding of `M₀`. -/
def Valid (st : Stage K D μ) : Prop :=
  K.Mem (TM K st.1) ∧ ∃ c : Language.Embedding K.τ D.M0.carrier (TM K st.1).carrier,
    ⇑c = st.2 ∧ K.Strong c

/-- A strong map of stages carrying the copy. -/
def Map (st st' : Stage K D μ) (f : TCar μ → TCar μ) : Prop :=
  SR K st.1 st'.1 f ∧ f ∘ st.2 = st'.2

/-- Composition "first `f`, then `g`". -/
abbrev compM (f g : TCar μ → TCar μ) : TCar μ → TCar μ := g ∘ f

theorem map_comp {s t w : Stage K D μ} {f g : TCar μ → TCar μ} (h : Map s t f)
    (h' : Map t w g) : Map s w (compM f g) :=
  ⟨Chain102.SR.comp h.1 h'.1, by rw [compM, Function.comp_assoc, h.2, h'.2]⟩

theorem map_id {s : Stage K D μ} (hs : Valid s) : Map s s id :=
  ⟨Chain102.SR.id hs.1, rfl⟩

/-- Limit stage: the union of the models (Definition 1.1), carrying the copy of the first
stage. -/
theorem stage_limit [CategoricalUnbounded K] (hL : LamClosedLevel K μ) (κ : Ordinal.{u})
    (hκ0 : κ ≠ 0) (hκ : κ ≤ μ.ord) (G : ∀ i, i < κ → Stage K D μ)
    (Mf : ∀ i j, i < κ → j < κ → TCar μ → TCar μ) (hV : ∀ i hi, Valid (G i hi))
    (hM : ∀ i j hi hj, i ≤ j → Map (G i hi) (G j hj) (Mf i j hi hj))
    (hcomp : ∀ i j l hi hj hl, i ≤ j → j ≤ l →
      Mf i l hi hl = compM (Mf i j hi hj) (Mf j l hj hl)) :
    ∃ (F : Stage K D μ) (f : ∀ i, i < κ → TCar μ → TCar μ), Valid F ∧
      (∀ i hi, Map (G i hi) F (f i hi)) ∧
      ∀ i j hi hj, i ≤ j → compM (Mf i j hi hj) (f j hj) = f i hi := by
  have h0 : (0 : Ordinal) < κ := pos_iff_ne_zero.2 hκ0
  obtain ⟨s', u, hs', hSR, hcoh, -, -⟩ := Chain102.union_on_carrier hL κ hκ0 hκ
    (fun i hi => (G i hi).1) Mf (fun i hi => (hV i hi).1)
    (fun i j hi hj hij => (hM i j hi hj hij).1) hcomp
  obtain ⟨c0, hc0, hc0s⟩ := (hV 0 h0).2
  obtain ⟨E, hE, hEs⟩ := hSR 0 h0
  refine ⟨(s', u 0 h0 ∘ (G 0 h0).2), u, ⟨hs', E.comp c0, ?_, K.strong_trans _ _ hc0s hEs⟩,
    fun i hi => ⟨hSR i hi, ?_⟩, hcoh⟩
  · funext x
    change E (c0 x) = u 0 h0 ((G 0 h0).2 x)
    rw [hE, hc0]
  · change u i hi ∘ (G i hi).2 = u 0 h0 ∘ (G 0 h0).2
    rw [← (hM 0 i h0 hi (zero_le : (0 : Ordinal) ≤ i)).2, ← Function.comp_assoc]
    exact congrArg (· ∘ (G 0 h0).2) (hcoh 0 i h0 hi (zero_le : (0 : Ordinal) ≤ i))

/-- Whether the optional stage contains valid pointed-cube data. -/
def OV (s : Option (Stage K D μ)) : Prop := ∃ F, s = some F ∧ Valid F

/-- Whether the carrier function compares the two optional stages compatibly. -/
def OMap (s t : Option (Stage K D μ)) (f : TCar μ → TCar μ) : Prop :=
  ∃ F F', s = some F ∧ t = some F' ∧ Map F F' f

/-- Arrows of the recursion: validity of the target forces validity of the source and a map. -/
def Arr (s t : Option (Stage K D μ)) (f : TCar μ → TCar μ) : Prop := OV t → OV s ∧ OMap s t f

theorem arr_id (s : Option (Stage K D μ)) : Arr s s id := by
  rintro ⟨F, rfl, hF⟩
  exact ⟨⟨F, rfl, hF⟩, F, F, rfl, rfl, map_id hF⟩

theorem arr_comp {s t w : Option (Stage K D μ)} {f g : TCar μ → TCar μ} (h1 : Arr s t f)
    (h2 : Arr t w g) : Arr s w (compM f g) := by
  intro hw
  obtain ⟨ht, F', F'', rfl, rfl, hm2⟩ := h2 hw
  obtain ⟨hs, F, F'2, rfl, hF', hm1⟩ := h1 ht
  cases hF'
  exact ⟨hs, F, F'', rfl, rfl, map_comp hm1 hm2⟩

theorem getD_of_eq {s : Option (Stage K D μ)} {F F0 : Stage K D μ} (h : s = some F) :
    s.getD F0 = F := by rw [h]; rfl

theorem choose_valid {β : Sort*} {P : Stage K D μ → β → Prop}
    (h : ∃ F : Stage K D μ, ∃ f : β, Valid F ∧ P F f) : Valid (Classical.choose h) :=
  (Classical.choose_spec (Classical.choose_spec h)).1

theorem choose_maps {κ : Ordinal.{u}} {G : ∀ i, i < κ → Stage K D μ}
    {Mf : ∀ i j, i < κ → j < κ → TCar μ → TCar μ}
    (h : ∃ (F : Stage K D μ) (f : ∀ i, i < κ → TCar μ → TCar μ), Valid F ∧
      (∀ i hi, Map (G i hi) F (f i hi)) ∧
      ∀ i j hi hj, i ≤ j → compM (Mf i j hi hj) (f j hj) = f i hi) :
    (∀ i hi, Map (G i hi) (Classical.choose h) (Classical.choose (Classical.choose_spec h) i hi)) ∧
    ∀ i j hi hj, i ≤ j → compM (Mf i j hi hj) (Classical.choose (Classical.choose_spec h) j hj) =
      Classical.choose (Classical.choose_spec h) i hi :=
  (Classical.choose_spec (Classical.choose_spec h)).2

end Tower109

/-- Transfinite construction of a continuous chain of length `δ ≤ μ` of models of size `μ`
carrying a copy of `M₀`: any successor rule `step`, unions at limits. -/
theorem infra_10_9_tower_chain (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) {μ : Cardinal.{u}} (hL : LamClosedLevel K μ)
    (δ : Ordinal.{u}) (hδ : δ ≤ μ.ord) (F0 : Tower109.Stage K D μ) (h0 : Tower109.Valid F0)
    (Good : Ordinal.{u} → Tower109.Stage K D μ → Tower109.Stage K D μ → (TCar μ → TCar μ) → Prop)
    (step : ∀ j, j < δ → ∀ F : Tower109.Stage K D μ, Tower109.Valid F →
      ∃ (F' : Tower109.Stage K D μ) (e : TCar μ → TCar μ),
        Tower109.Valid F' ∧ Tower109.Map F F' e ∧ Good j F F' e) :
    ∃ (F : Ordinal.{u} → Tower109.Stage K D μ) (e : Ordinal.{u} → Ordinal.{u} → TCar μ → TCar μ),
      F 0 = F0 ∧ (∀ j, j ≤ δ → Tower109.Valid (F j)) ∧
      (∀ j k, j < k → k ≤ δ → Tower109.Map (F j) (F k) (e j k)) ∧
      (∀ j k l, j < k → k < l → l ≤ δ → ∀ x, e k l (e j k x) = e j l x) ∧
      ∀ j, j < δ → Good j (F j) (F (j + 1)) (e j (j + 1)) := by
  classical
  have hTne : Nonempty (TCar μ) := by
    rw [Ordinal.nonempty_toType_iff]
    intro h; rw [Cardinal.ord_eq_zero] at h; rw [h] at hL; exact absurd hL.1 (by simp)
  obtain ⟨x0⟩ := hTne
  let S := Option (Tower109.Stage K D μ)
  let M := TCar μ → TCar μ
  let ι := Set.Iic δ
  let sop : ι → S → S × M := fun β s =>
    if h : ∃ F, s = some F ∧ Tower109.Valid F ∧ β.val < δ then
      (some (Classical.choose (step β.val (Classical.choose_spec h).2.2 (Classical.choose h)
        (Classical.choose_spec h).2.1)),
       Classical.choose (Classical.choose_spec (step β.val (Classical.choose_spec h).2.2
          (Classical.choose h) (Classical.choose_spec h).2.1)))
    else (none, id)
  let junk : M := fun _ => x0
  let lop : (k : ι) → (Set.Iio k → S) → (Set.Iio k → Set.Iio k → M) → S × (Set.Iio k → M) :=
    fun k cf mf =>
      if h : (∀ j, Tower109.OV (cf j)) ∧
          (∀ i j, i ≤ j → Tower109.OMap (cf i) (cf j) (mf i j)) ∧
          (∀ i j l, i ≤ j → j ≤ l → mf i l = Tower109.compM (mf i j) (mf j l)) ∧ k.val ≠ 0 then
        have hex := Tower109.stage_limit (D := D) hL k.val h.2.2.2 (k.property.trans hδ)
          (fun i hi => (cf ⟨⟨i, hi.le.trans k.property⟩, hi⟩).getD F0)
          (fun i j hi hj => mf ⟨⟨i, hi.le.trans k.property⟩, hi⟩ ⟨⟨j, hj.le.trans k.property⟩, hj⟩)
          (fun i hi => by
            obtain ⟨F, hF, hv⟩ := h.1 ⟨⟨i, hi.le.trans k.property⟩, hi⟩
            rw [Tower109.getD_of_eq hF]; exact hv)
          (fun i j hi hj hij => by
            obtain ⟨F, F', hF, hF', hm⟩ :=
              h.2.1 ⟨⟨i, hi.le.trans k.property⟩, hi⟩ ⟨⟨j, hj.le.trans k.property⟩, hj⟩ hij
            rw [Tower109.getD_of_eq hF, Tower109.getD_of_eq hF']; exact hm)
          (fun i j l hi hj hl hij hjl => h.2.2.1 _ _ _ hij hjl)
        (some (Classical.choose hex), fun j =>
          Classical.choose (Classical.choose_spec hex) j.val.val j.property)
      else (none, fun _ => junk)
  have hsop : ∀ β s, Tower109.Arr s (sop β s).1 (sop β s).2 := by
    intro β s
    by_cases h : ∃ F, s = some F ∧ Tower109.Valid F ∧ β.val < δ
    · simp only [sop, dite_eq_left h]
      have hs := Classical.choose_spec
        (step β.val (Classical.choose_spec h).2.2 (Classical.choose h)
        (Classical.choose_spec h).2.1)
      obtain ⟨hv, hm, -⟩ := Classical.choose_spec hs
      intro _
      exact ⟨⟨_, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩, _, _,
        (Classical.choose_spec h).1, rfl, hm⟩
    · simp only [sop, dite_eq_right h]
      rintro ⟨F, hF, -⟩; cases hF
  have hlop : ∀ (k : ι), ¬ IsMin k → (¬ ∃ β, β ⋖ k) →
      ∀ (cf : Set.Iio k → S) (mf : Set.Iio k → Set.Iio k → M),
      (∀ i j, i ≤ j → Tower109.Arr (cf i) (cf j) (mf i j)) → (∀ i, mf i i = id) →
      (∀ i j l, i ≤ j → j ≤ l → mf i l = Tower109.compM (mf i j) (mf j l)) →
      (∀ j, Tower109.Arr (cf j) (lop k cf mf).1 ((lop k cf mf).2 j)) ∧
      (∀ i j, i ≤ j → Tower109.compM (mf i j) ((lop k cf mf).2 j) = (lop k cf mf).2 i) := by
    intro k hk hs cf mf harr hid hcomp
    by_cases h : (∀ j, Tower109.OV (cf j)) ∧
        (∀ i j, i ≤ j → Tower109.OMap (cf i) (cf j) (mf i j)) ∧
        (∀ i j l, i ≤ j → j ≤ l → mf i l = Tower109.compM (mf i j) (mf j l)) ∧ k.val ≠ 0
    · simp only [lop, dite_eq_left h]
      refine ⟨fun j _ => ⟨h.1 j, ?_⟩,
        fun i j hij => (Tower109.choose_maps _).2 i.val.val j.val.val i.property j.property hij⟩
      obtain ⟨F, hF, -⟩ := h.1 j
      refine ⟨F, _, hF, rfl, ?_⟩
      rw [← Tower109.getD_of_eq (F0 := F0) hF]
      exact (Tower109.choose_maps _).1 j.val.val j.property
    · simp only [lop, dite_eq_right h]
      exact ⟨fun j hv => (by obtain ⟨F, hF, -⟩ := hv; cases hF), fun i j _ => rfl⟩
  have hEng := infra_78_coherent_chain_engine (some F0) id Tower109.compM sop lop
    Tower109.Arr Tower109.arr_id (fun h1 h2 => Tower109.arr_comp h1 h2) (fun _ => rfl)
    (fun _ _ _ => rfl) hsop hlop
  set c := infra78EngineObj (some F0) id Tower109.compM sop lop with hc
  set m := infra78EngineMap (some F0) id Tower109.compM sop lop with hm
  obtain ⟨hA, hI, hC⟩ := hEng
  have hval : ∀ k, Tower109.OV (c k) := by
    intro k
    induction k using WellFoundedLT.induction with
    | _ k IH =>
    by_cases hs : ∃ β, β ⋖ k
    · obtain ⟨β, hβ⟩ := hs
      have h1 := (infra_78_engine_succ_eq (some F0) id Tower109.compM sop lop hβ).1
      rw [← hc] at h1
      obtain ⟨F, hF, hv⟩ := IH β hβ.lt
      have hcond : ∃ F, c β = some F ∧ Tower109.Valid F ∧ β.val < δ :=
        ⟨F, hF, hv, lt_of_lt_of_le (show β.val < k.val from hβ.lt) k.property⟩
      rw [h1]
      simp only [sop, dite_eq_left hcond]
      exact ⟨_, rfl, (Classical.choose_spec (Classical.choose_spec (step β.val
        (Classical.choose_spec hcond).2.2 (Classical.choose hcond)
        (Classical.choose_spec hcond).2.1))).1⟩
    by_cases hmin : IsMin k
    · have h1 := (infra_78_engine_min_eq (some F0) id Tower109.compM sop lop hmin).1
      rw [← hc] at h1
      exact ⟨F0, h1, h0⟩
    · have h1 := (infra_78_engine_lim_eq (some F0) id Tower109.compM sop lop hmin hs).1
      rw [← hc, ← hm] at h1
      have hk0 : k.val ≠ 0 := by
        intro h0'
        apply hmin
        intro b _
        change k.val ≤ b.val
        rw [h0']; exact (zero_le : (0 : Ordinal) ≤ b.val)
      have hcond : (∀ j : Set.Iio k, Tower109.OV (c j.val)) ∧
          (∀ i j : Set.Iio k, i ≤ j → Tower109.OMap (c i.val) (c j.val) (m i.val j.val)) ∧
          (∀ i j l : Set.Iio k, i ≤ j → j ≤ l →
            m i.val l.val = Tower109.compM (m i.val j.val) (m j.val l.val)) ∧ k.val ≠ 0 :=
        ⟨fun j => IH j.val j.property, fun i j hij => (hA i.val j.val hij (IH j.val j.property)).2,
          fun i j l hij hjl => hC i.val j.val l.val hij hjl, hk0⟩
      rw [h1]
      simp only [lop, dite_eq_left hcond]
      refine ⟨_, rfl, ?_⟩
      exact Tower109.choose_valid _
  let Fo : Ordinal.{u} → Tower109.Stage K D μ := fun j =>
    if h : j ≤ δ then (c ⟨j, h⟩).getD F0 else F0
  let eo : Ordinal.{u} → Ordinal.{u} → TCar μ → TCar μ := fun j k =>
    if h : j ≤ δ ∧ k ≤ δ then m ⟨j, h.1⟩ ⟨k, h.2⟩ else id
  have h0δ : (0 : Ordinal) ≤ δ := (zero_le : (0 : Ordinal) ≤ δ)
  refine ⟨Fo, eo, ?_, ?_, ?_, ?_, ?_⟩
  · have hmin0 : IsMin (⟨0, h0δ⟩ : ι) := fun b _ => (zero_le : (0 : Ordinal) ≤ b.val)
    have h1 := (infra_78_engine_min_eq (some F0) id Tower109.compM sop lop hmin0).1
    rw [← hc] at h1
    simp only [Fo, dite_eq_left h0δ]
    rw [Tower109.getD_of_eq h1]
  · intro j hj
    simp only [Fo, dite_eq_left hj]
    obtain ⟨F, hF, hv⟩ := hval ⟨j, hj⟩
    rw [Tower109.getD_of_eq hF]; exact hv
  · intro j k hjk hk
    have hj : j ≤ δ := hjk.le.trans hk
    simp only [Fo, eo, dite_eq_left hj, dite_eq_left hk, dite_eq_left (And.intro hj hk)]
    obtain ⟨-, F, F', hF, hF', hmap⟩ := hA ⟨j, hj⟩ ⟨k, hk⟩ (show j ≤ k from hjk.le) (hval _)
    rw [Tower109.getD_of_eq hF, Tower109.getD_of_eq hF']; exact hmap
  · intro j k l hjk hkl hl
    have hk : k ≤ δ := hkl.le.trans hl
    have hj : j ≤ δ := hjk.le.trans hk
    have hjl := hC ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ (show j ≤ k from hjk.le) (show k ≤ l from hkl.le)
    simp only [eo, dite_eq_left (And.intro hj hk), dite_eq_left (And.intro hk hl),
      dite_eq_left (And.intro hj hl)]
    rw [hjl]
    exact fun x => rfl
  · intro j hj
    have hj1 : j + 1 ≤ δ := Order.add_one_le_of_lt hj
    let β : ι := ⟨j, hj.le⟩
    let kk : ι := ⟨j + 1, hj1⟩
    have hβk : β ⋖ kk := by
      refine ⟨show j < j + 1 from Order.lt_add_one_iff.2 le_rfl, fun x h1 h2 => ?_⟩
      have h1' : j < x.val := h1
      have h2' : x.val < j + 1 := h2
      exact absurd (Order.lt_add_one_iff.1 h2') (not_le.2 h1')
    obtain ⟨hs1, hs2⟩ := infra_78_engine_succ_eq (some F0) id Tower109.compM sop lop hβk
    rw [← hc] at hs1
    simp only [← hc, ← hm] at hs2
    obtain ⟨F, hF, hv⟩ := hval β
    have hcond : ∃ F, c β = some F ∧ Tower109.Valid F ∧ β.val < δ := ⟨F, hF, hv, hj⟩
    simp only [Fo, eo, dite_eq_left hj.le, dite_eq_left hj1, dite_eq_left (And.intro hj.le hj1)]
    change Good j ((c β).getD F0) ((c kk).getD F0) (m β kk)
    rw [hs1, hs2 β, ite_eq_left hβk.lt, hI β]
    simp only [sop, dite_eq_left hcond]
    rw [Tower109.getD_of_eq (Classical.choose_spec hcond).1]
    exact (Classical.choose_spec (Classical.choose_spec (step β.val
      (Classical.choose_spec hcond).2.2 (Classical.choose hcond)
      (Classical.choose_spec hcond).2.1))).2.2

/-- A realization of `p₀` over the copy is a point of `P`: a Löwenheim–Skolem hull of size `λ₀`
of the copy and the point is a witnessing section. -/
theorem infra_10_9_point_of_realizes {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) (hinf0 : ℵ₀ ≤ D.lam0)
    (A : PointedModel K D) {x : A.M.carrier} (hrealA : D.realizes A.M A.copy x) :
    InPointSet D A.M A.copy x := by
  classical
  have hMemA : K.Mem A.M := K.strong_mem_cod A.copy A.copy_strong
  have hprodA : D.productCopies A.M A.copy [x] := (D.singleton A.M A.copy x).mpr hrealA
  let gen : Set A.M.carrier := Set.range A.copy ∪ {x}
  have hgen : #gen ≤ D.lam0 := by
    have hrange : #(Set.range A.copy) ≤ D.lam0 := by
      have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
      exact mk_range_le.trans (le_of_eq hmk)
    have hsing : #({x} : Set A.M.carrier) ≤ D.lam0 := by
      rw [mk_singleton]
      exact one_le_aleph0.trans hinf0
    calc #gen ≤ #(Set.range A.copy) + #({x} : Set A.M.carrier) := mk_union_le _ _
      _ ≤ D.lam0 + D.lam0 := add_le_add hrange hsing
      _ = D.lam0 := add_eq_self hinf0
  have hAle : D.lam0 ≤ Model.card A.M := by
    have hmk : #D.M0.carrier = D.lam0 := by simpa [Model.card] using D.card_eq
    have hle : #D.M0.carrier ≤ #A.M.carrier := mk_le_of_injective A.copy.injective
    simpa [Model.card] using (hmk.symm.trans_le hle)
  obtain ⟨A0, i, hA0, hi, hcard0, hcov⟩ :=
    exists_strong_hull_exact_card K D.lam0 hls0 hinf0 A.M hMemA hAle gen hgen
  have hcopyimg : ∀ z, ∃ w, i w = A.copy z :=
    fun z => hcov (A.copy z) (Set.mem_union_left {x} (Set.mem_range_self z))
  obtain ⟨x0, hx0⟩ : ∃ x0, i x0 = x :=
    hcov x (Set.mem_union_right (Set.range A.copy) (Set.mem_singleton x))
  let copy0 := factorEmbedding A.copy i hcopyimg
  have hcopy0 : K.Strong copy0 :=
    strong_factorEmbedding A.copy i A.copy_strong hi hcopyimg
  have hcomp0 : i.comp copy0 = A.copy := factorEmbedding_comp A.copy i hcopyimg
  have hprod0 : D.productCopies A0 copy0 [x0] := by
    have hthere : D.productCopies A.M (i.comp copy0) (List.map i [x0]) := by
      simpa [hcomp0, hx0, List.map_cons, List.map_nil] using hprodA
    exact (hD.map_strong A0 A.M copy0 i [x0] hA0 hMemA hcopy0 hi).mpr hthere
  have hreal0 : D.realizes A0 copy0 x0 := (D.singleton A0 copy0 x0).mp hprod0
  exact ⟨A0, copy0, i, x0, hA0, hcopy0, hi, hcard0, hcomp0, hx0, hreal0⟩

/-- **Tower (Theorem 10.9, last step).** Above a pointed model `N` of size `μ` (a sufficiently
closed level above `λ`) there is a strong copy-preserving extension of size `μ` whose point set
has more than `λ` elements: a continuous chain of length `λ⁺ ≤ μ` realizing `p₀` anew over the
carried copy of `M₀` at every successor step. -/
theorem infra_10_9_tower (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) {lam μ : Cardinal.{u}}
    (hlam : D.lam0 < lam) (hμ : LamClosedLevel K μ) (hlamμ : lam < μ)
    (N : PointedModel K D) (hN : Model.card N.M = μ) :
    ∃ (M : PointedModel K D) (g : Language.Embedding K.τ N.M.carrier M.M.carrier),
      K.Strong g ∧ g.comp N.copy = M.copy ∧ Model.card M.M = μ ∧
      lam < #{x | InPointSet D M.M M.copy x} := by
  classical
  have hinf0 : ℵ₀ ≤ D.lam0 := hD0.1.le
  have hls0 : ls K ≤ D.lam0 := hD0.closedLevel.ls_lt.le
  have hlμ : D.lam0 < μ := hlam.trans hlamμ
  have hlinf : ℵ₀ ≤ lam := hinf0.trans hlam.le
  have hcardT : ∀ s : K.τ.Structure (TCar μ), Model.card (TM K s) = μ := fun s =>
    Cardinal.mk_ord_toType μ
  have hNmem : K.Mem N.M := K.strong_mem_cod N.copy N.copy_strong
  -- the starting stage: `N` transported to the fixed carrier
  let φ0 : N.M.carrier ≃ TCar μ :=
    Classical.choice (Cardinal.eq.1 (hN.trans (Cardinal.mk_ord_toType μ).symm))
  let _ : K.τ.Structure N.M.carrier := N.M.str
  let s0 : K.τ.Structure (TCar μ) := φ0.inducedStructure
  let ψ0 : N.M.carrier ≃[K.τ] (TM K s0).carrier := φ0.inducedStructureEquiv
  have hM0 : K.Mem (TM K s0) := K.iso_closed ⟨ψ0⟩ hNmem
  have hψ0 : K.Strong ψ0.toEmbedding := strong_of_equiv K ψ0 hNmem
  let F0 : Tower109.Stage K D μ := (s0, ⇑(ψ0.toEmbedding.comp N.copy))
  have hF0v : Tower109.Valid F0 :=
    ⟨hM0, ψ0.toEmbedding.comp N.copy, rfl, K.strong_trans _ _ N.copy_strong hψ0⟩
  -- successor stages realize `p₀` over the carried copy, outside the previous stage
  let Good : Ordinal.{u} → Tower109.Stage K D μ → Tower109.Stage K D μ →
      (TCar μ → TCar μ) → Prop := fun _ _ F' e =>
    ∃ b : TCar μ, (∀ y, e y ≠ b) ∧
      ∀ c : Language.Embedding K.τ D.M0.carrier (TM K F'.1).carrier, ⇑c = F'.2 →
        D.realizes (TM K F'.1) c b
  have step : ∀ j, j < (Order.succ lam).ord → ∀ F : Tower109.Stage K D μ, Tower109.Valid F →
      ∃ (F' : Tower109.Stage K D μ) (e : TCar μ → TCar μ),
        Tower109.Valid F' ∧ Tower109.Map F F' e ∧ Good j F F' e := by
    intro j _ F hF
    obtain ⟨hFm, c, hc, hcs⟩ := hF
    obtain ⟨H, g, b, hH, hg, hHc, hout, hreal⟩ :=
      infra_10_6_pB_seed K D hD hD0 μ hμ hlμ (TM K F.1) c hFm hcs (hcardT F.1)
    let φ : H.carrier ≃ TCar μ :=
      Classical.choice (Cardinal.eq.1 (hHc.trans (Cardinal.mk_ord_toType μ).symm))
    let _ : K.τ.Structure H.carrier := H.str
    let sH : K.τ.Structure (TCar μ) := φ.inducedStructure
    let ψ : H.carrier ≃[K.τ] (TM K sH).carrier := φ.inducedStructureEquiv
    have hHm : K.Mem (TM K sH) := K.iso_closed ⟨ψ⟩ hH
    have hψ : K.Strong ψ.toEmbedding := strong_of_equiv K ψ hH
    let G : Language.Embedding K.τ (TM K F.1).carrier (TM K sH).carrier := ψ.toEmbedding.comp g
    have hG : K.Strong G := K.strong_trans _ _ hg hψ
    refine ⟨(sH, ⇑(G.comp c)), ⇑G, ⟨hHm, G.comp c, rfl, K.strong_trans _ _ hcs hG⟩,
      ⟨⟨G, rfl, hG⟩, ?_⟩, ψ b, ?_, ?_⟩
    · rw [← hc]; rfl
    · intro y hy
      exact hout y (ψ.injective hy)
    · intro c' hc'
      have hcc : c' = ψ.toEmbedding.comp (g.comp c) := DFunLike.coe_injective hc'
      subst hcc
      exact (D.realizes_strong hD (g.comp c) ψ.toEmbedding hH hHm (K.strong_trans _ _ hcs hg)
        hψ b).mpr hreal
  -- the chain of length `λ⁺ ≤ μ`
  let δ : Ordinal.{u} := (Order.succ lam).ord
  have hδμ : δ ≤ μ.ord := Cardinal.ord_le_ord.2 (Order.succ_le_of_lt hlamμ)
  have hδlim : Order.IsSuccLimit δ :=
    Cardinal.isSuccLimit_ord (hlinf.trans (Order.le_succ lam))
  have h0δ : (0 : Ordinal) < δ := hδlim.bot_lt
  obtain ⟨F, e, hF0, hV, hMap, hcomp, hGood⟩ :=
    infra_10_9_tower_chain K D hμ δ hδμ F0 hF0v Good step
  have hm0 := hMap 0 δ h0δ le_rfl
  rw [hF0] at hm0
  obtain ⟨⟨E, hE, hEs⟩, hdec0⟩ := hm0
  let Gm : Language.Embedding K.τ N.M.carrier (TM K (F δ).1).carrier := E.comp ψ0.toEmbedding
  have hGs : K.Strong Gm := K.strong_trans _ _ hψ0 hEs
  have hVδ := hV δ le_rfl
  let M : PointedModel K D :=
    { M := TM K (F δ).1
      copy := Gm.comp N.copy
      copy_strong := K.strong_trans _ _ N.copy_strong hGs
      hasDiagram := D.Delta_strong N.M _ N.copy Gm hNmem hVδ.1 hGs N.hasDiagram }
  refine ⟨M, Gm, hGs, rfl, hcardT _, ?_⟩
  choose b hbout hbreal using hGood
  -- the new realizations survive as points of the top stage
  have hpt : ∀ j (hj : j < δ), InPointSet D M.M M.copy (e (j + 1) δ (b j hj)) := by
    intro j hj
    have hj1 : j + 1 < δ := hδlim.add_one_lt hj
    obtain ⟨⟨E', hE', hE's⟩, hdec⟩ := hMap (j + 1) δ hj1 le_rfl
    obtain ⟨hVm, c, hc, hcs⟩ := hV (j + 1) hj1.le
    have hr' := (D.realizes_strong hD c E' hVm hVδ.1 hcs hE's (b j hj)).mpr (hbreal j hj c hc)
    have hcopyeq : E'.comp c = M.copy := by
      apply DFunLike.coe_injective
      change ⇑E' ∘ ⇑c = ⇑E ∘ ⇑(ψ0.toEmbedding.comp N.copy)
      rw [hE', hc]
      refine hdec.trans (hdec0.symm.trans ?_)
      rw [hE]
      rfl
    rw [hcopyeq, hE'] at hr'
    exact infra_10_9_point_of_realizes hD hls0 hinf0 M hr'
  -- distinct stages give distinct points
  have hinj : ∀ j k (hj : j < δ) (hk : k < δ), j < k →
      e (j + 1) δ (b j hj) ≠ e (k + 1) δ (b k hk) := by
    intro j k hj hk hjk heq
    have hk1 : k + 1 < δ := hδlim.add_one_lt hk
    have hjk' : j + 1 ≤ k := Order.add_one_le_of_lt hjk
    have hjk1 : j + 1 < k + 1 := Order.lt_add_one_iff.2 hjk'
    rw [← hcomp (j + 1) (k + 1) δ hjk1 hk1 le_rfl] at heq
    have heq' := Chain102.SR.injective (hMap (k + 1) δ hk1 le_rfl).1 heq
    rcases hjk'.lt_or_eq with hlt | hEq
    · refine hbout k hk (e (j + 1) k (b j hj)) ?_
      rw [hcomp _ _ _ hlt (Order.lt_add_one_iff.2 le_rfl) hk1.le]
      exact heq'
    · refine hbout k hk (b j hj) ?_
      rw [hEq] at heq'
      exact heq'
  let f : δ.ToType → {x | InPointSet D M.M M.copy x} := fun t =>
    ⟨e (Ordinal.typein (α := δ.ToType) (· < ·) t + 1) δ (b _ (Ordinal.typein_lt_self t)),
      hpt _ _⟩
  have hf : Function.Injective f := by
    intro t t' htt
    have hv := congrArg Subtype.val htt
    by_contra hne
    have hne' : Ordinal.typein (α := δ.ToType) (· < ·) t ≠
        Ordinal.typein (α := δ.ToType) (· < ·) t' := fun h =>
      hne ((Ordinal.typein_inj _).1 h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hinj _ _ _ _ h hv
    · exact hinj _ _ _ _ h hv.symm
  have hle := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact (Order.lt_succ lam).trans_le hle

end
end AEC
