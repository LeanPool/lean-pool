/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Infra86Diagram
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPairScheme

/-! # Infra86 working -/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
  {W : WorkingScheme K S} {P : StationaryPrescription K S W}
  {DD : DistinguishedData W} {source : Infra84TailData W P DD}
  {R T : Set Cardinal.{u}} (ready : Infra86Ready W P source R T)
  (hR : EligibleSubclass W.eligible R) (hW : IsWorkingPackage W)
  (harr : Section8Arrows W DD) (hiso : P.CommutesWithIso)

/-- The scheme with one canonical marked pair at each selected level. -/
noncomputable def Infra86Ready.workingScheme : WorkingScheme K S.doubled where
  eligible := T
  eligible_unbounded := ready.subclass.2.1
  eligible_infinite := fun μ hμ => W.eligible_infinite μ (hR.1 (ready.subclass.1 hμ))
  Object := fun _ _ => PUnit.{u + 1}
  asSystem := fun hμ _ => (ready.canonicalPair hR hμ).asDoubled
  vertex_card := by
    intro μ hμ _ v
    cases v with
    | inl v =>
      exact (W.vertex_card _ _ v).trans (ready.canonicalPair_level hR hμ)
    | inr v =>
      exact (W.vertex_card _ _ v).trans (ready.canonicalPair_level hR hμ)
  template := source.source.data.F
  permitted := fun _ _ f => MarkedPair.doubledPermitted f
  IsStructIso := fun _ _ f => MarkedPair.doubledPermitted f ∧
    ∀ v, Function.Bijective (f.onVertex v)
  isStructIso_bijective := fun _ _ _ h => h.2
  isStructIso_refl := by
    intro μ hμ X
    exact ⟨MarkedPair.doubledPermitted_refl _, fun _ => Function.bijective_id⟩
  structural_iso := fun _ _ _ h => h.1
  comp := fun f g hf hg => MarkedPair.doubledPermitted_comp hf hg
  coherent := fun xy xz yz hxz hyz h => MarkedPair.doubledPermitted_coherent xy xz yz hxz hyz h
  DiagramEq := fun {α μ ν} {hμ hν} _ _ xs ys =>
    ready.diagramEq hR hW harr hiso hμ hν xs ys
  diagram_refl := fun {α μ} {hμ} _ xs => ready.diagramEq_refl hR hW harr hiso hμ xs
  diagram_symm := fun {α μ ν} {hμ hν} _ _ xs ys h =>
    ready.diagramEq_symm hR hW harr hiso hμ hν xs ys h
  diagram_trans := fun {α μ ν ρ} {hμ hν hρ} _ _ _ xs ys zs hxy hyz =>
    ready.diagramEq_trans hR hW harr hiso hμ hν hρ xs ys zs hxy hyz
  diagram_empty := fun {μ ν} {hμ hν} _ _ => ready.diagramEq_empty hR hW harr hiso hμ hν
  diagram_preserved := by
    intro α μ ν hμ hν X Y f hf xs hαμ hαν
    obtain ⟨a, rfl⟩ := hf
    exact ready.diagramEq_preserved hR hW harr hiso hμ hν a xs hαμ hαν
  diagram_reindex := fun {α β μ ν} {hμ hν} _ _ e xs ys =>
    ready.diagramEq_reindex hR hW harr hiso hμ hν e xs ys
  diagram_restrict := fun {α β μ ν} {hμ hν} _ _ xs ys xs' ys' h =>
    ready.diagramEq_restrict hR hW harr hiso hμ hν xs ys xs' ys' h
  diagram_iso := by
    intro α μ hμ X Y xs ys hα
    rw [ready.diagramEq_iff_orbit hR hW harr hiso hμ xs ys hα,
      doubledPairOrbitEq_iff_iso]
    constructor
    · rintro ⟨f, hX, hY, hmatch⟩
      refine ⟨f.asDoubled, ⟨⟨f, rfl⟩, ?_⟩, fun i => (hmatch i).symm⟩
      intro v
      cases v with
      | inl v => exact hX v
      | inr v => exact hY v
    · rintro ⟨f, ⟨⟨a, rfl⟩, hbij⟩, hmatch⟩
      refine ⟨a, fun v => hbij (Sum.inl v), fun v => hbij (Sum.inr v), ?_⟩
      exact fun i => (hmatch i).symm
  diagram_count_bound := by
    intro α
    obtain ⟨B, hB⟩ := ready.diagram_count_bound hR hW harr hiso α
    refine ⟨B, ?_⟩
    intro ι μ hμ X xs hα hdistinct
    exact hB μ hμ xs hα hdistinct

/-- The canonical scheme presents exactly the marked pairs and their arrows. -/
noncomputable def Infra86Ready.markedScheme : MarkedPairScheme W P where
  componentwiseIso := fun _ _ _ => Iff.rfl
  scheme := ready.workingScheme hR hW harr hiso
  pres := fun {μ} {hμ} _ => ready.canonicalPair hR hμ
  pres_level := fun {μ} {hμ} _ => ready.canonicalPair_level hR hμ
  isoX := fun {μ} {hμ} _ v =>
    Language.Equiv.refl K.τ ((W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).X).obj v).carrier
  isoY := fun {μ} {hμ} _ v =>
    Language.Equiv.refl K.τ ((W.asSystem (ready.canonicalPair hR hμ).hμ
      (ready.canonicalPair hR hμ).Y).obj v).carrier
  isoX_edge := by intros; rfl
  isoY_edge := by intros; rfl
  isoIncl := fun _ _ _ => rfl
  covers := by
    intro M hM
    obtain ⟨a, hX, hY⟩ := ready.canonicalPair_covers hR M hM
    exact ⟨PUnit.unit, a, hX, hY⟩
  permitted_iff := by
    intro μ ν hμ hν X Y f
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro ⟨a, hX, hY⟩
      refine ⟨a, ?_⟩
      apply SystemArrow.ext
      intro v
      cases v with
      | inl v =>
        ext x
        exact hX v x
      | inr v =>
        ext x
        exact hY v x

theorem Infra86Ready.hasMixedDownward :
    HasMixedDownward (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ ν hμ hν X ι occ hle hsize
  obtain ⟨N, m, hlevel, hcover⟩ :=
    ready.small_cover_doubled (hR.1 (ready.subclass.1 hν)) (ready.canonicalPair hR hμ)
      hν (by rw [ready.canonicalPair_level hR hμ]; exact hμ)
      (by rw [ready.canonicalPair_level hR hμ]; exact hle) occ hsize
  subst ν
  obtain ⟨a, haX, haY⟩ := ready.canonicalPair_covers hR N hν
  let f := infra82MarkedCompGeneral (a.inverse haX haY) m
  refine ⟨PUnit.unit, f.asDoubled, ⟨f, rfl⟩, ?_⟩
  intro i
  obtain ⟨y, hy⟩ := hcover i
  refine ⟨a.asDoubled.mapOcc y, ?_⟩
  change occ i = f.asDoubled.mapOcc (a.asDoubled.mapOcc y)
  rw [MarkedArrow.asDoubled_comp, SystemArrow.mapOcc_comp]
  rw [a.inverse_mapOcc_left haX haY, hy]

theorem Infra86Ready.isSaturated :
    IsSaturated (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ ν hμ hν α β X Y xs base ext hα hβ hext hdiag
  have hsum : #(α ⊕ β) < μ := by
    rw [mk_sum, lift_id, lift_id]
    exact Cardinal.add_lt_of_lt (W.eligible_infinite μ (hR.1 (ready.subclass.1 hμ))) hα hβ
  obtain ⟨τ, hbound, hτ⟩ := ready.subclass.2.1 (μ ⊔ ν)
  have hμτ : μ ≤ τ := le_sup_left.trans hbound
  have hντ : ν ≤ τ := le_sup_right.trans hbound
  let g := (ready.canonicalArrow hR hW harr hiso hν hτ hντ).asDoubled
  let ext' : α ⊕ β → Occurrence K S.doubled (ready.canonicalPair hR hτ).asDoubled :=
    fun i => g.mapOcc (ext i)
  obtain ⟨zs, hzs⟩ := ready.diagramEq_represented hR hW harr hiso hτ hμ ext'
    (hsum.trans_le hμτ) hsum
  have hleft : ready.diagramEq hR hW harr hiso hτ hμ
      (fun i => ext' (Sum.inl i)) (fun i => zs (Sum.inl i)) := by
    apply (ready.diagramEq_restrict hR hW harr hiso hτ hμ
      (fun i => ext' (Sum.inl i)) (fun i => zs (Sum.inl i))
      (fun i => ext' (Sum.inr i)) (fun i => zs (Sum.inr i)) ?_).1
    convert hzs using 1 <;> funext i <;> cases i <;> rfl
  have hbase : ready.diagramEq hR hW harr hiso hμ hμ xs (fun i => zs (Sum.inl i)) := by
    have hlift := ready.diagramEq_canonical_lift hR hW harr hiso hν hτ hντ base
    have hlift' : ready.diagramEq hR hW harr hiso hν hτ base
        (fun i => ext' (Sum.inl i)) := by
      convert hlift using 1
      funext i
      exact congrArg g.mapOcc (hext i)
    exact ready.diagramEq_trans hR hW harr hiso hμ hτ hμ xs
      (fun i => ext' (Sum.inl i)) (fun i => zs (Sum.inl i))
      (ready.diagramEq_trans hR hW harr hiso hμ hν hτ xs base
        (fun i => ext' (Sum.inl i)) hdiag hlift') hleft
  have horb := (ready.diagramEq_iff_orbit hR hW harr hiso hμ xs
    (fun i => zs (Sum.inl i)) hα).mp hbase
  obtain ⟨f, _, _, hf⟩ := (doubledPairOrbitEq_iff_iso _ _ _ _).mp horb
  refine ⟨PUnit.unit, f.asDoubled, zs, ⟨f, rfl⟩, ?_, ?_⟩
  · intro i
    exact (hf i).symm
  · have hlift := ready.diagramEq_canonical_lift hR hW harr hiso hν hτ hντ ext
    exact ready.diagramEq_trans hR hW harr hiso hμ hτ hν zs ext' ext
      (ready.diagramEq_symm hR hW harr hiso hτ hμ ext' zs hzs)
      (ready.diagramEq_symm hR hW harr hiso hν hτ ext ext' hlift)

theorem Infra86Ready.hasChainUnions :
    HasChainUnions (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ hμ I _ _ obj le hle hid hcomp hsize
  let M := ready.canonicalPair hR hμ
  let step : ∀ i j, i ≤ j → MarkedArrow K S W P M M :=
    fun i j h => Classical.choose (hle i j h)
  have hstep : ∀ i j h, (step i j h).asDoubled = le i j h :=
    fun i j h => Classical.choose_spec (hle i j h)
  let C : MarkedChain85 W P μ I := {
    pair := fun _ => M
    level := fun _ => ready.canonicalPair_level hR hμ
    step := step
    id := by
      intro i
      constructor <;> apply SystemArrow.ext <;> intro v
      · exact congrArg (fun f => f.onVertex (Sum.inl v)) ((hstep i i le_rfl).trans (hid i))
      · exact congrArg (fun f => f.onVertex (Sum.inr v)) ((hstep i i le_rfl).trans (hid i))
    comp := by
      intro i j k hij hjk
      have h := (congrArg₂ SystemArrow.comp (hstep i j hij) (hstep j k hjk)).trans
        ((hcomp i j k hij hjk).trans (hstep i k (hij.trans hjk)).symm)
      constructor <;> apply SystemArrow.ext <;> intro v
      · exact congrArg (fun f => f.onVertex (Sum.inl v)) h
      · exact congrArg (fun f => f.onVertex (Sum.inr v)) h
    sizeX := by
      intro v
      obtain ⟨A, hA, hcover⟩ := hsize (Sum.inl v)
      refine ⟨A, hA, ?_⟩
      intro i x
      obtain ⟨p, hp, k, hik, hpk, heq⟩ := hcover i x
      refine ⟨p, hp, k, hik, hpk, ?_⟩
      rw [← hstep, ← hstep] at heq
      exact heq
    sizeY := by
      intro v
      obtain ⟨A, hA, hcover⟩ := hsize (Sum.inr v)
      refine ⟨A, hA, ?_⟩
      intro i x
      obtain ⟨p, hp, k, hik, hpk, heq⟩ := hcover i x
      refine ⟨p, hp, k, hik, hpk, ?_⟩
      rw [← hstep, ← hstep] at heq
      exact heq
  }
  obtain ⟨U, hU, legs, hlegs, hcovX, hcovY, hfac⟩ := ready.unions μ hμ I C
  have hUT : U.μ ∈ T := hU.symm ▸ hμ
  obtain ⟨a, haX, haY⟩ := ready.canonicalPair_covers hR U hUT
  subst μ
  refine ⟨PUnit.unit, (fun i => (infra82MarkedCompGeneral (legs i) a).asDoubled),
    (fun i => ⟨_, rfl⟩), ?_, ?_, ?_⟩
  · intro i j hij
    apply SystemArrow.ext
    intro v
    cases v with
    | inl v =>
      have h := congrArg (fun f => f.onVertex v) (hlegs i j hij).1
      ext x
      change a.onX.onVertex v ((legs j).onX.onVertex v
        ((le i j hij).onVertex (Sum.inl v) x)) =
          a.onX.onVertex v ((legs i).onX.onVertex v x)
      rw [← hstep i j hij]
      exact congrArg (a.onX.onVertex v) (DFunLike.congr_fun h x)
    | inr v =>
      have h := congrArg (fun f => f.onVertex v) (hlegs i j hij).2
      ext x
      change a.onY.onVertex v ((legs j).onY.onVertex v
        ((le i j hij).onVertex (Sum.inr v) x)) =
          a.onY.onVertex v ((legs i).onY.onVertex v x)
      rw [← hstep i j hij]
      exact congrArg (a.onY.onVertex v) (DFunLike.congr_fun h x)
  · intro v x
    cases v with
    | inl v =>
      obtain ⟨y, rfl⟩ := (haX v).surjective x
      obtain ⟨i, z, rfl⟩ := hcovX v y
      exact ⟨i, z, rfl⟩
    | inr v =>
      obtain ⟨y, rfl⟩ := (haY v).surjective x
      obtain ⟨i, z, rfl⟩ := hcovY v y
      exact ⟨i, z, rfl⟩
  · intro ν hν Z toZ htoZ hcompat hμν
    let b : ∀ i, MarkedArrow K S W P M (ready.canonicalPair hR hν) :=
      fun i => Classical.choose (htoZ i)
    have hb : ∀ i, (b i).asDoubled = toZ i := fun i => Classical.choose_spec (htoZ i)
    have hbcomp : ∀ i j (h : i ≤ j),
        SystemArrow.comp (C.step i j h).onX (b j).onX = (b i).onX ∧
        SystemArrow.comp (C.step i j h).onY (b j).onY = (b i).onY := by
      intro i j h
      have hc := (congrArg₂ SystemArrow.comp (hstep i j h) (hb j)).trans
        ((hcompat i j h).trans (hb i).symm)
      constructor <;> apply SystemArrow.ext <;> intro v
      · exact congrArg (fun f => f.onVertex (Sum.inl v)) hc
      · exact congrArg (fun f => f.onVertex (Sum.inr v)) hc
    obtain ⟨q, hq⟩ := hfac (ready.canonicalPair hR hν) (ready.canonicalPair hR hν).hμ
      (by rw [ready.canonicalPair_level hR hν]; exact hμν) b hbcomp
    let z := infra82MarkedCompGeneral (a.inverse haX haY) q
    refine ⟨z.asDoubled, ⟨z, rfl⟩, ?_⟩
    intro i
    apply SystemArrow.ext
    intro v
    cases v with
    | inl v =>
      ext x
      have heq := DFunLike.congr_fun (congrArg (fun f => f.onVertex v) (hq i).1) x
      change q.onX.onVertex v ((a.inverse haX haY).onX.onVertex v
        (a.onX.onVertex v ((legs i).onX.onVertex v x))) =
        (toZ i).onVertex (Sum.inl v) x
      exact (congrArg (q.onX.onVertex v) (infra_79s_invArrow_left a.onX haX v _)).trans
        (heq.trans (DFunLike.congr_fun (congrArg (fun f => f.onVertex (Sum.inl v)) (hb i)) x))
    | inr v =>
      ext x
      have heq := DFunLike.congr_fun (congrArg (fun f => f.onVertex v) (hq i).2) x
      change q.onY.onVertex v ((a.inverse haX haY).onY.onVertex v
        (a.onY.onVertex v ((legs i).onY.onVertex v x))) =
        (toZ i).onVertex (Sum.inr v) x
      exact (congrArg (q.onY.onVertex v) (infra_79s_invArrow_left a.onY haY v _)).trans
        (heq.trans (DFunLike.congr_fun (congrArg (fun f => f.onVertex (Sum.inr v)) (hb i)) x))

/-- Exhausting a doubled system by bounded orbit matches exhausts either component. -/
theorem MarkedPair.exhaust_component
    (M : MarkedPair K S W P) (hW : IsWorkingPackage W)
    (B : W.Object M.μ M.hμ)
    (embed : Occurrence K S (W.asSystem M.hμ B) → Occurrence K S.doubled M.asDoubled)
    (hembed : Function.Injective embed)
    (f : SystemArrow K S.doubled M.asDoubled M.asDoubled)
    (partf : SystemArrow K S (W.asSystem M.hμ B) (W.asSystem M.hμ B))
    (part : MarkedArrow K S W P M M →
      SystemArrow K S (W.asSystem M.hμ B) (W.asSystem M.hμ B))
    (hpart : ∀ a, W.permitted (X := B) (Y := B) (part a))
    (hfembed : ∀ x, f.mapOcc (embed x) = embed (partf.mapOcc x))
    (haembed : ∀ a x, a.asDoubled.mapOcc (embed x) = embed ((part a).mapOcc x))
    {α : ℕ → Type u} (xs : ∀ n, α n → Occurrence K S.doubled M.asDoubled)
    (hα : ∀ n, #(α n) < M.μ)
    (hmono : ∀ n, ∃ e : α n → α (n + 1), ∀ i, xs (n + 1) (e i) = xs n i)
    (hcov : ∀ x, ∃ n i, xs n i = x)
    (hmatch : ∀ n, ∃ a : MarkedArrow K S W P M M,
      ∀ i, a.asDoubled.mapOcc (xs n i) = f.mapOcc (xs n i)) :
    W.permitted (X := B) (Y := B) partf := by
  classical
  let idx (n : ℕ) := {i : α n // ∃ x, xs n i = embed x}
  let entries (n : ℕ) (i : idx n) : Occurrence K S (W.asSystem M.hμ B) :=
    Classical.choose i.property
  have hentry : ∀ n (i : idx n), xs n i.val = embed (entries n i) :=
    fun _ i => Classical.choose_spec i.property
  apply hW.2.2.2.1.exhaustion B B partf entries
  · intro n
    exact (mk_subtype_le _).trans_lt (hα n)
  · intro n
    obtain ⟨e, he⟩ := hmono n
    refine ⟨fun i => ⟨e i.val, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := i.property
      exact ⟨x, (he i.val).trans hx⟩
    · intro i
      apply hembed
      rw [← hentry, ← hentry, he]
  · intro x
    obtain ⟨n, i, hi⟩ := hcov (embed x)
    let j : idx n := ⟨i, x, hi⟩
    refine ⟨n, j, hembed ?_⟩
    exact (hentry n j).symm.trans hi
  · intro n
    obtain ⟨a, ha⟩ := hmatch n
    have hd := W.diagram_preserved B B (part a) (hpart a) (entries n)
      ((mk_subtype_le _).trans_lt (hα n)) ((mk_subtype_le _).trans_lt (hα n))
    have heq : ∀ i : idx n, (part a).mapOcc (entries n i) = partf.mapOcc (entries n i) := by
      intro i
      apply hembed
      rw [← haembed, ← hfembed, ← hentry, ha]
    convert hd using 1
    funext i
    exact (heq i).symm

theorem Infra86Ready.satisfiesExhaustion :
    SatisfiesExhaustion (ready.workingScheme hR hW harr hiso) := by
  classical
  constructor
  intro μ hμ X Y f α xs hα hmono hcov hdiag
  let M := ready.canonicalPair hR hμ
  let inX : Occurrence K S (W.asSystem M.hμ M.X) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inl x.1, x.2⟩
  let inY : Occurrence K S (W.asSystem M.hμ M.Y) → Occurrence K S.doubled M.asDoubled :=
    fun x => ⟨Sum.inr x.1, x.2⟩
  have hinX : Function.Injective inX := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  have hinY : Function.Injective inY := by
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    cases h
    rfl
  have hαM : ∀ n, #(α n) < M.μ := by
    intro n
    rw [ready.canonicalPair_level hR hμ]
    exact hα n
  have hmatch : ∀ n, ∃ a : MarkedArrow K S W P M M,
      ∀ i, a.asDoubled.mapOcc (xs n i) = f.mapOcc (xs n i) := by
    intro n
    have horb := (ready.diagramEq_iff_orbit hR hW harr hiso hμ (xs n)
      (fun i => f.mapOcc (xs n i)) (hα n)).mp (hdiag n)
    obtain ⟨a, _, _, ha⟩ := (doubledPairOrbitEq_iff_iso _ _ _ _).mp horb
    exact ⟨a, ha⟩
  have hX : W.permitted (X := M.X) (Y := M.X) (MarkedPair.lowerArrow f) :=
    M.exhaust_component hW M.X inX hinX f (MarkedPair.lowerArrow f) (fun a => a.onX)
      (fun a => a.onX_arrow) (fun _ => rfl) (fun _ _ => rfl) xs hαM hmono hcov hmatch
  have hY : W.permitted (X := M.Y) (Y := M.Y) (MarkedPair.upperArrow f) :=
    M.exhaust_component hW M.Y inY hinY f (MarkedPair.upperArrow f) (fun a => a.onY)
      (fun a => a.onY_arrow) (fun _ => rfl) (fun _ _ => rfl) xs hαM hmono hcov hmatch
  have hgrow : ∀ n k, n ≤ k → ∀ i : α n, ∃ j : α k, xs k j = xs n i := by
    intro n k h
    induction h with
    | refl => exact fun i => ⟨i, rfl⟩
    | @step k h ih =>
      intro i
      obtain ⟨j, hj⟩ := ih i
      obtain ⟨e, he⟩ := hmono k
      exact ⟨e j, (he j).trans hj⟩
  have : Finite M.bIdx := Finite.of_equiv _ (M.realEq.trans (P.arity _ _)).symm
  let : Fintype M.bIdx := Fintype.ofFinite _
  let first (i : M.bIdx) := Classical.choose (hcov (inY (M.b i)))
  let firstIdx (i : M.bIdx) := Classical.choose (Classical.choose_spec (hcov (inY (M.b i))))
  have hfirst : ∀ i, xs (first i) (firstIdx i) = inY (M.b i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hcov (inY (M.b i))))
  let n := Finset.univ.sup first
  have hle : ∀ i, first i ≤ n := fun i => Finset.le_sup (Finset.mem_univ i)
  let markIdx (i : M.bIdx) := Classical.choose (hgrow (first i) n (hle i) (firstIdx i))
  have hmarkIdx : ∀ i, xs n (markIdx i) = inY (M.b i) := fun i =>
    (Classical.choose_spec (hgrow (first i) n (hle i) (firstIdx i))).trans (hfirst i)
  obtain ⟨a, ha⟩ := hmatch n
  have hmarks : ∀ i, (MarkedPair.upperArrow f).mapOcc (M.b i) = M.b (a.markMap i) := by
    intro i
    apply hinY
    have h := ha (markIdx i)
    rw [hmarkIdx] at h
    have hamark : a.onY.mapOcc (M.b i) = M.b (a.markMap i) := a.preserves_mark i
    change f.mapOcc (inY (M.b i)) = inY (M.b (a.markMap i))
    exact h.symm.trans (congrArg inY hamark)
  exact ⟨MarkedPair.markedArrow f hX hY a.markMap hmarks,
    MarkedPair.markedArrow_asDoubled f hX hY a.markMap hmarks⟩

end
end AEC
