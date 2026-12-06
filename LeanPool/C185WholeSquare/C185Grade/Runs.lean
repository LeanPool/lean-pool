/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Interface.Ternary

public import LeanPool.C185WholeSquare.C185Grade.Signs

/-!
# Runs in grade
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square
namespace C185Grade

/-- The word strictly to the left of edge `e`. -/
def leftPart {m} (a : Cell m) (e : Fin m) : Cell e.val := fun k => a ⟨k.val,
  C185Ternary.leftBound e k⟩
/-- The word strictly to the right of edge `e`. -/
def rightPart {m} (a : Cell m) (e : Fin m) : Cell (m-e.val-1) := fun k => a ⟨e.val+1+k.val,
  C185Ternary.rightBound e k⟩

private def cutMap {m} (e : Fin m) : Fin (e.val+1) ⊕ Fin (m-e.val-1+1) → Fin (m+1) :=
  Sum.elim (fun k => ⟨k.val,by have := k.isLt; omega⟩) (fun k => ⟨e.val+1+k.val,
    by have := k.isLt; omega⟩)
private theorem cut_inj {m} (e : Fin m) : Function.Injective (cutMap e) := by
  rintro (a|a) (b|b) h <;> have k := congrArg Fin.val h
  · exact congrArg Sum.inl (Fin.ext k)
  · change a.val=e.val+1+b.val at k; have := a.isLt; omega
  · change e.val+1+a.val=b.val at k; have := b.isLt; omega
  · apply congrArg Sum.inr; apply Fin.ext; change e.val+1+a.val=e.val+1+b.val at k; omega

private theorem test_iff {m : ℕ} (a : Cell m) (s : ℝ) (x : Fin (m + 1) → ℝ) :
    x ∈ cone (arrows a) s ↔ ∀ e : Fin m, (a e=1 → x e.castSucc < s*x e.succ) ∧
      (a e=2 → x e.succ < s*x e.castSucc) := by
  constructor
  · intro h e; exact ⟨fun k => h _ _ ⟨e,.inl ⟨k,rfl,rfl⟩⟩,fun k => h _ _ ⟨e,.inr ⟨k,rfl,rfl⟩⟩⟩
  · intro h i j ⟨e,g⟩; rcases g with ⟨k,rfl,rfl⟩|⟨k,rfl,rfl⟩
    · exact (h e).1 k
    · exact (h e).2 k

/-- A wildcard, which is not a required zero, splits the *actual* iid vertex sets. -/
theorem gap_factor {m : ℕ} (a : Cell m) (e : Fin m) (he : a e = 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    raw (arrows a) μ s = raw (arrows (leftPart a e)) μ s * raw (arrows (rightPart a e)) μ s := by
  let f := fun (x : Fin (m+1) → ℝ) => (fun k => x (cutMap e (.inl k)),
    fun k => x (cutMap e (.inr k)))
  have pres : MeasurePreserving f (oneBlock m μ)
      ((oneBlock e.val μ).prod (oneBlock (m-e.val-1) μ)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin (e.val+1) ⊕ Fin (m-e.val-1+1) => μ)).comp
      (sampled_pi μ _ (cut_inj e))
  let U := cone (arrows (leftPart a e)) s
  let V := cone (arrows (rightPart a e)) s
  have eq : cone (arrows a) s = f ⁻¹' (U ×ˢ V) := by
    ext x; change (_ ↔ _ ∧ _)
    simp only [U,V,test_iff]
    constructor
    · intro h; exact ⟨fun k => h ⟨k.val,by omega⟩,fun k => h ⟨e.val+1+k.val,by omega⟩⟩
    · rintro ⟨hl,hr⟩ k
      rcases lt_trichotomy k.val e.val with l|g|r
      · exact hl ⟨k.val,l⟩
      · have eq := Fin.ext g; subst k; simp [he]
      · let z : Fin (m-e.val-1) := ⟨k.val-e.val-1,by omega⟩
        have hz : k = ⟨e.val+1+z.val,by have := z.isLt; omega⟩ := Fin.ext (by dsimp [z]; omega)
        rw [hz]; exact hr z
  unfold raw; rw [eq,pres.measureReal_preimage ((meas_cone_public _ _).prod (meas_cone_public _
    _)).nullMeasurableSet,
    measureReal_prod_prod]

/-- Connected subcritical population moments alone suffice. -/
def RunsMatch (μ ν : Measure ℝ) (c b : ℝ) := ∀ m (a : Cell m), (∀ i,
  a i≠0) → Matched (arrows a) μ ν c b

theorem matched_run_products {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t)
    (M : RunsMatch μ ν c b) : ∀ m (a : Cell m),
      Fourth r t (fun s => raw (arrows a) μ s - raw (arrows a) ν s) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a
    by_cases h : ∀ i, a i≠0
    · exact matched_arrows _ H K (M _ a h)
    · push Not at h; obtain ⟨e,he⟩ := h
      have re : m-e.val-1<m := by have := e.isLt; omega
      obtain ⟨A,hA,l⟩ := ih _ e.isLt (leftPart a e)
      obtain ⟨B,hB,r'⟩ := ih _ re (rightPart a e)
      refine ⟨A+B,by positivity,?_⟩
      intro s hs h1 hr ht
      let L := arrows (leftPart a e)
      let R := arrows (rightPart a e)
      dsimp only; rw [gap_factor a e he μ,gap_factor a e he ν]
      change |raw L μ s*raw R μ s-raw L ν s*raw R ν s| ≤ _
      rw [show raw L μ s*raw R μ s-raw L ν s*raw R ν s =
        (raw L μ s-raw L ν s)*raw R μ s + raw L ν s*(raw R μ s-raw R ν s) by ring,add_mul]
      have bd {i : Type} [Fintype i] (S : i→i→Prop) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          |raw S ρ s| ≤ 1 := by
        rw [abs_of_nonneg (show 0≤raw S ρ s from measureReal_nonneg)]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      apply (abs_add_le ..).trans; rw [abs_mul,abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (bd R μ)).trans (l s hs h1 hr ht))
        ((mul_le_of_le_one_left (abs_nonneg _) (bd L ν)).trans (r' s hs h1 hr ht))
end C185Grade
