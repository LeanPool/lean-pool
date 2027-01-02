/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Ink.Page
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Positive.Signature

/-!
# Page assertions and positive diagrams

* `Test`: directed gap, lattice/operation equalities, pressure with
  nonnegative pens, spectator bound.
* `Pass`: transfer of all assertions.
* `PageCompactness` service and `theory`: consistency by realizability.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter

variable {X Y Z : Type 1} {W V : Coh}

/-- Page assertions: gaps, lattice and map equalities on marked cuts, pressure bounds and spectator
bounds. -/
inductive Test (X : Type 1)
  | gap (x : Host X) (a b : Label X) (r : ℝ)
  | sup (x : Host X) (a b c : Label X)
  | inf (x : Host X) (a b c : Label X)
  | map (w : Cord X) (a b : Label X)
  | comap (w : Cord X) (a b : Label X)
  | right (x y : Host X) (a b : Label X)
  | pressure (x : Host X) {n : ℕ} (w : Fin n → ℝ) (K : Fin n → Label X) (t r : ℝ)
  | spect (x y : Host X) (a : Label X) {n : ℕ} (K K' : Fin n → Label X) (r : ℝ)

/-- Renaming of the letters occurring in a page assertion along `f`. -/
def changeNames (f : X → Y) : Test X → Test Y
  | .gap x a b r => .gap (rename f x) (label f a) (label f b) r
  | .sup x a b c => .sup (rename f x) (label f a) (label f b) (label f c)
  | .inf x a b c => .inf (rename f x) (label f a) (label f b) (label f c)
  | .map w a b => .map (cord f w) (label f a) (label f b)
  | .comap w a b => .comap (cord f w) (label f a) (label f b)
  | .right x y a b => .right (rename f x) (rename f y) (label f a) (label f b)
  | .pressure x w K t r => .pressure (rename f x) w (label f ∘ K) t r
  | .spect x y a K K' r =>
      .spect (rename f x) (rename f y) (label f a) (label f ∘ K) (label f ∘ K') r

lemma rename_fin (x : Host X) :
    ∀ᶠ s : Finset X in atTop, ∀ {Y : Type 1} {f g : X → Y}, Set.EqOn f g s →
      rename f x = rename g x := by
  classical
  obtain ⟨t,h⟩ := x.rename_support
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs Y f g e
  exact h (fun i hi => Prod.ext (e (hs (Finset.mem_image_of_mem _ hi))) rfl)

lemma cord_fin (w : Cord X) :
    ∀ᶠ s : Finset X in atTop, ∀ {Y : Type 1} {f g : X → Y}, Set.EqOn f g s →
      cord f w = cord g w := by
  classical
  obtain ⟨t,h⟩ := w.val.rename_support
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs Y f g e
  exact Subtype.ext (h (fun i hi => Prod.ext (e (hs (Finset.mem_image_of_mem _ hi))) rfl))

lemma label_fin (a : Label X) :
    ∀ᶠ s : Finset X in atTop, ∀ {Y : Type 1} {f g : X → Y}, Set.EqOn f g s →
      label f a = label g a := by
  cases a with
  | top | bot => exact .of_forall fun _ _ _ _ _ => rfl
  | slot i b =>
    filter_upwards [eventually_ge_atTop ({i} : Finset X)] with s hs Y f g e
    simp [label, e (hs (Finset.mem_singleton_self _))]

lemma changeNames_fin (d : Test X) :
    ∀ᶠ s : Finset X in atTop, ∀ {Y : Type 1} (f g : X → Y), Set.EqOn f g s →
      changeNames f d = changeNames g d := by
  have tuple {n} (K : Fin n → Label X) :
      ∀ᶠ s : Finset X in atTop, ∀ {Y : Type 1} {f g : X → Y}, Set.EqOn f g s →
        label f ∘ K = label g ∘ K := by
    filter_upwards [eventually_all.mpr (fun i => label_fin (K i))] with s h Y f g e
    exact funext (fun i => h i e)
  cases d <;> simp only [changeNames]
  case gap x a b _ =>
    filter_upwards [rename_fin x,label_fin a,label_fin b] with s h u v Y f g e
    rw [h e,u e,v e]
  case sup x a b c | inf x a b c =>
    filter_upwards [rename_fin x,label_fin a,label_fin b,label_fin c] with s h u v t Y f g e
    rw [h e,u e,v e,t e]
  case map w a b | comap w a b =>
    filter_upwards [cord_fin w,label_fin a,label_fin b] with s h u v Y f g e
    rw [h e,u e,v e]
  case right x y a b =>
    filter_upwards [rename_fin x,rename_fin y,label_fin a,label_fin b] with s h i u v Y f g e
    rw [h e,i e,u e,v e]
  case pressure x _ _ K _ _ =>
    filter_upwards [rename_fin x,tuple K] with s h u Y f g e
    rw [h e,u e]
  case spect x y a _ K K' _ =>
    filter_upwards [rename_fin x,rename_fin y,label_fin a,tuple K,tuple K']
      with s h i u v t Y f g e
    rw [h e,i e,u e,v e,t e]

/-- The positive language whose atoms are page assertions, with renaming of letters. -/
def language : Positive.Language.{1} where
  Atom := Test
  map := changeNames
  map_id d := by cases d <;> simp [changeNames,Function.comp_def]
  map_comp _ _ d := by cases d <;> simp [changeNames,Function.comp_def]
  finitary d := by
    obtain ⟨s,h⟩ := (changeNames_fin d).exists
    exact ⟨_,s.finite_toSet,h⟩

/-- A set of page assertions on letters `X`. -/
abbrev Diagram (X : Type 1) := Set (Test X)

/-- Satisfaction of a page assertion by a page. -/
def Page.Holds (R : Page W X) : Test X → Prop
  | .gap x a b r => gap (R.mark x a) (R.mark x b) = r
  | .sup x a b c => R.mark x a ⊔ R.mark x b = R.mark x c
  | .inf x a b c => R.mark x a ⊓ R.mark x b = R.mark x c
  | .map w a b => (R.A.arr w.hom).map (R.mark w.src a) = R.mark w.tgt b
  | .comap w a b => (R.A.arr w.hom).comap (R.mark w.tgt b) = R.mark w.src a
  | .right x y a b => R.mark x a * R.A.top y = R.mark (x*y) b
  | .pressure x w K t r =>
      (∀ j, 0 ≤ w j) ∧ (W.D (R.A.bun x)).P ⟨w, R.mark x ∘ K⟩ t = r
  | .spect x y a K K' r => SpectBound (R.A.host x) (R.A.host y)
      (R.mark (x*y) a) (R.mark x ∘ K) (R.mark x ∘ K') r

lemma Page.pull_holds (R : Page W Y) (f : X → Y) (d) :
    (R.pull f).Holds d ↔ R.Holds (changeNames f d) := by
  cases d <;> simp [Holds,changeNames,Function.comp_def]

/-- The set of all assertions holding on the page `R`. -/
def Page.diagram (R : Page W X) : Diagram X := {d | R.Holds d}

/-- Every assertion true on the page `R` is true on the page `S`. -/
def Pass (R : Page W X) (S : Page V X) : Prop :=
  R.diagram ⊆ S.diagram

/-- A diagram is consistent if some page satisfies all of its assertions. -/
def Consistent (D : Diagram X) : Prop :=
  ∃ (W : Coh) (_ : W.Core) (R : Page W X), D ⊆ R.diagram

lemma Page.consistent [W.Core] (R : Page W X) : Consistent R.diagram :=
  ⟨W,inferInstance,R,.refl _⟩

/-- Hypothesis class: compactness, a diagram is consistent if all its finite subsets are. -/
class PageCompactness : Prop where
  consistent {X : Type 1} {D : Diagram X} :
    (∀ A ⊆ D, A.Finite → Consistent A) → Consistent D

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink
