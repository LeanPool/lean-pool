/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Enumeration
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremOne
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Good sets and greedy cylinders

Álvarez, Becher and Carton (2019), Proposition 17, Lemma 21
and Algorithm 5.22. Exact finite maximization and prefix consistency
are independent of the probability estimates.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

/-- Exact cylinder mass for a total copying emission. -/
def UniformEmissionMassStatement : Prop :=
  ∀ a n : ℕ, ∀ ha : 0 < a, ∀ q : ℕ, ∀ M : CompleteDriver a a (Fin q),
    ∀ u : List (Fin a), ∀ ε : ℝ,
      (pairMeasure a ha (goodEvent M ε u n)).toReal =
        1 - (badWordCount u n ε : ℝ) / (a : ℝ)^n

/-- Proposition 17, conditional on fixed-pattern concentration and
the uniform emission cylinder calculation. -/
theorem singleMachineGoodMass_of_lemmas
    (hcon : fixedPatternConcentrationStatement) (hmass : UniformEmissionMassStatement) :
    singleMachineGoodMassStatement := by
  intro a n ha q M u ε hr
  have h := (hcon a n u ε hr).1
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hp : 0 < (a : ℝ)^n := pow_pos haR _
  have he : n+2*u.length-2 = n+(2*u.length-2) := by
    have hh := hr.2.1
    omega
  rw [he,pow_add] at h
  rw [hmass a n ha q M u ε]
  have hb : (badWordCount u n ε : ℝ)/(a : ℝ)^n <
      2*(u.length : ℝ)*(a : ℝ)^(2*u.length-2)*
        patternTailFactor a u.length n ε := by
    apply (div_lt_iff₀ hp).2
    nlinarith only [h]
  linarith only [hb]

private def preferred {a : ℕ} (score : Fin a → ℕ) (c d : Fin a) : Prop :=
  score d ≤ score c ∧ (score d = score c → c.val ≤ d.val)

private theorem preferred_refl {a : ℕ} (score : Fin a → ℕ) (c : Fin a) :
    preferred score c c :=
  ⟨le_rfl,fun _ => le_rfl⟩

private theorem preferred_trans {a : ℕ} (score : Fin a → ℕ) {c d e : Fin a}
    (hc : preferred score c d) (hd : preferred score d e) :
    preferred score c e := by
  refine ⟨hd.1.trans hc.1,?_⟩
  intro h
  have hcd : score d = score c := by
    have h₁ := hc.1
    have h₂ := hd.1
    omega
  have hde : score e = score d := h.trans hcd.symm
  exact (hc.2 hcd).trans (hd.2 hde)

private def preferStep {a : ℕ} (score : Fin a → ℕ)
    (p : Fin a × ℕ) (d : Fin a) : Fin a × ℕ :=
  if p.2 < score d then (d,score d) else p

private theorem fold_preferred {a : ℕ} (score : Fin a → ℕ) (L : List (Fin a))
    (hL : L.Pairwise (fun u v => u.val ≤ v.val)) :
    ∀ b : Fin a, (∀ d ∈ L, b.val ≤ d.val) →
      ∀ d ∈ b::L,
        preferred score (L.foldl (preferStep score) (b,score b)).1 d := by
  induction L with
  | nil =>
      intro b _ d hd
      have he : d = b := by simpa using hd
      subst d
      exact preferred_refl score b
  | cons u L ih =>
      intro b hb d hd
      have hpair := List.pairwise_cons.mp hL
      have hbu : b.val ≤ u.val := hb u (by simp)
      let v := if score b < score u then u else b
      have hstep : preferStep score (b,score b) u = (v,score v) := by
        by_cases h : score b < score u <;> simp [preferStep,v,h]
      have hv : ∀ z ∈ L, v.val ≤ z.val := by
        intro z hz
        by_cases h : score b < score u
        · simp only [v,ite_eq_left h]
          exact hpair.1 z hz
        · simp only [v,ite_eq_right h]
          exact hb z (List.mem_cons_of_mem _ hz)
      have hvb : preferred score v b := by
        by_cases h : score b < score u
        · simp only [v,ite_eq_left h]
          exact ⟨h.le,fun he => (h.ne he).elim⟩
        · simp only [v,ite_eq_right h]
          exact preferred_refl score b
      have hvu : preferred score v u := by
        by_cases h : score b < score u
        · simp only [v,ite_eq_left h]
          exact preferred_refl score u
        · simp only [v,ite_eq_right h]
          exact ⟨le_of_not_gt h,fun _ => hbu⟩
      have hres := ih hpair.2 v hv
      rw [List.foldl_cons,hstep]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact preferred_trans score (hres v (by simp)) hvb
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact preferred_trans score (hres v (by simp)) hvu
        · exact hres d (List.mem_cons_of_mem _ hd)

/-- The specified strict-update fold picks the least maximizing letter. -/
theorem bestLetter_spec (a : ℕ) (ha : 0 < a) (j : ℕ) (p : PrefixPair a) :
    (∀ d : Fin a, cylinderCount a ha j (child j p d) ≤
        cylinderCount a ha j (child j p (bestLetter a ha j p))) ∧
    (∀ d : Fin a, cylinderCount a ha j (child j p d) =
        cylinderCount a ha j (child j p (bestLetter a ha j p)) →
        (bestLetter a ha j p).val ≤ d.val) := by
  let score : Fin a → ℕ := fun d => cylinderCount a ha j (child j p d)
  let L := List.ofFn (fun d : Fin a => d)
  let b : Fin a := ⟨0,ha⟩
  have hL : L.Pairwise (fun u v => u.val ≤ v.val) := by
    dsimp [L]
    rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    simp only [List.getElem_ofFn]
    exact hik.le
  have h (d : Fin a) : preferred score (bestLetter a ha j p) d := by
    change preferred score (L.foldl (preferStep score) (b,score b)).1 d
    apply fold_preferred score L hL b (fun z _ => Nat.zero_le z.val)
    exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨d,rfl⟩)
  exact ⟨fun d => (h d).1,fun d => (h d).2⟩

private theorem prefixes_step_prefix (a : ℕ) (ha : 0 < a) (j : ℕ) :
    (prefixes a ha j).1 <+: (prefixes a ha (j+1)).1 ∧
    (prefixes a ha j).2 <+: (prefixes a ha (j+1)).2 := by
  change (prefixes a ha j).1 <+:
      (child j (prefixes a ha j) (bestLetter a ha j (prefixes a ha j))).1 ∧
    (prefixes a ha j).2 <+:
      (child j (prefixes a ha j) (bestLetter a ha j (prefixes a ha j))).2
  by_cases h : j%2=0 <;> simp [child,h]

/-- Every stage extends both earlier coordinate prefixes. -/
theorem prefixes_mono (a : ℕ) (ha : 0 < a) {j m : ℕ} (h : j ≤ m) :
    (prefixes a ha j).1 <+: (prefixes a ha m).1 ∧
    (prefixes a ha j).2 <+: (prefixes a ha m).2 := by
  induction m with
  | zero =>
      have he : j=0 := by omega
      subst j
      exact ⟨List.prefix_refl _,List.prefix_refl _⟩
  | succ m ih =>
      by_cases he : j=m+1
      · subst j
        exact ⟨List.prefix_refl _,List.prefix_refl _⟩
      · have hh := ih (show j ≤ m by omega)
        have hs := prefixes_step_prefix a ha m
        exact ⟨hh.1.trans hs.1,hh.2.trans hs.2⟩

/-- The defined streams extend every chosen prefix. -/
theorem constructed_prefixes (a : ℕ) (ha : 0 < a) (j : ℕ) :
    prefixList (constructedLeft a ha) (prefixes a ha j).1.length =
      (prefixes a ha j).1 ∧
    prefixList (constructedRight a ha) (prefixes a ha j).2.length =
      (prefixes a ha j).2 := by
  constructor
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [prefixList,List.getElem_ofFn]
      unfold constructedLeft
      by_cases h : j ≤ 2*i+2
      · exact ((prefixes_mono a ha h).1.getElem hj).symm
      · have hk : 2*i+2 ≤ j := by omega
        exact (prefixes_mono a ha hk).1.getElem _
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [prefixList,List.getElem_ofFn]
      unfold constructedRight
      by_cases h : j ≤ 2*i+2
      · exact ((prefixes_mono a ha h).2.getElem hj).symm
      · have hk : 2*i+2 ≤ j := by omega
        exact (prefixes_mono a ha hk).2.getElem _

/-- Single-stage scaled cylinder loss, to be obtained from partition
of the chosen cylinder and the rational threshold bound. -/
def GreedyScaledLossStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a → ∀ j : ℕ,
    (a : ℝ)^(j+1)*chosenMass a ha (j+1) ≥
      (a : ℝ)^j*chosenMass a ha j - (1/8 : ℝ)*(1/2 : ℝ)^j

/-- The uniform positive budget is a geometric induction. -/
theorem greedy_mass_of_loss (hstep : GreedyScaledLossStatement)
    (a : ℕ) (ha : 0 < a) (h : 2 ≤ a) (j : ℕ) :
    (1 : ℝ)/2 < (a : ℝ)^j*chosenMass a ha j := by
  have bound : ∀ i : ℕ, (3/4 : ℝ)+(1/4 : ℝ)*(1/2 : ℝ)^i ≤
      (a : ℝ)^i*chosenMass a ha i := by
    intro i
    induction i with
    | zero => norm_num [chosenMass]
    | succ i ih =>
        have hs := hstep a ha h i
        rw [pow_succ (1/2 : ℝ)]
        linarith only [hs,ih]
  have hb := bound j
  have hp : 0 ≤ (1/2 : ℝ)^j := by positivity
  linarith only [hb,hp]

/-- Finite-prefix dependence and positive-count witnesses transfer the
rational tests to the stabilized pair. -/
def GreedyCylinderTransferStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a →
    (∀ j, 0 < chosenMass a ha j) →
    (∀ j, prefixList (constructedLeft a ha) (prefixes a ha j).1.length =
        (prefixes a ha j).1 ∧
      prefixList (constructedRight a ha) (prefixes a ha j).2.length =
        (prefixes a ha j).2) →
    ∀ j, allRationalGood a ha j (constructedLeft a ha)
      (constructedRight a ha) = true

/-- Algorithm 5.22, conditional on the mass loss and cylinder transfer. -/
theorem greedyConstruction_of_lemmas
    (hloss : GreedyScaledLossStatement) (htransfer : GreedyCylinderTransferStatement) :
    greedyConstructionStatement := by
  intro a ha h
  have hmass := greedy_mass_of_loss hloss a ha h
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hpos (j : ℕ) : 0 < chosenMass a ha j := by
    have hp : 0 < (a : ℝ)^j := pow_pos haR _
    have hm := hmass j
    by_contra hn
    have hz : (a : ℝ)^j*chosenMass a ha j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn)
    linarith only [hm,hz]
  exact ⟨fun j => bestLetter_spec a ha j (prefixes a ha j),
    hmass,constructed_prefixes a ha,htransfer a ha h hpos (constructed_prefixes a ha)⟩

end Agafonov.Becher.A3
