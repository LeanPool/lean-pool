/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadBridge
public import LeanPool.SunFourSquareCubic.A273568QuadSparseProof
public import LeanPool.SunFourSquareCubic.A273568PruneProof

/-! # Quad Coverage -/

@[expose] public section

namespace Sun273568.Quad
open Mark Lines OddGrid Sun273568.Field


/-- The six condition used in the quad coverage argument. -/
def Six (p q : ℕ) (D E : List Vec) (x : Vec) (B : Exceptions) : Prop :=
  Certified p q D E x (1, 0, 0) (0, 1, 1) B 0 ∧ Certified p q D E x (-1, 0, 0) (0, 1, 1) B 0 ∧
  Certified p q D E x (0, 1, 0) (1, 0, 1) B 0 ∧ Certified p q D E x (0, -1, 0) (1, 0, 1) B 0 ∧
  Certified p q D E x (0, 0, 1) (1, 1, 0) B 0 ∧ Certified p q D E x (0, 0, -1) (1, 1, 0) B 0

/-- The ordered direction table has strictly increasing entries. -/
def Increasing (D : List Vec) : Prop := D.Pairwise (fun a b => D.idxOf a < D.idxOf b)

/-- The congruence and ordering hypotheses for a four-prime family. -/
structure Shape (F : Family) (p q : ℕ) (D E : List Vec) : Prop where
  /-- The primary component of the shape data. -/
  primary : F.b.p = p
  /-- The dirs component of the shape data. -/
  dirs : F.b.dirs = D
  /-- The denom component of the shape data. -/
  denom : modulus F = 15 * (p : ℤ) * q
  /-- The others component of the shape data. -/
  others : ∃ s : ℕ, F.b.other = [(3, 1, 1, dirs3), (5, 4, 1, dirs5), (q, s, 2, E)]
  /-- The cop component of the shape data. -/
  cop : IsCoprime 15 (p : ℤ)
  /-- The coq component of the shape data. -/
  coq : IsCoprime (15 * (p : ℤ)) (q : ℤ)
  /-- The size component of the shape data. -/
  size : E.length ≤ 32
  /-- The ord d component of the shape data. -/
  ordD : Increasing D
  /-- The ord e component of the shape data. -/
  ordE : Increasing E

/-- The aux lines data for the quad coverage construction. -/
def auxLines (q : ℕ) (u v e g : Vec) : Bundle := [(3, u), (5, v), (q, g), (q, e)]

/-- The exceptional condition used in the quad coverage argument. -/
def Exceptional (D E : List Vec) (B : Exceptions) (u v d f e g : Vec) : Prop :=
  raw D E (dirs3.idxOf u) (dirs5.idxOf v) d e ∈
    bucket B (D.idxOf f - D.idxOf d) (E.idxOf g - E.idxOf e)

variable {F : Family} {p q : ℕ} {D E : List Vec} {B : Exceptions} {x u v d f e g : Vec}

lemma singleton {t : ℤ} {l : Bundle}
    (h : l ∈ List.sublistsLen 1 (D.map (fun a => (t, a)))) :
    ∃ u ∈ D, l.reverse = [(t, u)] := by
  obtain ⟨h, hl⟩ := List.mem_sublistsLen.mp h
  obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.mp h
  rw [List.length_map] at hl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨a, hw.subset List.mem_cons_self, rfl⟩

lemma pair {t : ℤ} {l : Bundle}
    (h : l ∈ List.sublistsLen 2 (D.map (fun a => (t, a)))) :
    ∃ a b, [a, b].Sublist D ∧ l.reverse = [(t, b), (t, a)] := by
  obtain ⟨h, hl⟩ := List.mem_sublistsLen.mp h
  obtain ⟨w, hw, rfl⟩ := List.sublist_map_iff.mp h
  rw [List.length_map] at hl
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  exact ⟨a, b, hw, rfl⟩

theorem locate (hs : Shape F p q D E) {L : Bundle} (hl : L ∈ bundles F.b.other) :
    ∃ u ∈ dirs3, ∃ v ∈ dirs5, ∃ e g, [e, g].Sublist E ∧ L = auxLines q u v e g := by
  obtain ⟨s, ho⟩ := hs.others
  rw [ho, bundles, List.mem_flatMap] at hl
  obtain ⟨a, ha, h₀⟩ := hl
  obtain ⟨l, h₁, rfl⟩ := List.mem_map.mp h₀
  rw [bundles, List.mem_flatMap] at h₁
  obtain ⟨b, hb, h₂⟩ := h₁
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h₂
  rw [bundles, List.mem_flatMap] at ht
  obtain ⟨c, hc, ht⟩ := ht
  simp only [bundles, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    List.append_nil] at ht
  obtain ⟨u, hu, eu⟩ := singleton (t:=3) (D:=dirs3) ha
  obtain ⟨v, hv, ev⟩ := singleton (t:=5) (D:=dirs5) hb
  obtain ⟨e, g, heg, eg⟩ := pair (t:=q) (D:=E) hc
  refine ⟨u, hu, v, hv, e, g, heg, ?_⟩
  rw [eu, ev, ht, eg]; rfl

lemma ordered_pair (o : Increasing D) (h : [d, f].Sublist D) :
    d ∈ D ∧ f ∈ D ∧ D.idxOf d < D.idxOf f := by
  have hh := List.Pairwise.sublist h o
  exact ⟨h.subset List.mem_cons_self, h.subset (by simp),
    (List.pairwise_cons.mp hh).1 _ List.mem_cons_self⟩

theorem eliminate (hs : Shape F p q D E) (h : Six p q D E x B)
    (hu : u ∈ dirs3) (hv : v ∈ dirs5) (hdf : [d, f].Sublist D) (heg : [e, g].Sublist E)
    (ok : ¬ Exceptional D E B u v d f e g) :
    AllReject F ⟨x, auxLines q u v e g, d, f⟩ := by
  intro z _ hz
  obtain ⟨hl, hd, hf⟩ := hz
  change Perp (auxLines q u v e g) z at hl
  simp only [hs.primary] at hd hf
  obtain ⟨md, mf, od⟩ := ordered_pair hs.ordD hdf
  obtain ⟨me, mg, oe⟩ := ordered_pair hs.ordE heg
  have h₁ : Panels.Meets 3 dirs3 z (dirs3.idxOf u) := by
    rw [Panels.Meets, dir_idx hu]
    exact hl (3, u) (by simp [auxLines])
  have h₂ : Panels.Meets 5 dirs5 z (dirs5.idxOf v) := by
    rw [Panels.Meets, dir_idx hv]
    exact hl (5, v) (by simp [auxLines])
  have h₃ : ∀ a ∈ [d, f], (p : ℤ) ∣ dot a z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl|rfl) <;> assumption
  have h₄ : ∀ a ∈ [e, g], (q : ℤ) ∣ dot a z := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    apply hl (q, a)
    rcases ha with rfl|rfl <;> simp [auxLines]
  have tile (b r : Vec) (cert : Certified p q D E x b r B 0) :
      Tiling 8 (15 * (p : ℤ) * q) x z r b := by
    obtain ⟨T, hT⟩ := cert
    exact verify_sound hs.cop hs.coq (List.idxOf_lt_length_of_mem hu)
      (List.idxOf_lt_length_of_mem hv) hs.size md mf me mg od oe h₁ h₂ h₃ h₄ (by simp) hT ok
  apply Rejected.direct
  rw [hs.denom]
  obtain ⟨a, b, c, d', e', f'⟩ := h
  rintro _ _ (⟨rfl|rfl, rfl⟩|⟨rfl|rfl, rfl⟩|⟨rfl|rfl, rfl⟩)
  · exact tile _ _ a
  · exact tile _ _ b
  · exact tile _ _ c
  · exact tile _ _ d'
  · exact tile _ _ e'
  · exact tile _ _ f'

/-- Only labels explicitly named by the sparse tables need graph arguments. -/
def Residual (F : Family) (q : ℕ) (D E : List Vec) (x : Vec) (B : Exceptions) : Prop :=
  ∀ u ∈ dirs3, ∀ v ∈ dirs5, ∀ d f, [d, f].Sublist D → ∀ e g, [e, g].Sublist E →
    Exceptional D E B u v d f e g →
      let a : Label := ⟨x, auxLines q u v e g, d, f⟩
      Twins.Retained F a ∨ AllReject F a

/-- The four-prime certificates needed to solve one arithmetic family. -/
def DataFor (F : Family) (p q : ℕ) (D E : List Vec) : Prop :=
  ∀ x ∈ book0.reps, ∃ B, Six p q D E x B ∧ Residual F q D E x B

theorem solve (hs : Shape F p q D E) (data : DataFor F p q D E) : Prune17.Solved F := by
  intro x hx L hl d f hdf
  obtain ⟨B, h, hres⟩ := data x hx
  obtain ⟨u, hu, v, hv, e, g, heg, rfl⟩ := locate hs hl
  rw [hs.dirs] at hdf
  have h' := (List.mem_sublistsLen.mp hdf).1
  by_cases he : Exceptional D E B u v d f e g
  · exact hres u hu v hv d f h' e g heg he
  · exact .inr (eliminate hs h hu hv h' heg he)

end Sun273568.Quad
