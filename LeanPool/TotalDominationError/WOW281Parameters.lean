/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.TotalDominationError.WOW281Reduction

/-!
# Existence and uniqueness of the four graph parameters

Total domination includes the vertices in the chosen set. Connectedness
and at least two distinct vertices ensure the full set is admissible.
-/
public section
namespace TotalDominationError.WOW281

variable {V : Type}

theorem localNumberExists (L : List V) (A : V → V → Prop) (v : V) :
    ∃ k, hasLocalAlpha L A v k := by
  classical
  let P := fun S : V → Prop => localIndependent A v (fun x => ¬ S x)
  have start : P (fun _ => True) :=
    ⟨fun _ h => False.elim (h trivial), fun _ _ h => False.elim (h trivial)⟩
  obtain ⟨Y,hy,m⟩ := Small.minimizeSize L P start
  refine ⟨sz L (fun x => ¬ Y x), ⟨_,hy,rfl⟩, ?_⟩
  intro S hs
  have h : P (fun x => ¬ S x) := by
    simpa [P] using hs
  have a := m _ h
  have b := sz_compl L S
  have c := sz_compl L Y
  omega

private theorem minimumValue (f : V → Nat) (x : V) :
    ∃ v, ∀ w, f v ≤ f w := by
  have e : ∀ n, (∃ z, f z = n) → ∃ v, ∀ w, f v ≤ f w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro ⟨z,hz⟩
      by_cases h : ∃ w, f w < n
      · obtain ⟨w,hw⟩ := h
        exact ih (f w) hw ⟨w,rfl⟩
      · exact ⟨z, fun w => by
          have hw : ¬ f w < n := fun t => h ⟨w,t⟩
          omega⟩
  exact e (f x) ⟨x,rfl⟩

theorem frequencyExists (L : List V) (A : V → V → Prop) (x : V) :
    ∃ ell f, hasMinFrequency L A ell f := by
  let a := fun v => Classical.choose (localNumberExists L A v)
  obtain ⟨v,hm⟩ := minimumValue a x
  exact ⟨a v, sz L (fun z => a z = a v), a, fun z =>
    Classical.choose_spec (localNumberExists L A z), ⟨v,rfl⟩, hm, rfl⟩

theorem dataExists (L : List V) (A : V → V → Prop)
    (hn : L.Nodup) (hc : ∀ v, v ∈ L)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (cn : connected A) (ord : 2 ≤ L.length) :
    ∃ gamma mu ell f, Small.GraphData L A gamma mu ell f := by
  obtain ⟨x,y,hxy⟩ : ∃ x y : V, x ≠ y := by
    cases L with
    | nil => simp at ord
    | cons a L =>
      cases L with
      | nil => simp at ord
      | cons b B =>
        have h := (List.nodup_cons.mp hn).1
        exact ⟨a,b,fun e => h (by simp [e])⟩
  have univ : totalDominating A (fun _ => True) := by
    intro z
    obtain ⟨u,hu⟩ : ∃ u, u ≠ z := by
      by_cases h : x = z
      · exact ⟨y,fun e => hxy (h.trans e.symm)⟩
      · exact ⟨x,h⟩
    cases cn u z with
    | refl => exact False.elim (hu rfl)
    | step _ e => exact ⟨_, trivial, hs _ _ e⟩
  obtain ⟨g,hg⟩ := Branches.existsTotalNumber L A univ
  obtain ⟨m,hm⟩ := Branches.existsMatchingNumber L hn hc A
  obtain ⟨e,f,hf⟩ := frequencyExists L A x
  exact ⟨g,m,e,f,hn,hc,hs,hi,hg,hm,hf⟩

theorem dataUnique {L : List V} {A : V → V → Prop}
    {g m e f g' m' e' f' : Nat}
    (G : Small.GraphData L A g m e f) (H : Small.GraphData L A g' m' e' f') :
    g = g' ∧ m = m' ∧ e = e' ∧ f = f' := by
  obtain ⟨S,hs,es⟩ := G.total.1
  obtain ⟨T,ht,et⟩ := H.total.1
  have h1 := G.total.2 T ht
  have h2 := H.total.2 S hs
  obtain ⟨E,he,ae⟩ := G.matchNum.1
  obtain ⟨F,hf,af⟩ := H.matchNum.1
  have h3 := G.matchNum.2 F hf
  have h4 := H.matchNum.2 E he
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨u,hu,⟨x,hx⟩,lo,sz1⟩ := G.localFreq
  obtain ⟨v,hv,⟨y,hy⟩,low,sz2⟩ := H.localFreq
  have eq : u = v := by
    funext z
    obtain ⟨P,hp,a⟩ := (hu z).1
    obtain ⟨Q,hq,b⟩ := (hv z).1
    have i := (hu z).2 Q hq
    have j := (hv z).2 P hp
    omega
  subst v
  have hh : e = e' := by
    have a := lo y
    have b := low x
    omega
  rw [← hh] at sz2
  exact ⟨hh, sz1.symm.trans sz2⟩

end TotalDominationError.WOW281
