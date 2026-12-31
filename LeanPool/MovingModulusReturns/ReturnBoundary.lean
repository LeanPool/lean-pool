/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# An endpoint estimate for an inhomogeneous Fibonacci recurrence

All indices are absolute integers. The recurrence at i uses i,i+1,i+2.
A maximum of the absolute value is attained on the finite interval.
At an interior maximum we eliminate both first neighbors. At either
near-end position we eliminate just the unknown first neighbor.
-/

namespace ReturnWindow

private theorem finiteMaximum (s : Int) (f : Int → Int) (n : Nat) :
    ∃ j : Int, s ≤ j ∧ j ≤ s+(n:Int) ∧
      ∀ i : Int, s ≤ i → i ≤ s+(n:Int) → f i ≤ f j := by
  induction n with
  | zero =>
    refine ⟨s,by omega,by omega,?_⟩
    intro i lo up
    have e : i = s := by omega
    subst i
    exact Int.le_refl _
  | succ n ih =>
    obtain ⟨j,lo,up,hm⟩ := ih
    let r := s+((n+1:Nat):Int)
    have hr : r = s+(n:Int)+1 := by dsimp only [r]; omega
    by_cases h : f j ≤ f r
    · refine ⟨r,by omega,by omega,?_⟩
      intro i hi ht
      by_cases e : i = r
      · subst i
        exact Int.le_refl _
      · exact Int.le_trans (hm i hi (by omega)) h
    · refine ⟨j,lo,by omega,?_⟩
      intro i hi ht
      by_cases e : i = r
      · rw [e]
        omega
      · exact hm i hi (by omega)

private theorem absolutePeak {s t : Int} (hs : s < t) (f : Int → Int) :
    ∃ j P : Int, s ≤ j ∧ j ≤ t ∧ (f j = P ∨ f j = -P) ∧ Bounded s t P f := by
  obtain ⟨j,lo,up,hm⟩ :=
    finiteMaximum s (fun i => max (f i) (-f i)) (t-s).toNat
  rw [show s+((t-s).toNat:Int) = t by omega] at up hm
  refine ⟨j,max (f j) (-f j),lo,up,by omega,?_⟩
  intro i hi ht
  have hmax : max (f i) (-f i) ≤ max (f j) (-f j) := hm i hi ht
  omega

private theorem peakLeft {s t K G P : Int} {f g : Int → Int}
    (width : s+3 ≤ t) (left : -K ≤ f s ∧ f s ≤ K)
    (h : Rec s t f g) (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G)
    (peak : f (s+1) = P ∨ f (s+1) = -P) (allPts : Bounded s t P f) :
    P ≤ K+2*G := by
  have r0 := h s (by omega) (by omega)
  have r1 := h (s+1) (by omega) (by omega)
  rw [show s+1+1=s+2 by omega,show s+1+2=s+3 by omega] at r1
  have eq : 2*f (s+1) + f s - f (s+3) = g s + g (s+1) := by omega
  have e0 := b s (by omega) (by omega)
  have e1 := b (s+1) (by omega) (by omega)
  have localBound := allPts (s+3) (by omega) width
  omega

private theorem peakRight {s t K G P : Int} {f g : Int → Int}
    (width : s+3 ≤ t) (right : -K ≤ f t ∧ f t ≤ K)
    (h : Rec s t f g) (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G)
    (peak : f (t-1) = P ∨ f (t-1) = -P) (allPts : Bounded s t P f) :
    P ≤ K+2*G := by
  have r2 := h (t-2) (by omega) (by omega)
  have r3 := h (t-3) (by omega) (by omega)
  rw [show t-2+1=t-1 by omega,show t-2+2=t by omega] at r2
  rw [show t-3+1=t-2 by omega,show t-3+2=t-1 by omega] at r3
  have eq : 2*f (t-1) - f (t-3) - f t = g (t-2) - g (t-3) := by omega
  have e2 := b (t-2) (by omega) (by omega)
  have e3 := b (t-3) (by omega) (by omega)
  have localBound := allPts (t-3) (by omega) (by omega)
  omega

private theorem peakInside {s t j G P : Int} {f g : Int → Int}
    (lo : s ≤ j-2) (up : j+2 ≤ t)
    (h : Rec s t f g) (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G)
    (peak : f j = P ∨ f j = -P) (allPts : Bounded s t P f) :
    P ≤ 3*G := by
  have r0 := h j (by omega) up
  have r1 := h (j-1) (by omega) (by omega)
  have r2 := h (j-2) lo (by omega)
  rw [show j-1+1=j by omega,show j-1+2=j+1 by omega] at r1
  rw [show j-2+1=j-1 by omega,show j-2+2=j by omega] at r2
  have eq : 3*f j - f (j-2) - f (j+2) = g j + g (j-1) - g (j-2) := by omega
  have e0 := b j (by omega) up
  have e1 := b (j-1) (by omega) (by omega)
  have e2 := b (j-2) lo (by omega)
  have low := allPts (j-2) lo (by omega)
  have high := allPts (j+2) (by omega) up
  omega

/-- A flexible estimate by interval width. The four hypotheses on C
cover an endpoint, the unique interior position when t-s=2, a near-end
position when t-s≥3, and an interior position when t-s≥4, respectively.
No conditions are imposed on g outside [s,t-2]. -/
theorem boundaryWithCap {s t K G C : Int} {f g : Int → Int}
    (hs : s < t)
    (left : -K ≤ f s ∧ f s ≤ K) (right : -K ≤ f t ∧ f t ≤ K)
    (h : Rec s t f g)
    (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G)
    (endCap : K ≤ C)
    (shortCap : t = s+2 → 2*K+G ≤ C)
    (nearCap : s+3 ≤ t → K+2*G ≤ C)
    (innerCap : s+4 ≤ t → 3*G ≤ C) :
    Bounded s t C f := by
  obtain ⟨j,P,lo,up,peak,allPts⟩ := absolutePeak hs f
  have cap : P ≤ C := by
    by_cases es : j = s
    · rw [es] at peak
      omega
    by_cases et : j = t
    · rw [et] at peak
      omega
    by_cases short : t = s+2
    · have r := h s (by omega) (by omega)
      have e := b s (by omega) (by omega)
      have c := shortCap short
      rw [← short] at r
      rw [show j = s+1 by omega] at peak
      omega
    have width : s+3 ≤ t := by omega
    by_cases el : j = s+1
    · rw [el] at peak
      exact Int.le_trans (peakLeft width left h b peak allPts) (nearCap width)
    by_cases er : j = t-1
    · rw [er] at peak
      exact Int.le_trans (peakRight width right h b peak allPts) (nearCap width)
    have hlow : s ≤ j-2 := by omega
    have hupp : j+2 ≤ t := by omega
    exact Int.le_trans (peakInside hlow hupp h b peak allPts) (innerCap (by omega))
  intro i hi ht
  have hi' := allPts i hi ht
  omega

/-- The near-end bound K+2G is the mean of 2K+G and 3G. -/
theorem boundaryMax {s t K G : Int} {f g : Int → Int}
    (hs : s < t) (_hk : 0 ≤ K) (hg : 0 ≤ G)
    (left : -K ≤ f s ∧ f s ≤ K) (right : -K ≤ f t ∧ f t ≤ K)
    (h : Rec s t f g)
    (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G) :
    Bounded s t (max (2*K+G) (3*G)) f :=
  boundaryWithCap (C := max (2*K+G) (3*G)) hs left right h b
    (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)

/-- For width at least three the exceptional two-step case disappears. -/
theorem boundaryLong {s t K G : Int} {f g : Int → Int}
    (hs : s+3 ≤ t) (hg : 0 ≤ G)
    (left : -K ≤ f s ∧ f s ≤ K) (right : -K ≤ f t ∧ f t ≤ K)
    (h : Rec s t f g)
    (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G) :
    Bounded s t (max (K+2*G) (3*G)) f :=
  boundaryWithCap (C := max (K+2*G) (3*G)) (show s < t by omega) left right h b
    (by omega) (fun e => by omega) (fun _ => by omega) (fun _ => by omega)

/-- The endpoint estimate, in absolute integer indices. -/
theorem boundary {s t K G : Int} {f g : Int → Int}
    (hs : s < t) (_hk : 0 ≤ K) (hg : 0 ≤ G)
    (left : -K ≤ f s ∧ f s ≤ K) (right : -K ≤ f t ∧ f t ≤ K)
    (h : Rec s t f g)
    (b : ∀ i, s ≤ i → i+2 ≤ t → -G ≤ g i ∧ g i ≤ G) :
    Bounded s t (2*K+3*G) f :=
  boundaryWithCap (C := 2*K+3*G) hs left right h b
    (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)

end ReturnWindow
