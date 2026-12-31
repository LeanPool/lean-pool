/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnLift

public section

/-!
# Endpoint interpolation at the inclusive cutoff (2K+5)D

Write J = K*D and H i = err D z i - z i. The shifted recurrence has
forcing z i + z (i+2). First bound H allowing a nonnegative overshoot E
of the numerator. Integrality then forces E = 0. In the grid argument
only interior points require a strict inequality against the index.
-/

namespace ReturnWindow
open CarryBridge

private theorem attainAux (s : Int) (f : Int → Int) (n : Nat) :
    ∃ j : Int, s ≤ j ∧ j ≤ s+(n:Int) ∧
      ∀ i, s ≤ i → i ≤ s+(n:Int) → f i ≤ f j := by
  induction n with
  | zero =>
    refine ⟨s,by omega,by omega,?_⟩
    intro i li ri
    have e : i = s := by omega
    subst i
    exact Int.le_refl _
  | succ n ih =>
    obtain ⟨j,lj,rj,top⟩ := ih
    let r := s+(n.succ:Int)
    have hr : r = s+(n:Int)+1 := by dsimp only [r]; omega
    by_cases h : f j ≤ f r
    · refine ⟨r,by omega,by omega,?_⟩
      intro i li ri
      by_cases e : i = r
      · rw [e]
        exact Int.le_refl _
      · exact Int.le_trans (top i li (by omega)) h
    · refine ⟨j,lj,by omega,?_⟩
      intro i li ri
      by_cases e : i = r
      · rw [e]
        omega
      · exact top i li (by omega)

private theorem attain {s t : Int} (st : s < t) (f : Int → Int) :
    ∃ j, s ≤ j ∧ j ≤ t ∧ ∀ i, s ≤ i → i ≤ t → f i ≤ f j := by
  have a := attainAux s f (t-s).toNat
  rw [show s+((t-s).toNat:Int) = t by omega] at a
  exact a

private theorem shiftRec {s t D : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (recZ : Rec s t z (carry D)) :
    Rec s t (fun i => err D z i - z i) (fun i => z i + z (i+2)) := by
  intro i li ri
  have e := errRec s2 recZ i li ri
  change err D z i + err D z (i+1) - err D z (i+2) = 2*z i + z (i+1) at e
  change (err D z i - z i) + (err D z (i+1) - z (i+1)) -
      (err D z (i+2) - z (i+2)) = z i + z (i+2)
  omega

private theorem noHighPair {s t C j : Int} {f g : Int → Int}
    (r : Rec s t f g) (drive : ∀ i, s ≤ i → i+2 ≤ t → g i ≤ C)
    (last : f t ≤ C) (lo : s ≤ j) (hi : j+1 ≤ t)
    (a : C < f j) (b : C < f (j+1)) : False := by
  have grow : ∀ n : Nat, j+(n:Int)+1 ≤ t →
      C < f (j+(n:Int)) ∧ C < f (j+(n:Int)+1) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show j+((0:Nat):Int) = j by omega]
      exact ⟨a,b⟩
    | succ n ih =>
      intro hn
      have prev := ih (by omega)
      have step := r (j+(n:Int)) (by omega) (by omega)
      have cap := drive (j+(n:Int)) (by omega) (by omega)
      rw [show j+(n.succ:Int)+1 = j+(n:Int)+2 by omega,
          show j+(n.succ:Int) = j+(n:Int)+1 by omega]
      exact ⟨prev.2,by omega⟩
  have bad := (grow (t-j-1).toNat (by omega)).2
  rw [show j+((t-j-1).toNat:Int)+1 = t by omega] at bad
  omega

private theorem startCap {s t J D E : Int} {f g : Int → Int}
    (wide : s+3 ≤ t) (jn : 0 ≤ J) (dp : 0 < D) (en : 0 ≤ E)
    (r : Rec s t f g) (left : -(J+D) ≤ f s) (right : f t ≤ J+D)
    (first : g s ≤ 2*D+E)
    (drive : ∀ i, s ≤ i → i+2 ≤ t → g i ≤ 2*D+2*E) :
    f (s+1) ≤ J+4*D+3*E := by
  apply Classical.byContradiction
  intro bad
  have h0 := r s (by omega) (by omega)
  have h1 := r (s+1) (by omega) (by omega)
  rw [show s+1+1 = s+2 by omega, show s+1+2 = s+3 by omega] at h1
  have b1 := drive (s+1) (by omega) (by omega)
  have hi2 : D+2*E < f (s+2) := by omega
  have hi3 : J+3*D+3*E < f (s+3) := by omega
  by_cases e : s+3 = t
  · rw [e] at hi3
    omega
  have h2 := r (s+2) (by omega) (by omega)
  rw [show s+2+1 = s+3 by omega, show s+2+2 = s+4 by omega] at h2
  have b2 := drive (s+2) (by omega) (by omega)
  have hi4 : J+2*D+3*E < f (s+4) := by omega
  refine noHighPair (j := s+3) (C := J+2*D+3*E) r ?_ (by omega)
    (by omega) (by omega) (by omega) ?_
  · intro i li ri
    have b := drive i li ri
    omega
  · rw [show s+3+1 = s+4 by omega]
    exact hi4

private theorem startAbs {s t J D E : Int} {H z : Int → Int}
    (wide : s+3 ≤ t) (jn : 0 ≤ J) (dp : 0 < D) (en : 0 ≤ E)
    (r : Rec s t H (fun i => z i + z (i+2)))
    (left : -(J+D) ≤ H s ∧ H s ≤ J+D) (right : -(J+D) ≤ H t ∧ H t ≤ J+D)
    (zs : 0 ≤ z s ∧ z s ≤ D)
    (cap : ∀ i, s ≤ i → i ≤ t → -E ≤ z i ∧ z i ≤ D+E) :
    -(J+4*D+3*E) ≤ H (s+1) ∧ H (s+1) ≤ J+4*D+3*E := by
  have e := cap (s+2) (by omega) (by omega)
  have pos := startCap wide jn dp en r left.1 right.2 (by omega)
    (fun i li ri => by
      have a := cap i li (by omega)
      have b := cap (i+2) (by omega) ri
      omega)
  have nr : Rec s t (fun i => -H i) (fun i => -(z i + z (i+2))) := by
    intro i li ri
    have a := r i li ri
    dsimp only at a ⊢
    omega
  have neg := startCap wide jn dp en nr (by omega) (by omega) (by omega)
    (fun i li ri => by
      have a := cap i li (by omega)
      have b := cap (i+2) (by omega) ri
      omega)
  change -H (s+1) ≤ J+4*D+3*E at neg
  omega

private theorem endPeak {s t J D E P : Int} {H z : Int → Int}
    (wide : s+3 ≤ t) (dp : 0 < D)
    (r : Rec s t H (fun i => z i + z (i+2)))
    (right : -J ≤ H t + z t ∧ H t + z t ≤ J)
    (cap : ∀ i, s ≤ i → i ≤ t → -E ≤ z i ∧ z i ≤ D+E)
    (peak : H (t-1) = P ∨ H (t-1) = -P)
    (allH : Bounded s t P H) : P ≤ J+2*D+3*E := by
  have h2 := r (t-2) (by omega) (by omega)
  have h3 := r (t-3) (by omega) (by omega)
  change H (t-2) + H (t-2+1) - H (t-2+2) = z (t-2) + z (t-2+2) at h2
  change H (t-3) + H (t-3+1) - H (t-3+2) = z (t-3) + z (t-3+2) at h3
  rw [show t-2+1 = t-1 by omega, show t-2+2 = t by omega] at h2
  rw [show t-3+1 = t-2 by omega, show t-3+2 = t-1 by omega] at h3
  have a := cap (t-1) (by omega) (by omega)
  have b := cap (t-2) (by omega) (by omega)
  have c := cap (t-3) (by omega) (by omega)
  have d := allH (t-3) (by omega) (by omega)
  omega

private theorem middlePeak {s t j D E P : Int} {H z : Int → Int}
    (lo : s ≤ j-2) (hi : j+2 ≤ t) (dp : 0 < D)
    (r : Rec s t H (fun i => z i + z (i+2)))
    (cap : ∀ i, s ≤ i → i ≤ t → -E ≤ z i ∧ z i ≤ D+E)
    (peak : H j = P ∨ H j = -P)
    (allH : Bounded s t P H) : P ≤ 3*D+4*E := by
  have h0 := r j (by omega) hi
  have h1 := r (j-1) (by omega) (by omega)
  have h2 := r (j-2) lo (by omega)
  change H j + H (j+1) - H (j+2) = z j + z (j+2) at h0
  change H (j-1) + H (j-1+1) - H (j-1+2) = z (j-1) + z (j-1+2) at h1
  change H (j-2) + H (j-2+1) - H (j-2+2) = z (j-2) + z (j-2+2) at h2
  rw [show j-1+1 = j by omega, show j-1+2 = j+1 by omega] at h1
  rw [show j-2+1 = j-1 by omega, show j-2+2 = j by omega] at h2
  have eq : 3*H j - H (j-2) - H (j+2) =
      z (j+2) + z (j+1) + z (j-1) - z (j-2) := by omega
  have a := cap (j+2) (by omega) hi
  have b := cap (j+1) (by omega) (by omega)
  have c := cap (j-1) (by omega) (by omega)
  have d := cap (j-2) lo (by omega)
  have l := allH (j-2) lo (by omega)
  have u := allH (j+2) (by omega) hi
  omega

private theorem shiftedCap {s t J D E : Int} {H z : Int → Int}
    (wide : s+3 ≤ t) (jn : 0 ≤ J) (dp : 0 < D) (en : 0 ≤ E)
    (r : Rec s t H (fun i => z i + z (i+2)))
    (zs : 0 ≤ z s ∧ z s ≤ D) (zt : 0 ≤ z t ∧ z t ≤ D)
    (bs : -J ≤ H s + z s ∧ H s + z s ≤ J)
    (bt : -J ≤ H t + z t ∧ H t + z t ≤ J)
    (cap : ∀ i, s ≤ i → i ≤ t → -E ≤ z i ∧ z i ≤ D+E) :
    Bounded s t (max (J+4*D+3*E) (3*D+4*E)) H := by
  obtain ⟨j,lo,hi,top⟩ := attain (show s < t by omega) (fun i => max (H i) (-H i))
  let P := max (H j) (-H j)
  have peak : H j = P ∨ H j = -P := by dsimp only [P]; omega
  have allH : Bounded s t P H := by
    intro i li ri
    have v : max (H i) (-H i) ≤ P := top i li ri
    omega
  have pcap : P ≤ max (J+4*D+3*E) (3*D+4*E) := by
    by_cases a : j = s
    · rw [a] at peak
      omega
    by_cases b : j = t
    · rw [b] at peak
      omega
    by_cases c : j = s+1
    · rw [c] at peak
      have e := startAbs wide jn dp en r (by omega) (by omega) zs cap
      omega
    by_cases d : j = t-1
    · rw [d] at peak
      have e := endPeak wide dp r bt cap peak allH
      omega
    have e := middlePeak (by omega) (by omega) dp r cap peak allH
    omega
  intro i li ri
  have v := allH i li ri
  omega

private theorem shortShift {s t J D : Int} {H z : Int → Int}
    (short : t ≤ s+2) (jn : 0 ≤ J) (dp : 0 < D)
    (r : Rec s t H (fun i => z i + z (i+2)))
    (zs : 0 ≤ z s ∧ z s ≤ D) (zt : 0 ≤ z t ∧ z t ≤ D)
    (bs : -J ≤ H s + z s ∧ H s + z s ≤ J)
    (bt : -J ≤ H t + z t ∧ H t + z t ≤ J) :
    Bounded s t (2*J+2*D) H := by
  intro i li ri
  by_cases a : i = s
  · rw [a]
    omega
  by_cases b : i = t
  · rw [b]
    omega
  have width : s+2 = t := by omega
  have h := r s (by omega) (by omega)
  change H s + H (s+1) - H (s+2) = z s + z (s+2) at h
  rw [width] at h
  rw [show i = s+1 by omega]
  omega

private theorem excursion {D E i C : Int} {z : Int → Int}
    (dp : 0 < D) (i2 : 2 ≤ i) (atE : z i = -E ∨ z i = D+E)
    (cap : -C ≤ err D z i - z i ∧ err D z i - z i ≤ C) :
    (i+1)*E ≤ C := by
  have sv := seqBounds i i2
  have l := Int.mul_nonneg (Int.le_of_lt dp) sv.1
  have u := Int.mul_le_mul_of_nonneg_left (show seq i ≤ i by omega) (Int.le_of_lt dp)
  rw [Int.mul_comm D i] at u
  rw [Int.add_mul, Int.one_mul]
  unfold err at cap
  rcases atE with e | e
  · rw [e, Int.mul_neg] at cap
    omega
  · rw [e, Int.mul_add] at cap
    omega

private theorem excursionGap {s i J D E : Int}
    (late : 2*J+5*D ≤ s) (si : s < i) (jn : 0 ≤ J) (d2 : 2 ≤ D) (ep : 0 < E) :
    max (J+4*D+3*E) (3*D+4*E) < (i+1)*E := by
  have a := Int.mul_le_mul_of_nonneg_left (show 1 ≤ E by omega) (show 0 ≤ i-2 by omega)
  have b := Int.mul_le_mul_of_nonneg_left (show 1 ≤ E by omega) (show 0 ≤ i-3 by omega)
  rw [Int.mul_one, Int.sub_mul] at a b
  rw [Int.add_mul, Int.one_mul]
  omega

private theorem forceBand {s t J D : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (st : s < t) (jn : 0 ≤ J) (dp : 0 < D)
    (large : s+3 ≤ t → 2 ≤ D) (late : 2*J+5*D ≤ s)
    (recZ : Rec s t z (carry D))
    (zs : 0 ≤ z s ∧ z s ≤ D) (zt : 0 ≤ z t ∧ z t ≤ D)
    (bs : -J ≤ err D z s ∧ err D z s ≤ J)
    (bt : -J ≤ err D z t ∧ err D z t ≤ J) :
    Band s t D z := by
  let H := fun i => err D z i - z i
  have r : Rec s t H (fun i => z i + z (i+2)) := shiftRec s2 recZ
  have l : -J ≤ H s + z s ∧ H s + z s ≤ J := by dsimp only [H]; omega
  have u : -J ≤ H t + z t ∧ H t + z t ≤ J := by dsimp only [H]; omega
  obtain ⟨j,lo,hi,top⟩ := attain st (fun i => max (-(z i)) (z i-D))
  let E := max (-(z j)) (z j-D)
  have cap : ∀ i, s ≤ i → i ≤ t → -E ≤ z i ∧ z i ≤ D+E := by
    intro i li ri
    have e : max (-(z i)) (z i-D) ≤ E := top i li ri
    omega
  by_cases ep : 0 < E
  · have atE : z j = -E ∨ z j = D+E := by dsimp only [E]; omega
    have sj : s < j := by
      by_cases e : j = s
      · rw [e] at atE
        omega
      · omega
    by_cases wide : s+3 ≤ t
    · have hb := shiftedCap wide jn dp (Int.le_of_lt ep) r zs zt l u cap
      have bad := excursion dp (by omega) atE (hb j lo hi)
      have gap := excursionGap late sj jn (large wide) ep
      omega
    · have hb := shortShift (by omega) jn dp r zs zt l u
      have bad := excursion dp (by omega) atE (hb j lo hi)
      have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ E by omega)
        (show 0 ≤ j+1 by omega)
      rw [Int.mul_one] at h
      omega
  · intro i li ri
    have a := cap i li ri
    omega

/-- On spans of at least three, controlling the shifted error saves a
full factor of K in the grid comparison. -/
theorem shiftedTight {s t J D : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (wide : s+3 ≤ t) (jn : 0 ≤ J) (dp : 0 < D)
    (recZ : Rec s t z (carry D)) (band : Band s t D z)
    (bs : -J ≤ err D z s ∧ err D z s ≤ J)
    (bt : -J ≤ err D z t ∧ err D z t ≤ J) :
    Bounded s t (J+4*D) (fun i => err D z i - z i) := by
  have r := shiftRec s2 recZ
  have l := band s (by omega) (by omega)
  have u := band t (by omega) (by omega)
  have cap : ∀ i, s ≤ i → i ≤ t → -(0:Int) ≤ z i ∧ z i ≤ D+0 := by
    intro i li ri
    have e := band i li ri
    omega
  have b := shiftedCap wide jn dp (Int.le_refl 0) r l u (by omega) (by omega) cap
  rw [show max (J+4*D+3*0) (3*D+4*0) = J+4*D by omega] at b
  exact b

private theorem scaleHit {q W K i r : Int} (wp : 0 < W)
    (hit : -(q*K) ≤ q*seq i-i*r ∧ q*seq i-i*r ≤ q*K) :
    -(K*(q*W)) ≤ q*W*seq i-i*(r*W) ∧ q*W*seq i-i*(r*W) ≤ K*(q*W) := by
  have a := Int.mul_le_mul_of_nonneg_left hit.1 (Int.le_of_lt wp)
  have b := Int.mul_le_mul_of_nonneg_left hit.2 (Int.le_of_lt wp)
  have e : W*(q*K) = K*(q*W) := by
    rw [Int.mul_left_comm W q, Int.mul_comm W K, Int.mul_left_comm q K]
  have d : W*(q*seq i-i*r) = q*W*seq i-i*(r*W) := by
    rw [Int.mul_sub, Int.mul_left_comm W q, ← Int.mul_assoc q W,
        Int.mul_left_comm W i, Int.mul_comm W r]
  rw [Int.mul_neg, e, d] at a
  rw [e, d] at b
  exact ⟨a,b⟩

private theorem agreeHit {i J D a x y : Int}
    (ip : 0 ≤ i) (late : 2*J+5*D < i)
    (hx : -(J+5*D) ≤ a-i*x ∧ a-i*x ≤ J+5*D)
    (hy : -J ≤ a-i*y ∧ a-i*y ≤ J) : x = y := by
  by_cases h : x < y
  · have e := Int.mul_nonneg ip (show 0 ≤ y-x-1 by omega)
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at e
    omega
  by_cases g : y < x
  · have e := Int.mul_nonneg ip (show 0 ≤ x-y-1 by omega)
    rw [Int.mul_sub, Int.mul_sub, Int.mul_one] at e
    omega
  omega

private theorem gridRefined {s t q W K : Int} {z : Int → Int}
    (s2 : 2 ≤ s) (wp : 0 < W)
    (late : 2*(K*(q*W))+5*(q*W) ≤ s)
    (short : t ≤ s+2 → W = 1)
    (atS : q*W ∣ q*z s)
    (band : Band s t (q*W) z)
    (tight : s+3 ≤ t → Bounded s t (K*(q*W)+4*(q*W))
      (fun i => err (q*W) z i - z i)) :
    Grid s t (q*W) q K z := by
  intro i li ri nearHit
  by_cases h : t ≤ s+2
  · rw [short h, Int.mul_one]
    exact Int.dvd_mul_right _ _
  by_cases e : i = s
  · rw [e]
    exact atS
  obtain ⟨r,_,_,hit⟩ := nearHit
  have v := scaleHit wp hit
  have b := tight (by omega) i li ri
  dsimp only at b
  have c := band i li ri
  have eq : z i = r*W := by
    refine agreeHit (i := i) (D := q*W) (J := K*(q*W)) (by omega) (by omega) ?_ v
    change -(K*(q*W)+5*(q*W)) ≤ err (q*W) z i ∧
      err (q*W) z i ≤ K*(q*W)+5*(q*W)
    omega
  refine ⟨r,?_⟩
  rw [eq, Int.mul_comm r W, Int.mul_assoc]

private theorem largeFib {q s t : Int} (qp : 0 < q) (wide : s+3 ≤ t) :
    2 ≤ q*F (t-s).toNat := by
  let n := (t-s).toNat-2
  have np : 1 ≤ n := by dsimp only [n]; omega
  have e : (t-s).toNat = n+2 := by dsimp only [n]; omega
  have a := fibPos np
  have b := fibPos (n := n+1) (by omega)
  have f : 2 ≤ F (t-s).toNat := by
    rw [e, fstep]
    omega
  have v := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
    (show 0 ≤ F (t-s).toNat by omega)
  rw [Int.one_mul] at v
  omega

private theorem shortFib {s t : Int} (st : s < t) (short : t ≤ s+2) :
    F (t-s).toNat = 1 := by
  have h : (t-s).toNat = 1 ∨ (t-s).toNat = 2 := by omega
  rcases h with e | e
  · exact (congrArg F e).trans (show F 1 = 1 by decide)
  · exact (congrArg F e).trans (show F 2 = 1 by decide)

/-- The inclusive cutoff works for every positive q and every positive
span. The left endpoint is on the grid by construction. -/
theorem liftRefined {s t q K : Int} (s2 : 2 ≤ s) (st : s < t)
    (qp : 0 < q) (kn : 0 ≤ K)
    (late : (2*K+5)*(q*F (t-s).toNat) ≤ s)
    (a : Near q K s) (b : Near q K t) :
    ∃ z, Frame s t (q*F (t-s).toNat) q K z := by
  let W := F (t-s).toNat
  have wp : 0 < W := fibPos (by omega)
  have dp := Int.mul_pos qp wp
  have jn := Int.mul_nonneg kn (Int.le_of_lt dp)
  have cutoff : 2*(K*(q*W))+5*(q*W) ≤ s := by
    rw [Int.add_mul, Int.mul_assoc 2 K] at late
    exact late
  obtain ⟨r,r0,r1,hitS⟩ := a
  obtain ⟨u,u0,u1,hitT⟩ := b
  obtain ⟨z,recZ,ls,lt⟩ := shoot (q := q) (r := r) (u := u) st
  change z s = r*W at ls
  change z t = u*W at lt
  change Rec s t z (carry (q*W)) at recZ
  have zs : 0 ≤ z s ∧ z s ≤ q*W := by
    rw [ls]
    exact ⟨Int.mul_nonneg r0 (Int.le_of_lt wp),
      Int.mul_le_mul_of_nonneg_right r1 (Int.le_of_lt wp)⟩
  have zt : 0 ≤ z t ∧ z t ≤ q*W := by
    rw [lt]
    exact ⟨Int.mul_nonneg u0 (Int.le_of_lt wp),
      Int.mul_le_mul_of_nonneg_right u1 (Int.le_of_lt wp)⟩
  have bs : -(K*(q*W)) ≤ err (q*W) z s ∧ err (q*W) z s ≤ K*(q*W) := by
    unfold err
    rw [ls]
    exact scaleHit wp hitS
  have bt : -(K*(q*W)) ≤ err (q*W) z t ∧ err (q*W) z t ≤ K*(q*W) := by
    unfold err
    rw [lt]
    exact scaleHit wp hitT
  have band := forceBand s2 st jn dp (largeFib (s := s) (t := t) qp) cutoff recZ zs zt bs bt
  have small : Bounded s t ((2*K+9)*(q*W)) (err (q*W) z) := by
    rw [Int.add_mul, Int.mul_assoc 2 K]
    refine boundaryWithCap (G := 3*(q*W)) st bs bt (errRec s2 recZ) ?_
      (by omega) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    intro i li ri
    have x := band i li (by omega)
    have y := band (i+1) (by omega) (by omega)
    omega
  have atS : q*W ∣ q*z s := by
    refine ⟨r,?_⟩
    rw [ls, Int.mul_comm r W, Int.mul_assoc]
  have grid := gridRefined (K := K) s2 wp cutoff (shortFib st) atS band
    (fun wide => shiftedTight s2 wide jn dp recZ band bs bt)
  exact ⟨z,s2,st,dp,qp,kn,recZ,band,small,grid⟩

end ReturnWindow
