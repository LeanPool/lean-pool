/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelBits
public import LeanPool.SunFourSquareCubic.A273568Probes
public import LeanPool.SunFourSquareCubic.A273568Supply
public import LeanPool.SunFourSquareCubic.A273568GridLift

/-! # Panel Proof -/

@[expose] public section

namespace Sun273568.Panels
open Geo Sun273568.Field


lemma sqs_ok {p k j : ℕ} (hj : j ≤ k) (h : j ≠ 0) :
    (sqs p k).testBit (j ^ 2 % p) = true := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [sqs,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : j = n + 1
    · right; simp [e,Nat.one_shiftLeft]
    · exact .inl (ih (by omega))

lemma to_dir {q i t : ℕ} {v : Vec} {D : List Vec}
    (hd : (List.range (q + 1)).map (hintDir t) = D) (h : hintHit q t v i = true) :
    i < q + 1 ∧ Meets q D v i := by
  rw [hintHit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have he : (List.range (q + 1))[i]? = some i := by simp [h.1]
  refine ⟨h.1,?_⟩
  simp only [Meets,dir,← hd,List.getElem?_map, Nat.add_sub_cancel,he]
  exact Int.dvd_of_emod_eq_zero h.2

lemma probe_good {p t h : ℕ} {v : Vec} {D : List Vec}
    (hd : (List.range (p + 1)).map (hintDir t) = D) (hh : probeOK p t v h = true)
    (hs : Grid.Square v p true) : Supply p true D v := by
  obtain ⟨j,hj,hne,he⟩ := hs
  have heq : (-dot v v % (p : ℤ)).toNat = j ^ 2 % p := by
    have eq : (j : ℤ) ^ 2 ≡ -dot v v [ZMOD (p : ℤ)] := by
      simpa using he.add_left (-dot v v)
    rw [show -dot v v % (p : ℤ) = (j : ℤ) ^ 2 % (p : ℤ) from eq.symm]
    have hcast : (j : ℤ) ^ 2 % (p : ℤ) = ((j ^ 2 % p : ℕ):ℤ) := by push_cast; rfl
    rw [hcast,Int.toNat_natCast]
  simp only [probeOK,heq,sqs_ok (show j ≤ p - 1 by omega) (hne rfl),Bool.not_true,
    Bool.false_or,Bool.and_eq_true,bne_iff_ne] at hh
  obtain ⟨hi,hii⟩ := to_dir hd hh.1.2
  obtain ⟨hj,hjj⟩ := to_dir hd hh.2
  rcases Nat.lt_or_gt_of_ne hh.1.1 with lt|lt
  · exact ⟨_,_,hj,lt,hjj,hii⟩
  · exact ⟨_,_,hi,lt,hii,hjj⟩

lemma lookup_row {p t i : ℕ} {L : List (ℕ × ℕ)} (h : checkRows p t L = true)
    (hi : i ∈ L.map Prod.fst) : ∃ y, checkRow p t 1 i y = true := by
  induction L with
  | nil => simp at hi
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [checkRows,Bool.and_eq_true] at h
    rw [List.map_cons,List.mem_cons] at hi
    rcases hi with rfl|hi
    · exact ⟨y,h.1⟩
    exact ih h.2 hi

lemma on_probes {p t top : ℕ} {L : List (ℕ × ℕ)} {D : List Vec} {v : Vec}
    (hp : Nat.Prime p) (h : checkSupply p D t top L = true)
    (hv : v ∈ probes p) (hs : Grid.Square v p true) : Supply p true D v := by
  simp only [checkSupply,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd,hl⟩,ha⟩,hb⟩,hc⟩ := h
  simp only [probes,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap] at hv
  rcases hv with (rfl|rfl|⟨z,hz,rfl⟩)|⟨y,hy,z,hz,rfl⟩
  · obtain ⟨j,hj,hn,he⟩ := hs
    have hh : (p : ℤ) ∣ (j : ℤ) ^ 2 := by simpa [dot] using Int.modEq_zero_iff_dvd.mp he
    have hdiv := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hh
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (hn rfl)) hj
      (Int.natCast_dvd_natCast.mp hdiv)).elim
  · exact probe_good hd ha hs
  · exact probe_good hd (List.all_eq_true.mp hb z hz) hs
  · obtain ⟨w,hw⟩ := lookup_row hc (i:=y) (by rwa [hl])
    exact probe_good hd (List.all_eq_true.mp hw z hz) hs

lemma pull {p : ℕ} {D : List Vec} {v : Vec} {k : ℤ} (hk : IsCoprime (p : ℤ) k) (i : ℕ)
    (hi : Meets p D (cut p (scale k v)) i) : Meets p D v i := by
  have h := (cut_right p (dir D (i + 1)) (scale k v)).dvd_iff.mp hi
  rw [scale_dot] at h
  exact hk.dvd_of_dvd_mul_left h

/-- The gives condition used in the panel proof argument. -/
def Gives (p : ℕ) (D : List Vec) : Prop :=
  ∀ z : Vec, Grid.Square z p true → Supply p true D z

theorem gives {p t top : ℕ} {L : List (ℕ × ℕ)} {D : List Vec} (hp : Nat.Prime p)
    (h : checkSupply p D t top L = true) : Gives p D := by
  intro v hv
  obtain ⟨j,hj,hn,he⟩ := hv
  obtain ⟨k,hk,ht⟩ := Field.normalize hp v
  obtain ⟨l,hl,el⟩ := Int.existsUnique_equiv_nat (k * j) (show (0 : ℤ)<p by exact_mod_cast hp.pos)
  have e := (cut_dot p (scale k v) (scale k v)).add (el.pow 2)
  rw [dot_scale,scale_dot,show k * (k * dot v v) + (k * j) ^ 2 = k ^ 2 * (dot v v + (j : ℤ) ^ 2)
    by ring] at e
  have hz : Grid.Square (cut p (scale k v)) p true := by
    refine ⟨l,by omega,?_,e.trans (by simpa using he.mul_left (k ^ 2))⟩
    rintro _ rfl
    have hn0 : ¬ (p : ℤ) ∣ (j : ℤ) :=
      fun d => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (hn rfl)) hj
        (Int.natCast_dvd_natCast.mp d)
    exact hn0 (hk.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp (by simpa using el.symm)))
  obtain ⟨i,j,hi,hj,hu,hv⟩ := on_probes hp h ht hz
  exact ⟨i,j,hi,hj,pull hk _ hu,pull hk _ hv⟩

end Sun273568.Panels
namespace Sun273568.Panels
open Sun273568.Field


lemma actual {p : ℕ} {z d : Vec} {D : List Vec}
    (hl : D.length = p + 1) (h : d ∈ hits p z D) :
    ∃ i < p + 1, dir D (i + 1) = d ∧ Meets p D z i := by
  rw [hits,List.mem_filter,beq_iff_eq] at h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h.1
  have hd : dir D (i + 1) = d := by
    simp [dir, List.getElem?_eq_getElem hi, he]
  exact ⟨i,by omega,hd,by rw [Meets,hd];exact Int.dvd_of_emod_eq_zero h.2⟩

lemma from_table {p : ℕ} {z : Vec} {D : List Vec} {s : Bool} (hp : p.Prime)
    (ht : table p D = true) (hl : D.length = p + 1)
    (h : Grid.Square z p s) : Supply p s D z := by
  let N := (dot z z).toNat
  have hv : dot z z = (N : ℤ) := by
    have hn : 0 ≤ dot z z := by
      simp only [dot,← sq]
      positivity
    exact (Int.toNat_of_nonneg hn).symm
  obtain ⟨a,ha,hne,he⟩ := h
  rw [hv] at he
  have hr : Available p N s :=
    ⟨a,Int.modEq_zero_iff_dvd.mp he,fun hs hd =>
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (hne hs)) ha (Int.natCast_dvd_natCast.mp hd)⟩
  obtain ⟨hh,hd⟩ := Field.supply hp ht z hv hr
  generalize e : hits p z D = L at *
  rcases L with _|⟨d,L⟩
  · cases s <;> simp at hh
  obtain ⟨i,hi,ei,mi⟩ := actual hl (z:=z) (d:=d) (by rw [e];simp)
  cases s with
  | false => exact ⟨i,i,hi,rfl,mi,mi⟩
  | true =>
    rcases L with _|⟨b,l⟩
    · simp at hh
    obtain ⟨j,hj,ej,mj⟩ := actual hl (z:=z) (d:=b) (by rw [e];simp)
    have hne' : i ≠ j := by
      intro eq
      subst j
      exact (List.nodup_cons.mp hd).1 (by rw [← ei,ej];simp)
    rcases Nat.lt_or_gt_of_ne hne' with hlt|hlt
    · exact ⟨j,i,hj,hlt,mj,mi⟩
    · exact ⟨i,j,hi,hlt,mi,mj⟩

lemma divides {q : ℤ} {M : Mat} {d z : Vec} (h : multiple q M d = true)
    (hd : q ∣ dot d z) :
    q ∣ dot M.1 z ∧ q ∣ dot M.2.1 z ∧ q ∣ dot M.2.2 z :=
  Geo.rows_ok h (Eq.trans (Geo.cut_right q d z) (Int.emod_eq_zero_of_dvd hd))

lemma checked {p C : ℕ} {D : List Vec} {x z b r : Vec} {a : Entry}
    (cop : IsCoprime 15 (p : ℤ)) (h : valid p D C x b r a = true)
    (h₃ : 3 ∣ dot (dir dirs3 a.i) z) (h₅ : 5 ∣ dot (dir dirs5 a.j) z)
    (hp : (p : ℤ) ∣ dot (dir D a.k) z) :
    Grid.Works C (15 * (p : ℤ)) x z b r a.mat := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ho,h3⟩,h5⟩,hr⟩,hf⟩,hg⟩,hw⟩,hj⟩,hu⟩,he⟩ := h
  obtain ⟨u,v,w⟩ := divides h3 h₃
  obtain ⟨u',v',w'⟩ := divides h5 h₅
  obtain ⟨u'',v'',w''⟩ := divides hr hp
  have join (y : ℤ) (ha : 3 ∣ y) (hb : 5 ∣ y) (hc : (p : ℤ) ∣ y) :
      15 * (p : ℤ) ∣ y := cop.mul_dvd (by omega) hc
  simp only [Geo.lo,Geo.hi,Int.natCast_natAbs] at hw hj hu he
  exact ⟨ho,join _ u u' u'',join _ v v' v'',join _ w w' w'',hf,hg,hw,hj,hu,he⟩

/-- The face cert data for the panel proof construction. -/
def FaceCert (p : ℕ) (s : Bool) (D : List Vec) (C : ℕ) (x : Vec) :=
  ∀ b r : Vec, ((b = (1,0,0) ∨ b = (-1,0,0)) ∧ r = (0, 1, 1)) ∨
    ((b = (0,1,0) ∨ b = (0,-1,0)) ∧ r = (1,0,1)) ∨
    ((b = (0,0,1) ∨ b = (0,0,-1)) ∧ r = (1,1,0)) → ∃ T, certify p D C s x b r T = true

theorem tiling {p C : ℕ} {s : Bool} {D : List Vec} {x z b r : Vec}
    (hl : D.length = p + 1) (hp : p < 256) (cop : IsCoprime 15 (p : ℤ))
    (s3 : Supply 3 false dirs3 z) (s5 : Supply 5 s dirs5 z) (sp : Supply p true D z)
    {T : Tree} (h : certify p D C s x b r T = true) : Grid.Tiling C (15 * (p : ℤ)) x z r b := by
  induction T generalizing b with
  | leaf l =>
    rw [certify,Bool.and_eq_true] at h
    obtain ⟨a,ha,h3,h5,hr⟩ := select hl hp s3 s5 sp h.2
    exact .done (checked cop (List.all_eq_true.mp h.1 a ha) h3 h5 hr)
  | split _ _ _ _ ia ib ic id =>
    simp only [certify,Bool.and_eq_true] at h
    exact .split (ia h.1.1.1) (ib h.1.1.2) (ic h.1.2) (id h.2)

/-- The complete condition used in the panel proof argument. -/
def Complete (p : ℕ) : Prop :=
  ∀ s : Bool, ∀ x ∈ Geo.labels, ∀ z : Vec, Grid.Local z p s →
    Grid.Faces (Strips.cost p s) (15 * (p : ℤ)) x z

theorem conclude {p : ℕ} {D : List Vec} (hl : D.length = p + 1) (hp : p < 256)
    (cop : IsCoprime 15 (p : ℤ)) (giv : Gives p D)
    (certs : ∀ s : Bool, ∀ x ∈ Geo.labels, FaceCert p s D (Strips.cost p s) x) :
    Complete p := by
  intro s x hx z hz b r hr
  obtain ⟨_,h3,h5,hp'⟩ := hz
  have hs3 : Grid.Square z 3 false := ⟨0,by decide,by simp,by simpa using h3⟩
  obtain ⟨T,hT⟩ := certs s x hx b r hr
  exact tiling hl hp cop (from_table (by decide) ok3 (by rfl) hs3)
    (from_table (by decide) ok5 (by rfl) h5) (giv z hp') hT
end Sun273568.Panels
