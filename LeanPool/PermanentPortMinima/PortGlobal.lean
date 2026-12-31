/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortSmall
public import LeanPool.PermanentPortMinima.PortFive
public import LeanPool.PermanentPortMinima.PortFour
public import LeanPool.PermanentPortMinima.PortParity

/-!
# Integer permanent ports in arbitrary order

The lower bound uses the retained-core induction. The parity proof uses
two expansions of the same sum, with a duplicate row or column away
from the distinguished term. For sharpness, embed a four-label matrix
and restore the other labels as isolated unit entries.
-/

@[expose] public section
namespace PortGlobal
open PortPermanent PortPermanent.Peel

variable {n : Nat} {A : Matrix n n} {a b : Fin n} {c : Int}

/-- No small-core hypothesis is left. -/
theorem core (A : Matrix n n) (a b : Fin n) : CoreBound A a b :=
  Seven.core_of_five (Five.no_five_ten A a b)

theorem retained_lower {r s : List (Fin n)} (p : PortOn A r s a b c) :
    (remaining r).length + 6 ≤ support A r s :=
  p.lower_of_core (core A a b)

theorem support_lower (p : Port A a b c) : n + 6 ≤ nonzeroCount A :=
  Seven.lower_of_five p (Five.no_five_ten A a b)

/-- Even the retained transfer is even without any condition on the
whole permanent. One diagonal factor and the interior factor vanish. -/
theorem retained_even {r s : List (Fin n)} (p : CrossOn A r s a b c) :
    (2 : Int) ∣ c := by
  have h := Parity.crossed A r s a b a b p.distinct p.distinct p.ra p.rb p.ca p.cb
    (by rw [p.first, Int.zero_mul]) (by rw [p.interior, Int.zero_mul])
  rw [p.forward, p.backward] at h
  exact Parity.same_even h

theorem transfer_even (p : Port A a b c) : (2 : Int) ∣ c := p.even

namespace Pad

/-- An injection of the four labels, a left inverse and the remaining
labels. The two prescribed labels occupy positions zero and one. -/
structure Placement (a b : Fin n) where
  /-- The ambient label assigned to each of the four core indices. -/
  f : Fin 4 → Fin n
  /-- A map back to the core indices that inverts the placement on its image. -/
  g : Fin n → Fin 4
  /-- Reading back a placed core index recovers that index. -/
  gf : ∀ i, g (f i) = i
  /-- The first core index maps to port a. -/
  first : f 0 = a
  /-- The second core index maps to port b. -/
  second : f 1 = b
  /-- The list of ambient labels outside the image of the core. -/
  spare : List (Fin n)
  /-- The core image followed by the spare labels lists each ambient label exactly once. -/
  full : (List.finRange n).Perm (((List.finRange 4).map f) ++ spare)

theorem first_two {xs : List (Fin n)} (h : 2 ≤ xs.length) :
    ∃ i j t, xs = i :: j :: t := by
  cases xs with
  | nil => simp at h
  | cons i xs =>
    cases xs with
    | nil => simp at h
    | cons j t => exact ⟨i,j,t,rfl⟩

theorem place (size : 4 ≤ n) (ne : a ≠ b) : Nonempty (Placement a b) := by
  have len := Small.size [] ne (by simp) (by simp)
  rw [remaining_nil, List.length_finRange] at len
  obtain ⟨i,j,t,eq⟩ := first_two (show 2 ≤ (remaining [a,b]).length by omega)
  have full : (List.finRange n).Perm (a :: b :: i :: j :: t) := by
    have p := remaining_cons_perm [] b (by simp)
    rw [remaining_nil] at p
    have q := p.trans (List.Perm.cons b (remaining_cons_perm [b] a (by simp [ne])))
    rw [eq] at q
    exact q.trans (List.Perm.swap _ _ _)
  have nd := full.nodup_iff.mp (List.nodup_finRange n)
  obtain ⟨ha,rest⟩ := List.nodup_cons.mp nd
  obtain ⟨hb,rest'⟩ := List.nodup_cons.mp rest
  have hi := (List.nodup_cons.mp rest').1
  have ia : i ≠ a := by intro h; subst i; simp at ha
  have ib : i ≠ b := by intro h; subst i; simp at hb
  have ja : j ≠ a := by intro h; subst j; simp at ha
  have jb : j ≠ b := by intro h; subst j; simp at hb
  have ji : j ≠ i := by intro h; subst j; simp at hi
  let f : Fin 4 → Fin n := fun x => ([a,b,i,j] : List (Fin n)).get x
  let g : Fin n → Fin 4 := fun x =>
    if x = a then 0 else if x = b then 1 else if x = i then 2 else 3
  refine ⟨⟨f, g, ?_, rfl, rfl, t, ?_⟩⟩
  · intro x
    have cases_x := List.mem_finRange x
    rw [PortFamily.full_labels] at cases_x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at cases_x
    rcases cases_x with rfl | rfl | rfl | rfl
    · change g a = 0
      simp [g]
    · change g b = 1
      simp [g, Ne.symm ne]
    · change g i = 2
      simp [g, ia, ib]
    · change g j = 3
      simp [g, ja, jb, ji]
  · rw [PortFamily.full_labels]
    exact full

/-- These are positions of an identity block, including both zero tails. -/
def Units (A : Matrix n n) (t : List (Fin n)) : Prop :=
  ∀ i, i ∈ t → A i i = 1 ∧ Off A [] i i ∧ Off (transpose A) [] i i

namespace Placement

variable (p : Placement a b)

theorem count : n = 4 + p.spare.length := by
  simpa only [List.length_append, List.length_map, List.length_finRange] using p.full.length_eq

theorem nodup : p.spare.Nodup :=
  (List.nodup_append.mp (p.full.nodup_iff.mp (List.nodup_finRange n))).2.1

theorem cover : (remaining p.spare).Perm ((List.finRange 4).map p.f) := by
  obtain ⟨nd,_,disj⟩ := List.nodup_append.mp (p.full.nodup_iff.mp (List.nodup_finRange n))
  apply (List.perm_ext_iff_of_nodup (remaining_nodup p.spare) nd).mpr
  intro x
  rw [mem_remaining]
  have hit := List.mem_append.mp (p.full.mem_iff.mp (List.mem_finRange x))
  exact ⟨fun hx => hit.resolve_right hx, fun hx hy => disj x hx x hy rfl⟩

/-- Embed the four-by-four block and put isolated unit entries on the remaining diagonal. -/
def extend (M : Matrix 4 4) : Matrix n n := fun i j =>
  if p.f (p.g i) = i ∧ p.f (p.g j) = j then M (p.g i) (p.g j)
  else if i = j then 1 else 0

theorem entry (M : Matrix 4 4) (i j : Fin 4) :
    p.extend M (p.f i) (p.f j) = M i j := by
  simp [extend, p.gf]

theorem retained (i : Fin 4) : p.f i ∉ p.spare :=
  (mem_remaining p.spare (p.f i)).mp
    (p.cover.mem_iff.mpr (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))

theorem units (M : Matrix 4 4) : Units (p.extend M) p.spare := by
  intro i hi
  have outside : p.f (p.g i) ≠ i := by
    intro e
    apply p.retained (p.g i)
    rw [e]
    exact hi
  refine ⟨by simp [extend, outside], ?_, ?_⟩
  · intro j _ ne
    simp [extend, outside, Ne.symm ne]
  · intro j _ ne
    simp [transpose_apply, extend, outside, ne]

/-- A simultaneous substitution on lists commutes with expansion.
The erased copy of a chosen column is matched up to permutation. -/
theorem mapped (M : Matrix 4 4) (rs cs : List (Fin 4)) :
    permanentOn (p.extend M) (rs.map p.f) (cs.map p.f) = permanentOn M rs cs := by
  induction rs generalizing cs with
  | nil => cases cs <;> rfl
  | cons i rs ih =>
    rw [List.map_cons, expand, List.map_map, expand M]
    apply Laplace.sum_congr
    intro j hj
    have hit : p.f j ∈ cs.map p.f := List.mem_map.mpr ⟨j,hj,rfl⟩
    have e : (cs.map p.f).Perm (p.f j :: (cs.erase j).map p.f) :=
      (List.perm_cons_erase hj).map p.f
    have cut := ((List.perm_cons_erase hit).symm.trans e).cons_inv
    change p.extend M (p.f i) (p.f j) *
      permanentOn (p.extend M) (rs.map p.f) ((cs.map p.f).erase (p.f j)) =
        M i j * permanentOn M rs (cs.erase j)
    rw [p.entry, permanentOn_perm_cols (p.extend M) _ cut, ih]

theorem drop {t : List (Fin n)} {d : List (Fin 4)} {x : Fin n} {i : Fin 4}
    (eq : (remaining t).Perm ((remaining d).map p.f)) (fx : p.f i = x)
    (hx : x ∉ t) (hi : i ∉ d) :
    (remaining (x :: t)).Perm ((remaining (i :: d)).map p.f) := by
  have h := ((remaining_cons_perm t x hx).symm.trans eq).trans
    ((remaining_cons_perm d i hi).map p.f)
  rw [List.map_cons, fx] at h
  exact h.cons_inv

theorem minor_eq (M : Matrix 4 4)
    {r s : List (Fin n)} {u v : List (Fin 4)}
    (hr : (remaining r).Perm ((remaining u).map p.f))
    (hs : (remaining s).Perm ((remaining v).map p.f)) :
    minor (p.extend M) r s = minor M u v :=
  (permanentOn_perm (p.extend M) hr hs).trans (p.mapped M _ _)

theorem port {M : Matrix 4 4} (q : Port M 0 1 c) :
    PortOn (p.extend M) p.spare p.spare a b c := by
  have base : (remaining p.spare).Perm ((remaining []).map p.f) := by
    rw [remaining_nil]
    exact p.cover
  have ha := p.retained 0
  have hb := p.retained 1
  rw [p.first] at ha
  rw [p.second] at hb
  have ne : a ≠ b := by
    intro e
    have h := congrArg p.g (p.first.trans (e.trans p.second.symm))
    rw [p.gf, p.gf] at h
    exact q.distinct h
  have left := p.drop base p.first ha (by simp)
  have right := p.drop base p.second hb (by simp)
  have both := p.drop right p.first (by simp [ne,ha])
    (fun hit => q.distinct (List.mem_singleton.mp hit))
  exact ⟨⟨ne, ha, hb, ha, hb, rfl,
    (p.minor_eq M left left).trans q.first,
    (p.minor_eq M right right).trans q.second,
    (p.minor_eq M both both).trans q.interior,
    (p.minor_eq M left right).trans q.forward,
    (p.minor_eq M right left).trans q.backward, q.nonzero⟩,
    (p.minor_eq M base base).trans ((minor_nil M).trans q.whole)⟩

theorem support_eq (M : Matrix 4 4) :
    support (p.extend M) p.spare p.spare = nonzeroCount M := by
  rw [← support_nil M]
  unfold support
  rw [remaining_nil]
  have changeRows (B : Matrix n n) (xs : List (Fin n)) :
      supportOn B (remaining p.spare) xs = supportOn B ((List.finRange 4).map p.f) xs :=
    mass_perm p.cover (row B xs)
  rw [changeRows, supportOn_transpose (p.extend M), changeRows,
    ← supportOn_transpose (p.extend M)]
  have rowEq (i : Fin 4) : row (p.extend M) ((List.finRange 4).map p.f) (p.f i) =
      row M (List.finRange 4) i := by
    simp only [row, mass, List.map_map, Function.comp_def, p.entry]
  simp only [supportOn, mass, List.map_map, Function.comp_def, rowEq]

end Placement


/-- Insert one isolated unit entry. Its factor is one in all six
permanents and its two zero tails give an exact support increment. -/
theorem restore {i : Fin n} {t : List (Fin n)}
    (p : PortOn A (i :: t) (i :: t) a b c) (hi : i ∉ t) (one : A i i = 1)
    (r : Off A [] i i) (s : Off (transpose A) [] i i) :
    PortOn A t t a b c ∧ support A t t = support A (i :: t) (i :: t) + 1 := by
  have rowOff : Off A t i i := fun k _ h => r k (by simp) h
  have colOff : Off (transpose A) t i i := fun k _ h => s k (by simp) h
  have same (u v : List (Fin n)) (hu : i ∉ u) (hv : i ∉ v) :
      minor A (u ++ t) (v ++ t) = minor A (u ++ (i :: t)) (v ++ (i :: t)) := by
    have step := factor (A := A) hi hi (Or.inl rowOff) u v hu hv
    rw [one, Int.one_mul] at step
    exact step
  have ha : a ∉ t := fun h => p.ra (List.mem_cons_of_mem _ h)
  have hb : b ∉ t := fun h => p.rb (List.mem_cons_of_mem _ h)
  have ia : i ≠ a := fun e => p.ra (List.mem_cons.mpr (.inl e.symm))
  have ib : i ≠ b := fun e => p.rb (List.mem_cons.mpr (.inl e.symm))
  have la : i ∉ [a] := by simp [ia]
  have lb : i ∉ [b] := by simp [ib]
  have both : i ∉ [a,b] := by simp [ia,ib]
  have nz : A i i ≠ 0 := by omega
  exact ⟨⟨⟨p.distinct, ha, hb, ha, hb, rfl,
      (same [a] [a] la la).trans p.first,
      (same [b] [b] lb lb).trans p.second,
      (same [a,b] [a,b] both both).trans p.interior,
      (same [a] [b] la lb).trans p.forward,
      (same [b] [a] lb la).trans p.backward, p.nonzero⟩,
      (same [] [] (by simp) (by simp)).trans p.whole⟩,
    (drop_one_iff A t t i i hi hi nz).mpr ⟨rowOff,colOff⟩⟩

theorem grow {t : List (Fin n)} (p : PortOn A t t a b c) (nd : t.Nodup)
    (units : Units A t) :
    Port A a b c ∧ nonzeroCount A = support A t t + t.length := by
  induction t with
  | nil =>
    refine ⟨⟨p.distinct, (minor_nil A).symm.trans p.whole, p.first, p.second,
      p.interior, p.forward, p.backward, p.nonzero⟩, ?_⟩
    rw [support_nil, List.length_nil, Nat.add_zero]
  | cons i t ih =>
    obtain ⟨hi,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨one,r,s⟩ := units i (List.mem_cons_self ..)
    obtain ⟨q,count⟩ := restore p hi one r s
    obtain ⟨result,total⟩ := ih q rest (fun x hx => units x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons]
    exact ⟨result, by omega⟩

/-- Any prescribed four-label solution can be embedded at the prescribed
ambient pair, with exactly one extra nonzero per unused label. -/
theorem lift_four (size : 4 ≤ n) (ne : a ≠ b) {M : Matrix 4 4}
    (q : Port M 0 1 c) :
    ∃ B : Matrix n n, Port B a b c ∧ nonzeroCount B = nonzeroCount M + (n - 4) := by
  obtain ⟨p⟩ := place size ne
  obtain ⟨port,total⟩ := grow (p.port q) p.nodup (p.units M)
  have len := p.count
  rw [p.support_eq] at total
  exact ⟨p.extend M, port, by omega⟩

end Pad

/-- An explicit sufficiency statement without a supplied matrix or
any restriction on how a competitor may use the other positions. -/
theorem attain (size : 4 ≤ n) (ne : a ≠ b) (nz : c ≠ 0) (even : (2 : Int) ∣ c) :
    ∃ A : Matrix n n, Port A a b c ∧ nonzeroCount A = n + 6 := by
  have distinct : (0 : Fin 4) ≠ 1 := by omega
  obtain ⟨M,q,ten,_,_⟩ := (PortFour.classification 0 1 c).2.2 ⟨distinct,nz,even⟩
  obtain ⟨B,p,count⟩ := Pad.lift_four size ne q
  exact ⟨B,p,by omega⟩

theorem necessary (p : Port A a b c) :
    4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c :=
  ⟨PortFamily.order_bound A a b c p, p.distinct, p.nonzero, transfer_even p⟩

theorem possible (a b : Fin n) (c : Int) :
    (∃ A : Matrix n n, Port A a b c) ↔
      4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c := by
  constructor
  · rintro ⟨_,p⟩
    exact necessary p
  · rintro ⟨size,ne,nz,even⟩
    obtain ⟨B,p,_⟩ := attain size ne nz even
    exact ⟨B,p⟩

theorem exact_support (a b : Fin n) (c : Int) :
    (∃ A : Matrix n n, Port A a b c ∧ nonzeroCount A = n + 6) ↔
      4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c := by
  constructor
  · rintro ⟨_,p,_⟩
    exact necessary p
  · rintro ⟨size,ne,nz,even⟩
    exact attain size ne nz even

/-- The minimum is attained separately at every feasible prescribed
pair and transfer. All competitors of that order, pair and transfer
are allowed, independently of their support and entry magnitudes. -/
theorem classification (a b : Fin n) (c : Int) :
    ((∃ A : Matrix n n, Port A a b c) ↔
      4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) ∧
    (∀ A : Matrix n n, Port A a b c → n + 6 ≤ nonzeroCount A) ∧
    ((4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c) →
      ∃ A : Matrix n n, Port A a b c ∧ nonzeroCount A = n + 6 ∧
        ∀ B : Matrix n n, Port B a b c → nonzeroCount A ≤ nonzeroCount B) := by
  refine ⟨possible a b c, fun _ p => support_lower p, ?_⟩
  intro good
  obtain ⟨M,p,total⟩ := (exact_support a b c).mpr good
  refine ⟨M,p,total,?_⟩
  intro B q
  rw [total]
  exact support_lower q

/-- Identify the minimum even when a candidate size is supplied as
an input. The first conjunct prevents vacuity for infeasible inputs. -/
theorem minimum_iff (a b : Fin n) (c : Int) (m : Nat) :
    ((∃ A : Matrix n n, Port A a b c ∧ nonzeroCount A = m) ∧
      (∀ B : Matrix n n, Port B a b c → m ≤ nonzeroCount B)) ↔
    4 ≤ n ∧ a ≠ b ∧ c ≠ 0 ∧ (2 : Int) ∣ c ∧ m = n + 6 := by
  constructor
  · rintro ⟨⟨M,p,total⟩,least⟩
    obtain ⟨size,ne,nz,even⟩ := necessary p
    have low := support_lower p
    obtain ⟨B,q,eq⟩ := attain size ne nz even
    have high := least B q
    exact ⟨size,ne,nz,even,by omega⟩
  · rintro ⟨size,ne,nz,even,rfl⟩
    exact ⟨attain size ne nz even, fun _ p => support_lower p⟩

/-- Existence with the pair also quantified, including orders zero and one. -/
theorem order_iff (n : Nat) (c : Int) :
    (∃ (a b : Fin n) (A : Matrix n n), Port A a b c ∧ nonzeroCount A = n + 6) ↔
      4 ≤ n ∧ c ≠ 0 ∧ (2 : Int) ∣ c := by
  constructor
  · rintro ⟨a,b,A,p,_⟩
    obtain ⟨size,_,nz,even⟩ := necessary p
    exact ⟨size,nz,even⟩
  · rintro ⟨size,nz,even⟩
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have ne : a ≠ b := by
      intro eq
      have e := congrArg Fin.val eq
      change 0 = 1 at e
      omega
    exact ⟨a,b,attain size ne nz even⟩

end PortGlobal
end
