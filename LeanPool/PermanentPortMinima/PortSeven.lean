/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortPeel

/-!
# Sparse retained cores cannot have fewer than twice as many entries as rows

During descent the distinguished row and column labels move independently.
Only the zero pattern of the four one-pair minors is needed. Their nonzero
values need not agree. No connected-component decomposition is required.
-/

@[expose] public section
namespace PortPermanent.Peel.Seven

variable {n : Nat}

/-- A putative counterexample on the retained rectangle. The row ports are
x and y. The column ports are u and v. -/
structure Frame (A : Matrix n n) (r s : List (Fin n)) (x y u v : Fin n) : Prop where
  /-- The two designated row labels are distinct. -/
  xy : x ≠ y
  /-- The two designated column labels are distinct. -/
  uv : u ≠ v
  /-- Row x is retained. -/
  rx : x ∉ r
  /-- Row y is retained. -/
  ry : y ∉ r
  /-- Column u is retained. -/
  cu : u ∉ s
  /-- Column v is retained. -/
  cv : v ∉ s
  /-- The retained row and column counts agree. -/
  square : (remaining r).length = (remaining s).length
  /-- The permanent of the retained submatrix is zero. -/
  whole : minor A r s = 0
  /-- Further deletion of row x and column u gives zero permanent. -/
  xu : minor A (x :: r) (u :: s) = 0
  /-- Further deletion of row y and column v gives zero permanent. -/
  yv : minor A (y :: r) (v :: s) = 0
  /-- Further deletion of row x and column v gives nonzero permanent. -/
  xv : minor A (x :: r) (v :: s) ≠ 0
  /-- Further deletion of row y and column u gives nonzero permanent. -/
  yu : minor A (y :: r) (u :: s) ≠ 0
  /-- Each retained row other than x and y has degree at least two. -/
  rows : Thick A r s x y
  /-- Each retained column other than u and v has degree at least two. -/
  cols : Thick (transpose A) s r u v
  /-- The support size is strictly less than twice the retained order. -/
  sparse : support A r s < 2 * (remaining r).length

variable {A : Matrix n n} {r s : List (Fin n)} {x y u v i j : Fin n}

theorem Frame.flip (p : Frame A r s x y u v) : Frame A r s y x v u := by
  refine ⟨Ne.symm p.xy, Ne.symm p.uv, p.ry, p.rx, p.cv, p.cu, p.square,
    p.whole, p.yv, p.xu, p.yu, p.xv, ?_, ?_, p.sparse⟩
  · intro k hk
    exact p.rows k ⟨hk.kept, hk.neB, hk.neA⟩
  · intro k hk
    exact p.cols k ⟨hk.kept, hk.neB, hk.neA⟩

theorem Frame.dual (p : Frame A r s x y u v) : Frame (transpose A) s r u v x y := by
  refine ⟨p.uv, p.xy, p.cu, p.cv, p.rx, p.ry, p.square.symm,
    (minor_transpose A r s).symm.trans p.whole,
    (minor_transpose A (x :: r) (u :: s)).symm.trans p.xu,
    (minor_transpose A (y :: r) (v :: s)).symm.trans p.yv,
    ?_, ?_, p.cols, p.rows, ?_⟩
  · exact fun h => p.yu ((minor_transpose A (y :: r) (u :: s)).trans h)
  · exact fun h => p.xv ((minor_transpose A (x :: r) (v :: s)).trans h)
  · rw [← support_transpose A r s, ← p.square]
    exact p.sparse

theorem Frame.hit_x (p : Frame A r s x y u v) :
    ∃ j, j ∉ s ∧ j ≠ u ∧ A x j ≠ 0 :=
  hit (show minor A (y :: r) (u :: s) = minor A (y :: r) (u :: s) from rfl)
    p.yu (show x ∉ y :: r by simp [p.xy, p.rx])

theorem Frame.positive (p : Frame A r s x y u v) : 1 ≤ degree A s x := by
  obtain ⟨k, hk, _, nz⟩ := p.hit_x
  rw [degree_step A s x k hk, mark_one nz]
  omega

theorem Frame.low (p : Frame A r s x y u v) :
    degree A s x ≤ 1 ∨ degree A s y ≤ 1 := by
  by_cases hx : degree A s x ≤ 1
  · exact .inl hx
  by_cases hy : degree A s y ≤ 1
  · exact .inr hy
  have ge : 2 * (remaining r).length ≤ support A r s := by
    refine mass_ge_two (remaining r) (degree A s) ?_
    intro k hk
    by_cases kx : k = x
    · subst k
      omega
    by_cases ky : k = y
    · subst k
      omega
    exact p.rows k ⟨(mem_remaining r k).mp hk, kx, ky⟩
  exact False.elim ((Nat.not_lt_of_ge ge) p.sparse)

/-- One internal row of degree at least three spends all the available
excess above the two port minima and the internal degree-two minima. -/
theorem Frame.high (p : Frame A r s x y u v) (hi : Inside r x y i)
    (big : 3 ≤ degree A s i) :
    degree A s x = 1 ∧ degree A s y = 1 ∧ degree A s i = 3 ∧
      ∀ k, Inside r x y k → k ≠ i → degree A s k = 2 := by
  have hy : y ∉ x :: r := by simp [Ne.symm p.xy, p.ry]
  have ir : i ∉ y :: x :: r := by simp [hi.kept, hi.neA, hi.neB]
  have lx := size_step r x p.rx
  have ly := size_step (x :: r) y hy
  have li := size_step (y :: x :: r) i ir
  have vx := p.positive
  have vy := p.flip.positive
  have lo : ∀ k, k ∈ remaining (i :: y :: x :: r) → 2 ≤ degree A s k := by
    intro k hk
    have out := (mem_remaining (i :: y :: x :: r) k).mp hk
    exact internal_degrees p.rows k ((mem_remaining (y :: x :: r) k).mpr
      (fun bad => out (List.mem_cons_of_mem _ bad)))
  have tail : 2 * (remaining (i :: y :: x :: r)).length ≤ support A (i :: y :: x :: r) s :=
    mass_ge_two _ (degree A s) lo
  have sp := p.sparse
  rw [support_row A r s x p.rx, support_row A (x :: r) s y hy,
    support_row A (y :: x :: r) s i ir] at sp
  have eq : support A (i :: y :: x :: r) s =
      2 * (remaining (i :: y :: x :: r)).length := by omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk ne
  exact mass_eq_two _ (degree A s) lo eq k
    ((mem_remaining (i :: y :: x :: r) k).mpr (by simp [ne, hk.neA, hk.neB, hk.kept]))

/-- A singleton row port cannot use either column port. The crossed minor
excludes u and the zero whole permanent excludes v. -/
theorem Frame.pivot (p : Frame A r s x y u v) (low : degree A s x ≤ 1) :
    ∃ j, Inside s u v j ∧ A x j ≠ 0 ∧ Off A s x j := by
  obtain ⟨k, hk, ku, nz⟩ := p.hit_x
  rw [degree_step A s x k hk, mark_one nz] at low
  have off := (off_iff A s x k).mpr (by omega)
  have zero := cancel_zero nz ((minor_single_row A r s x k p.rx hk off).symm.trans p.whole)
  have kv : k ≠ v := by
    intro e
    subst k
    exact p.xv zero
  exact ⟨k, ⟨hk, ku, kv⟩, nz, off⟩

theorem swap_rows (A : Matrix n n) (r s : List (Fin n)) (x y : Fin n) :
    minor A (x :: y :: r) s = minor A (y :: x :: r) s := by
  have pr : (x :: y :: r).Perm (y :: x :: r) := List.Perm.swap _ _ _
  exact minor_congr_deleted A (fun _ => pr.mem_iff) (fun _ => Iff.rfl)

/-- Two singleton row ports cannot compete for the same column. -/
theorem Frame.no_shared (p : Frame A r s x y u v) (hj : Inside s u v j)
    (ox : Off A s x j) (oy : Off A s y j) (ny : A y j ≠ 0) : False := by
  have xu : minor A (x :: r) (u :: s) =
      A y j * minor A (x :: y :: r) (u :: j :: s) :=
    factor (A := A) p.ry hj.kept (Or.inl oy) [x] [u] (by simp [Ne.symm p.xy]) (by simp [hj.neA])
  have yu : minor A (y :: r) (u :: s) =
      A x j * minor A (y :: x :: r) (u :: j :: s) :=
    factor (A := A) p.rx hj.kept (Or.inl ox) [y] [u] (by simp [p.xy]) (by simp [hj.neA])
  have zero := cancel_zero ny (xu.symm.trans p.xu)
  apply p.yu
  rw [yu, swap_rows A r (u :: j :: s) y x, zero, Int.mul_zero]

/-- A frame of retained order less than k exists in some ambient matrix of order n. -/
def Smaller (n k : Nat) : Prop :=
  ∃ (B : Matrix n n) (r' s' : List (Fin n)) (x' y' u' v' : Fin n),
    Frame B r' s' x' y' u' v' ∧ (remaining r').length < k

/-- Delete the forced row x and the column j of degree two. The one
remaining neighbour z of j replaces x as a row port. -/
theorem Frame.step (p : Frame A r s x y u v) (hj : Inside s u v j)
    (nx : A x j ≠ 0) (ox : Off A s x j) (small : degree (transpose A) r j ≤ 2) :
    Smaller n (remaining r).length := by
  have jv : j ∉ v :: s := by simp [hj.neB, hj.kept]
  obtain ⟨z, zr, zx, nz⟩ := hit (minor_transpose A (x :: r) (v :: s)).symm p.xv jv
  have fresh : z ∉ x :: r := by simp [zx, zr]
  have nx' : transpose A j x ≠ 0 := nx
  have nz' : A z j ≠ 0 := nz
  rw [degree_step (transpose A) r j x p.rx, mark_one nx'] at small
  have dz := degree_step (transpose A) (x :: r) j z fresh
  rw [mark_one nz] at dz
  have oz : Off (transpose A) (x :: r) j z :=
    (off_iff (transpose A) (x :: r) j z).mpr (by omega)
  have fx := factor (A := A) p.rx hj.kept (Or.inl ox)
  have fz := factor (A := A) fresh hj.kept (Or.inr oz)
  have ju' : j ∉ [u] := by simp [hj.neA]
  have jv' : j ∉ [v] := by simp [hj.neB]
  have xy' : x ∉ [y] := by simp [p.xy]
  have whole : minor A (x :: r) (j :: s) = 0 :=
    cancel_zero nx ((fx [] [] (by simp) (by simp)).symm.trans p.whole)
  have zu : minor A (z :: x :: r) (u :: j :: s) = 0 :=
    cancel_zero nz' ((fz [] [u] (by simp) ju').symm.trans p.xu)
  have yv : minor A (y :: x :: r) (v :: j :: s) = 0 :=
    cancel_zero nx ((fx [y] [v] xy' jv').symm.trans p.yv)
  have zv : minor A (z :: x :: r) (v :: j :: s) ≠ 0 := by
    intro zero
    apply p.xv
    have e : minor A (x :: r) (v :: s) = A z j * minor A (z :: x :: r) (v :: j :: s) :=
      fz [] [v] (by simp) jv'
    rw [e, zero, Int.mul_zero]
  have yu : minor A (y :: x :: r) (u :: j :: s) ≠ 0 := by
    intro zero
    apply p.yu
    have e : minor A (y :: r) (u :: s) = A x j * minor A (y :: x :: r) (u :: j :: s) :=
      fx [y] [u] xy' ju'
    rw [e, zero, Int.mul_zero]
  have zy : z ≠ y := by
    intro e
    subst z
    exact yu zu
  have lr := size_step r x p.rx
  have ls := size_step s j hj.kept
  have sq := p.square
  have sp := p.sparse
  have dx : degree A s x = 1 := by
    rw [degree_step A s x j hj.kept, mark_one nx, (off_iff A s x j).mp ox]
  rw [support_row A r s x p.rx, support_col A (x :: r) s j hj.kept, dx] at sp
  unfold Smaller
  refine ⟨A, x :: r, j :: s, z, y, u, v, ⟨zy, p.uv, fresh, ?_, ?_, ?_,
    by omega, whole, zu, yv, zv, yu, ?_, ?_, by omega⟩, by omega⟩
  · simp [Ne.symm p.xy, p.ry]
  · simp [Ne.symm hj.neA, p.cu]
  · simp [Ne.symm hj.neB, p.cv]
  · intro k hk
    have old : Inside r x y k :=
      ⟨fun bad => hk.kept (List.mem_cons_of_mem _ bad),
       fun e => hk.kept (List.mem_cons.mpr (.inl e)), hk.neB⟩
    have lo := p.rows k old
    have zero : A k j = 0 := oz k hk.kept hk.neA
    rw [degree_step A s k j hj.kept, (mark_zero _).mpr zero] at lo
    omega
  · intro k hk
    have old : Inside s u v k :=
      ⟨fun bad => hk.kept (List.mem_cons_of_mem _ bad), hk.neA, hk.neB⟩
    have ne : k ≠ j := fun e => hk.kept (List.mem_cons.mpr (.inl e))
    have lo := p.cols k old
    have zero : transpose A k x = 0 := ox k old.kept ne
    rw [degree_step (transpose A) r k x p.rx, (mark_zero _).mpr zero] at lo
    omega

theorem Frame.next_low (p : Frame A r s x y u v)
    (cols : ∀ k, Inside s u v k → degree (transpose A) r k ≤ 2) :
    Smaller n (remaining r).length := by
  rcases p.low with hx | hy
  · obtain ⟨k, hk, nz, off⟩ := p.pivot hx
    exact p.step hk nz off (cols k hk)
  · obtain ⟨k, hk, nz, off⟩ := p.flip.pivot hy
    exact p.flip.step hk nz off (cols k ⟨hk.kept, hk.neB, hk.neA⟩)

/-- With a high internal degree on either side both ports there are
singletons. If both sides have a high degree, only one singleton on
the row side can point to the unique high column. -/
theorem Frame.descend (p : Frame A r s x y u v) : Smaller n (remaining r).length := by
  by_cases rowHigh : ∃ k, Inside r x y k ∧ 3 ≤ degree A s k
  · by_cases colHigh : ∃ k, Inside s u v k ∧ 3 ≤ degree (transpose A) r k
    · obtain ⟨l, hl, bl⟩ := rowHigh
      obtain ⟨h, hh, bh⟩ := colHigh
      obtain ⟨dx, dy, _, _⟩ := p.high hl bl
      obtain ⟨_, _, _, rest⟩ := p.dual.high hh bh
      obtain ⟨j, hj, nx, ox⟩ := p.pivot (by omega)
      obtain ⟨k, hk, ny, oy⟩ := p.flip.pivot (by omega)
      have diff : k ≠ j := by
        intro e
        subst k
        exact p.no_shared hj ox oy ny
      by_cases e : j = h
      · have kn : k ≠ h := fun kh => diff (kh.trans e.symm)
        have dk := rest k ⟨hk.kept, hk.neB, hk.neA⟩ kn
        exact p.flip.step hk ny oy (Nat.le_of_eq dk)
      · exact p.step hj nx ox (Nat.le_of_eq (rest j hj e))
    · apply p.next_low
      intro k hk
      by_cases big : 3 ≤ degree (transpose A) r k
      · exact False.elim (colHigh ⟨k, hk, big⟩)
      · omega
  · rw [p.square]
    apply p.dual.next_low
    intro k hk
    change degree A s k ≤ 2
    by_cases big : 3 ≤ degree A s k
    · exact False.elim (rowHigh ⟨k, hk, big⟩)
    · omega

theorem Frame.impossible (p : Frame A r s x y u v) : False := by
  have aux (N : Nat) : ∀ (B : Matrix n n) (rs cs : List (Fin n)) (a b d e : Fin n),
      Frame B rs cs a b d e → (remaining rs).length ≤ N → False := by
    induction N with
    | zero =>
      intro B rs cs a b d e q bound
      have pos := size_step rs a q.rx
      omega
    | succ N ih =>
      intro B rs cs a b d e q bound
      have descent := q.descend
      unfold Smaller at descent
      obtain ⟨M, rs', cs', a', b', d', e', q', lt⟩ := descent
      exact ih M rs' cs' a' b' d' e' q' (by omega)
  exact aux (remaining r).length A r s x y u v p (Nat.le_refl _)

variable {a b : Fin n} {c : Int}

/-- Unconditional in the retained order. Neither the interior permanent nor
equality of the two nonzero values is used by the descent. -/
theorem twice (p : PortOn A r s a b c) (hr : Thick A r s a b)
    (hc : Thick (transpose A) s r a b) :
    2 * (remaining r).length ≤ support A r s := by
  apply Nat.le_of_not_lt
  intro bad
  have q : Frame A r s a b a b :=
    ⟨p.distinct, p.distinct, p.ra, p.rb, p.ca, p.cb, p.square, p.whole, p.first, p.second,
     fun h => p.nonzero (p.forward.symm.trans h),
     fun h => p.nonzero (p.backward.symm.trans h), hr, hc, bad⟩
  exact q.impossible

theorem at_least_six (p : PortOn A r s a b c) (hr : Thick A r s a b)
    (hc : Thick (transpose A) s r a b) (size : 6 ≤ (remaining r).length) :
    (remaining r).length + 6 ≤ support A r s := by
  have h := twice p hr hc
  omega

theorem seven (p : PortOn A r s a b c) (hr : Thick A r s a b)
    (hc : Thick (transpose A) s r a b) (size : (remaining r).length = 7) :
    14 ≤ support A r s := by
  have h := twice p hr hc
  omega

theorem six (p : PortOn A r s a b c) (hr : Thick A r s a b)
    (hc : Thick (transpose A) s r a b) (size : (remaining r).length = 6) :
    12 ≤ support A r s := by
  have h := twice p hr hc
  omega

theorem five_bad (p : PortOn A r s a b c) (hr : Thick A r s a b)
    (hc : Thick (transpose A) s r a b) (size : (remaining r).length = 5)
    (bad : support A r s < (remaining r).length + 6) : support A r s = 10 := by
  have h := twice p hr hc
  omega

/-- Small-order transfer obligations on original labels. -/
def ThroughFour (A : Matrix n n) (a b : Fin n) : Prop :=
  ∀ (r s : List (Fin n)) (z : Int), PortOn A r s a b z →
    (remaining r).length ≤ 4 → Thick A r s a b → Thick (transpose A) s r a b →
    (remaining r).length + 6 ≤ support A r s

/-- A thick order-five port submatrix cannot have exactly ten nonzero entries. -/
def NoFiveTen (A : Matrix n n) (a b : Fin n) : Prop :=
  ∀ (r s : List (Fin n)) (z : Int), PortOn A r s a b z →
    (remaining r).length = 5 → Thick A r s a b → Thick (transpose A) s r a b →
    support A r s = 10 → False

theorem core_of_four_five (base : ThroughFour A a b) (five : NoFiveTen A a b) :
    CoreBound A a b := by
  intro dr dc z p _ hr hc
  by_cases small : (remaining dr).length ≤ 4
  · exact base dr dc z p small hr hc
  by_cases big : 6 ≤ (remaining dr).length
  · exact at_least_six p hr hc big
  have size : (remaining dr).length = 5 := by omega
  apply Nat.le_of_not_lt
  intro bad
  exact five dr dc z p size hr hc (five_bad p hr hc size bad)

theorem lower_of_four_five (p : Port A a b c) (base : ThroughFour A a b)
    (five : NoFiveTen A a b) : n + 6 ≤ nonzeroCount A :=
  lower_of_core p (core_of_four_five base five)

end PortPermanent.Peel.Seven
end
