/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GroupedResidueOrbits

/-! # Grouped residue orbits 009 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The finite residue data for grouped residue orbits 009 rep at words. -/
def groupedResidueOrbits009RepAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x2f978ba5,
            0xc2d968b2582b958aa5429948a2210f074381b088401e0e06830160a0480c0200],
          freelyPackedNat%[0x3f9f8fa7,
            0xc3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c260],
          freelyPackedNat%[0x4fa793a9,
            0xc4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a090280],
          freelyPackedNat%[0x954a6291,
            0x18843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3e5ecf57a3cd42a0],
          79583531] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 009 rep at. -/
def groupedResidueOrbits009RepAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits009RepAtWords (k / 32)) >>> (9 * (k % 32))) % 512
/-- The finite residue data for grouped residue orbits 009 map at words. -/
def groupedResidueOrbits009MapAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0xf22383f8760e6104328380b,
            0x80bc298260940743205b0a41242003705c0940e0110200680700d03202c05008],
          freelyPackedNat%[0x441f44308f0f42004c07710,
            0x61d02f84d0760a4340560880c810031086154338280741302f01f1041f04b885],
          freelyPackedNat%[0x23043c830fd1e83ac710d91a,
            0x031c5f0b515828c4d02c06a0f8238500b21883582309e0ac2c0340c20f435046],
          freelyPackedNat%[0x4708bd1321d42882d011f93e,
            0x079cef1d539870cdd1b135067ccb18d3085ecb91692c055ca71452784cc95121],
          freelyPackedNat%[0x6b0d3da333d668cad9131962,
            0x0c1d7f2f55d8b8d6d2d1590afd5b2ad548a6d492895009dd372654b894d25241],
          freelyPackedNat%[0x514ab94091026841c958fe24,
            0x43d48c8ec4a89e125a6f4849991ca5d4602fc718b61b42b4688a419026db5361],
          freelyPackedNat%[0x3ac6a4e69a038865cdd98e5e,
            0xcc6976b115c8c216daff5a4584c29582f853cb99462d44f552ac9538b0149ab7],
          freelyPackedNat%[0x776ec9d4ba0710e09ceb8b6f,
            0xee51c2b7c6f280d139fa43c7c50a9e841877da3b6b67cd899ab59658d41919b2],
          freelyPackedNat%[0x76af1decbeb758ef9e83e274,
            0x715e28c6c8b513a31c548971221cc3084f07a0ac0c806fe9f8be87bef59e6bc4],
          freelyPackedNat%[0x7fb03e10c337e8f4dd7bdc77,
            0x0f95e0bee794e9a4247e93321e3dc909031e23ac248010b604c368250fe0dbf7],
          freelyPackedNat%[0x3209112b2684f48ed26a5f4e,
            0x28c9732f8614c716eaef602c4d6a0af18234c728a61703286e09d80d0621543c],
          freelyPackedNat%[0x596a314f2b0584a0d9bb496b,
            0x6db5973406a4d91929002244909b0f721246c968ee3446d0e31d83326acde9cf],
          freelyPackedNat%[0x2a45006e8cb17229c730d418,
            0x42c04f1512c65d4c39482b45b0bf13f3e68150ba293d47f1072203c2a5553ab9],
          freelyPackedNat%[0x682cbdb735c694ce1932c356,
            0x2a7d46acc574aa14b28444283cfe9eb454861031f43c45fcb695b292620bb164],
          freelyPackedNat%[0x5f2b9d6aa724c09391e27b4d,
            0x295d22a333a06f8d619a3b271cda9a33224b88e10a1f04dc929132023bdb2b53],
          freelyPackedNat%[0x7d2ef1f03b37aeea9e73a186,
            0x908a083fe87b0ae0cc077eae0dc6395700e19cf37d712de98a3025e0b798eb0b],
          freelyPackedNat%[0x8db1322c4497c6f45dfbad7d,
            0x8f69e43b674905a1d40d863012143fb83efca3fc889231f24149a8f32163b3c5],
          freelyPackedNat%[0x19a2a46b0b21be2ec740c414,
            0x0ec1dcbc2796f51eebe67dee9e00c0a82707212c2e86f101fc4528b719227c55],
          freelyPackedNat%[0x62cbc98fafb5ae700ce1c934,
            0xa748d71db36e64daab316bcce9b3b436e0d31942113da868fb2233fe8b1041e4],
          freelyPackedNat%[0x46a4787d1272064c08613922,
            0xa3c559a8f578a6162aa159caa94316f2965e0aa1812ba628b3142608b8186ae9],
          freelyPackedNat%[0x5f8c1587317640b619933b68,
            0x8d35ab35f6d0dc5948aa1662f0628ce1ae380748a14c48f935a474e89413ea59],
          freelyPackedNat%[0x3b8650f71f74008250921b44,
            0x88b4f2a3f4909452d2634d89d53f236520a65512ab568af5632cf50eb85752f3],
          freelyPackedNat%[0xfb20,
            0x84348b11f2504c49d0f2298554af1672e05e4c118b286674d31af370704e51d3]] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 009 map at. -/
def groupedResidueOrbits009MapAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits009MapAtWords (k / 32)) >>> (11 * (k % 32))) % 2048
/-- The finite residue data for grouped residue orbits 009 rep. -/
def groupedResidueOrbits009Rep (s : Fin 131) : Fin 3 → Fin 9 :=
  let v := groupedResidueOrbits009RepAt s.val
  ![⟨v / 81 % 9, Nat.mod_lt _ (by decide)⟩, ⟨v / 9 % 9, Nat.mod_lt _ (by decide)⟩,
    ⟨v % 9, Nat.mod_lt _ (by decide)⟩]
/-- The finite indices used in the grouped residue orbits 009 table. -/
def groupedResidueOrbits009Code (r : Fin 3 → Fin 9) : ℕ :=
  groupedResidueOrbits009MapAt ((r 0).val * 81 + (r 1).val * 9 + (r 2).val)
/-- The finite residue data for grouped residue orbits 009 orbit. -/
def groupedResidueOrbits009Orbit (r : Fin 3 → Fin 9) : Fin 131 :=
  ⟨(groupedResidueOrbits009Code r / 9) % 131, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 009 unit. -/
def groupedResidueOrbits009Unit (r : Fin 3 → Fin 9) : Fin 9 :=
  ⟨groupedResidueOrbits009Code r % 9, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 009 ok. -/
def groupedResidueOrbits009OK (r : Fin 3 → Fin 9) : Bool :=
  let u := (groupedResidueOrbits009Unit r).val
  let v := groupedResidueOrbits009Rep (groupedResidueOrbits009Orbit r)
  decide (u.Coprime 9 ∧ ∀ j : Fin 3, (r j).val = (u * (v j).val) % 9)

end Freely290
