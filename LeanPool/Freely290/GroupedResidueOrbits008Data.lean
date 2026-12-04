/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.GroupedResidueOrbits

/-! # Grouped residue orbits 008 data

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The finite residue data for grouped residue orbits 008 rep at words. -/
def groupedResidueOrbits008RepAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x249208e4,
            0x6229108642209004822108802c14098482210078381a0c058281208020080200],
          freelyPackedNat%[0x349a0ce6,
            0x632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a],
          freelyPackedNat%[0x45a29128,
            0x843211068240a00fe7e3e9f0f67a3c9e0ee763a9d0e672389c0de6e369b0d66a],
          freelyPackedNat%[0x80c016cb,
            0x459ac962b05329146a250a813e9e4ea71369a4ca612c9449a49229047a391a8c],
          875700011280793373282811564376948731469155893109721346] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 008 rep at. -/
def groupedResidueOrbits008RepAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits008RepAtWords (k / 32)) >>> (9 * (k % 32))) % 512
/-- The finite residue data for grouped residue orbits 008 map at words. -/
def groupedResidueOrbits008MapAtWords (j : ℕ) : ℕ :=
  (#[freelyPackedNat%[0x960cc2d84305614c1d8230f,
            0xa234368850f21d4348650b2144248410720c41482101e05c0681f01605404807],
          freelyPackedNat%[0x5e0dc1f84709e15c2f8270d,
            0xe1dc3f8870d623c3d86707a154168450ba0d42682513e29c4e8af1362944c897],
          freelyPackedNat%[0x352684cc991312604bc9712d,
            0x2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b1],
          freelyPackedNat%[0x552a854ca91512a053ca714d,
            0x29852ca514929051ca314528850ca11412804fc9f13d2784ec9d1392704dc9b1],
          freelyPackedNat%[0x712e05bcb716d2d85acb5167,
            0xad3596b45672cd594b25632c4584b015f2bc574ae159ab755ead5592b155cab5],
          freelyPackedNat%[0x6dae15aeb7571ad95beb557b,
            0xafb5e6be57b2f55e4bc55fac5576b0563abd586ae575aef5cebb5752e95ccb95],
          freelyPackedNat%[0x23640c959131f648c858f34b,
            0x690d35a5347698d25a3333660cd59932f668cc59731b630c758d317638c658b3],
          freelyPackedNat%[0x43680d15a133f688d059f32b,
            0x650cb595327658ca5933536a0d55a934f6a8d45a733b670cf59d337678ce59b3],
          freelyPackedNat%[0x87708e25c3383710e15c138d,
            0xb1f62ec758d31962cc558931061cc318530860cc117ff01dfec0f7f7015fcbf7],
          freelyPackedNat%[0x83f09e17c3787f11e27c178b,
            0xf19e37c778b71fe35c5785b1160ec3589b0961ec1591f25e46c9f91725644c87],
          freelyPackedNat%[0x51aa953ea9555aa154ea7529,
            0xa5949e9552da514ae93541a894fea1545a8150e9f519a3945e8d51da3146e8b5],
          freelyPackedNat%[0x31a694be99535a614ce97549,
            0xa9951ea554da9152ea3521a4947e91525a4148e8f539a794de9d53da714ee9b5],
          freelyPackedNat%[0x616bcd8db035d6c4d7dae379,
            0xef5defbe7796fbdedbc76f6d8dc5b736b6e0db5b5357eb1d67ad7576b7d65ab7],
          freelyPackedNat%[0x5debdd7fb0761ec5d8fae765,
            0xecdd9fb47656d3d9db276bed9db7b776fee1dc7b5773ee9dd7bb7736efdd5b97],
          freelyPackedNat%[0x3fe81d07a1743e89d179f747,
            0xe91d27a574be99d37a374fea1d47a9753ea9d57a7717e31c678d71be39c778b7],
          freelyPackedNat%[0x1fe41c8791723e49c978f727,
            0xe51ca79572be59cb79372fe61cc799733e69cd797737e71ce79d73be79cf79b7]] :
        Array ℕ).getD
    j 0

/-- The finite residue data for grouped residue orbits 008 map at. -/
def groupedResidueOrbits008MapAt (k : ℕ) : ℕ :=
  ((groupedResidueOrbits008MapAtWords (k / 32)) >>> (11 * (k % 32))) % 2048
/-- The finite residue data for grouped residue orbits 008 rep. -/
def groupedResidueOrbits008Rep (s : Fin 148) : Fin 3 → Fin 8 :=
  let v := groupedResidueOrbits008RepAt s.val
  ![⟨v / 64 % 8, Nat.mod_lt _ (by decide)⟩, ⟨v / 8 % 8, Nat.mod_lt _ (by decide)⟩,
    ⟨v % 8, Nat.mod_lt _ (by decide)⟩]
/-- The finite indices used in the grouped residue orbits 008 table. -/
def groupedResidueOrbits008Code (r : Fin 3 → Fin 8) : ℕ :=
  groupedResidueOrbits008MapAt ((r 0).val * 64 + (r 1).val * 8 + (r 2).val)
/-- The finite residue data for grouped residue orbits 008 orbit. -/
def groupedResidueOrbits008Orbit (r : Fin 3 → Fin 8) : Fin 148 :=
  ⟨(groupedResidueOrbits008Code r / 8) % 148, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 008 unit. -/
def groupedResidueOrbits008Unit (r : Fin 3 → Fin 8) : Fin 8 :=
  ⟨groupedResidueOrbits008Code r % 8, Nat.mod_lt _ (by decide)⟩
/-- The finite residue data for grouped residue orbits 008 ok. -/
def groupedResidueOrbits008OK (r : Fin 3 → Fin 8) : Bool :=
  let u := (groupedResidueOrbits008Unit r).val
  let v := groupedResidueOrbits008Rep (groupedResidueOrbits008Orbit r)
  decide (u.Coprime 8 ∧ ∀ j : Fin 3, (r j).val = (u * (v j).val) % 8)

end Freely290
