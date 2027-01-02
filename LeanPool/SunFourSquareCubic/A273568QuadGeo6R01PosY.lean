/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R01Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R01.PosY
/-- Packed bitset 0 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask0 : Nat := sunMask% [
  "60f421g12/40fff1f0f405f1fd11f8ff8940f40140f405d3f4f5c9fff9caff8b40f59366f667f0f405cafe",
  "894ff54fc8fc8963fe2342f60142fcf349fcffcffdff44fcf340fcf3f0fdf7f8fcff40fcf340fcf3d3fdf7",
  "59fff3c8fcfb66fef3c0fcf351fdf3d9fffb4ffff3c8fcfb46fcf742fef3c0f401ffff3bcffdcdd0f611c0",
  "f44ff0f513f8fd89ffffffc0f435c3f4f5c8ff61c8fc8bc4f413d1f511f0f405d9ff9fcff401e0f401c4fe",
  "45c0f60173f7fbc1fcf9cffd8d40f4b9fffffff0f5f9fcfc8df0fc89f0f4a9c3f4fdc8ffe9c8fc8ff0f48f",
  "62f6ab51f799e8fe89eff4f951f5994fff89ffffffc0f40141fc09dffd9d44f411fffffff8f511fbff8963",
  "f62340f4ffc3f5fd4cfff1cafc9b51f51b40f40ff1f511ebffab5fff094ff421c0fc0160f641ffffff63fc",
  "0fcffdff40fe1f6ff41ff4f55ff8fccf71f51f44f40fcff4ff49g10/40fc0f44f6ffd8ff8fcffe8f6ff62f",
  "44f40f40fc0f40ffff46f6414dfe09cfff8d44f6f144f601f4f711fefeabcdfe894fff01cffefd4fff61cc",
  "fe9f44f60344f65154f619ffffff4ff60155f611cffe0144f60960f511c9ff89fffd8d50f531c0f501fff5",
  "f1faffab4ff5ff41f503d3f5f559ff73c9ff8bfafd8b60f521dfff01c8ff894ff711d9fd9940fd0140f7f1",
  "51f511d1fd19dfff9d51f711dff511f3f733f9ff995ff51151f511dbfdf559ff71ddfddfffffff59f511d9",
  "fd99d9ffb95ff51159f51155fd555df71158f4f1f1fc29dffdad5cf475d0fc21fffffff8fcf950f42150ff",
  "21d3f5f5d8ffe9d8fcab58f42350f42154ff65d8fea95fff2150f42150fc2152f62940f50141fc0fdfff8d",
  "60f415cff429f1f511fafeff40ff0fffffffd3f5f548fff1ccfccf6af63344f40f50f401c8fef95ff4f544",
  "fc0143fc41ffffffd8fd89dffd8bdffdfdd8ffd9f8fd89f8fdd9f8fda9faffabf8fd89dbfdfdd8ffe9ffff",
  "ffdafdabdcfdfdd9fd99d8ff89dffdc9d9fd89dffd89d8ff8940f4fbcffc8bcffd8f40f41f40f403f0f513",
  "fffc8bffffffc0f403c3f4f748ff63c8fc8bf2f40340f4035ff403c8fe8b4ff4074ff4c740fc0f41ff0b41",
  "f48b49fc8bcffd9f51f4db4ff48bf5fffff9fd9b6ff4fff1f48bc3f4ff49ffebg12/41f48b51f58bc9fe8b",
  "4ff58b43ffab41fc8b63f6abfbf733d9ff19dffd9ff9f511fffffff9fd11f9fd99dbf511d9f511dbf5f5d9",
  "ff71d9fd9bd9f51bfffffff9fdf9f9ff99dff511d9f51fd9fd33ddf75540f4f341fc89cffdcd40ff11ffff",
  "fff0f51ffcfccd58f421ffffffc3f4f559ff71c8fc8b40f4ff62f62b5ff401c8fe896ff72340f4f14ffc81",
  "40f62fccfccdg12/cdfc99e8fc89fffd99f8fc8dffffffc8fc89fbfcfdc8fffbc9fc9bc8fe8bc8fc89d8fc",
  "89eafeabffffffd8fccdc8fc99eafeabf1f41161fff9dffd9d61fc1141f4fffffffffbfc994ff63141f41f",
  "f3fcf549ff71ffffff41f6f341f41d55f411c9fe9f4ff41141f4f141fc114ff6154aff094bfc29cffdcff8",
  "f41f4ff40ffcf55ff8fdcdf8f401faff23cff4f549ff61ccfffb4cf4f3eaf62358f445c8fe89cff4f948f4",
  "0948fd4148f68f73f73751fd19fffd9d51f59155f511f5f555fbffbf51fd1151f511d3f5f559ff71g12/51",
  "f511fffffff9ff99dffd9951f5117bff33f3f7b3ccfe8fc9fe8bcfff8fc8fe9bd8fe8bf8fffbf8fe8feafe",
  "abffffffcbfeffc8ffebffffffc8fe8bccfe8bf9fe8bc8fe8bcffecfd9ff9bcafe8bc8fe8bffffabffffff",
  "fffd8dfff559fff74dfff519ffffabfff50bfff509fff5fdfffff9fffd9bfffdefffff6bffff09ffff99ff",
  "f76bfffd09fffd0bffff1942f70941fd0dffffff40f555c8fd89fff515f8fd89f0f50144ff01c3f7fd48ff",
  "61ffffff55f51340f501d0f701c8ff894ff50140f52944fd8140ff0540f501c3fc0befffff40ff1140ff01",
  "f8f5f1f8fc8951f51148f40fc3f4fd48ff61ccfccf40ff0350f44150f411eaffab4ff48148f4016ffc0941",
  "f601dcfc89ddfc89dffdfddcfd99dcfc9dfffffbfcfc89dcfd89ddfc8ddffcfddcffe9dffc8fffffffdcfe",
  "8ddcfc89dffe89dffc89dcfc8ddcfc99dcfe89f1f40149fc09cffdcf41f411c9fc01f3f733fbfeab41f441",
  "ffffffcbf4f549ff61cdfccf41f44341f401ffffffd9ff9fffffffcff41163fe2f41f60150f4f3f1feffcf",
  "fdfd66fff740f4f1f2f7fbfefeff44f4f560f4f1c3f4f549fff1c8fcfb46f4fff0f6f150f4f1d8fef9cffc",
  "f9c8fcf944fcf140fff1ffffff49fc1fdffd9f68f41ffffffff8f5fffafcef59ffff4af40fcbf4ff48ffff",
  "c8fc8f6cf45f68f60f58f40fe8fe9f6ff40f68f40f4afe1f48f6ff55f51951fd39dffd9ddfff5d51f51dfd",
  "f5fdfffffbffff3bd1f519d3f5fd59ff79d9fdfb59f51b53f51b51ff1dd9ffb95ff5195ff51951fd1951f7",
  "1be0f411c1fc09ffffffc0f411c0f441f2f511f8fc89ffffffd0f401cbf4f5c8ff61c8fd8fc0f403c2f401",
  "d0f61ff8ff89cff44dc2f409f4fc45d4f64d"]

/-- Packed bitset 1 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask1 : Nat := sunMask% [
  "40f401g12/40fff1f0f401f1f511f8ff8940f40140f401c3f4f5c8ffe9c8ff8b40f40366f667f0f401c8fe",
  "894ff44fc8fc8962fe2340f60140fcf341fcfbcffdff40fcf340fcf3f0fdf3f8fcfb40fcf340fcf3d3fdf7",
  "59fff3c8fcfb62fef340fcf351fdf3d9fffb4ffff3c8fcfb44fcf740fef3c0f401ffff3bcffd8dc0f411c0",
  "f40ff0f511f8fc89ffffffc0f401c3f4f5c8ff61c8fc8bc0f403d1f511d0f401d9ff9fcff401c0f401c4fc",
  "45c0f60173f7fb41fcf9cffd8d40f499fffffff0f5f9f8fc89f0f489f0f489c3f4fd48ffe9c8fc8ff0f48f",
  "62f6ab51f599c8fe894ff4f951f5994fff89ffffff40f40141fc09dffd9d40f411fffffff0f511f8ff8962",
  "f62340f4ffc3f4f548fff1c8fc8b51f51340f40ff1f511eaffab4fff014ff40140fc0140f601ffffff41fc",
  "0fcffdff40f41f4ff40ff4f55ff8fc8f51f51f40f40fcff4ff48g10/40f40f40f4ffd8ff8fcffe8f6ff62f",
  "40f40f40fc0f40ffff44f60145fe09cfff8d44f6f144f601f4f711fefeabccfe894fff01cffefd4fff61cc",
  "fe8f44f60344f60154f601ffffff4ff60144f6014ffe0144f60140f501c9ff89fffd8d40f51140f501fff5",
  "f1faffab4ff5ff40f501c3f5f559ff71c8ff8bf8fd8b40f5015fff01c8ff894ff501d9fd9940fd0140f7f1",
  "51f51151fd19dfff9d51f5115ff511f3f733f9fd995ff51151f511d3f5f559ff71ddfddfffffff51f511d9",
  "fd99d9ff995ff51151f51155fd5551f71150f4f1f1fc29dffdad54f47550f421fffffff8fcf950f42150ff",
  "21d3f5f5d8ffe9d8fcab50f42350f42154ff65d8fea95fff2150f42150fc2150f62140f40141fc0fcffd8d",
  "40f4114ff401f0f511fafefb40ff0fffffffd3f5f548fff1ccfccf62f62340f40f50f401c8fef94ff4f140",
  "f40140fc01ffffffd8fd89dffd89dffdfdd8fd99f8fd89f8fd99f8fd89faffabf8fd89dbfdfdd8ffe9ffff",
  "ffd8fd8bdcfdfdd9fd99d8ff89dffd89d8fd89dffd89d8ff8940f4f3cffc8bcffd8f40f41f40f403f0f513",
  "fffc8bffffff40f403c3f4f748ff63c8fc8bf0f40340f4035ff403c8fe8b4ff4034ff44740fc0f40ff0341",
  "f48b41fc8bcffd8f41f49b4ff48bf5fffff9fd9b4ff4fff1f48bc3f4ff49ffebg12/41f48b51f48bc9fe8b",
  "4ff48b41ff8b41fc8b63f6abfbf733d9ff19dffd9fd9f511fffffff9f511f9fd99d9f511d9f511dbf5f5d9",
  "ff71d9fd9bd9f513fffffff9fdf9d9ff99dff511d9f51fd9fd11ddf75540f4f141fc09cffdcd40ff11ffff",
  "fff0f51ffcfccd40f401ffffffc3f4f559ff71c8fc8b40f4ff62f6235ff401c8fe896ff62340f4f14ffc01",
  "40f60fccfccdg12/c8fc99c8fc89fffd99f8fc89ffffffc8fc89fbfcfdc8fff9c8fc8bc8fc8bc8fc89d8fc",
  "89eafeabffffffc8fc89c8fc89eafeabf1f41141fff9dffd9d41f41141f4fffffffff9fc994ff41141f41f",
  "f3f4f549ff71ffffff41f4f341f41151f411c9fe9f4ff41141f4f141fc114ff61148ff0149fc09cffd8ff8",
  "f41f4ff40ffcf55ff8fc89f8f401faff23cff4f548ff61c8fffb48f4f36af62358f401c8fe894ff4f148f4",
  "0148fc0148f60f73f73351fd19dffd9d51f51151f511f5f555fbffbb51f51151f511d3f5f559ff71g12/51",
  "f511ffffffd9ff99dffd9951f51173ff33f3f733c8fe8fc9fe8bcfff8fc8fe9bc8fe8bf8fffbf8fe8beafe",
  "abffffffcbfeffc8ffebffffffc8fe8bc8fe8bf8fe8bc8fe8bcffe8bd9ff9bc8fe8bc8fe8bffffabffffff",
  "fffd8dfff519fff54dfff519ffffabfff509fff509fff5fdfffff9fffd8bfffdcfffff2bffff09ffff99ff",
  "f72bfff509fffd09fff71940f50141fd09ffffff40f511c8fd89fff511f8fd89f0f50140ff01c3f5f548ff",
  "61ffffff51f51340f50150f501c8ff894ff50140f50140fd0140f70140f40141fc09efffff40ff1140ff01",
  "f0f5f1f8fc8951f51140f40fc3f4f548ff61ccfccf40ff0340f40150f401eaffab4ff40140f4014ffc0140",
  "f601dcfc89ddfc89dffdfddcfc99dcfc89fffffbfcfc89dcfc89dcfc89dffcfddcffe9dffc8fffffffdcfc",
  "89dcfc89dffe89dffc89dcfc89dcfc89dcfe89f1f40141fc09cffdcf41f41141f401f3f733fbfeab41f401",
  "ffffffc3f4f549ff61cdfccf41f40341f401ffffffd9ff9fffffff4ff40163fe2f41f60140f4f1f1fcffcf",
  "fdfd66fff740f4f1f2f7f3fefeff44f4f540f4f1c3f4f548fff1c8fcfb40f4fff0f4f150f4f1c8fef9cffc",
  "f9c8fcf940fcf140fff1ffffff49fc0fdffd9f48f41ffffffff8f5fff8fc8f59ffff48f40fcbf4ff48ffff",
  "c8fc8f4cf44f48f40f58f40fc8fe8f4ff40f48f40f48fc0f48f6ff51f51951fd19dffd9d5fff5d51f519f5",
  "f5fdffffbbffff3b51f519d3f5fd59ff79d9fdfb51f51b51f51951ff19d9ff995ff5195ff51951fd1951f7",
  "19c0f401c1fc09ffffffc0f411c0f401f0f511f8fc89ffffffc0f401c3f4f5c8ff61c8fc8fc0f403c0f401",
  "d0f40ff8ff89cff445c0f401f4fc45c4f645"]

/-- Packed bitset 2 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask2 : Nat := sunMask% [
  "g241/5f5g21/7fffffdg17/6fffff7f6fffffffffdfeg29/4fffff4fffffffffcf7ff7ff7fffffdg41/5ff",
  "fff7ffeffffffffdg14/7g11/eff5fffff5g20/7ffdg32/7ff6ff6ff4fffff7ff6ffffffffcfffff5g20/7",
  "ffffffff4g11/7g11/dg14/7ff7g14/7fffff7ffdg23/dg23/7fffff5ff7g14/7g21/ef6fff7g25/eg11/e",
  "fff7f7g27/7g40/eff7g14/7ff7ff67f5ffffffff7ffffffdg22/ecfffffff7fffdfdfffcffff7ef7fffff",
  "ffff5fdg17/7fff7g13/7fff7f5g47/7fffff5fffdfffffdf7g11/dg33/6fffffeg19/dfffff4g17/effff",
  "fffff7fcfffefffffefffffdfffff5g16/effffff7g11/5g11/7ffffeffffffdg22/ecg29/dfdg21/eg17/",
  "efffffefdg23/dg15/cg28/7df7g20/6ef7g29/7ff7g14/dffffffff7ffffffcffff6ffffffff5ff6effff",
  "fdfffffdfdg95/dfffffffffdg41/dg41/dfdg15/dg23/dg11/5g23/7g11/dg11/7g11/dfffff5g17/cg11",
  "/4g11/eg73/dfffdg29/dfdfffdg11/5g23/7g47/5g17/dg11/5g28/eg18/dg25/effeg14/eg17/effeffe",
  "ffffffffedfffffdfffff7ffff7g17/7ff7g14/7fffff77f5fff7f7ff7g30/dg13/dg26/eg30/efeg29/eg",
  "11/effffffffeg11/eg62/dg17/dfffffdg29/dg21/7g35/7f7ff7ffffff7f7ff7g14/5g15/dffff7ff7ff",
  "fff7ff7dfffffdfffffffdfffffdffeg11/eg32/effeffffffffcg14/7ffeffefffffeffffffff5ff7ffff",
  "ffff7fffdg23/eg17/cfffffffcfffffeg11/cg29/cfffefcfffdfffffcfffff5fffffdg35/7g29/5g17/d",
  "g23/dfffff7f7fff7g17/6f6g15/6f7fff6f4fff7f6fffffffffdfffff7f5g11/efffffefffffcfffffeff",
  "fcfffffeg10/7dg23/dg16/6g11/6g14/dffffffff7fffffedffff6ffdfffdfdg15/dffff75fdg21/dg23/",
  "7ffff7ffffffdfffffdf5ffffffff7g11/7ff5g14/7df7fff7f7g20/e6f6g21/6f4fffff7ffeffffffffdf",
  "ff5fcg23/4fff6g16/"]

/-- Packed bitset 3 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask3 : Nat := sunMask% [
  "g241/5g23/7fffffdg17/6fffff7g11/dg52/7g125/7g41/6g11/6g210/7g148/7g53/7g36/7g77/dg113/",
  "7g17/dg41/dg16/effffffdg22/ecg29/dg47/eg41/cg29/dg89/dg16/eeg11/dg107/dg41/dg41/dg17/d",
  "g71/dg11/7g11/dfffff5g29/7g89/dg29/dfffffdg11/5g71/5g17/dg11/7g28/eg18/dg28/eg108/7g10",
  "/7g30/dg71/eg239/7ffff7ffffff7g35/dg17/dg94/7g36/dg41/cg65/dg11/7g41/7g29/5g17/dg29/7g",
  "23/7g17/7fffff6fffff7g11/dfffff7g52/7g41/6g11/6g23/7g41/7g53/7g23/7g29/7ffffff7g23/7g2",
  "3/eg23/5g29/6g16/"]

/-- Packed bitset 4 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask4 : Nat := sunMask% [
  "g241/5fdg21/7fffffdg23/7fefffffffffdfeg29/dfffffcg14/7ffffffffdg41/dg17/dg29/dfffffdg2",
  "0/7g35/7fffff6ffcffffffff6g14/dg20/7ffffffffcg23/dg14/7g17/7ffffffffdg53/dg176/7fffffe",
  "ffdffffffff7g44/dffffffff7g56/dg53/dfffdg79/dfffffcg17/efffffffff7fcg38/eg18/dg16/efff",
  "fffdg22/ecg29/dfdg45/efdg39/cg29/dg22/eg50/dg15/dg16/eeg11/dg97/dfffffffffdg41/dg41/df",
  "dg87/dg11/7g11/dfffff5g29/5g137/5g71/5g17/dg40/eg18/dg43/eg17/eg14/edg11/7ffff7g17/7g1",
  "7/7ffffff7fdffffffff7g30/dg13/dg59/eg29/eg11/eg101/dfffffdg29/dg137/dffffffffeg11/eg32",
  "/effeffffffffcg14/7ffeffeg14/dg57/cfffffffeg17/eg39/dg11/7g41/7g29/5g17/dg29/7g23/7feg",
  "15/7fffff6fcfff7fefffffffffdfffff7fdg11/efffffeg11/eg20/7g24/dg16/6g11/6g14/dffffffff7",
  "fffffedffff7ffdfffdfdg98/7g11/7g24/7g22/e7g23/6fdffffffffeffffffffdfff5fdg23/dg20/"]

/-- Packed bitset 5 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask5 : Nat := sunMask% [
  "g241/5f5g21/7fffffdg25/6fffffffffdfeg29/4fffff6g14/7ff7fffffdg47/7g11/dg35/dg23/dg35/7",
  "ff6ff4fffff7ff6g14/5g20/7ffffffff4g23/dg14/7ff7g23/dg23/dg23/7fffff5g41/eg29/eg11/eg77",
  "/7g17/7ff6ff5ffffffff7g29/eg14/dffffffff7g14/dg17/7fff7g13/7fff7f5g47/7fffffdfffdg19/d",
  "g33/7g25/dfffff4g17/efffffffff7fcg15/dg22/effffff7g11/5g16/effffffdg22/ecg29/dfdg45/ef",
  "dg23/dg15/cg28/7df7g20/6ff7g32/7g14/dffffffff7ffffffcffff7ffffffff5ffeeg11/dfdg95/dfff",
  "ffffffdg41/dg41/dfdg87/dg23/dfffff5g17/dg11/7g85/dfffdg29/dfdfffdg11/5g23/7g47/5g17/dg",
  "40/eg18/dg25/eg17/eg23/effffffffedg16/7g17/7ff7g21/7f5fffff7ff7g30/dg13/dg26/eg30/efeg",
  "29/eg11/eg83/dg17/dfffffdg29/dg137/dg20/eg32/effeffffffffcg14/7ffeffeg14/dg15/dg41/cff",
  "fffffcfffffeg11/cg29/cfffffcfffdg11/7g41/7g29/5g17/dg29/7f7g21/7f6g15/7f7fff6f4fffff6f",
  "ffffffffdfffff7f5g11/efffffeg11/eg20/7g41/6g11/6g14/dffffffff7fffffefffff7ffdfffffdg74",
  "/7g14/5ffffffff7g11/7ff5g21/7f7g21/7f7g21/6fdfffff7g11/dfff5g25/5fff6g16/"]

/-- Packed bitset 6 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask6 : Nat := sunMask% [
  "g241/5g23/7fffffdg17/6g17/dg52/7g83/7g41/7g41/6g11/6g35/7g47/7g23/7g239/eg41/eg23/7g12",
  "/7g23/7g17/7g59/dg59/eg53/7fffffeg11/dfffff7g23/7g11/5g16/eg29/ecg71/efffffeg41/cg28/7",
  "dg22/7g35/7g23/7ffffffdffff7g11/eeg11/dg107/dg41/dg41/dg17/dg35/7g35/dg29/5g29/7g89/dg",
  "29/dfffffdg11/dg71/dg29/dg28/eg18/dg112/7g24/7g10/7g30/dg71/eg203/7g40/7g11/7g30/dffff",
  "7g12/dg94/7g36/dg41/cg65/dg11/5g71/5g17/dg29/7g23/7g17/7fffff6g17/dfffff7g35/cg16/7g41",
  "/6g11/6g23/7fffffefffff7g29/7g53/7g23/7g11/7g48/7g47/5g29/7g16/"]

/-- Packed bitset 7 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask7 : Nat := sunMask% [
  "g241/4f4ffffff7ffffffffdfffff7fffffdffdg17/7ff7f6fffcfffffdfcdg17/7ffdffdffff5fffff47f",
  "fffffff4f6df7ff7ffcffdffcffd9f5g27/bffffdfffff7ffdfffffdffddffffddg17/dfeffdfffffdbg13",
  "/cfffffdfff1fffffff7g15/bg10/73f4ff4fffff7ff4fffffdffffffffddg19/7fff5ffffc3g10/65ffff",
  "fff6ffd1fcffdffffffff6ff7g14/7fffffcffcdffff6g27/effffcffeff6ff73ffef4bf6fffbf5fffff66",
  "f77g11/bf7fffff67f7ffffffbg13/7fff7fffffff7fff7ffffffffeg10/7fff7g16/7ffffffbffffffff4",
  "f5g11/ddf7g23/4fffff67f5dff7f7ff5fff7g10/dg14/ccffdffff7dffdfdffecffdf56f7g11/dffffffd",
  "ffdfffffff7g17/7fffffdfffffffffdff7ffffddg28/5fffffdfffdffdffdf7g17/dbf5dfdfffffeg14/5",
  "fff3fdfff7ff7f7ffddffffdffdfffdfcg14/dffeff7fff3ff5fc3f7dffbfdffeffffffff4fff3fdfffbf7",
  "dffffeffffffdff9fffffff64ff1ffffffff7ffffccffffddffdffeg11/6ff7fecffff7ffffffcffbfffff",
  "dfffffffddfdbfffffbfdffdffdg30/efddg37/dcfffffffddfffffbfffff9fffffff5ff7ffdffd9ffffdb",
  "f5dfdff7ff7ffffffbg13/dffddffff7ff5dff7fddfdfffffddfffffff7ffffffdffdf7fff5ffff5ff7fff",
  "dffdff1fedf4ffefff9feffffffdfdffeff6g17/6g11/6fffdg28/effedfeff5dfffffbffdff9ffff6bfff",
  "ffffdfff9fffffbffffdfffffffffdff9fffffffdfff9g13/dfffffdffffffdfddg23/dffdfdbfffffbfdf",
  "ffdff4g10/cfffdfddg14/9ffffffffdff3ffffffff7ffffdfff7fddfffffdg14/7fccffdfffffbff5ffff",
  "efffbfd6ff3g20/dfdg38/effffffdfcdffdffdffffffffefefffefefffffffffcfcfffcff9ffefebff5ff",
  "7g14/dfffff7g26/5g11/7ffffffffdg14/7ffdffffffff5ffffffffdffdfffff5fffff7f6fff7feffdfff",
  "dfdfffffffffdffdg10/e5g13/7dff7ffffffffdfcffffffff7ffe7ffdfedffffffffdfcff6dffdf7dfeff",
  "77ff3f5ffd9fffffffdfffff7fffffffffdfffffff5fff1ffffffff7ffff5g30/dffffffff9fffff3fffff",
  "bff7ffbfeeffbfffffbfeg29/effeg15/eg13/eg11/effffffffefffffffffbfeg15/bg16/dg23/71ffffd",
  "fffff7g11/ddffffdg12/7fffffdffff77ffffdg12/3g121/ccfdffefffbfefffffddffffe7fffffdg10/d",
  "5ff1fcefcffffffff4cff7fddfcdffdffdfffffff76ff7feeffffeffd9ffffd3f6fffdf55fe1ffeffffdff",
  "f9fdffdffdffffffffeg14/dcffbfdffcdffffeffdcffffdffcg15/efeffdfffdffffdbffffcfffdff9fdc",
  "febff7ffffffff1fffffdg26/5ff5g14/dff7fffffdffdffdg14/dg20/bff5ff1f76f7g14/7fffff77f6g1",
  "4/57f7fff6f4fff7f6ffddffffddfffffeg10/76feffdffefffffffffdfcff7fffff76g10/cfffffffffbf",
  "fdfdfffffffffdg16/defffffffeffccfffffffefffffcdffffffffeffffecfeffeffdfffcfcbfeeff9ffe",
  "feff7fff7g11/bg29/3fffff7g35/7fffffff7fff3fffffff7fffffffffbfe4f5bfffffbg13/e7f7g20/d6",
  "fdfffff7ffdeffffdffddffcfdg15/cffffeff5dfffffbfffffdfffffff"]

/-- Packed bitset 8 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask8 : Nat := sunMask% [
  "g243/5g65/eg29/5fffff4g11/eff7ff7fffffdg41/dg17/dg29/dfffffdg59/7ff7ff5g23/dg20/7fffff",
  "fffcg11/effffffff7ffdg14/7ff7g14/7ffffffffdg44/7ff7fffff5ff7fffff7ffffffff7g23/7g95/dg",
  "38/7fffff6ff5g23/dg23/7fffffdffffffff7g194/dfffffcg17/eg11/cg11/eg92/eg80/dg77/dg59/df",
  "ffffdg89/eg44/effefffffdg17/eg77/dg416/eg62/eg17/eg14/eg143/eg32/eg29/eg11/eg20/eg80/d",
  "fffffdg29/dg137/dffffffffeg11/eg23/effcg17/cg14/7fffffeffffffffdfffffdff7ffffffffeg53/",
  "eg17/eg35/eg11/eg122/7ff7g23/6g14/7ff7fffff4g35/efffffeg11/cff7fffff7g80/dg23/dfffffdf",
  "feg107/7g26/7g23/7g41/dfffffdg23/5g20/"]

/-- Packed bitset 9 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask9 : Nat := sunMask% [
  "g360/7fffffcg179/dg59/6fffffcg11/6g23/cg41/eg23/5g167/dfffff6g59/efffff7g251/cfffffdg5",
  "3/dg23/eg149/dfffffdg113/eg11/eg11/eg65/eg515/efffffeg95/eg17/dg35/dg77/eg11/eg95/eg25",
  "1/cfffffefffffeg11/eg17/dfffffeg17/dg17/7fffffeg17/6fffff5g47/dfffffdg17/dg173/7g23/7g",
  "17/dg71/7g365/"]

/-- Packed bitset 10 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask10 : Nat := sunMask% [
  "g250/7g77/7g37/dfffffcfff9g29/bg29/dg17/dg11/bg23/3g23/bg11/bg29/dg23/5fffff3g11/5ffff",
  "fff7fff1fdg11/7g23/dg51/3fffffbf7fffbfffffffeg15/bfffffffefffffffffbg127/cfffff6g41/eg",
  "17/eg27/dg47/7g47/dg23/bg95/bg13/7fff7g31/efffdg41/7feg21/dg107/dfffffbfffff9fffffff5f",
  "ffffdg17/7g23/dg35/7g23/7g11/eg11/eg11/eg65/eg35/dfff9fffffbg17/9g11/9g29/dg23/dg11/bf",
  "ffffdg13/eg21/9g11/bg41/7fefffdfffffbg11/bfffff7g113/bfffffbfffff7g59/7g23/7g11/7g11/d",
  "fffff5g11/7feg33/dg37/7fff7g19/6g11/7fffff7g17/7g17/dfff9g53/9fffff3fffffbfffffbfefffb",
  "fffffbfeg29/eg63/bfeg57/9g47/dg23/bg121/cfffffffffbfeg11/eg23/eg27/dfffffff7fff7feffff",
  "fffff9fffff3f6fffdfffff5fffffffdfff9g31/dfffbfdg45/dfffffbg11/9fffffbg11/1g53/7g11/dg3",
  "5/bg143/bg59/dg35/9fffffff7g15/bg71/7g11/3g17/bg101/dfffffbfffffdfffffff"]

/-- Packed bitset 11 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask11 : Nat := sunMask% [
  "g241/5f7g21/7fffffdg25/6g41/5fffff4g11/6ff7ff7fffffdg47/7g47/dg59/7g11/7ff6g14/dg29/cg",
  "11/7ffffffff7ffdg14/7ff7g14/7ffffffffdfffff7g41/7fffff5g87/eg88/7fffff67f5fffff7ff7g29",
  "/ecfffffff7fffdfdfffcfffffff7g11/dg17/7g17/7fffffdg47/5fffffdfffdfffffff7g77/eg17/efff",
  "ffffff7feg11/eg26/eg18/dg16/eg29/ecg29/dfdg45/efdg39/cg28/7ff7g20/7ff7g32/7g14/dffffff",
  "ff7ffffffdg13/5g15/dfdg41/eg11/eg32/effeg15/dfffffffeg33/dg41/dfdg87/dg29/dg17/cg11/5g",
  "89/dg29/dfdfffdg11/5g23/7g47/dg17/dg40/eg18/dg43/eg32/edfffffffeff77ffff7g17/7g17/7g17",
  "/7g30/dg40/eg62/eg11/eg20/eg62/dg23/dg29/dg137/dffffffffeg11/eg35/effffffffeg14/7fffff",
  "eg14/dg11/eg45/cfffffffefffffeg11/eg17/eg11/dfffffcfffdfffffffefff7g71/dg47/7f7g21/7f6",
  "g15/7f7fff6f4fffff6g15/eg13/efffffefffffffffdfcg45/dg17/eg10/eg14/dg14/ecfffffffdfffcf",
  "dfffeg10/7g120/7f7g21/7f7g21/6fdfffff7g15/cg25/5g20/"]

/-- Packed bitset 12 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask12 : Nat := sunMask% [
  "f0fef1g13/0fff5f3f777f1ffd9faffc9f8f649f4f665fff7fdfffffbffffeff0f7f3g13/afeebfff74g10",
  "/eeff6ff4173fdf37bffffeffdffecfcfbf3fff3f8fdfff8fefff8fcfb66fef7fffdf7fffffbfffefff6fe",
  "f3fffffff7fdfff9fffffffffbfcfcfbfffffff6fff7f4fe75ffff7ffffdcff4fef5f7f66ff4ff5ffdfdfd",
  "fffffffffc75fff4f5g15/4fffffffffeff4dfdffdffff447f4f4f5fffffffff6cffffffbfffdfbeffd8d7",
  "ffcf9fffffffff5f9fffc8dfffca9ffffffeff6fdeffffbeffeafffffcfffffff7ff7ddeffec9fffff97ff",
  "5b9efff89fffffff5fd9ff5fd9fffffff66fefffffffffcf59fffff8f7ff6ag10/dff6fffffefffbff5f5d",
  "g19/7fffdf7ffcaffffffff4f7cfffffff73fd1ffffdff77ffff7ff73ffffffffbfddf7bfdff77fd5ffff5",
  "g15/3fd5g11/dfffffdf7ff73ff7fdbffbfd9ff7ffffeefed9fdff9fefff8dffffffeffebbfcff99g28/eb",
  "effebffcfecbfffffffefeg11/e89fdfef9ffffcbffffffe4ff57fffffffffddf74fdf7e7f77ffff5fffef",
  "fff6ff7ff65f5f7fff5f77ffff7fffffffeg14/5fecfffffff757fdfdffecffdff4f7fff1fd15f5fd1dfff",
  "f9df9fffdfff737f3f73ff9ff9d7ff51d77f575fffdf57fff77g21/dddf9fffd7ff5f5fbfdfdfdfdddfdf7",
  "f5fafffbf3ff3bffffaffefef7g13/afffbfaf72ffeffeg11/ebffffaffaf663fffffff6ff6ffbfeebffff",
  "abf6f6f3fafeabf6fefb60ff117fff3fffffadf0fff5efffeff5ff19faffff68ff4g12/5fffff3efffffff",
  "ff73fffffff6ff4de8fff97ffff5efffabfbffc9fffffff8ff99g13/effffffffeff8ffd9f8fdabfffffff",
  "cfdcdfffffdffffeffffffffafdebg13/cffcdfffdc9ffffb9fffd8dfdff8968fefbfffffbeffdcf68ffff",
  "6bf66ffaff7bfffccbffffffecf4f7effcff6fff63fbfffffafc43ffffff7ff66ff8fecf7ff4476ff4e7ec",
  "fccffdff5bfdfcfff9ffbbfffffff9fdfbfffefffdfffff9fdbbfffcfffdfceffffcffffffeg28/eebffff",
  "abfffffffdfdfffffeabfffffff9ff9dfffffff9fdfdfffffffdfd99f9fff9fbfd99g11/dfffffbfbffbff",
  "9fddbg17/9fffdddf9ffbffbfdbffdffdde0fffbf5ffffefffcfecfff9fffffff2ff1ffcffcdf8ff29ffff",
  "ffeffffdffff7bfbffaff1g14/4de8ffc9ffff2bfffffdefff89f4ff2ffdfdddg13/dfdf9fbffbbfffd9bf",
  "9fd9g16/dfffffffbffffbff9g13/dddfbg11/dfdfdf9fd99ffffbbf1fcfff1fff9fffdfdf1fdf9f3fefff",
  "ffffffbfcf9fff7fbf5fcfffffffdfffffbfffffff1fffbfffffffff4fdfdfffffffff9f5f4fffbfef9fff",
  "6fd7bfff97bffbdeffdeff9fcffeff66ffdf75ffffffffbf409ffffffeff4f57fff73fffffffdfcf3fffff",
  "f7fff5dfffffffffdf9ffffffe9fde9fdf6ff73fff777ff19fffdfd73fff177f733f7f55dffffbf7bfd197",
  "ff557fff5ff7fff73g28/d9fffd997ff531fbfffbffffbbecfefffdffdfefffcfe8g11/8fffff9fe8feg11",
  "/effeg15/8fecg10/eeg10/efff9ffbfeafe8g11/bbg10/effffdf9fff7effff599ffffabfff59ffffdcdf",
  "ffdfffffffbfffffffffdeg11/cdffffd9fff7fbfffde9g10/b9g120/60fdf9f3ffbbffffffe0fff16fff3",
  "7f8f5f9f8ff99ffffffecfddfeffffdeffffbeffffff0ff73fffffffeffdfeafffbffffff7ff531effdddf",
  "5f75ffcfffffdff9ffffffffcfffffffebffffffffefeaffcfdaffffefffffcffffffeffffeag14/efccff",
  "fffcffffc8ffffcbffcfc9ffcfeaff9fc1979ff19effdff7dfff1fffe23fffffffbfefb7bf449ffffffeff",
  "ffdffff73fffffff9fc43g13/dg10/effef1ebfeafffff01f2fffff1g11/6fffff3f6fff2f7fffefefffef",
  "6fff4f4fffff4fffffffffbfefff6f7fffffffff6f4fffffefffffffff8fcfffcfcfff4g11/9ff9ffffd9f",
  "eag11/cfdfffafeeffffffffeffcfeffdffefffffebfeaffdfddffffffffefcefecfefffffcafe8fcaffaf",
  "e9ffdfeff75fddg10/d9dfffffd73fffffdfffdfffffbfffffff5fd5ffffffd7ffffffbg17/7ff5dfbfffb",
  "7fff3bffff7dfffffffdff9bf0ff91f3fd99fffffff4fff5f3f7e3f2f5dffcfdcdfffffff4fde5fff7f5ff",
  "ffe3ffffaff0f5f3fffffff7f7dg10/5cdf2f5a9fffdcdf4f7cd"]

/-- Packed bitset 13 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask13 : Nat := sunMask% [
  "f0fef1g13/0fff1f3f777f1ff59f8ffc9f8f649f4f665fff7f5fffffbffffeff0f7f3g13/afeebfff74g10",
  "/eeff6ff4173fdf379ffffeffdffecfcfbf3fff3f8fdfff8fefff8fcfb66fef7fffdf7fffffbfffefff6fe",
  "f3ffffff77fdfff9fffffffffbf8fcfbfffffff6fff7f4fe75ffff7ffffdcff4fef5f7f66ff4ff5ffdfdfd",
  "fffffffff475fff4f5g15/4f7fffffff6ff4dfdffdffff447f4f4f5fffffffff64f7ffffbfffdfbeffd8d7",
  "ffcf9fffffffff5f9fffc8dfffca9ffffffeff6fdeffffbeffeafffffcfffffff7ff7ddeffec9fffff97ff",
  "5b9efff89fffffff5fd9f75fd9fffffff66fefffffffffcf59fffff8f7ff6ag10/dff6fffffefffbff5f5d",
  "g19/7fff9f7ff4affffffff4f7cfffffff73fd1ffffdff73ffff7ff73ffffffffbfddf7bf5ff77f55ffff5",
  "g15/3fd5g11/dfffffdf7ff73f77f53ffbfd9ff7ffffeefed9fdff9fefff8dffffffeffebbfcff99g28/eb",
  "effebffcfecbfffffffefeg11/e89fdfef9ffff8bffffff64ff57fffffffffddf74fdf7e7f777fff5fffef",
  "fff6ff7ff65f5f7fff5f77fff77fffffffeg14/5fecffff7ff757fdfdffecffdff4f7ff71fd15f1fd1dfff",
  "f9df9fffdfff737f3f73ff9ff9d7ff51d75f575fffdf57fff77g21/dddf9fffd7ff5f5f9fdbdfdfdddfdf7",
  "f5fafffbf3ff3bffffaffefef7g13/afffbfaf72ffeffeg11/ebffffaffaf663fffffff6ff6ffbfeebffff",
  "abf2f6f3fafeabf6f6fb60ff117fff3fffffadf0fff5efffeff1ff19faffff68ff0g12/5fffff3efffffff",
  "ff73fffffff6ff4de8fff97ffff5efffabfbffc9fffffff8ff99g13/cffffffffeff8ffd9f8fdabfffffff",
  "cfdcdfffffdffffeffffffffafdebg13/cffcdfffdc9ffffb9fffd89fdff8968fefbfffffbeffdcf68ffff",
  "6bf66ffaff7bfffccbffffffecf4f7effcff6fff63fbfffffaf443ffffff7ff66ff8fecf7ff4476ff4e7ec",
  "fccffdff5bfdfcfff9ffbbfffffff9fdfbfffefffdfffff9fdbbfffcfffdfceffffcffffffebg27/eebfff",
  "fabfffffffdfdfffffeabfffffff9ff99fffffff9fdf9fffffff9fd99f9fff9fbfd99g11/dfffffbfbffbf",
  "f9fddbg17/9fffdddf9ffbff9fdbbfdffdde0fffbf5ffffefffcfe0fff9fffffff0ff1ffcffcdf8ff29fff",
  "fffeffffdffff7bfbffaff1g14/4de8ffc9ffff2bfffffdefff89f4ff2ffdfdddg13/dfdf9fbffbbfffd9b",
  "f9fd9g16/dfffffffbfbffbff9g13/dddfbfffbfffffffdfdfdf9fd99ffffbbf1fcfff1fff9fffdfdf1fdf",
  "9f3f6fffffffffbfcf9fff7fbf5f4fffffffdfffffbfffffff1fffbfffffffff4fdf9fffffffff9f5f4fff",
  "9fef9fff6fd7bfff97bff39effdeff9fcff6ff62ffdf75ffffffff9f409ffffffeff4f57fff73fffffffdf",
  "4f3ffffff7fff5dfffffffffdf9ffffffe9fde9fdf6ff73fff773ff19fffdfd73fff177f733f7f55dffffb",
  "f7bfd197ff557fff5ff7fff73g25/bffd9fffd997ff531fbffbbffffbbecfefffdffdfefffcfe8g11/8fff",
  "ff9fe8feg11/effeg15/8fecg10/eeg10/efff9ffbfeafe8g11/bbg10/effffdf9fff7effff599ffffabff",
  "f59ffffdcdfffdfffffffbfffffffffdeg11/cdffffd9fff7fbfffda9g10/b9g120/60fdf1f3ff3bffffff",
  "60fff16fff33f8f5f9f8ff99ffffffecfddfeffffdeffffbeffffff0ff73fffffffeffdfeafffbffffff7f",
  "f531effdddf5f71ffcfffffdff9ffffffffcfffffffebffffffffefeaffcfdaffffefffffcffffffeffffe",
  "ag14/efccfffffcffffc8ffffcbffcfc9ffcfeaff9fc1179ff19effdff79fff1fbfe23fffffffbfefb79f4",
  "49ffffffeffffdffff73fffffff9f443g13/9g10/eff6f1ebfeafffff01f2fffff1g11/6fffff3f6fff2f7",
  "fffefefffcf6fff4f4fffff4fffffffffbfefff6f7fffffffff6f4fffffefffffffff8fcfffcfcfff4g11/",
  "9ff9ffffd9feag11/cfdfffafeeffffffffeffcfeffdffefffffebfeaffdfddffffffffefcefecfefffffc",
  "afe8fcaffafe9ffdfeff75fd5g10/d9dfffffd73fffffdfffdfffffbfffffff5fd5ffffffd7fff7ffbg16/",
  "77ff5dfbfffb7fff3bffff7dfffffffdff9bf0ff91f1fd99fffffff4fff5f3f7e3f2f59ffcfdcdfffffff4",
  "f5e5fff7f5ffffe3ffffaff0f5f3fffffff7f7dg10/5cdf2f5a9fffdcdf4f7cd"]

/-- Packed bitset 14 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask14 : Nat := sunMask% [
  "g19/dg11/dg17/eg23/dg19/eg21/eg125/5g17/dfffff7fffffdg19/cfffff6g41/5fffff6g11/6g11/dg",
  "23/5g23/7ffeg23/7g20/5ffeg14/dg29/5g11/6g14/6g14/5g29/cg11/7ffffffff7ffdg14/7ff7g14/7f",
  "ffff7ffdfffff7g17/dg23/7fffffdg38/effeg41/efffefeg71/7g14/6ff7ff6ff5ffffffff7g29/eg14/",
  "dg23/dfffffffffdfffffff7fff7f7g11/7fff7f5g35/dg11/5fffffdfffdfffffdf7g77/6g17/efffffff",
  "ff7f6g11/efff5ffff7g12/dffffeffffff7g10/6cg41/6ffffeg30/dg47/eg70/7dg10/eg11/6ff6g20/e",
  "ff4fffffeff6g12/efcffffffff7ffefffffefffff7fffff4ffeefffffdfffffdfdg15/dfdfffffeg17/eg",
  "11/eg35/eg15/dfffffffeg23/dfffffffffdfdg39/dfdg23/dfffdg11/dg23/dg23/dg29/5g41/eg23/df",
  "dg11/dg39/dg13/dg15/dfdfffdg11/5g17/dfffff7g47/5g52/7fffffeffffffdfdfffffffffdg25/eff7",
  "g14/effffffff7g14/dffffffffedfffffdfeff77ffff7g17/77f7fffffdffffffff7g14/7ff7g44/dg26/",
  "effffffdg11/dg10/eg32/eg11/eg15/dg37/dg11/5g11/7fffffdg23/dg23/7fffffdg135/dfdg15/dfff",
  "feffffffdfdg26/eg12/5g11/effffeg14/dfffffffffdfffffdg17/dfffffffeg15/cfffffffefffffeg1",
  "1/eg15/efcg11/dfffffcfffdfffffcfeg21/dg53/dg47/7g23/7f6g15/ef7fff6f4fffff6g15/6f7fffff",
  "ffff6fefffffefffffffffdfcfffffffffeg53/eg10/eg14/dg11/dffeffffffffdfffcfdfffefffffdfff",
  "f7ffdg56/7g60/7g23/7f7fff7f5g15/6fdfffff7g15/4g11/7g13/5fff6g16/"]

/-- Packed bitset 15 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask15 : Nat := sunMask% [
  "f6g17/dg11/dffdg11/dffffeg39/efeffffffdg14/6ff5g122/4g13/ddffdfffff7fffffdffdg22/7g30/",
  "5ffdfffffff55ffff4g11/6dg10/dffeffd9ffffdg11/dg12/bg13/eg15/dg17/dg10/dbg23/9fffffff7g",
  "15/bg11/bg13/7g14/ddg23/dffffcbg19/7ffd9ffffdff7fffff7ff7g29/7g30/dg10/73ff7fdbfffffff",
  "f7ffffeeffffffffbfffffbg17/bg35/bffeg26/bg20/4ff7g10/dff7g23/efffff6ffdffffffff7g27/df",
  "ecffffffffdffdfdfffffffff6g13/dffffffdffdfffffff7g18/dg17/7g22/ddg10/dg15/df7g12/bffff",
  "fbg29/bg23/bg22/efffffffff7fefffffffff7fefff5ff7g14/dg23/cffdg38/6ff5ffcg148/7g14/ddf7",
  "dffff7ff7g23/5ffffffff7fff7g10/ddfffffff7g14/75ffff5fffffffffdff5ffdffffffffbffffffffd",
  "fdg35/eg35/eg23/ebg11/dffffffffdfdfffffffffdfd9g11/9g26/dfddg23/dffdg14/dff6g10/efffdf",
  "fdg14/9ffffffffcffbg17/7fffffbffdg14/5fecffdfffff3g14/6ff3g20/dfdg11/dg36/bffdg13/ddg1",
  "4/dfdg12/bff5g13/dfffdfdfff7g25/dg35/dfffdg40/effdfffdfdfffffffffdffdg22/eff7g12/dfcff",
  "ffffff7fff5g26/dffff77ffff7g11/7fffff7ffffffffddg11/9g13/7g39/9fffff3g11/bfecffffffffd",
  "fefffdffdg11/dg10/eg30/efeg11/eg15/dffbg253/ecffffffffbg13/7ffffffdfdg14/effdffffffffe",
  "g12/cg11/effdfeeg13/73ffffffff5f75ffcffffffff9g32/cffbffffefffffeg27/efcdfffffdffffdbf",
  "fffcfffffffffcfebfffff3f7fff9feffdff7g45/7ffffffffdfcdg28/eg12/1ff6g23/7f7g23/4fffff6g",
  "11/efffeg11/6fcfffffefffffffffcfcfffffffff6g14/9fffffbg14/dfdg26/effffffffebffffddffff",
  "ffffeffffecfefffffdbffcfdbg13/75g13/d9g34/dg33/7ff5g11/3fffff7ffffffffdff9ff4g23/7f7ff",
  "fffdg17/dfffff7g12/bffcfdg12/dg10/5dfffffbffffffff4f7df"]

/-- Packed bitset 16 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask16 : Nat := sunMask% [
  "f0g17/0g11/1fffffag32/effag19/eefffff6g14/6ffef73ffff7fffffefffffecg11/8fffff8g35/eg11",
  "/7g17/eg11/7fffff7ff7g10/dfffdfffff7f7fff4fffffdfdg11/dfffff7g17/efffffffffeff6g10/66f",
  "f6f6g11/6eg10/dfffffdbffffcg11/dfffffdfffffeeg10/eg18/eg17/eg11/bg23/bfffffff76feg18/a",
  "ffffeeg13/efffffefffbg31/7ffefffffffff7g10/7ffdbffffdff77g17/bfdffffffff7ffffffff7g45/",
  "7ffbffffffff7ffffeeffffffffbfffffbg14/effbg29/efefffbffefeg23/eeg19/e6ff7g10/dff76g13/",
  "dffffffffefffff7ffdg36/7feg24/6fffffdff3ffffdffffffbffdfffffff7fff7ffbffdffbg23/7g22/d",
  "g11/7g15/df7g12/bfffffbffffeg15/bffffffffeg17/efffffafffffeffffffff7ff6ffffeefffffeff7",
  "f6fffffffff7fffff8ff7g14/0g11/7ff7ffafffffcg62/eg133/7bg16/79ffff7bf7fffbfffffffdfffff",
  "ffffdf5ffffffff7g12/bfdg23/7ff7ff7fffffffffdfffffdffffffffbffffffff9fdg15/bfdbg16/eg35",
  "/eeg22/eag20/bg11/dfdbffbg35/bfdg44/e1g16/edg14/3ffdffeffdg10/efffffffff7ffbffaffbg14/",
  "6fefffeg20/5ff3g122/1g13/dfff1fdfff3g11/bg49/dg32/7bffffffffbfeffdfff9fcfffffffffdff7g",
  "11/efffffffeffeff7g14/cffffffff7fff7g26/dffff73ffff7ffffffffdff73ffff77f7fff7f57g22/7f",
  "f7fff7g37/7fff3g13/ecg10/efffffe8g11/8fffff9ffafeg30/afeeg10/eeg10/eg260/60ffffffffbff",
  "fffffefffff7ffffff8f5fff8ffbg13/efffffeg12/ag11/effffeg11/7ff73ffffffff5f77ffcffffffff",
  "bffffffffcg17/efeaffcffeg10/effffffeg20/efcefffffeffffeeg20/9ff3f7fffbfeffdff7dg17/bfe",
  "fffffeefffffffefffffffff7ffffffffbg28/effeg12/3ff2g17/6fffff3f7fff2f7fffefefffefefffdf",
  "5fffffefffffffffbfefffeg11/6f4fffffefffffffffefefffffffff4g14/bfffffffeag34/efffffefff",
  "fffbfebffffdg11/cffeffefffffffffeg16/75g13/dffffffff7g24/dfdffffffff7g24/7ff7g11/7ffff",
  "f7g11/bff6g17/4fffff7fffff6fffffcffeffffffffdg14/efffffaffag11/7g14/eff6ffaffffffff4ff",
  "ef"]

/-- Packed bitset 17 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask17 : Nat := sunMask% [
  "f5g17/cfffff7f7fff5fffffefffffcfeeffff77g17/eff5f7g39/effef77ffff7fffffefffffecfffff7f",
  "ffffdfffffcfffffcg29/7g11/7g17/eg17/7ff7g14/dfffff7ff6ffdg19/d7ffff7g27/eg13/57ffff6g1",
  "1/6eg10/dffffffbg16/dfffffceffffceg13/effffffffeafffffeg13/efffeg11/bg17/bffffdg11/eg1",
  "1/5ffffffaf7ff6eg13/efffffffffbg25/7ffffffffeg11/7ffffffff7ffdbg13/7ff73g13/7ffdff77fd",
  "7ffff7g45/7ffbg23/bfefffbfffffffeffebffdg32/effffebffdg13/eg53/dffeff77ffff5g14/7ff5ff",
  "ffffff7g29/eg30/5fffffffdbfffffbffdfffffff7bff7f7bffdffbf7ff7ff77f5ffffffff7g26/dfffff",
  "fff7ff5g15/df7g12/bfffffbffefeg15/efffffeff6g17/efffffaffff76g16/eeffffffff6f6g11/efff",
  "dff7g14/cffffffffeffdg11/cff7g38/eg38/bg26/dffffffffbffffffffdg56/bg13/7dg25/eeg10/cef",
  "fffffffdf5fffffeff7fff6g10/c6fffffff7ffffffffeef7ff5fffff6fffffffffdff7ffdffffffffbg16",
  "/efffdfffffdfdbg16/eg35/eeg22/eag32/dfdbg38/dfdg23/dffffffbg31/ecg14/bffcffeffdff7g17/",
  "7fffffaff5g16/efffefffff7g14/eff2g20/dfdg11/dfffdg35/dg13/dg33/5g17/dfffff7feg11/eg63/",
  "7g13/eff7fffff7fffbfeffffffdfefffff6effdf7g11/66g10/6ff7fff7g10/effffffff7g30/df6g27/7",
  "f7bffffdffffffbffffd7ffff57ffff7g47/73g14/dg10/efffffecg11/dfffffdfebfeg30/dfeeg10/eg3",
  "6/bg16/dfffff7effff5bg10/5g29/dg23/7g18/bg121/75ffffffffbfffffffeeffff6fff3ffffdfffcff",
  "bg19/eg24/effffeg14/73ffffffffdf77ffdffffffffbffffffffdfffffffebg11/bffcfdeg10/effffff",
  "effffeag14/efcg11/dg21/dff7f7fffffeffffffdffffffff6g13/7ff56g17/7ffffffffdfd6g25/eg15/",
  "6ff7g17/efffff7f6fffffffffefffffef7fff5f5fffff6g15/7f7fffffffff6fcfffffefffffffffefeff",
  "fffffffcg14/bfffffffeg41/effffffffefffffdg11/cffeffefffffdfffffeg11/eff7g51/7fffffff7g",
  "35/7fff7fffff7g11/bff7g17/cfffff7ffeff7fffffcffeffffffff5g14/efffffaff5g11/7g17/6ffbff",
  "ffffffeffef"]

/-- Packed bitset 18 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask18 : Nat := sunMask% [
  "75g16/effffff5fffff7fffffeffffecffff64g22/75fffff7g28/efffff6effff77ffff7fffffefffffef",
  "ffff65fffff5fffffcffff6cffff64g22/67g11/7g16/ecg10/7ffffff5g23/5fffffdg17/5g17/dg11/5f",
  "ffff4g23/cfffffdfffff7fffff5g23/dfffffefffffcg16/effffffdfffff7fffff7ffff75g17/7g22/7g",
  "11/eg23/7fffff6g11/6g11/7g17/efffff7fffffefffffeg17/7g17/7g17/7fffff77g53/7g23/dffffeg",
  "11/edfffffdg10/eg24/dffffedfffffdg23/dg11/dg28/eg17/6fffff6g41/efffff7g17/6fffff77ffff",
  "f5g23/7fffffdffff7fffff75g35/dg10/7ffffffdfffffdffff7dfffffdfffff5g29/cfffffcfffff4g17",
  "/dfffffdfffff5g23/4fffffcfffffeffff75fffffdg16/effffff5g10/6cg16/7g11/6ffffff5fffff4ff",
  "ffeg54/dfffffdg11/efffffcg65/cffff75g10/eg11/65fffff7g28/6g12/7g10/7g11/7fffffeffffffe",
  "fffffdfffffdg35/dg11/dg29/dfffffdg23/dg41/dfffffdg35/dg29/dg11/dg10/75g29/cffff7dg16/7",
  "ffffffdffff75fffff7ffff7g18/7g11/eg29/dg11/dg35/dg11/dg17/dfffffdg11/5g23/5g47/5fffffd",
  "g23/5g16/7fffff7fffffeg11/6ffffffdfffffcfffffcg28/6g11/7g23/ecffff6cffff7ffffffdg16/75",
  "fffffdg10/7fffff7g11/7g18/5g47/dffffefffffeg12/dg10/eeg28/edg11/dffffeg12/dfffffeg250/",
  "75g23/7g11/cg29/dg16/74g10/7ffffffcg11/dfffffdfffffdg17/dg17/cg35/dfffffcg23/dfffffdff",
  "fff5ffff7dffffefffffeffffffdfffff7g10/6g17/6g11/65fffff5g34/6ffffff7g23/5g11/efffffcff",
  "fff4g17/dfffff7fffff5fffff4g17/dfffffcfffffcg10/7g11/eg29/6g11/6g11/7g11/7fffffefffff7",
  "fffffeg11/7fffff7fffff7g53/7g11/7g11/7g11/7g24/7g23/5fffff7fffffeg11/4g23/5fffff7fffff",
  "5g17/6fffffcg10/"]

/-- Packed bitset 19 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask19 : Nat := sunMask% [
  "g43/eg71/effff7fffff7fffffeg35/7g53/eg11/7g30/7g23/7g59/eg53/eg82/7g41/7g47/7fffffeg41",
  "/7g23/7g83/eg155/7g41/eg23/6g12/7g23/7g17/7g119/7g53/6fffffeg41/7g11/eg28/7g12/6ffffeg",
  "149/7g11/eg71/7g11/7g12/eg257/7g65/7g29/7g161/7g47/7g58/eg131/7g23/7g83/eg30/eg400/7g7",
  "8/eg41/eg107/7g71/7g17/efffff7g23/7g11/7g23/efffffeg10/7g41/7g23/7g11/7fffffefffff7fff",
  "ffeg17/7fffff7g65/7g11/7g11/7g48/7fffff7g41/7g11/7g34/"]

/-- Packed bitset 20 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask20 : Nat := sunMask% [
  "g43/cfffffcg23/dg41/effff7fffff7fffffeg35/6g23/7g41/7ffffff5g23/7fffffdg35/dg47/dg64/e",
  "g23/7g77/7fffff6g11/6g35/7g47/7g17/7fffff7g83/eg18/dg71/dg58/6fffff6g41/eg23/6g12/5g23",
  "/7g17/7g59/dfffffdg11/7g35/efffffeg53/7fffffefffffefffff5fffffdg23/7g10/6cg28/7g12/6ff",
  "ffeg78/cg70/7dg10/eg11/7g35/6g23/7g11/7fffffeffffffefffffdfffffdg107/dg41/dg41/dg41/dg",
  "11/5g35/dg23/dfffff5g29/7g11/eg77/dg29/dfffffdg11/5g23/7g47/5g29/5g28/eg18/dg76/edffff",
  "fdffff7g23/7g17/7fffff7g11/7g66/dffffeg18/dg10/eeg29/dg29/dg340/7g36/dg41/cg41/eg23/df",
  "ffffdfffff5fffffdg65/5g47/7g23/7g17/efffff4g17/dfffff7g11/6g23/cfffffeg64/eg29/eg11/eg",
  "17/7g59/7g11/7g11/7g11/7g24/7g23/7fffff7g17/4g23/5g11/7g17/6g16/"]

/-- Packed bitset 21 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask21 : Nat := sunMask% [
  "f7g23/7fffff7fffffefffffefffff7g23/7g41/effff77ffff7fffffefffffeffffff7fffff7fffffefff",
  "ffeffff77g35/7g17/eg10/7ffffff7g23/7g59/eg23/eg47/eg130/7g23/7g23/7g29/7g17/7g23/7g83/",
  "eg155/7g41/eg23/6g36/7g16/77g46/7g66/efffff7g53/6fffffeg10/7g41/eeg28/7g12/effffeg149/",
  "77g10/eg60/7g10/7g11/7fffffeffffffeg287/eg35/7g41/eg125/7g23/7g77/7g28/eg132/7g112/eg2",
  "3/eeg316/77g23/7g11/eg47/eg77/eg41/eg40/7fffffefffffeg53/7g41/6ffffff7g23/7g11/efffffe",
  "fffff7g23/7g11/6g23/efffffeg22/eg71/eg11/eg17/7g83/7g11/7g24/7g23/7fffff7fffffeg11/7g2",
  "3/7g11/7g17/6fffffeg10/"]

/-- Packed bitset 22 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask22 : Nat := sunMask% [
  "7g17/effffff7fffff7fffffefffffeffff77g22/77g40/eeffff7fffff7fffffefffffeg12/7fffffefff",
  "fefffff77g35/7g17/eg10/7g30/7g23/7g29/7g29/eg178/7g23/7g17/efffff7g47/7g23/7g113/eg125",
  "/7g41/efffff7g17/6g12/7g23/7g17/7g113/efffff7g29/7g23/6fffffeg10/7g41/eeg28/6g12/effff",
  "eg161/eg18/7g41/7g35/eg257/7g29/eg35/7fffff7g35/eg149/7g106/eg24/eg34/eg36/eg148/eg23/",
  "eeg46/eg269/7g24/7g11/eg47/eg10/7ffffffeg59/eg41/eg40/7g11/eg23/eg29/67fffff7g34/6g30/",
  "7g11/efffffefffff7g29/7fffff7g23/efffffeg22/eg71/eg11/eg17/7g83/7g11/7g48/7fffff7g17/7",
  "g23/7fffff7g40/"]

/-- Packed bitset 23 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask23 : Nat := sunMask% [
  "51ff11fffff5b99f9f353ff7fffffff99f9b115f59d9ff99777ff7151f11911f1f99bfbdf31f51db9fd957",
  "5f5f115f51f11f119dffdb11ff9fd1ff19c8ffa8cfff9ce98fcfd9bffbffbffbf8af8fc8cf8cefffaaddff",
  "fdcc8f88ffffffc9ef8cfaafead88fd9cecfcfc88fcff88f88dcffcac8fff8dd9fd9f4ff64ffff74fcefef",
  "f57ff7f7fff7fcefeef46f6ffcffecfc6ff4f57f75fffffffdfffdf46ff4fffffff66f6ff47f6ffe6f64f4",
  "fff6f4ff64f66f64faffaffffffef98f8ff9bffeffbffbf89f8afceffcf8ff88fceffcfcdfecfaaf8fffff",
  "fff88fcff88fc8fffffff88fc8f88f88fcff8af8ff88f88fc9ffffff8fffd4ac8fff14fff2fffffffc8f8a",
  "044f88aeffaaffffff151f91040fff8daffcf40fc08c8fc8464fcf040fc2ff0f8804ff82ffffff048fa0ff",
  "ffff0fff1faaff8f022ff2733ff3ffffff824f088bfff8476ffc064f20020f0fabffaef20f40cecfcc4f5f",
  "4f0f2ff4f20f2006ff8202ff02030f0826ff622fff36ffffbf66fff677fff3feffaa2eff2affffff66fff6",
  "ffffff36ff2fafffaefeff62beffea77ff7fa6ff62f6ff226fff6626ff22f6ff22e4ff564fff76ecffdf66",
  "fff6fffffffcffde4cff5eccffde65fff654ff5644ff5fcdffdeffffdecffffe46ff5f64fff7f4ffd654ff",
  "5f44ff5644ff56f9ff00fffff4fb8f8ff12ff6ff7ff3f98f8af1ff28f9ff88ffeffef50ff0f10f0ff9af8c",
  "f32ffffbafeaf74f4ff10f60f9ff88fdff8af5ff44f50ff0afffaf6fff7fafafaf222fff733fffffafaf22",
  "6f2faaffbfeeefff262f2f22afffafafaff22f6fbaafffffffff22ff6ffaafaf36ffff32ff2f362f2f11ff",
  "110fff16af8faff02ff2737ff3ffffff195f1988ff98446fff262fa2000f0f89ef8ff22f62ffffff46ff4f",
  "20ff40f04f0005ff0a00ff00ffffff00ff002fff36a8ff8f22fff2g12/80ff08faffaa64fff424ff0000ff",
  "0ff9ff8cf4ff44c8fff8ffffff11ff51f1ff0005ff0282ff4400ff001bfff31ffff7b99fff19bff37b3ff3",
  "f99ffb99fffbffffff5d7ff71f1ffb1f9fff99bffff91ff3ddffff7f7g10/ddff77dfff719fff3191ff344",
  "ffc41fff94a88f9f113ff37b3ff3ffffff104f88g12/8f0f80100f9fffefccff0ff0cc8fc8464fcfa8afc8",
  "fffffff5ff8211ff93000f8088ff880fff14aaafaf206ff27f3ff3fc8f8a004f08f8ff88ffffffcc8f883f",
  "6f2fc9af9cf10fc0g19/54f4c04ff0362ff26020f0080ff408fff15a88f8fa42ff2f33ffbf88f8a806f088",
  "8ff88f7fff5850f08901f0f89fffcf10f40d8efc8e66f6f802f40f11f11d5ff17efffa280ff2000ff00fff",
  "f1fa88faf202ffff33ff3ffcf9a00cf8899ffffcceffcffffff240fff9dbf9ff01fe4888fc84fcf4f222ff",
  "6fffffff4ff02f0ff00222f2251ff1f1fff15b9bf9fb9bfff733ff7f9ff9f337f3f99ff9d557ff5553f559",
  "f3f1f99bf9dffffffbfbfff57ff5f13bfdff13f1f55ffd7d1ff15113f1504fffa8fff16a89faf02aff2fff",
  "ffffc8fcaffffff88ff8efffffffc8faa001fff8fafaef00ff28c8fca4f4f4f000fc2ffffff04ff4200ff0",
  "2000f0200fff00fff14a8ff8f00fff27ffffff8ffca00ff0f8fff88ffffff04ff0f0fff0f89ffacfffffff",
  "8ffc8ffffff00ff40f0ff0004ff020fff0002ff008cffa8ffff9cecffcf88fffafffffff9fffa88ff88aef",
  "faaccffff8fffac9dff9f89ff8cfaffeaafffeaffffef89ffcffaff889dff9b88ff8988ff98g120/99ff99",
  "1fff35bbff9f5d7ff7f77ff7ffffff135f19ffffff757ff5171f11111f1f99bf9df1ff51999ff9775f5f11",
  "1f51f3ff3315ff1311ff11313f1100ff800fff14e88fff0f2ff27f3ff3f88fff88cf8888ffffeceffc460f",
  "08446f4fc9efacf01f40cccffc464f4f222f62f88ff80fff0202ff00445f4404ff021fff17ecff8f04eff2",
  "g12/8cef8e8cff8a446ff6057f028ceg10/4fff28cefcaceefcf066f42f46f220ffff204ff02246f222bff",
  "230fff14edcfff0f3ff2ff3ff3ffffff2b6ffa89fff85d7ff54d8f00f98f0fa9afcdf90fc089ffc84f4fcf",
  "1f1ff0ffff000dfff219ff0f0bff1062ffff8fffdfa88fcf002fff733ffffaafef226fef88ffcf446fff04",
  "0fcf000fcf89afcff22fef8f8fcff6cfcf0f0feff98fcf04ffcf88ffcf400fcg11/9dfc9f8ff8fffafbbff",
  "bfdcffef9ef8cffff88fefffcfcaf88f88f9ffbafaefddfccf88fc8fecfdffccffcf88f88fffffff8ff88f",
  "ccfcc11ff993fff3fb99f9f557ff77bbff3fddfdf397f1bffffff557ff7151f59111f9f99bf9dffffff999",
  "fdfd7ff5f111f51f13f11d5ff57ddffdd999f99f0fff0ffff54fa8f8ff02ff6f3fff3ff8f8af4cf4cfffff",
  "ff46ff4fc0f00f46fffffbf9df00f40f88fc8f65f4ff00f60f40f00f4ff0afeffccf00f80"]

/-- Packed bitset 24 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask24 : Nat := sunMask% [
  "11ff11fffff5b99f9f113ff3fffffff99f9b115f1999ff99777ff7151f11111f1f99bf9df11f51999fd957",
  "5f5f111f51f11f119dff9b11ff1f11ff11c8ff88cfff9ce88f8fd9bffbffbffbf88f8fc8cf88efffaaddff",
  "fdcc8f88ffffffc9af8cfaafeac88fc9cecfcfc88fcff88f88ccff8ac8fff8d99f99f4ff64ffff74fcefef",
  "f57ff7f7fff7fcefeef46f6ffcffecf46ff4f57f75fffffffdfffdf46ff4fffffff66f6ff46f6ff46f64f4",
  "fff6f4ff64f46f64faffaffffffcf88f8ff8affaffbffbf88f8afccffcf8ff88fceffcfccfccf88f8fffff",
  "fff88fcff88fc8fffffff88fc8f88f88fcff8af8ff88f88f89ffffff0fff94ac8fff04fff2fffffffc8f8a",
  "044f88aeffaaffffff151f91040fff8daffcf40fc08c8fc8464fcf040fc0ff0f8004ff82ffffff040f80ff",
  "ffff0fff1faaff8f022ff2733ff3ffffff024f088afff8466ff4060f00020f0fabffaef20f40cecfcc4f4f",
  "4f0f0ff0f20f0006ff0202ff00020f0026ff222fff36bfffbf66fff677fff3feffaa26ff2affffff66fff6",
  "ffffff26ff2fafffaef6ff62aeffea77ff7f26ff62f6ff226fff6626ff22f6ff2244ff564fff56ecffdf66",
  "fff6fffffffcffde44ff5eccffde44fff644ff5644ff5fcdffdeffffdecfffde46ff5f44fff7f4ff5644ff",
  "5f44ff5644ff56f1ff00fffff4f98f8ff12ff2ff3ff3f98f8af1ff08f9ff88ffeffef50ff0f10f0ff9af8c",
  "f32ffffbafeaf74f4ff10f40f9ff88fdff8af5ff44f10ff0afffaf6fff7fafafaf222fff733fffffafaf22",
  "6f2faaffafeeefff262f2f222fffafafaff22f6faaafefffffff22ff6ffaafaf26ffff22ff2f222f2f11ff",
  "110fff14af8f8ff02ff2733ff3ffffff115f1988ff88446fff262f22000f0f89af8ff22f62ffffff46ff4f",
  "00ff40f00f0004ff0200ff00ffffff00ff002fff36a8ff8f22fff2g12/00ff08faffaa44fff404ff0000ff",
  "0ff9ff8cf4ff4488fff8ffffff11ff51f0ff0004ff0200ff0000ff0019fff31ffff7b99fff193ff37b3ff3",
  "f99ffb99fffbffffff5d7ff71d1ff31f1fff99bffff91ff3dddfff7f7g10/d5ff75dfff719fff3191ff344",
  "ffc40fff94a88f8f113ff3733ff3ffffff004f88g12/0f0f80000f8fffefccff0ff0888fc8464fcf888fc8",
  "fffffff4ff8211ff91000f8088ff880fff14aaafaf002ff27f3ff3f88f8a004f08f8ff88ffffff8c8f882f",
  "2f2f89af8cf00f40g19/44f4404ff0322ff22000f0080ff008fff15a88f8f802ff2f33ff3f88f8a804f088",
  "8ff88f5fff5840f00800f0f89fffcf00f40888fc8e66f6f800f40f11f1195ff13afff2280ff0000ff00fff",
  "f1fa88f8f002ffff33ff3ff8f8a004f0899ffffcceffcffffff000fff99bf9ff00f40888fc84f4f4f222ff",
  "2fffffff4ff02f0ff00222f2211ff1f1fff15b9bf9f99bfff733ff7f9ff9f337f3f99ff9d557ff5153f151",
  "f3f1f99bf9dffffffbbbfff57ff5f113f5ff13f1f55ff5711ff15113f1500fff20fff16a88f8f002ff2fff",
  "ffff88f8affffff88ff8afffffffc8f8a000fff8faf8ef00ff2888fca4f4f4f000f42ffffff04ff0200ff0",
  "2000f0200fff00fff14a8ff8f00fff27ffffff8ff8a00ff0f8fff88ffffff04ff0f0fff0f89ff8cfffffff",
  "8ffc8ffffff00ff40f0ff0004ff020fff0000ff0088ff88ffff9cecffcf88fffafffffff8fffa88ff88aaf",
  "faaccfffd8fff8899ff9f89ff8cfaffeaafffeaffffef88ffcff8ff889dff9b88ff8988ff88g120/99ff99",
  "1fff15b9ff9f557ff7f77ff7ffffff115f19ffffff557ff5151f11111f1f99bf9df1ff51999fd9575f5f11",
  "1f51f3ff3315ff1311ff11111f1100ff000fff14a88fff0f2ff27f3ff3f88fff88cf8888ffffcceffc040f",
  "00444f4f89af8cf00f40cccffc464f4f222f62f88ff80fff0200ff00444f4404ff021fff17acef8f046ff2",
  "g12/8cef8a8cff8a446ff6046f028ceg10/4fff28cefcaceefcf046f42f46f020ffff204ff02046f022bff",
  "230fff14edcfff092ff27b3ff3ffffff2b6ffa89fff85d7ff50d0f00f90f0f89af8df90f4089ffc84f4f4f",
  "0f0ff0ffff000dfff209ff0f09ff0022ffff0fffdfa88fcf002fff733ffffaafef226fef88ffcf446fff04",
  "0fcf000fcf89afcff22fef8f8fcff64fcf0f0fcff88fcf04ffcf88ffcf000fcg11/9df88f8ff8fffafbbff",
  "bfccffef8cf88ffff88fcfffcfc8f88f88f8ffbafaefccfccf88fc8fecfcffccffcf88f88fffffff8ff88f",
  "ccfcc11ff113fff37b99f9f557ff7733ff3fddfdf115f19ffffff557ff5151f11111f1f99bf9dffffff999",
  "fdf57ff5f111f51f11f1155ff57ddffdd999f99f0fff0ffff14f88f8ff02ff2f3fff3ff8f8af44f4cfffff",
  "ff46ff4f40f00f44fffffbf9df00f40f88fc8f64f4ff00f40f00f00f4ff02fcffccf00f00"]

/-- Packed bitset 25 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask25 : Nat := sunMask% [
  "ffff73g29/bfffffbffffdbg28/dg24/7g10/dfffff5g125/e4ffff7g29/6fffffecfffff4g17/dg16/7g1",
  "2/5fffff6g10/eg131/dg23/9g11/bg41/dg11/dfffffag11/efffffff6fff1feg10/27ffff3ffffffefff",
  "08fffffd4ffffc6g15/aeg12/dfffdfefffffffff3fffffa2ffffff5fff0f6fff6g11/bffffff77ffff3ff",
  "ffbg29/7fefffeeffffeg11/7g17/e67fff3fffffffeffff6ffff7effffdffffff6g12/6fff7edfffff6ff",
  "ff77fffffffff7g11/dg11/dg12/7ffff7fefffde7fff5ffffffdfffffdffffdg12/7g10/7fffffddg16/7",
  "fffffddg40/d5g18/efffag19/6fff7fffffffefffff6g15/bfffffeg13/efffeg17/af7fff6fffffffcff",
  "fbeefffaffffffafffffbg16/9fffffff7g11/cfffcg17/7fefffefffff3dffffbaffff4cg10/afffffbff",
  "fff9g23/ag29/cg23/dfffffdfffffbfffffcfffff8f5ffffbdg16/3g12/dffffbffffff5ffff77g29/7g1",
  "6/7fffff77ffff77fffffefffefffffdceg10/3fffff3g58/dfefffcg12/3ffffd3g131/2ffffffefffeg1",
  "7/bbffffeaffffaaffffffeg11/effffeffffeg11/7fefffefffff33fffff7ffffbfffff6g11/bg24/bfff",
  "fbg29/bg41/bbffffbfffff7g24/7ffffdg12/dg16/7g23/5fffffdfffffdg11/d7ffff5fdfffffcfff7fe",
  "fffeg17/dg11/dg37/5fff5fffffcg11/6f6fffcf5fffff6ffff25ffffceg10/27g10/bcfffafdfffccfff",
  "fff6fffffffff6g35/d9ffff226fff00ffff4fefffag35/afffffbfffffffeg15/bg35/bfefffefffffbg2",
  "41/cffffa6fff3eeg10/27ffff7ffffffcfffabdfffffefffffefffffffff6fcfffeeffffefffffff7fff7",
  "feg10/bffffaa6fff6e5fff6fffffff5fff1g25/dfff9fdfffaf5fffff7g29/dfffdfffffdfffff3ffffff",
  "f7fff2fffff2fffff235fff1dg11/3fffff3ffffff7ffffadffff8ffffff7fffffffff7fffffcdffffcfff",
  "ffffdfffdg18/2ffff2f5fff1f7g15/cfffffff7g11/7fffefdfffdfffffff7g21/eg11/dfffffeg11/eff",
  "fffdf7g15/9fffff9ffffffafffffbg23/dg16/aeffffcg11/dg12/9g10/98ffffff7fffbg11/dg17/df7f",
  "ffbg13/7g33/5fffffdfffff1bg16/9g12/dg17/3ffff9bfffffcg11/4g16/9dg16/dfffffefffffd9ffff",
  "aeg12/"]

/-- Packed bitset 26 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask26 : Nat := sunMask% [
  "g250/7g77/7g277/6fff3feg11/7g23/cg35/dfffffeg15/bfffffff5fffffffff7g11/bg17/bg29/7g23/",
  "7g23/bg49/dfffff6g15/7g41/7fefffff7g69/7g71/bg95/bg13/cfffbfffffbg73/efffffffffbg29/bg",
  "95/bg13/dfffffdg41/dg71/eg11/eg77/eg393/7g59/7g23/7g29/7fffffffefff7feg71/7g23/6fffff7",
  "fffffefffffdg35/dg63/bfefffbfffffffefffbg101/bfefffffffffbg241/cfffffefffbfeg29/dfffff",
  "eg15/7fdg17/7fff7feg15/bf6fffff5fff7fffffffdfffbg31/dfffffdg35/dg15/bg11/bfffffbg11/3g",
  "53/7g47/bfffffff7g23/7g17/dg71/7g21/bg95/bfffffff7fffbg83/7g11/3g17/bg35/bg71/bg13/"]

/-- Packed bitset 27 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask27 : Nat := sunMask% [
  "g280/7g209/dg23/dg65/dfffffeg11/efffffff7fff5g12/77ffff3g10/5ffffffddffffc7g16/eg12/dg",
  "29/dfffffffff6g24/3g41/eg34/e6g17/7ffff7effffdffffff6g16/7g35/dg29/7g11/dffffffdfffffd",
  "ffffdg12/7g10/7ffffffdg22/ddg41/7g22/eg77/eg17/efffffefffffffdffffeffffeffffffbfffffbg",
  "16/dg23/cg36/affffedg22/dg53/cg23/dfffffdg11/efffffdf5fffffdg16/3g12/dffffbffffff7ffff",
  "7g30/7g39/effffffcg11/3fffff3g77/3fffff3g370/7g24/7ffffdg65/dg12/7ffffdfdfffffffff7fff",
  "ffeg29/dg37/5fffffffffcg13/7fffeg30/eg12/dfffffffffddg16/eg35/dffffffeffffedffffefffff",
  "eg107/eg247/dfffff7fff7g13/7g11/dfffffdg23/dg17/7g23/7fff7fdg11/5fff5g31/dfffef5fffff7",
  "g39/dfffff7fffffff7fff6fffffeffffff35fff5g12/3fffff3g24/7g15/efffffcg30/2ffff6fdfffff7",
  "g35/7fffffdg11/7g185/7g53/7g45/7bg29/dg17/3fffffbfffffdg11/4g17/dg29/bg18/"]

/-- Packed bitset 28 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask28 : Nat := sunMask% [
  "ffff73g40/dbg28/dg24/7g16/dg125/e4ffff7g29/7fffffecfffff4g17/dg35/6g10/eg131/dg23/dg65",
  "/dfffffeg11/efffffff6fff5feg10/37ffff3ffffffefff4ffffffd7ffffe6g29/dg21/e2g12/6fff6g19",
  "/7ffffbg36/efffffffffeg29/e6g23/effffdffffff6g16/7eg11/7g22/dg29/7ffffffeffffdffffffdf",
  "ffffdffffdg12/7g10/7fffffddg16/7g48/7g18/efffeg19/6fff7fffffffefffff7g21/eg17/eg23/eff",
  "fffffcfffffefffeffffffafffffbg16/dfffffff7g15/cg30/dg10/7cg10/eg35/eg53/dfffffdg17/cf5",
  "ffffbdg16/3g12/dffffbffffff5ffff7g30/7g28/7g17/cg11/3fffff3g77/3fffff3g370/7g29/dg29/7",
  "g29/dfffffdg19/dfffffefff7fefffeg67/5fffffffffcg25/effffefffffdeg10/eg12/cfffefffffccf",
  "fffffefffffffffeg36/dffffeffffffeffffefefffeg35/eg13/eg305/cfffff6fff7feg11/7g11/cffff",
  "fdfffffefffffefffffffff7fcg17/7g27/7g13/5fff7g25/dfffdfdfffef5fffff7g39/dfffff7g11/7ff",
  "fffefffff6b5fff5g12/3fffff3g12/dffff8ffffff7fffffffff7ffffffdg12/dg22/2ffff7fffffdf7g1",
  "5/cg19/7fffefdfffdfffffff7g21/eg29/eg23/dfffffdffffffbfffffbg23/dg47/9g11/8ffffff7g15/",
  "dg19/7g17/7g45/5bg16/dg12/dg17/3fffffbfffffcg11/4g17/dg29/9g18/"]

/-- Packed bitset 29 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask29 : Nat := sunMask% [
  "ffff73g29/bfffffbffffdbg28/dg35/dfffff5g126/5ffff7g36/dfffff5g34/7g12/7fffff7g142/dg23",
  "/dg53/dg11/dg25/6fff5feg10/77ffff3g10/5dfffffdg36/dfffdfefffffffff7g19/6fff7g18/77ffff",
  "bg34/7feg21/7g36/7g10/dffffff7g16/7fffffff6ffff7g10/7g41/7fefffdg12/dfffffdffffdg12/7g",
  "10/7fffffddg16/7g47/d5g124/7fffffffcg16/bfffffbg16/dg19/cfffdg19/eg16/bffffddg100/dfff",
  "ffdg11/dfffffff5fffffdg34/bffffffdffff7g30/7g16/7fffff77g11/efffffffffdfeg10/bfffffbg5",
  "8/dfefffdg17/dbg131/3ffffffeg28/bfffffbg18/eg21/7fefffffffff73fffff7g10/7g125/7g59/7g2",
  "3/5fffffdfffffdg11/dfffff5fffffffefff7feg33/dg37/7fff5fffffdg13/6fffdfffffff6ffff77fff",
  "fdeg11/7g17/dfffddg52/dfffff776ffff7ffffffeg107/eg251/cffffb6fffffeg10/37ffff7g11/bfff",
  "fffeg15/7fcg17/7fff7feg10/bffffff6fffffffff7fffffffdfffdg31/dfffffdg35/dfffdfffffdg30/",
  "bffff5dg11/3fffff3g34/7g11/dg30/3g12/7g23/7g17/dg93/dg59/dg35/dfffffff7g15/dg71/5g11/7",
  "bg16/dg30/3fffffbfffffdg11/5g66/"]

/-- Packed bitset 30 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask30 : Nat := sunMask% [
  "g46/dbff7fffff5f5g15/dfdg21/5ff3fffffbg10/dg125/7ffffff5ffffffff7ffffffff7g10/7ffffffd",
  "fffff5g17/dg20/7f7g12/7fffffdg136/dg12/effffffffdfdffffffeg20/dffffffffeg20/5fdfffffdg",
  "15/dfffffffff1fff1fbfff9fff7ff37f7ff3g10/0ffffffd7ffffe3f5f3g11/aeg12/5fffffff7g13/b2f",
  "fffff9fdf8fffffef7ffff6ffffbfffffff7ffff3ffffbbbfffabg11/eg17/effffeg17/6g11/e6ffff3g1",
  "2/6ffff76ffffdffffff6g16/5eg11/7ffff5g17/dg29/7ffffffeffffdfffffecfffff4ffffcg12/7g10/",
  "6effffddfffffeg10/dfffffccg34/eefffff6ffffffbfffafffffffbfffafffffff7f7fffffffbf3fff2g",
  "13/7f7f2g11/bg23/6g17/bfffffefdffffd5fff7fffffefff7ffeff7fffffffff5fff7fffffdcff7fff7f",
  "7fffff5fffffffcg23/5fff5f5dfffffeffff7cg10/afffffbfffffcg23/8g17/cg11/8fffffcg17/dffff",
  "f9fffffbg11/8f3ffff33ffff7ffdffffffff3g12/bg11/7f7ff7bg11/bg17/7g28/7g11/4fffff4ffdfff",
  "ff7ff3ff7ff3g26/5fffffdg44/3fffff3g370/3fffff37g14/7ff7ffff9g18/7ff7fffff7fdfffff9g23/",
  "dfffff9g12/7ffffffdfffffffff7fffffeg17/dfffffffdfffcfffffffffdfeg15/dfffffffff5fffffff",
  "dfcg19/dfdfffdffffcffffffbfffaffffffeg10/df9fff8fffffccffffffbfff8fffffdg29/efffffddff",
  "ffafffffbcbfffeg361/9fffff3fff3fffdfffffffff7fffffffdfff9fffbf9g15/7fff7g29/7fffffdfff",
  "ffffbfffff3fdfdfffffffff1fff37ffff8ffffff2g12/9fff8e9fffab5ffff63f7f1g33/7f5fff7f3bg10",
  "/32bfffafffff675fff5g12/6fffff7g11/efffffe5ffff57fff4fffffdffffffdg12/5g22/6ffff7fdfff",
  "df7fffffbfffffbfdg21/7fffffdfffffdfffffff5fffffdfffbg25/5g37/9dffdf8ffffffbfffffbffdg2",
  "0/dffffffffdg11/dg23/dfb9g11/8ffffff3fffbg11/dfff7ffffffffbffffff3fff1g13/3fffffffffdf",
  "bfff9g23/dfff7f13g12/bfff9ffffff1fffff5ffdg14/3g11/cg11/5ffffffff7ffffffffdffdg17/5fff",
  "ff5ff9g14/dfff"]

/-- Packed bitset 31 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask31 : Nat := sunMask% [
  "g46/dbg28/dg24/3g16/dg125/7g35/7g209/dg23/dg65/dg25/1fff5fffffdffffff77ffff3g10/5fffff",
  "fd7ffffe3g16/eg12/dg22/2ffffff9fffdfffffeg19/7ffff3g41/eg22/eg11/e6g17/6ffff76ffffdfff",
  "fff6g16/7eg11/7g22/dg29/7g11/dfffffecfffff4ffffcg12/7g10/6efffffdfffffeg16/ccg34/eefff",
  "ff6g22/efffffff7g11/bfffeg13/7g39/eg23/efffffffdfffffffffeg29/ddg22/cg23/dfffffddfffff",
  "efffffcg46/eg29/eg49/3ffff3bg16/3g12/bg11/7ffff7g12/bg64/4g11/3fffff3g77/3fffff3g370/7",
  "g24/7ffffdg59/dfffffdg12/7ffffffdfffffffff7fffffeg25/dg41/dg35/dffffcg10/effffffeg12/9",
  "fffefffffccg53/dffffeffffffcffffeg361/9fffff3fff7g13/7g17/9g69/7fdg11/1fff7g31/9fffef5",
  "fffff3g39/dg17/7fffffefffff675fff5g12/7fffff7g17/e5ffff57g16/dg12/dg22/6ffff7fdfffff7f",
  "ffffbg29/7fffffdg197/3g65/bg47/bg16/5g17/3g11/eg11/5g17/dg29/9g18/"]

/-- Packed bitset 32 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask32 : Nat := sunMask% [
  "g47/bff7fffff5f7g39/dffbfffffbg136/7g15/7g19/7g51/7f7g168/eg10/dffffffeg20/dffffffffeg",
  "20/7fffffffdg15/dg19/dffffff37ffff3g10/1fffffff7ffffe3g15/beg12/dg21/baffffff9fff9ffff",
  "feg19/7ffff3g10/abg11/eg17/eg22/eg11/e6g17/7g10/dffffff6g16/5eg11/7ffff7g17/dg29/7g11/",
  "dfffffecg10/cg12/7g23/eg16/eeg34/eefffff6g22/efffffff7f7fffffffffbfffeg29/bg23/6g23/eg",
  "17/eg53/cg23/dfffffddfffffefffffcg22/eg23/ag59/bfffffbg11/affffff3ffffffffdffffffff7g2",
  "9/7g71/4ffffffffdfffff7ff3ff7ff3g26/5fffffdg44/3fffff3g370/7g21/7ff7ffffdg35/dg23/dfff",
  "ffdg12/7g22/eg29/eg11/eg61/dffffcg17/eg12/9fff9ffffffeg53/dffffbffffffcbg365/9g23/7fff",
  "ffffdfffffffbfbg19/7g35/dg15/dfdg19/eg23/8fbfffef5fffff3fff1g33/7f5fffffbg13/bfffaffff",
  "feg18/7fffff7g17/e5ffff57fff4g12/dg12/dg22/effffffdfffff7g13/dg21/7g11/dfffffff5fffffd",
  "fffbg25/dg147/7g19/7g45/bg47/bg34/3g11/eg11/5ffffffff7g11/dg17/5fffff5ff9g14/dfff"]

/-- Packed bitset 33 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask33 : Nat := sunMask% [
  "g47/bg53/bg521/bfffffbg17/dfffffeg17/eg12/dg22/ag36/7g118/6g17/eg11/7g71/cg23/7g17/dg2",
  "3/eg35/efffff6ffffffbg11/bg11/7g11/bg83/dffffdg17/eg12/5g10/cg53/dg11/cg251/cg17/3ffff",
  "f3g77/3fffff3g395/7g23/7g59/7g126/dffffcffffffbg10/eg23/cg53/dg11/cg366/9g23/7g11/9g10",
  "6/6g12/9ffffe9ffffb5ffff6bg46/bg11/bg29/6fffff7g11/efffffe5ffff57g16/dg12/dg22/eg12/7g",
  "41/dfffffdg17/bg76/bfffffbg23/dg59/8g131/1g23/3g11/eg11/5g47/9g18/"]

/-- Packed bitset 34 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask34 : Nat := sunMask% [
  "g46/dbg10/7g17/dg24/bg16/dg125/7g35/7g53/7g271/7fffdfbfffdffffff37ffff3g10/5ffffffd7ff",
  "ffe3g16/eg12/dg22/ag10/dfffffff7g17/7ffffbg41/effffeg17/eg11/e6g23/7g11/6g16/5eg11/7ff",
  "ff5g17/dg29/7g11/dffffffdfffff5ffffdg12/7g10/7fffffddg65/7g18/bfffefffffff7g11/bg21/eg",
  "35/6g23/efdffffddfffffffffeffffffeg22/dcffffff7g15/cg23/5fffff5dg11/cg126/3ffff3g17/7g",
  "12/bg11/7ffff7bg11/bg58/6fffff5g11/3fffff3g77/3fffff3g370/7ffffff7g17/7ffffdg59/dfffff",
  "dg12/7g64/eg61/dffffcffffffbg10/eg10/dg11/ccg53/dffffeffffffcffffeg361/9fffff7g17/7g11",
  "/9fffff9g83/5ffff7g11/2g12/9fffdf9fffeb5ffff63fff5g35/5fffff7g12/2ffffefffffef5fffdg12",
  "/7fffff7g17/e5ffff57fff4g12/dg12/dg22/6g10/df7g11/bg23/7fffffdfffffdg17/bg63/ddffffdff",
  "ffffbfffffbg23/dg59/8g22/dg23/dg29/dg23/dfffff5bg16/dffffff1fffff5g17/3g11/cg11/5g47/9",
  "g18/"]

/-- Packed bitset 35 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask35 : Nat := sunMask% [
  "g12/bbbg16/bbffbdddg15/ddffffff9fffddfffffbg17/bfffffdbffbfffffffdfffffdg129/7fffff5fe",
  "ffffff7ffff7fff7fefffef57ffffcfffcfffff4fdg11/dfffdg13/6fffff77ffffe7ffff6fff6fcfffcg1",
  "39/efffff6g11/ebfffff7g23/3fffffbg10/ebffff6ffffff3fffffbg16/ebfffffffff7ffffffeffffff",
  "7fffff7ff7ffffffff5ffffffffc7f7ffe7eg23/edfff5f5fffff7ffffedffffefffefefffeg12/7g17/7g",
  "59/77fffff7fffff7g11/7g11/6fffffffff7g23/eg17/7feg15/eg19/efffffffffef6fffff6fff6fefff",
  "ff9fffdfffff5fbfffff5fffffffff7fbfffffdfffdfdfffdg19/bfffffbfffffbfffff7g23/7fff7fdg18",
  "/bg10/33g10/77ffffeg11/effffffbfffffbg10/bbg10/6fffffebffff7g11/effffb1fff55fffffbffff",
  "ff03fff73fff7ffffff1d5ffffdfffc5d7fff3fffffff1g28/3fffffffff5fffffff6fff4g126/3fffff5g",
  "13/bfff7f3fffffffff9g11/5f7fff9g61/9ffff4fff6fffff5ffbffff17ffffb3ff3g11/9g20/9g16/cff",
  "fcff5ffffabg10/7fff3f1fff3g126/bffff9fffffdbg16/bfffffbg11/cfffffd9g11/9ffffcg11/cg157",
  "/5ffff5ffffdbdfffffdbfffff3ff7g12/9dffffddfff5fdffffffbfff9dfffdffffffffbfff5fffffffbf",
  "fffdbg10/5fff7ffffffb7g10/bbbffff3bg41/3g17/bfff7f7ffff33g23/bfff76fff6ffffffbefffffef",
  "fff7g54/efffefffffff6fffff6fff6feg11/effffbg10/dfdfffffdg11/bfffbfdfff9bffffbddffffbg1",
  "2/9fffdg19/bg15/bfdfffdfdg244/b2ffff7ffffff8bfffffffff7ffffffa9fff9ddg10/dffffdeffffff",
  "7fffd9fffffbfffffefffff65ffff73g22/edfffffffff5ffff7fefffff6g16/9fffff9efffa5f7ff61g36",
  "/67ffff67ff2fffffff6fff3feffff7fffff5ffffdg17/7g18/5ffff55g16/dg11/cdg16/4fffffeg12/7b",
  "g11/9bfffff3g10/bbfffffffff9fffffddffffddffffff1fffbbbffffbg11/7ffffff1fffffbffff7ffff",
  "fbfffffd9g14/dfcg11/bfffbg17/bfffffdffffffffdg16/9dffdffdffffedffffcdg10/8fff9fffffff1",
  "g11/9bffff5fffffffff3g37/dbg10/dg11/3fffff5bff3fffffffdffffffbffffafff0fffff5fabffff87",
  "ffffffff3fffffffddffdfffffffdfff4fcffffff7g10/bfffffdbffdfe5fffff1ffffd1ff0feg11/ddfff"]

/-- Packed bitset 36 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask36 : Nat := sunMask% [
  "g31/bfffbg55/bfffffffffbg149/7g17/7fefffefffffffefffcfffff4g17/dg13/eg11/efffffefff6g1",
  "51/6g65/6g29/eg10/7g22/7g17/d7ffffe7g29/dg22/eg18/7g17/7g60/7fffff7fffff7g11/7g11/6fff",
  "ffffff7g23/eg17/7g37/efffffffffef7fffffefffefefffffffffdfffff5fffffff7fffffffff7g17/dg",
  "37/7g23/7fff7g31/3g65/7g11/7g21/ddg12/eg16/dg10/cg53/dfffffffefffcg126/7fffffdg29/dg11",
  "/5g72/6fff6fffff5fffffff3fffffbfff3g61/ag11/7fff3f3fff3g367/7fffffffffdg17/7g23/7g55/7",
  "fff7fffffff7g17/7g64/7ffffff7g28/76fff6g13/effff7g66/6fffff6fff6feg11/eg365/affff7g17/",
  "7ffffffaffffdg30/bfffffbg11/efffff7g23/eg10/5g12/6g16/dfffffdeffff5fffff7g36/6fffff6g1",
  "1/6fffffeg10/5g22/7g18/5ffff57g16/dg12/dg16/cfffffeg79/bfffffbg11/7g17/7g27/dg13/bfffb",
  "g17/bfffffdg43/eg11/afff9fffffff3g27/bg61/3fffff7fff3g19/afff1fffff5fffffffefffffffff3",
  "g11/dg11/5g19/bg11/eg15/0g18/"]

/-- Packed bitset 37 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask37 : Nat := sunMask% [
  "g31/bfffbg19/dg10/dg24/bfffffdfffbfffffffdfffffdg153/7fefffefffffffcfffcfffff4g17/dg13",
  "/eg11/eg11/dfffdg139/efffff6g11/eg53/6g47/eg33/dfffffefeg28/dg22/eg97/7fffff7fffff7g11",
  "/7g11/6g33/eg17/7feg35/eg11/7g161/3g65/7g11/7g17/dfffdg13/cg16/7ffffffdfffcfdg51/dffff",
  "fffefffcg247/efffeg13/3fffffbfff3g61/ag11/7fff3f3fff3g367/7g11/dg15/7g13/dfffffdfff7fd",
  "g41/dg11/5fff7fffffff7g89/7g29/eg10/befffffeffff7g66/6fffff6fff6feg11/eg365/ag11/cg17/",
  "affffbg18/eg11/bfffffbg11/efffff7g23/eg17/efffffeg16/bfffff9efffa5ffff6bg36/6fffff6fff",
  "afffffff7fffbfeg33/7g18/5ffff57g16/dg12/dg16/4fffffeg25/9g28/dfffffddfffffdg10/bbfffff",
  "bg11/7g17/7g29/cg11/bfffbg17/bfffffdg43/eg11/afffbg19/dfffff5g71/7fffff7fff7g23/0fffff",
  "ffafffffafffffffff3g23/5g19/bg27/0g18/"]

/-- Packed bitset 38 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask38 : Nat := sunMask% [
  "g13/bbg40/dg17/bg17/bfffffdbffbfffffffdfffffdg149/7fffffefffef7fffffcfffcfffffcfdg29/6",
  "fffff7fffffeg11/dfffdg139/efffff6g18/7g46/6ffffff7g40/eg41/eg23/eg125/7fffff7fffff7g11",
  "/7g11/6g33/eg19/eg47/7g161/33g10/77ffffeg24/bg10/bbg10/7fffffebffff7g21/dg13/eg27/cg53",
  "/dg11/dg146/bfffff3g23/7g70/efffeg13/3fffffbbg14/bg49/abg388/7g11/dfffffdbfffff3g16/dg",
  "11/dg24/bg11/bffffdbg35/bfffffbg59/bfffff7fffff3g28/6g11/eg65/eg11/6fffff6fffeg511/eff",
  "fff6g30/7g40/67ffff67g10/7g63/dg47/cfffffeg13/bg11/dbfffff3g34/dg11/bbffffbg11/7ffffff",
  "1fffffbffff7fffffbfffffdg17/cg11/bg27/dg25/bg12/dffffeg11/bfffbg19/dg54/bg22/7ffffffbg",
  "10/dg15/cfffffffefffff97g28/dfffdg19/bfffffdbfffffdfffff1fffff5ff8feg11/dffff"]

/-- Packed bitset 39 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask39 : Nat := sunMask% [
  "g31/bfffbfdg35/bg17/bfffffdg11/dfffffdg135/5g13/7fffffefffef5fffffcfffcfffff4g31/6ffff",
  "f7fffffeg11/dfffdg145/6g59/efffff6g81/dg31/eg17/efffffeg101/7fffff7g17/7g11/6g33/eg17/",
  "7g47/ef6fffff7fff7g151/3g11/7fffffeg35/bg11/7fffffefffff7g17/bfffdg13/afffffbg21/cg43/",
  "bfffffffffdg11/dg247/cfffefffff5fffffff1fffffbg53/cg11/ag153/dg41/cg23/eg169/5ffffffff",
  "fdfffffffdg23/dfffffdfff7g43/dg23/7g17/3g101/6g77/eg11/6fffff6fff6g29/dfffffffdg11/bff",
  "fbfdfff9fffffffdg57/bfffffffdg245/ag29/afffffdg29/bfffffbfffffefffffeg53/6g71/6fffff6g",
  "11/7g21/dg41/5g47/4fffffeg13/bg65/bfffffbg11/7g17/7fffffbfffffdg15/dg41/dg25/bg17/cg11",
  "/9fff9g85/dg11/3fffff7fff3fffffffdg11/afff4fffff5fffffffdg17/dfffdfffffffdfff4g19/bfff",
  "ffdfffffeg15/0feg11/dffff"]

/-- Packed bitset 40 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask40 : Nat := sunMask% [
  "f1ff51fffffdfffffff5fff7fffffff9ffdbf1fff9g11/7ffffd3ffff7ffffffffbfffbg13/3fffffdff5f",
  "fffffff1ffdff5ff5fe8ffe8effffdeffffff9fffbfffffff8ffdfe8ffccg16/dag10/eefaffeaffffffee",
  "ffdff9ffdffcffd8fcffeafffffffdffdff4ff64fffffdffffeffdfff7f7fff7fcfffef5ff7ffcffecffff",
  "f4fffff7g13/efffefffffff6ff6ff5fffffeff7ff4fff6g10/eg12/effffcg18/afffffcffffeafffffef",
  "fffeeg16/cg24/8ffffefffffd8g12/efffffefffff76g16/e7ffeg13/7g11/eg17/e6ffeg13/76ffeffff",
  "ffff6ffefffffff6fffdfefffff66fff373fff3ffffffe2ff4debfffd7fffff6fffe3g16/ebffffffefffc",
  "ffffffdf6ff7f66ffe3f2ff53f7ff4f66ff726g17/77fffbfefffag24/7fff6feffffffeffeeffffff77ff",
  "7ff6ff6affff7f6ffffef6ff7fffffffe6ff566ffffeffffff7ffff6fffffffefffe6eff5effffff6ffff6",
  "7fffd66fff7g11/dfffffffe6ff5ffefffffeffde76fffff6ff56f6ff5ff9ff5dfffffdffffdff1fff7fff",
  "ff7fbfffff9ff7dfbffddg11/7ffff7ffbg17/7fffff9fffdfdfffdfffffff5ffd5f5ffffffffeg11/eff7",
  "fffff3g11/3ff7ffbg26/efffffeg14/3ff6ffffffff7g11/7ff6f71ff556fffffefffeff0fff6g12/79ff",
  "ffe8ffdcffffff7ffff7efffffebffefffffeeg13/0fffcfffff4edffeff0ff54g126/7bfffb7g11/79fff",
  "77bg11/9fffbffffff7dfff7fffffb7ffffffbfffffbfffbg19/dffff7dfff7fdfff7fdffff64ffc67fffd",
  "cefffff71fff37bfff3g24/efffe67g23/66ffcfffffcag13/1ffd3g126/e0fff2effffdefffcfecfff2fb",
  "fffff9ffdfe0ff48f8ffc8fffff5efffcfffff7febfffefbffcaffffffe6ff6ff0ff48f5ff51ffff77ffff",
  "f2f4ff7g122/1fffffffffdfffffff9fffff3fffff9fffff3g11/dg41/3fffff5g11/1fffdffffff77fffb",
  "effffeefffef63fff2fffffffdffdffffffff9ffeeg10/eb7fffffeffffefffffaffffff6fff5ff1fffbff",
  "ffff75ffffffff72fdffff66fff66ffffeefffff66fffe7fffffffffdf66ff4fefffceffffff6fffdf6fff",
  "6g26/6ff4ef6fffe66ff67ffff76f6ffefecffefffffdcefffcfecfffefffffff9fffaf9ffc8efffeaedff",
  "ffefffeefffffffbg20/effffffffefffcfffffbf8ffd9fcffdg241/62ffff7fffffefffff6fffff7fffff",
  "f8ffffe8ffdfffffffedffffefffdf6fff7feffffffaffdfffffffeeffdff6ff7g11/7fffff5ff4ff5f74f",
  "f4f7fffffffffef74g17/cffcffcffef7dffff7fffcg14/eg11/effcff6ff4ff4ff7f7ffffff4ff5ff6ff6",
  "f6bff6b6fffdcefffff7ffff3fffff3ffffffebfffaf9fff8ffffff6fffcaffff7feffffffbfffaffffffe",
  "fffcffffff9ffffda6ffff2fbff7fffff5ff2ffffffffdfffffcff2fffff3fffffafffff6ffeffeffcffdg",
  "14/effbfffffaffeffffffff6ffcfffffeffffffff4ffefffffdff4ffcg11/dfffffdff8g11/dffffffffd",
  "g17/effffffffbffefffffeffffffffefffffcfffffcg11/8ffdfffffff71ffdbg12/7ffff77ffff7fffff",
  "f7fff5bg11/77ffffb7ffffffbg17/7ff5ff1fffbf7ff73ffff77fdffdffdffdff0fff0fffffdfffffff4f",
  "ff6f7fff3fffffaf4fffcfffffffdfff4fffff2g13/afffafffffff7fffffffff9f4fff0f4fffffffffcf4",
  "ffff"]

/-- Packed bitset 41 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask41 : Nat := sunMask% [
  "f7ff77g17/7fffffffbfffbf3fff9g67/bffdff7ff5g122/6fff5g10/effffffff7g11/7fffffeffedffff",
  "f5g34/7g11/7ff6fff7g10/eg140/eg86/effffffff6ffefffffff7fffdfeffffffefff373fff3fffffff3",
  "ff4dfbfffd7fffffeg33/dg11/7ff6ffeff2ff53f7ffff66ff7f7g17/77fffbg34/7fefffffffffeffffff",
  "f7fff7g11/7g11/7fffffffe6ff777g16/7g16/7fffffff6ffff7g10/7g23/dffeffffffffdff7fffffeff",
  "dff6ff5ffbfffdfffffdffffdffbfff7fffff7fbfffffbff7fffffddg16/7g36/dfffffff7ffd5f7g20/ef",
  "fffffff3g11/3g32/efffffeg17/effffffff7g11/7ff6ff3fffdg10/effag23/affdg44/efffffffffdff",
  "ffeff2ff5dg126/7bg17/bffff7bg11/bfffbg11/7g19/bg33/7g12/eg10/deg10/bfffffbg64/eg14/bff",
  "fbg126/e6g10/efffeffeg11/bfffff7ffeffaffebffffffeg12/bfffffbffeg11/7ffeffefffff7bg13/6",
  "ff7g122/7fffffffffdg13/7g11/7g71/7g11/7g10/efffeg17/dg31/eg17/7fff5g14/7ffffffff77ffff",
  "ff66fff77fffffeg11/7fffffffffdff7ff4fefffcg17/6g41/67ffff77feffefeeffffffffdfefffcffeg",
  "11/bfffffbffcfeg11/eg54/bffdg247/eaffff7fffffeg11/7ffffffbfffffbffdfffffffefffffefffff",
  "ffff7feffffffaffdffffffffeffdffeg14/7fffff5ff7ff5g41/dffeffeg38/effdfffffcg14/effdffef",
  "fefffff7f7fffddeg10/3fffff3g11/bfffff9ffffffefffffffff7g42/3ffff7fffff5ff6g14/cffaffff",
  "f3fffffbfffff7ffefffffdg20/bfffffeffeffffffff6ffdfffffeffffffffeffefffffdff6ffeg11/dff",
  "ffffffag47/bffeg14/eg23/affdfffffff77g38/7g26/bg17/7ff5g11/7bg16/dff2fffffffffdfffffff",
  "efffff7fff3fffffff7fffdg11/5g19/ag27/9g13/6ffff"]

/-- Packed bitset 42 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask42 : Nat := sunMask% [
  "fffff3g25/bfffbf7g53/3g17/3g131/7fff5g19/7fff7fefffff7fffffefffcfffff4g19/eg11/6fffff7",
  "fffffefffff6fff6g151/eg65/6g29/eg10/7fffffeg10/7fffff7g17/d7fffff6g42/efffffeg16/eefff",
  "f7g17/77fffbg36/eg18/7fffff7g15/ef7g11/6g33/eg17/7g37/efffffffffef7fffffefffefefffffbf",
  "ffdfffffdg17/7fbg15/dg19/bg41/7fff7g31/3g11/7g53/7g11/7g17/bfffd7fffffeffffffafffeg12/",
  "7g10/cffffff7g36/afffffffffdfffffffefffcg126/7bfffbg17/77bg22/7ffff7g13/bfffffbg39/7ff",
  "fffff6fff6fffffdfffffffbfff3fffff3g79/3fff3g126/effffbffffffeg34/affffffeg11/effffeg16",
  "9/7fffffffffdg97/7g11/7g10/eg71/7ffffff7g28/66fff6ffffffeffffffefffe7g22/eg43/6fffff6f",
  "ffef6fff7fffff6feffffeeg17/eg11/bg16/efffffeg12/bg41/efffffeg244/eaffff7fffffeg11/7fff",
  "fffag16/efffffeg11/effffffag11/efffff6g34/7g12/eg28/7fffff7g18/eg17/6fffff6g11/6fffffe",
  "g10/7g16/7fffff7g17/cffffff6g11/eg34/efffff6g31/bfffffbfffffbfffff7g29/bfffffbg11/7g17",
  "/7g101/eg11/eg11/ag11/3g89/3fffffffffbg19/2fff1fffffdfffffffefffff7fff3g11/dg11/4g19/a",
  "g11/7g11/7fff8g18/"]

/-- Packed bitset 43 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask43 : Nat := sunMask% [
  "fbg17/dg11/bfffbfdg35/bg17/bfffffdg11/dfffffdg125/7fff7fffffdg13/7fffffcg11/cfffdfffff",
  "5g31/6fffff7fffffefffff6fff7g151/6g65/6g40/7fffffeg34/d7fffffeg29/eg10/dfefffffeg17/ef",
  "fff7g17/7ffffffefffbg30/eg17/77fffff7fffbg13/7g11/6g51/7g49/6fffff7fff7fefffff9fffdfff",
  "ffdfffffff5g11/bfffffdfffdfffffdg19/bg17/7fffffbfffdg13/5fff5fdg29/3g11/7g53/7g11/7g17",
  "/9fffdffffffeffffff8g17/dfffffdfffdg18/ebg23/bfffffffffdg11/dg126/7fffff7g17/7g23/7g71",
  "/74fff77ffffdeffffff1fffffbg28/eg29/6g10/bg156/eg34/dfffffdeg11/eg174/5fffffffffdfffff",
  "ffdg11/dg17/dg47/dg11/7g22/effffff3g46/eg17/6ffffff3g11/7g16/76fff7ffffffeffffff7ffff7",
  "g66/6fffff6fffff7fff7fffffffeg15/dfffffffdg11/9fffbfdfff9fffffffdg17/bg39/bfffffffdg24",
  "5/2ffff7g17/7ffffff8fffffdg10/edffffeg11/effffffbg11/efffff6g34/7g12/6g34/7g36/6fffff6",
  "g11/7g10/7fffff7ffffdg42/eg29/eg22/7g13/bg17/3g11/bg35/bfffffbg11/7g29/dg35/dg53/eg11/",
  "cg11/9g11/1g89/3fffbf7fff3fffffffdg11/0fff5fffffdfffffff4fffff7g11/5fffdfffffffdfff5g1",
  "9/bg11/7g15/1feg11/cffff"]

/-- Packed bitset 44 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask44 : Nat := sunMask% [
  "f3g17/5g11/9fffff1g35/bg17/3fffffdg17/5fffffbg10/effffff9g11/8fffff9g35/eg17/bfffffcff",
  "fffeg17/7g23/7fffffcfffffdfffffcg29/eg11/6fffff7fffffefffff6g148/efffff76g46/eg18/eg16",
  "/7g12/7g10/7fffffefffff66g17/7g10/7fffffeg47/eeg11/7ffff66ffff7g24/eg28/7fffffeffffffe",
  "g10/77g16/7g17/e6ffff7g41/6g36/6fffffeg10/77g11/6fffff9g17/dg11/bfffff9g53/bg23/5g29/3",
  "g11/3g53/7g11/7g11/7fffff9g17/8g17/bfffffcg23/bg23/ag148/7bg16/79fffffbg11/9g11/dg10/7",
  "ffffffbfffffbg23/dffff7g12/dffffedg10/effffff9g34/eg185/e1g10/efffffedg11/9fffff7fffff",
  "dg10/eg12/bfffffbg17/3g23/5g125/1g17/9fffff3fffff9g17/dg47/dg34/efffff63g11/dg28/7g23/",
  "7g17/77g11/dffff66ffff7fffffefffff66ffff7g35/6g30/6fffff6ffff67g11/6ffffeg11/efffffecg",
  "11/9fffff9ffffeg11/eg12/bg29/eg17/cg244/62ffff7g11/efffff7ffffff8fffff9g10/edffffeffff",
  "f6fffffeffffffag11/efffff6g23/5fffffeg17/eg23/eg41/efffffefffffeg22/6bffff7g11/7g18/bg",
  "16/eg18/bg28/eg18/2g17/2g11/ag11/efffffdg17/bfffffag11/6g17/eg11/4g23/8g11/dg53/efffff",
  "efffffcg22/71g22/7g35/7g30/3g29/0g17/4fffff7g11/5g11/dg23/ag11/7g17/6g11/4ffff"]

/-- Packed bitset 45 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask45 : Nat := sunMask% [
  "caeffcd9f9f9ffafffa888ffb999ff889afaf9d9f9ffffff99bdfd98f8f88a88f8eeeffeb898ff88f9ff9b",
  "dbfff888f8888afaaefafabd9bf9fc8af8b9dffd79f3f13f39ff3115ff7f55ff3131f3f1f1f5ffdffd3931",
  "f7ffffff3311f1bbbfffbb9bf9311fffb353fff111f131f3f137f3f3b19bf1f557f544fff45ff5f56ffeff",
  "5ff5ff55fdff44f4f6fff5f5ecfffc5ff5f544fff546f4f477fff7c6f4f4c4f4ffc6fffff5f5f544f6ffff",
  "ffffd5fff5f4f6f4f86ff4fdf1f1ff2ffff900fff911fff814fff951f1ffcffef931f5f8f0f0fa0ff0ff7f",
  "f7fa0ff0fa22fffb51fff911fff806f0fef2f2fd57f5fcfff4666fff73fbff2f6eff726aff337bff237aff",
  "f37bffffffff3b7bff22faffa26aff6a6fff226aff226affa2fafff26bff62efff26faff3f7fffff7bff66",
  "6ffffffdff4f6cff4646ffffffff4754fff755ffeecfff5f75ffc6f4ffffffff666ffff644ff4644ff6f66",
  "fff644ff5646ffeefeffd757fff746ff044ff455f1ff0ff8ffffffff1d1fff1410f2ffffffeccffc5d75ff",
  "04f0f00604f22e3ff60c10f00440ff0641fff404f00f2ff42ff2fa3733f3f402f0824fff53fff11f2bffff",
  "ffff5755ff0211f2f351f1ffffff1b3ff502fff08a89f8ffffff0205f1ffffff0241ffff11f00243f026f3",
  "f21313f1f203f0f97ffdf9f1f1ff7ffff5f5fff111fff33ff7f151f9ffdffdfffffff5f1f5f337fbf33ff7",
  "f193f1f111fff351fff111f1f113f1fffffff113f1f1f3f1faeffef3f7f7ff2efff226fff337fff2f6f6f3",
  "77f7feeffffbbg10/aaefef32ff6f626f6f226fff26ffff726f6f2f6fef6f6f6fffffff22ff6d9fffdd9f9",
  "fd8fa8ffa8f8ff99b9ffccfcfef9f9ffeceffc99b9fd9ff8fcaaaafcaaaffe88a8fcb8a8ffaaebfff8f8fc",
  "8cfbfdaefaffdffffdffffff40fff451f5f1fff8ff0000ff99ffff0011f3ff59f3fccffc9bf9fd42fff0ff",
  "ffff333ff74444f4f000fff240ffffffff446ff42ff2f31113f1f027f8524ff451f1f11fa8ff1002ff1111",
  "ff1010f6f151f1fcdffc193fff90f0f81a10f0feafff1004ff7f45ffbae8fff888f81002f476f6f6b113f7",
  "f802f0404ff655f5f50f28ff1111fff111ff0010f2f351f1efcffc3939f5cff4f63311f1ffffff0400f064",
  "64ff02c0fffa32f2g19/803f088cffc51f9f18f29ff2223ffffffff8011f2ffffffedcffcff33f780f9f01",
  "f01f0ffffff0001f088c9fffa41ffffffff5113f526f3f23313f1ff0ff089cffdd9fff98fefff8dcffffff",
  "fff99dffff9dff9edcffc99fffd8ffff98fdff8abeffe89cff889cfffebeffffbeffbffffffeffffebbfff",
  "ff9cff8444fff51f1ff4f6cff0000fff555ff1010g15/931ff00f0ff4200ff622fff0000ff1422ff0a40ff",
  "f800ff888affffffff311ffff222fff04ff45ff5f10f68ff8888ff1119ff8998faffffffeccffe19f1f700",
  "f0f04645f422fff6ffffff0000ff0a50fff000f24002ff26f2fffffffff446f40f4ffc7bfff30f28ff4dc4",
  "ff191fff4d5ff6ffffffffcffc59b3f5f9f0f12b00f1abaffe0d08ff89f0ff0b4fffff00ff8f0ff82ff3f2",
  "1913fff903f0024ff773f1ff8fe8ff0240ff1351ff1371f7g18/13fff70a40fe226ff64244f60240ff0f4f",
  "fff244f60642f637f3f71353f7f24fff0f4ff471fff10f28ff0001ff11ffff1111f3f1fff1efcffc3935f7",
  "22f2f62610f0733ff72222fa0400ff0f40fff11ff14446f426f2f2333ff3f002f8abeffeddf9ff8facff99",
  "99ffffffff8c98fafffffffeeffe99b9fd88f8f88e88f8eaaffec888fc8888ff8ac8fffcccff888af8eefa",
  "fa999ff9f88ag122/115fff73f3ffff39ff1315ff5755ff1111fff95fffffffff1931ff9bf9ff1f35ff33f",
  "fff1119ff1191ff9bd9fff511ff19f3fffff7ff5f57fff557ff004fff51f1ff0f28ff000fff1f11ff00f0f",
  "ff153ffefffff1935ff0ff0ff02f0ffffffff0400ff0f00ff0240fff000ff0002fffffffff113ffffffff0",
  "44ff551f5f91f68ff025fff1171fffffffff353f1ffffff1f75f500fff8f355f1ffffff0040f00040ff024",
  "2ffffffff0043f02ff2f21353f1f04ff0f06ff4f5f1f1ff2afff00g10/232f3ff51f1fccfffffb9fdf2fff",
  "6f300f0f22ff6f001f0f733fff250fff200f0f006f0f6f2faf113f1f002f0aaeffed9f9f9cffcff8899fff",
  "fffffc9d8fefbfbfbedcffd99b9fd88f9f88a9af8aaeffe9999f9bbbbffbaeafff888fc888af8befaff99f",
  "bf9fffffff15ffff3f1f9ffb9g10/11fff931f7fb7ff3fddffdfd75f5f1f9f1f311f5f73ffff333f3f111f",
  "ffffffff111f1f33ff3f7fbf3f113f1fb33fb00fff451f3f11ffbff64ffff11f3ff44f7f6f5f7f5ecfffc1",
  "9f3f500f3f002f3f022fff620f3f011f3ff02f3fff9f3f10ff7f0f6f3f31ff3f1f4f7f4"]

/-- Packed bitset 46 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask46 : Nat := sunMask% [
  "88cffcd9f9f9ffafff8888ff9999ff8898faf9d9f9ffffff99b9fd88f8f88a88f8eeeffe8888ff88f8ff9b",
  "d9fff888f8888af8aefafa999bf9f88af8b9dffd71f1f13f39ff3111ff7f55ff3111f3f1f1f1ffdffd3931",
  "f5ffffff3311f1bbbfffb999f9311fff3351fff111f131f3f137f3f33113f1f557f544fff45ff5f56ffeff",
  "5ff5ff55f5ff44f4f6fff5f5ecfffc5ff5f544fff546f4f477fff744f4f444f4ff46fffff5f5f544f6ffff",
  "ffff55f7f5f4f6f4f84ff4f9f1f1ff2ffff800fff911fff810fff951f1ffcffcf931f5f8f0f0fa0ff0ff7f",
  "f7f80ff0fa22fffb51fff911fff802f0fef2f2fd57f5fcfff4666fff73fbff2f6aff226aff337bff227aff",
  "f37bffffffff3b7bff22faff226aff226fff226aff226aff22fafff26aff226fff26faff3f7bffff7bff66",
  "6fffdffdff4f6cff4644ffffffff4654fff755ffeecfff5f75ff46f4ffffffff666ffff644ff4644ff6f66",
  "fff644ff4646ffeefeff5757fff646ff044ff455f1ff0ff8ffffffff151fff0410f2ffffffeccffc5d75ff",
  "04f0f00600f0262ff60400f00400ff0640fff400f00f0ff02ff2f23733f3f402f0024fff53fff10f29ffff",
  "ffff5755ff0211f2f351f1ffffff1b3ff502fff08a89f8ffffff0201f1ffffff0241ffff01f00203f026f3",
  "f21313f1f203f0f15ff5f1f1f1ff3ffff5f5fff111fff33ff3f151f1ffdffdfffffff1f1f1f333f3f33ff7",
  "f111f1f111fff351fff111f1f113f1fffffff113f1f1f3f1faeffef3f7f7ff2efff226fff337fff2f6f6f3",
  "77f7feeffffbbg10/aaefef22ff6f226f6f226fff26ffff226f6f2f6f6f6f6f6fffffff22ff699fffdd9f9",
  "fd8fa8ff88f8ff99b9ffccfcfef9f9ffeceffc99b9fd8ff8fc8aa8fcaaaffe88a8fc88a8ffaaeafff8f8fc",
  "88fafdaefaffddfffdffffff00fff451f1f1fff8ff0000ff99ffff0010f2ff51f1fccffc99f9fd00fff0ff",
  "ffff333ff74444f4f000fff240ffffffff444ff42ff2f31113f1f002f0104ff451f1f11f28ff1000ff1111",
  "ff1010f2f151f1fccffc193fff10f0f01200f0faafff1000ff5f44ff9ac8fff888f81002f076f6f61113f1",
  "f002f0004ff455f5f50f28ff1111fff111ff0010f2f151f1efcffc1931f54ff4f41311f1ffffff0000f044",
  "44ff0240fff222f2g19/002f088cffc51f1f10f29ff2223ffffffff0011f2ffffffeccffcff33f700f1f00",
  "f01f0ffffff0001f08889fff241ffffffff1113f126f3f21113f1ff0ff089cffcd9fff98fefff89cffffff",
  "fff99dffff9dff9edcffc99fffd8ffff98bcff8abeffe89cff889cfffabeffffbeffbffffffeffffebbfff",
  "bf9cff8444fff51f1ff4f6cff0000fff555ff0010g15/931ff00f0ff0200ff222fff0000ff0000ff0240ff",
  "f000ff888affffffff111ffff222fff04ff45ff1f10f28ff8888ff1111ff8898faffffffeccffc19f1f500",
  "f0f04644f422fff6ffffff0000ff0240fff000f00002ff26f2fffffffff446f4094ff47bfff30f28ff4d44",
  "ff191fff4d5ff6ffffffedcffc1931f5f9f0f10b00f1abaffe0900ff09f0ff0b4fffff00ff0f0ff02ff2f2",
  "1913fff902f0024ff653f1f78fe8ff0240ff1351ff1351f7g18/13fff70240f6226ff60240f60240ff0f4f",
  "fff240f60242f637f3f71353f7f24fff0f4ff451fff10f28ff0000ff11ffff1111f3f1fff1efcffc1931f5",
  "22f2f20200f0333ff72222f20000ff0f40fff11ff14446f426f2f2333ff3f002f0aaeffed9f9ff8fa8ff99",
  "99ffffffff8898fafffffffeeffe99b9fd88f8f88a88f8aaaffe8888f88888ff8ac8fffcccff888af8aefa",
  "fa999bf9f88ag122/115fff73f3ffff39ff1111ff5555ff1111fff15fffffffff1931ff99f9ff1f11ff333",
  "fff1111ff1111ff9bd9fff111ff11f3fffff7ff5f57fff557ff004fff51f1ff0f28ff000fff1f11ff00f0f",
  "ff151ffefffff1931ff0ff0ff02f0ffffffff0000ff0f00ff0240fff000ff0002fffffffff113ffffffff0",
  "04ff451f1f10f68ff004fff1151fffffffff151f1ffffff1f71f500fff0f351f1ffffff0040f00040ff024",
  "0ffffffff0042f02ff2f21153f1f04ff0f04ff4f1f1f1ff28fff00g10/232f2ff51f1fccfffffb9fdf2fff",
  "2f200f0f22ff6f000f0f333fff240fff000f0f002f0f6f2f2f113f1f002f0aaeffed9f9f9cfecff8888fff",
  "fffff8898fafbfbfbeccffc99b9fd88f8f88a88f8aaaffe9999f9bbbbffaaeafff888f8888af8aefaff99f",
  "bf9fffffff15ffff1f1f1ffb9g10/11fff111f3f37ff3fddffdfd75f5f1f1f1f311f1f33ffff333f3f111f",
  "ffffffff111f1f33ff3f7f3f3f113f1f333f300fff451f3f10ffbff44ffff11f3ff44f7f6f5f7f5ecfffc1",
  "9f3f500f3f002f3f022fff600f3f011f3ff02f3fff1f3f10ff3f0f6f3f31ff3f1f4f7f4"]

/-- Packed bitset 47 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask47 : Nat := sunMask% [
  "faeg11/bffff88afffffffff89ffff9dbg17/effffcbffffeffffafafff8fbfffffffffbfafffcg17/ddff",
  "ff9dfff7fffff7fbfff7117ffffffff7133fff1fbg10/77g10/5bfffffffffbfbfffffffff357fff31bfff",
  "9fbff77fbfffffffff557fffefffffff7g11/7fffdfffffcfefffffffffcfffffff7g21/ef6fffffffffeg",
  "11/cf6g17/7fff8effffffbffffbffff9bafffdbbfff9befffdffffffeffffdfffffffeffffeg10/afffff",
  "aabfffffffffbbffff9bffffeg16/ef6fffffffff6f7fff766affffffff677afff77g15/6ffeffef6bff6f",
  "6ffff6fafff66affe6fffff77bfff7ffff76fag11/bg14/6fffff664eg15/75fffeedfff7fffffeff6g21/",
  "6feff6f7ffffffefff656ffeefefffffffff777ff66cfff7fffff6ffbffffffff7dbfff74b2ffffffffecc",
  "g15/6fc7ffeffffffef2fff4caff66c7fff6feffffbfff7ff3g10/d7ffe6ffff7fffff7g17/7ef7g14/7g1",
  "1/eg12/6f7ffffffffe6f7g14/76f7g23/3ffff7g11/57ffff3fffff5g23/77ffff7g11/1bfffff7ffff1g",
  "24/3fffbeffffff7ffffbffff226fff337fffafefff37ffffeeg17/efffff2ffffff7fffffffff26ffff7f",
  "efffafffff6f6fffffffff77ffff9g12/bffff8g11/cfffff9fffffcg23/bg11/8bg10/afffffcg142/734",
  "fff7ff3ff7fbfff704ffff113ff7012fff9fbfffdffff7d7ffffffeff7ff3ffffaffff2feffff4fffffeef",
  "ffa8afff012ff76f6fffffffffd53g122/e8cfff7fffffef3bff6263g20/edcfffffffffefffff7f67g15/",
  "8cbg16/53ff66f3g14/e9efffffffffefffffeddg10/9dfffffffffedfffffdffffefffffffdfffebeffff",
  "bfffffbefffebeffffbg23/ddg124/06fff7ff7ff6fffffe8aaff713bffe9g16/7df7ff7fffffefeg16/02",
  "aff7bf7ffff2ffff03g17/77ffefcfff7fffff6f3bff6dd6fff91fff7d5g11/cfff7ffffffffeff6f53g11",
  "/afffdfeff6f4fffff5bffff9fff7ff3fffffffffd5fffe2fffffff7ffefffffe2f2fff3f7fff3f3g26/ef",
  "f3ffebfffff6f6fff2faffeffffff2fefff6f2fff7f3fffffffff7ffff6fffff7fffffefffff64g10/71fb",
  "fff1ffffefffff7fffff6ffeff7ffbff7bfffff2fafffffafffffefffffffff6feff77fbfffffffff5fbg2",
  "42/737fff7ff3ffff3bff73f7ff7f57fff913fff95g10/dg10/7f77ff7bfffff3fbfff19bffffdffff73g1",
  "2/7g14/667fff7fffff6f7fff666fff7f73ff66f2fffffbffeg11/6ff6ff6ffbfffffffff6f7ffff6eff66",
  "e6fff67ffff672g20/6c4fff7ff7ff7f7fffeedffff977fffffffffbfbffffffff7f7fffefffffffd7ffff",
  "fffffbffffff4effeag11/8dfff6ffag10/5ffff26g11/bffff00g10/23fffff5ffffecg17/4ffffb2ffff",
  "2ffffff3ffff2fffff20fffff9ffffeg11/55fffefeg15/e8dbffffffffefdaffffffffefeffffdffffeff",
  "fffefdfffffeffffbfbfffbfbffffeefffecefff8dffffefag15/1fffffffbfffffbg17/bfffbg11/df7g1",
  "1/7g15/1fbfffffffff3fffff3fffff7g13/7fff4fffffff3fffffbfff4fffff7f3fff6f7fff5fffffcfff",
  "ffdfffffff7fffffffffbfffff2f3fffffbfff2f7g11/7fff6f3fffffffff5f7ff"]

/-- Packed bitset 48 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask48 : Nat := sunMask% [
  "fag17/cg11/8fffff9g35/ag17/bfffffcg17/dfffff9ffff7g12/dg11/9fffff1g47/7fffff3fffffdg17",
  "/7g35/cg11/cg29/eg11/eg11/eg23/bg17/9g11/9fffffdg35/ag23/dg34/efffff76g46/6ffffff6g10/",
  "eeg11/7fffff6g28/efffff66g17/7g10/7fffffeg29/eg17/eeg11/7ffff66ffff7fffffeg18/eg28/7ff",
  "fffeffffffeg10/77g34/e6ffff7g41/7g24/eg10/eg18/7g155/efffff3fffffbfffff3fffffeg41/6fff",
  "ff7fffffefffff6g11/7fffff9g17/8g17/9fffffcg23/bg23/bg148/7bffff7g11/78fffffbfffffeffff",
  "f9g11/dg10/7g12/ag23/cg17/dg125/9ffff7g11/7bg40/7g59/e9g16/edg11/9g11/dfffffdffffeg12/",
  "bfffffbg10/effffffbg23/dg125/1g17/9fffff3fffffdg17/dg47/5g22/eg11/efffff6dg11/dg28/7g2",
  "3/7g30/dfffff7g17/7fffff7g65/7fffff7fffff7g16/7g11/efffff64g11/9fffff1ffffefffff7fffff",
  "6fffff7fffff7bfffffag23/6fffff7g11/5g244/73ffff7g11/7fffff7ffffff9fffff9g11/dg10/7g12/",
  "3g17/7g28/66ffff7fffffefffff66g22/eg11/6g18/6g10/6efffff6fffff6g22/6cffff7g30/bg16/eg1",
  "8/bg10/eeg16/eg18/2g17/0g11/ag11/eg23/bfffff2g11/6g17/eg11/5g22/e8g22/eg11/eg42/cg23/1",
  "g35/bg53/3fffff7fffff7g17/4g17/4fffff7g11/5g11/dg17/bfffff2g11/7g17/6g11/5ffff"]

/-- Packed bitset 49 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask49 : Nat := sunMask% [
  "fbg17/dg11/bfffffddg34/bfffffbg11/bfffffdg17/dg155/eg11/cg41/eg11/eg23/ag12/bffff9bfff",
  "ffbffffbbffffdg11/dg23/bfffffaag16/dbffffeg35/6g48/effff7fffffeeffff6g46/effffff7g17/7",
  "dfffefffff7g30/eg17/edfffeeg22/7fffffeg13/bg33/7fffffeg18/7fffff7ffffffbfff7g18/6g101/",
  "6g150/bffffeeffff3bg10/3fffffeg24/ag16/6effff7fffffefffff6g17/bg12/bffffag17/bg29/bg11",
  "/eg11/bg154/7g19/bg21/7g11/7fffffffbg172/8ffff7fffffefbfffe2eg22/dg16/7g37/dfff6g29/ef",
  "ffffeg23/eg23/eg174/1ffff7g12/9bffffbbffffbg16/7dg30/bg11/bffffdg34/efbfffeg41/7g25/eg",
  "15/7g18/6g10/eg47/eg18/eg11/6fffff6g34/effffff4g11/bfffff1ffffefffff7g11/7fffff7bg29/6",
  "fffff7g11/dg245/bg12/bg16/b9ffff9dg10/dg17/bfffffbg12/dg34/effff7g11/e6eg21/eg30/7g11/",
  "eeffff6fffff6g23/cffff7g41/7g36/eg11/cffff6g18/2g12/bffff0ag10/abg10/eg23/baffff3g11/7",
  "ffffff8g10/eg11/dg23/8g59/bg11/ecffffcdg58/bg41/9g11/3g11/7g17/cg17/dg17/dg11/dg23/bg2",
  "9/eg11/dffff"]

/-- Packed bitset 50 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask50 : Nat := sunMask% [
  "g20/cg10/efffffddg40/cg17/cg173/eg11/cg41/eg11/eg36/bffffdbfffffbg10/dffffffeffffdg29/",
  "eeg58/6g18/7g29/effff7fffff77ffffeffffff7ffff7g34/efffff77g22/eedfff7g30/effffff7g10/e",
  "fffffeg18/efff7fffffeg13/bg17/eg15/6fffffeg18/7fffff7g29/7g71/7g29/6g155/eaffff73ffffe",
  "fffff7fffffeeg23/2g16/66ffff7fffffefffff6g11/7g18/bffffeg59/eg166/7g11/7fdfffff5g21/7f",
  "7fffffffff7g180/dcg11/bffff66g23/cg34/ccg41/eg15/eddg21/edfffffdg16/efeg11/eg34/dg125/",
  "57fff7fffffeffffffdbfffff3fffeg29/eg18/73g11/bffff5g24/efffffffffeg13/3g17/efff7g11/6g",
  "25/6fffff7g28/7g10/eg47/efffffeffffff7fffff6g11/6fffff6g17/7g10/7fffffefffff75g17/5fff",
  "fefffff7g11/7fffff7g30/6fffff7g11/5g245/7g16/77g17/dg11/dg10/7fffff7ffffff7fffff7g41/7",
  "7fff7g11/666fffff7g15/eg30/7ffffff6ffff6effff67ffff6g28/7g12/eg77/effffeg18/7g12/bffff",
  "48g11/bg10/ecg23/2g22/e1g10/eg11/5g23/cg72/dffffcg101/5g11/7g11/7g17/dg29/efffffdfffff",
  "dfffffdg35/eg17/eg11/dffff"]

/-- Packed bitset 51 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask51 : Nat := sunMask% [
  "ffeg16/eeefffffffffc9ffffddg34/efafffdfbg167/7g21/cg11/cfffffff7g21/ef6fffffffffeg13/7",
  "g17/7fffdeffffffbffffbffffdbfffffbbfffdfefffdffffffeg12/eg15/efffffeabg10/bg29/effffff",
  "fffefffff76eeg11/eg23/effffffff6feffff6fafff7fbfffefffffffbfff7fffffffbg26/efffff66feg",
  "20/eedfff7ffffffffeg23/eg11/effffffffeffeg11/7fff7cfff7fffffeffbfffffffffdbffffcb2ffff",
  "ffffeccg15/7fffffeffffffefffff4cafff6f7fffffeg11/bg15/7g71/6f7g11/7g161/7fffffffff6aff",
  "ff7b7fffeg11/eg24/affffff7fffffffff6effffffeg11/eg28/bffffeg11/eg11/eg35/eg161/7ffff7f",
  "f7ffffffff76fffff5d7fffef7fffdg11/dg10/7g12/6feg16/defff7f7fffffefffffffffdf7g124/dfff",
  "7fffffffbfff7g25/dg34/ddg18/7g21/dg16/edg11/ddfffffffffedg24/eg17/eg28/dg125/5fffffff7",
  "fffffffffcbffff5fbg51/4bafffff7ffffbffff7g24/cfff7fffffefbbfffffeffff9fffffdg11/cg12/e",
  "ff7g14/afffffeffffcg58/7f7fffffbg39/7f7fff7fbg17/3fff7fbg20/7fffffefffff75g11/dfbfffdf",
  "fffefffff7ffffffffeff7fffff7ffffffefafffffafffffefffffffff7fffff7fbfffffffff5fbg243/7f",
  "fff7ff3fffffbff77ffff7ffffffdf3fffdg22/7g18/dfbg44/7fffffefffff66efff7ff3fffef2fffffbf",
  "feg14/6g15/7f7ffffeeffffe6g38/7ff7fffffffffeg19/bffffffff7g31/eefffeg16/effag15/7g12/b",
  "ffff4g11/ebg10/ecg23/affff6g18/9g22/5g22/eeg13/eg15/dg25/bg16/defffffffffefag15/5g13/b",
  "g33/df7g27/5fbg21/7g17/5fffffff3fffffffff6fffffffbfffef7fffdfffffcfffffdg23/6f7fffffbf",
  "ff7f7g11/7fff6fbfffffffff7f7ff"]

/-- Packed bitset 52 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask52 : Nat := sunMask% [
  "ffffffddfffdg18/bbfffbfddffdffffffbbfffffffff9bbg11/bfffffbg11/bdffdfdg17/dg135/dg13/7",
  "fffffefffefffffffcfffcfffffdfffffdf7g11/7g11/efffff7fffdf6g11/dfffdfffffffafffffdfffff",
  "faffff9bffffbbffffbbffffdffffffeffffdg23/bfffffeeg22/efffffdfffffdg18/effff6g18/7g11/7",
  "g10/7ffffffeffff7fffff66ffff6ffffff7ffff7g34/eg29/eg36/eg11/efffffeffffeeg21/ef7ffffeg",
  "13/3ffffffffaffffffffeffeg12/e7ffffef7ffefffffff77ffff77ffff7fffbfffffeaffffaf7fffbfff",
  "ffff6fffff7g27/ef7fffdg11/dfffffcg13/7fffdg17/dfffffcf6fffff7fffdg131/ef7ffffffafffffe",
  "ffff33ffffafffef77ffffeeffffbbg10/bffffff2g10/33ffff66ffff7fffefefffef6g17/bfffddbffff",
  "afbffffaffff9bg18/effc9bbffffffffdfbffffbbag10/aeg10/bfffdfffffdag10/dg132/dfffffffbff",
  "fdf9fffff3g11/dfffffdfff9f3fffffffff9fffffffbg41/3g130/8fffefffffdffaffff26g11/9g10/dc",
  "ffcg11/9g19/8cffffecg10/5fffdfffffaf33g14/dffffffafffffcg11/9g11/effffcg12/9fffffaffff",
  "efffff9g163/0fffcdfffffafffffd8affffb3fff8bfffaffffffeceg14/8cfffffabfffefffffff62g11/",
  "affffcg34/afbfffeg25/efffffbfffffffffafffffafag17/7fffff2fffffffffbfffffff3g10/6fffff7",
  "ffffafefffffffff975fff9g29/8fffffaf6ffef7fffff6cg10/64ffef6fffeg25/1fffdefffffd4g10/9b",
  "fffbf5fff9efffffb9fffffffffeb7fffffbfffff7fffbg19/efffcf6fffaf7fffffdg245/bfffffbfffff",
  "fbfffdfffffdfdffffb9ffffddg10/9bfffffffffdfffffbbfffffbfffffbbfffffdg10/dg23/7ffffd7g1",
  "0/e66g21/eg30/7g11/7fffff66ffff6g11/77g10/cfffdddfffdffffffdeg39/cg17/dg19/cfffceffffe",
  "fffffdfffffff1fffef5fffdffaffff50g10/bbffbffffffffcg14/ef3fffffb2ffffbfffbfffffff7ffff",
  "fb0ff8fffff8f7fffafbbffdfdfffffafffff9fffdfffffff8g24/cffffbfffdg23/dfbg11/acffdfcg11/",
  "bg17/3ffffffbg11/dg16/ddg14/bffffffffbg10/19g10/3fffbf7fffbfffffbf9bffbg11/cf9fffdffff",
  "ffedffff9g12/dfffdffffffddfffdfffff8bbffffbbfffffbfff9fdfffffefffffffffdfffff8feg11/df",
  "fff"]

/-- Packed bitset 53 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask53 : Nat := sunMask% [
  "g31/bfffffddg34/bfffffbg11/bfffffdg17/dg149/7fffffeg11/cg41/efffff7fffffeg11/dg149/6g1",
  "8/7g29/eg10/eeffff6ffffff7g106/eg17/efffffeg42/bg58/7fffff7g17/7g11/6g101/6fffff7g144/",
  "ag10/33ffffafffff77ffffeg24/2g10/bbg10/7fffffefffff6g17/bg12/bffffafffffbg41/beg22/bg1",
  "68/bfffff3g23/7g190/8g12/affff37g22/dg53/5g11/3g251/5g17/dbfffff3g16/dg36/bg11/bffffdg",
  "36/bg53/ag17/7fffff2g28/6g77/eg11/6fffff6g41/5g11/bfffff5g11/dg53/7fffff7fffffdg245/bg",
  "12/bg16/b9ffffddg28/bfffffbg12/dg52/6g71/66ffff6g11/7g11/cg17/eg101/bg12/affff52g10/bb",
  "g34/b2ffffbg11/7ffffff0g10/7fffffbfffffdg83/bg11/ecffffcg11/bg24/bg53/bg10/99g10/3g17/",
  "dg29/dg29/dg23/bfffffdfffffeg17/eg11/dffff"]

/-- Packed bitset 54 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask54 : Nat := sunMask% [
  "fffffffdfffdg49/bg11/bfffffbg11/bdffdfdg17/dg149/7fffffefffefffffffcfffcfffffdg31/efff",
  "ff7fffdfeg11/dfffdg145/6g18/7g22/7g23/eg113/eg11/efffffefffffeg23/7g53/7g47/7g11/6ffff",
  "f7g27/eg65/ef6g161/33ffffefffff77ffffeg17/bffffff3g10/bbg10/7fffffefffff6g17/bfffdfbg1",
  "1/efffffbg21/cg13/bg29/bfffdfffffdg11/dg367/cg17/77g11/dg10/dfffdg49/5fffdg23/dg41/cg2",
  "3/eg169/7g18/bfffff3g53/bg11/bg95/bg17/7fffff3g28/6fffff7g63/efffffffeg11/6fffef6fffeg",
  "505/7g11/6g71/67ffff6g11/7g15/dfffffdg89/cfffffefffffdfffffff9fffef7g12/3g46/bbffffbg1",
  "1/7ffffff1ffafffff8fffffbfbfffdfdg11/bg45/dg25/bg15/dfeg29/3g35/dg24/bg10/ddg10/7fffff",
  "ffffbfffffffdg15/cfbfffdfffffffdg29/dfffdfffffffbg11/bfffffdfffffefffffffffdfffff8feg1",
  "1/dffff"]

/-- Packed bitset 55 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask55 : Nat := sunMask% [
  "g37/ddfffffffffbg12/bg11/bfffffbg11/bdffffdg185/cg41/eg11/eg161/6g18/7g22/7ffffffeg16/",
  "eg11/7g101/eg11/efffffefffffeg23/7g18/bg34/7ffffff7g17/7g15/bg18/6fffff7g29/7g65/6g161",
  "/33g10/77fffffefffffbg17/2g10/bbg10/7g11/7g23/bg11/efffffbg18/eg16/bfffffbeg10/aeg10/b",
  "g389/cg17/77g22/dcg34/ccffffecg10/5g263/3g17/bbffffb3fffeg36/bg11/73g11/bg71/efffffbff",
  "fffffffefffffafag17/7fffff2fffffffffbg18/7fffff7g16/975fffdg29/dfffffaf6ffff7fffffedg1",
  "0/65ffff6g29/3g11/5g10/dffffff5g11/dg11/7g11/7g23/efffff7g11/dg365/7ffffd7g11/7g22/eg3",
  "0/7g11/7fffff66ffff6g41/eg77/eg23/5fffff5g12/0g23/cg23/ag23/0g22/dfffffafffffbg83/eeff",
  "ffeg29/3g18/dg16/ddg23/bg10/5dg10/7g35/9g16/bg23/ddg11/bffffbbg17/eg17/eg11/dffff"]

/-- Packed bitset 56 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask56 : Nat := sunMask% [
  "g37/ddg53/dffffdg185/cg41/eg11/eg23/eg12/afffffbfffffbg17/eg34/eeg22/eg30/effff6g18/7g",
  "29/effff7fffff77ffffeffffff7ffff7g34/eg29/eg36/eg11/efffffefffffeg28/eg13/bg17/eg15/ef",
  "ffffef7g17/7g15/bg18/6g71/7g29/6g150/eg10/73g10/77fffffefffffbg17/2g16/76ffff7g11/7g30",
  "/bffffeg24/eg23/eg10/eeg400/cg12/affff66g22/dcg34/ccffffecg10/5g34/bfffffeg11/bg35/ag1",
  "74/7g10/bfffffffbfffff3fffbg48/73g11/bg39/ag31/efffffbfffffffffefffffafag17/7fffff3fff",
  "ffffffbg18/6g10/ag11/b7ffffbg29/efffffaffffff7fffff6g11/6fffff6g34/effffff5g10/bffffff",
  "5ffffeffffffdg23/7g23/efffff7g11/dg365/7g16/e66g21/eg30/7g11/7fffff66ffff6g23/eg17/eg7",
  "7/effffeg18/7g12/affff58g11/bg11/cg23/ag23/0g10/7g11/dg23/cg24/dg46/ecffffcg36/bg11/dg",
  "16/ddg23/bg10/59g10/7g77/dg35/eg17/eg11/dffff"]

/-- Packed bitset 57 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask57 : Nat := sunMask% [
  "g26/dbg35/afafffffefffbg10/dfffffcffag21/bfbg126/dff5ffffffffdff5ffffffffcff4fffffdffe",
  "ffffefffdffffffffeff4fefffffffff7fffffdg17/6g29/3ffff2fffff37ffffbbffff76g10/efffff33f",
  "ffffbg10/7g11/6fffff77g34/6ffffffbffff6effff6g11/7ag29/affffeffffffbffff7ffffffeg29/bg",
  "11/dffef6ffffff7ffffffffdfd5ffffddffefcfffff7g17/7g12/cffff67g11/6g17/7ffffcffedff9ff8",
  "ff8g10/bffffff0ffffffffefcffeff75ffffffffcffcfaef7fff9ff1fbffffffff4dg13/eag19/7g12/bg",
  "16/7ffffffbfbffffffff7ffffffffbg17/bg15/bfffffbfag143/effffffffaffffffeffffbffffffeg10",
  "/efffffbg17/ag11/bfffffeg12/efeg32/ecfffffcg17/9ffffeffefff9fffffbfefffffeffeg11/eg12/",
  "9fffffbg382/cffefffffbff2fffff2g23/cffeg11/bfffffag14/cfffffcg35/cffffffffbcfefffcfcff",
  "fffffffdg17/dg11/dfffffefeffeffffffffeg21/eg26/3fffffdfffff5g11/1g17/1g11/3g11/1g11/df",
  "ffff9fffffbg17/3ffff7ffefff7ffaffeffbfbfffff3bffaffeg13/efff3fffffffaeffffefffffefffff",
  "fff3effff7fffffbafafffag22/6fffffffffaffaffffe6ffff7fffff7g11/efffffbffffffbffeff2ffaf",
  "afffbffbfffffeffff6g15/ag19/4ffffff1ff8fecffffffff9fd5ff9f71g26/cff8feaf6fffdff5ffff4c",
  "g10/dcfefffafeg29/bcffcff9fffff9fffff9ffdfffffffbeg16/efffeffffffffbffffbfffcfffffdfff",
  "ffffbfffffeg380/7fffdff5ffffffffbf3fffff33ff9ff1fffffbg17/bffdff1ffffffffdff7ffff3dfff",
  "ff5ffffbbfffff7g29/7fffffeffbfffffbff3g11/bg23/7fbffffffbffffbg21/3fbag16/bg11/bffafff",
  "ff8g11/3g11/cfffffbffffffffeffffffffaffffffffbg14/9ffafffffag17/bfffffefffbffffffffcff",
  "dffffffffcff8g10/dfffdff9fffffbffcg11/dff9g16/c8fefffbg22/dffffff1fbffb9g25/bffdg14/bf",
  "fffffffbg11/1g11/9dfbg23/bffffffdffffbdfffffefffffbfffffeg17/dg10/bfffffabg34/ag18/"]

/-- Packed bitset 58 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask58 : Nat := sunMask% [
  "g26/dbg35/eg11/bg16/dg24/bg128/dff7g20/dg11/eg20/7g11/7g23/6g29/bffffafffffbfffffbbfff",
  "ffeg10/eg35/eg41/6g11/eg17/7ag29/affffeffffffbg11/eg29/bg14/eg29/efdfffff7g35/67g11/7g",
  "17/7ffffcfffdffbffeffbg10/bffffffaffffffffefcfffff7fffffffffcfffffef7ffffffbg10/5g15/b",
  "g278/eg11/eg65/eg34/effffffeg17/bffffeg35/eg12/bfffffbg382/cg11/afffff6g23/cg35/cfffff",
  "cg35/eg15/cfcfffffffffdg17/dg11/dfffffefeg173/7ffffff7ffbfffffbfbfffff3bg23/3ffffffffe",
  "g19/3g11/bafffffag22/efffffffffaffbfffff7ffff7g17/efffffbfffffffffeff2ffafaffffffbg10/",
  "6g15/bg19/4fffffffffafefffffffff9fd7ff9ffbg26/cffaffaf6ffffff7ffff4g12/efffffag32/efff",
  "ff9fffff9fffff9g11/eg439/7fffdg11/bf3fffff33g11/bg35/7ffff3ffffff7ffffbg90/7g70/afffff",
  "8g11/3g11/cg23/ag23/9g36/bg23/bg17/bg23/bg16/dafffffbg22/dffffffbffffbbg28/dg23/bg11/1",
  "g45/dg11/efffffbfffffeg17/dg17/bg53/"]

/-- Packed bitset 59 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask59 : Nat := sunMask% [
  "g26/dg65/dg153/dg11/dg11/dg11/eg97/3fffffbg17/efffff7g29/6fffff7g35/6g29/7g35/eg93/eg7",
  "9/dg23/bg17/dfffff7g17/7g17/5g15/bg421/eg23/eg11/eg401/cg17/3g23/cg35/cfffffcg275/7g15",
  "/bfbfffff3fffag49/3g11/bg29/6g23/7fffff7g11/efffffbfffffffffefffffafag17/7g15/bg19/6g2",
  "1/9fdfff9f7g27/dfffffaf6g11/dg11/dg45/9g11/9g11/eg439/7fffdg11/bf3fffff3g53/3g11/bg167",
  "/8g11/7g11/cg23/ag23/9g149/dg41/dg23/bg11/1g57/efffffbg23/dg17/bg53/"]

/-- Packed bitset 60 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask60 : Nat := sunMask% [
  "g26/dg36/efafffffeg14/dfffffdffbg153/7g20/dff7ffffffffeffffefffdg23/7g23/6g29/3g10/37g",
  "22/efffff77g16/7g11/6fffff77g34/6ffffffbg10/eg11/7ag29/effffeffffffbg11/eg29/bg23/7g10",
  "/d5ffffffffefcfffff7g17/7g17/67g11/7g22/cffffffbg23/8ffffffffefcfffff7dffffffffcfffffe",
  "f7fff9ff9g10/5dg14/bg19/7g29/7ffffffbg10/7ffffffffbg17/bg15/bfffffffeg143/eg15/eg11/eg",
  "65/efeg39/eg17/bffffeffefffbg28/eg12/bfffffbg382/cffefffffbffffffff2g23/cffeg11/bfffff",
  "ag14/cfffffcg35/effffffffbffffffffcg47/eg60/7g23/5g41/5g11/dfffffdg35/7g41/3g28/3fffff",
  "7fffffbbfffffbg22/eg18/7ffff7g17/efffffbfffffffffeff2ffafafffbg13/7g15/bg26/7g14/dff7f",
  "ffff1g26/cff8ffafffffdff5g17/dfffffafeg36/9fffffdffffffffdfffffffbeg16/eg12/bffffbg17/",
  "bg386/7g15/bf3fffff7fff9ff9g38/dfffffff3ffffffdffffbg36/7g17/7g35/7g88/7g11/cg14/effff",
  "ffffaffffffffbg14/9ffafffffag17/bfffffeg12/eg29/dg23/dg178/bffffffeg11/eg17/dg10/bffff",
  "fabg34/bg18/"]

/-- Packed bitset 61 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask61 : Nat := sunMask% [
  "g26/dbg47/bg16/cg24/bg131/7g20/dff7ffffffffeg17/eg14/7g23/7g29/3ffff2fffff37ffffbfffff",
  "76g10/efffff33g16/7g11/6fffff77g34/6ffffffbffff6effff6g11/7eg34/effffffbg11/eg29/bg23/",
  "7g20/efcfffff7g35/67g11/7g22/effffffbff8ffag10/bffffffaffffffffefcfffff7fffffffffcffff",
  "fef7fff9ffbg10/4g15/bg32/bg23/bg53/bg167/eg11/eg107/eg17/bffffeg35/eg12/bfffffbg382/cg",
  "11/2g29/cg35/cfffffcg35/cfffffffffdfffffcfcfffffffffdg17/dg17/efeg84/7g17/7g77/7ffbg13",
  "/bbg23/3g28/3fffff7fffffbbfffffbg22/efffffffffaffaffffe6ffff7g17/efffffbfffffffffeffff",
  "fafafffbffffffffeffff6g15/bg29/8ffeffffffff9ff7g32/cfffffaffffffff7fffffeg17/bg32/cffe",
  "ff9fffff9g17/eg29/bffffffffeg400/7ffffff7ffffffffbf3fffff33ff9ff7g41/7ffff3ffffff7ffff",
  "bg36/7fffffeffbfffffbg77/bg31/ag17/7g11/cfffffbg17/ag23/9g45/cg29/dg23/dg179/dfffffeff",
  "fffbfffffeg89/"]

/-- Packed bitset 62 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask62 : Nat := sunMask% [
  "g20/ceffffdbffffdfffffdg36/afffffbg10/eg24/bg128/7ff5g20/6ffeg17/dffffffff6fffff7fffff",
  "eff6fffff5g14/7ff7g17/7g11/bffffbfffffbfffffbbfffffeg10/efffffbbfffffeg22/abg40/6fffff",
  "fbffff7eff7f6fffbfffff6f7eg23/effefffff6fefffeffaff7f7bfffffeffffeg12/bg11/bffffefffff",
  "fdffffffff6ff6g17/dffefcfff7f77fffffeg20/effcffff67g17/eg11/7ffff4fff7fffff6ff8g10/bff",
  "f7f10ffffffffefcfffff75ffffffff6fffff2f3fffaff0g10/45fffffcff7fffffbffbg29/bg11/dg11/9",
  "g35/7g11/5fffffbg11/bg149/effff27ffff37fffff6g16/bg17/2ffffff7g10/6fffffag12/eg35/efff",
  "fbg12/bffffeg12/eg17/affffebg11/bfffffbfffffag29/dg17/dffffdg12/dg23/dffffddg44/7ff7g1",
  "0/4fffff55ffff57ffffddffffffff7f7fffffffff7g14/6fffffdffffefffffccff7ff7fffffeg11/7g12",
  "4/cfff7fffffff3bff7ff7g22/cg35/cbffffcfffffffff7ff3fffffbg16/cfffffffffbfffffafdffffff",
  "fffbfdg27/efffffafefffefffffefefffffefffffefffffffffeg26/9fffffdfffff5g11/5g17/3g23/1f",
  "ffff3fffffdfffffbfffffbg22/5fff7ff5ff3f7dg11/9g16/dfff3ff3ffffffffeg19/32ffff5dffffbcf",
  "f7ff7fffffeg16/cfffffffffafb8ffffc4ffbf1fffef5g11/cfffffb3fffffeffeg11/aff8fffff4ffff4",
  "g15/bffbg11/3g14/aff8ffffffffbff5ffbff9g26/efffffaffffffff4ffeff4g11/cfffffbffbffbg16/",
  "4fff7fffff6f7cff3f5fffbfffff3fd5ffffffffefefff3f77fffff6ff7fffff7fffffaff6ff6f76ffff55",
  "ffffdfff7fffffeffeg11/7g260/7ff5fffffdfffff5g17/dffffffff7g14/dff7ff7fffffdg34/4fff7ff",
  "fffaf3fff6f4fffbf33ff3ff5ffffdfffeg14/6ff6g14/2ff6f00ffff44ffff9bg32/7ff7ff3ffeffbffff",
  "ffffbg11/bg32/afffff6ff3fffff6g11/3ffaffag28/bg17/3fffffd9ffffcfffffb9g16/2g17/75ffff9",
  "bfffff7fffffbg23/bffffffffeffdffffffffeffdfffffbg20/eg14/9g16/d8fffffbfffffag16/5fffff",
  "f9fffff9g28/dfffff75g16/bg11/19g10/9g12/bg11/3g11/3ffffffffefffffbffbffeff7ffffffffeg1",
  "7/eg11/effffffffbfffff7g11/7fffffbg11/7ff"]

/-- Packed bitset 63 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask63 : Nat := sunMask% [
  "g20/ceffffdbffffdfffffdg36/afffffbg35/bg197/eg53/bffffbfffffbfffffbbfffffeg10/eg12/eg2",
  "2/abg40/effffffbg10/eg12/eg23/effffffff6fefffffffff7ffbfffffeg34/eg15/6ffeg20/efdfff7f",
  "fffffffeg47/eg16/efff7fffff6ffag10/bfffffbaffffffffefcg48/eff7fffffbffbg29/bg23/bg53/b",
  "g11/bg149/effffafffffbg41/ag17/efffffeg12/eg35/eg35/eg17/afffffbg11/bfffffbfffffag140/",
  "7g13/cfffffdfffffdg15/7g26/eg10/efffffceff7ffffffffeg136/dfff7ffffffffbff7g25/dg35/dbg",
  "14/7ffbfffffbg26/bfffffag13/dg33/bfefffffffffefffffffefffffefffffffffeg98/bg11/bfffffb",
  "g22/dfffffffff3g14/bg16/dfff3ffbg28/bbffffdfffffffff7g25/cg11/baffffdg23/cg12/eg28/cg3",
  "0/bg14/bffbffffffffbg41/bg32/bffbffbg16/cfff7fffff6fffff3fdg11/dfffffffffefefff3ffffff",
  "ffeffffffff7ffffffffeff6g13/dfff7fffffeffeg272/7g59/7g47/7fffffefbfff6fefffbfbbg14/eg3",
  "5/6fefffffeefffffbg32/7fffff7ffeg11/bg50/6ffbg17/bffeffag46/bfffffdfffffcg23/ag60/bfff",
  "fffffeg56/bg16/deg11/ag23/bg71/bg35/bg20/efffffbg17/eg77/"]

/-- Packed bitset 64 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask64 : Nat := sunMask% [
  "g20/ceffffdbg47/bg16/eg24/bg128/7ff7g20/6ffeg26/efffff7ffffffff7g23/7g17/7g11/bffffbff",
  "fffbfffffbbfffffeg10/eg12/eg22/eg41/6ffffffbffff7g17/7eg34/effffffbffff7ffffffeg29/bg2",
  "0/6ff6g20/efdfff7g37/67g29/7ffffcfff7fffff6ffag10/bfff7ff2ffffffffefcg15/6fffffef7g17/",
  "47g14/bg32/bg23/bg35/7g11/7fffffbg161/effff27ffff37fffffeg16/bg17/2ffffff7g10/6g54/eg1",
  "7/bg17/eg35/bfffffbg382/cg11/3g29/cg35/cfffffcg35/cfffffffffbfffffafdfffffffffbfdg33/a",
  "feg11/eg21/eg38/7g11/7g41/3g17/bfffffbg22/5fff7ff7ff3g14/bg16/dffffff3ffffffffeg19/3eg",
  "10/bg29/cfffffffffaffaffffd6ffbf1g17/cfffffbffffffeffeg14/bfffffeffff4g15/bg29/affefff",
  "fffffbff7ffbffbg26/efffffaffffffff7fffffeg11/efffffbg26/7fffff6ffeff3fffffbfffff3g11/e",
  "fffff3ffffffffeff7fffff7g14/eg20/eg275/7ff7g11/7g26/7g61/7fff7fffffffbfff7f7fffff33ff3",
  "ff7g23/7ff7g14/7ffff7ffffff7ffffbg33/7ff7ff7ffeffbg80/3ffag31/bg17/3fffffdfffffcfffffb",
  "g17/2g23/9g36/bffffffffeg11/eg29/eg14/bg16/dag28/dffffffbfffffbg28/dg23/bg11/1g11/9g36",
  "/3ffffffffefffffbffbffeff7g26/eg26/7g29/7ff"]

/-- Packed bitset 65 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask65 : Nat := sunMask% [
  "g249/7g65/7fffff7g17/7g29/bffffbfffffbfffffbffffffeg10/efffffbbg28/eg41/6ffffffbffff7e",
  "ffffeg12/eg41/bg11/eg29/bg23/6g22/cfffff7g35/67g34/efffffffffeffag10/bffffffaffffffffe",
  "fcfffff7fffffffffefffffbf3fffbg29/bg32/bg23/bg35/7g11/7fffffbg179/eg107/eg17/bffffeg30",
  "/bffffeg12/bg388/cg11/3ffffff7g22/cg35/cfffffcg35/cfffffffffbfffffag11/bfdg33/efeg33/e",
  "g26/bg41/3g23/bfffff7g11/bfffffbg22/dffffff7ffbf7g12/bg16/dffffff3g28/b7ffff5g35/cffff",
  "fffffaffaffffcg23/cffffff7ffffffffeg11/bffffffff6ffff4g30/3g14/affaffffffffbff7g32/eff",
  "fffaffffffff7ffeff6g11/efffffbg32/effeffbfffffbfffffbg11/efffffbg23/bfffffeffeg20/eg27",
  "8/7g59/7g40/7g23/bbffbg26/7g17/7ffffb7ffff7ffffffbg35/7fffffeffbffffffffbg50/eff7g17/3",
  "ffag31/bg17/bfffffdfffffcfffffbg17/2g23/dg45/eg41/eg31/deg164/efffffbfffffeg29/eg59/"]

/-- Packed bitset 66 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask66 : Nat := sunMask% [
  "g249/dg71/dg95/eg86/bg32/effffffff6fffffefffff7ffffffffeg41/dg11/eg17/dg17/eg23/dg23/e",
  "g20/7fffff6ffcg26/eg23/3fffffag14/dffffffff7fffffbg272/eg89/eg35/eg35/eg17/eg29/eg380/",
  "7g11/7g77/7g35/bfffffbg47/bg68/dg71/dg41/dff3ffdg77/dff7g38/cg41/eg23/dg50/bffdfffffff",
  "fbg41/bffffffffdfffffdg11/dffffffffbg23/7fffff7ffdff3fffffbg23/bffffffffeffffffff7ffff",
  "faffeff6ffffffffdffffffff7fffffeffeg272/7ffdg53/dff7ffffffffdg44/bfffff7fffffbg53/7ffd",
  "fffffdg38/7fffff7ffeg56/efffff6g23/eg56/dg47/dg50/effdg53/dg17/cg11/eg23/dg71/dg56/eff",
  "fffbg17/eg29/eg47/"]

/-- Packed bitset 67 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask67 : Nat := sunMask% [
  "208g15/60842f20802ff191fff888bff0a02f35d1ff399fffbcaf2f20a02f24806f6cc47f31913f2ff2af3",
  "5917ff0a02f66e66f20c9af22cf3f3fffbf29ff3f24cf3f20cf3ff1ff3ff0efbf20cf3f31df3fa9cfffbce",
  "fbf20cf3f24cf7f26ef3f31df3f2fcfffb9dfffa8cfbf30cf3f66cf7fa3ae2fbfb5bff8943fa18f2fa0842",
  "ff19f3fffffffb0843fb1d53fb197ffbcafafa084ffa4946fa0843fa0842faf84ffb1957fa2a6ffa0842fa",
  "1c42fa888efbfb9ffb898bfa888afaf88aff999fffcccefbf88afbbfbbfa98effbdafbfa888afab88efaaa",
  "abfa988afaf88afb99dffb999bfa988afffffffa08cafffb1bf3991ff6088af2fffaff5d5ffff8faf3080a",
  "f39d1ffa9ceffbcafaf28c0af208fef2080bfb999bf2f88ef3191ffbf80ff6084aff5d1bf228f6f3fb1ff2",
  "b907f26826f3b917ff7d57ff288ef22806f33f97f2f86ff3fbf7f2f80ff22906f3f807faa886f2f806ffff",
  "fffa2986f228a6f22c06f20f87f3fffbf6cf03fffffffe8f8aff1f33ff2faaf6ff82fffffff29ffff3fff2",
  "f22f02f20ffff20f03f22f02f6ff46f3ff17fb1f1ff22ff6f20f03f22882fbfb9bf28903f30802f6cc46ff",
  "d91fff188afffffff35d93f238fff3cbfaf20ff2f60826f30803f2f842faf90ff7dd5fff888af20f02fa8d",
  "8af209d2f3fb1bf389f3fecdfeff0913ff3b13ff09fafffffff31f13f3197ff3cbf2ff0952fffffff2f91f",
  "fa899af7f9f2f71917fa899ef64d56ff0f12fb0886f3fb3bfffdcff30802ffffffff191bff0c8af30f22f3",
  "1d13f3186ff3caf2f30ac2f30806f32a27f70802f3f802fb9f9fff0a02fb888af32c82f68883fbfb9bf689",
  "ffff8882f2f8c6ffd993fffffff28ff2fffffff298efffcaf3f28f82f2fa86f28883f288f2f2f882f39f97",
  "faa882f28b82f28cf6f3b993g13/33b33ffffffff1b13fff99bf71913f39d93f31dffffdbf3f31913f75d5",
  "7f31993fb1b33fffffff75d57fb1913f31913f31d17f2088ff3fb3bf28913f20cf2fa1842ff3b33ff0f8af",
  "ffffff31d13fa98eff3caf2fffffff20f46f2f813f208f2f6fc4ef31917faf802f64d46f20ff2ff988afbf",
  "f9bfb998fffdccefbd88aff999bff988bfffffffb9d9bfb98effbdafafb988afbbaaefb9ccbfb9f8afbf88",
  "aff999fff99fbfffffffb9d8afa8db2f3ff9bf29d13f28d12f6fff2ff9d9bffaffff2fd12fffffff29d7ff",
  "3cff2ff8d12f6cd56f28d13f2cd5ff2fd1af39d17fa8d1af28d12fffffff20f82f3ff1bf3fd13f20df2fff",
  "ffffffd13ff0c8af20c02f31d13f21c6ff3cef2f30c02f28d0ff20f03f2fe32f2fe02f31d17fafc02f20c0",
  "2ff4c02fb19bffbfbfbfbfd1bfb191bff5d5fff195bff19bbff191bfffffffb197ffbdbfbff191bfb191ff",
  "bf91bfb991bfbf93bfb191ffb999bfb3bfbfb5d5bf60a82fbfb1ff28f03f2080af20f0fff5ff7ff888af3f",
  "942f33f33f218fffbcafag13/2c823f22803fafaf2f319f7fa0802f22f02f65cc6f28882f3ff3bf29903ff",
  "8802f28822ffdd57ffcccef39803f3bf33f2986ff3daf2fffffff28806f6cf47f3f882fffffffb9f9fffff",
  "fff28802f28c22fb399bfbfbfbfbb913fb3913fb391bff3913fffdfffb3b93fbff13fb397ffbfbf3fbbb13",
  "fb3917fb3993fb3b13fbf913fbf917fb3913fb3b17fffffff2088ff7fffff3cd03f2080afa888aff1913ff",
  "18faf2080ff33f33f2186ff3cbf2f21f02f28806f6f903f21802f2f812f75d5ffa0882fa0822f20c0ff20a",
  "aafffffff28b0bf2490eff080aff191bfffa8af3191bfffffff2186ff3cbfef2280ff20a0ff2281bf2094a",
  "f2f80af3191ffb080ef2080afaac8afff9aafffb1bfffffffffd5ffffd0afffd5ffff98afffb2efffd9bff",
  "f9fffffbfafff90afff98ffffd0bfff90bfffd6efff99ffff90ffffd6fffff7bf31d97f3ff1ff39d17f33f",
  "17f75d57ff1f17ff1dfffb1d17fffffff31d7ff3dff7fffffff31d17f35d17fb9d9ff3ff37f31d17ff9d17",
  "f33d17f31d17fa889afffb9bfa898bfececefa888bffdfdfffaaaafaa88afffffffa98effbcafafa888aff",
  "ccdefedccffa888afbf99bff999ffffffffa888affffffff1f82f3ff3bf2d943f2590fff1802ff1b3bff3f",
  "aaf2ff02f33dfff2986ff3faf2ff5c4ff21f16f2182bf21902f3f9f2f31917fa1a22f75c46f23cf2f30882",
  "fffffff38903f70882ffffffff1913ff488af30822f31f1bf3186ff3daf2fb0802fb2b26ff2a23f34902f3",
  "fb22ff191ffb0f86f34802f30c02fbfbaffbfb9bfa89cbfaa98afffdcffffdffffbbfafa8b8afb9dfbfa99",
  "effbcbfafb898afa8d8efa898bfaf98afaf98afb99dffa8b8ffacd8afa9d8af61f82fbff9bf29f83ffffff",
  "fa9fffff5f73ff1ffafffffff31f13f21ffff3dff2f25f02f21ff6f25f87f61f02f6ff02f71f97fa1f02f6",
  "1f06f63fa2f66efff3fbfbff8ff7fa0cf2f22af2ff7ff7ff4dfef208f2f31df3f298fff3caf2f608f2f208",
  "fff228f3f319f3f3f9f3fb19f7fa08f2ff08f6f26ff2f"]

/-- Packed bitset 68 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask68 : Nat := sunMask% [
  "208g15/20802f20802ff191fff888aff0802f31d1ff3197ff3caf2f20802f20806f64c47f31913f2ff22f3",
  "1917ff0802f66e66f20c02f20cf3f3fffbf28df3f20cf3f20cf3ff1df3ff0cfbf20cf3f31df3fa9cfffbce",
  "fbf20cf3f20cf7f22ef3f31df3f2fcfffb9dfffa8cfbf20cf3f64cf7fa2ae2fbfb5bff8943fa08f2fa0842",
  "ff19f3fffffffa0842fb1d53fb197ffbcafafa084ffa0846fa0843fa0842faf84ffb1957fa2a6ffa0842fa",
  "0c42fa888afbfb9ffa898bfa888afaf88aff999bffcccefaf88afbbfbbfa98effbcafafa888afa888efaaa",
  "abfa888afaf88afb999ffb999bfa888afffffff2088afffb1bf3991ff2080af2fffaff5d5ffff8faf2080a",
  "f31d1ffa98eff3cafaf2080af208fef2080bfb999bf2f80af3191ffaf80ff2080aff1d1bf228f6f3fb1ff2",
  "a907f22806f33917ff7d57ff288ef22806f33f17f2f86ff3fbf7f2f80ff22806f2f807f22806f2f806ffff",
  "fffa2806f22806f22c06f20f82f3fffbf28f03fffffffa8f8aff1f13ff2faaf2ff02fffffff21ffff3fff2",
  "f20f02f20ffff20f03f20f02f6ff46f3ff17fb1f1ff20ff2f20f03f20882fbfb9bf28903f20802f64c46ff",
  "191fff088afffffff31d13f218fff3caf2f20ff2f20806f20803f2f802f2f80ff75d5fff888af20f02fa8c",
  "8af20992f3fb1bf289f3fecdfeff0912ff1913ff09fafffffff31f13f2197ff3cbf2ff0912fffffff2f91f",
  "fa899af2f9f2f31917fa899af64d56ff0f12f30882f3fb1bfffdcff30802ffffffff1913ff088af30f02f3",
  "1d13f3186ff3caf2f30802f30806f32a23f30802f3f802fb9f9ffb0802fb888af30c02f28882fbfb9bf289",
  "ffff8882f2f882ff9993fffffff28ff2fffffff298efffcaf2f28f82f2f886f28883f288f2f2f882f39f97",
  "fa8882f28882f28cf2f31993g13/33b33ffffffff1913fff99bf31913f31d13f319ffffdbf3f31913f75d5",
  "7f31913f31913fffffff75d57fb1913f31913f31d13f2088ff3fb3bf28903f208f2f20802ff3b33ff0f8af",
  "ffffff31d13fa98eff3caf2fffffff20f06f2f803f208f2f6fc46f31917faf802f64c46f20ff2fb988afbf",
  "f9bfb998fffdccefb988aff999bff988afffffffb9d9bfb98effbdafafb988afbbaaefb988bfb9f8afbf88",
  "afb999fff99fbfffffffb9c8af28d92f3ff1bf28d13f28d12f2fff2ff9d9bffaffff2fd12fffffff29d7ff",
  "3cff2ff8d12f6cd56f28d13f28d1ff2fd12f39d17fa8d12f28d12fffffff20f82f3ff1bf3fd13f20cf2fff",
  "ffffffd13ff0c8af20c02f31d13f21c6ff3cef2f20c02f20c0ff20f03f2fe22f2fc02f31d17fafc02f20c0",
  "2ff0c02fb199bfbfbfbfbf91bfb191bff5d5fff191bff199bff191bfffffffb197ffbdbfbff191bfb191ff",
  "bf91bfb191bfbf91bfb191ffb999bfb3bfbfb1d1bf20882f3fb1bf28f03f20802f20f0fff5df7ff088af2f",
  "802f33f33f218fffbcafag13/20803f20802f2f8f2f319f7fa0802f20f02f64c46f28882f3ff3bf28903ff",
  "8802f28802ffdd57ffcccef28802f3bf33f2986ff3caf2fffffff28806f6cf47f2f802fffffffb9f9fffff",
  "fff28802f28c02fb3993fbfbfbfbb913fb3913fb3913ff3913fffdfffb3913fbff13fb397ffbfbf3fb3913",
  "fb3917fb3913fb3913fbf913fbf917fb3913fb3913fffffff2088ff7fffff28903f20802fa888aff1913ff",
  "08faf2080ff33f33f2186ff3caf2f20f02f20806f2f803f20802f2f802f75d5ffa0802f20802f20c0ff208",
  "8afffffff2890bf2080aff080aff191bfff88af3191bfffffff2186ff3cafaf2080ff2080ef2080bf2080a",
  "f2f80af3191ffa080af2080afa8c8afff98afffb1bfffffffffd5ffff90afffd5ffff98afffb2afffd1bff",
  "f9fffffbfafff90afff90efff90bfff90afffd4efff99ffff90ffffd4fffff3bf31d97f3ff1ff39d17f31f",
  "17f75d57ff1d17ff1dfff31d17fffffff31d7ff3dff7fffffff31d17f31d17fb9d9ff3fd17f31d17ff1d17",
  "f31d17f31d17fa888afbfb9bfa898bfecccefa888affdddfffaaaafa888afffffffa98effbcafafa888aff",
  "cccefecccffa888afbf99bfb999ffffffffa888affffffff1f82f3ff1bf29903f2180fff1802ff1913ff3f",
  "aaf2ff02f31dfff2186ff3faf2ff5c4ff21f06f21803f21802f2f8f2f31917fa1802f65c46f21cf2f30882",
  "fffffff38903f30802ffffffff1913ff088af30802f31f13f3186ff3caf2f30802f32a26ff2a23f30802f3",
  "fa22ff191ffb0f02f30802f30c02fafbaffbfb9bfa898bfa898afffdcffffddfffabfafa898afb9dfbfa99",
  "effbcbfafa898afa898efa898bfaf98afaf98afb999ffa898ffa898afa8d8af21f82fbff9bf29f03ffffff",
  "fa9fffff1f13ff1ffafffffff31f13f21ffff3dff2f21f02f21ff6f21f03f21f02f2ff02f31f17fa1f02f2",
  "1f02f23f22f66efff3fbfbff8ff3f208f2f22af2ff7ff7ff4cfef208f2f31df3f218fff3caf2f208f2f208",
  "fff208f3f319f3f3f9f3f319f7fa08f2ff08f2f20ff2f"]

/-- Packed bitset 69 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask69 : Nat := sunMask% [
  "7g17/eaffff73fffff7fffffefffffag22/62ffff67ffff7g30/effffeaffff7fffff7fffffefffffeefff",
  "f63fffff3fffffaffff6ag22/62ffffeg11/73g17/eg10/6eg17/afffffbfffff3fffff3g17/bg17/2ffff",
  "f7fffff3fffff2g23/afffffbg17/affffeeffffeffffffbfffffeg28/eaffffebfffffbfffffbffffeg12",
  "/bg40/6g17/7g23/6fffff6g17/efffff7g29/7ffffffbg10/7g12/bffff7bfffffbg23/bg11/bg23/bfff",
  "f7bg16/eg11/eg17/eg23/eeg17/eg34/7g11/eg11/eg29/6g11/6g11/7fffff7fffffefffff7g17/eg18/",
  "afffffefffff3fffff7fffffbg11/bffff7g30/eg16/eafffffefffffeg23/ag17/bfffffafffffbg17/af",
  "ffffbfffff3g23/2fffffag29/ag23/ag41/ag23/bfffffag35/bg11/bg35/bfffffbg17/bg11/bg16/eag",
  "10/ebfffff3g17/bffffeg18/7g11/eg16/effffffeffffeag35/bfffffbg35/bg11/bg29/bg23/bg11/bg",
  "35/bg11/bg23/bfffffbg16/7g11/eag17/effff6ag10/6g18/bfffff7ffff7fffffeg11/eg12/eg29/7g1",
  "1/bfffffbg23/3fffff3g59/bffffeaffff63g11/affff7g11/eg41/7ffffff2fffffaffff6fffff7fffff",
  "7fffffebfffffaffff6g12/efffffbg10/6g17/6g36/affff6ag17/bfffffbfffff3g17/bg29/bfffffbg2",
  "3/3fffffbg28/eag11/3g11/efffffbg23/bg11/3ffffeg11/e2g256/7fffff7ffffffbg10/77g11/bg41/",
  "7fffffbg10/7ffffffbg10/7bg17/bffffefffffeg12/bffffeag10/eg11/eg42/ag16/7fffffefffffeff",
  "ffff3fffff3fffffbffff6g29/63ffff73g22/eg11/6g24/eg11/7fffffefffffag23/2g11/3fffff6g17/",
  "afffffefffffag16/efffffeg35/eg35/eg11/eg11/efffff7g11/eg41/6g11/6fffffeg11/7fffffeffff",
  "f7fffffeg11/eg24/efffff3fffff7g11/afffffbg17/2fffff3fffff3fffffbg17/2fffffafffffeffff"]

/-- Packed bitset 70 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask70 : Nat := sunMask% [
  "7g17/effffff7fffff7fffffefffffeg22/eeffff77g40/eeffff7fffff7fffffefffffefffff7ffffff7f",
  "ffffeg28/eeffffeg12/7g17/eg41/7g41/eg11/7fffff6g23/eg23/eg23/eg29/eg118/efffff6g17/eff",
  "fff7g47/7g137/eg23/eg119/eg23/efffff7g17/eg168/eg23/eg11/7g29/eg53/eg209/eg17/7g41/7g3",
  "5/efffffeg250/7g30/eg41/7g35/eg142/efffff77g70/7ffffff7g10/6fffff7g11/eg11/7g47/6g36/e",
  "ffff6eg29/7g77/7g34/eg12/7g11/eg41/7ffffeg12/7g256/7g23/77g70/7g149/7g24/7g47/7g34/7g4",
  "2/efffffeg23/eg41/efffffeg22/eg71/eg11/eg17/7g83/7g11/7g48/7fffff7g11/eg23/efffff7ffff",
  "f7g23/efffffeg10/"]

/-- Packed bitset 71 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask71 : Nat := sunMask% [
  "g19/efffff7fffff7fffffefffffeg23/efffff7g41/effff7fffff7fffffefffffeefffff7fffff7fffff",
  "efffffeg22/eeffffeg12/7g17/eg41/7g41/eg11/7fffff6g71/eg28/eeg22/eg95/efffff6g23/7g29/7",
  "g125/eg29/eg23/eg119/eg23/eg23/eg36/7g107/eg23/eg35/7g23/7g35/eg23/eg41/eg185/7g41/7g4",
  "1/eg250/7g11/eeg59/7ffff7fffffeg11/eg12/eg142/efffff77g70/7ffffff7g10/efffff7fffff7fff",
  "ffeg59/6g41/eg30/7g77/7g34/eeg11/7g11/eg59/7g256/7g23/77g137/eg82/7g132/eg11/7fffffeff",
  "fffeg23/eg11/7fffff6g17/eg11/eg22/eg71/eg11/eg17/7g83/7g11/7g42/efffff7fffff7g11/eg23/",
  "efffff7fffff7g23/6g11/effff"]

/-- Packed bitset 72 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask72 : Nat := sunMask% [
  "g25/3g41/3fffff7g41/bg10/7fffffefffffeg47/6fffffeg41/eg18/eg11/7g41/7fffff7fffff7fffff",
  "eg47/ag23/eg29/efffffbfffffbg64/6g41/6fffff6g23/7g29/7g30/bg47/bg58/eg17/eg23/eg77/eg2",
  "9/6g11/6g23/eg83/7g47/eg36/ag17/bfffffefffffbg23/bg65/ag23/eg41/ag29/ag83/bfffffbg29/b",
  "g17/ag11/bg23/bg23/7g11/eg29/ag41/bg35/bg41/bg23/bg59/bg46/7g11/ebg22/eg11/6g18/bfffff",
  "7ffff7fffffeg11/eg84/3g65/bfffffaffff63g11/eg58/7ffffff6g10/eg18/bfffffag95/ag23/bffff",
  "f3g47/bfffffbg23/7g118/eg263/7ffffffbg10/77g11/bg47/bg29/bg22/efffffeg17/eg11/eg11/eg5",
  "9/7g30/bg35/bffff7bg59/eg17/efffffeg23/2g17/6g17/eg11/ag22/eg35/eg35/eg11/eg11/eg59/7g",
  "29/7g11/7g42/efffff7g17/efffffbg17/2fffff7fffff3g23/6g11/effff"]

/-- Packed bitset 73 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask73 : Nat := sunMask% [
  "g25/7g47/7g52/7fffffefffffeg47/efffffeg11/7g102/eg11/7fffff6g47/eg23/eg29/eg118/efffff",
  "6g23/7g29/7g155/eg23/eg65/eg53/eg17/7fffffeg54/7g137/eg23/eg11/7g83/eg71/eg137/eg71/eg",
  "29/eg250/7g11/eg60/7g10/eg11/eg162/7g11/eg58/7ffffff6g10/eg120/eg29/7g77/7g118/eg263/7",
  "g18/7g136/eg23/eg59/7g150/efffffeg59/eg11/eg16/efffffeg71/eg11/eg11/eg17/eg53/eg17/7ff",
  "fffefffff7fffffeg11/eg30/7g17/eg23/efffff7fffff7g23/eg11/effff"]

/-- Packed bitset 74 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask74 : Nat := sunMask% [
  "f0ag16/08f7ff1926ff593fff89bfffceeeffff7ffffdfffffbfeff2a66ff682fffff77g10/2eff5d77g14",
  "/0cfef73df3f7fffbfedffffeccfbff1df3ff1ff7ff1ffbffccfffffff7fffdfffffefbf66ef7ff6eg10/3",
  "df3fffdffff9fffffeffbffffffff6cf7ff7ef7ffff5fffcdcfff5dffff5f4eff5dg18/5ffffd7ffffffff",
  "f7f7fff6df7ff5d57ff6cf6fffd5fffdd77ff6f6fffffffff5c66ff9bfffffb9fffab8bff8a8bfefb8aff9",
  "b9fffcfcefffecefffffffefeeffffafbfeeaeaffbafeffbbbbffdbfbfefafaff9bfffffbbbg13/e2efbff",
  "ffbbfffffff72eaff6fffeff7ffffffffaf7efeefffffffefefffffefaf6aefaff2ffef73fbfffbffbfffe",
  "aef73fffffffafffffffff7g10/7fb1fffbf9ff779b7g14/399ff7fdd7f7ffd7fffd7g22/d3fffb9f7fff9",
  "17ffffffff7ff7ffffffff3d37feeffffffffbfecf8bfffffffedffbffdfbbfffffffeffceg17/afeefabf",
  "fefffffdf9bffefdbfeffceffffbfffffbfffffffffcfabf66ff7ffffffffaf9bffaf9bfeff56ffff1fff3",
  "f9afffffff7ffdff6fffffffffbffffffff2f3efffffffeff53feffbg21/afbafef9f3f7fb1bfffdfbfffd",
  "fffff953fffb13fff9fafffffff7ff57f7fdfff7fbf6g13/7f91ffef9dafff9fff7f937fefbbeg10/3fff2",
  "af7ffff3bffffefff2ae7ffffffffbbfbff2fafffef66g15/af2fffae3ffff36ffffffff2af2fffe22ffbf",
  "bfff7b2g12/2ff89fbfffbfbff89ffff8ff3fffdfeffd9f3ffffffffcff7fffffffffdfffffbffffaff3ff",
  "fbf6ffd9f7ffaff2fff9ffffbffffffbf2ffffffff8dffffb9fbg14/bbbbffffffff9f9bfffd9bffdddfff",
  "ffdffffdfffffffbfffffffffddfff999bffbbfbffffffffdffffffbbbffffffff9ffff739fff7ff3fffaf",
  "fff70dffff194fff3b3fff4f8fffffffffdf5ffffdeff7fbg10/2f4ff7f91ffffbfffffd4ff7193ffffb2f",
  "ffffffff8fffff9bfbffffffff9b9fffffffffd99bff99ffffb99bffffffffdfdffffdfffffbg10/bbbfff",
  "dfdbff9fdffffbbbfff9g16/9dbbff9dfbffffffff9ddfffbff3fffff3ff9ddbffbffffffff7g10/7fffff",
  "f3ffbf73fffd57ffbffbfffffffffd5ffffd77g19/61ffff7ff3bfffdfff61df7fffffffffd33ff5deff6d",
  "f66ffdffff6fc6ff7fff3f73ef2ffbdaff73f33f6fe72fefe22ff1f37feff66ffffffff5c23ff7g17/199f",
  "ffffffff1d5bff19bfffff7g11/7ffffbffff3b3bffb91ffffb1bfff9dffff93bff3b3g15/5d7bff0affff",
  "fb5ffeffcff6088ff61f2fff5fffffa98ff7ff7ff7fffffffcfffffag16/d93ff7fd5ffefafff719ffff6b",
  "2g10/ceffeb8fff7fffbfe998fff9983fed922ffddf7fffffffffc47fffffffffceff7fbg11/80ff7df57f",
  "7f8f7ffffffffbg17/9c23ff3g11/bf9fff3fffff3f5bff7f57g10/d7ffff57ffff7ffffff3fffff7ff3f5",
  "7ff3f93ffffd3ffff13ffff3fff7f33g13/708g10/cddff609fbffffffff199fff19faf6fecff7fffff7fd",
  "fff7fbfff73fbbffafaef7fbbbfef8cafffffff75dffff7fbfffffffff0ceg124/9fbffff7g10/ddfffff9",
  "afffd5ffff99affff7efffffffffdfffffffbfffb3bfff9dg10/97bfffdfefff9bffffb3g11/7bf71ffff7",
  "ff3fffbfbff73ff7f7ffffff9f17ff1g22/7fff7g13/75f17ff9fdffffff7g10/77ffffffff1f37fec8fff",
  "ffbfbfee98ffecefffed98bffffdfffebaafeeccefffffffefceffffffafefeaafffddfffddfffef8cafff",
  "99bfff9bg21/9ff3f7ff7bfedbdffed9ffffd902ffffffffbfaef7ff66fffffffefceff7faf2ffffffffbf",
  "f6f7997bfffffffff9fbfffffffefbafffffffffbcf3ff2ag10/c99bff089fffffffff3b3bff4fbaffcc7e",
  "ffff5ffffc7ffffafeff2a7bff2b3efffb3bff495afffb3affffffffefbeffffffff0cfafffbfffffb9bff",
  "fffffeafbbfffffffffdffffbbfffecfffffdffffefffffffbffffafabffbd9g10/beffefdcfffddffffeb",
  "ag14/75fffffff9bff9f9g15/5f77ff3ffbfffffff7df57f7fffff7fffbff7f3fffbff7ff5f97f71f53fff",
  "f53f73ff7ff7f73ffffffffbfbbff6g11/8fffff4fffff7ff6ff7ff7ff4ffeffcff6ffdff7g11/2ff2ff2f",
  "f2fffff3ff3ff1ff3g11/7ff6ff2ffffffff6ffef"]

/-- Packed bitset 75 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask75 : Nat := sunMask% [
  "f0ag16/08f7ff1926ff193fff89bfffceeeffff7ffffdfffffbfeff2a26ff682fffff77g10/2eff5d77g14",
  "/0cfef73df3f7fffbfe9ffffeccfbff1df3ff1ff7ff1ffbffccfffffff7fffdfffffefbf66ef7ff6ef7fff",
  "ffff73df3fffdffff9fffffeffbffffffff6cf7ff7ef7ffff5fffcdcfff5df7ff5f46ff5dg18/57fffd7ff",
  "fffffff7f7fff6df7ff5d57ff6cf6fffd5fff5d77ff6f6fffffffff5c66ff9bfffffb9fffab8bff8a8bfef",
  "b8aff9b9fffcfcefffecefffffffefeeffffafbfeaaaaffbafeffbbbbff9bfbfefafaff9bfffffbbbg13/e",
  "2efbffffbbfffffff72eaff6fffeff7ffffffffaf7efeefffffffefefffffefaf6aefaff2ffef73fbfffbf",
  "fbfffeaef73fffffffafffffffff7g10/7fb1fffbf9ff779b7g14/399ff7fd57f7ffd7f7fd7g20/7f937ff",
  "b9f7fff917ffffffff7fb7ffffffff3d37feeffffffffbfecf8bfffffffedffbffdfbbfffffffeffceg17/",
  "afeefabffefffffdf9bffefdbfeffceffffbfffffbfffffffffcfabf66ff7ffffffffaf9bffaf9bf6ff56f",
  "fff1fff3f9afffffff7ffdff6fffffffffbffffffff2f36fffffff6ff53feffbg21/afbaf6f9f3f7fb1bff",
  "f9fbfffdfffff913fffb13fff9fafffffff7ff57f7fd7ff7fbf6g13/7f91ffef9dafff9fff7f937fefbbeg",
  "10/3fff2af7fffb3bffffefff2aa7ffffffffbbfbff2fafffef66g15/af2fffae3ffff36ffffffff2af2ff",
  "fa22ffbfbfff7b2g12/2ff89fbfffbfbff89ffff8ff3fffdfeffd9f3ffffffffcff7fffffffffdfffffbff",
  "ffaff3fffbf6ff99f7ffaff2fff9ffffbffffffbf2ffffffff8dffffb9fbg14/bbbbffffffff9f9bfff99b",
  "ffdddfffffdffffdfffffffbfffffffffddfff999bffbbfbffffffffdffffffbbbffffffff9fbff739fff7",
  "ff3fffabfff70dffff194fff3b3fff0f8ffffffff7df5ffffdeff7fbg10/2f4ff7f91ffffbfffffd4ff719",
  "3ffffb2fffffffff0fffff9bfbffffffff9b9fffffffffd99bff99ffffb99bffffffffdfdffffdfffffbg1",
  "0/bbbfff9fdbff9fdffffbbbfff9g16/9dbbff9df3ffffffff9ddfffbff3fffff3ff9ddbffbffffffff7g1",
  "0/7ffffff3ffbf73fffd57ffbffbfffffffffd5ffffd77g19/61ffff7ff3bfffdfff61df7fffffffffd33f",
  "f5deff6df66ffdffff6fc6ff7fff3f73ef2ffbd2ff73f33f6fe72fefe22f71f37feff66ffffffff5c23ff3",
  "bg16/199fffffffff195bff19bfffff7g11/7ffffbffff3b3bff391ffffb1bfff9dffff93bff3b3g15/5d7",
  "bff0afffffb1ffeff8ff6088ff61f2fff5fffffa98ff7ff7ff7ff7ffffcfffffag16/d93ff7f95ffefafff",
  "719ffff6b2g10/ceffeb8fff7fffbfe998fff9983f69922ffddf7fffffffffc47fffffffffc6ff7fbg10/b",
  "80ff7df57f7f8f7ffffffffbg17/9c23ff3g11/bf9fff3fffff3f1bff7f57g10/d7ffff57ffff7ffffff3f",
  "ffff7ff3f17ff3f93ffff53ffff13ffff37ff7f33g13/708g10/cddff609fbffffffff199fff19faf6fecf",
  "f7fffff7fdfff7fbfff73fbbffafaef7fbbbf6f8cafffffff75dffff7bbfffffffff0cag124/9fbffff7g1",
  "0/ddfffff9afffd5ffff99affff7efffffffffdfffffbfbfffb3bfff99g10/97bfffdfefff9bffffb3g11/",
  "7bf71ffff7ff3fffbfbff73ff7f7fff7ff1f17ff1g22/7fff7g13/75f17ff9fdffffff7g10/77ffffffff1",
  "f37fec8fbfffbfbfee98ffecefffed98bffffdfffebaafeeccefffffffefceffffffafefaaafffddfffddf",
  "ffef8cafff99bfff9bg21/9ff3f7ff3bfedbdffed9ffff9902ffffffffbfaef7ff66fffffffefceff7faf2",
  "ffffffffbff6f7993bfffffffff9fbfffffffefb2fffffffffbcf3ff2afbffffffff899bff089fffffffff",
  "3b3bff4fbaffcc7effff5ffffc7ffffafeff2a3bff2b3efffb3bff495afffb3affffffffefbeffffffff0c",
  "fafffbfffffb9bfffffffeabbbfffffffffdffffbbfffecfffffdffffefffffffbffffafabffbd9g10/bef",
  "fefdcfffddffffebag14/75ff7ffff9bff9f9g15/5f77ff3ffbfffffff7df57f7fffff7fff3f77f3fff3ff",
  "7f75f97f71f53ffff13f73ff7ff7f33ffffffffbfbbff6g11/8fffff4ff7ff3ff6ff7ff7ff4ffeffcff6ff",
  "dff7g11/2ff2ff2ff2fffff3ff3ff1ff3g11/7ff6ff2ffffffff6ff6f"]

/-- Packed bitset 76 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask76 : Nat := sunMask% [
  "f3g17/afffff3f77ff7fffffafffffeffeffff7g17/eeff7f7g39/affef73ffff7fffffefffffeefffff3f",
  "ffff3fffffbfffffeg41/7g17/eg11/efffff7ff7ffffdfffffdfffffffff7f6fff7g19/5fffff7g18/7ff",
  "ffffff6ff6g10/77g16/6effbfffffffdfffffdbffaffffefffeffbfdfffefdeffffdefffffffeg11/eeff",
  "affbffeg13/efffag11/bg17/bg35/af7ffeefffffffeg11/efffag25/7g29/7ffdfffffdg21/bffff7ffd",
  "7ffffd7ffff7g48/7ffffffffbg16/effdbfffffffefffbg13/effceg17/efeefebg14/efdg36/7g11/bff",
  "ffdffeff76ffff5ffffffag10/dff7g21/eg11/7feg38/dffffffbg10/73ffff73fffffbg10/57f7g32/df",
  "fffffff7ff7g17/7fffbg17/efeg15/bfffffef6g18/effffebffff76g11/6ffffeaffffffff7g17/bg17/",
  "ag14/7ffffffffeff7g29/7ffffffffeg35/bffbg26/bffffffffbg65/bffffffffbffff73g23/bfefff3f",
  "7fffffdg11/5fffffeg15/7f4g17/eff7ff7g15/ag41/bfdbg46/dffffffbg20/bffbg16/dfffbg11/bfdb",
  "ffbffffffff7g17/7g10/57g22/77g37/ebg13/73g10/77fffffffeff6ffffff7ffbffaffbfeg12/6fefff",
  "affff77feg14/63g22/dg11/dfffbg29/bg19/dg33/3g17/bfefff3fefffffffffbfffffff7g57/7g17/bf",
  "fff7fffffeffffffbfeffeff6ag16/6g11/eg17/6ffffffff7g30/bf6bffbg13/dfffbfffff3f7bffffdg1",
  "1/d7ffff57ffff7ffffff7g29/bffffffff7ff3g13/77g13/dffeag11/3fdffffffbf6ffcffffffff7g18/",
  "bfeeg10/cefffffff7ffffff7g140/bg16/dffffffag10/daffff7eg28/dg18/eg23/bf73ffff7g12/bfff",
  "f7ffffffbfd7ffbg68/7ffffffffbf77g28/ebffffdffffffbffefdeg17/effffeag16/ceg32/bff7f7fff",
  "ffeffdffeffffffff66ffffffffbffeffff76fffffffeffeffffff6ffffffffbff6g25/eg15/7ff3g17/eg",
  "11/3f7fffefffffef7fffff5fffff7fffffffffafffff7f7fffffffff6fdg15/eg11/ag22/eg35/eg14/ef",
  "ffffdg11/effeffeg26/7g14/dg36/7f7g21/7g11/7fffffbf7fff7fffff3g11/bff7g17/efffff7ffeff7",
  "g11/eff6g17/6ffaffaff3g11/7ff7g11/7ff6ff3ffffffffeffef"]

/-- Packed bitset 77 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask77 : Nat := sunMask% [
  "f0g17/0g11/5fffff8g13/7g21/6f7g17/6fffff77g14/5ffff73ffff7fffffefffffecg11/1fffff1g35/",
  "eg11/7g17/eg11/7ffffffff7ffffdfffffdg11/7fffdg19/5fffff7g15/eg11/eff6ffff7fffff77ffef6",
  "g11/7fffbfffffffdffffffbffbfcfffffffffbfdfffefdffffffeg10/eg15/bffeg17/eg11/bg13/e6fff",
  "fffffbfffffff76feff7g15/bg25/efffbff6g22/7ffffffffeg23/dfffffdff77g17/7fdffffffff7ffdf",
  "ffff7g35/77g20/7ff7feeffffffffbfeffdbg14/dffbg29/efeffffffeg11/efdg32/e6ff7g10/dg11/77",
  "ffff5g14/7ffdff7g18/eg10/efff7g35/3ffffdbfffffbg10/77fffffbfffffbg23/7g22/dg11/7g17/7f",
  "ffbffffffffbffffffffefefffffffffbffbff2fffffeffeg17/efffffbffff76ffffffff6ff6ffff66fff",
  "fffff7f6g12/7ff8ffbfffffbffffffff8g11/dg11/cg62/bg133/7bg16/78fffffbfffffbf7fffffcffff",
  "fffffdf5fffffeff7g12/afcg20/7ff7fffff6fffffffffdfffffdg29/dfffffbfdbg74/dffbff9ffbg10/",
  "dfffbg11/dfdbg29/7g10/57g22/77g19/e9g16/edg14/bffdffffedffefffffffeg12/bffaffbg10/efff",
  "efffffeg20/dffbg122/0g17/1fefff3fffff5fffffefeg47/7g32/ebffff7fffbfeffdfff9fcfffff77ff",
  "dff7g22/eff7g14/cffffffff7fff7g26/dfffff3g13/dfff3fffff3f7fff7f57g22/7ffffff7g28/77fff",
  "f7fff7f73g13/7g14/dff60g11/1fdfff1ffafeg11/7fffff7g12/afeefffffffeffcefffffff7ffffff7g",
  "11/5g244/71ffff7g11/73ffff7ffffff9f5fff1g56/7g10/77ffffffff5f77fecffffffffbfefffffecg1",
  "7/efeafeeffefffffffeffeffffffeg19/effcg33/9ff3f7fffbffffdffedfffffff7fffffffffbfeg14/e",
  "fffff7fff7ffffffffbg28/effeg12/3ff2g17/6g11/3f7fff6fffffefffffff5fffff7fffffffffbfffff",
  "2f7fffffffff6f5fffff7fffffffffeg11/5g14/bfffffffeag22/eg11/eg12/bffbffffdg11/efffffeff",
  "fffffffefeg14/75g13/dg33/dfd7f7fffff7g24/7g10/7fff7fffff3g11/bff6g17/4fffff7ff7ff7ff7f",
  "f4ffeffcffeffdff7g11/7ffbffaff2g11/7ff7g11/7ff6ff2ffffffff7ffff"]

/-- Packed bitset 78 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask78 : Nat := sunMask% [
  "fbg17/6fffffffbfffffffffbfbg30/7ff6fag17/bfff7ff7g148/dfffffdg11/dg23/dg21/eff7fffffff",
  "feff7g11/7g20/bfffffffbffffffbg10/bg18/eg10/eg15/bffeg17/bg10/bbg13/efffffffffbfffffff",
  "f2feff7g29/eg11/6fffbff6g11/bffbffffbff73fffffffbg23/dfffffdff77g19/dg11/dg41/dg21/7ff",
  "ffefffffffffbfeff9bg25/efffeg17/effffffffeg11/efdbffffceg10/bg14/eg14/9g11/dg11/dg14/e",
  "g32/d3ffffbg23/bbfffffbf7ff9bfffffbg10/dg12/bg13/7g32/dbg10/bg17/bfffbfffffffbbfffffff",
  "f2g17/bfbfffeg20/eg10/b6g11/2ffffaaffbfffffffag15/bffbfffffbffffffffag23/eg26/bg26/bff",
  "ffffffbg14/bffbg35/bg10/dg23/dfffffffffbffbg16/bbffffffffbfffffbffff7ffbfffffffff6ffff",
  "f3fdg11/9g11/dfffffeg15/6fcg17/cff73fbfffffafffffffffbfffffbffbg10/bg11/9fffffffffbf9b",
  "g34/bfffffffffbfffffffbg21/bfbbffbffbg10/dfffbg44/7g10/d7g23/7g19/ebfffffffbbfffffffeg",
  "23/efffefffffffeffeg12/affbfag12/affffaefffffffeg14/bbg122/bg17/afefff3fbg69/3fffff6fa",
  "g14/efffff7fffbfeff9fffffcg35/eg17/8g12/7g26/bfb3g16/9fff3fffff3fdg36/7fffff7ff3fd7g11",
  "/3ffffdbffffbfff7fb3g28/dff73g17/bffbfeg11/7g11/7fffbffafaeg10/cefffffff77fffff7fbffff",
  "fffff3g245/bffff7ffbfffffbff73ffff7g12/bg47/bfdg18/7ffffffff7ff7feg11/efffffeefffffff9",
  "g11/bbfeg11/eg20/dg11/cfffff9g27/bffbf7fffbg26/bfbg14/efffffffff7ffffffffbg28/effaffff",
  "fffffbff3g20/2g20/bffeffeffffdg12/efffffbff2fbeg10/dfffffbag10/bfffffffff3ffbg10/9bfff",
  "ffffeag50/bffbf9g11/efffffcfffffffffefag23/dfffff9g21/bffbg10/d7f7g30/3fdbffffdbf73ff7",
  "ff7g13/bbg20/6g23/effefffff7g11/6fffff2ff6g11/3ff3g11/7ff6ff3ffffffff7ffff"]

/-- Packed bitset 79 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask79 : Nat := sunMask% [
  "fbg35/bg29/7fffff7g26/7g14/bg200/7ffffffffeff6g11/7g17/6ffbg14/bg11/effffffffeffefffff",
  "eg20/effaffbffeffbffffffffbfffffag11/bg37/6fffeg17/efffffffeg11/6fffag17/bfffffff7g65/",
  "7fff7fffff7g62/7ff7g13/efffbfffffffeg17/efffeg17/efefffbg17/bfffffeg23/bg23/bfffff6g11",
  "/ag13/6g21/eg11/3g29/ag17/bg23/ag13/7fffffffffeg13/7fffffffffag13/eg18/bg17/ag17/bffff",
  "feg20/6fffff3fffff6g11/6fffffag26/bg17/ag23/eg71/afffffbffbg35/bg38/bfffffbffbg17/bfff",
  "fffffbfffffbg23/bg47/7g41/affffffffbg32/bffbg32/bg11/bffffffffbg20/bffbffbffbg14/bffbf",
  "ffff7g17/7g17/7g11/7ffbg20/7g25/7g11/ebg22/6fff6fffffff6fffffffff7f7fff2ffbffff77fffff",
  "fff2fffffefffff7fefff7ffffffff7ff3g20/bg47/7g53/bg10/effffffaffff63g11/effff7g53/7ffff",
  "ff6g17/bg113/bfffffbg17/bfffff3g20/7fffff7g11/7fffff7ff3ff7ffbffffffff3fffffbffffffff7",
  "ff3g14/bg17/bffbg14/bffbf7g11/7g18/bg14/bfffffff7ffffff7g11/ag128/bg23/eg11/ag29/bg17/",
  "bfffffeg23/bffbffff7g17/7g12/bg47/bg20/7g11/7g13/efffffeeffffeg15/bfeeffefffffffefffff",
  "ffffeg23/bg32/bffbf7fffffeg24/bg16/efffffffff7ffffffffbff7f7bg14/bfffffffeg15/7g20/eg1",
  "7/effaffeffeg17/eff6ffbg14/6ffffffffaffffffffeg11/2g22/efffbg31/eg119/7g12/7fffffbffff",
  "f7fffff3ffbfffffbf7fffffffffbg11/bg20/efffff7ffeg14/eff6g17/6ff6ff2ff7g11/bff3g11/7ff6",
  "ff7ffffffff6ffef"]

/-- Packed bitset 80 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask80 : Nat := sunMask% [
  "g240/abffbffffdbg13/affcg18/7fbfffbfbbfffffeffefbffeffbfff7febfdfffafc3feffcffbfff7g14",
  "/bff3ffbfffffffbffffffbg11/eg17/effffbbffbfeg12/bffbffeffbfbffffffbfffffag25/effffffff",
  "bbffffffff2ffaf2g29/affefffeffef6efbafa6ffef73fbfffbffbffffbef33fbg18/bfeffffffffdffff",
  "ffff66feeg16/dff6effefffffffeffeffffffffeffeg11/dffffffeg13/effefffffffff7g10/3fffbf6f",
  "f8bfffffffeg17/6fffeg17/6f3ffb3fafffff6ffdfff7fd2f6ffcef3fff7ff7g16/eg11/bff8ff3ffffff",
  "ffceg10/dffffffffbfffff2fffffffffef2fff2ffffa6g10/c3feffag23/bbfafffff3ff9bf3fffbfefff",
  "effffdg20/bffbbfbfffffffffefffffbg16/dbf7fffbffffbg17/bbffbg13/efff2ff2g14/bfbfffeffff",
  "fbfb3ff3fffffeff6ffffefff2fb6g10/e2fffffaffbfbfffffeg15/bg17/afeg21/eg13/eg11/afffffaf",
  "ffbfbg11/afffbfffffffefffffffffbfffffbffbg44/bfb3f7g18/7fd7ff3f9fff3ff3ffffffff7ff7ff7",
  "ff7ffffffffbfbffbbffff3ffbfffffffff2fffffbfcg11/9ffffffffbbffffbffefffeg10/b6fcff7ffdf",
  "ffafffffffdff33fbfffffefffffffffbffffffffbffffdffbff9ffffffffbff9fffffffffbf9ffffffffb",
  "fffffbg17/bffbfffffdfffbfdbffffbg21/bfbbffbffbf7fffff7ff9ff7bff2fffff6g13/7fff6fffffff",
  "fbffffffff6g10/d6ffbf9fffffdff7ffbaf7ffb7g19/abffbffffdbfbff9bfafffeg16/dffefffefbbffb",
  "fabfeffffffefbffbbffbf8ffeffbffffffafeffafffbfbffeg14/bbfbfffffbfffbffffdffbbfdbg44/7f",
  "bbg10/9fffffdfffffbbfb3g22/ebffffbffdff2ffcffffffff62f8fffffffffbf9ff7fffffbbfbff33fff",
  "ffeg19/bfff3fdffefffff73fffff6fefffffffff7g13/bfffff8fffefffffafag23/bfffbfeg15/af8fff",
  "ffdg15/bg17/bfbffbfffffbfffbfbff9fff7ffffb3fdg18/7fbfff3fb3ffffffff7fbffb3fb3fd7ffbf9f",
  "fffff3ffffdbfbffbfff7ff7g13/bbffff7fffff7ffdff33ffbfbaf8fffffffffbffff7effffbbfb3f23fe",
  "ffffffff37ff3faaf87f6ffbfffffcbf7ff9bf77ffffe6fefffffffffbfbg126/bg16/dfffff8eg22/bbg1",
  "1/efffffbffffcg12/bffffeeffffbfffffeg12/bfffffff7ffffffffdff77fdff7fff7g26/7g22/7fffff",
  "fffdff7g15/7g11/7fbg11/aff9bfeefcffaff8g11/bffeg11/affffffeg11/efdfffffdfffffcfffff9ff",
  "fbg23/bffbf7fffbf6ffefffffefffffa7ffffffffbfbg14/ebfeg14/ebff7f6bfbfffbff3ffffffffbfb7",
  "feffe7ffffffffbff3g16/dff72fdag19/7effefbffbbfb7ffffffffefb6ffbg10/bfffffdff7ffbaff3g1",
  "7/3ffbg10/dffffffffeffefffffcg41/efffffdffeg11/effcg11/eg15/bffbffffdff3g24/bg14/7f33f",
  "fffffff7fb7fffff7ff7f77f9fff3fd3f7fffbf73ff7ff7g13/b3feg17/e6ffefaeffeg13/eeff6fbbffff",
  "bbfffffeff6ff6ff2fe6ffffeffffffbff3fffffffbfff7fe6ff7ffffffff7ffff"]

/-- Packed bitset 81 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask81 : Nat := sunMask% [
  "g316/7ffffffffeff7g11/7g17/7g17/bg11/eg17/eg23/bfffffeffbffffffffbfffffag49/eg29/effff",
  "fffffef6effafffffeff3fffffbffbfffffef73g137/7g16/efffbfffffffeg17/efffeg17/efffffbg17/",
  "afffffeg53/eg25/6fffffffffeg11/eg11/3g29/bg17/bfefffeg41/eg23/bg50/affeg14/bfffffeg20/",
  "6g11/6g11/2fffffag44/ag23/eg53/bg17/bg83/bfffffbffbg26/bg29/bg59/ag11/3g17/bg41/bg77/b",
  "ffbg20/bffbfffff7g35/7g11/7ffbg16/7fff7g37/efffeg19/efffefffffffeg33/affffffffbffffeg1",
  "5/bg20/bffbg44/7ffbg26/3g47/bg16/7g11/7g41/73g41/eg95/bg29/3g26/7g11/7fffff7fffff7ffbf",
  "fffffff3fffffbg11/7g19/7g15/bg19/7fffffffff7f7g21/7g11/bfffffff7fffffeg207/bg17/bg29/b",
  "fffffff7g71/7g27/7g11/7g13/efffffeeffffeg17/eg11/eg42/bg28/7g30/bg38/7f7bg38/7g20/effe",
  "g20/effeg17/eff6ffbg23/ag20/3g22/eg138/bg16/7g12/7g11/7fffff3ffbfffffbf73g20/bg20/effe",
  "ffeffeg14/eff6g17/6ff6ff2g14/bff3g11/7fffff7ffffffff7ffff"]

/-- Packed bitset 82 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask82 : Nat := sunMask% [
  "g249/dg71/dg47/bg47/eg23/bg62/3g41/6g11/7g17/7g32/dffffffff7g20/dff7g83/bfffffeff8g26/",
  "eg23/bg11/effdfffffdfffffcg41/cg11/dg11/dg35/ag11/cfffffag23/bffffffff3ff9ffbg14/dg59/",
  "dg11/bg17/bg17/eg89/eg35/eg35/eg17/afffffbg11/eg11/eg89/dfffffdg44/7g20/dg11/9g35/efff",
  "ffdg11/dff7ffbfffffeg23/dffbff9g11/9g11/9g35/bfffffdg11/bg23/bffffffff7g11/7g23/7g53/7",
  "g35/bfffffag23/eg23/bg11/eg23/eg98/9fffffdfffffbg38/effeffffffff7ffbg53/bg14/7ffffffff",
  "eg29/8g41/eg23/dg35/bg14/bff9ffffffffbffdg38/bffffffffdfffff9g11/dfffffbg26/7ffffffffd",
  "ff3g23/7g23/7ffffffffaff6ffbfffffcfffff9ff7fffffeffeg11/bg149/9g47/dg23/bg26/7ffffffff",
  "dff7ffdff7g53/7ffffffffdg44/efffffefffffbff9g14/eg32/dfffffdfffffcfffff9g32/7ffffffffe",
  "g11/bg50/6g23/effeg95/bfffffdfffffbg35/dffffffffeg56/dg17/cg11/eg23/dg71/9g35/bg122/"]

/-- Packed bitset 83 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask83 : Nat := sunMask% [
  "g504/bg41/6fffffefffff7g167/3fffff6g29/6g23/3fffffag23/7g71/bg83/3fffffeg707/7g11/7g23",
  "/7g53/7g35/bfffffbg227/bfffff3g35/bg47/7g167/bg23/bg17/bg59/7fffff7fffff3fffffbg17/7ff",
  "fffbg17/7fffffafffff6g17/7fffffeg263/7g11/7g59/7g53/bg11/bg101/7fffff7g65/7g419/efffff",
  "bg17/eg29/eg47/"]

/-- Packed bitset 84 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask84 : Nat := sunMask% [
  "g292/bg23/7g11/3g11/7g17/3g143/bfeg41/6fffafeg15/bfffffeg23/bg23/eg23/eg85/efffbffffff",
  "feg17/efffeg23/bfefffffefffffffffafefffeg53/eg37/efffafffff7g11/3feg27/bg17/bfefffeg29",
  "/bg17/bg17/bfffffbg47/ag29/7g23/7g11/2fffffag503/bg29/7g47/7g17/bf7fff7g35/bg35/bg65/b",
  "g71/bg145/7g195/7g17/7fffff7g11/7g37/7g15/bg19/7fffffffff3g13/7fff3fffff7fefffffffffbf",
  "ffffbf7fffffeg189/bg35/bg29/bfffffff7g21/7g49/7g27/7g11/7g127/7g71/7g21/7g17/7g23/eg23",
  "/efffffbg41/ag23/bg91/eg107/7fffffffffbfffffbg23/bg19/efffefefffeg17/6g23/2fefffffefff",
  "ffffff3g11/7fffff7g13/"]

/-- Packed bitset 85 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask85 : Nat := sunMask% [
  "g256/bffffffff6g26/bg14/7fffff7fffff7fffffeff3g11/7g17/2g14/affbg11/effffffffeffffffff",
  "eg20/effaffbffeffbffffffffafffffeg49/efffeg13/7fffeffbffffeg11/6effafe7ffeff3fffffbffb",
  "fffffef73g44/eg14/efffff7ff6fffff7g11/7g20/eg29/effeg17/bfffffffeg17/efffeg19/efffbfff",
  "ffffefffffffffafffffeg23/bg13/efffbfffffffefff6g23/3f6fffffffffef6fff2fffffeg11/2feg27",
  "/ag17/bfefffeg29/bf7fffffffffefffffag17/af7fffafffffffeg36/affag14/bfffffefffffbff7fff",
  "fffffeff6ff6fffff3ffeg11/2fffff2g44/ag23/eg41/ag11/bg17/ag56/bg26/bfffffbffbg26/bg17/a",
  "g11/bg11/eg11/bg11/eg11/7g11/2g11/3g17/ag41/bg35/bg23/bg17/bffbg20/bffbg56/bg14/bg43/e",
  "bffeg19/67ffefffffffefffffffffeffffffffbffff67ffffffffaf6ffffff3ffffeg15/bg20/bffbff7g",
  "17/7g23/7ffbg26/3g20/bg14/afffffbfffffag11/effff7ffffffbffff7ffffffeg34/73g35/bfffffaf",
  "ffffeg47/bg23/bg17/ag23/bfffff3g17/7ffffffff3g11/7fffff3ff3fffffbfffff7ff3fffff3g31/7f",
  "ffffffffbfffffbg19/7fffffffff3f7fffffffff7g11/efefffffffffaf7fffff7fffffefff7g26/eg11/",
  "effeg25/effffffeffefeffffffbffffebffffffffefefffeffbg20/ag53/bg17/bg17/bg29/bfffffff7g",
  "18/7ff7g49/7g11/7g15/7g11/7g13/effffffeffffeg17/efffefffffffeffffffeffefeeffag17/bffff",
  "ffffbg28/7g30/bg16/7fffffffff7ffffffffbffff7bg10/7fff7fffff7g17/7g20/effeg19/76ff6ffff",
  "fbf7fffffffffeff6ff2g14/6ffffffff2g20/aff3g13/eaffbffbg17/bg11/bffffeffffffeg10/ebffeg",
  "13/efffafffffffeg12/bffag13/ebg23/bg16/6g11/6g18/bffbf6fffbf7bffffeg15/bg14/efffffeffe",
  "ff6ffeg14/6ff6ffbg11/eff6ff6ff2ff7fffff3ffffffff7fffff3fffff7fffff7ffffffffeffaf"]

/-- Packed bitset 86 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask86 : Nat := sunMask% [
  "g307/7g11/7fffffeg47/eg23/eg29/eg11/bg106/7fffffeg23/7g185/eg23/eg65/eg41/6g11/6g23/eg",
  "47/eg83/eg36/ag17/bfffffefffffbg17/6g71/bg65/bg29/bg83/bfffffbg29/bg17/eg11/bg59/eg29/",
  "ag41/bg59/bg17/bg23/bg59/bg58/ebg22/eg11/eg23/77g10/effffffbffffeg42/7g41/7g29/3g35/ef",
  "ffffbfffffag11/eg16/7g41/73g41/ag77/bg17/ag23/bfffff3g53/bg142/eg30/eg40/eg11/eg12/bg1",
  "0/effffffbg167/7g136/eg11/eg12/eg29/bg28/7g30/bg125/eg41/eg29/ag16/eg41/eg35/eg11/eg29",
  "/eg41/6g11/6g23/efffff7fffffeg36/efffffeg17/efffffbg17/6g11/3g35/effff"]

/-- Packed bitset 87 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask87 : Nat := sunMask% [
  "g256/bffffffffeg26/bg32/eff3g11/7g17/2g17/bg11/effffffffeffffffffeg20/effaffffffffbfff",
  "fffffbfffffeg53/eg17/efffffffeg11/6fffafeg15/bfffffff7g69/7fffff7g11/7g71/bg25/efffeg2",
  "3/bg17/afffffeg23/bg17/bg11/eg25/6fffffffffef6fff2g17/2feg27/ag17/bfefffeg29/bg11/eg23",
  "/bg50/affag14/bfffffefffffbff7g11/6g23/6fffff2g44/ag23/eg53/bg17/ag56/bg26/bfffffbffbg",
  "26/bg29/bg23/bg35/eg11/bg17/ag41/bg77/bffbg20/bffbg56/bg14/bg43/ebffeg19/6fffefffffffe",
  "g23/77ffffffffafeffffff3ffffeg15/bg20/bffbg44/7ffbg26/3g20/bg20/bfffffag11/effff7fffff",
  "fbffff7g41/73g41/efffffeg71/bg17/ag23/bfffff3g26/3g11/7fffff3ffffffffbffffffff3fffff3g",
  "47/bg19/7fffffffff3f7fffffffff7g23/bfffffff7fffffefff7g185/bg17/bg17/bg29/bfffffff7g18",
  "/7ff7g77/7g11/7g13/eg29/efffefffffffefffffffffeffeffag17/bffffffffbg28/7g30/bg26/7g13/",
  "7bg14/7g23/7g20/effeg20/effefffffbg11/eff6ffbg14/6ffffffffag20/ag58/eg35/efffafffffffe",
  "g15/ag13/eg41/6g11/6g21/bfefffbf7fffffeg15/bg20/effeffeffeg14/eff6ffbg14/6ff6ff2g17/7g",
  "11/7fffff7ffffffffeffaf"]

/-- Packed bitset 88 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask88 : Nat := sunMask% [
  "g292/bg32/eff3g11/7g17/3g71/bffffffffbffffffffbg55/eg29/eg11/7fffbfeg15/bg167/bfffffff",
  "eg17/eg27/bg17/bg43/eg11/eg29/6g11/6fff3g17/3feg27/bg17/bfeg33/bg17/bg17/bfffffbg44/af",
  "fbg14/bfffffefffffbff7ffffffffeff7g23/3fffffbg44/ag77/bg17/ag149/bg23/bg11/eg23/ag29/a",
  "g41/bg77/bffbg20/bg59/bg14/bg44/bg22/7g35/77g17/bg20/bg20/bffbg44/7ffbg26/3g47/bg16/7f",
  "fffffbffff7g41/73g41/efffffeg71/bg17/ag29/3g26/7g17/7ffffffffbg46/7g15/bg19/7fffffffff",
  "3f7fffffffff7g23/bfffffff7fffffefff7g185/bg35/bg29/bg29/7g77/7g11/7g13/effffffeffffeg1",
  "7/eg11/eg12/effbg17/bffffffffbg28/7g30/bg40/7bg20/7g17/7g20/eg22/7effffffffbf7g12/6ffb",
  "g23/bg20/affbg91/eg11/eg29/eg24/bg16/6g11/6g18/bffbfefffbf7bffffeg15/bg20/efffffeg17/e",
  "ff7ffbg11/eff7ff6ff3g17/7g11/7fffff7ffffffffeffbf"]

/-- Packed bitset 89 in the quad geo6r01pos y certificate. -/
noncomputable def certificateQuadGeo6R01PosYMask89 : Nat := sunMask% [
  "g325/eg71/eg41/bg94/eg17/eg84/eg214/eg41/6g11/6g71/eg120/ag17/bfffffefffffbg11/efffff6",
  "g71/ag65/eg11/bg17/ag83/bfffffbg29/bg29/bg23/bg11/eg23/eg29/ag41/bg59/bg17/bg23/bg59/b",
  "g59/bg58/77g17/bg41/bg47/7g29/3g41/bfffffbg23/bffff7g41/73g41/efffffeg71/bg17/ag23/bff",
  "fff3g53/bg142/eg42/eg35/effffeg12/bg17/bg167/7g148/eg12/eg29/bg28/7g30/bg16/7g84/eg23/",
  "eg23/7g17/6g29/ag16/eg41/eg17/eg29/eg29/eg41/6g11/6g35/eg36/efffffeg17/efffffbg11/efff",
  "ff6g47/effff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R01PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R01PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R01PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R01PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R01PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R01PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R01PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R01PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R01PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R01PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R01PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R01PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R01PosYMask12
private noncomputable def m12c0 : Nat := certificateQuadGeo6R01PosYMask13
private noncomputable def m13 : Nat := certificateQuadGeo6R01PosYMask14
private noncomputable def m14 : Nat := certificateQuadGeo6R01PosYMask15
private noncomputable def m15 : Nat := certificateQuadGeo6R01PosYMask16
private noncomputable def m16 : Nat := certificateQuadGeo6R01PosYMask17
private noncomputable def m17 : Nat := certificateQuadGeo6R01PosYMask18
private noncomputable def m18 : Nat := certificateQuadGeo6R01PosYMask19
private noncomputable def m19 : Nat := certificateQuadGeo6R01PosYMask20
private noncomputable def m20 : Nat := certificateQuadGeo6R01PosYMask21
private noncomputable def m21 : Nat := certificateQuadGeo6R01PosYMask22
private noncomputable def m22 : Nat := certificateQuadGeo6R01PosYMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo6R01PosYMask24
private noncomputable def m23 : Nat := certificateQuadGeo6R01PosYMask25
private noncomputable def m24 : Nat := certificateQuadGeo6R01PosYMask26
private noncomputable def m25 : Nat := certificateQuadGeo6R01PosYMask27
private noncomputable def m26 : Nat := certificateQuadGeo6R01PosYMask28
private noncomputable def m27 : Nat := certificateQuadGeo6R01PosYMask29
private noncomputable def m28 : Nat := certificateQuadGeo6R01PosYMask30
private noncomputable def m29 : Nat := certificateQuadGeo6R01PosYMask31
private noncomputable def m30 : Nat := certificateQuadGeo6R01PosYMask32
private noncomputable def m31 : Nat := certificateQuadGeo6R01PosYMask33
private noncomputable def m32 : Nat := certificateQuadGeo6R01PosYMask34
private noncomputable def m33 : Nat := certificateQuadGeo6R01PosYMask35
private noncomputable def m34 : Nat := certificateQuadGeo6R01PosYMask36
private noncomputable def m35 : Nat := certificateQuadGeo6R01PosYMask37
private noncomputable def m36 : Nat := certificateQuadGeo6R01PosYMask38
private noncomputable def m37 : Nat := certificateQuadGeo6R01PosYMask39
private noncomputable def m38 : Nat := certificateQuadGeo6R01PosYMask40
private noncomputable def m39 : Nat := certificateQuadGeo6R01PosYMask41
private noncomputable def m40 : Nat := certificateQuadGeo6R01PosYMask42
private noncomputable def m41 : Nat := certificateQuadGeo6R01PosYMask43
private noncomputable def m42 : Nat := certificateQuadGeo6R01PosYMask44
private noncomputable def m43 : Nat := certificateQuadGeo6R01PosYMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo6R01PosYMask46
private noncomputable def m44 : Nat := certificateQuadGeo6R01PosYMask47
private noncomputable def m45 : Nat := certificateQuadGeo6R01PosYMask48
private noncomputable def m46 : Nat := certificateQuadGeo6R01PosYMask49
private noncomputable def m47 : Nat := certificateQuadGeo6R01PosYMask50
private noncomputable def m48 : Nat := certificateQuadGeo6R01PosYMask51
private noncomputable def m49 : Nat := certificateQuadGeo6R01PosYMask52
private noncomputable def m50 : Nat := certificateQuadGeo6R01PosYMask53
private noncomputable def m51 : Nat := certificateQuadGeo6R01PosYMask54
private noncomputable def m52 : Nat := certificateQuadGeo6R01PosYMask55
private noncomputable def m53 : Nat := certificateQuadGeo6R01PosYMask56
private noncomputable def m54 : Nat := certificateQuadGeo6R01PosYMask57
private noncomputable def m55 : Nat := certificateQuadGeo6R01PosYMask58
private noncomputable def m56 : Nat := certificateQuadGeo6R01PosYMask59
private noncomputable def m57 : Nat := certificateQuadGeo6R01PosYMask60
private noncomputable def m58 : Nat := certificateQuadGeo6R01PosYMask61
private noncomputable def m59 : Nat := certificateQuadGeo6R01PosYMask62
private noncomputable def m60 : Nat := certificateQuadGeo6R01PosYMask63
private noncomputable def m61 : Nat := certificateQuadGeo6R01PosYMask64
private noncomputable def m62 : Nat := certificateQuadGeo6R01PosYMask65
private noncomputable def m63 : Nat := certificateQuadGeo6R01PosYMask66
private noncomputable def m64 : Nat := certificateQuadGeo6R01PosYMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo6R01PosYMask68
private noncomputable def m65 : Nat := certificateQuadGeo6R01PosYMask69
private noncomputable def m66 : Nat := certificateQuadGeo6R01PosYMask70
private noncomputable def m67 : Nat := certificateQuadGeo6R01PosYMask71
private noncomputable def m68 : Nat := certificateQuadGeo6R01PosYMask72
private noncomputable def m69 : Nat := certificateQuadGeo6R01PosYMask73
private noncomputable def m70 : Nat := certificateQuadGeo6R01PosYMask74
private noncomputable def m70c0 : Nat := certificateQuadGeo6R01PosYMask75
private noncomputable def m71 : Nat := certificateQuadGeo6R01PosYMask76
private noncomputable def m72 : Nat := certificateQuadGeo6R01PosYMask77
private noncomputable def m73 : Nat := certificateQuadGeo6R01PosYMask78
private noncomputable def m74 : Nat := certificateQuadGeo6R01PosYMask79
private noncomputable def m75 : Nat := certificateQuadGeo6R01PosYMask80
private noncomputable def m76 : Nat := certificateQuadGeo6R01PosYMask81
private noncomputable def m77 : Nat := certificateQuadGeo6R01PosYMask82
private noncomputable def m78 : Nat := certificateQuadGeo6R01PosYMask83
private noncomputable def m79 : Nat := certificateQuadGeo6R01PosYMask84
private noncomputable def m80 : Nat := certificateQuadGeo6R01PosYMask85
private noncomputable def m81 : Nat := certificateQuadGeo6R01PosYMask86
private noncomputable def m82 : Nat := certificateQuadGeo6R01PosYMask87
private noncomputable def m83 : Nat := certificateQuadGeo6R01PosYMask88
private noncomputable def m84 : Nat := certificateQuadGeo6R01PosYMask89

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54779, 82025, 34151, 50197, 75582, 83084, 100633, 27788, 235477, 214818, 219412, 9234, 224837,
    30003, 75692, 82216, 34766, 50749, 27682, 267, 219469, 85431, 63331, 38310, 251508, 23093,
    88423, 55331, 134857, 63536, 170090, 91591, 80454, 261771, 75961, 250774, 145375, 117794,
    63426, 22879, 55184, 80363, 173116, 219489, 27834, 102392, 196958, 267312, 31224, 267329,
    215185, 145709, 230642, 185181, 240809, 131630, 98600, 76616, 80418, 175460, 1463, 64206,
    55765, 87097, 196361, 111914, 11000, 219665, 243039, 28449, 144703, 224954, 155492, 134885,
    224315, 136198, 136960, 31300, 10455, 111504, 190043, 85557, 153735, 170506, 28754, 219652,
    112106, 50971, 240192, 31515, 50330, 173162, 49563, 64273, 28142, 33878, 100342, 231042,
    55368, 251593, 171004, 127415, 219594, 10628, 32166, 1615, 160499, 56018, 80802, 127393,
    10166, 215147, 37608, 219706, 215162, 104442, 135059, 27883, 1417, 23348, 53032, 109740,
    219638, 81059, 104509, 132208, 236562, 54071, 23637, 251522, 262137, 171150, 147459, 143132,
    261411, 215321, 2528, 144246, 53335, 145914, 98710, 57086, 172881, 11887, 24530, 252767,
    160553, 165152, 197003, 209989, 219983, 51396, 104825, 207062, 101479, 219999, 162388, 220008,
    243283, 12157, 30360, 219768, 91031, 127768, 267347, 144884, 234901, 24402, 92729, 166733,
    267373, 176770, 114401, 11239, 39304, 2736, 78296, 66752, 267386, 211032, 223656, 98929, 3628,
    267398, 247222, 101282, 112714, 93178, 132508, 101355, 32473, 177092, 156612, 165813, 113902,
    123141, 165858, 13923, 176701, 81023, 216103, 28788, 219945, 190094, 48503, 160955, 11479,
    41503, 24329, 196270, 65267, 39181, 185225, 143180, 92712, 249466, 235990, 133653, 131912,
    12298, 267412, 249080, 2009, 91967, 236584, 155199, 163475, 25259, 103542, 138018, 50663,
    3486, 37906, 267428, 219816, 134631, 163497, 191668, 51799, 93647, 87189, 109777, 183611,
    247160, 118059, 129617, 175699, 104004, 65611, 122022, 105907, 200351, 267453, 122032, 267471,
    190250, 115084, 76744, 131402, 203690, 66090, 185974, 177283, 12623, 137843, 257857, 267476,
    235067, 155113, 2768, 14495, 191917, 15385, 215812, 14590, 267501, 110139, 58320, 57358,
    92408, 105426, 235544, 113875, 98990, 77592, 54121, 115256, 58874, 198278, 37437, 58948,
    106286, 166860, 267508, 42603, 138937, 4662, 77634, 221496, 36442, 175612, 43638, 66305,
    143409, 28678, 35017, 14985, 248799, 25867, 172739, 12843, 105706, 251090, 102995, 201019,
    90420, 54680, 43029, 14109, 54194, 99068, 118156, 58682, 112509, 57616, 11182, 119072, 36139,
    51386, 99972, 114292, 215285, 11562, 67616, 220060, 215463, 120987, 267528, 219804, 183597,
    161641, 152004, 65445, 11296, 112211, 13128, 12558, 112544, 176836, 267536, 192247, 226983,
    128263, 13311, 267562, 230050, 42456, 66126, 191383, 92345, 106100, 51956, 93093, 58277,
    138189, 267577, 93126, 148257, 110126, 106155, 224882, 267591, 3790, 207465, 266952, 220188,
    267602, 87537, 216029, 135050, 267630, 209139, 58490, 58973, 49713, 267636, 210856, 93940,
    148090, 257905, 58550, 78638, 220321, 28662, 81007, 101381, 112918, 35024, 12868, 192064,
    224387, 4255, 15106, 165095, 185816, 135345, 132197, 24987, 128657, 220393, 159369, 80654,
    155687, 81149, 85930, 12369, 249089, 136735, 105989, 247185, 13182, 267648, 58087, 14352,
    106063, 34924, 226884, 92360, 190293, 42509, 215998, 166310, 184250, 112726, 106238, 219827,
    58505, 48799, 165693, 105514, 170912, 78663, 147728, 43722, 84391, 39668, 216138, 185421,
    58641, 267665]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [267692, 177844, 235173, 267704, 4932, 267713, 267740, 186350, 107058, 267759, 267769, 34049,
    156953, 202758, 267781, 202771, 36541, 236914, 267795, 241796, 156998, 189244, 267810, 37766,
    267837, 118534, 82777, 49024, 267852, 267856, 267877, 84473, 206489, 183951, 267896, 44147,
    69883, 116252, 116319, 116379, 70048, 267916, 267922, 216740, 16638, 267946, 267967, 267974,
    90656, 167445, 267997, 208150, 266453, 195684, 26149, 241027, 209548, 111412, 149229, 268004,
    268030, 79068, 99830, 167712, 160015, 268036, 268061, 220600, 214164, 216964, 182248, 251261,
    53618, 247819, 268079, 247850, 190570, 220612, 186747, 123337, 254092, 217043, 240595, 268094,
    182266, 217090, 268109, 268113, 29502, 17471, 268131, 241839, 135424, 268159, 123486, 95246,
    268172, 268188, 268202, 268213, 186959, 178824, 71332, 268228, 268252, 71344, 208445, 268269,
    268282, 103679, 268301, 268305, 268323, 268349, 145413, 211228, 220629, 193422, 261048, 6585,
    220641, 6597, 268360, 268381, 268399, 193465, 268413, 17680, 233722, 222987, 268430, 268434,
    155425, 59978, 86534, 268459, 268474, 268495, 72035, 81837, 95620, 189509, 172070, 172097,
    189530, 72063, 179053, 18082, 140612, 220842, 220854, 195802, 220866, 268502, 95674, 187160,
    217667, 193889, 268520, 268533, 242742, 18146, 95743, 99328, 268547, 158044, 264301, 72394,
    191466, 268574, 95823, 163009, 217741, 268584, 248049, 245150, 46002, 254546, 268597, 268621,
    268625, 268649, 193960, 268660, 268684, 268697, 268712, 262608, 145236, 268724, 194007,
    268750, 79492, 268756, 268775, 194031, 124557, 268795, 198822, 72583, 268811, 195852, 233894,
    124675, 268822, 124714, 268837, 124721, 248144, 268853, 155161, 268868, 140964, 136369,
    183440, 268892, 233969, 233995, 184063, 60492, 150423, 268910, 268926, 268929, 268954, 72767,
    268969, 268980, 269006, 234051, 46308, 79593, 269012, 269026, 269055, 230288, 269062, 269079,
    269094, 146566, 269118, 18879, 96451, 269130, 269145, 269163, 198961, 269174, 269195, 72993,
    61062, 269205, 36839, 96489, 269222, 240677, 130704, 269237, 73373, 187596, 90837, 269258,
    52357, 141512, 37529, 269273, 269293, 47012, 143781, 269310, 19826, 269314, 187668, 245892,
    125768, 269338, 269349, 269373, 269379, 20019, 141695, 269396, 269411, 269437, 269447, 269469,
    234369, 20302, 269485, 264756, 223189, 269502, 218678, 62109, 218692, 213974, 218722, 269508,
    260259, 269520, 130878, 269549, 191136, 269557, 260346, 108106, 269583, 269588, 269600,
    213315, 62372, 269624, 269639, 202045, 197515, 269663, 246412, 21084, 269672, 269692, 269702,
    74526, 172483, 175135, 269718, 269731, 47596, 269755, 108740, 269775, 269777, 109084, 40193,
    221237, 75000, 196143, 142629, 210724, 200007, 241956, 219241, 202107, 219262, 117595, 27320,
    109191, 221307, 269804, 219282, 269821, 269839, 175234, 98136, 169843, 269853, 62851, 269870,
    196182, 269882, 221334, 269893, 269916, 109367, 221752, 133573, 62959, 269932, 176263, 195224,
    234811, 98333, 29804, 102186, 221405, 221433]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22264, 26, 52900, 52518, 40257, 27447, 27589, 214795, 60, 48238, 48195, 91433, 134126, 9205,
    219439, 80349, 27649, 214848, 423, 91504, 54970, 37855, 131662, 9331, 206056, 27953, 104158,
    9489, 31105, 82051, 55103, 52731, 48317, 164364, 240, 104109, 146654, 9534, 152865, 54846,
    86262, 188627, 170178, 63759, 219513, 50712, 127122, 50874, 154030, 215063, 219526, 109532,
    41275, 219548, 64337, 75671, 214870, 55024, 111536, 383, 206003, 55384, 91713, 23425, 31402,
    54945, 55611, 219626, 104404, 50299, 191282, 214981, 127992, 88678, 120248, 127537, 41117,
    56038, 101236, 92836, 53410, 32398, 128395, 215868, 13779, 215599, 55599, 76752, 104921,
    51662, 88867, 51280, 100810, 2130, 89319, 170988, 120587, 55752, 1239, 64171, 55657, 64521,
    23133, 170389, 82232, 56176, 41559, 35932, 28866, 91948, 220025, 1949, 163318, 11620, 251756,
    137820, 165567, 211333, 90248, 166826, 216044, 225026, 215566, 13575, 220211, 39628, 156395,
    171591, 114837, 105719, 114925, 102776, 92493, 165897, 159314, 89916, 80756, 120593, 1666,
    154158, 10269, 48457, 55993, 131771, 1085, 1263, 160532, 31330, 215090, 23914, 219575, 23277,
    197799, 92024, 92519, 144475, 64855, 238173, 105088, 89712, 219960, 238272, 183032, 64895,
    215395, 147057, 101004, 39159, 215632, 166059, 207379, 78056, 215970, 155572, 224854, 195414,
    83652, 221968, 221590, 220109, 165448, 190214, 29048, 131973, 128173, 38694, 269936, 12502,
    260882, 138579, 13523, 41802, 209337, 175762, 48779, 207484, 202694, 41853, 3961, 112801,
    156277, 166893, 93241, 123060, 25822, 24767, 29296, 200948, 143264, 122643, 215943, 42970,
    225192, 24148, 136322, 190057, 68423, 58589, 43023, 91156, 88580, 68897, 216448, 212087,
    221885, 269963, 269973, 53554, 220491, 216781, 220528, 167628, 107616, 216906, 269986, 162030,
    220583, 270004, 149417, 220676, 217208, 221997, 6952, 220731, 217343, 270017, 212684, 72019,
    270035, 221685, 88650, 217527, 172121, 217543, 220887, 220911, 179103, 221704, 220916, 217693,
    270060, 212738, 97810, 218915, 270078, 33418, 270081, 119670, 262514, 262938, 98042, 209968,
    221263, 221291, 221322, 240137, 98120, 142855, 219307, 109333, 219327, 136091, 221386, 219332]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [75385, 48190, 34211, 127, 63374, 22527, 22590, 52556, 54848, 100684, 75609, 49484, 27949,
    75983, 221465, 50781, 75620, 40415, 88451, 76157, 200424, 29858, 87372, 54044, 10469, 181463,
    65175, 3350, 170576, 215684, 188717, 215366, 127828, 29101, 67327, 221630, 110308, 114950,
    220521, 221670, 217566, 270101, 221743, 109266, 211287, 229899, 221372]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [219398, 48190, 34211, 22526, 37272, 209083, 63374, 22590, 270126, 82154, 91401, 211762, 48327,
    109684, 75983, 75609, 75620, 49484, 10150, 88451, 181463, 132446, 200424, 13775, 270132,
    164701, 87372, 54044, 114342, 100949, 10469, 41252, 64750, 170518, 270145, 1763, 100276,
    65175, 65186, 102865, 65390, 162528, 215684, 99736, 188717, 42299, 215366, 127828, 87322,
    28639, 270166, 67327, 110308, 106793, 221670, 113311, 204546, 220690, 270178, 26384, 217566,
    173050, 270101, 229899, 221368]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [37272, 48190, 34211, 63374, 48160, 40872, 50802, 270126, 270204, 100684, 52556, 48327, 75609,
    27949, 75983, 29858, 10150, 164701, 1161, 41252, 83388, 253400, 132446, 200424, 270132, 10544,
    87372, 10469, 23447, 1763, 65175, 65186, 170590, 127714, 102879, 215684, 99736, 136698, 92254,
    127828, 91093, 171351, 270208, 28639, 221630, 270230, 53534, 221670, 113311, 218939, 209966,
    109266, 229899, 230613]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75385, 48186, 127, 40872, 63374, 22527, 52556, 27819, 75609, 100684, 76851, 164319, 50802,
    27949, 221465, 75620, 40415, 88451, 67327, 155273, 76327, 1193, 181463, 65175, 170590, 99736,
    39323, 29101, 170928, 14965, 221630, 220521, 32792, 221670, 152382, 217566, 270252, 221743,
    270257, 109266, 229899, 221372]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26, 52518, 246887, 40257, 37272, 214795, 60, 27589, 54846, 219439, 127267, 164260, 27653, 9169,
    91401, 209083, 127122, 134126, 50852, 214870, 22717, 34211, 214848, 48317, 75671, 423, 91504,
    104158, 460, 9489, 27953, 100642, 31109, 86262, 221441, 129946, 111536, 131662, 369, 185069,
    109614, 103804, 109532, 164364, 214947, 9205, 75951, 131065, 9887, 472, 183239, 152865,
    200188, 63759, 160477, 219513, 75983, 50712, 9677, 270126, 215063, 91717, 76535, 109684,
    64337, 154030, 120248, 170518, 120363, 10944, 41242, 48327, 733, 173099, 55397, 120517, 23447,
    28104, 127142, 52558, 104921, 55993, 170389, 56176, 206003, 40348, 144749, 223558, 104316,
    277, 76752, 89319, 55611, 88678, 83625, 31402, 88867, 114342, 131771, 76268, 23294, 215129,
    91948, 220109, 55599, 89916, 51280, 41117, 101405, 28408, 23046, 10838, 41193, 55657, 64506,
    237112, 41252, 23277, 146968, 131758, 56786, 1949, 102865, 137684, 234981, 144349, 215366,
    127828, 165567, 251629, 215868, 220211, 215599, 234877, 100810, 10150, 56124, 98578, 1239,
    10469, 1085, 38757, 215098, 170380, 219960, 219748, 65175, 65186, 53266, 215427, 128004,
    77330, 220035, 270284, 99736, 136231, 136698, 42299, 136705, 270299, 186207, 66770, 93701,
    207166, 68497, 39498, 93106, 240401, 148276, 103628, 185772, 93156, 138573, 68542, 112689,
    145978, 58399, 32390, 90248, 216044, 132446, 175762, 215566, 13575, 105642, 200424, 13775,
    270208, 32487, 39628, 156395, 230725, 24767, 270132, 114837, 67327, 92493, 87668, 118467,
    78810, 12969, 181639, 164701, 120593, 1666, 160937, 87372, 76038, 160532, 31330, 152029,
    219922, 1325, 92519, 34930, 111263, 64855, 105088, 35713, 183032, 1763, 164863, 100276,
    215417, 235974, 224331, 188752, 101004, 64937, 221961, 215684, 170683, 2036, 152729, 224867,
    76954, 56856, 11632, 53374, 220082, 224429, 190214, 29048, 215523, 57067, 135097, 222272,
    215340, 28303, 42309, 226391, 101236, 104741, 235010, 234940, 31967, 185697, 15354, 58201,
    223667, 215786, 213805, 14498, 128305, 184211, 51509, 102761, 131419, 232903, 211081, 32045,
    138579, 224095, 93842, 58473, 138247, 209337, 221846, 102257, 191726, 122361, 202694, 54173,
    37451, 3961, 37464, 156277, 93241, 68235, 123076, 34027, 28639, 25822, 270304, 183675, 200948,
    24813, 270321, 270349, 175477, 24846, 30280, 226694, 32542, 143404, 270166, 215943, 42970,
    42977, 105736, 270356, 106680, 165897, 58589, 67396, 224477, 43023, 12916, 191821, 202651,
    224494, 103023, 216448, 270368, 221885, 270397, 224523, 5272, 91202, 220491, 270413, 270430,
    242079, 270437, 227837, 113277, 270004, 216932, 174323, 116946, 32810, 221670, 94766, 270455,
    228027, 270469, 270480, 82877, 251336, 251349, 270498, 244836, 71177, 182343, 270512, 270533,
    6343, 123582, 270551, 270575, 270579, 270595, 197118, 270616, 270636, 270642, 209890, 190755,
    270660, 270676, 270701, 228293, 29536, 265557, 217343, 72019, 270712, 270035, 217527, 217543,
    270730, 270746, 270764, 30675, 217618, 220887, 221704, 220916, 217689, 26587, 140750, 270782,
    26631, 7680, 143723, 270796, 60222, 270800, 248258, 235369, 18816, 270816, 270837, 270849,
    62395, 218777, 218806, 262889, 40061, 74208, 20754, 270873, 270880, 111435, 218915, 108554,
    218939, 209966, 270909, 202082, 262938, 248561, 189911, 246663, 98042, 221263, 109333, 126774,
    133540, 75271, 221386, 118844, 219328, 270922, 270937, 230613, 98380]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22264, 47, 52900, 83115, 27447, 153144, 9331, 49586, 48195, 52735, 22590, 22526, 80349, 37855,
    54970, 55103, 41275, 214803, 146654, 211762, 75620, 49484, 55024, 214981, 215051, 82154,
    54945, 127537, 85893, 23967, 51662, 2130, 80756, 127992, 56038, 55889, 23914, 114149, 197799,
    144475, 121315, 11620, 188717, 92836, 13523, 166826, 25666, 207484, 102776, 114952, 106793,
    4756, 164085, 212087, 53554, 220583, 17088, 204546, 220676, 221997, 270178, 26384, 208920,
    109444]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22264, 75390, 47, 153144, 27447, 127029, 163219, 54873, 55103, 172720, 9346, 158871, 146654,
    22590, 29858, 75620, 52939, 214803, 214981, 80793, 22616, 104387, 23914, 76652, 49484, 51663,
    23362, 127984, 64521, 51744, 41542, 210079, 31727, 162528, 11216, 200197, 92836, 106793, 4756,
    99255, 217713, 230257, 237226]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [75390, 47, 153144, 127067, 54873, 232480, 40945, 127029, 232081, 54882, 80349, 50802, 163219,
    9331, 214905, 82051, 10765, 172720, 137273, 232549, 54947, 29858, 55024, 80793, 10442, 162703,
    135198, 82154, 22616, 76652, 83481, 1927, 162528, 237133, 222578, 148008, 246940, 51663,
    10544, 164715, 219575, 145533, 114149, 88970, 51744, 31727, 162523, 175649, 203859, 184232,
    131973, 3589, 207447, 4523, 270954, 235119, 66877, 226916, 32360, 88522, 231776, 98745,
    224910, 143507, 270961, 237226, 245319, 270980, 270997, 223056, 8074, 271023, 102505]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22264, 52900, 27447, 48190, 91433, 48195, 127067, 127029, 9331, 37855, 50802, 206056, 52735,
    75609, 40872, 80349, 48238, 54970, 41275, 232081, 158871, 80793, 82051, 104404, 54945, 146654,
    49484, 214981, 127537, 219626, 191282, 2130, 170988, 10544, 85893, 82232, 11620, 13779, 29858,
    55024, 55103, 185201, 80756, 154158, 127992, 1161, 56038, 55889, 144475, 89957, 215395,
    155572, 166081, 195414, 221968, 131973, 92254, 251756, 128395, 253400, 13523, 171351, 166830,
    207484, 41853, 42878, 29296, 24771, 14152, 271028, 192738, 53554, 269986, 220583, 220676,
    259489, 88650, 220911, 271052]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [52900, 40257, 37272, 219439, 75609, 91433, 221441, 129946, 127267, 127067, 80349, 50802, 37855,
    40872, 9331, 158871, 28104, 27953, 34845, 232081, 91504, 127142, 232498, 214848, 109532,
    31109, 98461, 54970, 83156, 100652, 185069, 460, 27801, 82051, 48317, 151946, 222165, 27616,
    120008, 271057, 154030, 211021, 270126, 270204, 127537, 200188, 10442, 48327, 235951, 91866,
    235965, 127168, 271078, 10891, 91713, 55397, 86648, 369, 240147, 271103, 89916, 75884, 91660,
    22893, 41252, 887, 99610, 137273, 120363, 31362, 215118, 104921, 10544, 80793, 1085, 56038,
    183175, 31346, 237912, 31669, 113835, 120517, 64337, 29858, 55024, 51662, 170988, 41117,
    83347, 265752, 31402, 55599, 51280, 203231, 136919, 160532, 117883, 84084, 234877, 1161,
    10469, 144860, 152029, 80739, 160937, 55992, 41193, 247067, 64171, 219575, 41168, 136231,
    136698, 128152, 118943, 10269, 64487, 64028, 164719, 1325, 109899, 65126, 261839, 87168,
    271118, 83760, 166081, 133638, 271125, 220035, 190122, 65945, 271144, 191857, 224429, 104845,
    131973, 136705, 39332, 51894, 35969, 102937, 235010, 84184, 186207, 237133, 207166, 14574,
    251629, 131419, 98745, 131432, 253400, 13523, 262556, 166830, 58922, 252473, 32487, 156395,
    30517, 270132, 181822, 164701, 1666, 28386, 28435, 34930, 49673, 89957, 1763, 271162, 89652,
    1786, 78056, 34379, 28910, 155572, 66539, 247347, 77330, 102865, 221968, 234981, 2036, 172879,
    42160, 92156, 76954, 219790, 165403, 260804, 56934, 191843, 220082, 99736, 184232, 173487,
    28303, 49941, 92254, 251756, 138037, 222386, 271168, 181724, 238081, 176558, 66770, 207447,
    197019, 223667, 191373, 136751, 184221, 105350, 43461, 99776, 90179, 88522, 103628, 3720,
    113867, 102761, 271189, 148008, 58413, 87521, 33765, 138247, 101797, 175762, 271208, 106315,
    156277, 105642, 270208, 39628, 123076, 13779, 28625, 25822, 24771, 41946, 270166, 271223,
    132618, 128608, 271235, 271250, 3185, 28408, 10838, 271271, 11136, 2188, 137606, 155794,
    105088, 92582, 225069, 89978, 147008, 226270, 92615, 271286, 224331, 53103, 221961, 185514,
    251698, 31727, 42153, 224867, 31873, 81247, 271311, 13050, 40438, 131111, 53374, 247464,
    56610, 127820, 77432, 201639, 122013, 42390, 175724, 77466, 231456, 34980, 66062, 207408,
    138057, 92286, 226860, 185965, 138470, 176514, 101658, 67689, 106039, 85644, 243788, 31967,
    147911, 15352, 4443, 42478, 36320, 200242, 147606, 118227, 43818, 185772, 138573, 257890,
    138198, 271315, 66903, 230092, 39519, 68569, 250537, 93842, 132446, 41802, 66918, 41817,
    132464, 93228, 148055, 93924, 215895, 202530, 48584, 122361, 121722, 231811, 202694, 54173,
    41849, 37451, 3961, 3979, 68033, 28642, 200950, 270349, 13881, 247632, 132529, 263490, 87668,
    68322, 224477, 49966, 43023, 67516, 53534, 271341, 36511, 271347, 271366, 5022, 15839, 237387,
    271028, 211489, 69628, 271376, 221885, 271406, 271410, 192738, 195577, 271438, 271443, 224523,
    70071, 182110, 178285, 220528, 270430, 79049, 269986, 162878, 157152, 247767, 167740, 139867,
    162052, 160053, 94766, 107709, 259348, 5942, 190621, 32849, 271471, 271476, 128712, 95135,
    244776, 95137, 271497, 271519, 271520, 271539, 264161, 270469, 270480, 102011, 208341, 271563,
    271569, 249807, 271594, 270533, 270551, 271609, 270575, 270579, 270616, 209890, 190755,
    271621, 95463, 271638, 270660, 271658, 193491, 271677, 271690, 271702, 71646, 271720, 271734,
    271749, 270676, 59989, 233732, 29536, 271767, 217343, 271780, 265575, 259489, 154820]
private theorem eq12c0 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1) c12c0
  = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [88648, 271796, 217543, 271819, 220887, 220907, 221704, 140709, 217693, 26587, 271829, 95776,
    271851, 271860, 271883, 271892, 163905, 271919, 187537, 271933, 35166, 271948, 271961, 270980,
    235369, 60696, 270816, 271968, 260024, 271998, 218214, 272006, 272018, 272044, 272049, 272078,
    125818, 272089, 248857, 125837, 150991, 239596, 47185, 20051, 141941, 73992, 188062, 20489,
    272108, 270849, 218777, 272115, 272137, 143907, 270880, 205902, 271023, 199591, 272146,
    272174, 108554, 50098, 62655, 33418, 209952, 272183, 262515, 272195, 262938, 272220, 246663,
    272235, 201283, 109333, 126774, 188493, 117756, 270922, 230613, 63079, 272247, 188582]
private theorem eq12c450 : m12c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [22264, 26, 52518, 60, 27589, 48195, 9169, 34211, 134126, 98402, 242787, 131662, 63374, 31012,
    50712, 52731, 152865, 27649, 164364, 127122, 9489, 104150, 52556, 75983, 127029, 9677, 219513,
    170178, 99542, 215063, 41275, 34524, 223558, 86262, 206003, 214870, 9534, 111536, 120248,
    10150, 55611, 219626, 41242, 88678, 191282, 243102, 23447, 215599, 131771, 1263, 1271, 55657,
    170389, 82232, 23565, 89712, 226277, 269936, 165567, 32390, 171351, 13575, 200424, 270304,
    76752, 98576, 23382, 31330, 215090, 55846, 219922, 237112, 30057, 92519, 144475, 238173,
    219960, 35713, 98815, 137988, 64895, 215417, 215427, 127714, 236089, 195414, 146968, 1949,
    11620, 215684, 100313, 56807, 81293, 211333, 138579, 91093, 3876, 225026, 215566, 37464,
    93241, 183661, 24767, 29296, 238246, 25846, 221630, 106680, 270230, 14152, 215961, 84483,
    44120, 269973, 53554, 220491, 220583, 113311, 233602, 220676, 272267, 270701, 72019, 217527,
    72230, 272280, 97810, 221291, 118844, 219328, 98380]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 52518, 246887, 90896, 60, 27589, 9169, 54873, 91401, 37301, 34211, 22717, 164260, 27481,
    50852, 119874, 120, 131662, 54882, 75951, 50712, 214870, 152865, 164364, 27649, 131065,
    143055, 127122, 9489, 50236, 9555, 75983, 127029, 246940, 9677, 256859, 219513, 10150, 10765,
    10944, 55549, 215063, 109684, 206003, 83625, 202437, 99542, 76355, 88678, 223558, 215591, 277,
    200894, 89522, 101405, 114342, 55611, 91771, 41242, 131771, 65175, 226277, 127618, 195416,
    146968, 131758, 1949, 101236, 165567, 148276, 32390, 48748, 215868, 13775, 170856, 111536,
    56124, 185201, 120593, 87372, 1443, 31330, 1271, 64506, 202454, 237112, 76652, 30077, 23565,
    55558, 89712, 219960, 112344, 65186, 215417, 262266, 215427, 41571, 131804, 232401, 153324,
    215684, 2551, 120807, 56807, 31896, 83710, 230875, 232623, 121480, 42299, 127828, 234940,
    58201, 106073, 213805, 128305, 4523, 235119, 240401, 112697, 231776, 211081, 262590, 32045,
    138579, 224095, 209337, 29178, 148074, 13575, 37464, 42878, 24767, 183675, 42970, 42977,
    105736, 238257, 67396, 12969, 181639, 272295, 272304, 227338, 186911, 251336, 244836, 143578,
    197118, 249834, 193377, 272330, 233602, 228293, 72019, 270712, 270035, 72230, 140750, 271003,
    223056, 8068, 81889, 40061, 74208, 20754, 218915, 248561, 102505, 98380]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 9110, 90896, 34211, 37301, 22717, 248672, 242787, 54873, 50852, 30957, 164260, 246910,
    27481, 49460, 119874, 120, 33734, 131662, 131595, 9458, 152865, 9729, 143055, 50236, 113809,
    513, 55113, 75983, 9555, 54882, 80537, 9992, 83387, 55549, 127029, 40945, 164765, 155476,
    10765, 99542, 246940, 63911, 263241, 64671, 202437, 238257, 91771, 23362, 41242, 76355, 23561,
    226277, 200894, 31295, 38707, 136672, 114344, 219626, 131771, 55676, 82356, 202454, 91781,
    76652, 55558, 65038, 89712, 137988, 173373, 57727, 251148, 272348, 272358, 36288, 135246,
    262590, 260835, 173623, 92433, 25846, 221630, 92459, 214870, 111536, 159314, 83301, 10150,
    185201, 56195, 236698, 243067, 23673, 1443, 31330, 55657, 56176, 88951, 89929, 112344, 64895,
    54645, 215417, 152746, 232401, 131830, 176469, 195416, 146968, 176784, 11620, 43134, 197823,
    42216, 261639, 260756, 83710, 39323, 236014, 11971, 247557, 43315, 237199, 58271, 213805,
    4523, 13415, 236896, 138550, 210199, 112689, 32045, 197903, 121672, 29178, 42551, 68031,
    114599, 183661, 183675, 270321, 67304, 41952, 100015, 4862, 84427, 272381, 192684, 272295,
    154570, 272304, 266323, 110678, 174282, 272397, 157143, 248841, 272406, 272421, 272267, 72230,
    124267, 140750, 271003, 8068, 81889, 169097, 248406, 199432, 241554, 142306, 219018, 142819,
    98115, 272444, 246839, 102505]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26, 9110, 52518, 90896, 48195, 30957, 248672, 34211, 242787, 98402, 22527, 175, 131662, 33734,
    50712, 52731, 63360, 9458, 246910, 513, 188627, 9489, 50236, 9729, 119874, 127122, 30041,
    52556, 170178, 27949, 272451, 9555, 41136, 246940, 242982, 219513, 164765, 52792, 10560,
    215215, 10765, 214082, 100911, 34524, 243102, 51054, 23561, 232528, 136672, 1038, 114344,
    55611, 1172, 119521, 272465, 11406, 215063, 76752, 31295, 56195, 236698, 219626, 23382, 1441,
    56676, 136898, 1263, 55884, 30057, 37589, 82232, 155476, 154073, 64895, 173373, 251148,
    121480, 38869, 269936, 25657, 13575, 215591, 243398, 67304, 159314, 83301, 63927, 56174,
    55846, 91781, 188701, 1280, 170389, 104404, 65038, 88951, 89929, 64854, 161270, 137988, 41508,
    112344, 54645, 120782, 176469, 80901, 11620, 43134, 166764, 28532, 260756, 83710, 272348,
    43315, 36288, 233007, 58271, 251683, 213805, 13415, 102476, 210199, 161745, 177339, 138579,
    197903, 13553, 3876, 225026, 206460, 39522, 215566, 42551, 265396, 43537, 82660, 230725,
    29296, 272480, 78682, 221630, 100015, 4834, 14152, 272510, 272381, 272527, 272530, 171729,
    213841, 272304, 84483, 269973, 116851, 157143, 272406, 272267, 272556, 72019, 168192, 272573,
    270252, 96311, 199432, 188199, 20754, 97746, 255376, 272280, 266613, 272590, 231362, 221291,
    109266, 246839]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22264, 26, 75385, 52900, 52518, 91450, 91433, 22568, 242787, 75609, 48195, 31415, 48317, 9489,
    82051, 9331, 706, 50802, 63374, 54970, 52556, 27949, 37855, 80349, 98402, 50901, 188627,
    219513, 22527, 127122, 154030, 232528, 50712, 40872, 270126, 170178, 271103, 221465, 120367,
    104109, 369, 55024, 191282, 29858, 127992, 55599, 127537, 75884, 22893, 1038, 219626, 1161,
    82232, 13779, 215599, 243398, 120248, 28147, 55611, 23382, 10442, 56038, 188701, 1193, 23133,
    265340, 88951, 109899, 240349, 29101, 29116, 270208, 39628, 94007, 28642, 230725, 51626,
    247632, 192050, 78682, 221630, 92493, 165897, 136672, 10544, 28386, 10269, 48457, 23673,
    76327, 55752, 64028, 1239, 56174, 144850, 1263, 31330, 152019, 55846, 64171, 30057, 117883,
    37589, 1280, 170389, 104404, 92519, 111263, 238173, 154073, 105088, 49673, 98815, 1763,
    164863, 155647, 64895, 272465, 271162, 101004, 170590, 83760, 30225, 14193, 166095, 166110,
    171157, 133638, 120667, 271125, 11620, 100313, 88907, 99736, 173487, 121480, 105038, 105050,
    131973, 39323, 49941, 38869, 269936, 81473, 123165, 248729, 36472, 29296, 200948, 143264,
    270321, 201597, 170928, 114837, 243830, 177155, 177650, 225192, 106733, 102776, 270230, 87668,
    68404, 224477, 43019, 67516, 3185, 14152, 272601, 203477, 220491, 270409, 44483, 107616,
    269986, 272608, 272629, 220583, 178506, 272654, 272656, 139859, 272678, 270455, 259348, 72019,
    88648, 217527, 72068, 45749, 272695, 272708, 272729, 95684, 140709, 272738, 146245, 95776,
    212738, 270252, 246677, 272759, 221291, 109266, 272781, 142855, 126722, 188493, 272784, 62923,
    136091, 219328, 188582]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [102199, 100684, 153139, 40891, 30957, 40257, 60, 31012, 242674, 86262, 127, 146654, 27447,
    246940, 91535, 206056, 111536, 100772, 91713, 31402, 64337, 164319, 30041, 9534, 63420, 27616,
    80546, 63877, 41117, 1666, 55631, 160532, 82357, 83388, 197799, 80614, 265762, 219960, 221590,
    240819, 11406, 165567, 67327, 88580, 68897, 215961, 181039, 246663, 221743, 240137, 219307,
    109333, 246828]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [40257, 60, 242674, 219439, 54846, 86262, 27953, 31012, 206056, 219548, 100652, 127, 146654,
    27447, 111536, 91535, 64337, 27616, 31402, 91713, 9534, 76752, 51280, 265752, 270132, 271235,
    104921, 89916, 2130, 41117, 1666, 131771, 10469, 1085, 160532, 215090, 41252, 64521, 23294,
    88678, 197799, 92024, 219960, 41559, 207202, 195414, 56807, 135097, 165567, 93241, 42970,
    128608, 271250, 88580, 163664, 215961, 216781, 247767, 167740, 94766, 212674, 221685, 217543,
    157929, 271819, 220887, 221704, 246663, 221259, 109333, 246828]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [102199, 153139, 30957, 40257, 54878, 27616, 127, 100652, 146654, 246940, 91535, 91713, 34211,
    41168, 119521, 41136, 64337, 100772, 30041, 9534, 88676, 128152, 38006, 11406, 1002, 80546,
    91660, 41117, 1666, 236698, 1172, 1085, 41252, 197799, 3304, 32487, 118943, 270132, 114859,
    211434, 271235, 271250, 163664, 247754, 247767, 167740, 107709, 81789, 246663, 114024, 109333,
    117633]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [102199, 153139, 40891, 30957, 54878, 127, 100652, 146654, 246940, 175411, 100772, 164319,
    55631, 119521, 41136, 64337, 30041, 63420, 82357, 215129, 197799, 128152, 1002, 80546, 63877,
    155465, 236698, 1172, 241168, 112085, 23697, 41252, 88676, 265762, 219960, 238272, 48702,
    240819, 230876, 35965, 220157, 11406, 118943, 114859, 173622, 211434, 53257, 37477, 88580,
    163664, 247738, 247754, 247767, 167740, 44721, 81789, 181039, 248570, 246663, 240137, 117633,
    133591]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [75390, 27481, 120, 219439, 221441, 129946, 22402, 83084, 54873, 91401, 27788, 100656, 127267,
    235650, 31052, 127084, 219449, 34211, 127029, 214848, 27565, 119853, 54882, 40857, 224837,
    50739, 242, 99542, 22717, 27934, 158871, 214870, 28104, 127142, 100652, 75692, 246940, 75814,
    232498, 29858, 111536, 50852, 48284, 63283, 172720, 113809, 38331, 40945, 383, 53932, 27676,
    37254, 27801, 9992, 134065, 33602, 181298, 127334, 460, 31437, 120008, 86648, 155203, 63470,
    154030, 236756, 35289, 153538, 164339, 215033, 234824, 83261, 224315, 164656, 76038, 136917,
    50971, 50428, 162703, 120363, 89916, 56124, 104440, 185201, 76652, 885, 112106, 240801,
    131630, 32162, 55970, 85391, 184852, 41168, 31402, 91794, 145699, 235951, 272811, 237912,
    64337, 1443, 182997, 98486, 28386, 203231, 170994, 100827, 64487, 64028, 41193, 131771, 80793,
    31330, 37950, 206929, 690, 173085, 31515, 89522, 160534, 152029, 120274, 215118, 236698,
    91771, 23362, 41242, 175460, 219652, 28142, 103918, 101405, 164715, 231683, 32186, 215090,
    28726, 129562, 1085, 2149, 55657, 202454, 64697, 55765, 87372, 10455, 10983, 235675, 88951,
    89978, 272831, 162390, 243283, 12157, 215448, 127770, 162523, 99736, 236014, 262333, 34930,
    160555, 271271, 165187, 65625, 89479, 112344, 114364, 2272, 232663, 185873, 98824, 262266,
    166034, 101004, 39159, 56277, 89517, 209152, 219768, 102849, 92712, 154266, 249466, 261411,
    215321, 170662, 235990, 131830, 215684, 56816, 272835, 76954, 121390, 173409, 161631, 222519,
    53116, 219816, 40438, 51799, 272853, 12369, 224429, 86091, 57086, 135097, 230875, 197766,
    77418, 11911, 136705, 205668, 133672, 197744, 236779, 53410, 166288, 13128, 222386, 186207,
    66770, 234940, 232857, 4523, 92360, 138130, 231776, 148008, 98745, 135294, 272869, 148139,
    114683, 93993, 156395, 240857, 24846, 238257, 32087, 272889, 90373, 132618, 3187, 67581,
    89712, 196205, 89957, 92596, 210609, 173373, 215417, 247325, 221961, 127618, 91948, 103973,
    236855, 12298, 56796, 272910, 137680, 234981, 145914, 91967, 236584, 42160, 48527, 11632,
    271311, 120987, 2106, 65945, 166764, 162644, 53360, 40395, 136698, 184232, 11887, 39332,
    215366, 11971, 175724, 39354, 105975, 267536, 66062, 247503, 136735, 89689, 248953, 102707,
    77529, 66721, 200933, 14413, 237133, 147896, 147911, 58201, 272926, 3628, 186047, 128305,
    101274, 92379, 58277, 235119, 52592, 251629, 105350, 14590, 148257, 106153, 113867, 112697,
    57389, 54176, 68766, 110248, 257633, 78480, 148155, 106472, 195390, 263409, 101355, 270208,
    32487, 67200, 66305, 114811, 38126, 32542, 84351, 41946, 114836, 32559, 25867, 48906, 272934,
    4756, 29385, 272950, 132187, 224910, 103023, 272969, 64171, 235024, 53103, 28910, 83777,
    35940, 146968, 92156, 220060, 134183, 147131, 51261, 272989, 11216, 183611, 213781, 181539,
    105114, 176836, 122075, 58032, 66076, 111679, 12586, 105252, 90167, 176558, 189095, 207447,
    31967, 4426, 4443, 43346, 66126, 242130, 272993, 191375, 93755, 135246, 215812, 88522, 98990,
    68739, 207501, 123033, 13671, 14811, 232930, 128582, 273023, 34031, 115404, 42878, 94007,
    123125, 85706, 123161, 14915, 183675, 200950, 24813, 13890, 176677, 173623, 123257, 271223,
    42970, 86456, 105706, 177169, 166593, 34043, 251175, 206222, 144716, 2849, 253310, 28333,
    89822, 166439, 105607, 52091, 84310, 201582, 270341, 68312, 190166, 84391, 67499, 90435,
    224494, 273039, 262745, 32636, 161112, 100447, 192464, 273043, 159857, 235153]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [4862, 177810, 273061, 262798, 192607, 36559, 110454, 206122, 272381, 273073, 260976, 37766,
    235225, 273103, 273112, 44275, 273133, 273151, 273155, 273179, 273198, 273209, 107370, 212229,
    273222, 233365, 5587, 167346, 116625, 222862, 91202, 16663, 267946, 171906, 113200, 273245,
    273249, 273269, 101946, 270430, 273281, 273299, 273322, 209548, 242079, 216848, 107563,
    172957, 273330, 273357, 273375, 182195, 220574, 272612, 167697, 174307, 163762, 167730,
    273391, 273403, 79113, 273412, 5784, 273424, 273449, 32810, 160053, 216964, 273465, 272406,
    99253, 149555, 153502, 244698, 264136, 123416, 123437, 145628, 271539, 270469, 135424, 186911,
    251336, 259391, 251349, 273474, 268202, 273495, 268213, 271594, 204486, 123524, 238890,
    259431, 273515, 273534, 273539, 182369, 140228, 270616, 273565, 209890, 240905, 6427, 273569,
    187078, 273587, 273601, 259507, 123997, 233769, 273629, 217429, 236950, 167924, 149935,
    140405, 273637, 133887, 273663, 161472, 7245, 154820, 273676, 270712, 273683, 221685, 150039,
    228455, 273703, 273721, 157829, 152377, 152397, 157892, 273735, 140685, 242093, 273746,
    187160, 145156, 273775, 150218, 36758, 190001, 273790, 273794, 140750, 133901, 273823, 174603,
    46017, 270782, 72462, 273828, 72477, 273850, 217744, 237226, 261346, 84925, 7680, 84929,
    145236, 270796, 273859, 268724, 152422, 194031, 271851, 271860, 273883, 271883, 154848,
    187442, 187473, 187498, 273902, 273919, 60482, 104078, 273921, 124864, 187537, 235351, 273946,
    236038, 259915, 273956, 273977, 273988, 274002, 274021, 274045, 125119, 274056, 274076, 8074,
    245711, 274084, 130704, 274098, 19402, 46842, 146313, 218164, 239504, 239531, 84979, 218203,
    81936, 174857, 274114, 274136, 269245, 125588, 187619, 97014, 189703, 274149, 272078, 125708,
    182659, 152672, 40616, 125818, 248857, 125837, 150991, 205186, 151005, 269404, 141707, 158757,
    152692, 218444, 274172, 8809, 274185, 97235, 274197, 125967, 53792, 134568, 54747, 88122,
    8919, 61821, 237526, 236988, 218612, 206901, 274213, 225005, 180166, 146357, 199246, 274237,
    20302, 274249, 107832, 218676, 199308, 260259, 129048, 274264, 237036, 274273, 188099, 236501,
    260346, 249036, 213315, 230482, 74207, 218777, 262889, 274299, 274308, 237565, 274329, 205409,
    274339, 272115, 274361, 197192, 271023, 274381, 142384, 40142, 129834, 74717, 274391, 274408,
    237058, 117498, 274416, 136022, 136548, 180983, 237073, 237152, 237254, 248545, 40691, 200007,
    221266, 169692, 181155, 191243, 169707, 274439, 47919, 240087, 272444, 169836, 274459, 75176,
    98177, 117626, 126774, 109348, 182969, 274474, 85277, 274490, 62959, 210598, 102505, 230613,
    272247]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [47, 54779, 50197, 40257, 127020, 37276, 27589, 98424, 214835, 235477, 83132, 22856, 54805,
    153144, 232488, 27649, 22526, 75582, 34883, 52939, 75671, 50712, 37854, 98461, 219469, 34845,
    34798, 82154, 48317, 22616, 75709, 27616, 185069, 82216, 235957, 261771, 145375, 31224,
    257042, 214981, 214957, 160477, 131065, 574, 144749, 164260, 219489, 104387, 733, 98536,
    10944, 31356, 55412, 163219, 56174, 144860, 170518, 28449, 234880, 91866, 277, 64273, 23348,
    1239, 76469, 34828, 163410, 76535, 51280, 23294, 64742, 214029, 232549, 85559, 55397, 34452,
    89319, 37608, 28408, 98600, 247067, 64250, 40348, 35690, 112452, 104921, 48455, 80418, 53032,
    41252, 76817, 56176, 88970, 111263, 29048, 226772, 203690, 274502, 238294, 112652, 176864,
    235010, 43444, 128377, 92408, 103628, 235544, 222578, 138339, 224970, 77176, 41117, 127393,
    1666, 22893, 98578, 114342, 127428, 27883, 10838, 10469, 237112, 88688, 219725, 89939, 160608,
    183032, 215437, 41597, 210079, 234901, 83652, 209199, 144246, 2036, 38636, 183578, 87189,
    200197, 197420, 11239, 39304, 11401, 29115, 165567, 92851, 78246, 90127, 76744, 2736, 267386,
    93701, 66824, 51931, 223665, 191383, 270954, 51956, 235124, 236896, 138573, 131419, 112714,
    43722, 87668, 113908, 12916, 51663, 100810, 10150, 164701, 91679, 23046, 230675, 215162,
    76616, 23469, 160499, 1271, 219638, 23927, 81059, 11136, 64855, 197001, 164863, 51386, 65175,
    207062, 65186, 272464, 1786, 215285, 11542, 235974, 196270, 224331, 132208, 2347, 159194,
    91031, 247097, 77317, 166733, 226362, 102865, 2528, 175649, 170683, 152729, 224867, 30371,
    215478, 85930, 50663, 165391, 3486, 224400, 222538, 235682, 249089, 191842, 136231, 232027,
    121506, 42309, 166242, 101236, 104004, 77479, 115084, 66090, 115124, 147861, 181724, 137843,
    156132, 232629, 163587, 189110, 68497, 235080, 236304, 233007, 101719, 51509, 66877, 101282,
    148276, 185772, 113875, 90356, 224473, 226967, 77058, 67475, 14109, 165949, 198126, 211965,
    164085, 128657, 78810, 112509, 12969, 119612, 100102, 110412, 115769, 244039, 274517, 267692,
    274542, 190380, 202161, 5022, 236028, 94518, 244118, 216932, 274557, 274569, 227963, 264019,
    274591, 274592, 274619, 244836, 71190, 270575, 274629, 268269, 270961, 270636, 274654, 268323,
    190755, 150238, 217713, 230257, 274670, 268756, 103706, 124675, 233966, 163903, 233969,
    268924, 235574, 46308, 269026, 60717, 72819, 269062, 223056, 270816, 274687, 234132, 46386,
    234369, 223189, 74007, 274693, 108106, 270849, 180391, 40649, 235406, 62395, 74208, 239857,
    142164, 274708, 274722, 274742, 126706, 221752, 129348, 176263, 98380]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26, 9105, 246887, 60, 127122, 22353, 214803, 30003, 86262, 472, 22590, 55103, 9752, 109614,
    173099, 224954, 215213, 214795, 30972, 49484, 219513, 136679, 220109, 135198, 66752, 145978,
    76752, 23277, 114149, 78008, 127828, 78296, 103602, 32351, 222563, 105426, 93156, 181639,
    220612, 7568, 270880, 219332, 29804]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [90924, 235625, 22353, 164, 134806, 63106, 103389, 63381, 214803, 214795, 40787, 226067, 85430,
    181290, 10895, 214368, 209083, 235932, 9439, 235644, 49484, 224037, 55103, 158901, 183139,
    31446, 83557, 183888, 25577, 49460, 274752, 31807, 127546, 56013, 41327, 137272, 171051,
    215648, 112590, 145978, 56196, 136679, 136960, 234834, 54044, 41391, 117883, 114149, 222269,
    232646, 114314, 2298, 219999, 81164, 236679, 57012, 173787, 235768, 92240, 127828, 235707,
    25452, 115028, 147854, 138111, 135198, 185697, 39457, 93104, 226916, 105448, 84016, 12951,
    94440, 43908, 235188, 236914, 238847, 137048, 18327, 233835, 18337]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [90924, 22353, 164, 134806, 103389, 214803, 226067, 100778, 31196, 9439, 10895, 214368, 136150,
    235932, 232081, 75787, 56013, 112590, 49460, 366, 127546, 120432, 1417, 219706, 31669, 77300,
    232401, 226767, 181583, 66752, 37637, 237199, 3643, 84016, 131717, 136679, 234834, 10214,
    117883, 222269, 271162, 2302, 160572, 219999, 236562, 81164, 65762, 153324, 65776, 236875,
    173787, 235768, 232623, 24483, 114247, 92240, 235707, 25452, 115028, 13182, 138111, 230054,
    186234, 223656, 260775, 155113, 235096, 226916, 105426, 257890, 25045, 159700, 274770, 236914,
    274787, 274814, 268188, 143578, 274830, 18337, 246209, 20489]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [246887, 90924, 82025, 127122, 251508, 232081, 30003, 23093, 214368, 109614, 235932, 85431,
    86262, 183139, 80454, 240192, 224954, 173099, 49460, 31669, 236562, 232401, 183888, 25577,
    13311, 135198, 78296, 66752, 76752, 80739, 136960, 63911, 1417, 10442, 56013, 41327, 1615,
    28435, 23277, 215185, 219999, 271118, 78056, 155572, 77300, 185514, 251698, 153324, 1949,
    215463, 235043, 236679, 57012, 104845, 173787, 232623, 127828, 12558, 215735, 267453, 185974,
    103602, 223656, 256316, 3643, 267577, 43818, 226916, 93156, 145978, 181639, 274800, 220612,
    274839, 245319, 274860, 246209, 126217, 20489, 20754, 270880, 133573]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [47, 235625, 37186, 75413, 22353, 40257, 127020, 37276, 49460, 9150, 27589, 54805, 98424,
    214835, 83132, 22856, 153144, 100778, 136150, 27649, 232488, 164, 134806, 235932, 103389,
    34883, 129874, 75787, 22526, 27526, 85430, 164260, 48317, 127165, 30972, 214803, 232522, 273,
    50712, 366, 27616, 226067, 235644, 34767, 9439, 31196, 185069, 75709, 35519, 64742, 31356,
    22668, 22616, 34798, 181290, 10895, 10944, 131065, 574, 163063, 145375, 136679, 214368, 91866,
    23348, 1239, 31446, 908, 34828, 163410, 226125, 38187, 35690, 104387, 222269, 214029, 64273,
    41252, 64250, 120302, 31295, 120432, 10838, 230675, 51326, 1427, 134145, 98536, 10210, 237112,
    236603, 35654, 24483, 11401, 57199, 90127, 112590, 138111, 43444, 131717, 64012, 104921,
    34452, 100810, 127546, 77176, 56196, 63911, 127428, 48455, 28408, 22842, 109709, 10469, 1172,
    88927, 30190, 23469, 117883, 81059, 76817, 164868, 53266, 215437, 219999, 127733, 232401,
    196209, 65776, 170683, 224400, 183578, 51821, 137794, 25297, 29048, 274873, 232027, 92240,
    183548, 43246, 129641, 101236, 235707, 92851, 25452, 58724, 191894, 156132, 13369, 235010,
    32328, 32351, 185680, 66824, 227017, 236304, 37637, 237199, 3643, 222436, 106125, 51509,
    236896, 66133, 274892, 4106, 198024, 106811, 57553, 77853, 198126, 211855, 224970, 10150,
    164701, 240882, 234834, 31302, 23046, 1271, 56062, 219725, 11136, 64855, 236810, 183032,
    234969, 51386, 226243, 207062, 65186, 2302, 215300, 81164, 65762, 92693, 210079, 236211,
    137364, 247097, 77317, 153324, 131843, 12332, 83652, 102865, 209199, 224867, 133717, 219804,
    183597, 236875, 235523, 200197, 197420, 235768, 42299, 215340, 33940, 35795, 165567, 115028,
    37377, 92299, 114470, 181724, 232629, 122153, 230054, 163587, 112644, 2736, 110039, 235080,
    233007, 39457, 189120, 92345, 51956, 235096, 66877, 128377, 232889, 105448, 131419, 78372,
    232905, 192194, 224368, 68799, 67071, 137879, 118132, 106572, 66279, 147431, 226967, 102552,
    84016, 77058, 165949, 202737, 66439, 164085, 112509, 159700, 15660, 100102, 69213, 110412,
    274897, 274770, 184727, 216315, 274923, 236914, 274939, 100141, 208341, 244836, 270575,
    209874, 95376, 274830, 190755, 193658, 236939, 236718, 274945, 18337, 233966, 163903, 235572,
    72819, 223056, 236960, 60953, 274970, 130837, 218553, 224749, 223189, 274980, 74007, 274997,
    180391, 235392, 62395, 143867, 129177, 275014, 234719, 234721, 231974, 275028, 199858, 275046,
    98380, 275069]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [54779, 90924, 235477, 63106, 98461, 63381, 158923, 49484, 89125, 75582, 82104, 261771, 54385,
    41327, 34845, 144860, 23294, 83557, 112452, 238294, 75888, 41391, 23125, 170518, 56176,
    241234, 104004, 77492, 138507, 92408, 235855, 31807, 80400, 1666, 98578, 54044, 27883, 247067,
    56013, 56174, 114149, 232646, 89939, 215395, 1786, 114314, 11542, 234901, 30371, 3465, 129579,
    226380, 236679, 173787, 39283, 76744, 115124, 135198, 186234, 93104, 226916, 12916, 94518,
    190703, 143578, 274629, 270961, 137048, 268924, 218374, 275077]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [230813, 63106, 91354, 158923, 49484, 98461, 131574, 163388, 89125, 34769, 817, 63381, 75984,
    34437, 29876, 82104, 261771, 54385, 55692, 56176, 83557, 76489, 144749, 251757, 112452, 27644,
    75888, 41391, 114149, 170518, 275090, 30360, 77300, 129579, 39283, 121487, 241234, 42427,
    155341, 80726, 136775, 235855, 9754, 31793, 80404, 1570, 98578, 54044, 111552, 222239, 56013,
    56174, 275116, 85559, 202245, 215395, 1786, 114314, 131376, 120926, 1900, 109832, 38977,
    42309, 76744, 135198, 176891, 186234, 138507, 213754, 153373, 131865, 275122, 118362, 207700,
    237211, 103149, 190703, 270961, 123634, 204654, 124117, 275137, 212967, 234132, 237238, 49340]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22271, 54779, 230813, 232081, 23001, 75773, 63381, 164289, 34769, 103434, 163388, 34845, 54385,
    84075, 275090, 38457, 177251, 181583, 177474, 31023, 80404, 75884, 104458, 111569, 76355,
    82351, 55692, 144860, 77300, 109832, 251757, 241234, 42427, 54527, 226767, 77492, 163663,
    68925, 103149, 190703, 153416, 231305, 275166]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [54779, 90924, 37301, 219469, 63381, 232081, 9555, 164289, 163388, 131574, 261771, 31260, 80537,
    54385, 84075, 80349, 34845, 56174, 144860, 83557, 56176, 272464, 77300, 251757, 241234,
    104004, 42427, 177251, 181583, 92408, 31807, 80404, 75884, 27883, 247067, 56013, 85559,
    202245, 89939, 1786, 131376, 129579, 38977, 121487, 42309, 29115, 226767, 76744, 115124,
    238080, 186234, 138507, 80722, 103628, 88537, 156965, 94518, 244118, 110483, 99162, 275182,
    103149, 275187, 45010, 268756, 275206, 268924, 275137, 246209, 239857]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22271, 235625, 75413, 37301, 49460, 37272, 127020, 27589, 54805, 98426, 91433, 214835, 83132,
    22856, 113778, 246920, 50753, 153144, 136150, 100778, 232480, 134806, 27649, 48251, 80537,
    242803, 103389, 127165, 31023, 40792, 232081, 163388, 23001, 118883, 50907, 35519, 53979,
    164289, 99553, 75709, 34845, 366, 248672, 88406, 103434, 275227, 176348, 91717, 41356, 263241,
    164260, 9439, 275232, 31260, 219469, 22780, 22668, 55038, 275249, 80578, 127250, 275266,
    98478, 226092, 143055, 158855, 9484, 34798, 151946, 265744, 176333, 80349, 256859, 170120,
    64742, 91702, 196596, 34828, 55299, 91866, 91885, 214368, 10491, 84090, 41159, 215129, 164727,
    56062, 226125, 131595, 224970, 91660, 63911, 104458, 10442, 82351, 84075, 88927, 30190, 64250,
    200894, 34452, 11048, 31295, 23350, 1064, 64630, 202551, 236603, 262310, 226772, 105129,
    132504, 249123, 15498, 173977, 154415, 166620, 131717, 38571, 100810, 10150, 56099, 38707,
    77176, 234834, 22893, 48389, 89402, 48455, 51326, 134145, 1172, 144860, 23469, 23693, 236618,
    34337, 147049, 81164, 236836, 146584, 210079, 77300, 232401, 247097, 171180, 152729, 221818,
    103542, 3486, 267428, 236875, 235523, 274873, 275289, 232027, 232623, 272358, 183548, 43255,
    57199, 78246, 25452, 177251, 200360, 191894, 226884, 181583, 191973, 52062, 4085, 253349,
    38088, 156608, 275298, 177125, 165034, 123137, 165872, 106811, 14058, 135344, 165939, 211955,
    25045, 127546, 75884, 51703, 91679, 120432, 247067, 117883, 275320, 219725, 114177, 236810,
    197003, 3271, 34538, 275336, 93535, 51386, 65186, 206420, 2302, 147452, 152746, 56772, 102621,
    91031, 226362, 270284, 83652, 102865, 43134, 170683, 38636, 12339, 51247, 197823, 224400,
    195299, 163499, 222538, 152123, 25297, 56554, 136231, 38977, 224337, 121491, 121506, 101211,
    33940, 42309, 92240, 165530, 275350, 92851, 226767, 15248, 114470, 112590, 226405, 230054,
    163591, 78477, 29227, 224212, 38904, 230116, 249376, 224368, 86434, 106526, 256359, 66279,
    147431, 185387, 222050, 24771, 270140, 275374, 191789, 92459, 115470, 263456, 84016, 14109,
    198126, 211855, 176722, 67533, 163663, 57616, 68925, 159700, 159739, 100102, 262599, 275384,
    216781, 275393, 214153, 275422, 275434, 264019, 103149, 149589, 29473, 275187, 217356, 193658,
    71746, 193673, 209721, 275450, 128894, 275471, 275475, 172070, 150093, 72158, 220889, 172189,
    275499, 275516, 46136, 85789, 275525, 72536, 268756, 204828, 163903, 228969, 275549, 141396,
    275554, 194279, 125628, 275574, 275586, 143781, 169097, 248408, 275613, 262635, 145343, 54328,
    224749, 99395, 250095, 85072, 20489, 129177, 275629, 275638, 231974, 275028, 181003, 111000,
    189907, 275652, 275679, 221313, 21888, 109379, 80139, 275694, 275698, 98380, 275069]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [54779, 102192, 50197, 40257, 9234, 49479, 9150, 22353, 98461, 48317, 574, 40872, 22981, 129874,
    169982, 75983, 82051, 51280, 273, 27616, 104387, 98536, 29048, 40918, 136679, 27883, 28408,
    55692, 28788, 207062, 2528, 260804, 11815, 128154, 39304, 101236, 11401, 104004, 42427,
    165567, 138111, 13369, 200424, 13775, 256943, 41921, 170856, 112918, 226967, 102552, 15660,
    216315, 174282, 244741, 275726, 275738, 218343]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [54779, 230813, 40257, 9150, 84, 22353, 82071, 258481, 48317, 129874, 34769, 10105, 574, 75983,
    275755, 119530, 22981, 273, 75773, 80404, 35690, 130270, 51692, 68827, 54385, 104387, 81059,
    222269, 275090, 165143, 248939, 53434, 54527, 190360, 40918, 134587, 51663, 56196, 136679,
    240882, 28408, 111569, 109709, 98536, 51183, 23927, 1535, 28788, 221546, 207062, 215437,
    271118, 101490, 87402, 51763, 219804, 51821, 128154, 101236, 12002, 165567, 177642, 200424,
    13775, 256943, 170856, 123214, 102552, 164085, 207375, 15660, 262368, 275770, 275790, 145649,
    275726, 275738, 239608, 218343, 231305, 274980, 142802, 275166, 169880]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22292, 63135, 52900, 261384, 50197, 9150, 84, 31005, 22353, 75491, 82071, 75992, 75849, 49479,
    127067, 232003, 230813, 29878, 98461, 63357, 164229, 130270, 129874, 91416, 88423, 89236,
    28163, 222190, 84051, 51692, 76516, 68827, 1331, 80739, 247045, 248939, 101490, 275794, 57727,
    31733, 51821, 190335, 190360, 246910, 145491, 80404, 56196, 136679, 50939, 77196, 120411,
    23927, 275090, 24315, 28788, 156545, 77256, 175585, 271118, 87402, 51763, 122848, 54527,
    177060, 256943, 122634, 13825, 203818, 211399, 93323, 69105, 15660, 262368, 220528, 275790,
    174280, 70433, 168820, 213101, 275812, 255583]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [54779, 52900, 261384, 50197, 84, 9234, 91416, 127067, 75491, 40872, 98461, 232003, 49479,
    164229, 84051, 28163, 51692, 49504, 1331, 80739, 250792, 68827, 246910, 145491, 98536, 247045,
    146927, 54527, 106589, 41117, 28408, 170506, 1535, 24315, 156545, 175585, 271118, 275794,
    261282, 85930, 260804, 185974, 122634, 13825, 156655, 211399, 123214, 93323, 262368, 220528,
    174282, 70433, 244741, 186867, 275738, 262976, 189812, 275839]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54779, 52900, 50197, 90924, 37301, 40257, 127020, 49460, 37272, 98424, 91433, 9234, 40872,
    127067, 103389, 164260, 27953, 136148, 98461, 34845, 235932, 23093, 232081, 100778, 219469,
    83156, 82051, 55038, 80537, 31196, 185069, 261771, 226001, 275232, 31224, 86819, 151946, 9555,
    9612, 137222, 143055, 250792, 55299, 196958, 256859, 98536, 10895, 28449, 263241, 131595,
    91713, 75983, 91866, 48317, 214368, 91591, 51280, 63911, 144860, 265744, 27616, 82329, 80739,
    117883, 196596, 91885, 224970, 24281, 91679, 202551, 31669, 200894, 104921, 41117, 10838,
    98600, 247067, 10442, 1172, 30165, 64250, 275298, 11048, 1666, 22893, 23350, 219706, 80418,
    23469, 155779, 160612, 51386, 65186, 34379, 136231, 128154, 42390, 90127, 58724, 226772,
    105129, 267453, 226884, 235010, 155113, 112714, 200424, 132504, 38088, 249123, 25822, 136198,
    10150, 75884, 164701, 91660, 31300, 37608, 28408, 197001, 190094, 219983, 271162, 147049,
    1786, 224331, 132208, 271118, 66539, 185514, 153324, 166733, 224867, 11815, 232623, 39304,
    25452, 226747, 105956, 101631, 185974, 181724, 243788, 186232, 223656, 138506, 51931, 237199,
    51956, 186242, 191917, 138189, 236896, 103628, 235544, 58346, 77634, 252473, 175612, 118943,
    24771, 123195, 78663, 92433, 112918, 172908, 32566, 173639, 127415, 27883, 170506, 87097,
    82356, 81059, 41252, 196250, 219945, 105088, 261631, 1763, 41489, 80654, 215285, 235974,
    196270, 101479, 41542, 219999, 236562, 56772, 128036, 185278, 232401, 31727, 102865, 65776,
    215474, 197823, 50663, 13050, 130459, 147141, 183597, 163497, 165403, 260804, 93647, 121491,
    121506, 272358, 42309, 92240, 11381, 226767, 275848, 13182, 147861, 230050, 238080, 103602,
    197019, 207166, 235067, 227017, 106073, 256317, 36320, 3643, 14495, 267501, 210199, 185772,
    88537, 138573, 14661, 131419, 105642, 43638, 188747, 28642, 13881, 270140, 270166, 92459,
    49966, 14109, 191821, 211955, 128657, 159700, 275860, 148369, 275881, 227144, 275896, 275913,
    84427, 271347, 275923, 202161, 236914, 15839, 156965, 275946, 275962, 244118, 275182, 275975,
    79049, 268004, 107596, 174282, 247767, 275991, 274800, 107709, 247850, 244650, 17208, 244662,
    244741, 70951, 190680, 276009, 241839, 275187, 102011, 208341, 268188, 6262, 59622, 264188,
    270575, 143578, 270579, 157432, 274828, 193377, 190755, 187113, 220887, 189539, 18142, 275516,
    158044, 18483, 245421, 233966, 60465, 268926, 79551, 275137, 275574, 143781, 276026, 49206,
    248406, 275613, 239596, 274860, 276036, 276063, 246209, 126217, 20489, 108106, 62338, 269579,
    270849, 235392, 103877, 143867, 276068, 276089, 275839, 276103, 276112, 276129, 272235,
    142819, 221334, 129299, 133540, 221752, 275686, 184570]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [102192, 82025, 27589, 75582, 232480, 235477, 83132, 214818, 54805, 27649, 214835, 54970, 52939,
    30003, 153144, 251508, 75951, 80349, 235957, 257042, 276153, 219489, 145491, 172705, 22856,
    131065, 102392, 211021, 80578, 84084, 50712, 9484, 50236, 85557, 277, 137273, 35690, 29048,
    66752, 34798, 55599, 64273, 127393, 190043, 89939, 65175, 267428, 165567, 183888, 112452,
    66824, 36442, 13775, 39628, 156612, 165813, 123141, 67251, 112509, 34452, 51662, 100810,
    136960, 135059, 10269, 215147, 55752, 215162, 56174, 64206, 91781, 28754, 64742, 28788,
    219960, 49673, 164863, 207062, 272464, 215427, 155572, 91031, 247097, 77317, 234901, 226362,
    83652, 2528, 56807, 3486, 220082, 104845, 121448, 114401, 172881, 129617, 101236, 104004,
    92851, 12558, 203690, 271168, 115124, 257857, 13311, 232629, 112652, 267386, 233007, 189120,
    101719, 270954, 267577, 128377, 43818, 92408, 78372, 41921, 78638, 230725, 24787, 30517,
    170856, 67327, 14985, 191789, 12847, 105736, 270356, 67475, 271366, 236018, 94518, 267916,
    186495, 162052, 160853, 264019, 244836, 245349, 163903, 276160, 269293, 153426, 276176,
    218343, 276196, 20108, 223189, 74007, 203056, 234419, 74208, 274708, 274742, 248561, 246663,
    133573, 98380]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22271, 102192, 27589, 40792, 83132, 113778, 214835, 232480, 80349, 22856, 27649, 235957, 54805,
    153144, 127165, 75951, 134806, 75709, 275227, 366, 176348, 242803, 9439, 219489, 80578, 84090,
    52939, 85557, 215129, 164289, 214981, 170120, 35690, 34798, 64742, 34828, 119530, 57199, 273,
    34452, 104387, 104458, 84075, 30190, 23693, 147452, 29048, 165567, 78246, 115124, 98890,
    274502, 181583, 112652, 13775, 156608, 123141, 15498, 138822, 112509, 127546, 56099, 77176,
    51703, 234834, 120432, 48455, 88927, 88688, 111263, 28788, 2302, 81164, 77317, 2528, 152729,
    38636, 83517, 12339, 3486, 267428, 236875, 152123, 38977, 232027, 172895, 235707, 104004,
    115028, 92299, 112590, 276213, 156132, 232629, 122153, 138111, 163587, 185387, 41921, 222050,
    177125, 24787, 170856, 93323, 191789, 176701, 201393, 12843, 175850, 226967, 84016, 67533,
    25045, 159739, 100102, 216315, 262599, 275384, 267916, 275393, 276237, 214153, 275422, 52888,
    264019, 163903, 169097, 218343, 223189, 74007, 276244, 275652, 169672, 275679, 21888, 98380,
    275069]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22271, 82025, 27589, 113778, 246920, 232480, 83132, 40792, 27649, 127165, 118883, 153144,
    134806, 91416, 49479, 99553, 80349, 246910, 275227, 176348, 31023, 9439, 145491, 41356, 54805,
    75491, 22856, 226016, 275249, 80578, 215129, 158855, 248672, 52956, 84051, 242807, 103434,
    164289, 34798, 163388, 75709, 214981, 34828, 57199, 122634, 15498, 41102, 38707, 77176,
    170988, 104458, 1064, 84075, 164727, 146927, 43134, 152729, 191344, 56667, 156608, 123137,
    123240, 164755, 34452, 38571, 104387, 100810, 56099, 1565, 51703, 120432, 10269, 134145,
    76343, 88927, 30190, 55676, 56062, 65038, 24315, 236810, 276264, 175585, 2302, 276279, 147452,
    152746, 38785, 171180, 226362, 261282, 56807, 38636, 12339, 267428, 236875, 152123, 114401,
    38977, 232027, 56610, 78246, 112590, 181583, 185387, 41921, 222050, 13825, 211399, 93323,
    84382, 191789, 176700, 165872, 263456, 106811, 251551, 53534, 25045, 276237, 214153, 275422,
    276300, 52888, 264019, 17237, 88648, 172070, 179259, 163903, 125628, 169097, 205564, 275652,
    275679, 221313, 21888, 136116, 275698]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26, 22271, 90896, 40792, 30003, 80349, 54970, 50236, 219489, 275253, 248672, 246910, 102392,
    83387, 41356, 251508, 49479, 55676, 122634, 38707, 136672, 10544, 127393, 28418, 215162,
    88927, 164727, 190043, 87168, 38977, 197879, 56667, 156608, 222050, 263456, 242807, 164755,
    77176, 56195, 51703, 135059, 10269, 48457, 55752, 104458, 64206, 247045, 23693, 65038, 28788,
    89929, 119080, 171052, 207062, 152746, 171180, 144884, 43134, 12339, 164975, 267428, 152123,
    114401, 172881, 81301, 112404, 51894, 104004, 165813, 170930, 84382, 132529, 191789, 176701,
    165872, 176748, 53534, 267916, 16645, 272397, 162052, 52888, 72035, 221704, 72394, 212755,
    19826, 169097, 245938, 276244, 27279, 269804, 62851, 133573, 270922]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [22271, 37272, 75491, 30957, 40792, 120, 80349, 248672, 127067, 246910, 54873, 27565, 232003,
    246920, 119853, 119874, 50753, 9234, 232081, 136148, 91416, 179, 31052, 127084, 251508,
    242807, 127142, 100642, 54947, 52956, 49479, 31023, 158871, 80537, 50749, 22637, 219469,
    22823, 258499, 82051, 113809, 100725, 98461, 9394, 164289, 111536, 91504, 89242, 55038,
    103389, 34845, 88423, 27801, 120032, 9992, 134857, 83420, 55117, 85331, 164339, 120023, 35289,
    127250, 9599, 143055, 260697, 181298, 242920, 86648, 262245, 145491, 31260, 236698, 185201,
    23047, 160532, 130398, 131626, 50330, 100365, 1565, 164656, 112249, 39149, 23693, 55556,
    117883, 265744, 120367, 1331, 84051, 91713, 83387, 33694, 184885, 10560, 276314, 263241,
    41299, 120370, 222190, 56018, 48327, 196596, 200894, 164755, 80739, 10269, 120586, 37608,
    28408, 10838, 50954, 88927, 83331, 83450, 214368, 55299, 181340, 38707, 136919, 144860,
    243039, 134899, 224315, 91771, 41242, 76355, 164725, 247045, 31295, 54543, 51692, 84075,
    243011, 170506, 219922, 51703, 120411, 1064, 202551, 56676, 55676, 11048, 1172, 36125, 64630,
    219594, 64198, 49673, 261631, 236828, 127626, 215474, 65868, 134183, 243337, 163499, 38006,
    39323, 276334, 24315, 207047, 159384, 238170, 2223, 34538, 160608, 206341, 65142, 206721,
    147049, 102819, 185873, 262266, 146927, 166032, 131902, 23979, 275794, 2385, 102621, 224854,
    91031, 247097, 251148, 65776, 101574, 267412, 221561, 53344, 42153, 2036, 38636, 201553,
    90070, 51245, 173411, 130459, 261639, 147175, 222539, 235682, 215720, 165415, 243477, 12392,
    185554, 128154, 272358, 86403, 105069, 57137, 118057, 38678, 258630, 236779, 166288, 48713,
    105114, 138426, 159439, 276340, 222477, 13523, 166830, 146003, 258824, 58922, 41817, 257905,
    48584, 122361, 66969, 249395, 265784, 122634, 43656, 77679, 263456, 39668, 276360, 84006,
    132187, 14140, 57618, 65038, 197001, 160955, 90970, 243127, 89957, 65186, 173373, 152746,
    271118, 38785, 12993, 98686, 41454, 262137, 56315, 127749, 12296, 166733, 102865, 249080,
    162515, 220060, 262310, 41485, 54612, 65947, 260804, 152123, 276383, 137729, 2733, 38977,
    203328, 42309, 183548, 39332, 243368, 175724, 138410, 25425, 231456, 105129, 15231, 103569,
    110025, 238080, 181583, 58413, 276399, 128406, 3816, 138601, 262556, 67884, 51531, 3876,
    41834, 166350, 159520, 132464, 68031, 114599, 102257, 260942, 224988, 106328, 2940, 110216,
    105514, 121742, 220238, 112822, 276401, 12719, 29227, 38904, 53202, 221864, 13728, 211380,
    24744, 105642, 12784, 13825, 84310, 276417, 51626, 32542, 84351, 89087, 84382, 78682, 92459,
    105685, 99019, 81560, 59061, 276439, 132618, 276455, 251551, 53534, 276472, 10442, 196250,
    34337, 206420, 162390, 247325, 41597, 137434, 270284, 101036, 102638, 81247, 31888, 87189,
    131177, 260865, 132312, 198188, 15186, 66678, 67674, 258755, 276494, 163591, 266819, 175742,
    276496, 93811, 12671, 83902, 58859, 58874, 198278, 243653, 138927, 43562, 48799, 37451,
    132090, 191973, 114683, 170786, 4113, 39606, 66251, 114741, 106526, 12733, 191759, 171526,
    177642, 132504, 68242, 43638, 123076, 34027, 93263, 106589, 85710, 191764, 67267, 211399,
    77708, 93323, 270166, 35017, 114859, 123240, 190166, 165872, 192064, 85722, 224486, 214047,
    226767, 80716, 39023, 101658, 114470, 185974, 37728, 153949, 32487, 201599, 270132, 14985,
    173623, 32566, 14058, 39746, 251183, 15596, 276518, 159739, 90479, 148369, 276529, 275881,
    262355, 106939]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [177670, 159815, 160789, 235153, 262368, 262599, 276552, 276562, 212064, 222780, 276586, 276597,
    237416, 16062, 244264, 204114, 256435, 221885, 276616, 271410, 184345, 271438, 276636, 116425,
    244373, 70143, 276648, 207983, 276668, 262413, 201805, 233330, 273209, 161129, 276672, 261988,
    233371, 167346, 91202, 220528, 247699, 208150, 276694, 94654, 172957, 193138, 186586, 174282,
    273357, 263990, 157143, 107675, 44608, 16969, 276714, 186701, 273451, 116965, 182248, 5886,
    32828, 276731, 272406, 202855, 52888, 256532, 94939, 70923, 276739, 32882, 264106, 123416,
    244741, 264145, 29473, 190680, 244778, 275187, 233642, 276757, 276776, 261671, 261062, 276795,
    276803, 276820, 276837, 276857, 157598, 276876, 276885, 155425, 59995, 217310, 276909, 167859,
    276922, 123969, 276938, 276949, 275450, 167920, 276975, 276990, 7235, 167995, 54719, 157809,
    276992, 168000, 45735, 271796, 172070, 168050, 272716, 277017, 157877, 140685, 195810, 277039,
    221704, 91305, 124267, 146241, 150218, 272573, 124316, 158044, 140750, 212755, 158062, 277044,
    45970, 103217, 277064, 60072, 277085, 245165, 124356, 124405, 60118, 36795, 262839, 7612,
    132985, 26682, 262477, 251644, 194007, 152420, 214260, 245317, 268756, 245348, 277100, 124668,
    233890, 259848, 277104, 277122, 140916, 262503, 187477, 140958, 60492, 162494, 277140, 277166,
    136401, 277179, 277190, 277204, 277219, 224612, 277243, 224649, 234206, 277252, 160337,
    168606, 277279, 277290, 168640, 277298, 264395, 158453, 213031, 234230, 150645, 277312,
    168711, 265896, 61514, 277337, 202355, 277356, 218123, 125426, 145695, 239497, 146313, 158652,
    144669, 277362, 125605, 125628, 125668, 146344, 275574, 277384, 218244, 141510, 255046,
    277405, 143781, 277417, 277426, 169097, 153429, 266796, 125708, 277443, 277462, 277486,
    150991, 172976, 277503, 277507, 88087, 141707, 277525, 277551, 97184, 20143, 180074, 277566,
    160412, 235587, 262635, 33196, 26977, 245985, 277579, 20204, 33264, 180158, 277589, 277602,
    277629, 143813, 146359, 277646, 277650, 277674, 97474, 274860, 269502, 277689, 261192, 117131,
    205332, 276063, 274264, 277703, 188099, 250095, 108064, 260340, 62338, 237599, 180670, 277716,
    194739, 62655, 119479, 214667, 88206, 235425, 272220, 277728, 88823, 50558, 129177, 85197,
    237608, 277758, 277762, 180865, 237152, 133440, 52459, 277776, 277807, 277812, 118817, 277824,
    277852, 189907, 277867, 74918, 40691, 266814, 200765, 277874, 277899, 169692, 277907, 117594,
    221313, 277934, 175234, 272444, 277946, 277957, 27368, 62841, 269870, 129299, 191266, 188483,
    269893, 188512, 248655, 246837, 85259, 274472, 277969, 136116, 277992, 49444, 272247]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26, 50197, 52900, 40285, 49460, 90896, 126989, 37301, 27481, 48249, 40872, 34211, 91433,
    129946, 53932, 164229, 52528, 127029, 261613, 48284, 27676, 76084, 50907, 214848, 246940,
    31109, 29858, 383, 28104, 164412, 236154, 83213, 83241, 275249, 252544, 63426, 131595, 35554,
    63517, 146711, 154030, 690, 224057, 184143, 230634, 48377, 237912, 64622, 41136, 151946,
    41339, 41168, 22990, 50236, 206929, 41030, 10150, 101089, 152029, 240801, 27617, 28386, 30152,
    112106, 41356, 182997, 41102, 77176, 251611, 202454, 83572, 91660, 203231, 114344, 48457,
    219706, 64487, 64171, 55765, 82356, 10491, 278003, 75884, 56195, 64697, 27875, 76343, 247067,
    76428, 160555, 161270, 92615, 85930, 121506, 101211, 136709, 11971, 131432, 260835, 106315,
    110248, 253269, 4725, 274892, 39582, 253349, 78623, 222050, 203369, 89033, 123161, 83301,
    170988, 41117, 63911, 22893, 127415, 41193, 80793, 89929, 65078, 226238, 251522, 271311,
    121393, 13050, 120877, 166764, 165403, 247438, 184232, 173487, 133672, 278027, 240874, 56667,
    262590, 101770, 148027, 166793, 250537, 216029, 166835, 101797, 147644, 262337, 176972, 54173,
    261305, 3979, 78477, 253290, 111301, 52062, 195517, 166439, 77634, 156602, 183661, 113902,
    24771, 225928, 41952, 25846, 118423, 189965, 84391, 181862, 136198, 80426, 164715, 35832,
    30165, 91781, 28754, 155779, 271271, 155794, 92596, 41489, 64900, 207102, 243283, 154266,
    100598, 66539, 185514, 127768, 196284, 137460, 234981, 43134, 262147, 247390, 92183, 164975,
    224400, 120997, 2645, 12369, 53360, 83710, 114401, 183611, 247464, 28303, 56610, 236014,
    92240, 51894, 236887, 183647, 243204, 87521, 230092, 115256, 253400, 184250, 216010, 197903,
    54131, 67966, 58490, 267644, 121722, 148108, 42628, 202694, 165693, 37464, 278041, 253310,
    67071, 138708, 256355, 263409, 13779, 94007, 170490, 114811, 270349, 67304, 41946, 271223,
    100015, 203826, 67516, 176748, 163664, 154570, 267877, 54484, 260993, 278058, 272304, 278069,
    273133, 273198, 216656, 70264, 116587, 5587, 157112, 278081, 278110, 278118, 278136, 278144,
    278170, 149298, 163762, 247767, 248841, 162085, 278183, 197099, 217356, 71746, 278207, 7216,
    233807, 26478, 278208, 154820, 273703, 278235, 220887, 99319, 275516, 264301, 61159, 8119,
    278253, 199044, 52314, 239357, 125257, 141243, 278270, 278274, 179744, 278301, 174706, 218103,
    73129, 218164, 19494, 278312, 174857, 274114, 266558, 169016, 248406, 172402, 125837, 275613,
    73535, 272146, 278322, 33418, 126340, 278347, 74526, 209952, 262515, 278363, 219031, 269775,
    142384, 278373, 135957, 274408, 255657, 278392, 278409, 278422, 113597, 191243, 27320, 278437,
    221334, 278449, 278470, 117756, 219371, 221435]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [54779, 75390, 40257, 91401, 27682, 27788, 267, 48317, 232528, 275236, 219439, 221441, 52761,
    91885, 31402, 224837, 99542, 1085, 156395, 64273, 136672, 89522, 127393, 243067, 1427, 175462,
    37950, 173162, 89712, 207062, 1786, 35969, 249123, 123137, 238257, 214870, 159314, 28726,
    1666, 24281, 170994, 104379, 98600, 64028, 1161, 10463, 219652, 76652, 28788, 165152, 105088,
    118021, 54645, 101479, 65762, 185278, 271125, 145914, 120987, 151989, 188973, 93647, 109785,
    39304, 81301, 11887, 166269, 197879, 177092, 191788, 32559, 147728, 176700, 172739, 166593,
    191821, 103023, 278485, 79038, 272397, 5714, 162052, 278507, 72035, 187160, 217667, 19826,
    248857, 20027, 205186, 74900, 278525, 269804, 133573, 102505]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75390, 29816, 27588, 118883, 219449, 258481, 31005, 91401, 80272, 163388, 113778, 127129,
    158855, 40857, 99542, 49504, 27788, 219439, 275274, 176333, 27934, 34798, 153538, 91885, 84,
    22402, 75849, 275232, 252561, 243048, 28163, 221441, 134806, 22717, 32162, 214870, 53979,
    172720, 9439, 127165, 22668, 242948, 86317, 2302, 156395, 68827, 164701, 89522, 24281, 91679,
    104379, 175462, 32186, 55657, 1786, 175585, 146584, 121390, 93647, 156608, 123137, 123257,
    28726, 56124, 1570, 50939, 48389, 89402, 104962, 170994, 120432, 23350, 134145, 64028, 1085,
    82351, 37950, 1535, 236810, 105088, 89712, 1763, 65762, 89517, 271125, 226362, 145914, 11632,
    120987, 236875, 188973, 2710, 235523, 275289, 232027, 77418, 11887, 275350, 121581, 191344,
    57199, 25751, 118383, 195390, 92416, 249123, 67200, 165034, 200950, 191789, 32559, 176700,
    42970, 238257, 166593, 110330, 224910, 77892, 103023, 278533, 212269, 275422, 216848, 70433,
    160053, 278547, 193658, 128894, 152397, 187160, 73092, 239458, 189703, 37529, 206168, 278572,
    275679, 278589, 102505]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [75390, 52513, 27588, 91401, 31005, 118883, 222146, 258481, 27788, 75849, 80272, 214884, 84,
    127129, 163388, 22942, 158855, 22668, 275274, 55023, 176333, 214866, 34798, 232528, 32203,
    28163, 35306, 33860, 243048, 172720, 170105, 242948, 86939, 9439, 11111, 111515, 86317, 2302,
    54928, 48389, 104962, 104379, 82351, 32186, 76652, 81097, 185486, 121581, 25751, 106501,
    112909, 195390, 48875, 278599, 156612, 67246, 123137, 148199, 68827, 118156, 28726, 260707,
    1570, 24281, 136971, 134145, 98598, 37950, 37617, 165166, 236810, 89712, 261402, 54645, 65762,
    31548, 146584, 89517, 57727, 271125, 226362, 145914, 29005, 24436, 56961, 81301, 105038,
    57199, 106389, 278612, 41898, 118383, 128578, 147710, 258580, 122565, 122584, 77650, 171561,
    92416, 249123, 192020, 165034, 66346, 211616, 191788, 176700, 42970, 166587, 253382, 32113,
    14124, 77892, 249668, 16374, 278533, 278485, 275422, 186569, 70433, 44765, 278636, 128894,
    187160, 245046, 239458, 129834, 50135, 246618, 237254, 206168, 278572, 278640, 278665, 278525,
    275679, 102505]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [52513, 29816, 27588, 22527, 258481, 219412, 31005, 242787, 84, 80272, 222146, 267, 27682,
    35306, 127129, 224837, 22942, 27788, 214884, 230819, 153538, 170048, 278680, 232528, 75849,
    52761, 163288, 200188, 32197, 28163, 100633, 63357, 48317, 33860, 54932, 86939, 146808, 81097,
    13553, 9439, 136672, 10544, 1038, 173162, 185486, 271125, 39282, 11958, 13513, 173569, 118133,
    177092, 13794, 156612, 67246, 90333, 123141, 87659, 118156, 159314, 127537, 50939, 101439,
    48389, 243067, 219626, 64028, 1161, 10463, 1615, 11111, 81059, 41252, 165152, 105088, 155321,
    114284, 147008, 51397, 42066, 54645, 57727, 247347, 120821, 243314, 236875, 219816, 40438,
    260756, 24436, 2710, 31733, 56961, 99736, 247449, 81301, 185342, 269937, 197879, 232750,
    171313, 278699, 52022, 278715, 94219, 163640, 271208, 25701, 41849, 66175, 278721, 106501,
    200411, 112909, 231824, 67182, 258580, 82660, 77650, 171561, 256932, 92416, 25807, 66350,
    176700, 68312, 13950, 278741, 114937, 14082, 16017, 278757, 278775, 249668, 16374, 210321,
    259298, 220480, 216774, 162052, 44765, 217428, 128894, 278785, 272556, 145155, 245046, 278805,
    72317, 278817, 217973, 239458, 272183, 47591, 261683, 169630, 278525, 137124, 133573]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [75390, 261384, 22292, 49460, 37301, 27481, 126989, 27588, 84, 48251, 40872, 222146, 31005,
    75849, 118883, 219449, 100656, 127129, 127031, 50907, 258481, 158855, 80272, 98426, 28104,
    214866, 53932, 163388, 27934, 91401, 214848, 127165, 75992, 113778, 100778, 86782, 103434,
    172720, 49504, 22668, 27676, 55023, 221441, 37239, 53979, 275274, 91885, 237912, 176333,
    41172, 164229, 34798, 275249, 83261, 75773, 246940, 75709, 383, 275232, 28163, 154030, 236557,
    155203, 275219, 48303, 134806, 63357, 9439, 131595, 176348, 240801, 27788, 170105, 230634,
    11111, 690, 41339, 41356, 182997, 86317, 41159, 91702, 32203, 243048, 64250, 206929, 175462,
    1535, 252636, 151946, 10150, 41117, 251611, 104379, 82351, 30190, 32186, 37950, 64171, 10491,
    28142, 48389, 64697, 203231, 76343, 10983, 55657, 202454, 236618, 236855, 110248, 253269,
    222050, 123161, 186093, 123278, 190360, 68827, 34452, 38571, 260707, 75884, 1570, 89522,
    24281, 50939, 63911, 89402, 120564, 120432, 101119, 98598, 76428, 152029, 55765, 76652,
    236603, 271271, 236810, 226238, 276264, 275336, 196205, 93590, 2302, 248939, 54071, 146584,
    57727, 271125, 226362, 261282, 152729, 262293, 29005, 224400, 202494, 24421, 219816, 188973,
    11216, 133672, 176836, 101631, 58068, 226884, 210009, 192194, 78477, 25751, 177031, 253349,
    195390, 156608, 278003, 185387, 192020, 123137, 89033, 166593, 110330, 128609, 67499, 203826,
    176722, 77892, 41102, 28726, 136971, 22893, 219706, 134145, 112106, 155779, 155794, 251040,
    161270, 89712, 1739, 92596, 41489, 85589, 51386, 185467, 42066, 276279, 207102, 101006, 65762,
    89517, 170618, 181410, 232401, 249467, 127770, 78112, 145914, 120987, 2645, 53116, 236875,
    40438, 93647, 31733, 53360, 272989, 86091, 274873, 57862, 104672, 232027, 184234, 247164,
    278841, 101211, 43246, 213781, 11971, 121581, 57199, 39354, 25452, 251057, 222369, 250949,
    256293, 89689, 111679, 34995, 12630, 230054, 137862, 68705, 253310, 105607, 118383, 128582,
    223748, 256359, 77634, 249123, 165034, 270349, 41946, 278863, 176700, 238257, 106751, 32113,
    165939, 14124, 203726, 67516, 207375, 3185, 128686, 278871, 278892, 161112, 257943, 278901,
    184954, 110393, 49090, 70264, 222862, 32753, 278533, 171906, 275422, 216848, 70433, 26218,
    116946, 278191, 44765, 278547, 278636, 278924, 254136, 149589, 268131, 178790, 128894, 212637,
    154820, 275475, 273703, 152397, 187160, 220889, 275516, 145214, 237226, 46249, 251404, 201848,
    271851, 179240, 179259, 18483, 245421, 163903, 239458, 53772, 141396, 81936, 274114, 275586,
    189703, 278942, 19919, 141580, 248408, 278954, 275613, 189740, 34092, 97321, 278964, 20265,
    274213, 129834, 135957, 21468, 50135, 237254, 206168, 278640, 246668, 278665, 278987, 275679]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [26, 50197, 235625, 52900, 54805, 34211, 40857, 129946, 22402, 91433, 48284, 235650, 99542,
    164260, 32162, 80578, 101405, 99553, 28386, 55970, 224057, 15498, 219439, 153538, 48377,
    219652, 103902, 121390, 115404, 91660, 80793, 164715, 56062, 34379, 234981, 272835, 271311,
    235523, 122848, 77418, 191344, 166439, 67200, 156395, 200950, 156655, 123214, 42970, 171893,
    237649, 278110, 279003, 168882, 218164, 237073, 248545, 191243, 21888]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [75413, 9150, 50197, 235625, 52900, 63135, 54805, 83132, 64, 29878, 22402, 23001, 22856, 99542,
    129946, 235650, 257020, 82071, 48284, 9484, 164260, 127107, 161551, 40857, 38325, 37254,
    235951, 80578, 101405, 32162, 23493, 15498, 28386, 55970, 219652, 101564, 83652, 272835,
    51763, 221818, 3486, 173950, 173977, 219439, 153538, 24269, 100810, 127398, 1669, 27861,
    129562, 76822, 279011, 156545, 103902, 101490, 271311, 36203, 24473, 122848, 77418, 81301,
    191344, 181733, 211947, 67200, 156395, 230734, 200950, 42970, 227054, 186805, 204460, 271829,
    74733, 21568, 237073, 279039, 248545, 191241, 21888]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26, 257020, 90896, 63135, 54805, 64, 29878, 232480, 50236, 127107, 86272, 63864, 23231, 111515,
    75972, 279050, 22990, 22780, 54928, 27861, 86939, 161551, 101405, 15498, 103808, 104962,
    28754, 279011, 249276, 102811, 103902, 221818, 185574, 173977, 91479, 265795, 127398, 1669,
    101438, 127434, 111552, 109724, 80793, 100974, 48377, 56062, 76822, 160555, 51397, 185486,
    65219, 101490, 247117, 101564, 51763, 271311, 243324, 36203, 81301, 215339, 197879, 171561,
    67246, 230734, 203369, 183675, 156655, 53017, 129700, 198126, 279061, 257432, 149283, 171945,
    279087, 279003, 245046, 264281, 145312, 279103, 74733, 237073, 279039, 279115]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26, 52513, 52900, 90896, 34211, 99542, 63135, 64, 48284, 50236, 23231, 91433, 75972, 127107,
    170271, 22990, 29858, 101089, 54928, 27617, 104962, 48377, 81097, 91479, 127398, 80426, 80793,
    1101, 160555, 89929, 65078, 51397, 64888, 185486, 92666, 54645, 234981, 56961, 81301, 197879,
    67128, 147710, 171561, 92416, 67246, 230734, 203369, 118423, 253382, 53017, 279003, 245046,
    218164, 279103, 74733, 246618, 191243]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 261384, 88371, 22292, 64, 90896, 126989, 27485, 37301, 63135, 27588, 84, 48249, 222146,
    31005, 75849, 127129, 127031, 50907, 80272, 258489, 54901, 158855, 261613, 53932, 322, 127107,
    22794, 75583, 34199, 33735, 164229, 50236, 163388, 83101, 242770, 230859, 54928, 100633,
    55023, 27617, 241986, 37854, 224045, 34798, 164412, 83213, 86782, 22668, 11111, 83357, 75709,
    75657, 9439, 176299, 64545, 64622, 163288, 23231, 131662, 127206, 127398, 206929, 41339,
    76341, 55846, 23607, 86939, 252636, 127475, 86317, 89146, 55549, 104962, 249276, 206028,
    10544, 91781, 10491, 120399, 28142, 120432, 101119, 28418, 64487, 241186, 134145, 63987,
    48377, 236618, 262537, 86887, 77234, 64888, 2302, 93925, 39582, 118383, 147710, 134581, 10150,
    1669, 24281, 50939, 136971, 48389, 10253, 120564, 114344, 109724, 75835, 98598, 80793, 82351,
    76428, 37950, 64180, 55765, 23920, 28754, 112106, 236810, 275336, 81097, 196205, 93535, 41489,
    261402, 51397, 159096, 42066, 170618, 232401, 173755, 78112, 144275, 101564, 146596, 243324,
    2627, 247390, 224400, 183216, 12369, 173813, 267453, 58059, 207257, 88708, 262590, 253400,
    261921, 165601, 13513, 84238, 84249, 260835, 249349, 115276, 58490, 262337, 101332, 12676,
    4725, 78477, 177031, 67128, 122565, 110330, 24940, 3152, 203726, 207375, 83303, 260707,
    265795, 170988, 63911, 251611, 76039, 55830, 1535, 261465, 184637, 209988, 221549, 43098,
    85589, 185486, 86994, 251522, 128004, 196284, 226362, 247117, 261282, 42132, 12339, 29005,
    137701, 261858, 202494, 120877, 219816, 24436, 31733, 53360, 200846, 65997, 161570, 11238,
    232027, 64977, 247164, 252738, 260824, 101211, 173257, 11971, 197879, 243189, 57199, 177251,
    251057, 15294, 13182, 147366, 12630, 137862, 112453, 115149, 232750, 171313, 90192, 260889,
    119190, 57441, 41800, 101797, 260905, 163640, 13580, 121722, 25701, 258840, 114649, 258856,
    106389, 88544, 195517, 105607, 41898, 128578, 112901, 256359, 258580, 122584, 253382, 53017,
    32113, 24179, 129700, 12934, 176732, 210240, 118156, 279127, 161112, 257943, 278901, 258944,
    258990, 207667, 154570, 5194, 192694, 260993, 249668, 279061, 16374, 279140, 279159, 44765,
    278636, 17538, 249857, 261333, 6680, 262433, 279179, 128894, 233807, 245256, 163028, 251404,
    228719, 179259, 262490, 279184, 217973, 199044, 46609, 202339, 278270, 278303, 174706, 73696,
    279210, 279226, 262515, 50124, 135957, 74733, 50135, 119501, 279232, 21644, 246618, 197558,
    279251]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 40285, 49460, 246940, 9508, 214848, 63426, 172720, 127165, 119911, 83261, 236154, 28104,
    103808, 32186, 27788, 27676, 1615, 152029, 31684, 1617, 225068, 266051, 92666, 54645, 24421,
    269937, 41849, 192194, 195390, 22893, 83742, 27861, 219706, 80426, 1484, 209812, 33862,
    154078, 89712, 92596, 81146, 163114, 146977, 39282, 56667, 148026, 166795, 28307, 54173,
    37464, 253310, 23801, 106501, 263409, 263680, 216656, 279271, 278205, 278208, 96675, 53772,
    274114, 274213, 126340, 219031, 47591, 269775, 110946, 49323]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [75390, 26, 257020, 214848, 75992, 22780, 9508, 172720, 86272, 53979, 127165, 27676, 103808,
    32186, 279011, 31464, 192194, 195390, 192227, 27934, 22893, 27861, 23362, 104379, 111552,
    30190, 152029, 1101, 111161, 225068, 266051, 92666, 103902, 24421, 24645, 253310, 128686,
    257432, 279087, 145129, 53772, 174846, 21468]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [257020, 9123, 40843, 127290, 99549, 48284, 119911, 127165, 38196, 86272, 55472, 22993, 9508,
    86004, 82069, 29913, 236154, 103808, 1101, 1617, 153996, 23528, 31684, 225068, 118133, 80269,
    22897, 91918, 170359, 104468, 279011, 89938, 154078, 266051, 92666, 163114, 82617, 24421,
    28311, 121692, 261534, 160694, 9835, 48435, 103501, 56099, 83728, 27861, 249230, 111569, 1484,
    1615, 209812, 33862, 279293, 111161, 89712, 92596, 146977, 154303, 56493, 243346, 56667,
    104907, 121608, 144988, 112571, 279299, 148026, 166795, 191946, 159519, 205691, 23801, 99117,
    204614, 259477, 278208, 262615, 212863, 150516, 279312, 158547, 53772, 174846, 262650, 199877]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26, 40285, 219412, 9123, 48284, 127290, 9508, 99549, 38196, 22527, 29913, 103808, 236154,
    91854, 27676, 152029, 76255, 31684, 118133, 263479, 22897, 91918, 170359, 1617, 76132, 266051,
    54645, 148026, 41849, 24645, 261534, 48435, 103501, 56195, 83742, 27857, 219706, 80426, 1484,
    1615, 104468, 89938, 173338, 82578, 163114, 252813, 57688, 262214, 260756, 39282, 258615,
    243346, 65591, 56667, 104907, 166795, 159519, 253205, 42577, 23801, 106501, 66405, 278205,
    279332, 245191, 279312, 279348, 141243, 174846, 160889, 47591]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 26, 52900, 90896, 126989, 27485, 27588, 48249, 222146, 219412, 31005, 75849, 84, 127129,
    258489, 80272, 75583, 22527, 322, 35306, 22646, 100633, 34767, 48284, 246940, 27676, 9439,
    29963, 75657, 50236, 22668, 27617, 164412, 30041, 214884, 83241, 131662, 236154, 230819,
    242876, 242948, 136620, 163288, 23231, 153996, 164229, 232528, 104962, 55372, 48377, 805,
    64545, 83357, 131042, 1615, 152029, 170359, 41339, 260737, 41136, 54932, 10544, 76341, 55846,
    23510, 127475, 86317, 23572, 101089, 11111, 76255, 788, 33862, 258516, 206028, 38486, 48389,
    48457, 219706, 41193, 80793, 86939, 10491, 33709, 118133, 114344, 27875, 98598, 1617, 91781,
    23920, 1193, 81097, 37995, 105038, 191953, 260835, 93925, 163640, 249507, 54173, 41849,
    261305, 253269, 200411, 263479, 112909, 278599, 147746, 48435, 134581, 104919, 75884, 91660,
    56195, 136672, 24281, 251611, 64487, 80426, 64180, 37617, 262537, 89929, 64854, 184637,
    209988, 64888, 185486, 42066, 81146, 56277, 89517, 173755, 35940, 92156, 243324, 202494,
    260756, 153591, 31733, 200846, 39282, 247164, 136705, 173257, 224880, 101770, 43492, 13513,
    278699, 57441, 101797, 278715, 175766, 260917, 262337, 121722, 106315, 148108, 25751, 39582,
    23801, 118949, 36485, 94075, 66405, 41102, 170988, 50939, 63911, 101438, 243067, 23673, 76039,
    241186, 76428, 55830, 136898, 219575, 76822, 28754, 155779, 236810, 161270, 92596, 51397,
    170547, 54645, 243287, 34379, 82578, 146584, 251522, 165296, 170618, 100598, 57727, 166110,
    232401, 249467, 261411, 176771, 221968, 134971, 28954, 121393, 166764, 236875, 219816, 40438,
    24436, 53360, 56961, 11238, 184232, 64977, 101211, 185342, 269937, 11958, 11971, 197879,
    240874, 236887, 183647, 243204, 65591, 56667, 232750, 260889, 261921, 15440, 171351, 52022,
    138885, 101332, 51555, 13580, 111682, 165693, 24678, 106429, 195517, 138708, 147410, 106501,
    12747, 128578, 258580, 122565, 251160, 253382, 39701, 14082, 24179, 129700, 203836, 67516,
    176732, 207375, 118156, 25976, 25995, 163664, 16017, 5194, 192694, 16104, 261007, 272304,
    263680, 148741, 278757, 278775, 279363, 249668, 259264, 16374, 116587, 279380, 139875, 248841,
    167766, 163797, 44765, 6556, 17538, 279399, 279409, 249857, 279427, 261335, 95493, 279454,
    259477, 95555, 157698, 54267, 278205, 128894, 259616, 233807, 217973, 19175, 279466, 279473,
    279312, 279348, 279500, 278270, 279519, 279522, 174706, 279549, 239458, 279566, 141759,
    245952, 256816, 279583, 274213, 175101, 279599, 279613, 47551, 209952, 219031, 47591, 261693,
    111453, 50135, 119501, 108952, 279620, 219158, 246789, 279644, 279656, 256154]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [219398, 40285, 29816, 153139, 224837, 214848, 27682, 76084, 206929, 111647, 33734, 261613,
    34743, 170146, 27975, 219681, 190026, 251595, 37301, 83572, 262147, 224400, 159519, 13553,
    25657, 173569, 78584, 67182, 127537, 10150, 28386, 23809, 55992, 56174, 91854, 1484, 64171,
    76268, 80802, 243104, 226238, 173338, 114284, 155221, 243270, 260850, 2485, 262214, 120821,
    25241, 271311, 247390, 24421, 120877, 165403, 225107, 56460, 230093, 250537, 54131, 58490,
    253205, 94219, 271208, 152219, 42613, 274892, 243670, 66175, 166439, 165126, 69779, 279665,
    273133, 216656, 70264, 157112, 162052, 279686, 218614, 278449, 248661]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40285, 64, 54901, 158855, 53932, 242770, 241986, 50907, 83213, 34798, 206929, 64622, 127031,
    261613, 214848, 22794, 1484, 118383, 37301, 55023, 136971, 134145, 55992, 247067, 83572,
    224400, 24421, 88708, 262590, 13553, 58490, 253310, 195390, 32113, 260707, 127398, 120564,
    63991, 112106, 249276, 261465, 77234, 226238, 173338, 41489, 104598, 261402, 226362, 12339,
    262147, 29005, 247390, 120877, 12369, 278027, 136957, 57199, 234950, 131432, 166795, 250537,
    260905, 253205, 231811, 112787, 78477, 106389, 67071, 147710, 256359, 77892, 216656, 70264,
    278253, 141243, 278303, 73696, 262515, 135957, 279251, 278463, 279698]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40285, 261384, 64, 54901, 158855, 9123, 53932, 9508, 242770, 214794, 91394, 241986, 33735,
    176299, 206929, 64622, 200154, 261613, 34798, 99549, 235636, 224045, 446, 170146, 133620,
    23607, 31684, 173569, 78584, 37301, 279713, 136971, 83742, 91854, 1484, 146809, 243457,
    166266, 152219, 118383, 103501, 260707, 127537, 127398, 1669, 91918, 104468, 112106, 249276,
    261465, 173338, 155221, 41489, 261402, 2485, 262214, 29005, 247390, 258615, 104907, 57195,
    90192, 165584, 159519, 253205, 42577, 114649, 78477, 106389, 129695, 147710, 32113, 66454,
    264382, 160889, 73622, 73696, 260218, 261205, 97845, 47449, 262515]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [54779, 34144, 219398, 54797, 153139, 64, 242770, 27682, 34743, 22761, 75631, 446, 111647, 9833,
    190026, 243100, 251595, 214794, 99549, 83101, 246968, 127398, 215244, 159519, 13553, 152219,
    23809, 104468, 76268, 155221, 25401, 249474, 54131, 84238, 25657, 42613, 112787, 165126,
    279665, 244597, 81789, 61825, 248661]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [26, 9110, 52900, 29816, 22527, 30957, 50712, 80349, 219412, 242787, 235477, 34211, 251508,
    22637, 27682, 37855, 30041, 100652, 30003, 54970, 246940, 33734, 9458, 31415, 224837, 76084,
    37254, 706, 9729, 120008, 170043, 131662, 22968, 224023, 236154, 41030, 27975, 75870, 513,
    111891, 9555, 80363, 52761, 27834, 173133, 232528, 83241, 184143, 271057, 265752, 120367,
    164572, 279728, 120380, 243104, 256867, 48457, 27875, 23673, 10463, 35832, 1172, 164725,
    56038, 120501, 158996, 64681, 113835, 234848, 215118, 183848, 41136, 154014, 251595, 83301,
    127537, 236698, 127415, 64198, 119521, 33860, 144454, 173162, 164715, 247045, 117883, 81059,
    83450, 219681, 50971, 190043, 99610, 50330, 31295, 10544, 257203, 50407, 85543, 729, 224952,
    164765, 136198, 235675, 64293, 84055, 1443, 56174, 136898, 28435, 136672, 243067, 219626,
    63927, 41193, 247067, 159314, 112251, 55992, 80426, 76341, 109740, 1193, 104509, 219575,
    28754, 65038, 165152, 48503, 2223, 226270, 77267, 76580, 224867, 236584, 172879, 262147,
    121393, 103542, 138018, 145821, 235682, 215720, 153591, 102918, 152123, 56961, 89929, 64854,
    105088, 221561, 215474, 65868, 82617, 247369, 247390, 134181, 42216, 77395, 166764, 40438,
    279746, 163497, 151989, 260756, 191843, 272348, 247438, 200196, 184234, 128152, 172881,
    101237, 104728, 197879, 51894, 58413, 267591, 48720, 200281, 250537, 278699, 57441, 13553,
    25657, 219831, 51555, 42603, 106315, 118943, 177092, 156612, 165813, 123141, 123165, 51626,
    36472, 28686, 243830, 67330, 191788, 171651, 219721, 196250, 119072, 165218, 112346, 147008,
    54645, 11562, 78042, 54071, 127714, 41454, 144158, 262137, 221961, 2408, 100598, 147459,
    57727, 88883, 247097, 127768, 133638, 176469, 271125, 35940, 101574, 43134, 42153, 153165,
    90060, 164952, 11698, 65947, 261639, 121044, 161641, 222539, 272853, 65478, 136698, 98710,
    247464, 173487, 81301, 92254, 77432, 183647, 88492, 207447, 4443, 106073, 42456, 4501, 184221,
    110143, 58823, 271189, 93178, 138200, 57409, 131432, 216010, 279765, 67966, 106282, 243653,
    68031, 267644, 176972, 68616, 24633, 111682, 48799, 41849, 112787, 261305, 3985, 2975, 279790,
    173883, 156305, 274892, 209374, 156327, 115330, 106429, 23801, 122459, 166418, 66222, 147410,
    166439, 200411, 12747, 231824, 12784, 183661, 94007, 248729, 87659, 24771, 153008, 170930,
    66346, 114859, 78682, 221630, 86456, 81015, 68312, 53506, 211434, 224387, 39733, 104041,
    48941, 67516, 93444, 103635, 118156, 3185, 4331, 112509, 64753, 117938, 152746, 279801,
    243270, 247325, 14193, 120933, 131912, 196284, 247117, 11620, 64959, 109777, 101211, 49941,
    87450, 104869, 243204, 65611, 247565, 279811, 243788, 36288, 242361, 198232, 223667, 267398,
    58271, 3643, 200242, 4492, 135227, 279839, 43461, 267493, 203257, 99776, 3735, 231776, 122971,
    12671, 54121, 41800, 115285, 101797, 3876, 42532, 175766, 42551, 132464, 106303, 147644,
    271208, 110218, 177606, 253414, 112833, 191973, 276401, 66969, 66175, 147670, 279851, 256355,
    67182, 25807, 28670, 80999, 247632, 51636, 66373, 86465, 177169, 118423, 165897, 68355,
    171718, 58574, 251090, 77802, 122836, 128608, 247672, 163664, 34379, 65776, 221968, 128136,
    28303, 121222, 29116, 115167, 186023, 197019, 118199, 247218, 3688, 185772, 113867, 98990,
    41817, 173860, 93228, 243823, 121742, 115364, 219872, 279857, 67071, 4166, 253349, 110286,
    68193, 86381, 170881, 132529, 25846, 32566, 90373, 94075, 220379, 4272, 165116, 279885]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [69421, 279897, 216333, 272510, 279911, 15839, 94525, 279930, 279943, 272530, 189234, 190446,
    116101, 275182, 279958, 279977, 5173, 279985, 204114, 280005, 278062, 184762, 209500, 244323,
    280021, 206503, 244341, 5340, 249668, 273103, 244375, 70143, 238645, 280044, 259264, 280050,
    280076, 280092, 280102, 280113, 233330, 162863, 174161, 280140, 233371, 280148, 116587,
    182110, 149044, 203477, 16617, 90656, 247684, 116733, 280160, 209530, 208150, 266453, 244488,
    247738, 107562, 79049, 110678, 244543, 44553, 244547, 280188, 280206, 182195, 272397, 272612,
    280221, 280235, 247767, 273391, 182215, 5714, 280252, 186658, 248841, 162052, 116982, 5886,
    280269, 259354, 178617, 167766, 247848, 81789, 216988, 52299, 44796, 71502, 140295, 280279,
    280303, 271638, 256625, 280318, 279399, 279427, 26376, 280325, 95493, 271690, 17712, 280343,
    280360, 272267, 280378, 208544, 45426, 155425, 271767, 265556, 268468, 6983, 45512, 87974,
    220753, 280388, 280407, 135515, 280420, 157680, 182397, 157698, 259511, 17814, 280442, 280458,
    208631, 144040, 280469, 145093, 278207, 280480, 280507, 140470, 280527, 280541, 172049,
    161488, 259610, 259616, 182430, 7245, 259650, 280549, 280575, 18014, 280584, 272556, 154820,
    95573, 268495, 72035, 150041, 88648, 280600, 102036, 39828, 280619, 18092, 168125, 272708,
    217573, 157929, 168181, 280627, 280644, 280667, 140734, 272565, 270252, 280674, 72386, 179416,
    280702, 60628, 248256, 271961, 270988, 179455, 235369, 60696, 248292, 146548, 200557, 280716,
    249994, 260043, 72977, 269211, 280730, 35175, 280751, 8107, 130704, 280755, 168558, 194121,
    277204, 278253, 277243, 158431, 46479, 280781, 280798, 160337, 280805, 19205, 280827, 199180,
    279500, 19297, 280845, 280860, 280864, 279522, 280892, 54318, 239394, 229021, 245714, 158616,
    222099, 280911, 182619, 280912, 280940, 275554, 266558, 81967, 19646, 248347, 182635, 248359,
    248371, 134469, 73363, 194332, 172363, 19806, 46981, 172372, 189703, 172384, 269310, 19826,
    29612, 169097, 280951, 47067, 267287, 180016, 272089, 280964, 245938, 125837, 280978, 239596,
    20027, 47118, 73507, 49233, 281000, 281020, 281024, 281044, 221136, 218479, 97203, 229235,
    221724, 281065, 47214, 130800, 281087, 176123, 180089, 281096, 281113, 281125, 281149, 281158,
    180158, 126076, 27061, 274213, 281183, 237233, 180166, 277589, 143813, 199432, 33336, 281185,
    281213, 276068, 99441, 272137, 180510, 20794, 108317, 97746, 108362, 20881, 108446, 85808,
    126264, 199591, 281220, 281240, 169471, 110883, 272174, 281261, 281264, 281289, 62613, 279613,
    194677, 261220, 281296, 126327, 266613, 210562, 88220, 281314, 262515, 172493, 281331, 113495,
    30824, 281356, 88823, 40193, 281367, 277867, 281390, 246677, 75023, 278525, 281395, 265906,
    200765, 200007, 241956, 182917, 80084, 176212, 281420, 281439, 278437, 142780, 109221, 27341,
    206709, 248617, 281445, 281468, 176241, 129294, 49831, 224828, 246837, 182969, 221386, 103363,
    169930, 248661, 281486, 175403, 221435]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [75385, 54779, 22264, 50197, 102199, 40891, 40872, 75609, 214818, 22568, 98402, 38310, 50236,
    63360, 29858, 50802, 55331, 9331, 9503, 267, 52556, 27949, 34766, 48195, 27788, 100772,
    170178, 246968, 75582, 153139, 219489, 143055, 100633, 91433, 188627, 271103, 270126, 131630,
    248696, 109532, 55024, 369, 175411, 82051, 155273, 55599, 75884, 136960, 22893, 1038, 215147,
    55752, 30057, 215591, 28642, 243406, 1002, 80546, 155465, 76327, 1463, 64171, 53032, 170380,
    76140, 265340, 81132, 81149, 105050, 240349, 38006, 101355, 43638, 13779, 256932, 90333,
    276417, 220321, 248799, 177155, 25867, 41996, 185816, 80739, 64273, 127393, 10269, 98600,
    64028, 23382, 76616, 1161, 1239, 10442, 55822, 83331, 144850, 1615, 152019, 55846, 188676,
    112085, 55889, 82232, 88676, 112106, 111263, 109899, 190094, 154073, 49673, 137988, 89978,
    99972, 272465, 89652, 82416, 67616, 31873, 188783, 51245, 185934, 165391, 267428, 188948,
    134631, 155562, 65445, 50376, 37930, 99736, 48702, 114401, 230876, 121480, 42278, 105038,
    56610, 185342, 121182, 269936, 278027, 11406, 81473, 132508, 221496, 32473, 29296, 201580,
    211397, 272480, 152081, 192050, 105684, 172737, 216103, 192371, 251833, 115484, 251164, 15061,
    281495, 36485, 53257, 93418, 14109, 67593, 57616, 216740, 247754, 281510, 116851, 167740,
    139859, 281532, 149382, 281537, 160090, 5850, 244593, 167815, 269237, 272006, 19781, 96996,
    245814, 37529, 19810, 281560, 152676, 281571, 47077, 150964, 205171, 269373, 47169, 248570,
    281592, 281608, 210724, 98018, 126722, 281631, 281633, 281651, 269889, 281668, 195195, 248630,
    117633, 281686, 281703, 234805]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [52518, 127122, 91450, 83084, 127, 54878, 50749, 137151, 219469, 191282, 50901, 172814, 1022,
    111504, 28449, 10560, 82216, 9549, 30164, 243048, 160553, 201462, 120248, 224315, 10116,
    28147, 55611, 266017, 55765, 37589, 91781, 76624, 104404, 87132, 238173, 265762, 98815, 64895,
    247276, 240273, 240819, 247449, 113902, 105706, 190167, 102776, 201019, 128657, 37477, 88580,
    220491, 216774, 193038, 263976, 107616, 162070, 221291, 221307, 221334, 188493, 98304, 29804]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [52518, 127122, 83084, 90896, 127, 27617, 54878, 50749, 137151, 219469, 40990, 41168, 9234,
    91713, 111504, 28449, 10560, 50901, 82216, 63407, 37589, 88951, 160553, 64895, 224315, 91660,
    56195, 41117, 28147, 55611, 55676, 55765, 91781, 201462, 57961, 84310, 113902, 270341, 105706,
    201019, 271235, 271250, 128657, 216774, 107577, 107616, 116900, 221291, 221334, 188493,
    117756, 29804]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [90896, 54797, 242675, 246910, 143, 34743, 52528, 27925, 203545, 246989, 50749, 54878, 137151,
    27430, 113809, 40990, 10560, 27617, 83387, 41168, 63407, 101089, 23809, 240809, 270341,
    271250, 91660, 56195, 28035, 39149, 114344, 120586, 136917, 243011, 64180, 55676, 37591,
    91781, 10872, 76255, 159384, 185486, 197907, 28966, 181655, 2710, 247449, 41737, 201462,
    42888, 93323, 135345, 271235, 243752, 128657, 37477, 216774, 247722, 216909, 116900, 245798,
    218244, 205139, 281722, 125768, 248406, 248857, 246668, 221334, 188493, 47999]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [52518, 50781, 127122, 91450, 83084, 90896, 54797, 27925, 242675, 34743, 54878, 137151, 27430,
    219469, 40990, 203545, 113809, 50901, 83387, 10560, 41168, 172814, 82216, 63407, 9549, 27617,
    1022, 91660, 56195, 10116, 28147, 30164, 136917, 31405, 265762, 215223, 64895, 185486, 240819,
    247449, 201462, 28263, 13950, 15568, 243752, 37477, 216774, 193038, 248830, 263976, 216909,
    244570, 116900]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70c0 : List Nat :=
  [50197, 90896, 27481, 246910, 22568, 40872, 248672, 127067, 119874, 129946, 27788, 9331, 34766,
    91433, 50802, 80537, 127142, 52528, 27676, 214848, 40945, 158871, 258499, 232081, 104109,
    83156, 48284, 267, 31109, 50749, 55117, 164412, 9992, 29858, 50236, 131595, 241972, 27617,
    267312, 134857, 143055, 200188, 271103, 281741, 136960, 211021, 64171, 41339, 222190, 98486,
    214892, 163393, 281751, 788, 64618, 41168, 35289, 55024, 225890, 270126, 75884, 41117, 22893,
    39149, 91781, 243039, 83395, 146808, 131626, 55558, 49563, 64273, 114344, 28408, 1463, 55676,
    155476, 111914, 83572, 10560, 83347, 263241, 196726, 82051, 369, 164701, 91660, 101439, 83387,
    31346, 240809, 200894, 101089, 1038, 136917, 160534, 112106, 32197, 260732, 55752, 144860,
    152029, 64180, 127352, 28386, 37608, 1417, 219706, 10442, 219638, 91713, 160553, 161270,
    160955, 113902, 10269, 10838, 64028, 170510, 55884, 114284, 160608, 89957, 137988, 101479,
    87168, 173387, 281769, 12296, 251148, 176784, 31873, 271311, 185920, 267428, 134631, 247410,
    105050, 11927, 236254, 35969, 186207, 66770, 237133, 155113, 227017, 4523, 197903, 262556,
    260835, 166830, 32441, 67919, 224988, 48584, 121722, 53480, 82660, 122634, 84310, 225928,
    270341, 195535, 80739, 56195, 170988, 80802, 197001, 190094, 49673, 41503, 225069, 80654,
    99972, 247087, 23979, 12993, 41597, 56277, 171150, 185514, 247347, 176770, 234981, 2551,
    120821, 81247, 25241, 85930, 13050, 260804, 53360, 249089, 220082, 24451, 99736, 86403, 56610,
    39332, 38869, 278027, 56667, 85476, 3628, 36320, 191379, 147606, 51956, 267577, 122292,
    112714, 224882, 175740, 184250, 13523, 198278, 132446, 49713, 39522, 114599, 93940, 166860,
    122361, 267508, 53176, 54173, 37451, 3961, 105514, 138948, 249395, 195517, 278721, 191759,
    263408, 77634, 78623, 80976, 90333, 276417, 28642, 123125, 114811, 270166, 92459, 271223,
    132187, 135345, 271235, 271250, 57616, 64487, 80793, 219945, 209222, 154221, 1763, 24329,
    92615, 156076, 173373, 271118, 28910, 83760, 251522, 92712, 66539, 91031, 102879, 163318,
    249080, 102638, 165403, 225107, 83710, 114401, 147335, 57101, 121491, 64977, 272358, 39323,
    129617, 251756, 42327, 252767, 42390, 240874, 281783, 43315, 223656, 15352, 256317, 42478,
    281794, 13398, 92347, 92360, 13415, 136751, 210083, 43445, 243590, 148257, 42509, 138550,
    14624, 210199, 88522, 92408, 103628, 3720, 58346, 257890, 131419, 148008, 98745, 87521, 39519,
    83902, 128406, 68569, 58874, 216029, 110178, 138247, 209139, 94219, 138935, 148108, 231811,
    165693, 147656, 198289, 12693, 12719, 257633, 24699, 144759, 166412, 41887, 253325, 115382,
    14856, 191731, 52091, 34013, 13779, 220321, 211399, 270140, 67304, 147728, 238307, 251164,
    15091, 36485, 93422, 100015, 14109, 103023, 4862, 4867, 84427, 271347, 115931, 267759, 202758,
    202161, 271366, 281810, 236914, 272381, 237387, 244264, 272304, 271410, 267896, 154594,
    271438, 214479, 279665, 139588, 16425, 167311, 281837, 70264, 216774, 278170, 157143, 167740,
    116900, 211586, 107709, 167815, 272406, 5942, 256532, 278507, 279409, 261048, 6585, 268360,
    268373, 281853, 281871, 233705, 281873, 276922, 276949, 275450, 281893, 128848, 281916, 86591,
    281934, 168000, 281949, 281955, 281968, 244967, 272695, 277039, 221704, 268520, 124267, 95696,
    72338, 158044, 140750, 264301, 271003, 269079, 281989, 46342, 179490, 282012, 282025, 282039,
    282055, 18943, 269195, 282069, 245662, 234144, 240662, 269222, 8068, 81889, 260053]
private theorem eq70c0 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1)
  c70c0 = m70c0 := by decide +kernel
private noncomputable def c70c450 : List Nat :=
  [282084, 282101, 223102, 277179, 282122, 282128, 199044, 52314, 282145, 277252, 282164, 282182,
    282200, 278270, 278274, 282212, 174706, 277337, 202355, 282229, 282254, 84960, 174780, 46862,
    152601, 46912, 218201, 239568, 282257, 277362, 282286, 282296, 245798, 274149, 37529, 143781,
    281722, 245916, 150964, 248406, 248857, 248426, 275812, 47169, 79834, 249036, 282305, 20701,
    282325, 201152, 272115, 282351, 180563, 182824, 251482, 20934, 271023, 282354, 272146, 88158,
    282380, 47551, 74526, 272183, 262938, 277807, 248545, 196143, 195004, 27320, 126730, 126785,
    221334, 188493, 281651, 131007, 47999, 136116, 133573, 117756, 234805, 63079]
private theorem eq70c450 : m70c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1)
  c70c450 = m70 := by decide +kernel
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1)
  (c70c0 ++ c70c450) = m70 := (fastChain eq70c0 eq70c450)
private noncomputable def c71 : List Nat :=
  [54779, 34151, 102199, 40257, 98402, 83084, 221441, 9234, 214818, 48195, 75582, 54910, 145375,
    85431, 100633, 33562, 9489, 63331, 219439, 55184, 170178, 63360, 48317, 63536, 127267, 153139,
    82216, 27949, 188627, 52556, 282386, 63426, 28449, 219469, 215063, 246968, 171004, 206003,
    34524, 243102, 102409, 64337, 76456, 100911, 51054, 215215, 10765, 219489, 55599, 1002,
    104921, 127393, 55765, 111504, 64895, 269936, 242982, 224315, 1666, 28142, 23809, 215147,
    76327, 55822, 2149, 160499, 56016, 30057, 82232, 1325, 88676, 120517, 154073, 272465, 89652,
    224429, 121480, 11406, 175724, 78296, 66870, 215591, 243398, 13881, 135059, 31300, 10166,
    1239, 1615, 188676, 112085, 170380, 55889, 41252, 234901, 80901, 166733, 267373, 31727,
    191668, 28532, 145855, 65445, 93647, 136231, 11239, 39304, 11887, 38006, 131973, 118057,
    11365, 104004, 66752, 207166, 147922, 251683, 213805, 58277, 240405, 93126, 93760, 90179,
    243391, 232750, 3790, 93842, 87537, 66918, 225026, 206460, 52845, 175802, 132480, 202694,
    81473, 256932, 30517, 270321, 248799, 25867, 49966, 59075, 67593, 282409, 241796, 272527,
    167046, 206489, 69779, 227329, 44147, 257475, 247754, 116851, 216966, 45302, 269130, 269293,
    19810, 187713, 269373, 269404, 270849, 206544, 189840, 33378, 282420, 269663, 272590, 269731,
    272220, 109266, 126774, 272247]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [54779, 34151, 40257, 9234, 49460, 52956, 221441, 214818, 120, 100725, 83084, 164229, 219439,
    37272, 37301, 127267, 54873, 85431, 145375, 151946, 63331, 154030, 63536, 146432, 48317,
    111536, 456, 55184, 22990, 63426, 179, 28104, 27801, 908, 31402, 136148, 91504, 171004, 34524,
    120517, 219469, 49479, 10150, 197652, 11038, 237912, 263456, 91771, 23362, 41242, 76355,
    76456, 252772, 104921, 89522, 127393, 28142, 203231, 215147, 120586, 1085, 30165, 202551,
    23693, 41252, 887, 271271, 267373, 3486, 224429, 38977, 11887, 131973, 175724, 235010, 237199,
    87537, 138927, 41946, 78663, 248799, 41952, 190166, 242807, 113809, 224315, 164656, 1666,
    63911, 135059, 31300, 215162, 76616, 1064, 83331, 56018, 1617, 261631, 89978, 65186, 207102,
    235990, 234901, 92729, 31727, 120987, 224400, 181657, 191668, 147175, 65445, 93647, 191857,
    131177, 39304, 38006, 118057, 11406, 104004, 243368, 207166, 83868, 128329, 105350, 93126,
    14590, 81451, 262590, 3790, 220180, 93842, 58922, 66918, 206460, 148055, 262337, 106320,
    202694, 177642, 175612, 13881, 272480, 92433, 49966, 148515, 244139, 206489, 266323, 44514,
    273357, 149298, 216966, 52888, 271658, 59989, 29536, 187160, 220887, 282436, 269130, 125818,
    19975, 150991, 270849, 143867, 282454, 180445, 241554, 62655, 33418, 272220, 191243, 109191,
    269804, 126774, 221752, 272247]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [54779, 102199, 219398, 40257, 54797, 27588, 63152, 40792, 120, 49460, 9234, 52956, 164229,
    37272, 100725, 127267, 54873, 145375, 179, 22942, 100633, 242807, 146432, 170173, 80272,
    154030, 163288, 153139, 63360, 48317, 63426, 22990, 136148, 219469, 63596, 230634, 246968,
    63911, 908, 34524, 64545, 242982, 31608, 197652, 214082, 109765, 49479, 23362, 37591, 250455,
    243398, 54932, 1002, 104919, 51692, 38707, 203231, 91771, 120586, 41242, 51397, 185486,
    162515, 181657, 56460, 132271, 131177, 11958, 252772, 98925, 14439, 243581, 138885, 171561,
    67246, 113809, 36125, 127968, 1565, 164656, 10859, 202551, 83331, 55830, 56018, 23693, 262537,
    76460, 887, 82268, 226238, 238170, 154073, 155221, 43098, 83785, 31727, 120685, 92162, 243314,
    224400, 120877, 243477, 146998, 56934, 2710, 247449, 38977, 118057, 11971, 236779, 243368,
    147922, 250830, 83868, 237199, 200264, 66870, 133755, 81451, 88537, 115256, 3816, 222477,
    58922, 206460, 159520, 265392, 260942, 257905, 200376, 106328, 77630, 177642, 93263, 93323,
    263456, 114937, 93376, 14021, 25976, 165126, 244098, 90556, 16017, 69779, 220480, 44765,
    52888, 249857, 271658, 59989, 29536, 259939, 282475, 237172, 217973, 224649, 168606, 184479,
    141243, 179744, 223147, 277417, 19810, 282482, 19975, 150991, 270849, 282454, 255387]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [75385, 54779, 102199, 54797, 27588, 98402, 63152, 9234, 119999, 48195, 214818, 145375, 9503,
    27925, 100633, 33562, 146432, 80272, 170173, 153139, 63360, 104135, 27949, 22990, 136148,
    188627, 63596, 246968, 49479, 242982, 250455, 10765, 91834, 34743, 214082, 242807, 63407,
    113809, 1002, 63911, 155465, 91771, 215147, 37591, 76406, 215215, 175411, 243406, 120586,
    1064, 55822, 55830, 30057, 188676, 76460, 272465, 185486, 38977, 252772, 189110, 14439, 66870,
    282497, 203369, 48433, 23809, 76327, 1239, 231683, 243011, 83331, 262537, 82232, 28812,
    261720, 163475, 243314, 181655, 65445, 50376, 243477, 2710, 56460, 131177, 87040, 48702,
    247449, 230876, 153754, 42278, 131973, 11406, 243368, 147922, 40516, 200772, 251683, 58277,
    243391, 88537, 77630, 81473, 175612, 42888, 263447, 78663, 248799, 115513, 281495, 243752,
    67593, 43939, 282409, 247754, 244593, 113309, 44765, 248229, 259939, 269130, 282524, 245814,
    19810, 19975, 97657, 33378, 282420, 103347, 248570, 248630, 118846]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [54779, 102199, 219398, 90896, 27481, 214794, 54797, 27588, 143, 246910, 119874, 164229, 80276,
    63152, 40792, 200154, 153139, 119999, 100725, 242807, 52956, 9234, 232081, 50236, 22646,
    40945, 55078, 104143, 55117, 52528, 63360, 50739, 83156, 34743, 248672, 127067, 113809,
    145375, 55024, 111647, 164412, 54381, 104109, 170173, 242866, 63172, 22942, 22761, 163288,
    9934, 211021, 9966, 146432, 196774, 136620, 246968, 22990, 100633, 63596, 242982, 271103,
    23510, 41172, 10560, 109765, 143055, 155465, 170359, 64545, 131626, 91771, 155476, 76406, 788,
    190026, 98486, 55372, 158871, 80537, 27951, 114344, 1416, 188676, 1617, 250455, 114125,
    153996, 33709, 214082, 54932, 1002, 38486, 23809, 37591, 31608, 83387, 104919, 37890, 120586,
    76255, 23277, 243048, 215244, 41485, 51692, 91660, 101089, 39149, 1038, 37608, 76039, 64487,
    80793, 1064, 10859, 91781, 76268, 262537, 155221, 243127, 185486, 260804, 152924, 56460,
    53360, 137733, 132271, 2723, 131177, 243581, 247586, 224988, 243406, 48435, 1565, 50939,
    63911, 260732, 89556, 243019, 55846, 64180, 55676, 188701, 161270, 160955, 49673, 160608,
    282538, 43098, 243314, 2627, 133717, 247410, 272989, 24451, 247125, 247449, 11958, 11971,
    39417, 14439, 191379, 237965, 136751, 66870, 243391, 43492, 15440, 197903, 13523, 166830,
    90267, 265392, 138885, 42579, 152219, 3918, 42613, 148108, 106320, 15487, 54173, 165693,
    77630, 256932, 122634, 67246, 90333, 84310, 276417, 203369, 114811, 270341, 105684, 13950,
    36485, 41996, 25976, 165126, 25995, 113058, 36125, 127352, 56195, 127968, 170988, 23047,
    231683, 136917, 83331, 144860, 55884, 159384, 249281, 2202, 243234, 173703, 81097, 252790,
    92596, 221549, 80654, 51397, 112356, 38785, 2361, 23979, 146584, 56277, 251522, 170618,
    247347, 251148, 102879, 249080, 51245, 11208, 243477, 87040, 114401, 11238, 42278, 86403,
    105038, 50389, 56610, 185342, 173257, 240874, 170753, 236887, 243368, 43315, 147922, 250830,
    83868, 200264, 147606, 3656, 52592, 176623, 248983, 122292, 210199, 88522, 103628, 3720,
    88537, 148008, 224882, 83902, 68571, 165584, 3816, 222477, 260835, 243643, 67971, 206460,
    159520, 166850, 101332, 121722, 53176, 200376, 258838, 282497, 177642, 78623, 80990, 123125,
    85706, 42888, 14938, 152269, 77679, 84351, 253127, 82457, 211397, 77708, 272480, 166564,
    270140, 93323, 243734, 271223, 278741, 114937, 93376, 115513, 251164, 4236, 14021, 185816,
    66405, 93422, 251183, 210154, 176748, 53534, 244090, 115931, 244098, 202175, 282556, 209411,
    237387, 90556, 16017, 244231, 237416, 244264, 5194, 272304, 282568, 69779, 119642, 279665,
    220480, 171910, 216774, 247726, 44475, 157143, 116900, 17030, 162085, 244593, 247819, 113309,
    44765, 256532, 282584, 278507, 279409, 261048, 71553, 220643, 282596, 281989, 245662, 240676,
    237172, 81889, 282101, 282524, 174678, 224612, 217973, 282611, 19192, 224649, 30732, 282145,
    277252, 61398, 282164, 141231, 282182, 282625, 282642, 184479, 278270, 278274, 174706, 277337,
    202355, 282659, 279549, 282683, 245798, 245814, 277417, 19810, 282482, 282701, 83042, 245875,
    282715, 248389, 245912, 248406, 248857, 150991, 79834, 277551, 26977, 79894, 153098, 9039,
    282721, 277629, 249036, 282737, 246305, 282764, 251482, 62505, 277807, 248570, 281596, 40691,
    266814, 282772, 246789, 175298, 113692, 282789, 256092, 47999, 281686, 109379, 85259, 248887,
    256218]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [75385, 50197, 27430, 48223, 40872, 129946, 98402, 136148, 50802, 9331, 34766, 203545, 33566,
    22568, 91433, 27788, 50223, 267, 91834, 214848, 127142, 28408, 29858, 112085, 137151, 240,
    99549, 242948, 136960, 215147, 175411, 164701, 64273, 28035, 34292, 30057, 65445, 28642,
    82051, 446, 369, 120543, 28373, 164656, 155273, 55752, 1463, 1280, 41503, 225069, 137988,
    120821, 185920, 181655, 249089, 153754, 39332, 243346, 189110, 186207, 66770, 159482, 227017,
    198269, 92412, 81473, 77634, 93263, 67593, 282813, 248229, 234144, 37531, 248430, 282325,
    103347, 180563, 281651, 248630]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [22271, 46, 127129, 129946, 120, 258481, 91504, 136148, 214848, 179, 27788, 9331, 131042, 50802,
    242824, 29858, 34524, 164289, 258516, 146808, 242, 82051, 369, 28408, 64171, 130398, 159519,
    29963, 75657, 23693, 31480, 133729, 56518, 262556, 122361, 249507, 219469, 64273, 101439,
    170506, 153580, 104468, 219638, 197001, 137988, 211970, 127626, 165296, 83710, 37995, 25361,
    198278, 58436, 58922, 278715, 253205, 84265, 260942, 13580, 257905, 48584, 37451, 251551,
    271438, 52888, 249857, 271652, 268373, 59995, 154962, 279312, 262635, 218614]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [75385, 22271, 46, 127129, 27430, 136148, 131042, 120, 446, 164289, 137151, 75631, 63251,
    127142, 82051, 242770, 35306, 22581, 242948, 28408, 75657, 104962, 23693, 76843, 99549,
    101438, 155265, 76355, 10872, 34337, 209988, 42037, 92183, 202494, 133729, 83710, 25361,
    59061, 115576, 245952, 262635, 256816, 49446]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [75385, 46, 50197, 30986, 27430, 127129, 50802, 99635, 98402, 33566, 75631, 75583, 27788, 267,
    34766, 446, 91834, 137151, 242770, 203619, 99549, 22581, 369, 243002, 242948, 240, 29963,
    136960, 34292, 76990, 28373, 28035, 101439, 155273, 1463, 104468, 1280, 76843, 170428, 42037,
    65445, 134978, 153754, 201462, 186203, 66770, 78323, 198269, 59061, 105817, 115576, 53257,
    129700, 198425, 113285, 248229, 212931, 282819, 217948, 79649, 205398, 103347, 248630, 75281]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [75385, 54779, 50197, 102199, 90896, 27430, 27588, 214794, 54797, 50223, 98402, 40872, 119999,
    63172, 246910, 27788, 80272, 232081, 55078, 40945, 267, 34766, 145375, 50802, 203545, 52528,
    104143, 63360, 83152, 29858, 446, 33562, 50236, 170173, 137151, 54945, 109532, 63407, 146432,
    143, 34743, 170178, 9966, 188627, 246968, 100633, 153139, 242982, 100763, 143055, 246999,
    104109, 10560, 246989, 91834, 22646, 242807, 55038, 113809, 369, 745, 214082, 76384, 83387,
    41168, 240, 1002, 215147, 112085, 100266, 175411, 242948, 155273, 37591, 91660, 136960,
    155465, 1463, 51397, 42037, 102819, 159482, 14447, 243581, 28642, 243406, 164701, 38486,
    50939, 28035, 101439, 101089, 37890, 1038, 23809, 114344, 131770, 1161, 1064, 10442, 55846,
    30057, 188676, 1617, 10872, 76140, 147213, 225069, 185486, 28966, 51437, 4371, 41485, 247400,
    65445, 56460, 131111, 186203, 39417, 200772, 251683, 237965, 66870, 243391, 247586, 166470,
    122634, 90333, 111622, 105684, 105756, 53257, 41996, 185816, 120543, 56195, 127968, 28373,
    39149, 135059, 120586, 1416, 98600, 64028, 55822, 136917, 243011, 83331, 55676, 219638, 76268,
    76843, 171033, 173703, 81097, 215223, 215244, 159404, 137988, 89495, 272465, 65703, 120821,
    25241, 243763, 243425, 90070, 185914, 198146, 51245, 222519, 181655, 31733, 249089, 240273,
    114401, 247449, 38977, 11238, 230876, 41737, 153754, 42278, 201462, 173257, 243346, 11406,
    137568, 66770, 147922, 235075, 191379, 92347, 200264, 198269, 98954, 118256, 186268, 122292,
    210199, 92412, 3720, 77630, 81473, 78623, 123109, 42888, 138738, 211397, 152081, 93323,
    243734, 77045, 251833, 15030, 4236, 173304, 161331, 93422, 15568, 40565, 37477, 282847, 84427,
    43939, 244098, 236915, 282848, 111223, 237387, 202177, 247726, 44475, 216859, 247754, 44521,
    263976, 244570, 244590, 116900, 149382, 160090, 244597, 247819, 248229, 245593, 217948,
    248314, 245662, 61097, 189688, 245798, 218244, 245814, 37531, 205149, 282864, 19810, 282482,
    248389, 245916, 248406, 248857, 194382, 248430, 205171, 282893, 249036, 205398, 246305,
    282906, 282420, 103347, 248545, 248570, 246668, 188413, 282789, 281651, 133535, 248630,
    117633, 246827, 136872]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [22264, 48219, 54878, 91433, 9503, 75582, 27949, 80378, 22568, 50781, 23938, 9331, 172814,
    52556, 248696, 22581, 91022, 37330, 13950, 23382, 127992, 53032, 49673, 89978, 81132, 188783,
    195334, 11958, 248799, 68292, 172737, 248830, 282912, 116851, 254026, 247789, 245791, 146351,
    269373, 248536, 85241, 248887]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [27481, 48223, 9234, 9503, 98385, 91433, 9331, 271103, 281741, 50781, 27949, 98486, 22568,
    52556, 22990, 82051, 170988, 63911, 55752, 91781, 31405, 227017, 136751, 203369, 270341,
    36125, 64273, 64180, 76406, 160955, 49673, 155221, 41503, 188783, 163475, 243477, 53374,
    56610, 11958, 11971, 189110, 40516, 80990, 276417, 248799, 281495, 103023, 244090, 202175,
    116851, 254026, 256532, 248887, 118846]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [246887, 48223, 9234, 75583, 27481, 200154, 9503, 75631, 271103, 29963, 40792, 203619, 98486,
    109765, 22990, 22568, 99549, 22581, 63911, 37330, 195334, 136751, 67246, 203369, 270341,
    104919, 103501, 36125, 170988, 51140, 64180, 11119, 170359, 91781, 170428, 49673, 155221,
    243127, 43098, 243477, 53360, 133729, 11759, 282928, 50389, 56610, 11958, 11971, 36059, 80990,
    106613, 271223, 13950, 115576, 167467, 282948, 254026, 247785, 248243, 212931, 282819, 79649,
    245791, 248887, 118846]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [22264, 48223, 9234, 54878, 9503, 75583, 75631, 27949, 97, 50781, 22568, 99549, 52556, 22990,
    248696, 100684, 22581, 91022, 37330, 23196, 203369, 82051, 103501, 36125, 64180, 170428,
    155221, 243127, 81132, 188769, 57783, 243477, 195334, 11958, 106613, 248799, 13950, 105815,
    248830, 282948, 116851, 254026, 247789, 200470, 245791, 248536, 248887]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo6.R01.PosY
