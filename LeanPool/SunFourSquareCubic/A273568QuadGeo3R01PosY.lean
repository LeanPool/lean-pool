/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R01Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R01.PosY
/-- Packed bitset 0 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask0 : Nat := sunMask% [
  "66fe2349f48563f62f60ff01ccfcdd48f401f0ff09ffffffeffeab42f401ffffff69f4f3f0f62f40f405c1",
  "f701ffffff44f46fd4f40177fff746fcf7c0feff73fff3ccfcff48fcf3f1fdfbg12/40fcf3ffffff61fcf3",
  "f0fffff0fcf3c9fdf3fafef344fcff53fdf3eef623c0f415c0f40fe2f623ccfe89ccf401f0f58fffffffef",
  "feabc4f605ffffffe1f4f3f1fe2fd1f511c5ff45ffffffccfccfd0fc21eff6ab44f4cd61f48f60f489c8fe",
  "cb49f489f0fc8bg10/bb40f4c9ffffff61fcfbf1f6afffffffc1f5a9fff6fbf4f5ef50f4a966f62340f405",
  "42f40f71f5f1ffffff4ff401g12/effeef50f401ffffffe9fcfbf1f73f40f401f1f50ff2f6674ff44f51f5",
  "11fefeaf60f40f44f4cf60f40fd8fc8fccf4fff0ff0fffffffeffeaf40f60fffffffeff4fff0f62f62f6af",
  "e3f72ff2feffffffff51f51f6ef62344ff1555f75f65fe01ccfe896ef623f4ff09ffffffeffefbc4f60fff",
  "ffff75f7f3fff62f44f60fc5ff01f6f66344f64f54f62166f727ffffff62ff6f62f723c8fd8b7ff723f0f5",
  "09ffffffefffab44f5f1ffffff61f5fbf5f7bf51f59fc5f545f6f76755f55fffffff77f73373f73759f51f",
  "71f51fd9fd997bf7fff1f539g10/bb51f511ffffff71f5f3f1f73f57f5f5dff711g12/55f55d76f62350f4",
  "2551f42f70f4f1dffced58f421fff429fffffffffefbg12/71fcfbf0f6af50f529d1f5f1f2f6635fff7f50",
  "f423f6fe23fff40d4ff44fffffffc8fc89fffffff0f489ffffffeffeaf41f429ffffff71f5f3f0f63f40f4",
  "01f1f521f2f66354f54f50f4f1feffabfffffffafd8fffffabd9fdf9faffabf8fd89g10/abfaffabffffff",
  "f9fdfbf8ffafd8fdc9f9fdfffaffebdcffcff8fd9fffffff4ff40760f41ff0f403cffccf4ff447f0f40bg1",
  "0/bf41f403ffffffedfcfbf1f73fd8fcfbd1f513f2f66fffffff50f40367f6ab4ff4cf51f48f73f5bbd9fd",
  "9b4df4abf1f48bffffffefffabg12/61f4fbf1f6af61ff8bc1f58bfbf6fb45fccf51f4cbfff733d9f515d9",
  "ff1ff9fdf1d9fff9fffffffff7bbg10/bbd9fd19fffffff9fff3f9f73fd9f551fbf737fbf773ddf57fd9f5",
  "11eff72350f485c0f40f60f401c8fe89c8fcf1f0ff1fffffffeffeaf4cf445ffffff79f4f3f1f73f40f4f1",
  "d1f51fffffffccfccf76f667eefeeff8fe8fccfc8ff9fd99c8fc89c8fc8bfcfccdffffffeffeabfcfc8fff",
  "ffffe9fcfbf8feafc8fc89c9fd8ffffeebccfccff8fc89f7f633ffffff41f41f61f411cffcdd49f411g18/",
  "63f63fffffff71f4f3f9febf41f411fffffff3f6f7fffffff9fcd96ef62348f40559f40fe8fda9c8fe8948",
  "f421fff609g13/efef3ffffff69f6f3f8feaf6ef663f9f501faf663ccf44f5ff511ffffff51f51551f51f7",
  "9f5b1d9fd99fffffffff73bg10/bb7ff5f1ffffff71f5f3f1f73f55f557d1f511fbf77355fd7g13/cffecf",
  "c8ff9feafe8bccfecffffffff8fe8bg11/bc8fe8bffffffe9fffbf8feafc8fe8bf9ff8bfbfffffcfecfd8f",
  "e8bfff72bfff50dfff50ffffd1bffffabfffd0bfff519g10/abfff709fffffffff5fbfff72ffff509g10/6",
  "bffff5fffffff66f7236ff5454af50f60f541c8fd9d48f541f0f509ffffffefffbb42f511ffffff61f7f3f",
  "8f7af45f5f5fffffff2f76344f54f74f5457fff33c8fc8d40ff0f64f455c8fc8948f405f0ff09ffffffeff",
  "eaf40f401ffffff61fcf3f0feaf40f601c1f701faff6344f44f52f401fefeafdcfc8ddcfcfffefeabddff8",
  "9dffe89fcfc8dfffffffffeabg13/dfcfbfcfeafddfd99fffffffefeeffcfccfddfff96ff6a343f62fffff",
  "fff1f4f1ffffff4ff401f1f409fffffffffefb41f401ffffff61f4f3f1f62f63f6a3fffffff3f6f345f44f",
  "f1f51166f6f7f2f6f740f4ff60f4f1c8fcf94cf4f5f0f4f9ffffffeffefb40f6f1ffffffe5f4f3f0f6ff45",
  "f4f1c1f5f1f2f6f344ffff50f4ff7ff63fffffff4ff44f68f44fccfcffeaf62ff8f40fffffffeffeaf48f4",
  "0fffffff6ff4fffff72f48ff0ff9f5fffef66f4cfcfffffffff7f73fffffff55f55f71f55ddffddd79f5ff",
  "f1ff5g11/bbg12/71f5fbf9ffbf71f55bd9fd9ff3f77bffffff55f599e6f623c0f405cef44fe0f441dbffb",
  "9cffc01f2f419ffffffeffeefc0f601ffffffe9f4f3f0f62fc0ff01c1f501ffffffcff44fdffd11"]

/-- Packed bitset 1 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask1 : Nat := sunMask% [
  "66f62341f40563f62f60ff01ccfcdd48f401f0ff09ffffffeffeab40f401ffffff61f4f3f0f62f40f401c1",
  "f501ffffff44f44f50f40177fff344fcf740fcff71fdf3ccfcff48fcf3f1fdfbg12/40fcf3ffffff61fcf3",
  "f0fffff0fcf3c1fdf3f2fef344fcff51fdf3e6f623c0f415c0f40fe2f623c8fc89c8f401f0f50fffffffef",
  "feabc0f401ffffffe1f4f3f1f62fd1f511c5ff45ffffffccfccfd0f4216ff6ab44f4cd41f48f60f489c8fc",
  "8b49f489f0f48bg10/bb40f489ffffff61f4fbf1f6afffffffc1f589fff6fbf4f5cf50f4a966f62340f405",
  "40f40f71f5f1ffffff4ff401g12/effeef50f401ffffffe9fcfbf1f73f40f401f1f50ff2f6634ff44f51f5",
  "11fefeaf40f40f44f44f60f40fd8fc8f4cf4fff0ff0fffffffeffeaf40f40fffffff6ff4fff0f62f62f62f",
  "e3f72ff2f6ffffffff51f51f66f62344ff1555f75f65f601ccfe896ef623f4ff09ffffffeffefb44f60fff",
  "ffff75f7f3fff62f44f60fc5f701f6f66344f64f54f62166f723ffffff62ff2f62f723c8fd8b7ff723f0f5",
  "09ffffffefffab40f5f1ffffff61f5f3f1f73f51f51fc5f545f6f76755f55fffffff77f73373f73751f51f",
  "71f51fd9fd997bf7fff1f519g10/bb51f511ffffff71f5f3f1f73f55f5f5dff511g12/55f55576f62350f4",
  "2551f42f70f4f1dffced58f421fff429fffffffffefbg12/71f4f3f0f62f50f521d1f5f1f2f6635fff7f50",
  "f423f6f623fff4054ff40fffffffc8fc89fffffff0f409ffffffeffeaf41f401ffffff71f5f3f0f63f40f4",
  "01f1f501f2f66354f54f50f4f1feffabffffffd8fd8fffffabd9fdf9faffabf8fd89g10/abfaffabffffff",
  "f9fdfbf8ffafd8fd89f9fdfffaffebdcffcff8fd9fffffff4ff40740f41ff0f403cffccf4ff447f0f40bg1",
  "0/bf41f403ffffffe9fcfbf1f73fd8fcfbd1f513f2f66fffffff50f40367f6ab4ff4cf51f48f71f59bd9fd",
  "9b49f48bf1f48bffffffefffabg12/61f4fbf1f6af41ff8bc1f58bf3f6fb45f4cf51f48bfff733d9f515d9",
  "ff1ff9f5f1d9fdf9fffffffff73bg10/bbd9f511fffffff9fff3f9f73fd9f511fbf733fbf773ddf55fd9f5",
  "116ff72350f40540f40f60f401c8fc8948f4f1f0ff1fffffffeffeab44f445ffffff71f4f3f1f73f40f4f1",
  "d1f51fffffffccfccf76f667eefeeff8fc8fc8fc8ff9fd99c8fc89c8fc8bfcfccdffffffeffeabf8fc8fff",
  "ffffe9fcfbf8feafc8fc89c9fd8ffffeebccfccff8fc89f7f633ffffff41f41f61f411cffcdd49f411g18/",
  "63f63fffffff71f4f3f9febf41f411fffffff3f6f3fffffff9fc996ef62348f40559f40fe8fd89c8fc8948",
  "f401fff409g13/af6f3ffffff69f4f3f8feaf6af623f9f501faf6634cf44f5ff511ffffff51f51551f51f7",
  "1f511d9fd99fffffffff73bg10/bb5ff5f1ffffff71f5f3f1f73f55f557d1f511f3f77355f57g13/cffe8f",
  "c8ff9fe8fe8bccfecffffffff8fe8bg10/bbc8fe8bffffffe9fffbf8feafc8fe8bf9ff8bfbfffffcfecfd8",
  "fe8bfff72bfff50dfff50ffff51bffffabfff50bfff519g10/abfff509fffffffff5fbfff72ffff509ffff",
  "fffff76bffff5fffffff66f7234ff54540f50f60f501c8fd9948f501f0f509ffffffefffbb40f511ffffff",
  "61f5f3f0f72f45f5f5fffffff2f76344f54f54f54577ff33c8fc8d40ff0f64f455c8fc8948f401f0ff09ff",
  "ffffeffeaf40f401ffffff61f4f3f0f62f40f401c1f501f2ff6344f44f50f401fefeabdcfc8ddcfcfffefe",
  "abddff89dffc89fcfc89fffffffffeabg13/dfcfbfcfeafddfd99fffffffefeebfcfccfddffb967f62341f",
  "40ffffffff1f4f1ffffff4ff401f1f409fffffffffefb41f401ffffff61f4f3f1f62f63f623fffffff3f6f",
  "345f44ff1f51166f6f3f2f6f740f4ff60f4f1c8fcf94cf4f5f0f4f9ffffffeffefb40f4f1ffffff61f4f3f",
  "0f6ff41f4f1c1f5f1f2f6f344ffff50f4ff7ff63fffffff4ff44f68f40fccfcff6af62ff8f40fffffffeff",
  "eaf48f40fffffff6ff4fffff72f48ff0ff9f5fffef66f4cf4ffffffff77f73bffffff55f55f71f519dffdd",
  "d59f5fff1ff1g11/bbg12/71f5fbf9ffbf51f51bd9fd9ff3f77bffffff51f519e6f623c0f405c4f44fe0f4",
  "01d9fd99cff401f0f419ffffffeffeefc0f401ffffffe1f4f3f0f62fc0ff01c1f501ffffffcff44fdff511"]

/-- Packed bitset 2 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask2 : Nat := sunMask% [
  "g217/efffff6fcg41/eg17/6fffdg11/dg17/6ffffefffffeff5g11/dg17/dg35/7g11/5fffff7fffff7ff",
  "7fffff6fffffeg68/7g11/5fffff6ffeff7ff7g14/dg11/dg89/6fffeg13/eg15/eg13/eg17/7fffff6g15",
  "/7f6fff6f6fff7f6ffeeg37/dffffffffeg17/6ff7fff5f7fffffffff5g11/dg13/7g17/dg51/dg13/7g15",
  "/7f7fffefefff6g13/cfffffffffefffffffdg33/6f6g11/dfff7fefffffffffefeg39/eg35/dg11/dg11/",
  "6g41/efffffcfdg33/eg23/cfffffeg13/5g27/cfdg26/effffffdf7g26/7ff7g39/dg79/dg11/dg123/cg",
  "35/dg23/cg31/dg15/dfdg33/dg11/dfdfffffffffdg11/7g89/7g34/effdg47/efffdfeg17/eg87/5f7g2",
  "0/77g47/eg28/effffffffeg53/dg17/dg68/77f7g17/dg44/7ff7g26/7df7ff77f7ffffffffeg11/effeg",
  "29/eg14/6g29/7ff7fffffefffffffffefcg11/eg17/dg29/efffefeg21/dg83/5g17/7fffff5fffff7g11",
  "/6f6g27/cfdg11/eg17/6fff5f7fffffffff5f7fffff7fff5fffff6f6ff7g17/effdg44/7g18/dfdffffff",
  "ff6g12/7g35/dg28/7ffffffdg17/7f7g11/7ffffffffeff4g11/cg15/efdg26/effefff6f6fffffffffdf",
  "5ffffffffeff6ffffffff"]

/-- Packed bitset 3 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask3 : Nat := sunMask% [
  "g223/6g77/dg22/eg101/7fffff6g222/eg29/eg53/7fffff6g76/7g114/dg107/7g17/7g89/dg11/dg11/",
  "eg41/efffffcg35/eg23/cfffffeg70/effffffdg287/dg59/dg47/dg35/dg11/dg23/7g124/eg54/dg107",
  "/5g22/77g47/eg178/77g64/7g35/77g70/7g222/5g17/7fffff5g17/7g29/cg35/5g11/5g11/dfffff6ff",
  "ff7g17/eg47/7g29/6g156/eg35/eg11/dg22/"]

/-- Packed bitset 4 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask4 : Nat := sunMask% [
  "g223/6fcg41/eg17/eg47/dg29/dg47/dg20/6fffffeg80/dg135/eg29/eg53/7fffff7g10/eg47/eg17/e",
  "g114/dg37/efff7g31/dg35/eg105/dg23/eg41/efffffeg35/eg23/cg19/dg27/eg28/effffffdg151/dg",
  "135/dg59/dg119/7g124/eg50/efffdg107/dg22/77g157/dg182/eg11/eg32/eg14/6g50/eg59/efffffe",
  "g105/dg23/5g17/6feg27/cfdg33/dg23/dg10/7g17/eg47/7g20/dffffffff6g12/7g89/7g53/efdg26/e",
  "ffffffeg13/dffffffffeg11/"]

/-- Packed bitset 5 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask5 : Nat := sunMask% [
  "g217/efffff6fcg59/6g15/dg17/7ffffefffffeff5g11/dg17/dg47/5fffff7fffff7ff7fffff6g74/7g1",
  "7/6ffffffff7g26/dg89/efffeg13/eg15/eg13/eg23/eg29/effeg47/eg17/6ff7fffff7g53/dg65/7g15",
  "/7f7fffffefff7g13/cg17/dg47/dg17/eg87/dg11/eg41/efffffcfdg57/cfffffeg13/5g27/cfdg26/ef",
  "fffffff7g149/dg11/dg123/dg59/dg31/dg15/dfdg45/dfdg21/7g89/7g34/eg50/efffffeg107/7g20/7",
  "7g76/effffffffeg53/dg17/dg182/eg11/effeg29/eg14/6g29/7ffffffffefffffffffefcg11/eg17/dg",
  "29/efffffeg21/dg101/7fffff5fffff7g11/6f6g29/dg11/eg17/6fffff7g11/7fffff7fffdfffff6ffff",
  "7g17/eg47/7g20/dffffffff6g77/7g62/dg15/efdg35/7g11/7g11/7ffffffff"]

/-- Packed bitset 6 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask6 : Nat := sunMask% [
  "g217/efffff6g77/dg22/eg107/6g222/eg29/eg59/eg10/eg47/eg17/6g156/6g23/eg59/7g101/dg11/e",
  "g41/efffffcg59/cfffffeg70/eg294/dg59/dg47/dg47/dg148/eg185/7g48/eg178/77g64/7g36/7g70/",
  "7g240/7fffffdfffff7g11/7g95/6ffff7g65/7g29/6g77/7g126/dg22/"]

/-- Packed bitset 7 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask7 : Nat := sunMask% [
  "g223/cf45ff4f4dffefeg29/efffff6dffffffff5f6fffdfe7g26/7ffffefffbf4ff5fffff7fffffd9ffff",
  "fffcffffffffddg13/4ff5dfffffff7g17/dffdfffff7fffff5ff7ff7bfffffbfcffddffff49g13/eg23/5",
  "ffdffffffffeffefffff77g10/dg14/7fff3ffefffffefc5ffeffdg13/cefffffeffdg16/69fffffffeffe",
  "fffef67fffffbg22/73f7ff73f6eff7ff7f7ffeg18/eg10/efffffeff7ffffffff77fffffff73f77f77fff",
  "fffff7f7fff7f77f77ff7feg12/eg34/efffffcffdffffffffe7f7fffdf7ff55f5dg13/ddfdg12/7ffffff",
  "ffdf7dffffddg44/5f7fffdfffffffdg21/7f77ff7f63f5dfffff5f5fffdfcffffffffddfffffffcg11/eg",
  "15/dfffffdfebf55f5ffdg11/5fff7ffffebfffffbfffff7fffffdg23/dfffffffeg18/5fffffdffbf55ff",
  "1ffffffff7fffff6ff5g11/bg10/ddg14/efffffeg14/bfffffbffffffffdfffffeffbfdffddg13/dcffdf",
  "feg10/5ffd5ffdff9fffffbfffffffdfffdffdfdg17/59ffffffffdfffffdf73fddfdg20/7ff73fffffbff",
  "ffffffdf69fffffbffffffffdfffffdfedfffffffeg18/df7fffffebg16/7g11/6ffffffffddfddg10/dg3",
  "0/bfffff9g14/dffbfddfddg14/dffffffffbfefff3fddffdff4ff9g20/cffdg13/eg18/dff3ffdffffdg1",
  "1/dcffdg14/cfedffcfc9ffffd9ffffffffdffdffefeg11/efffffebfffffffeffffffcffbg10/dfffffff",
  "fdcfedffffffff7ff7g14/dg47/5g14/5ffffffff7g16/6ffe7feffcdffffddfedg10/edg25/effffffff7",
  "ffefffdg25/ddfffff7g14/5fd9ffdfdg45/5ffffffffbf55fd5ffffdffffffff77ff7g13/effffffeffbf",
  "feg38/bfffffffeffffffefebg26/efffffff73ffff55ffff59ffffdbg11/dffffddg11/bffff7dg16/73f",
  "fffd1g17/5g121/ccffdff6ffbfeffcdg14/cffdg10/ebfeffeffffffff67fffffcfeffffff5g13/ecfcdf",
  "fefebffefebfdefcdffffffffefebfffffffdfffdffffcdg28/efffefebfddfd9g14/cg14/bfffff7fffff",
  "fffdg14/dffdffdg32/dfffff7ffbg14/5fffff7ffbffffffffef6fffff6fffcfcg15/cfcg14/dff6g15/c",
  "feff55f5ffdffffff7f7ff54ffff76fffffffeg14/eeg10/effffffcfcdg11/bfffff9fffffffeffeg12/b",
  "ffffdffffffffcffcg12/3g47/bg13/7fffffffffbf7fff7g19/7fffbfe6f7bg14/dfddg14/efddfffffff",
  "efffffcff79ffffffffdfffffff7bfd5ffdfdffdffffffffcfffdfffffff"]

/-- Packed bitset 8 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask8 : Nat := sunMask% [
  "g225/cg11/eg29/efffffeg11/6g44/6ff5g11/dg17/dg14/eg32/dfffff7fffff7ff7g11/eg50/dg29/dg",
  "14/7g110/7fffff7g89/7fffff7ffffffffeg47/eg20/7ffffffff7ff5g17/dg137/cg17/dg257/dg35/dg",
  "29/dg17/dg23/dg74/eg56/eg11/dg11/dg59/dg350/effeg14/eg38/eg11/eg152/eg122/dg17/dg194/e",
  "ffcg29/efffffeg41/dfffffefffffefffffeg11/eg47/eg155/6g29/dg38/7ffdg14/7g29/eg68/dfffff",
  "fffeffdg86/7g29/eff7g17/dg17/dg14/eg32/dffffffffeg11/"]

/-- Packed bitset 9 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask9 : Nat := sunMask% [
  "g330/4g23/cg23/4g47/7g11/dg95/7g35/cg233/efffffcg23/5g17/dg125/7g71/7g77/eg29/dg143/dg",
  "23/dg47/dg77/eg497/eg11/eg11/eg155/dg35/eg455/dg47/dg215/5g17/5g221/7g113/"]

/-- Packed bitset 10 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask10 : Nat := sunMask% [
  "g226/7g103/cg15/9fffffffefffffffffdg13/cfffdg25/dg29/dfffdg43/5g47/7fff3g11/7fffffdg13",
  "/dfffffffffdg17/dg47/3fffffffeg11/eg29/efffffeg101/eg29/5g45/dg209/7fffffdg23/dfffffff",
  "eg29/7fff5g77/bg29/dg17/dg13/dg23/dg47/dg23/7g53/eg65/dfffdg41/bfffff9g19/dg35/dfffdff",
  "fff9g37/eg69/bfffffbg199/efffdfffffdfeg11/eg75/7g17/dg61/5fff5g17/7g13/efffffffffbg41/",
  "bg59/dfffffdfffffbg17/dg11/bfffffdg23/9g17/dg121/dfffdfffffbfefffdg31/eg27/7g23/bfffff",
  "ffdfffdg11/bfffffffdfffdfffffdg37/dfff9g35/7g23/dfffffdg41/bg23/bg149/dg11/bfffff9g131",
  "/7g19/7fffbg59/9g23/dg17/dfffffff"]

/-- Packed bitset 11 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask11 : Nat := sunMask% [
  "g223/efdfffcfcg35/eg17/6g44/6ff5g11/dg17/dg26/7g20/dfffff7fffff7ff7g80/7g11/dg14/7g110",
  "/7fffffffffeg29/eg118/eg17/eff7fffff7g21/dg31/dg83/7g23/eg83/eg50/eg48/eg25/dg15/effff",
  "feg59/cfffffeg13/dfffdg23/dfdg35/7g26/7ff7g15/dg17/dg16/eg26/eg29/eg11/dg11/dg75/dg23/",
  "eg23/cg59/cg23/dfdg15/dg55/dfffffffffdg101/7g31/dffeg12/dg37/eg51/dfdg80/77g16/effffff",
  "eg52/effffffffeg47/dfffffdg17/dg182/eg11/effeg29/eg14/6ffffffffeg29/efffffffffefcg11/e",
  "g17/dg29/efffffeg21/cg107/5g25/eg21/cfdg53/7fff5fffffeg22/eg18/cfdg47/dffffffffeg140/d",
  "g17/dg35/7g32/"]

/-- Packed bitset 12 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask12 : Nat := sunMask% [
  "f6fe77fdf6f5f3f6eg14/cf647f1ff49fffffffffefff6f645fffffffff7f3fff66g10/751g13/cfec9fff",
  "fff66fef7f0fefff3fff3ffffff6cfcf7f1fdfbg12/72fcf3ffffff6ffdf3g13/bfdf3fbfff3fdfcfffbfd",
  "fbfff7f7f4fd5ff4f4fff6ff67fffffffff767fff5cg14/cfecdfffffffff4ffffff7g11/55g13/dfdfdef",
  "feff6ff4cdfff4fffffc89ffffff6ff4cffffc8bg11/beffcc9ffffff6ffcfbfffeg11/7bbfff7fbfff5ff",
  "fffcfffefeeg13/75fdffffffff6ff6cg13/effeff7ff7g11/dfffff7fffffffff7f59ffffeeffffffffdf",
  "d9fffffff77f5fff7ffdf73ff1g10/5fff3ff1g11/bff3f73g10/5g15/3f73ff3g11/bfd9feffeffecfffd",
  "fdffdfedfe89ffffffeefeeffdff89ffffffeffefbecg15/bfffeag11/9fffffebfcfecffcfeedeg18/6ff",
  "7fffffff7ffffff5f75fffffffeg17/effffffff7g21/5f5ffffffff77ff77fffffff9f59ff1fdg30/bf75",
  "f515ffffff7ff5f7fff73g11/15g13/dfdddf6f667f6fff7f3f7fff2fef3fffffffef767fff66g10/eg17/",
  "efbffffag12/bg13/bfefbfeffeg11/cg23/89ffffffefffbff9ff6fffffff7ffff3ffffbffffffff3ff31",
  "ffffebf4ff4ffffffffeffeg10/d8fffffabfffffffefffff9fd99g10/bbfaffabg11/bffffag14/bfffbf",
  "fffcff8fd9fffffffeff4c7f9f6dffafe63ffffff6ffc47f9f4fbg13/9f443ffffffeffcfbfff77g14/bfe",
  "effffffffaffebfffeefffffeff9fdbffbfdbbfffffffffceg17/bbg15/cfbfffeaffffffffbffbbfbfffb",
  "fffffffdfceg10/ddffffffffdfdf9g16/bbg10/bff9fd99g16/bffffffffbffbffbfffbfdfffff9fd99ff",
  "ff6ffcffcdf0ff8ff0fffbffffffecfffdffff3g11/bfecfffdg11/bffffbffffffff3ff1ffffffffcffcf",
  "feffeg14/dfddff9fd99fffffffdfddffdfdddg15/d9g10/dffffffbffffffffbfd9ffffffbfdfddffffff",
  "ff7f7g11/4fff9fcf9fffffffff6g23/6g11/dfbfffeg15/7f6fffffffff9fcf9ffff776ff44ff9f59fe9f",
  "fa9ffffff6df467fff62g25/6ff6f3fffeag16/6e3fdff6g20/7f5dffbfdb9g17/bg11/bg12/7ff5f3fff7",
  "bg11/99fbf7f7f7fd7g16/ecff8ffdfeeffcg14/9ff9g13/e8fe8fffffffeffffffffeg12/9ffbfffffcfe",
  "fffcffdffff7effff5cffff58ffffd9bg10/dffff5f9g10/bffff799fffffffff5fbfff7g18/ebffffdg11",
  "5/7ffff7effdddf0ff9f6fff5fffffffecfdfdg12/efffbf62f7f3ffffff6ffff3ffffbffffffff3f711fb",
  "fffbf4f55ffafd99fffffffcffcffffffffefeag10/ecffdfc8g11/bg16/cfffffebg16/efffcfccffdfff",
  "ffff6e76ff66g19/7ff64ff9f409g11/bg12/7ff5f3fff66g14/bf6f3fff4fff9fd99f6f6g11/cg23/4g11",
  "/efffff6g17/6g11/5fff3f6fffffffffefefffffeg11/ecfedffcfffffffeefeeffdfccfffffffeffebff",
  "9ff9g10/dg15/bfdfffffeeffffcfffffffff7ff7ffffffff5fddf77fd5dg13/5ff5g11/bbg17/bffffbg1",
  "4/3fffbfffffffdff99f6ffe7fffffffff5cff5fdddfffffffffdc5g19/3f799fffffffff5fffff7bfffff",
  "fff7f7f7g10/cfffff9b"]

/-- Packed bitset 13 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask13 : Nat := sunMask% [
  "fefeg11/eg15/cg19/efffeg19/eg27/efeg117/6fdfff4f4g23/5g15/cg13/6g38/efffff6ff5fffff7ff",
  "fffdg17/dg14/eg11/7g32/7g62/7g20/7g11/dfffffeg23/dg98/effeffeeg43/efffeg19/eg29/effeg4",
  "7/eg17/effffffff7g47/7fffffdg33/7g53/7f6fff7fffff7f7g23/6g65/efffeg46/effffffdg41/eg41",
  "/eg71/eg13/4fffdf6g21/df4g15/dg10/effffffff7g35/efffffffffdg55/efffffeg29/eg11/dg11/dg",
  "33/dg41/dg23/6g41/cg41/cg23/dfdfffffdfffffffffdfffffdfdg47/dfffffffffdg11/7g89/7g31/dg",
  "15/dg34/7ffeg23/eg27/7f5g53/7fffff7g45/cg23/dg17/cg10/effffffffeg21/dfefffefffffff7g11",
  "/5fffffdg17/5g35/7g146/eg47/76g10/6g30/dfffffeg11/eg31/cg29/efffffeg17/efffcfeg45/dg85",
  "/eg23/4g11/eg23/7g17/6fffffffffefeg39/dg49/dg129/6g19/dg33/7g13/7fffff7g32/"]

/-- Packed bitset 14 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask14 : Nat := sunMask% [
  "g13/7feg15/cffdg20/efeg17/eg29/eg117/dff5ff4f4fffeg19/ddg14/cffdg10/6g18/dg28/dfffffdf",
  "ffffd9fffffffefffdffffd9g13/effddg103/7g32/ddg28/5fff7ffdg23/9g50/7g14/bg19/eg21/bffff",
  "fffefffffeeg32/bg38/eg28/eg17/eg30/dfdg21/dffdffffdg36/dg29/dg32/7f7fffffeg17/eg65/eg1",
  "8/dg23/dg14/dg41/6ff7g124/ddffdffdg17/dffdfdg15/df5dg16/7g45/dfdbfffffbg52/eg29/eg11/d",
  "dg10/dg33/dff9g29/bffffffffdffffffffbffffffffdffdff4ff9ffdg10/ecffffffffbg13/ecg41/cff",
  "dg28/d9ffffffffdffdg23/bg28/d9ffffffffdffdg26/dfdg69/7g22/7ffd5ffdfddfedg10/edg34/7ffe",
  "g23/eg27/7fddffffdg66/9ffffffff7fd7g17/dffcffdffeffdg14/dff9g14/cff9fffffffeffffffffeg",
  "12/9ffffffffcfefffeg230/dff6ffbfefffdg25/efffff6ef7ffffffff6g21/bffffffffcfddffeffbg11",
  "/dffffffffeffbg11/dffdfc9g28/eg23/efffcg19/77g23/dffdfc9g34/6g17/6fffff5ffffffbg40/dg1",
  "7/6g17/eg11/dfff7f6g32/efffdfffffffeefffffdfedg14/dff9g28/dfffffefffffcg29/ddg14/dffdg",
  "50/7g14/bg16/7fffdfddg11/dg22/79g10/7g30/dfffffff"]

/-- Packed bitset 15 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask15 : Nat := sunMask% [
  "f6fe7ffdfffff3feg15/cfffff1ffeg14/eff6g17/6g28/eeg14/4g17/efffff1g16/7g11/eg18/bg11/dg",
  "13/7fffdfffff4f4g18/6ffff5eg14/cffeg10/4ffffff7g34/eg11/cfffffdg36/eg10/cg18/bg16/eg56",
  "/7g39/eg26/7g23/7g31/5g15/3f7bff7g14/bfeffeg27/effffffffafffffffeffeffeeg20/ag11/bg14/",
  "efeeg49/eg17/eg30/7g14/7ffffffffdfffffdfdg30/bffdff3g17/bg11/bg22/eeffffffff3f7g18/6ff",
  "ff6eg10/eg17/effffffag28/efffeffeg35/eg17/6g26/bg11/6ff6g128/bg23/9g17/9g13/dfffff7g36",
  "/effffffff9fdfffffdg47/cg15/bffbg16/eeg22/dg18/bg11/bff9ffbg17/bffffffffbffbffffffffdf",
  "fffffffbg14/1g17/dffffffffbg13/edg29/7g11/dffefffffeg110/7g17/dfdg47/dg21/7g20/7g26/df",
  "f6fffffeg25/eff6ffffffag16/eefffff6g28/dg47/dfffff7bg16/7fff7ff7g20/8g23/9ffbg13/eag10",
  "/eg21/bffffffffdfffffeg220/7g12/4g17/cg16/efffbf62g10/efffffffffbffffffff7f7fffffffff4",
  "f77fffffbg35/effffceg11/bg16/cffffffbg16/efffdffeg10/6g30/eff9f4ag34/7eg16/6fffff7ffff",
  "ffbff6f6g11/eg23/4g11/eg23/7g11/dfffff6g11/efffffeg27/efffffdg10/effebffbffbg10/dg15/b",
  "fdg21/7ff7g16/dg15/5g38/bg29/bff6ffeg14/dg14/eg23/bg41/efffffbf"]

/-- Packed bitset 16 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask16 : Nat := sunMask% [
  "f6g11/7f6g15/efefff5ff6g10/efffeff7g10/7ffffff6g11/7g16/effffffff66fffff4g17/cfffff5g1",
  "6/7g11/6g30/dg13/7fff6ff7ff4f4g23/5eg14/cg13/7ffffff7g11/7g19/efffffeffeeffffdfffffdg1",
  "8/eg13/eg11/eg38/effffffeg28/eeg16/eff7g38/eeg20/7fffff7g19/dfff7ff7g28/7g15/7ff7ff7g1",
  "6/effffffeg32/ag10/efffeg20/ag20/cfffffefeffeg38/7ffffffffeg17/eg41/7g12/df7fffffdg30/",
  "bf7dffbg50/7f7eff6fffff7f7g15/effeffff66g35/ag28/efffeffeg35/eg14/dg32/7ffffffffcffeg4",
  "4/dffbg17/bg17/bg40/7effff6g17/cfffdf5g15/dff7g17/7g35/efffffeffdfffffffdg12/eg34/eg35",
  "/eg54/bffdg20/bg20/dg23/cg17/cffffffff3g13/ecg20/bg20/cffeg20/dfdg15/dfdfffdfdg57/dg11",
  "/7g13/eg17/eg57/7g31/7g15/dfeeffffeag25/7ff6ffffffag16/7effdff6g83/bg23/7g20/cg23/dffb",
  "g25/eg30/dfffffefffffff7g11/5fffffdg17/7g12/bfffffbg35/eg127/eg45/bf76g10/6fffffffffbf",
  "fffffff7ff7ffffffffcf77ffeg37/eeg17/bg16/effffffbg16/efffdffeg41/effdf56g25/7ff7ffffff",
  "6g16/7fffff7g23/eg23/4g11/eg41/6fffffffffefeg35/eg14/effebfffffbg64/dfffffdg18/7g11/bg",
  "23/bg32/6g83/7g14/efffffff"]

/-- Packed bitset 17 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask17 : Nat := sunMask% [
  "66g10/efffff7g12/efffff4g10/efffff66g10/7g18/5g10/7dfffff6g10/66ffffecg17/eg22/64g10/6",
  "g18/dg10/6dfffff7fffffefffff6fffffcg23/4g17/cg29/dg11/dfffff7ffffefffff66g29/4g16/edg1",
  "0/eg18/7g11/cfffffeffff6g11/eg41/7g41/7g18/7g29/7g16/77g35/7g16/eefffffefffffdg23/cg17",
  "/eg40/ecg10/6g47/eg17/eg41/7g12/dffff7g84/7fffff6fffff6g23/eg53/dfffff7g17/eg10/eg35/e",
  "ffffffdg10/7g18/5g11/efffffeg35/efffffcg59/cfffffeg10/efffffecg41/5g29/5g35/dg71/dg77/",
  "dg41/dg16/7ffffffeg40/7cg29/dg11/cg23/dg23/dg47/dg23/7g11/dg41/7g35/7g47/eg34/7g29/ecg",
  "16/77fffffdg40/7g30/dg10/7g23/ecg23/cg28/eg30/dfffffeg274/74g10/7g18/5g11/dfffff6g11/e",
  "g29/dg59/cg47/5g16/6dg10/7g24/7ffff6ffffff7g11/6g23/eg65/dfffff6ffff7g11/eg41/6g11/7g2",
  "9/6g29/7g47/7g42/6fffffeg29/6g17/4g29/5g22/"]

/-- Packed bitset 18 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask18 : Nat := sunMask% [
  "feg29/eg71/eg10/6g89/6g18/6g95/7ffffefffffeeg29/eg59/efffffeffff6g215/effffffeg29/eg58",
  "/eeg10/6g47/eg174/6g23/eg77/eg95/eg124/effffffeg527/7g202/eg17/7g89/7g48/eg65/eg335/eg",
  "215/7g95/6ffff7g95/6g227/"]

/-- Packed bitset 19 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask19 : Nat := sunMask% [
  "feg29/eg71/eg10/6g59/6g29/eg12/efffff6fffffcg71/dg22/efffffeg101/6g215/effffffefffffdg",
  "23/dg58/ecg10/eg47/eg17/eg150/efffff6g23/eg77/eg64/7g18/dg11/eg41/efffffdg65/eg10/efff",
  "fffdg107/dg215/eg83/cg23/dg23/dg47/dg23/7g89/7g220/7g48/dg28/eg30/dfffffeg286/7g48/eg8",
  "9/cg47/7g53/7g119/eg100/eg120/6g35/7g70/"]

/-- Packed bitset 20 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask20 : Nat := sunMask% [
  "f6g29/efffff7g65/eg10/66ffffeeg17/eg22/77g59/6fffffeg23/7g70/efffffeeg100/6g215/efffff",
  "feg89/eg10/6g47/eg59/7g108/7fffff6g23/eg77/eg10/eg35/eg48/eg124/efffffeg42/7g281/eg83/",
  "eg119/7g89/7g244/eg90/eg274/77g29/7g17/eg11/eg89/eg221/eg221/6g83/7g22/"]

/-- Packed bitset 21 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask21 : Nat := sunMask% [
  "66g16/7g12/efffff7g10/eg36/7g17/eg10/66g23/eg64/effffff7g11/6g29/7g65/7ffffefffffeeg10",
  "0/6g215/effffffeg88/eg11/6g47/eg59/7g102/7g11/6g23/eg77/eg220/eg534/7g202/eg222/eg305/",
  "7g17/6g11/eg196/eg18/7g95/6g100/eg29/7g126/7g70/"]

/-- Packed bitset 22 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask22 : Nat := sunMask% [
  "557f55999fb9f33f33ffffff135f1f991f11999f991f1f11f11f1f111f9155df5d5d5f5f115f11591f15ff",
  "ffff77ff33f15f51151f11cccfccc89f88f9af89c89f98c88f8fca8f89d99f99cccfddc8af8ecb8f88cdcf",
  "ccc88f98c88f88d99f9fe88f88eeefeef8dfc8dd9fb9f57f75fc7f6ff46fe5f67f64f46f6fff6f64ffffec",
  "f4ff75f57f66f56fe4fc6f64f46f64f56f64f5ff75f46fecff6f66f4ff66f57ff5ffcfccff9ff8f8ffd9f8",
  "9f88f89f8ff88f99f99f99ff8fb9f99ffbf98f88fccfccf88f88f88fc8fffffff88f88ffbfbbf8cfc8fc8f",
  "f8dccfcc4c1f80ff2f8f0c1f8144ffcf2e2fa29d9ff90f0f91840f825f5fdf446fe4446fcc454fc4559f95",
  "042fc8eeafaff6ffe2140f80cecfec2a1f01f32f01223f220f0f0fce4f468e9f88020f11222f224f4fc466",
  "4f64020f00020f10571f11020f80773f3ff24f40171f1166ff662eff2af6ff232fff6226ff3fffffffaeff",
  "aa2fff3326ff22a7ffe266ff6626ff22a6ff2277ff3366ffaf67fff2f7ff7336ff62ccffde6cff57f5ff77",
  "7eff7f4fff5f4eff5fffffff64ff5744ffdfffffffcdffdeefff7746ff7655ff5754fff676ff76f5fff75f",
  "ff56f54f55fffffff12f05f99ff8f10f2fffffffff9f88f10f19f10ffff10f80f54f46f54f44f54f65f11f",
  "11ff4f81g13/55f44666f6f6e7ffff23f2f2f3f2f626f2f2e2f2feeffef2aff3f222f2f232fafe66f6f222",
  "f2f22ff2f733f3f222fbfeeefaff26f6f363f2f445f44281f0af46f45021f20191f1f080f00889f88000f1",
  "5898ffa410f88444f44888f88021f00591f13400ff0662f2af26f62140f1055ff55fcff44f1fff100ff008",
  "fff0f08ff01c8ff8f00ff1102ff0201ff8044ff4400ff4002ff1051ff11g13/4ff4514ff015d5ff7191ff3",
  "f97ff39b3ff31b1fff5f1ff39f9ffb1f1ff3191ff759fff3dddfff193ff3191fff591ff31b1ff37f3ff3ff",
  "dff33f3ff3444fc4fffffff02f91083f80000f8f080f9088df88000f9500ff920f2f80666fe6040ff2222f",
  "a2ffffff009f826e2fa2f15fd5140fc0444fcc081f00ffffff0f3f20223f3f0f4ff0aabfaa000f11008f02",
  "010f80cccfdc020f00911f11531f11232fa2ffbfbbf04ff014aff0c44f4488ff00f02f05811f00af2f2f88",
  "0f208cbf88800f39911ff3810ff0c44f47900f60c64f54f91f11d4cfc4f73f33f04f40960f60444f44aebf",
  "aafd3f110f1f01444f4f191f1f88df8f1f0f11044f06010f80cccfcc000f00100f04511f11311f916faf22",
  "fccfc8ffffff5fff5d99bffdf33f37593f1555ff5f3bff37dfffdd557f55113f37333fbf557f55113f1511",
  "3f15ffffff113f9d777f77ffffff153ff5444f46081f02f13f1b881f02000f0f480f02aabfaeg12/050f82",
  "444f46222ff2111f13f11f1f000f82f66f66f05ff2f40f8244ffc4fffffff4ff4710ff0000ff0f2fff2288",
  "ffc822ff3780ff424ffff4c4ff64f0ff1022ffa255ff5515ff9167fff2f0ff40ffffffccfffc8fff88f8ff",
  "8d8aff88ccffdfaaffaa99ff9988ff99bbffaa89ff88ccffcd8fff8889ff88f9ffd999fff9eeffaaf8ffcc",
  "deffccg108/777f77199f31fbbf99111f55111f1f1b9f11dddfdd111f19119f13111ff1d55ff5f11f11db9",
  "f9d5f5f11f1ff91777f33f15f51151f11444f44881f00f02f01405f04000f1f888f88ccdfcc226f11002f0",
  "6f32fa2444fc4002f08600f00f33f33222fb2662faff04f60f40f88446f468e7f0ff46f030eff02846f0f0",
  "c6f02ccff8a046f370f6f02076f82466f46c4ef46f46f22557f13ffffff676f22fc6fc2546f226d6f442fb",
  "f26f9af9d091f0c0b0f0f090f00899f88090f11191f17ffffffcd4f44090f00090f027b3f332b3fafef2ff",
  "2f96f501f1f11c4cfdf08ffcff46fcf441fcf0f0fcfff3fefdfbfdf000fdf808fcfa32fff4c4fcf000fcf4",
  "4ffcf511fdf000fcf662feff0ffcf568feffcefccff9fffffef89fddfccfccfcff8ff88f89f88fa8f9bfbb",
  "faaf99f99fcffccf88f88f88ffcf99f9bfa8ff8feaffeffcfc8feafaa55ff551f1f19ffffff139f11f51ff",
  "f3b3f3399ffd9111f19513ff3113fdf7f7f77ffffff111f11d55f75111f93f7bfb3f15f55151f91f4cf44f",
  "f9f88f0af01f55ffff11f1ff88f8fff9f99f04f11f0ff02f30f88f4ff44f00f04fffffff11f11fc5ff4f6a",
  "f22f04f40f40f08"]

/-- Packed bitset 23 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask23 : Nat := sunMask% [
  "555f55999f99f33f33ffffff111f1f191f11999f991f1f11f11f1f111f91555f55555f5f111f11511f11ff",
  "ffff77ff33f15f51151f11cccfccc89f88f8af89c89f98c88f8fc88f89d99f99cccfddc88f8ac98f88cccf",
  "ccc88f98c88f88d99f9fc88f88eeefeef8dfc8dd9f99f57f75fc7f6ff46f65f47f64f46f6fff6f64ffffec",
  "f4ff75f47f66f56fe4f46f64f46f64f46f64f57f75f46fe4ff6f66f4ff64f57ff5ffcfccff9ff8f8ff99f8",
  "9f88f88f8ff88f99f99f99ff8f99f99ffbf98f88fccfccf88f88f88f88fffffff88f88ffbfbbf8cfc8fc8f",
  "f8cccfcc0c1f80ff2f8f041f8144ffcf2e2fa29d9ff90f0f91040f825f5fdf444fc4444fc4444fc4551f91",
  "040f80eeafaff6ffe2140f80cecfcc0a1f01f22f01223f220f0f0f4e4f448a9f88020f11222f224f4fc446",
  "4f44020f00020f10531f11020f80773f3ff24f40171f1166ff662eff22f6ff232fff2226ff3fffffffaeff",
  "aa2fff3326ff2227ffa266ff6626ff2226ff2277ff3326ffaf66fff2f7ff7336ff22ccffde4cff57f4ff57",
  "66ff7f4fff5f4cff5fffffff44ff5744ff5fffffffccffde6fff7744ff5655ff5744fff666ff76f4fff75f",
  "ff56f54f55fffffff12f01f99ff8f10f0fffffffff9f88f10f11f10ffff10f80f54f44f54f44f54f45f11f",
  "11ff0f81g13/55f44666f6f6e7ffff22f2f2f3f2f222f2f2a2f2feeffef22ff3f222f2f232faf666f6f222",
  "f2f22ff2f733f3f222fbfeeafaff26f6f363f2f444f44081f00f46f45001f00111f1f080f00889f88000f1",
  "1888ffa010f80444f44888f88001f00511f11000ff0662f22f26f62140f1055ff55fcff44f0fff100ff000",
  "fff0f08ff0188ff8f00ff1100ff0201ff8044ff4400ff0000ff1051ff11g13/4ff4514ff015d5ff7191ff3",
  "f93ff3191ff3191fff1f1ff39f9ffb1f1ff3191ff319fff3dddfff191ff3191fff591ff3191ff37f3ff3ff",
  "5ff33f3ff3444fc4fffffff02f91001f80000f8f080f90889f88000f9100ff920f0f80666fe6000ff0222f",
  "a2ffffff001f80662fa2f15fd1140f80444f44081f00ffffff0f1f00223f3f0f0ff0aabfaa000f11000f02",
  "010f80cccfdc000f00111f11511f11222fa2ffbfbbf04ff0140ff0c44f4488ff00f02f01801f00af2f2f88",
  "0f00889f88800f11911ff3810ff0c44f45800f00c44f54d11f11c44fc4f73f33f04f40940f00444f44aabf",
  "aaf13f110f1f01444f4f191f1f889f8f0f0f11000f02010f80cccfcc000f00000f00511f11111f916f2f22",
  "f8cfc8ffffff5f7f5599bffdf33f37113f1555ff5f3bff37ddffdd557f55113f17333fbf557f55113f1511",
  "3f15ffffff113f95777f77ffffff153ff5444f46081f02f13f13001f02000f0f080f02aabfaag12/010f82",
  "444f46222ff2111f13f11f1f000f82f66f66f05ff2f40f0244ff44fffffff4ff4500ff0000ff0f2fff2288",
  "ff8822ff3300ff024ffff444ff44f0ff1022ff2255ff5511ff9166fff2f0ff40ffffffccfffc8fff88f8ff",
  "8988ff88ccffdfaaffaa99ff9988ff99aaffaa89ff88ccffcd8fff8888ff88f9ff9999fff9eeffaaf8ffc8",
  "dcffccg108/777f77191f11f9bf99111f11111f1f191f11dddfdd111f11111f13111ff1555ff5f11f11999",
  "f995f1f11f1ff91773f33f15f51151f11444f44081f00f02f01001f00000f1f888f88ccdfcc000f11000f0",
  "2f32fa2444f44000f00000f00f33f33222fb2662f2ff04f40f40f00446f460c7f0ff46f03047f02046f0f0",
  "c6f028cff8a046f130f6f02056f82446f46446f46f46f02557f13ffffff666f22f46f42146f024d4f442f3",
  "f22f9af99091f00090f0f090f00899f88090f11191f13ffffff4d4f44090f00090f007b3f332b3faf6f2ff",
  "2f94f501f1f11444fdf08ffcff46fcf001fcf0f0fcfff3fef9f9fdf000fdf000fcf232fff444fcf000fcf4",
  "4ffcf511fdf000fcf662feff0ffcf140fcffccfccff9fffffaf89fcdfccfccfcff8ff88f89f88f88f99fab",
  "faaf99f99fcffccf88f88f88ff8f99f99f88ff8feaffaffcfc8feafaa55ff551f1f11ffffff111f11f11ff",
  "f3b3f3399ff99111f11111ff3111f9f777f77ffffff111f11555f55111f91f73f33f15f51151f11f44f44f",
  "f9f88f02f01f55ffff11f1ff80f0fff9f99f00f11f0ff02f10f80f4ff44f00f00fffffff11f11f45ff4f62",
  "f22f04f40f40f00"]

/-- Packed bitset 24 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask24 : Nat := sunMask% [
  "g11/bffff77g16/dg11/53ffff5fffffd3g22/d7g11/7ffff7fffff53g118/7fffffe5ffffe6g16/eeffff",
  "77ffff76ffffe4g29/dg17/5g118/cfffff8g17/eg17/9g29/9fffffdfffffag11/9fffffffefff41ffff4",
  "5g12/cffffecfff8g17/eg13/6g11/dfff99g16/11ffffff6fff7affff776fff62g16/aaffffb3eg23/eff",
  "fff7ffff7ffffbffffff2ffff7f7fff6eg18/7fff7fffffffdfffdg12/7cg23/6fffff5g23/7fff76g16/5",
  "g29/7g11/d5g23/dffffddg16/ddffffff6fffffffff7f6g11/efffefefffefffff7fefff7g19/7fffff7f",
  "ffffffffbfffffafffffef7fffag11/eaffff6g13/dfffddcfff8bffffffcffffe4fffcg13/7fffff5fff9",
  "bfffff9g40/8g11/cfffffag11/9fffffeg23/dg17/cg13/5ffff7g11/3ffffffdfffffdg10/3ffffff7ff",
  "ff3g12/7fffffdg23/7g21/d1g12/efffdcefffcefffff5efffd2g41/3ffffdfffffc8g114/efffe6ffffa",
  "7ffff73ffffffeffffeefffffffff3bfffff7effff6g12/eg10/3g11/7ffffefffff62g11/bffffbfffffb",
  "bg16/bg41/bbffffbbffffbbg28/77g28/d5g41/dfffff7g11/dffffff4fff4fffff5fefff5fffffffcfff",
  "efefffeg13/7g29/dfffdfffffeg11/cg17/477ffff2g12/cfffcaffff37cffff2g18/6fffffdfffdfffff",
  "fdfffff2ffff7g13/efffefffffbg23/bg11/bfefffag13/eg33/eg223/dfff7bffff23ffff36g12/cfffe",
  "effff33cfffbffffffag12/7fffffffffb3ffffbbffffag11/afffffffdfff4g11/afffffffdfffcfffff8",
  "g37/5fff9g11/afffffef5fff3g11/66ffff9dffff1effffffdfffcfffffcfffffb9g24/7fffff7fffb3g1",
  "1/ag10/11g16/cf7fffcg11/efdfffdfffffdfdfffdg25/5fffdfdfffdg17/eg24/eg10/ccffffcg11/bff",
  "fff99g22/dffffff9g10/cfffffeeg18/7fff5g23/1b7g39/9fffffbbffff5f7fff9bg16/c5g22/9bffff9",
  "9g10/88g22/93g10/baffffcfffffff"]

/-- Packed bitset 25 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask25 : Nat := sunMask% [
  "g226/7g323/7g19/cg75/3g11/7g95/7g49/eg29/5g143/7g71/7g77/eg29/dfffbg77/bg61/dg23/dg47/",
  "dg77/eg497/7fff7fffffffeg11/eg125/eg29/dg83/efffbg313/eg81/bfffffffdg47/dfffbg19/dfffb",
  "g11/7g11/bg59/bg23/bg79/5fffffdg75/bfffffbg151/7fffbg59/bg49/"]

/-- Packed bitset 26 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask26 : Nat := sunMask% [
  "g226/7g35/7fffff7g173/dg41/dg41/eg11/dg11/53fffff7g17/eg48/dffff9g16/7g11/7bg28/eaffff",
  "fbg35/7g23/eg47/7g58/76g46/7g36/dfffffdg52/efffffeg53/efffffeg18/bg18/dfffddffffebffff",
  "ffdffffeg28/dg59/cg17/dfffffeg23/dg17/eg13/dg23/dfffffdg10/3g30/dg46/5g17/dffffeeg11/6",
  "g52/ecg341/7g28/d7g66/7fff5g19/dfffefffffeg43/dfffffffffeg11/cg37/dg11/dg29/dfffdfffff",
  "fdg124/eg253/dfffffffff7fdg65/dfff5g19/dfffcfffffeg59/ef5fff7g11/77g18/dfffffffffeffff",
  "ff9g30/7ffff3g22/d1g48/dg29/5fffffdg177/7bg52/7f7ffffbg17/5g29/9g11/cg23/3g24/"]

/-- Packed bitset 27 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask27 : Nat := sunMask% [
  "g11/bg22/dg11/5bg10/d7g22/d7g142/7fffffeffffffeg16/eeffff77ffff76ffffe4g29/dg17/5g118/",
  "dg41/dg35/dfffffeg24/3ffffcg13/effffeg48/dfffd9g16/51ffffff7fff7bg11/eg16/eafffff3eg29",
  "/7ffff7g18/7ffffeg47/7g58/7g17/5g29/7g11/d5g23/dffffddg24/7fffffffff7feg11/efffefefffe",
  "fffff7feg29/7g15/efffffff7g16/bffff6g13/dfffddfffffbffffffeffffeffffcg24/bg46/dg11/cg1",
  "7/dfffffeg23/dg17/cg13/dg16/bffffffdg16/3g30/dg64/dg11/5fffff6g53/cg340/7g97/5fff5ffff",
  "f5feg11/cfffefefffeg43/dfffdg35/cffffffeg24/dg29/dfffdffffffdg124/eg223/dfff7fffff7g19",
  "/efffffffff7fcg65/dfff5g11/efffffffdfffcfffffeg53/efffffef5fff7g12/7ffffdg13/dffffffff",
  "feffffff9g58/51g16/cfffffcg55/5fffdfdfffdg17/eg24/eg10/ccffffeg17/ddg22/dffffff9g10/cf",
  "ffffeeg22/dg23/5b7g39/dg11/5f7fffdbg47/9g11/dg23/3g24/"]

/-- Packed bitset 28 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask28 : Nat := sunMask% [
  "g16/7g17/dg23/d7g23/7g142/7g48/dg29/dg17/5g118/dg77/dg35/dg13/cfffffffffdg65/51ffffff7",
  "fff7bffffffeffffbg17/bffffffeg29/7g21/7f7fff7g49/eg29/5g45/5g41/d5g23/dffffddg16/ddfff",
  "fff7fffffffff7g61/7g23/7g16/bffff7g23/dbffffffeg29/5fffdffffff9g40/dg11/dg47/dg17/dg13",
  "/5ffff7g11/bffffffdg23/7ffff7g18/dg23/7g21/dg31/eg51/dg126/7g18/eg23/effff7g23/3g22/77",
  "g124/7g90/dffffff7fff5fffff5feg11/eg93/5g61/dfffdffffffdg10/7g61/eg275/dffffbffff7g31/",
  "eg65/dfffdg19/dfffdfffffdg37/dfffdg19/dg15/7g23/dfffffdg42/3g22/d1g78/5fffffdg57/dffff",
  "fdg17/dg71/dg65/dg13/7fffdbg59/dg23/3g24/"]

/-- Packed bitset 29 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask29 : Nat := sunMask% [
  "ffffffffdffbfffffbffffffff7f7fffff57ffffffffdf5fffffffffdfdfffdf5fffdf7g11/d7g14/5f7g1",
  "25/7fff7ff5g14/7ff5g10/7fffff77fffffdfffff5ff7f7g18/dg17/5g116/5fdfff7fffffdg11/7ffeg1",
  "4/5fdfffdfffff7g11/5fffffffdfffffdg17/dfffffffbf5f33ff7ff3g14/7ff6ffffffffdf7f7f7f6eff",
  "ffff7f5g11/5fffffffff9fff997f7fbfffffff5fff5fffffff3fff3bfffffb7g21/aaffffbf7fff6fffff",
  "ff7ffffeffffffbg10/7ffffff7g10/b3ffffag10/57fffff7g46/dfffff7g30/7ffff76g17/5g10/6g11/",
  "eeffff7g11/ccffff56g17/5ffffddg16/e6ffffff7f7fffff7fff7fffff7f7f2f7f7f6fffffefffff3f7f",
  "7f6fffffafff7f6fffffff7fffff7f7fbfbfffbfffffafffffef7fff6fffffff7f7fffff7fffffffff7f7f",
  "ff5f7f5dfffffeffffffffdffeffdfcfff5f4cdfdfefffffffff7fdfffffff7f7fefffffff7fff7g29/bff",
  "fffcfffffbg11/cfffffcfffffefffffeg11/dg17/efffffcfffffffbffffbff7ff3ff7fff3f7fff7f7ff7",
  "bg29/3f7fff7fdffffffffbbfffffff7fffffdff3g38/7ffdfffffeg11/6fffffcff7ff6ffffffff7g17/7",
  "fffff5ff5fffffcg341/7g17/7g16/7fffffbfffffffff7g19/bg25/5fdf5fff7fffdf7fffffffefdf7f6f",
  "ffffeg15/dfdf7f7fff7f7fff7f5fffff7fffdfffdfff7fffff5fffffffcg19/dg27/bfdfffdg11/ecffff",
  "bfbfffffdfffdfbfff9dg11/dg336/9f5f3fffffffffdfff3f7fffdfffffdfffffffff7f5fff7fffffffff",
  "5fff7f7f3f7f5fffff7fbfffffff7f7fbfffdg35/7f3fdf7f46dfffaaffff7g13/7f7fefdfffffff7g19/a",
  "fff7fe75fff62ffffff7ffff7fffffdg10/efdfffffffffefffffdg18/4g35/e5fff55ffffff1g11/5f5g1",
  "1/7fffdg11/dfdg11/dfffffffff7fffff5f7fff9g17/dg13/dg11/dg13/ccffffaaffff9fffffffffdf9d",
  "ffffeeffdfag11/dbfffff9ffffffffdfe9ffffeeffffff7f7f5g15/7fff7f7f77g10/1f7f7ff7ffffdf7f",
  "7f77g14/7fffffff9bffffffff7f773fffd3g17/5ff5fffff7g29/dffcfffff5ff5g11/7ff3g14/5ff7fff",
  "fff"]

/-- Packed bitset 30 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask30 : Nat := sunMask% [
  "g11/bg22/dg11/5g11/dg11/7g12/7g16/7g125/7g35/7fffff7g17/7g155/dg41/dg35/dg17/dfffffffb",
  "fff73fffff7g17/eg10/7g37/9fffd97g15/dfffffff7fff7bffffff7g21/eag10/7g30/7ffffff7g16/ag",
  "70/7g36/eg17/5g28/7g11/eeg23/dffffddg16/eeffffff7g11/7g15/efffffefffff7fffff7fffffeg19",
  "/7fffffbfffffffffefffffeg37/dfffddfffffeg11/eg28/dg83/eg41/eg13/bg29/bg106/dfffffeg11/",
  "6g53/cg341/7g96/7fff5g19/dfffefffffeg43/dfffdg17/cg79/dfffdffffffdg378/dfffffffff7ffff",
  "f7g17/7g19/7g47/dfffcfdfffefffff7g53/efdg16/7g18/dfffffffffeg65/ddg18/7g59/5fffff9g137",
  "/7g95/bffffbg17/5g90/"]

/-- Packed bitset 31 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask31 : Nat := sunMask% [
  "ffffffffdffbg14/7f7fffff77ffffffffdf7fffffffffdg13/7g27/5f7g161/7fffff7g15/7f7g153/dfd",
  "fffffffffdg14/eg14/dfdfffdg31/dg25/bffffbfffff7g17/6g10/7fffff7g31/9fff99ffffbg24/bfff",
  "fff7g21/aag10/eg30/7ffffff7g27/dffffff7g52/7g54/5g10/6g11/eeffff7g11/eeg23/7ffffddg32/",
  "7fff7fffffff7f3fffff6fffffefffff7fff7fefffffag19/7f7fffffffbfffffefffffeg37/dffffdffff",
  "feg11/effffcg77/bg11/bg11/efffffeg60/bff7fffff7g14/7g32/7fffffdg17/7fffffdg44/dfffffeg",
  "17/cg32/7fffff5ff5g347/7g50/7g53/7fffff7fffffffefffff6fffffeg25/7f7g23/7fffff7g98/dg36",
  "2/dfff3f7fffffffffdfffffffff7fffff7g15/7f7fffffffff7fbfffffff7f7fbfffdg39/dfff6fdfffaf",
  "ffff7g51/7feg35/efdfffffffffeg73/9g11/5f5g15/dg41/7f7fff9g157/7fff7g19/7g47/7g26/5ff5g",
  "38/eg20/7g17/5ff7ffffff"]

/-- Packed bitset 32 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask32 : Nat := sunMask% [
  "g11/bg539/bg23/eg48/dffff9g24/bg11/7g41/7g64/7g107/5g23/eg17/efffff6g17/7g42/7g53/7fff",
  "ff7g53/7fffff5g10/eg11/eg11/edg23/7g268/dfffffeg17/cfffff6g35/5g365/7g138/7fffff7g100/",
  "cffffffbg11/bffffdg11/dg336/bg17/3fffffdfffffdg35/7g17/7g47/dffff6dffffag18/7fffffdg34",
  "/7g36/dg34/4g48/bg11/7g17/dg35/7fffff7fffff9g58/cfffffbg23/eg23/9g11/9g41/7g17/7g11/7g",
  "35/7g23/5g41/efffff5g35/7ffffff"]

/-- Packed bitset 33 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask33 : Nat := sunMask% [
  "g11/bg16/7fffff77g10/5g11/dg11/7g11/d7g16/7g161/7fffff7g277/bffffbfffff7g17/6g16/7eg30",
  "/9fffd9g16/5fffffffbffffbffffff7g21/eag41/7g18/3ffffeg70/7g35/7g18/5g10/7g17/7g11/ddg2",
  "3/dffffddg17/7g18/7fffff7fffffffff6fffffefffff7g11/eg13/7fffff7fffffbfffffffffefffffff",
  "7g29/7fffff5fff7dfffffeg11/effffcg31/7g11/7fff7g115/bg17/3fffff7ffff7bg29/3fffff7g70/d",
  "fffffeg11/6g47/5fffffcg341/7g118/efffff6fffffeg25/7fffff7g107/bfffffdfffdfbffffdg348/b",
  "g17/3fffffdfffffdfffffffff7fffff7g17/7f7g17/7g45/7fdfff66ffffeag24/dg27/efffffe75fff77",
  "g28/efdg71/5fff55g18/7g17/dg41/5fffff9g58/cffffeg17/dg23/dbfffff9g10/edfffffeg10/dg23/",
  "7g11/5g41/dg11/7fffffdg18/5g41/eg41/7ffffff"]

/-- Packed bitset 34 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask34 : Nat := sunMask% [
  "ffffff999ffbfbbffbfffffffbffffdb9ffffffffbg13/d9fffdddfffdfdfffbffffbd9g149/cfff5ff7ff",
  "6f6ffffff7ffffffffcf4fffffffffef57ff4fcfff4fe7ffffffff6f7fff7f6g11/4fff6f57g119/bg10/e",
  "fffffefffffe3g16/77fffff7ffff77ffff67ffff77fffffbffff6fffffebg10/63g11/dfffff7ff57f7ff",
  "6fffffffe5fffffffff5effff7f7ffeffffff7g12/e5ff65ffff5defffcg12/7f5fffffffffbg11/7fffff",
  "37g16/7fffff77g10/77fffff7g10/7g23/37g47/7fffff7g23/6fff6f7fff7f6fff6fffffff7fff7g23/5",
  "g25/3g11/5fffdf7fff7f7fffff7fff7f3fff5fffff5g13/7g17/a3fffffbffff27fffff3g10/afffff67f",
  "fff73ffffe7ffff77ffff7fffff33ffff2g17/6g12/bffffc7ff7323ff63b3fff3e3fff9dfffc72fffffdd",
  "ffef55ffcfcdffe9adfff161ffef93ff756fffcf63fffff7ff6363g117/9fffffff7fffbfbfff3f3fff5ff",
  "fff9fffff5fffffdfdfffffffffdfffff3f7fffdf5fffffffff3fffffff3fffffdfff3f3g23/3ff3ffffff",
  "f91ffffffffcfcfffff4fffeff7ff4f67ff6fedfffff3ff2fffffff2fffffe3ffff15ff5fc5g117/9g10/d",
  "bffffbbfffff9fffffbfffffdfffffdg10/cdfffffbfffffdffffefffffddffffcg11/8dg120/dffffffbf",
  "ffffbfff77ffff3fffffdffffd55ffff557ffff73ffff5fff517g16/17fffd777g11/bg16/b3fffbbbfffb",
  "bbfff7b7fffbbg17/73fffffffff33ffff773ffff77fff3ffffff77ffff3fffff77g16/efff737fff6g12/",
  "9ffffe76ffffd7fffffffff6d7fffefeffff36ffff5fffff37fff7fffffffefff7g12/dffffbf9fffdbbff",
  "fbffffffbbffff9dfff9fdg11/dfffdfdfffdffffffbffffbf9fff99bfff9fffffff9fffddg227/b99ffff",
  "c7ffffeffff323fff989fffddffff72ffff547ffff77ffff45fff5a7fff763ffffbbfff3fffff763ffff45",
  "ffff41g17/7ff3befffeff7fff1e7ffffffffag14/7ff6767ff6d6fffff77ff35f7ff3ffffff77ffffff7f",
  "f7567g20/dg12/5g11/5fffff5g16/4ffffff5g11/7g17/5g11/bg17/7f3fffffffffdg11/d5dffff73fff",
  "fddfffffffff55ffff533fff9bffffff3ffff7ffff57g12/dffffffff9g13/8fffffffff9fag12/dffffef",
  "ffffadg14/bfafff9ffffffffdff9g17/bg13/7fffffbbffff9fffff1g12/bffffffff7fffffff5fff3f5f",
  "ffffffff7ffbffff5fff7f5bg14/bfcfff5ff7ffffbbfffff9g23/bffffcfff4fa7g10/93ff5fefffffeff",
  "fffc5ff6fdbfff"]

/-- Packed bitset 35 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask35 : Nat := sunMask% [
  "fffffffbfffbfbfffbg23/bg37/bg149/efff5fffff6g17/eg11/eg181/eg53/7g11/7fffffeg33/7g13/e",
  "g11/effff7ffffeg19/eg10/dffffdg36/7g29/7g29/7g23/7g48/7g29/6fffff7fff7g13/7fff7g49/7g2",
  "9/7fffffffffdfffff5g61/bg29/7fffff3fffff3g63/eg11/eg12/dg155/dg17/7fffff5fffffdg29/7g3",
  "5/7g28/3g19/efffffffffeg31/3g15/dg415/7fffff7g82/7fffff77fffff7ffff7ffffff7fffff7g23/e",
  "fff777fff6g19/6ffffdg24/6ffffdfffff7ffff7g11/7g337/bfffffefffffeffff77ffffdeffffdfffff",
  "f2ffff5g17/5fffff76fffffbffff7ffffff6fffffeg29/eg10/deg34/dg24/7g10/5g22/dg12/dg71/5g7",
  "8/7fffff3fffffbg53/eg57/9g11/dg49/3g29/7fffff7g17/7fff7g19/efff5g61/bfff7g17/7ffffff"]

/-- Packed bitset 36 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask36 : Nat := sunMask% [
  "fffffff9fffbg18/dg10/bg37/bg153/5fffffffeg15/efefffffffffefffffffefff4g11/6g19/cfff7g1",
  "33/eg41/7g11/7g17/eg47/eg21/eg19/efffeffffffdffffdg24/bg71/7g72/7g29/6fff6g19/7fff7g13",
  "9/7g47/7fffff3fffffbg35/eg10/7fffff7g10/eg11/efffffffcfffedfffff7efffeg287/eg11/efffff",
  "ef6fff6g31/3g341/dg17/7g17/7g17/dg29/7g82/7fffff77fffff7g11/7fffff7g27/777g39/ed7fffef",
  "ffffff6g10/bg16/7g336/b9fffffeg10/36ffffdeffffddfffff7g17/4ffff5fffff7ffffffbffffbffff",
  "ff6fffffcg40/dg29/76g15/7g23/7g36/dg34/4g48/bg29/dg24/dg10/75ffff73ffff9bg11/7g41/cfff",
  "ffffffbfeg17/eg21/bfffff9g11/9g43/dfffff7g29/7fffff7g41/efff5g47/dg13/bg21/7ffffff"]

/-- Packed bitset 37 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask37 : Nat := sunMask% [
  "fffffff99ffbg20/9ffffffffbg37/bg149/efffdfffffef6g15/cf4fffffffffefffffefcfffffeffffff",
  "fffefffffffeg11/4g137/efffffeffffff7g34/67g22/eg89/eg11/eg47/7g41/7g83/7g29/6fffeg11/e",
  "fffffff7g132/7g10/2ffffff3g10/effffff7fffffbffffe7ffff77ffff7fffff3fffffag35/efffffeff",
  "feg17/cfeg23/efffffeg17/efffffffffeg128/7g35/dg17/7g23/3g38/bg29/efffffef6fffffeg24/bg",
  "346/dg17/7g17/dffffff7g10/dfffff7g23/77g71/bg70/7g39/ef7fffffefffff6g480/7g17/7g29/7ff",
  "ff6fffff7g51/dg146/bffffdg11/7fffff3fffffbffffff7ffff7g18/dffffffffdg13/9g11/eg17/efff",
  "ffadg16/efff9g11/dg43/9fffff5g29/7fffff7g12/bg26/bfefffdg14/9g23/bffffcfffffe7g10/bg11",
  "/efffffdfffeffffff"]

/-- Packed bitset 38 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask38 : Nat := sunMask% [
  "fffffff9fffbfbfffbg23/bg13/dfffffdg17/bg149/cfff5fffffef7g15/cg11/efdfffcfcfff4g37/dg1",
  "31/eg29/7g11/7g29/eg59/eg45/dg43/7g131/7g47/7fff7g127/bg11/3g17/bfffff6fffff7fffffeg17",
  "/3fffff3g41/afffefbg15/cg17/cg19/bfffffffffdg11/eg245/3g17/efdfffffffffefffffff6fff6g1",
  "9/3fffffefffffdfffdfdg135/bg35/cg29/dg11/cg121/dg17/7g15/dfdfffff5g11/5fff5g25/7g35/bf",
  "ffffbg11/bg41/7g11/7fffff7g27/7f7fff7g17/efefffff7g11/7fffeg19/7fff7fffffffefff7g17/bf",
  "ffffffbg17/dfff9fdg11/dfffdfdfffdg17/bfbfff9fffffffdfffdg229/9fffffcfffffefffffbfffffd",
  "g11/afffffcg11/eg17/bg11/eg35/eg71/7g11/eg21/dg47/4g97/7fffffdg17/3fffffbg53/dffffffff",
  "fdg19/eg27/9g11/dg17/bg13/7g11/dfffffdg35/7g23/dg17/cfff5g43/cfffcg13/bfff7g13/cfff6ff",
  "ffff"]

/-- Packed bitset 39 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask39 : Nat := sunMask% [
  "fffffff9fff9f3ff7g14/dff75f9ffd9fffff3fffffff1ffd5g10/5ffffffffbff55g37/dffcfeaffdcfff",
  "fffeeffedf9ffd9fdfffdffffdefbfffcffffffefffffeffffff9ffdffbffd9feffeefdffeffdfffdf7ff7",
  "7fdfffff4ffeff6ff6eg10/66ffffecf7fff7fdff76fdffecg19/5ff75f7fffdg13/dfffdffffeeg29/dff",
  "ffd9fffff9g10/ccg10/cg18/bg36/7g11/6eg10/7fffffeeffff7g11/6fffef7fffff7ffffff7fffffeff",
  "eg13/eefffffbfffff7ffcf6fff63ffffffeefff7ffffff73fff16eff77g12/efff4f6g11/73fff3f7g14/",
  "dd6fff76fffffbffffff6fff66g12/efffea7ffff36efff7fffff6g12/efffff7fff7ffffffff7fff2ffff",
  "fffeffeeg18/7eff7fffffff6g11/77ffffeeffdg13/efffff6fffff77ff5g14/7fff7ffffdff7ff77ffff",
  "fff9ff5ffbfffdg17/df3fffffdfffff5ffd5g10/5ffffffffbffddffffd5g13/dffddf7ff6ffffffff3ff",
  "7fffff6g11/6fffffeffbg11/3ffeg11/effffffff3ff7ff3g23/6ff66f9ffdfffff4g19/efffcdffffffe",
  "dfffe75ffcfffffffefffcf7fffff79fff7f3fff5ffffeef6ff66g121/9fffffbfffffbfff3ffffff7ffff",
  "7fffffb7ffff3ffffff79g10/7fffff7fffff79fffbg11/bg12/66ffe6fffffff1ffdf6cfff1ffffff6cff",
  "f4ffffff75fff56cffd6g12/eg17/73ffd3fefff2fdffddfdffccg109/efff6f9ffd9f0ff4fe1ff40fffff",
  "fecff64efffdff5fff9fdfff7fdfff4g10/6feffffff9fff1f7fff5fffffff4ff44feffeeg115/9fffdfff",
  "ffff9fffdg19/dfffdfffffff3g35/7g11/dfffd67ff67ffffdbf1ff5fe9ffcaffffff6dff6febffeg25/6",
  "fffff7ffffff5ff5f7fffdbf7ffe6f5fff6ffffff66ffe6fffffff6ff4f7eff66g10/66efffce77fff7fff",
  "ff7g16/df7fffff77ff5f7fffd7fffff6f6ff57ffffffeefffeffffd9f8ffcfeaffccg13/9ffd9fdfffdff",
  "fffff9ffccffffffefffcfeffffffdffd9fffffffeffeafcfffcffffccg216/66fffff9ffdff0ff5fe8ff5",
  "fffffffecg10/73ffff6cffdff3g10/6fff5f6ffffffbff7f73fffff6fffff4ff7ffeffdf76ff6g14/effc",
  "ffffffffcff6fffffcfffffff7fff5g17/cfffffff7dff5ffffffff7ffeffcffcffdffff6ffff7g25/dfff",
  "ce9ffc979fff1fdfff7g18/6fffff7bff73g11/2fdff74ffffddf6g14/cff4ffcg17/dff5fffffefffff3g",
  "23/1fffff3fffff6g14/effeffeg14/dffcffffffffcffeffdffcg14/9ffdg11/cffffffffdffdffbg14/c",
  "ffeffeff7ff7fffffdbffffff73ff53ffffff7fff77fdffdf71fffb7ffff7g25/5ff7f77ffdffffff3f5ff",
  "57fdffdff6fff6fffffff4fffff5g23/1fff9fcfff6fffffdg19/1fff3g13/4fff4fcfffe"]

/-- Packed bitset 40 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask40 : Nat := sunMask% [
  "fffffffbfffff3ff7g17/77fbffdg17/d5g19/bff55g145/6ffeffeffeg11/67ffffeg17/edg29/dg17/dg",
  "199/effeg20/bfffff7ffcg13/eefff7g30/eg18/bfffbf7g14/ddg11/bffffffefffeg17/efffffffeg29",
  "/7fff7ffffffff7fff3g10/eg31/7g17/eg17/eg11/77ffdg14/7g23/bff5ffbg38/d5g23/dffffddg16/d",
  "dg13/3ff7g17/6fffffeg38/3fffffbg38/4g23/cg17/cg20/bfffffbfffdg145/bfffbffffff7ffff7g18",
  "/7bg10/7g12/bg41/bg16/effffdg12/eg46/bg10/edg115/bfffbf2ffeg13/eeffffeg42/bfffbg13/eff",
  "efffffeg200/7g15/dg10/dff7ff5fefffefffffff6fff6fefffeg25/6g24/7ffe7f7g23/6ff4ffeg16/ef",
  "ffeg37/77ff5fffffdffffff7f6ff7g17/dffaffdfeaffeg14/bffdg14/bffcfffffffeg30/effffffffdg",
  "224/bffdff2ff5fffffdg25/effffffbg10/6g24/efffffeffffffffdg20/effeg11/efffffcg41/dg14/e",
  "ffeg47/cg54/3g10/ddg16/cg23/dg14/bg23/7g26/eg32/effefffffcg14/bffdg23/dg47/dfffffff7g4",
  "8/7ff7fffffdffffffbg10/dg14/6g45/dg19/3fff3g13/eg10/"]

/-- Packed bitset 41 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask41 : Nat := sunMask% [
  "fffffffbfffbfbg21/7g11/3fffffffbfff7g19/bfff7g145/efffffffffeg11/6g11/7fffffefffffcg25",
  "/7fffdg17/dg193/7fffffeg46/eefff7g11/deg58/dg11/bffffff6ffff6g23/3eg23/efffff7g28/eg79",
  "/7g17/7g53/3g35/bfffdfffff5g31/bg29/bg35/3fffff3g70/efffff7g17/7ffffffbfffffbfffdg133/",
  "bfffffbfffffbfffbffffff7ffff7g11/3ffffff7bg10/7fffff7ffffffbg51/1g11/dg11/5fffffeg31/3",
  "fffffefffffffffdfffffdg119/bg11/bffffffeffffeeg10/bg11/eg12/eg10/bg17/efffffeg119/dg35",
  "/dg43/7g15/dg18/eg11/6fffffeg29/6fffff7g11/7ffffff7fffff7g23/effff7efff6g12/effffff7ff",
  "f7g24/7g11/7ffff7fffffffefff7g19/affffeag46/efffffeg24/eg233/bfffffag16/eeg11/3ffffeff",
  "ffffbg10/6fffff6ffffffbffff7ffffffefffffeg29/eg11/eg46/7g12/7g63/5g24/6g28/efffffdg19/",
  "7g23/7g11/bg23/7fffffbg53/eg23/bg95/3fffbg31/7g17/7g23/efffff7g27/9g31/3fff3g13/6fff7f",
  "fffff"]

/-- Packed bitset 42 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask42 : Nat := sunMask% [
  "fffffff9fffbfbg23/bg17/dg23/bg143/dfffffcfffff6g35/dfffdg29/dg13/dfffdg199/eg34/6ffff7",
  "g11/7g12/6g58/dg11/bffffff6ffff7g24/6eg22/efffff7g24/eg23/eg59/7g17/7fff7g61/5g23/bfff",
  "dfffff5g31/bg41/3g23/3fffffbg29/dg28/eg11/edg29/9fffffbfffdfffffffeg148/7g35/7g59/7fff",
  "f3ffffff7dfffdg12/eg35/73fffffefffffdfffdfdfffdg143/deg22/dg12/eg10/9fffffdg11/dg121/d",
  "fffdg79/7g15/dg18/ebg10/7fffffebg28/6g12/7g11/7fffff7g23/eg21/7eg35/7fffff7fffff7ffff7",
  "fffffffefff7g17/9fdfffffbg17/bg17/9fffdg19/dfff9g13/dfffffffffdg223/9fffff8ffffeeg11/d",
  "g16/6cfffff3g10/6fffff6ffffffbffff7ffffff6fffff4g29/eg58/7g12/7g47/dfffdg13/dg22/6g34/",
  "dg55/3g23/3fffffbfffff7g95/dfffffbg33/bg23/7g43/5g21/7fdg17/cfffff7g59/1fff3g13/4fff5f",
  "fffff"]

/-- Packed bitset 43 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask43 : Nat := sunMask% [
  "fffffff9fffff3g17/dfffffbg17/5g65/dg23/bg17/bg10/eg18/bg11/dfffffdfffff7fffffdfffff4ff",
  "fff6g35/dg47/dg130/7g11/7g17/efffff7g11/efffff7g18/eg29/7g34/eg36/7g22/eg17/6g17/eg11/",
  "eg54/eg22/7eg10/7g17/eg17/efffff7g24/7g23/9fffffbg35/5g47/dg17/3g71/bg23/eg83/bg11/eg1",
  "31/bfffffbg10/7g24/9g52/eg12/9g34/eg36/bg11/dfffffdg119/9fffff1g17/dffffeg18/dg29/7g11",
  "/dg125/9g11/9g71/7g11/dffff67g17/9g10/7dffffebg28/eg24/7fffff7g10/76g11/6fffffeg16/eg3",
  "5/7g24/eg10/eg12/8ffffeag17/bg17/9g10/eg30/cg226/7g12/0ffffeg12/dg16/effffff3g10/effff",
  "f7g18/efffff4g11/eg17/eg88/6g30/dffffebg34/7g36/6g53/3g29/bfffff6g35/dg35/9g29/bg23/7g",
  "16/7g84/dfffff6g11/efffff5g77/cg10/"]

/-- Packed bitset 44 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask44 : Nat := sunMask% [
  "aaaafe999df98889f8f8f8f88f88f89999f99988f88cf8fafffffffcccfca9a8f88888faabfafaaabafb8a",
  "88f8f88afaeeccffffffff3333f33111f93d11f13171f533bbf3b999f93591f131f1f13119f9f991f5b9f9",
  "f93111f13119f13b33f3bb9df9f113fb7777f77111f166f6f667fffe4cf5f444f4f445fcff77f7ff47f4f4",
  "64f4f64ff4fcf4f4fcecfcfc44f4ff44f4f476f6f6c6f4fcf4f6f677f5f744fdf4faaaf2fffffff801f0f8",
  "fff0f898f0ff11f9fffffff8f4f0f91ff9f8a0f4f888f8faa6f2fa22f2fa62f2fa22fag14/81f2337bff63",
  "eaffffffff22fbff62eaffffffff27faff2ffaffe7fefffaeeffaaeaff266eff7feeff3b7bffaf6afffaef",
  "ffe66effa26fff6666ff4754ff5e47ff4644ff4fccff5755ffffffff46fcff4f46fff6c4ffeeccff5644ff",
  "4644ff6666ffc646fffeceff6e4fff66f5ff3737f34580f82f23f24444f40488f01711f93762f20ff0f044",
  "44fcfc80f4ae88f80408f00400f06626f28e88f8f402f2eefcfc0401f0b333f32301f8affbfa1241f00f89",
  "f09b9ff94745f422f3ff0381f8fff1f4aaa9f92a23f22233f62227f68201f0f647ff77f5f50213f4ff33f3",
  "ff1ff9f911f1f9dff9ff9df1f999f9f199f1f1f1f9f111f9f19bfffffffff113f1f111f1f333f3f31ff1f1",
  "13f3ffddfdf111f1faaefef3f6fefa27f6fa66fef2aeffff37ffff26f6f2f6f6f626fef2a7f6faaefffa26",
  "f6f226f6f326f6faaffef266ffff66f6f237f6afbaff99bffdccfdfc88ecfcaaaafebfbbffcdecffaafaff",
  "a9a8fcfcecfcffffff88a8fc88a8fcaaaafe8aaffcffffffeeeefe88b9fc2222f25755fd0801f00260f28f",
  "88f011f1fb89f8f822f2f20f80f8fb88fca888f88020f00000f03333f3fffffff313f36f44f5c889f83222",
  "f21100ff180ff098cff8109cf01311fd1104f05ff4f41800f8f0a0f4f988f8362af29006f032e2f29606f0",
  "f002f2feccfcb223f32233f20100f80801f00040f10088f05555fd0f0ff244fcfc0f04fcffffffac88f898",
  "88f80400f0333bf3820ff5f00ff2ffddfd4c45f42223f2ffffff0f01f40049ff00a9f01111fb0109f000f1",
  "f00101fcf089f4ffffff4445f4024ff06667f68203f0f8abfa6745f40041f9abeffa89cff8a9cfff89eff8",
  "8fcff89fdff9afcff88dfff89dcffcf9cffea9cff889fff889cffcbbfffbcfcffcffcffbefcffc8dcff8aa",
  "aafff322ff0801ff0440ff0088ff31f1ff0180ff1ff0ff0000fff88fffa888ff0408ff0002ff2222ff8280",
  "fff2a2g14/2222fa4150f82811f0195ff100a8f01111f90100f089f8f80404f8f2a2f6a9c8f80400f81111",
  "f12222f28208f0f446f66654f4200ff06b22f64f64fdffffff89e8f80988f01911f90900f00df0f00930f8",
  "f9b9f5edccfc0940f00900f03b22f28f88f8f90af67f4ff44df5fc2262f617f0fe0e41f60f40f602ecf633",
  "51ff0340f612f0f60740fff2c0f6aac8fef244f63262f72662f6a244f6f343f66e44f6ffffff2222f21100",
  "f8fc45f40060f44488f63333fb1111f100f8f02020faf080f4fcccfc6000f00010f42223f2f211f0f006f2",
  "66f5f4444df4eeeefe898cf9888ff888c8f98898f8bbbbfb8d88f988f8f888aaf8fd99fdaf88fabdb9f9f8",
  "88f8baaffa8a88f8f88afaeeccfef889g110/333fff1f11ff1911ffdd55ff1199ff9999ff5555ff33fbff1",
  "511fff1b1fff99bff1911ff1f11ff33b3ffb733fff133ff7755ff999fff2223ffffffff2f2fff1042ff44e",
  "cff1113ff4f44ff00f0ff8000fff2e2ffaaaaff4445fff008ff3226fffffffff002ff6e4fff8a89ff2262f",
  "20140f80a41f0g12/5575fd2140f000f0f01140f8f8d8fcf8f8f888c8f8444ff42262f2f241f0f04ffaf66",
  "6f60041f0f222f3ff11f9fc11f0f040fff088f2ff99f9f1f1f1f8f8f8fafffaf080f5f888f8fffffff020f",
  "0f222fff210f0f002f2f644f5f32ffaaaaaff8f98f888fbfca8cffc8898f8999bffcdccfcfafff88c88f9f",
  "fffffbaaefa8888f8ffffffefeefe8a89f8f8aafafecdfd88c9f8f333f7fffff9f999f9fd55fdf5d9f1f11",
  "1f9f111fff3f3f3fb33fbff91f7f9d9f9f13ff1f111f1f333fff755f5ff13f3f77ff5f51ff132fbf301f3f",
  "f5cfff410f3f100fbf0bffbfdfff7fc0ff3f022f3f8f2f3f6a8fbf822f3ff00f3f023f3f2a6f7f1f0f3ff6",
  "6f7f400f3f0"]

/-- Packed bitset 45 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask45 : Nat := sunMask% [
  "aaaafa9999f98889f8f8f8f88f88f89999f98988f888f8f8fffffffcccfca888f88888f8aafafaaabafb8a",
  "88f8f88afaeeccffffffff3333f33111f93911f13151f133bbf3b999f93111f131f1f13111f9f191f5b9f9",
  "f93111f13111f13333f3bb99f9f113f37777f73111f166f6f667fffe4cf5f444f4f444fcff77f7ff45f4f4",
  "44f4f44ff4fcf4f4f4ecfcfc44f4ff44f4f466f6f6c6f4f4f4f6f677f5f544f5f4fa22f2fffffff801f0f8",
  "fff0f888f0ff11f9fffffff8f0f0f91ff9f880f4f888f8fa22f2fa22f2fa22f2fa22f2g14/01f0337bff23",
  "6affffffff22fbff22eaffffffff23faff2ffaff66fefff2eaffaaeaff226aff6f6eff337bffaf6afff26f",
  "ff666eff226fff6666ff4744ff4e45ff4644ff4fccff5755ffffffff46f4ff4f44fff6c4ffeeccff4644ff",
  "4644ff6666ffc644fffeceff664fff46f5ff3733f30500f82f23f24444f40488f01511f92722f20ff0f044",
  "44fcf480f4ac88f80400f00400f02622f28e88f8f402f2eefcfc0401f03333f30301f8affbfa0241f00f89",
  "f09b9ff94745f422f3ff0201f8fff1f4aa89f92223f22233f22223f28201f0f647ff77f5f50211f0ff33f3",
  "ff1ff9f911f1f9dff9ff99f1f999f9f111f1f1f1f1f111f9f191fffffffff111f1f111f1f333f3f31ff1f1",
  "13f3ffddfdf111f1faaefef3f6fefa27f6f266f6f2aeffff37ffff26f6f2f6f6f226fef2a7f6faaefff226",
  "f6f226f6f226f6faaffef226ffff66f6f237f6afaaff99bffdccfdfc88e8fcaaaafebbbbffcdecffaafaff",
  "88a8fcfcecfcffffff88a8fc88a8fcaaaafe8aaffcffffffeeeefe88b9fc2222f25555fd0801f00040f00f",
  "88f011f1f989f8f822f2f20f00f8f888fca888f80000f00000f03333f3fffffff113f36f44f58889f83222",
  "f21100ff180ff098cff81088f01111f91100f05ff4f41000f8f080f4b888f83222f21000f03222f29200f0",
  "f002f2feccfc3223f32223f20100f80801f00040f10088f05555fd0f0ff044f4f40f00f8ffffffa888f888",
  "88f80000f03333f3820ff1f00ff2ffddfd4445f42223f2ffffff0f01f00041ff0089f01111f90101f000f1",
  "f00001f8f081f4ffffff4445f4000ff06667f68201f0f88bfa6645f40001f1abeffa89cff889cfff89cff8",
  "8fcff89fdff98fcff889fff889cff8f9cffca9cff889fff889cff8bbfffbcfcffcffcffbefcffc89cff8aa",
  "aafff322ff0801ff0040ff0088ff11f1ff0100ff0ff0ff0000fff08fffa888ff0000ff0000ff2222ff8200",
  "fff222g14/2222f20100f80801f0115ff10088f01111f90100f088f8f80000f8f2a2f6a888f80000f01111",
  "f12222f28200f0f446f66654f4000ff02b22f24f44fdffffff89c8f80988f01911f90900f009f0f00910f8",
  "f991f5edccfc0900f00900f02b22f28f88f8f902f26f4ff44df5f42262f603f0fe0a41f60f40f602c8f613",
  "51ff0340f602f0f60240fff2c0f6aac8fef240f62262f72262f68240f6f243f66644f6ffffff2222f20100",
  "f8fc45f40040f00088f03333fb1111f100f0f00000f8f080f4fcccfc0000f00010f02223f2f211f0f002f2",
  "66f5f44445f4eeeefe8988f9888ff888c8f98898f8bbbbfb8988f988f8f88888f8f999fdaf88f89999f9f8",
  "88f8aaaffa8a88f8f88afaeeccfcf889g110/333fff1f11ff1911ff5555ff1199ff9999ff5555ff33f3ff1",
  "111fff191fff999ff1111ff1f11ff3333ffb333fff113ff7755ff999fff2223ffffffff2f2fff0040ff44c",
  "cff1111ff4f44ff00f0ff0000fff2a2ffaaaaff4445fff000ff2222fffffffff002ff664fff8889ff2262f",
  "20140f80841f0g12/5555fd0140f000f0f00040f8f8d8fcf8f8f888c8f8444ff42262f2f241f0f04ff2f66",
  "6f60041f0f222f3ff11f9f801f0f040fff088f0ff99f9f1f1f1f8f8f8fafffaf080f5f888f8fffffff000f",
  "0f222fff210f0f002f2f644f5f22ff2aaaaff8f88f888f9f888cff88898f89999ffcdccfcf8fff88888f9f",
  "fffffaaaafa8888f8ffffffeeeefe8a89f8f88afafecdfd8889f8f333f3fffff9f999f9f555f5f199f1f11",
  "1f9f111fff3f3f3f333fbff91f5f999f9f11ff1f111f1f333fff755f5ff13f3f75ff5f11ff122f3f301f3f",
  "f4cfff400f3f100fbf09ffbf9fff7f40ff3f000f3f8f2f3f6a8fbf822f3ff00f3f022f3f282f3f1f0f3ff6",
  "6f7f400f3f0"]

/-- Packed bitset 46 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask46 : Nat := sunMask% [
  "fffffff99ffff8abg10/cffff99bfffbaeg15/cfefffdaag11/ag45/d3fffff7bfffbbffff99bff77b7fff",
  "fffff753bfffbf3fff9fbff7fffff7g12/bbffffbf7fff777fffd9bfffef6fffffffffcf7fffffffffdfff",
  "ffff7fffff6g11/6fffcfefffcfeg11/7g27/cfffffeeefffffffffaabfffbfffffcffffffbg16/dbffff9",
  "fafffdbbg11/afffffffffbbbg16/abg20/77fbffeeg10/6g11/e7feffffffffeefaff6fffff7g14/bfffe",
  "eg15/6f6effffdfffff6fff67efffefcfff7f57g14/6f66ffffffffeffeff7g18/777fffffffffe4ffffff",
  "fff77fffffdg10/67eeffec8fffffffff77efffffffff6fc6fffef3ffffffff6fffff7ff2g10/bbfffffff",
  "ffeffffeccg15/efffff77ffffeg11/67g10/eg11/efffffefffff6ff7g21/7f7fffeffffff77g10/33g10",
  "/9fffff9bffffbg36/3g28/dffffeeefffbfffffb37fffb6efffeefffff37ffff66fffffffff676fff2f7f",
  "ffaaeg21/bbg16/ebg10/9bffffcg11/bbg22/9bg34/bbg10/eg119/76ffff99bfffb2ffffbeffffa9fff7",
  "ffbff7326ffffffff7802fff0f2fff98fff7ffffffff6fffffffff777fff222fffffffffeag111/6667g14",
  "/636bffeaafffffffff632fffffffff638ffff8fbg14/7g12/b33fffbbbfff74fffeccbfffffffff9ffffe",
  "9g10/efcfffffdfffefeg10/dcffffdffffe9dfffefffffeg25/dg118/666fff9fbffeaf3ff7b7ffffffff",
  "f7fb3g23/2ffe9efffefffff7ff3g15/666ffff77fffcafff6feg16/befffe98fff7993fffb3g21/edceff",
  "6g19/bbfffb2effff4fffffffffe6f6g14/effag11/3fff3f6fffffffff7f3ffffffffebfag11/3fffffff",
  "ffbfffff3f3fffef7ffffffff66fffff9fbfffcffff63fbffecg10/73g10/71fafff0fafffdfeff6fffff6",
  "ffafffffffff7fbfff2fefff6ffffecg220/777fffff9bfff933fffffffffbbffff99bg14/7533fff1f3ff",
  "fb9bff7fffff7ff3g10/33fff33ffff757ffffffff6667g16/efffeeefff7f73ffff66ffffffffe766fff6",
  "f2ffeefaffeffffffffbg15/6eaffff6fffefebff6ee6ffffdbg20/7df7ff6bf6ffffffff7953fff8fafff",
  "afaffefffff6g18/a6ffffe67ffefdbfff66g11/bffff36ffff89g22/afffff2fffff8cg22/37ffff22g16",
  "/efeffffdbffffffffefefffe8dffffbfbffefeeffffffffeccafffffffffafeg21/bfbfffaeaffffcfffe",
  "efbfff7f7fffffffff9fbg15/bf3fff3f7fffffffffbf3fffffffffbfbg11/3fffffffff7f7fffff3fffff",
  "ffffdfffff6g11/cfffff7fffffafffffffbg15/2f3fffff3fff8g25/7fffffffff6fffffcffff"]

/-- Packed bitset 47 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask47 : Nat := sunMask% [
  "fffffff9fffffag17/dfffffbg17/cg65/dg17/dg23/bg16/7g12/bfffffbg11/dg59/cg47/dg17/ag35/d",
  "fffff9g29/bg40/7g17/eg11/e7g16/efffff7g18/eg16/7g17/7g11/7g17/6g36/7g40/7g36/eg47/eg16",
  "/efffff7g17/eg11/eg17/efffff7g24/7g119/efffffbfffffbg35/6fffff2g29/bg29/9g41/9g35/bg11",
  "/eg125/9fffffbg16/7ffffffbg17/8g35/bg11/eg112/7g17/7g36/9g29/bfffffbg11/dg17/9g22/eg12",
  "/dfffffdg161/7g89/7g11/dffff6g29/7dfffffbg28/eg42/7g47/7g58/eg12/cffff7g18/bg10/7fffff",
  "f0g10/efffff7g18/2fffff7g226/7g12/9g17/dg16/75fffff1g16/7g18/3g16/e6g28/7g18/7fffff6g1",
  "0/eg24/7g16/6eg28/7dffffebg11/9g22/7g18/efffffeg11/6g47/afffff7g35/3g17/eg46/eg36/bg35",
  "/9g35/bg53/dfffff6g11/cg83/6fffffdffff"]

/-- Packed bitset 48 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask48 : Nat := sunMask% [
  "fffffff9dffffbg17/dg23/dfffffdg167/cg41/dfffffcg41/dg17/ag47/dbg41/ag52/7g11/eg29/eeg2",
  "3/dfffffffff67g28/6fefffffffffefffff7g18/7g40/6g19/efffffffff6feg35/bg118/7g125/bfffff",
  "bbg34/6fffff3g29/bbg17/bg10/bbg77/bg10/eg132/bg15/7fffffffbg23/9fff7g25/bg11/bg129/7g1",
  "7/ebbfffffffffefcg34/bbffffbbffff7ffffecg40/eg35/eg150/bg10/7bg10/7g30/9g29/7g11/dbg22",
  "/bg17/bbg27/6g19/bg70/7g10/eg36/eg17/9fffffcffff63g17/bg10/77fffff1fffffdffff6fffff6g1",
  "8/2fffff6ffffeg229/9ffff9bg16/dg17/dfffffbfffffb9g23/bffffbg46/7fffffffeg16/7ffffeffff",
  "feg24/7efffffffffefeg33/7dffffeg11/7dg11/eg10/6g18/efffffeg59/efffff3fffff8cg28/2ag23/",
  "dg29/eg22/ag23/bffffffeg76/bg41/dg17/cg47/cg35/efffffdffff"]

/-- Packed bitset 49 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask49 : Nat := sunMask% [
  "fffffffddffffdeg11/cg11/eg16/dfffffdeg178/dg29/dfffffcg41/cg29/cg35/dbg41/ag64/eg29/eg",
  "24/dfffffffff7fffffffcg21/6f6fffffffffefffff7g19/7g39/7fffffffbfffffffff77eg47/bg118/7",
  "fffffeg126/3fffff7fffffeg11/6g11/7ffff7g30/bg16/ebg11/bg17/bg59/bg10/eg126/dfffff7g11/",
  "dfff7fffff7f7g11/dg11/dfff7g19/7fffff7g143/7fffffag11/bg11/8g35/bfffffbffff7fffffcg11/",
  "dffffedg12/cfffffffffefeg10/ddffffdfffffdffffefffffeg155/efffff7g42/dffffeg36/dbg29/ag",
  "39/6g19/bfffff7g52/7g11/7g10/eg36/eg17/dfffffdffff7ffffffcg10/77g17/5fffffdffff6fffff6",
  "g18/7fffff7ffffeg269/75fffff5g10/7fffff7g18/7g41/eefff7g17/e76ffff7g10/eg24/7effffffff",
  "fefeg33/7fffff6g11/7g17/efffff6g18/efffffeffffeg31/9g22/efffff7fffffccg28/6eg40/cdg34/",
  "eg29/eg29/dg23/7g83/dg11/eg23/eg11/eg41/dffff"]

/-- Packed bitset 50 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask50 : Nat := sunMask% [
  "fffffffdffffffabg15/dfbffffeeg15/cfefffdaag185/7fffff6g15/cfefffcg41/dg18/abg33/dfffff",
  "dfaffffbg23/bbg16/bbg20/7g17/eg23/eefbffffffff7g18/eg24/dfffffffff7g14/7g14/7ff7ffffff",
  "ffeffeg23/7fffffffffecg16/dg28/77eg16/ef3g14/7g13/bbfffffffffefffffddg100/7f7g130/b7g1",
  "7/7ffffe6fffffffff7f7fff6f7g28/bg17/bg89/bg10/eg125/ddg21/7fffff77g17/4f7fffddg24/7fff",
  "7f7g140/7g17/7fbg16/dg30/b7g10/dg21/edg22/efeg10/ddg10/dg10/eg158/3g17/3g23/2fffdg41/d",
  "bg36/3g52/bbg10/cg42/3fffff7fffffffff7f7g11/bg27/7f7g21/dfbfffdffff7g32/bfff4fag14/6g1",
  "4/bfff7fffff7g235/bfffdf3g15/dfbg14/75f7fff5fbg14/7g14/bfff7g46/7ff7g15/7fffff6f2ffeef",
  "ag27/6feffffeffffffbg11/bg20/7ff7ff6ff6ffffffff7ff7fffefag14/6g18/efffffee7g22/bg40/6f",
  "ffffccg28/7g52/eg14/bfffffffffefeg23/bg10/dffffffbg15/dfbg17/3fff7f7g23/bg57/dg19/bg23",
  "/3fffeg25/7g20/"]

/-- Packed bitset 51 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask51 : Nat := sunMask% [
  "ffffff99dff9fbfff9g14/dfffbdfff9fdg11/ddffdb9ffffdfdfffbffffbbbfffbg145/efffcf6fffef5g",
  "15/cf4fffefffffdf5fffcfcfffcfefffffefffef7fffef6g17/4g17/abg10/cg30/affffcaffffeeffffe",
  "fffffeeffffeg18/ag22/efffffeg35/eeffff66g22/eeg10/66fffffffffdg11/eeffffeg17/ceffffeg1",
  "1/eg12/effffeeffffceg33/bffffffef7ffea7g11/7fffaffffffef6ffeffaffeafaffff76ffaffffffef",
  "ffffeffffag12/b73g14/dfffffefefffeg13/7fffcf7fffff7g15/dfefffef6fffefefffef6fffcffffff",
  "f7fffdf6g125/a2ffeff7ffff2ffffff3ffffffffef6ffffff6ffef3affffeefffff6ffff7fffef32ffffa",
  "fffef26g10/6g11/bfffffefffcaafffeaaffffbfbfffcfffffeefffffffffdfffffdg12/8efffffaaffff",
  "ffffdffffffeefffe8ebg117/9fffffff3fffbfffffbfffffdfffff9fffffdfffffdfdfffffbfffffbfffb",
  "f7fffdfffffbfffffbfffffff1fffffffffbf3g125/2ffef27ffff3ffffff3ffff9fff8ffffffffcffcg14",
  "/4ffcf7fffbf66ffef3fffaf8affaf7fffcf4g10/9g11/bffffbafffff9fffffafffffcffffcdffffdffff",
  "feffffffbffffacffffebfffffcffffcfffffbfffffccg124/dfa3ffafb7ffbe4ffff9b3fffc7fffccdfff",
  "cc46ffcf3effef9effc867ff895fffbf37ffbc6fffcff6ffef6fffca63g21/afffffag11/ag19/bfffffff",
  "ffag13/2fffag17/eg19/6ffeg14/5fff87fffefffffed77fffffcffeafcffefecffeb6ffffe66ffea6fff",
  "effeffeeeg16/d9fff9fefffea2fffee4ffffbbffff91fff9c4fffcf7fffff3fffefdfffde6fffca5fffef",
  "2fffaf2fff8f2fffae6fffccg227/bfdffffbbg10/bffff9b9fffddg10/dddffff9bffff99fffdfdg10/bb",
  "fffbffffff9bfffffffff9d9g17/6fffbeffffe6ffff9f7g15/ce6ffff7efffafffffc6fffff7ffffbe7g1",
  "0/7efffffffffceeg16/efffcg12/ddffffedfffeddfffdddfffdfdfffcfefffeeefffcccg11/efffefcff",
  "fffefffecg13/dffffffffdg23/9fdfffdfffffef3affff9affcfffffff5fffef32ffffbfffdf36ffaf7ff",
  "fff7g12/dffffffffdfffffff8fffff9fffffdfffdfeg17/afffffacg11/effffafffdfaeffffffffdffeg",
  "14/bfffffbfffffff5ffffff9ffff1g18/9fffffdg10/5fffbf7g12/9ffbfffffff59fffffffffdffffffe",
  "fffcbafffbffffffbg11/effffcg12/acfffcaag11/bfffbaefffffefffffffffc9dffff"]

/-- Packed bitset 52 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask52 : Nat := sunMask% [
  "fffffff9dffffbg18/dg22/ddffffdg17/bg149/efffff6fffffdg17/cg11/dfffffcg17/7g23/cg131/eg",
  "71/eeg58/eg89/7g78/bg22/eg29/7g29/eg17/7g131/b3fffff7g11/3g10/effffff7ffff3ag22/32ffff",
  "bg29/bg11/afffffbffffffbg10/eg35/aag16/eg132/3g35/dg41/3g11/bg131/7ffffbffffff7g17/cg2",
  "8/66ffffbfffffbbffff7fffffcg234/3g17/3g10/dfffff57g10/dg30/7g11/bg59/bg23/2g76/7g35/7g",
  "11/eg17/9g11/3fffff5g11/bfffffdfffff7fffff3fffffdg17/7g17/7g234/dffffbbg10/bfffffb9g16",
  "/dg12/dg16/bbg10/bbg10/d9g22/efffff7ffffff7g16/eefffffeg22/e7g10/7eg10/eeg34/dg11/dfff",
  "ffdg11/eg29/efffffeg65/3affffdeg16/33g10/36g23/dg16/bfffffbg11/eg17/eg23/bg54/bffffbg4",
  "1/7g12/bg11/9g16/eg47/cg17/bg23/dffff"]

/-- Packed bitset 53 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask53 : Nat := sunMask% [
  "fffffff9dff9g20/dffffffff9g19/dg171/dfffffef7g15/cf4g15/efcfffffefffffefffef7fffeg19/5",
  "g137/eg41/67g22/eg12/7g46/eg29/eg101/7g35/7g45/ef7fffff7g23/6fffeg19/7g132/7fffff7ffff",
  "2ffffff3g10/6ffffff7ffff7bg11/7ffff7fffff3g11/2g11/7g11/bg15/efbg17/eg29/efffffbg17/ef",
  "ffeg344/7fffff7g29/dg22/7fffff6g21/dg29/bg35/eg17/eg23/cg139/7ffffff3g16/77ffff7g11/7f",
  "ffff7g18/7ffff7g66/bg92/eg17/efffffffefffff6fffffffffeg470/7g34/eg17/6fffff7fffffeg45/",
  "dg98/dffffffffdg23/9g13/7bffffdg11/7fffef3g11/b7ffff7g35/afffff9g29/efffffeg33/dg17/bg",
  "13/7g11/9g18/bg16/5fffbf7g12/bg10/79g20/dg43/cfffffeg11/bg11/efffffffffefdffff"]

/-- Packed bitset 54 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask54 : Nat := sunMask% [
  "fffffff9dg23/dfffbg24/dg197/eg17/cfffffeg35/dg137/eg41/66g22/eeg21/dg53/eg67/7g16/7g29",
  "/77g33/bfbg52/7g17/eg11/eg17/7g138/7ffff7ffffff7g10/7g12/ag11/6g10/72g10/3eg22/bg17/eg",
  "17/eg35/bg17/eg348/7fffff7g11/7g46/66g10/cg252/7g11/7fffefffffeg12/7g10/e77fffbffffff3",
  "7g63/bg43/2g63/bg31/efffffffffe6g12/eg21/d9g17/effffbbffffb7ffffc6g11/7fffffdffffeffff",
  "faffffff2g11/3fffff6ffffdg343/7g33/eeffffffeg10/6g10/be7g11/efffffffffdg66/effffeeffff",
  "eg18/efffffeg65/7affffdg18/bg11/eg40/efffffbg29/efffffeg65/7ffffffdffff3g24/dg16/7g12/",
  "9g11/9fffffffffdg23/bg29/ecffffeag11/bg11/eg10/9dffff"]

/-- Packed bitset 55 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask55 : Nat := sunMask% [
  "fffffffddg23/dg22/ddffffdg179/dg35/cfffffeg35/cg29/eg36/bffffeg36/ag28/eg35/eeffff6g23",
  "/eeg33/eg29/eg11/eg23/eg41/ef7ffff7g11/7g18/eg10/7g34/bfbg52/7g17/eg29/7fffffeg132/7g1",
  "1/7g17/6ffff7ag148/efffffeg348/7ffff7g24/cg41/bg10/cg10/bg23/bfffffafffffeg29/eg11/eg1",
  "51/7g11/7g39/bg71/bg19/bg27/ag59/b7g11/7g22/bg11/ag12/eg17/dg10/affffff4ffffbfffffb7ff",
  "ffeefffff7fffff7fffffdffffe6ffffag18/7fffff6ffffeg347/bffffff6g22/ee6ffff7efffbffffff6",
  "g24/efffffffffefeg64/effffeeffffeg18/efffffeffffeg60/7affffdeg29/eg40/cg35/efffffeg23/",
  "eeg52/7g54/bg11/9g64/cfffffeg35/dffff"]

/-- Packed bitset 56 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask56 : Nat := sunMask% [
  "ffffffffdffbfffbfbfffffffffafbffffffffeafffffefeffffffffdfffffebg11/efbfffafbfffffffff",
  "efag126/effffefff5ffeff6fefffcfffff7ffeff6feeff4feeg10/eeffdfeeg14/6feeff6fffff7fffff5",
  "ffdffdg16/33g11/effff77g11/6g10/afffffag17/6affff67g16/bbg10/eag46/eg18/efffffbffff6ef",
  "fffeg21/cfdcffffffffeff6fffffdffff55g14/efffffffdfffffefffdg11/ef7fffcf5fffffdfffeg17/",
  "dfccfaffffffef76fefffefbffffffff6ffeg14/cffeg11/affffffeffffaaffaffffffffeffdfe9f99g11",
  "/bfafffffbfffbfag14/7ffeg11/bfffffefffbfffffffag11/efffbg17/bg119/effffbfffffeefffffeg",
  "10/affeg14/affeg15/efeffafffffag17/bg18/dfffffeg16/eg17/eg20/eg27/dg340/3fffff6g11/7ff",
  "fffbffeg29/effffffff6ffeff3fffffaffafffffeg12/dfdg21/dfffffefeffecffffefffffeffcffeffd",
  "fffeffffbcffffeg14/cffbfffffedg20/3fffff3g11/dfffff3fffffdg17/bg11/7fffff7fffff3fffff7",
  "g20/effffefff3fbff7ffbffffffff7fffafbafeeffffeg11/efffbfeffffffbff7fbff32faeffefffffff",
  "feff7feg12/efeg18/bfffff7ffbffffffff7g10/bg23/2fffafaaffff7g42/effbf55ffbf62fefffcfeg2",
  "3/ebfffffeff7feaf46ffffe7fefff5g14/9ffcfaffffffaffefffffeffbfffffbfffffcffffefffffbfff",
  "ffffffdfeeffffaeffcfefffffag11/beffdfeg348/bffbfffffdg20/bg11/bffbffdffffffffdffff37g1",
  "0/bfffffffffdfb9ffffffffaffafbfffbfbg15/7ffbff6fefff7ffbffffefffffefffffeeffffaeffffee",
  "ffffefff3fffffffafffffebffbg16/3ffbg29/efffffaffafffffcffeg11/affag11/effag18/effafeff",
  "fbffefeffefff8ffffffffefeefefffffeg17/eg12/efeefecfcbffffeefeffffffffd9g13/bffb9fbffff",
  "fffff9ffff55ffff33g13/bffffffffdbg11/5fbff77ffff77ffff97fbffffffff9fffffffff8g11/bffff",
  "bffffffbg10/effffffaffffaffffffaffffeeg16/bbg17/9fffff"]

/-- Packed bitset 57 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask57 : Nat := sunMask% [
  "ffffffffdffffffbg11/ag10/eefffffeg16/ebg11/eg17/eg137/7g11/efffff7fffff6ffefffffeg11/e",
  "fffffeg17/eg14/7ffdg19/bbg11/eg17/eg10/afffffbg23/eg17/bbg77/eg11/eg26/dfdg23/57g14/eg",
  "13/eg21/cf7g27/dfdg11/7eg16/6g17/eg30/ag14/9f9bg239/efffffeg136/eg395/6g11/7fffffbg47/",
  "3fffffag21/dg23/dfffffefefffcg23/efffffcg158/3ffff7g11/7fffafbeffeg41/effeffffffffeg47",
  "/bffffffff7g38/afaag52/57ffbf66fffffeg26/bg11/afeeffffe7fffff7g14/dg14/efffffeffbfffff",
  "bfffffcg23/effffffffeg20/eg395/bffbffdg35/dfbg36/7fffff6fffff7g20/efffffeg49/7g41/ag35",
  "/eg24/bg17/ag11/eg47/bfffffeg11/bg17/bg17/7ffff3g23/dbg22/7fffffb7g10/9g33/bg17/eg11/a",
  "g41/9fffff"]

/-- Packed bitset 58 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask58 : Nat := sunMask% [
  "ffffffffdg255/eg11/efffffeg55/7g17/7g23/afffffeg17/6g83/eg57/dg41/eg29/eg37/dg29/7g63/",
  "bf9g365/eg407/3g17/7fffffbg41/6g11/ag251/7g11/7fffafffffeg29/bfffffff7g15/eg47/bg43/2g",
  "57/bf5fffbf6g33/bfffffeg13/eg21/dg23/bfffffbfffffcg23/eg29/eg401/dg13/3g11/bfffffffffd",
  "fbg69/efffffeg49/7g41/ag23/ag11/eg35/eg17/eg41/eg11/eg47/dfffff3g41/7g11/9g11/9fffffff",
  "ffdg23/bg17/eg11/efffffeg35/9fffff"]

/-- Packed bitset 59 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask59 : Nat := sunMask% [
  "ffffffffdffbfffffbfffffffffefbffffffffeefffffefeg27/eg17/efag135/5fffff7fefffefffff7ff",
  "fff6fffffcfeeg10/eeffffeg27/7fffff7fffffdg16/77g11/effff77g11/6g10/afffffeg41/bbg11/bg",
  "46/eg18/eg40/dg12/7g10/55g14/eg13/eg33/eg17/dfdg12/efffffeg10/6g17/eg42/dff9f99g11/bfb",
  "fffffbfffbfbg14/7g14/bg51/bg131/efffffeg47/efeg86/eg20/eg368/3g17/7fffffbg53/affafffff",
  "eg14/dg29/eg14/efffffeg11/bfffffeg17/bfffffeg21/7fffff7g11/dg11/dg77/3ffff7g11/7fffbfb",
  "g102/7ffbffffffff7g89/effbff5ffbff6g53/7feg33/efffffeffbg11/cffffefffffbfffffffffdfeff",
  "fffffffefeg17/beffdfeg434/bg36/7fffff6fffff7fffffffefffffeg12/effffeg17/efffffeg20/7g3",
  "8/affaffffffffeg26/effag35/eg12/eg10/eg47/eg126/9g23/bg17/affffaffffffeffffeg36/9fffff"]

/-- Packed bitset 60 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask60 : Nat := sunMask% [
  "ffffffffdffffffbg11/ag11/bg22/eg12/eg17/eg128/effffffff7fffffefffffefffff7fffff7ffffff",
  "ffeg11/eg32/7fffff7ffdg19/77g11/eg28/afffffbg23/77g16/bbg77/eg10/7g27/efdeg11/eg10/57g",
  "14/eg13/eg23/5fffffffffeg17/dfceg17/eg10/7g17/eg30/bffffffffefffff9f9bg11/bg11/bg65/bg",
  "17/bg119/eg11/efffffeg47/eg88/eg395/6g11/7fffffbg47/3g27/dg23/dg92/7g77/7g34/7g11/7fff",
  "bfbbg23/bg52/eg24/7ffbg49/bbg47/effbff7ffbff3g44/bffffffff7g35/efffffeffbg44/eg20/eg39",
  "5/bffbg40/bfffffffffeffag23/7ffbff7g47/3g14/bffbg58/ag57/eg77/dfdg177/eg11/ag41/9fffff"]

/-- Packed bitset 61 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask61 : Nat := sunMask% [
  "ffffffffdfffffcbfffffaffffcag11/bg16/eeffffebg22/cafffffeffffeg123/6g11/7ffefffffeff7f",
  "f7ff7ff7ffffffff6ffffffffeffefffffeg17/eff5fffff7fffff5fffffdg16/abg11/eg29/affffbg23/",
  "bbg16/bbg20/3fffffffefffffffffbffbffffffffeffeffffffffafffff6g17/ef6eg26/6f5effffffff7",
  "fffffffcdffff55g14/6f46ffffeeffefefff7g17/ef76fffffeffff4ffffffdffffffff7f82fffff7g14/",
  "3ff1ff3f7g17/a2ffffffff6g19/88g14/bf99g11/3g11/9g17/7g17/1fffff9g23/9g11/5fffffbg119/e",
  "ffff27ffff6effffeeffff77g16/67ffffa7g28/ag17/bg29/abg28/eeg28/bg11/efffffbg11/dg24/dg1",
  "6/ddfffffdffffddg34/ddffffddffffffff7f67ff7f6fffffefffffdcff7fffff7f7g11/ceffffe5ffffc",
  "fff7g19/46fffff7ffffeg135/7f4bffffafff7f73ff7f3bg16/8bg28/13fffffbffffcg15/afefffefcg1",
  "1/cfffbfffffbg13/cfffffffffbfffffeg17/eg38/7fffff9g11/5fffff3g11/1g11/bg29/3g22/57ff2f",
  "f3ff3f7fffffffff3fd1ffbfbbg17/6ffafd9ffeg37/9g11/66g16/9dfffff3ffbff3g10/78ffffb9ffefc",
  "dffeg19/88g10/5g15/bff2g23/1ffbff3g11/5ffffffffaff9g20/affcfffff7fffff5g14/bfdeffff5ff",
  "f3ffdffffccff3f77g16/6cffffc4ffffcdffeg20/5g11/5ffffddg224/7ff7ff7ff5fffffdg11/dg23/df",
  "fffffff7g20/7g38/3f4fffffecff3f53g14/ef4fffffe2ffbffbff6g26/effff4fffffbfffffffff2ff2f",
  "feg17/7ff7ff3ff7ffffffff7ffafffffag29/3g11/7ffbffbg16/11g10/99ffffd9g22/a3ffffc9g29/3f",
  "fff5dg26/efffffffd8g20/effag32/efd9fffffaffffddfffff9g16/99fffffdg11/3ffff33g10/7g12/b",
  "g22/77fffff3g10/9g21/bffbfffffbffbffbfffff7ffffffffeff3fffff3ffaffbg23/7g14/bffbff"]

/-- Packed bitset 62 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask62 : Nat := sunMask% [
  "g14/ebg23/bg17/effffeg159/eg50/effeg23/eg37/abg41/affffbg23/bbg16/bbg20/7g41/ag53/efde",
  "ffffffff7g13/dg15/7fdfffffffffeg23/effefffffeg47/bff3g20/bg28/8ag29/bg95/bg119/effffbg",
  "71/ag17/bg60/eg28/bg137/efff7feg21/7g25/cg23/eeg146/7g38/bg35/bg20/afefffefeg21/bg13/d",
  "fffffffffbg23/eg62/bg11/bg11/bg29/bg22/dfffffffff7g13/dbg23/effaffbg40/9g12/eg23/bffff",
  "fbg22/cg23/8bg26/bffbg23/bffbffbg20/bffbg20/bg29/bfdfffffffff7g38/eg278/7g152/affbffbg",
  "29/eg10/bfffffffffeffag26/7g11/7ffffffffag64/bg47/cg96/bg32/efdbg17/bg17/bg17/bfffffbg",
  "128/ag41/bfffff"]

/-- Packed bitset 63 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask63 : Nat := sunMask% [
  "ffffffffdfffffebg10/dag11/bg22/ebg158/eg11/7ffffffffeff7ff7ff7ff7ffffffff7ffffffffeffe",
  "g23/eg14/7g22/abg11/eg29/affffbg41/bbg28/eg60/eg26/efdeffffffff7fffffffcfffff57g16/7ff",
  "fffffffefeg21/ef7g29/cg27/7f7g18/3g28/8ag14/bf9bg11/bg11/bg77/7fffffbg119/effff27ffff6",
  "effffeeffff77g16/7ffffff7g28/ag17/bg60/eg394/6fffffag11/bg47/3g27/bg19/cfffffffffbg13/",
  "dfffffffffbg62/7fffffbg17/3g11/bg11/bg29/3g22/dffffff3ff7f7g11/dfffbfbbg17/6ffffdg53/e",
  "g17/9ffffff7ffbg20/bg28/8ag26/bffag23/7ffbff3g11/7g32/affefffff7fffff7g14/bffeffffffff",
  "3ffffffffeff7g26/eg353/7g38/bg31/7ffffff3ffbffbg40/bfffffffffaffag20/7ff7ff3ff7fffffff",
  "f7ffffffffag44/bffbg16/bg11/9g35/cg63/efffffffdag23/bg32/efdbfffffag11/bg16/bbg17/7fff",
  "f33g10/7g12/bg22/77fffff3g10/9g54/3fffff3ffaffbg23/7g14/bffbff"]

/-- Packed bitset 64 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask64 : Nat := sunMask% [
  "g249/7fffff7g53/7fffff7g35/eg34/bg41/bg29/eg59/6eg28/deg16/dfffff57g28/eg23/7g29/cag28",
  "/7g17/eg30/eg14/bf9g12/bg11/bg65/bg11/7g125/eg11/efffffeg106/ebg28/eg395/6g11/77ffffbg",
  "17/ag29/37g26/bg19/cfffbfffffbg23/bg62/7fffffbg17/3g23/bg29/7g22/dfffffffffbf7g11/d7ff",
  "bfbbg23/bg52/eeg16/9ffffff7ffbg23/efcg23/8bg26/bffag23/7ffbff3g44/affefffff7g32/bfffff",
  "fffeffbg380/7g38/bg11/bg29/bffbg40/bfffffffffeffag23/7ffbff7g47/3g11/7ffbg19/3g11/9g29",
  "/afffffcg71/deg56/efdffffffeg140/bg41/ag41/bfffff"]

/-- Packed bitset 65 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask65 : Nat := sunMask% [
  "g222/eg53/eg173/7g41/ag56/eg77/eg29/eg26/3g50/cg245/eg548/7g95/bg29/bg23/bg68/dg104/7g",
  "41/bffdg53/eg41/dg11/dg23/dg56/bg14/dffffffffbffdg20/bffdg38/7g317/7ffdg110/7g41/bg53/",
  "effeg26/7g11/7g74/dg176/effdg35/dfffffdg146/ag41/bfffff"]

/-- Packed bitset 66 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask66 : Nat := sunMask% [
  "66c47f29a12f24802f7fd57ffffffff090ff21802f33bb3f6080ff6cf46f20a02ff0f46f69cf2fffffffb2",
  "802f22f62fffffff3880efeeefff26ef3f20cf3g14/8dfbf21cf3f33ff3feccfff30ff7ff0cf3ff0ffff68",
  "cf3fffffffaccfbf22ff3ff5cf7f39cfbfe6c46fa0a42fffffffffdf7fffffffff942fa1842fbfb73fe08f",
  "2fa8f42fa094aff0f56fe8df3fffffffa0c42faffefff4c66fb88fafeeccefececefa888afffddffffffff",
  "f89cafedffefb999bfe8f8afa9f8afaeafaff8fcefe8cfafffffffaabaag13/bf88ef66e4efffffff228fa",
  "f7fd5fffffffff090afefc4ef31d1bf64c4ef64f6ffa8f9affafdef68dfag13/aafaaff6e6ef3aa2af67c4",
  "6f22a8ff32f06f7fdf7ffffffff290ff67c46f33917f6a807faafaef22f06ffff46feacfefffffffa2846f",
  "22f26ff6c66f3a80fff7f57f60f02f20f06f7ff57ffffffff0f0ff33ff2fb1f13f60f02f22f32f64f56ff0",
  "f46f7fff2fffffffa8f8affffffff4ff7f7cf4ef66c46f20a02fa0802f7ff77g13/2f802fffffffe88faf2",
  "4f02f20802ff8fcef79df3fffffffa888af2ff22ff4e66ff8f0af7fd56f22b32f20932fffddfffffffff0d",
  "13f29912f31d37f60912f68f12ffffffff8f56f68df3fffffffa0952ff2f7afffdf6f3895af77c46f30a82",
  "f32a06f7fd57ffffffff0f1af33802f33917f74c46f30f02fb888aff8f47f78cf2fffffffb0843f33f33ff",
  "fffff3aa2fffecc6fffffff6cfc6g19/29882f3fbb3f68882f28f82f28882ff9fd7fe8cf2ffffffff99b3f",
  "fffffffcef6fffffff77f77ff1f17ff3f13f7fd57ffffffff3b33f31d13f31913ff999bf33f13f31913ff1",
  "f57f79df3ffffffff1913f33f33fffd77f39f1bf7fc4efa0a12f23a22f7ff57ffffffff0f8ff318f3f3191",
  "7f60802f30f02f208f2ff8fcefe9cf2fffffffe6e66f33f33fffffffb8f8afffccefb9a8afb998bfffddg1",
  "0/ddefffffffb99ffff98fbfb9f8ffb98aaff9fceff9cfffffffffb988afbbfeaffdceeffdecef6ed56f2f",
  "f32fffffff7fd5fffffffff8d12f2bd52fb9d9bfecddafa8f12f68d1fff8f56f68df2fffffffa8d32f2af3",
  "3ffddf6f38d1afffffff2fe02f28c02ffffdfffffffff0d02f2fe22f3ff33ff0c02f60f82fb1df3ff8fcef",
  "7bdf3fffffffa0c02ffffffff4f66fb8c8aff7d5fffffffff5d5ffffd5fffffffff191bff5d5ffb99fbfff",
  "d5fff5f1bfb193bff1f5fff9dfbffffffff1f9bfb3f3fff5d7fff9ffbff6c47fffb02f28942f7ff57fffff",
  "fff0912fffffff31913fffffff2ff22f20802ff0fc6fe8cfafffffffa08f2fa2f2aff4c66ff884af6fc56f",
  "2cf46f28802fffdf7ffffffff8902f2f802ffffffff88f2fffffff6cc56ff8f46f68cf2ffffffff888af2a",
  "f22ffccf6ffffffff7f57fb3b13fffffffffd57ffffffff3b13fbf917fbb91fff7d57fb3ff3fbb99bff3f5",
  "7ffbdf3fffffffbb9ffff3f33ff7f77fffffffefccff31b13f20802f7ff57ffffffff090ff21a02f31913f",
  "62aa2f20f0ff20806ff0f57f68cf3fffffffa4802f22f22ff5c6ff3880ef66c4ef6fa2af2488af7fddffff",
  "fffff090af2182af31b9bf6082af25f0af2aafaff1f5ef68cfefffffffe2a2af22f2aff4c6efffffffffd4",
  "efffb0afff90efffd5g10/98afffd0bfffd5ffffd8bffff0afff90affff4efffdfag16/affffd6g14/3ff3",
  "7f31d17fffdg10/1d17fffffff33f37f75d17f31f9ff31d17ff1f57f79dfffffffffb1d17ff3f37ffdffff",
  "f9d1ffffffffa8a8afef8fafffddg10/dcefffffffb999bfe98dafa8f8afaaeaaff8fcefe8cfag13/aafeb",
  "ffdceefb888af67c46f21a02ff7cf7g15/906f21842f31917f7195bfa9f02f67c66ff1f57f69cf6fffffff",
  "af88af33f22ff5c66ff980af76c46f30a02f30806f7ff77ffffffff4982f3f803fbd9dff70822f37f22f30",
  "80fff0f46f79cf2fffffffbf88bf3ff22fffffff3880affefceg15/ddfffffffff8faffe9ffafbfbbbfe8b",
  "aafaafaafe8daaff9fdffe8dfafffffffaa99affffffffcdeefb9f9bfeffc6fffffff21f02f7ff57ffffff",
  "ff1f02f75f46f33ff3f61f22f2ff22f21f0fffff4ef6fff2g13/23ff3ff7f66ff9ffaf66ef6ff4ef6f208f",
  "6f7fdf7ffffffff09f2f23af2f319f3f608f2f20ff2f2a8f2ff0ff6f7acf2fffffffa0ff2f22fffff4cf6f",
  "388faf"]

/-- Packed bitset 67 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask67 : Nat := sunMask% [
  "66c47f21a12f20802f7fd57ffffffff090ff21802f33b33f6080ff64f46f20802ff0f46f69cf2fffffffb0",
  "802f22f22fffffff3880afeecfff22ef3f20cf3f7g12/8dfbf21cf3f33ff3fe8cfbf20ff3ff0cf3ff0ff7f",
  "68cf3fffffffa8cfbf22ff3ff5cf7f39cfbfe6c46fa0a42fffffffffdf7fffffffff942fa1842fbfb73fe0",
  "8f2fa0f42fa0942ff0f56fe8df3fffffffa0842faffefff4c66fb88fafeeccefececefa888afffddffffff",
  "fff898afedffefb999bfe8f8afa9f8afaaafaff8fcefe8cfafffffffaabaag13/bf88af66c4efffffff208",
  "faf7fd5fffffffff090af6fc4ef3191bf64c4ef64f4ffa8f9aff8fdef68dfag13/aafaaff6e6ef3aa2af67",
  "c46f22a0ff22f06f7fdf7ffffffff290ff67c46f33917f62807faafaef22f06ffff46feacfefffffffa280",
  "6f22f26ff6c66f3a80ff77f57f20f02f20f02f7ff57ffffffff0f0ff23ff2f31f13f60f02f22f32f64f56f",
  "f0f46f6fff2fffffffa8f8affffffff4ff7f7cf4ef66c46f20a02f20802f7ff77g13/2f802fffffffe88fa",
  "f20f02f20802ff8fcef79df3fffffffa888af2ff22ff4c66ff8f0af6fd56f22b32f20912fffddfffffffff",
  "0913f21912f31913f60912f20f12ffffffff0f56f68df3fffffffa0912ff2f32fffdf6f3891af77c46f30a",
  "02f30802f7fd57ffffffff0f12f31802f31913f74c46f30f02fb888aff0f47f78cf2fffffffb0803f33f33",
  "fffffff3aa2fffecc6fffffff6cfc6g19/29882f3fbb3f68882f28f82f28882ff9fd7f68cf2ffffffff999",
  "3ffffffffccf6fffffff77f77ff1f13ff1f13f7fd57ffffffff3b33f31913f31913ff999bf31f13f31913f",
  "f1f57f79df3ffffffff1913f33f33fffd77f39f1bf6fc46f20a12f23a22f7fd57ffffffff0f0ff218f3f31",
  "913f60802f20f02f208f2ff8fcef69cf2fffffffe6e66f33f33fffffff38f0afffccefb9a8afb998bfffdd",
  "g10/ddefffffffb99fbff98fbfb9f8ffb988aff9fceff9cfffffffffb988afbbfaaffdceeffdccef6ed56f",
  "2ff32fffffff7fd5fffffffff8d12f29d12fb9d9bfe8d9af28f12f28d1fff8f56f68df2fffffffa8d12f2a",
  "f33ffddf6f38d1afffffff2fe02f20c02ffffdfffffffff0d02f2fe22f3ff33ff0c02f20f02f31df3ff8fc",
  "ef79df3fffffffa0c02ffffffff4f66fb8c8aff7d5fffffffff5d5ffffd5fffffffff191bff5d5ffb19fbf",
  "ffd5ffb1f1bfb191bff1f5fff9dfbffffffff1f1bfb3f3fff5d7fff9ffbff6c47fffb02f20902f7ff57fff",
  "fffff0912fffffff31913fffffff2ff02f20802ff0f46fe8cfafffffffa08f2f22f22ff4c66ff880af6fc5",
  "6f28f02f28802fffdf7ffffffff8902f2f802ffffffff88f2fffffff6cc56ff8f46f68cf2ffffffff888af",
  "2af22ffccf6ffffffff7d57fb3b13fffffffffd57ffffffff3913fbf913fb391fff7d57fb3ff3fbb99bff3",
  "f57ffbdf3fffffffbb99fff3f33ff7d77fffffffefccff31b13f20802f7ff57ffffffff090ff21802f3191",
  "3f62a22f20f0ff20802ff0f57f68cf3fffffffa0802f22f22ff5c6ff3880af66c4ef2fa2af2080af7fd5ff",
  "fffffff090af2180af3191bf6080af21f0af22afaff1f5ef68cfafffffffa2a2af22f2aff4c6efffffffff",
  "d4efffb0afff90afffd5g10/90afff90bfffd5ffff90bffff0afff90affff4efffdfag16/affffd6g14/3f",
  "f17f31d17fffddfffffffff1d17fffffff33f37f71d17f31f1ff31d17ff1f57f79df7fffffffb1d17ff3f3",
  "7ffdfffff9d1ffffffffa8a8afaf8fafffddg10/dcefffffffb999bfe989afa8f8afaaaaaff8fcefe8cfag",
  "13/aafabffdceefb888af67c46f21a02ff5cf7g15/902f21802f31913f71913f21f02f65c46ff1f57f69cf",
  "2fffffffaf88af33f22ff5c66ff980af76c46f30a02f30802f7ff77ffffffff0902f3f803fb999bf70802f",
  "33f22f3080fff0f46f79cf2fffffffbf88bf3ff22fffffff3880afeedceg15/ddfffffffff8f8ffa9ffafb",
  "fbbbfe898afaafaafa898aff9fdffe8dfafffffffa899affffffffcdeefb9f9bf6ff46fffffff21f02f7ff",
  "57ffffffff1f02f65f46f33ff3f61f02f2ff22f21f0fffff46f6fff2g13/23ff3ff7f66ff9ffaf66cf6ff4",
  "ef6f208f2f7fdf7ffffffff09f2f23af2f319f3f608f2f20ff2f208f2ff0ff6f78cf2fffffffa0ff2f22ff",
  "fff4cf6f388faf"]

/-- Packed bitset 68 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask68 : Nat := sunMask% [
  "66g10/66ffff7g12/2fffff7g10/efffff7g17/eg12/6ffffebg11/ag10/66ffff62g23/7g16/73g16/6g1",
  "2/effff6bg11/bfffff6fffff6g29/7g59/efffffbffffeg47/effffffbg29/eg22/6g17/7g53/7g35/77f",
  "ffff7fffff7g17/3g23/bg34/73g23/effffeeg17/eg65/eg10/6g11/eg41/7g35/eg17/7fffff66ffff7b",
  "g17/2g40/7g12/7fffff3g11/efffff7fffff6fffff3g17/2g23/3g29/efffffbg11/bfffffeg11/eg41/b",
  "g41/eg41/bg23/bg47/bg10/efffffe3g41/7g35/3g11/bg17/bg77/bg71/bg47/bg10/7ffffffag40/73g",
  "47/ag35/3fffff7g47/7fffff3g17/7g11/bffff7g35/7g17/eg12/7fffff7g11/ag16/6bg17/ag40/eg12",
  "/effff6ffffffeg17/7g23/bg59/3g28/e2g58/eg12/6fffffbg11/ag251/3g22/73g16/7g12/7fffffbg2",
  "2/eeffffeg42/bg34/eg12/bg41/7g34/eg17/73g17/6fffff7fffff2g17/6g71/ag52/eg23/eg35/eg11/",
  "6g41/7g17/eg17/6g24/6g29/7g47/6fffffbg16/"]

/-- Packed bitset 69 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask69 : Nat := sunMask% [
  "66g16/7g12/efffff7g10/eg36/7g17/eg10/66g29/7g47/effff7g24/6g29/7g70/eg84/eg22/6g17/7g8",
  "9/7ffffff7g82/7g125/6g107/7fffff77g107/6g23/eg53/eg23/eg544/7g210/7g196/7g24/7g185/6g1",
  "7/eg305/7g220/7g48/eg124/eg149/7g24/eg77/6g22/"]

/-- Packed bitset 70 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask70 : Nat := sunMask% [
  "f6g29/efffff7g47/7g28/66ffffeeg23/7g16/77g53/efffff6g29/7g70/eg107/6g17/7g89/7ffffff7g",
  "83/7g124/6g107/7fffff77g107/6g23/eg23/7g53/eg95/eg173/7g35/7g238/7ffffffeg40/7g162/7g1",
  "6/7g35/7g36/7g131/7g83/7g28/eeg71/7g17/eg274/7g30/7g239/6g101/eg305/7g22/"]

/-- Packed bitset 71 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask71 : Nat := sunMask% [
  "f7g35/7g47/7g28/6g65/6g17/7g18/7fffff6g29/7g178/7g17/7g53/7g35/7ffffff7g23/bg23/bg34/7",
  "3g124/6g107/7fffff7g102/7fffff6g47/3g47/bfffffeg95/eg41/bg23/bg47/bg59/7g35/3g179/bg58",
  "/7g48/bg83/bfffff7g47/7g23/7g70/eg18/7g11/bg35/eg65/eg17/7g83/3g88/eg282/bg40/7g12/7ff",
  "fffbg106/eg126/6g29/eg274/7g102/7g22/"]

/-- Packed bitset 72 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask72 : Nat := sunMask% [
  "f7g35/7g47/7g28/6g83/6g24/6g29/7g178/6g17/7g89/7ffffff7g23/7g58/77g124/6g107/7fffff77g",
  "23/7g53/7fffff7g23/6g77/eg23/eg544/7g48/7g161/7g89/7g131/7g455/7g53/7g28/eg83/eg107/7g",
  "233/eg89/6g24/eg77/6g22/"]

/-- Packed bitset 73 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask73 : Nat := sunMask% [
  "f6ee7ffbaf6ff6a26fffff7ffffffff892fff3e26g14/cf76g10/66fffcfeffffffff3937g15/8aeffffff",
  "f66ef7fe4cf3g14/8dfbf63ef3ffffffffccffff0ff7g13/6fcfbffffffffddfbffbff3ffdcffffdcfbff6",
  "e66ff6eg13/7g10/66ff7e6effffffff4cf7ffcffeg10/5ffffdf7ffffffffddf7g15/dfffeeeeffffffff",
  "eaa8affffdg27/8ffbff9f9ag10/cefefefaffffffffbbbbg15/a8ff7g17/7g12/afaefeg12/6feg18/ef7",
  "g18/affag13/7fff7f73bfff73ffff7fdf7ffffffffb91ff77f77fffffff7b917ffbfbg11/57fffdg10/3b",
  "77ff3f37fffd7fffff9ffffffffeeffaffcfceffffdfffffffffcf8ffffffafffffffecf8fffefbg18/aff",
  "ffffffdf9bffffffffcfffffcfceff7f77fffffffefffef7fff7g13/6ff36fffffffeaffbg17/efffffbff",
  "ffffffbf9bg10/77ffef9af7fff7f6fb32f7f933fffdg11/d13f6ff32fffffffff913fffff2g11/7f6fdf3",
  "g11/3fffffafffdfefffddefffefeff2fabff3b37g16/3afffe6effffffff6e6fff2ff2g10/effffff2fff",
  "fffffbbfbg15/aafffeffeg11/6g23/6ffffffff99f3fffff2g11/7fffdfbffffffff99f3ffffffffeff6g",
  "22/9bg14/bbbbffbfbbffffffff999bffbfbbg10/dffffffbg14/bfbbfffdffffdf9bffff6fff3b3ff73bf",
  "fffffdg11/cff73bg10/0dffff0f1g11/dffffdg10/7f7fff3f3fffffffffcf8g11/bbff999bffffdg10/d",
  "dg15/b9fbg16/dg15/999bffbfffffddffffdfdfffff77ffff7g10/ddg17/73ffffffffdddbff9fdbg10/5",
  "7fffdf3ffffffffbf73ffffffffddffffdddffffffff7fe32ff9c22g14/9df2f6fe23ffffffff5c67ff9fb",
  "6g10/eef7fdf3ffffffff5d7fffffffffdf77ffffffff7f7fffffffff5d5ffffddfffffffff999bff7g12/",
  "d5fffff1bg10/5ffffdg10/1f9bffff3fffddg10/7f7fffffffff9f6ff7ffdg10/91g23/3g11/dffefcg16",
  "/2f2ffffd7fffc8cffffe76f6ff66fffffffffdg10/9902feff26g28/66fefcfaffffffff999bfffff2ffd",
  "cf6g14/3f3g11/dfffffffffbf13ffff37ffffffff7f57g16/d7fffff3ffffffffbfffff3f33fffff7ffff",
  "fffefefff7fbbbf64cfef7ffdg14/73bfbfffffff6ffafff0f9g11/dff6fcg10/599bff2faaffddffffc88",
  "eg112/7effff3afff99effffdg10/9faffffbg10/d9bffff1ag11/efffdfag16/bffffd7g17/37f71f17g1",
  "4/9f9g14/77f3fff1fbg12/7f7g12/3fbfff3ff7ffdfffffff9g22/dg11/dg16/d9dbffefbag10/defefcf",
  "ag14/efebffdefefff99ffffeeff6ff22g22/46f6be62fffffff7995fff9f9ag10/57f6fcf6g14/bf6ffff",
  "c76ffffffff6e7fffffffffc99eg21/a3bffffffffabbbffff3ag10/defffffafffffffffd9fffff3fffff",
  "ffffeefeffefeg16/ddfffffffffafag14/eebabffafbbg10/dffffdg10/b99fffffffffcdg13/7fffffff",
  "f9f9ff7ffd7ffffffffbf33f77f77fffffff7bf3fffff37g17/bg17/3ffff77ffdffbff6ff6g11/6fffff7",
  "g11/2g23/3g11/6g14/7ff7ffffffffcff6fffffaf"]

/-- Packed bitset 74 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask74 : Nat := sunMask% [
  "f6g11/7feffffff7ffffffffaf6fff7ff7g14/eff6g10/6ffffffeg11/7g16/effffffff66ffffeg18/aff",
  "fff3g17/2g16/6g18/bg17/ef7eff6g25/66ff7f7g15/effeg10/5g18/7g19/eg11/ebfdfffffdg30/bffb",
  "ffeg49/7g17/7g15/eg37/7g35/7ffffff7fffff7ffffffff7g10/5g35/5g15/7ff7ff3g23/eg23/efefff",
  "fffbg14/eg20/eg20/efffffefefffff7ffffffffefffffffff7g16/77g58/77fffffff7fffff7ff77f7g2",
  "0/7g18/bfffffbg13/7g15/7g23/eff6fefff3g19/7ag20/2ff2g10/effffffeg28/efffeg38/7g17/7g38",
  "/eg41/bffbffbffbg14/bffbg32/bg28/73g19/cfff3g17/3g13/dg21/3f7g27/bfffffffdg47/dg21/bg1",
  "9/7fffff7g29/7g12/bffbg20/7g11/7g28/7effbfeg15/bffafffff3g17/6g10/eg53/dg15/bfdg35/dg3",
  "9/7f7fffffffffbg19/7g57/3f7g11/eg33/bf6affff7g29/6ffefffeg17/efffffeg28/dg17/77g28/dff",
  "ffff7g14/bf7ffffff7g13/7fffffe6fffffffdg47/dff6g12/7fffff3feeffffffffefeg114/eg10/dfff",
  "ffdg12/eg17/bfffffag40/7g39/bfdg21/3g16/7g12/7fffffbg85/dg23/eg47/57ffbf77g17/eg10/5ff",
  "efff6g14/bf6fffff7effffffff6g91/7fffffffffeg25/dg11/eg18/bfffffbg10/dg53/dff7ffd7g17/7",
  "g89/7g11/2g23/7g26/7ff7g11/6fffffff"]

/-- Packed bitset 75 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask75 : Nat := sunMask% [
  "f6fe7ffbfffff7f6g15/8f7fff3g17/cff7g10/6g17/77g31/eg18/8fffff7g17/2g16/7g18/bg11/dffff",
  "fff77g17/7g10/76ffff6g15/cffeg10/5ffffff7g11/7g22/efffffffffbfcfffffdg27/bffbffbg13/dg",
  "35/dg20/7g53/7g18/eg16/7fff7fffffff77ffff7fff7g10/5fff7g31/5g15/7f77g16/dg33/eg23/eg20",
  "/ag10/dfffffffffefffffcfdeg13/eg86/7g12/7g10/7g36/bfffff3g17/3g11/7g16/dffffffeffbffff",
  "f3f7g17/7affff6g15/2ff2g10/effffff2g32/eg47/bffbg23/bg20/eg130/7bg19/dfffbg17/8g31/7ff",
  "fbf7fffffffffeg17/9fdfffffdg11/dg18/bg16/dg17/dfffbg11/dfdfffff7g48/bff9ffbg17/3g10/77",
  "g14/dfdg15/9g17/9g23/dg14/efffffbg140/7f7g11/6g17/7g57/6f6fffffffffdffffffff6g26/9f52f",
  "fff7g29/7eg16/dffffffefffff6g28/dg11/73ffff7g29/dffffff3g14/bf7ffffff7fffffffeg11/64ff",
  "ff7ffdg15/3g17/2g13/dff7g14/dfff2feeffffffffeffeg229/75g17/9fdg21/1g16/7g12/7fffffbg13",
  "/dg54/bg16/defffffbg14/efeffffffeg10/eg29/7fffbf6g29/5ff7fff6g16/6fffff77ffffffff6f7g1",
  "1/dg23/7fffffffffbg37/dfffff7g15/efeg27/ag20/bg16/dg17/dg24/7ffffffffdfdff7ffd7fffffff",
  "fbfffff7g38/bg26/dffbff6ff6g17/7g11/2g23/7g11/eg17/7g11/6fffffbf"]

/-- Packed bitset 76 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask76 : Nat := sunMask% [
  "g13/7ff7g20/3fbg15/eff7g11/7g17/7g161/7g17/7ffeffeg29/7g34/bg36/bffbfbg47/bg20/7g30/7g",
  "22/7g18/bffbg25/77ffff7g14/dg14/7g56/dg12/ag22/9g21/efbg29/dfffffffffeg22/eg92/bbg11/b",
  "f7ffbbg16/9bf7ffbg11/9bfffffbg56/bfafff3fbg17/bbg14/7fffff2ff2g17/6g28/bg51/bffbg44/eg",
  "25/dg21/bfbg11/9bg38/bfbg11/9bffffffffbfbff73g19/dff73g11/bfffff2f9g33/3fbg23/bbffbf9g",
  "36/bg34/dfffbg13/dg53/dfffbfdbg11/7g17/7g28/bbffbfbag14/bffbffffbg15/bfbg12/eg158/bg19",
  "/bg23/bg33/6feg23/eeg20/bf93ffffbg30/6g16/dffffffafffff6g16/bg21/bf93ffffbfffffffff7fd",
  "g24/7g14/3ffffffff7g16/bff67ffef7g29/7ffbfff6fdg14/6g12/7fdfff3fbbg10/dg227/bfff3f9g15",
  "/bf9g15/7fbfff3fbg12/7f7g12/7fffff3ff7g10/9g54/bffefbbg32/efebg10/9ffffffffeffabg25/7b",
  "g10/7bfffffbfbbg13/efff7g23/7g22/9eg22/bfffffffffbfbbfffffeg17/eg16/bg45/bfbg17/bbg34/",
  "dfffffffffeg23/bf9g15/bfb7f77g10/7ffbg42/3fffff7fffffbg17/6g17/bg35/7g26/eff6fffffbf"]

/-- Packed bitset 77 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask77 : Nat := sunMask% [
  "f7ff7ffffffff7ffffffff7g14/3g20/7g11/7g14/7ff7g128/eff6ffeg26/6g20/effeg29/7g32/eg38/b",
  "fffffeg49/7g17/7g51/ef7g35/7fff7f77fffff7ffffffff7g47/7g17/7g29/bg109/eg57/eg29/7fffff",
  "bf7fffff6fffaf7g21/bg17/bfffffeg13/eg21/eg20/6ffbff3g20/ag20/2ff2g17/6g32/eg95/eg41/bf",
  "fbffbg14/bffbffbg32/bg14/bg14/3g41/6g35/3g26/bffbg38/bg38/bg20/7g50/bg14/7fffff7g11/7g",
  "29/2ffbg17/bff2g20/bff6g11/ef7g72/7g47/7g23/7g11/bffff7g72/7g47/bg83/7g26/3g35/7fffff7",
  "g14/3ff7fffff7g13/7fffffe6g58/6g12/7fffffbg128/eg29/ag17/bfffffag11/eg50/3g17/bg23/3g1",
  "4/7f7g12/7fffffbff7g68/effag11/efffffeg68/bg20/bg13/efff7g23/7ffffffff6g11/eg38/bg17/e",
  "fffffeg170/bg74/bg23/7g11/2g23/7g11/eg14/7ff7g11/6fffffff"]

/-- Packed bitset 78 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask78 : Nat := sunMask% [
  "g217/efc6fabg14/7g11/3fbbg11/bff3ffaffafaaffaffbfd7ffbg13/d7faffeffffffffbffffffffeg47",
  "/bbffbfbefffffbffbfffffaffeffffffffefeeg19/7g11/3fffbf7g36/7ffffaafbaffbffef7effeg13/b",
  "bffbg13/effcef67feff7fffef7g12/7g16/7ffffffeffefeefeeffffcefeeg10/eefefffefeeffeffefff",
  "fffff7fffff7fa3ffff96g14/7fbff37g17/7fbfffffdfff7fe6f7fff7g10/ceg22/dff3ffbbfafffbg19/",
  "7g20/92g10/eef7fff7fffffffeffcg18/bf7ffdff2fffaf2ffbag16/bbf3g14/9bfffffeg13/eg11/effd",
  "efffffafffffefbfffbffffffff3fa2ffffb6fffff7g26/7ff7ff2fb2ffffffffbfe7ffaff6ffffffffeg2",
  "3/efeg45/bg13/afffffffffag23/eg17/3fb7ffffd7fffff7ffffffff7ff7ffbfbg11/9bff3f93fffffff",
  "f3fdff7g17/b3fb7g11/bf7ffcffbbfbff7g18/3fbg21/2f9fffbfffffbfcg20/b3fbffffffffbg11/bbfb",
  "bffff9fffffdg30/bfffffffbbfbbffbfdg17/dfffbg19/dg14/7g12/bfb7ffbg13/dfffbf96g10/d7ffbf",
  "feg11/6g11/eg13/affabffff9ag14/bffbfbffbg11/dfffbf9ffbbffbffbfceffbg10/effceg22/dg11/d",
  "fffffdfffffffff7fffff7g19/bbfbffbbff7fdfffbg11/7ffffb3fbg17/dfffffeffffffff7g14/bg23/b",
  "ffaaf8fffbfdfffag17/6fafffeg13/dfffffeg21/bfbfffffbfffffffffbg11/efdfffbg17/efdfffag17",
  "/7fd7fb7fb3g22/b3fbffbfffffffff7fd7fffffffbbf9bff7fd7fffff7g14/3g22/33fbff7fff7ffffd7f",
  "fffffff3fbg14/7ffb3ff6fdfffffafff3ff7f6eg11/7fd7f73fb3g124/ceffffaaffffbeffffdg11/bbff",
  "ffbg11/dbffff9affff8bffffceg22/ag20/7ffffffffdg33/7fffff7fdfffffffff7fd7f7g12/7g71/bff",
  "bffaf9bfaafabffffdfffag16/eefeg12/bf6ffe7f7ffb3fffff7g19/7bg10/7bfffffffbbffffffffbfff",
  "fefff7g10/efffffbbg13/76fdefffffff3ff9ef7g12/7fbbg14/bfbbfffffffbafbfffffdeffbg16/3ffb",
  "ffffffffbfffbffffcg17/dg38/effefffffdffeg11/effdg24/7g10/9fffffdfffffffff3fb3f7g11/77g",
  "13/dffffffff7fff7g13/3fff3g11/bffffffff7ff6fbfff6g14/3ff3g14/3ff3fffff6faaffaff3ff7g13",
  "/e6ffffa2fffffeffefbfffff"]

/-- Packed bitset 79 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask79 : Nat := sunMask% [
  "g268/7g35/7g71/bg35/eg37/7g51/ef7fffeg14/bg23/7g23/7g164/eg89/eg13/eg21/bfffffff6fffag",
  "23/bg17/bg19/eg11/efffffffffefffffefffffbffffffff7ffbg11/7g32/3ff3g17/6g128/eg47/bg17/",
  "bffbg32/bg14/bg32/3g23/7g35/3g26/bg41/bg38/bg34/7g18/bg17/bg14/7g17/7g29/bg20/bffbg20/",
  "bg14/eg13/efffeg50/7fffff7g20/bg26/7fffff3g34/7g72/7g107/ag23/7ff3g23/bg17/7g17/7fffff",
  "7g14/3g22/7g15/7g25/7fff7g17/7f6g15/7g161/bg17/bfffffbg55/7g48/7g14/7f7g90/bffbg31/eeg",
  "53/bg10/7fffffffffbg17/7g65/bg17/bg17/eg176/3ffbg13/7g41/7g15/bg32/3ffbg23/7g26/7fffff",
  "affffffffefffffff"]

/-- Packed bitset 80 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask80 : Nat := sunMask% [
  "g381/bg68/7g41/ag53/7fffff7fffff7g29/7g68/efffffbg17/bffbg20/bg29/cg26/bffbffag71/effc",
  "g26/3fffff3ffbg17/bff7g14/9g50/bg14/eg257/dfffffdg56/bffbff7g44/9g56/bffbfffff9fffffdg",
  "38/bg65/7g95/bg29/bg23/bg23/eg44/dg41/bg29/bg23/effffffff7g14/bg23/bffeffag53/eg23/bff",
  "fffbg23/dg23/dg26/bffbg23/bffbffbg11/dffffffffbff9g50/bffbff7g35/7ffbfffffdfffffeg23/d",
  "g137/bfffffbfffffdg11/bg17/dfffffbfffff9g29/bg20/7ffffffffdg41/dg107/bffaffag29/eg20/7",
  "ffbg26/7g11/7ffffffffbg29/eg35/9g47/bg29/bg77/eg20/effdg35/9fffffdg11/bg182/"]

/-- Packed bitset 81 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask81 : Nat := sunMask% [
  "g222/eg53/eg167/3fffff7g41/ag29/bg161/3g77/bg77/eg29/2fffff2g23/3g47/eg581/7g95/bg29/b",
  "g23/bg173/7g41/bg191/bg23/bg377/7g161/bg53/7g29/7g11/7g251/eg191/ag29/ag17/"]

/-- Packed bitset 82 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask82 : Nat := sunMask% [
  "g250/bg17/3g163/7g17/7g41/efffag11/eg17/bg17/eg89/efffffeg95/eg25/7fffffffffbg67/eg21/",
  "bfffffff6fffaf7g21/bg17/bg31/efffffffffefffffefffffbg11/3fffff7fffff7g29/7g23/6g365/bg",
  "41/bg11/bg61/7g69/7g29/bfffffbg17/bg29/bg107/bg263/7fffff7g41/7g23/7g47/7fffff7g25/7ff",
  "f3g35/7fffffbg155/bg17/bg61/7g209/7fff7g11/7g31/7g27/7g31/7fffefffffff7g21/bg17/bg37/7",
  "g15/bg61/eg95/7g41/7fffbg11/bg11/6g23/bg25/efffbg25/eg17/"]

/-- Packed bitset 83 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask83 : Nat := sunMask% [
  "g217/7ff7ff6g26/bff7g14/3g14/6ff6g14/7ff7ffffffffeff7fffffbfffffeg47/bg14/bg17/effeg17",
  "/ef77g16/7g15/bg32/affef6fffeg14/bg11/affffffff6ff7g14/7ffffffff7g20/7g17/6fffffefffff",
  "fffeff6ff6ff6ffeff6g17/bg41/bg55/6fffff7g63/eg13/efffff7fffefffff6fffffaf7fffff7fffag2",
  "3/bg17/bg17/eg13/efffffffffefffffefffffaff7fffff6ff3g11/7g44/bffffffff6ffffffff6g17/bf",
  "ffffeg95/eg41/bffbg17/bg14/bg23/bg11/bffbg32/3g35/bg23/3g26/bg41/bg86/bg86/ag20/3ffbg3",
  "2/bffef7g11/efffeg50/3ffbff7g29/7g17/7fffff3g47/7g35/bg23/6g11/bg71/ag17/efffffafffffe",
  "g17/7ff3g23/bg17/7g14/7ff7fffff7g14/bg22/7g15/7g25/7fff7g19/6g15/7fefffeg13/eeffeg47/b",
  "g19/efffefffffffeeffefebffeg47/bg17/bg86/7g38/7f7g102/affeg19/eeg64/7fffbg14/bff7fffff",
  "7g23/7g13/7fff2g20/7ffbg17/3g14/6ff6f7fff7g13/7fff6ffffffffbffaffeg29/bg35/bffffeg15/e",
  "ffffffffeffefffffffeg47/7fffbg19/eg17/6g12/bffbffffffff6ff6g11/7ffffffff3ffbg32/affeff",
  "fff6ffffffff6ff6ffaffffffffeffaffef"]

/-- Packed bitset 84 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask84 : Nat := sunMask% [
  "g223/6g29/7g59/eg118/7g17/7g53/6g42/7g23/7g59/7g124/6g107/7g108/7fffff6g95/bg143/bg71/",
  "bg35/bg59/bg304/7g66/3fffff7g47/7fffff3g107/7g11/bg89/efffffbfffffeg190/eg35/eeg70/eg1",
  "2/eg161/7g166/eg65/7g162/bg76/eg35/eg71/eg17/6g24/eg77/6g22/"]

/-- Packed bitset 85 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask85 : Nat := sunMask% [
  "g220/7ffeg26/bg17/3g35/7g17/bg53/bg32/effeg17/ef7g17/7g51/ef6fffeg35/7ff7g14/7ffffffff",
  "7g20/7g17/7g17/7g71/bg55/6g69/eg13/eg15/6fffffff7fffff7fffag23/bg17/bg31/efffffffffeff",
  "fffefffffaff7fffff6ff3g65/6ffffffffeg17/bfffffeg95/eg41/bffbg17/bg50/bffbg32/bg59/bg26",
  "/bg41/bg173/ag20/3ffbg35/ef7g66/3ffbff7g47/7fffff3g107/7g11/bg89/efffffafffffeg17/7ff3",
  "g23/bg17/7g17/7fffff7g14/bg22/7g15/7g25/7fff7g19/6g15/7feg159/bg17/bg125/7f7g105/eg19/",
  "eeg64/7g21/7fffff7g62/7ffbg17/bg17/eg23/eg11/eg73/eg35/eg47/7g23/eg17/6g15/bffffffff6f",
  "f6g11/7g11/bg35/efffff6ffffffff6fffffbffffffffefffffef"]

/-- Packed bitset 86 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask86 : Nat := sunMask% [
  "g220/7ffeg26/bg35/7g104/bg40/7g17/7g53/7g42/7g23/7g59/efffffeg118/6fffff7g99/bg11/bg23",
  "/bg71/bffffffff6ff3g11/7g53/7g32/eg245/bg59/bg26/bg215/bg20/7g35/bffff7g66/7fffff7g29/",
  "7g23/3g83/bg23/7g83/bg23/ag26/7g59/7fffff7g37/7g15/7g25/7g23/6g177/bg248/bg22/eeg64/7g",
  "18/bffffffff7g62/7ffbg32/7ffff7g17/7g15/bffeg95/eg10/eg47/7g23/eg17/6g15/bffffffff6ff7",
  "g20/3ffbg32/bg23/bg16/"]

/-- Packed bitset 87 in the quad geo3r01pos y certificate. -/
noncomputable def certificateQuadGeo3R01PosYMask87 : Nat := sunMask% [
  "g283/eg29/eg77/bg112/eg42/7g23/7g59/6fffffeg118/6g107/7g83/eg30/6g95/bfffffeg137/bg35/",
  "bg35/bg35/bg59/bg299/bffff7g66/3fffff7g29/7g17/7fffff3g83/bg23/7g11/bg71/ag23/afffffeg",
  "190/eg35/eeg70/eg11/eeg161/7g143/ag22/eeg64/7g18/bg71/7g35/7g35/bg112/eg47/7g23/eg17/6",
  "g24/eg23/3g35/ag17/6fffffbg11/affff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R01PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R01PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R01PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R01PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R01PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R01PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R01PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R01PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R01PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R01PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R01PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R01PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R01PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R01PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R01PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R01PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R01PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R01PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R01PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R01PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R01PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R01PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R01PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R01PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R01PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R01PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R01PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R01PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R01PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R01PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R01PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R01PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R01PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R01PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R01PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R01PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R01PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R01PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R01PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R01PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R01PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R01PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R01PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R01PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R01PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R01PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R01PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R01PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R01PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R01PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R01PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R01PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R01PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R01PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R01PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R01PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R01PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R01PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R01PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R01PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R01PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R01PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R01PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R01PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R01PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R01PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R01PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R01PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R01PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R01PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R01PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R01PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R01PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R01PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R01PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R01PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R01PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R01PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R01PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R01PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R01PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R01PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R01PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R01PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R01PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R01PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R01PosYMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R01PosYMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [51547, 25273, 28288, 75785, 32215, 47941, 154535, 25374, 203151, 51606, 75818, 31679, 145124,
    70017, 107444, 203152, 203184, 27443, 70076, 75912, 32878, 48333, 25490, 299, 203213, 36550,
    91137, 92703, 79303, 59219, 69980, 52131, 20533, 81943, 93308, 130371, 8831, 122020, 52082,
    109933, 28714, 39325, 48443, 245959, 33469, 32348, 185042, 79629, 109917, 27555, 173774,
    96207, 77364, 203500, 95268, 116362, 77128, 102682, 9720, 203377, 184094, 38774, 9226, 91495,
    145563, 212306, 245979, 52685, 93363, 198815, 110307, 224175, 222185, 120350, 48106, 154586,
    33287, 198653, 60023, 203371, 76131, 92482, 59626, 52508, 156826, 173691, 26097, 129615,
    122341, 29131, 93430, 28613, 180361, 48539, 207130, 138228, 9908, 49974, 102384, 168797,
    136743, 52264, 231289, 52360, 203340, 52407, 213347, 120638, 130493, 211906, 221584, 32918,
    47259, 9207, 48722, 245997, 1378, 9677, 246001, 198737, 131029, 1374, 52372, 74743, 1545,
    141357, 136300, 124243, 2053, 193449, 191322, 158200, 123940, 110620, 207348, 138332, 152119,
    119804, 184460, 50925, 224512, 92518, 147439, 181939, 124057, 46016, 239922, 79701, 85785,
    222209, 129899, 241256, 50067, 156924, 144105, 206739, 171985, 214285, 11104, 61541, 35698,
    29628, 224551, 219581, 124321, 184848, 158032, 213004, 240160, 104777, 216906, 179114, 91690,
    203654, 33952, 147327, 203456, 246029, 151797, 206707, 71718, 75147, 71733, 240192, 39912,
    203510, 203411, 49987, 168372, 102039, 190609, 142525, 199024, 246037, 29472, 218739, 107616,
    85813, 2188, 246048, 246072, 246085, 212119, 172267, 165511, 206779, 129861, 206079, 110534,
    236585, 199193, 163382, 37233, 26610, 40155, 131569, 71925, 49606, 72663, 62040, 128428,
    11331, 78031, 34108, 108921, 158243, 109594, 239487, 221744, 199840, 204849, 3765, 246098,
    101793, 13257, 199656, 119229, 124750, 93502, 124392, 49623, 53990, 214453, 23536, 185819,
    103421, 246118, 81045, 4111, 158795, 246136, 13542, 158124, 14008, 33004, 80029, 246145,
    199716, 193750, 132119, 105380, 246165, 169487, 174003, 246183, 37860, 91210, 145946, 246197,
    185750, 77421, 22966, 124213, 246209, 71868, 131416, 246229, 116440, 80503, 219439, 151542,
    157818, 11187, 110825, 84966, 246249, 31851, 216349, 172043, 111369, 26759, 199814, 138565,
    91603, 213139, 124908, 80686, 172482, 135435, 199583, 93150, 213369, 75506, 37018, 165868,
    92606, 93682, 166233, 158368, 48151, 40284, 79992, 146360, 203627, 109465, 37592, 246268,
    246283, 224924, 246298, 86643, 96724, 203445, 104901, 156488, 124548, 174738, 109492, 231517,
    124823, 93529, 246307, 63541, 11572, 239942, 246322, 206815, 123475, 175829, 152656, 239466,
    199420, 141709, 37841, 61853, 11634, 154373, 120403, 165849, 53551, 246337, 182093, 228392,
    129414, 54502, 246352, 246372, 35340, 142712, 55896, 124296, 181022, 41307, 92874, 111550,
    12247, 203609, 40704, 199286, 56001, 131689, 131748, 246390, 71591, 86111, 231022, 29926,
    206678, 241278, 77759, 147394, 87575, 246406, 30797, 175988, 239561, 169758, 246430, 103635,
    172706, 5258, 205238, 14394, 159242, 30917, 216935, 125282, 14428, 14569, 246440, 246460,
    196441, 246470, 204361, 246489, 206842, 246496, 246521, 200497, 246529, 159759, 186554,
    209114, 246544, 91881, 200601, 223230, 246575, 246584, 191860, 164408, 172806, 139672, 42580,
    84268, 76375, 246592, 133099, 246617, 246635, 233244, 91971, 218992, 133161, 101199, 82346,
    246645, 200836, 197537, 246667, 130052, 246677, 231763, 66352, 170359, 246699, 125742, 139902,
    246706, 119316]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [226134, 143308, 133232, 6084, 246727, 85059, 137600, 42990, 43019, 246743, 176732, 56468,
    246753, 113087, 43220, 207543, 246773, 207032, 209534, 43322, 200962, 176785, 137979, 207043,
    207070, 233526, 56702, 66757, 15809, 43383, 246792, 246809, 239976, 140222, 246820, 140227,
    246847, 246853, 88657, 246864, 140466, 246895, 204257, 201383, 246903, 246918, 177342, 246942,
    246949, 246966, 246984, 246993, 247019, 247038, 126405, 247046, 247061, 247077, 157186,
    174429, 212013, 130183, 216952, 89053, 247097, 247110, 188683, 182737, 215400, 174459, 89130,
    247124, 89158, 161230, 189499, 247149, 247154, 16627, 247180, 187446, 247189, 89227, 161307,
    114033, 235929, 161321, 184246, 233912, 247200, 247224, 89435, 31277, 95579, 247239, 16920,
    247261, 114176, 247269, 247292, 247301, 247320, 247329, 247358, 46694, 17497, 247371, 247383,
    247401, 210228, 174519, 247409, 212063, 247432, 202290, 119649, 101890, 68658, 247441, 103813,
    18331, 202452, 247462, 247485, 212961, 229064, 247495, 247504, 95584, 247523, 247551, 178148,
    228775, 247560, 247582, 196793, 247585, 247611, 207274, 192452, 247631, 247640, 211786,
    206954, 239784, 90707, 221252, 35405, 149987, 90732, 106922, 188166, 247658, 247666, 247691,
    213311, 216792, 45144, 216810, 18990, 247699, 45357, 247714, 247735, 210845, 150295, 247758,
    247774, 247791, 247793, 247816, 247835, 203002, 247847, 221519, 153879, 247864, 49393, 162889,
    178737, 123413, 247884, 100042, 166469, 247900, 156366, 247911, 247934, 19990, 211126, 100206,
    203112, 135280]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [20088, 26, 49430, 49892, 28280, 58931, 8098, 27249, 180, 198464, 198459, 28398, 166038, 25461,
    47614, 35518, 203177, 144413, 35919, 95838, 8291, 28465, 51770, 189000, 85120, 25601, 95805,
    32364, 272, 8481, 130974, 51951, 109900, 145242, 503, 59410, 75843, 196962, 79830, 100220,
    8574, 399, 188947, 39819, 51840, 52772, 203302, 85473, 21185, 70199, 51745, 102336, 247936,
    82917, 28875, 1493, 174722, 198486, 36565, 33199, 21358, 9124, 198656, 100617, 48091, 29146,
    91566, 100582, 152276, 13409, 45773, 154783, 247962, 28677, 198707, 70893, 1158, 71693,
    171950, 52519, 52872, 52671, 203244, 59777, 52280, 168148, 198849, 31976, 207361, 72406,
    60745, 35691, 192749, 48623, 198978, 155186, 157650, 247980, 146198, 94654, 147508, 204188,
    48840, 100569, 128437, 199296, 199097, 22662, 147669, 111943, 96759, 102178, 104602, 198703,
    80263, 118214, 1127, 27670, 52912, 70703, 131115, 116079, 1670, 1681, 100600, 204129, 28885,
    25862, 72390, 60503, 218697, 94199, 60543, 137218, 82476, 4819, 198974, 40033, 72570, 26180,
    193469, 11719, 206720, 120505, 247997, 10164, 29600, 131588, 10190, 10648, 53626, 124632,
    116201, 158208, 2694, 193372, 244017, 40258, 97320, 203593, 212164, 4970, 158111, 175802,
    111840, 121797, 169427, 48712, 97658, 61813, 63629, 29979, 73062, 77802, 203672, 118394, 5305,
    248008, 203686, 206819, 248017, 73333, 203736, 200663, 200735, 176620, 204243, 106565, 200891,
    194967, 203851, 186985, 209545, 226299, 248045, 201261, 43602, 153251, 92053, 94053, 67078,
    220672, 202608, 248051, 240022, 31591, 69229, 156157, 248075, 150209, 204055, 178612, 202983,
    104073, 204066, 248080, 128216, 241611]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [69881, 59198, 71007, 49484, 27362, 204121, 70589, 70100, 145679, 21158, 20414, 47116, 25837,
    9941, 110364, 108894, 168283, 47357, 81923, 207165, 128321, 248108, 85678, 108852, 130013,
    203638, 34374, 104937, 203480, 204237, 203753, 203787, 220514, 67064, 248114, 193184, 99822,
    104051, 204081]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [203126, 25252, 47954, 9050, 47980, 35160, 75866, 100436, 59198, 45783, 71007, 47167, 70100,
    192651, 36488, 194178, 135408, 207005, 184037, 47116, 108894, 145642, 168283, 48504, 47347,
    144189, 81923, 108902, 144593, 207180, 1767, 85678, 23142, 206799, 141595, 141411, 203638,
    34374, 104937, 203480, 207485, 248142, 203753, 220514, 193184, 99822, 204081, 192574]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [76687, 35160, 48370, 45783, 59198, 71007, 49484, 27362, 108894, 29429, 36488, 77164, 108902,
    53192, 248145, 199084, 248173, 46427, 183767, 25837, 92405, 47357, 144189, 29113, 21319,
    207165, 131372, 207180, 128321, 166531, 206799, 193329, 143852, 188355, 141411, 34374, 248184,
    6653, 183284, 248196, 69262, 193184]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69881, 76687, 8867, 145167, 59198, 248209, 49484, 204121, 70100, 48370, 145679, 138209, 21158,
    70515, 183767, 25837, 9941, 1001, 47357, 29113, 76854, 81923, 60690, 207165, 50159, 11686,
    128321, 34370, 104937, 4681, 203480, 204237, 248114, 123555]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26, 49430, 228151, 27249, 198459, 35160, 166038, 25461, 198464, 168024, 180, 189177, 184037,
    35518, 85101, 28493, 47167, 45684, 28469, 85120, 95838, 85153, 198486, 25601, 144413, 118157,
    9050, 104438, 115820, 192651, 70199, 93266, 503, 79830, 20477, 100220, 8481, 385, 47980,
    52077, 174816, 248234, 45783, 32269, 102336, 188947, 115878, 45773, 108894, 36488, 181590,
    102901, 3116, 28873, 28885, 100436, 909, 49486, 22149, 85477, 71007, 129693, 9616, 110021,
    76809, 96028, 309, 26312, 21358, 198628, 45958, 9149, 1493, 110267, 52565, 59777, 70647,
    48504, 144189, 9124, 70703, 27739, 168346, 21319, 198793, 21769, 247980, 91566, 100582, 21336,
    36565, 33199, 21110, 59718, 52727, 39790, 116079, 48514, 154815, 25862, 151787, 154635, 29146,
    198974, 131297, 53306, 248254, 207005, 206720, 157650, 85678, 116201, 29304, 163710, 152276,
    185529, 56049, 152686, 100735, 198707, 82917, 109958, 45929, 70901, 71075, 165499, 71693,
    171950, 131115, 52872, 207165, 207361, 72406, 108902, 10293, 189269, 137218, 207180, 185727,
    248266, 100511, 248277, 196373, 52968, 203544, 146793, 199165, 196403, 206799, 152153, 123643,
    48840, 241384, 248300, 104675, 158208, 2498, 119201, 4881, 248314, 199084, 116651, 23475,
    188355, 35346, 199296, 179322, 248335, 199682, 147669, 34374, 138838, 116705, 207211, 199385,
    56066, 118394, 110272, 28677, 70893, 26055, 27670, 9060, 27694, 151084, 1670, 21424, 91407,
    60503, 60543, 198888, 144593, 248341, 2006, 198825, 191182, 4819, 25899, 72570, 26180, 10347,
    27765, 144472, 151440, 11719, 198093, 205027, 216883, 2255, 206760, 76245, 116425, 174909,
    168990, 3554, 120505, 217265, 29600, 10648, 124632, 54584, 224409, 117040, 214439, 122600,
    3614, 13809, 163658, 204847, 185888, 158303, 123193, 248365, 83181, 75523, 12141, 185913,
    63214, 122118, 72784, 55057, 103293, 37044, 96485, 144682, 144120, 2694, 141595, 77575,
    203593, 32968, 107859, 78111, 248378, 204872, 79433, 199097, 4970, 22662, 248397, 199701,
    35743, 145890, 248415, 87080, 245490, 103505, 97658, 111979, 76075, 207015, 63596, 63629,
    206694, 5098, 29979, 77802, 203672, 164025, 22130, 37168, 42086, 248142, 78389, 206819,
    197708, 182459, 248017, 194685, 222599, 200628, 203736, 200663, 109272, 139655, 65818, 91928,
    174183, 200735, 191875, 31035, 6006, 248425, 226114, 248440, 248448, 56512, 215117, 200891,
    140175, 203851, 6653, 126005, 193030, 43433, 201261, 153251, 148874, 177279, 92055, 94053,
    133758, 179725, 160692, 34681, 201442, 216671, 126396, 226484, 117687, 57130, 121046, 78704,
    216980, 201594, 44031, 231233, 178065, 58368, 215892, 248470, 248481, 213424, 45039, 24852,
    248499, 248196, 106901, 221284, 31580, 240022, 69262, 196229, 248519, 248539, 203049, 248554,
    45533, 192574, 51413]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20088, 47, 49892, 58931, 79173, 204106, 70039, 51951, 196962, 203177, 35919, 47138, 8291,
    51770, 20414, 51840, 100617, 39819, 194178, 70100, 75866, 51745, 198499, 52519, 76854, 31976,
    55199, 130974, 47116, 151131, 47325, 203249, 25641, 1160, 52912, 21295, 28587, 204129, 120648,
    222193, 76232, 198978, 193372, 55974, 80973, 141411, 13409, 61813, 248566, 73060, 207230,
    248587, 194967, 43281, 203839, 207076, 31591, 150568]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20088, 69886, 47, 204106, 27362, 51951, 207111, 141191, 153968, 49931, 8306, 198499, 20414,
    20392, 121665, 28587, 27533, 4586, 70100, 75866, 47116, 31976, 146039, 101774, 41124, 207228,
    207237, 201505, 150568]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [69886, 47, 207111, 82200, 20237, 204106, 39217, 48370, 51840, 75866, 27362, 75843, 51747,
    228188, 143743, 153968, 60011, 27402, 52849, 1600, 27533, 123849, 214165, 8291, 198537, 20392,
    116313, 70927, 1343, 223834, 77385, 9613, 3240, 86822, 207198, 116841, 120056, 131327, 157794,
    198101, 248603, 101774, 93468, 86019, 192847, 184574, 188338, 29806, 206118, 76300, 223452,
    41124, 112952, 133266, 88532, 117550, 231104, 248610, 165177, 128216]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20088, 28280, 8098, 49892, 207111, 76687, 28398, 25568, 47614, 35919, 8291, 48370, 189000,
    141191, 196962, 32356, 203177, 145242, 248625, 51770, 51951, 82857, 100617, 51745, 47116,
    27362, 75843, 51840, 52519, 1600, 29113, 39819, 31976, 35691, 130974, 52912, 47347, 204129,
    168148, 72390, 60745, 218697, 94199, 173489, 194154, 53192, 193469, 3369, 198060, 131588,
    54544, 53626, 193372, 248173, 83211, 141411, 175802, 22048, 61813, 248646, 194967, 209545,
    226299, 50434, 31591, 128216]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [28280, 27249, 49892, 35160, 76687, 32668, 28398, 115820, 228174, 48370, 35919, 8291, 118157,
    168024, 25601, 28469, 20237, 85120, 32269, 93276, 100220, 51770, 9050, 214114, 141191, 104438,
    115878, 32733, 28551, 71085, 193425, 26032, 33302, 59410, 26312, 76724, 36488, 218187, 29113,
    75843, 174816, 1343, 28677, 82917, 52849, 223834, 171950, 1600, 28875, 45783, 165783, 91165,
    217666, 47347, 1576, 9403, 104171, 217501, 45773, 385, 21336, 70879, 109958, 110267, 28898,
    28914, 52565, 27362, 108894, 21358, 165499, 52519, 823, 85473, 76916, 51840, 192735, 33195,
    104602, 39790, 52870, 92426, 77011, 219256, 28821, 198734, 110021, 29146, 100578, 247962,
    168346, 154815, 82857, 116811, 123849, 85434, 39728, 59777, 189269, 53306, 171979, 147508,
    181935, 231331, 80722, 46448, 185529, 1001, 100735, 48504, 46198, 52671, 244424, 207165,
    198888, 48623, 100511, 10939, 53192, 203544, 206720, 122313, 204188, 158208, 29304, 102881,
    2498, 82019, 158303, 185913, 76300, 248314, 224736, 183767, 146505, 34374, 138838, 245490,
    26055, 70950, 109975, 218697, 94199, 248664, 35691, 237581, 207180, 248266, 198825, 194154,
    191182, 141272, 248673, 151440, 110867, 172248, 129965, 216883, 237596, 174909, 131330,
    151498, 23090, 168990, 248603, 217265, 131588, 96150, 219454, 175293, 248692, 11879, 172399,
    107769, 185846, 104738, 142272, 117034, 96435, 86019, 192847, 93126, 3614, 2547, 228426,
    163658, 204847, 41722, 237732, 103293, 248717, 248725, 116651, 248173, 188355, 163710, 13383,
    78183, 152276, 248335, 248747, 79712, 46427, 124813, 80785, 71569, 219702, 87356, 22048,
    248764, 199384, 56049, 203672, 164025, 4734, 1014, 217487, 143052, 248771, 91407, 76165,
    206592, 199142, 248341, 2006, 4795, 175409, 23004, 239402, 144472, 203529, 248785, 2169,
    203555, 53467, 116425, 151472, 206626, 129850, 217252, 32836, 154713, 120505, 10164, 54544,
    10214, 214300, 26733, 130441, 248800, 62103, 54764, 112172, 80904, 158526, 13165, 245454,
    117119, 79977, 123193, 12141, 237817, 105124, 193329, 144682, 155010, 86952, 224664, 248824,
    183738, 97320, 203595, 54037, 143852, 248847, 168509, 83211, 206379, 112352, 163993, 151688,
    219505, 111840, 41789, 124533, 199367, 91713, 103505, 147342, 97658, 152686, 139081, 55711,
    124574, 248851, 248864, 41917, 248894, 105866, 14458, 14479, 248898, 225395, 214843, 108117,
    248921, 159477, 105955, 206819, 248646, 225702, 233004, 154230, 248935, 109272, 233191,
    248945, 5995, 248425, 24153, 186678, 245237, 66385, 248968, 112956, 42875, 88532, 248978,
    125856, 194967, 140175, 137649, 248992, 140178, 125987, 249009, 209545, 6653, 15870, 32172,
    249038, 73658, 249049, 249056, 161124, 244668, 89323, 249076, 7375, 238808, 231233, 153505,
    48228, 212428, 17979, 58136, 249089, 249117, 248470, 239002, 243616, 171569, 248481, 248196,
    99538, 31591, 69262, 249127, 202983, 190461, 188906, 104075, 58829, 249138, 249160, 128216]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20088, 26, 49430, 25461, 180, 47606, 166038, 234884, 95830, 203177, 144413, 184037, 103, 28340,
    32356, 188947, 49484, 39819, 198486, 8574, 100617, 198464, 92310, 59198, 145242, 1493, 181590,
    79830, 102336, 8867, 45976, 71007, 21485, 71693, 45958, 70703, 27739, 204129, 60060, 224190,
    108902, 198060, 8481, 36565, 249180, 52912, 144189, 131115, 1670, 48563, 25862, 174722, 21319,
    31976, 60745, 60543, 137218, 192749, 4819, 104624, 175275, 207005, 211342, 11719, 198093,
    91566, 48842, 53626, 124632, 40258, 249187, 204872, 199296, 199097, 22662, 175802, 147669,
    48712, 63629, 206694, 29979, 118394, 249214, 248142, 249230, 228454, 248017, 87852, 132787,
    194685, 203736, 200735, 191875, 207230, 249243, 157090, 106565, 200891, 186985, 226299,
    126005, 43435, 201261, 153251, 220617, 249249, 153345, 106901, 240022, 45533]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 228151, 49430, 207111, 166038, 25461, 180, 25433, 184037, 82200, 35518, 198464, 28305,
    35173, 144413, 45684, 198486, 48297, 20477, 188947, 51776, 92310, 228188, 52077, 39366,
    185061, 48563, 100436, 76809, 181590, 309, 248234, 45958, 1584, 9616, 21485, 248254, 85678,
    48044, 102336, 70901, 71101, 144189, 131115, 3116, 1670, 48514, 71007, 27533, 9613, 52237,
    52246, 228370, 248277, 211342, 95636, 199165, 173891, 23475, 248378, 110272, 36565, 110359,
    1045, 198707, 118214, 145381, 93353, 35902, 108902, 249273, 10293, 60543, 137218, 168923,
    151913, 146059, 146793, 11719, 198093, 196403, 91566, 48842, 249288, 124632, 96462, 72784,
    55057, 37044, 55151, 179131, 107859, 78111, 204872, 111640, 35346, 199296, 107916, 112444,
    145890, 248415, 182227, 206694, 77802, 249305, 118394, 64643, 159322, 248142, 249316, 249343,
    169824, 248017, 174128, 200735, 191875, 226114, 56512, 249354, 193031, 201261, 220617, 133758,
    179725, 160692, 249361, 58368, 45039, 234528, 31580]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 8134, 180, 28305, 103, 35173, 234884, 166038, 32303, 198464, 76640, 25433, 203169, 47092,
    39405, 211141, 20477, 605, 32364, 59659, 190559, 25934, 31894, 8795, 222326, 198486, 156673,
    77163, 75033, 228188, 8514, 71101, 21383, 21548, 9613, 185061, 92310, 39217, 104145, 144189,
    48563, 94467, 138164, 21481, 100643, 100574, 154150, 102336, 70901, 71007, 52237, 52246,
    108902, 61402, 218553, 48842, 32953, 54958, 249383, 179131, 249187, 204872, 96536, 193704,
    48044, 110359, 45811, 80262, 9526, 93353, 59718, 151327, 9151, 48514, 76954, 241849, 60303,
    40425, 77193, 228370, 175275, 80851, 198093, 196403, 230986, 249396, 189970, 203569, 136593,
    34034, 48822, 249288, 108610, 117131, 120559, 188338, 83181, 249417, 107820, 96466, 124353,
    55151, 35346, 179322, 242080, 112444, 249438, 175802, 147668, 172121, 248415, 204193, 48712,
    199401, 64616, 249452, 169824, 249459, 87852, 193031, 201261, 148941, 220693, 226373, 249361,
    114131, 44505, 24795, 215892, 249475, 99399, 249493, 234528, 150209, 178612, 183429, 180185]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26, 8134, 49430, 103, 166038, 234884, 45684, 198464, 79182, 144413, 211141, 123596, 51651, 538,
    162, 32303, 47606, 203177, 47191, 32364, 27433, 228188, 8514, 49484, 59306, 92374, 100600,
    100617, 31894, 156673, 27698, 59184, 91321, 35941, 8867, 71101, 45958, 131115, 151327, 45976,
    94471, 1493, 49832, 9613, 196978, 21481, 25837, 8481, 48044, 45811, 76954, 204129, 9248,
    93423, 60060, 224190, 198767, 10820, 192749, 4819, 53626, 181965, 32953, 47519, 249508,
    154150, 36565, 80262, 9526, 93353, 110382, 52912, 59718, 35902, 118175, 1670, 48514, 21564,
    25862, 138164, 48606, 109345, 39760, 157682, 32501, 60543, 144077, 40456, 107600, 61282, 2142,
    152011, 198093, 29243, 230986, 189298, 203569, 218553, 110909, 166531, 91566, 48862, 173891,
    224631, 185888, 83181, 188490, 249383, 111525, 124353, 63822, 40258, 199270, 37068, 112444,
    175802, 193704, 48712, 29979, 199401, 122059, 118394, 231035, 87820, 64616, 225385, 249521,
    249538, 106013, 249567, 228454, 249459, 87852, 159888, 200735, 207230, 249243, 157090, 249577,
    249593, 226299, 126005, 193031, 134180, 244284, 106901, 35420, 240022, 204055, 183429, 180185,
    196267]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20088, 69881, 26, 49430, 49892, 28280, 76687, 47614, 27249, 28398, 25568, 203177, 166038,
    25911, 248209, 103, 59198, 145242, 35919, 109900, 8291, 8481, 738, 48370, 75843, 59410, 51770,
    247936, 25837, 8867, 49484, 27362, 385, 204121, 95805, 45773, 51840, 174722, 91321, 59681,
    223826, 21158, 100600, 100617, 110271, 46448, 183767, 146505, 34370, 36565, 145441, 45976,
    9088, 29113, 1493, 141303, 48623, 219454, 104703, 102881, 46427, 111924, 185529, 249600,
    204193, 199384, 56049, 248566, 4734, 154783, 104602, 28677, 70889, 154798, 118214, 46198,
    47357, 70703, 131115, 116079, 1670, 27739, 52671, 25862, 207165, 72390, 31976, 50159, 94199,
    248664, 32501, 35691, 76165, 137218, 155122, 124012, 192749, 198974, 128321, 248681, 248277,
    61282, 29243, 197056, 224447, 248145, 86245, 247980, 166531, 91566, 120505, 249621, 147508,
    204188, 166677, 53626, 96150, 181935, 197088, 248692, 60667, 158208, 130013, 163993, 175802,
    219505, 87356, 248764, 48712, 63625, 199401, 4681, 139081, 203672, 165562, 164025, 55690,
    122059, 118394, 55711, 228454, 225702, 87852, 249642, 233004, 132787, 242574, 203736, 200735,
    249243, 157090, 249652, 153251, 153345, 165336, 204055, 202983, 249678, 190461, 123555,
    162973, 249160, 128216, 249685]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [94135, 8098, 204097, 28340, 92788, 35518, 223954, 27433, 184927, 145167, 228188, 189000,
    198464, 79830, 26032, 76854, 85473, 77164, 59244, 8574, 102336, 21204, 33199, 9941, 82917,
    9124, 96062, 52772, 28743, 59777, 198849, 1745, 82476, 30203, 105419, 97658, 73062, 204237,
    150209, 248080]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8098, 25601, 28340, 223954, 92788, 193427, 32668, 189000, 93276, 8574, 79830, 198464, 26032,
    82917, 9124, 82857, 28875, 85473, 244424, 248747, 105419, 130974, 102336, 33199, 1001, 108894,
    21358, 217666, 198707, 27698, 39790, 36488, 203244, 59777, 72406, 53192, 40033, 193465,
    211342, 198060, 206799, 54544, 100569, 100578, 124803, 245490, 97658, 102178, 73062, 248935,
    201261, 43602, 150209, 178612, 249708, 241611]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [94135, 39169, 204097, 20237, 32668, 193427, 26032, 228188, 8574, 27433, 198464, 93276, 82857,
    28875, 85473, 39728, 59777, 33195, 1045, 70879, 82917, 71075, 165499, 1343, 39790, 48514,
    36488, 28743, 109345, 175389, 124803, 193704, 80785, 105419, 97658, 152686, 4587, 249719,
    248937, 159888, 180185]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [94135, 8098, 58931, 204097, 27333, 193246, 249732, 228188, 184927, 145167, 27433, 76854,
    198793, 93276, 59244, 21204, 33195, 82916, 75080, 52772, 28743, 109345, 39760, 59777, 82476,
    60895, 10106, 10718, 175389, 73062, 108342, 249758, 150209]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69886, 25433, 85101, 154533, 74571, 228174, 35518, 25783, 20237, 168024, 48323, 274, 92310,
    20477, 25518, 141191, 198486, 93276, 70076, 228188, 70214, 26312, 115878, 45756, 59123,
    214114, 27362, 102336, 25452, 39217, 50748, 35206, 36379, 399, 153968, 104145, 59659, 39405,
    217093, 48347, 185040, 248234, 163185, 153986, 222326, 52079, 720, 130469, 671, 109856, 95860,
    8781, 39489, 8704, 204533, 32348, 1388, 1537, 21340, 71085, 9003, 28885, 143743, 110267,
    93353, 821, 48539, 47740, 930, 154669, 70893, 49558, 218187, 28873, 130483, 217487, 190993,
    79279, 249771, 91190, 198734, 29146, 59777, 52685, 145381, 21110, 70950, 154815, 85538,
    110130, 165477, 120350, 219256, 39728, 245997, 52870, 222177, 29131, 27402, 168436, 48563,
    59835, 52372, 131115, 33287, 27555, 52849, 144189, 249784, 46254, 75183, 156510, 169204,
    26439, 2006, 185713, 13005, 151913, 136290, 124253, 207198, 72570, 110601, 218211, 53306,
    222209, 110867, 146793, 131237, 83521, 11756, 61400, 249396, 61446, 157794, 54490, 110760,
    53547, 241002, 247997, 237611, 189329, 85934, 27847, 219581, 71718, 207165, 246197, 218251,
    248779, 157699, 96217, 198888, 199142, 199024, 207180, 151163, 246217, 29462, 205779, 100511,
    192791, 228370, 22269, 25899, 27765, 146039, 191322, 141386, 151440, 154909, 3315, 130400,
    203544, 3354, 158498, 53001, 122313, 3434, 83061, 116425, 11163, 174871, 75361, 151472, 2373,
    110741, 213133, 151498, 199195, 29002, 23090, 32836, 182107, 37248, 138245, 120477, 206799,
    217265, 199217, 231331, 217985, 230897, 54680, 217155, 96321, 100578, 29304, 185169, 93468,
    13859, 163912, 223452, 103448, 193346, 249805, 179166, 103489, 46475, 97602, 145890, 248415,
    13644, 63629, 145944, 108902, 189269, 173489, 168923, 178994, 92518, 248266, 198825, 189734,
    206614, 10939, 144476, 240213, 85738, 95222, 144105, 196403, 214287, 172248, 246064, 122496,
    169248, 172271, 74778, 246351, 236585, 248603, 11252, 217291, 60667, 111350, 199480, 172399,
    138421, 163439, 86415, 131492, 111455, 211254, 30297, 96435, 163616, 192847, 117074, 199245,
    199569, 72722, 217536, 184848, 13796, 105081, 199588, 86487, 82019, 188338, 248365, 75531,
    100923, 76300, 37044, 40801, 135468, 249809, 32532, 218129, 141633, 46386, 77713, 83263,
    143100, 248335, 158114, 156709, 72997, 62792, 207448, 249839, 37719, 249844, 93256, 111958,
    249866, 121819, 147303, 105380, 208358, 96759, 246165, 37089, 216919, 111979, 54124, 26282,
    194390, 2944, 4653, 208639, 83968, 71849, 203555, 145784, 229266, 39944, 216431, 104707,
    211350, 213563, 29674, 22538, 218112, 217535, 54764, 80904, 13143, 13165, 135880, 3614, 86062,
    222444, 197231, 4871, 102430, 204849, 12141, 249886, 206118, 229396, 138936, 103293, 124374,
    105265, 40292, 13452, 22716, 213729, 184109, 205114, 188510, 40940, 12555, 246298, 199673,
    105365, 246145, 71569, 112495, 131994, 249893, 183767, 155333, 111920, 219702, 249908, 152581,
    156488, 199369, 188522, 103038, 96783, 48695, 93529, 147373, 111998, 199812, 122602, 53820,
    54930, 249931, 75567, 249943, 97616, 86767, 207211, 95384, 139102, 237830, 236639, 218297,
    216448, 64213, 199889, 141742, 87479, 105563, 82051, 221824, 249964, 218304, 216489, 189759,
    249980, 98006, 223719, 231371, 249998, 169710, 214706, 197680, 87693, 94761, 87753, 250009,
    159230, 94769, 250019, 200205, 109091, 250045, 98159, 190647, 250055, 250074, 84070, 145048,
    194579, 250089, 250098, 42171, 65127, 5570, 250124, 132701, 216571, 98491, 200435]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [98556, 250141, 250154, 232991, 198133, 174067, 182498, 65516, 73329, 148209, 159759, 250169,
    250178, 154218, 200546, 197739, 24042, 154226, 174128, 200629, 193590, 176475, 250195, 250209,
    42580, 250227, 250248, 246592, 190110, 250271, 250287, 207261, 248425, 231070, 222999, 135535,
    250297, 250309, 170223, 250335, 250345, 250367, 133209, 216621, 218522, 250368, 93979, 246699,
    250386, 250403, 242808, 250425, 250432, 194870, 164565, 42820, 129025, 122239, 250455, 66485,
    160445, 238243, 250479, 42992, 250489, 76387, 209487, 180498, 250497, 250527, 230773, 250532,
    177035, 250556, 153109, 218349, 215285, 205490, 207559, 212351, 250563, 6804, 50495, 181548,
    250585, 250592, 250622, 222543, 155594, 198282, 250638, 66976, 153195, 88648, 250651, 250669,
    250679, 250703, 250710, 67064, 250730, 250742, 250766, 164656, 174792, 249038, 88731, 73658,
    250782, 133701, 250784, 250815, 250818, 250846, 220693, 250851, 24504, 38055, 249049, 201397,
    246903, 166378, 201439, 250873, 246949, 160692, 250881, 160813, 250905, 250919, 128607,
    250942, 157173, 126488, 56920, 216952, 250958, 218386, 135623, 16491, 133909, 143409, 182751,
    170791, 250966, 250980, 251002, 251009, 251027, 251049, 167013, 251057, 84525, 251086, 216704,
    251097, 251119, 241120, 183929, 251126, 251145, 238704, 166020, 251154, 170974, 239706, 89225,
    161285, 249361, 121046, 251173, 73894, 76502, 67855, 205557, 226822, 247200, 7361, 16920,
    161524, 251190, 153425, 206891, 149343, 205650, 251208, 68151, 251229, 114580, 251240, 7820,
    68169, 251259, 114628, 7833, 227003, 157255, 130249, 251274, 121149, 17477, 247371, 127095,
    114765, 136631, 149793, 127120, 251281, 247432, 251303, 81679, 134675, 121964, 68403, 251321,
    202153, 47916, 216744, 251341, 141100, 136723, 114964, 251346, 251367, 218507, 144975, 115037,
    50642, 8059, 251384, 202276, 58136, 80166, 183076, 118857, 216769, 104369, 18061, 249103,
    103813, 183111, 251405, 106690, 103837, 18242, 99140, 251411, 18331, 251429, 251451, 99182,
    202452, 251464, 167781, 251475, 251491, 251507, 248470, 202501, 251528, 230124, 251540, 18734,
    251554, 81770, 18997, 115343, 19030, 251572, 216095, 121339, 79039, 19096, 239169, 45230,
    19213, 251592, 251614, 251618, 227728, 99770, 251639, 135106, 178498, 19358, 115555, 47554,
    251654, 25045, 156162, 247735, 150209, 248539, 251670, 99847, 247807, 251686, 251698, 251726,
    251733, 107267, 90999, 251748, 188906, 251764, 251776, 251804, 127984, 115605, 128074, 251811,
    19854, 45490, 192574, 251829, 101658, 251853, 178814, 51413, 247900, 163053, 120225, 231394,
    247930, 156387, 107417, 251870, 217448, 47064, 206975, 58910, 251875]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [47, 51547, 47941, 207111, 25275, 27249, 115852, 35164, 25461, 35147, 70017, 31679, 91137,
    82200, 51815, 45684, 204106, 51557, 115820, 32269, 184037, 32707, 49931, 69980, 70199, 32733,
    75866, 91165, 20392, 32766, 75912, 70125, 85290, 35918, 217493, 59482, 33302, 180602, 45773,
    26032, 212079, 8831, 174816, 173774, 33195, 203213, 59445, 183666, 95268, 3116, 144418, 28924,
    309, 110272, 116313, 59718, 196909, 49974, 165499, 213636, 70793, 32908, 85434, 214165, 9616,
    52452, 217202, 59576, 45958, 48514, 36488, 156826, 82857, 77128, 70565, 38924, 129693, 131031,
    96207, 168346, 909, 26097, 216240, 52565, 72784, 60031, 52407, 27694, 1320, 76131, 116079,
    1670, 60394, 70647, 204967, 131396, 3240, 39001, 185846, 137942, 116540, 199836, 199565,
    214439, 158085, 119229, 152686, 1001, 60011, 21358, 50887, 100735, 198707, 82917, 22149,
    93363, 70927, 96035, 39563, 39692, 85380, 52727, 203371, 120638, 33674, 216302, 154084, 77095,
    91540, 137081, 152044, 61380, 120056, 206760, 10469, 131330, 135968, 151542, 228392, 11187,
    121476, 119804, 10702, 71976, 82013, 224409, 53700, 83555, 216349, 95489, 213139, 96409,
    104738, 29753, 163871, 2502, 184574, 72065, 204847, 186044, 123193, 165868, 163899, 216906,
    122118, 80709, 246307, 76075, 182246, 37860, 108894, 45812, 47325, 184094, 109958, 45929,
    71220, 198815, 171950, 151799, 75147, 141322, 102852, 60503, 137218, 191182, 124057, 141272,
    198974, 116824, 53192, 158200, 83504, 207005, 50067, 36847, 205027, 216883, 122089, 37214,
    206779, 131327, 174909, 35926, 206626, 129850, 188310, 251889, 152119, 61537, 101774, 23127,
    23142, 152153, 54584, 191202, 172043, 72690, 78031, 35340, 217707, 251912, 53725, 182123,
    181524, 41307, 93150, 213004, 119201, 213369, 86916, 3765, 4881, 251923, 12115, 3815, 104777,
    206815, 55524, 41549, 199771, 146632, 239466, 77802, 218621, 208760, 199979, 251938, 175940,
    103635, 206222, 205238, 206237, 159242, 216935, 125282, 168558, 251963, 246635, 216597,
    226114, 251975, 56372, 209441, 160423, 133330, 42990, 248448, 126396, 73702, 251997, 197313,
    133937, 216695, 252012, 174459, 252027, 252037, 249076, 217001, 213224, 95579, 161511, 231233,
    252057, 202290, 202313, 234350, 252067, 165162, 165177, 215951, 106820, 173389, 171537,
    247582, 252092, 150568, 69711, 203070, 252099, 153955, 118143]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26, 8129, 228151, 58931, 28288, 203152, 203184, 198464, 85153, 39325, 28305, 28493, 25374,
    51951, 51606, 27443, 20177, 28428, 20414, 207130, 154635, 56049, 198459, 79830, 151131, 77364,
    28587, 198765, 198499, 47116, 48722, 118214, 203500, 131122, 185073, 188292, 2241, 40159,
    2419, 97125, 29806, 175829, 201505, 57130, 233912, 178065]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [84748, 217017, 211138, 20177, 198459, 58946, 198464, 59037, 59253, 95133, 28305, 321, 203152,
    157532, 74608, 28493, 217468, 70039, 198499, 206325, 79302, 8447, 123848, 47092, 192651,
    51951, 1402, 9407, 204653, 172348, 48297, 217036, 52111, 25947, 84877, 123882, 28587, 137189,
    77908, 52970, 55811, 188448, 185888, 218489, 72328, 168010, 165417, 82891, 206560, 94501,
    151131, 102901, 91320, 71101, 1343, 131122, 21565, 197456, 252120, 22233, 173813, 185073,
    138280, 207101, 130501, 129965, 26247, 172400, 97125, 96466, 12920, 180656, 180698, 252143,
    38150, 178065]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [84748, 20177, 198464, 59037, 107444, 28305, 203152, 95133, 217468, 70331, 157532, 165417, 8447,
    39290, 198499, 47092, 52111, 151044, 9407, 382, 155073, 1402, 204653, 197456, 137189, 192735,
    25947, 218202, 123882, 1568, 1600, 22233, 77908, 72579, 55811, 119151, 188448, 218489, 248709,
    72328, 48297, 82891, 94501, 110359, 217666, 102901, 71101, 1343, 47347, 39790, 21565, 28821,
    237581, 173813, 185073, 83460, 130501, 129965, 50855, 26638, 166568, 103189, 86019, 71554,
    48877, 54959, 91645, 182164, 237642, 96466, 55057, 182066, 2670, 12920, 252157, 153073,
    252173, 56468, 94947, 252188, 252195, 247560]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [228151, 84748, 75785, 28288, 198464, 107444, 203152, 203184, 59039, 25374, 51606, 28305, 20533,
    217468, 79303, 47092, 27443, 52111, 151044, 118210, 77364, 203500, 207130, 154635, 197456,
    224601, 56049, 79830, 48722, 131122, 198737, 248709, 48297, 192735, 110359, 217666, 28677,
    9226, 102901, 1343, 47347, 1568, 9149, 91495, 21565, 1600, 22233, 131297, 252217, 85785,
    246048, 129965, 2255, 181935, 184460, 199491, 172400, 34108, 135435, 13214, 109594, 185888,
    175829, 56066, 43019, 56468, 252237, 252252, 178065, 247560]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [47, 35106, 217017, 69893, 207111, 47092, 20177, 115852, 35164, 25461, 8174, 51557, 321, 70017,
    211138, 35147, 82200, 74608, 173477, 51815, 51805, 115820, 184037, 70039, 217468, 48297,
    59037, 95133, 206546, 32879, 382, 45773, 32766, 118514, 26032, 305, 70331, 115837, 198499,
    79302, 20428, 217036, 33551, 28305, 20392, 8447, 32707, 32269, 180602, 85290, 165417, 192694,
    157532, 48008, 70125, 28428, 109948, 36187, 184429, 109792, 60031, 9407, 129123, 52111,
    217044, 174824, 116313, 92815, 70793, 844, 196909, 39247, 135779, 1402, 32908, 28924, 33622,
    166497, 123882, 82243, 76952, 144418, 9616, 33674, 82891, 59445, 48504, 71101, 213636, 207997,
    94501, 151044, 60011, 70901, 49970, 27694, 218202, 8962, 95268, 168771, 110158, 110272,
    205874, 59576, 103078, 3116, 168346, 60394, 204653, 197456, 85434, 216311, 121721, 119804,
    212578, 124091, 45915, 55811, 172348, 116977, 97211, 199610, 3718, 216906, 146696, 47325,
    25947, 155073, 206347, 22149, 165499, 217202, 1160, 39692, 76131, 131120, 59610, 1568, 48514,
    36488, 141322, 137218, 22233, 137189, 204967, 77908, 205027, 206055, 206760, 129850, 85678,
    101774, 26638, 131569, 91581, 208085, 46110, 30226, 166568, 63101, 163417, 185846, 199836,
    104748, 188448, 35716, 54919, 216354, 2619, 119069, 34243, 163899, 218489, 13883, 4229,
    206585, 72328, 55524, 55567, 4566, 213378, 182246, 74810, 108894, 198707, 26055, 145601,
    27670, 1343, 85380, 52650, 70821, 85453, 120638, 214191, 35293, 50938, 87190, 41631, 216302,
    173813, 185073, 154084, 120657, 53192, 135356, 10347, 151966, 231818, 53249, 77095, 130501,
    137081, 129965, 50955, 37214, 136308, 131327, 77238, 136100, 40160, 50855, 10702, 26247,
    82013, 214300, 36907, 252271, 214307, 72013, 72690, 217707, 172454, 251912, 53725, 2502,
    72049, 71554, 208502, 213369, 3738, 4881, 12115, 182164, 55028, 117159, 2670, 119889, 62482,
    131723, 4211, 211297, 158670, 208312, 4298, 155295, 147153, 142306, 81114, 83275, 37659,
    55517, 34390, 51083, 95396, 146632, 12920, 11629, 218265, 199420, 252277, 73090, 137395,
    75650, 81292, 218324, 216597, 88271, 34646, 180698, 88492, 170447, 252173, 209469, 42990,
    117550, 217758, 209663, 252288, 126386, 94947, 187311, 218414, 95449, 252316, 122850, 218421,
    252326, 252350, 145108, 252361, 171129, 149881, 135756, 216765, 252057, 202305, 184363,
    189661, 217856, 74153, 165177, 215916, 215951, 202556, 165278, 162656, 252383, 252398, 35034,
    216116, 252405, 213467, 216820, 135127, 252420, 252436, 216836, 217906, 216851, 178546,
    150568, 19818, 211099, 100121, 118143]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [51547, 25275, 84748, 58946, 32667, 45684, 27249, 91137, 20251, 141211, 59253, 204106, 91165,
    95154, 82613, 33302, 8831, 82857, 28587, 77128, 252460, 47116, 217057, 173774, 59718, 171950,
    52970, 218231, 163848, 29753, 185888, 32733, 115986, 151131, 198703, 82917, 102901, 45958,
    21565, 131031, 151799, 61237, 141272, 207101, 61380, 152153, 224409, 172043, 214439, 72065,
    3765, 123193, 251923, 76075, 180656, 251975, 252474, 160423, 67244, 38150, 133937, 252480,
    252027, 252033, 153955]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25275, 25252, 58946, 76640, 204293, 144396, 141211, 32737, 25322, 20249, 47116, 59253, 70528,
    91165, 102322, 168010, 51971, 95154, 28587, 154036, 25420, 52419, 131031, 217057, 48365,
    59482, 115986, 198695, 59768, 25958, 82613, 71033, 129693, 146705, 85657, 52970, 61380,
    218231, 45929, 144451, 45960, 21295, 1600, 218530, 252460, 184949, 124152, 61237, 198974,
    21862, 144638, 252505, 100759, 37341, 171917, 96968, 29753, 119201, 123197, 50289, 4415,
    252512, 4549, 252535, 72377, 252545, 218583, 252574, 180656, 251975, 160419, 117581, 215329,
    182688, 133937, 217637, 252584, 252600, 252623, 252195, 218450, 252626, 252646]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20095, 51547, 25252, 76640, 59253, 32737, 20251, 95178, 20953, 144396, 70269, 25322, 25336,
    168010, 28351, 145137, 25958, 36729, 218231, 32733, 151100, 47726, 163264, 218530, 146705,
    85657, 52970, 122436, 103160, 252512, 252535, 72377, 252545, 208760, 206241, 125646, 252662,
    180656, 252680, 252698, 252584, 58349, 252646]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [51547, 25275, 84748, 76640, 35173, 59253, 20251, 144396, 203213, 75033, 198555, 51971, 131031,
    145126, 145137, 33302, 59546, 217057, 8831, 173774, 82857, 119151, 218231, 29753, 62241,
    76075, 32733, 82917, 47726, 96035, 21564, 77128, 184949, 151799, 141272, 198974, 85657,
    191308, 135407, 131330, 11187, 252505, 122436, 100759, 152153, 224409, 172043, 103160, 36990,
    72065, 48877, 252708, 123197, 251923, 158085, 240826, 41549, 4549, 54145, 252535, 252545,
    208760, 252157, 42040, 180656, 251975, 160423, 252698, 133937, 252027, 252584, 252600, 165162,
    252195, 252646]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [20095, 217017, 69893, 207111, 115852, 47092, 35160, 35173, 25461, 51557, 48297, 192668, 35147,
    25336, 118929, 104130, 173477, 51805, 25382, 59037, 184429, 115837, 165417, 224035, 75033,
    28351, 95133, 50811, 76640, 382, 145137, 144396, 20953, 33551, 70125, 20428, 28305, 108563,
    51854, 8447, 109792, 32733, 32766, 95178, 150835, 92321, 223815, 245798, 185648, 157596,
    157581, 198793, 193425, 157512, 9050, 150873, 115963, 59377, 52097, 85477, 39719, 20636, 8476,
    109948, 27666, 168771, 39628, 76922, 82891, 48504, 85462, 241849, 52323, 60031, 180612,
    244416, 9995, 85405, 75122, 151044, 217666, 92815, 71101, 141239, 70821, 59610, 197456,
    203213, 1014, 70793, 96035, 103078, 52521, 32908, 207997, 85434, 55773, 26055, 163264, 1160,
    123882, 60394, 216311, 11031, 236572, 151542, 116468, 152119, 45915, 82013, 166728, 169557,
    116977, 213143, 236610, 32982, 12562, 91706, 193750, 9526, 155073, 47726, 70901, 82953,
    218202, 1343, 39790, 76131, 1568, 1600, 76952, 249273, 22233, 10917, 172199, 21862, 157890,
    54283, 85657, 224538, 205027, 50955, 184502, 252723, 136308, 34037, 229538, 100759, 45850,
    22423, 96122, 119804, 75398, 91581, 116485, 116917, 71976, 122546, 13072, 100774, 251912,
    158649, 141603, 240462, 107719, 83275, 246136, 252745, 26958, 158691, 82334, 97557, 151750,
    86086, 48315, 130031, 76060, 83862, 13569, 156549, 103046, 72328, 55559, 4566, 51081, 22921,
    208411, 45812, 70879, 52407, 217202, 131120, 91211, 87190, 41631, 237581, 185073, 131398,
    77908, 50176, 120657, 252753, 75293, 146009, 129941, 151966, 213473, 199465, 79877, 77095,
    246048, 129965, 229503, 94625, 61412, 71383, 47655, 189313, 189970, 175619, 40155, 50855,
    146161, 38976, 26638, 249288, 37341, 46110, 224551, 53671, 214300, 224409, 72013, 103160,
    91603, 36970, 225051, 252771, 77680, 4211, 63393, 208312, 4415, 112405, 249438, 120580, 12609,
    152548, 172596, 242231, 122196, 77741, 185529, 249600, 208231, 218575, 4449, 146616, 130895,
    231354, 95396, 86784, 54145, 218265, 182246, 252545, 73090, 175845, 252787, 249459, 169917,
    252801, 174117, 164379, 252829, 194658, 252833, 252851, 153030, 222599, 218324, 125646,
    252867, 34646, 189418, 217758, 252894, 246864, 177284, 73676, 252898, 140521, 16236, 126396,
    160837, 252924, 16330, 94947, 43960, 252931, 252950, 117709, 252680, 252698, 67458, 187311,
    95760, 240783, 218414, 252961, 252979, 253000, 130854, 127016, 68198, 195805, 223877, 161749,
    179877, 253021, 197594, 253038, 36070, 202056, 253050, 57929, 149881, 135756, 68504, 253059,
    90281, 253083, 17907, 184363, 127322, 165079, 253090, 188008, 212814, 58349, 241171, 162660,
    210752, 183328, 253110, 253126, 213471, 253151, 19322, 216820, 252422, 216851, 19405, 189668,
    19409, 247714, 156180, 248517, 180154, 253160, 253168, 25056, 150396, 99879, 173571, 46969,
    253186, 227955, 19819, 253201]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [51547, 94128, 47941, 25275, 8174, 28398, 20177, 47111, 70017, 192674, 32269, 92695, 45773,
    70039, 75843, 51815, 91165, 115820, 9080, 180602, 21493, 305, 26032, 74662, 116313, 118514,
    59445, 21358, 3116, 145124, 69980, 150798, 25947, 109958, 1402, 173774, 213636, 1320, 8962,
    95268, 48514, 71007, 35293, 30191, 152153, 185846, 138600, 163871, 1001, 60011, 52360, 184094,
    82917, 22149, 145601, 165499, 27694, 59576, 47347, 36488, 141314, 60503, 154852, 137191,
    204967, 135356, 120056, 129850, 131330, 121721, 85678, 121476, 77543, 124091, 172043, 185151,
    72978, 79712, 146449, 111840, 203638, 246390, 109492, 33952, 154424, 76075, 213378, 12920,
    106360, 216597, 180698, 253220, 253237, 211099, 100121]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [51547, 25252, 8174, 20177, 28398, 184037, 92695, 32737, 68, 45773, 32269, 25322, 70039, 74608,
    305, 118514, 20251, 51815, 115820, 165451, 70269, 168010, 118958, 154036, 180602, 190753,
    9080, 71007, 109354, 21493, 59678, 59445, 48725, 1402, 35619, 8962, 33674, 69980, 25947,
    206347, 116346, 1058, 27698, 95268, 204653, 253259, 218530, 35293, 50938, 116911, 212578,
    11278, 163417, 23636, 62922, 213378, 214253, 60011, 198695, 22151, 145601, 49970, 59576,
    26366, 48514, 168346, 36488, 141314, 141480, 143120, 168091, 137189, 41193, 144638, 129850,
    40160, 85678, 121476, 109583, 208085, 218231, 92850, 185846, 138600, 86613, 72978, 79712,
    146449, 26962, 34374, 104907, 76350, 12859, 12920, 225101, 253272, 106360, 253285, 185443,
    180656, 180698, 253307, 43697, 253324, 164774, 204034, 253336, 253344, 253362, 210973, 45574,
    211099, 100121, 234867]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [58975, 240040, 49892, 20116, 47941, 25252, 8174, 25420, 70039, 92695, 68, 59181, 20177, 51622,
    49466, 168010, 215, 118958, 184037, 348, 165451, 81943, 8252, 91165, 70536, 25322, 118514,
    168651, 240100, 47111, 70628, 154036, 82772, 190753, 25947, 204606, 145124, 74605, 48725,
    35619, 31803, 116346, 1058, 82431, 218530, 228338, 26962, 62752, 198695, 206347, 22151, 47357,
    116134, 21548, 26403, 141314, 35308, 143120, 168091, 137191, 179067, 144638, 120056, 116911,
    237598, 131330, 30191, 212578, 11278, 77543, 185846, 194347, 50294, 63468, 253385, 207426,
    72978, 174938, 120621, 97524, 40359, 112638, 253397, 76350, 152613, 154424, 225101, 191505,
    65440, 220118, 253412, 51505, 253307, 155703, 241141, 161645, 253429, 17431, 154278, 253440,
    210973]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [51547, 240040, 49892, 47941, 28398, 68, 70017, 76687, 32269, 91165, 32668, 25322, 47111,
    115820, 47120, 168651, 145124, 25735, 21358, 26403, 74662, 70269, 48725, 173774, 253470,
    95254, 9226, 109958, 22151, 31803, 165499, 1320, 59576, 48514, 230696, 92758, 30191, 87214,
    181935, 62752, 110272, 33195, 110359, 1001, 52360, 46198, 223834, 82431, 116134, 21548,
    240179, 36488, 185705, 35308, 143120, 77860, 154852, 179067, 191182, 72579, 83504, 120056,
    129850, 131330, 2459, 109583, 11278, 253483, 172043, 92850, 240928, 79712, 146449, 120621,
    80785, 253397, 33952, 176418, 225702, 253285, 15496, 246855, 143552, 57029, 121921, 121167,
    253497, 202983, 156230]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [51547, 84748, 49892, 25275, 47941, 27249, 35173, 115852, 47092, 35160, 28398, 76687, 70017,
    35147, 32668, 203151, 32269, 28305, 82200, 107444, 145124, 48297, 70010, 95133, 27315, 115820,
    76640, 217468, 69980, 91165, 32733, 20533, 25601, 51854, 75033, 253512, 9050, 59546, 75843,
    33302, 51971, 52111, 76724, 193425, 95268, 145279, 9407, 203213, 45773, 203502, 1568, 174816,
    60031, 47347, 21358, 116313, 46198, 71007, 60394, 26032, 217666, 173774, 71101, 59576, 123882,
    168346, 85473, 26097, 180612, 244416, 241849, 33195, 1001, 52360, 70901, 93363, 36648, 253528,
    52323, 85434, 28821, 192735, 1045, 100735, 82917, 49970, 203371, 21564, 230696, 197456,
    107616, 151044, 1014, 108894, 203340, 52407, 213347, 9226, 109958, 165499, 27694, 218194,
    96035, 223834, 91495, 82857, 85405, 22233, 181939, 77193, 26638, 152153, 124091, 36802,
    213139, 77741, 185529, 33952, 110359, 184094, 48504, 1343, 48514, 36488, 1623, 28613, 151799,
    100643, 239922, 248673, 72579, 77095, 83504, 184502, 119095, 129850, 30191, 22423, 181935,
    71976, 224551, 224409, 11879, 172370, 166728, 116513, 34108, 185846, 212150, 224601, 93126,
    213004, 48877, 252708, 104763, 75506, 123193, 216906, 62266, 124353, 253551, 79712, 26958,
    193704, 232303, 34374, 193750, 245490, 103505, 97658, 199771, 4566, 3040, 11634, 198653,
    70879, 249180, 1320, 198815, 39790, 1600, 76954, 77128, 100473, 60503, 102039, 237581, 194154,
    191182, 141357, 79877, 171979, 206739, 230986, 120056, 206779, 189970, 86837, 175619, 131330,
    50855, 151542, 11187, 108840, 249288, 75398, 241384, 96150, 191202, 77543, 119151, 172043,
    72013, 72690, 78031, 103189, 143617, 112172, 36990, 75464, 86019, 144522, 41307, 97141,
    173891, 158303, 165868, 218489, 237642, 96466, 248315, 248709, 237817, 62659, 249438, 253554,
    219505, 111840, 147668, 146507, 124548, 206815, 147394, 124574, 175845, 253579, 205176,
    199979, 252787, 64388, 253598, 181093, 14319, 103635, 14458, 159303, 169824, 176418, 233004,
    246617, 248945, 24153, 216597, 139829, 112942, 235355, 253612, 170409, 137600, 176732, 246853,
    246864, 209704, 78577, 179725, 177342, 57029, 95002, 121921, 247329, 48228, 74073, 90099,
    24795, 161959, 119960, 215866, 234350, 253625, 253497, 253645, 231154, 252195, 247560, 247714,
    156180, 248519, 180154, 253160, 247816, 162826, 227955, 247835, 221519, 253652, 58718, 80204,
    166471, 211099, 190543, 100206]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [94128, 207111, 28288, 75785, 25461, 198464, 31679, 184037, 51606, 203152, 91137, 213924, 49931,
    92703, 217493, 32766, 39366, 51557, 309, 192674, 48044, 155073, 123849, 27443, 51770, 60011,
    22149, 9149, 183666, 25374, 48722, 45929, 76131, 52519, 3116, 75122, 76916, 212079, 47325,
    50887, 198707, 96207, 45958, 156826, 173691, 131029, 85678, 61541, 109594, 104777, 122118,
    138838, 8476, 245979, 28677, 59718, 33674, 10293, 154084, 3305, 85785, 50067, 253669, 36847,
    3443, 2255, 165511, 237596, 119804, 216349, 108921, 104738, 182123, 2498, 72065, 119201,
    213369, 246098, 72784, 119229, 119903, 146449, 104901, 132119, 138821, 203456, 246029, 146632,
    182246, 248851, 248864, 159242, 222599, 251963, 246635, 245237, 136376, 226114, 119316,
    133330, 56468, 133937, 252237, 253682, 44505, 174533, 213809, 247475, 171537, 193172, 45357]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [20095, 94128, 207111, 25461, 59037, 213924, 51606, 217493, 104130, 51815, 32766, 150835, 92703,
    49931, 8447, 382, 39366, 51557, 305, 224035, 76922, 115837, 59610, 192674, 60011, 32908,
    70125, 22149, 3116, 75122, 198793, 145137, 47325, 155073, 217202, 76131, 131029, 33674,
    185073, 131396, 96122, 121476, 169557, 185151, 104738, 12562, 91706, 138838, 156549, 55559,
    110272, 50887, 9526, 45929, 92815, 96207, 1160, 168771, 156826, 157596, 109354, 77908, 120657,
    85657, 206519, 146161, 85678, 45850, 119804, 53671, 55896, 237780, 158243, 120580, 146449,
    102164, 130031, 132119, 13569, 246029, 72328, 146632, 12920, 182246, 94261, 253701, 249459,
    222599, 253724, 251963, 218324, 133937, 247320, 253021, 36070, 184363, 252584, 253742, 74153,
    189668, 45357, 46969, 101542]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [20095, 28288, 207111, 75785, 25461, 104130, 82191, 213924, 25336, 59037, 47111, 59377, 150835,
    108563, 32766, 92321, 8447, 49948, 123725, 59610, 144396, 224039, 28351, 70125, 95178, 155073,
    22151, 32908, 39628, 51557, 145137, 157596, 75122, 96122, 110272, 1160, 9151, 168771, 77908,
    120657, 248692, 169557, 185151, 36970, 253747, 12562, 152548, 253470, 55559, 165417, 115837,
    9534, 21360, 92815, 217202, 70793, 82953, 52521, 21548, 198793, 10293, 22966, 85657, 129899,
    237598, 40155, 2459, 146161, 45850, 169001, 204188, 119804, 112405, 120580, 120621, 12609,
    80785, 197675, 151750, 13569, 87830, 249459, 252829, 252833, 153030, 106472, 251963, 253767,
    112729, 253780, 252894, 148941, 73668, 252898, 36070, 202056, 184363, 74153, 253805, 189668,
    202983, 253201, 253810]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26, 20095, 28280, 28288, 82191, 92703, 51770, 74799, 123725, 47111, 51606, 79629, 25934, 9151,
    77163, 27443, 48044, 52519, 21548, 173691, 39628, 138838, 224039, 96207, 3116, 218739, 46016,
    91690, 253747, 12562, 80785, 248764, 203456, 246029, 245979, 9526, 247962, 39912, 29472,
    120657, 129899, 237596, 217252, 61541, 100759, 204188, 48822, 246249, 248692, 100574, 242080,
    124533, 208350, 86111, 253835, 253850, 48712, 100699, 55559, 199384, 152723, 249459, 253862,
    253874, 65903, 253898, 82346, 201261, 148941, 246918, 246942, 193172, 189668, 45357, 162772,
    202983, 150459, 203002, 253201, 58829, 35835]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [20095, 35160, 82191, 25322, 203151, 145124, 39196, 25382, 69980, 165417, 48333, 20381, 203213,
    20583, 224039, 115878, 93266, 51747, 49948, 47111, 28351, 141191, 75033, 91165, 8402, 237443,
    75843, 104145, 32733, 95133, 81943, 85120, 82778, 51854, 145137, 102336, 25708, 9050, 93290,
    240100, 193425, 253915, 244567, 622, 150816, 150835, 135844, 52030, 135777, 52097, 59516,
    104453, 59377, 85312, 229172, 79629, 52685, 1568, 70893, 59626, 21548, 76964, 118974, 120346,
    48504, 52323, 163292, 52244, 48106, 92829, 21340, 26055, 218202, 76952, 45783, 224175, 77163,
    9248, 253930, 31838, 197456, 110034, 204606, 151044, 1388, 70679, 173774, 21383, 85473,
    180612, 241849, 110271, 122291, 39827, 249180, 1623, 77146, 244416, 31803, 168389, 93394,
    9306, 1045, 123882, 80262, 75986, 1600, 120076, 218251, 39967, 198064, 214266, 253948, 76198,
    242124, 10937, 11031, 253957, 2138, 116841, 3323, 154675, 172248, 63052, 129955, 120056,
    240978, 23051, 231327, 131564, 131330, 151512, 244448, 2459, 116468, 37248, 62013, 155263,
    30191, 252505, 26638, 146933, 75398, 188432, 53671, 240192, 198878, 143052, 224496, 206592,
    199024, 207170, 240130, 3273, 104624, 77193, 100643, 141272, 156726, 61258, 144472, 36756,
    54283, 191322, 79877, 72579, 77083, 224538, 236572, 171979, 53380, 138308, 26528, 171985,
    83521, 110420, 203555, 71868, 184502, 76244, 74778, 1848, 175619, 54475, 173852, 136593,
    54482, 207401, 172001, 122427, 151542, 182107, 104584, 157650, 253978, 241002, 204188, 22423,
    253988, 77543, 231341, 146250, 254008, 224551, 217985, 224409, 230242, 100574, 107769, 163615,
    183699, 254028, 48653, 245485, 179289, 63890, 193504, 253470, 168867, 91706, 103491, 97600,
    13644, 63629, 61189, 216298, 10106, 120657, 146753, 151913, 248673, 25899, 151966, 254042,
    254062, 213112, 61402, 116429, 189970, 237598, 116440, 217252, 40155, 50855, 100759, 169001,
    224248, 186023, 253483, 47367, 146234, 154064, 163347, 185780, 230919, 111341, 86336, 11349,
    248800, 91603, 116992, 240928, 29760, 36990, 193329, 63813, 23475, 224736, 240433, 122467,
    224668, 155025, 183742, 224773, 40646, 97320, 27901, 103370, 188355, 26842, 254076, 35346,
    83221, 224841, 152302, 121767, 234999, 138782, 111141, 40894, 152478, 111156, 78232, 104850,
    175379, 249438, 120621, 23636, 166116, 97557, 232279, 151750, 112487, 131994, 249835, 48313,
    83862, 249870, 253397, 208601, 12713, 103046, 248756, 83312, 2925, 121834, 239942, 75003,
    232558, 55628, 54225, 185991, 37841, 228370, 22280, 146009, 85657, 204659, 63101, 85973,
    96928, 72013, 185151, 229579, 194060, 237088, 86461, 199085, 189822, 40255, 55151, 55974,
    230519, 248847, 62412, 229424, 103439, 204885, 112345, 107916, 131687, 96562, 239502, 4235,
    4251, 205927, 236970, 50294, 63468, 34345, 240462, 4381, 240945, 130809, 248747, 224920,
    62730, 97524, 197675, 249893, 147668, 146505, 203656, 193750, 249908, 155348, 242231, 112609,
    111966, 121819, 249600, 22048, 103038, 96783, 93510, 48712, 169500, 130895, 254090, 2701,
    141595, 4083, 225077, 26958, 254102, 103505, 41102, 51081, 231354, 30702, 143194, 252277,
    64071, 237838, 139134, 34427, 64100, 64156, 87423, 214592, 64233, 158915, 254118, 125043,
    199953, 105547, 254137, 254159, 252787, 139314, 64383, 254167, 92627, 73188, 254178, 254194,
    254210, 225413, 181124, 254233, 225428, 254247, 254261, 205277, 254281, 65039, 254291, 33047,
    145048, 191701, 5513, 254313, 225557, 65148, 239584, 108688, 106117, 65171, 191734, 254332]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [98531, 98556, 254350, 98564, 254354, 65418, 254372, 106255, 250154, 169824, 254390, 174067,
    254403, 254423, 254447, 254462, 254471, 254490, 106326, 132785, 254501, 42502, 254517, 197739,
    252829, 252833, 98706, 254532, 139636, 254556, 109291, 254564, 159983, 87971, 182623, 253874,
    65903, 132987, 240297, 91945, 98856, 250271, 251963, 148434, 176620, 125504, 207251, 95684,
    254589, 5999, 231054, 254594, 170206, 172896, 231066, 254617, 229699, 200874, 175014, 56248,
    254634, 139829, 15496, 56285, 254649, 254668, 139861, 15526, 254672, 43256, 216635, 176740,
    27991, 24295, 254692, 143319, 254711, 66649, 176837, 254721, 56688, 201047, 15870, 229892,
    126020, 241075, 130710, 66826, 254747, 148550, 254759, 254773, 120928, 192286, 215297, 254792,
    180821, 254803, 254823, 193096, 218353, 254846, 254863, 37996, 254872, 239633, 254882, 252288,
    148772, 254904, 254912, 148831, 254939, 136408, 67076, 113452, 254953, 254960, 133697, 148992,
    140508, 130454, 133766, 254986, 254998, 121021, 16226, 34702, 126386, 226440, 252920, 117646,
    140556, 94947, 241210, 252931, 252950, 113597, 128610, 117685, 255020, 239689, 92957, 56922,
    255037, 161050, 255045, 229923, 173156, 241116, 238660, 174459, 244670, 255071, 255080,
    255089, 168253, 255106, 57029, 95006, 231622, 235918, 189499, 255135, 16657, 220793, 49194,
    255146, 255155, 255170, 138064, 255190, 142654, 89589, 255201, 153380, 187559, 255224, 165619,
    233982, 28194, 255240, 89745, 177516, 215602, 255262, 17012, 255264, 255294, 206484, 245062,
    130222, 206895, 255304, 255326, 255342, 149374, 255352, 255364, 241227, 239756, 127016,
    255377, 247292, 255398, 173242, 44505, 255418, 156617, 179857, 255431, 255447, 255467, 17497,
    255487, 255502, 255508, 255528, 255542, 227076, 227102, 149739, 255560, 255570, 74073, 17606,
    255587, 255615, 243364, 253038, 127124, 255617, 255647, 255663, 44698, 24795, 177813, 255664,
    177884, 135742, 255686, 255704, 255727, 175076, 134793, 240009, 8057, 255743, 90314, 17958,
    58099, 255752, 255763, 187986, 118857, 255789, 255804, 227298, 103837, 106714, 127340, 239770,
    251451, 245766, 207274, 99399, 255821, 50680, 188881, 45052, 149983, 255839, 239107, 106926,
    188166, 255846, 255868, 255874, 50704, 227548, 101378, 255896, 150095, 45144, 255915, 38599,
    241160, 216087, 213326, 115391, 210752, 118015, 19108, 239857, 244337, 255933, 45318, 99754,
    35458, 239880, 241185, 183390, 19405, 156162, 189668, 192515, 210830, 253160, 255939, 25056,
    178638, 150368, 227892, 162826, 185319, 255954, 173571, 156209, 150459, 227955, 188906, 74427,
    19765, 255970, 248080, 253201, 255993, 256014, 231404, 251870, 190543, 256024]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26, 38701, 47941, 28282, 49892, 28288, 47092, 115805, 35173, 25433, 76687, 28398, 49466, 20304,
    32269, 228174, 32668, 76640, 35545, 102549, 154533, 25336, 20299, 50748, 75810, 28305, 123725,
    240413, 20237, 45756, 25452, 70180, 49488, 399, 26312, 256041, 8907, 59659, 27362, 734, 562,
    28551, 28469, 185040, 50917, 150926, 59950, 228188, 48044, 1537, 198815, 156673, 9534, 92482,
    70879, 142680, 91495, 9995, 21502, 26033, 213347, 165499, 131115, 8953, 154815, 21564, 165477,
    222177, 219256, 39728, 39760, 1001, 52360, 9226, 21364, 82953, 48514, 253529, 76884, 930,
    39643, 36564, 108894, 52372, 184094, 71101, 223834, 94467, 190993, 206361, 102881, 33195,
    110359, 198653, 1014, 217666, 100735, 52407, 145381, 46198, 203371, 103074, 9151, 218179,
    168346, 36488, 39628, 75183, 151832, 131386, 83027, 191202, 71976, 29304, 236610, 193704,
    80785, 29916, 192735, 109958, 93353, 93363, 39790, 82857, 52870, 9188, 71718, 46254, 198888,
    199142, 22233, 191182, 192791, 129899, 118342, 246064, 216883, 37233, 29014, 23090, 147510,
    100578, 48151, 248165, 93756, 217965, 12299, 203627, 111640, 26819, 96554, 112352, 256062,
    158649, 143584, 152323, 62518, 81085, 235751, 194359, 199352, 75567, 32545, 223459, 183767,
    81159, 208350, 185529, 97616, 100699, 55559, 224986, 54145, 61843, 245997, 21358, 203340,
    52849, 1343, 203502, 52633, 28875, 29113, 249273, 100473, 26439, 102039, 218697, 29462,
    181939, 110601, 146039, 61282, 95222, 110867, 41204, 158498, 196403, 230986, 122396, 206779,
    206626, 151498, 32836, 108840, 10214, 96150, 184347, 181935, 214300, 105124, 155010, 116651,
    86954, 40274, 248378, 204872, 103395, 214379, 168509, 163710, 246260, 214504, 151626, 122158,
    22716, 23571, 30542, 139005, 117376, 108020, 83263, 26921, 128449, 242080, 253747, 248335,
    12562, 131765, 152581, 156490, 231022, 152723, 131791, 256076, 248921, 206819, 256082, 144361,
    176262, 238139, 256104, 209087, 256120, 249459, 256134, 174117, 250169, 164379, 242574,
    256154, 200546, 248937, 176475, 256165, 5791, 159990, 33069, 190110, 233210, 101199, 6804,
    50491, 256176, 143552, 73658, 43730, 24504, 93237, 114287, 211594, 149224, 256205, 161613,
    128689, 7656, 239732, 114628, 256212, 256225, 234153, 164956, 161823, 31312, 167892, 69102,
    99538, 178342, 69275, 162660, 251618, 230185, 227754, 256250, 256271, 19381, 210845, 150209,
    162787, 256272, 249160]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [51547, 69886, 25273, 27249, 35518, 47614, 299, 25934, 115820, 92310, 103, 32348, 74799, 27694,
    29146, 25490, 45773, 71085, 1158, 85405, 154586, 111895, 198486, 36605, 96062, 241426, 91441,
    62659, 253554, 46427, 33952, 246173, 256300, 204193, 245979, 60023, 247962, 93543, 207165,
    108902, 10820, 248664, 248341, 100511, 240213, 214285, 122496, 129850, 85673, 29057, 219505,
    232303, 131748, 40382, 253835, 253850, 97658, 93529, 4566, 147394, 224713, 176405, 225702,
    87852, 184677, 198133, 225771, 154218, 246592, 5948, 82346, 222092, 256319, 256327, 171084,
    249127, 247714, 251811, 19854, 256347, 35835]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [69886, 27249, 207110, 27240, 25460, 108563, 35518, 204293, 48297, 8252, 92310, 8704, 153986,
    104130, 8447, 47120, 32766, 20477, 115820, 8939, 25518, 198486, 115837, 20428, 50811, 163264,
    71670, 79949, 85405, 68, 153968, 26403, 157581, 104555, 138209, 145538, 27694, 52521, 248341,
    122496, 30069, 147589, 188510, 83275, 62659, 253554, 248415, 172629, 4566, 168024, 144396,
    60031, 47726, 70897, 71085, 1160, 21288, 36648, 240179, 224216, 91211, 145944, 207165, 137133,
    53306, 163328, 85738, 214287, 129850, 39944, 72663, 29044, 112405, 143100, 120580, 62752,
    63520, 147303, 188522, 33952, 193866, 23848, 256364, 225702, 198133, 246592, 256371, 82583,
    226393, 121096, 256389, 256415, 256419, 24773, 171084, 247714, 45383, 150407, 251776, 251804,
    256438, 100121, 247930]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [69886, 49425, 207110, 25460, 8252, 204293, 103, 198516, 108563, 358, 8447, 153986, 47614,
    33226, 32766, 51839, 85191, 68, 51728, 198482, 28763, 144396, 8939, 184051, 9514, 79949,
    20428, 71668, 36605, 224216, 26403, 153968, 45804, 163264, 27698, 240179, 123796, 80539,
    104555, 142533, 116485, 184064, 147588, 96659, 188510, 62659, 111895, 147268, 46475, 4566,
    95254, 60023, 138209, 47726, 91304, 145538, 52521, 96062, 145563, 102395, 157581, 91211,
    39919, 137133, 2006, 163328, 199158, 122496, 30069, 39944, 214517, 175554, 5049, 154112,
    112405, 63520, 111942, 112638, 109493, 256300, 22921, 190631, 169193, 62969, 193866, 256457,
    23848, 256479, 87852, 198133, 91896, 98775, 126080, 256489, 82583, 253324, 241141, 256500,
    49748, 247714, 244742, 256525, 247930]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [49425, 207110, 27249, 27240, 25460, 224017, 79182, 192612, 103, 204097, 45712, 204293, 33226,
    47614, 198516, 8447, 85191, 68, 51732, 184051, 45773, 163264, 131080, 25490, 299, 9514, 71668,
    192707, 27692, 32303, 45811, 91304, 1158, 36605, 27698, 28757, 26403, 235694, 224130, 45804,
    95254, 91335, 96062, 145563, 123796, 154586, 39919, 10820, 101819, 111591, 96536, 111895,
    59181, 21204, 247962, 9159, 80539, 137133, 22306, 53246, 180630, 214285, 146101, 54424,
    256532, 94530, 40120, 3550, 29044, 22592, 53923, 236792, 143824, 23489, 143852, 249187,
    143646, 239452, 191402, 96659, 100984, 154112, 111876, 96724, 111942, 256300, 204193, 190631,
    169193, 200272, 256546, 147792, 87852, 184677, 126080, 256572, 256579, 88648, 155716, 144037,
    201635, 7541, 114451, 223284, 130233, 247617, 248050, 178251, 244742, 256602, 247930]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [69886, 240040, 20116, 207110, 115805, 35173, 25433, 47092, 25460, 68, 25336, 184429, 49466,
    48297, 109792, 108563, 154036, 348, 25783, 192668, 8252, 144396, 168024, 198482, 25518, 26312,
    95178, 50748, 28305, 51839, 153968, 115837, 80414, 70536, 20428, 70125, 76640, 104130, 32766,
    399, 118929, 25452, 8447, 50811, 153986, 47120, 245798, 223815, 190753, 157596, 224216,
    157581, 8704, 157512, 142810, 150873, 59659, 185040, 720, 85462, 39732, 70269, 59181, 135309,
    76099, 145538, 28763, 85405, 36522, 93353, 930, 219256, 39719, 9534, 60394, 39628, 26403,
    165477, 222177, 213347, 145381, 47726, 8939, 21252, 116134, 21564, 190993, 228188, 52407,
    1160, 96039, 103074, 21288, 39643, 231980, 79949, 4780, 155073, 49558, 131115, 52521, 9995,
    151350, 35308, 91226, 146039, 131237, 239414, 61446, 213133, 213139, 158649, 147588, 112384,
    236614, 62659, 80007, 183767, 46475, 60023, 21364, 92815, 163264, 52849, 1537, 1343, 27698,
    39790, 36648, 218187, 28873, 91211, 104555, 71718, 108902, 46284, 26439, 137133, 22233,
    141492, 131396, 192791, 95306, 129941, 256610, 80852, 205027, 61412, 3434, 152051, 71383,
    152070, 199195, 39944, 229538, 249288, 71976, 166728, 122546, 217535, 102918, 36970, 141603,
    108983, 63393, 253385, 75567, 246136, 252745, 35743, 175730, 63520, 147268, 27629, 37719,
    40359, 93258, 112638, 147303, 105380, 96759, 95384, 72328, 55559, 4566, 22921, 232362, 48725,
    1014, 21358, 110305, 240179, 75183, 84913, 249273, 237581, 198888, 199142, 2006, 83452, 91423,
    10917, 50176, 204990, 136300, 252753, 21862, 163328, 85738, 95222, 158498, 92758, 196403,
    197056, 246048, 94625, 122496, 30069, 172271, 206760, 216384, 145784, 136308, 26604, 29014,
    32836, 45850, 87214, 41639, 116487, 184064, 214300, 13072, 54690, 199802, 256626, 29729,
    54734, 232233, 22716, 46386, 107993, 83275, 112405, 248335, 120580, 62752, 193704, 246145,
    29916, 143509, 219702, 172629, 152613, 232182, 241278, 55456, 147705, 207211, 111998, 51061,
    190631, 208248, 3040, 41137, 175845, 218274, 256647, 236814, 256663, 191505, 199889, 239522,
    239541, 256679, 64283, 256702, 132651, 193866, 194617, 256707, 152902, 5644, 236303, 65440,
    249459, 198133, 65516, 106294, 73329, 169917, 252801, 256132, 174117, 250169, 164379, 200546,
    252851, 91896, 154226, 65818, 246592, 256722, 256745, 133209, 135895, 15575, 195038, 51505,
    217758, 256752, 241103, 187196, 245844, 177284, 82583, 250815, 253324, 191083, 164676, 226393,
    256779, 170664, 7048, 256786, 43960, 16441, 117709, 252698, 67458, 182715, 240783, 241141,
    126959, 81623, 256802, 161749, 256415, 256225, 256419, 24781, 114872, 134685, 68413, 251325,
    68443, 177940, 135756, 251346, 251367, 90281, 50642, 256825, 253083, 17907, 162660, 24947,
    253440, 251618, 247714, 156180, 180154, 253168, 150396, 150407, 244742, 253186, 251776,
    188243, 251804]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [26, 217017, 47941, 49892, 76687, 51557, 20304, 28398, 32668, 45756, 32269, 74571, 92310,
    123725, 92321, 145210, 154533, 74662, 70879, 75122, 25735, 20636, 45812, 154815, 248415,
    33195, 110359, 50887, 27402, 71670, 93363, 52633, 8953, 168346, 206361, 46254, 41631, 191182,
    47655, 12609, 1001, 52360, 138209, 9226, 109958, 71085, 217202, 141239, 35902, 203371, 91495,
    82857, 101758, 61215, 248266, 110601, 53306, 110867, 129899, 37233, 23090, 189928, 181935,
    163514, 120097, 173877, 30229, 82013, 151626, 47795, 218129, 154112, 143100, 32545, 80785,
    249844, 33952, 256104, 225702, 174151, 6804, 143552, 120990, 68169, 256214, 121921, 162787,
    202983, 256836]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8174, 217017, 47941, 69893, 49892, 74517, 58975, 74605, 20326, 47606, 51557, 8476, 48, 215,
    35147, 165451, 51622, 143023, 192612, 51805, 168010, 35206, 59037, 20953, 45756, 74571,
    115907, 217093, 145210, 92310, 20997, 173477, 36373, 185648, 74810, 217487, 154533, 25420,
    45812, 27402, 116331, 35250, 35902, 52419, 241235, 203411, 30563, 12609, 224150, 71670,
    230682, 71085, 141239, 92492, 75122, 46254, 236099, 61215, 29462, 144638, 110601, 110867,
    214287, 116911, 120483, 163514, 116278, 120097, 181706, 82013, 231491, 251912, 13143, 13165,
    185882, 194359, 157003, 143100, 23619, 105365, 172596, 156521, 27935, 249844, 86086, 130031,
    252545, 233036, 218324, 253412, 176668, 66998, 155703, 95760, 253429, 154278, 256858, 202812,
    183328, 243799, 19409]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26, 74517, 58975, 48, 76687, 192612, 47606, 79840, 51557, 48044, 32668, 20326, 74571, 25521,
    51728, 115907, 358, 69994, 123725, 168010, 20636, 165451, 143023, 173477, 59673, 165435,
    185648, 102395, 70996, 21502, 9087, 8836, 45812, 35250, 52715, 59587, 80539, 20237, 74810,
    116331, 230682, 50917, 76131, 52419, 241235, 229260, 256874, 236099, 61215, 144638, 50220,
    95323, 168184, 72997, 12859, 217683, 214252, 224150, 9514, 151136, 71670, 93363, 165499,
    75071, 8953, 94467, 82857, 39919, 101758, 142533, 223604, 85713, 129899, 116911, 120483,
    86856, 116276, 116505, 120097, 181706, 47795, 208214, 194359, 111753, 154112, 30563, 40948,
    32545, 23619, 27935, 96730, 81159, 62922, 62969, 256889, 256897, 256915, 233036, 209218,
    106472, 233210, 88087, 179671, 228579, 165633, 165675, 89968, 256858, 253021, 202812, 256836,
    193954, 256937, 99929]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26, 49425, 49892, 28282, 58975, 76687, 48, 92310, 20304, 184051, 32668, 47606, 48044, 20326,
    27362, 358, 45756, 123725, 59673, 165435, 70996, 51728, 26033, 25735, 142680, 115907, 8836,
    70879, 36605, 154533, 20237, 150911, 74810, 110359, 52715, 93363, 50917, 59587, 52633, 237029,
    154815, 21502, 46254, 151832, 50220, 163982, 194359, 111753, 192735, 36564, 1001, 52360, 9514,
    151136, 71668, 92482, 8953, 9151, 168346, 82857, 39919, 142533, 131386, 29462, 110601, 110867,
    129899, 116408, 130557, 120483, 10214, 229558, 116278, 173877, 151626, 188510, 154112, 128449,
    32545, 23619, 228439, 80785, 156521, 256951, 102165, 27642, 217683, 62969, 256965, 256980,
    106472, 233210, 239732, 165675, 99929]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 81891, 240040, 20116, 207110, 35173, 48, 115805, 25437, 25460, 58975, 68, 51776, 234883,
    20304, 35545, 49466, 25521, 154036, 358, 348, 192612, 20326, 123725, 240413, 25336, 8252,
    50748, 230851, 35918, 51839, 48044, 8447, 115907, 26033, 51728, 20714, 224050, 144396, 70125,
    31895, 206333, 80414, 76640, 70089, 32766, 450, 32668, 39467, 165435, 168024, 93017, 184439,
    175165, 20428, 76717, 135309, 82682, 192668, 118929, 9534, 59950, 156681, 240053, 734, 129810,
    47726, 142680, 21288, 188972, 52237, 85150, 109858, 52715, 80471, 77021, 79949, 168272, 35634,
    131115, 28873, 80539, 60065, 116099, 36522, 8836, 93353, 237029, 21564, 231980, 9514, 50020,
    145381, 21364, 145538, 50917, 59587, 9151, 218187, 94467, 110111, 138209, 198771, 165499,
    36605, 96039, 8953, 190993, 39643, 9995, 229260, 236099, 137133, 91226, 131386, 4818, 116408,
    239414, 55175, 224763, 105194, 203627, 152349, 112384, 169161, 74810, 45804, 163264, 71668,
    230682, 93363, 8939, 1537, 27698, 110305, 85453, 52521, 168346, 240179, 82857, 39919, 124160,
    75183, 109567, 46284, 167289, 223604, 91423, 77859, 230422, 199465, 129899, 30069, 229538,
    120491, 229558, 116276, 128339, 71976, 230888, 22532, 197633, 111564, 54010, 82309, 3958,
    239427, 63866, 204872, 81026, 147114, 13452, 168184, 96669, 225069, 194359, 55559, 4533, 4574,
    22921, 190631, 217683, 224130, 100735, 25947, 49558, 151136, 76103, 1307, 21252, 39692, 39790,
    39605, 109983, 237581, 83146, 35308, 60927, 74902, 95306, 129704, 136300, 129941, 83503,
    85713, 95222, 29207, 128405, 110638, 2169, 130557, 122496, 146101, 207851, 172271, 2256,
    61066, 110772, 29014, 50220, 237534, 95323, 87214, 41639, 184064, 154980, 217295, 11891,
    124282, 54690, 34155, 169328, 173998, 54811, 118755, 234960, 175647, 232233, 36970, 83610,
    22576, 21955, 53927, 55195, 232439, 236792, 120742, 4021, 191365, 62418, 56000, 54079, 143632,
    237666, 257006, 22716, 23571, 253385, 2892, 240586, 152455, 4428, 95386, 51061, 81175, 224685,
    2972, 208248, 169193, 62969, 175841, 257022, 236810, 237845, 257028, 81243, 257055, 240595,
    239522, 239541, 125062, 214629, 257061, 256677, 159027, 179400, 238045, 155423, 225469,
    238078, 193866, 257080, 225568, 198124, 23848, 240641, 65819, 170041, 106472, 233210, 144814,
    257101, 141971, 257111, 241060, 195038, 51112, 241103, 257128, 118405, 257151, 170664, 149096,
    239676, 117709, 240783, 251009, 215438, 44125, 149214, 89695, 257164, 233996, 123535, 241141,
    44350, 239732, 81623, 165675, 134675, 50642, 128866, 27155, 34941, 251572, 24947]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 28282, 38701, 28305, 47092, 8548, 69994, 115837, 228188, 26312, 562, 211162, 123798,
    154535, 153968, 8907, 28551, 31822, 240080, 154815, 36488, 12304, 122158, 208214, 77704,
    27642, 25452, 36564, 92815, 71101, 103074, 29113, 193252, 108902, 141333, 249784, 151832,
    198888, 61282, 110867, 224303, 122313, 110542, 182093, 39944, 147510, 22592, 248165, 93756,
    218011, 158612, 111644, 257170, 151626, 107993, 83263, 55540, 87132, 257190, 3040, 164251,
    256082, 256457, 257209, 257223, 126080, 257242, 257254, 149318, 165633, 253083, 257276, 90761,
    253440, 234601]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69886, 26, 74517, 28305, 8548, 79840, 69994, 50811, 70536, 20636, 115837, 74571, 165451, 48297,
    25518, 153968, 32791, 28792, 208214, 25452, 155073, 92815, 145533, 241235, 141333, 39944,
    1883, 146992, 107993, 257281, 22936, 257190, 256457, 5644, 257223, 230592, 126959, 165633,
    257303, 256825, 253083, 253440, 234601]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [28282, 74517, 8147, 28305, 213924, 115837, 115930, 79840, 74571, 69992, 92317, 20945, 8548,
    45756, 95843, 165451, 50771, 562, 76762, 173477, 74605, 1058, 123798, 93308, 8795, 130371,
    240080, 224150, 9241, 32791, 137068, 36132, 21448, 10901, 39944, 1883, 146992, 208214, 116226,
    91304, 52849, 70798, 91337, 193252, 241235, 257325, 108902, 249784, 83452, 151244, 224303,
    116911, 71383, 119001, 11284, 54734, 13136, 143824, 111644, 105289, 77704, 257281, 55540,
    22936, 257190, 241011, 257331, 257358, 256082, 256457, 257209, 257223, 240516, 238400, 192225,
    126080, 144940, 257254, 149314, 165633, 217654, 257375, 253440]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26, 28282, 38701, 8147, 32266, 27333, 28288, 45712, 69994, 115930, 8548, 203163, 45756, 50771,
    36132, 28551, 31822, 36488, 76762, 29113, 257325, 92317, 240080, 151327, 9159, 154815, 1883,
    194321, 208214, 77704, 152489, 25452, 130371, 36564, 224158, 145370, 102660, 71100, 91335,
    123798, 151832, 198888, 10901, 122313, 231276, 147510, 11284, 22592, 206134, 111640, 257170,
    55396, 151626, 27642, 172882, 126080, 257377, 257242, 257392, 257254, 257419, 149318, 165633,
    17677, 84727]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 26, 49892, 207110, 28282, 28288, 115805, 25437, 25460, 49466, 20304, 79182, 35545, 45712,
    358, 27333, 203163, 68, 123725, 32668, 192612, 450, 33226, 20237, 20550, 25452, 27387, 45756,
    70089, 8447, 27433, 20428, 39467, 32879, 198516, 8795, 165435, 28551, 48044, 26033, 156673,
    235694, 31822, 154815, 9226, 228188, 8836, 50917, 192707, 36605, 77021, 116099, 51732, 138209,
    142680, 9159, 188972, 21288, 237029, 168346, 94471, 1077, 237476, 60065, 39643, 79949, 93363,
    91335, 8953, 240179, 36488, 145563, 82857, 29113, 123798, 137068, 31965, 21076, 165499, 96062,
    1204, 239361, 52268, 39760, 23489, 1014, 9534, 52935, 27698, 143758, 52633, 9151, 21014, 9995,
    84936, 116485, 229558, 54665, 206134, 143852, 158612, 224892, 144573, 225069, 194359, 111191,
    152751, 36564, 224130, 95254, 108894, 52360, 9514, 70879, 71668, 1462, 223834, 39605, 103074,
    85354, 85453, 48514, 21422, 109983, 80539, 142533, 137133, 198888, 22233, 35308, 60927, 10901,
    172189, 129704, 110601, 199465, 146039, 61282, 203529, 110867, 128289, 10388, 146101, 46293,
    29014, 217295, 22592, 192895, 53927, 111591, 33860, 203627, 147114, 194429, 111640, 168509,
    199294, 51168, 239452, 2837, 37602, 77704, 163982, 96659, 236610, 104840, 246322, 27642,
    190631, 83957, 192735, 110359, 45804, 48725, 100735, 91304, 203502, 151327, 21685, 72390,
    72407, 10816, 109567, 151350, 151832, 181939, 3225, 116824, 239922, 83503, 129899, 196999,
    82439, 156924, 206739, 110638, 230986, 257424, 2169, 224303, 122089, 122313, 94530, 219356,
    37233, 154713, 229538, 3550, 120491, 147510, 26666, 102789, 10214, 131448, 181935, 128339,
    86954, 48143, 217965, 41429, 236792, 143824, 96536, 55366, 257170, 62418, 55396, 56000,
    151626, 23571, 30542, 168405, 191402, 253385, 2892, 82045, 240586, 231022, 87132, 4533,
    224986, 29979, 216379, 169193, 179400, 164251, 147792, 152812, 238078, 98309, 257453, 249567,
    257080, 225576, 225587, 209087, 257458, 170041, 15150, 257474, 225871, 172882, 144814, 207056,
    51306, 176806, 236729, 239976, 257493, 126080, 257242, 257517, 239654, 155594, 257396, 257254,
    7461, 201635, 257521, 89695, 114451, 149318, 234000, 239732, 134685, 190960, 24807, 257548,
    162517, 257555, 178251, 230636, 230151, 230655, 99538, 134995, 240022, 241308, 234601, 227754,
    162991, 256602, 247930]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [203126, 38701, 27240, 27249, 224017, 102549, 204097, 203169, 8254, 32303, 103, 76640, 31894,
    240413, 70180, 35173, 25490, 734, 116211, 145381, 29429, 198813, 190993, 173706, 231291,
    199352, 5152, 32679, 45811, 110307, 224192, 246260, 25336, 21204, 33195, 213347, 184094,
    109958, 102660, 46198, 52849, 71101, 1537, 27692, 39790, 92482, 191182, 192749, 136300,
    252753, 53246, 120688, 257576, 40120, 71976, 101819, 63295, 194321, 224818, 152385, 81085,
    130602, 5107, 158836, 159344, 248921, 257597, 256572, 7541, 89738]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [38701, 48, 224017, 8252, 102549, 76640, 204097, 50748, 240413, 20714, 175165, 168024, 32766,
    39419, 224050, 35173, 734, 145381, 59950, 51839, 52715, 163264, 190993, 229260, 116276, 74810,
    184094, 52849, 1537, 131115, 218187, 4818, 30069, 23090, 71976, 197633, 204872, 246260,
    122158, 22921, 25336, 36522, 213347, 50020, 109958, 102660, 71101, 1343, 39790, 92482, 21564,
    76884, 75183, 167289, 136300, 95222, 110772, 37317, 184064, 154980, 214300, 21955, 40274,
    93756, 191283, 4000, 103395, 214379, 191365, 46364, 4110, 54079, 108020, 62969, 248921,
    256082, 257613, 7541, 257164, 50642, 257276, 150640]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38701, 240040, 234883, 48, 198458, 8147, 224017, 8252, 8548, 50748, 76640, 51776, 204097,
    175165, 25521, 76748, 240413, 20326, 224050, 217028, 31895, 32766, 131081, 35173, 183658, 526,
    52715, 229260, 59950, 152349, 25336, 206333, 734, 74810, 131115, 38876, 76762, 4818, 30069,
    1883, 116276, 197633, 204872, 194321, 22921, 165451, 168024, 230865, 36522, 50020, 145370,
    102660, 71101, 110307, 39790, 45977, 21564, 190993, 74902, 136300, 110681, 110772, 231276,
    257625, 184064, 154980, 71976, 105156, 103395, 152385, 62969, 159344, 257646, 165633, 165675,
    84727]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [51547, 32208, 203126, 8098, 27249, 204097, 203169, 224017, 39264, 32364, 76640, 76748, 32303,
    526, 103, 25490, 48, 70111, 76717, 173706, 231291, 5152, 198458, 32679, 29429, 145370, 76762,
    224188, 224050, 92317, 116215, 45811, 198813, 110307, 197077, 53232, 85742, 53330, 184064,
    105156, 77615, 158836, 159344, 6491, 209545, 227248]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [26, 28280, 27249, 8134, 49892, 27240, 27323, 103, 145126, 32303, 228174, 79182, 154533, 20304,
    102549, 204097, 203169, 20381, 25490, 35919, 27433, 93276, 27443, 51770, 228188, 25911, 45712,
    47614, 31894, 8514, 20237, 738, 70180, 35206, 48365, 136645, 115986, 31822, 32364, 76827,
    138156, 691, 28522, 193427, 32348, 248630, 47980, 79629, 138140, 75986, 154815, 96062, 29429,
    50917, 198813, 116811, 29113, 60345, 104171, 216256, 9207, 192735, 33195, 46198, 156826,
    235875, 247962, 1388, 203502, 131122, 48514, 48539, 173691, 244424, 110271, 198734, 203340,
    80262, 9526, 9003, 1181, 27698, 223834, 47347, 145563, 77146, 48583, 141284, 154586, 39760,
    137054, 9188, 60149, 110325, 166488, 48106, 231291, 94471, 129318, 905, 207128, 145596,
    109345, 1001, 198653, 1014, 217666, 109983, 203393, 79927, 92426, 110044, 235539, 60108,
    52675, 45811, 249180, 38774, 123796, 257648, 224192, 52671, 1045, 25862, 1576, 151350, 137133,
    192749, 129965, 122396, 53508, 131554, 129861, 207413, 110909, 185128, 154713, 182107, 110829,
    95276, 10820, 49987, 77421, 199142, 242124, 216883, 32516, 151472, 237596, 94530, 174909,
    206626, 116440, 129850, 218553, 40120, 244448, 29265, 199201, 131448, 156782, 191202, 47367,
    91441, 193329, 124400, 166097, 217965, 163691, 96536, 203627, 217185, 46427, 80785, 199367,
    154206, 256300, 204193, 22196, 124160, 94199, 22966, 235718, 257668, 53213, 252753, 248681,
    151962, 180630, 85738, 135399, 213112, 151431, 224536, 83504, 75299, 230446, 123940, 230986,
    40100, 85673, 217265, 22404, 230994, 147508, 26666, 22423, 166677, 35698, 96150, 228407,
    228338, 29057, 241426, 257684, 197088, 123436, 217985, 102881, 131641, 2599, 94246, 237716,
    54958, 34228, 72753, 188490, 107820, 249383, 216446, 244017, 101819, 225009, 48687, 203609,
    131903, 143852, 102432, 26808, 249187, 55396, 229424, 129021, 61634, 12409, 81085, 30542,
    175554, 100984, 175389, 63479, 175802, 252745, 33004, 63961, 80029, 97557, 183767, 111942,
    203445, 249600, 248756, 147342, 155362, 257702, 83957, 248664, 22269, 120377, 175275, 146039,
    61282, 242030, 33638, 257716, 144105, 138328, 38967, 194247, 45851, 169003, 253988, 72663,
    131588, 29628, 254000, 86029, 93126, 180296, 175457, 32953, 83673, 101784, 169097, 216906,
    248717, 224750, 48143, 236792, 48979, 47519, 26819, 168509, 83211, 151626, 12390, 138712,
    239452, 50266, 33919, 152435, 46386, 236610, 132077, 111732, 225079, 130602, 248747, 199677,
    257738, 40978, 207468, 156531, 102165, 96724, 199716, 146505, 131765, 104901, 132006, 48712,
    61813, 246307, 216919, 231022, 142562, 13604, 246322, 216379, 224685, 158836, 155057, 122668,
    83968, 61843, 11644, 110466, 191308, 203529, 254048, 2142, 168168, 129111, 3383, 248785,
    146196, 62182, 120559, 204839, 4880, 199656, 86545, 124376, 86954, 167327, 47787, 257749,
    82045, 5049, 117401, 111785, 256951, 22038, 124533, 40382, 29934, 218575, 207015, 77751,
    206815, 152723, 216505, 235131, 231035, 182373, 248878, 257769, 257786, 231371, 82124, 41933,
    169714, 41938, 242341, 239561, 87753, 239579, 257795, 257818, 236654, 257835, 98155, 190647,
    64607, 248898, 225413, 257846, 204361, 51249, 249521, 257863, 236448, 256556, 248921, 203686,
    257886, 249538, 159477, 249567, 190056, 257888, 225587, 14787, 109683, 143904, 98564, 257904,
    65418, 148166, 249459, 87852, 254390, 233004, 257935, 257950, 254448, 257967, 225771, 257974,
    242574, 256154, 248937, 172806, 93936, 257993, 159888, 176488, 258013, 132948, 106443]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [159988, 65943, 233191, 174207, 258022, 251967, 254589, 101199, 225881, 125553, 194967, 43258,
    258036, 176762, 122768, 176776, 212328, 258060, 137649, 258070, 51306, 78524, 66649, 43370,
    249577, 254721, 209545, 193031, 258084, 196954, 43468, 258104, 258119, 192272, 177215, 43527,
    258133, 43563, 155594, 238473, 258156, 198282, 258163, 66946, 258189, 250669, 258196, 92055,
    67064, 258223, 256489, 256176, 254953, 235646, 155734, 258224, 254986, 246966, 233669, 246984,
    89189, 231638, 258244, 89323, 233871, 231225, 258261, 114111, 16804, 67872, 258281, 89398,
    217001, 258296, 7375, 209959, 161552, 226883, 114170, 231247, 231250, 114194, 258318, 57477,
    258326, 144037, 201655, 121085, 126801, 255146, 258339, 114303, 134287, 7541, 161613, 258352,
    258374, 89695, 89738, 128689, 39058, 122910, 258388, 226981, 189584, 149414, 17185, 207762,
    126965, 258404, 258426, 256212, 44512, 256225, 256319, 255508, 247383, 247401, 255542, 256327,
    161823, 227110, 228912, 114819, 258446, 258448, 258474, 258495, 134708, 258503, 156028,
    161907, 235676, 258516, 258532, 130310, 240009, 68824, 258553, 229064, 190344, 258567, 258589,
    231147, 258600, 258609, 258631, 44966, 78908, 178251, 78916, 69147, 230151, 153715, 58603,
    150127, 258655, 99538, 216792, 162597, 134995, 240022, 69229, 178638, 258656, 258680, 227872,
    249678, 183429, 258697, 180185, 245423, 46952, 227928, 258705, 234763, 196267, 153879, 19765,
    115625, 253201, 28262, 38685, 47010, 241665, 211085, 256602, 249160, 128202, 128216, 100206,
    35835]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [69881, 20088, 51547, 94135, 47941, 25273, 28398, 92703, 28288, 76687, 39169, 203192, 154023,
    36550, 247936, 51606, 8495, 168715, 32878, 136061, 48370, 59184, 52131, 8291, 27362, 8867,
    299, 248209, 49484, 59410, 25837, 75843, 51840, 228872, 100220, 48044, 385, 156435, 203363,
    70695, 45976, 9088, 100600, 100617, 120350, 193750, 81155, 156488, 91713, 82916, 91321, 59681,
    151184, 77128, 52772, 242015, 96366, 107616, 120518, 48862, 91690, 193704, 246145, 112613,
    203456, 5152, 224713, 249719, 55711, 21204, 21336, 116215, 154783, 96251, 154798, 48458,
    52935, 21166, 143758, 123882, 92492, 91495, 74743, 1374, 151797, 207165, 258724, 131352,
    157682, 46271, 40388, 258736, 258765, 168372, 102039, 1963, 248341, 190609, 191182, 10106,
    175409, 246072, 224303, 136080, 46042, 189313, 199070, 258772, 11187, 23127, 79385, 94654,
    204188, 49606, 246249, 10164, 82298, 27828, 131485, 146947, 128339, 184460, 242080, 158795,
    151688, 136364, 41789, 246173, 93529, 13640, 4587, 55608, 112680, 179336, 180315, 199401,
    203672, 122059, 118394, 4734, 228454, 225702, 179529, 246575, 196572, 142418, 148396, 246617,
    133161, 249652, 173218, 149680, 45357, 258795, 210845, 204055, 202983, 127986, 221519, 228809,
    228046, 157475, 258810, 249685]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [49430, 58931, 8098, 203152, 45684, 184927, 258821, 203213, 193246, 154334, 75912, 28743,
    224216, 48333, 8541, 36565, 28677, 9226, 26345, 1493, 76854, 102384, 26097, 9248, 60895,
    35981, 10718, 60667, 158124, 23703, 169824, 258847, 104103]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [49430, 25568, 203152, 69980, 32269, 185042, 26033, 203213, 59279, 75912, 224017, 48333, 36488,
    76954, 85473, 9248, 39728, 36565, 21358, 52372, 9226, 93363, 1343, 39790, 168346, 21538,
    82857, 76854, 102384, 112434, 158124, 97578, 185529, 33952, 100699, 248566, 55690, 152751,
    164408, 247816, 178737]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [58931, 49488, 25509, 223955, 47701, 185042, 32269, 185609, 48333, 59279, 32679, 224017, 26033,
    36564, 59733, 36488, 76954, 222185, 39728, 246298, 97578, 123743, 104145, 224130, 52360,
    70879, 100735, 213347, 9230, 1343, 76131, 82857, 9248, 228221, 198878, 3137, 100643, 100504,
    2169, 85824, 189229, 185112, 235039, 23143, 112434, 223459, 100699, 101011, 23703, 169824,
    159669, 258861, 218858, 222092, 89955, 247814]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [49430, 58931, 203152, 25509, 47701, 82191, 223955, 75912, 193246, 203213, 154334, 185609,
    224017, 32679, 26033, 28743, 39728, 29149, 8541, 59279, 104145, 36564, 28677, 9230, 60372,
    96207, 59733, 1493, 76854, 9248, 32474, 224320, 35981, 53088, 97578, 100699, 23703, 169824,
    250209, 207660]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [25273, 28288, 47941, 25433, 28398, 32269, 76687, 123725, 203151, 8291, 32878, 48370, 123596,
    165417, 49488, 76724, 69980, 39217, 32668, 48333, 299, 95805, 59659, 237443, 115878, 95895,
    141191, 25452, 33302, 21548, 185040, 26033, 28551, 8867, 75033, 28469, 82857, 218202, 77128,
    27362, 156673, 39790, 21204, 36564, 52849, 203371, 151327, 1600, 76954, 91190, 180806, 45756,
    213347, 1545, 92482, 102682, 59946, 198524, 48044, 51840, 110359, 21358, 70889, 1204, 76995,
    77011, 120346, 75843, 70879, 100735, 1158, 168346, 28757, 52246, 39728, 385, 96251, 184094,
    9226, 1343, 1623, 138164, 224175, 76884, 77163, 241849, 28914, 47259, 100643, 245979, 165499,
    173774, 36488, 116362, 85473, 9248, 39643, 131080, 151797, 207170, 191182, 151498, 2459,
    185780, 33875, 193704, 91713, 108894, 52360, 93353, 91495, 1374, 222185, 207165, 175409,
    77193, 107616, 141272, 2169, 61402, 203569, 207401, 204188, 224409, 48862, 100574, 199569,
    53923, 248379, 27901, 194312, 35346, 163710, 223459, 111895, 193750, 81159, 156488, 49558,
    21383, 120630, 240192, 102039, 124213, 248341, 157740, 242015, 151913, 136300, 239922, 254042,
    72579, 146095, 110867, 171979, 156924, 214285, 246064, 122313, 131330, 172001, 49606, 246249,
    82298, 241384, 224248, 184347, 181935, 253483, 231341, 214300, 144522, 252716, 158303, 188338,
    63238, 30438, 172565, 48151, 55151, 183742, 40274, 203595, 54018, 179131, 214469, 87307,
    199294, 246268, 107916, 249508, 152302, 62518, 103448, 116673, 96659, 194359, 144699, 104850,
    91690, 112444, 32545, 249438, 246298, 41789, 71569, 242231, 33952, 22048, 246173, 179336,
    199401, 5152, 224713, 55711, 52407, 204606, 131352, 3137, 60503, 32501, 237581, 75228, 2026,
    228370, 53192, 144472, 158200, 79877, 240213, 129899, 206739, 171985, 216331, 72621, 116425,
    228392, 246352, 120477, 253970, 27828, 46094, 55802, 248692, 224551, 53671, 230897, 158208,
    192843, 199241, 258873, 41305, 184848, 97141, 117131, 173891, 105081, 228426, 2564, 37018,
    165868, 249886, 119229, 230714, 124353, 142734, 32968, 111640, 62412, 214504, 116664, 249809,
    63468, 175711, 34345, 139005, 12470, 4381, 223423, 128449, 242080, 163993, 151688, 46448,
    131748, 203654, 87356, 97616, 169487, 100699, 112680, 152751, 4734, 131791, 258885, 103635,
    78342, 14479, 254247, 214843, 219953, 147872, 258896, 65114, 5513, 258924, 254336, 225702,
    253862, 197739, 196572, 104330, 258931, 246617, 5948, 133161, 43322, 215129, 207056, 56702,
    257493, 258945, 177141, 222541, 153232, 223053, 93237, 187446, 67855, 79533, 57292, 233912,
    134194, 114131, 258960, 258977, 114158, 114176, 136189, 258995, 44245, 89850, 134353, 7656,
    17152, 195719, 223284, 259017, 255528, 255663, 24795, 202482, 239002, 103940, 231154, 99362,
    178148, 247560, 259031, 247617, 248050, 35420, 99515, 259055, 69262, 69275, 247699, 210845,
    202983, 247814, 173575, 101641, 256272, 211126, 58906, 256024]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [51547, 32215, 94135, 51606, 154023, 211141, 27333, 224017, 31679, 116028, 234884, 118157, 162,
    51963, 51651, 25374, 92695, 203192, 39325, 92374, 75912, 203213, 59219, 25837, 47191, 8619,
    100600, 100617, 79303, 174816, 76131, 8481, 82452, 45976, 59410, 49974, 91321, 91335, 171950,
    123882, 21564, 52772, 70984, 188947, 60060, 94377, 49484, 59184, 45773, 48722, 198656, 28875,
    224190, 48606, 198767, 9613, 59777, 1963, 191196, 61541, 184460, 55810, 92606, 248725, 79992,
    145927, 33287, 60023, 82916, 48504, 93363, 71101, 110382, 52935, 82431, 118175, 9159, 1681,
    74743, 102384, 26097, 93423, 110021, 157682, 46271, 48623, 110620, 241256, 206720, 198083,
    189308, 46042, 206779, 157930, 53551, 11187, 166531, 10164, 10190, 86265, 100385, 116188,
    86035, 13807, 224631, 83181, 155010, 199270, 185819, 246118, 37068, 194321, 138692, 112352,
    158795, 124813, 185529, 93529, 77802, 203672, 122059, 118394, 41917, 98036, 216935, 221901,
    228454, 186554, 191860, 164408, 126005, 134180, 184246, 201594, 259064, 247224, 202472,
    247504, 99308, 247523, 247582, 206954, 45181, 18969, 45357, 247714, 204055, 178737, 228046,
    157475, 219039, 258810]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [51547, 32215, 51669, 76640, 51606, 47092, 211141, 154023, 224017, 25374, 28305, 35160, 203184,
    35173, 25708, 234884, 49948, 52060, 196926, 74799, 9050, 39325, 79303, 244567, 59482, 224039,
    174816, 29146, 203213, 26312, 59219, 71085, 70950, 21564, 181876, 60060, 47111, 85120, 102336,
    93394, 49970, 120076, 70984, 110021, 100511, 100578, 145927, 104145, 21364, 823, 844, 21502,
    93563, 10939, 241256, 100759, 163658, 246098, 218489, 104777, 79992, 246118, 4111, 185529,
    45773, 48722, 33287, 60023, 109958, 48504, 93363, 27694, 171950, 9159, 28875, 9806, 219256,
    93543, 249273, 104179, 253957, 80851, 130400, 206720, 196403, 203555, 189308, 206779, 189970,
    157818, 34034, 26712, 29304, 3614, 82019, 163931, 111550, 144682, 259080, 103395, 103421,
    188355, 37068, 112352, 158795, 248335, 219505, 124813, 151720, 253470, 152581, 203456, 93529,
    203672, 259092, 98006, 208817, 238053, 259106, 169824, 159669, 191860, 164408, 254672, 140178,
    88648, 73658, 184246, 222092, 202004, 243364, 171084, 259133, 18969, 45357, 247714, 150209]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [51547, 203126, 94135, 207110, 154023, 25460, 51669, 35160, 192612, 35545, 224017, 82191, 76640,
    47092, 116028, 27333, 224039, 25336, 49948, 196978, 321, 203213, 47111, 620, 85191, 181876,
    93394, 168039, 28696, 100293, 51732, 253915, 52833, 91335, 70988, 60065, 39919, 259151, 45773,
    104145, 21364, 93363, 52935, 36605, 123882, 120076, 21564, 823, 844, 60060, 21502, 75980,
    203555, 51349, 206524, 235039, 258772, 72722, 248315, 155010, 224130, 116215, 151044, 52372,
    138209, 82916, 109958, 48504, 82431, 46271, 249273, 131801, 93563, 172248, 189308, 189970,
    61974, 151512, 146890, 100759, 29044, 10190, 249288, 146234, 128339, 3614, 163658, 82019,
    123193, 218489, 103266, 30414, 224641, 103293, 104799, 23489, 4000, 83221, 124813, 253470,
    168867, 182226, 29979, 230967, 259160, 122059, 30814, 208817, 78333, 5313, 254672, 7201,
    184246, 259179, 201635, 222092, 127087, 164956, 243448, 177813, 178107, 18354, 259199, 259214,
    259221, 150209, 259232, 156209, 228046, 183490]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [69881, 51547, 94135, 25460, 51669, 92695, 154023, 211141, 95815, 203192, 116028, 192612, 51606,
    25509, 39317, 196978, 25837, 85562, 224039, 59279, 100600, 224017, 47111, 8495, 168715, 52772,
    168039, 32679, 104145, 59410, 91321, 70988, 21502, 48458, 91335, 21166, 22172, 198656, 198767,
    9613, 189229, 100759, 59184, 245997, 82916, 93394, 52935, 123882, 120076, 1681, 74743, 70838,
    156435, 46271, 131801, 1963, 93563, 189308, 61974, 219356, 235039, 157818, 79385, 10190,
    10648, 128339, 184460, 55810, 96321, 86035, 246098, 218489, 224641, 72135, 224488, 158795,
    152580, 93529, 13644, 77802, 230967, 122059, 98036, 216935, 87996, 226730, 134180, 89386,
    188712, 201594, 222092, 173218, 259248, 149680, 243448, 259279, 259295, 259199, 45357, 204055,
    259232, 188236, 127986, 228809, 228046, 183490, 157475, 219039, 258810, 100180]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [51547, 94135, 203126, 28288, 198458, 25433, 154023, 25460, 224017, 165417, 51669, 198008,
    192612, 82191, 39196, 76748, 92366, 27333, 76724, 39217, 95823, 39264, 224039, 49488, 116028,
    123596, 95895, 59659, 123725, 48323, 183658, 20550, 51926, 32679, 95805, 49948, 59184, 51840,
    33469, 620, 156673, 253915, 91190, 32668, 104145, 196978, 141191, 48044, 100735, 82857,
    168039, 102660, 36605, 76952, 76964, 100293, 52268, 25839, 71668, 138164, 28696, 104525,
    137068, 60065, 39732, 21502, 51732, 75033, 70879, 224117, 27692, 91335, 52772, 1204, 21014,
    9248, 120346, 93353, 48458, 165499, 21166, 59733, 120076, 70838, 224216, 46271, 258765,
    100647, 71304, 9230, 82916, 70889, 70679, 93363, 173774, 1343, 1462, 143758, 9159, 74743,
    145690, 77163, 173706, 39919, 157699, 131176, 77193, 224303, 120688, 203569, 219356, 259151,
    2459, 158303, 172565, 193704, 5152, 152751, 36564, 224130, 110359, 108894, 21364, 91304,
    123882, 151327, 22172, 168346, 21538, 1625, 198878, 218697, 93561, 142250, 151832, 259309,
    96338, 175409, 206524, 189970, 207401, 151512, 189908, 258772, 1881, 23143, 231472, 100759,
    204188, 29044, 253483, 188446, 231341, 128339, 185780, 100574, 144522, 72722, 222445, 82019,
    188338, 224641, 163931, 53923, 143824, 248379, 56000, 249438, 224947, 111895, 152580, 81159,
    120816, 231354, 5107, 224712, 122059, 21204, 21340, 138209, 47333, 49558, 76103, 145405,
    52935, 9151, 70961, 131352, 240192, 60745, 131801, 32481, 198888, 3225, 239922, 27764, 144472,
    53246, 199465, 146095, 156924, 54371, 76244, 61066, 116425, 74778, 74949, 23051, 189308,
    61974, 172001, 229538, 10190, 46094, 10214, 224248, 181935, 116928, 248692, 53671, 224409,
    55810, 122602, 117131, 53815, 116633, 228424, 79977, 29782, 218489, 103266, 30414, 248315,
    72135, 55963, 224488, 32088, 55151, 117185, 206134, 141593, 63840, 179131, 111591, 23489,
    4000, 13343, 194312, 111640, 26834, 37068, 254076, 62412, 199294, 194321, 163710, 83221,
    107916, 104804, 259324, 82334, 224932, 41497, 223459, 253470, 168867, 97616, 100699, 206678,
    121834, 27642, 13644, 13677, 29979, 179336, 199401, 77802, 230967, 56091, 71651, 83377, 98036,
    30814, 73253, 258885, 259330, 236833, 242405, 78333, 216935, 14479, 5313, 159344, 254247,
    238053, 258896, 186516, 256134, 254490, 225816, 259355, 87996, 182623, 95684, 31121, 6491,
    143319, 88606, 207056, 226299, 239989, 226730, 238732, 7201, 134180, 89384, 184247, 57292,
    228666, 114158, 201635, 259369, 257521, 222092, 173218, 46694, 49268, 171035, 161774, 127087,
    164956, 177813, 134685, 202110, 81688, 227203, 114966, 202261, 90583, 31508, 259199, 231154,
    188877, 192442, 259232, 227893, 244742, 188236, 228006, 228809, 101641, 47001, 19819, 115638,
    156294, 228046, 183490, 39146, 256024, 58919]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [69881, 25273, 58931, 47941, 207110, 28398, 76687, 39169, 92703, 32878, 8291, 48370, 185609,
    115878, 39317, 188275, 203192, 245952, 168715, 299, 526, 36488, 100600, 272, 92317, 27362,
    75843, 385, 52849, 1158, 77128, 85562, 79385, 82298, 123743, 92482, 1681, 198656, 3137, 1963,
    124213, 2169, 54440, 189229, 185116, 23127, 181733, 49606, 10648, 241384, 184347, 154064,
    183725, 252716, 37018, 122450, 158795, 71569, 11572, 78342, 133161, 187446, 201594, 233912,
    95059, 259031]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [20095, 46, 207110, 35545, 69980, 203163, 85120, 8291, 385, 27387, 27362, 75843, 274, 203213,
    118974, 145137, 9514, 31803, 52849, 1600, 237476, 131080, 75980, 48370, 224072, 70089, 142680,
    39790, 203371, 21422, 60060, 29448, 109567, 110601, 254042, 189284, 110638, 154675, 41223,
    231327, 110760, 54665, 192895, 48653, 183742, 40274, 245485, 230519, 27901, 188355, 77615,
    22085, 179400, 133161, 136185, 119459, 44245, 123535, 206929, 259379]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69881, 20095, 46, 203163, 75843, 526, 207110, 115878, 145137, 33226, 224050, 70111, 59059,
    70089, 123744, 76762, 75980, 55691, 92317, 27387, 20405, 109567, 151542, 79385, 22085, 170041,
    227248, 231380, 219037]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [69881, 46, 47941, 8098, 31668, 203163, 20326, 526, 188275, 203192, 32878, 92339, 70111, 299,
    48370, 385, 100600, 185635, 85562, 224050, 272, 27387, 20405, 1158, 28743, 79385, 3742,
    123743, 92317, 45804, 145370, 1432, 228224, 70798, 52521, 1681, 198656, 76762, 110185, 244432,
    224307, 27817, 183725, 4871, 34300, 12224, 122450, 11572, 23701, 249719, 231205, 78342,
    170041, 187446, 259402, 89344, 228702, 219039]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [69881, 51547, 94135, 47941, 25273, 8098, 58931, 28288, 51669, 224017, 198458, 76687, 154023,
    25460, 92703, 82191, 203192, 116028, 32878, 95823, 48370, 76720, 299, 185609, 39217, 49488,
    100220, 39325, 51745, 59184, 123743, 526, 136061, 168715, 51926, 8867, 27362, 188275, 32679,
    95805, 59279, 51854, 196978, 85562, 385, 1493, 70720, 228279, 39728, 272, 20550, 104145,
    248209, 36564, 76954, 52772, 156435, 224039, 70879, 9230, 82916, 59733, 100600, 204129, 77163,
    93082, 46271, 100647, 12224, 172565, 48044, 245979, 21204, 21340, 224130, 154798, 1158,
    151327, 52519, 22172, 1625, 1374, 921, 9248, 228221, 151797, 207165, 154375, 50159, 157699,
    258765, 93561, 100504, 224307, 151523, 23143, 231472, 79385, 224320, 181733, 82298, 10648,
    184460, 48862, 137332, 224641, 72135, 224488, 152580, 132118, 103046, 101011, 116215, 224158,
    33286, 96251, 52470, 76103, 52912, 52935, 21166, 143758, 123882, 1681, 198656, 100617, 76964,
    74743, 131352, 60745, 131801, 1963, 253948, 32481, 32501, 60543, 124213, 131176, 175409,
    85824, 224303, 74949, 23051, 203569, 61974, 185116, 23127, 49606, 10190, 10214, 241384, 35981,
    128339, 55810, 86035, 221744, 183725, 53815, 105081, 204805, 228424, 55963, 128449, 124788,
    158795, 175406, 147234, 100699, 93529, 11572, 13644, 29979, 199401, 77802, 23703, 122059,
    248850, 219793, 78342, 216935, 14428, 169824, 159669, 228454, 225702, 259418, 174092, 104328,
    228467, 250209, 133161, 218858, 226730, 187446, 188712, 201594, 233912, 228666, 259436,
    222092, 173218, 89955, 46692, 49268, 17479, 243377, 259449, 58408, 231154, 228775, 259232,
    25060, 228006, 228809, 228046, 163053, 228946, 100180]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [20088, 28398, 59410, 154334, 8495, 247936, 25837, 228872, 8291, 20405, 110272, 168846, 70695,
    20898, 193750, 49484, 52360, 60372, 92492, 77128, 28743, 35186, 61959, 136080, 94654, 204188,
    10579, 81155, 96792, 55608, 228361, 259459, 142418, 207660]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [28398, 25433, 8291, 91190, 8495, 21502, 25837, 75843, 77364, 100735, 82857, 29149, 258736,
    2169, 100759, 222445, 252716, 91690, 193750, 49484, 47204, 92492, 120076, 77128, 70838,
    198878, 157682, 136080, 110925, 204188, 231341, 184848, 188338, 119229, 122450, 81159, 191557,
    258885, 14479, 184657, 57292, 259481]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [228151, 74517, 92979, 59659, 33469, 25433, 27387, 100293, 8495, 91190, 21502, 92366, 183658,
    20405, 82857, 185635, 219356, 130561, 192612, 92317, 100735, 93353, 166091, 166506, 92482,
    120076, 35186, 72407, 198878, 39919, 100759, 231341, 116928, 41270, 122602, 122450, 228439,
    81159, 96792, 228361, 106271, 184657, 228480, 182623, 243299, 259199, 231708, 228824]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [20088, 8495, 21502, 25837, 75843, 228872, 21100, 20405, 168846, 70695, 92317, 70111, 49484,
    100735, 109965, 60372, 166506, 92492, 35186, 39919, 259501, 100629, 136080, 204188, 136364,
    228439, 81159, 96792, 228361, 106271, 184657, 259459, 108290, 228480, 243299, 17497, 207660,
    228824, 228858]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo3.R01.PosY
