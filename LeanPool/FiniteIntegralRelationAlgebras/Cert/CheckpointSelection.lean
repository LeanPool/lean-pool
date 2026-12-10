/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

/-!
# Weighted relation-algebra replay checkpoint selection

The unsplit source for the comparison is commit `22c3ab5d9e45ca5399698dc70aaa8e2f835ed7d4`.
The original and repeated baseline builds ran the same project import target with
twelve Lean threads and sampled each compiler's anonymous RSS plus swap. Rank the
original optimization's certificate modules by the greatest sample for each file.
Retain candidates with missing coverage and fill the remaining slots with the
highest observed peaks, including ties at the boundary of 179 slots.
The comments below give the recorded maxima in KiB at selection time.
-/

public section

namespace RACert

/-- Certificate sources to regenerate with replay checkpoints, relative to the project. -/
def selectedReplayCertificates : List String :=
  ["Atoms7/S2N2/C0/S12.lean", -- 1900804
   "Atoms7/S2N2/C0/S14.lean", -- 1915424
   "Atoms7/S2N2/C0/S24.lean", -- 1900060
   "Atoms7/S2N2/C0/S25.lean", -- 1892608
   "Atoms7/S2N2/C0/S26.lean", -- 1956020
   "Atoms7/S2N2/C0/S28.lean", -- 1878604
   "Atoms7/S2N2/C0/S36.lean", -- 1904124
   "Atoms7/S2N2/C0/S48.lean", -- 1905844
   "Atoms7/S2N2/C0/S49.lean", -- 1933500
   "Atoms7/S4N1/C0/S100.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S103.lean", -- 1964840
   "Atoms7/S4N1/C0/S105.lean", -- 1936616
   "Atoms7/S4N1/C0/S106.lean", -- 1892908
   "Atoms7/S4N1/C0/S125.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S132.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S146.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S147.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S152.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S157.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S158.lean", -- 1880820
   "Atoms7/S4N1/C0/S159.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S163.lean", -- 1892084
   "Atoms7/S4N1/C0/S169.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S170.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S171.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S173.lean", -- 1875516
   "Atoms7/S4N1/C0/S184.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S185.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S186.lean", -- 1875612
   "Atoms7/S4N1/C0/S187.lean", -- 1901848
   "Atoms7/S4N1/C0/S191.lean", -- 1945556
   "Atoms7/S4N1/C0/S196.lean", -- 1892124
   "Atoms7/S4N1/C0/S197.lean", -- 1894176
   "Atoms7/S4N1/C0/S200.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S201.lean", -- 1904448
   "Atoms7/S4N1/C0/S205.lean", -- 2003172
   "Atoms7/S4N1/C0/S206.lean", -- 2002716
   "Atoms7/S4N1/C0/S207.lean", -- 1934512
   "Atoms7/S4N1/C0/S215.lean", -- 1887048
   "Atoms7/S4N1/C0/S219.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S229.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S246.lean", -- 1947512
   "Atoms7/S4N1/C0/S247.lean", -- 1947860
   "Atoms7/S4N1/C0/S81.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S83.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S88.lean", -- no baseline sample
   "Atoms7/S4N1/C0/S90.lean", -- no baseline sample
   "Atoms7/S6N0/C0/S137.lean", -- 1900156
   "Atoms7/S6N0/C0/S158.lean", -- 1923636
   "Atoms7/S6N0/C0/S160.lean", -- 1909556
   "Atoms7/S6N0/C0/S167.lean", -- 1897108
   "Atoms7/S6N0/C0/S168.lean", -- 1933240
   "Atoms7/S6N0/C0/S173.lean", -- 1870000
   "Atoms7/S6N0/C0/S176.lean", -- 1887340
   "Atoms7/S6N0/C0/S177.lean", -- 1923232
   "Atoms7/S6N0/C0/S181.lean", -- 1908492
   "Atoms7/S6N0/C0/S182.lean", -- 1884192
   "Atoms7/S6N0/C0/S183.lean", -- 1983788
   "Atoms7/S6N0/C0/S188.lean", -- 1912056
   "Atoms7/S6N0/C0/S230.lean", -- 1880032
   "Atoms7/S6N0/C0/S231.lean", -- 1884656
   "Atoms7/S6N0/C0/S246.lean", -- 1916896
   "Atoms7/S6N0/C0/S276.lean", -- 1887536
   "Atoms7/S6N0/C0/S277.lean", -- 1872040
   "Atoms7/S6N0/C0/S278.lean", -- 1886672
   "Atoms7/S6N0/C0/S3.lean", -- no baseline sample
   "Atoms7/S6N0/C0/S303.lean", -- 1927860
   "Atoms7/S6N0/C0/S304.lean", -- 1911140
   "Atoms7/S6N0/C0/S330.lean", -- 1909296
   "Atoms7/S6N0/C0/S331.lean", -- 1883124
   "Atoms7/S6N0/C0/S332.lean", -- 1898716
   "Atoms7/S6N0/C0/S334.lean", -- 1910480
   "Atoms7/S6N0/C0/S341.lean", -- 1920788
   "Atoms7/S6N0/C0/S346.lean", -- 1929948
   "Atoms7/S6N0/C0/S347.lean", -- 1902488
   "Atoms7/S6N0/C0/S376.lean", -- 1876612
   "Atoms7/S6N0/C0/S384.lean", -- 1906740
   "Atoms7/S6N0/C0/S385.lean", -- 1884536
   "Atoms7/S6N0/C0/S406.lean", -- 1964404
   "Atoms7/S6N0/C0/S410.lean", -- 1891416
   "Atoms7/S6N0/C0/S411.lean", -- 1878380
   "Atoms7/S6N0/C0/S416.lean", -- 1885912
   "Atoms7/S6N0/C0/S420.lean", -- 1887928
   "Atoms7/S6N0/C0/S421.lean", -- 1888776
   "Atoms7/S6N0/C0/S423.lean", -- 1894904
   "Atoms7/S6N0/C0/S424.lean", -- 1901216
   "Atoms7/S6N0/C0/S426.lean", -- 1886204
   "Atoms7/S6N0/C0/S427.lean", -- 1941580
   "Atoms7/S6N0/C0/S429.lean", -- 1878356
   "Atoms7/S6N0/C0/S430.lean", -- 1881724
   "Atoms7/S6N0/C0/S434.lean", -- 1877792
   "Atoms7/S6N0/C0/S437.lean", -- 1944212
   "Atoms7/S6N0/C0/S439.lean", -- 1872436
   "Atoms7/S6N0/C0/S443.lean", -- 1921992
   "Atoms7/S6N0/C0/S446.lean", -- 1871680
   "Atoms7/S6N0/C0/S448.lean", -- 1923228
   "Atoms7/S6N0/C0/S450.lean", -- 1880600
   "Atoms7/S6N0/C0/S452.lean", -- 1937912
   "Atoms7/S6N0/C0/S456.lean", -- 1874048
   "Atoms7/S6N0/C0/S458.lean", -- 1911548
   "Atoms7/S6N0/C0/S463.lean", -- 1873220
   "Atoms7/S6N0/C0/S464.lean", -- 1923532
   "Atoms7/S6N0/C0/S468.lean", -- 1934788
   "Atoms7/S6N0/C0/S47.lean", -- 1874128
   "Atoms7/S6N0/C0/S478.lean", -- 1871040
   "Atoms7/S6N0/C0/S481.lean", -- 1902952
   "Atoms7/S6N0/C0/S494.lean", -- 1889600
   "Atoms7/S6N0/C0/S497.lean", -- 1874048
   "Atoms7/S6N0/C0/S501.lean", -- 1899436
   "Atoms7/S6N0/C0/S502.lean", -- 1902668
   "Atoms7/S6N0/C0/S507.lean", -- 1944216
   "Atoms7/S6N0/C0/S509.lean", -- 1910268
   "Atoms7/S6N0/C0/S510.lean", -- 1926360
   "Atoms7/S6N0/C0/S511.lean", -- 1873904
   "Atoms7/S6N0/C0/S515.lean", -- 1871576
   "Atoms7/S6N0/C0/S519.lean", -- 1913796
   "Atoms7/S6N0/C0/S521.lean", -- 1869884
   "Atoms7/S6N0/C0/S523.lean", -- 1870280
   "Atoms7/S6N0/C0/S526.lean", -- 1884600
   "Atoms7/S6N0/C0/S529.lean", -- 1886744
   "Atoms7/S6N0/C0/S532.lean", -- 1882272
   "Atoms7/S6N0/C0/S533.lean", -- 1884188
   "Atoms7/S6N0/C0/S534.lean", -- 1886136
   "Atoms7/S6N0/C0/S537.lean", -- 1875792
   "Atoms7/S6N0/C0/S562.lean", -- 1932960
   "Atoms7/S6N0/C0/S564.lean", -- 1909860
   "Atoms7/S6N0/C0/S568.lean", -- 1876312
   "Atoms7/S6N0/C0/S572.lean", -- 1899908
   "Atoms7/S6N0/C0/S573.lean", -- 1882012
   "Atoms7/S6N0/C0/S574.lean", -- 1889700
   "Atoms7/S6N0/C0/S575.lean", -- 1885696
   "Atoms7/S6N0/C0/S577.lean", -- 1873476
   "Atoms7/S6N0/C0/S578.lean", -- 1890588
   "Atoms7/S6N0/C0/S586.lean", -- 1881328
   "Atoms7/S6N0/C0/S590.lean", -- 1879924
   "Atoms7/S6N0/C0/S595.lean", -- 1905120
   "Atoms7/S6N0/C0/S598.lean", -- 1875372
   "Atoms7/S6N0/C0/S609.lean", -- 1905248
   "Atoms7/S6N0/C0/S624.lean", -- 1929764
   "Atoms7/S6N0/C0/S625.lean", -- 1871716
   "Atoms7/S6N0/C0/S635.lean", -- 1888420
   "Atoms7/S6N0/C0/S637.lean", -- 1881452
   "Atoms7/S6N0/C0/S638.lean", -- 1873596
   "Atoms7/S6N0/C0/S639.lean", -- 1910928
   "Atoms7/S6N0/C0/S65.lean", -- 1875984
   "Atoms7/S6N0/C0/S653.lean", -- 1889484
   "Atoms7/S6N0/C0/S654.lean", -- 1884260
   "Atoms7/S6N0/C0/S67.lean", -- 1928888
   "Atoms7/S6N0/C0/S671.lean", -- 1870848
   "Atoms7/S6N0/C0/S680.lean", -- 1882076
   "Atoms7/S6N0/C0/S687.lean", -- 1927128
   "Atoms7/S6N0/C0/S694.lean", -- 1869468
   "Atoms7/S6N0/C0/S696.lean", -- 1906340
   "Atoms7/S6N0/C0/S698.lean", -- 1907788
   "Atoms7/S6N0/C0/S699.lean", -- 1881348
   "Atoms7/S6N0/C0/S700.lean", -- 1879408
   "Atoms7/S6N0/C0/S706.lean", -- 1953852
   "Atoms7/S6N0/C0/S713.lean", -- 1877364
   "Atoms7/S6N0/C0/S718.lean", -- 1885020
   "Atoms7/S6N0/C0/S726.lean", -- 1906044
   "Atoms7/S6N0/C0/S728.lean", -- 1897788
   "Atoms7/S6N0/C0/S730.lean", -- 1910396
   "Atoms7/S6N0/C0/S731.lean", -- 1897440
   "Atoms7/S6N0/C0/S732.lean", -- 1901420
   "Atoms7/S6N0/C0/S733.lean", -- 1893672
   "Atoms7/S6N0/C0/S735.lean", -- 1873548
   "Atoms7/S6N0/C0/S742.lean", -- 1906664
   "Atoms7/S6N0/C0/S743.lean", -- 1933760
   "Atoms7/S6N0/C0/S751.lean", -- 1887252
   "Atoms7/S6N0/C0/S755.lean", -- 1937744
   "Atoms7/S6N0/C0/S756.lean", -- 1895944
   "Atoms7/S6N0/C0/S757.lean", -- 1895872
   "Atoms7/S6N0/C0/S761.lean", -- 1875984
   "Atoms7/S6N0/C0/S763.lean", -- 1907260
   "Atoms7/S6N0/C0/S766.lean", -- 1874928
   "Atoms7/S6N0/C0/S770.lean", -- 1925868
   "Atoms7/S6N0/C0/S773.lean", -- 1899996
   "Atoms7/S6N0/C0/S789.lean", -- 1893828
   "Atoms7/S6N0/C0/S796.lean"] -- 1870288

/-- Additional high-memory certificates that use replay checkpoints.
The comments give the baseline sampled compiler anonymous RSS in KiB.
The generator includes these files alongside `selectedReplayCertificates`. -/
def highMemoryReplayCertificates : List String :=
  ["Atoms7/S4N1/C0/S14.lean", -- 1771592
   "Atoms7/S4N1/C0/S172.lean", -- 1777824
   "Atoms7/S4N1/C0/S230.lean", -- 1826536
   "Atoms7/S4N1/C0/S238.lean"] -- 1795956

end RACert
