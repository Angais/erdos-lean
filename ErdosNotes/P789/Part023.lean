import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v393208 : checked 18 393208 = true := by decide +kernel
theorem v786418 : checked 19 786418 = true := by decide +kernel
theorem v1572838 : checked 20 1572838 = true := by decide +kernel
theorem v3145678 : checked 21 3145678 = true := by decide +kernel
theorem v6291358 : checked 22 6291358 = true := by decide +kernel
theorem v12582718 : checked 23 12582718 = true := by decide +kernel
theorem v25165438 : checked 24 25165438 = true := by decide +kernel
theorem v50330878 : checked 25 50330878 = true := by decide +kernel
theorem v100661758 : checked 26 100661758 = true := by decide +kernel
theorem v100661759 : checked 26 100661759 = true := by decide +kernel
theorem v50330879 : checked 25 50330879 = true := join 25 50330879 (by decide +kernel) v100661758 v100661759
theorem v25165439 : checked 24 25165439 = true := join 24 25165439 (by decide +kernel) v50330878 v50330879
theorem v12582719 : checked 23 12582719 = true := join 23 12582719 (by decide +kernel) v25165438 v25165439
theorem v6291359 : checked 22 6291359 = true := join 22 6291359 (by decide +kernel) v12582718 v12582719
theorem v3145679 : checked 21 3145679 = true := join 21 3145679 (by decide +kernel) v6291358 v6291359
theorem v1572839 : checked 20 1572839 = true := join 20 1572839 (by decide +kernel) v3145678 v3145679
theorem v786419 : checked 19 786419 = true := join 19 786419 (by decide +kernel) v1572838 v1572839
theorem v393209 : checked 18 393209 = true := join 18 393209 (by decide +kernel) v786418 v786419
theorem v196604 : checked 17 196604 = true := join 17 196604 (by decide +kernel) v393208 v393209
theorem v786420 : checked 19 786420 = true := by decide +kernel
theorem v1572842 : checked 20 1572842 = true := by decide +kernel
theorem v3145686 : checked 21 3145686 = true := by decide +kernel
theorem v6291374 : checked 22 6291374 = true := by decide +kernel
theorem v12582750 : checked 23 12582750 = true := by decide +kernel
theorem v25165502 : checked 24 25165502 = true := by decide +kernel
theorem v50331006 : checked 25 50331006 = true := by decide +kernel
theorem v50331007 : checked 25 50331007 = true := by decide +kernel
theorem v25165503 : checked 24 25165503 = true := join 24 25165503 (by decide +kernel) v50331006 v50331007
theorem v12582751 : checked 23 12582751 = true := join 23 12582751 (by decide +kernel) v25165502 v25165503
theorem v6291375 : checked 22 6291375 = true := join 22 6291375 (by decide +kernel) v12582750 v12582751
theorem v3145687 : checked 21 3145687 = true := join 21 3145687 (by decide +kernel) v6291374 v6291375
theorem v1572843 : checked 20 1572843 = true := join 20 1572843 (by decide +kernel) v3145686 v3145687
theorem v786421 : checked 19 786421 = true := join 19 786421 (by decide +kernel) v1572842 v1572843
theorem v393210 : checked 18 393210 = true := join 18 393210 (by decide +kernel) v786420 v786421
theorem v1572844 : checked 20 1572844 = true := by decide +kernel
theorem v3145690 : checked 21 3145690 = true := by decide +kernel
theorem v6291382 : checked 22 6291382 = true := by decide +kernel
theorem v12582766 : checked 23 12582766 = true := by decide +kernel
theorem v25165534 : checked 24 25165534 = true := by decide +kernel
theorem v50331070 : checked 25 50331070 = true := by decide +kernel
theorem v100662142 : checked 26 100662142 = true := by decide +kernel
theorem v100662143 : checked 26 100662143 = true := by decide +kernel
theorem v50331071 : checked 25 50331071 = true := join 25 50331071 (by decide +kernel) v100662142 v100662143
theorem v25165535 : checked 24 25165535 = true := join 24 25165535 (by decide +kernel) v50331070 v50331071
theorem v12582767 : checked 23 12582767 = true := join 23 12582767 (by decide +kernel) v25165534 v25165535
theorem v6291383 : checked 22 6291383 = true := join 22 6291383 (by decide +kernel) v12582766 v12582767
theorem v3145691 : checked 21 3145691 = true := join 21 3145691 (by decide +kernel) v6291382 v6291383
theorem v1572845 : checked 20 1572845 = true := join 20 1572845 (by decide +kernel) v3145690 v3145691
theorem v786422 : checked 19 786422 = true := join 19 786422 (by decide +kernel) v1572844 v1572845
theorem v3145692 : checked 21 3145692 = true := by decide +kernel
theorem v6291386 : checked 22 6291386 = true := by decide +kernel
theorem v12582774 : checked 23 12582774 = true := by decide +kernel
theorem v25165550 : checked 24 25165550 = true := by decide +kernel
theorem v50331102 : checked 25 50331102 = true := by decide +kernel
theorem v50331103 : checked 25 50331103 = true := by decide +kernel
theorem v25165551 : checked 24 25165551 = true := join 24 25165551 (by decide +kernel) v50331102 v50331103
theorem v12582775 : checked 23 12582775 = true := join 23 12582775 (by decide +kernel) v25165550 v25165551
theorem v6291387 : checked 22 6291387 = true := join 22 6291387 (by decide +kernel) v12582774 v12582775
theorem v3145693 : checked 21 3145693 = true := join 21 3145693 (by decide +kernel) v6291386 v6291387
theorem v1572846 : checked 20 1572846 = true := join 20 1572846 (by decide +kernel) v3145692 v3145693
theorem v6291388 : checked 22 6291388 = true := by decide +kernel
theorem v12582778 : checked 23 12582778 = true := by decide +kernel
theorem v25165558 : checked 24 25165558 = true := by decide +kernel
theorem v50331118 : checked 25 50331118 = true := by decide +kernel
theorem v50331119 : checked 25 50331119 = true := by decide +kernel
theorem v25165559 : checked 24 25165559 = true := join 24 25165559 (by decide +kernel) v50331118 v50331119
theorem v12582779 : checked 23 12582779 = true := join 23 12582779 (by decide +kernel) v25165558 v25165559
theorem v6291389 : checked 22 6291389 = true := join 22 6291389 (by decide +kernel) v12582778 v12582779
theorem v3145694 : checked 21 3145694 = true := join 21 3145694 (by decide +kernel) v6291388 v6291389
theorem v12582780 : checked 23 12582780 = true := by decide +kernel
theorem v25165562 : checked 24 25165562 = true := by decide +kernel
theorem v50331126 : checked 25 50331126 = true := by decide +kernel
theorem v100662254 : checked 26 100662254 = true := by decide +kernel
theorem v100662255 : checked 26 100662255 = true := by decide +kernel
theorem v50331127 : checked 25 50331127 = true := join 25 50331127 (by decide +kernel) v100662254 v100662255
theorem v25165563 : checked 24 25165563 = true := join 24 25165563 (by decide +kernel) v50331126 v50331127
theorem v12582781 : checked 23 12582781 = true := join 23 12582781 (by decide +kernel) v25165562 v25165563
theorem v6291390 : checked 22 6291390 = true := join 22 6291390 (by decide +kernel) v12582780 v12582781
theorem v25165564 : checked 24 25165564 = true := by decide +kernel
theorem v50331130 : checked 25 50331130 = true := by decide +kernel
theorem v100662262 : checked 26 100662262 = true := by decide +kernel
theorem v100662263 : checked 26 100662263 = true := by decide +kernel
theorem v50331131 : checked 25 50331131 = true := join 25 50331131 (by decide +kernel) v100662262 v100662263
theorem v25165565 : checked 24 25165565 = true := join 24 25165565 (by decide +kernel) v50331130 v50331131
theorem v12582782 : checked 23 12582782 = true := join 23 12582782 (by decide +kernel) v25165564 v25165565
theorem v50331132 : checked 25 50331132 = true := by decide +kernel
theorem v100662266 : checked 26 100662266 = true := by decide +kernel
theorem v100662267 : checked 26 100662267 = true := by decide +kernel
theorem v50331133 : checked 25 50331133 = true := join 25 50331133 (by decide +kernel) v100662266 v100662267
theorem v25165566 : checked 24 25165566 = true := join 24 25165566 (by decide +kernel) v50331132 v50331133
theorem v100662268 : checked 26 100662268 = true := by decide +kernel
theorem v201324538 : checked 27 201324538 = true := by decide +kernel
theorem v201324539 : checked 27 201324539 = true := by decide +kernel
theorem v100662269 : checked 26 100662269 = true := join 26 100662269 (by decide +kernel) v201324538 v201324539
theorem v50331134 : checked 25 50331134 = true := join 25 50331134 (by decide +kernel) v100662268 v100662269
theorem v100662270 : checked 26 100662270 = true := by decide +kernel
theorem v201324542 : checked 27 201324542 = true := by decide +kernel
theorem v402649086 : checked 28 402649086 = true := by decide +kernel
theorem v805298174 : checked 29 805298174 = true := by decide +kernel
theorem v1610596350 : checked 30 1610596350 = true := by decide +kernel
theorem v3221192702 : checked 31 3221192702 = true := by decide +kernel
theorem v6442385406 : checked 32 6442385406 = true := by decide +kernel
theorem v12884770814 : checked 33 12884770814 = true := by decide +kernel
theorem v25769541630 : checked 34 25769541630 = true := by decide +kernel
theorem v51539083262 : checked 35 51539083262 = true := by decide +kernel
theorem v103078166526 : checked 36 103078166526 = true := by decide +kernel
theorem v206156333054 : checked 37 206156333054 = true := by decide +kernel
theorem v412312666110 : checked 38 412312666110 = true := by decide +kernel
theorem v824625332222 : checked 39 824625332222 = true := by decide +kernel
theorem v1649250664446 : checked 40 1649250664446 = true := by decide +kernel
theorem v3298501328894 : checked 41 3298501328894 = true := by decide +kernel
theorem v6597002657790 : checked 42 6597002657790 = true := by decide +kernel
theorem v13194005315582 : checked 43 13194005315582 = true := by decide +kernel
theorem v26388010631166 : checked 44 26388010631166 = true := by decide +kernel
theorem v52776021262334 : checked 45 52776021262334 = true := by decide +kernel
theorem v105552042524670 : checked 46 105552042524670 = true := by decide +kernel
theorem v105552042524671 : checked 46 105552042524671 = true := by decide +kernel
theorem v52776021262335 : checked 45 52776021262335 = true := join 45 52776021262335 (by decide +kernel) v105552042524670 v105552042524671
theorem v26388010631167 : checked 44 26388010631167 = true := join 44 26388010631167 (by decide +kernel) v52776021262334 v52776021262335
theorem v13194005315583 : checked 43 13194005315583 = true := join 43 13194005315583 (by decide +kernel) v26388010631166 v26388010631167
theorem v6597002657791 : checked 42 6597002657791 = true := join 42 6597002657791 (by decide +kernel) v13194005315582 v13194005315583
theorem v3298501328895 : checked 41 3298501328895 = true := join 41 3298501328895 (by decide +kernel) v6597002657790 v6597002657791
theorem v1649250664447 : checked 40 1649250664447 = true := join 40 1649250664447 (by decide +kernel) v3298501328894 v3298501328895
theorem v824625332223 : checked 39 824625332223 = true := join 39 824625332223 (by decide +kernel) v1649250664446 v1649250664447
theorem v412312666111 : checked 38 412312666111 = true := join 38 412312666111 (by decide +kernel) v824625332222 v824625332223
theorem v206156333055 : checked 37 206156333055 = true := join 37 206156333055 (by decide +kernel) v412312666110 v412312666111
theorem v103078166527 : checked 36 103078166527 = true := join 36 103078166527 (by decide +kernel) v206156333054 v206156333055
theorem v51539083263 : checked 35 51539083263 = true := join 35 51539083263 (by decide +kernel) v103078166526 v103078166527
theorem v25769541631 : checked 34 25769541631 = true := join 34 25769541631 (by decide +kernel) v51539083262 v51539083263
theorem v12884770815 : checked 33 12884770815 = true := join 33 12884770815 (by decide +kernel) v25769541630 v25769541631
theorem v6442385407 : checked 32 6442385407 = true := join 32 6442385407 (by decide +kernel) v12884770814 v12884770815
theorem v3221192703 : checked 31 3221192703 = true := join 31 3221192703 (by decide +kernel) v6442385406 v6442385407
theorem v1610596351 : checked 30 1610596351 = true := join 30 1610596351 (by decide +kernel) v3221192702 v3221192703
theorem v805298175 : checked 29 805298175 = true := join 29 805298175 (by decide +kernel) v1610596350 v1610596351
theorem v402649087 : checked 28 402649087 = true := join 28 402649087 (by decide +kernel) v805298174 v805298175
theorem v201324543 : checked 27 201324543 = true := join 27 201324543 (by decide +kernel) v402649086 v402649087
theorem v100662271 : checked 26 100662271 = true := join 26 100662271 (by decide +kernel) v201324542 v201324543
theorem v50331135 : checked 25 50331135 = true := join 25 50331135 (by decide +kernel) v100662270 v100662271
theorem v25165567 : checked 24 25165567 = true := join 24 25165567 (by decide +kernel) v50331134 v50331135
theorem v12582783 : checked 23 12582783 = true := join 23 12582783 (by decide +kernel) v25165566 v25165567
theorem v6291391 : checked 22 6291391 = true := join 22 6291391 (by decide +kernel) v12582782 v12582783
theorem v3145695 : checked 21 3145695 = true := join 21 3145695 (by decide +kernel) v6291390 v6291391
theorem v1572847 : checked 20 1572847 = true := join 20 1572847 (by decide +kernel) v3145694 v3145695
theorem v786423 : checked 19 786423 = true := join 19 786423 (by decide +kernel) v1572846 v1572847
theorem v393211 : checked 18 393211 = true := join 18 393211 (by decide +kernel) v786422 v786423
theorem v196605 : checked 17 196605 = true := join 17 196605 (by decide +kernel) v393210 v393211
theorem v98302 : checked 16 98302 = true := join 16 98302 (by decide +kernel) v196604 v196605

end Erdos789
