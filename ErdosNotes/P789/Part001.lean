import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v5116 : checked 12 5116 = true := by decide +kernel
theorem v10234 : checked 13 10234 = true := by decide +kernel
theorem v20470 : checked 14 20470 = true := by decide +kernel
theorem v40942 : checked 15 40942 = true := by decide +kernel
theorem v81886 : checked 16 81886 = true := by decide +kernel
theorem v163774 : checked 17 163774 = true := by decide +kernel
theorem v327550 : checked 18 327550 = true := by decide +kernel
theorem v655102 : checked 19 655102 = true := by decide +kernel
theorem v1310206 : checked 20 1310206 = true := by decide +kernel
theorem v2620414 : checked 21 2620414 = true := by decide +kernel
theorem v5240830 : checked 22 5240830 = true := by decide +kernel
theorem v10481662 : checked 23 10481662 = true := by decide +kernel
theorem v20963326 : checked 24 20963326 = true := by decide +kernel
theorem v41926654 : checked 25 41926654 = true := by decide +kernel
theorem v83853310 : checked 26 83853310 = true := by decide +kernel
theorem v167706622 : checked 27 167706622 = true := by decide +kernel
theorem v335413246 : checked 28 335413246 = true := by decide +kernel
theorem v670826494 : checked 29 670826494 = true := by decide +kernel
theorem v1341652990 : checked 30 1341652990 = true := by decide +kernel
theorem v1341652991 : checked 30 1341652991 = true := by decide +kernel
theorem v670826495 : checked 29 670826495 = true := join 29 670826495 (by decide +kernel) v1341652990 v1341652991
theorem v335413247 : checked 28 335413247 = true := join 28 335413247 (by decide +kernel) v670826494 v670826495
theorem v167706623 : checked 27 167706623 = true := join 27 167706623 (by decide +kernel) v335413246 v335413247
theorem v83853311 : checked 26 83853311 = true := join 26 83853311 (by decide +kernel) v167706622 v167706623
theorem v41926655 : checked 25 41926655 = true := join 25 41926655 (by decide +kernel) v83853310 v83853311
theorem v20963327 : checked 24 20963327 = true := join 24 20963327 (by decide +kernel) v41926654 v41926655
theorem v10481663 : checked 23 10481663 = true := join 23 10481663 (by decide +kernel) v20963326 v20963327
theorem v5240831 : checked 22 5240831 = true := join 22 5240831 (by decide +kernel) v10481662 v10481663
theorem v2620415 : checked 21 2620415 = true := join 21 2620415 (by decide +kernel) v5240830 v5240831
theorem v1310207 : checked 20 1310207 = true := join 20 1310207 (by decide +kernel) v2620414 v2620415
theorem v655103 : checked 19 655103 = true := join 19 655103 (by decide +kernel) v1310206 v1310207
theorem v327551 : checked 18 327551 = true := join 18 327551 (by decide +kernel) v655102 v655103
theorem v163775 : checked 17 163775 = true := join 17 163775 (by decide +kernel) v327550 v327551
theorem v81887 : checked 16 81887 = true := join 16 81887 (by decide +kernel) v163774 v163775
theorem v40943 : checked 15 40943 = true := join 15 40943 (by decide +kernel) v81886 v81887
theorem v20471 : checked 14 20471 = true := join 14 20471 (by decide +kernel) v40942 v40943
theorem v10235 : checked 13 10235 = true := join 13 10235 (by decide +kernel) v20470 v20471
theorem v5117 : checked 12 5117 = true := join 12 5117 (by decide +kernel) v10234 v10235
theorem v2558 : checked 11 2558 = true := join 11 2558 (by decide +kernel) v5116 v5117
theorem v10236 : checked 13 10236 = true := by decide +kernel
theorem v20474 : checked 14 20474 = true := by decide +kernel
theorem v40950 : checked 15 40950 = true := by decide +kernel
theorem v81902 : checked 16 81902 = true := by decide +kernel
theorem v163806 : checked 17 163806 = true := by decide +kernel
theorem v327614 : checked 18 327614 = true := by decide +kernel
theorem v655230 : checked 19 655230 = true := by decide +kernel
theorem v1310462 : checked 20 1310462 = true := by decide +kernel
theorem v2620926 : checked 21 2620926 = true := by decide +kernel
theorem v5241854 : checked 22 5241854 = true := by decide +kernel
theorem v10483710 : checked 23 10483710 = true := by decide +kernel
theorem v20967422 : checked 24 20967422 = true := by decide +kernel
theorem v41934846 : checked 25 41934846 = true := by decide +kernel
theorem v83869694 : checked 26 83869694 = true := by decide +kernel
theorem v167739390 : checked 27 167739390 = true := by decide +kernel
theorem v335478782 : checked 28 335478782 = true := by decide +kernel
theorem v335478783 : checked 28 335478783 = true := by decide +kernel
theorem v167739391 : checked 27 167739391 = true := join 27 167739391 (by decide +kernel) v335478782 v335478783
theorem v83869695 : checked 26 83869695 = true := join 26 83869695 (by decide +kernel) v167739390 v167739391
theorem v41934847 : checked 25 41934847 = true := join 25 41934847 (by decide +kernel) v83869694 v83869695
theorem v20967423 : checked 24 20967423 = true := join 24 20967423 (by decide +kernel) v41934846 v41934847
theorem v10483711 : checked 23 10483711 = true := join 23 10483711 (by decide +kernel) v20967422 v20967423
theorem v5241855 : checked 22 5241855 = true := join 22 5241855 (by decide +kernel) v10483710 v10483711
theorem v2620927 : checked 21 2620927 = true := join 21 2620927 (by decide +kernel) v5241854 v5241855
theorem v1310463 : checked 20 1310463 = true := join 20 1310463 (by decide +kernel) v2620926 v2620927
theorem v655231 : checked 19 655231 = true := join 19 655231 (by decide +kernel) v1310462 v1310463
theorem v327615 : checked 18 327615 = true := join 18 327615 (by decide +kernel) v655230 v655231
theorem v163807 : checked 17 163807 = true := join 17 163807 (by decide +kernel) v327614 v327615
theorem v81903 : checked 16 81903 = true := join 16 81903 (by decide +kernel) v163806 v163807
theorem v40951 : checked 15 40951 = true := join 15 40951 (by decide +kernel) v81902 v81903
theorem v20475 : checked 14 20475 = true := join 14 20475 (by decide +kernel) v40950 v40951
theorem v10237 : checked 13 10237 = true := join 13 10237 (by decide +kernel) v20474 v20475
theorem v5118 : checked 12 5118 = true := join 12 5118 (by decide +kernel) v10236 v10237
theorem v20476 : checked 14 20476 = true := by decide +kernel
theorem v40954 : checked 15 40954 = true := by decide +kernel
theorem v81910 : checked 16 81910 = true := by decide +kernel
theorem v163822 : checked 17 163822 = true := by decide +kernel
theorem v327646 : checked 18 327646 = true := by decide +kernel
theorem v655294 : checked 19 655294 = true := by decide +kernel
theorem v1310590 : checked 20 1310590 = true := by decide +kernel
theorem v2621182 : checked 21 2621182 = true := by decide +kernel
theorem v5242366 : checked 22 5242366 = true := by decide +kernel
theorem v10484734 : checked 23 10484734 = true := by decide +kernel
theorem v20969470 : checked 24 20969470 = true := by decide +kernel
theorem v41938942 : checked 25 41938942 = true := by decide +kernel
theorem v83877886 : checked 26 83877886 = true := by decide +kernel
theorem v167755774 : checked 27 167755774 = true := by decide +kernel
theorem v335511550 : checked 28 335511550 = true := by decide +kernel
theorem v335511551 : checked 28 335511551 = true := by decide +kernel
theorem v167755775 : checked 27 167755775 = true := join 27 167755775 (by decide +kernel) v335511550 v335511551
theorem v83877887 : checked 26 83877887 = true := join 26 83877887 (by decide +kernel) v167755774 v167755775
theorem v41938943 : checked 25 41938943 = true := join 25 41938943 (by decide +kernel) v83877886 v83877887
theorem v20969471 : checked 24 20969471 = true := join 24 20969471 (by decide +kernel) v41938942 v41938943
theorem v10484735 : checked 23 10484735 = true := join 23 10484735 (by decide +kernel) v20969470 v20969471
theorem v5242367 : checked 22 5242367 = true := join 22 5242367 (by decide +kernel) v10484734 v10484735
theorem v2621183 : checked 21 2621183 = true := join 21 2621183 (by decide +kernel) v5242366 v5242367
theorem v1310591 : checked 20 1310591 = true := join 20 1310591 (by decide +kernel) v2621182 v2621183
theorem v655295 : checked 19 655295 = true := join 19 655295 (by decide +kernel) v1310590 v1310591
theorem v327647 : checked 18 327647 = true := join 18 327647 (by decide +kernel) v655294 v655295
theorem v163823 : checked 17 163823 = true := join 17 163823 (by decide +kernel) v327646 v327647
theorem v81911 : checked 16 81911 = true := join 16 81911 (by decide +kernel) v163822 v163823
theorem v40955 : checked 15 40955 = true := join 15 40955 (by decide +kernel) v81910 v81911
theorem v20477 : checked 14 20477 = true := join 14 20477 (by decide +kernel) v40954 v40955
theorem v10238 : checked 13 10238 = true := join 13 10238 (by decide +kernel) v20476 v20477
theorem v40956 : checked 15 40956 = true := by decide +kernel
theorem v81914 : checked 16 81914 = true := by decide +kernel
theorem v163830 : checked 17 163830 = true := by decide +kernel
theorem v327662 : checked 18 327662 = true := by decide +kernel
theorem v655326 : checked 19 655326 = true := by decide +kernel
theorem v1310654 : checked 20 1310654 = true := by decide +kernel
theorem v2621310 : checked 21 2621310 = true := by decide +kernel
theorem v5242622 : checked 22 5242622 = true := by decide +kernel
theorem v10485246 : checked 23 10485246 = true := by decide +kernel
theorem v20970494 : checked 24 20970494 = true := by decide +kernel
theorem v41940990 : checked 25 41940990 = true := by decide +kernel
theorem v83881982 : checked 26 83881982 = true := by decide +kernel
theorem v167763966 : checked 27 167763966 = true := by decide +kernel
theorem v335527934 : checked 28 335527934 = true := by decide +kernel
theorem v671055870 : checked 29 671055870 = true := by decide +kernel
theorem v671055871 : checked 29 671055871 = true := by decide +kernel
theorem v335527935 : checked 28 335527935 = true := join 28 335527935 (by decide +kernel) v671055870 v671055871
theorem v167763967 : checked 27 167763967 = true := join 27 167763967 (by decide +kernel) v335527934 v335527935
theorem v83881983 : checked 26 83881983 = true := join 26 83881983 (by decide +kernel) v167763966 v167763967
theorem v41940991 : checked 25 41940991 = true := join 25 41940991 (by decide +kernel) v83881982 v83881983
theorem v20970495 : checked 24 20970495 = true := join 24 20970495 (by decide +kernel) v41940990 v41940991
theorem v10485247 : checked 23 10485247 = true := join 23 10485247 (by decide +kernel) v20970494 v20970495
theorem v5242623 : checked 22 5242623 = true := join 22 5242623 (by decide +kernel) v10485246 v10485247
theorem v2621311 : checked 21 2621311 = true := join 21 2621311 (by decide +kernel) v5242622 v5242623
theorem v1310655 : checked 20 1310655 = true := join 20 1310655 (by decide +kernel) v2621310 v2621311
theorem v655327 : checked 19 655327 = true := join 19 655327 (by decide +kernel) v1310654 v1310655
theorem v327663 : checked 18 327663 = true := join 18 327663 (by decide +kernel) v655326 v655327
theorem v163831 : checked 17 163831 = true := join 17 163831 (by decide +kernel) v327662 v327663
theorem v81915 : checked 16 81915 = true := join 16 81915 (by decide +kernel) v163830 v163831
theorem v40957 : checked 15 40957 = true := join 15 40957 (by decide +kernel) v81914 v81915
theorem v20478 : checked 14 20478 = true := join 14 20478 (by decide +kernel) v40956 v40957

end Erdos789
