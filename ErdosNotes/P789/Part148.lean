import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v67108844 : checked 25 67108844 = true := by decide +kernel
theorem v134217690 : checked 26 134217690 = true := by decide +kernel
theorem v268435382 : checked 27 268435382 = true := by decide +kernel
theorem v536870766 : checked 28 536870766 = true := by decide +kernel
theorem v1073741534 : checked 29 1073741534 = true := by decide +kernel
theorem v2147483070 : checked 30 2147483070 = true := by decide +kernel
theorem v4294966142 : checked 31 4294966142 = true := by decide +kernel
theorem v8589932286 : checked 32 8589932286 = true := by decide +kernel
theorem v17179864574 : checked 33 17179864574 = true := by decide +kernel
theorem v34359729150 : checked 34 34359729150 = true := by decide +kernel
theorem v68719458302 : checked 35 68719458302 = true := by decide +kernel
theorem v137438916606 : checked 36 137438916606 = true := by decide +kernel
theorem v274877833214 : checked 37 274877833214 = true := by decide +kernel
theorem v549755666430 : checked 38 549755666430 = true := by decide +kernel
theorem v1099511332862 : checked 39 1099511332862 = true := by decide +kernel
theorem v1099511332863 : checked 39 1099511332863 = true := by decide +kernel
theorem v549755666431 : checked 38 549755666431 = true := join 38 549755666431 (by decide +kernel) v1099511332862 v1099511332863
theorem v274877833215 : checked 37 274877833215 = true := join 37 274877833215 (by decide +kernel) v549755666430 v549755666431
theorem v137438916607 : checked 36 137438916607 = true := join 36 137438916607 (by decide +kernel) v274877833214 v274877833215
theorem v68719458303 : checked 35 68719458303 = true := join 35 68719458303 (by decide +kernel) v137438916606 v137438916607
theorem v34359729151 : checked 34 34359729151 = true := join 34 34359729151 (by decide +kernel) v68719458302 v68719458303
theorem v17179864575 : checked 33 17179864575 = true := join 33 17179864575 (by decide +kernel) v34359729150 v34359729151
theorem v8589932287 : checked 32 8589932287 = true := join 32 8589932287 (by decide +kernel) v17179864574 v17179864575
theorem v4294966143 : checked 31 4294966143 = true := join 31 4294966143 (by decide +kernel) v8589932286 v8589932287
theorem v2147483071 : checked 30 2147483071 = true := join 30 2147483071 (by decide +kernel) v4294966142 v4294966143
theorem v1073741535 : checked 29 1073741535 = true := join 29 1073741535 (by decide +kernel) v2147483070 v2147483071
theorem v536870767 : checked 28 536870767 = true := join 28 536870767 (by decide +kernel) v1073741534 v1073741535
theorem v268435383 : checked 27 268435383 = true := join 27 268435383 (by decide +kernel) v536870766 v536870767
theorem v134217691 : checked 26 134217691 = true := join 26 134217691 (by decide +kernel) v268435382 v268435383
theorem v67108845 : checked 25 67108845 = true := join 25 67108845 (by decide +kernel) v134217690 v134217691
theorem v33554422 : checked 24 33554422 = true := join 24 33554422 (by decide +kernel) v67108844 v67108845
theorem v134217692 : checked 26 134217692 = true := by decide +kernel
theorem v268435386 : checked 27 268435386 = true := by decide +kernel
theorem v536870774 : checked 28 536870774 = true := by decide +kernel
theorem v1073741550 : checked 29 1073741550 = true := by decide +kernel
theorem v2147483102 : checked 30 2147483102 = true := by decide +kernel
theorem v4294966206 : checked 31 4294966206 = true := by decide +kernel
theorem v8589932414 : checked 32 8589932414 = true := by decide +kernel
theorem v17179864830 : checked 33 17179864830 = true := by decide +kernel
theorem v34359729662 : checked 34 34359729662 = true := by decide +kernel
theorem v68719459326 : checked 35 68719459326 = true := by decide +kernel
theorem v137438918654 : checked 36 137438918654 = true := by decide +kernel
theorem v274877837310 : checked 37 274877837310 = true := by decide +kernel
theorem v549755674622 : checked 38 549755674622 = true := by decide +kernel
theorem v1099511349246 : checked 39 1099511349246 = true := by decide +kernel
theorem v2199022698494 : checked 40 2199022698494 = true := by decide +kernel
theorem v4398045396990 : checked 41 4398045396990 = true := by decide +kernel
theorem v8796090793982 : checked 42 8796090793982 = true := by decide +kernel
theorem v8796090793983 : checked 42 8796090793983 = true := by decide +kernel
theorem v4398045396991 : checked 41 4398045396991 = true := join 41 4398045396991 (by decide +kernel) v8796090793982 v8796090793983
theorem v2199022698495 : checked 40 2199022698495 = true := join 40 2199022698495 (by decide +kernel) v4398045396990 v4398045396991
theorem v1099511349247 : checked 39 1099511349247 = true := join 39 1099511349247 (by decide +kernel) v2199022698494 v2199022698495
theorem v549755674623 : checked 38 549755674623 = true := join 38 549755674623 (by decide +kernel) v1099511349246 v1099511349247
theorem v274877837311 : checked 37 274877837311 = true := join 37 274877837311 (by decide +kernel) v549755674622 v549755674623
theorem v137438918655 : checked 36 137438918655 = true := join 36 137438918655 (by decide +kernel) v274877837310 v274877837311
theorem v68719459327 : checked 35 68719459327 = true := join 35 68719459327 (by decide +kernel) v137438918654 v137438918655
theorem v34359729663 : checked 34 34359729663 = true := join 34 34359729663 (by decide +kernel) v68719459326 v68719459327
theorem v17179864831 : checked 33 17179864831 = true := join 33 17179864831 (by decide +kernel) v34359729662 v34359729663
theorem v8589932415 : checked 32 8589932415 = true := join 32 8589932415 (by decide +kernel) v17179864830 v17179864831
theorem v4294966207 : checked 31 4294966207 = true := join 31 4294966207 (by decide +kernel) v8589932414 v8589932415
theorem v2147483103 : checked 30 2147483103 = true := join 30 2147483103 (by decide +kernel) v4294966206 v4294966207
theorem v1073741551 : checked 29 1073741551 = true := join 29 1073741551 (by decide +kernel) v2147483102 v2147483103
theorem v536870775 : checked 28 536870775 = true := join 28 536870775 (by decide +kernel) v1073741550 v1073741551
theorem v268435387 : checked 27 268435387 = true := join 27 268435387 (by decide +kernel) v536870774 v536870775
theorem v134217693 : checked 26 134217693 = true := join 26 134217693 (by decide +kernel) v268435386 v268435387
theorem v67108846 : checked 25 67108846 = true := join 25 67108846 (by decide +kernel) v134217692 v134217693
theorem v268435388 : checked 27 268435388 = true := by decide +kernel
theorem v536870778 : checked 28 536870778 = true := by decide +kernel
theorem v1073741558 : checked 29 1073741558 = true := by decide +kernel
theorem v2147483118 : checked 30 2147483118 = true := by decide +kernel
theorem v4294966238 : checked 31 4294966238 = true := by decide +kernel
theorem v8589932478 : checked 32 8589932478 = true := by decide +kernel
theorem v17179864958 : checked 33 17179864958 = true := by decide +kernel
theorem v34359729918 : checked 34 34359729918 = true := by decide +kernel
theorem v68719459838 : checked 35 68719459838 = true := by decide +kernel
theorem v137438919678 : checked 36 137438919678 = true := by decide +kernel
theorem v274877839358 : checked 37 274877839358 = true := by decide +kernel
theorem v549755678718 : checked 38 549755678718 = true := by decide +kernel
theorem v1099511357438 : checked 39 1099511357438 = true := by decide +kernel
theorem v2199022714878 : checked 40 2199022714878 = true := by decide +kernel
theorem v4398045429758 : checked 41 4398045429758 = true := by decide +kernel
theorem v4398045429759 : checked 41 4398045429759 = true := by decide +kernel
theorem v2199022714879 : checked 40 2199022714879 = true := join 40 2199022714879 (by decide +kernel) v4398045429758 v4398045429759
theorem v1099511357439 : checked 39 1099511357439 = true := join 39 1099511357439 (by decide +kernel) v2199022714878 v2199022714879
theorem v549755678719 : checked 38 549755678719 = true := join 38 549755678719 (by decide +kernel) v1099511357438 v1099511357439
theorem v274877839359 : checked 37 274877839359 = true := join 37 274877839359 (by decide +kernel) v549755678718 v549755678719
theorem v137438919679 : checked 36 137438919679 = true := join 36 137438919679 (by decide +kernel) v274877839358 v274877839359
theorem v68719459839 : checked 35 68719459839 = true := join 35 68719459839 (by decide +kernel) v137438919678 v137438919679
theorem v34359729919 : checked 34 34359729919 = true := join 34 34359729919 (by decide +kernel) v68719459838 v68719459839
theorem v17179864959 : checked 33 17179864959 = true := join 33 17179864959 (by decide +kernel) v34359729918 v34359729919
theorem v8589932479 : checked 32 8589932479 = true := join 32 8589932479 (by decide +kernel) v17179864958 v17179864959
theorem v4294966239 : checked 31 4294966239 = true := join 31 4294966239 (by decide +kernel) v8589932478 v8589932479
theorem v2147483119 : checked 30 2147483119 = true := join 30 2147483119 (by decide +kernel) v4294966238 v4294966239
theorem v1073741559 : checked 29 1073741559 = true := join 29 1073741559 (by decide +kernel) v2147483118 v2147483119
theorem v536870779 : checked 28 536870779 = true := join 28 536870779 (by decide +kernel) v1073741558 v1073741559
theorem v268435389 : checked 27 268435389 = true := join 27 268435389 (by decide +kernel) v536870778 v536870779
theorem v134217694 : checked 26 134217694 = true := join 26 134217694 (by decide +kernel) v268435388 v268435389
theorem v536870780 : checked 28 536870780 = true := by decide +kernel
theorem v1073741562 : checked 29 1073741562 = true := by decide +kernel
theorem v2147483126 : checked 30 2147483126 = true := by decide +kernel
theorem v4294966254 : checked 31 4294966254 = true := by decide +kernel
theorem v8589932510 : checked 32 8589932510 = true := by decide +kernel
theorem v17179865022 : checked 33 17179865022 = true := by decide +kernel
theorem v34359730046 : checked 34 34359730046 = true := by decide +kernel
theorem v68719460094 : checked 35 68719460094 = true := by decide +kernel
theorem v137438920190 : checked 36 137438920190 = true := by decide +kernel
theorem v274877840382 : checked 37 274877840382 = true := by decide +kernel
theorem v549755680766 : checked 38 549755680766 = true := by decide +kernel
theorem v1099511361534 : checked 39 1099511361534 = true := by decide +kernel
theorem v2199022723070 : checked 40 2199022723070 = true := by decide +kernel
theorem v4398045446142 : checked 41 4398045446142 = true := by decide +kernel
theorem v4398045446143 : checked 41 4398045446143 = true := by decide +kernel
theorem v2199022723071 : checked 40 2199022723071 = true := join 40 2199022723071 (by decide +kernel) v4398045446142 v4398045446143
theorem v1099511361535 : checked 39 1099511361535 = true := join 39 1099511361535 (by decide +kernel) v2199022723070 v2199022723071
theorem v549755680767 : checked 38 549755680767 = true := join 38 549755680767 (by decide +kernel) v1099511361534 v1099511361535
theorem v274877840383 : checked 37 274877840383 = true := join 37 274877840383 (by decide +kernel) v549755680766 v549755680767
theorem v137438920191 : checked 36 137438920191 = true := join 36 137438920191 (by decide +kernel) v274877840382 v274877840383
theorem v68719460095 : checked 35 68719460095 = true := join 35 68719460095 (by decide +kernel) v137438920190 v137438920191
theorem v34359730047 : checked 34 34359730047 = true := join 34 34359730047 (by decide +kernel) v68719460094 v68719460095
theorem v17179865023 : checked 33 17179865023 = true := join 33 17179865023 (by decide +kernel) v34359730046 v34359730047
theorem v8589932511 : checked 32 8589932511 = true := join 32 8589932511 (by decide +kernel) v17179865022 v17179865023
theorem v4294966255 : checked 31 4294966255 = true := join 31 4294966255 (by decide +kernel) v8589932510 v8589932511
theorem v2147483127 : checked 30 2147483127 = true := join 30 2147483127 (by decide +kernel) v4294966254 v4294966255
theorem v1073741563 : checked 29 1073741563 = true := join 29 1073741563 (by decide +kernel) v2147483126 v2147483127
theorem v536870781 : checked 28 536870781 = true := join 28 536870781 (by decide +kernel) v1073741562 v1073741563
theorem v268435390 : checked 27 268435390 = true := join 27 268435390 (by decide +kernel) v536870780 v536870781
theorem v1073741564 : checked 29 1073741564 = true := by decide +kernel
theorem v2147483130 : checked 30 2147483130 = true := by decide +kernel
theorem v4294966262 : checked 31 4294966262 = true := by decide +kernel
theorem v8589932526 : checked 32 8589932526 = true := by decide +kernel
theorem v17179865054 : checked 33 17179865054 = true := by decide +kernel
theorem v34359730110 : checked 34 34359730110 = true := by decide +kernel
theorem v68719460222 : checked 35 68719460222 = true := by decide +kernel
theorem v137438920446 : checked 36 137438920446 = true := by decide +kernel
theorem v274877840894 : checked 37 274877840894 = true := by decide +kernel
theorem v549755681790 : checked 38 549755681790 = true := by decide +kernel
theorem v1099511363582 : checked 39 1099511363582 = true := by decide +kernel
theorem v2199022727166 : checked 40 2199022727166 = true := by decide +kernel
theorem v4398045454334 : checked 41 4398045454334 = true := by decide +kernel
theorem v4398045454335 : checked 41 4398045454335 = true := by decide +kernel
theorem v2199022727167 : checked 40 2199022727167 = true := join 40 2199022727167 (by decide +kernel) v4398045454334 v4398045454335
theorem v1099511363583 : checked 39 1099511363583 = true := join 39 1099511363583 (by decide +kernel) v2199022727166 v2199022727167
theorem v549755681791 : checked 38 549755681791 = true := join 38 549755681791 (by decide +kernel) v1099511363582 v1099511363583
theorem v274877840895 : checked 37 274877840895 = true := join 37 274877840895 (by decide +kernel) v549755681790 v549755681791
theorem v137438920447 : checked 36 137438920447 = true := join 36 137438920447 (by decide +kernel) v274877840894 v274877840895
theorem v68719460223 : checked 35 68719460223 = true := join 35 68719460223 (by decide +kernel) v137438920446 v137438920447
theorem v34359730111 : checked 34 34359730111 = true := join 34 34359730111 (by decide +kernel) v68719460222 v68719460223
theorem v17179865055 : checked 33 17179865055 = true := join 33 17179865055 (by decide +kernel) v34359730110 v34359730111
theorem v8589932527 : checked 32 8589932527 = true := join 32 8589932527 (by decide +kernel) v17179865054 v17179865055
theorem v4294966263 : checked 31 4294966263 = true := join 31 4294966263 (by decide +kernel) v8589932526 v8589932527
theorem v2147483131 : checked 30 2147483131 = true := join 30 2147483131 (by decide +kernel) v4294966262 v4294966263
theorem v1073741565 : checked 29 1073741565 = true := join 29 1073741565 (by decide +kernel) v2147483130 v2147483131
theorem v536870782 : checked 28 536870782 = true := join 28 536870782 (by decide +kernel) v1073741564 v1073741565
theorem v2147483132 : checked 30 2147483132 = true := by decide +kernel
theorem v4294966266 : checked 31 4294966266 = true := by decide +kernel
theorem v8589932534 : checked 32 8589932534 = true := by decide +kernel
theorem v17179865070 : checked 33 17179865070 = true := by decide +kernel
theorem v34359730142 : checked 34 34359730142 = true := by decide +kernel
theorem v68719460286 : checked 35 68719460286 = true := by decide +kernel
theorem v137438920574 : checked 36 137438920574 = true := by decide +kernel
theorem v274877841150 : checked 37 274877841150 = true := by decide +kernel
theorem v549755682302 : checked 38 549755682302 = true := by decide +kernel
theorem v1099511364606 : checked 39 1099511364606 = true := by decide +kernel
theorem v2199022729214 : checked 40 2199022729214 = true := by decide +kernel
theorem v4398045458430 : checked 41 4398045458430 = true := by decide +kernel
theorem v8796090916862 : checked 42 8796090916862 = true := by decide +kernel
theorem v8796090916863 : checked 42 8796090916863 = true := by decide +kernel
theorem v4398045458431 : checked 41 4398045458431 = true := join 41 4398045458431 (by decide +kernel) v8796090916862 v8796090916863
theorem v2199022729215 : checked 40 2199022729215 = true := join 40 2199022729215 (by decide +kernel) v4398045458430 v4398045458431
theorem v1099511364607 : checked 39 1099511364607 = true := join 39 1099511364607 (by decide +kernel) v2199022729214 v2199022729215
theorem v549755682303 : checked 38 549755682303 = true := join 38 549755682303 (by decide +kernel) v1099511364606 v1099511364607
theorem v274877841151 : checked 37 274877841151 = true := join 37 274877841151 (by decide +kernel) v549755682302 v549755682303
theorem v137438920575 : checked 36 137438920575 = true := join 36 137438920575 (by decide +kernel) v274877841150 v274877841151
theorem v68719460287 : checked 35 68719460287 = true := join 35 68719460287 (by decide +kernel) v137438920574 v137438920575
theorem v34359730143 : checked 34 34359730143 = true := join 34 34359730143 (by decide +kernel) v68719460286 v68719460287
theorem v17179865071 : checked 33 17179865071 = true := join 33 17179865071 (by decide +kernel) v34359730142 v34359730143
theorem v8589932535 : checked 32 8589932535 = true := join 32 8589932535 (by decide +kernel) v17179865070 v17179865071
theorem v4294966267 : checked 31 4294966267 = true := join 31 4294966267 (by decide +kernel) v8589932534 v8589932535
theorem v2147483133 : checked 30 2147483133 = true := join 30 2147483133 (by decide +kernel) v4294966266 v4294966267
theorem v1073741566 : checked 29 1073741566 = true := join 29 1073741566 (by decide +kernel) v2147483132 v2147483133

end Erdos789
