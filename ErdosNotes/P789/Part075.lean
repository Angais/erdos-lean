import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v15864 : checked 13 15864 = true := by decide +kernel
theorem v31730 : checked 14 31730 = true := by decide +kernel
theorem v63462 : checked 15 63462 = true := by decide +kernel
theorem v126926 : checked 16 126926 = true := by decide +kernel
theorem v253854 : checked 17 253854 = true := by decide +kernel
theorem v507710 : checked 18 507710 = true := by decide +kernel
theorem v1015422 : checked 19 1015422 = true := by decide +kernel
theorem v2030846 : checked 20 2030846 = true := by decide +kernel
theorem v2030847 : checked 20 2030847 = true := by decide +kernel
theorem v1015423 : checked 19 1015423 = true := join 19 1015423 (by decide +kernel) v2030846 v2030847
theorem v507711 : checked 18 507711 = true := join 18 507711 (by decide +kernel) v1015422 v1015423
theorem v253855 : checked 17 253855 = true := join 17 253855 (by decide +kernel) v507710 v507711
theorem v126927 : checked 16 126927 = true := join 16 126927 (by decide +kernel) v253854 v253855
theorem v63463 : checked 15 63463 = true := join 15 63463 (by decide +kernel) v126926 v126927
theorem v31731 : checked 14 31731 = true := join 14 31731 (by decide +kernel) v63462 v63463
theorem v15865 : checked 13 15865 = true := join 13 15865 (by decide +kernel) v31730 v31731
theorem v7932 : checked 12 7932 = true := join 12 7932 (by decide +kernel) v15864 v15865
theorem v31732 : checked 14 31732 = true := by decide +kernel
theorem v63466 : checked 15 63466 = true := by decide +kernel
theorem v126934 : checked 16 126934 = true := by decide +kernel
theorem v253870 : checked 17 253870 = true := by decide +kernel
theorem v507742 : checked 18 507742 = true := by decide +kernel
theorem v1015486 : checked 19 1015486 = true := by decide +kernel
theorem v2030974 : checked 20 2030974 = true := by decide +kernel
theorem v4061950 : checked 21 4061950 = true := by decide +kernel
theorem v8123902 : checked 22 8123902 = true := by decide +kernel
theorem v16247806 : checked 23 16247806 = true := by decide +kernel
theorem v16247807 : checked 23 16247807 = true := by decide +kernel
theorem v8123903 : checked 22 8123903 = true := join 22 8123903 (by decide +kernel) v16247806 v16247807
theorem v4061951 : checked 21 4061951 = true := join 21 4061951 (by decide +kernel) v8123902 v8123903
theorem v2030975 : checked 20 2030975 = true := join 20 2030975 (by decide +kernel) v4061950 v4061951
theorem v1015487 : checked 19 1015487 = true := join 19 1015487 (by decide +kernel) v2030974 v2030975
theorem v507743 : checked 18 507743 = true := join 18 507743 (by decide +kernel) v1015486 v1015487
theorem v253871 : checked 17 253871 = true := join 17 253871 (by decide +kernel) v507742 v507743
theorem v126935 : checked 16 126935 = true := join 16 126935 (by decide +kernel) v253870 v253871
theorem v63467 : checked 15 63467 = true := join 15 63467 (by decide +kernel) v126934 v126935
theorem v31733 : checked 14 31733 = true := join 14 31733 (by decide +kernel) v63466 v63467
theorem v15866 : checked 13 15866 = true := join 13 15866 (by decide +kernel) v31732 v31733
theorem v63468 : checked 15 63468 = true := by decide +kernel
theorem v126938 : checked 16 126938 = true := by decide +kernel
theorem v253878 : checked 17 253878 = true := by decide +kernel
theorem v507758 : checked 18 507758 = true := by decide +kernel
theorem v1015518 : checked 19 1015518 = true := by decide +kernel
theorem v2031038 : checked 20 2031038 = true := by decide +kernel
theorem v4062078 : checked 21 4062078 = true := by decide +kernel
theorem v8124158 : checked 22 8124158 = true := by decide +kernel
theorem v16248318 : checked 23 16248318 = true := by decide +kernel
theorem v32496638 : checked 24 32496638 = true := by decide +kernel
theorem v32496639 : checked 24 32496639 = true := by decide +kernel
theorem v16248319 : checked 23 16248319 = true := join 23 16248319 (by decide +kernel) v32496638 v32496639
theorem v8124159 : checked 22 8124159 = true := join 22 8124159 (by decide +kernel) v16248318 v16248319
theorem v4062079 : checked 21 4062079 = true := join 21 4062079 (by decide +kernel) v8124158 v8124159
theorem v2031039 : checked 20 2031039 = true := join 20 2031039 (by decide +kernel) v4062078 v4062079
theorem v1015519 : checked 19 1015519 = true := join 19 1015519 (by decide +kernel) v2031038 v2031039
theorem v507759 : checked 18 507759 = true := join 18 507759 (by decide +kernel) v1015518 v1015519
theorem v253879 : checked 17 253879 = true := join 17 253879 (by decide +kernel) v507758 v507759
theorem v126939 : checked 16 126939 = true := join 16 126939 (by decide +kernel) v253878 v253879
theorem v63469 : checked 15 63469 = true := join 15 63469 (by decide +kernel) v126938 v126939
theorem v31734 : checked 14 31734 = true := join 14 31734 (by decide +kernel) v63468 v63469
theorem v126940 : checked 16 126940 = true := by decide +kernel
theorem v253882 : checked 17 253882 = true := by decide +kernel
theorem v507766 : checked 18 507766 = true := by decide +kernel
theorem v1015534 : checked 19 1015534 = true := by decide +kernel
theorem v2031070 : checked 20 2031070 = true := by decide +kernel
theorem v4062142 : checked 21 4062142 = true := by decide +kernel
theorem v8124286 : checked 22 8124286 = true := by decide +kernel
theorem v16248574 : checked 23 16248574 = true := by decide +kernel
theorem v32497150 : checked 24 32497150 = true := by decide +kernel
theorem v64994302 : checked 25 64994302 = true := by decide +kernel
theorem v64994303 : checked 25 64994303 = true := by decide +kernel
theorem v32497151 : checked 24 32497151 = true := join 24 32497151 (by decide +kernel) v64994302 v64994303
theorem v16248575 : checked 23 16248575 = true := join 23 16248575 (by decide +kernel) v32497150 v32497151
theorem v8124287 : checked 22 8124287 = true := join 22 8124287 (by decide +kernel) v16248574 v16248575
theorem v4062143 : checked 21 4062143 = true := join 21 4062143 (by decide +kernel) v8124286 v8124287
theorem v2031071 : checked 20 2031071 = true := join 20 2031071 (by decide +kernel) v4062142 v4062143
theorem v1015535 : checked 19 1015535 = true := join 19 1015535 (by decide +kernel) v2031070 v2031071
theorem v507767 : checked 18 507767 = true := join 18 507767 (by decide +kernel) v1015534 v1015535
theorem v253883 : checked 17 253883 = true := join 17 253883 (by decide +kernel) v507766 v507767
theorem v126941 : checked 16 126941 = true := join 16 126941 (by decide +kernel) v253882 v253883
theorem v63470 : checked 15 63470 = true := join 15 63470 (by decide +kernel) v126940 v126941
theorem v253884 : checked 17 253884 = true := by decide +kernel
theorem v507770 : checked 18 507770 = true := by decide +kernel
theorem v1015542 : checked 19 1015542 = true := by decide +kernel
theorem v2031086 : checked 20 2031086 = true := by decide +kernel
theorem v4062174 : checked 21 4062174 = true := by decide +kernel
theorem v4062175 : checked 21 4062175 = true := by decide +kernel
theorem v2031087 : checked 20 2031087 = true := join 20 2031087 (by decide +kernel) v4062174 v4062175
theorem v1015543 : checked 19 1015543 = true := join 19 1015543 (by decide +kernel) v2031086 v2031087
theorem v507771 : checked 18 507771 = true := join 18 507771 (by decide +kernel) v1015542 v1015543
theorem v253885 : checked 17 253885 = true := join 17 253885 (by decide +kernel) v507770 v507771
theorem v126942 : checked 16 126942 = true := join 16 126942 (by decide +kernel) v253884 v253885
theorem v507772 : checked 18 507772 = true := by decide +kernel
theorem v1015546 : checked 19 1015546 = true := by decide +kernel
theorem v2031094 : checked 20 2031094 = true := by decide +kernel
theorem v4062190 : checked 21 4062190 = true := by decide +kernel
theorem v8124382 : checked 22 8124382 = true := by decide +kernel
theorem v8124383 : checked 22 8124383 = true := by decide +kernel
theorem v4062191 : checked 21 4062191 = true := join 21 4062191 (by decide +kernel) v8124382 v8124383
theorem v2031095 : checked 20 2031095 = true := join 20 2031095 (by decide +kernel) v4062190 v4062191
theorem v1015547 : checked 19 1015547 = true := join 19 1015547 (by decide +kernel) v2031094 v2031095
theorem v507773 : checked 18 507773 = true := join 18 507773 (by decide +kernel) v1015546 v1015547
theorem v253886 : checked 17 253886 = true := join 17 253886 (by decide +kernel) v507772 v507773
theorem v1015548 : checked 19 1015548 = true := by decide +kernel
theorem v1015549 : checked 19 1015549 = true := by decide +kernel
theorem v507774 : checked 18 507774 = true := join 18 507774 (by decide +kernel) v1015548 v1015549
theorem v1015550 : checked 19 1015550 = true := by decide +kernel
theorem v2031102 : checked 20 2031102 = true := by decide +kernel
theorem v8124412 : checked 22 8124412 = true := by decide +kernel
theorem v16248826 : checked 23 16248826 = true := by decide +kernel
theorem v32497654 : checked 24 32497654 = true := by decide +kernel
theorem v64995310 : checked 25 64995310 = true := by decide +kernel
theorem v129990622 : checked 26 129990622 = true := by decide +kernel
theorem v129990623 : checked 26 129990623 = true := by decide +kernel
theorem v64995311 : checked 25 64995311 = true := join 25 64995311 (by decide +kernel) v129990622 v129990623
theorem v32497655 : checked 24 32497655 = true := join 24 32497655 (by decide +kernel) v64995310 v64995311
theorem v16248827 : checked 23 16248827 = true := join 23 16248827 (by decide +kernel) v32497654 v32497655
theorem v8124413 : checked 22 8124413 = true := join 22 8124413 (by decide +kernel) v16248826 v16248827
theorem v4062206 : checked 21 4062206 = true := join 21 4062206 (by decide +kernel) v8124412 v8124413
theorem v8124414 : checked 22 8124414 = true := by decide +kernel
theorem v16248830 : checked 23 16248830 = true := by decide +kernel
theorem v64995324 : checked 25 64995324 = true := by decide +kernel
theorem v129990650 : checked 26 129990650 = true := by decide +kernel
theorem v259981302 : checked 27 259981302 = true := by decide +kernel
theorem v519962606 : checked 28 519962606 = true := by decide +kernel
theorem v519962607 : checked 28 519962607 = true := by decide +kernel
theorem v259981303 : checked 27 259981303 = true := join 27 259981303 (by decide +kernel) v519962606 v519962607
theorem v129990651 : checked 26 129990651 = true := join 26 129990651 (by decide +kernel) v259981302 v259981303
theorem v64995325 : checked 25 64995325 = true := join 25 64995325 (by decide +kernel) v129990650 v129990651
theorem v32497662 : checked 24 32497662 = true := join 24 32497662 (by decide +kernel) v64995324 v64995325
theorem v64995326 : checked 25 64995326 = true := by decide +kernel
theorem v129990654 : checked 26 129990654 = true := by decide +kernel
theorem v259981310 : checked 27 259981310 = true := by decide +kernel
theorem v519962622 : checked 28 519962622 = true := by decide +kernel
theorem v1039925246 : checked 29 1039925246 = true := by decide +kernel
theorem v2079850494 : checked 30 2079850494 = true := by decide +kernel
theorem v4159700990 : checked 31 4159700990 = true := by decide +kernel
theorem v8319401982 : checked 32 8319401982 = true := by decide +kernel
theorem v16638803966 : checked 33 16638803966 = true := by decide +kernel
theorem v33277607934 : checked 34 33277607934 = true := by decide +kernel
theorem v66555215870 : checked 35 66555215870 = true := by decide +kernel
theorem v133110431742 : checked 36 133110431742 = true := by decide +kernel
theorem v266220863486 : checked 37 266220863486 = true := by decide +kernel
theorem v532441726974 : checked 38 532441726974 = true := by decide +kernel
theorem v1064883453950 : checked 39 1064883453950 = true := by decide +kernel
theorem v2129766907902 : checked 40 2129766907902 = true := by decide +kernel
theorem v4259533815806 : checked 41 4259533815806 = true := by decide +kernel
theorem v8519067631614 : checked 42 8519067631614 = true := by decide +kernel
theorem v17038135263230 : checked 43 17038135263230 = true := by decide +kernel
theorem v34076270526462 : checked 44 34076270526462 = true := by decide +kernel
theorem v68152541052926 : checked 45 68152541052926 = true := by decide +kernel
theorem v136305082105854 : checked 46 136305082105854 = true := by decide +kernel
theorem v272610164211710 : checked 47 272610164211710 = true := by decide +kernel
theorem v272610164211711 : checked 47 272610164211711 = true := by decide +kernel
theorem v136305082105855 : checked 46 136305082105855 = true := join 46 136305082105855 (by decide +kernel) v272610164211710 v272610164211711
theorem v68152541052927 : checked 45 68152541052927 = true := join 45 68152541052927 (by decide +kernel) v136305082105854 v136305082105855
theorem v34076270526463 : checked 44 34076270526463 = true := join 44 34076270526463 (by decide +kernel) v68152541052926 v68152541052927
theorem v17038135263231 : checked 43 17038135263231 = true := join 43 17038135263231 (by decide +kernel) v34076270526462 v34076270526463
theorem v8519067631615 : checked 42 8519067631615 = true := join 42 8519067631615 (by decide +kernel) v17038135263230 v17038135263231
theorem v4259533815807 : checked 41 4259533815807 = true := join 41 4259533815807 (by decide +kernel) v8519067631614 v8519067631615
theorem v2129766907903 : checked 40 2129766907903 = true := join 40 2129766907903 (by decide +kernel) v4259533815806 v4259533815807
theorem v1064883453951 : checked 39 1064883453951 = true := join 39 1064883453951 (by decide +kernel) v2129766907902 v2129766907903
theorem v532441726975 : checked 38 532441726975 = true := join 38 532441726975 (by decide +kernel) v1064883453950 v1064883453951
theorem v266220863487 : checked 37 266220863487 = true := join 37 266220863487 (by decide +kernel) v532441726974 v532441726975
theorem v133110431743 : checked 36 133110431743 = true := join 36 133110431743 (by decide +kernel) v266220863486 v266220863487
theorem v66555215871 : checked 35 66555215871 = true := join 35 66555215871 (by decide +kernel) v133110431742 v133110431743
theorem v33277607935 : checked 34 33277607935 = true := join 34 33277607935 (by decide +kernel) v66555215870 v66555215871
theorem v16638803967 : checked 33 16638803967 = true := join 33 16638803967 (by decide +kernel) v33277607934 v33277607935
theorem v8319401983 : checked 32 8319401983 = true := join 32 8319401983 (by decide +kernel) v16638803966 v16638803967
theorem v4159700991 : checked 31 4159700991 = true := join 31 4159700991 (by decide +kernel) v8319401982 v8319401983
theorem v2079850495 : checked 30 2079850495 = true := join 30 2079850495 (by decide +kernel) v4159700990 v4159700991
theorem v1039925247 : checked 29 1039925247 = true := join 29 1039925247 (by decide +kernel) v2079850494 v2079850495
theorem v519962623 : checked 28 519962623 = true := join 28 519962623 (by decide +kernel) v1039925246 v1039925247
theorem v259981311 : checked 27 259981311 = true := join 27 259981311 (by decide +kernel) v519962622 v519962623
theorem v129990655 : checked 26 129990655 = true := join 26 129990655 (by decide +kernel) v259981310 v259981311
theorem v64995327 : checked 25 64995327 = true := join 25 64995327 (by decide +kernel) v129990654 v129990655
theorem v32497663 : checked 24 32497663 = true := join 24 32497663 (by decide +kernel) v64995326 v64995327
theorem v16248831 : checked 23 16248831 = true := join 23 16248831 (by decide +kernel) v32497662 v32497663
theorem v8124415 : checked 22 8124415 = true := join 22 8124415 (by decide +kernel) v16248830 v16248831
theorem v4062207 : checked 21 4062207 = true := join 21 4062207 (by decide +kernel) v8124414 v8124415
theorem v2031103 : checked 20 2031103 = true := join 20 2031103 (by decide +kernel) v4062206 v4062207
theorem v1015551 : checked 19 1015551 = true := join 19 1015551 (by decide +kernel) v2031102 v2031103
theorem v507775 : checked 18 507775 = true := join 18 507775 (by decide +kernel) v1015550 v1015551
theorem v253887 : checked 17 253887 = true := join 17 253887 (by decide +kernel) v507774 v507775
theorem v126943 : checked 16 126943 = true := join 16 126943 (by decide +kernel) v253886 v253887
theorem v63471 : checked 15 63471 = true := join 15 63471 (by decide +kernel) v126942 v126943
theorem v31735 : checked 14 31735 = true := join 14 31735 (by decide +kernel) v63470 v63471
theorem v15867 : checked 13 15867 = true := join 13 15867 (by decide +kernel) v31734 v31735
theorem v7933 : checked 12 7933 = true := join 12 7933 (by decide +kernel) v15866 v15867
theorem v3966 : checked 11 3966 = true := join 11 3966 (by decide +kernel) v7932 v7933

end Erdos789
