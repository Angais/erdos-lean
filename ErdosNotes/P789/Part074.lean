import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v7928 : checked 12 7928 = true := by decide +kernel
theorem v15858 : checked 13 15858 = true := by decide +kernel
theorem v31718 : checked 14 31718 = true := by decide +kernel
theorem v63438 : checked 15 63438 = true := by decide +kernel
theorem v126878 : checked 16 126878 = true := by decide +kernel
theorem v253758 : checked 17 253758 = true := by decide +kernel
theorem v507518 : checked 18 507518 = true := by decide +kernel
theorem v1015038 : checked 19 1015038 = true := by decide +kernel
theorem v2030078 : checked 20 2030078 = true := by decide +kernel
theorem v4060158 : checked 21 4060158 = true := by decide +kernel
theorem v4060159 : checked 21 4060159 = true := by decide +kernel
theorem v2030079 : checked 20 2030079 = true := join 20 2030079 (by decide +kernel) v4060158 v4060159
theorem v1015039 : checked 19 1015039 = true := join 19 1015039 (by decide +kernel) v2030078 v2030079
theorem v507519 : checked 18 507519 = true := join 18 507519 (by decide +kernel) v1015038 v1015039
theorem v253759 : checked 17 253759 = true := join 17 253759 (by decide +kernel) v507518 v507519
theorem v126879 : checked 16 126879 = true := join 16 126879 (by decide +kernel) v253758 v253759
theorem v63439 : checked 15 63439 = true := join 15 63439 (by decide +kernel) v126878 v126879
theorem v31719 : checked 14 31719 = true := join 14 31719 (by decide +kernel) v63438 v63439
theorem v15859 : checked 13 15859 = true := join 13 15859 (by decide +kernel) v31718 v31719
theorem v7929 : checked 12 7929 = true := join 12 7929 (by decide +kernel) v15858 v15859
theorem v3964 : checked 11 3964 = true := join 11 3964 (by decide +kernel) v7928 v7929
theorem v15860 : checked 13 15860 = true := by decide +kernel
theorem v31722 : checked 14 31722 = true := by decide +kernel
theorem v63446 : checked 15 63446 = true := by decide +kernel
theorem v126894 : checked 16 126894 = true := by decide +kernel
theorem v253790 : checked 17 253790 = true := by decide +kernel
theorem v253791 : checked 17 253791 = true := by decide +kernel
theorem v126895 : checked 16 126895 = true := join 16 126895 (by decide +kernel) v253790 v253791
theorem v63447 : checked 15 63447 = true := join 15 63447 (by decide +kernel) v126894 v126895
theorem v31723 : checked 14 31723 = true := join 14 31723 (by decide +kernel) v63446 v63447
theorem v15861 : checked 13 15861 = true := join 13 15861 (by decide +kernel) v31722 v31723
theorem v7930 : checked 12 7930 = true := join 12 7930 (by decide +kernel) v15860 v15861
theorem v31724 : checked 14 31724 = true := by decide +kernel
theorem v63450 : checked 15 63450 = true := by decide +kernel
theorem v126902 : checked 16 126902 = true := by decide +kernel
theorem v253806 : checked 17 253806 = true := by decide +kernel
theorem v507614 : checked 18 507614 = true := by decide +kernel
theorem v1015230 : checked 19 1015230 = true := by decide +kernel
theorem v2030462 : checked 20 2030462 = true := by decide +kernel
theorem v2030463 : checked 20 2030463 = true := by decide +kernel
theorem v1015231 : checked 19 1015231 = true := join 19 1015231 (by decide +kernel) v2030462 v2030463
theorem v507615 : checked 18 507615 = true := join 18 507615 (by decide +kernel) v1015230 v1015231
theorem v253807 : checked 17 253807 = true := join 17 253807 (by decide +kernel) v507614 v507615
theorem v126903 : checked 16 126903 = true := join 16 126903 (by decide +kernel) v253806 v253807
theorem v63451 : checked 15 63451 = true := join 15 63451 (by decide +kernel) v126902 v126903
theorem v31725 : checked 14 31725 = true := join 14 31725 (by decide +kernel) v63450 v63451
theorem v15862 : checked 13 15862 = true := join 13 15862 (by decide +kernel) v31724 v31725
theorem v63452 : checked 15 63452 = true := by decide +kernel
theorem v126906 : checked 16 126906 = true := by decide +kernel
theorem v253814 : checked 17 253814 = true := by decide +kernel
theorem v507630 : checked 18 507630 = true := by decide +kernel
theorem v1015262 : checked 19 1015262 = true := by decide +kernel
theorem v2030526 : checked 20 2030526 = true := by decide +kernel
theorem v4061054 : checked 21 4061054 = true := by decide +kernel
theorem v4061055 : checked 21 4061055 = true := by decide +kernel
theorem v2030527 : checked 20 2030527 = true := join 20 2030527 (by decide +kernel) v4061054 v4061055
theorem v1015263 : checked 19 1015263 = true := join 19 1015263 (by decide +kernel) v2030526 v2030527
theorem v507631 : checked 18 507631 = true := join 18 507631 (by decide +kernel) v1015262 v1015263
theorem v253815 : checked 17 253815 = true := join 17 253815 (by decide +kernel) v507630 v507631
theorem v126907 : checked 16 126907 = true := join 16 126907 (by decide +kernel) v253814 v253815
theorem v63453 : checked 15 63453 = true := join 15 63453 (by decide +kernel) v126906 v126907
theorem v31726 : checked 14 31726 = true := join 14 31726 (by decide +kernel) v63452 v63453
theorem v126908 : checked 16 126908 = true := by decide +kernel
theorem v253818 : checked 17 253818 = true := by decide +kernel
theorem v507638 : checked 18 507638 = true := by decide +kernel
theorem v1015278 : checked 19 1015278 = true := by decide +kernel
theorem v2030558 : checked 20 2030558 = true := by decide +kernel
theorem v4061118 : checked 21 4061118 = true := by decide +kernel
theorem v8122238 : checked 22 8122238 = true := by decide +kernel
theorem v16244478 : checked 23 16244478 = true := by decide +kernel
theorem v32488958 : checked 24 32488958 = true := by decide +kernel
theorem v64977918 : checked 25 64977918 = true := by decide +kernel
theorem v64977919 : checked 25 64977919 = true := by decide +kernel
theorem v32488959 : checked 24 32488959 = true := join 24 32488959 (by decide +kernel) v64977918 v64977919
theorem v16244479 : checked 23 16244479 = true := join 23 16244479 (by decide +kernel) v32488958 v32488959
theorem v8122239 : checked 22 8122239 = true := join 22 8122239 (by decide +kernel) v16244478 v16244479
theorem v4061119 : checked 21 4061119 = true := join 21 4061119 (by decide +kernel) v8122238 v8122239
theorem v2030559 : checked 20 2030559 = true := join 20 2030559 (by decide +kernel) v4061118 v4061119
theorem v1015279 : checked 19 1015279 = true := join 19 1015279 (by decide +kernel) v2030558 v2030559
theorem v507639 : checked 18 507639 = true := join 18 507639 (by decide +kernel) v1015278 v1015279
theorem v253819 : checked 17 253819 = true := join 17 253819 (by decide +kernel) v507638 v507639
theorem v126909 : checked 16 126909 = true := join 16 126909 (by decide +kernel) v253818 v253819
theorem v63454 : checked 15 63454 = true := join 15 63454 (by decide +kernel) v126908 v126909
theorem v253820 : checked 17 253820 = true := by decide +kernel
theorem v507642 : checked 18 507642 = true := by decide +kernel
theorem v1015286 : checked 19 1015286 = true := by decide +kernel
theorem v1015287 : checked 19 1015287 = true := by decide +kernel
theorem v507643 : checked 18 507643 = true := join 18 507643 (by decide +kernel) v1015286 v1015287
theorem v253821 : checked 17 253821 = true := join 17 253821 (by decide +kernel) v507642 v507643
theorem v126910 : checked 16 126910 = true := join 16 126910 (by decide +kernel) v253820 v253821
theorem v507644 : checked 18 507644 = true := by decide +kernel
theorem v1015290 : checked 19 1015290 = true := by decide +kernel
theorem v2030582 : checked 20 2030582 = true := by decide +kernel
theorem v2030583 : checked 20 2030583 = true := by decide +kernel
theorem v1015291 : checked 19 1015291 = true := join 19 1015291 (by decide +kernel) v2030582 v2030583
theorem v507645 : checked 18 507645 = true := join 18 507645 (by decide +kernel) v1015290 v1015291
theorem v253822 : checked 17 253822 = true := join 17 253822 (by decide +kernel) v507644 v507645
theorem v507646 : checked 18 507646 = true := by decide +kernel
theorem v2030588 : checked 20 2030588 = true := by decide +kernel
theorem v4061178 : checked 21 4061178 = true := by decide +kernel
theorem v4061179 : checked 21 4061179 = true := by decide +kernel
theorem v2030589 : checked 20 2030589 = true := join 20 2030589 (by decide +kernel) v4061178 v4061179
theorem v1015294 : checked 19 1015294 = true := join 19 1015294 (by decide +kernel) v2030588 v2030589
theorem v2030590 : checked 20 2030590 = true := by decide +kernel
theorem v4061182 : checked 21 4061182 = true := by decide +kernel
theorem v16244732 : checked 23 16244732 = true := by decide +kernel
theorem v32489466 : checked 24 32489466 = true := by decide +kernel
theorem v32489467 : checked 24 32489467 = true := by decide +kernel
theorem v16244733 : checked 23 16244733 = true := join 23 16244733 (by decide +kernel) v32489466 v32489467
theorem v8122366 : checked 22 8122366 = true := join 22 8122366 (by decide +kernel) v16244732 v16244733
theorem v16244734 : checked 23 16244734 = true := by decide +kernel
theorem v32489470 : checked 24 32489470 = true := by decide +kernel
theorem v64978942 : checked 25 64978942 = true := by decide +kernel
theorem v129957886 : checked 26 129957886 = true := by decide +kernel
theorem v259915774 : checked 27 259915774 = true := by decide +kernel
theorem v519831550 : checked 28 519831550 = true := by decide +kernel
theorem v1039663102 : checked 29 1039663102 = true := by decide +kernel
theorem v2079326206 : checked 30 2079326206 = true := by decide +kernel
theorem v4158652414 : checked 31 4158652414 = true := by decide +kernel
theorem v8317304830 : checked 32 8317304830 = true := by decide +kernel
theorem v16634609662 : checked 33 16634609662 = true := by decide +kernel
theorem v33269219326 : checked 34 33269219326 = true := by decide +kernel
theorem v66538438654 : checked 35 66538438654 = true := by decide +kernel
theorem v133076877310 : checked 36 133076877310 = true := by decide +kernel
theorem v266153754622 : checked 37 266153754622 = true := by decide +kernel
theorem v532307509246 : checked 38 532307509246 = true := by decide +kernel
theorem v1064615018494 : checked 39 1064615018494 = true := by decide +kernel
theorem v2129230036990 : checked 40 2129230036990 = true := by decide +kernel
theorem v4258460073982 : checked 41 4258460073982 = true := by decide +kernel
theorem v8516920147966 : checked 42 8516920147966 = true := by decide +kernel
theorem v17033840295934 : checked 43 17033840295934 = true := by decide +kernel
theorem v34067680591870 : checked 44 34067680591870 = true := by decide +kernel
theorem v68135361183742 : checked 45 68135361183742 = true := by decide +kernel
theorem v68135361183743 : checked 45 68135361183743 = true := by decide +kernel
theorem v34067680591871 : checked 44 34067680591871 = true := join 44 34067680591871 (by decide +kernel) v68135361183742 v68135361183743
theorem v17033840295935 : checked 43 17033840295935 = true := join 43 17033840295935 (by decide +kernel) v34067680591870 v34067680591871
theorem v8516920147967 : checked 42 8516920147967 = true := join 42 8516920147967 (by decide +kernel) v17033840295934 v17033840295935
theorem v4258460073983 : checked 41 4258460073983 = true := join 41 4258460073983 (by decide +kernel) v8516920147966 v8516920147967
theorem v2129230036991 : checked 40 2129230036991 = true := join 40 2129230036991 (by decide +kernel) v4258460073982 v4258460073983
theorem v1064615018495 : checked 39 1064615018495 = true := join 39 1064615018495 (by decide +kernel) v2129230036990 v2129230036991
theorem v532307509247 : checked 38 532307509247 = true := join 38 532307509247 (by decide +kernel) v1064615018494 v1064615018495
theorem v266153754623 : checked 37 266153754623 = true := join 37 266153754623 (by decide +kernel) v532307509246 v532307509247
theorem v133076877311 : checked 36 133076877311 = true := join 36 133076877311 (by decide +kernel) v266153754622 v266153754623
theorem v66538438655 : checked 35 66538438655 = true := join 35 66538438655 (by decide +kernel) v133076877310 v133076877311
theorem v33269219327 : checked 34 33269219327 = true := join 34 33269219327 (by decide +kernel) v66538438654 v66538438655
theorem v16634609663 : checked 33 16634609663 = true := join 33 16634609663 (by decide +kernel) v33269219326 v33269219327
theorem v8317304831 : checked 32 8317304831 = true := join 32 8317304831 (by decide +kernel) v16634609662 v16634609663
theorem v4158652415 : checked 31 4158652415 = true := join 31 4158652415 (by decide +kernel) v8317304830 v8317304831
theorem v2079326207 : checked 30 2079326207 = true := join 30 2079326207 (by decide +kernel) v4158652414 v4158652415
theorem v1039663103 : checked 29 1039663103 = true := join 29 1039663103 (by decide +kernel) v2079326206 v2079326207
theorem v519831551 : checked 28 519831551 = true := join 28 519831551 (by decide +kernel) v1039663102 v1039663103
theorem v259915775 : checked 27 259915775 = true := join 27 259915775 (by decide +kernel) v519831550 v519831551
theorem v129957887 : checked 26 129957887 = true := join 26 129957887 (by decide +kernel) v259915774 v259915775
theorem v64978943 : checked 25 64978943 = true := join 25 64978943 (by decide +kernel) v129957886 v129957887
theorem v32489471 : checked 24 32489471 = true := join 24 32489471 (by decide +kernel) v64978942 v64978943
theorem v16244735 : checked 23 16244735 = true := join 23 16244735 (by decide +kernel) v32489470 v32489471
theorem v8122367 : checked 22 8122367 = true := join 22 8122367 (by decide +kernel) v16244734 v16244735
theorem v4061183 : checked 21 4061183 = true := join 21 4061183 (by decide +kernel) v8122366 v8122367
theorem v2030591 : checked 20 2030591 = true := join 20 2030591 (by decide +kernel) v4061182 v4061183
theorem v1015295 : checked 19 1015295 = true := join 19 1015295 (by decide +kernel) v2030590 v2030591
theorem v507647 : checked 18 507647 = true := join 18 507647 (by decide +kernel) v1015294 v1015295
theorem v253823 : checked 17 253823 = true := join 17 253823 (by decide +kernel) v507646 v507647
theorem v126911 : checked 16 126911 = true := join 16 126911 (by decide +kernel) v253822 v253823
theorem v63455 : checked 15 63455 = true := join 15 63455 (by decide +kernel) v126910 v126911
theorem v31727 : checked 14 31727 = true := join 14 31727 (by decide +kernel) v63454 v63455
theorem v15863 : checked 13 15863 = true := join 13 15863 (by decide +kernel) v31726 v31727
theorem v7931 : checked 12 7931 = true := join 12 7931 (by decide +kernel) v15862 v15863
theorem v3965 : checked 11 3965 = true := join 11 3965 (by decide +kernel) v7930 v7931
theorem v1982 : checked 10 1982 = true := join 10 1982 (by decide +kernel) v3964 v3965

end Erdos789
