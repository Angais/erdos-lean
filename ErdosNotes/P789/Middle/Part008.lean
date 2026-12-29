import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v1980 : checked 10 1980 = true := by decide +kernel
theorem v3962 : checked 11 3962 = true := by decide +kernel
theorem v7926 : checked 12 7926 = true := by decide +kernel
theorem v15854 : checked 13 15854 = true := by decide +kernel
theorem v31710 : checked 14 31710 = true := by decide +kernel
theorem v63422 : checked 15 63422 = true := by decide +kernel
theorem v126846 : checked 16 126846 = true := by decide +kernel
theorem v253694 : checked 17 253694 = true := by decide +kernel
theorem v507390 : checked 18 507390 = true := by decide +kernel
theorem v1014782 : checked 19 1014782 = true := by decide +kernel
theorem v2029566 : checked 20 2029566 = true := by decide +kernel
theorem v4059134 : checked 21 4059134 = true := by decide +kernel
theorem v8118270 : checked 22 8118270 = true := by decide +kernel
theorem v16236542 : checked 23 16236542 = true := by decide +kernel
theorem v16236543 : checked 23 16236543 = true := by decide +kernel
theorem v8118271 : checked 22 8118271 = true := join 22 8118271 (by decide +kernel) v16236542 v16236543
theorem v4059135 : checked 21 4059135 = true := join 21 4059135 (by decide +kernel) v8118270 v8118271
theorem v2029567 : checked 20 2029567 = true := join 20 2029567 (by decide +kernel) v4059134 v4059135
theorem v1014783 : checked 19 1014783 = true := join 19 1014783 (by decide +kernel) v2029566 v2029567
theorem v507391 : checked 18 507391 = true := join 18 507391 (by decide +kernel) v1014782 v1014783
theorem v253695 : checked 17 253695 = true := join 17 253695 (by decide +kernel) v507390 v507391
theorem v126847 : checked 16 126847 = true := join 16 126847 (by decide +kernel) v253694 v253695
theorem v63423 : checked 15 63423 = true := join 15 63423 (by decide +kernel) v126846 v126847
theorem v31711 : checked 14 31711 = true := join 14 31711 (by decide +kernel) v63422 v63423
theorem v15855 : checked 13 15855 = true := join 13 15855 (by decide +kernel) v31710 v31711
theorem v7927 : checked 12 7927 = true := join 12 7927 (by decide +kernel) v15854 v15855
theorem v3963 : checked 11 3963 = true := join 11 3963 (by decide +kernel) v7926 v7927
theorem v1981 : checked 10 1981 = true := join 10 1981 (by decide +kernel) v3962 v3963
theorem v990 : checked 9 990 = true := join 9 990 (by decide +kernel) v1980 v1981
theorem v3964 : checked 11 3964 = true := by decide +kernel
theorem v7930 : checked 12 7930 = true := by decide +kernel
theorem v15862 : checked 13 15862 = true := by decide +kernel
theorem v31726 : checked 14 31726 = true := by decide +kernel
theorem v63454 : checked 15 63454 = true := by decide +kernel
theorem v126910 : checked 16 126910 = true := by decide +kernel
theorem v253822 : checked 17 253822 = true := by decide +kernel
theorem v507646 : checked 18 507646 = true := by decide +kernel
theorem v1015294 : checked 19 1015294 = true := by decide +kernel
theorem v2030590 : checked 20 2030590 = true := by decide +kernel
theorem v4061182 : checked 21 4061182 = true := by decide +kernel
theorem v8122366 : checked 22 8122366 = true := by decide +kernel
theorem v16244734 : checked 23 16244734 = true := by decide +kernel
theorem v16244735 : checked 23 16244735 = true := by decide +kernel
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
theorem v7932 : checked 12 7932 = true := by decide +kernel
theorem v15866 : checked 13 15866 = true := by decide +kernel
theorem v31734 : checked 14 31734 = true := by decide +kernel
theorem v63470 : checked 15 63470 = true := by decide +kernel
theorem v126942 : checked 16 126942 = true := by decide +kernel
theorem v253886 : checked 17 253886 = true := by decide +kernel
theorem v507774 : checked 18 507774 = true := by decide +kernel
theorem v1015550 : checked 19 1015550 = true := by decide +kernel
theorem v2031102 : checked 20 2031102 = true := by decide +kernel
theorem v4062206 : checked 21 4062206 = true := by decide +kernel
theorem v8124414 : checked 22 8124414 = true := by decide +kernel
theorem v16248830 : checked 23 16248830 = true := by decide +kernel
theorem v16248831 : checked 23 16248831 = true := by decide +kernel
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
theorem v15868 : checked 13 15868 = true := by decide +kernel
theorem v31738 : checked 14 31738 = true := by decide +kernel
theorem v63478 : checked 15 63478 = true := by decide +kernel
theorem v126958 : checked 16 126958 = true := by decide +kernel
theorem v253918 : checked 17 253918 = true := by decide +kernel
theorem v507838 : checked 18 507838 = true := by decide +kernel
theorem v1015678 : checked 19 1015678 = true := by decide +kernel
theorem v2031358 : checked 20 2031358 = true := by decide +kernel
theorem v4062718 : checked 21 4062718 = true := by decide +kernel
theorem v8125438 : checked 22 8125438 = true := by decide +kernel
theorem v16250878 : checked 23 16250878 = true := by decide +kernel
theorem v32501758 : checked 24 32501758 = true := by decide +kernel
theorem v65003518 : checked 25 65003518 = true := by decide +kernel
theorem v65003519 : checked 25 65003519 = true := by decide +kernel
theorem v32501759 : checked 24 32501759 = true := join 24 32501759 (by decide +kernel) v65003518 v65003519
theorem v16250879 : checked 23 16250879 = true := join 23 16250879 (by decide +kernel) v32501758 v32501759
theorem v8125439 : checked 22 8125439 = true := join 22 8125439 (by decide +kernel) v16250878 v16250879
theorem v4062719 : checked 21 4062719 = true := join 21 4062719 (by decide +kernel) v8125438 v8125439
theorem v2031359 : checked 20 2031359 = true := join 20 2031359 (by decide +kernel) v4062718 v4062719
theorem v1015679 : checked 19 1015679 = true := join 19 1015679 (by decide +kernel) v2031358 v2031359
theorem v507839 : checked 18 507839 = true := join 18 507839 (by decide +kernel) v1015678 v1015679
theorem v253919 : checked 17 253919 = true := join 17 253919 (by decide +kernel) v507838 v507839
theorem v126959 : checked 16 126959 = true := join 16 126959 (by decide +kernel) v253918 v253919
theorem v63479 : checked 15 63479 = true := join 15 63479 (by decide +kernel) v126958 v126959
theorem v31739 : checked 14 31739 = true := join 14 31739 (by decide +kernel) v63478 v63479
theorem v15869 : checked 13 15869 = true := join 13 15869 (by decide +kernel) v31738 v31739
theorem v7934 : checked 12 7934 = true := join 12 7934 (by decide +kernel) v15868 v15869
theorem v31740 : checked 14 31740 = true := by decide +kernel
theorem v63482 : checked 15 63482 = true := by decide +kernel
theorem v126966 : checked 16 126966 = true := by decide +kernel
theorem v253934 : checked 17 253934 = true := by decide +kernel
theorem v507870 : checked 18 507870 = true := by decide +kernel
theorem v1015742 : checked 19 1015742 = true := by decide +kernel
theorem v2031486 : checked 20 2031486 = true := by decide +kernel
theorem v4062974 : checked 21 4062974 = true := by decide +kernel
theorem v8125950 : checked 22 8125950 = true := by decide +kernel
theorem v8125951 : checked 22 8125951 = true := by decide +kernel
theorem v4062975 : checked 21 4062975 = true := join 21 4062975 (by decide +kernel) v8125950 v8125951
theorem v2031487 : checked 20 2031487 = true := join 20 2031487 (by decide +kernel) v4062974 v4062975
theorem v1015743 : checked 19 1015743 = true := join 19 1015743 (by decide +kernel) v2031486 v2031487
theorem v507871 : checked 18 507871 = true := join 18 507871 (by decide +kernel) v1015742 v1015743
theorem v253935 : checked 17 253935 = true := join 17 253935 (by decide +kernel) v507870 v507871
theorem v126967 : checked 16 126967 = true := join 16 126967 (by decide +kernel) v253934 v253935
theorem v63483 : checked 15 63483 = true := join 15 63483 (by decide +kernel) v126966 v126967
theorem v31741 : checked 14 31741 = true := join 14 31741 (by decide +kernel) v63482 v63483
theorem v15870 : checked 13 15870 = true := join 13 15870 (by decide +kernel) v31740 v31741
theorem v63484 : checked 15 63484 = true := by decide +kernel
theorem v126970 : checked 16 126970 = true := by decide +kernel
theorem v253942 : checked 17 253942 = true := by decide +kernel
theorem v507886 : checked 18 507886 = true := by decide +kernel
theorem v1015774 : checked 19 1015774 = true := by decide +kernel
theorem v2031550 : checked 20 2031550 = true := by decide +kernel
theorem v4063102 : checked 21 4063102 = true := by decide +kernel
theorem v8126206 : checked 22 8126206 = true := by decide +kernel
theorem v16252414 : checked 23 16252414 = true := by decide +kernel
theorem v32504830 : checked 24 32504830 = true := by decide +kernel
theorem v32504831 : checked 24 32504831 = true := by decide +kernel
theorem v16252415 : checked 23 16252415 = true := join 23 16252415 (by decide +kernel) v32504830 v32504831
theorem v8126207 : checked 22 8126207 = true := join 22 8126207 (by decide +kernel) v16252414 v16252415
theorem v4063103 : checked 21 4063103 = true := join 21 4063103 (by decide +kernel) v8126206 v8126207
theorem v2031551 : checked 20 2031551 = true := join 20 2031551 (by decide +kernel) v4063102 v4063103
theorem v1015775 : checked 19 1015775 = true := join 19 1015775 (by decide +kernel) v2031550 v2031551
theorem v507887 : checked 18 507887 = true := join 18 507887 (by decide +kernel) v1015774 v1015775
theorem v253943 : checked 17 253943 = true := join 17 253943 (by decide +kernel) v507886 v507887
theorem v126971 : checked 16 126971 = true := join 16 126971 (by decide +kernel) v253942 v253943
theorem v63485 : checked 15 63485 = true := join 15 63485 (by decide +kernel) v126970 v126971
theorem v31742 : checked 14 31742 = true := join 14 31742 (by decide +kernel) v63484 v63485
theorem v126972 : checked 16 126972 = true := by decide +kernel
theorem v253946 : checked 17 253946 = true := by decide +kernel
theorem v507894 : checked 18 507894 = true := by decide +kernel
theorem v1015790 : checked 19 1015790 = true := by decide +kernel
theorem v2031582 : checked 20 2031582 = true := by decide +kernel
theorem v4063166 : checked 21 4063166 = true := by decide +kernel
theorem v8126334 : checked 22 8126334 = true := by decide +kernel
theorem v16252670 : checked 23 16252670 = true := by decide +kernel
theorem v32505342 : checked 24 32505342 = true := by decide +kernel
theorem v32505343 : checked 24 32505343 = true := by decide +kernel
theorem v16252671 : checked 23 16252671 = true := join 23 16252671 (by decide +kernel) v32505342 v32505343
theorem v8126335 : checked 22 8126335 = true := join 22 8126335 (by decide +kernel) v16252670 v16252671
theorem v4063167 : checked 21 4063167 = true := join 21 4063167 (by decide +kernel) v8126334 v8126335
theorem v2031583 : checked 20 2031583 = true := join 20 2031583 (by decide +kernel) v4063166 v4063167
theorem v1015791 : checked 19 1015791 = true := join 19 1015791 (by decide +kernel) v2031582 v2031583
theorem v507895 : checked 18 507895 = true := join 18 507895 (by decide +kernel) v1015790 v1015791
theorem v253947 : checked 17 253947 = true := join 17 253947 (by decide +kernel) v507894 v507895
theorem v126973 : checked 16 126973 = true := join 16 126973 (by decide +kernel) v253946 v253947
theorem v63486 : checked 15 63486 = true := join 15 63486 (by decide +kernel) v126972 v126973
theorem v253948 : checked 17 253948 = true := by decide +kernel
theorem v507898 : checked 18 507898 = true := by decide +kernel
theorem v1015798 : checked 19 1015798 = true := by decide +kernel
theorem v2031598 : checked 20 2031598 = true := by decide +kernel
theorem v4063198 : checked 21 4063198 = true := by decide +kernel
theorem v8126398 : checked 22 8126398 = true := by decide +kernel
theorem v16252798 : checked 23 16252798 = true := by decide +kernel
theorem v32505598 : checked 24 32505598 = true := by decide +kernel
theorem v65011198 : checked 25 65011198 = true := by decide +kernel
theorem v65011199 : checked 25 65011199 = true := by decide +kernel
theorem v32505599 : checked 24 32505599 = true := join 24 32505599 (by decide +kernel) v65011198 v65011199
theorem v16252799 : checked 23 16252799 = true := join 23 16252799 (by decide +kernel) v32505598 v32505599
theorem v8126399 : checked 22 8126399 = true := join 22 8126399 (by decide +kernel) v16252798 v16252799
theorem v4063199 : checked 21 4063199 = true := join 21 4063199 (by decide +kernel) v8126398 v8126399
theorem v2031599 : checked 20 2031599 = true := join 20 2031599 (by decide +kernel) v4063198 v4063199
theorem v1015799 : checked 19 1015799 = true := join 19 1015799 (by decide +kernel) v2031598 v2031599
theorem v507899 : checked 18 507899 = true := join 18 507899 (by decide +kernel) v1015798 v1015799
theorem v253949 : checked 17 253949 = true := join 17 253949 (by decide +kernel) v507898 v507899
theorem v126974 : checked 16 126974 = true := join 16 126974 (by decide +kernel) v253948 v253949
theorem v507900 : checked 18 507900 = true := by decide +kernel
theorem v1015802 : checked 19 1015802 = true := by decide +kernel
theorem v2031606 : checked 20 2031606 = true := by decide +kernel
theorem v4063214 : checked 21 4063214 = true := by decide +kernel
theorem v8126430 : checked 22 8126430 = true := by decide +kernel
theorem v8126431 : checked 22 8126431 = true := by decide +kernel
theorem v4063215 : checked 21 4063215 = true := join 21 4063215 (by decide +kernel) v8126430 v8126431
theorem v2031607 : checked 20 2031607 = true := join 20 2031607 (by decide +kernel) v4063214 v4063215
theorem v1015803 : checked 19 1015803 = true := join 19 1015803 (by decide +kernel) v2031606 v2031607
theorem v507901 : checked 18 507901 = true := join 18 507901 (by decide +kernel) v1015802 v1015803
theorem v253950 : checked 17 253950 = true := join 17 253950 (by decide +kernel) v507900 v507901
theorem v1015804 : checked 19 1015804 = true := by decide +kernel
theorem v2031610 : checked 20 2031610 = true := by decide +kernel
theorem v4063222 : checked 21 4063222 = true := by decide +kernel
theorem v4063223 : checked 21 4063223 = true := by decide +kernel
theorem v2031611 : checked 20 2031611 = true := join 20 2031611 (by decide +kernel) v4063222 v4063223
theorem v1015805 : checked 19 1015805 = true := join 19 1015805 (by decide +kernel) v2031610 v2031611
theorem v507902 : checked 18 507902 = true := join 18 507902 (by decide +kernel) v1015804 v1015805
theorem v2031612 : checked 20 2031612 = true := by decide +kernel
theorem v4063226 : checked 21 4063226 = true := by decide +kernel
theorem v8126454 : checked 22 8126454 = true := by decide +kernel
theorem v8126455 : checked 22 8126455 = true := by decide +kernel
theorem v4063227 : checked 21 4063227 = true := join 21 4063227 (by decide +kernel) v8126454 v8126455
theorem v2031613 : checked 20 2031613 = true := join 20 2031613 (by decide +kernel) v4063226 v4063227
theorem v1015806 : checked 19 1015806 = true := join 19 1015806 (by decide +kernel) v2031612 v2031613
theorem v4063228 : checked 21 4063228 = true := by decide +kernel
theorem v8126458 : checked 22 8126458 = true := by decide +kernel
theorem v16252918 : checked 23 16252918 = true := by decide +kernel
theorem v32505838 : checked 24 32505838 = true := by decide +kernel
theorem v32505839 : checked 24 32505839 = true := by decide +kernel
theorem v16252919 : checked 23 16252919 = true := join 23 16252919 (by decide +kernel) v32505838 v32505839
theorem v8126459 : checked 22 8126459 = true := join 22 8126459 (by decide +kernel) v16252918 v16252919
theorem v4063229 : checked 21 4063229 = true := join 21 4063229 (by decide +kernel) v8126458 v8126459
theorem v2031614 : checked 20 2031614 = true := join 20 2031614 (by decide +kernel) v4063228 v4063229
theorem v4063230 : checked 21 4063230 = true := by decide +kernel
theorem v16252924 : checked 23 16252924 = true := by decide +kernel
theorem v32505850 : checked 24 32505850 = true := by decide +kernel
theorem v32505851 : checked 24 32505851 = true := by decide +kernel
theorem v16252925 : checked 23 16252925 = true := join 23 16252925 (by decide +kernel) v32505850 v32505851
theorem v8126462 : checked 22 8126462 = true := join 22 8126462 (by decide +kernel) v16252924 v16252925
theorem v16252926 : checked 23 16252926 = true := by decide +kernel
theorem v32505854 : checked 24 32505854 = true := by decide +kernel
theorem v65011710 : checked 25 65011710 = true := by decide +kernel
theorem v130023422 : checked 26 130023422 = true := by decide +kernel
theorem v260046846 : checked 27 260046846 = true := by decide +kernel
theorem v520093694 : checked 28 520093694 = true := by decide +kernel
theorem v1040187390 : checked 29 1040187390 = true := by decide +kernel
theorem v2080374782 : checked 30 2080374782 = true := by decide +kernel
theorem v4160749566 : checked 31 4160749566 = true := by decide +kernel
theorem v8321499134 : checked 32 8321499134 = true := by decide +kernel
theorem v16642998270 : checked 33 16642998270 = true := by decide +kernel
theorem v33285996542 : checked 34 33285996542 = true := by decide +kernel
theorem v66571993086 : checked 35 66571993086 = true := by decide +kernel
theorem v133143986174 : checked 36 133143986174 = true := by decide +kernel
theorem v133143986175 : checked 36 133143986175 = true := by decide +kernel
theorem v66571993087 : checked 35 66571993087 = true := join 35 66571993087 (by decide +kernel) v133143986174 v133143986175
theorem v33285996543 : checked 34 33285996543 = true := join 34 33285996543 (by decide +kernel) v66571993086 v66571993087
theorem v16642998271 : checked 33 16642998271 = true := join 33 16642998271 (by decide +kernel) v33285996542 v33285996543
theorem v8321499135 : checked 32 8321499135 = true := join 32 8321499135 (by decide +kernel) v16642998270 v16642998271
theorem v4160749567 : checked 31 4160749567 = true := join 31 4160749567 (by decide +kernel) v8321499134 v8321499135
theorem v2080374783 : checked 30 2080374783 = true := join 30 2080374783 (by decide +kernel) v4160749566 v4160749567
theorem v1040187391 : checked 29 1040187391 = true := join 29 1040187391 (by decide +kernel) v2080374782 v2080374783
theorem v520093695 : checked 28 520093695 = true := join 28 520093695 (by decide +kernel) v1040187390 v1040187391
theorem v260046847 : checked 27 260046847 = true := join 27 260046847 (by decide +kernel) v520093694 v520093695
theorem v130023423 : checked 26 130023423 = true := join 26 130023423 (by decide +kernel) v260046846 v260046847
theorem v65011711 : checked 25 65011711 = true := join 25 65011711 (by decide +kernel) v130023422 v130023423
theorem v32505855 : checked 24 32505855 = true := join 24 32505855 (by decide +kernel) v65011710 v65011711
theorem v16252927 : checked 23 16252927 = true := join 23 16252927 (by decide +kernel) v32505854 v32505855
theorem v8126463 : checked 22 8126463 = true := join 22 8126463 (by decide +kernel) v16252926 v16252927
theorem v4063231 : checked 21 4063231 = true := join 21 4063231 (by decide +kernel) v8126462 v8126463
theorem v2031615 : checked 20 2031615 = true := join 20 2031615 (by decide +kernel) v4063230 v4063231
theorem v1015807 : checked 19 1015807 = true := join 19 1015807 (by decide +kernel) v2031614 v2031615
theorem v507903 : checked 18 507903 = true := join 18 507903 (by decide +kernel) v1015806 v1015807
theorem v253951 : checked 17 253951 = true := join 17 253951 (by decide +kernel) v507902 v507903
theorem v126975 : checked 16 126975 = true := join 16 126975 (by decide +kernel) v253950 v253951
theorem v63487 : checked 15 63487 = true := join 15 63487 (by decide +kernel) v126974 v126975
theorem v31743 : checked 14 31743 = true := join 14 31743 (by decide +kernel) v63486 v63487
theorem v15871 : checked 13 15871 = true := join 13 15871 (by decide +kernel) v31742 v31743
theorem v7935 : checked 12 7935 = true := join 12 7935 (by decide +kernel) v15870 v15871
theorem v3967 : checked 11 3967 = true := join 11 3967 (by decide +kernel) v7934 v7935
theorem v1983 : checked 10 1983 = true := join 10 1983 (by decide +kernel) v3966 v3967
theorem v991 : checked 9 991 = true := join 9 991 (by decide +kernel) v1982 v1983
theorem v495 : checked 8 495 = true := join 8 495 (by decide +kernel) v990 v991
theorem v248 : checked 7 248 = true := by decide +kernel
theorem v498 : checked 8 498 = true := by decide +kernel
theorem v998 : checked 9 998 = true := by decide +kernel
theorem v1998 : checked 10 1998 = true := by decide +kernel
theorem v3998 : checked 11 3998 = true := by decide +kernel
theorem v7998 : checked 12 7998 = true := by decide +kernel
theorem v15998 : checked 13 15998 = true := by decide +kernel
theorem v31998 : checked 14 31998 = true := by decide +kernel
theorem v63998 : checked 15 63998 = true := by decide +kernel
theorem v127998 : checked 16 127998 = true := by decide +kernel
theorem v255998 : checked 17 255998 = true := by decide +kernel
theorem v511998 : checked 18 511998 = true := by decide +kernel
theorem v1023998 : checked 19 1023998 = true := by decide +kernel
theorem v2047998 : checked 20 2047998 = true := by decide +kernel
theorem v4095998 : checked 21 4095998 = true := by decide +kernel
theorem v8191998 : checked 22 8191998 = true := by decide +kernel
theorem v8191999 : checked 22 8191999 = true := by decide +kernel
theorem v4095999 : checked 21 4095999 = true := join 21 4095999 (by decide +kernel) v8191998 v8191999
theorem v2047999 : checked 20 2047999 = true := join 20 2047999 (by decide +kernel) v4095998 v4095999
theorem v1023999 : checked 19 1023999 = true := join 19 1023999 (by decide +kernel) v2047998 v2047999
theorem v511999 : checked 18 511999 = true := join 18 511999 (by decide +kernel) v1023998 v1023999
theorem v255999 : checked 17 255999 = true := join 17 255999 (by decide +kernel) v511998 v511999
theorem v127999 : checked 16 127999 = true := join 16 127999 (by decide +kernel) v255998 v255999
theorem v63999 : checked 15 63999 = true := join 15 63999 (by decide +kernel) v127998 v127999
theorem v31999 : checked 14 31999 = true := join 14 31999 (by decide +kernel) v63998 v63999
theorem v15999 : checked 13 15999 = true := join 13 15999 (by decide +kernel) v31998 v31999
theorem v7999 : checked 12 7999 = true := join 12 7999 (by decide +kernel) v15998 v15999
theorem v3999 : checked 11 3999 = true := join 11 3999 (by decide +kernel) v7998 v7999
theorem v1999 : checked 10 1999 = true := join 10 1999 (by decide +kernel) v3998 v3999
theorem v999 : checked 9 999 = true := join 9 999 (by decide +kernel) v1998 v1999
theorem v499 : checked 8 499 = true := join 8 499 (by decide +kernel) v998 v999
theorem v249 : checked 7 249 = true := join 7 249 (by decide +kernel) v498 v499
theorem v124 : checked 6 124 = true := join 6 124 (by decide +kernel) v248 v249

end Erdos789.Middle
