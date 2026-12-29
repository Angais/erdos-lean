import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v126968 : checked 16 126968 = true := by decide +kernel
theorem v253938 : checked 17 253938 = true := by decide +kernel
theorem v507878 : checked 18 507878 = true := by decide +kernel
theorem v1015758 : checked 19 1015758 = true := by decide +kernel
theorem v2031518 : checked 20 2031518 = true := by decide +kernel
theorem v4063038 : checked 21 4063038 = true := by decide +kernel
theorem v8126078 : checked 22 8126078 = true := by decide +kernel
theorem v16252158 : checked 23 16252158 = true := by decide +kernel
theorem v32504318 : checked 24 32504318 = true := by decide +kernel
theorem v65008638 : checked 25 65008638 = true := by decide +kernel
theorem v130017278 : checked 26 130017278 = true := by decide +kernel
theorem v130017279 : checked 26 130017279 = true := by decide +kernel
theorem v65008639 : checked 25 65008639 = true := join 25 65008639 (by decide +kernel) v130017278 v130017279
theorem v32504319 : checked 24 32504319 = true := join 24 32504319 (by decide +kernel) v65008638 v65008639
theorem v16252159 : checked 23 16252159 = true := join 23 16252159 (by decide +kernel) v32504318 v32504319
theorem v8126079 : checked 22 8126079 = true := join 22 8126079 (by decide +kernel) v16252158 v16252159
theorem v4063039 : checked 21 4063039 = true := join 21 4063039 (by decide +kernel) v8126078 v8126079
theorem v2031519 : checked 20 2031519 = true := join 20 2031519 (by decide +kernel) v4063038 v4063039
theorem v1015759 : checked 19 1015759 = true := join 19 1015759 (by decide +kernel) v2031518 v2031519
theorem v507879 : checked 18 507879 = true := join 18 507879 (by decide +kernel) v1015758 v1015759
theorem v253939 : checked 17 253939 = true := join 17 253939 (by decide +kernel) v507878 v507879
theorem v126969 : checked 16 126969 = true := join 16 126969 (by decide +kernel) v253938 v253939
theorem v63484 : checked 15 63484 = true := join 15 63484 (by decide +kernel) v126968 v126969
theorem v253940 : checked 17 253940 = true := by decide +kernel
theorem v507882 : checked 18 507882 = true := by decide +kernel
theorem v1015766 : checked 19 1015766 = true := by decide +kernel
theorem v1015767 : checked 19 1015767 = true := by decide +kernel
theorem v507883 : checked 18 507883 = true := join 18 507883 (by decide +kernel) v1015766 v1015767
theorem v253941 : checked 17 253941 = true := join 17 253941 (by decide +kernel) v507882 v507883
theorem v126970 : checked 16 126970 = true := join 16 126970 (by decide +kernel) v253940 v253941
theorem v507884 : checked 18 507884 = true := by decide +kernel
theorem v1015770 : checked 19 1015770 = true := by decide +kernel
theorem v2031542 : checked 20 2031542 = true := by decide +kernel
theorem v4063086 : checked 21 4063086 = true := by decide +kernel
theorem v8126174 : checked 22 8126174 = true := by decide +kernel
theorem v16252350 : checked 23 16252350 = true := by decide +kernel
theorem v32504702 : checked 24 32504702 = true := by decide +kernel
theorem v32504703 : checked 24 32504703 = true := by decide +kernel
theorem v16252351 : checked 23 16252351 = true := join 23 16252351 (by decide +kernel) v32504702 v32504703
theorem v8126175 : checked 22 8126175 = true := join 22 8126175 (by decide +kernel) v16252350 v16252351
theorem v4063087 : checked 21 4063087 = true := join 21 4063087 (by decide +kernel) v8126174 v8126175
theorem v2031543 : checked 20 2031543 = true := join 20 2031543 (by decide +kernel) v4063086 v4063087
theorem v1015771 : checked 19 1015771 = true := join 19 1015771 (by decide +kernel) v2031542 v2031543
theorem v507885 : checked 18 507885 = true := join 18 507885 (by decide +kernel) v1015770 v1015771
theorem v253942 : checked 17 253942 = true := join 17 253942 (by decide +kernel) v507884 v507885
theorem v1015772 : checked 19 1015772 = true := by decide +kernel
theorem v1015773 : checked 19 1015773 = true := by decide +kernel
theorem v507886 : checked 18 507886 = true := join 18 507886 (by decide +kernel) v1015772 v1015773
theorem v2031548 : checked 20 2031548 = true := by decide +kernel
theorem v4063098 : checked 21 4063098 = true := by decide +kernel
theorem v8126198 : checked 22 8126198 = true := by decide +kernel
theorem v16252398 : checked 23 16252398 = true := by decide +kernel
theorem v32504798 : checked 24 32504798 = true := by decide +kernel
theorem v65009598 : checked 25 65009598 = true := by decide +kernel
theorem v65009599 : checked 25 65009599 = true := by decide +kernel
theorem v32504799 : checked 24 32504799 = true := join 24 32504799 (by decide +kernel) v65009598 v65009599
theorem v16252399 : checked 23 16252399 = true := join 23 16252399 (by decide +kernel) v32504798 v32504799
theorem v8126199 : checked 22 8126199 = true := join 22 8126199 (by decide +kernel) v16252398 v16252399
theorem v4063099 : checked 21 4063099 = true := join 21 4063099 (by decide +kernel) v8126198 v8126199
theorem v2031549 : checked 20 2031549 = true := join 20 2031549 (by decide +kernel) v4063098 v4063099
theorem v1015774 : checked 19 1015774 = true := join 19 1015774 (by decide +kernel) v2031548 v2031549
theorem v2031550 : checked 20 2031550 = true := by decide +kernel
theorem v4063102 : checked 21 4063102 = true := by decide +kernel
theorem v8126206 : checked 22 8126206 = true := by decide +kernel
theorem v32504828 : checked 24 32504828 = true := by decide +kernel
theorem v32504829 : checked 24 32504829 = true := by decide +kernel
theorem v16252414 : checked 23 16252414 = true := join 23 16252414 (by decide +kernel) v32504828 v32504829
theorem v32504830 : checked 24 32504830 = true := by decide +kernel
theorem v130019324 : checked 26 130019324 = true := by decide +kernel
theorem v260038650 : checked 27 260038650 = true := by decide +kernel
theorem v520077302 : checked 28 520077302 = true := by decide +kernel
theorem v520077303 : checked 28 520077303 = true := by decide +kernel
theorem v260038651 : checked 27 260038651 = true := join 27 260038651 (by decide +kernel) v520077302 v520077303
theorem v130019325 : checked 26 130019325 = true := join 26 130019325 (by decide +kernel) v260038650 v260038651
theorem v65009662 : checked 25 65009662 = true := join 25 65009662 (by decide +kernel) v130019324 v130019325
theorem v130019326 : checked 26 130019326 = true := by decide +kernel
theorem v260038654 : checked 27 260038654 = true := by decide +kernel
theorem v520077310 : checked 28 520077310 = true := by decide +kernel
theorem v1040154622 : checked 29 1040154622 = true := by decide +kernel
theorem v2080309246 : checked 30 2080309246 = true := by decide +kernel
theorem v4160618494 : checked 31 4160618494 = true := by decide +kernel
theorem v8321236990 : checked 32 8321236990 = true := by decide +kernel
theorem v16642473982 : checked 33 16642473982 = true := by decide +kernel
theorem v33284947966 : checked 34 33284947966 = true := by decide +kernel
theorem v66569895934 : checked 35 66569895934 = true := by decide +kernel
theorem v133139791870 : checked 36 133139791870 = true := by decide +kernel
theorem v266279583742 : checked 37 266279583742 = true := by decide +kernel
theorem v532559167486 : checked 38 532559167486 = true := by decide +kernel
theorem v1065118334974 : checked 39 1065118334974 = true := by decide +kernel
theorem v2130236669950 : checked 40 2130236669950 = true := by decide +kernel
theorem v4260473339902 : checked 41 4260473339902 = true := by decide +kernel
theorem v8520946679806 : checked 42 8520946679806 = true := by decide +kernel
theorem v17041893359614 : checked 43 17041893359614 = true := by decide +kernel
theorem v34083786719230 : checked 44 34083786719230 = true := by decide +kernel
theorem v68167573438462 : checked 45 68167573438462 = true := by decide +kernel
theorem v136335146876926 : checked 46 136335146876926 = true := by decide +kernel
theorem v272670293753854 : checked 47 272670293753854 = true := by decide +kernel
theorem v272670293753855 : checked 47 272670293753855 = true := by decide +kernel
theorem v136335146876927 : checked 46 136335146876927 = true := join 46 136335146876927 (by decide +kernel) v272670293753854 v272670293753855
theorem v68167573438463 : checked 45 68167573438463 = true := join 45 68167573438463 (by decide +kernel) v136335146876926 v136335146876927
theorem v34083786719231 : checked 44 34083786719231 = true := join 44 34083786719231 (by decide +kernel) v68167573438462 v68167573438463
theorem v17041893359615 : checked 43 17041893359615 = true := join 43 17041893359615 (by decide +kernel) v34083786719230 v34083786719231
theorem v8520946679807 : checked 42 8520946679807 = true := join 42 8520946679807 (by decide +kernel) v17041893359614 v17041893359615
theorem v4260473339903 : checked 41 4260473339903 = true := join 41 4260473339903 (by decide +kernel) v8520946679806 v8520946679807
theorem v2130236669951 : checked 40 2130236669951 = true := join 40 2130236669951 (by decide +kernel) v4260473339902 v4260473339903
theorem v1065118334975 : checked 39 1065118334975 = true := join 39 1065118334975 (by decide +kernel) v2130236669950 v2130236669951
theorem v532559167487 : checked 38 532559167487 = true := join 38 532559167487 (by decide +kernel) v1065118334974 v1065118334975
theorem v266279583743 : checked 37 266279583743 = true := join 37 266279583743 (by decide +kernel) v532559167486 v532559167487
theorem v133139791871 : checked 36 133139791871 = true := join 36 133139791871 (by decide +kernel) v266279583742 v266279583743
theorem v66569895935 : checked 35 66569895935 = true := join 35 66569895935 (by decide +kernel) v133139791870 v133139791871
theorem v33284947967 : checked 34 33284947967 = true := join 34 33284947967 (by decide +kernel) v66569895934 v66569895935
theorem v16642473983 : checked 33 16642473983 = true := join 33 16642473983 (by decide +kernel) v33284947966 v33284947967
theorem v8321236991 : checked 32 8321236991 = true := join 32 8321236991 (by decide +kernel) v16642473982 v16642473983
theorem v4160618495 : checked 31 4160618495 = true := join 31 4160618495 (by decide +kernel) v8321236990 v8321236991
theorem v2080309247 : checked 30 2080309247 = true := join 30 2080309247 (by decide +kernel) v4160618494 v4160618495
theorem v1040154623 : checked 29 1040154623 = true := join 29 1040154623 (by decide +kernel) v2080309246 v2080309247
theorem v520077311 : checked 28 520077311 = true := join 28 520077311 (by decide +kernel) v1040154622 v1040154623
theorem v260038655 : checked 27 260038655 = true := join 27 260038655 (by decide +kernel) v520077310 v520077311
theorem v130019327 : checked 26 130019327 = true := join 26 130019327 (by decide +kernel) v260038654 v260038655
theorem v65009663 : checked 25 65009663 = true := join 25 65009663 (by decide +kernel) v130019326 v130019327
theorem v32504831 : checked 24 32504831 = true := join 24 32504831 (by decide +kernel) v65009662 v65009663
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

end Erdos789
