import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v484 : checked 8 484 = true := by decide +kernel
theorem v970 : checked 9 970 = true := by decide +kernel
theorem v1942 : checked 10 1942 = true := by decide +kernel
theorem v3886 : checked 11 3886 = true := by decide +kernel
theorem v7774 : checked 12 7774 = true := by decide +kernel
theorem v15550 : checked 13 15550 = true := by decide +kernel
theorem v31102 : checked 14 31102 = true := by decide +kernel
theorem v62206 : checked 15 62206 = true := by decide +kernel
theorem v124414 : checked 16 124414 = true := by decide +kernel
theorem v248830 : checked 17 248830 = true := by decide +kernel
theorem v497662 : checked 18 497662 = true := by decide +kernel
theorem v995326 : checked 19 995326 = true := by decide +kernel
theorem v1990654 : checked 20 1990654 = true := by decide +kernel
theorem v3981310 : checked 21 3981310 = true := by decide +kernel
theorem v7962622 : checked 22 7962622 = true := by decide +kernel
theorem v15925246 : checked 23 15925246 = true := by decide +kernel
theorem v31850494 : checked 24 31850494 = true := by decide +kernel
theorem v63700990 : checked 25 63700990 = true := by decide +kernel
theorem v63700991 : checked 25 63700991 = true := by decide +kernel
theorem v31850495 : checked 24 31850495 = true := join 24 31850495 (by decide +kernel) v63700990 v63700991
theorem v15925247 : checked 23 15925247 = true := join 23 15925247 (by decide +kernel) v31850494 v31850495
theorem v7962623 : checked 22 7962623 = true := join 22 7962623 (by decide +kernel) v15925246 v15925247
theorem v3981311 : checked 21 3981311 = true := join 21 3981311 (by decide +kernel) v7962622 v7962623
theorem v1990655 : checked 20 1990655 = true := join 20 1990655 (by decide +kernel) v3981310 v3981311
theorem v995327 : checked 19 995327 = true := join 19 995327 (by decide +kernel) v1990654 v1990655
theorem v497663 : checked 18 497663 = true := join 18 497663 (by decide +kernel) v995326 v995327
theorem v248831 : checked 17 248831 = true := join 17 248831 (by decide +kernel) v497662 v497663
theorem v124415 : checked 16 124415 = true := join 16 124415 (by decide +kernel) v248830 v248831
theorem v62207 : checked 15 62207 = true := join 15 62207 (by decide +kernel) v124414 v124415
theorem v31103 : checked 14 31103 = true := join 14 31103 (by decide +kernel) v62206 v62207
theorem v15551 : checked 13 15551 = true := join 13 15551 (by decide +kernel) v31102 v31103
theorem v7775 : checked 12 7775 = true := join 12 7775 (by decide +kernel) v15550 v15551
theorem v3887 : checked 11 3887 = true := join 11 3887 (by decide +kernel) v7774 v7775
theorem v1943 : checked 10 1943 = true := join 10 1943 (by decide +kernel) v3886 v3887
theorem v971 : checked 9 971 = true := join 9 971 (by decide +kernel) v1942 v1943
theorem v485 : checked 8 485 = true := join 8 485 (by decide +kernel) v970 v971
theorem v242 : checked 7 242 = true := join 7 242 (by decide +kernel) v484 v485
theorem v972 : checked 9 972 = true := by decide +kernel
theorem v1946 : checked 10 1946 = true := by decide +kernel
theorem v3894 : checked 11 3894 = true := by decide +kernel
theorem v7790 : checked 12 7790 = true := by decide +kernel
theorem v15582 : checked 13 15582 = true := by decide +kernel
theorem v31166 : checked 14 31166 = true := by decide +kernel
theorem v62334 : checked 15 62334 = true := by decide +kernel
theorem v124670 : checked 16 124670 = true := by decide +kernel
theorem v249342 : checked 17 249342 = true := by decide +kernel
theorem v498686 : checked 18 498686 = true := by decide +kernel
theorem v997374 : checked 19 997374 = true := by decide +kernel
theorem v1994750 : checked 20 1994750 = true := by decide +kernel
theorem v3989502 : checked 21 3989502 = true := by decide +kernel
theorem v7979006 : checked 22 7979006 = true := by decide +kernel
theorem v15958014 : checked 23 15958014 = true := by decide +kernel
theorem v31916030 : checked 24 31916030 = true := by decide +kernel
theorem v31916031 : checked 24 31916031 = true := by decide +kernel
theorem v15958015 : checked 23 15958015 = true := join 23 15958015 (by decide +kernel) v31916030 v31916031
theorem v7979007 : checked 22 7979007 = true := join 22 7979007 (by decide +kernel) v15958014 v15958015
theorem v3989503 : checked 21 3989503 = true := join 21 3989503 (by decide +kernel) v7979006 v7979007
theorem v1994751 : checked 20 1994751 = true := join 20 1994751 (by decide +kernel) v3989502 v3989503
theorem v997375 : checked 19 997375 = true := join 19 997375 (by decide +kernel) v1994750 v1994751
theorem v498687 : checked 18 498687 = true := join 18 498687 (by decide +kernel) v997374 v997375
theorem v249343 : checked 17 249343 = true := join 17 249343 (by decide +kernel) v498686 v498687
theorem v124671 : checked 16 124671 = true := join 16 124671 (by decide +kernel) v249342 v249343
theorem v62335 : checked 15 62335 = true := join 15 62335 (by decide +kernel) v124670 v124671
theorem v31167 : checked 14 31167 = true := join 14 31167 (by decide +kernel) v62334 v62335
theorem v15583 : checked 13 15583 = true := join 13 15583 (by decide +kernel) v31166 v31167
theorem v7791 : checked 12 7791 = true := join 12 7791 (by decide +kernel) v15582 v15583
theorem v3895 : checked 11 3895 = true := join 11 3895 (by decide +kernel) v7790 v7791
theorem v1947 : checked 10 1947 = true := join 10 1947 (by decide +kernel) v3894 v3895
theorem v973 : checked 9 973 = true := join 9 973 (by decide +kernel) v1946 v1947
theorem v486 : checked 8 486 = true := join 8 486 (by decide +kernel) v972 v973
theorem v1948 : checked 10 1948 = true := by decide +kernel
theorem v3898 : checked 11 3898 = true := by decide +kernel
theorem v7798 : checked 12 7798 = true := by decide +kernel
theorem v15598 : checked 13 15598 = true := by decide +kernel
theorem v31198 : checked 14 31198 = true := by decide +kernel
theorem v62398 : checked 15 62398 = true := by decide +kernel
theorem v124798 : checked 16 124798 = true := by decide +kernel
theorem v249598 : checked 17 249598 = true := by decide +kernel
theorem v499198 : checked 18 499198 = true := by decide +kernel
theorem v998398 : checked 19 998398 = true := by decide +kernel
theorem v1996798 : checked 20 1996798 = true := by decide +kernel
theorem v3993598 : checked 21 3993598 = true := by decide +kernel
theorem v7987198 : checked 22 7987198 = true := by decide +kernel
theorem v15974398 : checked 23 15974398 = true := by decide +kernel
theorem v31948798 : checked 24 31948798 = true := by decide +kernel
theorem v31948799 : checked 24 31948799 = true := by decide +kernel
theorem v15974399 : checked 23 15974399 = true := join 23 15974399 (by decide +kernel) v31948798 v31948799
theorem v7987199 : checked 22 7987199 = true := join 22 7987199 (by decide +kernel) v15974398 v15974399
theorem v3993599 : checked 21 3993599 = true := join 21 3993599 (by decide +kernel) v7987198 v7987199
theorem v1996799 : checked 20 1996799 = true := join 20 1996799 (by decide +kernel) v3993598 v3993599
theorem v998399 : checked 19 998399 = true := join 19 998399 (by decide +kernel) v1996798 v1996799
theorem v499199 : checked 18 499199 = true := join 18 499199 (by decide +kernel) v998398 v998399
theorem v249599 : checked 17 249599 = true := join 17 249599 (by decide +kernel) v499198 v499199
theorem v124799 : checked 16 124799 = true := join 16 124799 (by decide +kernel) v249598 v249599
theorem v62399 : checked 15 62399 = true := join 15 62399 (by decide +kernel) v124798 v124799
theorem v31199 : checked 14 31199 = true := join 14 31199 (by decide +kernel) v62398 v62399
theorem v15599 : checked 13 15599 = true := join 13 15599 (by decide +kernel) v31198 v31199
theorem v7799 : checked 12 7799 = true := join 12 7799 (by decide +kernel) v15598 v15599
theorem v3899 : checked 11 3899 = true := join 11 3899 (by decide +kernel) v7798 v7799
theorem v1949 : checked 10 1949 = true := join 10 1949 (by decide +kernel) v3898 v3899
theorem v974 : checked 9 974 = true := join 9 974 (by decide +kernel) v1948 v1949
theorem v3900 : checked 11 3900 = true := by decide +kernel
theorem v7802 : checked 12 7802 = true := by decide +kernel
theorem v15606 : checked 13 15606 = true := by decide +kernel
theorem v31214 : checked 14 31214 = true := by decide +kernel
theorem v62430 : checked 15 62430 = true := by decide +kernel
theorem v124862 : checked 16 124862 = true := by decide +kernel
theorem v249726 : checked 17 249726 = true := by decide +kernel
theorem v499454 : checked 18 499454 = true := by decide +kernel
theorem v998910 : checked 19 998910 = true := by decide +kernel
theorem v1997822 : checked 20 1997822 = true := by decide +kernel
theorem v1997823 : checked 20 1997823 = true := by decide +kernel
theorem v998911 : checked 19 998911 = true := join 19 998911 (by decide +kernel) v1997822 v1997823
theorem v499455 : checked 18 499455 = true := join 18 499455 (by decide +kernel) v998910 v998911
theorem v249727 : checked 17 249727 = true := join 17 249727 (by decide +kernel) v499454 v499455
theorem v124863 : checked 16 124863 = true := join 16 124863 (by decide +kernel) v249726 v249727
theorem v62431 : checked 15 62431 = true := join 15 62431 (by decide +kernel) v124862 v124863
theorem v31215 : checked 14 31215 = true := join 14 31215 (by decide +kernel) v62430 v62431
theorem v15607 : checked 13 15607 = true := join 13 15607 (by decide +kernel) v31214 v31215
theorem v7803 : checked 12 7803 = true := join 12 7803 (by decide +kernel) v15606 v15607
theorem v3901 : checked 11 3901 = true := join 11 3901 (by decide +kernel) v7802 v7803
theorem v1950 : checked 10 1950 = true := join 10 1950 (by decide +kernel) v3900 v3901
theorem v7804 : checked 12 7804 = true := by decide +kernel
theorem v15610 : checked 13 15610 = true := by decide +kernel
theorem v31222 : checked 14 31222 = true := by decide +kernel
theorem v62446 : checked 15 62446 = true := by decide +kernel
theorem v124894 : checked 16 124894 = true := by decide +kernel
theorem v249790 : checked 17 249790 = true := by decide +kernel
theorem v499582 : checked 18 499582 = true := by decide +kernel
theorem v999166 : checked 19 999166 = true := by decide +kernel
theorem v1998334 : checked 20 1998334 = true := by decide +kernel
theorem v3996670 : checked 21 3996670 = true := by decide +kernel
theorem v7993342 : checked 22 7993342 = true := by decide +kernel
theorem v15986686 : checked 23 15986686 = true := by decide +kernel
theorem v31973374 : checked 24 31973374 = true := by decide +kernel
theorem v63946750 : checked 25 63946750 = true := by decide +kernel
theorem v127893502 : checked 26 127893502 = true := by decide +kernel
theorem v127893503 : checked 26 127893503 = true := by decide +kernel
theorem v63946751 : checked 25 63946751 = true := join 25 63946751 (by decide +kernel) v127893502 v127893503
theorem v31973375 : checked 24 31973375 = true := join 24 31973375 (by decide +kernel) v63946750 v63946751
theorem v15986687 : checked 23 15986687 = true := join 23 15986687 (by decide +kernel) v31973374 v31973375
theorem v7993343 : checked 22 7993343 = true := join 22 7993343 (by decide +kernel) v15986686 v15986687
theorem v3996671 : checked 21 3996671 = true := join 21 3996671 (by decide +kernel) v7993342 v7993343
theorem v1998335 : checked 20 1998335 = true := join 20 1998335 (by decide +kernel) v3996670 v3996671
theorem v999167 : checked 19 999167 = true := join 19 999167 (by decide +kernel) v1998334 v1998335
theorem v499583 : checked 18 499583 = true := join 18 499583 (by decide +kernel) v999166 v999167
theorem v249791 : checked 17 249791 = true := join 17 249791 (by decide +kernel) v499582 v499583
theorem v124895 : checked 16 124895 = true := join 16 124895 (by decide +kernel) v249790 v249791
theorem v62447 : checked 15 62447 = true := join 15 62447 (by decide +kernel) v124894 v124895
theorem v31223 : checked 14 31223 = true := join 14 31223 (by decide +kernel) v62446 v62447
theorem v15611 : checked 13 15611 = true := join 13 15611 (by decide +kernel) v31222 v31223
theorem v7805 : checked 12 7805 = true := join 12 7805 (by decide +kernel) v15610 v15611
theorem v3902 : checked 11 3902 = true := join 11 3902 (by decide +kernel) v7804 v7805

end Erdos789
