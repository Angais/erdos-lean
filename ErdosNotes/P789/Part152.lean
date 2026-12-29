import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v4294967036 : checked 31 4294967036 = true := by decide +kernel
theorem v8589934074 : checked 32 8589934074 = true := by decide +kernel
theorem v17179868150 : checked 33 17179868150 = true := by decide +kernel
theorem v34359736302 : checked 34 34359736302 = true := by decide +kernel
theorem v68719472606 : checked 35 68719472606 = true := by decide +kernel
theorem v137438945214 : checked 36 137438945214 = true := by decide +kernel
theorem v274877890430 : checked 37 274877890430 = true := by decide +kernel
theorem v549755780862 : checked 38 549755780862 = true := by decide +kernel
theorem v1099511561726 : checked 39 1099511561726 = true := by decide +kernel
theorem v2199023123454 : checked 40 2199023123454 = true := by decide +kernel
theorem v2199023123455 : checked 40 2199023123455 = true := by decide +kernel
theorem v1099511561727 : checked 39 1099511561727 = true := join 39 1099511561727 (by decide +kernel) v2199023123454 v2199023123455
theorem v549755780863 : checked 38 549755780863 = true := join 38 549755780863 (by decide +kernel) v1099511561726 v1099511561727
theorem v274877890431 : checked 37 274877890431 = true := join 37 274877890431 (by decide +kernel) v549755780862 v549755780863
theorem v137438945215 : checked 36 137438945215 = true := join 36 137438945215 (by decide +kernel) v274877890430 v274877890431
theorem v68719472607 : checked 35 68719472607 = true := join 35 68719472607 (by decide +kernel) v137438945214 v137438945215
theorem v34359736303 : checked 34 34359736303 = true := join 34 34359736303 (by decide +kernel) v68719472606 v68719472607
theorem v17179868151 : checked 33 17179868151 = true := join 33 17179868151 (by decide +kernel) v34359736302 v34359736303
theorem v8589934075 : checked 32 8589934075 = true := join 32 8589934075 (by decide +kernel) v17179868150 v17179868151
theorem v4294967037 : checked 31 4294967037 = true := join 31 4294967037 (by decide +kernel) v8589934074 v8589934075
theorem v2147483518 : checked 30 2147483518 = true := join 30 2147483518 (by decide +kernel) v4294967036 v4294967037
theorem v8589934076 : checked 32 8589934076 = true := by decide +kernel
theorem v17179868154 : checked 33 17179868154 = true := by decide +kernel
theorem v34359736310 : checked 34 34359736310 = true := by decide +kernel
theorem v68719472622 : checked 35 68719472622 = true := by decide +kernel
theorem v137438945246 : checked 36 137438945246 = true := by decide +kernel
theorem v274877890494 : checked 37 274877890494 = true := by decide +kernel
theorem v549755780990 : checked 38 549755780990 = true := by decide +kernel
theorem v1099511561982 : checked 39 1099511561982 = true := by decide +kernel
theorem v2199023123966 : checked 40 2199023123966 = true := by decide +kernel
theorem v4398046247934 : checked 41 4398046247934 = true := by decide +kernel
theorem v8796092495870 : checked 42 8796092495870 = true := by decide +kernel
theorem v17592184991742 : checked 43 17592184991742 = true := by decide +kernel
theorem v17592184991743 : checked 43 17592184991743 = true := by decide +kernel
theorem v8796092495871 : checked 42 8796092495871 = true := join 42 8796092495871 (by decide +kernel) v17592184991742 v17592184991743
theorem v4398046247935 : checked 41 4398046247935 = true := join 41 4398046247935 (by decide +kernel) v8796092495870 v8796092495871
theorem v2199023123967 : checked 40 2199023123967 = true := join 40 2199023123967 (by decide +kernel) v4398046247934 v4398046247935
theorem v1099511561983 : checked 39 1099511561983 = true := join 39 1099511561983 (by decide +kernel) v2199023123966 v2199023123967
theorem v549755780991 : checked 38 549755780991 = true := join 38 549755780991 (by decide +kernel) v1099511561982 v1099511561983
theorem v274877890495 : checked 37 274877890495 = true := join 37 274877890495 (by decide +kernel) v549755780990 v549755780991
theorem v137438945247 : checked 36 137438945247 = true := join 36 137438945247 (by decide +kernel) v274877890494 v274877890495
theorem v68719472623 : checked 35 68719472623 = true := join 35 68719472623 (by decide +kernel) v137438945246 v137438945247
theorem v34359736311 : checked 34 34359736311 = true := join 34 34359736311 (by decide +kernel) v68719472622 v68719472623
theorem v17179868155 : checked 33 17179868155 = true := join 33 17179868155 (by decide +kernel) v34359736310 v34359736311
theorem v8589934077 : checked 32 8589934077 = true := join 32 8589934077 (by decide +kernel) v17179868154 v17179868155
theorem v4294967038 : checked 31 4294967038 = true := join 31 4294967038 (by decide +kernel) v8589934076 v8589934077
theorem v17179868156 : checked 33 17179868156 = true := by decide +kernel
theorem v34359736314 : checked 34 34359736314 = true := by decide +kernel
theorem v68719472630 : checked 35 68719472630 = true := by decide +kernel
theorem v137438945262 : checked 36 137438945262 = true := by decide +kernel
theorem v274877890526 : checked 37 274877890526 = true := by decide +kernel
theorem v549755781054 : checked 38 549755781054 = true := by decide +kernel
theorem v1099511562110 : checked 39 1099511562110 = true := by decide +kernel
theorem v2199023124222 : checked 40 2199023124222 = true := by decide +kernel
theorem v4398046248446 : checked 41 4398046248446 = true := by decide +kernel
theorem v4398046248447 : checked 41 4398046248447 = true := by decide +kernel
theorem v2199023124223 : checked 40 2199023124223 = true := join 40 2199023124223 (by decide +kernel) v4398046248446 v4398046248447
theorem v1099511562111 : checked 39 1099511562111 = true := join 39 1099511562111 (by decide +kernel) v2199023124222 v2199023124223
theorem v549755781055 : checked 38 549755781055 = true := join 38 549755781055 (by decide +kernel) v1099511562110 v1099511562111
theorem v274877890527 : checked 37 274877890527 = true := join 37 274877890527 (by decide +kernel) v549755781054 v549755781055
theorem v137438945263 : checked 36 137438945263 = true := join 36 137438945263 (by decide +kernel) v274877890526 v274877890527
theorem v68719472631 : checked 35 68719472631 = true := join 35 68719472631 (by decide +kernel) v137438945262 v137438945263
theorem v34359736315 : checked 34 34359736315 = true := join 34 34359736315 (by decide +kernel) v68719472630 v68719472631
theorem v17179868157 : checked 33 17179868157 = true := join 33 17179868157 (by decide +kernel) v34359736314 v34359736315
theorem v8589934078 : checked 32 8589934078 = true := join 32 8589934078 (by decide +kernel) v17179868156 v17179868157
theorem v34359736316 : checked 34 34359736316 = true := by decide +kernel
theorem v68719472634 : checked 35 68719472634 = true := by decide +kernel
theorem v137438945270 : checked 36 137438945270 = true := by decide +kernel
theorem v274877890542 : checked 37 274877890542 = true := by decide +kernel
theorem v549755781086 : checked 38 549755781086 = true := by decide +kernel
theorem v1099511562174 : checked 39 1099511562174 = true := by decide +kernel
theorem v2199023124350 : checked 40 2199023124350 = true := by decide +kernel
theorem v4398046248702 : checked 41 4398046248702 = true := by decide +kernel
theorem v8796092497406 : checked 42 8796092497406 = true := by decide +kernel
theorem v17592184994814 : checked 43 17592184994814 = true := by decide +kernel
theorem v35184369989630 : checked 44 35184369989630 = true := by decide +kernel
theorem v35184369989631 : checked 44 35184369989631 = true := by decide +kernel
theorem v17592184994815 : checked 43 17592184994815 = true := join 43 17592184994815 (by decide +kernel) v35184369989630 v35184369989631
theorem v8796092497407 : checked 42 8796092497407 = true := join 42 8796092497407 (by decide +kernel) v17592184994814 v17592184994815
theorem v4398046248703 : checked 41 4398046248703 = true := join 41 4398046248703 (by decide +kernel) v8796092497406 v8796092497407
theorem v2199023124351 : checked 40 2199023124351 = true := join 40 2199023124351 (by decide +kernel) v4398046248702 v4398046248703
theorem v1099511562175 : checked 39 1099511562175 = true := join 39 1099511562175 (by decide +kernel) v2199023124350 v2199023124351
theorem v549755781087 : checked 38 549755781087 = true := join 38 549755781087 (by decide +kernel) v1099511562174 v1099511562175
theorem v274877890543 : checked 37 274877890543 = true := join 37 274877890543 (by decide +kernel) v549755781086 v549755781087
theorem v137438945271 : checked 36 137438945271 = true := join 36 137438945271 (by decide +kernel) v274877890542 v274877890543
theorem v68719472635 : checked 35 68719472635 = true := join 35 68719472635 (by decide +kernel) v137438945270 v137438945271
theorem v34359736317 : checked 34 34359736317 = true := join 34 34359736317 (by decide +kernel) v68719472634 v68719472635
theorem v17179868158 : checked 33 17179868158 = true := join 33 17179868158 (by decide +kernel) v34359736316 v34359736317
theorem v68719472636 : checked 35 68719472636 = true := by decide +kernel
theorem v137438945274 : checked 36 137438945274 = true := by decide +kernel
theorem v274877890550 : checked 37 274877890550 = true := by decide +kernel
theorem v549755781102 : checked 38 549755781102 = true := by decide +kernel
theorem v1099511562206 : checked 39 1099511562206 = true := by decide +kernel
theorem v2199023124414 : checked 40 2199023124414 = true := by decide +kernel
theorem v4398046248830 : checked 41 4398046248830 = true := by decide +kernel
theorem v4398046248831 : checked 41 4398046248831 = true := by decide +kernel
theorem v2199023124415 : checked 40 2199023124415 = true := join 40 2199023124415 (by decide +kernel) v4398046248830 v4398046248831
theorem v1099511562207 : checked 39 1099511562207 = true := join 39 1099511562207 (by decide +kernel) v2199023124414 v2199023124415
theorem v549755781103 : checked 38 549755781103 = true := join 38 549755781103 (by decide +kernel) v1099511562206 v1099511562207
theorem v274877890551 : checked 37 274877890551 = true := join 37 274877890551 (by decide +kernel) v549755781102 v549755781103
theorem v137438945275 : checked 36 137438945275 = true := join 36 137438945275 (by decide +kernel) v274877890550 v274877890551
theorem v68719472637 : checked 35 68719472637 = true := join 35 68719472637 (by decide +kernel) v137438945274 v137438945275
theorem v34359736318 : checked 34 34359736318 = true := join 34 34359736318 (by decide +kernel) v68719472636 v68719472637
theorem v137438945276 : checked 36 137438945276 = true := by decide +kernel
theorem v274877890554 : checked 37 274877890554 = true := by decide +kernel
theorem v549755781110 : checked 38 549755781110 = true := by decide +kernel
theorem v1099511562222 : checked 39 1099511562222 = true := by decide +kernel
theorem v2199023124446 : checked 40 2199023124446 = true := by decide +kernel
theorem v4398046248894 : checked 41 4398046248894 = true := by decide +kernel
theorem v8796092497790 : checked 42 8796092497790 = true := by decide +kernel
theorem v17592184995582 : checked 43 17592184995582 = true := by decide +kernel
theorem v17592184995583 : checked 43 17592184995583 = true := by decide +kernel
theorem v8796092497791 : checked 42 8796092497791 = true := join 42 8796092497791 (by decide +kernel) v17592184995582 v17592184995583
theorem v4398046248895 : checked 41 4398046248895 = true := join 41 4398046248895 (by decide +kernel) v8796092497790 v8796092497791
theorem v2199023124447 : checked 40 2199023124447 = true := join 40 2199023124447 (by decide +kernel) v4398046248894 v4398046248895
theorem v1099511562223 : checked 39 1099511562223 = true := join 39 1099511562223 (by decide +kernel) v2199023124446 v2199023124447
theorem v549755781111 : checked 38 549755781111 = true := join 38 549755781111 (by decide +kernel) v1099511562222 v1099511562223
theorem v274877890555 : checked 37 274877890555 = true := join 37 274877890555 (by decide +kernel) v549755781110 v549755781111
theorem v137438945277 : checked 36 137438945277 = true := join 36 137438945277 (by decide +kernel) v274877890554 v274877890555
theorem v68719472638 : checked 35 68719472638 = true := join 35 68719472638 (by decide +kernel) v137438945276 v137438945277
theorem v274877890556 : checked 37 274877890556 = true := by decide +kernel
theorem v549755781114 : checked 38 549755781114 = true := by decide +kernel
theorem v1099511562230 : checked 39 1099511562230 = true := by decide +kernel
theorem v2199023124462 : checked 40 2199023124462 = true := by decide +kernel
theorem v4398046248926 : checked 41 4398046248926 = true := by decide +kernel
theorem v4398046248927 : checked 41 4398046248927 = true := by decide +kernel
theorem v2199023124463 : checked 40 2199023124463 = true := join 40 2199023124463 (by decide +kernel) v4398046248926 v4398046248927
theorem v1099511562231 : checked 39 1099511562231 = true := join 39 1099511562231 (by decide +kernel) v2199023124462 v2199023124463
theorem v549755781115 : checked 38 549755781115 = true := join 38 549755781115 (by decide +kernel) v1099511562230 v1099511562231
theorem v274877890557 : checked 37 274877890557 = true := join 37 274877890557 (by decide +kernel) v549755781114 v549755781115
theorem v137438945278 : checked 36 137438945278 = true := join 36 137438945278 (by decide +kernel) v274877890556 v274877890557
theorem v549755781116 : checked 38 549755781116 = true := by decide +kernel
theorem v1099511562234 : checked 39 1099511562234 = true := by decide +kernel
theorem v2199023124470 : checked 40 2199023124470 = true := by decide +kernel
theorem v4398046248942 : checked 41 4398046248942 = true := by decide +kernel
theorem v8796092497886 : checked 42 8796092497886 = true := by decide +kernel
theorem v17592184995774 : checked 43 17592184995774 = true := by decide +kernel
theorem v17592184995775 : checked 43 17592184995775 = true := by decide +kernel
theorem v8796092497887 : checked 42 8796092497887 = true := join 42 8796092497887 (by decide +kernel) v17592184995774 v17592184995775
theorem v4398046248943 : checked 41 4398046248943 = true := join 41 4398046248943 (by decide +kernel) v8796092497886 v8796092497887
theorem v2199023124471 : checked 40 2199023124471 = true := join 40 2199023124471 (by decide +kernel) v4398046248942 v4398046248943
theorem v1099511562235 : checked 39 1099511562235 = true := join 39 1099511562235 (by decide +kernel) v2199023124470 v2199023124471
theorem v549755781117 : checked 38 549755781117 = true := join 38 549755781117 (by decide +kernel) v1099511562234 v1099511562235
theorem v274877890558 : checked 37 274877890558 = true := join 37 274877890558 (by decide +kernel) v549755781116 v549755781117
theorem v1099511562236 : checked 39 1099511562236 = true := by decide +kernel
theorem v2199023124474 : checked 40 2199023124474 = true := by decide +kernel
theorem v4398046248950 : checked 41 4398046248950 = true := by decide +kernel
theorem v8796092497902 : checked 42 8796092497902 = true := by decide +kernel
theorem v8796092497903 : checked 42 8796092497903 = true := by decide +kernel
theorem v4398046248951 : checked 41 4398046248951 = true := join 41 4398046248951 (by decide +kernel) v8796092497902 v8796092497903
theorem v2199023124475 : checked 40 2199023124475 = true := join 40 2199023124475 (by decide +kernel) v4398046248950 v4398046248951
theorem v1099511562237 : checked 39 1099511562237 = true := join 39 1099511562237 (by decide +kernel) v2199023124474 v2199023124475
theorem v549755781118 : checked 38 549755781118 = true := join 38 549755781118 (by decide +kernel) v1099511562236 v1099511562237
theorem v2199023124476 : checked 40 2199023124476 = true := by decide +kernel
theorem v4398046248954 : checked 41 4398046248954 = true := by decide +kernel
theorem v8796092497910 : checked 42 8796092497910 = true := by decide +kernel
theorem v17592184995822 : checked 43 17592184995822 = true := by decide +kernel
theorem v17592184995823 : checked 43 17592184995823 = true := by decide +kernel
theorem v8796092497911 : checked 42 8796092497911 = true := join 42 8796092497911 (by decide +kernel) v17592184995822 v17592184995823
theorem v4398046248955 : checked 41 4398046248955 = true := join 41 4398046248955 (by decide +kernel) v8796092497910 v8796092497911
theorem v2199023124477 : checked 40 2199023124477 = true := join 40 2199023124477 (by decide +kernel) v4398046248954 v4398046248955
theorem v1099511562238 : checked 39 1099511562238 = true := join 39 1099511562238 (by decide +kernel) v2199023124476 v2199023124477
theorem v4398046248956 : checked 41 4398046248956 = true := by decide +kernel
theorem v8796092497914 : checked 42 8796092497914 = true := by decide +kernel
theorem v17592184995830 : checked 43 17592184995830 = true := by decide +kernel
theorem v35184369991662 : checked 44 35184369991662 = true := by decide +kernel
theorem v35184369991663 : checked 44 35184369991663 = true := by decide +kernel
theorem v17592184995831 : checked 43 17592184995831 = true := join 43 17592184995831 (by decide +kernel) v35184369991662 v35184369991663
theorem v8796092497915 : checked 42 8796092497915 = true := join 42 8796092497915 (by decide +kernel) v17592184995830 v17592184995831
theorem v4398046248957 : checked 41 4398046248957 = true := join 41 4398046248957 (by decide +kernel) v8796092497914 v8796092497915
theorem v2199023124478 : checked 40 2199023124478 = true := join 40 2199023124478 (by decide +kernel) v4398046248956 v4398046248957
theorem v4398046248958 : checked 41 4398046248958 = true := by decide +kernel
theorem v17592184995836 : checked 43 17592184995836 = true := by decide +kernel
theorem v35184369991674 : checked 44 35184369991674 = true := by decide +kernel
theorem v70368739983350 : checked 45 70368739983350 = true := by decide +kernel
theorem v70368739983351 : checked 45 70368739983351 = true := by decide +kernel
theorem v35184369991675 : checked 44 35184369991675 = true := join 44 35184369991675 (by decide +kernel) v70368739983350 v70368739983351
theorem v17592184995837 : checked 43 17592184995837 = true := join 43 17592184995837 (by decide +kernel) v35184369991674 v35184369991675
theorem v8796092497918 : checked 42 8796092497918 = true := join 42 8796092497918 (by decide +kernel) v17592184995836 v17592184995837
theorem v17592184995838 : checked 43 17592184995838 = true := by decide +kernel
theorem v35184369991678 : checked 44 35184369991678 = true := by decide +kernel
theorem v70368739983358 : checked 45 70368739983358 = true := by decide +kernel
theorem v281474959933436 : checked 47 281474959933436 = true := by decide +kernel
theorem v281474959933437 : checked 47 281474959933437 = true := by decide +kernel
theorem v140737479966718 : checked 46 140737479966718 = true := join 46 140737479966718 (by decide +kernel) v281474959933436 v281474959933437
theorem v281474959933438 : checked 47 281474959933438 = true := by decide +kernel
theorem v562949919866878 : checked 48 562949919866878 = true := by decide +kernel
theorem v1125899839733758 : checked 49 1125899839733758 = true := by decide +kernel
theorem v2251799679467518 : checked 50 2251799679467518 = true := by decide +kernel
theorem v4503599358935038 : checked 51 4503599358935038 = true := by decide +kernel
theorem v9007198717870078 : checked 52 9007198717870078 = true := by decide +kernel
theorem v18014397435740158 : checked 53 18014397435740158 = true := by decide +kernel
theorem v36028794871480318 : checked 54 36028794871480318 = true := by decide +kernel
theorem v36028794871480319 : checked 54 36028794871480319 = true := by decide +kernel
theorem v18014397435740159 : checked 53 18014397435740159 = true := join 53 18014397435740159 (by decide +kernel) v36028794871480318 v36028794871480319
theorem v9007198717870079 : checked 52 9007198717870079 = true := join 52 9007198717870079 (by decide +kernel) v18014397435740158 v18014397435740159
theorem v4503599358935039 : checked 51 4503599358935039 = true := join 51 4503599358935039 (by decide +kernel) v9007198717870078 v9007198717870079
theorem v2251799679467519 : checked 50 2251799679467519 = true := join 50 2251799679467519 (by decide +kernel) v4503599358935038 v4503599358935039
theorem v1125899839733759 : checked 49 1125899839733759 = true := join 49 1125899839733759 (by decide +kernel) v2251799679467518 v2251799679467519
theorem v562949919866879 : checked 48 562949919866879 = true := join 48 562949919866879 (by decide +kernel) v1125899839733758 v1125899839733759
theorem v281474959933439 : checked 47 281474959933439 = true := join 47 281474959933439 (by decide +kernel) v562949919866878 v562949919866879
theorem v140737479966719 : checked 46 140737479966719 = true := join 46 140737479966719 (by decide +kernel) v281474959933438 v281474959933439
theorem v70368739983359 : checked 45 70368739983359 = true := join 45 70368739983359 (by decide +kernel) v140737479966718 v140737479966719
theorem v35184369991679 : checked 44 35184369991679 = true := join 44 35184369991679 (by decide +kernel) v70368739983358 v70368739983359
theorem v17592184995839 : checked 43 17592184995839 = true := join 43 17592184995839 (by decide +kernel) v35184369991678 v35184369991679
theorem v8796092497919 : checked 42 8796092497919 = true := join 42 8796092497919 (by decide +kernel) v17592184995838 v17592184995839
theorem v4398046248959 : checked 41 4398046248959 = true := join 41 4398046248959 (by decide +kernel) v8796092497918 v8796092497919
theorem v2199023124479 : checked 40 2199023124479 = true := join 40 2199023124479 (by decide +kernel) v4398046248958 v4398046248959
theorem v1099511562239 : checked 39 1099511562239 = true := join 39 1099511562239 (by decide +kernel) v2199023124478 v2199023124479
theorem v549755781119 : checked 38 549755781119 = true := join 38 549755781119 (by decide +kernel) v1099511562238 v1099511562239
theorem v274877890559 : checked 37 274877890559 = true := join 37 274877890559 (by decide +kernel) v549755781118 v549755781119
theorem v137438945279 : checked 36 137438945279 = true := join 36 137438945279 (by decide +kernel) v274877890558 v274877890559
theorem v68719472639 : checked 35 68719472639 = true := join 35 68719472639 (by decide +kernel) v137438945278 v137438945279
theorem v34359736319 : checked 34 34359736319 = true := join 34 34359736319 (by decide +kernel) v68719472638 v68719472639
theorem v17179868159 : checked 33 17179868159 = true := join 33 17179868159 (by decide +kernel) v34359736318 v34359736319
theorem v8589934079 : checked 32 8589934079 = true := join 32 8589934079 (by decide +kernel) v17179868158 v17179868159
theorem v4294967039 : checked 31 4294967039 = true := join 31 4294967039 (by decide +kernel) v8589934078 v8589934079
theorem v2147483519 : checked 30 2147483519 = true := join 30 2147483519 (by decide +kernel) v4294967038 v4294967039
theorem v1073741759 : checked 29 1073741759 = true := join 29 1073741759 (by decide +kernel) v2147483518 v2147483519
theorem v134217720 : checked 26 134217720 = true := by decide +kernel
theorem v268435442 : checked 27 268435442 = true := by decide +kernel
theorem v536870886 : checked 28 536870886 = true := by decide +kernel
theorem v1073741774 : checked 29 1073741774 = true := by decide +kernel
theorem v2147483550 : checked 30 2147483550 = true := by decide +kernel
theorem v4294967102 : checked 31 4294967102 = true := by decide +kernel
theorem v8589934206 : checked 32 8589934206 = true := by decide +kernel
theorem v17179868414 : checked 33 17179868414 = true := by decide +kernel
theorem v34359736830 : checked 34 34359736830 = true := by decide +kernel
theorem v68719473662 : checked 35 68719473662 = true := by decide +kernel
theorem v137438947326 : checked 36 137438947326 = true := by decide +kernel
theorem v274877894654 : checked 37 274877894654 = true := by decide +kernel
theorem v549755789310 : checked 38 549755789310 = true := by decide +kernel
theorem v1099511578622 : checked 39 1099511578622 = true := by decide +kernel
theorem v2199023157246 : checked 40 2199023157246 = true := by decide +kernel
theorem v2199023157247 : checked 40 2199023157247 = true := by decide +kernel
theorem v1099511578623 : checked 39 1099511578623 = true := join 39 1099511578623 (by decide +kernel) v2199023157246 v2199023157247
theorem v549755789311 : checked 38 549755789311 = true := join 38 549755789311 (by decide +kernel) v1099511578622 v1099511578623
theorem v274877894655 : checked 37 274877894655 = true := join 37 274877894655 (by decide +kernel) v549755789310 v549755789311
theorem v137438947327 : checked 36 137438947327 = true := join 36 137438947327 (by decide +kernel) v274877894654 v274877894655
theorem v68719473663 : checked 35 68719473663 = true := join 35 68719473663 (by decide +kernel) v137438947326 v137438947327
theorem v34359736831 : checked 34 34359736831 = true := join 34 34359736831 (by decide +kernel) v68719473662 v68719473663
theorem v17179868415 : checked 33 17179868415 = true := join 33 17179868415 (by decide +kernel) v34359736830 v34359736831
theorem v8589934207 : checked 32 8589934207 = true := join 32 8589934207 (by decide +kernel) v17179868414 v17179868415
theorem v4294967103 : checked 31 4294967103 = true := join 31 4294967103 (by decide +kernel) v8589934206 v8589934207
theorem v2147483551 : checked 30 2147483551 = true := join 30 2147483551 (by decide +kernel) v4294967102 v4294967103
theorem v1073741775 : checked 29 1073741775 = true := join 29 1073741775 (by decide +kernel) v2147483550 v2147483551
theorem v536870887 : checked 28 536870887 = true := join 28 536870887 (by decide +kernel) v1073741774 v1073741775
theorem v268435443 : checked 27 268435443 = true := join 27 268435443 (by decide +kernel) v536870886 v536870887
theorem v134217721 : checked 26 134217721 = true := join 26 134217721 (by decide +kernel) v268435442 v268435443
theorem v67108860 : checked 25 67108860 = true := join 25 67108860 (by decide +kernel) v134217720 v134217721
theorem v268435444 : checked 27 268435444 = true := by decide +kernel
theorem v536870890 : checked 28 536870890 = true := by decide +kernel
theorem v1073741782 : checked 29 1073741782 = true := by decide +kernel
theorem v2147483566 : checked 30 2147483566 = true := by decide +kernel
theorem v4294967134 : checked 31 4294967134 = true := by decide +kernel
theorem v8589934270 : checked 32 8589934270 = true := by decide +kernel
theorem v17179868542 : checked 33 17179868542 = true := by decide +kernel
theorem v34359737086 : checked 34 34359737086 = true := by decide +kernel
theorem v68719474174 : checked 35 68719474174 = true := by decide +kernel
theorem v137438948350 : checked 36 137438948350 = true := by decide +kernel
theorem v274877896702 : checked 37 274877896702 = true := by decide +kernel
theorem v549755793406 : checked 38 549755793406 = true := by decide +kernel
theorem v1099511586814 : checked 39 1099511586814 = true := by decide +kernel
theorem v1099511586815 : checked 39 1099511586815 = true := by decide +kernel
theorem v549755793407 : checked 38 549755793407 = true := join 38 549755793407 (by decide +kernel) v1099511586814 v1099511586815
theorem v274877896703 : checked 37 274877896703 = true := join 37 274877896703 (by decide +kernel) v549755793406 v549755793407
theorem v137438948351 : checked 36 137438948351 = true := join 36 137438948351 (by decide +kernel) v274877896702 v274877896703
theorem v68719474175 : checked 35 68719474175 = true := join 35 68719474175 (by decide +kernel) v137438948350 v137438948351
theorem v34359737087 : checked 34 34359737087 = true := join 34 34359737087 (by decide +kernel) v68719474174 v68719474175
theorem v17179868543 : checked 33 17179868543 = true := join 33 17179868543 (by decide +kernel) v34359737086 v34359737087
theorem v8589934271 : checked 32 8589934271 = true := join 32 8589934271 (by decide +kernel) v17179868542 v17179868543
theorem v4294967135 : checked 31 4294967135 = true := join 31 4294967135 (by decide +kernel) v8589934270 v8589934271
theorem v2147483567 : checked 30 2147483567 = true := join 30 2147483567 (by decide +kernel) v4294967134 v4294967135
theorem v1073741783 : checked 29 1073741783 = true := join 29 1073741783 (by decide +kernel) v2147483566 v2147483567
theorem v536870891 : checked 28 536870891 = true := join 28 536870891 (by decide +kernel) v1073741782 v1073741783
theorem v268435445 : checked 27 268435445 = true := join 27 268435445 (by decide +kernel) v536870890 v536870891
theorem v134217722 : checked 26 134217722 = true := join 26 134217722 (by decide +kernel) v268435444 v268435445
theorem v536870892 : checked 28 536870892 = true := by decide +kernel
theorem v1073741786 : checked 29 1073741786 = true := by decide +kernel
theorem v2147483574 : checked 30 2147483574 = true := by decide +kernel
theorem v4294967150 : checked 31 4294967150 = true := by decide +kernel
theorem v8589934302 : checked 32 8589934302 = true := by decide +kernel
theorem v17179868606 : checked 33 17179868606 = true := by decide +kernel
theorem v34359737214 : checked 34 34359737214 = true := by decide +kernel
theorem v68719474430 : checked 35 68719474430 = true := by decide +kernel
theorem v137438948862 : checked 36 137438948862 = true := by decide +kernel
theorem v274877897726 : checked 37 274877897726 = true := by decide +kernel
theorem v549755795454 : checked 38 549755795454 = true := by decide +kernel
theorem v1099511590910 : checked 39 1099511590910 = true := by decide +kernel
theorem v1099511590911 : checked 39 1099511590911 = true := by decide +kernel
theorem v549755795455 : checked 38 549755795455 = true := join 38 549755795455 (by decide +kernel) v1099511590910 v1099511590911
theorem v274877897727 : checked 37 274877897727 = true := join 37 274877897727 (by decide +kernel) v549755795454 v549755795455
theorem v137438948863 : checked 36 137438948863 = true := join 36 137438948863 (by decide +kernel) v274877897726 v274877897727
theorem v68719474431 : checked 35 68719474431 = true := join 35 68719474431 (by decide +kernel) v137438948862 v137438948863
theorem v34359737215 : checked 34 34359737215 = true := join 34 34359737215 (by decide +kernel) v68719474430 v68719474431
theorem v17179868607 : checked 33 17179868607 = true := join 33 17179868607 (by decide +kernel) v34359737214 v34359737215
theorem v8589934303 : checked 32 8589934303 = true := join 32 8589934303 (by decide +kernel) v17179868606 v17179868607
theorem v4294967151 : checked 31 4294967151 = true := join 31 4294967151 (by decide +kernel) v8589934302 v8589934303
theorem v2147483575 : checked 30 2147483575 = true := join 30 2147483575 (by decide +kernel) v4294967150 v4294967151
theorem v1073741787 : checked 29 1073741787 = true := join 29 1073741787 (by decide +kernel) v2147483574 v2147483575
theorem v536870893 : checked 28 536870893 = true := join 28 536870893 (by decide +kernel) v1073741786 v1073741787
theorem v268435446 : checked 27 268435446 = true := join 27 268435446 (by decide +kernel) v536870892 v536870893

end Erdos789
