import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v980 : checked 9 980 = true := by decide +kernel
theorem v1962 : checked 10 1962 = true := by decide +kernel
theorem v3926 : checked 11 3926 = true := by decide +kernel
theorem v7854 : checked 12 7854 = true := by decide +kernel
theorem v15710 : checked 13 15710 = true := by decide +kernel
theorem v31422 : checked 14 31422 = true := by decide +kernel
theorem v62846 : checked 15 62846 = true := by decide +kernel
theorem v125694 : checked 16 125694 = true := by decide +kernel
theorem v251390 : checked 17 251390 = true := by decide +kernel
theorem v502782 : checked 18 502782 = true := by decide +kernel
theorem v1005566 : checked 19 1005566 = true := by decide +kernel
theorem v2011134 : checked 20 2011134 = true := by decide +kernel
theorem v2011135 : checked 20 2011135 = true := by decide +kernel
theorem v1005567 : checked 19 1005567 = true := join 19 1005567 (by decide +kernel) v2011134 v2011135
theorem v502783 : checked 18 502783 = true := join 18 502783 (by decide +kernel) v1005566 v1005567
theorem v251391 : checked 17 251391 = true := join 17 251391 (by decide +kernel) v502782 v502783
theorem v125695 : checked 16 125695 = true := join 16 125695 (by decide +kernel) v251390 v251391
theorem v62847 : checked 15 62847 = true := join 15 62847 (by decide +kernel) v125694 v125695
theorem v31423 : checked 14 31423 = true := join 14 31423 (by decide +kernel) v62846 v62847
theorem v15711 : checked 13 15711 = true := join 13 15711 (by decide +kernel) v31422 v31423
theorem v7855 : checked 12 7855 = true := join 12 7855 (by decide +kernel) v15710 v15711
theorem v3927 : checked 11 3927 = true := join 11 3927 (by decide +kernel) v7854 v7855
theorem v1963 : checked 10 1963 = true := join 10 1963 (by decide +kernel) v3926 v3927
theorem v981 : checked 9 981 = true := join 9 981 (by decide +kernel) v1962 v1963
theorem v490 : checked 8 490 = true := join 8 490 (by decide +kernel) v980 v981
theorem v1964 : checked 10 1964 = true := by decide +kernel
theorem v3930 : checked 11 3930 = true := by decide +kernel
theorem v7862 : checked 12 7862 = true := by decide +kernel
theorem v15726 : checked 13 15726 = true := by decide +kernel
theorem v31454 : checked 14 31454 = true := by decide +kernel
theorem v62910 : checked 15 62910 = true := by decide +kernel
theorem v125822 : checked 16 125822 = true := by decide +kernel
theorem v251646 : checked 17 251646 = true := by decide +kernel
theorem v503294 : checked 18 503294 = true := by decide +kernel
theorem v1006590 : checked 19 1006590 = true := by decide +kernel
theorem v2013182 : checked 20 2013182 = true := by decide +kernel
theorem v4026366 : checked 21 4026366 = true := by decide +kernel
theorem v8052734 : checked 22 8052734 = true := by decide +kernel
theorem v16105470 : checked 23 16105470 = true := by decide +kernel
theorem v16105471 : checked 23 16105471 = true := by decide +kernel
theorem v8052735 : checked 22 8052735 = true := join 22 8052735 (by decide +kernel) v16105470 v16105471
theorem v4026367 : checked 21 4026367 = true := join 21 4026367 (by decide +kernel) v8052734 v8052735
theorem v2013183 : checked 20 2013183 = true := join 20 2013183 (by decide +kernel) v4026366 v4026367
theorem v1006591 : checked 19 1006591 = true := join 19 1006591 (by decide +kernel) v2013182 v2013183
theorem v503295 : checked 18 503295 = true := join 18 503295 (by decide +kernel) v1006590 v1006591
theorem v251647 : checked 17 251647 = true := join 17 251647 (by decide +kernel) v503294 v503295
theorem v125823 : checked 16 125823 = true := join 16 125823 (by decide +kernel) v251646 v251647
theorem v62911 : checked 15 62911 = true := join 15 62911 (by decide +kernel) v125822 v125823
theorem v31455 : checked 14 31455 = true := join 14 31455 (by decide +kernel) v62910 v62911
theorem v15727 : checked 13 15727 = true := join 13 15727 (by decide +kernel) v31454 v31455
theorem v7863 : checked 12 7863 = true := join 12 7863 (by decide +kernel) v15726 v15727
theorem v3931 : checked 11 3931 = true := join 11 3931 (by decide +kernel) v7862 v7863
theorem v1965 : checked 10 1965 = true := join 10 1965 (by decide +kernel) v3930 v3931
theorem v982 : checked 9 982 = true := join 9 982 (by decide +kernel) v1964 v1965
theorem v3932 : checked 11 3932 = true := by decide +kernel
theorem v7866 : checked 12 7866 = true := by decide +kernel
theorem v15734 : checked 13 15734 = true := by decide +kernel
theorem v31470 : checked 14 31470 = true := by decide +kernel
theorem v62942 : checked 15 62942 = true := by decide +kernel
theorem v125886 : checked 16 125886 = true := by decide +kernel
theorem v251774 : checked 17 251774 = true := by decide +kernel
theorem v503550 : checked 18 503550 = true := by decide +kernel
theorem v1007102 : checked 19 1007102 = true := by decide +kernel
theorem v2014206 : checked 20 2014206 = true := by decide +kernel
theorem v4028414 : checked 21 4028414 = true := by decide +kernel
theorem v8056830 : checked 22 8056830 = true := by decide +kernel
theorem v8056831 : checked 22 8056831 = true := by decide +kernel
theorem v4028415 : checked 21 4028415 = true := join 21 4028415 (by decide +kernel) v8056830 v8056831
theorem v2014207 : checked 20 2014207 = true := join 20 2014207 (by decide +kernel) v4028414 v4028415
theorem v1007103 : checked 19 1007103 = true := join 19 1007103 (by decide +kernel) v2014206 v2014207
theorem v503551 : checked 18 503551 = true := join 18 503551 (by decide +kernel) v1007102 v1007103
theorem v251775 : checked 17 251775 = true := join 17 251775 (by decide +kernel) v503550 v503551
theorem v125887 : checked 16 125887 = true := join 16 125887 (by decide +kernel) v251774 v251775
theorem v62943 : checked 15 62943 = true := join 15 62943 (by decide +kernel) v125886 v125887
theorem v31471 : checked 14 31471 = true := join 14 31471 (by decide +kernel) v62942 v62943
theorem v15735 : checked 13 15735 = true := join 13 15735 (by decide +kernel) v31470 v31471
theorem v7867 : checked 12 7867 = true := join 12 7867 (by decide +kernel) v15734 v15735
theorem v3933 : checked 11 3933 = true := join 11 3933 (by decide +kernel) v7866 v7867
theorem v1966 : checked 10 1966 = true := join 10 1966 (by decide +kernel) v3932 v3933
theorem v7868 : checked 12 7868 = true := by decide +kernel
theorem v15738 : checked 13 15738 = true := by decide +kernel
theorem v31478 : checked 14 31478 = true := by decide +kernel
theorem v62958 : checked 15 62958 = true := by decide +kernel
theorem v125918 : checked 16 125918 = true := by decide +kernel
theorem v251838 : checked 17 251838 = true := by decide +kernel
theorem v503678 : checked 18 503678 = true := by decide +kernel
theorem v1007358 : checked 19 1007358 = true := by decide +kernel
theorem v2014718 : checked 20 2014718 = true := by decide +kernel
theorem v4029438 : checked 21 4029438 = true := by decide +kernel
theorem v4029439 : checked 21 4029439 = true := by decide +kernel
theorem v2014719 : checked 20 2014719 = true := join 20 2014719 (by decide +kernel) v4029438 v4029439
theorem v1007359 : checked 19 1007359 = true := join 19 1007359 (by decide +kernel) v2014718 v2014719
theorem v503679 : checked 18 503679 = true := join 18 503679 (by decide +kernel) v1007358 v1007359
theorem v251839 : checked 17 251839 = true := join 17 251839 (by decide +kernel) v503678 v503679
theorem v125919 : checked 16 125919 = true := join 16 125919 (by decide +kernel) v251838 v251839
theorem v62959 : checked 15 62959 = true := join 15 62959 (by decide +kernel) v125918 v125919
theorem v31479 : checked 14 31479 = true := join 14 31479 (by decide +kernel) v62958 v62959
theorem v15739 : checked 13 15739 = true := join 13 15739 (by decide +kernel) v31478 v31479
theorem v7869 : checked 12 7869 = true := join 12 7869 (by decide +kernel) v15738 v15739
theorem v3934 : checked 11 3934 = true := join 11 3934 (by decide +kernel) v7868 v7869
theorem v15740 : checked 13 15740 = true := by decide +kernel
theorem v31482 : checked 14 31482 = true := by decide +kernel
theorem v31483 : checked 14 31483 = true := by decide +kernel
theorem v15741 : checked 13 15741 = true := join 13 15741 (by decide +kernel) v31482 v31483
theorem v7870 : checked 12 7870 = true := join 12 7870 (by decide +kernel) v15740 v15741
theorem v31484 : checked 14 31484 = true := by decide +kernel
theorem v62970 : checked 15 62970 = true := by decide +kernel
theorem v125942 : checked 16 125942 = true := by decide +kernel
theorem v251886 : checked 17 251886 = true := by decide +kernel
theorem v503774 : checked 18 503774 = true := by decide +kernel
theorem v1007550 : checked 19 1007550 = true := by decide +kernel
theorem v1007551 : checked 19 1007551 = true := by decide +kernel
theorem v503775 : checked 18 503775 = true := join 18 503775 (by decide +kernel) v1007550 v1007551
theorem v251887 : checked 17 251887 = true := join 17 251887 (by decide +kernel) v503774 v503775
theorem v125943 : checked 16 125943 = true := join 16 125943 (by decide +kernel) v251886 v251887
theorem v62971 : checked 15 62971 = true := join 15 62971 (by decide +kernel) v125942 v125943
theorem v31485 : checked 14 31485 = true := join 14 31485 (by decide +kernel) v62970 v62971
theorem v15742 : checked 13 15742 = true := join 13 15742 (by decide +kernel) v31484 v31485
theorem v62972 : checked 15 62972 = true := by decide +kernel
theorem v125946 : checked 16 125946 = true := by decide +kernel
theorem v251894 : checked 17 251894 = true := by decide +kernel
theorem v503790 : checked 18 503790 = true := by decide +kernel
theorem v1007582 : checked 19 1007582 = true := by decide +kernel
theorem v2015166 : checked 20 2015166 = true := by decide +kernel
theorem v4030334 : checked 21 4030334 = true := by decide +kernel
theorem v8060670 : checked 22 8060670 = true := by decide +kernel
theorem v16121342 : checked 23 16121342 = true := by decide +kernel
theorem v32242686 : checked 24 32242686 = true := by decide +kernel
theorem v32242687 : checked 24 32242687 = true := by decide +kernel
theorem v16121343 : checked 23 16121343 = true := join 23 16121343 (by decide +kernel) v32242686 v32242687
theorem v8060671 : checked 22 8060671 = true := join 22 8060671 (by decide +kernel) v16121342 v16121343
theorem v4030335 : checked 21 4030335 = true := join 21 4030335 (by decide +kernel) v8060670 v8060671
theorem v2015167 : checked 20 2015167 = true := join 20 2015167 (by decide +kernel) v4030334 v4030335
theorem v1007583 : checked 19 1007583 = true := join 19 1007583 (by decide +kernel) v2015166 v2015167
theorem v503791 : checked 18 503791 = true := join 18 503791 (by decide +kernel) v1007582 v1007583
theorem v251895 : checked 17 251895 = true := join 17 251895 (by decide +kernel) v503790 v503791
theorem v125947 : checked 16 125947 = true := join 16 125947 (by decide +kernel) v251894 v251895
theorem v62973 : checked 15 62973 = true := join 15 62973 (by decide +kernel) v125946 v125947
theorem v31486 : checked 14 31486 = true := join 14 31486 (by decide +kernel) v62972 v62973
theorem v125948 : checked 16 125948 = true := by decide +kernel
theorem v251898 : checked 17 251898 = true := by decide +kernel
theorem v503798 : checked 18 503798 = true := by decide +kernel
theorem v1007598 : checked 19 1007598 = true := by decide +kernel
theorem v2015198 : checked 20 2015198 = true := by decide +kernel
theorem v2015199 : checked 20 2015199 = true := by decide +kernel
theorem v1007599 : checked 19 1007599 = true := join 19 1007599 (by decide +kernel) v2015198 v2015199
theorem v503799 : checked 18 503799 = true := join 18 503799 (by decide +kernel) v1007598 v1007599
theorem v251899 : checked 17 251899 = true := join 17 251899 (by decide +kernel) v503798 v503799
theorem v125949 : checked 16 125949 = true := join 16 125949 (by decide +kernel) v251898 v251899
theorem v62974 : checked 15 62974 = true := join 15 62974 (by decide +kernel) v125948 v125949
theorem v251900 : checked 17 251900 = true := by decide +kernel
theorem v503802 : checked 18 503802 = true := by decide +kernel
theorem v1007606 : checked 19 1007606 = true := by decide +kernel
theorem v2015214 : checked 20 2015214 = true := by decide +kernel
theorem v4030430 : checked 21 4030430 = true := by decide +kernel
theorem v4030431 : checked 21 4030431 = true := by decide +kernel
theorem v2015215 : checked 20 2015215 = true := join 20 2015215 (by decide +kernel) v4030430 v4030431
theorem v1007607 : checked 19 1007607 = true := join 19 1007607 (by decide +kernel) v2015214 v2015215
theorem v503803 : checked 18 503803 = true := join 18 503803 (by decide +kernel) v1007606 v1007607
theorem v251901 : checked 17 251901 = true := join 17 251901 (by decide +kernel) v503802 v503803
theorem v125950 : checked 16 125950 = true := join 16 125950 (by decide +kernel) v251900 v251901
theorem v503804 : checked 18 503804 = true := by decide +kernel
theorem v1007610 : checked 19 1007610 = true := by decide +kernel
theorem v2015222 : checked 20 2015222 = true := by decide +kernel
theorem v4030446 : checked 21 4030446 = true := by decide +kernel
theorem v8060894 : checked 22 8060894 = true := by decide +kernel
theorem v8060895 : checked 22 8060895 = true := by decide +kernel
theorem v4030447 : checked 21 4030447 = true := join 21 4030447 (by decide +kernel) v8060894 v8060895
theorem v2015223 : checked 20 2015223 = true := join 20 2015223 (by decide +kernel) v4030446 v4030447
theorem v1007611 : checked 19 1007611 = true := join 19 1007611 (by decide +kernel) v2015222 v2015223
theorem v503805 : checked 18 503805 = true := join 18 503805 (by decide +kernel) v1007610 v1007611
theorem v251902 : checked 17 251902 = true := join 17 251902 (by decide +kernel) v503804 v503805
theorem v503806 : checked 18 503806 = true := by decide +kernel
theorem v2015228 : checked 20 2015228 = true := by decide +kernel
theorem v4030458 : checked 21 4030458 = true := by decide +kernel
theorem v8060918 : checked 22 8060918 = true := by decide +kernel
theorem v8060919 : checked 22 8060919 = true := by decide +kernel
theorem v4030459 : checked 21 4030459 = true := join 21 4030459 (by decide +kernel) v8060918 v8060919
theorem v2015229 : checked 20 2015229 = true := join 20 2015229 (by decide +kernel) v4030458 v4030459
theorem v1007614 : checked 19 1007614 = true := join 19 1007614 (by decide +kernel) v2015228 v2015229
theorem v2015230 : checked 20 2015230 = true := by decide +kernel
theorem v4030462 : checked 21 4030462 = true := by decide +kernel
theorem v8060926 : checked 22 8060926 = true := by decide +kernel
theorem v16121854 : checked 23 16121854 = true := by decide +kernel
theorem v32243710 : checked 24 32243710 = true := by decide +kernel
theorem v64487422 : checked 25 64487422 = true := by decide +kernel
theorem v128974846 : checked 26 128974846 = true := by decide +kernel
theorem v257949694 : checked 27 257949694 = true := by decide +kernel
theorem v515899390 : checked 28 515899390 = true := by decide +kernel
theorem v1031798782 : checked 29 1031798782 = true := by decide +kernel
theorem v2063597566 : checked 30 2063597566 = true := by decide +kernel
theorem v4127195134 : checked 31 4127195134 = true := by decide +kernel
theorem v8254390270 : checked 32 8254390270 = true := by decide +kernel
theorem v16508780542 : checked 33 16508780542 = true := by decide +kernel
theorem v33017561086 : checked 34 33017561086 = true := by decide +kernel
theorem v66035122174 : checked 35 66035122174 = true := by decide +kernel
theorem v132070244350 : checked 36 132070244350 = true := by decide +kernel
theorem v264140488702 : checked 37 264140488702 = true := by decide +kernel
theorem v528280977406 : checked 38 528280977406 = true := by decide +kernel
theorem v1056561954814 : checked 39 1056561954814 = true := by decide +kernel
theorem v2113123909630 : checked 40 2113123909630 = true := by decide +kernel
theorem v4226247819262 : checked 41 4226247819262 = true := by decide +kernel
theorem v8452495638526 : checked 42 8452495638526 = true := by decide +kernel
theorem v16904991277054 : checked 43 16904991277054 = true := by decide +kernel
theorem v33809982554110 : checked 44 33809982554110 = true := by decide +kernel
theorem v67619965108222 : checked 45 67619965108222 = true := by decide +kernel
theorem v135239930216446 : checked 46 135239930216446 = true := by decide +kernel
theorem v135239930216447 : checked 46 135239930216447 = true := by decide +kernel
theorem v67619965108223 : checked 45 67619965108223 = true := join 45 67619965108223 (by decide +kernel) v135239930216446 v135239930216447
theorem v33809982554111 : checked 44 33809982554111 = true := join 44 33809982554111 (by decide +kernel) v67619965108222 v67619965108223
theorem v16904991277055 : checked 43 16904991277055 = true := join 43 16904991277055 (by decide +kernel) v33809982554110 v33809982554111
theorem v8452495638527 : checked 42 8452495638527 = true := join 42 8452495638527 (by decide +kernel) v16904991277054 v16904991277055
theorem v4226247819263 : checked 41 4226247819263 = true := join 41 4226247819263 (by decide +kernel) v8452495638526 v8452495638527
theorem v2113123909631 : checked 40 2113123909631 = true := join 40 2113123909631 (by decide +kernel) v4226247819262 v4226247819263
theorem v1056561954815 : checked 39 1056561954815 = true := join 39 1056561954815 (by decide +kernel) v2113123909630 v2113123909631
theorem v528280977407 : checked 38 528280977407 = true := join 38 528280977407 (by decide +kernel) v1056561954814 v1056561954815
theorem v264140488703 : checked 37 264140488703 = true := join 37 264140488703 (by decide +kernel) v528280977406 v528280977407
theorem v132070244351 : checked 36 132070244351 = true := join 36 132070244351 (by decide +kernel) v264140488702 v264140488703
theorem v66035122175 : checked 35 66035122175 = true := join 35 66035122175 (by decide +kernel) v132070244350 v132070244351
theorem v33017561087 : checked 34 33017561087 = true := join 34 33017561087 (by decide +kernel) v66035122174 v66035122175
theorem v16508780543 : checked 33 16508780543 = true := join 33 16508780543 (by decide +kernel) v33017561086 v33017561087
theorem v8254390271 : checked 32 8254390271 = true := join 32 8254390271 (by decide +kernel) v16508780542 v16508780543
theorem v4127195135 : checked 31 4127195135 = true := join 31 4127195135 (by decide +kernel) v8254390270 v8254390271
theorem v2063597567 : checked 30 2063597567 = true := join 30 2063597567 (by decide +kernel) v4127195134 v4127195135
theorem v1031798783 : checked 29 1031798783 = true := join 29 1031798783 (by decide +kernel) v2063597566 v2063597567
theorem v515899391 : checked 28 515899391 = true := join 28 515899391 (by decide +kernel) v1031798782 v1031798783
theorem v257949695 : checked 27 257949695 = true := join 27 257949695 (by decide +kernel) v515899390 v515899391
theorem v128974847 : checked 26 128974847 = true := join 26 128974847 (by decide +kernel) v257949694 v257949695
theorem v64487423 : checked 25 64487423 = true := join 25 64487423 (by decide +kernel) v128974846 v128974847
theorem v32243711 : checked 24 32243711 = true := join 24 32243711 (by decide +kernel) v64487422 v64487423
theorem v16121855 : checked 23 16121855 = true := join 23 16121855 (by decide +kernel) v32243710 v32243711
theorem v8060927 : checked 22 8060927 = true := join 22 8060927 (by decide +kernel) v16121854 v16121855
theorem v4030463 : checked 21 4030463 = true := join 21 4030463 (by decide +kernel) v8060926 v8060927
theorem v2015231 : checked 20 2015231 = true := join 20 2015231 (by decide +kernel) v4030462 v4030463
theorem v1007615 : checked 19 1007615 = true := join 19 1007615 (by decide +kernel) v2015230 v2015231
theorem v503807 : checked 18 503807 = true := join 18 503807 (by decide +kernel) v1007614 v1007615
theorem v251903 : checked 17 251903 = true := join 17 251903 (by decide +kernel) v503806 v503807
theorem v125951 : checked 16 125951 = true := join 16 125951 (by decide +kernel) v251902 v251903
theorem v62975 : checked 15 62975 = true := join 15 62975 (by decide +kernel) v125950 v125951
theorem v31487 : checked 14 31487 = true := join 14 31487 (by decide +kernel) v62974 v62975
theorem v15743 : checked 13 15743 = true := join 13 15743 (by decide +kernel) v31486 v31487
theorem v7871 : checked 12 7871 = true := join 12 7871 (by decide +kernel) v15742 v15743
theorem v3935 : checked 11 3935 = true := join 11 3935 (by decide +kernel) v7870 v7871
theorem v1967 : checked 10 1967 = true := join 10 1967 (by decide +kernel) v3934 v3935
theorem v983 : checked 9 983 = true := join 9 983 (by decide +kernel) v1966 v1967
theorem v491 : checked 8 491 = true := join 8 491 (by decide +kernel) v982 v983
theorem v245 : checked 7 245 = true := join 7 245 (by decide +kernel) v490 v491
theorem v984 : checked 9 984 = true := by decide +kernel
theorem v1970 : checked 10 1970 = true := by decide +kernel
theorem v3942 : checked 11 3942 = true := by decide +kernel
theorem v7886 : checked 12 7886 = true := by decide +kernel
theorem v15774 : checked 13 15774 = true := by decide +kernel
theorem v31550 : checked 14 31550 = true := by decide +kernel
theorem v63102 : checked 15 63102 = true := by decide +kernel
theorem v126206 : checked 16 126206 = true := by decide +kernel
theorem v252414 : checked 17 252414 = true := by decide +kernel
theorem v504830 : checked 18 504830 = true := by decide +kernel
theorem v1009662 : checked 19 1009662 = true := by decide +kernel
theorem v2019326 : checked 20 2019326 = true := by decide +kernel
theorem v4038654 : checked 21 4038654 = true := by decide +kernel
theorem v8077310 : checked 22 8077310 = true := by decide +kernel
theorem v16154622 : checked 23 16154622 = true := by decide +kernel
theorem v16154623 : checked 23 16154623 = true := by decide +kernel
theorem v8077311 : checked 22 8077311 = true := join 22 8077311 (by decide +kernel) v16154622 v16154623
theorem v4038655 : checked 21 4038655 = true := join 21 4038655 (by decide +kernel) v8077310 v8077311
theorem v2019327 : checked 20 2019327 = true := join 20 2019327 (by decide +kernel) v4038654 v4038655
theorem v1009663 : checked 19 1009663 = true := join 19 1009663 (by decide +kernel) v2019326 v2019327
theorem v504831 : checked 18 504831 = true := join 18 504831 (by decide +kernel) v1009662 v1009663
theorem v252415 : checked 17 252415 = true := join 17 252415 (by decide +kernel) v504830 v504831
theorem v126207 : checked 16 126207 = true := join 16 126207 (by decide +kernel) v252414 v252415
theorem v63103 : checked 15 63103 = true := join 15 63103 (by decide +kernel) v126206 v126207
theorem v31551 : checked 14 31551 = true := join 14 31551 (by decide +kernel) v63102 v63103
theorem v15775 : checked 13 15775 = true := join 13 15775 (by decide +kernel) v31550 v31551
theorem v7887 : checked 12 7887 = true := join 12 7887 (by decide +kernel) v15774 v15775
theorem v3943 : checked 11 3943 = true := join 11 3943 (by decide +kernel) v7886 v7887
theorem v1971 : checked 10 1971 = true := join 10 1971 (by decide +kernel) v3942 v3943
theorem v985 : checked 9 985 = true := join 9 985 (by decide +kernel) v1970 v1971
theorem v492 : checked 8 492 = true := join 8 492 (by decide +kernel) v984 v985
theorem v1972 : checked 10 1972 = true := by decide +kernel
theorem v3946 : checked 11 3946 = true := by decide +kernel
theorem v7894 : checked 12 7894 = true := by decide +kernel
theorem v15790 : checked 13 15790 = true := by decide +kernel
theorem v31582 : checked 14 31582 = true := by decide +kernel
theorem v63166 : checked 15 63166 = true := by decide +kernel
theorem v126334 : checked 16 126334 = true := by decide +kernel
theorem v252670 : checked 17 252670 = true := by decide +kernel
theorem v505342 : checked 18 505342 = true := by decide +kernel
theorem v1010686 : checked 19 1010686 = true := by decide +kernel
theorem v2021374 : checked 20 2021374 = true := by decide +kernel
theorem v4042750 : checked 21 4042750 = true := by decide +kernel
theorem v8085502 : checked 22 8085502 = true := by decide +kernel
theorem v16171006 : checked 23 16171006 = true := by decide +kernel
theorem v32342014 : checked 24 32342014 = true := by decide +kernel
theorem v64684030 : checked 25 64684030 = true := by decide +kernel
theorem v64684031 : checked 25 64684031 = true := by decide +kernel
theorem v32342015 : checked 24 32342015 = true := join 24 32342015 (by decide +kernel) v64684030 v64684031
theorem v16171007 : checked 23 16171007 = true := join 23 16171007 (by decide +kernel) v32342014 v32342015
theorem v8085503 : checked 22 8085503 = true := join 22 8085503 (by decide +kernel) v16171006 v16171007
theorem v4042751 : checked 21 4042751 = true := join 21 4042751 (by decide +kernel) v8085502 v8085503
theorem v2021375 : checked 20 2021375 = true := join 20 2021375 (by decide +kernel) v4042750 v4042751
theorem v1010687 : checked 19 1010687 = true := join 19 1010687 (by decide +kernel) v2021374 v2021375
theorem v505343 : checked 18 505343 = true := join 18 505343 (by decide +kernel) v1010686 v1010687
theorem v252671 : checked 17 252671 = true := join 17 252671 (by decide +kernel) v505342 v505343
theorem v126335 : checked 16 126335 = true := join 16 126335 (by decide +kernel) v252670 v252671
theorem v63167 : checked 15 63167 = true := join 15 63167 (by decide +kernel) v126334 v126335
theorem v31583 : checked 14 31583 = true := join 14 31583 (by decide +kernel) v63166 v63167
theorem v15791 : checked 13 15791 = true := join 13 15791 (by decide +kernel) v31582 v31583
theorem v7895 : checked 12 7895 = true := join 12 7895 (by decide +kernel) v15790 v15791
theorem v3947 : checked 11 3947 = true := join 11 3947 (by decide +kernel) v7894 v7895
theorem v1973 : checked 10 1973 = true := join 10 1973 (by decide +kernel) v3946 v3947
theorem v986 : checked 9 986 = true := join 9 986 (by decide +kernel) v1972 v1973
theorem v3948 : checked 11 3948 = true := by decide +kernel
theorem v7898 : checked 12 7898 = true := by decide +kernel
theorem v15798 : checked 13 15798 = true := by decide +kernel
theorem v31598 : checked 14 31598 = true := by decide +kernel
theorem v63198 : checked 15 63198 = true := by decide +kernel
theorem v126398 : checked 16 126398 = true := by decide +kernel
theorem v252798 : checked 17 252798 = true := by decide +kernel
theorem v505598 : checked 18 505598 = true := by decide +kernel
theorem v1011198 : checked 19 1011198 = true := by decide +kernel
theorem v2022398 : checked 20 2022398 = true := by decide +kernel
theorem v4044798 : checked 21 4044798 = true := by decide +kernel
theorem v4044799 : checked 21 4044799 = true := by decide +kernel
theorem v2022399 : checked 20 2022399 = true := join 20 2022399 (by decide +kernel) v4044798 v4044799
theorem v1011199 : checked 19 1011199 = true := join 19 1011199 (by decide +kernel) v2022398 v2022399
theorem v505599 : checked 18 505599 = true := join 18 505599 (by decide +kernel) v1011198 v1011199
theorem v252799 : checked 17 252799 = true := join 17 252799 (by decide +kernel) v505598 v505599
theorem v126399 : checked 16 126399 = true := join 16 126399 (by decide +kernel) v252798 v252799
theorem v63199 : checked 15 63199 = true := join 15 63199 (by decide +kernel) v126398 v126399
theorem v31599 : checked 14 31599 = true := join 14 31599 (by decide +kernel) v63198 v63199
theorem v15799 : checked 13 15799 = true := join 13 15799 (by decide +kernel) v31598 v31599
theorem v7899 : checked 12 7899 = true := join 12 7899 (by decide +kernel) v15798 v15799
theorem v3949 : checked 11 3949 = true := join 11 3949 (by decide +kernel) v7898 v7899
theorem v1974 : checked 10 1974 = true := join 10 1974 (by decide +kernel) v3948 v3949

end Erdos789
