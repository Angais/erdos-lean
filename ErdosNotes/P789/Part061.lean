import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v245740 : checked 17 245740 = true := by decide +kernel
theorem v491482 : checked 18 491482 = true := by decide +kernel
theorem v982966 : checked 19 982966 = true := by decide +kernel
theorem v1965934 : checked 20 1965934 = true := by decide +kernel
theorem v3931870 : checked 21 3931870 = true := by decide +kernel
theorem v7863742 : checked 22 7863742 = true := by decide +kernel
theorem v15727486 : checked 23 15727486 = true := by decide +kernel
theorem v31454974 : checked 24 31454974 = true := by decide +kernel
theorem v62909950 : checked 25 62909950 = true := by decide +kernel
theorem v125819902 : checked 26 125819902 = true := by decide +kernel
theorem v251639806 : checked 27 251639806 = true := by decide +kernel
theorem v251639807 : checked 27 251639807 = true := by decide +kernel
theorem v125819903 : checked 26 125819903 = true := join 26 125819903 (by decide +kernel) v251639806 v251639807
theorem v62909951 : checked 25 62909951 = true := join 25 62909951 (by decide +kernel) v125819902 v125819903
theorem v31454975 : checked 24 31454975 = true := join 24 31454975 (by decide +kernel) v62909950 v62909951
theorem v15727487 : checked 23 15727487 = true := join 23 15727487 (by decide +kernel) v31454974 v31454975
theorem v7863743 : checked 22 7863743 = true := join 22 7863743 (by decide +kernel) v15727486 v15727487
theorem v3931871 : checked 21 3931871 = true := join 21 3931871 (by decide +kernel) v7863742 v7863743
theorem v1965935 : checked 20 1965935 = true := join 20 1965935 (by decide +kernel) v3931870 v3931871
theorem v982967 : checked 19 982967 = true := join 19 982967 (by decide +kernel) v1965934 v1965935
theorem v491483 : checked 18 491483 = true := join 18 491483 (by decide +kernel) v982966 v982967
theorem v245741 : checked 17 245741 = true := join 17 245741 (by decide +kernel) v491482 v491483
theorem v122870 : checked 16 122870 = true := join 16 122870 (by decide +kernel) v245740 v245741
theorem v491484 : checked 18 491484 = true := by decide +kernel
theorem v982970 : checked 19 982970 = true := by decide +kernel
theorem v1965942 : checked 20 1965942 = true := by decide +kernel
theorem v3931886 : checked 21 3931886 = true := by decide +kernel
theorem v7863774 : checked 22 7863774 = true := by decide +kernel
theorem v15727550 : checked 23 15727550 = true := by decide +kernel
theorem v31455102 : checked 24 31455102 = true := by decide +kernel
theorem v62910206 : checked 25 62910206 = true := by decide +kernel
theorem v125820414 : checked 26 125820414 = true := by decide +kernel
theorem v251640830 : checked 27 251640830 = true := by decide +kernel
theorem v503281662 : checked 28 503281662 = true := by decide +kernel
theorem v1006563326 : checked 29 1006563326 = true := by decide +kernel
theorem v2013126654 : checked 30 2013126654 = true := by decide +kernel
theorem v2013126655 : checked 30 2013126655 = true := by decide +kernel
theorem v1006563327 : checked 29 1006563327 = true := join 29 1006563327 (by decide +kernel) v2013126654 v2013126655
theorem v503281663 : checked 28 503281663 = true := join 28 503281663 (by decide +kernel) v1006563326 v1006563327
theorem v251640831 : checked 27 251640831 = true := join 27 251640831 (by decide +kernel) v503281662 v503281663
theorem v125820415 : checked 26 125820415 = true := join 26 125820415 (by decide +kernel) v251640830 v251640831
theorem v62910207 : checked 25 62910207 = true := join 25 62910207 (by decide +kernel) v125820414 v125820415
theorem v31455103 : checked 24 31455103 = true := join 24 31455103 (by decide +kernel) v62910206 v62910207
theorem v15727551 : checked 23 15727551 = true := join 23 15727551 (by decide +kernel) v31455102 v31455103
theorem v7863775 : checked 22 7863775 = true := join 22 7863775 (by decide +kernel) v15727550 v15727551
theorem v3931887 : checked 21 3931887 = true := join 21 3931887 (by decide +kernel) v7863774 v7863775
theorem v1965943 : checked 20 1965943 = true := join 20 1965943 (by decide +kernel) v3931886 v3931887
theorem v982971 : checked 19 982971 = true := join 19 982971 (by decide +kernel) v1965942 v1965943
theorem v491485 : checked 18 491485 = true := join 18 491485 (by decide +kernel) v982970 v982971
theorem v245742 : checked 17 245742 = true := join 17 245742 (by decide +kernel) v491484 v491485
theorem v982972 : checked 19 982972 = true := by decide +kernel
theorem v1965946 : checked 20 1965946 = true := by decide +kernel
theorem v3931894 : checked 21 3931894 = true := by decide +kernel
theorem v7863790 : checked 22 7863790 = true := by decide +kernel
theorem v15727582 : checked 23 15727582 = true := by decide +kernel
theorem v31455166 : checked 24 31455166 = true := by decide +kernel
theorem v62910334 : checked 25 62910334 = true := by decide +kernel
theorem v125820670 : checked 26 125820670 = true := by decide +kernel
theorem v251641342 : checked 27 251641342 = true := by decide +kernel
theorem v251641343 : checked 27 251641343 = true := by decide +kernel
theorem v125820671 : checked 26 125820671 = true := join 26 125820671 (by decide +kernel) v251641342 v251641343
theorem v62910335 : checked 25 62910335 = true := join 25 62910335 (by decide +kernel) v125820670 v125820671
theorem v31455167 : checked 24 31455167 = true := join 24 31455167 (by decide +kernel) v62910334 v62910335
theorem v15727583 : checked 23 15727583 = true := join 23 15727583 (by decide +kernel) v31455166 v31455167
theorem v7863791 : checked 22 7863791 = true := join 22 7863791 (by decide +kernel) v15727582 v15727583
theorem v3931895 : checked 21 3931895 = true := join 21 3931895 (by decide +kernel) v7863790 v7863791
theorem v1965947 : checked 20 1965947 = true := join 20 1965947 (by decide +kernel) v3931894 v3931895
theorem v982973 : checked 19 982973 = true := join 19 982973 (by decide +kernel) v1965946 v1965947
theorem v491486 : checked 18 491486 = true := join 18 491486 (by decide +kernel) v982972 v982973
theorem v1965948 : checked 20 1965948 = true := by decide +kernel
theorem v3931898 : checked 21 3931898 = true := by decide +kernel
theorem v7863798 : checked 22 7863798 = true := by decide +kernel
theorem v15727598 : checked 23 15727598 = true := by decide +kernel
theorem v31455198 : checked 24 31455198 = true := by decide +kernel
theorem v62910398 : checked 25 62910398 = true := by decide +kernel
theorem v125820798 : checked 26 125820798 = true := by decide +kernel
theorem v125820799 : checked 26 125820799 = true := by decide +kernel
theorem v62910399 : checked 25 62910399 = true := join 25 62910399 (by decide +kernel) v125820798 v125820799
theorem v31455199 : checked 24 31455199 = true := join 24 31455199 (by decide +kernel) v62910398 v62910399
theorem v15727599 : checked 23 15727599 = true := join 23 15727599 (by decide +kernel) v31455198 v31455199
theorem v7863799 : checked 22 7863799 = true := join 22 7863799 (by decide +kernel) v15727598 v15727599
theorem v3931899 : checked 21 3931899 = true := join 21 3931899 (by decide +kernel) v7863798 v7863799
theorem v1965949 : checked 20 1965949 = true := join 20 1965949 (by decide +kernel) v3931898 v3931899
theorem v982974 : checked 19 982974 = true := join 19 982974 (by decide +kernel) v1965948 v1965949
theorem v3931900 : checked 21 3931900 = true := by decide +kernel
theorem v7863802 : checked 22 7863802 = true := by decide +kernel
theorem v15727606 : checked 23 15727606 = true := by decide +kernel
theorem v31455214 : checked 24 31455214 = true := by decide +kernel
theorem v62910430 : checked 25 62910430 = true := by decide +kernel
theorem v125820862 : checked 26 125820862 = true := by decide +kernel
theorem v125820863 : checked 26 125820863 = true := by decide +kernel
theorem v62910431 : checked 25 62910431 = true := join 25 62910431 (by decide +kernel) v125820862 v125820863
theorem v31455215 : checked 24 31455215 = true := join 24 31455215 (by decide +kernel) v62910430 v62910431
theorem v15727607 : checked 23 15727607 = true := join 23 15727607 (by decide +kernel) v31455214 v31455215
theorem v7863803 : checked 22 7863803 = true := join 22 7863803 (by decide +kernel) v15727606 v15727607
theorem v3931901 : checked 21 3931901 = true := join 21 3931901 (by decide +kernel) v7863802 v7863803
theorem v1965950 : checked 20 1965950 = true := join 20 1965950 (by decide +kernel) v3931900 v3931901
theorem v7863804 : checked 22 7863804 = true := by decide +kernel
theorem v15727610 : checked 23 15727610 = true := by decide +kernel
theorem v31455222 : checked 24 31455222 = true := by decide +kernel
theorem v62910446 : checked 25 62910446 = true := by decide +kernel
theorem v125820894 : checked 26 125820894 = true := by decide +kernel
theorem v251641790 : checked 27 251641790 = true := by decide +kernel
theorem v503283582 : checked 28 503283582 = true := by decide +kernel
theorem v1006567166 : checked 29 1006567166 = true := by decide +kernel
theorem v2013134334 : checked 30 2013134334 = true := by decide +kernel
theorem v2013134335 : checked 30 2013134335 = true := by decide +kernel
theorem v1006567167 : checked 29 1006567167 = true := join 29 1006567167 (by decide +kernel) v2013134334 v2013134335
theorem v503283583 : checked 28 503283583 = true := join 28 503283583 (by decide +kernel) v1006567166 v1006567167
theorem v251641791 : checked 27 251641791 = true := join 27 251641791 (by decide +kernel) v503283582 v503283583
theorem v125820895 : checked 26 125820895 = true := join 26 125820895 (by decide +kernel) v251641790 v251641791
theorem v62910447 : checked 25 62910447 = true := join 25 62910447 (by decide +kernel) v125820894 v125820895
theorem v31455223 : checked 24 31455223 = true := join 24 31455223 (by decide +kernel) v62910446 v62910447
theorem v15727611 : checked 23 15727611 = true := join 23 15727611 (by decide +kernel) v31455222 v31455223
theorem v7863805 : checked 22 7863805 = true := join 22 7863805 (by decide +kernel) v15727610 v15727611
theorem v3931902 : checked 21 3931902 = true := join 21 3931902 (by decide +kernel) v7863804 v7863805
theorem v15727612 : checked 23 15727612 = true := by decide +kernel
theorem v31455226 : checked 24 31455226 = true := by decide +kernel
theorem v62910454 : checked 25 62910454 = true := by decide +kernel
theorem v125820910 : checked 26 125820910 = true := by decide +kernel
theorem v251641822 : checked 27 251641822 = true := by decide +kernel
theorem v503283646 : checked 28 503283646 = true := by decide +kernel
theorem v503283647 : checked 28 503283647 = true := by decide +kernel
theorem v251641823 : checked 27 251641823 = true := join 27 251641823 (by decide +kernel) v503283646 v503283647
theorem v125820911 : checked 26 125820911 = true := join 26 125820911 (by decide +kernel) v251641822 v251641823
theorem v62910455 : checked 25 62910455 = true := join 25 62910455 (by decide +kernel) v125820910 v125820911
theorem v31455227 : checked 24 31455227 = true := join 24 31455227 (by decide +kernel) v62910454 v62910455
theorem v15727613 : checked 23 15727613 = true := join 23 15727613 (by decide +kernel) v31455226 v31455227
theorem v7863806 : checked 22 7863806 = true := join 22 7863806 (by decide +kernel) v15727612 v15727613
theorem v31455228 : checked 24 31455228 = true := by decide +kernel
theorem v62910458 : checked 25 62910458 = true := by decide +kernel
theorem v125820918 : checked 26 125820918 = true := by decide +kernel
theorem v251641838 : checked 27 251641838 = true := by decide +kernel
theorem v503283678 : checked 28 503283678 = true := by decide +kernel
theorem v1006567358 : checked 29 1006567358 = true := by decide +kernel
theorem v2013134718 : checked 30 2013134718 = true := by decide +kernel
theorem v2013134719 : checked 30 2013134719 = true := by decide +kernel
theorem v1006567359 : checked 29 1006567359 = true := join 29 1006567359 (by decide +kernel) v2013134718 v2013134719
theorem v503283679 : checked 28 503283679 = true := join 28 503283679 (by decide +kernel) v1006567358 v1006567359
theorem v251641839 : checked 27 251641839 = true := join 27 251641839 (by decide +kernel) v503283678 v503283679
theorem v125820919 : checked 26 125820919 = true := join 26 125820919 (by decide +kernel) v251641838 v251641839
theorem v62910459 : checked 25 62910459 = true := join 25 62910459 (by decide +kernel) v125820918 v125820919
theorem v31455229 : checked 24 31455229 = true := join 24 31455229 (by decide +kernel) v62910458 v62910459
theorem v15727614 : checked 23 15727614 = true := join 23 15727614 (by decide +kernel) v31455228 v31455229
theorem v62910460 : checked 25 62910460 = true := by decide +kernel
theorem v125820922 : checked 26 125820922 = true := by decide +kernel
theorem v251641846 : checked 27 251641846 = true := by decide +kernel
theorem v503283694 : checked 28 503283694 = true := by decide +kernel
theorem v1006567390 : checked 29 1006567390 = true := by decide +kernel
theorem v2013134782 : checked 30 2013134782 = true := by decide +kernel
theorem v4026269566 : checked 31 4026269566 = true := by decide +kernel
theorem v8052539134 : checked 32 8052539134 = true := by decide +kernel
theorem v16105078270 : checked 33 16105078270 = true := by decide +kernel
theorem v32210156542 : checked 34 32210156542 = true := by decide +kernel
theorem v32210156543 : checked 34 32210156543 = true := by decide +kernel
theorem v16105078271 : checked 33 16105078271 = true := join 33 16105078271 (by decide +kernel) v32210156542 v32210156543
theorem v8052539135 : checked 32 8052539135 = true := join 32 8052539135 (by decide +kernel) v16105078270 v16105078271
theorem v4026269567 : checked 31 4026269567 = true := join 31 4026269567 (by decide +kernel) v8052539134 v8052539135
theorem v2013134783 : checked 30 2013134783 = true := join 30 2013134783 (by decide +kernel) v4026269566 v4026269567
theorem v1006567391 : checked 29 1006567391 = true := join 29 1006567391 (by decide +kernel) v2013134782 v2013134783
theorem v503283695 : checked 28 503283695 = true := join 28 503283695 (by decide +kernel) v1006567390 v1006567391
theorem v251641847 : checked 27 251641847 = true := join 27 251641847 (by decide +kernel) v503283694 v503283695
theorem v125820923 : checked 26 125820923 = true := join 26 125820923 (by decide +kernel) v251641846 v251641847
theorem v62910461 : checked 25 62910461 = true := join 25 62910461 (by decide +kernel) v125820922 v125820923
theorem v31455230 : checked 24 31455230 = true := join 24 31455230 (by decide +kernel) v62910460 v62910461
theorem v125820924 : checked 26 125820924 = true := by decide +kernel
theorem v251641850 : checked 27 251641850 = true := by decide +kernel
theorem v503283702 : checked 28 503283702 = true := by decide +kernel
theorem v1006567406 : checked 29 1006567406 = true := by decide +kernel
theorem v2013134814 : checked 30 2013134814 = true := by decide +kernel
theorem v4026269630 : checked 31 4026269630 = true := by decide +kernel
theorem v4026269631 : checked 31 4026269631 = true := by decide +kernel
theorem v2013134815 : checked 30 2013134815 = true := join 30 2013134815 (by decide +kernel) v4026269630 v4026269631
theorem v1006567407 : checked 29 1006567407 = true := join 29 1006567407 (by decide +kernel) v2013134814 v2013134815
theorem v503283703 : checked 28 503283703 = true := join 28 503283703 (by decide +kernel) v1006567406 v1006567407
theorem v251641851 : checked 27 251641851 = true := join 27 251641851 (by decide +kernel) v503283702 v503283703
theorem v125820925 : checked 26 125820925 = true := join 26 125820925 (by decide +kernel) v251641850 v251641851
theorem v62910462 : checked 25 62910462 = true := join 25 62910462 (by decide +kernel) v125820924 v125820925
theorem v251641852 : checked 27 251641852 = true := by decide +kernel
theorem v503283706 : checked 28 503283706 = true := by decide +kernel
theorem v1006567414 : checked 29 1006567414 = true := by decide +kernel
theorem v1006567415 : checked 29 1006567415 = true := by decide +kernel
theorem v503283707 : checked 28 503283707 = true := join 28 503283707 (by decide +kernel) v1006567414 v1006567415
theorem v251641853 : checked 27 251641853 = true := join 27 251641853 (by decide +kernel) v503283706 v503283707
theorem v125820926 : checked 26 125820926 = true := join 26 125820926 (by decide +kernel) v251641852 v251641853
theorem v503283708 : checked 28 503283708 = true := by decide +kernel
theorem v1006567418 : checked 29 1006567418 = true := by decide +kernel
theorem v2013134838 : checked 30 2013134838 = true := by decide +kernel
theorem v4026269678 : checked 31 4026269678 = true := by decide +kernel
theorem v4026269679 : checked 31 4026269679 = true := by decide +kernel
theorem v2013134839 : checked 30 2013134839 = true := join 30 2013134839 (by decide +kernel) v4026269678 v4026269679
theorem v1006567419 : checked 29 1006567419 = true := join 29 1006567419 (by decide +kernel) v2013134838 v2013134839
theorem v503283709 : checked 28 503283709 = true := join 28 503283709 (by decide +kernel) v1006567418 v1006567419
theorem v251641854 : checked 27 251641854 = true := join 27 251641854 (by decide +kernel) v503283708 v503283709
theorem v503283710 : checked 28 503283710 = true := by decide +kernel
theorem v1006567422 : checked 29 1006567422 = true := by decide +kernel
theorem v2013134846 : checked 30 2013134846 = true := by decide +kernel
theorem v4026269694 : checked 31 4026269694 = true := by decide +kernel
theorem v8052539390 : checked 32 8052539390 = true := by decide +kernel
theorem v16105078782 : checked 33 16105078782 = true := by decide +kernel
theorem v32210157566 : checked 34 32210157566 = true := by decide +kernel
theorem v64420315134 : checked 35 64420315134 = true := by decide +kernel
theorem v128840630270 : checked 36 128840630270 = true := by decide +kernel
theorem v257681260542 : checked 37 257681260542 = true := by decide +kernel
theorem v515362521086 : checked 38 515362521086 = true := by decide +kernel
theorem v1030725042174 : checked 39 1030725042174 = true := by decide +kernel
theorem v2061450084350 : checked 40 2061450084350 = true := by decide +kernel
theorem v4122900168702 : checked 41 4122900168702 = true := by decide +kernel
theorem v8245800337406 : checked 42 8245800337406 = true := by decide +kernel
theorem v16491600674814 : checked 43 16491600674814 = true := by decide +kernel
theorem v32983201349630 : checked 44 32983201349630 = true := by decide +kernel
theorem v65966402699262 : checked 45 65966402699262 = true := by decide +kernel
theorem v131932805398526 : checked 46 131932805398526 = true := by decide +kernel
theorem v263865610797054 : checked 47 263865610797054 = true := by decide +kernel
theorem v527731221594110 : checked 48 527731221594110 = true := by decide +kernel
theorem v1055462443188222 : checked 49 1055462443188222 = true := by decide +kernel
theorem v1055462443188223 : checked 49 1055462443188223 = true := by decide +kernel
theorem v527731221594111 : checked 48 527731221594111 = true := join 48 527731221594111 (by decide +kernel) v1055462443188222 v1055462443188223
theorem v263865610797055 : checked 47 263865610797055 = true := join 47 263865610797055 (by decide +kernel) v527731221594110 v527731221594111
theorem v131932805398527 : checked 46 131932805398527 = true := join 46 131932805398527 (by decide +kernel) v263865610797054 v263865610797055
theorem v65966402699263 : checked 45 65966402699263 = true := join 45 65966402699263 (by decide +kernel) v131932805398526 v131932805398527
theorem v32983201349631 : checked 44 32983201349631 = true := join 44 32983201349631 (by decide +kernel) v65966402699262 v65966402699263
theorem v16491600674815 : checked 43 16491600674815 = true := join 43 16491600674815 (by decide +kernel) v32983201349630 v32983201349631
theorem v8245800337407 : checked 42 8245800337407 = true := join 42 8245800337407 (by decide +kernel) v16491600674814 v16491600674815
theorem v4122900168703 : checked 41 4122900168703 = true := join 41 4122900168703 (by decide +kernel) v8245800337406 v8245800337407
theorem v2061450084351 : checked 40 2061450084351 = true := join 40 2061450084351 (by decide +kernel) v4122900168702 v4122900168703
theorem v1030725042175 : checked 39 1030725042175 = true := join 39 1030725042175 (by decide +kernel) v2061450084350 v2061450084351
theorem v515362521087 : checked 38 515362521087 = true := join 38 515362521087 (by decide +kernel) v1030725042174 v1030725042175
theorem v257681260543 : checked 37 257681260543 = true := join 37 257681260543 (by decide +kernel) v515362521086 v515362521087
theorem v128840630271 : checked 36 128840630271 = true := join 36 128840630271 (by decide +kernel) v257681260542 v257681260543
theorem v64420315135 : checked 35 64420315135 = true := join 35 64420315135 (by decide +kernel) v128840630270 v128840630271
theorem v32210157567 : checked 34 32210157567 = true := join 34 32210157567 (by decide +kernel) v64420315134 v64420315135
theorem v16105078783 : checked 33 16105078783 = true := join 33 16105078783 (by decide +kernel) v32210157566 v32210157567
theorem v8052539391 : checked 32 8052539391 = true := join 32 8052539391 (by decide +kernel) v16105078782 v16105078783
theorem v4026269695 : checked 31 4026269695 = true := join 31 4026269695 (by decide +kernel) v8052539390 v8052539391
theorem v2013134847 : checked 30 2013134847 = true := join 30 2013134847 (by decide +kernel) v4026269694 v4026269695
theorem v1006567423 : checked 29 1006567423 = true := join 29 1006567423 (by decide +kernel) v2013134846 v2013134847
theorem v503283711 : checked 28 503283711 = true := join 28 503283711 (by decide +kernel) v1006567422 v1006567423
theorem v251641855 : checked 27 251641855 = true := join 27 251641855 (by decide +kernel) v503283710 v503283711
theorem v125820927 : checked 26 125820927 = true := join 26 125820927 (by decide +kernel) v251641854 v251641855
theorem v62910463 : checked 25 62910463 = true := join 25 62910463 (by decide +kernel) v125820926 v125820927
theorem v31455231 : checked 24 31455231 = true := join 24 31455231 (by decide +kernel) v62910462 v62910463
theorem v15727615 : checked 23 15727615 = true := join 23 15727615 (by decide +kernel) v31455230 v31455231
theorem v7863807 : checked 22 7863807 = true := join 22 7863807 (by decide +kernel) v15727614 v15727615
theorem v3931903 : checked 21 3931903 = true := join 21 3931903 (by decide +kernel) v7863806 v7863807
theorem v1965951 : checked 20 1965951 = true := join 20 1965951 (by decide +kernel) v3931902 v3931903
theorem v982975 : checked 19 982975 = true := join 19 982975 (by decide +kernel) v1965950 v1965951
theorem v491487 : checked 18 491487 = true := join 18 491487 (by decide +kernel) v982974 v982975
theorem v245743 : checked 17 245743 = true := join 17 245743 (by decide +kernel) v491486 v491487
theorem v122871 : checked 16 122871 = true := join 16 122871 (by decide +kernel) v245742 v245743
theorem v61435 : checked 15 61435 = true := join 15 61435 (by decide +kernel) v122870 v122871

end Erdos789
