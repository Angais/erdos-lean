import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v47100 : checked 15 47100 = true := by decide +kernel
theorem v94202 : checked 16 94202 = true := by decide +kernel
theorem v188406 : checked 17 188406 = true := by decide +kernel
theorem v376814 : checked 18 376814 = true := by decide +kernel
theorem v753630 : checked 19 753630 = true := by decide +kernel
theorem v1507262 : checked 20 1507262 = true := by decide +kernel
theorem v3014526 : checked 21 3014526 = true := by decide +kernel
theorem v6029054 : checked 22 6029054 = true := by decide +kernel
theorem v12058110 : checked 23 12058110 = true := by decide +kernel
theorem v24116222 : checked 24 24116222 = true := by decide +kernel
theorem v48232446 : checked 25 48232446 = true := by decide +kernel
theorem v96464894 : checked 26 96464894 = true := by decide +kernel
theorem v192929790 : checked 27 192929790 = true := by decide +kernel
theorem v385859582 : checked 28 385859582 = true := by decide +kernel
theorem v771719166 : checked 29 771719166 = true := by decide +kernel
theorem v1543438334 : checked 30 1543438334 = true := by decide +kernel
theorem v3086876670 : checked 31 3086876670 = true := by decide +kernel
theorem v3086876671 : checked 31 3086876671 = true := by decide +kernel
theorem v1543438335 : checked 30 1543438335 = true := join 30 1543438335 (by decide +kernel) v3086876670 v3086876671
theorem v771719167 : checked 29 771719167 = true := join 29 771719167 (by decide +kernel) v1543438334 v1543438335
theorem v385859583 : checked 28 385859583 = true := join 28 385859583 (by decide +kernel) v771719166 v771719167
theorem v192929791 : checked 27 192929791 = true := join 27 192929791 (by decide +kernel) v385859582 v385859583
theorem v96464895 : checked 26 96464895 = true := join 26 96464895 (by decide +kernel) v192929790 v192929791
theorem v48232447 : checked 25 48232447 = true := join 25 48232447 (by decide +kernel) v96464894 v96464895
theorem v24116223 : checked 24 24116223 = true := join 24 24116223 (by decide +kernel) v48232446 v48232447
theorem v12058111 : checked 23 12058111 = true := join 23 12058111 (by decide +kernel) v24116222 v24116223
theorem v6029055 : checked 22 6029055 = true := join 22 6029055 (by decide +kernel) v12058110 v12058111
theorem v3014527 : checked 21 3014527 = true := join 21 3014527 (by decide +kernel) v6029054 v6029055
theorem v1507263 : checked 20 1507263 = true := join 20 1507263 (by decide +kernel) v3014526 v3014527
theorem v753631 : checked 19 753631 = true := join 19 753631 (by decide +kernel) v1507262 v1507263
theorem v376815 : checked 18 376815 = true := join 18 376815 (by decide +kernel) v753630 v753631
theorem v188407 : checked 17 188407 = true := join 17 188407 (by decide +kernel) v376814 v376815
theorem v94203 : checked 16 94203 = true := join 16 94203 (by decide +kernel) v188406 v188407
theorem v47101 : checked 15 47101 = true := join 15 47101 (by decide +kernel) v94202 v94203
theorem v23550 : checked 14 23550 = true := join 14 23550 (by decide +kernel) v47100 v47101
theorem v94204 : checked 16 94204 = true := by decide +kernel
theorem v188410 : checked 17 188410 = true := by decide +kernel
theorem v376822 : checked 18 376822 = true := by decide +kernel
theorem v753646 : checked 19 753646 = true := by decide +kernel
theorem v1507294 : checked 20 1507294 = true := by decide +kernel
theorem v3014590 : checked 21 3014590 = true := by decide +kernel
theorem v6029182 : checked 22 6029182 = true := by decide +kernel
theorem v12058366 : checked 23 12058366 = true := by decide +kernel
theorem v24116734 : checked 24 24116734 = true := by decide +kernel
theorem v48233470 : checked 25 48233470 = true := by decide +kernel
theorem v96466942 : checked 26 96466942 = true := by decide +kernel
theorem v192933886 : checked 27 192933886 = true := by decide +kernel
theorem v385867774 : checked 28 385867774 = true := by decide +kernel
theorem v771735550 : checked 29 771735550 = true := by decide +kernel
theorem v1543471102 : checked 30 1543471102 = true := by decide +kernel
theorem v3086942206 : checked 31 3086942206 = true := by decide +kernel
theorem v3086942207 : checked 31 3086942207 = true := by decide +kernel
theorem v1543471103 : checked 30 1543471103 = true := join 30 1543471103 (by decide +kernel) v3086942206 v3086942207
theorem v771735551 : checked 29 771735551 = true := join 29 771735551 (by decide +kernel) v1543471102 v1543471103
theorem v385867775 : checked 28 385867775 = true := join 28 385867775 (by decide +kernel) v771735550 v771735551
theorem v192933887 : checked 27 192933887 = true := join 27 192933887 (by decide +kernel) v385867774 v385867775
theorem v96466943 : checked 26 96466943 = true := join 26 96466943 (by decide +kernel) v192933886 v192933887
theorem v48233471 : checked 25 48233471 = true := join 25 48233471 (by decide +kernel) v96466942 v96466943
theorem v24116735 : checked 24 24116735 = true := join 24 24116735 (by decide +kernel) v48233470 v48233471
theorem v12058367 : checked 23 12058367 = true := join 23 12058367 (by decide +kernel) v24116734 v24116735
theorem v6029183 : checked 22 6029183 = true := join 22 6029183 (by decide +kernel) v12058366 v12058367
theorem v3014591 : checked 21 3014591 = true := join 21 3014591 (by decide +kernel) v6029182 v6029183
theorem v1507295 : checked 20 1507295 = true := join 20 1507295 (by decide +kernel) v3014590 v3014591
theorem v753647 : checked 19 753647 = true := join 19 753647 (by decide +kernel) v1507294 v1507295
theorem v376823 : checked 18 376823 = true := join 18 376823 (by decide +kernel) v753646 v753647
theorem v188411 : checked 17 188411 = true := join 17 188411 (by decide +kernel) v376822 v376823
theorem v94205 : checked 16 94205 = true := join 16 94205 (by decide +kernel) v188410 v188411
theorem v47102 : checked 15 47102 = true := join 15 47102 (by decide +kernel) v94204 v94205
theorem v188412 : checked 17 188412 = true := by decide +kernel
theorem v376826 : checked 18 376826 = true := by decide +kernel
theorem v753654 : checked 19 753654 = true := by decide +kernel
theorem v1507310 : checked 20 1507310 = true := by decide +kernel
theorem v3014622 : checked 21 3014622 = true := by decide +kernel
theorem v6029246 : checked 22 6029246 = true := by decide +kernel
theorem v12058494 : checked 23 12058494 = true := by decide +kernel
theorem v24116990 : checked 24 24116990 = true := by decide +kernel
theorem v48233982 : checked 25 48233982 = true := by decide +kernel
theorem v96467966 : checked 26 96467966 = true := by decide +kernel
theorem v192935934 : checked 27 192935934 = true := by decide +kernel
theorem v385871870 : checked 28 385871870 = true := by decide +kernel
theorem v771743742 : checked 29 771743742 = true := by decide +kernel
theorem v1543487486 : checked 30 1543487486 = true := by decide +kernel
theorem v1543487487 : checked 30 1543487487 = true := by decide +kernel
theorem v771743743 : checked 29 771743743 = true := join 29 771743743 (by decide +kernel) v1543487486 v1543487487
theorem v385871871 : checked 28 385871871 = true := join 28 385871871 (by decide +kernel) v771743742 v771743743
theorem v192935935 : checked 27 192935935 = true := join 27 192935935 (by decide +kernel) v385871870 v385871871
theorem v96467967 : checked 26 96467967 = true := join 26 96467967 (by decide +kernel) v192935934 v192935935
theorem v48233983 : checked 25 48233983 = true := join 25 48233983 (by decide +kernel) v96467966 v96467967
theorem v24116991 : checked 24 24116991 = true := join 24 24116991 (by decide +kernel) v48233982 v48233983
theorem v12058495 : checked 23 12058495 = true := join 23 12058495 (by decide +kernel) v24116990 v24116991
theorem v6029247 : checked 22 6029247 = true := join 22 6029247 (by decide +kernel) v12058494 v12058495
theorem v3014623 : checked 21 3014623 = true := join 21 3014623 (by decide +kernel) v6029246 v6029247
theorem v1507311 : checked 20 1507311 = true := join 20 1507311 (by decide +kernel) v3014622 v3014623
theorem v753655 : checked 19 753655 = true := join 19 753655 (by decide +kernel) v1507310 v1507311
theorem v376827 : checked 18 376827 = true := join 18 376827 (by decide +kernel) v753654 v753655
theorem v188413 : checked 17 188413 = true := join 17 188413 (by decide +kernel) v376826 v376827
theorem v94206 : checked 16 94206 = true := join 16 94206 (by decide +kernel) v188412 v188413
theorem v376828 : checked 18 376828 = true := by decide +kernel
theorem v753658 : checked 19 753658 = true := by decide +kernel
theorem v1507318 : checked 20 1507318 = true := by decide +kernel
theorem v3014638 : checked 21 3014638 = true := by decide +kernel
theorem v6029278 : checked 22 6029278 = true := by decide +kernel
theorem v12058558 : checked 23 12058558 = true := by decide +kernel
theorem v24117118 : checked 24 24117118 = true := by decide +kernel
theorem v48234238 : checked 25 48234238 = true := by decide +kernel
theorem v96468478 : checked 26 96468478 = true := by decide +kernel
theorem v192936958 : checked 27 192936958 = true := by decide +kernel
theorem v385873918 : checked 28 385873918 = true := by decide +kernel
theorem v771747838 : checked 29 771747838 = true := by decide +kernel
theorem v1543495678 : checked 30 1543495678 = true := by decide +kernel
theorem v1543495679 : checked 30 1543495679 = true := by decide +kernel
theorem v771747839 : checked 29 771747839 = true := join 29 771747839 (by decide +kernel) v1543495678 v1543495679
theorem v385873919 : checked 28 385873919 = true := join 28 385873919 (by decide +kernel) v771747838 v771747839
theorem v192936959 : checked 27 192936959 = true := join 27 192936959 (by decide +kernel) v385873918 v385873919
theorem v96468479 : checked 26 96468479 = true := join 26 96468479 (by decide +kernel) v192936958 v192936959
theorem v48234239 : checked 25 48234239 = true := join 25 48234239 (by decide +kernel) v96468478 v96468479
theorem v24117119 : checked 24 24117119 = true := join 24 24117119 (by decide +kernel) v48234238 v48234239
theorem v12058559 : checked 23 12058559 = true := join 23 12058559 (by decide +kernel) v24117118 v24117119
theorem v6029279 : checked 22 6029279 = true := join 22 6029279 (by decide +kernel) v12058558 v12058559
theorem v3014639 : checked 21 3014639 = true := join 21 3014639 (by decide +kernel) v6029278 v6029279
theorem v1507319 : checked 20 1507319 = true := join 20 1507319 (by decide +kernel) v3014638 v3014639
theorem v753659 : checked 19 753659 = true := join 19 753659 (by decide +kernel) v1507318 v1507319
theorem v376829 : checked 18 376829 = true := join 18 376829 (by decide +kernel) v753658 v753659
theorem v188414 : checked 17 188414 = true := join 17 188414 (by decide +kernel) v376828 v376829
theorem v753660 : checked 19 753660 = true := by decide +kernel
theorem v1507322 : checked 20 1507322 = true := by decide +kernel
theorem v3014646 : checked 21 3014646 = true := by decide +kernel
theorem v6029294 : checked 22 6029294 = true := by decide +kernel
theorem v12058590 : checked 23 12058590 = true := by decide +kernel
theorem v24117182 : checked 24 24117182 = true := by decide +kernel
theorem v48234366 : checked 25 48234366 = true := by decide +kernel
theorem v96468734 : checked 26 96468734 = true := by decide +kernel
theorem v96468735 : checked 26 96468735 = true := by decide +kernel
theorem v48234367 : checked 25 48234367 = true := join 25 48234367 (by decide +kernel) v96468734 v96468735
theorem v24117183 : checked 24 24117183 = true := join 24 24117183 (by decide +kernel) v48234366 v48234367
theorem v12058591 : checked 23 12058591 = true := join 23 12058591 (by decide +kernel) v24117182 v24117183
theorem v6029295 : checked 22 6029295 = true := join 22 6029295 (by decide +kernel) v12058590 v12058591
theorem v3014647 : checked 21 3014647 = true := join 21 3014647 (by decide +kernel) v6029294 v6029295
theorem v1507323 : checked 20 1507323 = true := join 20 1507323 (by decide +kernel) v3014646 v3014647
theorem v753661 : checked 19 753661 = true := join 19 753661 (by decide +kernel) v1507322 v1507323
theorem v376830 : checked 18 376830 = true := join 18 376830 (by decide +kernel) v753660 v753661
theorem v1507324 : checked 20 1507324 = true := by decide +kernel
theorem v3014650 : checked 21 3014650 = true := by decide +kernel
theorem v6029302 : checked 22 6029302 = true := by decide +kernel
theorem v12058606 : checked 23 12058606 = true := by decide +kernel
theorem v24117214 : checked 24 24117214 = true := by decide +kernel
theorem v48234430 : checked 25 48234430 = true := by decide +kernel
theorem v96468862 : checked 26 96468862 = true := by decide +kernel
theorem v192937726 : checked 27 192937726 = true := by decide +kernel
theorem v385875454 : checked 28 385875454 = true := by decide +kernel
theorem v771750910 : checked 29 771750910 = true := by decide +kernel
theorem v1543501822 : checked 30 1543501822 = true := by decide +kernel
theorem v1543501823 : checked 30 1543501823 = true := by decide +kernel
theorem v771750911 : checked 29 771750911 = true := join 29 771750911 (by decide +kernel) v1543501822 v1543501823
theorem v385875455 : checked 28 385875455 = true := join 28 385875455 (by decide +kernel) v771750910 v771750911
theorem v192937727 : checked 27 192937727 = true := join 27 192937727 (by decide +kernel) v385875454 v385875455
theorem v96468863 : checked 26 96468863 = true := join 26 96468863 (by decide +kernel) v192937726 v192937727
theorem v48234431 : checked 25 48234431 = true := join 25 48234431 (by decide +kernel) v96468862 v96468863
theorem v24117215 : checked 24 24117215 = true := join 24 24117215 (by decide +kernel) v48234430 v48234431
theorem v12058607 : checked 23 12058607 = true := join 23 12058607 (by decide +kernel) v24117214 v24117215
theorem v6029303 : checked 22 6029303 = true := join 22 6029303 (by decide +kernel) v12058606 v12058607
theorem v3014651 : checked 21 3014651 = true := join 21 3014651 (by decide +kernel) v6029302 v6029303
theorem v1507325 : checked 20 1507325 = true := join 20 1507325 (by decide +kernel) v3014650 v3014651
theorem v753662 : checked 19 753662 = true := join 19 753662 (by decide +kernel) v1507324 v1507325
theorem v3014652 : checked 21 3014652 = true := by decide +kernel
theorem v6029306 : checked 22 6029306 = true := by decide +kernel
theorem v12058614 : checked 23 12058614 = true := by decide +kernel
theorem v24117230 : checked 24 24117230 = true := by decide +kernel
theorem v48234462 : checked 25 48234462 = true := by decide +kernel
theorem v96468926 : checked 26 96468926 = true := by decide +kernel
theorem v192937854 : checked 27 192937854 = true := by decide +kernel
theorem v385875710 : checked 28 385875710 = true := by decide +kernel
theorem v385875711 : checked 28 385875711 = true := by decide +kernel
theorem v192937855 : checked 27 192937855 = true := join 27 192937855 (by decide +kernel) v385875710 v385875711
theorem v96468927 : checked 26 96468927 = true := join 26 96468927 (by decide +kernel) v192937854 v192937855
theorem v48234463 : checked 25 48234463 = true := join 25 48234463 (by decide +kernel) v96468926 v96468927
theorem v24117231 : checked 24 24117231 = true := join 24 24117231 (by decide +kernel) v48234462 v48234463
theorem v12058615 : checked 23 12058615 = true := join 23 12058615 (by decide +kernel) v24117230 v24117231
theorem v6029307 : checked 22 6029307 = true := join 22 6029307 (by decide +kernel) v12058614 v12058615
theorem v3014653 : checked 21 3014653 = true := join 21 3014653 (by decide +kernel) v6029306 v6029307
theorem v1507326 : checked 20 1507326 = true := join 20 1507326 (by decide +kernel) v3014652 v3014653
theorem v6029308 : checked 22 6029308 = true := by decide +kernel
theorem v12058618 : checked 23 12058618 = true := by decide +kernel
theorem v24117238 : checked 24 24117238 = true := by decide +kernel
theorem v48234478 : checked 25 48234478 = true := by decide +kernel
theorem v96468958 : checked 26 96468958 = true := by decide +kernel
theorem v192937918 : checked 27 192937918 = true := by decide +kernel
theorem v192937919 : checked 27 192937919 = true := by decide +kernel
theorem v96468959 : checked 26 96468959 = true := join 26 96468959 (by decide +kernel) v192937918 v192937919
theorem v48234479 : checked 25 48234479 = true := join 25 48234479 (by decide +kernel) v96468958 v96468959
theorem v24117239 : checked 24 24117239 = true := join 24 24117239 (by decide +kernel) v48234478 v48234479
theorem v12058619 : checked 23 12058619 = true := join 23 12058619 (by decide +kernel) v24117238 v24117239
theorem v6029309 : checked 22 6029309 = true := join 22 6029309 (by decide +kernel) v12058618 v12058619
theorem v3014654 : checked 21 3014654 = true := join 21 3014654 (by decide +kernel) v6029308 v6029309
theorem v12058620 : checked 23 12058620 = true := by decide +kernel
theorem v24117242 : checked 24 24117242 = true := by decide +kernel
theorem v48234486 : checked 25 48234486 = true := by decide +kernel
theorem v96468974 : checked 26 96468974 = true := by decide +kernel
theorem v192937950 : checked 27 192937950 = true := by decide +kernel
theorem v385875902 : checked 28 385875902 = true := by decide +kernel
theorem v771751806 : checked 29 771751806 = true := by decide +kernel
theorem v771751807 : checked 29 771751807 = true := by decide +kernel
theorem v385875903 : checked 28 385875903 = true := join 28 385875903 (by decide +kernel) v771751806 v771751807
theorem v192937951 : checked 27 192937951 = true := join 27 192937951 (by decide +kernel) v385875902 v385875903
theorem v96468975 : checked 26 96468975 = true := join 26 96468975 (by decide +kernel) v192937950 v192937951
theorem v48234487 : checked 25 48234487 = true := join 25 48234487 (by decide +kernel) v96468974 v96468975
theorem v24117243 : checked 24 24117243 = true := join 24 24117243 (by decide +kernel) v48234486 v48234487
theorem v12058621 : checked 23 12058621 = true := join 23 12058621 (by decide +kernel) v24117242 v24117243
theorem v6029310 : checked 22 6029310 = true := join 22 6029310 (by decide +kernel) v12058620 v12058621
theorem v24117244 : checked 24 24117244 = true := by decide +kernel
theorem v48234490 : checked 25 48234490 = true := by decide +kernel
theorem v96468982 : checked 26 96468982 = true := by decide +kernel
theorem v192937966 : checked 27 192937966 = true := by decide +kernel
theorem v385875934 : checked 28 385875934 = true := by decide +kernel
theorem v385875935 : checked 28 385875935 = true := by decide +kernel
theorem v192937967 : checked 27 192937967 = true := join 27 192937967 (by decide +kernel) v385875934 v385875935
theorem v96468983 : checked 26 96468983 = true := join 26 96468983 (by decide +kernel) v192937966 v192937967
theorem v48234491 : checked 25 48234491 = true := join 25 48234491 (by decide +kernel) v96468982 v96468983
theorem v24117245 : checked 24 24117245 = true := join 24 24117245 (by decide +kernel) v48234490 v48234491
theorem v12058622 : checked 23 12058622 = true := join 23 12058622 (by decide +kernel) v24117244 v24117245
theorem v48234492 : checked 25 48234492 = true := by decide +kernel
theorem v96468986 : checked 26 96468986 = true := by decide +kernel
theorem v192937974 : checked 27 192937974 = true := by decide +kernel
theorem v192937975 : checked 27 192937975 = true := by decide +kernel
theorem v96468987 : checked 26 96468987 = true := join 26 96468987 (by decide +kernel) v192937974 v192937975
theorem v48234493 : checked 25 48234493 = true := join 25 48234493 (by decide +kernel) v96468986 v96468987
theorem v24117246 : checked 24 24117246 = true := join 24 24117246 (by decide +kernel) v48234492 v48234493
theorem v96468988 : checked 26 96468988 = true := by decide +kernel
theorem v192937978 : checked 27 192937978 = true := by decide +kernel
theorem v385875958 : checked 28 385875958 = true := by decide +kernel
theorem v385875959 : checked 28 385875959 = true := by decide +kernel
theorem v192937979 : checked 27 192937979 = true := join 27 192937979 (by decide +kernel) v385875958 v385875959
theorem v96468989 : checked 26 96468989 = true := join 26 96468989 (by decide +kernel) v192937978 v192937979
theorem v48234494 : checked 25 48234494 = true := join 25 48234494 (by decide +kernel) v96468988 v96468989
theorem v192937980 : checked 27 192937980 = true := by decide +kernel
theorem v385875962 : checked 28 385875962 = true := by decide +kernel
theorem v771751926 : checked 29 771751926 = true := by decide +kernel
theorem v771751927 : checked 29 771751927 = true := by decide +kernel
theorem v385875963 : checked 28 385875963 = true := join 28 385875963 (by decide +kernel) v771751926 v771751927
theorem v192937981 : checked 27 192937981 = true := join 27 192937981 (by decide +kernel) v385875962 v385875963
theorem v96468990 : checked 26 96468990 = true := join 26 96468990 (by decide +kernel) v192937980 v192937981
theorem v192937982 : checked 27 192937982 = true := by decide +kernel
theorem v771751932 : checked 29 771751932 = true := by decide +kernel
theorem v771751933 : checked 29 771751933 = true := by decide +kernel
theorem v385875966 : checked 28 385875966 = true := join 28 385875966 (by decide +kernel) v771751932 v771751933
theorem v771751934 : checked 29 771751934 = true := by decide +kernel
theorem v3087007740 : checked 31 3087007740 = true := by decide +kernel
theorem v6174015482 : checked 32 6174015482 = true := by decide +kernel
theorem v6174015483 : checked 32 6174015483 = true := by decide +kernel
theorem v3087007741 : checked 31 3087007741 = true := join 31 3087007741 (by decide +kernel) v6174015482 v6174015483
theorem v1543503870 : checked 30 1543503870 = true := join 30 1543503870 (by decide +kernel) v3087007740 v3087007741
theorem v3087007742 : checked 31 3087007742 = true := by decide +kernel
theorem v6174015486 : checked 32 6174015486 = true := by decide +kernel
theorem v12348030974 : checked 33 12348030974 = true := by decide +kernel
theorem v24696061950 : checked 34 24696061950 = true := by decide +kernel
theorem v49392123902 : checked 35 49392123902 = true := by decide +kernel
theorem v98784247806 : checked 36 98784247806 = true := by decide +kernel
theorem v197568495614 : checked 37 197568495614 = true := by decide +kernel
theorem v395136991230 : checked 38 395136991230 = true := by decide +kernel
theorem v790273982462 : checked 39 790273982462 = true := by decide +kernel
theorem v1580547964926 : checked 40 1580547964926 = true := by decide +kernel
theorem v3161095929854 : checked 41 3161095929854 = true := by decide +kernel
theorem v6322191859710 : checked 42 6322191859710 = true := by decide +kernel
theorem v12644383719422 : checked 43 12644383719422 = true := by decide +kernel
theorem v25288767438846 : checked 44 25288767438846 = true := by decide +kernel
theorem v50577534877694 : checked 45 50577534877694 = true := by decide +kernel
theorem v101155069755390 : checked 46 101155069755390 = true := by decide +kernel
theorem v202310139510782 : checked 47 202310139510782 = true := by decide +kernel
theorem v404620279021566 : checked 48 404620279021566 = true := by decide +kernel
theorem v404620279021567 : checked 48 404620279021567 = true := by decide +kernel
theorem v202310139510783 : checked 47 202310139510783 = true := join 47 202310139510783 (by decide +kernel) v404620279021566 v404620279021567
theorem v101155069755391 : checked 46 101155069755391 = true := join 46 101155069755391 (by decide +kernel) v202310139510782 v202310139510783
theorem v50577534877695 : checked 45 50577534877695 = true := join 45 50577534877695 (by decide +kernel) v101155069755390 v101155069755391
theorem v25288767438847 : checked 44 25288767438847 = true := join 44 25288767438847 (by decide +kernel) v50577534877694 v50577534877695
theorem v12644383719423 : checked 43 12644383719423 = true := join 43 12644383719423 (by decide +kernel) v25288767438846 v25288767438847
theorem v6322191859711 : checked 42 6322191859711 = true := join 42 6322191859711 (by decide +kernel) v12644383719422 v12644383719423
theorem v3161095929855 : checked 41 3161095929855 = true := join 41 3161095929855 (by decide +kernel) v6322191859710 v6322191859711
theorem v1580547964927 : checked 40 1580547964927 = true := join 40 1580547964927 (by decide +kernel) v3161095929854 v3161095929855
theorem v790273982463 : checked 39 790273982463 = true := join 39 790273982463 (by decide +kernel) v1580547964926 v1580547964927
theorem v395136991231 : checked 38 395136991231 = true := join 38 395136991231 (by decide +kernel) v790273982462 v790273982463
theorem v197568495615 : checked 37 197568495615 = true := join 37 197568495615 (by decide +kernel) v395136991230 v395136991231
theorem v98784247807 : checked 36 98784247807 = true := join 36 98784247807 (by decide +kernel) v197568495614 v197568495615
theorem v49392123903 : checked 35 49392123903 = true := join 35 49392123903 (by decide +kernel) v98784247806 v98784247807
theorem v24696061951 : checked 34 24696061951 = true := join 34 24696061951 (by decide +kernel) v49392123902 v49392123903
theorem v12348030975 : checked 33 12348030975 = true := join 33 12348030975 (by decide +kernel) v24696061950 v24696061951
theorem v6174015487 : checked 32 6174015487 = true := join 32 6174015487 (by decide +kernel) v12348030974 v12348030975
theorem v3087007743 : checked 31 3087007743 = true := join 31 3087007743 (by decide +kernel) v6174015486 v6174015487
theorem v1543503871 : checked 30 1543503871 = true := join 30 1543503871 (by decide +kernel) v3087007742 v3087007743
theorem v771751935 : checked 29 771751935 = true := join 29 771751935 (by decide +kernel) v1543503870 v1543503871
theorem v385875967 : checked 28 385875967 = true := join 28 385875967 (by decide +kernel) v771751934 v771751935
theorem v192937983 : checked 27 192937983 = true := join 27 192937983 (by decide +kernel) v385875966 v385875967
theorem v96468991 : checked 26 96468991 = true := join 26 96468991 (by decide +kernel) v192937982 v192937983
theorem v48234495 : checked 25 48234495 = true := join 25 48234495 (by decide +kernel) v96468990 v96468991
theorem v24117247 : checked 24 24117247 = true := join 24 24117247 (by decide +kernel) v48234494 v48234495
theorem v12058623 : checked 23 12058623 = true := join 23 12058623 (by decide +kernel) v24117246 v24117247
theorem v6029311 : checked 22 6029311 = true := join 22 6029311 (by decide +kernel) v12058622 v12058623
theorem v3014655 : checked 21 3014655 = true := join 21 3014655 (by decide +kernel) v6029310 v6029311
theorem v1507327 : checked 20 1507327 = true := join 20 1507327 (by decide +kernel) v3014654 v3014655
theorem v753663 : checked 19 753663 = true := join 19 753663 (by decide +kernel) v1507326 v1507327
theorem v376831 : checked 18 376831 = true := join 18 376831 (by decide +kernel) v753662 v753663
theorem v188415 : checked 17 188415 = true := join 17 188415 (by decide +kernel) v376830 v376831
theorem v94207 : checked 16 94207 = true := join 16 94207 (by decide +kernel) v188414 v188415
theorem v47103 : checked 15 47103 = true := join 15 47103 (by decide +kernel) v94206 v94207
theorem v23551 : checked 14 23551 = true := join 14 23551 (by decide +kernel) v47102 v47103
theorem v184 : checked 7 184 = true := by decide +kernel
theorem v370 : checked 8 370 = true := by decide +kernel
theorem v742 : checked 9 742 = true := by decide +kernel
theorem v1486 : checked 10 1486 = true := by decide +kernel
theorem v2974 : checked 11 2974 = true := by decide +kernel
theorem v5950 : checked 12 5950 = true := by decide +kernel
theorem v11902 : checked 13 11902 = true := by decide +kernel
theorem v23806 : checked 14 23806 = true := by decide +kernel
theorem v47614 : checked 15 47614 = true := by decide +kernel
theorem v95230 : checked 16 95230 = true := by decide +kernel
theorem v190462 : checked 17 190462 = true := by decide +kernel
theorem v380926 : checked 18 380926 = true := by decide +kernel
theorem v761854 : checked 19 761854 = true := by decide +kernel
theorem v1523710 : checked 20 1523710 = true := by decide +kernel
theorem v3047422 : checked 21 3047422 = true := by decide +kernel
theorem v6094846 : checked 22 6094846 = true := by decide +kernel
theorem v12189694 : checked 23 12189694 = true := by decide +kernel
theorem v24379390 : checked 24 24379390 = true := by decide +kernel
theorem v48758782 : checked 25 48758782 = true := by decide +kernel
theorem v97517566 : checked 26 97517566 = true := by decide +kernel
theorem v195035134 : checked 27 195035134 = true := by decide +kernel
theorem v195035135 : checked 27 195035135 = true := by decide +kernel
theorem v97517567 : checked 26 97517567 = true := join 26 97517567 (by decide +kernel) v195035134 v195035135
theorem v48758783 : checked 25 48758783 = true := join 25 48758783 (by decide +kernel) v97517566 v97517567
theorem v24379391 : checked 24 24379391 = true := join 24 24379391 (by decide +kernel) v48758782 v48758783
theorem v12189695 : checked 23 12189695 = true := join 23 12189695 (by decide +kernel) v24379390 v24379391
theorem v6094847 : checked 22 6094847 = true := join 22 6094847 (by decide +kernel) v12189694 v12189695
theorem v3047423 : checked 21 3047423 = true := join 21 3047423 (by decide +kernel) v6094846 v6094847
theorem v1523711 : checked 20 1523711 = true := join 20 1523711 (by decide +kernel) v3047422 v3047423
theorem v761855 : checked 19 761855 = true := join 19 761855 (by decide +kernel) v1523710 v1523711
theorem v380927 : checked 18 380927 = true := join 18 380927 (by decide +kernel) v761854 v761855
theorem v190463 : checked 17 190463 = true := join 17 190463 (by decide +kernel) v380926 v380927
theorem v95231 : checked 16 95231 = true := join 16 95231 (by decide +kernel) v190462 v190463
theorem v47615 : checked 15 47615 = true := join 15 47615 (by decide +kernel) v95230 v95231
theorem v23807 : checked 14 23807 = true := join 14 23807 (by decide +kernel) v47614 v47615
theorem v11903 : checked 13 11903 = true := join 13 11903 (by decide +kernel) v23806 v23807
theorem v5951 : checked 12 5951 = true := join 12 5951 (by decide +kernel) v11902 v11903
theorem v2975 : checked 11 2975 = true := join 11 2975 (by decide +kernel) v5950 v5951
theorem v1487 : checked 10 1487 = true := join 10 1487 (by decide +kernel) v2974 v2975
theorem v743 : checked 9 743 = true := join 9 743 (by decide +kernel) v1486 v1487
theorem v371 : checked 8 371 = true := join 8 371 (by decide +kernel) v742 v743
theorem v185 : checked 7 185 = true := join 7 185 (by decide +kernel) v370 v371
theorem v92 : checked 6 92 = true := join 6 92 (by decide +kernel) v184 v185

end Erdos789
