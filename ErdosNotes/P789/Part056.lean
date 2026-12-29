import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v3828 : checked 11 3828 = true := by decide +kernel
theorem v7658 : checked 12 7658 = true := by decide +kernel
theorem v15318 : checked 13 15318 = true := by decide +kernel
theorem v30638 : checked 14 30638 = true := by decide +kernel
theorem v61278 : checked 15 61278 = true := by decide +kernel
theorem v122558 : checked 16 122558 = true := by decide +kernel
theorem v245118 : checked 17 245118 = true := by decide +kernel
theorem v490238 : checked 18 490238 = true := by decide +kernel
theorem v980478 : checked 19 980478 = true := by decide +kernel
theorem v1960958 : checked 20 1960958 = true := by decide +kernel
theorem v3921918 : checked 21 3921918 = true := by decide +kernel
theorem v7843838 : checked 22 7843838 = true := by decide +kernel
theorem v15687678 : checked 23 15687678 = true := by decide +kernel
theorem v15687679 : checked 23 15687679 = true := by decide +kernel
theorem v7843839 : checked 22 7843839 = true := join 22 7843839 (by decide +kernel) v15687678 v15687679
theorem v3921919 : checked 21 3921919 = true := join 21 3921919 (by decide +kernel) v7843838 v7843839
theorem v1960959 : checked 20 1960959 = true := join 20 1960959 (by decide +kernel) v3921918 v3921919
theorem v980479 : checked 19 980479 = true := join 19 980479 (by decide +kernel) v1960958 v1960959
theorem v490239 : checked 18 490239 = true := join 18 490239 (by decide +kernel) v980478 v980479
theorem v245119 : checked 17 245119 = true := join 17 245119 (by decide +kernel) v490238 v490239
theorem v122559 : checked 16 122559 = true := join 16 122559 (by decide +kernel) v245118 v245119
theorem v61279 : checked 15 61279 = true := join 15 61279 (by decide +kernel) v122558 v122559
theorem v30639 : checked 14 30639 = true := join 14 30639 (by decide +kernel) v61278 v61279
theorem v15319 : checked 13 15319 = true := join 13 15319 (by decide +kernel) v30638 v30639
theorem v7659 : checked 12 7659 = true := join 12 7659 (by decide +kernel) v15318 v15319
theorem v3829 : checked 11 3829 = true := join 11 3829 (by decide +kernel) v7658 v7659
theorem v1914 : checked 10 1914 = true := join 10 1914 (by decide +kernel) v3828 v3829
theorem v7660 : checked 12 7660 = true := by decide +kernel
theorem v15322 : checked 13 15322 = true := by decide +kernel
theorem v30646 : checked 14 30646 = true := by decide +kernel
theorem v61294 : checked 15 61294 = true := by decide +kernel
theorem v122590 : checked 16 122590 = true := by decide +kernel
theorem v245182 : checked 17 245182 = true := by decide +kernel
theorem v490366 : checked 18 490366 = true := by decide +kernel
theorem v980734 : checked 19 980734 = true := by decide +kernel
theorem v1961470 : checked 20 1961470 = true := by decide +kernel
theorem v3922942 : checked 21 3922942 = true := by decide +kernel
theorem v7845886 : checked 22 7845886 = true := by decide +kernel
theorem v15691774 : checked 23 15691774 = true := by decide +kernel
theorem v31383550 : checked 24 31383550 = true := by decide +kernel
theorem v31383551 : checked 24 31383551 = true := by decide +kernel
theorem v15691775 : checked 23 15691775 = true := join 23 15691775 (by decide +kernel) v31383550 v31383551
theorem v7845887 : checked 22 7845887 = true := join 22 7845887 (by decide +kernel) v15691774 v15691775
theorem v3922943 : checked 21 3922943 = true := join 21 3922943 (by decide +kernel) v7845886 v7845887
theorem v1961471 : checked 20 1961471 = true := join 20 1961471 (by decide +kernel) v3922942 v3922943
theorem v980735 : checked 19 980735 = true := join 19 980735 (by decide +kernel) v1961470 v1961471
theorem v490367 : checked 18 490367 = true := join 18 490367 (by decide +kernel) v980734 v980735
theorem v245183 : checked 17 245183 = true := join 17 245183 (by decide +kernel) v490366 v490367
theorem v122591 : checked 16 122591 = true := join 16 122591 (by decide +kernel) v245182 v245183
theorem v61295 : checked 15 61295 = true := join 15 61295 (by decide +kernel) v122590 v122591
theorem v30647 : checked 14 30647 = true := join 14 30647 (by decide +kernel) v61294 v61295
theorem v15323 : checked 13 15323 = true := join 13 15323 (by decide +kernel) v30646 v30647
theorem v7661 : checked 12 7661 = true := join 12 7661 (by decide +kernel) v15322 v15323
theorem v3830 : checked 11 3830 = true := join 11 3830 (by decide +kernel) v7660 v7661
theorem v15324 : checked 13 15324 = true := by decide +kernel
theorem v30650 : checked 14 30650 = true := by decide +kernel
theorem v61302 : checked 15 61302 = true := by decide +kernel
theorem v122606 : checked 16 122606 = true := by decide +kernel
theorem v245214 : checked 17 245214 = true := by decide +kernel
theorem v490430 : checked 18 490430 = true := by decide +kernel
theorem v490431 : checked 18 490431 = true := by decide +kernel
theorem v245215 : checked 17 245215 = true := join 17 245215 (by decide +kernel) v490430 v490431
theorem v122607 : checked 16 122607 = true := join 16 122607 (by decide +kernel) v245214 v245215
theorem v61303 : checked 15 61303 = true := join 15 61303 (by decide +kernel) v122606 v122607
theorem v30651 : checked 14 30651 = true := join 14 30651 (by decide +kernel) v61302 v61303
theorem v15325 : checked 13 15325 = true := join 13 15325 (by decide +kernel) v30650 v30651
theorem v7662 : checked 12 7662 = true := join 12 7662 (by decide +kernel) v15324 v15325
theorem v30652 : checked 14 30652 = true := by decide +kernel
theorem v61306 : checked 15 61306 = true := by decide +kernel
theorem v122614 : checked 16 122614 = true := by decide +kernel
theorem v245230 : checked 17 245230 = true := by decide +kernel
theorem v490462 : checked 18 490462 = true := by decide +kernel
theorem v980926 : checked 19 980926 = true := by decide +kernel
theorem v1961854 : checked 20 1961854 = true := by decide +kernel
theorem v3923710 : checked 21 3923710 = true := by decide +kernel
theorem v7847422 : checked 22 7847422 = true := by decide +kernel
theorem v15694846 : checked 23 15694846 = true := by decide +kernel
theorem v31389694 : checked 24 31389694 = true := by decide +kernel
theorem v62779390 : checked 25 62779390 = true := by decide +kernel
theorem v125558782 : checked 26 125558782 = true := by decide +kernel
theorem v251117566 : checked 27 251117566 = true := by decide +kernel
theorem v502235134 : checked 28 502235134 = true := by decide +kernel
theorem v1004470270 : checked 29 1004470270 = true := by decide +kernel
theorem v2008940542 : checked 30 2008940542 = true := by decide +kernel
theorem v2008940543 : checked 30 2008940543 = true := by decide +kernel
theorem v1004470271 : checked 29 1004470271 = true := join 29 1004470271 (by decide +kernel) v2008940542 v2008940543
theorem v502235135 : checked 28 502235135 = true := join 28 502235135 (by decide +kernel) v1004470270 v1004470271
theorem v251117567 : checked 27 251117567 = true := join 27 251117567 (by decide +kernel) v502235134 v502235135
theorem v125558783 : checked 26 125558783 = true := join 26 125558783 (by decide +kernel) v251117566 v251117567
theorem v62779391 : checked 25 62779391 = true := join 25 62779391 (by decide +kernel) v125558782 v125558783
theorem v31389695 : checked 24 31389695 = true := join 24 31389695 (by decide +kernel) v62779390 v62779391
theorem v15694847 : checked 23 15694847 = true := join 23 15694847 (by decide +kernel) v31389694 v31389695
theorem v7847423 : checked 22 7847423 = true := join 22 7847423 (by decide +kernel) v15694846 v15694847
theorem v3923711 : checked 21 3923711 = true := join 21 3923711 (by decide +kernel) v7847422 v7847423
theorem v1961855 : checked 20 1961855 = true := join 20 1961855 (by decide +kernel) v3923710 v3923711
theorem v980927 : checked 19 980927 = true := join 19 980927 (by decide +kernel) v1961854 v1961855
theorem v490463 : checked 18 490463 = true := join 18 490463 (by decide +kernel) v980926 v980927
theorem v245231 : checked 17 245231 = true := join 17 245231 (by decide +kernel) v490462 v490463
theorem v122615 : checked 16 122615 = true := join 16 122615 (by decide +kernel) v245230 v245231
theorem v61307 : checked 15 61307 = true := join 15 61307 (by decide +kernel) v122614 v122615
theorem v30653 : checked 14 30653 = true := join 14 30653 (by decide +kernel) v61306 v61307
theorem v15326 : checked 13 15326 = true := join 13 15326 (by decide +kernel) v30652 v30653
theorem v61308 : checked 15 61308 = true := by decide +kernel
theorem v122618 : checked 16 122618 = true := by decide +kernel
theorem v245238 : checked 17 245238 = true := by decide +kernel
theorem v490478 : checked 18 490478 = true := by decide +kernel
theorem v980958 : checked 19 980958 = true := by decide +kernel
theorem v1961918 : checked 20 1961918 = true := by decide +kernel
theorem v3923838 : checked 21 3923838 = true := by decide +kernel
theorem v7847678 : checked 22 7847678 = true := by decide +kernel
theorem v15695358 : checked 23 15695358 = true := by decide +kernel
theorem v15695359 : checked 23 15695359 = true := by decide +kernel
theorem v7847679 : checked 22 7847679 = true := join 22 7847679 (by decide +kernel) v15695358 v15695359
theorem v3923839 : checked 21 3923839 = true := join 21 3923839 (by decide +kernel) v7847678 v7847679
theorem v1961919 : checked 20 1961919 = true := join 20 1961919 (by decide +kernel) v3923838 v3923839
theorem v980959 : checked 19 980959 = true := join 19 980959 (by decide +kernel) v1961918 v1961919
theorem v490479 : checked 18 490479 = true := join 18 490479 (by decide +kernel) v980958 v980959
theorem v245239 : checked 17 245239 = true := join 17 245239 (by decide +kernel) v490478 v490479
theorem v122619 : checked 16 122619 = true := join 16 122619 (by decide +kernel) v245238 v245239
theorem v61309 : checked 15 61309 = true := join 15 61309 (by decide +kernel) v122618 v122619
theorem v30654 : checked 14 30654 = true := join 14 30654 (by decide +kernel) v61308 v61309
theorem v122620 : checked 16 122620 = true := by decide +kernel
theorem v245242 : checked 17 245242 = true := by decide +kernel
theorem v490486 : checked 18 490486 = true := by decide +kernel
theorem v490487 : checked 18 490487 = true := by decide +kernel
theorem v245243 : checked 17 245243 = true := join 17 245243 (by decide +kernel) v490486 v490487
theorem v122621 : checked 16 122621 = true := join 16 122621 (by decide +kernel) v245242 v245243
theorem v61310 : checked 15 61310 = true := join 15 61310 (by decide +kernel) v122620 v122621
theorem v245244 : checked 17 245244 = true := by decide +kernel
theorem v490490 : checked 18 490490 = true := by decide +kernel
theorem v980982 : checked 19 980982 = true := by decide +kernel
theorem v1961966 : checked 20 1961966 = true := by decide +kernel
theorem v3923934 : checked 21 3923934 = true := by decide +kernel
theorem v7847870 : checked 22 7847870 = true := by decide +kernel
theorem v7847871 : checked 22 7847871 = true := by decide +kernel
theorem v3923935 : checked 21 3923935 = true := join 21 3923935 (by decide +kernel) v7847870 v7847871
theorem v1961967 : checked 20 1961967 = true := join 20 1961967 (by decide +kernel) v3923934 v3923935
theorem v980983 : checked 19 980983 = true := join 19 980983 (by decide +kernel) v1961966 v1961967
theorem v490491 : checked 18 490491 = true := join 18 490491 (by decide +kernel) v980982 v980983
theorem v245245 : checked 17 245245 = true := join 17 245245 (by decide +kernel) v490490 v490491
theorem v122622 : checked 16 122622 = true := join 16 122622 (by decide +kernel) v245244 v245245
theorem v490492 : checked 18 490492 = true := by decide +kernel
theorem v980986 : checked 19 980986 = true := by decide +kernel
theorem v1961974 : checked 20 1961974 = true := by decide +kernel
theorem v3923950 : checked 21 3923950 = true := by decide +kernel
theorem v7847902 : checked 22 7847902 = true := by decide +kernel
theorem v15695806 : checked 23 15695806 = true := by decide +kernel
theorem v31391614 : checked 24 31391614 = true := by decide +kernel
theorem v62783230 : checked 25 62783230 = true := by decide +kernel
theorem v62783231 : checked 25 62783231 = true := by decide +kernel
theorem v31391615 : checked 24 31391615 = true := join 24 31391615 (by decide +kernel) v62783230 v62783231
theorem v15695807 : checked 23 15695807 = true := join 23 15695807 (by decide +kernel) v31391614 v31391615
theorem v7847903 : checked 22 7847903 = true := join 22 7847903 (by decide +kernel) v15695806 v15695807
theorem v3923951 : checked 21 3923951 = true := join 21 3923951 (by decide +kernel) v7847902 v7847903
theorem v1961975 : checked 20 1961975 = true := join 20 1961975 (by decide +kernel) v3923950 v3923951
theorem v980987 : checked 19 980987 = true := join 19 980987 (by decide +kernel) v1961974 v1961975
theorem v490493 : checked 18 490493 = true := join 18 490493 (by decide +kernel) v980986 v980987
theorem v245246 : checked 17 245246 = true := join 17 245246 (by decide +kernel) v490492 v490493
theorem v980988 : checked 19 980988 = true := by decide +kernel
theorem v1961978 : checked 20 1961978 = true := by decide +kernel
theorem v3923958 : checked 21 3923958 = true := by decide +kernel
theorem v7847918 : checked 22 7847918 = true := by decide +kernel
theorem v15695838 : checked 23 15695838 = true := by decide +kernel
theorem v31391678 : checked 24 31391678 = true := by decide +kernel
theorem v62783358 : checked 25 62783358 = true := by decide +kernel
theorem v62783359 : checked 25 62783359 = true := by decide +kernel
theorem v31391679 : checked 24 31391679 = true := join 24 31391679 (by decide +kernel) v62783358 v62783359
theorem v15695839 : checked 23 15695839 = true := join 23 15695839 (by decide +kernel) v31391678 v31391679
theorem v7847919 : checked 22 7847919 = true := join 22 7847919 (by decide +kernel) v15695838 v15695839
theorem v3923959 : checked 21 3923959 = true := join 21 3923959 (by decide +kernel) v7847918 v7847919
theorem v1961979 : checked 20 1961979 = true := join 20 1961979 (by decide +kernel) v3923958 v3923959
theorem v980989 : checked 19 980989 = true := join 19 980989 (by decide +kernel) v1961978 v1961979
theorem v490494 : checked 18 490494 = true := join 18 490494 (by decide +kernel) v980988 v980989
theorem v1961980 : checked 20 1961980 = true := by decide +kernel
theorem v3923962 : checked 21 3923962 = true := by decide +kernel
theorem v7847926 : checked 22 7847926 = true := by decide +kernel
theorem v15695854 : checked 23 15695854 = true := by decide +kernel
theorem v31391710 : checked 24 31391710 = true := by decide +kernel
theorem v62783422 : checked 25 62783422 = true := by decide +kernel
theorem v62783423 : checked 25 62783423 = true := by decide +kernel
theorem v31391711 : checked 24 31391711 = true := join 24 31391711 (by decide +kernel) v62783422 v62783423
theorem v15695855 : checked 23 15695855 = true := join 23 15695855 (by decide +kernel) v31391710 v31391711
theorem v7847927 : checked 22 7847927 = true := join 22 7847927 (by decide +kernel) v15695854 v15695855
theorem v3923963 : checked 21 3923963 = true := join 21 3923963 (by decide +kernel) v7847926 v7847927
theorem v1961981 : checked 20 1961981 = true := join 20 1961981 (by decide +kernel) v3923962 v3923963
theorem v980990 : checked 19 980990 = true := join 19 980990 (by decide +kernel) v1961980 v1961981
theorem v3923964 : checked 21 3923964 = true := by decide +kernel
theorem v3923965 : checked 21 3923965 = true := by decide +kernel
theorem v1961982 : checked 20 1961982 = true := join 20 1961982 (by decide +kernel) v3923964 v3923965
theorem v3923966 : checked 21 3923966 = true := by decide +kernel
theorem v15695868 : checked 23 15695868 = true := by decide +kernel
theorem v31391738 : checked 24 31391738 = true := by decide +kernel
theorem v62783478 : checked 25 62783478 = true := by decide +kernel
theorem v125566958 : checked 26 125566958 = true := by decide +kernel
theorem v125566959 : checked 26 125566959 = true := by decide +kernel
theorem v62783479 : checked 25 62783479 = true := join 25 62783479 (by decide +kernel) v125566958 v125566959
theorem v31391739 : checked 24 31391739 = true := join 24 31391739 (by decide +kernel) v62783478 v62783479
theorem v15695869 : checked 23 15695869 = true := join 23 15695869 (by decide +kernel) v31391738 v31391739
theorem v7847934 : checked 22 7847934 = true := join 22 7847934 (by decide +kernel) v15695868 v15695869
theorem v15695870 : checked 23 15695870 = true := by decide +kernel
theorem v31391742 : checked 24 31391742 = true := by decide +kernel
theorem v62783486 : checked 25 62783486 = true := by decide +kernel
theorem v125566974 : checked 26 125566974 = true := by decide +kernel
theorem v251133950 : checked 27 251133950 = true := by decide +kernel
theorem v502267902 : checked 28 502267902 = true := by decide +kernel
theorem v1004535806 : checked 29 1004535806 = true := by decide +kernel
theorem v2009071614 : checked 30 2009071614 = true := by decide +kernel
theorem v4018143230 : checked 31 4018143230 = true := by decide +kernel
theorem v8036286462 : checked 32 8036286462 = true := by decide +kernel
theorem v16072572926 : checked 33 16072572926 = true := by decide +kernel
theorem v32145145854 : checked 34 32145145854 = true := by decide +kernel
theorem v64290291710 : checked 35 64290291710 = true := by decide +kernel
theorem v128580583422 : checked 36 128580583422 = true := by decide +kernel
theorem v257161166846 : checked 37 257161166846 = true := by decide +kernel
theorem v514322333694 : checked 38 514322333694 = true := by decide +kernel
theorem v1028644667390 : checked 39 1028644667390 = true := by decide +kernel
theorem v2057289334782 : checked 40 2057289334782 = true := by decide +kernel
theorem v4114578669566 : checked 41 4114578669566 = true := by decide +kernel
theorem v8229157339134 : checked 42 8229157339134 = true := by decide +kernel
theorem v16458314678270 : checked 43 16458314678270 = true := by decide +kernel
theorem v32916629356542 : checked 44 32916629356542 = true := by decide +kernel
theorem v65833258713086 : checked 45 65833258713086 = true := by decide +kernel
theorem v65833258713087 : checked 45 65833258713087 = true := by decide +kernel
theorem v32916629356543 : checked 44 32916629356543 = true := join 44 32916629356543 (by decide +kernel) v65833258713086 v65833258713087
theorem v16458314678271 : checked 43 16458314678271 = true := join 43 16458314678271 (by decide +kernel) v32916629356542 v32916629356543
theorem v8229157339135 : checked 42 8229157339135 = true := join 42 8229157339135 (by decide +kernel) v16458314678270 v16458314678271
theorem v4114578669567 : checked 41 4114578669567 = true := join 41 4114578669567 (by decide +kernel) v8229157339134 v8229157339135
theorem v2057289334783 : checked 40 2057289334783 = true := join 40 2057289334783 (by decide +kernel) v4114578669566 v4114578669567
theorem v1028644667391 : checked 39 1028644667391 = true := join 39 1028644667391 (by decide +kernel) v2057289334782 v2057289334783
theorem v514322333695 : checked 38 514322333695 = true := join 38 514322333695 (by decide +kernel) v1028644667390 v1028644667391
theorem v257161166847 : checked 37 257161166847 = true := join 37 257161166847 (by decide +kernel) v514322333694 v514322333695
theorem v128580583423 : checked 36 128580583423 = true := join 36 128580583423 (by decide +kernel) v257161166846 v257161166847
theorem v64290291711 : checked 35 64290291711 = true := join 35 64290291711 (by decide +kernel) v128580583422 v128580583423
theorem v32145145855 : checked 34 32145145855 = true := join 34 32145145855 (by decide +kernel) v64290291710 v64290291711
theorem v16072572927 : checked 33 16072572927 = true := join 33 16072572927 (by decide +kernel) v32145145854 v32145145855
theorem v8036286463 : checked 32 8036286463 = true := join 32 8036286463 (by decide +kernel) v16072572926 v16072572927
theorem v4018143231 : checked 31 4018143231 = true := join 31 4018143231 (by decide +kernel) v8036286462 v8036286463
theorem v2009071615 : checked 30 2009071615 = true := join 30 2009071615 (by decide +kernel) v4018143230 v4018143231
theorem v1004535807 : checked 29 1004535807 = true := join 29 1004535807 (by decide +kernel) v2009071614 v2009071615
theorem v502267903 : checked 28 502267903 = true := join 28 502267903 (by decide +kernel) v1004535806 v1004535807
theorem v251133951 : checked 27 251133951 = true := join 27 251133951 (by decide +kernel) v502267902 v502267903
theorem v125566975 : checked 26 125566975 = true := join 26 125566975 (by decide +kernel) v251133950 v251133951
theorem v62783487 : checked 25 62783487 = true := join 25 62783487 (by decide +kernel) v125566974 v125566975
theorem v31391743 : checked 24 31391743 = true := join 24 31391743 (by decide +kernel) v62783486 v62783487
theorem v15695871 : checked 23 15695871 = true := join 23 15695871 (by decide +kernel) v31391742 v31391743
theorem v7847935 : checked 22 7847935 = true := join 22 7847935 (by decide +kernel) v15695870 v15695871
theorem v3923967 : checked 21 3923967 = true := join 21 3923967 (by decide +kernel) v7847934 v7847935
theorem v1961983 : checked 20 1961983 = true := join 20 1961983 (by decide +kernel) v3923966 v3923967
theorem v980991 : checked 19 980991 = true := join 19 980991 (by decide +kernel) v1961982 v1961983
theorem v490495 : checked 18 490495 = true := join 18 490495 (by decide +kernel) v980990 v980991
theorem v245247 : checked 17 245247 = true := join 17 245247 (by decide +kernel) v490494 v490495
theorem v122623 : checked 16 122623 = true := join 16 122623 (by decide +kernel) v245246 v245247
theorem v61311 : checked 15 61311 = true := join 15 61311 (by decide +kernel) v122622 v122623
theorem v30655 : checked 14 30655 = true := join 14 30655 (by decide +kernel) v61310 v61311
theorem v15327 : checked 13 15327 = true := join 13 15327 (by decide +kernel) v30654 v30655
theorem v7663 : checked 12 7663 = true := join 12 7663 (by decide +kernel) v15326 v15327
theorem v3831 : checked 11 3831 = true := join 11 3831 (by decide +kernel) v7662 v7663
theorem v1915 : checked 10 1915 = true := join 10 1915 (by decide +kernel) v3830 v3831
theorem v957 : checked 9 957 = true := join 9 957 (by decide +kernel) v1914 v1915
theorem v3832 : checked 11 3832 = true := by decide +kernel
theorem v7666 : checked 12 7666 = true := by decide +kernel
theorem v15334 : checked 13 15334 = true := by decide +kernel
theorem v30670 : checked 14 30670 = true := by decide +kernel
theorem v61342 : checked 15 61342 = true := by decide +kernel
theorem v122686 : checked 16 122686 = true := by decide +kernel
theorem v245374 : checked 17 245374 = true := by decide +kernel
theorem v490750 : checked 18 490750 = true := by decide +kernel
theorem v981502 : checked 19 981502 = true := by decide +kernel
theorem v1963006 : checked 20 1963006 = true := by decide +kernel
theorem v3926014 : checked 21 3926014 = true := by decide +kernel
theorem v7852030 : checked 22 7852030 = true := by decide +kernel
theorem v15704062 : checked 23 15704062 = true := by decide +kernel
theorem v31408126 : checked 24 31408126 = true := by decide +kernel
theorem v31408127 : checked 24 31408127 = true := by decide +kernel
theorem v15704063 : checked 23 15704063 = true := join 23 15704063 (by decide +kernel) v31408126 v31408127
theorem v7852031 : checked 22 7852031 = true := join 22 7852031 (by decide +kernel) v15704062 v15704063
theorem v3926015 : checked 21 3926015 = true := join 21 3926015 (by decide +kernel) v7852030 v7852031
theorem v1963007 : checked 20 1963007 = true := join 20 1963007 (by decide +kernel) v3926014 v3926015
theorem v981503 : checked 19 981503 = true := join 19 981503 (by decide +kernel) v1963006 v1963007
theorem v490751 : checked 18 490751 = true := join 18 490751 (by decide +kernel) v981502 v981503
theorem v245375 : checked 17 245375 = true := join 17 245375 (by decide +kernel) v490750 v490751
theorem v122687 : checked 16 122687 = true := join 16 122687 (by decide +kernel) v245374 v245375
theorem v61343 : checked 15 61343 = true := join 15 61343 (by decide +kernel) v122686 v122687
theorem v30671 : checked 14 30671 = true := join 14 30671 (by decide +kernel) v61342 v61343
theorem v15335 : checked 13 15335 = true := join 13 15335 (by decide +kernel) v30670 v30671
theorem v7667 : checked 12 7667 = true := join 12 7667 (by decide +kernel) v15334 v15335
theorem v3833 : checked 11 3833 = true := join 11 3833 (by decide +kernel) v7666 v7667
theorem v1916 : checked 10 1916 = true := join 10 1916 (by decide +kernel) v3832 v3833
theorem v7668 : checked 12 7668 = true := by decide +kernel
theorem v15338 : checked 13 15338 = true := by decide +kernel
theorem v30678 : checked 14 30678 = true := by decide +kernel
theorem v61358 : checked 15 61358 = true := by decide +kernel
theorem v122718 : checked 16 122718 = true := by decide +kernel
theorem v245438 : checked 17 245438 = true := by decide +kernel
theorem v490878 : checked 18 490878 = true := by decide +kernel
theorem v981758 : checked 19 981758 = true := by decide +kernel
theorem v1963518 : checked 20 1963518 = true := by decide +kernel
theorem v3927038 : checked 21 3927038 = true := by decide +kernel
theorem v7854078 : checked 22 7854078 = true := by decide +kernel
theorem v15708158 : checked 23 15708158 = true := by decide +kernel
theorem v31416318 : checked 24 31416318 = true := by decide +kernel
theorem v62832638 : checked 25 62832638 = true := by decide +kernel
theorem v125665278 : checked 26 125665278 = true := by decide +kernel
theorem v251330558 : checked 27 251330558 = true := by decide +kernel
theorem v251330559 : checked 27 251330559 = true := by decide +kernel
theorem v125665279 : checked 26 125665279 = true := join 26 125665279 (by decide +kernel) v251330558 v251330559
theorem v62832639 : checked 25 62832639 = true := join 25 62832639 (by decide +kernel) v125665278 v125665279
theorem v31416319 : checked 24 31416319 = true := join 24 31416319 (by decide +kernel) v62832638 v62832639
theorem v15708159 : checked 23 15708159 = true := join 23 15708159 (by decide +kernel) v31416318 v31416319
theorem v7854079 : checked 22 7854079 = true := join 22 7854079 (by decide +kernel) v15708158 v15708159
theorem v3927039 : checked 21 3927039 = true := join 21 3927039 (by decide +kernel) v7854078 v7854079
theorem v1963519 : checked 20 1963519 = true := join 20 1963519 (by decide +kernel) v3927038 v3927039
theorem v981759 : checked 19 981759 = true := join 19 981759 (by decide +kernel) v1963518 v1963519
theorem v490879 : checked 18 490879 = true := join 18 490879 (by decide +kernel) v981758 v981759
theorem v245439 : checked 17 245439 = true := join 17 245439 (by decide +kernel) v490878 v490879
theorem v122719 : checked 16 122719 = true := join 16 122719 (by decide +kernel) v245438 v245439
theorem v61359 : checked 15 61359 = true := join 15 61359 (by decide +kernel) v122718 v122719
theorem v30679 : checked 14 30679 = true := join 14 30679 (by decide +kernel) v61358 v61359
theorem v15339 : checked 13 15339 = true := join 13 15339 (by decide +kernel) v30678 v30679
theorem v7669 : checked 12 7669 = true := join 12 7669 (by decide +kernel) v15338 v15339
theorem v3834 : checked 11 3834 = true := join 11 3834 (by decide +kernel) v7668 v7669

end Erdos789
