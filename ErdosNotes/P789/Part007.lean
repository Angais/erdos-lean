import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v372 : checked 8 372 = true := by decide +kernel
theorem v746 : checked 9 746 = true := by decide +kernel
theorem v1494 : checked 10 1494 = true := by decide +kernel
theorem v2990 : checked 11 2990 = true := by decide +kernel
theorem v5982 : checked 12 5982 = true := by decide +kernel
theorem v11966 : checked 13 11966 = true := by decide +kernel
theorem v23934 : checked 14 23934 = true := by decide +kernel
theorem v47870 : checked 15 47870 = true := by decide +kernel
theorem v95742 : checked 16 95742 = true := by decide +kernel
theorem v191486 : checked 17 191486 = true := by decide +kernel
theorem v382974 : checked 18 382974 = true := by decide +kernel
theorem v765950 : checked 19 765950 = true := by decide +kernel
theorem v1531902 : checked 20 1531902 = true := by decide +kernel
theorem v3063806 : checked 21 3063806 = true := by decide +kernel
theorem v6127614 : checked 22 6127614 = true := by decide +kernel
theorem v12255230 : checked 23 12255230 = true := by decide +kernel
theorem v24510462 : checked 24 24510462 = true := by decide +kernel
theorem v49020926 : checked 25 49020926 = true := by decide +kernel
theorem v98041854 : checked 26 98041854 = true := by decide +kernel
theorem v196083710 : checked 27 196083710 = true := by decide +kernel
theorem v392167422 : checked 28 392167422 = true := by decide +kernel
theorem v784334846 : checked 29 784334846 = true := by decide +kernel
theorem v1568669694 : checked 30 1568669694 = true := by decide +kernel
theorem v3137339390 : checked 31 3137339390 = true := by decide +kernel
theorem v3137339391 : checked 31 3137339391 = true := by decide +kernel
theorem v1568669695 : checked 30 1568669695 = true := join 30 1568669695 (by decide +kernel) v3137339390 v3137339391
theorem v784334847 : checked 29 784334847 = true := join 29 784334847 (by decide +kernel) v1568669694 v1568669695
theorem v392167423 : checked 28 392167423 = true := join 28 392167423 (by decide +kernel) v784334846 v784334847
theorem v196083711 : checked 27 196083711 = true := join 27 196083711 (by decide +kernel) v392167422 v392167423
theorem v98041855 : checked 26 98041855 = true := join 26 98041855 (by decide +kernel) v196083710 v196083711
theorem v49020927 : checked 25 49020927 = true := join 25 49020927 (by decide +kernel) v98041854 v98041855
theorem v24510463 : checked 24 24510463 = true := join 24 24510463 (by decide +kernel) v49020926 v49020927
theorem v12255231 : checked 23 12255231 = true := join 23 12255231 (by decide +kernel) v24510462 v24510463
theorem v6127615 : checked 22 6127615 = true := join 22 6127615 (by decide +kernel) v12255230 v12255231
theorem v3063807 : checked 21 3063807 = true := join 21 3063807 (by decide +kernel) v6127614 v6127615
theorem v1531903 : checked 20 1531903 = true := join 20 1531903 (by decide +kernel) v3063806 v3063807
theorem v765951 : checked 19 765951 = true := join 19 765951 (by decide +kernel) v1531902 v1531903
theorem v382975 : checked 18 382975 = true := join 18 382975 (by decide +kernel) v765950 v765951
theorem v191487 : checked 17 191487 = true := join 17 191487 (by decide +kernel) v382974 v382975
theorem v95743 : checked 16 95743 = true := join 16 95743 (by decide +kernel) v191486 v191487
theorem v47871 : checked 15 47871 = true := join 15 47871 (by decide +kernel) v95742 v95743
theorem v23935 : checked 14 23935 = true := join 14 23935 (by decide +kernel) v47870 v47871
theorem v11967 : checked 13 11967 = true := join 13 11967 (by decide +kernel) v23934 v23935
theorem v5983 : checked 12 5983 = true := join 12 5983 (by decide +kernel) v11966 v11967
theorem v2991 : checked 11 2991 = true := join 11 2991 (by decide +kernel) v5982 v5983
theorem v1495 : checked 10 1495 = true := join 10 1495 (by decide +kernel) v2990 v2991
theorem v747 : checked 9 747 = true := join 9 747 (by decide +kernel) v1494 v1495
theorem v373 : checked 8 373 = true := join 8 373 (by decide +kernel) v746 v747
theorem v186 : checked 7 186 = true := join 7 186 (by decide +kernel) v372 v373
theorem v748 : checked 9 748 = true := by decide +kernel
theorem v1498 : checked 10 1498 = true := by decide +kernel
theorem v2998 : checked 11 2998 = true := by decide +kernel
theorem v5998 : checked 12 5998 = true := by decide +kernel
theorem v11998 : checked 13 11998 = true := by decide +kernel
theorem v23998 : checked 14 23998 = true := by decide +kernel
theorem v47998 : checked 15 47998 = true := by decide +kernel
theorem v95998 : checked 16 95998 = true := by decide +kernel
theorem v191998 : checked 17 191998 = true := by decide +kernel
theorem v383998 : checked 18 383998 = true := by decide +kernel
theorem v767998 : checked 19 767998 = true := by decide +kernel
theorem v1535998 : checked 20 1535998 = true := by decide +kernel
theorem v3071998 : checked 21 3071998 = true := by decide +kernel
theorem v6143998 : checked 22 6143998 = true := by decide +kernel
theorem v12287998 : checked 23 12287998 = true := by decide +kernel
theorem v24575998 : checked 24 24575998 = true := by decide +kernel
theorem v49151998 : checked 25 49151998 = true := by decide +kernel
theorem v98303998 : checked 26 98303998 = true := by decide +kernel
theorem v196607998 : checked 27 196607998 = true := by decide +kernel
theorem v393215998 : checked 28 393215998 = true := by decide +kernel
theorem v786431998 : checked 29 786431998 = true := by decide +kernel
theorem v786431999 : checked 29 786431999 = true := by decide +kernel
theorem v393215999 : checked 28 393215999 = true := join 28 393215999 (by decide +kernel) v786431998 v786431999
theorem v196607999 : checked 27 196607999 = true := join 27 196607999 (by decide +kernel) v393215998 v393215999
theorem v98303999 : checked 26 98303999 = true := join 26 98303999 (by decide +kernel) v196607998 v196607999
theorem v49151999 : checked 25 49151999 = true := join 25 49151999 (by decide +kernel) v98303998 v98303999
theorem v24575999 : checked 24 24575999 = true := join 24 24575999 (by decide +kernel) v49151998 v49151999
theorem v12287999 : checked 23 12287999 = true := join 23 12287999 (by decide +kernel) v24575998 v24575999
theorem v6143999 : checked 22 6143999 = true := join 22 6143999 (by decide +kernel) v12287998 v12287999
theorem v3071999 : checked 21 3071999 = true := join 21 3071999 (by decide +kernel) v6143998 v6143999
theorem v1535999 : checked 20 1535999 = true := join 20 1535999 (by decide +kernel) v3071998 v3071999
theorem v767999 : checked 19 767999 = true := join 19 767999 (by decide +kernel) v1535998 v1535999
theorem v383999 : checked 18 383999 = true := join 18 383999 (by decide +kernel) v767998 v767999
theorem v191999 : checked 17 191999 = true := join 17 191999 (by decide +kernel) v383998 v383999
theorem v95999 : checked 16 95999 = true := join 16 95999 (by decide +kernel) v191998 v191999
theorem v47999 : checked 15 47999 = true := join 15 47999 (by decide +kernel) v95998 v95999
theorem v23999 : checked 14 23999 = true := join 14 23999 (by decide +kernel) v47998 v47999
theorem v11999 : checked 13 11999 = true := join 13 11999 (by decide +kernel) v23998 v23999
theorem v5999 : checked 12 5999 = true := join 12 5999 (by decide +kernel) v11998 v11999
theorem v2999 : checked 11 2999 = true := join 11 2999 (by decide +kernel) v5998 v5999
theorem v1499 : checked 10 1499 = true := join 10 1499 (by decide +kernel) v2998 v2999
theorem v749 : checked 9 749 = true := join 9 749 (by decide +kernel) v1498 v1499
theorem v374 : checked 8 374 = true := join 8 374 (by decide +kernel) v748 v749
theorem v1500 : checked 10 1500 = true := by decide +kernel
theorem v3002 : checked 11 3002 = true := by decide +kernel
theorem v6006 : checked 12 6006 = true := by decide +kernel
theorem v12014 : checked 13 12014 = true := by decide +kernel
theorem v24030 : checked 14 24030 = true := by decide +kernel
theorem v48062 : checked 15 48062 = true := by decide +kernel
theorem v96126 : checked 16 96126 = true := by decide +kernel
theorem v192254 : checked 17 192254 = true := by decide +kernel
theorem v384510 : checked 18 384510 = true := by decide +kernel
theorem v769022 : checked 19 769022 = true := by decide +kernel
theorem v1538046 : checked 20 1538046 = true := by decide +kernel
theorem v3076094 : checked 21 3076094 = true := by decide +kernel
theorem v6152190 : checked 22 6152190 = true := by decide +kernel
theorem v12304382 : checked 23 12304382 = true := by decide +kernel
theorem v24608766 : checked 24 24608766 = true := by decide +kernel
theorem v49217534 : checked 25 49217534 = true := by decide +kernel
theorem v98435070 : checked 26 98435070 = true := by decide +kernel
theorem v98435071 : checked 26 98435071 = true := by decide +kernel
theorem v49217535 : checked 25 49217535 = true := join 25 49217535 (by decide +kernel) v98435070 v98435071
theorem v24608767 : checked 24 24608767 = true := join 24 24608767 (by decide +kernel) v49217534 v49217535
theorem v12304383 : checked 23 12304383 = true := join 23 12304383 (by decide +kernel) v24608766 v24608767
theorem v6152191 : checked 22 6152191 = true := join 22 6152191 (by decide +kernel) v12304382 v12304383
theorem v3076095 : checked 21 3076095 = true := join 21 3076095 (by decide +kernel) v6152190 v6152191
theorem v1538047 : checked 20 1538047 = true := join 20 1538047 (by decide +kernel) v3076094 v3076095
theorem v769023 : checked 19 769023 = true := join 19 769023 (by decide +kernel) v1538046 v1538047
theorem v384511 : checked 18 384511 = true := join 18 384511 (by decide +kernel) v769022 v769023
theorem v192255 : checked 17 192255 = true := join 17 192255 (by decide +kernel) v384510 v384511
theorem v96127 : checked 16 96127 = true := join 16 96127 (by decide +kernel) v192254 v192255
theorem v48063 : checked 15 48063 = true := join 15 48063 (by decide +kernel) v96126 v96127
theorem v24031 : checked 14 24031 = true := join 14 24031 (by decide +kernel) v48062 v48063
theorem v12015 : checked 13 12015 = true := join 13 12015 (by decide +kernel) v24030 v24031
theorem v6007 : checked 12 6007 = true := join 12 6007 (by decide +kernel) v12014 v12015
theorem v3003 : checked 11 3003 = true := join 11 3003 (by decide +kernel) v6006 v6007
theorem v1501 : checked 10 1501 = true := join 10 1501 (by decide +kernel) v3002 v3003
theorem v750 : checked 9 750 = true := join 9 750 (by decide +kernel) v1500 v1501
theorem v3004 : checked 11 3004 = true := by decide +kernel
theorem v6010 : checked 12 6010 = true := by decide +kernel
theorem v12022 : checked 13 12022 = true := by decide +kernel
theorem v24046 : checked 14 24046 = true := by decide +kernel
theorem v48094 : checked 15 48094 = true := by decide +kernel
theorem v96190 : checked 16 96190 = true := by decide +kernel
theorem v192382 : checked 17 192382 = true := by decide +kernel
theorem v384766 : checked 18 384766 = true := by decide +kernel
theorem v769534 : checked 19 769534 = true := by decide +kernel
theorem v1539070 : checked 20 1539070 = true := by decide +kernel
theorem v3078142 : checked 21 3078142 = true := by decide +kernel
theorem v6156286 : checked 22 6156286 = true := by decide +kernel
theorem v12312574 : checked 23 12312574 = true := by decide +kernel
theorem v24625150 : checked 24 24625150 = true := by decide +kernel
theorem v49250302 : checked 25 49250302 = true := by decide +kernel
theorem v98500606 : checked 26 98500606 = true := by decide +kernel
theorem v197001214 : checked 27 197001214 = true := by decide +kernel
theorem v394002430 : checked 28 394002430 = true := by decide +kernel
theorem v788004862 : checked 29 788004862 = true := by decide +kernel
theorem v1576009726 : checked 30 1576009726 = true := by decide +kernel
theorem v3152019454 : checked 31 3152019454 = true := by decide +kernel
theorem v6304038910 : checked 32 6304038910 = true := by decide +kernel
theorem v6304038911 : checked 32 6304038911 = true := by decide +kernel
theorem v3152019455 : checked 31 3152019455 = true := join 31 3152019455 (by decide +kernel) v6304038910 v6304038911
theorem v1576009727 : checked 30 1576009727 = true := join 30 1576009727 (by decide +kernel) v3152019454 v3152019455
theorem v788004863 : checked 29 788004863 = true := join 29 788004863 (by decide +kernel) v1576009726 v1576009727
theorem v394002431 : checked 28 394002431 = true := join 28 394002431 (by decide +kernel) v788004862 v788004863
theorem v197001215 : checked 27 197001215 = true := join 27 197001215 (by decide +kernel) v394002430 v394002431
theorem v98500607 : checked 26 98500607 = true := join 26 98500607 (by decide +kernel) v197001214 v197001215
theorem v49250303 : checked 25 49250303 = true := join 25 49250303 (by decide +kernel) v98500606 v98500607
theorem v24625151 : checked 24 24625151 = true := join 24 24625151 (by decide +kernel) v49250302 v49250303
theorem v12312575 : checked 23 12312575 = true := join 23 12312575 (by decide +kernel) v24625150 v24625151
theorem v6156287 : checked 22 6156287 = true := join 22 6156287 (by decide +kernel) v12312574 v12312575
theorem v3078143 : checked 21 3078143 = true := join 21 3078143 (by decide +kernel) v6156286 v6156287
theorem v1539071 : checked 20 1539071 = true := join 20 1539071 (by decide +kernel) v3078142 v3078143
theorem v769535 : checked 19 769535 = true := join 19 769535 (by decide +kernel) v1539070 v1539071
theorem v384767 : checked 18 384767 = true := join 18 384767 (by decide +kernel) v769534 v769535
theorem v192383 : checked 17 192383 = true := join 17 192383 (by decide +kernel) v384766 v384767
theorem v96191 : checked 16 96191 = true := join 16 96191 (by decide +kernel) v192382 v192383
theorem v48095 : checked 15 48095 = true := join 15 48095 (by decide +kernel) v96190 v96191
theorem v24047 : checked 14 24047 = true := join 14 24047 (by decide +kernel) v48094 v48095
theorem v12023 : checked 13 12023 = true := join 13 12023 (by decide +kernel) v24046 v24047
theorem v6011 : checked 12 6011 = true := join 12 6011 (by decide +kernel) v12022 v12023
theorem v3005 : checked 11 3005 = true := join 11 3005 (by decide +kernel) v6010 v6011
theorem v1502 : checked 10 1502 = true := join 10 1502 (by decide +kernel) v3004 v3005
theorem v6012 : checked 12 6012 = true := by decide +kernel
theorem v12026 : checked 13 12026 = true := by decide +kernel
theorem v24054 : checked 14 24054 = true := by decide +kernel
theorem v48110 : checked 15 48110 = true := by decide +kernel
theorem v96222 : checked 16 96222 = true := by decide +kernel
theorem v192446 : checked 17 192446 = true := by decide +kernel
theorem v384894 : checked 18 384894 = true := by decide +kernel
theorem v769790 : checked 19 769790 = true := by decide +kernel
theorem v1539582 : checked 20 1539582 = true := by decide +kernel
theorem v3079166 : checked 21 3079166 = true := by decide +kernel
theorem v6158334 : checked 22 6158334 = true := by decide +kernel
theorem v12316670 : checked 23 12316670 = true := by decide +kernel
theorem v24633342 : checked 24 24633342 = true := by decide +kernel
theorem v49266686 : checked 25 49266686 = true := by decide +kernel
theorem v98533374 : checked 26 98533374 = true := by decide +kernel
theorem v197066750 : checked 27 197066750 = true := by decide +kernel
theorem v394133502 : checked 28 394133502 = true := by decide +kernel
theorem v788267006 : checked 29 788267006 = true := by decide +kernel
theorem v788267007 : checked 29 788267007 = true := by decide +kernel
theorem v394133503 : checked 28 394133503 = true := join 28 394133503 (by decide +kernel) v788267006 v788267007
theorem v197066751 : checked 27 197066751 = true := join 27 197066751 (by decide +kernel) v394133502 v394133503
theorem v98533375 : checked 26 98533375 = true := join 26 98533375 (by decide +kernel) v197066750 v197066751
theorem v49266687 : checked 25 49266687 = true := join 25 49266687 (by decide +kernel) v98533374 v98533375
theorem v24633343 : checked 24 24633343 = true := join 24 24633343 (by decide +kernel) v49266686 v49266687
theorem v12316671 : checked 23 12316671 = true := join 23 12316671 (by decide +kernel) v24633342 v24633343
theorem v6158335 : checked 22 6158335 = true := join 22 6158335 (by decide +kernel) v12316670 v12316671
theorem v3079167 : checked 21 3079167 = true := join 21 3079167 (by decide +kernel) v6158334 v6158335
theorem v1539583 : checked 20 1539583 = true := join 20 1539583 (by decide +kernel) v3079166 v3079167
theorem v769791 : checked 19 769791 = true := join 19 769791 (by decide +kernel) v1539582 v1539583
theorem v384895 : checked 18 384895 = true := join 18 384895 (by decide +kernel) v769790 v769791
theorem v192447 : checked 17 192447 = true := join 17 192447 (by decide +kernel) v384894 v384895
theorem v96223 : checked 16 96223 = true := join 16 96223 (by decide +kernel) v192446 v192447
theorem v48111 : checked 15 48111 = true := join 15 48111 (by decide +kernel) v96222 v96223
theorem v24055 : checked 14 24055 = true := join 14 24055 (by decide +kernel) v48110 v48111
theorem v12027 : checked 13 12027 = true := join 13 12027 (by decide +kernel) v24054 v24055
theorem v6013 : checked 12 6013 = true := join 12 6013 (by decide +kernel) v12026 v12027
theorem v3006 : checked 11 3006 = true := join 11 3006 (by decide +kernel) v6012 v6013
theorem v12028 : checked 13 12028 = true := by decide +kernel
theorem v24058 : checked 14 24058 = true := by decide +kernel
theorem v48118 : checked 15 48118 = true := by decide +kernel
theorem v96238 : checked 16 96238 = true := by decide +kernel
theorem v192478 : checked 17 192478 = true := by decide +kernel
theorem v384958 : checked 18 384958 = true := by decide +kernel
theorem v769918 : checked 19 769918 = true := by decide +kernel
theorem v1539838 : checked 20 1539838 = true := by decide +kernel
theorem v3079678 : checked 21 3079678 = true := by decide +kernel
theorem v6159358 : checked 22 6159358 = true := by decide +kernel
theorem v12318718 : checked 23 12318718 = true := by decide +kernel
theorem v24637438 : checked 24 24637438 = true := by decide +kernel
theorem v49274878 : checked 25 49274878 = true := by decide +kernel
theorem v98549758 : checked 26 98549758 = true := by decide +kernel
theorem v197099518 : checked 27 197099518 = true := by decide +kernel
theorem v394199038 : checked 28 394199038 = true := by decide +kernel
theorem v394199039 : checked 28 394199039 = true := by decide +kernel
theorem v197099519 : checked 27 197099519 = true := join 27 197099519 (by decide +kernel) v394199038 v394199039
theorem v98549759 : checked 26 98549759 = true := join 26 98549759 (by decide +kernel) v197099518 v197099519
theorem v49274879 : checked 25 49274879 = true := join 25 49274879 (by decide +kernel) v98549758 v98549759
theorem v24637439 : checked 24 24637439 = true := join 24 24637439 (by decide +kernel) v49274878 v49274879
theorem v12318719 : checked 23 12318719 = true := join 23 12318719 (by decide +kernel) v24637438 v24637439
theorem v6159359 : checked 22 6159359 = true := join 22 6159359 (by decide +kernel) v12318718 v12318719
theorem v3079679 : checked 21 3079679 = true := join 21 3079679 (by decide +kernel) v6159358 v6159359
theorem v1539839 : checked 20 1539839 = true := join 20 1539839 (by decide +kernel) v3079678 v3079679
theorem v769919 : checked 19 769919 = true := join 19 769919 (by decide +kernel) v1539838 v1539839
theorem v384959 : checked 18 384959 = true := join 18 384959 (by decide +kernel) v769918 v769919
theorem v192479 : checked 17 192479 = true := join 17 192479 (by decide +kernel) v384958 v384959
theorem v96239 : checked 16 96239 = true := join 16 96239 (by decide +kernel) v192478 v192479
theorem v48119 : checked 15 48119 = true := join 15 48119 (by decide +kernel) v96238 v96239
theorem v24059 : checked 14 24059 = true := join 14 24059 (by decide +kernel) v48118 v48119
theorem v12029 : checked 13 12029 = true := join 13 12029 (by decide +kernel) v24058 v24059
theorem v6014 : checked 12 6014 = true := join 12 6014 (by decide +kernel) v12028 v12029
theorem v24060 : checked 14 24060 = true := by decide +kernel
theorem v48122 : checked 15 48122 = true := by decide +kernel
theorem v96246 : checked 16 96246 = true := by decide +kernel
theorem v192494 : checked 17 192494 = true := by decide +kernel
theorem v384990 : checked 18 384990 = true := by decide +kernel
theorem v769982 : checked 19 769982 = true := by decide +kernel
theorem v1539966 : checked 20 1539966 = true := by decide +kernel
theorem v3079934 : checked 21 3079934 = true := by decide +kernel
theorem v6159870 : checked 22 6159870 = true := by decide +kernel
theorem v12319742 : checked 23 12319742 = true := by decide +kernel
theorem v24639486 : checked 24 24639486 = true := by decide +kernel
theorem v49278974 : checked 25 49278974 = true := by decide +kernel
theorem v98557950 : checked 26 98557950 = true := by decide +kernel
theorem v197115902 : checked 27 197115902 = true := by decide +kernel
theorem v394231806 : checked 28 394231806 = true := by decide +kernel
theorem v788463614 : checked 29 788463614 = true := by decide +kernel
theorem v1576927230 : checked 30 1576927230 = true := by decide +kernel
theorem v1576927231 : checked 30 1576927231 = true := by decide +kernel
theorem v788463615 : checked 29 788463615 = true := join 29 788463615 (by decide +kernel) v1576927230 v1576927231
theorem v394231807 : checked 28 394231807 = true := join 28 394231807 (by decide +kernel) v788463614 v788463615
theorem v197115903 : checked 27 197115903 = true := join 27 197115903 (by decide +kernel) v394231806 v394231807
theorem v98557951 : checked 26 98557951 = true := join 26 98557951 (by decide +kernel) v197115902 v197115903
theorem v49278975 : checked 25 49278975 = true := join 25 49278975 (by decide +kernel) v98557950 v98557951
theorem v24639487 : checked 24 24639487 = true := join 24 24639487 (by decide +kernel) v49278974 v49278975
theorem v12319743 : checked 23 12319743 = true := join 23 12319743 (by decide +kernel) v24639486 v24639487
theorem v6159871 : checked 22 6159871 = true := join 22 6159871 (by decide +kernel) v12319742 v12319743
theorem v3079935 : checked 21 3079935 = true := join 21 3079935 (by decide +kernel) v6159870 v6159871
theorem v1539967 : checked 20 1539967 = true := join 20 1539967 (by decide +kernel) v3079934 v3079935
theorem v769983 : checked 19 769983 = true := join 19 769983 (by decide +kernel) v1539966 v1539967
theorem v384991 : checked 18 384991 = true := join 18 384991 (by decide +kernel) v769982 v769983
theorem v192495 : checked 17 192495 = true := join 17 192495 (by decide +kernel) v384990 v384991
theorem v96247 : checked 16 96247 = true := join 16 96247 (by decide +kernel) v192494 v192495
theorem v48123 : checked 15 48123 = true := join 15 48123 (by decide +kernel) v96246 v96247
theorem v24061 : checked 14 24061 = true := join 14 24061 (by decide +kernel) v48122 v48123
theorem v12030 : checked 13 12030 = true := join 13 12030 (by decide +kernel) v24060 v24061
theorem v48124 : checked 15 48124 = true := by decide +kernel
theorem v96250 : checked 16 96250 = true := by decide +kernel
theorem v192502 : checked 17 192502 = true := by decide +kernel
theorem v385006 : checked 18 385006 = true := by decide +kernel
theorem v770014 : checked 19 770014 = true := by decide +kernel
theorem v1540030 : checked 20 1540030 = true := by decide +kernel
theorem v3080062 : checked 21 3080062 = true := by decide +kernel
theorem v6160126 : checked 22 6160126 = true := by decide +kernel
theorem v12320254 : checked 23 12320254 = true := by decide +kernel
theorem v24640510 : checked 24 24640510 = true := by decide +kernel
theorem v49281022 : checked 25 49281022 = true := by decide +kernel
theorem v98562046 : checked 26 98562046 = true := by decide +kernel
theorem v197124094 : checked 27 197124094 = true := by decide +kernel
theorem v394248190 : checked 28 394248190 = true := by decide +kernel
theorem v788496382 : checked 29 788496382 = true := by decide +kernel
theorem v788496383 : checked 29 788496383 = true := by decide +kernel
theorem v394248191 : checked 28 394248191 = true := join 28 394248191 (by decide +kernel) v788496382 v788496383
theorem v197124095 : checked 27 197124095 = true := join 27 197124095 (by decide +kernel) v394248190 v394248191
theorem v98562047 : checked 26 98562047 = true := join 26 98562047 (by decide +kernel) v197124094 v197124095
theorem v49281023 : checked 25 49281023 = true := join 25 49281023 (by decide +kernel) v98562046 v98562047
theorem v24640511 : checked 24 24640511 = true := join 24 24640511 (by decide +kernel) v49281022 v49281023
theorem v12320255 : checked 23 12320255 = true := join 23 12320255 (by decide +kernel) v24640510 v24640511
theorem v6160127 : checked 22 6160127 = true := join 22 6160127 (by decide +kernel) v12320254 v12320255
theorem v3080063 : checked 21 3080063 = true := join 21 3080063 (by decide +kernel) v6160126 v6160127
theorem v1540031 : checked 20 1540031 = true := join 20 1540031 (by decide +kernel) v3080062 v3080063
theorem v770015 : checked 19 770015 = true := join 19 770015 (by decide +kernel) v1540030 v1540031
theorem v385007 : checked 18 385007 = true := join 18 385007 (by decide +kernel) v770014 v770015
theorem v192503 : checked 17 192503 = true := join 17 192503 (by decide +kernel) v385006 v385007
theorem v96251 : checked 16 96251 = true := join 16 96251 (by decide +kernel) v192502 v192503
theorem v48125 : checked 15 48125 = true := join 15 48125 (by decide +kernel) v96250 v96251
theorem v24062 : checked 14 24062 = true := join 14 24062 (by decide +kernel) v48124 v48125
theorem v96252 : checked 16 96252 = true := by decide +kernel
theorem v192506 : checked 17 192506 = true := by decide +kernel
theorem v385014 : checked 18 385014 = true := by decide +kernel
theorem v770030 : checked 19 770030 = true := by decide +kernel
theorem v1540062 : checked 20 1540062 = true := by decide +kernel
theorem v3080126 : checked 21 3080126 = true := by decide +kernel
theorem v6160254 : checked 22 6160254 = true := by decide +kernel
theorem v12320510 : checked 23 12320510 = true := by decide +kernel
theorem v24641022 : checked 24 24641022 = true := by decide +kernel
theorem v49282046 : checked 25 49282046 = true := by decide +kernel
theorem v98564094 : checked 26 98564094 = true := by decide +kernel
theorem v197128190 : checked 27 197128190 = true := by decide +kernel
theorem v197128191 : checked 27 197128191 = true := by decide +kernel
theorem v98564095 : checked 26 98564095 = true := join 26 98564095 (by decide +kernel) v197128190 v197128191
theorem v49282047 : checked 25 49282047 = true := join 25 49282047 (by decide +kernel) v98564094 v98564095
theorem v24641023 : checked 24 24641023 = true := join 24 24641023 (by decide +kernel) v49282046 v49282047
theorem v12320511 : checked 23 12320511 = true := join 23 12320511 (by decide +kernel) v24641022 v24641023
theorem v6160255 : checked 22 6160255 = true := join 22 6160255 (by decide +kernel) v12320510 v12320511
theorem v3080127 : checked 21 3080127 = true := join 21 3080127 (by decide +kernel) v6160254 v6160255
theorem v1540063 : checked 20 1540063 = true := join 20 1540063 (by decide +kernel) v3080126 v3080127
theorem v770031 : checked 19 770031 = true := join 19 770031 (by decide +kernel) v1540062 v1540063
theorem v385015 : checked 18 385015 = true := join 18 385015 (by decide +kernel) v770030 v770031
theorem v192507 : checked 17 192507 = true := join 17 192507 (by decide +kernel) v385014 v385015
theorem v96253 : checked 16 96253 = true := join 16 96253 (by decide +kernel) v192506 v192507
theorem v48126 : checked 15 48126 = true := join 15 48126 (by decide +kernel) v96252 v96253
theorem v192508 : checked 17 192508 = true := by decide +kernel
theorem v385018 : checked 18 385018 = true := by decide +kernel
theorem v770038 : checked 19 770038 = true := by decide +kernel
theorem v1540078 : checked 20 1540078 = true := by decide +kernel
theorem v3080158 : checked 21 3080158 = true := by decide +kernel
theorem v6160318 : checked 22 6160318 = true := by decide +kernel
theorem v12320638 : checked 23 12320638 = true := by decide +kernel
theorem v24641278 : checked 24 24641278 = true := by decide +kernel
theorem v49282558 : checked 25 49282558 = true := by decide +kernel
theorem v98565118 : checked 26 98565118 = true := by decide +kernel
theorem v197130238 : checked 27 197130238 = true := by decide +kernel
theorem v394260478 : checked 28 394260478 = true := by decide +kernel
theorem v788520958 : checked 29 788520958 = true := by decide +kernel
theorem v1577041918 : checked 30 1577041918 = true := by decide +kernel
theorem v3154083838 : checked 31 3154083838 = true := by decide +kernel
theorem v6308167678 : checked 32 6308167678 = true := by decide +kernel
theorem v6308167679 : checked 32 6308167679 = true := by decide +kernel
theorem v3154083839 : checked 31 3154083839 = true := join 31 3154083839 (by decide +kernel) v6308167678 v6308167679
theorem v1577041919 : checked 30 1577041919 = true := join 30 1577041919 (by decide +kernel) v3154083838 v3154083839
theorem v788520959 : checked 29 788520959 = true := join 29 788520959 (by decide +kernel) v1577041918 v1577041919
theorem v394260479 : checked 28 394260479 = true := join 28 394260479 (by decide +kernel) v788520958 v788520959
theorem v197130239 : checked 27 197130239 = true := join 27 197130239 (by decide +kernel) v394260478 v394260479
theorem v98565119 : checked 26 98565119 = true := join 26 98565119 (by decide +kernel) v197130238 v197130239
theorem v49282559 : checked 25 49282559 = true := join 25 49282559 (by decide +kernel) v98565118 v98565119
theorem v24641279 : checked 24 24641279 = true := join 24 24641279 (by decide +kernel) v49282558 v49282559
theorem v12320639 : checked 23 12320639 = true := join 23 12320639 (by decide +kernel) v24641278 v24641279
theorem v6160319 : checked 22 6160319 = true := join 22 6160319 (by decide +kernel) v12320638 v12320639
theorem v3080159 : checked 21 3080159 = true := join 21 3080159 (by decide +kernel) v6160318 v6160319
theorem v1540079 : checked 20 1540079 = true := join 20 1540079 (by decide +kernel) v3080158 v3080159
theorem v770039 : checked 19 770039 = true := join 19 770039 (by decide +kernel) v1540078 v1540079
theorem v385019 : checked 18 385019 = true := join 18 385019 (by decide +kernel) v770038 v770039
theorem v192509 : checked 17 192509 = true := join 17 192509 (by decide +kernel) v385018 v385019
theorem v96254 : checked 16 96254 = true := join 16 96254 (by decide +kernel) v192508 v192509

end Erdos789
