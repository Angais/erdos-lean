import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v48 : checked 5 48 = true := by decide +kernel
theorem v98 : checked 6 98 = true := by decide +kernel
theorem v198 : checked 7 198 = true := by decide +kernel
theorem v398 : checked 8 398 = true := by decide +kernel
theorem v798 : checked 9 798 = true := by decide +kernel
theorem v1598 : checked 10 1598 = true := by decide +kernel
theorem v3198 : checked 11 3198 = true := by decide +kernel
theorem v6398 : checked 12 6398 = true := by decide +kernel
theorem v12798 : checked 13 12798 = true := by decide +kernel
theorem v25598 : checked 14 25598 = true := by decide +kernel
theorem v51198 : checked 15 51198 = true := by decide +kernel
theorem v102398 : checked 16 102398 = true := by decide +kernel
theorem v204798 : checked 17 204798 = true := by decide +kernel
theorem v409598 : checked 18 409598 = true := by decide +kernel
theorem v819198 : checked 19 819198 = true := by decide +kernel
theorem v1638398 : checked 20 1638398 = true := by decide +kernel
theorem v3276798 : checked 21 3276798 = true := by decide +kernel
theorem v6553598 : checked 22 6553598 = true := by decide +kernel
theorem v13107198 : checked 23 13107198 = true := by decide +kernel
theorem v26214398 : checked 24 26214398 = true := by decide +kernel
theorem v52428798 : checked 25 52428798 = true := by decide +kernel
theorem v104857598 : checked 26 104857598 = true := by decide +kernel
theorem v209715198 : checked 27 209715198 = true := by decide +kernel
theorem v419430398 : checked 28 419430398 = true := by decide +kernel
theorem v838860798 : checked 29 838860798 = true := by decide +kernel
theorem v838860799 : checked 29 838860799 = true := by decide +kernel
theorem v419430399 : checked 28 419430399 = true := join 28 419430399 (by decide +kernel) v838860798 v838860799
theorem v209715199 : checked 27 209715199 = true := join 27 209715199 (by decide +kernel) v419430398 v419430399
theorem v104857599 : checked 26 104857599 = true := join 26 104857599 (by decide +kernel) v209715198 v209715199
theorem v52428799 : checked 25 52428799 = true := join 25 52428799 (by decide +kernel) v104857598 v104857599
theorem v26214399 : checked 24 26214399 = true := join 24 26214399 (by decide +kernel) v52428798 v52428799
theorem v13107199 : checked 23 13107199 = true := join 23 13107199 (by decide +kernel) v26214398 v26214399
theorem v6553599 : checked 22 6553599 = true := join 22 6553599 (by decide +kernel) v13107198 v13107199
theorem v3276799 : checked 21 3276799 = true := join 21 3276799 (by decide +kernel) v6553598 v6553599
theorem v1638399 : checked 20 1638399 = true := join 20 1638399 (by decide +kernel) v3276798 v3276799
theorem v819199 : checked 19 819199 = true := join 19 819199 (by decide +kernel) v1638398 v1638399
theorem v409599 : checked 18 409599 = true := join 18 409599 (by decide +kernel) v819198 v819199
theorem v204799 : checked 17 204799 = true := join 17 204799 (by decide +kernel) v409598 v409599
theorem v102399 : checked 16 102399 = true := join 16 102399 (by decide +kernel) v204798 v204799
theorem v51199 : checked 15 51199 = true := join 15 51199 (by decide +kernel) v102398 v102399
theorem v25599 : checked 14 25599 = true := join 14 25599 (by decide +kernel) v51198 v51199
theorem v12799 : checked 13 12799 = true := join 13 12799 (by decide +kernel) v25598 v25599
theorem v6399 : checked 12 6399 = true := join 12 6399 (by decide +kernel) v12798 v12799
theorem v3199 : checked 11 3199 = true := join 11 3199 (by decide +kernel) v6398 v6399
theorem v1599 : checked 10 1599 = true := join 10 1599 (by decide +kernel) v3198 v3199
theorem v799 : checked 9 799 = true := join 9 799 (by decide +kernel) v1598 v1599
theorem v399 : checked 8 399 = true := join 8 399 (by decide +kernel) v798 v799
theorem v199 : checked 7 199 = true := join 7 199 (by decide +kernel) v398 v399
theorem v99 : checked 6 99 = true := join 6 99 (by decide +kernel) v198 v199
theorem v49 : checked 5 49 = true := join 5 49 (by decide +kernel) v98 v99
theorem v24 : checked 4 24 = true := join 4 24 (by decide +kernel) v48 v49
theorem v100 : checked 6 100 = true := by decide +kernel
theorem v202 : checked 7 202 = true := by decide +kernel
theorem v406 : checked 8 406 = true := by decide +kernel
theorem v814 : checked 9 814 = true := by decide +kernel
theorem v1630 : checked 10 1630 = true := by decide +kernel
theorem v3262 : checked 11 3262 = true := by decide +kernel
theorem v6526 : checked 12 6526 = true := by decide +kernel
theorem v13054 : checked 13 13054 = true := by decide +kernel
theorem v26110 : checked 14 26110 = true := by decide +kernel
theorem v52222 : checked 15 52222 = true := by decide +kernel
theorem v104446 : checked 16 104446 = true := by decide +kernel
theorem v208894 : checked 17 208894 = true := by decide +kernel
theorem v417790 : checked 18 417790 = true := by decide +kernel
theorem v835582 : checked 19 835582 = true := by decide +kernel
theorem v1671166 : checked 20 1671166 = true := by decide +kernel
theorem v3342334 : checked 21 3342334 = true := by decide +kernel
theorem v6684670 : checked 22 6684670 = true := by decide +kernel
theorem v13369342 : checked 23 13369342 = true := by decide +kernel
theorem v26738686 : checked 24 26738686 = true := by decide +kernel
theorem v53477374 : checked 25 53477374 = true := by decide +kernel
theorem v106954750 : checked 26 106954750 = true := by decide +kernel
theorem v213909502 : checked 27 213909502 = true := by decide +kernel
theorem v427819006 : checked 28 427819006 = true := by decide +kernel
theorem v427819007 : checked 28 427819007 = true := by decide +kernel
theorem v213909503 : checked 27 213909503 = true := join 27 213909503 (by decide +kernel) v427819006 v427819007
theorem v106954751 : checked 26 106954751 = true := join 26 106954751 (by decide +kernel) v213909502 v213909503
theorem v53477375 : checked 25 53477375 = true := join 25 53477375 (by decide +kernel) v106954750 v106954751
theorem v26738687 : checked 24 26738687 = true := join 24 26738687 (by decide +kernel) v53477374 v53477375
theorem v13369343 : checked 23 13369343 = true := join 23 13369343 (by decide +kernel) v26738686 v26738687
theorem v6684671 : checked 22 6684671 = true := join 22 6684671 (by decide +kernel) v13369342 v13369343
theorem v3342335 : checked 21 3342335 = true := join 21 3342335 (by decide +kernel) v6684670 v6684671
theorem v1671167 : checked 20 1671167 = true := join 20 1671167 (by decide +kernel) v3342334 v3342335
theorem v835583 : checked 19 835583 = true := join 19 835583 (by decide +kernel) v1671166 v1671167
theorem v417791 : checked 18 417791 = true := join 18 417791 (by decide +kernel) v835582 v835583
theorem v208895 : checked 17 208895 = true := join 17 208895 (by decide +kernel) v417790 v417791
theorem v104447 : checked 16 104447 = true := join 16 104447 (by decide +kernel) v208894 v208895
theorem v52223 : checked 15 52223 = true := join 15 52223 (by decide +kernel) v104446 v104447
theorem v26111 : checked 14 26111 = true := join 14 26111 (by decide +kernel) v52222 v52223
theorem v13055 : checked 13 13055 = true := join 13 13055 (by decide +kernel) v26110 v26111
theorem v6527 : checked 12 6527 = true := join 12 6527 (by decide +kernel) v13054 v13055
theorem v3263 : checked 11 3263 = true := join 11 3263 (by decide +kernel) v6526 v6527
theorem v1631 : checked 10 1631 = true := join 10 1631 (by decide +kernel) v3262 v3263
theorem v815 : checked 9 815 = true := join 9 815 (by decide +kernel) v1630 v1631
theorem v407 : checked 8 407 = true := join 8 407 (by decide +kernel) v814 v815
theorem v203 : checked 7 203 = true := join 7 203 (by decide +kernel) v406 v407
theorem v101 : checked 6 101 = true := join 6 101 (by decide +kernel) v202 v203
theorem v50 : checked 5 50 = true := join 5 50 (by decide +kernel) v100 v101
theorem v204 : checked 7 204 = true := by decide +kernel
theorem v410 : checked 8 410 = true := by decide +kernel
theorem v822 : checked 9 822 = true := by decide +kernel
theorem v1646 : checked 10 1646 = true := by decide +kernel
theorem v3294 : checked 11 3294 = true := by decide +kernel
theorem v6590 : checked 12 6590 = true := by decide +kernel
theorem v13182 : checked 13 13182 = true := by decide +kernel
theorem v26366 : checked 14 26366 = true := by decide +kernel
theorem v52734 : checked 15 52734 = true := by decide +kernel
theorem v105470 : checked 16 105470 = true := by decide +kernel
theorem v210942 : checked 17 210942 = true := by decide +kernel
theorem v421886 : checked 18 421886 = true := by decide +kernel
theorem v843774 : checked 19 843774 = true := by decide +kernel
theorem v1687550 : checked 20 1687550 = true := by decide +kernel
theorem v3375102 : checked 21 3375102 = true := by decide +kernel
theorem v6750206 : checked 22 6750206 = true := by decide +kernel
theorem v13500414 : checked 23 13500414 = true := by decide +kernel
theorem v27000830 : checked 24 27000830 = true := by decide +kernel
theorem v54001662 : checked 25 54001662 = true := by decide +kernel
theorem v54001663 : checked 25 54001663 = true := by decide +kernel
theorem v27000831 : checked 24 27000831 = true := join 24 27000831 (by decide +kernel) v54001662 v54001663
theorem v13500415 : checked 23 13500415 = true := join 23 13500415 (by decide +kernel) v27000830 v27000831
theorem v6750207 : checked 22 6750207 = true := join 22 6750207 (by decide +kernel) v13500414 v13500415
theorem v3375103 : checked 21 3375103 = true := join 21 3375103 (by decide +kernel) v6750206 v6750207
theorem v1687551 : checked 20 1687551 = true := join 20 1687551 (by decide +kernel) v3375102 v3375103
theorem v843775 : checked 19 843775 = true := join 19 843775 (by decide +kernel) v1687550 v1687551
theorem v421887 : checked 18 421887 = true := join 18 421887 (by decide +kernel) v843774 v843775
theorem v210943 : checked 17 210943 = true := join 17 210943 (by decide +kernel) v421886 v421887
theorem v105471 : checked 16 105471 = true := join 16 105471 (by decide +kernel) v210942 v210943
theorem v52735 : checked 15 52735 = true := join 15 52735 (by decide +kernel) v105470 v105471
theorem v26367 : checked 14 26367 = true := join 14 26367 (by decide +kernel) v52734 v52735
theorem v13183 : checked 13 13183 = true := join 13 13183 (by decide +kernel) v26366 v26367
theorem v6591 : checked 12 6591 = true := join 12 6591 (by decide +kernel) v13182 v13183
theorem v3295 : checked 11 3295 = true := join 11 3295 (by decide +kernel) v6590 v6591
theorem v1647 : checked 10 1647 = true := join 10 1647 (by decide +kernel) v3294 v3295
theorem v823 : checked 9 823 = true := join 9 823 (by decide +kernel) v1646 v1647
theorem v411 : checked 8 411 = true := join 8 411 (by decide +kernel) v822 v823
theorem v205 : checked 7 205 = true := join 7 205 (by decide +kernel) v410 v411
theorem v102 : checked 6 102 = true := join 6 102 (by decide +kernel) v204 v205
theorem v412 : checked 8 412 = true := by decide +kernel
theorem v826 : checked 9 826 = true := by decide +kernel
theorem v1654 : checked 10 1654 = true := by decide +kernel
theorem v3310 : checked 11 3310 = true := by decide +kernel
theorem v6622 : checked 12 6622 = true := by decide +kernel
theorem v13246 : checked 13 13246 = true := by decide +kernel
theorem v26494 : checked 14 26494 = true := by decide +kernel
theorem v52990 : checked 15 52990 = true := by decide +kernel
theorem v105982 : checked 16 105982 = true := by decide +kernel
theorem v211966 : checked 17 211966 = true := by decide +kernel
theorem v423934 : checked 18 423934 = true := by decide +kernel
theorem v847870 : checked 19 847870 = true := by decide +kernel
theorem v1695742 : checked 20 1695742 = true := by decide +kernel
theorem v3391486 : checked 21 3391486 = true := by decide +kernel
theorem v6782974 : checked 22 6782974 = true := by decide +kernel
theorem v13565950 : checked 23 13565950 = true := by decide +kernel
theorem v27131902 : checked 24 27131902 = true := by decide +kernel
theorem v54263806 : checked 25 54263806 = true := by decide +kernel
theorem v108527614 : checked 26 108527614 = true := by decide +kernel
theorem v217055230 : checked 27 217055230 = true := by decide +kernel
theorem v217055231 : checked 27 217055231 = true := by decide +kernel
theorem v108527615 : checked 26 108527615 = true := join 26 108527615 (by decide +kernel) v217055230 v217055231
theorem v54263807 : checked 25 54263807 = true := join 25 54263807 (by decide +kernel) v108527614 v108527615
theorem v27131903 : checked 24 27131903 = true := join 24 27131903 (by decide +kernel) v54263806 v54263807
theorem v13565951 : checked 23 13565951 = true := join 23 13565951 (by decide +kernel) v27131902 v27131903
theorem v6782975 : checked 22 6782975 = true := join 22 6782975 (by decide +kernel) v13565950 v13565951
theorem v3391487 : checked 21 3391487 = true := join 21 3391487 (by decide +kernel) v6782974 v6782975
theorem v1695743 : checked 20 1695743 = true := join 20 1695743 (by decide +kernel) v3391486 v3391487
theorem v847871 : checked 19 847871 = true := join 19 847871 (by decide +kernel) v1695742 v1695743
theorem v423935 : checked 18 423935 = true := join 18 423935 (by decide +kernel) v847870 v847871
theorem v211967 : checked 17 211967 = true := join 17 211967 (by decide +kernel) v423934 v423935
theorem v105983 : checked 16 105983 = true := join 16 105983 (by decide +kernel) v211966 v211967
theorem v52991 : checked 15 52991 = true := join 15 52991 (by decide +kernel) v105982 v105983
theorem v26495 : checked 14 26495 = true := join 14 26495 (by decide +kernel) v52990 v52991
theorem v13247 : checked 13 13247 = true := join 13 13247 (by decide +kernel) v26494 v26495
theorem v6623 : checked 12 6623 = true := join 12 6623 (by decide +kernel) v13246 v13247
theorem v3311 : checked 11 3311 = true := join 11 3311 (by decide +kernel) v6622 v6623
theorem v1655 : checked 10 1655 = true := join 10 1655 (by decide +kernel) v3310 v3311
theorem v827 : checked 9 827 = true := join 9 827 (by decide +kernel) v1654 v1655
theorem v413 : checked 8 413 = true := join 8 413 (by decide +kernel) v826 v827
theorem v206 : checked 7 206 = true := join 7 206 (by decide +kernel) v412 v413
theorem v828 : checked 9 828 = true := by decide +kernel
theorem v1658 : checked 10 1658 = true := by decide +kernel
theorem v3318 : checked 11 3318 = true := by decide +kernel
theorem v6638 : checked 12 6638 = true := by decide +kernel
theorem v13278 : checked 13 13278 = true := by decide +kernel
theorem v26558 : checked 14 26558 = true := by decide +kernel
theorem v53118 : checked 15 53118 = true := by decide +kernel
theorem v106238 : checked 16 106238 = true := by decide +kernel
theorem v212478 : checked 17 212478 = true := by decide +kernel
theorem v424958 : checked 18 424958 = true := by decide +kernel
theorem v849918 : checked 19 849918 = true := by decide +kernel
theorem v1699838 : checked 20 1699838 = true := by decide +kernel
theorem v3399678 : checked 21 3399678 = true := by decide +kernel
theorem v6799358 : checked 22 6799358 = true := by decide +kernel
theorem v6799359 : checked 22 6799359 = true := by decide +kernel
theorem v3399679 : checked 21 3399679 = true := join 21 3399679 (by decide +kernel) v6799358 v6799359
theorem v1699839 : checked 20 1699839 = true := join 20 1699839 (by decide +kernel) v3399678 v3399679
theorem v849919 : checked 19 849919 = true := join 19 849919 (by decide +kernel) v1699838 v1699839
theorem v424959 : checked 18 424959 = true := join 18 424959 (by decide +kernel) v849918 v849919
theorem v212479 : checked 17 212479 = true := join 17 212479 (by decide +kernel) v424958 v424959
theorem v106239 : checked 16 106239 = true := join 16 106239 (by decide +kernel) v212478 v212479
theorem v53119 : checked 15 53119 = true := join 15 53119 (by decide +kernel) v106238 v106239
theorem v26559 : checked 14 26559 = true := join 14 26559 (by decide +kernel) v53118 v53119
theorem v13279 : checked 13 13279 = true := join 13 13279 (by decide +kernel) v26558 v26559
theorem v6639 : checked 12 6639 = true := join 12 6639 (by decide +kernel) v13278 v13279
theorem v3319 : checked 11 3319 = true := join 11 3319 (by decide +kernel) v6638 v6639
theorem v1659 : checked 10 1659 = true := join 10 1659 (by decide +kernel) v3318 v3319
theorem v829 : checked 9 829 = true := join 9 829 (by decide +kernel) v1658 v1659
theorem v414 : checked 8 414 = true := join 8 414 (by decide +kernel) v828 v829
theorem v1660 : checked 10 1660 = true := by decide +kernel
theorem v3322 : checked 11 3322 = true := by decide +kernel
theorem v6646 : checked 12 6646 = true := by decide +kernel
theorem v13294 : checked 13 13294 = true := by decide +kernel
theorem v26590 : checked 14 26590 = true := by decide +kernel
theorem v53182 : checked 15 53182 = true := by decide +kernel
theorem v106366 : checked 16 106366 = true := by decide +kernel
theorem v212734 : checked 17 212734 = true := by decide +kernel
theorem v425470 : checked 18 425470 = true := by decide +kernel
theorem v850942 : checked 19 850942 = true := by decide +kernel
theorem v1701886 : checked 20 1701886 = true := by decide +kernel
theorem v3403774 : checked 21 3403774 = true := by decide +kernel
theorem v6807550 : checked 22 6807550 = true := by decide +kernel
theorem v13615102 : checked 23 13615102 = true := by decide +kernel
theorem v27230206 : checked 24 27230206 = true := by decide +kernel
theorem v54460414 : checked 25 54460414 = true := by decide +kernel
theorem v108920830 : checked 26 108920830 = true := by decide +kernel
theorem v108920831 : checked 26 108920831 = true := by decide +kernel
theorem v54460415 : checked 25 54460415 = true := join 25 54460415 (by decide +kernel) v108920830 v108920831
theorem v27230207 : checked 24 27230207 = true := join 24 27230207 (by decide +kernel) v54460414 v54460415
theorem v13615103 : checked 23 13615103 = true := join 23 13615103 (by decide +kernel) v27230206 v27230207
theorem v6807551 : checked 22 6807551 = true := join 22 6807551 (by decide +kernel) v13615102 v13615103
theorem v3403775 : checked 21 3403775 = true := join 21 3403775 (by decide +kernel) v6807550 v6807551
theorem v1701887 : checked 20 1701887 = true := join 20 1701887 (by decide +kernel) v3403774 v3403775
theorem v850943 : checked 19 850943 = true := join 19 850943 (by decide +kernel) v1701886 v1701887
theorem v425471 : checked 18 425471 = true := join 18 425471 (by decide +kernel) v850942 v850943
theorem v212735 : checked 17 212735 = true := join 17 212735 (by decide +kernel) v425470 v425471
theorem v106367 : checked 16 106367 = true := join 16 106367 (by decide +kernel) v212734 v212735
theorem v53183 : checked 15 53183 = true := join 15 53183 (by decide +kernel) v106366 v106367
theorem v26591 : checked 14 26591 = true := join 14 26591 (by decide +kernel) v53182 v53183
theorem v13295 : checked 13 13295 = true := join 13 13295 (by decide +kernel) v26590 v26591
theorem v6647 : checked 12 6647 = true := join 12 6647 (by decide +kernel) v13294 v13295
theorem v3323 : checked 11 3323 = true := join 11 3323 (by decide +kernel) v6646 v6647
theorem v1661 : checked 10 1661 = true := join 10 1661 (by decide +kernel) v3322 v3323
theorem v830 : checked 9 830 = true := join 9 830 (by decide +kernel) v1660 v1661
theorem v3324 : checked 11 3324 = true := by decide +kernel
theorem v6650 : checked 12 6650 = true := by decide +kernel
theorem v13302 : checked 13 13302 = true := by decide +kernel
theorem v26606 : checked 14 26606 = true := by decide +kernel
theorem v53214 : checked 15 53214 = true := by decide +kernel
theorem v106430 : checked 16 106430 = true := by decide +kernel
theorem v212862 : checked 17 212862 = true := by decide +kernel
theorem v425726 : checked 18 425726 = true := by decide +kernel
theorem v851454 : checked 19 851454 = true := by decide +kernel
theorem v1702910 : checked 20 1702910 = true := by decide +kernel
theorem v3405822 : checked 21 3405822 = true := by decide +kernel
theorem v6811646 : checked 22 6811646 = true := by decide +kernel
theorem v13623294 : checked 23 13623294 = true := by decide +kernel
theorem v27246590 : checked 24 27246590 = true := by decide +kernel
theorem v54493182 : checked 25 54493182 = true := by decide +kernel
theorem v108986366 : checked 26 108986366 = true := by decide +kernel
theorem v217972734 : checked 27 217972734 = true := by decide +kernel
theorem v217972735 : checked 27 217972735 = true := by decide +kernel
theorem v108986367 : checked 26 108986367 = true := join 26 108986367 (by decide +kernel) v217972734 v217972735
theorem v54493183 : checked 25 54493183 = true := join 25 54493183 (by decide +kernel) v108986366 v108986367
theorem v27246591 : checked 24 27246591 = true := join 24 27246591 (by decide +kernel) v54493182 v54493183
theorem v13623295 : checked 23 13623295 = true := join 23 13623295 (by decide +kernel) v27246590 v27246591
theorem v6811647 : checked 22 6811647 = true := join 22 6811647 (by decide +kernel) v13623294 v13623295
theorem v3405823 : checked 21 3405823 = true := join 21 3405823 (by decide +kernel) v6811646 v6811647
theorem v1702911 : checked 20 1702911 = true := join 20 1702911 (by decide +kernel) v3405822 v3405823
theorem v851455 : checked 19 851455 = true := join 19 851455 (by decide +kernel) v1702910 v1702911
theorem v425727 : checked 18 425727 = true := join 18 425727 (by decide +kernel) v851454 v851455
theorem v212863 : checked 17 212863 = true := join 17 212863 (by decide +kernel) v425726 v425727
theorem v106431 : checked 16 106431 = true := join 16 106431 (by decide +kernel) v212862 v212863
theorem v53215 : checked 15 53215 = true := join 15 53215 (by decide +kernel) v106430 v106431
theorem v26607 : checked 14 26607 = true := join 14 26607 (by decide +kernel) v53214 v53215
theorem v13303 : checked 13 13303 = true := join 13 13303 (by decide +kernel) v26606 v26607
theorem v6651 : checked 12 6651 = true := join 12 6651 (by decide +kernel) v13302 v13303
theorem v3325 : checked 11 3325 = true := join 11 3325 (by decide +kernel) v6650 v6651
theorem v1662 : checked 10 1662 = true := join 10 1662 (by decide +kernel) v3324 v3325
theorem v6652 : checked 12 6652 = true := by decide +kernel
theorem v13306 : checked 13 13306 = true := by decide +kernel
theorem v26614 : checked 14 26614 = true := by decide +kernel
theorem v53230 : checked 15 53230 = true := by decide +kernel
theorem v106462 : checked 16 106462 = true := by decide +kernel
theorem v212926 : checked 17 212926 = true := by decide +kernel
theorem v425854 : checked 18 425854 = true := by decide +kernel
theorem v851710 : checked 19 851710 = true := by decide +kernel
theorem v1703422 : checked 20 1703422 = true := by decide +kernel
theorem v3406846 : checked 21 3406846 = true := by decide +kernel
theorem v6813694 : checked 22 6813694 = true := by decide +kernel
theorem v13627390 : checked 23 13627390 = true := by decide +kernel
theorem v27254782 : checked 24 27254782 = true := by decide +kernel
theorem v54509566 : checked 25 54509566 = true := by decide +kernel
theorem v109019134 : checked 26 109019134 = true := by decide +kernel
theorem v218038270 : checked 27 218038270 = true := by decide +kernel
theorem v436076542 : checked 28 436076542 = true := by decide +kernel
theorem v872153086 : checked 29 872153086 = true := by decide +kernel
theorem v1744306174 : checked 30 1744306174 = true := by decide +kernel
theorem v1744306175 : checked 30 1744306175 = true := by decide +kernel
theorem v872153087 : checked 29 872153087 = true := join 29 872153087 (by decide +kernel) v1744306174 v1744306175
theorem v436076543 : checked 28 436076543 = true := join 28 436076543 (by decide +kernel) v872153086 v872153087
theorem v218038271 : checked 27 218038271 = true := join 27 218038271 (by decide +kernel) v436076542 v436076543
theorem v109019135 : checked 26 109019135 = true := join 26 109019135 (by decide +kernel) v218038270 v218038271
theorem v54509567 : checked 25 54509567 = true := join 25 54509567 (by decide +kernel) v109019134 v109019135
theorem v27254783 : checked 24 27254783 = true := join 24 27254783 (by decide +kernel) v54509566 v54509567
theorem v13627391 : checked 23 13627391 = true := join 23 13627391 (by decide +kernel) v27254782 v27254783
theorem v6813695 : checked 22 6813695 = true := join 22 6813695 (by decide +kernel) v13627390 v13627391
theorem v3406847 : checked 21 3406847 = true := join 21 3406847 (by decide +kernel) v6813694 v6813695
theorem v1703423 : checked 20 1703423 = true := join 20 1703423 (by decide +kernel) v3406846 v3406847
theorem v851711 : checked 19 851711 = true := join 19 851711 (by decide +kernel) v1703422 v1703423
theorem v425855 : checked 18 425855 = true := join 18 425855 (by decide +kernel) v851710 v851711
theorem v212927 : checked 17 212927 = true := join 17 212927 (by decide +kernel) v425854 v425855
theorem v106463 : checked 16 106463 = true := join 16 106463 (by decide +kernel) v212926 v212927
theorem v53231 : checked 15 53231 = true := join 15 53231 (by decide +kernel) v106462 v106463
theorem v26615 : checked 14 26615 = true := join 14 26615 (by decide +kernel) v53230 v53231
theorem v13307 : checked 13 13307 = true := join 13 13307 (by decide +kernel) v26614 v26615
theorem v6653 : checked 12 6653 = true := join 12 6653 (by decide +kernel) v13306 v13307
theorem v3326 : checked 11 3326 = true := join 11 3326 (by decide +kernel) v6652 v6653

end Erdos789
