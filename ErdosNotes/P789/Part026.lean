import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v12582904 : checked 23 12582904 = true := by decide +kernel
theorem v25165810 : checked 24 25165810 = true := by decide +kernel
theorem v25165811 : checked 24 25165811 = true := by decide +kernel
theorem v12582905 : checked 23 12582905 = true := join 23 12582905 (by decide +kernel) v25165810 v25165811
theorem v6291452 : checked 22 6291452 = true := join 22 6291452 (by decide +kernel) v12582904 v12582905
theorem v25165812 : checked 24 25165812 = true := by decide +kernel
theorem v50331626 : checked 25 50331626 = true := by decide +kernel
theorem v100663254 : checked 26 100663254 = true := by decide +kernel
theorem v100663255 : checked 26 100663255 = true := by decide +kernel
theorem v50331627 : checked 25 50331627 = true := join 25 50331627 (by decide +kernel) v100663254 v100663255
theorem v25165813 : checked 24 25165813 = true := join 24 25165813 (by decide +kernel) v50331626 v50331627
theorem v12582906 : checked 23 12582906 = true := join 23 12582906 (by decide +kernel) v25165812 v25165813
theorem v25165814 : checked 24 25165814 = true := by decide +kernel
theorem v50331630 : checked 25 50331630 = true := by decide +kernel
theorem v100663262 : checked 26 100663262 = true := by decide +kernel
theorem v201326526 : checked 27 201326526 = true := by decide +kernel
theorem v402653054 : checked 28 402653054 = true := by decide +kernel
theorem v805306110 : checked 29 805306110 = true := by decide +kernel
theorem v1610612222 : checked 30 1610612222 = true := by decide +kernel
theorem v3221224446 : checked 31 3221224446 = true := by decide +kernel
theorem v6442448894 : checked 32 6442448894 = true := by decide +kernel
theorem v12884897790 : checked 33 12884897790 = true := by decide +kernel
theorem v25769795582 : checked 34 25769795582 = true := by decide +kernel
theorem v51539591166 : checked 35 51539591166 = true := by decide +kernel
theorem v103079182334 : checked 36 103079182334 = true := by decide +kernel
theorem v206158364670 : checked 37 206158364670 = true := by decide +kernel
theorem v412316729342 : checked 38 412316729342 = true := by decide +kernel
theorem v824633458686 : checked 39 824633458686 = true := by decide +kernel
theorem v1649266917374 : checked 40 1649266917374 = true := by decide +kernel
theorem v3298533834750 : checked 41 3298533834750 = true := by decide +kernel
theorem v6597067669502 : checked 42 6597067669502 = true := by decide +kernel
theorem v13194135339006 : checked 43 13194135339006 = true := by decide +kernel
theorem v26388270678014 : checked 44 26388270678014 = true := by decide +kernel
theorem v52776541356030 : checked 45 52776541356030 = true := by decide +kernel
theorem v52776541356031 : checked 45 52776541356031 = true := by decide +kernel
theorem v26388270678015 : checked 44 26388270678015 = true := join 44 26388270678015 (by decide +kernel) v52776541356030 v52776541356031
theorem v13194135339007 : checked 43 13194135339007 = true := join 43 13194135339007 (by decide +kernel) v26388270678014 v26388270678015
theorem v6597067669503 : checked 42 6597067669503 = true := join 42 6597067669503 (by decide +kernel) v13194135339006 v13194135339007
theorem v3298533834751 : checked 41 3298533834751 = true := join 41 3298533834751 (by decide +kernel) v6597067669502 v6597067669503
theorem v1649266917375 : checked 40 1649266917375 = true := join 40 1649266917375 (by decide +kernel) v3298533834750 v3298533834751
theorem v824633458687 : checked 39 824633458687 = true := join 39 824633458687 (by decide +kernel) v1649266917374 v1649266917375
theorem v412316729343 : checked 38 412316729343 = true := join 38 412316729343 (by decide +kernel) v824633458686 v824633458687
theorem v206158364671 : checked 37 206158364671 = true := join 37 206158364671 (by decide +kernel) v412316729342 v412316729343
theorem v103079182335 : checked 36 103079182335 = true := join 36 103079182335 (by decide +kernel) v206158364670 v206158364671
theorem v51539591167 : checked 35 51539591167 = true := join 35 51539591167 (by decide +kernel) v103079182334 v103079182335
theorem v25769795583 : checked 34 25769795583 = true := join 34 25769795583 (by decide +kernel) v51539591166 v51539591167
theorem v12884897791 : checked 33 12884897791 = true := join 33 12884897791 (by decide +kernel) v25769795582 v25769795583
theorem v6442448895 : checked 32 6442448895 = true := join 32 6442448895 (by decide +kernel) v12884897790 v12884897791
theorem v3221224447 : checked 31 3221224447 = true := join 31 3221224447 (by decide +kernel) v6442448894 v6442448895
theorem v1610612223 : checked 30 1610612223 = true := join 30 1610612223 (by decide +kernel) v3221224446 v3221224447
theorem v805306111 : checked 29 805306111 = true := join 29 805306111 (by decide +kernel) v1610612222 v1610612223
theorem v402653055 : checked 28 402653055 = true := join 28 402653055 (by decide +kernel) v805306110 v805306111
theorem v201326527 : checked 27 201326527 = true := join 27 201326527 (by decide +kernel) v402653054 v402653055
theorem v100663263 : checked 26 100663263 = true := join 26 100663263 (by decide +kernel) v201326526 v201326527
theorem v50331631 : checked 25 50331631 = true := join 25 50331631 (by decide +kernel) v100663262 v100663263
theorem v25165815 : checked 24 25165815 = true := join 24 25165815 (by decide +kernel) v50331630 v50331631
theorem v12582907 : checked 23 12582907 = true := join 23 12582907 (by decide +kernel) v25165814 v25165815
theorem v6291453 : checked 22 6291453 = true := join 22 6291453 (by decide +kernel) v12582906 v12582907
theorem v3145726 : checked 21 3145726 = true := join 21 3145726 (by decide +kernel) v6291452 v6291453
theorem v25165816 : checked 24 25165816 = true := by decide +kernel
theorem v50331634 : checked 25 50331634 = true := by decide +kernel
theorem v50331635 : checked 25 50331635 = true := by decide +kernel
theorem v25165817 : checked 24 25165817 = true := join 24 25165817 (by decide +kernel) v50331634 v50331635
theorem v12582908 : checked 23 12582908 = true := join 23 12582908 (by decide +kernel) v25165816 v25165817
theorem v50331636 : checked 25 50331636 = true := by decide +kernel
theorem v50331637 : checked 25 50331637 = true := by decide +kernel
theorem v25165818 : checked 24 25165818 = true := join 24 25165818 (by decide +kernel) v50331636 v50331637
theorem v100663276 : checked 26 100663276 = true := by decide +kernel
theorem v100663277 : checked 26 100663277 = true := by decide +kernel
theorem v50331638 : checked 25 50331638 = true := join 25 50331638 (by decide +kernel) v100663276 v100663277
theorem v100663278 : checked 26 100663278 = true := by decide +kernel
theorem v201326558 : checked 27 201326558 = true := by decide +kernel
theorem v402653118 : checked 28 402653118 = true := by decide +kernel
theorem v805306238 : checked 29 805306238 = true := by decide +kernel
theorem v1610612478 : checked 30 1610612478 = true := by decide +kernel
theorem v3221224958 : checked 31 3221224958 = true := by decide +kernel
theorem v6442449918 : checked 32 6442449918 = true := by decide +kernel
theorem v12884899838 : checked 33 12884899838 = true := by decide +kernel
theorem v25769799678 : checked 34 25769799678 = true := by decide +kernel
theorem v51539599358 : checked 35 51539599358 = true := by decide +kernel
theorem v103079198718 : checked 36 103079198718 = true := by decide +kernel
theorem v206158397438 : checked 37 206158397438 = true := by decide +kernel
theorem v412316794878 : checked 38 412316794878 = true := by decide +kernel
theorem v824633589758 : checked 39 824633589758 = true := by decide +kernel
theorem v1649267179518 : checked 40 1649267179518 = true := by decide +kernel
theorem v3298534359038 : checked 41 3298534359038 = true := by decide +kernel
theorem v6597068718078 : checked 42 6597068718078 = true := by decide +kernel
theorem v13194137436158 : checked 43 13194137436158 = true := by decide +kernel
theorem v26388274872318 : checked 44 26388274872318 = true := by decide +kernel
theorem v52776549744638 : checked 45 52776549744638 = true := by decide +kernel
theorem v105553099489278 : checked 46 105553099489278 = true := by decide +kernel
theorem v211106198978558 : checked 47 211106198978558 = true := by decide +kernel
theorem v211106198978559 : checked 47 211106198978559 = true := by decide +kernel
theorem v105553099489279 : checked 46 105553099489279 = true := join 46 105553099489279 (by decide +kernel) v211106198978558 v211106198978559
theorem v52776549744639 : checked 45 52776549744639 = true := join 45 52776549744639 (by decide +kernel) v105553099489278 v105553099489279
theorem v26388274872319 : checked 44 26388274872319 = true := join 44 26388274872319 (by decide +kernel) v52776549744638 v52776549744639
theorem v13194137436159 : checked 43 13194137436159 = true := join 43 13194137436159 (by decide +kernel) v26388274872318 v26388274872319
theorem v6597068718079 : checked 42 6597068718079 = true := join 42 6597068718079 (by decide +kernel) v13194137436158 v13194137436159
theorem v3298534359039 : checked 41 3298534359039 = true := join 41 3298534359039 (by decide +kernel) v6597068718078 v6597068718079
theorem v1649267179519 : checked 40 1649267179519 = true := join 40 1649267179519 (by decide +kernel) v3298534359038 v3298534359039
theorem v824633589759 : checked 39 824633589759 = true := join 39 824633589759 (by decide +kernel) v1649267179518 v1649267179519
theorem v412316794879 : checked 38 412316794879 = true := join 38 412316794879 (by decide +kernel) v824633589758 v824633589759
theorem v206158397439 : checked 37 206158397439 = true := join 37 206158397439 (by decide +kernel) v412316794878 v412316794879
theorem v103079198719 : checked 36 103079198719 = true := join 36 103079198719 (by decide +kernel) v206158397438 v206158397439
theorem v51539599359 : checked 35 51539599359 = true := join 35 51539599359 (by decide +kernel) v103079198718 v103079198719
theorem v25769799679 : checked 34 25769799679 = true := join 34 25769799679 (by decide +kernel) v51539599358 v51539599359
theorem v12884899839 : checked 33 12884899839 = true := join 33 12884899839 (by decide +kernel) v25769799678 v25769799679
theorem v6442449919 : checked 32 6442449919 = true := join 32 6442449919 (by decide +kernel) v12884899838 v12884899839
theorem v3221224959 : checked 31 3221224959 = true := join 31 3221224959 (by decide +kernel) v6442449918 v6442449919
theorem v1610612479 : checked 30 1610612479 = true := join 30 1610612479 (by decide +kernel) v3221224958 v3221224959
theorem v805306239 : checked 29 805306239 = true := join 29 805306239 (by decide +kernel) v1610612478 v1610612479
theorem v402653119 : checked 28 402653119 = true := join 28 402653119 (by decide +kernel) v805306238 v805306239
theorem v201326559 : checked 27 201326559 = true := join 27 201326559 (by decide +kernel) v402653118 v402653119
theorem v100663279 : checked 26 100663279 = true := join 26 100663279 (by decide +kernel) v201326558 v201326559
theorem v50331639 : checked 25 50331639 = true := join 25 50331639 (by decide +kernel) v100663278 v100663279
theorem v25165819 : checked 24 25165819 = true := join 24 25165819 (by decide +kernel) v50331638 v50331639
theorem v12582909 : checked 23 12582909 = true := join 23 12582909 (by decide +kernel) v25165818 v25165819
theorem v6291454 : checked 22 6291454 = true := join 22 6291454 (by decide +kernel) v12582908 v12582909
theorem v50331640 : checked 25 50331640 = true := by decide +kernel
theorem v50331641 : checked 25 50331641 = true := by decide +kernel
theorem v25165820 : checked 24 25165820 = true := join 24 25165820 (by decide +kernel) v50331640 v50331641
theorem v100663284 : checked 26 100663284 = true := by decide +kernel
theorem v201326570 : checked 27 201326570 = true := by decide +kernel
theorem v201326571 : checked 27 201326571 = true := by decide +kernel
theorem v100663285 : checked 26 100663285 = true := join 26 100663285 (by decide +kernel) v201326570 v201326571
theorem v50331642 : checked 25 50331642 = true := join 25 50331642 (by decide +kernel) v100663284 v100663285
theorem v100663286 : checked 26 100663286 = true := by decide +kernel
theorem v201326574 : checked 27 201326574 = true := by decide +kernel
theorem v402653150 : checked 28 402653150 = true := by decide +kernel
theorem v805306302 : checked 29 805306302 = true := by decide +kernel
theorem v1610612606 : checked 30 1610612606 = true := by decide +kernel
theorem v3221225214 : checked 31 3221225214 = true := by decide +kernel
theorem v6442450430 : checked 32 6442450430 = true := by decide +kernel
theorem v12884900862 : checked 33 12884900862 = true := by decide +kernel
theorem v25769801726 : checked 34 25769801726 = true := by decide +kernel
theorem v51539603454 : checked 35 51539603454 = true := by decide +kernel
theorem v103079206910 : checked 36 103079206910 = true := by decide +kernel
theorem v206158413822 : checked 37 206158413822 = true := by decide +kernel
theorem v412316827646 : checked 38 412316827646 = true := by decide +kernel
theorem v824633655294 : checked 39 824633655294 = true := by decide +kernel
theorem v1649267310590 : checked 40 1649267310590 = true := by decide +kernel
theorem v3298534621182 : checked 41 3298534621182 = true := by decide +kernel
theorem v6597069242366 : checked 42 6597069242366 = true := by decide +kernel
theorem v13194138484734 : checked 43 13194138484734 = true := by decide +kernel
theorem v26388276969470 : checked 44 26388276969470 = true := by decide +kernel
theorem v52776553938942 : checked 45 52776553938942 = true := by decide +kernel
theorem v105553107877886 : checked 46 105553107877886 = true := by decide +kernel
theorem v105553107877887 : checked 46 105553107877887 = true := by decide +kernel
theorem v52776553938943 : checked 45 52776553938943 = true := join 45 52776553938943 (by decide +kernel) v105553107877886 v105553107877887
theorem v26388276969471 : checked 44 26388276969471 = true := join 44 26388276969471 (by decide +kernel) v52776553938942 v52776553938943
theorem v13194138484735 : checked 43 13194138484735 = true := join 43 13194138484735 (by decide +kernel) v26388276969470 v26388276969471
theorem v6597069242367 : checked 42 6597069242367 = true := join 42 6597069242367 (by decide +kernel) v13194138484734 v13194138484735
theorem v3298534621183 : checked 41 3298534621183 = true := join 41 3298534621183 (by decide +kernel) v6597069242366 v6597069242367
theorem v1649267310591 : checked 40 1649267310591 = true := join 40 1649267310591 (by decide +kernel) v3298534621182 v3298534621183
theorem v824633655295 : checked 39 824633655295 = true := join 39 824633655295 (by decide +kernel) v1649267310590 v1649267310591
theorem v412316827647 : checked 38 412316827647 = true := join 38 412316827647 (by decide +kernel) v824633655294 v824633655295
theorem v206158413823 : checked 37 206158413823 = true := join 37 206158413823 (by decide +kernel) v412316827646 v412316827647
theorem v103079206911 : checked 36 103079206911 = true := join 36 103079206911 (by decide +kernel) v206158413822 v206158413823
theorem v51539603455 : checked 35 51539603455 = true := join 35 51539603455 (by decide +kernel) v103079206910 v103079206911
theorem v25769801727 : checked 34 25769801727 = true := join 34 25769801727 (by decide +kernel) v51539603454 v51539603455
theorem v12884900863 : checked 33 12884900863 = true := join 33 12884900863 (by decide +kernel) v25769801726 v25769801727
theorem v6442450431 : checked 32 6442450431 = true := join 32 6442450431 (by decide +kernel) v12884900862 v12884900863
theorem v3221225215 : checked 31 3221225215 = true := join 31 3221225215 (by decide +kernel) v6442450430 v6442450431
theorem v1610612607 : checked 30 1610612607 = true := join 30 1610612607 (by decide +kernel) v3221225214 v3221225215
theorem v805306303 : checked 29 805306303 = true := join 29 805306303 (by decide +kernel) v1610612606 v1610612607
theorem v402653151 : checked 28 402653151 = true := join 28 402653151 (by decide +kernel) v805306302 v805306303
theorem v201326575 : checked 27 201326575 = true := join 27 201326575 (by decide +kernel) v402653150 v402653151
theorem v100663287 : checked 26 100663287 = true := join 26 100663287 (by decide +kernel) v201326574 v201326575
theorem v50331643 : checked 25 50331643 = true := join 25 50331643 (by decide +kernel) v100663286 v100663287
theorem v25165821 : checked 24 25165821 = true := join 24 25165821 (by decide +kernel) v50331642 v50331643
theorem v12582910 : checked 23 12582910 = true := join 23 12582910 (by decide +kernel) v25165820 v25165821

end Erdos789
