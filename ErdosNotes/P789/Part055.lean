import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v7644 : checked 12 7644 = true := by decide +kernel
theorem v15290 : checked 13 15290 = true := by decide +kernel
theorem v30582 : checked 14 30582 = true := by decide +kernel
theorem v61166 : checked 15 61166 = true := by decide +kernel
theorem v122334 : checked 16 122334 = true := by decide +kernel
theorem v244670 : checked 17 244670 = true := by decide +kernel
theorem v489342 : checked 18 489342 = true := by decide +kernel
theorem v978686 : checked 19 978686 = true := by decide +kernel
theorem v1957374 : checked 20 1957374 = true := by decide +kernel
theorem v3914750 : checked 21 3914750 = true := by decide +kernel
theorem v7829502 : checked 22 7829502 = true := by decide +kernel
theorem v15659006 : checked 23 15659006 = true := by decide +kernel
theorem v31318014 : checked 24 31318014 = true := by decide +kernel
theorem v62636030 : checked 25 62636030 = true := by decide +kernel
theorem v125272062 : checked 26 125272062 = true := by decide +kernel
theorem v125272063 : checked 26 125272063 = true := by decide +kernel
theorem v62636031 : checked 25 62636031 = true := join 25 62636031 (by decide +kernel) v125272062 v125272063
theorem v31318015 : checked 24 31318015 = true := join 24 31318015 (by decide +kernel) v62636030 v62636031
theorem v15659007 : checked 23 15659007 = true := join 23 15659007 (by decide +kernel) v31318014 v31318015
theorem v7829503 : checked 22 7829503 = true := join 22 7829503 (by decide +kernel) v15659006 v15659007
theorem v3914751 : checked 21 3914751 = true := join 21 3914751 (by decide +kernel) v7829502 v7829503
theorem v1957375 : checked 20 1957375 = true := join 20 1957375 (by decide +kernel) v3914750 v3914751
theorem v978687 : checked 19 978687 = true := join 19 978687 (by decide +kernel) v1957374 v1957375
theorem v489343 : checked 18 489343 = true := join 18 489343 (by decide +kernel) v978686 v978687
theorem v244671 : checked 17 244671 = true := join 17 244671 (by decide +kernel) v489342 v489343
theorem v122335 : checked 16 122335 = true := join 16 122335 (by decide +kernel) v244670 v244671
theorem v61167 : checked 15 61167 = true := join 15 61167 (by decide +kernel) v122334 v122335
theorem v30583 : checked 14 30583 = true := join 14 30583 (by decide +kernel) v61166 v61167
theorem v15291 : checked 13 15291 = true := join 13 15291 (by decide +kernel) v30582 v30583
theorem v7645 : checked 12 7645 = true := join 12 7645 (by decide +kernel) v15290 v15291
theorem v3822 : checked 11 3822 = true := join 11 3822 (by decide +kernel) v7644 v7645
theorem v15292 : checked 13 15292 = true := by decide +kernel
theorem v30586 : checked 14 30586 = true := by decide +kernel
theorem v61174 : checked 15 61174 = true := by decide +kernel
theorem v122350 : checked 16 122350 = true := by decide +kernel
theorem v244702 : checked 17 244702 = true := by decide +kernel
theorem v489406 : checked 18 489406 = true := by decide +kernel
theorem v978814 : checked 19 978814 = true := by decide +kernel
theorem v1957630 : checked 20 1957630 = true := by decide +kernel
theorem v3915262 : checked 21 3915262 = true := by decide +kernel
theorem v3915263 : checked 21 3915263 = true := by decide +kernel
theorem v1957631 : checked 20 1957631 = true := join 20 1957631 (by decide +kernel) v3915262 v3915263
theorem v978815 : checked 19 978815 = true := join 19 978815 (by decide +kernel) v1957630 v1957631
theorem v489407 : checked 18 489407 = true := join 18 489407 (by decide +kernel) v978814 v978815
theorem v244703 : checked 17 244703 = true := join 17 244703 (by decide +kernel) v489406 v489407
theorem v122351 : checked 16 122351 = true := join 16 122351 (by decide +kernel) v244702 v244703
theorem v61175 : checked 15 61175 = true := join 15 61175 (by decide +kernel) v122350 v122351
theorem v30587 : checked 14 30587 = true := join 14 30587 (by decide +kernel) v61174 v61175
theorem v15293 : checked 13 15293 = true := join 13 15293 (by decide +kernel) v30586 v30587
theorem v7646 : checked 12 7646 = true := join 12 7646 (by decide +kernel) v15292 v15293
theorem v30588 : checked 14 30588 = true := by decide +kernel
theorem v61178 : checked 15 61178 = true := by decide +kernel
theorem v122358 : checked 16 122358 = true := by decide +kernel
theorem v244718 : checked 17 244718 = true := by decide +kernel
theorem v489438 : checked 18 489438 = true := by decide +kernel
theorem v978878 : checked 19 978878 = true := by decide +kernel
theorem v1957758 : checked 20 1957758 = true := by decide +kernel
theorem v3915518 : checked 21 3915518 = true := by decide +kernel
theorem v7831038 : checked 22 7831038 = true := by decide +kernel
theorem v15662078 : checked 23 15662078 = true := by decide +kernel
theorem v31324158 : checked 24 31324158 = true := by decide +kernel
theorem v62648318 : checked 25 62648318 = true := by decide +kernel
theorem v125296638 : checked 26 125296638 = true := by decide +kernel
theorem v250593278 : checked 27 250593278 = true := by decide +kernel
theorem v501186558 : checked 28 501186558 = true := by decide +kernel
theorem v1002373118 : checked 29 1002373118 = true := by decide +kernel
theorem v2004746238 : checked 30 2004746238 = true := by decide +kernel
theorem v4009492478 : checked 31 4009492478 = true := by decide +kernel
theorem v4009492479 : checked 31 4009492479 = true := by decide +kernel
theorem v2004746239 : checked 30 2004746239 = true := join 30 2004746239 (by decide +kernel) v4009492478 v4009492479
theorem v1002373119 : checked 29 1002373119 = true := join 29 1002373119 (by decide +kernel) v2004746238 v2004746239
theorem v501186559 : checked 28 501186559 = true := join 28 501186559 (by decide +kernel) v1002373118 v1002373119
theorem v250593279 : checked 27 250593279 = true := join 27 250593279 (by decide +kernel) v501186558 v501186559
theorem v125296639 : checked 26 125296639 = true := join 26 125296639 (by decide +kernel) v250593278 v250593279
theorem v62648319 : checked 25 62648319 = true := join 25 62648319 (by decide +kernel) v125296638 v125296639
theorem v31324159 : checked 24 31324159 = true := join 24 31324159 (by decide +kernel) v62648318 v62648319
theorem v15662079 : checked 23 15662079 = true := join 23 15662079 (by decide +kernel) v31324158 v31324159
theorem v7831039 : checked 22 7831039 = true := join 22 7831039 (by decide +kernel) v15662078 v15662079
theorem v3915519 : checked 21 3915519 = true := join 21 3915519 (by decide +kernel) v7831038 v7831039
theorem v1957759 : checked 20 1957759 = true := join 20 1957759 (by decide +kernel) v3915518 v3915519
theorem v978879 : checked 19 978879 = true := join 19 978879 (by decide +kernel) v1957758 v1957759
theorem v489439 : checked 18 489439 = true := join 18 489439 (by decide +kernel) v978878 v978879
theorem v244719 : checked 17 244719 = true := join 17 244719 (by decide +kernel) v489438 v489439
theorem v122359 : checked 16 122359 = true := join 16 122359 (by decide +kernel) v244718 v244719
theorem v61179 : checked 15 61179 = true := join 15 61179 (by decide +kernel) v122358 v122359
theorem v30589 : checked 14 30589 = true := join 14 30589 (by decide +kernel) v61178 v61179
theorem v15294 : checked 13 15294 = true := join 13 15294 (by decide +kernel) v30588 v30589
theorem v61180 : checked 15 61180 = true := by decide +kernel
theorem v122362 : checked 16 122362 = true := by decide +kernel
theorem v244726 : checked 17 244726 = true := by decide +kernel
theorem v489454 : checked 18 489454 = true := by decide +kernel
theorem v978910 : checked 19 978910 = true := by decide +kernel
theorem v1957822 : checked 20 1957822 = true := by decide +kernel
theorem v3915646 : checked 21 3915646 = true := by decide +kernel
theorem v7831294 : checked 22 7831294 = true := by decide +kernel
theorem v15662590 : checked 23 15662590 = true := by decide +kernel
theorem v31325182 : checked 24 31325182 = true := by decide +kernel
theorem v62650366 : checked 25 62650366 = true := by decide +kernel
theorem v125300734 : checked 26 125300734 = true := by decide +kernel
theorem v250601470 : checked 27 250601470 = true := by decide +kernel
theorem v501202942 : checked 28 501202942 = true := by decide +kernel
theorem v1002405886 : checked 29 1002405886 = true := by decide +kernel
theorem v2004811774 : checked 30 2004811774 = true := by decide +kernel
theorem v4009623550 : checked 31 4009623550 = true := by decide +kernel
theorem v8019247102 : checked 32 8019247102 = true := by decide +kernel
theorem v8019247103 : checked 32 8019247103 = true := by decide +kernel
theorem v4009623551 : checked 31 4009623551 = true := join 31 4009623551 (by decide +kernel) v8019247102 v8019247103
theorem v2004811775 : checked 30 2004811775 = true := join 30 2004811775 (by decide +kernel) v4009623550 v4009623551
theorem v1002405887 : checked 29 1002405887 = true := join 29 1002405887 (by decide +kernel) v2004811774 v2004811775
theorem v501202943 : checked 28 501202943 = true := join 28 501202943 (by decide +kernel) v1002405886 v1002405887
theorem v250601471 : checked 27 250601471 = true := join 27 250601471 (by decide +kernel) v501202942 v501202943
theorem v125300735 : checked 26 125300735 = true := join 26 125300735 (by decide +kernel) v250601470 v250601471
theorem v62650367 : checked 25 62650367 = true := join 25 62650367 (by decide +kernel) v125300734 v125300735
theorem v31325183 : checked 24 31325183 = true := join 24 31325183 (by decide +kernel) v62650366 v62650367
theorem v15662591 : checked 23 15662591 = true := join 23 15662591 (by decide +kernel) v31325182 v31325183
theorem v7831295 : checked 22 7831295 = true := join 22 7831295 (by decide +kernel) v15662590 v15662591
theorem v3915647 : checked 21 3915647 = true := join 21 3915647 (by decide +kernel) v7831294 v7831295
theorem v1957823 : checked 20 1957823 = true := join 20 1957823 (by decide +kernel) v3915646 v3915647
theorem v978911 : checked 19 978911 = true := join 19 978911 (by decide +kernel) v1957822 v1957823
theorem v489455 : checked 18 489455 = true := join 18 489455 (by decide +kernel) v978910 v978911
theorem v244727 : checked 17 244727 = true := join 17 244727 (by decide +kernel) v489454 v489455
theorem v122363 : checked 16 122363 = true := join 16 122363 (by decide +kernel) v244726 v244727
theorem v61181 : checked 15 61181 = true := join 15 61181 (by decide +kernel) v122362 v122363
theorem v30590 : checked 14 30590 = true := join 14 30590 (by decide +kernel) v61180 v61181
theorem v122364 : checked 16 122364 = true := by decide +kernel
theorem v244730 : checked 17 244730 = true := by decide +kernel
theorem v489462 : checked 18 489462 = true := by decide +kernel
theorem v978926 : checked 19 978926 = true := by decide +kernel
theorem v1957854 : checked 20 1957854 = true := by decide +kernel
theorem v3915710 : checked 21 3915710 = true := by decide +kernel
theorem v7831422 : checked 22 7831422 = true := by decide +kernel
theorem v15662846 : checked 23 15662846 = true := by decide +kernel
theorem v31325694 : checked 24 31325694 = true := by decide +kernel
theorem v31325695 : checked 24 31325695 = true := by decide +kernel
theorem v15662847 : checked 23 15662847 = true := join 23 15662847 (by decide +kernel) v31325694 v31325695
theorem v7831423 : checked 22 7831423 = true := join 22 7831423 (by decide +kernel) v15662846 v15662847
theorem v3915711 : checked 21 3915711 = true := join 21 3915711 (by decide +kernel) v7831422 v7831423
theorem v1957855 : checked 20 1957855 = true := join 20 1957855 (by decide +kernel) v3915710 v3915711
theorem v978927 : checked 19 978927 = true := join 19 978927 (by decide +kernel) v1957854 v1957855
theorem v489463 : checked 18 489463 = true := join 18 489463 (by decide +kernel) v978926 v978927
theorem v244731 : checked 17 244731 = true := join 17 244731 (by decide +kernel) v489462 v489463
theorem v122365 : checked 16 122365 = true := join 16 122365 (by decide +kernel) v244730 v244731
theorem v61182 : checked 15 61182 = true := join 15 61182 (by decide +kernel) v122364 v122365
theorem v244732 : checked 17 244732 = true := by decide +kernel
theorem v489466 : checked 18 489466 = true := by decide +kernel
theorem v978934 : checked 19 978934 = true := by decide +kernel
theorem v1957870 : checked 20 1957870 = true := by decide +kernel
theorem v3915742 : checked 21 3915742 = true := by decide +kernel
theorem v7831486 : checked 22 7831486 = true := by decide +kernel
theorem v15662974 : checked 23 15662974 = true := by decide +kernel
theorem v15662975 : checked 23 15662975 = true := by decide +kernel
theorem v7831487 : checked 22 7831487 = true := join 22 7831487 (by decide +kernel) v15662974 v15662975
theorem v3915743 : checked 21 3915743 = true := join 21 3915743 (by decide +kernel) v7831486 v7831487
theorem v1957871 : checked 20 1957871 = true := join 20 1957871 (by decide +kernel) v3915742 v3915743
theorem v978935 : checked 19 978935 = true := join 19 978935 (by decide +kernel) v1957870 v1957871
theorem v489467 : checked 18 489467 = true := join 18 489467 (by decide +kernel) v978934 v978935
theorem v244733 : checked 17 244733 = true := join 17 244733 (by decide +kernel) v489466 v489467
theorem v122366 : checked 16 122366 = true := join 16 122366 (by decide +kernel) v244732 v244733
theorem v489468 : checked 18 489468 = true := by decide +kernel
theorem v978938 : checked 19 978938 = true := by decide +kernel
theorem v1957878 : checked 20 1957878 = true := by decide +kernel
theorem v3915758 : checked 21 3915758 = true := by decide +kernel
theorem v7831518 : checked 22 7831518 = true := by decide +kernel
theorem v15663038 : checked 23 15663038 = true := by decide +kernel
theorem v31326078 : checked 24 31326078 = true := by decide +kernel
theorem v62652158 : checked 25 62652158 = true := by decide +kernel
theorem v125304318 : checked 26 125304318 = true := by decide +kernel
theorem v250608638 : checked 27 250608638 = true := by decide +kernel
theorem v501217278 : checked 28 501217278 = true := by decide +kernel
theorem v1002434558 : checked 29 1002434558 = true := by decide +kernel
theorem v2004869118 : checked 30 2004869118 = true := by decide +kernel
theorem v4009738238 : checked 31 4009738238 = true := by decide +kernel
theorem v8019476478 : checked 32 8019476478 = true := by decide +kernel
theorem v16038952958 : checked 33 16038952958 = true := by decide +kernel
theorem v16038952959 : checked 33 16038952959 = true := by decide +kernel
theorem v8019476479 : checked 32 8019476479 = true := join 32 8019476479 (by decide +kernel) v16038952958 v16038952959
theorem v4009738239 : checked 31 4009738239 = true := join 31 4009738239 (by decide +kernel) v8019476478 v8019476479
theorem v2004869119 : checked 30 2004869119 = true := join 30 2004869119 (by decide +kernel) v4009738238 v4009738239
theorem v1002434559 : checked 29 1002434559 = true := join 29 1002434559 (by decide +kernel) v2004869118 v2004869119
theorem v501217279 : checked 28 501217279 = true := join 28 501217279 (by decide +kernel) v1002434558 v1002434559
theorem v250608639 : checked 27 250608639 = true := join 27 250608639 (by decide +kernel) v501217278 v501217279
theorem v125304319 : checked 26 125304319 = true := join 26 125304319 (by decide +kernel) v250608638 v250608639
theorem v62652159 : checked 25 62652159 = true := join 25 62652159 (by decide +kernel) v125304318 v125304319
theorem v31326079 : checked 24 31326079 = true := join 24 31326079 (by decide +kernel) v62652158 v62652159
theorem v15663039 : checked 23 15663039 = true := join 23 15663039 (by decide +kernel) v31326078 v31326079
theorem v7831519 : checked 22 7831519 = true := join 22 7831519 (by decide +kernel) v15663038 v15663039
theorem v3915759 : checked 21 3915759 = true := join 21 3915759 (by decide +kernel) v7831518 v7831519
theorem v1957879 : checked 20 1957879 = true := join 20 1957879 (by decide +kernel) v3915758 v3915759
theorem v978939 : checked 19 978939 = true := join 19 978939 (by decide +kernel) v1957878 v1957879
theorem v489469 : checked 18 489469 = true := join 18 489469 (by decide +kernel) v978938 v978939
theorem v244734 : checked 17 244734 = true := join 17 244734 (by decide +kernel) v489468 v489469
theorem v978940 : checked 19 978940 = true := by decide +kernel
theorem v1957882 : checked 20 1957882 = true := by decide +kernel
theorem v3915766 : checked 21 3915766 = true := by decide +kernel
theorem v7831534 : checked 22 7831534 = true := by decide +kernel
theorem v15663070 : checked 23 15663070 = true := by decide +kernel
theorem v15663071 : checked 23 15663071 = true := by decide +kernel
theorem v7831535 : checked 22 7831535 = true := join 22 7831535 (by decide +kernel) v15663070 v15663071
theorem v3915767 : checked 21 3915767 = true := join 21 3915767 (by decide +kernel) v7831534 v7831535
theorem v1957883 : checked 20 1957883 = true := join 20 1957883 (by decide +kernel) v3915766 v3915767
theorem v978941 : checked 19 978941 = true := join 19 978941 (by decide +kernel) v1957882 v1957883
theorem v489470 : checked 18 489470 = true := join 18 489470 (by decide +kernel) v978940 v978941
theorem v1957884 : checked 20 1957884 = true := by decide +kernel
theorem v3915770 : checked 21 3915770 = true := by decide +kernel
theorem v7831542 : checked 22 7831542 = true := by decide +kernel
theorem v15663086 : checked 23 15663086 = true := by decide +kernel
theorem v31326174 : checked 24 31326174 = true := by decide +kernel
theorem v62652350 : checked 25 62652350 = true := by decide +kernel
theorem v62652351 : checked 25 62652351 = true := by decide +kernel
theorem v31326175 : checked 24 31326175 = true := join 24 31326175 (by decide +kernel) v62652350 v62652351
theorem v15663087 : checked 23 15663087 = true := join 23 15663087 (by decide +kernel) v31326174 v31326175
theorem v7831543 : checked 22 7831543 = true := join 22 7831543 (by decide +kernel) v15663086 v15663087
theorem v3915771 : checked 21 3915771 = true := join 21 3915771 (by decide +kernel) v7831542 v7831543
theorem v1957885 : checked 20 1957885 = true := join 20 1957885 (by decide +kernel) v3915770 v3915771
theorem v978942 : checked 19 978942 = true := join 19 978942 (by decide +kernel) v1957884 v1957885
theorem v3915772 : checked 21 3915772 = true := by decide +kernel
theorem v7831546 : checked 22 7831546 = true := by decide +kernel
theorem v7831547 : checked 22 7831547 = true := by decide +kernel
theorem v3915773 : checked 21 3915773 = true := join 21 3915773 (by decide +kernel) v7831546 v7831547
theorem v1957886 : checked 20 1957886 = true := join 20 1957886 (by decide +kernel) v3915772 v3915773
theorem v7831548 : checked 22 7831548 = true := by decide +kernel
theorem v15663098 : checked 23 15663098 = true := by decide +kernel
theorem v31326198 : checked 24 31326198 = true := by decide +kernel
theorem v62652398 : checked 25 62652398 = true := by decide +kernel
theorem v125304798 : checked 26 125304798 = true := by decide +kernel
theorem v250609598 : checked 27 250609598 = true := by decide +kernel
theorem v501219198 : checked 28 501219198 = true := by decide +kernel
theorem v501219199 : checked 28 501219199 = true := by decide +kernel
theorem v250609599 : checked 27 250609599 = true := join 27 250609599 (by decide +kernel) v501219198 v501219199
theorem v125304799 : checked 26 125304799 = true := join 26 125304799 (by decide +kernel) v250609598 v250609599
theorem v62652399 : checked 25 62652399 = true := join 25 62652399 (by decide +kernel) v125304798 v125304799
theorem v31326199 : checked 24 31326199 = true := join 24 31326199 (by decide +kernel) v62652398 v62652399
theorem v15663099 : checked 23 15663099 = true := join 23 15663099 (by decide +kernel) v31326198 v31326199
theorem v7831549 : checked 22 7831549 = true := join 22 7831549 (by decide +kernel) v15663098 v15663099
theorem v3915774 : checked 21 3915774 = true := join 21 3915774 (by decide +kernel) v7831548 v7831549
theorem v15663100 : checked 23 15663100 = true := by decide +kernel
theorem v15663101 : checked 23 15663101 = true := by decide +kernel
theorem v7831550 : checked 22 7831550 = true := join 22 7831550 (by decide +kernel) v15663100 v15663101
theorem v15663102 : checked 23 15663102 = true := by decide +kernel
theorem v62652412 : checked 25 62652412 = true := by decide +kernel
theorem v125304826 : checked 26 125304826 = true := by decide +kernel
theorem v250609654 : checked 27 250609654 = true := by decide +kernel
theorem v250609655 : checked 27 250609655 = true := by decide +kernel
theorem v125304827 : checked 26 125304827 = true := join 26 125304827 (by decide +kernel) v250609654 v250609655
theorem v62652413 : checked 25 62652413 = true := join 25 62652413 (by decide +kernel) v125304826 v125304827
theorem v31326206 : checked 24 31326206 = true := join 24 31326206 (by decide +kernel) v62652412 v62652413
theorem v62652414 : checked 25 62652414 = true := by decide +kernel
theorem v125304830 : checked 26 125304830 = true := by decide +kernel
theorem v250609662 : checked 27 250609662 = true := by decide +kernel
theorem v501219326 : checked 28 501219326 = true := by decide +kernel
theorem v1002438654 : checked 29 1002438654 = true := by decide +kernel
theorem v2004877310 : checked 30 2004877310 = true := by decide +kernel
theorem v4009754622 : checked 31 4009754622 = true := by decide +kernel
theorem v8019509246 : checked 32 8019509246 = true := by decide +kernel
theorem v16039018494 : checked 33 16039018494 = true := by decide +kernel
theorem v32078036990 : checked 34 32078036990 = true := by decide +kernel
theorem v64156073982 : checked 35 64156073982 = true := by decide +kernel
theorem v128312147966 : checked 36 128312147966 = true := by decide +kernel
theorem v256624295934 : checked 37 256624295934 = true := by decide +kernel
theorem v513248591870 : checked 38 513248591870 = true := by decide +kernel
theorem v1026497183742 : checked 39 1026497183742 = true := by decide +kernel
theorem v2052994367486 : checked 40 2052994367486 = true := by decide +kernel
theorem v4105988734974 : checked 41 4105988734974 = true := by decide +kernel
theorem v8211977469950 : checked 42 8211977469950 = true := by decide +kernel
theorem v16423954939902 : checked 43 16423954939902 = true := by decide +kernel
theorem v32847909879806 : checked 44 32847909879806 = true := by decide +kernel
theorem v65695819759614 : checked 45 65695819759614 = true := by decide +kernel
theorem v131391639519230 : checked 46 131391639519230 = true := by decide +kernel
theorem v262783279038462 : checked 47 262783279038462 = true := by decide +kernel
theorem v262783279038463 : checked 47 262783279038463 = true := by decide +kernel
theorem v131391639519231 : checked 46 131391639519231 = true := join 46 131391639519231 (by decide +kernel) v262783279038462 v262783279038463
theorem v65695819759615 : checked 45 65695819759615 = true := join 45 65695819759615 (by decide +kernel) v131391639519230 v131391639519231
theorem v32847909879807 : checked 44 32847909879807 = true := join 44 32847909879807 (by decide +kernel) v65695819759614 v65695819759615
theorem v16423954939903 : checked 43 16423954939903 = true := join 43 16423954939903 (by decide +kernel) v32847909879806 v32847909879807
theorem v8211977469951 : checked 42 8211977469951 = true := join 42 8211977469951 (by decide +kernel) v16423954939902 v16423954939903
theorem v4105988734975 : checked 41 4105988734975 = true := join 41 4105988734975 (by decide +kernel) v8211977469950 v8211977469951
theorem v2052994367487 : checked 40 2052994367487 = true := join 40 2052994367487 (by decide +kernel) v4105988734974 v4105988734975
theorem v1026497183743 : checked 39 1026497183743 = true := join 39 1026497183743 (by decide +kernel) v2052994367486 v2052994367487
theorem v513248591871 : checked 38 513248591871 = true := join 38 513248591871 (by decide +kernel) v1026497183742 v1026497183743
theorem v256624295935 : checked 37 256624295935 = true := join 37 256624295935 (by decide +kernel) v513248591870 v513248591871
theorem v128312147967 : checked 36 128312147967 = true := join 36 128312147967 (by decide +kernel) v256624295934 v256624295935
theorem v64156073983 : checked 35 64156073983 = true := join 35 64156073983 (by decide +kernel) v128312147966 v128312147967
theorem v32078036991 : checked 34 32078036991 = true := join 34 32078036991 (by decide +kernel) v64156073982 v64156073983
theorem v16039018495 : checked 33 16039018495 = true := join 33 16039018495 (by decide +kernel) v32078036990 v32078036991
theorem v8019509247 : checked 32 8019509247 = true := join 32 8019509247 (by decide +kernel) v16039018494 v16039018495
theorem v4009754623 : checked 31 4009754623 = true := join 31 4009754623 (by decide +kernel) v8019509246 v8019509247
theorem v2004877311 : checked 30 2004877311 = true := join 30 2004877311 (by decide +kernel) v4009754622 v4009754623
theorem v1002438655 : checked 29 1002438655 = true := join 29 1002438655 (by decide +kernel) v2004877310 v2004877311
theorem v501219327 : checked 28 501219327 = true := join 28 501219327 (by decide +kernel) v1002438654 v1002438655
theorem v250609663 : checked 27 250609663 = true := join 27 250609663 (by decide +kernel) v501219326 v501219327
theorem v125304831 : checked 26 125304831 = true := join 26 125304831 (by decide +kernel) v250609662 v250609663
theorem v62652415 : checked 25 62652415 = true := join 25 62652415 (by decide +kernel) v125304830 v125304831
theorem v31326207 : checked 24 31326207 = true := join 24 31326207 (by decide +kernel) v62652414 v62652415
theorem v15663103 : checked 23 15663103 = true := join 23 15663103 (by decide +kernel) v31326206 v31326207
theorem v7831551 : checked 22 7831551 = true := join 22 7831551 (by decide +kernel) v15663102 v15663103
theorem v3915775 : checked 21 3915775 = true := join 21 3915775 (by decide +kernel) v7831550 v7831551
theorem v1957887 : checked 20 1957887 = true := join 20 1957887 (by decide +kernel) v3915774 v3915775
theorem v978943 : checked 19 978943 = true := join 19 978943 (by decide +kernel) v1957886 v1957887
theorem v489471 : checked 18 489471 = true := join 18 489471 (by decide +kernel) v978942 v978943
theorem v244735 : checked 17 244735 = true := join 17 244735 (by decide +kernel) v489470 v489471
theorem v122367 : checked 16 122367 = true := join 16 122367 (by decide +kernel) v244734 v244735
theorem v61183 : checked 15 61183 = true := join 15 61183 (by decide +kernel) v122366 v122367
theorem v30591 : checked 14 30591 = true := join 14 30591 (by decide +kernel) v61182 v61183
theorem v15295 : checked 13 15295 = true := join 13 15295 (by decide +kernel) v30590 v30591
theorem v1912 : checked 10 1912 = true := by decide +kernel
theorem v3826 : checked 11 3826 = true := by decide +kernel
theorem v7654 : checked 12 7654 = true := by decide +kernel
theorem v15310 : checked 13 15310 = true := by decide +kernel
theorem v30622 : checked 14 30622 = true := by decide +kernel
theorem v61246 : checked 15 61246 = true := by decide +kernel
theorem v122494 : checked 16 122494 = true := by decide +kernel
theorem v244990 : checked 17 244990 = true := by decide +kernel
theorem v489982 : checked 18 489982 = true := by decide +kernel
theorem v979966 : checked 19 979966 = true := by decide +kernel
theorem v1959934 : checked 20 1959934 = true := by decide +kernel
theorem v3919870 : checked 21 3919870 = true := by decide +kernel
theorem v7839742 : checked 22 7839742 = true := by decide +kernel
theorem v15679486 : checked 23 15679486 = true := by decide +kernel
theorem v31358974 : checked 24 31358974 = true := by decide +kernel
theorem v62717950 : checked 25 62717950 = true := by decide +kernel
theorem v125435902 : checked 26 125435902 = true := by decide +kernel
theorem v125435903 : checked 26 125435903 = true := by decide +kernel
theorem v62717951 : checked 25 62717951 = true := join 25 62717951 (by decide +kernel) v125435902 v125435903
theorem v31358975 : checked 24 31358975 = true := join 24 31358975 (by decide +kernel) v62717950 v62717951
theorem v15679487 : checked 23 15679487 = true := join 23 15679487 (by decide +kernel) v31358974 v31358975
theorem v7839743 : checked 22 7839743 = true := join 22 7839743 (by decide +kernel) v15679486 v15679487
theorem v3919871 : checked 21 3919871 = true := join 21 3919871 (by decide +kernel) v7839742 v7839743
theorem v1959935 : checked 20 1959935 = true := join 20 1959935 (by decide +kernel) v3919870 v3919871
theorem v979967 : checked 19 979967 = true := join 19 979967 (by decide +kernel) v1959934 v1959935
theorem v489983 : checked 18 489983 = true := join 18 489983 (by decide +kernel) v979966 v979967
theorem v244991 : checked 17 244991 = true := join 17 244991 (by decide +kernel) v489982 v489983
theorem v122495 : checked 16 122495 = true := join 16 122495 (by decide +kernel) v244990 v244991
theorem v61247 : checked 15 61247 = true := join 15 61247 (by decide +kernel) v122494 v122495
theorem v30623 : checked 14 30623 = true := join 14 30623 (by decide +kernel) v61246 v61247
theorem v15311 : checked 13 15311 = true := join 13 15311 (by decide +kernel) v30622 v30623
theorem v7655 : checked 12 7655 = true := join 12 7655 (by decide +kernel) v15310 v15311
theorem v3827 : checked 11 3827 = true := join 11 3827 (by decide +kernel) v7654 v7655
theorem v1913 : checked 10 1913 = true := join 10 1913 (by decide +kernel) v3826 v3827
theorem v956 : checked 9 956 = true := join 9 956 (by decide +kernel) v1912 v1913

end Erdos789
