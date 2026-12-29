import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v24568 : checked 14 24568 = true := by decide +kernel
theorem v49138 : checked 15 49138 = true := by decide +kernel
theorem v98278 : checked 16 98278 = true := by decide +kernel
theorem v196558 : checked 17 196558 = true := by decide +kernel
theorem v393118 : checked 18 393118 = true := by decide +kernel
theorem v786238 : checked 19 786238 = true := by decide +kernel
theorem v1572478 : checked 20 1572478 = true := by decide +kernel
theorem v3144958 : checked 21 3144958 = true := by decide +kernel
theorem v6289918 : checked 22 6289918 = true := by decide +kernel
theorem v12579838 : checked 23 12579838 = true := by decide +kernel
theorem v25159678 : checked 24 25159678 = true := by decide +kernel
theorem v50319358 : checked 25 50319358 = true := by decide +kernel
theorem v100638718 : checked 26 100638718 = true := by decide +kernel
theorem v100638719 : checked 26 100638719 = true := by decide +kernel
theorem v50319359 : checked 25 50319359 = true := join 25 50319359 (by decide +kernel) v100638718 v100638719
theorem v25159679 : checked 24 25159679 = true := join 24 25159679 (by decide +kernel) v50319358 v50319359
theorem v12579839 : checked 23 12579839 = true := join 23 12579839 (by decide +kernel) v25159678 v25159679
theorem v6289919 : checked 22 6289919 = true := join 22 6289919 (by decide +kernel) v12579838 v12579839
theorem v3144959 : checked 21 3144959 = true := join 21 3144959 (by decide +kernel) v6289918 v6289919
theorem v1572479 : checked 20 1572479 = true := join 20 1572479 (by decide +kernel) v3144958 v3144959
theorem v786239 : checked 19 786239 = true := join 19 786239 (by decide +kernel) v1572478 v1572479
theorem v393119 : checked 18 393119 = true := join 18 393119 (by decide +kernel) v786238 v786239
theorem v196559 : checked 17 196559 = true := join 17 196559 (by decide +kernel) v393118 v393119
theorem v98279 : checked 16 98279 = true := join 16 98279 (by decide +kernel) v196558 v196559
theorem v49139 : checked 15 49139 = true := join 15 49139 (by decide +kernel) v98278 v98279
theorem v24569 : checked 14 24569 = true := join 14 24569 (by decide +kernel) v49138 v49139
theorem v12284 : checked 13 12284 = true := join 13 12284 (by decide +kernel) v24568 v24569
theorem v49140 : checked 15 49140 = true := by decide +kernel
theorem v98282 : checked 16 98282 = true := by decide +kernel
theorem v196566 : checked 17 196566 = true := by decide +kernel
theorem v393134 : checked 18 393134 = true := by decide +kernel
theorem v786270 : checked 19 786270 = true := by decide +kernel
theorem v1572542 : checked 20 1572542 = true := by decide +kernel
theorem v3145086 : checked 21 3145086 = true := by decide +kernel
theorem v6290174 : checked 22 6290174 = true := by decide +kernel
theorem v12580350 : checked 23 12580350 = true := by decide +kernel
theorem v25160702 : checked 24 25160702 = true := by decide +kernel
theorem v50321406 : checked 25 50321406 = true := by decide +kernel
theorem v100642814 : checked 26 100642814 = true := by decide +kernel
theorem v201285630 : checked 27 201285630 = true := by decide +kernel
theorem v201285631 : checked 27 201285631 = true := by decide +kernel
theorem v100642815 : checked 26 100642815 = true := join 26 100642815 (by decide +kernel) v201285630 v201285631
theorem v50321407 : checked 25 50321407 = true := join 25 50321407 (by decide +kernel) v100642814 v100642815
theorem v25160703 : checked 24 25160703 = true := join 24 25160703 (by decide +kernel) v50321406 v50321407
theorem v12580351 : checked 23 12580351 = true := join 23 12580351 (by decide +kernel) v25160702 v25160703
theorem v6290175 : checked 22 6290175 = true := join 22 6290175 (by decide +kernel) v12580350 v12580351
theorem v3145087 : checked 21 3145087 = true := join 21 3145087 (by decide +kernel) v6290174 v6290175
theorem v1572543 : checked 20 1572543 = true := join 20 1572543 (by decide +kernel) v3145086 v3145087
theorem v786271 : checked 19 786271 = true := join 19 786271 (by decide +kernel) v1572542 v1572543
theorem v393135 : checked 18 393135 = true := join 18 393135 (by decide +kernel) v786270 v786271
theorem v196567 : checked 17 196567 = true := join 17 196567 (by decide +kernel) v393134 v393135
theorem v98283 : checked 16 98283 = true := join 16 98283 (by decide +kernel) v196566 v196567
theorem v49141 : checked 15 49141 = true := join 15 49141 (by decide +kernel) v98282 v98283
theorem v24570 : checked 14 24570 = true := join 14 24570 (by decide +kernel) v49140 v49141
theorem v98284 : checked 16 98284 = true := by decide +kernel
theorem v196570 : checked 17 196570 = true := by decide +kernel
theorem v393142 : checked 18 393142 = true := by decide +kernel
theorem v786286 : checked 19 786286 = true := by decide +kernel
theorem v1572574 : checked 20 1572574 = true := by decide +kernel
theorem v3145150 : checked 21 3145150 = true := by decide +kernel
theorem v6290302 : checked 22 6290302 = true := by decide +kernel
theorem v12580606 : checked 23 12580606 = true := by decide +kernel
theorem v25161214 : checked 24 25161214 = true := by decide +kernel
theorem v50322430 : checked 25 50322430 = true := by decide +kernel
theorem v50322431 : checked 25 50322431 = true := by decide +kernel
theorem v25161215 : checked 24 25161215 = true := join 24 25161215 (by decide +kernel) v50322430 v50322431
theorem v12580607 : checked 23 12580607 = true := join 23 12580607 (by decide +kernel) v25161214 v25161215
theorem v6290303 : checked 22 6290303 = true := join 22 6290303 (by decide +kernel) v12580606 v12580607
theorem v3145151 : checked 21 3145151 = true := join 21 3145151 (by decide +kernel) v6290302 v6290303
theorem v1572575 : checked 20 1572575 = true := join 20 1572575 (by decide +kernel) v3145150 v3145151
theorem v786287 : checked 19 786287 = true := join 19 786287 (by decide +kernel) v1572574 v1572575
theorem v393143 : checked 18 393143 = true := join 18 393143 (by decide +kernel) v786286 v786287
theorem v196571 : checked 17 196571 = true := join 17 196571 (by decide +kernel) v393142 v393143
theorem v98285 : checked 16 98285 = true := join 16 98285 (by decide +kernel) v196570 v196571
theorem v49142 : checked 15 49142 = true := join 15 49142 (by decide +kernel) v98284 v98285
theorem v196572 : checked 17 196572 = true := by decide +kernel
theorem v393146 : checked 18 393146 = true := by decide +kernel
theorem v786294 : checked 19 786294 = true := by decide +kernel
theorem v1572590 : checked 20 1572590 = true := by decide +kernel
theorem v3145182 : checked 21 3145182 = true := by decide +kernel
theorem v6290366 : checked 22 6290366 = true := by decide +kernel
theorem v12580734 : checked 23 12580734 = true := by decide +kernel
theorem v25161470 : checked 24 25161470 = true := by decide +kernel
theorem v50322942 : checked 25 50322942 = true := by decide +kernel
theorem v50322943 : checked 25 50322943 = true := by decide +kernel
theorem v25161471 : checked 24 25161471 = true := join 24 25161471 (by decide +kernel) v50322942 v50322943
theorem v12580735 : checked 23 12580735 = true := join 23 12580735 (by decide +kernel) v25161470 v25161471
theorem v6290367 : checked 22 6290367 = true := join 22 6290367 (by decide +kernel) v12580734 v12580735
theorem v3145183 : checked 21 3145183 = true := join 21 3145183 (by decide +kernel) v6290366 v6290367
theorem v1572591 : checked 20 1572591 = true := join 20 1572591 (by decide +kernel) v3145182 v3145183
theorem v786295 : checked 19 786295 = true := join 19 786295 (by decide +kernel) v1572590 v1572591
theorem v393147 : checked 18 393147 = true := join 18 393147 (by decide +kernel) v786294 v786295
theorem v196573 : checked 17 196573 = true := join 17 196573 (by decide +kernel) v393146 v393147
theorem v98286 : checked 16 98286 = true := join 16 98286 (by decide +kernel) v196572 v196573
theorem v393148 : checked 18 393148 = true := by decide +kernel
theorem v786298 : checked 19 786298 = true := by decide +kernel
theorem v1572598 : checked 20 1572598 = true := by decide +kernel
theorem v3145198 : checked 21 3145198 = true := by decide +kernel
theorem v6290398 : checked 22 6290398 = true := by decide +kernel
theorem v12580798 : checked 23 12580798 = true := by decide +kernel
theorem v25161598 : checked 24 25161598 = true := by decide +kernel
theorem v50323198 : checked 25 50323198 = true := by decide +kernel
theorem v50323199 : checked 25 50323199 = true := by decide +kernel
theorem v25161599 : checked 24 25161599 = true := join 24 25161599 (by decide +kernel) v50323198 v50323199
theorem v12580799 : checked 23 12580799 = true := join 23 12580799 (by decide +kernel) v25161598 v25161599
theorem v6290399 : checked 22 6290399 = true := join 22 6290399 (by decide +kernel) v12580798 v12580799
theorem v3145199 : checked 21 3145199 = true := join 21 3145199 (by decide +kernel) v6290398 v6290399
theorem v1572599 : checked 20 1572599 = true := join 20 1572599 (by decide +kernel) v3145198 v3145199
theorem v786299 : checked 19 786299 = true := join 19 786299 (by decide +kernel) v1572598 v1572599
theorem v393149 : checked 18 393149 = true := join 18 393149 (by decide +kernel) v786298 v786299
theorem v196574 : checked 17 196574 = true := join 17 196574 (by decide +kernel) v393148 v393149
theorem v786300 : checked 19 786300 = true := by decide +kernel
theorem v1572602 : checked 20 1572602 = true := by decide +kernel
theorem v3145206 : checked 21 3145206 = true := by decide +kernel
theorem v6290414 : checked 22 6290414 = true := by decide +kernel
theorem v12580830 : checked 23 12580830 = true := by decide +kernel
theorem v25161662 : checked 24 25161662 = true := by decide +kernel
theorem v50323326 : checked 25 50323326 = true := by decide +kernel
theorem v50323327 : checked 25 50323327 = true := by decide +kernel
theorem v25161663 : checked 24 25161663 = true := join 24 25161663 (by decide +kernel) v50323326 v50323327
theorem v12580831 : checked 23 12580831 = true := join 23 12580831 (by decide +kernel) v25161662 v25161663
theorem v6290415 : checked 22 6290415 = true := join 22 6290415 (by decide +kernel) v12580830 v12580831
theorem v3145207 : checked 21 3145207 = true := join 21 3145207 (by decide +kernel) v6290414 v6290415
theorem v1572603 : checked 20 1572603 = true := join 20 1572603 (by decide +kernel) v3145206 v3145207
theorem v786301 : checked 19 786301 = true := join 19 786301 (by decide +kernel) v1572602 v1572603
theorem v393150 : checked 18 393150 = true := join 18 393150 (by decide +kernel) v786300 v786301
theorem v1572604 : checked 20 1572604 = true := by decide +kernel
theorem v3145210 : checked 21 3145210 = true := by decide +kernel
theorem v6290422 : checked 22 6290422 = true := by decide +kernel
theorem v12580846 : checked 23 12580846 = true := by decide +kernel
theorem v25161694 : checked 24 25161694 = true := by decide +kernel
theorem v50323390 : checked 25 50323390 = true := by decide +kernel
theorem v50323391 : checked 25 50323391 = true := by decide +kernel
theorem v25161695 : checked 24 25161695 = true := join 24 25161695 (by decide +kernel) v50323390 v50323391
theorem v12580847 : checked 23 12580847 = true := join 23 12580847 (by decide +kernel) v25161694 v25161695
theorem v6290423 : checked 22 6290423 = true := join 22 6290423 (by decide +kernel) v12580846 v12580847
theorem v3145211 : checked 21 3145211 = true := join 21 3145211 (by decide +kernel) v6290422 v6290423
theorem v1572605 : checked 20 1572605 = true := join 20 1572605 (by decide +kernel) v3145210 v3145211
theorem v786302 : checked 19 786302 = true := join 19 786302 (by decide +kernel) v1572604 v1572605
theorem v3145212 : checked 21 3145212 = true := by decide +kernel
theorem v6290426 : checked 22 6290426 = true := by decide +kernel
theorem v12580854 : checked 23 12580854 = true := by decide +kernel
theorem v25161710 : checked 24 25161710 = true := by decide +kernel
theorem v25161711 : checked 24 25161711 = true := by decide +kernel
theorem v12580855 : checked 23 12580855 = true := join 23 12580855 (by decide +kernel) v25161710 v25161711
theorem v6290427 : checked 22 6290427 = true := join 22 6290427 (by decide +kernel) v12580854 v12580855
theorem v3145213 : checked 21 3145213 = true := join 21 3145213 (by decide +kernel) v6290426 v6290427
theorem v1572606 : checked 20 1572606 = true := join 20 1572606 (by decide +kernel) v3145212 v3145213
theorem v6290428 : checked 22 6290428 = true := by decide +kernel
theorem v12580858 : checked 23 12580858 = true := by decide +kernel
theorem v25161718 : checked 24 25161718 = true := by decide +kernel
theorem v50323438 : checked 25 50323438 = true := by decide +kernel
theorem v100646878 : checked 26 100646878 = true := by decide +kernel
theorem v100646879 : checked 26 100646879 = true := by decide +kernel
theorem v50323439 : checked 25 50323439 = true := join 25 50323439 (by decide +kernel) v100646878 v100646879
theorem v25161719 : checked 24 25161719 = true := join 24 25161719 (by decide +kernel) v50323438 v50323439
theorem v12580859 : checked 23 12580859 = true := join 23 12580859 (by decide +kernel) v25161718 v25161719
theorem v6290429 : checked 22 6290429 = true := join 22 6290429 (by decide +kernel) v12580858 v12580859
theorem v3145214 : checked 21 3145214 = true := join 21 3145214 (by decide +kernel) v6290428 v6290429
theorem v12580860 : checked 23 12580860 = true := by decide +kernel
theorem v25161722 : checked 24 25161722 = true := by decide +kernel
theorem v50323446 : checked 25 50323446 = true := by decide +kernel
theorem v100646894 : checked 26 100646894 = true := by decide +kernel
theorem v201293790 : checked 27 201293790 = true := by decide +kernel
theorem v201293791 : checked 27 201293791 = true := by decide +kernel
theorem v100646895 : checked 26 100646895 = true := join 26 100646895 (by decide +kernel) v201293790 v201293791
theorem v50323447 : checked 25 50323447 = true := join 25 50323447 (by decide +kernel) v100646894 v100646895
theorem v25161723 : checked 24 25161723 = true := join 24 25161723 (by decide +kernel) v50323446 v50323447
theorem v12580861 : checked 23 12580861 = true := join 23 12580861 (by decide +kernel) v25161722 v25161723
theorem v6290430 : checked 22 6290430 = true := join 22 6290430 (by decide +kernel) v12580860 v12580861
theorem v25161724 : checked 24 25161724 = true := by decide +kernel
theorem v50323450 : checked 25 50323450 = true := by decide +kernel
theorem v100646902 : checked 26 100646902 = true := by decide +kernel
theorem v201293806 : checked 27 201293806 = true := by decide +kernel
theorem v402587614 : checked 28 402587614 = true := by decide +kernel
theorem v402587615 : checked 28 402587615 = true := by decide +kernel
theorem v201293807 : checked 27 201293807 = true := join 27 201293807 (by decide +kernel) v402587614 v402587615
theorem v100646903 : checked 26 100646903 = true := join 26 100646903 (by decide +kernel) v201293806 v201293807
theorem v50323451 : checked 25 50323451 = true := join 25 50323451 (by decide +kernel) v100646902 v100646903
theorem v25161725 : checked 24 25161725 = true := join 24 25161725 (by decide +kernel) v50323450 v50323451
theorem v12580862 : checked 23 12580862 = true := join 23 12580862 (by decide +kernel) v25161724 v25161725
theorem v50323452 : checked 25 50323452 = true := by decide +kernel
theorem v100646906 : checked 26 100646906 = true := by decide +kernel
theorem v201293814 : checked 27 201293814 = true := by decide +kernel
theorem v201293815 : checked 27 201293815 = true := by decide +kernel
theorem v100646907 : checked 26 100646907 = true := join 26 100646907 (by decide +kernel) v201293814 v201293815
theorem v50323453 : checked 25 50323453 = true := join 25 50323453 (by decide +kernel) v100646906 v100646907
theorem v25161726 : checked 24 25161726 = true := join 24 25161726 (by decide +kernel) v50323452 v50323453
theorem v100646908 : checked 26 100646908 = true := by decide +kernel
theorem v201293818 : checked 27 201293818 = true := by decide +kernel
theorem v402587638 : checked 28 402587638 = true := by decide +kernel
theorem v805175278 : checked 29 805175278 = true := by decide +kernel
theorem v805175279 : checked 29 805175279 = true := by decide +kernel
theorem v402587639 : checked 28 402587639 = true := join 28 402587639 (by decide +kernel) v805175278 v805175279
theorem v201293819 : checked 27 201293819 = true := join 27 201293819 (by decide +kernel) v402587638 v402587639
theorem v100646909 : checked 26 100646909 = true := join 26 100646909 (by decide +kernel) v201293818 v201293819
theorem v50323454 : checked 25 50323454 = true := join 25 50323454 (by decide +kernel) v100646908 v100646909
theorem v201293820 : checked 27 201293820 = true := by decide +kernel
theorem v201293821 : checked 27 201293821 = true := by decide +kernel
theorem v100646910 : checked 26 100646910 = true := join 26 100646910 (by decide +kernel) v201293820 v201293821
theorem v201293822 : checked 27 201293822 = true := by decide +kernel
theorem v402587646 : checked 28 402587646 = true := by decide +kernel
theorem v805175294 : checked 29 805175294 = true := by decide +kernel
theorem v1610350590 : checked 30 1610350590 = true := by decide +kernel
theorem v3220701182 : checked 31 3220701182 = true := by decide +kernel
theorem v6441402366 : checked 32 6441402366 = true := by decide +kernel
theorem v12882804734 : checked 33 12882804734 = true := by decide +kernel
theorem v25765609470 : checked 34 25765609470 = true := by decide +kernel
theorem v51531218942 : checked 35 51531218942 = true := by decide +kernel
theorem v103062437886 : checked 36 103062437886 = true := by decide +kernel
theorem v206124875774 : checked 37 206124875774 = true := by decide +kernel
theorem v412249751550 : checked 38 412249751550 = true := by decide +kernel
theorem v824499503102 : checked 39 824499503102 = true := by decide +kernel
theorem v1648999006206 : checked 40 1648999006206 = true := by decide +kernel
theorem v3297998012414 : checked 41 3297998012414 = true := by decide +kernel
theorem v6595996024830 : checked 42 6595996024830 = true := by decide +kernel
theorem v13191992049662 : checked 43 13191992049662 = true := by decide +kernel
theorem v26383984099326 : checked 44 26383984099326 = true := by decide +kernel
theorem v52767968198654 : checked 45 52767968198654 = true := by decide +kernel
theorem v105535936397310 : checked 46 105535936397310 = true := by decide +kernel
theorem v105535936397311 : checked 46 105535936397311 = true := by decide +kernel
theorem v52767968198655 : checked 45 52767968198655 = true := join 45 52767968198655 (by decide +kernel) v105535936397310 v105535936397311
theorem v26383984099327 : checked 44 26383984099327 = true := join 44 26383984099327 (by decide +kernel) v52767968198654 v52767968198655
theorem v13191992049663 : checked 43 13191992049663 = true := join 43 13191992049663 (by decide +kernel) v26383984099326 v26383984099327
theorem v6595996024831 : checked 42 6595996024831 = true := join 42 6595996024831 (by decide +kernel) v13191992049662 v13191992049663
theorem v3297998012415 : checked 41 3297998012415 = true := join 41 3297998012415 (by decide +kernel) v6595996024830 v6595996024831
theorem v1648999006207 : checked 40 1648999006207 = true := join 40 1648999006207 (by decide +kernel) v3297998012414 v3297998012415
theorem v824499503103 : checked 39 824499503103 = true := join 39 824499503103 (by decide +kernel) v1648999006206 v1648999006207
theorem v412249751551 : checked 38 412249751551 = true := join 38 412249751551 (by decide +kernel) v824499503102 v824499503103
theorem v206124875775 : checked 37 206124875775 = true := join 37 206124875775 (by decide +kernel) v412249751550 v412249751551
theorem v103062437887 : checked 36 103062437887 = true := join 36 103062437887 (by decide +kernel) v206124875774 v206124875775
theorem v51531218943 : checked 35 51531218943 = true := join 35 51531218943 (by decide +kernel) v103062437886 v103062437887
theorem v25765609471 : checked 34 25765609471 = true := join 34 25765609471 (by decide +kernel) v51531218942 v51531218943
theorem v12882804735 : checked 33 12882804735 = true := join 33 12882804735 (by decide +kernel) v25765609470 v25765609471
theorem v6441402367 : checked 32 6441402367 = true := join 32 6441402367 (by decide +kernel) v12882804734 v12882804735
theorem v3220701183 : checked 31 3220701183 = true := join 31 3220701183 (by decide +kernel) v6441402366 v6441402367
theorem v1610350591 : checked 30 1610350591 = true := join 30 1610350591 (by decide +kernel) v3220701182 v3220701183
theorem v805175295 : checked 29 805175295 = true := join 29 805175295 (by decide +kernel) v1610350590 v1610350591
theorem v402587647 : checked 28 402587647 = true := join 28 402587647 (by decide +kernel) v805175294 v805175295
theorem v201293823 : checked 27 201293823 = true := join 27 201293823 (by decide +kernel) v402587646 v402587647
theorem v100646911 : checked 26 100646911 = true := join 26 100646911 (by decide +kernel) v201293822 v201293823
theorem v50323455 : checked 25 50323455 = true := join 25 50323455 (by decide +kernel) v100646910 v100646911
theorem v25161727 : checked 24 25161727 = true := join 24 25161727 (by decide +kernel) v50323454 v50323455
theorem v12580863 : checked 23 12580863 = true := join 23 12580863 (by decide +kernel) v25161726 v25161727
theorem v6290431 : checked 22 6290431 = true := join 22 6290431 (by decide +kernel) v12580862 v12580863
theorem v3145215 : checked 21 3145215 = true := join 21 3145215 (by decide +kernel) v6290430 v6290431
theorem v1572607 : checked 20 1572607 = true := join 20 1572607 (by decide +kernel) v3145214 v3145215
theorem v786303 : checked 19 786303 = true := join 19 786303 (by decide +kernel) v1572606 v1572607
theorem v393151 : checked 18 393151 = true := join 18 393151 (by decide +kernel) v786302 v786303
theorem v196575 : checked 17 196575 = true := join 17 196575 (by decide +kernel) v393150 v393151
theorem v98287 : checked 16 98287 = true := join 16 98287 (by decide +kernel) v196574 v196575
theorem v49143 : checked 15 49143 = true := join 15 49143 (by decide +kernel) v98286 v98287
theorem v24571 : checked 14 24571 = true := join 14 24571 (by decide +kernel) v49142 v49143
theorem v12285 : checked 13 12285 = true := join 13 12285 (by decide +kernel) v24570 v24571
theorem v6142 : checked 12 6142 = true := join 12 6142 (by decide +kernel) v12284 v12285

end Erdos789
