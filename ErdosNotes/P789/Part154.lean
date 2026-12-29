import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v2147483612 : checked 30 2147483612 = true := by decide +kernel
theorem v4294967226 : checked 31 4294967226 = true := by decide +kernel
theorem v8589934454 : checked 32 8589934454 = true := by decide +kernel
theorem v17179868910 : checked 33 17179868910 = true := by decide +kernel
theorem v34359737822 : checked 34 34359737822 = true := by decide +kernel
theorem v68719475646 : checked 35 68719475646 = true := by decide +kernel
theorem v137438951294 : checked 36 137438951294 = true := by decide +kernel
theorem v274877902590 : checked 37 274877902590 = true := by decide +kernel
theorem v549755805182 : checked 38 549755805182 = true := by decide +kernel
theorem v1099511610366 : checked 39 1099511610366 = true := by decide +kernel
theorem v2199023220734 : checked 40 2199023220734 = true := by decide +kernel
theorem v4398046441470 : checked 41 4398046441470 = true := by decide +kernel
theorem v4398046441471 : checked 41 4398046441471 = true := by decide +kernel
theorem v2199023220735 : checked 40 2199023220735 = true := join 40 2199023220735 (by decide +kernel) v4398046441470 v4398046441471
theorem v1099511610367 : checked 39 1099511610367 = true := join 39 1099511610367 (by decide +kernel) v2199023220734 v2199023220735
theorem v549755805183 : checked 38 549755805183 = true := join 38 549755805183 (by decide +kernel) v1099511610366 v1099511610367
theorem v274877902591 : checked 37 274877902591 = true := join 37 274877902591 (by decide +kernel) v549755805182 v549755805183
theorem v137438951295 : checked 36 137438951295 = true := join 36 137438951295 (by decide +kernel) v274877902590 v274877902591
theorem v68719475647 : checked 35 68719475647 = true := join 35 68719475647 (by decide +kernel) v137438951294 v137438951295
theorem v34359737823 : checked 34 34359737823 = true := join 34 34359737823 (by decide +kernel) v68719475646 v68719475647
theorem v17179868911 : checked 33 17179868911 = true := join 33 17179868911 (by decide +kernel) v34359737822 v34359737823
theorem v8589934455 : checked 32 8589934455 = true := join 32 8589934455 (by decide +kernel) v17179868910 v17179868911
theorem v4294967227 : checked 31 4294967227 = true := join 31 4294967227 (by decide +kernel) v8589934454 v8589934455
theorem v2147483613 : checked 30 2147483613 = true := join 30 2147483613 (by decide +kernel) v4294967226 v4294967227
theorem v1073741806 : checked 29 1073741806 = true := join 29 1073741806 (by decide +kernel) v2147483612 v2147483613
theorem v4294967228 : checked 31 4294967228 = true := by decide +kernel
theorem v8589934458 : checked 32 8589934458 = true := by decide +kernel
theorem v17179868918 : checked 33 17179868918 = true := by decide +kernel
theorem v34359737838 : checked 34 34359737838 = true := by decide +kernel
theorem v68719475678 : checked 35 68719475678 = true := by decide +kernel
theorem v137438951358 : checked 36 137438951358 = true := by decide +kernel
theorem v274877902718 : checked 37 274877902718 = true := by decide +kernel
theorem v549755805438 : checked 38 549755805438 = true := by decide +kernel
theorem v1099511610878 : checked 39 1099511610878 = true := by decide +kernel
theorem v2199023221758 : checked 40 2199023221758 = true := by decide +kernel
theorem v4398046443518 : checked 41 4398046443518 = true := by decide +kernel
theorem v4398046443519 : checked 41 4398046443519 = true := by decide +kernel
theorem v2199023221759 : checked 40 2199023221759 = true := join 40 2199023221759 (by decide +kernel) v4398046443518 v4398046443519
theorem v1099511610879 : checked 39 1099511610879 = true := join 39 1099511610879 (by decide +kernel) v2199023221758 v2199023221759
theorem v549755805439 : checked 38 549755805439 = true := join 38 549755805439 (by decide +kernel) v1099511610878 v1099511610879
theorem v274877902719 : checked 37 274877902719 = true := join 37 274877902719 (by decide +kernel) v549755805438 v549755805439
theorem v137438951359 : checked 36 137438951359 = true := join 36 137438951359 (by decide +kernel) v274877902718 v274877902719
theorem v68719475679 : checked 35 68719475679 = true := join 35 68719475679 (by decide +kernel) v137438951358 v137438951359
theorem v34359737839 : checked 34 34359737839 = true := join 34 34359737839 (by decide +kernel) v68719475678 v68719475679
theorem v17179868919 : checked 33 17179868919 = true := join 33 17179868919 (by decide +kernel) v34359737838 v34359737839
theorem v8589934459 : checked 32 8589934459 = true := join 32 8589934459 (by decide +kernel) v17179868918 v17179868919
theorem v4294967229 : checked 31 4294967229 = true := join 31 4294967229 (by decide +kernel) v8589934458 v8589934459
theorem v2147483614 : checked 30 2147483614 = true := join 30 2147483614 (by decide +kernel) v4294967228 v4294967229
theorem v8589934460 : checked 32 8589934460 = true := by decide +kernel
theorem v17179868922 : checked 33 17179868922 = true := by decide +kernel
theorem v34359737846 : checked 34 34359737846 = true := by decide +kernel
theorem v68719475694 : checked 35 68719475694 = true := by decide +kernel
theorem v137438951390 : checked 36 137438951390 = true := by decide +kernel
theorem v274877902782 : checked 37 274877902782 = true := by decide +kernel
theorem v549755805566 : checked 38 549755805566 = true := by decide +kernel
theorem v1099511611134 : checked 39 1099511611134 = true := by decide +kernel
theorem v2199023222270 : checked 40 2199023222270 = true := by decide +kernel
theorem v4398046444542 : checked 41 4398046444542 = true := by decide +kernel
theorem v8796092889086 : checked 42 8796092889086 = true := by decide +kernel
theorem v17592185778174 : checked 43 17592185778174 = true := by decide +kernel
theorem v17592185778175 : checked 43 17592185778175 = true := by decide +kernel
theorem v8796092889087 : checked 42 8796092889087 = true := join 42 8796092889087 (by decide +kernel) v17592185778174 v17592185778175
theorem v4398046444543 : checked 41 4398046444543 = true := join 41 4398046444543 (by decide +kernel) v8796092889086 v8796092889087
theorem v2199023222271 : checked 40 2199023222271 = true := join 40 2199023222271 (by decide +kernel) v4398046444542 v4398046444543
theorem v1099511611135 : checked 39 1099511611135 = true := join 39 1099511611135 (by decide +kernel) v2199023222270 v2199023222271
theorem v549755805567 : checked 38 549755805567 = true := join 38 549755805567 (by decide +kernel) v1099511611134 v1099511611135
theorem v274877902783 : checked 37 274877902783 = true := join 37 274877902783 (by decide +kernel) v549755805566 v549755805567
theorem v137438951391 : checked 36 137438951391 = true := join 36 137438951391 (by decide +kernel) v274877902782 v274877902783
theorem v68719475695 : checked 35 68719475695 = true := join 35 68719475695 (by decide +kernel) v137438951390 v137438951391
theorem v34359737847 : checked 34 34359737847 = true := join 34 34359737847 (by decide +kernel) v68719475694 v68719475695
theorem v17179868923 : checked 33 17179868923 = true := join 33 17179868923 (by decide +kernel) v34359737846 v34359737847
theorem v8589934461 : checked 32 8589934461 = true := join 32 8589934461 (by decide +kernel) v17179868922 v17179868923
theorem v4294967230 : checked 31 4294967230 = true := join 31 4294967230 (by decide +kernel) v8589934460 v8589934461
theorem v17179868924 : checked 33 17179868924 = true := by decide +kernel
theorem v34359737850 : checked 34 34359737850 = true := by decide +kernel
theorem v68719475702 : checked 35 68719475702 = true := by decide +kernel
theorem v137438951406 : checked 36 137438951406 = true := by decide +kernel
theorem v274877902814 : checked 37 274877902814 = true := by decide +kernel
theorem v549755805630 : checked 38 549755805630 = true := by decide +kernel
theorem v1099511611262 : checked 39 1099511611262 = true := by decide +kernel
theorem v2199023222526 : checked 40 2199023222526 = true := by decide +kernel
theorem v4398046445054 : checked 41 4398046445054 = true := by decide +kernel
theorem v8796092890110 : checked 42 8796092890110 = true := by decide +kernel
theorem v8796092890111 : checked 42 8796092890111 = true := by decide +kernel
theorem v4398046445055 : checked 41 4398046445055 = true := join 41 4398046445055 (by decide +kernel) v8796092890110 v8796092890111
theorem v2199023222527 : checked 40 2199023222527 = true := join 40 2199023222527 (by decide +kernel) v4398046445054 v4398046445055
theorem v1099511611263 : checked 39 1099511611263 = true := join 39 1099511611263 (by decide +kernel) v2199023222526 v2199023222527
theorem v549755805631 : checked 38 549755805631 = true := join 38 549755805631 (by decide +kernel) v1099511611262 v1099511611263
theorem v274877902815 : checked 37 274877902815 = true := join 37 274877902815 (by decide +kernel) v549755805630 v549755805631
theorem v137438951407 : checked 36 137438951407 = true := join 36 137438951407 (by decide +kernel) v274877902814 v274877902815
theorem v68719475703 : checked 35 68719475703 = true := join 35 68719475703 (by decide +kernel) v137438951406 v137438951407
theorem v34359737851 : checked 34 34359737851 = true := join 34 34359737851 (by decide +kernel) v68719475702 v68719475703
theorem v17179868925 : checked 33 17179868925 = true := join 33 17179868925 (by decide +kernel) v34359737850 v34359737851
theorem v8589934462 : checked 32 8589934462 = true := join 32 8589934462 (by decide +kernel) v17179868924 v17179868925
theorem v34359737852 : checked 34 34359737852 = true := by decide +kernel
theorem v68719475706 : checked 35 68719475706 = true := by decide +kernel
theorem v137438951414 : checked 36 137438951414 = true := by decide +kernel
theorem v274877902830 : checked 37 274877902830 = true := by decide +kernel
theorem v549755805662 : checked 38 549755805662 = true := by decide +kernel
theorem v1099511611326 : checked 39 1099511611326 = true := by decide +kernel
theorem v2199023222654 : checked 40 2199023222654 = true := by decide +kernel
theorem v4398046445310 : checked 41 4398046445310 = true := by decide +kernel
theorem v8796092890622 : checked 42 8796092890622 = true := by decide +kernel
theorem v8796092890623 : checked 42 8796092890623 = true := by decide +kernel
theorem v4398046445311 : checked 41 4398046445311 = true := join 41 4398046445311 (by decide +kernel) v8796092890622 v8796092890623
theorem v2199023222655 : checked 40 2199023222655 = true := join 40 2199023222655 (by decide +kernel) v4398046445310 v4398046445311
theorem v1099511611327 : checked 39 1099511611327 = true := join 39 1099511611327 (by decide +kernel) v2199023222654 v2199023222655
theorem v549755805663 : checked 38 549755805663 = true := join 38 549755805663 (by decide +kernel) v1099511611326 v1099511611327
theorem v274877902831 : checked 37 274877902831 = true := join 37 274877902831 (by decide +kernel) v549755805662 v549755805663
theorem v137438951415 : checked 36 137438951415 = true := join 36 137438951415 (by decide +kernel) v274877902830 v274877902831
theorem v68719475707 : checked 35 68719475707 = true := join 35 68719475707 (by decide +kernel) v137438951414 v137438951415
theorem v34359737853 : checked 34 34359737853 = true := join 34 34359737853 (by decide +kernel) v68719475706 v68719475707
theorem v17179868926 : checked 33 17179868926 = true := join 33 17179868926 (by decide +kernel) v34359737852 v34359737853
theorem v68719475708 : checked 35 68719475708 = true := by decide +kernel
theorem v137438951418 : checked 36 137438951418 = true := by decide +kernel
theorem v274877902838 : checked 37 274877902838 = true := by decide +kernel
theorem v549755805678 : checked 38 549755805678 = true := by decide +kernel
theorem v1099511611358 : checked 39 1099511611358 = true := by decide +kernel
theorem v2199023222718 : checked 40 2199023222718 = true := by decide +kernel
theorem v4398046445438 : checked 41 4398046445438 = true := by decide +kernel
theorem v8796092890878 : checked 42 8796092890878 = true := by decide +kernel
theorem v8796092890879 : checked 42 8796092890879 = true := by decide +kernel
theorem v4398046445439 : checked 41 4398046445439 = true := join 41 4398046445439 (by decide +kernel) v8796092890878 v8796092890879
theorem v2199023222719 : checked 40 2199023222719 = true := join 40 2199023222719 (by decide +kernel) v4398046445438 v4398046445439
theorem v1099511611359 : checked 39 1099511611359 = true := join 39 1099511611359 (by decide +kernel) v2199023222718 v2199023222719
theorem v549755805679 : checked 38 549755805679 = true := join 38 549755805679 (by decide +kernel) v1099511611358 v1099511611359
theorem v274877902839 : checked 37 274877902839 = true := join 37 274877902839 (by decide +kernel) v549755805678 v549755805679
theorem v137438951419 : checked 36 137438951419 = true := join 36 137438951419 (by decide +kernel) v274877902838 v274877902839
theorem v68719475709 : checked 35 68719475709 = true := join 35 68719475709 (by decide +kernel) v137438951418 v137438951419
theorem v34359737854 : checked 34 34359737854 = true := join 34 34359737854 (by decide +kernel) v68719475708 v68719475709
theorem v137438951420 : checked 36 137438951420 = true := by decide +kernel
theorem v274877902842 : checked 37 274877902842 = true := by decide +kernel
theorem v549755805686 : checked 38 549755805686 = true := by decide +kernel
theorem v1099511611374 : checked 39 1099511611374 = true := by decide +kernel
theorem v2199023222750 : checked 40 2199023222750 = true := by decide +kernel
theorem v4398046445502 : checked 41 4398046445502 = true := by decide +kernel
theorem v8796092891006 : checked 42 8796092891006 = true := by decide +kernel
theorem v17592185782014 : checked 43 17592185782014 = true := by decide +kernel
theorem v17592185782015 : checked 43 17592185782015 = true := by decide +kernel
theorem v8796092891007 : checked 42 8796092891007 = true := join 42 8796092891007 (by decide +kernel) v17592185782014 v17592185782015
theorem v4398046445503 : checked 41 4398046445503 = true := join 41 4398046445503 (by decide +kernel) v8796092891006 v8796092891007
theorem v2199023222751 : checked 40 2199023222751 = true := join 40 2199023222751 (by decide +kernel) v4398046445502 v4398046445503
theorem v1099511611375 : checked 39 1099511611375 = true := join 39 1099511611375 (by decide +kernel) v2199023222750 v2199023222751
theorem v549755805687 : checked 38 549755805687 = true := join 38 549755805687 (by decide +kernel) v1099511611374 v1099511611375
theorem v274877902843 : checked 37 274877902843 = true := join 37 274877902843 (by decide +kernel) v549755805686 v549755805687
theorem v137438951421 : checked 36 137438951421 = true := join 36 137438951421 (by decide +kernel) v274877902842 v274877902843
theorem v68719475710 : checked 35 68719475710 = true := join 35 68719475710 (by decide +kernel) v137438951420 v137438951421
theorem v274877902844 : checked 37 274877902844 = true := by decide +kernel
theorem v549755805690 : checked 38 549755805690 = true := by decide +kernel
theorem v1099511611382 : checked 39 1099511611382 = true := by decide +kernel
theorem v2199023222766 : checked 40 2199023222766 = true := by decide +kernel
theorem v4398046445534 : checked 41 4398046445534 = true := by decide +kernel
theorem v8796092891070 : checked 42 8796092891070 = true := by decide +kernel
theorem v8796092891071 : checked 42 8796092891071 = true := by decide +kernel
theorem v4398046445535 : checked 41 4398046445535 = true := join 41 4398046445535 (by decide +kernel) v8796092891070 v8796092891071
theorem v2199023222767 : checked 40 2199023222767 = true := join 40 2199023222767 (by decide +kernel) v4398046445534 v4398046445535
theorem v1099511611383 : checked 39 1099511611383 = true := join 39 1099511611383 (by decide +kernel) v2199023222766 v2199023222767
theorem v549755805691 : checked 38 549755805691 = true := join 38 549755805691 (by decide +kernel) v1099511611382 v1099511611383
theorem v274877902845 : checked 37 274877902845 = true := join 37 274877902845 (by decide +kernel) v549755805690 v549755805691
theorem v137438951422 : checked 36 137438951422 = true := join 36 137438951422 (by decide +kernel) v274877902844 v274877902845
theorem v549755805692 : checked 38 549755805692 = true := by decide +kernel
theorem v1099511611386 : checked 39 1099511611386 = true := by decide +kernel
theorem v2199023222774 : checked 40 2199023222774 = true := by decide +kernel
theorem v4398046445550 : checked 41 4398046445550 = true := by decide +kernel
theorem v8796092891102 : checked 42 8796092891102 = true := by decide +kernel
theorem v17592185782206 : checked 43 17592185782206 = true := by decide +kernel
theorem v17592185782207 : checked 43 17592185782207 = true := by decide +kernel
theorem v8796092891103 : checked 42 8796092891103 = true := join 42 8796092891103 (by decide +kernel) v17592185782206 v17592185782207
theorem v4398046445551 : checked 41 4398046445551 = true := join 41 4398046445551 (by decide +kernel) v8796092891102 v8796092891103
theorem v2199023222775 : checked 40 2199023222775 = true := join 40 2199023222775 (by decide +kernel) v4398046445550 v4398046445551
theorem v1099511611387 : checked 39 1099511611387 = true := join 39 1099511611387 (by decide +kernel) v2199023222774 v2199023222775
theorem v549755805693 : checked 38 549755805693 = true := join 38 549755805693 (by decide +kernel) v1099511611386 v1099511611387
theorem v274877902846 : checked 37 274877902846 = true := join 37 274877902846 (by decide +kernel) v549755805692 v549755805693
theorem v1099511611388 : checked 39 1099511611388 = true := by decide +kernel
theorem v2199023222778 : checked 40 2199023222778 = true := by decide +kernel
theorem v4398046445558 : checked 41 4398046445558 = true := by decide +kernel
theorem v4398046445559 : checked 41 4398046445559 = true := by decide +kernel
theorem v2199023222779 : checked 40 2199023222779 = true := join 40 2199023222779 (by decide +kernel) v4398046445558 v4398046445559
theorem v1099511611389 : checked 39 1099511611389 = true := join 39 1099511611389 (by decide +kernel) v2199023222778 v2199023222779
theorem v549755805694 : checked 38 549755805694 = true := join 38 549755805694 (by decide +kernel) v1099511611388 v1099511611389
theorem v2199023222780 : checked 40 2199023222780 = true := by decide +kernel
theorem v4398046445562 : checked 41 4398046445562 = true := by decide +kernel
theorem v8796092891126 : checked 42 8796092891126 = true := by decide +kernel
theorem v8796092891127 : checked 42 8796092891127 = true := by decide +kernel
theorem v4398046445563 : checked 41 4398046445563 = true := join 41 4398046445563 (by decide +kernel) v8796092891126 v8796092891127
theorem v2199023222781 : checked 40 2199023222781 = true := join 40 2199023222781 (by decide +kernel) v4398046445562 v4398046445563
theorem v1099511611390 : checked 39 1099511611390 = true := join 39 1099511611390 (by decide +kernel) v2199023222780 v2199023222781
theorem v4398046445564 : checked 41 4398046445564 = true := by decide +kernel
theorem v8796092891130 : checked 42 8796092891130 = true := by decide +kernel
theorem v17592185782262 : checked 43 17592185782262 = true := by decide +kernel
theorem v17592185782263 : checked 43 17592185782263 = true := by decide +kernel
theorem v8796092891131 : checked 42 8796092891131 = true := join 42 8796092891131 (by decide +kernel) v17592185782262 v17592185782263
theorem v4398046445565 : checked 41 4398046445565 = true := join 41 4398046445565 (by decide +kernel) v8796092891130 v8796092891131
theorem v2199023222782 : checked 40 2199023222782 = true := join 40 2199023222782 (by decide +kernel) v4398046445564 v4398046445565
theorem v8796092891132 : checked 42 8796092891132 = true := by decide +kernel
theorem v17592185782266 : checked 43 17592185782266 = true := by decide +kernel
theorem v35184371564534 : checked 44 35184371564534 = true := by decide +kernel
theorem v35184371564535 : checked 44 35184371564535 = true := by decide +kernel
theorem v17592185782267 : checked 43 17592185782267 = true := join 43 17592185782267 (by decide +kernel) v35184371564534 v35184371564535
theorem v8796092891133 : checked 42 8796092891133 = true := join 42 8796092891133 (by decide +kernel) v17592185782266 v17592185782267
theorem v4398046445566 : checked 41 4398046445566 = true := join 41 4398046445566 (by decide +kernel) v8796092891132 v8796092891133
theorem v17592185782268 : checked 43 17592185782268 = true := by decide +kernel
theorem v35184371564538 : checked 44 35184371564538 = true := by decide +kernel
theorem v35184371564539 : checked 44 35184371564539 = true := by decide +kernel
theorem v17592185782269 : checked 43 17592185782269 = true := join 43 17592185782269 (by decide +kernel) v35184371564538 v35184371564539
theorem v8796092891134 : checked 42 8796092891134 = true := join 42 8796092891134 (by decide +kernel) v17592185782268 v17592185782269
theorem v17592185782270 : checked 43 17592185782270 = true := by decide +kernel
theorem v35184371564542 : checked 44 35184371564542 = true := by decide +kernel
theorem v140737486258172 : checked 46 140737486258172 = true := by decide +kernel
theorem v140737486258173 : checked 46 140737486258173 = true := by decide +kernel
theorem v70368743129086 : checked 45 70368743129086 = true := join 45 70368743129086 (by decide +kernel) v140737486258172 v140737486258173
theorem v140737486258174 : checked 46 140737486258174 = true := by decide +kernel
theorem v281474972516350 : checked 47 281474972516350 = true := by decide +kernel
theorem v562949945032702 : checked 48 562949945032702 = true := by decide +kernel
theorem v1125899890065406 : checked 49 1125899890065406 = true := by decide +kernel
theorem v2251799780130814 : checked 50 2251799780130814 = true := by decide +kernel
theorem v4503599560261630 : checked 51 4503599560261630 = true := by decide +kernel
theorem v9007199120523262 : checked 52 9007199120523262 = true := by decide +kernel
theorem v18014398241046526 : checked 53 18014398241046526 = true := by decide +kernel
theorem v36028796482093054 : checked 54 36028796482093054 = true := by decide +kernel
theorem v36028796482093055 : checked 54 36028796482093055 = true := by decide +kernel
theorem v18014398241046527 : checked 53 18014398241046527 = true := join 53 18014398241046527 (by decide +kernel) v36028796482093054 v36028796482093055
theorem v9007199120523263 : checked 52 9007199120523263 = true := join 52 9007199120523263 (by decide +kernel) v18014398241046526 v18014398241046527
theorem v4503599560261631 : checked 51 4503599560261631 = true := join 51 4503599560261631 (by decide +kernel) v9007199120523262 v9007199120523263
theorem v2251799780130815 : checked 50 2251799780130815 = true := join 50 2251799780130815 (by decide +kernel) v4503599560261630 v4503599560261631
theorem v1125899890065407 : checked 49 1125899890065407 = true := join 49 1125899890065407 (by decide +kernel) v2251799780130814 v2251799780130815
theorem v562949945032703 : checked 48 562949945032703 = true := join 48 562949945032703 (by decide +kernel) v1125899890065406 v1125899890065407
theorem v281474972516351 : checked 47 281474972516351 = true := join 47 281474972516351 (by decide +kernel) v562949945032702 v562949945032703
theorem v140737486258175 : checked 46 140737486258175 = true := join 46 140737486258175 (by decide +kernel) v281474972516350 v281474972516351
theorem v70368743129087 : checked 45 70368743129087 = true := join 45 70368743129087 (by decide +kernel) v140737486258174 v140737486258175
theorem v35184371564543 : checked 44 35184371564543 = true := join 44 35184371564543 (by decide +kernel) v70368743129086 v70368743129087
theorem v17592185782271 : checked 43 17592185782271 = true := join 43 17592185782271 (by decide +kernel) v35184371564542 v35184371564543
theorem v8796092891135 : checked 42 8796092891135 = true := join 42 8796092891135 (by decide +kernel) v17592185782270 v17592185782271
theorem v4398046445567 : checked 41 4398046445567 = true := join 41 4398046445567 (by decide +kernel) v8796092891134 v8796092891135
theorem v2199023222783 : checked 40 2199023222783 = true := join 40 2199023222783 (by decide +kernel) v4398046445566 v4398046445567
theorem v1099511611391 : checked 39 1099511611391 = true := join 39 1099511611391 (by decide +kernel) v2199023222782 v2199023222783
theorem v549755805695 : checked 38 549755805695 = true := join 38 549755805695 (by decide +kernel) v1099511611390 v1099511611391
theorem v274877902847 : checked 37 274877902847 = true := join 37 274877902847 (by decide +kernel) v549755805694 v549755805695
theorem v137438951423 : checked 36 137438951423 = true := join 36 137438951423 (by decide +kernel) v274877902846 v274877902847
theorem v68719475711 : checked 35 68719475711 = true := join 35 68719475711 (by decide +kernel) v137438951422 v137438951423
theorem v34359737855 : checked 34 34359737855 = true := join 34 34359737855 (by decide +kernel) v68719475710 v68719475711
theorem v17179868927 : checked 33 17179868927 = true := join 33 17179868927 (by decide +kernel) v34359737854 v34359737855
theorem v8589934463 : checked 32 8589934463 = true := join 32 8589934463 (by decide +kernel) v17179868926 v17179868927
theorem v4294967231 : checked 31 4294967231 = true := join 31 4294967231 (by decide +kernel) v8589934462 v8589934463
theorem v2147483615 : checked 30 2147483615 = true := join 30 2147483615 (by decide +kernel) v4294967230 v4294967231
theorem v1073741807 : checked 29 1073741807 = true := join 29 1073741807 (by decide +kernel) v2147483614 v2147483615
theorem v536870904 : checked 28 536870904 = true := by decide +kernel
theorem v1073741810 : checked 29 1073741810 = true := by decide +kernel
theorem v2147483622 : checked 30 2147483622 = true := by decide +kernel
theorem v4294967246 : checked 31 4294967246 = true := by decide +kernel
theorem v8589934494 : checked 32 8589934494 = true := by decide +kernel
theorem v17179868990 : checked 33 17179868990 = true := by decide +kernel
theorem v34359737982 : checked 34 34359737982 = true := by decide +kernel
theorem v68719475966 : checked 35 68719475966 = true := by decide +kernel
theorem v137438951934 : checked 36 137438951934 = true := by decide +kernel
theorem v274877903870 : checked 37 274877903870 = true := by decide +kernel
theorem v549755807742 : checked 38 549755807742 = true := by decide +kernel
theorem v1099511615486 : checked 39 1099511615486 = true := by decide +kernel
theorem v1099511615487 : checked 39 1099511615487 = true := by decide +kernel
theorem v549755807743 : checked 38 549755807743 = true := join 38 549755807743 (by decide +kernel) v1099511615486 v1099511615487
theorem v274877903871 : checked 37 274877903871 = true := join 37 274877903871 (by decide +kernel) v549755807742 v549755807743
theorem v137438951935 : checked 36 137438951935 = true := join 36 137438951935 (by decide +kernel) v274877903870 v274877903871
theorem v68719475967 : checked 35 68719475967 = true := join 35 68719475967 (by decide +kernel) v137438951934 v137438951935
theorem v34359737983 : checked 34 34359737983 = true := join 34 34359737983 (by decide +kernel) v68719475966 v68719475967
theorem v17179868991 : checked 33 17179868991 = true := join 33 17179868991 (by decide +kernel) v34359737982 v34359737983
theorem v8589934495 : checked 32 8589934495 = true := join 32 8589934495 (by decide +kernel) v17179868990 v17179868991
theorem v4294967247 : checked 31 4294967247 = true := join 31 4294967247 (by decide +kernel) v8589934494 v8589934495
theorem v2147483623 : checked 30 2147483623 = true := join 30 2147483623 (by decide +kernel) v4294967246 v4294967247
theorem v1073741811 : checked 29 1073741811 = true := join 29 1073741811 (by decide +kernel) v2147483622 v2147483623
theorem v536870905 : checked 28 536870905 = true := join 28 536870905 (by decide +kernel) v1073741810 v1073741811
theorem v268435452 : checked 27 268435452 = true := join 27 268435452 (by decide +kernel) v536870904 v536870905

end Erdos789
