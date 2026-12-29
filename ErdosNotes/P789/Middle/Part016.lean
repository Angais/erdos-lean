import ErdosNotes.P789.Middle.Core

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789.Middle

theorem v4194300 : checked 21 4194300 = true := by decide +kernel
theorem v8388602 : checked 22 8388602 = true := by decide +kernel
theorem v16777206 : checked 23 16777206 = true := by decide +kernel
theorem v33554414 : checked 24 33554414 = true := by decide +kernel
theorem v67108830 : checked 25 67108830 = true := by decide +kernel
theorem v134217662 : checked 26 134217662 = true := by decide +kernel
theorem v268435326 : checked 27 268435326 = true := by decide +kernel
theorem v536870654 : checked 28 536870654 = true := by decide +kernel
theorem v1073741310 : checked 29 1073741310 = true := by decide +kernel
theorem v2147482622 : checked 30 2147482622 = true := by decide +kernel
theorem v4294965246 : checked 31 4294965246 = true := by decide +kernel
theorem v8589930494 : checked 32 8589930494 = true := by decide +kernel
theorem v17179860990 : checked 33 17179860990 = true := by decide +kernel
theorem v34359721982 : checked 34 34359721982 = true := by decide +kernel
theorem v34359721983 : checked 34 34359721983 = true := by decide +kernel
theorem v17179860991 : checked 33 17179860991 = true := join 33 17179860991 (by decide +kernel) v34359721982 v34359721983
theorem v8589930495 : checked 32 8589930495 = true := join 32 8589930495 (by decide +kernel) v17179860990 v17179860991
theorem v4294965247 : checked 31 4294965247 = true := join 31 4294965247 (by decide +kernel) v8589930494 v8589930495
theorem v2147482623 : checked 30 2147482623 = true := join 30 2147482623 (by decide +kernel) v4294965246 v4294965247
theorem v1073741311 : checked 29 1073741311 = true := join 29 1073741311 (by decide +kernel) v2147482622 v2147482623
theorem v536870655 : checked 28 536870655 = true := join 28 536870655 (by decide +kernel) v1073741310 v1073741311
theorem v268435327 : checked 27 268435327 = true := join 27 268435327 (by decide +kernel) v536870654 v536870655
theorem v134217663 : checked 26 134217663 = true := join 26 134217663 (by decide +kernel) v268435326 v268435327
theorem v67108831 : checked 25 67108831 = true := join 25 67108831 (by decide +kernel) v134217662 v134217663
theorem v33554415 : checked 24 33554415 = true := join 24 33554415 (by decide +kernel) v67108830 v67108831
theorem v16777207 : checked 23 16777207 = true := join 23 16777207 (by decide +kernel) v33554414 v33554415
theorem v8388603 : checked 22 8388603 = true := join 22 8388603 (by decide +kernel) v16777206 v16777207
theorem v4194301 : checked 21 4194301 = true := join 21 4194301 (by decide +kernel) v8388602 v8388603
theorem v2097150 : checked 20 2097150 = true := join 20 2097150 (by decide +kernel) v4194300 v4194301
theorem v8388604 : checked 22 8388604 = true := by decide +kernel
theorem v16777210 : checked 23 16777210 = true := by decide +kernel
theorem v33554422 : checked 24 33554422 = true := by decide +kernel
theorem v67108846 : checked 25 67108846 = true := by decide +kernel
theorem v134217694 : checked 26 134217694 = true := by decide +kernel
theorem v268435390 : checked 27 268435390 = true := by decide +kernel
theorem v536870782 : checked 28 536870782 = true := by decide +kernel
theorem v1073741566 : checked 29 1073741566 = true := by decide +kernel
theorem v2147483134 : checked 30 2147483134 = true := by decide +kernel
theorem v4294966270 : checked 31 4294966270 = true := by decide +kernel
theorem v8589932542 : checked 32 8589932542 = true := by decide +kernel
theorem v17179865086 : checked 33 17179865086 = true := by decide +kernel
theorem v34359730174 : checked 34 34359730174 = true := by decide +kernel
theorem v68719460350 : checked 35 68719460350 = true := by decide +kernel
theorem v68719460351 : checked 35 68719460351 = true := by decide +kernel
theorem v34359730175 : checked 34 34359730175 = true := join 34 34359730175 (by decide +kernel) v68719460350 v68719460351
theorem v17179865087 : checked 33 17179865087 = true := join 33 17179865087 (by decide +kernel) v34359730174 v34359730175
theorem v8589932543 : checked 32 8589932543 = true := join 32 8589932543 (by decide +kernel) v17179865086 v17179865087
theorem v4294966271 : checked 31 4294966271 = true := join 31 4294966271 (by decide +kernel) v8589932542 v8589932543
theorem v2147483135 : checked 30 2147483135 = true := join 30 2147483135 (by decide +kernel) v4294966270 v4294966271
theorem v1073741567 : checked 29 1073741567 = true := join 29 1073741567 (by decide +kernel) v2147483134 v2147483135
theorem v536870783 : checked 28 536870783 = true := join 28 536870783 (by decide +kernel) v1073741566 v1073741567
theorem v268435391 : checked 27 268435391 = true := join 27 268435391 (by decide +kernel) v536870782 v536870783
theorem v134217695 : checked 26 134217695 = true := join 26 134217695 (by decide +kernel) v268435390 v268435391
theorem v67108847 : checked 25 67108847 = true := join 25 67108847 (by decide +kernel) v134217694 v134217695
theorem v33554423 : checked 24 33554423 = true := join 24 33554423 (by decide +kernel) v67108846 v67108847
theorem v16777211 : checked 23 16777211 = true := join 23 16777211 (by decide +kernel) v33554422 v33554423
theorem v8388605 : checked 22 8388605 = true := join 22 8388605 (by decide +kernel) v16777210 v16777211
theorem v4194302 : checked 21 4194302 = true := join 21 4194302 (by decide +kernel) v8388604 v8388605
theorem v16777212 : checked 23 16777212 = true := by decide +kernel
theorem v33554426 : checked 24 33554426 = true := by decide +kernel
theorem v67108854 : checked 25 67108854 = true := by decide +kernel
theorem v134217710 : checked 26 134217710 = true := by decide +kernel
theorem v268435422 : checked 27 268435422 = true := by decide +kernel
theorem v536870846 : checked 28 536870846 = true := by decide +kernel
theorem v1073741694 : checked 29 1073741694 = true := by decide +kernel
theorem v2147483390 : checked 30 2147483390 = true := by decide +kernel
theorem v4294966782 : checked 31 4294966782 = true := by decide +kernel
theorem v8589933566 : checked 32 8589933566 = true := by decide +kernel
theorem v17179867134 : checked 33 17179867134 = true := by decide +kernel
theorem v34359734270 : checked 34 34359734270 = true := by decide +kernel
theorem v68719468542 : checked 35 68719468542 = true := by decide +kernel
theorem v68719468543 : checked 35 68719468543 = true := by decide +kernel
theorem v34359734271 : checked 34 34359734271 = true := join 34 34359734271 (by decide +kernel) v68719468542 v68719468543
theorem v17179867135 : checked 33 17179867135 = true := join 33 17179867135 (by decide +kernel) v34359734270 v34359734271
theorem v8589933567 : checked 32 8589933567 = true := join 32 8589933567 (by decide +kernel) v17179867134 v17179867135
theorem v4294966783 : checked 31 4294966783 = true := join 31 4294966783 (by decide +kernel) v8589933566 v8589933567
theorem v2147483391 : checked 30 2147483391 = true := join 30 2147483391 (by decide +kernel) v4294966782 v4294966783
theorem v1073741695 : checked 29 1073741695 = true := join 29 1073741695 (by decide +kernel) v2147483390 v2147483391
theorem v536870847 : checked 28 536870847 = true := join 28 536870847 (by decide +kernel) v1073741694 v1073741695
theorem v268435423 : checked 27 268435423 = true := join 27 268435423 (by decide +kernel) v536870846 v536870847
theorem v134217711 : checked 26 134217711 = true := join 26 134217711 (by decide +kernel) v268435422 v268435423
theorem v67108855 : checked 25 67108855 = true := join 25 67108855 (by decide +kernel) v134217710 v134217711
theorem v33554427 : checked 24 33554427 = true := join 24 33554427 (by decide +kernel) v67108854 v67108855
theorem v16777213 : checked 23 16777213 = true := join 23 16777213 (by decide +kernel) v33554426 v33554427
theorem v8388606 : checked 22 8388606 = true := join 22 8388606 (by decide +kernel) v16777212 v16777213
theorem v33554428 : checked 24 33554428 = true := by decide +kernel
theorem v67108858 : checked 25 67108858 = true := by decide +kernel
theorem v134217718 : checked 26 134217718 = true := by decide +kernel
theorem v268435438 : checked 27 268435438 = true := by decide +kernel
theorem v536870878 : checked 28 536870878 = true := by decide +kernel
theorem v1073741758 : checked 29 1073741758 = true := by decide +kernel
theorem v2147483518 : checked 30 2147483518 = true := by decide +kernel
theorem v4294967038 : checked 31 4294967038 = true := by decide +kernel
theorem v8589934078 : checked 32 8589934078 = true := by decide +kernel
theorem v17179868158 : checked 33 17179868158 = true := by decide +kernel
theorem v34359736318 : checked 34 34359736318 = true := by decide +kernel
theorem v34359736319 : checked 34 34359736319 = true := by decide +kernel
theorem v17179868159 : checked 33 17179868159 = true := join 33 17179868159 (by decide +kernel) v34359736318 v34359736319
theorem v8589934079 : checked 32 8589934079 = true := join 32 8589934079 (by decide +kernel) v17179868158 v17179868159
theorem v4294967039 : checked 31 4294967039 = true := join 31 4294967039 (by decide +kernel) v8589934078 v8589934079
theorem v2147483519 : checked 30 2147483519 = true := join 30 2147483519 (by decide +kernel) v4294967038 v4294967039
theorem v1073741759 : checked 29 1073741759 = true := join 29 1073741759 (by decide +kernel) v2147483518 v2147483519
theorem v536870879 : checked 28 536870879 = true := join 28 536870879 (by decide +kernel) v1073741758 v1073741759
theorem v268435439 : checked 27 268435439 = true := join 27 268435439 (by decide +kernel) v536870878 v536870879
theorem v134217719 : checked 26 134217719 = true := join 26 134217719 (by decide +kernel) v268435438 v268435439
theorem v67108859 : checked 25 67108859 = true := join 25 67108859 (by decide +kernel) v134217718 v134217719
theorem v33554429 : checked 24 33554429 = true := join 24 33554429 (by decide +kernel) v67108858 v67108859
theorem v16777214 : checked 23 16777214 = true := join 23 16777214 (by decide +kernel) v33554428 v33554429

end Erdos789.Middle
