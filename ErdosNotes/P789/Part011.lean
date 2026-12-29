import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1524 : checked 10 1524 = true := by decide +kernel
theorem v3050 : checked 11 3050 = true := by decide +kernel
theorem v6102 : checked 12 6102 = true := by decide +kernel
theorem v12206 : checked 13 12206 = true := by decide +kernel
theorem v24414 : checked 14 24414 = true := by decide +kernel
theorem v48830 : checked 15 48830 = true := by decide +kernel
theorem v97662 : checked 16 97662 = true := by decide +kernel
theorem v195326 : checked 17 195326 = true := by decide +kernel
theorem v390654 : checked 18 390654 = true := by decide +kernel
theorem v781310 : checked 19 781310 = true := by decide +kernel
theorem v1562622 : checked 20 1562622 = true := by decide +kernel
theorem v3125246 : checked 21 3125246 = true := by decide +kernel
theorem v6250494 : checked 22 6250494 = true := by decide +kernel
theorem v12500990 : checked 23 12500990 = true := by decide +kernel
theorem v25001982 : checked 24 25001982 = true := by decide +kernel
theorem v50003966 : checked 25 50003966 = true := by decide +kernel
theorem v100007934 : checked 26 100007934 = true := by decide +kernel
theorem v200015870 : checked 27 200015870 = true := by decide +kernel
theorem v400031742 : checked 28 400031742 = true := by decide +kernel
theorem v800063486 : checked 29 800063486 = true := by decide +kernel
theorem v1600126974 : checked 30 1600126974 = true := by decide +kernel
theorem v1600126975 : checked 30 1600126975 = true := by decide +kernel
theorem v800063487 : checked 29 800063487 = true := join 29 800063487 (by decide +kernel) v1600126974 v1600126975
theorem v400031743 : checked 28 400031743 = true := join 28 400031743 (by decide +kernel) v800063486 v800063487
theorem v200015871 : checked 27 200015871 = true := join 27 200015871 (by decide +kernel) v400031742 v400031743
theorem v100007935 : checked 26 100007935 = true := join 26 100007935 (by decide +kernel) v200015870 v200015871
theorem v50003967 : checked 25 50003967 = true := join 25 50003967 (by decide +kernel) v100007934 v100007935
theorem v25001983 : checked 24 25001983 = true := join 24 25001983 (by decide +kernel) v50003966 v50003967
theorem v12500991 : checked 23 12500991 = true := join 23 12500991 (by decide +kernel) v25001982 v25001983
theorem v6250495 : checked 22 6250495 = true := join 22 6250495 (by decide +kernel) v12500990 v12500991
theorem v3125247 : checked 21 3125247 = true := join 21 3125247 (by decide +kernel) v6250494 v6250495
theorem v1562623 : checked 20 1562623 = true := join 20 1562623 (by decide +kernel) v3125246 v3125247
theorem v781311 : checked 19 781311 = true := join 19 781311 (by decide +kernel) v1562622 v1562623
theorem v390655 : checked 18 390655 = true := join 18 390655 (by decide +kernel) v781310 v781311
theorem v195327 : checked 17 195327 = true := join 17 195327 (by decide +kernel) v390654 v390655
theorem v97663 : checked 16 97663 = true := join 16 97663 (by decide +kernel) v195326 v195327
theorem v48831 : checked 15 48831 = true := join 15 48831 (by decide +kernel) v97662 v97663
theorem v24415 : checked 14 24415 = true := join 14 24415 (by decide +kernel) v48830 v48831
theorem v12207 : checked 13 12207 = true := join 13 12207 (by decide +kernel) v24414 v24415
theorem v6103 : checked 12 6103 = true := join 12 6103 (by decide +kernel) v12206 v12207
theorem v3051 : checked 11 3051 = true := join 11 3051 (by decide +kernel) v6102 v6103
theorem v1525 : checked 10 1525 = true := join 10 1525 (by decide +kernel) v3050 v3051
theorem v762 : checked 9 762 = true := join 9 762 (by decide +kernel) v1524 v1525
theorem v3052 : checked 11 3052 = true := by decide +kernel
theorem v6106 : checked 12 6106 = true := by decide +kernel
theorem v12214 : checked 13 12214 = true := by decide +kernel
theorem v24430 : checked 14 24430 = true := by decide +kernel
theorem v48862 : checked 15 48862 = true := by decide +kernel
theorem v97726 : checked 16 97726 = true := by decide +kernel
theorem v195454 : checked 17 195454 = true := by decide +kernel
theorem v390910 : checked 18 390910 = true := by decide +kernel
theorem v781822 : checked 19 781822 = true := by decide +kernel
theorem v1563646 : checked 20 1563646 = true := by decide +kernel
theorem v3127294 : checked 21 3127294 = true := by decide +kernel
theorem v6254590 : checked 22 6254590 = true := by decide +kernel
theorem v12509182 : checked 23 12509182 = true := by decide +kernel
theorem v25018366 : checked 24 25018366 = true := by decide +kernel
theorem v50036734 : checked 25 50036734 = true := by decide +kernel
theorem v100073470 : checked 26 100073470 = true := by decide +kernel
theorem v200146942 : checked 27 200146942 = true := by decide +kernel
theorem v400293886 : checked 28 400293886 = true := by decide +kernel
theorem v800587774 : checked 29 800587774 = true := by decide +kernel
theorem v1601175550 : checked 30 1601175550 = true := by decide +kernel
theorem v3202351102 : checked 31 3202351102 = true := by decide +kernel
theorem v6404702206 : checked 32 6404702206 = true := by decide +kernel
theorem v6404702207 : checked 32 6404702207 = true := by decide +kernel
theorem v3202351103 : checked 31 3202351103 = true := join 31 3202351103 (by decide +kernel) v6404702206 v6404702207
theorem v1601175551 : checked 30 1601175551 = true := join 30 1601175551 (by decide +kernel) v3202351102 v3202351103
theorem v800587775 : checked 29 800587775 = true := join 29 800587775 (by decide +kernel) v1601175550 v1601175551
theorem v400293887 : checked 28 400293887 = true := join 28 400293887 (by decide +kernel) v800587774 v800587775
theorem v200146943 : checked 27 200146943 = true := join 27 200146943 (by decide +kernel) v400293886 v400293887
theorem v100073471 : checked 26 100073471 = true := join 26 100073471 (by decide +kernel) v200146942 v200146943
theorem v50036735 : checked 25 50036735 = true := join 25 50036735 (by decide +kernel) v100073470 v100073471
theorem v25018367 : checked 24 25018367 = true := join 24 25018367 (by decide +kernel) v50036734 v50036735
theorem v12509183 : checked 23 12509183 = true := join 23 12509183 (by decide +kernel) v25018366 v25018367
theorem v6254591 : checked 22 6254591 = true := join 22 6254591 (by decide +kernel) v12509182 v12509183
theorem v3127295 : checked 21 3127295 = true := join 21 3127295 (by decide +kernel) v6254590 v6254591
theorem v1563647 : checked 20 1563647 = true := join 20 1563647 (by decide +kernel) v3127294 v3127295
theorem v781823 : checked 19 781823 = true := join 19 781823 (by decide +kernel) v1563646 v1563647
theorem v390911 : checked 18 390911 = true := join 18 390911 (by decide +kernel) v781822 v781823
theorem v195455 : checked 17 195455 = true := join 17 195455 (by decide +kernel) v390910 v390911
theorem v97727 : checked 16 97727 = true := join 16 97727 (by decide +kernel) v195454 v195455
theorem v48863 : checked 15 48863 = true := join 15 48863 (by decide +kernel) v97726 v97727
theorem v24431 : checked 14 24431 = true := join 14 24431 (by decide +kernel) v48862 v48863
theorem v12215 : checked 13 12215 = true := join 13 12215 (by decide +kernel) v24430 v24431
theorem v6107 : checked 12 6107 = true := join 12 6107 (by decide +kernel) v12214 v12215
theorem v3053 : checked 11 3053 = true := join 11 3053 (by decide +kernel) v6106 v6107
theorem v1526 : checked 10 1526 = true := join 10 1526 (by decide +kernel) v3052 v3053
theorem v6108 : checked 12 6108 = true := by decide +kernel
theorem v12218 : checked 13 12218 = true := by decide +kernel
theorem v24438 : checked 14 24438 = true := by decide +kernel
theorem v48878 : checked 15 48878 = true := by decide +kernel
theorem v97758 : checked 16 97758 = true := by decide +kernel
theorem v195518 : checked 17 195518 = true := by decide +kernel
theorem v391038 : checked 18 391038 = true := by decide +kernel
theorem v782078 : checked 19 782078 = true := by decide +kernel
theorem v1564158 : checked 20 1564158 = true := by decide +kernel
theorem v3128318 : checked 21 3128318 = true := by decide +kernel
theorem v6256638 : checked 22 6256638 = true := by decide +kernel
theorem v12513278 : checked 23 12513278 = true := by decide +kernel
theorem v25026558 : checked 24 25026558 = true := by decide +kernel
theorem v50053118 : checked 25 50053118 = true := by decide +kernel
theorem v100106238 : checked 26 100106238 = true := by decide +kernel
theorem v200212478 : checked 27 200212478 = true := by decide +kernel
theorem v400424958 : checked 28 400424958 = true := by decide +kernel
theorem v800849918 : checked 29 800849918 = true := by decide +kernel
theorem v1601699838 : checked 30 1601699838 = true := by decide +kernel
theorem v1601699839 : checked 30 1601699839 = true := by decide +kernel
theorem v800849919 : checked 29 800849919 = true := join 29 800849919 (by decide +kernel) v1601699838 v1601699839
theorem v400424959 : checked 28 400424959 = true := join 28 400424959 (by decide +kernel) v800849918 v800849919
theorem v200212479 : checked 27 200212479 = true := join 27 200212479 (by decide +kernel) v400424958 v400424959
theorem v100106239 : checked 26 100106239 = true := join 26 100106239 (by decide +kernel) v200212478 v200212479
theorem v50053119 : checked 25 50053119 = true := join 25 50053119 (by decide +kernel) v100106238 v100106239
theorem v25026559 : checked 24 25026559 = true := join 24 25026559 (by decide +kernel) v50053118 v50053119
theorem v12513279 : checked 23 12513279 = true := join 23 12513279 (by decide +kernel) v25026558 v25026559
theorem v6256639 : checked 22 6256639 = true := join 22 6256639 (by decide +kernel) v12513278 v12513279
theorem v3128319 : checked 21 3128319 = true := join 21 3128319 (by decide +kernel) v6256638 v6256639
theorem v1564159 : checked 20 1564159 = true := join 20 1564159 (by decide +kernel) v3128318 v3128319
theorem v782079 : checked 19 782079 = true := join 19 782079 (by decide +kernel) v1564158 v1564159
theorem v391039 : checked 18 391039 = true := join 18 391039 (by decide +kernel) v782078 v782079
theorem v195519 : checked 17 195519 = true := join 17 195519 (by decide +kernel) v391038 v391039
theorem v97759 : checked 16 97759 = true := join 16 97759 (by decide +kernel) v195518 v195519
theorem v48879 : checked 15 48879 = true := join 15 48879 (by decide +kernel) v97758 v97759
theorem v24439 : checked 14 24439 = true := join 14 24439 (by decide +kernel) v48878 v48879
theorem v12219 : checked 13 12219 = true := join 13 12219 (by decide +kernel) v24438 v24439
theorem v6109 : checked 12 6109 = true := join 12 6109 (by decide +kernel) v12218 v12219
theorem v3054 : checked 11 3054 = true := join 11 3054 (by decide +kernel) v6108 v6109
theorem v12220 : checked 13 12220 = true := by decide +kernel
theorem v24442 : checked 14 24442 = true := by decide +kernel
theorem v48886 : checked 15 48886 = true := by decide +kernel
theorem v97774 : checked 16 97774 = true := by decide +kernel
theorem v195550 : checked 17 195550 = true := by decide +kernel
theorem v391102 : checked 18 391102 = true := by decide +kernel
theorem v782206 : checked 19 782206 = true := by decide +kernel
theorem v1564414 : checked 20 1564414 = true := by decide +kernel
theorem v3128830 : checked 21 3128830 = true := by decide +kernel
theorem v6257662 : checked 22 6257662 = true := by decide +kernel
theorem v12515326 : checked 23 12515326 = true := by decide +kernel
theorem v25030654 : checked 24 25030654 = true := by decide +kernel
theorem v50061310 : checked 25 50061310 = true := by decide +kernel
theorem v100122622 : checked 26 100122622 = true := by decide +kernel
theorem v200245246 : checked 27 200245246 = true := by decide +kernel
theorem v400490494 : checked 28 400490494 = true := by decide +kernel
theorem v400490495 : checked 28 400490495 = true := by decide +kernel
theorem v200245247 : checked 27 200245247 = true := join 27 200245247 (by decide +kernel) v400490494 v400490495
theorem v100122623 : checked 26 100122623 = true := join 26 100122623 (by decide +kernel) v200245246 v200245247
theorem v50061311 : checked 25 50061311 = true := join 25 50061311 (by decide +kernel) v100122622 v100122623
theorem v25030655 : checked 24 25030655 = true := join 24 25030655 (by decide +kernel) v50061310 v50061311
theorem v12515327 : checked 23 12515327 = true := join 23 12515327 (by decide +kernel) v25030654 v25030655
theorem v6257663 : checked 22 6257663 = true := join 22 6257663 (by decide +kernel) v12515326 v12515327
theorem v3128831 : checked 21 3128831 = true := join 21 3128831 (by decide +kernel) v6257662 v6257663
theorem v1564415 : checked 20 1564415 = true := join 20 1564415 (by decide +kernel) v3128830 v3128831
theorem v782207 : checked 19 782207 = true := join 19 782207 (by decide +kernel) v1564414 v1564415
theorem v391103 : checked 18 391103 = true := join 18 391103 (by decide +kernel) v782206 v782207
theorem v195551 : checked 17 195551 = true := join 17 195551 (by decide +kernel) v391102 v391103
theorem v97775 : checked 16 97775 = true := join 16 97775 (by decide +kernel) v195550 v195551
theorem v48887 : checked 15 48887 = true := join 15 48887 (by decide +kernel) v97774 v97775
theorem v24443 : checked 14 24443 = true := join 14 24443 (by decide +kernel) v48886 v48887
theorem v12221 : checked 13 12221 = true := join 13 12221 (by decide +kernel) v24442 v24443
theorem v6110 : checked 12 6110 = true := join 12 6110 (by decide +kernel) v12220 v12221
theorem v24444 : checked 14 24444 = true := by decide +kernel
theorem v48890 : checked 15 48890 = true := by decide +kernel
theorem v97782 : checked 16 97782 = true := by decide +kernel
theorem v195566 : checked 17 195566 = true := by decide +kernel
theorem v391134 : checked 18 391134 = true := by decide +kernel
theorem v782270 : checked 19 782270 = true := by decide +kernel
theorem v1564542 : checked 20 1564542 = true := by decide +kernel
theorem v3129086 : checked 21 3129086 = true := by decide +kernel
theorem v6258174 : checked 22 6258174 = true := by decide +kernel
theorem v12516350 : checked 23 12516350 = true := by decide +kernel
theorem v25032702 : checked 24 25032702 = true := by decide +kernel
theorem v50065406 : checked 25 50065406 = true := by decide +kernel
theorem v100130814 : checked 26 100130814 = true := by decide +kernel
theorem v200261630 : checked 27 200261630 = true := by decide +kernel
theorem v400523262 : checked 28 400523262 = true := by decide +kernel
theorem v400523263 : checked 28 400523263 = true := by decide +kernel
theorem v200261631 : checked 27 200261631 = true := join 27 200261631 (by decide +kernel) v400523262 v400523263
theorem v100130815 : checked 26 100130815 = true := join 26 100130815 (by decide +kernel) v200261630 v200261631
theorem v50065407 : checked 25 50065407 = true := join 25 50065407 (by decide +kernel) v100130814 v100130815
theorem v25032703 : checked 24 25032703 = true := join 24 25032703 (by decide +kernel) v50065406 v50065407
theorem v12516351 : checked 23 12516351 = true := join 23 12516351 (by decide +kernel) v25032702 v25032703
theorem v6258175 : checked 22 6258175 = true := join 22 6258175 (by decide +kernel) v12516350 v12516351
theorem v3129087 : checked 21 3129087 = true := join 21 3129087 (by decide +kernel) v6258174 v6258175
theorem v1564543 : checked 20 1564543 = true := join 20 1564543 (by decide +kernel) v3129086 v3129087
theorem v782271 : checked 19 782271 = true := join 19 782271 (by decide +kernel) v1564542 v1564543
theorem v391135 : checked 18 391135 = true := join 18 391135 (by decide +kernel) v782270 v782271
theorem v195567 : checked 17 195567 = true := join 17 195567 (by decide +kernel) v391134 v391135
theorem v97783 : checked 16 97783 = true := join 16 97783 (by decide +kernel) v195566 v195567
theorem v48891 : checked 15 48891 = true := join 15 48891 (by decide +kernel) v97782 v97783
theorem v24445 : checked 14 24445 = true := join 14 24445 (by decide +kernel) v48890 v48891
theorem v12222 : checked 13 12222 = true := join 13 12222 (by decide +kernel) v24444 v24445
theorem v48892 : checked 15 48892 = true := by decide +kernel
theorem v97786 : checked 16 97786 = true := by decide +kernel
theorem v195574 : checked 17 195574 = true := by decide +kernel
theorem v391150 : checked 18 391150 = true := by decide +kernel
theorem v782302 : checked 19 782302 = true := by decide +kernel
theorem v1564606 : checked 20 1564606 = true := by decide +kernel
theorem v3129214 : checked 21 3129214 = true := by decide +kernel
theorem v6258430 : checked 22 6258430 = true := by decide +kernel
theorem v12516862 : checked 23 12516862 = true := by decide +kernel
theorem v25033726 : checked 24 25033726 = true := by decide +kernel
theorem v50067454 : checked 25 50067454 = true := by decide +kernel
theorem v100134910 : checked 26 100134910 = true := by decide +kernel
theorem v200269822 : checked 27 200269822 = true := by decide +kernel
theorem v400539646 : checked 28 400539646 = true := by decide +kernel
theorem v801079294 : checked 29 801079294 = true := by decide +kernel
theorem v1602158590 : checked 30 1602158590 = true := by decide +kernel
theorem v3204317182 : checked 31 3204317182 = true := by decide +kernel
theorem v3204317183 : checked 31 3204317183 = true := by decide +kernel
theorem v1602158591 : checked 30 1602158591 = true := join 30 1602158591 (by decide +kernel) v3204317182 v3204317183
theorem v801079295 : checked 29 801079295 = true := join 29 801079295 (by decide +kernel) v1602158590 v1602158591
theorem v400539647 : checked 28 400539647 = true := join 28 400539647 (by decide +kernel) v801079294 v801079295
theorem v200269823 : checked 27 200269823 = true := join 27 200269823 (by decide +kernel) v400539646 v400539647
theorem v100134911 : checked 26 100134911 = true := join 26 100134911 (by decide +kernel) v200269822 v200269823
theorem v50067455 : checked 25 50067455 = true := join 25 50067455 (by decide +kernel) v100134910 v100134911
theorem v25033727 : checked 24 25033727 = true := join 24 25033727 (by decide +kernel) v50067454 v50067455
theorem v12516863 : checked 23 12516863 = true := join 23 12516863 (by decide +kernel) v25033726 v25033727
theorem v6258431 : checked 22 6258431 = true := join 22 6258431 (by decide +kernel) v12516862 v12516863
theorem v3129215 : checked 21 3129215 = true := join 21 3129215 (by decide +kernel) v6258430 v6258431
theorem v1564607 : checked 20 1564607 = true := join 20 1564607 (by decide +kernel) v3129214 v3129215
theorem v782303 : checked 19 782303 = true := join 19 782303 (by decide +kernel) v1564606 v1564607
theorem v391151 : checked 18 391151 = true := join 18 391151 (by decide +kernel) v782302 v782303
theorem v195575 : checked 17 195575 = true := join 17 195575 (by decide +kernel) v391150 v391151
theorem v97787 : checked 16 97787 = true := join 16 97787 (by decide +kernel) v195574 v195575
theorem v48893 : checked 15 48893 = true := join 15 48893 (by decide +kernel) v97786 v97787
theorem v24446 : checked 14 24446 = true := join 14 24446 (by decide +kernel) v48892 v48893
theorem v97788 : checked 16 97788 = true := by decide +kernel
theorem v195578 : checked 17 195578 = true := by decide +kernel
theorem v391158 : checked 18 391158 = true := by decide +kernel
theorem v782318 : checked 19 782318 = true := by decide +kernel
theorem v1564638 : checked 20 1564638 = true := by decide +kernel
theorem v3129278 : checked 21 3129278 = true := by decide +kernel
theorem v6258558 : checked 22 6258558 = true := by decide +kernel
theorem v12517118 : checked 23 12517118 = true := by decide +kernel
theorem v25034238 : checked 24 25034238 = true := by decide +kernel
theorem v50068478 : checked 25 50068478 = true := by decide +kernel
theorem v100136958 : checked 26 100136958 = true := by decide +kernel
theorem v200273918 : checked 27 200273918 = true := by decide +kernel
theorem v400547838 : checked 28 400547838 = true := by decide +kernel
theorem v801095678 : checked 29 801095678 = true := by decide +kernel
theorem v801095679 : checked 29 801095679 = true := by decide +kernel
theorem v400547839 : checked 28 400547839 = true := join 28 400547839 (by decide +kernel) v801095678 v801095679
theorem v200273919 : checked 27 200273919 = true := join 27 200273919 (by decide +kernel) v400547838 v400547839
theorem v100136959 : checked 26 100136959 = true := join 26 100136959 (by decide +kernel) v200273918 v200273919
theorem v50068479 : checked 25 50068479 = true := join 25 50068479 (by decide +kernel) v100136958 v100136959
theorem v25034239 : checked 24 25034239 = true := join 24 25034239 (by decide +kernel) v50068478 v50068479
theorem v12517119 : checked 23 12517119 = true := join 23 12517119 (by decide +kernel) v25034238 v25034239
theorem v6258559 : checked 22 6258559 = true := join 22 6258559 (by decide +kernel) v12517118 v12517119
theorem v3129279 : checked 21 3129279 = true := join 21 3129279 (by decide +kernel) v6258558 v6258559
theorem v1564639 : checked 20 1564639 = true := join 20 1564639 (by decide +kernel) v3129278 v3129279
theorem v782319 : checked 19 782319 = true := join 19 782319 (by decide +kernel) v1564638 v1564639
theorem v391159 : checked 18 391159 = true := join 18 391159 (by decide +kernel) v782318 v782319
theorem v195579 : checked 17 195579 = true := join 17 195579 (by decide +kernel) v391158 v391159
theorem v97789 : checked 16 97789 = true := join 16 97789 (by decide +kernel) v195578 v195579
theorem v48894 : checked 15 48894 = true := join 15 48894 (by decide +kernel) v97788 v97789
theorem v195580 : checked 17 195580 = true := by decide +kernel
theorem v391162 : checked 18 391162 = true := by decide +kernel
theorem v782326 : checked 19 782326 = true := by decide +kernel
theorem v1564654 : checked 20 1564654 = true := by decide +kernel
theorem v3129310 : checked 21 3129310 = true := by decide +kernel
theorem v6258622 : checked 22 6258622 = true := by decide +kernel
theorem v12517246 : checked 23 12517246 = true := by decide +kernel
theorem v25034494 : checked 24 25034494 = true := by decide +kernel
theorem v50068990 : checked 25 50068990 = true := by decide +kernel
theorem v100137982 : checked 26 100137982 = true := by decide +kernel
theorem v100137983 : checked 26 100137983 = true := by decide +kernel
theorem v50068991 : checked 25 50068991 = true := join 25 50068991 (by decide +kernel) v100137982 v100137983
theorem v25034495 : checked 24 25034495 = true := join 24 25034495 (by decide +kernel) v50068990 v50068991
theorem v12517247 : checked 23 12517247 = true := join 23 12517247 (by decide +kernel) v25034494 v25034495
theorem v6258623 : checked 22 6258623 = true := join 22 6258623 (by decide +kernel) v12517246 v12517247
theorem v3129311 : checked 21 3129311 = true := join 21 3129311 (by decide +kernel) v6258622 v6258623
theorem v1564655 : checked 20 1564655 = true := join 20 1564655 (by decide +kernel) v3129310 v3129311
theorem v782327 : checked 19 782327 = true := join 19 782327 (by decide +kernel) v1564654 v1564655
theorem v391163 : checked 18 391163 = true := join 18 391163 (by decide +kernel) v782326 v782327
theorem v195581 : checked 17 195581 = true := join 17 195581 (by decide +kernel) v391162 v391163
theorem v97790 : checked 16 97790 = true := join 16 97790 (by decide +kernel) v195580 v195581

end Erdos789
