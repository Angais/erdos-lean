import ErdosNotes.P789.Input

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace Erdos789

theorem v1073741308 : checked 29 1073741308 = true := by decide +kernel
theorem v2147482618 : checked 30 2147482618 = true := by decide +kernel
theorem v4294965238 : checked 31 4294965238 = true := by decide +kernel
theorem v8589930478 : checked 32 8589930478 = true := by decide +kernel
theorem v17179860958 : checked 33 17179860958 = true := by decide +kernel
theorem v34359721918 : checked 34 34359721918 = true := by decide +kernel
theorem v68719443838 : checked 35 68719443838 = true := by decide +kernel
theorem v137438887678 : checked 36 137438887678 = true := by decide +kernel
theorem v274877775358 : checked 37 274877775358 = true := by decide +kernel
theorem v549755550718 : checked 38 549755550718 = true := by decide +kernel
theorem v1099511101438 : checked 39 1099511101438 = true := by decide +kernel
theorem v2199022202878 : checked 40 2199022202878 = true := by decide +kernel
theorem v2199022202879 : checked 40 2199022202879 = true := by decide +kernel
theorem v1099511101439 : checked 39 1099511101439 = true := join 39 1099511101439 (by decide +kernel) v2199022202878 v2199022202879
theorem v549755550719 : checked 38 549755550719 = true := join 38 549755550719 (by decide +kernel) v1099511101438 v1099511101439
theorem v274877775359 : checked 37 274877775359 = true := join 37 274877775359 (by decide +kernel) v549755550718 v549755550719
theorem v137438887679 : checked 36 137438887679 = true := join 36 137438887679 (by decide +kernel) v274877775358 v274877775359
theorem v68719443839 : checked 35 68719443839 = true := join 35 68719443839 (by decide +kernel) v137438887678 v137438887679
theorem v34359721919 : checked 34 34359721919 = true := join 34 34359721919 (by decide +kernel) v68719443838 v68719443839
theorem v17179860959 : checked 33 17179860959 = true := join 33 17179860959 (by decide +kernel) v34359721918 v34359721919
theorem v8589930479 : checked 32 8589930479 = true := join 32 8589930479 (by decide +kernel) v17179860958 v17179860959
theorem v4294965239 : checked 31 4294965239 = true := join 31 4294965239 (by decide +kernel) v8589930478 v8589930479
theorem v2147482619 : checked 30 2147482619 = true := join 30 2147482619 (by decide +kernel) v4294965238 v4294965239
theorem v1073741309 : checked 29 1073741309 = true := join 29 1073741309 (by decide +kernel) v2147482618 v2147482619
theorem v536870654 : checked 28 536870654 = true := join 28 536870654 (by decide +kernel) v1073741308 v1073741309
theorem v2147482620 : checked 30 2147482620 = true := by decide +kernel
theorem v4294965242 : checked 31 4294965242 = true := by decide +kernel
theorem v8589930486 : checked 32 8589930486 = true := by decide +kernel
theorem v17179860974 : checked 33 17179860974 = true := by decide +kernel
theorem v34359721950 : checked 34 34359721950 = true := by decide +kernel
theorem v68719443902 : checked 35 68719443902 = true := by decide +kernel
theorem v137438887806 : checked 36 137438887806 = true := by decide +kernel
theorem v274877775614 : checked 37 274877775614 = true := by decide +kernel
theorem v549755551230 : checked 38 549755551230 = true := by decide +kernel
theorem v1099511102462 : checked 39 1099511102462 = true := by decide +kernel
theorem v2199022204926 : checked 40 2199022204926 = true := by decide +kernel
theorem v2199022204927 : checked 40 2199022204927 = true := by decide +kernel
theorem v1099511102463 : checked 39 1099511102463 = true := join 39 1099511102463 (by decide +kernel) v2199022204926 v2199022204927
theorem v549755551231 : checked 38 549755551231 = true := join 38 549755551231 (by decide +kernel) v1099511102462 v1099511102463
theorem v274877775615 : checked 37 274877775615 = true := join 37 274877775615 (by decide +kernel) v549755551230 v549755551231
theorem v137438887807 : checked 36 137438887807 = true := join 36 137438887807 (by decide +kernel) v274877775614 v274877775615
theorem v68719443903 : checked 35 68719443903 = true := join 35 68719443903 (by decide +kernel) v137438887806 v137438887807
theorem v34359721951 : checked 34 34359721951 = true := join 34 34359721951 (by decide +kernel) v68719443902 v68719443903
theorem v17179860975 : checked 33 17179860975 = true := join 33 17179860975 (by decide +kernel) v34359721950 v34359721951
theorem v8589930487 : checked 32 8589930487 = true := join 32 8589930487 (by decide +kernel) v17179860974 v17179860975
theorem v4294965243 : checked 31 4294965243 = true := join 31 4294965243 (by decide +kernel) v8589930486 v8589930487
theorem v2147482621 : checked 30 2147482621 = true := join 30 2147482621 (by decide +kernel) v4294965242 v4294965243
theorem v1073741310 : checked 29 1073741310 = true := join 29 1073741310 (by decide +kernel) v2147482620 v2147482621
theorem v4294965244 : checked 31 4294965244 = true := by decide +kernel
theorem v8589930490 : checked 32 8589930490 = true := by decide +kernel
theorem v17179860982 : checked 33 17179860982 = true := by decide +kernel
theorem v34359721966 : checked 34 34359721966 = true := by decide +kernel
theorem v68719443934 : checked 35 68719443934 = true := by decide +kernel
theorem v137438887870 : checked 36 137438887870 = true := by decide +kernel
theorem v274877775742 : checked 37 274877775742 = true := by decide +kernel
theorem v549755551486 : checked 38 549755551486 = true := by decide +kernel
theorem v1099511102974 : checked 39 1099511102974 = true := by decide +kernel
theorem v2199022205950 : checked 40 2199022205950 = true := by decide +kernel
theorem v2199022205951 : checked 40 2199022205951 = true := by decide +kernel
theorem v1099511102975 : checked 39 1099511102975 = true := join 39 1099511102975 (by decide +kernel) v2199022205950 v2199022205951
theorem v549755551487 : checked 38 549755551487 = true := join 38 549755551487 (by decide +kernel) v1099511102974 v1099511102975
theorem v274877775743 : checked 37 274877775743 = true := join 37 274877775743 (by decide +kernel) v549755551486 v549755551487
theorem v137438887871 : checked 36 137438887871 = true := join 36 137438887871 (by decide +kernel) v274877775742 v274877775743
theorem v68719443935 : checked 35 68719443935 = true := join 35 68719443935 (by decide +kernel) v137438887870 v137438887871
theorem v34359721967 : checked 34 34359721967 = true := join 34 34359721967 (by decide +kernel) v68719443934 v68719443935
theorem v17179860983 : checked 33 17179860983 = true := join 33 17179860983 (by decide +kernel) v34359721966 v34359721967
theorem v8589930491 : checked 32 8589930491 = true := join 32 8589930491 (by decide +kernel) v17179860982 v17179860983
theorem v4294965245 : checked 31 4294965245 = true := join 31 4294965245 (by decide +kernel) v8589930490 v8589930491
theorem v2147482622 : checked 30 2147482622 = true := join 30 2147482622 (by decide +kernel) v4294965244 v4294965245
theorem v8589930492 : checked 32 8589930492 = true := by decide +kernel
theorem v17179860986 : checked 33 17179860986 = true := by decide +kernel
theorem v34359721974 : checked 34 34359721974 = true := by decide +kernel
theorem v68719443950 : checked 35 68719443950 = true := by decide +kernel
theorem v137438887902 : checked 36 137438887902 = true := by decide +kernel
theorem v274877775806 : checked 37 274877775806 = true := by decide +kernel
theorem v549755551614 : checked 38 549755551614 = true := by decide +kernel
theorem v1099511103230 : checked 39 1099511103230 = true := by decide +kernel
theorem v2199022206462 : checked 40 2199022206462 = true := by decide +kernel
theorem v4398044412926 : checked 41 4398044412926 = true := by decide +kernel
theorem v4398044412927 : checked 41 4398044412927 = true := by decide +kernel
theorem v2199022206463 : checked 40 2199022206463 = true := join 40 2199022206463 (by decide +kernel) v4398044412926 v4398044412927
theorem v1099511103231 : checked 39 1099511103231 = true := join 39 1099511103231 (by decide +kernel) v2199022206462 v2199022206463
theorem v549755551615 : checked 38 549755551615 = true := join 38 549755551615 (by decide +kernel) v1099511103230 v1099511103231
theorem v274877775807 : checked 37 274877775807 = true := join 37 274877775807 (by decide +kernel) v549755551614 v549755551615
theorem v137438887903 : checked 36 137438887903 = true := join 36 137438887903 (by decide +kernel) v274877775806 v274877775807
theorem v68719443951 : checked 35 68719443951 = true := join 35 68719443951 (by decide +kernel) v137438887902 v137438887903
theorem v34359721975 : checked 34 34359721975 = true := join 34 34359721975 (by decide +kernel) v68719443950 v68719443951
theorem v17179860987 : checked 33 17179860987 = true := join 33 17179860987 (by decide +kernel) v34359721974 v34359721975
theorem v8589930493 : checked 32 8589930493 = true := join 32 8589930493 (by decide +kernel) v17179860986 v17179860987
theorem v4294965246 : checked 31 4294965246 = true := join 31 4294965246 (by decide +kernel) v8589930492 v8589930493
theorem v17179860988 : checked 33 17179860988 = true := by decide +kernel
theorem v34359721978 : checked 34 34359721978 = true := by decide +kernel
theorem v68719443958 : checked 35 68719443958 = true := by decide +kernel
theorem v137438887918 : checked 36 137438887918 = true := by decide +kernel
theorem v274877775838 : checked 37 274877775838 = true := by decide +kernel
theorem v549755551678 : checked 38 549755551678 = true := by decide +kernel
theorem v1099511103358 : checked 39 1099511103358 = true := by decide +kernel
theorem v2199022206718 : checked 40 2199022206718 = true := by decide +kernel
theorem v4398044413438 : checked 41 4398044413438 = true := by decide +kernel
theorem v8796088826878 : checked 42 8796088826878 = true := by decide +kernel
theorem v8796088826879 : checked 42 8796088826879 = true := by decide +kernel
theorem v4398044413439 : checked 41 4398044413439 = true := join 41 4398044413439 (by decide +kernel) v8796088826878 v8796088826879
theorem v2199022206719 : checked 40 2199022206719 = true := join 40 2199022206719 (by decide +kernel) v4398044413438 v4398044413439
theorem v1099511103359 : checked 39 1099511103359 = true := join 39 1099511103359 (by decide +kernel) v2199022206718 v2199022206719
theorem v549755551679 : checked 38 549755551679 = true := join 38 549755551679 (by decide +kernel) v1099511103358 v1099511103359
theorem v274877775839 : checked 37 274877775839 = true := join 37 274877775839 (by decide +kernel) v549755551678 v549755551679
theorem v137438887919 : checked 36 137438887919 = true := join 36 137438887919 (by decide +kernel) v274877775838 v274877775839
theorem v68719443959 : checked 35 68719443959 = true := join 35 68719443959 (by decide +kernel) v137438887918 v137438887919
theorem v34359721979 : checked 34 34359721979 = true := join 34 34359721979 (by decide +kernel) v68719443958 v68719443959
theorem v17179860989 : checked 33 17179860989 = true := join 33 17179860989 (by decide +kernel) v34359721978 v34359721979
theorem v8589930494 : checked 32 8589930494 = true := join 32 8589930494 (by decide +kernel) v17179860988 v17179860989
theorem v34359721980 : checked 34 34359721980 = true := by decide +kernel
theorem v68719443962 : checked 35 68719443962 = true := by decide +kernel
theorem v137438887926 : checked 36 137438887926 = true := by decide +kernel
theorem v274877775854 : checked 37 274877775854 = true := by decide +kernel
theorem v549755551710 : checked 38 549755551710 = true := by decide +kernel
theorem v1099511103422 : checked 39 1099511103422 = true := by decide +kernel
theorem v2199022206846 : checked 40 2199022206846 = true := by decide +kernel
theorem v2199022206847 : checked 40 2199022206847 = true := by decide +kernel
theorem v1099511103423 : checked 39 1099511103423 = true := join 39 1099511103423 (by decide +kernel) v2199022206846 v2199022206847
theorem v549755551711 : checked 38 549755551711 = true := join 38 549755551711 (by decide +kernel) v1099511103422 v1099511103423
theorem v274877775855 : checked 37 274877775855 = true := join 37 274877775855 (by decide +kernel) v549755551710 v549755551711
theorem v137438887927 : checked 36 137438887927 = true := join 36 137438887927 (by decide +kernel) v274877775854 v274877775855
theorem v68719443963 : checked 35 68719443963 = true := join 35 68719443963 (by decide +kernel) v137438887926 v137438887927
theorem v34359721981 : checked 34 34359721981 = true := join 34 34359721981 (by decide +kernel) v68719443962 v68719443963
theorem v17179860990 : checked 33 17179860990 = true := join 33 17179860990 (by decide +kernel) v34359721980 v34359721981
theorem v68719443964 : checked 35 68719443964 = true := by decide +kernel
theorem v137438887930 : checked 36 137438887930 = true := by decide +kernel
theorem v274877775862 : checked 37 274877775862 = true := by decide +kernel
theorem v549755551726 : checked 38 549755551726 = true := by decide +kernel
theorem v1099511103454 : checked 39 1099511103454 = true := by decide +kernel
theorem v2199022206910 : checked 40 2199022206910 = true := by decide +kernel
theorem v2199022206911 : checked 40 2199022206911 = true := by decide +kernel
theorem v1099511103455 : checked 39 1099511103455 = true := join 39 1099511103455 (by decide +kernel) v2199022206910 v2199022206911
theorem v549755551727 : checked 38 549755551727 = true := join 38 549755551727 (by decide +kernel) v1099511103454 v1099511103455
theorem v274877775863 : checked 37 274877775863 = true := join 37 274877775863 (by decide +kernel) v549755551726 v549755551727
theorem v137438887931 : checked 36 137438887931 = true := join 36 137438887931 (by decide +kernel) v274877775862 v274877775863
theorem v68719443965 : checked 35 68719443965 = true := join 35 68719443965 (by decide +kernel) v137438887930 v137438887931
theorem v34359721982 : checked 34 34359721982 = true := join 34 34359721982 (by decide +kernel) v68719443964 v68719443965
theorem v137438887932 : checked 36 137438887932 = true := by decide +kernel
theorem v274877775866 : checked 37 274877775866 = true := by decide +kernel
theorem v549755551734 : checked 38 549755551734 = true := by decide +kernel
theorem v1099511103470 : checked 39 1099511103470 = true := by decide +kernel
theorem v2199022206942 : checked 40 2199022206942 = true := by decide +kernel
theorem v4398044413886 : checked 41 4398044413886 = true := by decide +kernel
theorem v4398044413887 : checked 41 4398044413887 = true := by decide +kernel
theorem v2199022206943 : checked 40 2199022206943 = true := join 40 2199022206943 (by decide +kernel) v4398044413886 v4398044413887
theorem v1099511103471 : checked 39 1099511103471 = true := join 39 1099511103471 (by decide +kernel) v2199022206942 v2199022206943
theorem v549755551735 : checked 38 549755551735 = true := join 38 549755551735 (by decide +kernel) v1099511103470 v1099511103471
theorem v274877775867 : checked 37 274877775867 = true := join 37 274877775867 (by decide +kernel) v549755551734 v549755551735
theorem v137438887933 : checked 36 137438887933 = true := join 36 137438887933 (by decide +kernel) v274877775866 v274877775867
theorem v68719443966 : checked 35 68719443966 = true := join 35 68719443966 (by decide +kernel) v137438887932 v137438887933
theorem v274877775868 : checked 37 274877775868 = true := by decide +kernel
theorem v549755551738 : checked 38 549755551738 = true := by decide +kernel
theorem v1099511103478 : checked 39 1099511103478 = true := by decide +kernel
theorem v2199022206958 : checked 40 2199022206958 = true := by decide +kernel
theorem v4398044413918 : checked 41 4398044413918 = true := by decide +kernel
theorem v4398044413919 : checked 41 4398044413919 = true := by decide +kernel
theorem v2199022206959 : checked 40 2199022206959 = true := join 40 2199022206959 (by decide +kernel) v4398044413918 v4398044413919
theorem v1099511103479 : checked 39 1099511103479 = true := join 39 1099511103479 (by decide +kernel) v2199022206958 v2199022206959
theorem v549755551739 : checked 38 549755551739 = true := join 38 549755551739 (by decide +kernel) v1099511103478 v1099511103479
theorem v274877775869 : checked 37 274877775869 = true := join 37 274877775869 (by decide +kernel) v549755551738 v549755551739
theorem v137438887934 : checked 36 137438887934 = true := join 36 137438887934 (by decide +kernel) v274877775868 v274877775869
theorem v549755551740 : checked 38 549755551740 = true := by decide +kernel
theorem v1099511103482 : checked 39 1099511103482 = true := by decide +kernel
theorem v2199022206966 : checked 40 2199022206966 = true := by decide +kernel
theorem v4398044413934 : checked 41 4398044413934 = true := by decide +kernel
theorem v8796088827870 : checked 42 8796088827870 = true := by decide +kernel
theorem v8796088827871 : checked 42 8796088827871 = true := by decide +kernel
theorem v4398044413935 : checked 41 4398044413935 = true := join 41 4398044413935 (by decide +kernel) v8796088827870 v8796088827871
theorem v2199022206967 : checked 40 2199022206967 = true := join 40 2199022206967 (by decide +kernel) v4398044413934 v4398044413935
theorem v1099511103483 : checked 39 1099511103483 = true := join 39 1099511103483 (by decide +kernel) v2199022206966 v2199022206967
theorem v549755551741 : checked 38 549755551741 = true := join 38 549755551741 (by decide +kernel) v1099511103482 v1099511103483
theorem v274877775870 : checked 37 274877775870 = true := join 37 274877775870 (by decide +kernel) v549755551740 v549755551741
theorem v1099511103484 : checked 39 1099511103484 = true := by decide +kernel
theorem v1099511103485 : checked 39 1099511103485 = true := by decide +kernel
theorem v549755551742 : checked 38 549755551742 = true := join 38 549755551742 (by decide +kernel) v1099511103484 v1099511103485
theorem v2199022206972 : checked 40 2199022206972 = true := by decide +kernel
theorem v2199022206973 : checked 40 2199022206973 = true := by decide +kernel
theorem v1099511103486 : checked 39 1099511103486 = true := join 39 1099511103486 (by decide +kernel) v2199022206972 v2199022206973
theorem v4398044413948 : checked 41 4398044413948 = true := by decide +kernel
theorem v8796088827898 : checked 42 8796088827898 = true := by decide +kernel
theorem v8796088827899 : checked 42 8796088827899 = true := by decide +kernel
theorem v4398044413949 : checked 41 4398044413949 = true := join 41 4398044413949 (by decide +kernel) v8796088827898 v8796088827899
theorem v2199022206974 : checked 40 2199022206974 = true := join 40 2199022206974 (by decide +kernel) v4398044413948 v4398044413949
theorem v8796088827900 : checked 42 8796088827900 = true := by decide +kernel
theorem v17592177655802 : checked 43 17592177655802 = true := by decide +kernel
theorem v17592177655803 : checked 43 17592177655803 = true := by decide +kernel
theorem v8796088827901 : checked 42 8796088827901 = true := join 42 8796088827901 (by decide +kernel) v17592177655802 v17592177655803
theorem v4398044413950 : checked 41 4398044413950 = true := join 41 4398044413950 (by decide +kernel) v8796088827900 v8796088827901
theorem v8796088827902 : checked 42 8796088827902 = true := by decide +kernel
theorem v17592177655806 : checked 43 17592177655806 = true := by decide +kernel
theorem v35184355311614 : checked 44 35184355311614 = true := by decide +kernel
theorem v70368710623230 : checked 45 70368710623230 = true := by decide +kernel
theorem v140737421246462 : checked 46 140737421246462 = true := by decide +kernel
theorem v281474842492926 : checked 47 281474842492926 = true := by decide +kernel
theorem v562949684985854 : checked 48 562949684985854 = true := by decide +kernel
theorem v1125899369971710 : checked 49 1125899369971710 = true := by decide +kernel
theorem v2251798739943422 : checked 50 2251798739943422 = true := by decide +kernel
theorem v4503597479886846 : checked 51 4503597479886846 = true := by decide +kernel
theorem v9007194959773694 : checked 52 9007194959773694 = true := by decide +kernel
theorem v18014389919547390 : checked 53 18014389919547390 = true := by decide +kernel
theorem v18014389919547391 : checked 53 18014389919547391 = true := by decide +kernel
theorem v9007194959773695 : checked 52 9007194959773695 = true := join 52 9007194959773695 (by decide +kernel) v18014389919547390 v18014389919547391
theorem v4503597479886847 : checked 51 4503597479886847 = true := join 51 4503597479886847 (by decide +kernel) v9007194959773694 v9007194959773695
theorem v2251798739943423 : checked 50 2251798739943423 = true := join 50 2251798739943423 (by decide +kernel) v4503597479886846 v4503597479886847
theorem v1125899369971711 : checked 49 1125899369971711 = true := join 49 1125899369971711 (by decide +kernel) v2251798739943422 v2251798739943423
theorem v562949684985855 : checked 48 562949684985855 = true := join 48 562949684985855 (by decide +kernel) v1125899369971710 v1125899369971711
theorem v281474842492927 : checked 47 281474842492927 = true := join 47 281474842492927 (by decide +kernel) v562949684985854 v562949684985855
theorem v140737421246463 : checked 46 140737421246463 = true := join 46 140737421246463 (by decide +kernel) v281474842492926 v281474842492927
theorem v70368710623231 : checked 45 70368710623231 = true := join 45 70368710623231 (by decide +kernel) v140737421246462 v140737421246463
theorem v35184355311615 : checked 44 35184355311615 = true := join 44 35184355311615 (by decide +kernel) v70368710623230 v70368710623231
theorem v17592177655807 : checked 43 17592177655807 = true := join 43 17592177655807 (by decide +kernel) v35184355311614 v35184355311615
theorem v8796088827903 : checked 42 8796088827903 = true := join 42 8796088827903 (by decide +kernel) v17592177655806 v17592177655807
theorem v4398044413951 : checked 41 4398044413951 = true := join 41 4398044413951 (by decide +kernel) v8796088827902 v8796088827903
theorem v2199022206975 : checked 40 2199022206975 = true := join 40 2199022206975 (by decide +kernel) v4398044413950 v4398044413951
theorem v1099511103487 : checked 39 1099511103487 = true := join 39 1099511103487 (by decide +kernel) v2199022206974 v2199022206975
theorem v549755551743 : checked 38 549755551743 = true := join 38 549755551743 (by decide +kernel) v1099511103486 v1099511103487
theorem v274877775871 : checked 37 274877775871 = true := join 37 274877775871 (by decide +kernel) v549755551742 v549755551743
theorem v137438887935 : checked 36 137438887935 = true := join 36 137438887935 (by decide +kernel) v274877775870 v274877775871
theorem v68719443967 : checked 35 68719443967 = true := join 35 68719443967 (by decide +kernel) v137438887934 v137438887935
theorem v34359721983 : checked 34 34359721983 = true := join 34 34359721983 (by decide +kernel) v68719443966 v68719443967
theorem v17179860991 : checked 33 17179860991 = true := join 33 17179860991 (by decide +kernel) v34359721982 v34359721983
theorem v8589930495 : checked 32 8589930495 = true := join 32 8589930495 (by decide +kernel) v17179860990 v17179860991
theorem v4294965247 : checked 31 4294965247 = true := join 31 4294965247 (by decide +kernel) v8589930494 v8589930495
theorem v2147482623 : checked 30 2147482623 = true := join 30 2147482623 (by decide +kernel) v4294965246 v4294965247
theorem v1073741311 : checked 29 1073741311 = true := join 29 1073741311 (by decide +kernel) v2147482622 v2147482623
theorem v536870655 : checked 28 536870655 = true := join 28 536870655 (by decide +kernel) v1073741310 v1073741311
theorem v268435327 : checked 27 268435327 = true := join 27 268435327 (by decide +kernel) v536870654 v536870655
theorem v16777208 : checked 23 16777208 = true := by decide +kernel
theorem v33554418 : checked 24 33554418 = true := by decide +kernel
theorem v67108838 : checked 25 67108838 = true := by decide +kernel
theorem v134217678 : checked 26 134217678 = true := by decide +kernel
theorem v268435358 : checked 27 268435358 = true := by decide +kernel
theorem v536870718 : checked 28 536870718 = true := by decide +kernel
theorem v1073741438 : checked 29 1073741438 = true := by decide +kernel
theorem v2147482878 : checked 30 2147482878 = true := by decide +kernel
theorem v4294965758 : checked 31 4294965758 = true := by decide +kernel
theorem v8589931518 : checked 32 8589931518 = true := by decide +kernel
theorem v17179863038 : checked 33 17179863038 = true := by decide +kernel
theorem v34359726078 : checked 34 34359726078 = true := by decide +kernel
theorem v68719452158 : checked 35 68719452158 = true := by decide +kernel
theorem v137438904318 : checked 36 137438904318 = true := by decide +kernel
theorem v274877808638 : checked 37 274877808638 = true := by decide +kernel
theorem v549755617278 : checked 38 549755617278 = true := by decide +kernel
theorem v1099511234558 : checked 39 1099511234558 = true := by decide +kernel
theorem v2199022469118 : checked 40 2199022469118 = true := by decide +kernel
theorem v2199022469119 : checked 40 2199022469119 = true := by decide +kernel
theorem v1099511234559 : checked 39 1099511234559 = true := join 39 1099511234559 (by decide +kernel) v2199022469118 v2199022469119
theorem v549755617279 : checked 38 549755617279 = true := join 38 549755617279 (by decide +kernel) v1099511234558 v1099511234559
theorem v274877808639 : checked 37 274877808639 = true := join 37 274877808639 (by decide +kernel) v549755617278 v549755617279
theorem v137438904319 : checked 36 137438904319 = true := join 36 137438904319 (by decide +kernel) v274877808638 v274877808639
theorem v68719452159 : checked 35 68719452159 = true := join 35 68719452159 (by decide +kernel) v137438904318 v137438904319
theorem v34359726079 : checked 34 34359726079 = true := join 34 34359726079 (by decide +kernel) v68719452158 v68719452159
theorem v17179863039 : checked 33 17179863039 = true := join 33 17179863039 (by decide +kernel) v34359726078 v34359726079
theorem v8589931519 : checked 32 8589931519 = true := join 32 8589931519 (by decide +kernel) v17179863038 v17179863039
theorem v4294965759 : checked 31 4294965759 = true := join 31 4294965759 (by decide +kernel) v8589931518 v8589931519
theorem v2147482879 : checked 30 2147482879 = true := join 30 2147482879 (by decide +kernel) v4294965758 v4294965759
theorem v1073741439 : checked 29 1073741439 = true := join 29 1073741439 (by decide +kernel) v2147482878 v2147482879
theorem v536870719 : checked 28 536870719 = true := join 28 536870719 (by decide +kernel) v1073741438 v1073741439
theorem v268435359 : checked 27 268435359 = true := join 27 268435359 (by decide +kernel) v536870718 v536870719
theorem v134217679 : checked 26 134217679 = true := join 26 134217679 (by decide +kernel) v268435358 v268435359
theorem v67108839 : checked 25 67108839 = true := join 25 67108839 (by decide +kernel) v134217678 v134217679
theorem v33554419 : checked 24 33554419 = true := join 24 33554419 (by decide +kernel) v67108838 v67108839
theorem v16777209 : checked 23 16777209 = true := join 23 16777209 (by decide +kernel) v33554418 v33554419
theorem v8388604 : checked 22 8388604 = true := join 22 8388604 (by decide +kernel) v16777208 v16777209
theorem v33554420 : checked 24 33554420 = true := by decide +kernel
theorem v67108842 : checked 25 67108842 = true := by decide +kernel
theorem v134217686 : checked 26 134217686 = true := by decide +kernel
theorem v268435374 : checked 27 268435374 = true := by decide +kernel
theorem v536870750 : checked 28 536870750 = true := by decide +kernel
theorem v1073741502 : checked 29 1073741502 = true := by decide +kernel
theorem v2147483006 : checked 30 2147483006 = true := by decide +kernel
theorem v4294966014 : checked 31 4294966014 = true := by decide +kernel
theorem v8589932030 : checked 32 8589932030 = true := by decide +kernel
theorem v17179864062 : checked 33 17179864062 = true := by decide +kernel
theorem v34359728126 : checked 34 34359728126 = true := by decide +kernel
theorem v68719456254 : checked 35 68719456254 = true := by decide +kernel
theorem v137438912510 : checked 36 137438912510 = true := by decide +kernel
theorem v274877825022 : checked 37 274877825022 = true := by decide +kernel
theorem v549755650046 : checked 38 549755650046 = true := by decide +kernel
theorem v1099511300094 : checked 39 1099511300094 = true := by decide +kernel
theorem v2199022600190 : checked 40 2199022600190 = true := by decide +kernel
theorem v4398045200382 : checked 41 4398045200382 = true := by decide +kernel
theorem v8796090400766 : checked 42 8796090400766 = true := by decide +kernel
theorem v17592180801534 : checked 43 17592180801534 = true := by decide +kernel
theorem v17592180801535 : checked 43 17592180801535 = true := by decide +kernel
theorem v8796090400767 : checked 42 8796090400767 = true := join 42 8796090400767 (by decide +kernel) v17592180801534 v17592180801535
theorem v4398045200383 : checked 41 4398045200383 = true := join 41 4398045200383 (by decide +kernel) v8796090400766 v8796090400767
theorem v2199022600191 : checked 40 2199022600191 = true := join 40 2199022600191 (by decide +kernel) v4398045200382 v4398045200383
theorem v1099511300095 : checked 39 1099511300095 = true := join 39 1099511300095 (by decide +kernel) v2199022600190 v2199022600191
theorem v549755650047 : checked 38 549755650047 = true := join 38 549755650047 (by decide +kernel) v1099511300094 v1099511300095
theorem v274877825023 : checked 37 274877825023 = true := join 37 274877825023 (by decide +kernel) v549755650046 v549755650047
theorem v137438912511 : checked 36 137438912511 = true := join 36 137438912511 (by decide +kernel) v274877825022 v274877825023
theorem v68719456255 : checked 35 68719456255 = true := join 35 68719456255 (by decide +kernel) v137438912510 v137438912511
theorem v34359728127 : checked 34 34359728127 = true := join 34 34359728127 (by decide +kernel) v68719456254 v68719456255
theorem v17179864063 : checked 33 17179864063 = true := join 33 17179864063 (by decide +kernel) v34359728126 v34359728127
theorem v8589932031 : checked 32 8589932031 = true := join 32 8589932031 (by decide +kernel) v17179864062 v17179864063
theorem v4294966015 : checked 31 4294966015 = true := join 31 4294966015 (by decide +kernel) v8589932030 v8589932031
theorem v2147483007 : checked 30 2147483007 = true := join 30 2147483007 (by decide +kernel) v4294966014 v4294966015
theorem v1073741503 : checked 29 1073741503 = true := join 29 1073741503 (by decide +kernel) v2147483006 v2147483007
theorem v536870751 : checked 28 536870751 = true := join 28 536870751 (by decide +kernel) v1073741502 v1073741503
theorem v268435375 : checked 27 268435375 = true := join 27 268435375 (by decide +kernel) v536870750 v536870751
theorem v134217687 : checked 26 134217687 = true := join 26 134217687 (by decide +kernel) v268435374 v268435375
theorem v67108843 : checked 25 67108843 = true := join 25 67108843 (by decide +kernel) v134217686 v134217687
theorem v33554421 : checked 24 33554421 = true := join 24 33554421 (by decide +kernel) v67108842 v67108843
theorem v16777210 : checked 23 16777210 = true := join 23 16777210 (by decide +kernel) v33554420 v33554421

end Erdos789
