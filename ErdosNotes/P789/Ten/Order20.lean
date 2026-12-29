import ErdosNotes.P789.Ten.Atoms

/-!
The displayed pairs or triples of equations contradict strict ordering.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Erdos789.Ten

theorem c2667 {x : ℕ → ℤ} (h : OddEvenBad x) : e135 x → e191 x → e306 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2668 {x : ℕ → ℤ} (h : OddEvenBad x) : e139 x → e153 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2669 {x : ℕ → ℤ} (h : OddEvenBad x) : e139 x → e191 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2670 {x : ℕ → ℤ} (h : OddEvenBad x) : e139 x → e191 x → e306 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2671 {x : ℕ → ℤ} (h : OddEvenBad x) : e139 x → e191 x → e312 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2672 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e183 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2673 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e187 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2674 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e195 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2675 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e200 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2676 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e258 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2677 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e260 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2678 {x : ℕ → ℤ} (h : OddEvenBad x) : e141 x → e300 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2679 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e187 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2680 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e187 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2681 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e195 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2682 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e195 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2683 {x : ℕ → ℤ} (h : OddEvenBad x) : e143 x → e199 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2684 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e181 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2685 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e181 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2686 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e195 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2687 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e199 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2688 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e291 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2690 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e302 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2691 {x : ℕ → ℤ} (h : OddEvenBad x) : e145 x → e308 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2692 {x : ℕ → ℤ} (h : OddEvenBad x) : e147 x → e195 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2694 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → e157 x → e317 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2695 {x : ℕ → ℤ} (h : OddEvenBad x) : e151 x → e185 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2696 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e181 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2697 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e181 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2698 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e181 x → e310 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2699 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e183 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2700 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e185 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2701 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e187 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2703 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e191 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2704 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e191 x → e313 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2705 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e199 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2706 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e199 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2707 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e199 x → e306 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2708 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e291 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2709 {x : ℕ → ℤ} (h : OddEvenBad x) : e153 x → e308 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2710 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e176 x → e195 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2711 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e181 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2712 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e183 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2713 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e187 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2714 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e195 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2715 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e199 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2716 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e258 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2717 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e260 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2718 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e292 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2719 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e294 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2720 {x : ℕ → ℤ} (h : OddEvenBad x) : e157 x → e300 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2721 {x : ℕ → ℤ} (h : OddEvenBad x) : e179 x → e208 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2722 {x : ℕ → ℤ} (h : OddEvenBad x) : e180 x → e228 x → e302 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2723 {x : ℕ → ℤ} (h : OddEvenBad x) : e217 x → e251 x → e304 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2724 {x : ℕ → ℤ} (h : OddEvenBad x) : e264 x → e296 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2725 {x : ℕ → ℤ} (h : OddEvenBad x) : e268 x → e296 x → e308 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2726 {x : ℕ → ℤ} (h : OddEvenBad x) : e273 x → e308 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega

theorem c2727 {x : ℕ → ℤ} (h : OddEvenBad x) : e277 x → e308 x → e311 x → False :=
  fun a b c => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ordered h
    omega


end Erdos789.Ten
