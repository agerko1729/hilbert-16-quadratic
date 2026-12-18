import OvalZero261

/-! Any two normalized rectangles with positive traces and
    vacant lower half-plane belong to the same component. -/
open Set
noncomputable section
namespace Chambers.Fence.Fact.Shape
variable {u v : Shape} {b c : ℝ}

theorem strip_of (hu : u.Base) (hf : b^2<u.width)
    (hm : 0<tr (u.F b) M) (hn : 0<tr (u.F b) u.N) : u.Strip b := by
  rw [F,tm,sub_pos] at hm
  rw [F,tn _ _ hu.right.ne',lt_div_iff₀ hu.right,zero_mul,sub_pos] at hn
  exact ⟨hu,hf,hm,hn⟩

theorem middle : ∃ u : Shape, u.Strip 0 ∧ u.F 0∈U := by
  obtain ⟨p,m,n,h,he,hm,hn,hp⟩ := bridge_raw
  obtain ⟨u,b,a,hr,hg,ha,hb,hj,_,_,h₁,h₂⟩ := standardize h hp
  rw [he,mul_zero] at hb
  subst b
  exact ⟨u,strip_of hr hg (h₁.symm ▸ mul_pos ha hm) (h₂.symm ▸ mul_pos ha hn),hj.target_mem⟩

theorem Strip.to_middle (hu : u.Strip b) (hp : u.F b∈U) (hr : u.Alone b)
    (hv : v.Strip 0) (hq : v.F 0∈U) : JoinedIn U (u.F b) (v.F 0) := by
  have climb (i : Bool) (c : ℝ) (hc : Region i u c) : JoinedIn U (u.F c) (v.F 0) := by
    obtain ⟨_,he,hj⟩ := hv.bridge hq i
    exact (hc.join he).trans hj.symm
  rcases lt_trichotomy b 0 with h | h | h
  · exact climb false b ⟨hu,hr,h⟩
  · subst b
    obtain ⟨c,hc,hj⟩ := hu.bridge hp true
    exact hj.trans (climb true c hc)
  exact climb true b ⟨hu,hr,h⟩

theorem Strip.join (hu : u.Strip b) (hp : u.F b∈U) (hr : u.Alone b)
    (hv : v.Strip c) (hq : v.F c∈U) (hs : v.Alone c) : JoinedIn U (u.F b) (v.F c) := by
  obtain ⟨w,hw,ht⟩ := middle
  exact (hu.to_middle hp hr hw ht).trans (hv.to_middle hq hs hw ht).symm

end Chambers.Fence.Fact.Shape
