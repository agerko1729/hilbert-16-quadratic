import SkiesLinePost261

/-! Ordinary weak foci on the horizontal-line wall. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.LineBridge
open Chambers.Affine Chart Wheel
def east : Model := ⟨-1,1,-4/3⟩
def west : Model := ⟨-1,-1,-4⟩
namespace Model
variable (z : Model)
def raw : Offset.Raw := ⟨2,-z.d,z.c,z.d,-z.h-z.c,z.h,0⟩
def Fits := z=post ∨ z=east ∨ z=west
theorem top : vel z.F mark=0 ∧ det z.F mark=z.a ∧ tr z.F mark=0 := by
  simp [mark,F,rect_vel,rect_det,rect_tr,a,Prod.ext_iff];ring
theorem first (ha : 0<z.a) : (Real.sqrt z.a)^3*Hopf.first z.F mark= -z.d*z.b := by
  have hv := z.top
  have hp : z.raw.make=z.F := rfl
  have hh : tr z.raw.make mark=0 := hv.2.2
  have hd : 0<det z.raw.make mark := ha.trans_eq hv.2.1.symm
  have hr : Real.sqrt z.a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [←hp,Hopf.first,Tests.modal hh hd one_ne_zero,FourCycles.Focus.General.D4_formula]
  unfold Tests.model;rw [hp,hv.2.1]
  simp only [mark,raw,div_one]
  field_simp
  have he := Real.sq_sqrt ha.le
  unfold a b at *
  linear_combination -2*z.d*he

variable {z}
namespace Fits
variable (h : Fits z)
include h
theorem positive : 0<z.a := by rcases h with rfl|rfl|rfl <;> norm_num [a,post,east,west]
theorem c_neg : z.c<0 := by rcases h with rfl|rfl|rfl <;> norm_num [post,east,west]
theorem infinity : ¬badInfinity z.F ∧ angularTag z.F=3 := by
  have he : leadResultant z.F=2*z.c := by simp [leadResultant,Binary.resultant,F,Chart.rect]
  have hf : LeadingRegular z.F := (leading_polynomial _).mpr (.inl (he.trans_ne (mul_ne_zero two_ne_zero h.c_neg.ne)))
  have hd : delta z.F=z.d^2-4*z.c := by simp [delta,Binary.delta,F,Chart.rect];ring
  have hh : 0<delta z.F := by rw [hd];linarith only [h.c_neg,sq_nonneg z.d]
  exact ⟨infinity_regular hf hh.ne',ite_eq_left hh⟩
theorem axis {p : Plane} (hz : vel z.F p=0) (hy : p.2=0) :
    det z.F p≠0 ∧ 4*det z.F p≤tr z.F p^2 ∧ (det z.F p<0→p=(-1/2,0)) := by
  have he := congrArg Prod.fst hz
  simp [F,rect_vel,hy] at he
  have hs : 4*det z.F p≤tr z.F p^2 := by
    simp [F,rect_det,rect_tr,hy];linarith only [sq_nonneg (3*p.1+z.d)]
  have hg : 0<det z.F p ∨ p=(-1/2,0) ∧ det z.F p<0 := by
    by_cases hh : z=post
    · subst z
      have hi : (p.1+1)*(2*p.1+1)=0 := by unfold post at he;linarith only [he]
      rcases mul_eq_zero.mp hi with hv|hv
      · left;norm_num [F,rect_det,post,hy,show p.1= -1 by linarith only [hv]]
      right
      have hp : p=(-1/2,0) := Prod.ext (by linarith only [hv]) hy
      exact ⟨hp,by rw [hp];norm_num [post,F,rect_det]⟩
    have ha : z.h= -1 := by rcases h.resolve_left hh with rfl|rfl <;> rfl
    rw [ha] at he
    left;simp [F,rect_det,hy];linarith only [he,sq_nonneg p.1]
  rcases hg with hh|hh
  · exact ⟨hh.ne',hs,fun hv=>(hh.not_gt hv).elim⟩
  exact ⟨hh.2.ne,hs,fun _=>hh.1⟩
theorem cover {p : Plane} (hz : vel z.F p=0) :
    p=mark ∨ det z.F p≠0 ∧ 4*det z.F p≤tr z.F p^2 := by
  by_cases hy : p.2=0
  · exact .inr ⟨(h.axis hz hy).1,(h.axis hz hy).2.1⟩
  have hx : p.1=0 := by
    have hv := congrArg Prod.snd hz
    simpa [F,rect_vel,hy] using hv
  have he := congrArg Prod.fst hz
  simp [F,rect_vel,hx] at he
  have hp : (p.2-1)*(z.c*p.2-z.h)=0 := by linarith only [he]
  rcases mul_eq_zero.mp hp with hh|hh
  · exact .inl (Prod.ext hx (sub_eq_zero.mp hh))
  have hv : p=(0,z.h/z.c) := Prod.ext hx ((eq_div_iff h.c_neg.ne).mpr (by linarith only [hh]))
  right;rw [hv]
  rcases h with rfl|rfl|rfl <;> norm_num [F,rect_det,rect_tr,post,east,west]
theorem simple : SimpleZeros z.F := by
  intro p hp
  rcases h.cover hp with rfl|he
  · rw [z.top.2.1];exact h.positive.ne'
  exact he.1
theorem empty (p : Plane) (S : Set Space) (hr : Ribbon z.F p S) : False := by
  have hv := (h.cover hr.zero).resolve_right fun hs=>hr.focus.not_ge hs.2
  subst p
  have ha : z.AxisSafe (-1/2) := fun _ hz hy=> (h.axis hz hy).2.2
  have hu := z.online ha (by norm_num) hr
  rcases h with rfl|rfl|rfl
  · exact Post.excludes hr hu
  · exact east.excludes rfl (by norm_num [east]) (by norm_num [east,b]) hu hr
  exact west.excludes rfl (by norm_num [west]) (by norm_num [west,b]) hu hr
theorem clean : Hopf.Clean z.F mark := by
  have hv := z.top
  refine ⟨hv.1,h.positive.trans_eq hv.2.1.symm,hv.2.2,h.simple,h.infinity.1,?_,?_,?_⟩
  · intro hc
    obtain ⟨N⟩ := network_of_circuit hc
    obtain ⟨p,hp⟩ := N.pivot_of_three h.infinity.1 h.simple h.infinity.2
    exact h.empty p N.support (.inr ⟨N,hp,rfl⟩)
  · intro z T hz
    obtain ⟨p,hp⟩ := round_orbit hz
    exact h.empty p (range z) (.inl ⟨z,T,hz,hp,rfl⟩)
  intro p hz hd ht
  rcases h.cover hz with he|he
  · exact he
  rw [ht] at he
  linarith only [he.2,hd]
end Fits
end Model
end Chambers.Skies.Median.LineBridge