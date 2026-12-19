import SkiesGustRide261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
variable {e:Bool} {d:ℝ} {w:Data} {f:Coeff}
open Gust
theorem phase0 (hc:0<C) (hx:Base p x):eve (data p C x)=C^2*r p*(t p x-1):=by
  rw [eve,weak_zero (hx.roots hc) (hx.weak hc),Echo.shear hx]
theorem represents (h:w.Roots):data (w.k-1) w.C (point w)=atRate w 0:=
  back (at_roots h 0) (at_weak h)
theorem sample (h:w.Roots):F (w.k-1) w.C (point w) (rate w/w.C^2)=w:=by
  rw [F,represents h,reset,mul_div_cancel₀ _ (pow_ne_zero _ h.hC.ne'),rt_self]
theorem has_wake (h:Twins w):Wake w:=by
  obtain ⟨G,_,hG,hg,_⟩:=h.pair
  exact ⟨G,hG,hg,h.h.zn.2.1⟩
theorem to_home (ha:Candidate (dir e) w) (he:dir e*eve w≤0):
    ∃v,Holds (dir e) v w.f ∧ eve v=0:=by
  let p:=w.k-1
  let x:=point w
  let s:=rate w/w.C^2
  have h:=ha.1.h
  have hx:Base p x:=base h
  have hh:data p w.C x=atRate w 0:=represents h
  have hs:F p w.C x s=w:=sample h
  have ht:0<dir e*w.m:=by
    apply pos_of_mul_pos_left _ (sq_nonneg (rate w))
    nlinarith only [mul_pos ha.1.ht ha.2]
  have h₁:=phase0 h.hC hx
  have h₂:=shear (s:=s) h.hC hx
  rw [hh,eve,reset] at h₁
  change eve w=_ at h₁
  rw [hs] at h₂
  rw [h₁,mul_left_comm] at he
  rw [h₂,mul_left_comm] at ht
  have hu:test (data p w.C x)<0:=by rw [hh];exact ha.1.hu
  have hv:=replace (f:=w.f) h.hC hx ((eq_south h.hC).mp hu)
    (nonpos_of_mul_nonpos_right he (mul_pos (sq_pos_of_pos h.hC) hx.rp))
    (pos_of_mul_pos_right ht (sq_nonneg w.C)) (by rw [hs];exact has_wake ha.1)
  refine ⟨_,hv.mp ?_,?_⟩
  · rw [hh,Holds.rate_iff];exact ha.holds
  rw [phase0 h.hC (show Base p (aim p x) from home_good hx.power hx.gap hx.outer),aim,home_time hx.power,sub_self,mul_zero]
theorem adjust (ha:Candidate (dir e) w):
    ∃v,Candidate (dir e) v ∧ 0≤dir e*eve v ∧ JoinedIn U w.f v.f:=by
  rcases le_total 0 (dir e*eve w) with hu|hu
  · exact ⟨w,ha,hu,JoinedIn.refl ha.1.regular⟩
  obtain ⟨v,⟨z,hz,hj⟩,he⟩:=to_home ha hu
  refine ⟨_,hz,?_,hj⟩
  rw [eve,reset,←eve,he,mul_zero]
end Chambers.Skies.Median.Coast.Wave.Tide