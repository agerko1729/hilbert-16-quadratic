import TridentFall261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

namespace Boundary
variable (h:Boundary f K m) (u:d^2=1) (he:e^2=1) {z:Plane}
def tip:=h.R u 1 0
theorem beginR (e:ℝ):h.R u e 0=h.tip u:=by unfold tip R;simp
theorem tip_pos : 0<h.tip u:=h.rp u _ _
theorem tip_mem : (0,d*h.tip u)∈rim K:=by
  have ht:=h.mem u 1 0
  rw [h.value] at ht
  simpa only [one_mul,zero_mul,tip] using ht

include he in
theorem represent (hz:z∈rim K) (hx:0≤e*z.1) (hy:0<d*z.2) :
    ∃t,0≤t ∧ h.R u e t=d*z.2 ∧ h.P u e t=z:=by
  let B:=vertical d u
  have ha:=axes u z
  have hv:0<B.X z:=ha.1.symm ▸ hy
  have ht: B.X z=B.radius h.toGuard (B.u z):=(B.is_rim h.toGuard hv).mp hz
  let t:=e*z.1/(d*z.2)
  have hi:B.u z= -d*e*t:=by
    unfold Face.u t
    rw [ha.1,ha.2]
    calc
      _ = (-d*z.1/(d*z.2))*e^2:=by rw [he,mul_one]
      _ = _:=by ring
  have hR:h.R u e t=d*z.2:=by rw [hi,ha.1] at ht; exact ht.symm
  refine ⟨t,div_nonneg hx hy.le,hR,?_⟩
  unfold P Face.boundary
  rw [←hi,←ht]
  exact (B.coords hv.ne').symm

theorem magnitude (hz:z∈rim K) (hy:0<d*z.2)
    (hm:0<m+d*h.tip u):d*z.2≤h.tip u:=by
  obtain ⟨e,he,hx⟩:∃ e:ℝ,e^2=1 ∧ 0≤e*z.1:=by
    rcases le_total 0 z.1 with hu|hu
    · exact ⟨1,by norm_num,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  obtain ⟨t,ht,ha,hz⟩:=h.represent u he hz hx hy
  rw [←ha,←h.beginR u e]
  rcases ht.eq_or_lt with rfl|ht
  · rfl
  exact (h.falls u he le_rfl ht (by rwa [h.beginR])).le

def cap:=m+h.tip (d:=1) (by norm_num)
def deep:=m≤h.tip (d:= -1) (by norm_num)
theorem reaches (hz:z∈rim K) (hw:m+z.2≤0):h.deep:=by
  unfold deep
  by_contra! hn
  have ha:=h.magnitude (d:= -1) (by norm_num) hz (by linarith only [hw,h.pos]) (by linarith only [hn])
  linarith only [ha,hn,hw]
theorem cap_above:m<h.cap:=lt_add_of_pos_right m (h.tip_pos _)
end Boundary
end Chambers.Trident.Edge