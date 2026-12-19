import TridentTip261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident.Edge
open Wheel
open Wheel.Hyperbola (vertical axes)
variable {f:Coeff} {K:Set Plane} {m d e:ℝ}

namespace Boundary
variable (h:Boundary f K m) (he:e^2=1) {y:ℝ} {x z:Plane}
def leaf (K:Set Plane) (e:ℝ):={z∈rim K|0≤e*z.1}
theorem compact (h:Boundary f K m) (e:ℝ):IsCompact (leaf K e):=
  h.toGuard.compact_rim.inter_right (isClosed_le continuous_const (continuous_const.mul continuous_fst))
include he
theorem level (u:d^2=1) {t:ℝ} (ht:0<t) (hl:t≤h.tip u):
    ∃ z∈leaf K e,z.2=d*t:=by
  obtain ⟨a,ha,hr⟩:=h.hit u he ht ((h.beginR u e).symm ▸ hl)
  refine ⟨h.P u e a,⟨h.mem u e a,?_⟩,?_⟩ <;> rw [h.value,hr]
  · change 0≤e*(e*a*t)
    rw [←mul_assoc,←mul_assoc,←pow_two,he,one_mul]
    exact mul_nonneg ha ht.le
theorem existsAt (hs:h.deep) (hy:y∈Ioc 0 h.cap):
    ∃ z∈leaf K e,z.2=y-m:=by
  rcases lt_trichotomy y m with hu|rfl|hu
  · unfold deep at hs
    obtain ⟨z,hz,hv⟩:=h.level he (d:= -1) (by norm_num) (sub_pos.mpr hu) (by linarith only [hs,hy.1])
    exact ⟨z,hz,by linarith only [hv]⟩
  · have ha:(e,0)≠(0:Plane):=by intro hh;have hj:e=0:=congrArg Prod.fst hh;simp [hj] at he
    obtain ⟨r,hr,ha⟩:=h.toGuard.point ha
    refine ⟨_,⟨ha,?_⟩,?_⟩
    · change 0≤e*(r*e)
      rw [mul_left_comm,←pow_two,he,mul_one];exact hr.le
    simp
  unfold cap at hy
  simpa using h.level he (d:=1) (by norm_num) (sub_pos.mpr hu) (by linarith only [hy.2])

include h
theorem uniqueLevel (u:d^2=1) (hx:x∈leaf K e) (hz:z∈leaf K e) (ht:z.2=x.2)
    (hy:0<m+x.2) (hl:0<d*x.2):z=x:=by
  obtain ⟨a,ha,hR,hP⟩:=h.represent u he hx.1 hx.2 hl
  obtain ⟨b,hb,hS,hQ⟩:=h.represent u he hz.1 hz.2 (by rwa [ht])
  rw [ht,←hR] at hS
  have hp:0<m+d*h.R u e a:=by rw [hR,←mul_assoc,←pow_two,u,one_mul];exact hy
  rcases lt_trichotomy a b with hn|rfl|hn
  · exact ((h.falls u he ha hn hp).ne hS).elim
  · exact hQ.symm.trans hP
  exact ((h.falls u he hb hn (hS.symm ▸ hp)).ne hS.symm).elim
theorem unique (hx:x∈leaf K e) (hz:z∈leaf K e) (ht:z.2=x.2) (hy:0<m+x.2):z=x:=by
  rcases lt_trichotomy x.2 0 with hn|hn|hn
  · exact h.uniqueLevel he (d:= -1) (by norm_num) hx hz ht hy (by linarith)
  swap;exact h.uniqueLevel he (d:=1) (by norm_num) hx hz ht hy (by linarith)
  have hp {p:Plane} (ha:p∈leaf K e) (hb:p.2=0):0<e*p.1:=by
    apply lt_of_le_of_ne ha.2
    intro hh
    have hh':p.1=0:=(mul_eq_zero.mp hh.symm).resolve_left (by intro hv;simp [hv] at he)
    exact h.toGuard.nonzero ha.1.1 (Prod.ext hh' hb)
  have hv:=mul_pos (hp hz (ht.trans hn)) (hp hx hn)
  rw [mul_mul_mul_comm,←pow_two,he,one_mul] at hv
  let B:=vertical 1 (by norm_num)
  apply Face.same_ray (B:=B) hz.1 hx.1
  · simp [B,(axes (d:=1) (by norm_num) _).1,ht,hn]
  · simp [B,(axes (d:=1) (by norm_num) _).1,hn]
  simpa [B,(axes (d:=1) (by norm_num) _).2] using hv
end Boundary
end Chambers.Trident.Edge