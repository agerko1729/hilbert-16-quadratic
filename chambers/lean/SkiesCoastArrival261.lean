import SkiesCoastVacate261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {s t:ℝ}
theorem route_eve (w:Data) (t:ℝ):eve (route w t)=eve w:=by unfold eve route;rw [reset]
theorem Aligned.no_zero (ha:Aligned w) (ht:t∈Icc (0:ℝ) 1):(route w t).m≠0:=by
  rcases ht.1.eq_or_lt with he|he
  · rw [←he,route_nil];exact right_ne_zero_of_mul ha.ne'
  apply left_ne_zero_of_mul (b:=eve w)
  apply ne_of_gt
  have hv:(route w t).m=(1-t)*eve w+t*w.m:=by
    rw [route_m];unfold eve atRate Data.skew Data.m Data.N;ring
  rw [hv,add_mul,mul_assoc,mul_assoc]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (mul_self_nonneg _)) (mul_pos he ha)
theorem Aligned.sinks (ha:Aligned w) (h:Backing 1 (-1) w):Through w:=by
  intro t ht
  rcases ht.2.eq_or_lt with rfl|hh
  · rw [route_full];exact h.1.reg
  apply secured (as_branch h) ⟨ht.1,hh⟩
  have hv:tr (route w t).f (route w t).q<0:=by
    rw [value h.1.h];exact mul_neg_of_pos_of_neg ht.1 (by linarith only [h.2.2])
  exact .inr (Tame.sink (at_roots h.1.h _) hv (ha.no_zero ⟨ht.1.le,ht.2⟩))
def Arrival (s:ℝ) (w:Data):=∃z,Backing 1 s z ∧ Plain z ∧ Through z ∧
   Lane s z (atRate z 0) ∧ JoinedIn U w.f z.f
theorem Arrival.prepend (h:Arrival s w) (hj:JoinedIn U z.f w.f):Arrival s z:=by
  obtain ⟨x,hx,hp,ht,he,hh⟩:=h;exact ⟨x,hx,hp,ht,he,hj.trans hh⟩
theorem reaches (h:Backing 1 s w) (he:Plain w) (hg:Through w) (ht:¬neutral (atRate w 0).f):Arrival s w:=by
  have hv:=avoids (as_branch h) (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  rw [route_nil] at hv
  have hr:=at_roots h.1.h 0
  have hh:=at_weak h.1.h
  have ha:Lifted s (atRate w 0):=raised hr (weak_turn hr hh) (left_ne_zero_of_mul h.2.2.ne')
    (by rw [hh,mul_zero]) (fun _=>he.1) ht hv
  exact ⟨w,h,he,hg,weak_join h hg ha,JoinedIn.refl h.1.reg⟩
theorem aligned (h:Backing 1 s w) (he:Plain w) (hg:Through w):
    ∃z,Backing 1 s z ∧ Plain z ∧ Aligned z ∧ 0<eve w*eve z ∧ ¬neutral (atRate z 0).f ∧ JoinedIn U w.f z.f:=by
  have hv:∀ᶠ t in 𝓝 (0:ℝ),Aligned (route w t):=by
    have hh:0<(route w 0).m*eve (route w 0):=by rw [route_eve,route_nil];exact mul_self_pos.mpr he.2
    exact ((smooth_m (smooth w 0)).mul (open_eve (smooth w 0))).eventually_const_lt hh
  have hp:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioc (0:ℝ) 1:=Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,ha⟩:=(hp.and (hv.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hn,hj⟩:=strong_join h hg ht
  have hq:Backing 1 s (route w t):=⟨hn,h.2.1,by rw [value h.1.h,mul_left_comm];exact mul_pos ht.1 h.2.2⟩
  have hP:Plain (route w t):=⟨he.1,by rw [route_eve];exact he.2⟩
  obtain ⟨z,hz,hp,hm,hv,hs,h₁⟩:=weak_field hq one_pos hP ha
  rw [route_eve] at hv
  exact ⟨z,hz,hp,hm,hv,hs,hj.trans h₁⟩
theorem sink_arrival (h:Backing 1 (-1) w):Arrival (-1) w:=by
  obtain ⟨z,hz,hp,hm,hj⟩:=normal h one_pos
  obtain ⟨x,hx,he,ha,_,hk,hl⟩:=aligned hz hp (sink_route hz hm)
  exact (reaches hx he (ha.sinks hx) hk).prepend (hj.trans hl)
theorem source_arrival (h:Backing 1 1 w) (he:Plain w) (hm:0≤eve w):Arrival 1 w:=by
  obtain ⟨x,hx,hp,ha,hv,hk,hj⟩:=aligned h he (source_route h hm)
  exact (reaches hx hp (source_route hx (pos_of_mul_pos_right hv hm).le) hk).prepend hj
end Chambers.Skies.Median.Coast