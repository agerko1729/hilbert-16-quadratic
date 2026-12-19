import SkiesGustSource261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}
open Wave.Tide (has_wake)
theorem of_backing (h:Backing 2 d w) (he:0<d*w.m):Candidate d w:=by
  have ht:0<d*rate w:=by rw [rate,←h.1.h.tq,mul_left_comm];exact mul_pos h.1.h.hC h.2.2
  have hu:0<rate w*w.m:=by
    apply pos_of_mul_pos_left _ (sq_nonneg d);nlinarith only [mul_pos he ht]
  exact ⟨Twins.of_count h.1.h h.2.1 hu (by rw [h.1.size];norm_num),ht⟩
theorem spin (h:Backing 2 d w) (hm:0≤w.m):∃z,Backing 2 d z ∧ 0<z.m ∧ JoinedIn U w.f z.f:=by
  have ht:∀ᶠt in 𝓝[>] (rate w),rate w<t:=self_mem_nhdsWithin
  obtain ⟨t,ht,hv⟩:=(ht.and ((h.1.kept (by norm_num) (rt_smooth w _) (rt_self w)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨hz,hj,hh⟩:=hv (at_roots h.1.h t)
  have he:0<d*tr (atRate w t).f (atRate w t).q:=by
    apply pos_of_mul_pos_left _ (sq_nonneg (tr w.f w.q));nlinarith only [mul_pos hh h.2.2]
  refine ⟨_,⟨hz,h.2.1,he⟩,?_,hj⟩
  rw [at_m];linarith only [ht,hm]
theorem sink_active (h:Backing 2 (-1) w):Candidate (-1) w:=by
  apply of_backing h
  suffices w.m<0 by simpa using this
  by_contra! hu
  obtain ⟨v,hv,hm,_⟩:=spin h hu
  have he:=sink hv.1.h (show tr v.f v.q<0 by simpa using hv.2.2) hm
  rw [hv.1.h.spec] at he
  have ha:=he.subsingle (center_level hv.1.h)
  rw [←hv.1.h.spec] at ha
  have ha:(sizes v.f v.q).2≤1:=encard_le_one_iff_subsingleton.mpr ha
  rw [hv.1.size] at ha;norm_num at ha
theorem source_heated (h:Backing 2 1 w) (he:0≤w.m):Basis 1 w.f:=by
  obtain ⟨v,hv,hm,hj⟩:=spin h he
  exact (Wave.Tide.source_home (of_backing hv (mul_pos zero_lt_one hm))).prepend hj
end Chambers.Skies.Median.Coast.Gust