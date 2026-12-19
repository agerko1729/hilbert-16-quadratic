import SkiesGustExtra261
import AscendPositiveRatio261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
theorem small_direction (ho:p.σ=1) (hm:w.m<0):FourCycles.Definite.Small h.par:=by
  obtain ⟨u,hu,hv⟩:=h.balance
  rw [ho,neg_one_mul] at hv
  exact ⟨h.head,h.incl,sub_pos.mpr h.smaller,h.Cneg,pos_of_mul_pos_left (hv.symm ▸ neg_pos.mpr hm) hu.le⟩
theorem back_pos (ho:p.σ=1) (hs:tr w.f w.s<0):0<h.par.β:=by
  obtain ⟨u,hu,hv⟩:=h.beta
  rw [hv,ho,neg_one_mul]
  exact mul_pos hu (neg_pos.mpr hs)
theorem front_pos (ho:p.σ=1) (hs:0<tr w.f w.q):0<h.par.α:=by
  have hz:=h.zero h.h.zn.2.1
  have ht:=h.trace_top (by simpa [ho] using hs)
  rw [(Coast.axis h.regular hz).2.2.2,Params.h] at ht
  have hl:=neg_of_mul_neg_left ((div_neg_iff.mp ht).resolve_left (fun e=>h.top.not_gt e.2)).1 (add_pos zero_lt_one h.top).le
  obtain ⟨u,hu,hv⟩:=h.row.alpha h.head h.Cneg
  rw [hv];exact mul_pos hu (sub_pos.mpr (sub_neg.mp hl))
theorem pull_expels (ho:p.σ=1) (he:Sct.Expels h.par.field (h.val w.q)):Fence.Strict (field w.f) w.q:=by
  have hg:h.T<0:=by simpa [ho] using h.clock
  have ha:h.ray.change.scale<0:=inv_neg''.mpr hg
  have hb:Fence.Strict p.c.field p.center:=by
    intro G hG P x hP
    obtain ⟨Q,hQ,hh⟩:=h.ray.change.returnAt hP h.ray_smooth
    have hm:1<deriv Q x:=he _ (FourCycles.Conjugacy.surrounds_map _ hG) _ _ hQ
    obtain ⟨_,hj⟩:=hh.resolve_left (fun hz=>ha.not_gt hz.1)
    simpa [hj] using mul_lt_mul_of_pos_left hm hP.deriv_pos
  unfold c at hb;rw [←Tests.spec] at hb
  exact Fence.Strict.pull (p.frame h.h).conjugacy zero_lt_one h.smooth hb
theorem position (ht:Weak w):h.par.α=0 ∧ h.val w.q=Ascend.vertex h.par:=by
  have he:h.par.field.trace (h.val w.q)=0:=by rw [h.rate,ht,zero_div]
  obtain ⟨_,hq,_,hv⟩:=Coast.axis h.regular (h.zero h.h.zn.2.1)
  rw [hv,Params.h] at he
  have hu:(h.val w.q).2=h.par.A:=sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff).mp he |>.resolve_right h.top.ne')).resolve_right (add_pos zero_lt_one h.top).ne')
  obtain ⟨_,_,hh⟩:=h.row.alpha h.head h.Cneg
  rw [show h.row.d=h.par.A from hu,sub_self,mul_zero] at hh
  refine ⟨hh,Prod.ext ?_ hu⟩
  rw [hu,Params.xNull_eq] at hq
  change (h.val w.q).1= -h.par.t
  rw [hq];field_simp [h.head.ne']
end Chambers.Skies.Median.Pole.Shore