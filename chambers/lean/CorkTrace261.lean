import CorkAvoid261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin
open Jump.Shoal (Two Four)
open Sheet.Bowing (outcome)
theorem sunset {a:Sheet} (h:a.Side) (hd:t<0) (hj:JoinedIn U f (reverse (a.F t)))
    (hs:Two f) (ho:(field f).cycles.encard=1) (hm:(sizes (reverse (a.F t)) 0).2≠0):outcome f:=by
  have hk:Continuous (fun t=>reverse (a.F t)):=reverse_cont.comp a.continuous
  have he (t:ℝ):vel (reverse (a.F t)) 0=0:=(Hold.reverse_base _).mpr (a.mark _).1
  have ha:=((hk.tendsto t).eventually (keep_size hj.target_mem (he _))).filter_mono (nhdsWithin_le_nhds (s:=Iio t))
  obtain ⟨u,hu,hh,hg,hp,he'⟩:=(eventually_mem_nhdsWithin.and (ha.and (Sheet.Bowing.free h t))).exists
  obtain ⟨hk,h₀⟩:=hh (he u)
  exact Sheet.Bowing.assessed h (hu.trans hd) (hj.trans hk) hs ho ((congrArg Prod.snd h₀).trans_ne hm) hg hp he'
theorem moon (hp:Sct.Positive (reverse f)) (hs:Two f) (hh:f∈Hopf.plus) (hf:f∈U)
    (hm:(sizes f 0).2≠0) (ho:(field f).cycles.encard=1):outcome f:=by
  have hv:tr (reverse f) 0^2<4*det (reverse f) 0:=by
    rw [reverse_tr,neg_sq,Lagoon.flip_det]
    exact (occupied_focus (occupied_iff.mpr hm)).2
  have hd:0<det (reverse f) 0:=by linarith only [hv,sq_nonneg (tr (reverse f) 0)]
  obtain ⟨a,x,ha,hx,he,hj,hm'⟩:=Rectangle.normal hp ((Hold.reverse_base _).mpr hh.1) hd ((reverse_good _).mpr hf) (two_reflect hs.neg)
  let t:=x*tr (reverse f) 0
  have ht:t<0:=mul_neg_of_pos_of_neg hx (by rw [reverse_tr];exact neg_neg_of_pos hh.2)
  have hk:t^2<4*a.Δ:=by unfold t;rw [he,mul_pow];linarith only [mul_pos (sq_pos_of_pos hx) (sub_pos.mpr hv)]
  have hj:JoinedIn U f (reverse (a.F t)):=by simpa only [reverse_twice] using reverse_joins hj
  have hn:(sizes (reverse (a.F t)) 0).2≠0:=by rw [reverse_sizes,←hm',reverse_sizes];exact hm
  rcases ha.order with h|h|h
  · exact sunset ⟨ha,h⟩ ht hj hs ho hn
  all_goals exact .inl (.inr (.inr (ha.same_sink h.1 ht.le hk hj ho)))
theorem path (hf:f∈U) (hr:Rotor f) (ht:0<tr f 0) (ha:angularTag f=3) (hl:leadingTag f=0)
    (hs:Two f) (hm:(sizes f 0).2≠0) (ho:(field f).cycles.encard=1):outcome f:=by
  obtain ⟨A,u,c,hd,hp,hq,hk,hc,hy⟩:=middle hf hr ha hl
  have hv:f∈Hopf.plus:=⟨hr.base,ht⟩
  rcases lt_trichotomy 0 c.g with he|he|he
  · exact .inl (.inl (sun ⟨A,u,c,hd,hp,⟨hq,hk,hc,he⟩,hy⟩ (JoinedIn.refl hf) hs hv hm ho))
  · exact .inl (.inl (align hp hd hy he.symm hq hk hc (JoinedIn.refl hf) hs hv hm ho))
  exact moon (switch hd hp hq hk hc he hy) hs hv hf hm ho
theorem records {r:Row} (h:r∈Last.sector 1 2 2):outcome (reflect r.val)∧(field (reflect r.val)).cycles.encard=1:=by
  have hp:=four_of h
  have hr:=SecWeak.rotor_flip r.2.2.2.1.1 r.2.2.2.2.1
  have hz:sizes (reflect r.val) 0=(1,1):=by rw [←flipY_zero,←sizes_reflect,h.2.2];norm_num
  have hh:=congrArg Prod.fst hz
  exact ⟨path ((reflect_U _).mpr r.2.1) hr (marked_reflect r).2.1 hp.tags.1 hp.tags.2 (two_reflect hp.2.2) (by rw [hz];norm_num) hh,hh⟩
end Basin
end Chambers.Sct.Inlet
