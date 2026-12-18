import RichMargin261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
variable {P:Base} {r:ℝ}
theorem Box.near (h:Box P r) :
    ∀ᶠ v:Base×ℝ in 𝓝 (P,r), v.1.cubic v.2=0 → Box v.1 v.2 := by
  have step (f:Base×ℝ→ℝ) (hc:Continuous f) (hv:0<f (P,r)) :
      ∀ᶠ v in 𝓝 (P,r),0<f v := continuousAt_const.eventually_lt hc.continuousAt hv
  have hpos:=step (fun v=>v.1.a) (by unfold Base.a;fun_prop) h.pos
  have htime:=step (fun v=>v.1.d) (by unfold Base.d;fun_prop) h.time
  have hmerit:=step (fun v=>-v.1.first) (by unfold Base.first SecWeak.ell Base.a Base.b Base.h Base.d;fun_prop) (neg_pos.mpr h.merit)
  have hsurplus:=step (fun v=>Rich.surplus v.1 v.2) (by unfold Rich.surplus u w m Base.a Base.b Base.d;fun_prop) h.surplus
  have hwidth:=step (fun v=>w v.1 v.2) (by unfold w Base.b Base.d;fun_prop) h.width
  have haxis:=step (fun v=>L v.1 v.2) (by unfold L Base.a Base.d;fun_prop) h.axis
  have hactive:=step (fun v=>cap v.1 v.2) (by unfold cap L Base.a Base.d;fun_prop) h.active
  have hamplitude:=step (fun v=>pressure v.1 v.2) (by unfold pressure L w Base.a Base.b Base.d;fun_prop) h.amplitude
  have hdisc:=step (fun v=>D v.1) (by unfold D Base.a Base.b Base.h;fun_prop) h.disc
  have safe (z:ℝ) (hz:z^2=1) : ∀ᶠ v:Base×ℝ in 𝓝 (P,r), 0<margin v.1 v.2 z :=
    continuousAt_const.eventually_lt (cmargin h.pos
      (scale_live h.root h.surplus h.width (root_value h.pos h.disc.le hz))) (h.safe hz)
  filter_upwards [hpos,htime,hmerit,hsurplus,hwidth,haxis,hactive,hamplitude,hdisc,safe 1 (by norm_num),
    safe (-1) (by norm_num)] with v ha ht hm hu hw hl he hp hd hv hz hr
  exact ⟨ha,ht,neg_pos.mp hm,hr,hu,hw,hl,he,hp,all_poles ha hd.le hv hz,hd⟩
def pool (P:Base) : Prop := ∃r,Box P r
theorem pool.near (h:pool P) : ∀ᶠ Q in 𝓝 P,pool Q := by
  obtain ⟨r,hr⟩:=h
  obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp hr.near
  obtain ⟨x,y,⟨hx,hy⟩,hxy⟩:=mem_nhds_iff_exists_Ioo_subset.mp hB
  have hc (s:ℝ):Continuous (fun Q:Base=>Q.cubic s) := by unfold Base.cubic Base.a Base.b Base.h Base.d;fun_prop
  have hl:P.cubic x<0 := by rw [split P r x hr.root];exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (add_pos_of_nonneg_of_pos (sq_nonneg _) hr.surplus)
  have hu:0<P.cubic y := by rw [split P r y hr.root];exact mul_pos (sub_pos.mpr hy) (add_pos_of_nonneg_of_pos (sq_nonneg _) hr.surplus)
  filter_upwards [hA,(hc x).continuousAt.eventually_lt continuousAt_const hl,
    continuousAt_const.eventually_lt (hc y).continuousAt hu] with Q hq e f
  have ht:Continuous Q.cubic := by unfold Base.cubic;fun_prop
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc (hx.trans hy).le ht.continuousOn ⟨e.le,f.le⟩
  have hz:s∈Ioo x y := ⟨lt_of_le_of_ne hs.1 (fun eq=>e.ne (eq ▸ he)),
    lt_of_le_of_ne hs.2 (fun eq=>f.ne' (eq ▸ he))⟩
  exact ⟨s,hAB (show (Q,s)∈A×ˢB from ⟨hq,hxy hz⟩) he⟩
end Chambers.Sct.Rich