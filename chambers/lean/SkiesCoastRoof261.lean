import SkiesCoastGauge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ)
variable {w:Data} {f:Coeff} (g:Arc w) (h:Wind w f)
def Arc.slab (y:ℝ):=closure g.cup ∩ {a:Plane|a.2≤y}
theorem Arc.slim (y:ℝ):IsCompact (g.slab y):=by
  let H:=Icc g.floorY y
  obtain ⟨L,hL⟩:=((isCompact_Icc (a:=g.floorY) (b:=y)).image (g.cwing false)).bddBelow
  obtain ⟨R,hR⟩:=((isCompact_Icc (a:=g.floorY) (b:=y)).image (g.cwing true)).bddAbove
  apply (isCompact_Icc.prod isCompact_Icc:IsCompact (Icc L R ×ˢ H)).of_isClosed_subset
    (isClosed_closure.inter (isClosed_le continuous_snd continuous_const))
  rintro x ⟨ha,hb⟩
  obtain ⟨ht,hj⟩:=g.reach ha
  have hv:x.2∈H:=⟨ht,hb⟩
  have hl:g.wing false x.2≤x.1:=by simpa [Arc.D,σ] using hj false
  have hr:x.1≤g.wing true x.2:=by simpa [Arc.D,σ] using hj true
  exact ⟨⟨(hL ⟨_,hv,rfl⟩).trans hl,hr.trans (hR ⟨_,hv,rfl⟩)⟩,hv⟩
theorem Wind.cgauge {x:Plane} (hx:0<x.2):ContinuousAt h.gauge x:=by
  have hv:=h.pos.ne'
  have hu:=hx.ne'
  unfold Wind.gauge;fun_prop
theorem Wind.roof:∃u,∀x∈g.cup,u<h.gauge x→h.score (x.1/x.2) (1/x.2)<0:=by
  obtain ⟨y,hy⟩:=eventually_atTop.mp (h.tall g)
  have hc:ContinuousOn h.gauge (g.slab y):=fun _ hx=>(h.cgauge (g.toe_pos.trans_le (g.reach hx.1).1)).continuousWithinAt
  obtain ⟨L,hL⟩:=((g.slim y).image_of_continuousOn hc).bddAbove
  refine ⟨L,fun x hx ht=>hy _ ?_ _ hx⟩
  exact le_of_not_gt fun hu=>ht.not_ge (hL ⟨x,⟨subset_closure hx,hu.le⟩,rfl⟩)
include h in
theorem Run.bounded (v:Run f) {s:ℝ} (hs:v.a s∈g.cup):∃y,∀t,s≤t→v.a t∈g.slab y:=by
  obtain ⟨u,hu⟩:=Wind.roof g h
  let A:=h.gauge ∘v.a
  let B:=max u (A s)
  have hp (t:ℝ) (ht:s≤t):0<(v.a t).2:=g.toe_pos.trans (Run.holds g v h hs ht).1
  have he (t:ℝ) (ht:s≤t):A t≤B:=by
    by_contra! ha
    have hc:ContinuousOn A (Icc s t):=fun y hy=>(h.rate v (hp _ hy.1)).continuousAt.continuousWithinAt
    obtain ⟨r,hr,hm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
    have hh:B<A r:=ha.trans_le (hm ⟨ht,le_rfl⟩)
    have hj:s<r:=hr.1.lt_of_ne (fun he=>hh.not_ge (he ▸ le_max_right u (A s)))
    have hv:=h.rate v (hp _ hr.1)
    have hl:=mul_neg_of_pos_of_neg (mul_pos (v.pos r) (hp _ hr.1))
      (hu _ (Run.holds g v h hs hr.1) ((le_max_left ..).trans_lt hh))
    have ho:=Run.before (hv.const_sub (A r)) (neg_pos.mpr hl) (sub_self _)
    obtain ⟨z,hz,hk⟩:=(ho.and (show ∀ᶠ z in 𝓝[<] r,z∈Ioo s r from Ioo_mem_nhdsLT hj)).exists
    exact (sub_neg.mp hz).not_ge (hm ⟨hk.1.le,hk.2.le.trans hr.2⟩)
  refine ⟨Real.exp B,fun t ht=>⟨subset_closure (Run.holds g v h hs ht),?_⟩⟩
  have hb:Real.log (v.a t).2≤A t:=le_add_of_nonneg_right (div_nonneg (Real.exp_pos _).le h.pos.le)
  exact (Real.log_le_iff_le_exp (hp t ht)).mp (hb.trans (he t ht))
end Chambers.Skies.Median.Coast