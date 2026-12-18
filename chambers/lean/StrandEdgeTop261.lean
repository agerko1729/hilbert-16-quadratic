import StrandEdgeNoLoop261

/-! A terminal layer on the weak surface, uniform
    for q near a fixed q and for C bounded only from below. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
def width (N R:ℝ):=1/(16*(1+N)*R)
def polar (p:Params):= -p.e/(8*(p.C+1))
theorem grows {R:ℝ} (hw:Wall p) (hq:0<p.q) (hn:2<N) (hc:1≤p.C*N)
    (hr:1<R) (hz:lim p.q-p.A<width N R):R≤polar p:=by
  have hp:=hw.cp
  have hk:=hw.kpos
  have ha:=hw.large
  have hu:=hw.hi
  have hc':p.C+1≤(1+N)*p.C:=by linarith only [hc]
  let D:=p.k-p.q*p.A
  have hd:D=p.q*(lim p.q-p.A):=by unfold D Params.k lim;field_simp
  have hf:0<lim p.q-p.A:=sub_pos.mpr ((endpt hw.apos hq).mp hw.ceiling)
  have hD:0<D:=by rw [hd];positivity
  have he:D<width N R:=by rw [hd];exact (mul_le_of_le_one_left hf.le (by linarith only [hu])).trans_lt hz
  rw [width,lt_div_iff₀ (by positivity)] at he
  have hl:8*R*(p.C+1)*D≤p.C/2:=by
    linarith only [mul_le_mul_of_nonneg_right hc' (show 0≤R*D by positivity),
      mul_lt_mul_of_pos_right he hp]
  have hK:1/2≤p.k:=by unfold Params.k;linarith only [hu]
  have hG:p.C≤p.C+p.γ/p.k:=le_add_of_nonneg_right (by unfold Params.γ;positivity)
  have hh:1≤(1+p.A)^2:=by nlinarith only [ha]
  have hh':p.C/2≤p.k*(p.C+p.γ/p.k)*(1+p.A)^2:=by
    have ht:=mul_le_mul hK hG hp.le hk.le
    linarith only [le_mul_of_one_le_right (mul_nonneg hk.le (hp.le.trans hG)) hh,ht]
  have hb:0≤(p.A-1)*(p.C+(1+p.q)*p.t^2):=by positivity
  have hi:8*R*(p.C+1)≤p.k*(p.C+p.γ/p.k)*(1+p.A)^2/(p.k-p.q*p.A):=
    (le_div_iff₀ hD).mpr (hl.trans hh')
  rw [polar,le_div_iff₀ (by positivity),(ChamberWeakPath.values hw).1,ChamberWeakPath.ew]
  linarith only [hi,hb]

theorem band (hq:0<q) (hu:q<1/3) (hc:0<C):∃ d u ε:ℝ,q∈Ioo d u ∧ 0<ε ∧
    ∀ z:Space,Domain z → z.1.1∈Ioo d u → C≤z.1.2 → lim z.1.1-z.2<ε → Clean (tower z):=by
  obtain ⟨d,u,r,l,hl,hm⟩:=choose hq hu
  obtain ⟨N,hn,hn',hn''⟩:=((eventually_gt_atTop (2:ℝ)).and
    ((eventually_gt_atTop (1/d)).and (eventually_gt_atTop (1/C)))).exists
  obtain ⟨R,hR⟩:=eventually_atTop.mp ((eventually_gt_atTop (1:ℝ)).and (hl.eventually hn))
  have hr:1<R:=(hR R le_rfl).1
  refine ⟨d,u,width N R,hm,by unfold width;positivity,fun z hd hq hlow he=>?_⟩
  let p:=decode (tower z)
  have hw:Wall p:=hd.wall
  have hi:p.q∈Icc d u:=⟨hq.1.le,hq.2.le⟩
  have hp:0<p.q:=hd.1
  have hc':1≤p.C*N:=by
    have hf:C≤p.C:=hlow
    linarith only [(div_lt_iff₀ hc).mp hn'',mul_le_mul_of_nonneg_right hf (show 0≤N by positivity)]
  have ha:p.A<N:=by
    have hg:p.A<lim p.q:=hd.2.2.2.2
    rw [lim,lt_div_iff₀ hp] at hg
    apply (mul_lt_mul_iff_left₀ hp).mp
    linarith only [hg,hp,(div_lt_iff₀ hl.pos).mp hn',mul_le_mul_of_nonneg_left hi.1 (show 0≤N by positivity)]
  have st:Rules d u r N (polar p) ((polar p)^(-l)):=(hR _ (grows hw hp hn hc' hr he)).2
  let B:=Real.sqrt (p.C+1)
  have hb:0<p.C+1:=by linarith only [hw.cp]
  have hB:B^2=p.C+1:=Real.sq_sqrt hb.le
  have hf:Stock p B d u r N (polar p) ((polar p)^(-l)):=by
    refine ⟨st,hi,hw.large,ha,hw.cp,hc',Real.sqrt_pos.mpr hb,hB,?_,(ChamberWeakPath.values hw).2⟩
    rw [hB,polar];field_simp
  exact clean hd hf
end Edge
end Chambers.Sct.Jump.Fade
