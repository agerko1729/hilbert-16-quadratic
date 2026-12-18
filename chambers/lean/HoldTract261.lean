import HoldAcross261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
open Chambers.Affine Wheel Cut
variable {P:Base} {r z:ℝ} {p q:Plane}
structure Tract (P : Base) (r : ℝ) : Prop where
  pos : 0<P.a
  time : 0<P.d
  root : P.cubic r=0
  surplus : 0<Rich.surplus P r
  width : 0<w P r
  axis : 0<L P r
  active : 0<cap P r
  amplitude : 0<pressure P r
  other : ∀p,vel P.W p=0 → p.2≠0 → 1+r^2<L P r*Z r p
  disc : 0<D P
namespace Tract
variable (h : Tract P r)
include h
theorem slope : r≠0 := by
  intro e
  have he:=h.amplitude
  rw [pressure_eq,e,mul_zero] at he
  linarith only [he,h.time]
theorem center : lo P<r ∧ r<hi P := by
  obtain ⟨hl,hu,hl',hu',he,hf⟩:=colors h.pos
  have hk : 0<(r-lo P)*(hi P-r) := by
    rw [show (r-lo P)*(hi P-r)=cap P r by unfold cap L;linear_combination r*he-hf]
    exact h.active
  rcases mul_pos_iff.mp hk with hh|hh
  · exact ⟨sub_pos.mp hh.1,sub_pos.mp hh.2⟩
  linarith only [hl',hu',hh.1,hh.2]
theorem far (hz:vel P.W p=0) (hn:p.2≠0) : 1<Z r p := by
  have he:=h.other _ hz hn
  have ha:=h.active
  unfold cap at ha
  exact lt_of_mul_lt_mul_left (by linarith only [he,ha]) h.axis.le
theorem reverse (hz:vel P.W p=0) (hn:p.2≠0) : r*p.2<0 ∧ tr P.W p<0 := by
  have hv:=h.far hz hn
  have hd:=sub_pos.mpr (h.other _ hz hn)
  have he:=normal h.root p
  rw [hz,show Z r 0=0 by simp [Z]] at he
  have hk:=mul_pos (zero_lt_one.trans hv) (sub_pos.mpr hv)
  constructor
  · apply neg_of_mul_neg_left _ hd.le
    have hh:=mul_pos (sq_pos_of_ne_zero h.slope) hk
    have he' := congrArg (fun x:ℝ=>r*x) he
    linarith only [he',hh]
  apply neg_of_mul_neg_left _ hd.le
  have hh : tr P.W p*(L P r*Z r p-(1+r^2))=
      -(pressure P r+P.d*cap P r)*(Z r p*(Z r p-1))-P.d*cap P r*Z r p := by
    rw [trace,pressure_eq]
    unfold cap Z at *
    linear_combination -(P.d*r-Glide.K P)*he
  rw [hh]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (neg_neg_of_pos (add_pos h.amplitude
    (mul_pos h.time h.active))) hk).trans (mul_pos (mul_pos h.time h.active) (zero_lt_one.trans hv)))
end Tract
theorem Tract.angle (h:Tract P r) : ¬badInfinity P.W ∧ leadingTag P.W=0 ∧ angularTag P.W=1 := by
  have hh:P.h=P.d-r*u P r := by
    have hr:=h.root
    unfold Base.cubic at hr
    unfold u w;linear_combination hr
  have hx:leadResultant P.W=w P r*((P.a-1+m P r*r)^2+Rich.surplus P r*r^2) := by
    simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,hh,Rich.surplus,u,m,w];ring
  have hy:Chambers.delta P.W= -4*Rich.surplus P r*((r-m P r)^2+Rich.surplus P r)^2 := by
    simp [Chambers.delta,Binary.delta,Base.W,SecWeak.S,hh,Rich.surplus,u,m,w];ring
  have hp:0<leadResultant P.W := by
    rw [hx];exact mul_pos h.width (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.surplus (sq_pos_of_ne_zero h.slope)))
  have hd:Chambers.delta P.W<0 := by
    rw [hy];exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) h.surplus)
      (sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) h.surplus))
  refine ⟨infinity_regular ((leading_polynomial _).2 (.inl hp.ne')) hd.ne,?_,?_⟩
  · change (if leadResultant P.W<0 then _ else _)=_
    rw [ite_eq_right hp.not_gt]
  change (if 0<Chambers.delta P.W then 3 else 1)=1
  rw [ite_eq_right hd.not_gt]
theorem Tract.simple (h:Tract P r) : SimpleZeros P.W := by
  intro q hz
  by_cases he:q.2=0
  · rcases axis_zero hz he with rfl|rfl
    · exact (SecWeak.origin ..).2.2.trans_ne one_ne_zero
    exact (SecWeak.other ..).2.2.trans_ne (neg_ne_zero.mpr h.pos.ne')
  obtain ⟨j,hj,hk,rfl⟩:=locate hz he
  rw [pole_sign hk hj]
  apply div_ne_zero _ hk
  have hd:(2*P.a*j-P.h)^2=D P := by unfold D;unfold R at hj;linear_combination 4*P.a*hj
  intro hn;rw [hn] at hd
  linarith only [hd,h.disc]
theorem Tract.angular (h:Tract P r) (q:Plane) (he:ang P.W q=0) : q.1=r*q.2 := by
  have hv: ang P.W q= -(q.1-r*q.2)*((q.1-m P r*q.2)^2+Rich.surplus P r*q.2^2) := by
    have hr:=h.root
    unfold Base.cubic at hr
    simp [ang,hom,Base.W,SecWeak.S,Rich.surplus,m,u,w]
    linear_combination -q.2^3*hr
  by_cases hz:q.2=0
  · rw [hv,hz] at he
    simp at he
    simp [he,hz]
  rw [hv] at he
  exact sub_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.surplus (sq_pos_of_ne_zero hz))).ne'))
theorem Tract.front (h:Tract P r) : AlignMark.Forward P.W (1,0) := by
  intro v hn he
  have hx:=h.angular v he
  have hy:v.2≠0:=fun e=>hn (Prod.ext (by simp [hx,e]) e)
  have ha:AlignMark.turn P.W (1,0) v=cap P r*v.2^2 := by
    simp [AlignMark.turn,jac,wedge,act,Base.W,SecWeak.S,hx,cap,L];ring
  rw [ha]
  exact mul_pos h.active (sq_pos_of_ne_zero hy)
theorem Tract.points (h:Tract P r) (hz:z^2=1) :
    ContinuousAt (fun Q:Base=>second Q z) P ∧ vel P.W (second P z)=0 ∧ (second P z).2≠0 := by
  have ha:=h.pos
  have ht:=root_value ha h.disc.le hz
  have hs:=scale_live h.root h.surplus h.width ht
  refine ⟨?_,pole_eq hs ht,pole_off hs⟩
  have hr: ContinuousAt (fun v:Base=>eigenRoot v z) P := by
    unfold eigenRoot
    apply ContinuousAt.div
    · unfold D Base.h Base.a Base.b;fun_prop
    · unfold Base.a;fun_prop
    exact (mul_pos (by norm_num) ha).ne'
  have hc: ContinuousAt (fun v:Base=>scale v (eigenRoot v z)) P := by
    unfold scale Base.a Base.h Base.d;fun_prop
  have hk:=hr.div hc hs
  have hj:ContinuousAt (fun v:Base=>1/scale v (eigenRoot v z)) P := continuousAt_const.div hc hs
  exact hk.prodMk hj
theorem Tract.last (h:Tract P r) (hz:vel P.W q=0) (hd:0<det P.W q) (hn:q≠0) : tr P.W q<0 := by
  apply (h.reverse hz ?_).2
  intro hh
  rw [(axis_zero hz hh).resolve_left hn,show det P.W (1,0)= -P.a from (SecWeak.other ..).2.2] at hd
  exact hd.not_ge (neg_nonpos.mpr h.pos.le)
theorem Tract.shadow {P:Base} {r:ℝ} (h:Tract P r) : Twin.Pair.Shadow P.W := by
  intro p hp
  by_cases hy:p.2=0
  · rcases axis_zero hp hy with rfl|rfl
    · exact .inr fun q hq _=>(SecWeak.rotor ..).rot q hq
    exact .inr h.front
  exact .inl (h.reverse hp hy).2
theorem Tract.safe (h:Tract P r) (hz:z^2=1) : 0<margin P r z := by
  have hj:=root_value h.pos h.disc.le hz
  have hk:=scale_live h.root h.surplus h.width hj
  exact sub_pos.mpr (h.other _ (pole_eq hk hj) (pole_off hk))
theorem Tract.near (h:Tract P r) :
    ∀ᶠ v:Base×ℝ in 𝓝 (P,r), v.1.cubic v.2=0 → Tract v.1 v.2 := by
  have step (f:Base×ℝ→ℝ) (hc:Continuous f) (hv:0<f (P,r)) :
      ∀ᶠ v in 𝓝 (P,r),0<f v := continuousAt_const.eventually_lt hc.continuousAt hv
  have hpos:=step (fun v=>v.1.a) (by unfold Base.a;fun_prop) h.pos
  have htime:=step (fun v=>v.1.d) (by unfold Base.d;fun_prop) h.time
  have hsurplus:=step (fun v=>Rich.surplus v.1 v.2) (by unfold Rich.surplus u w m Base.a Base.b Base.d;fun_prop) h.surplus
  have hwidth:=step (fun v=>w v.1 v.2) (by unfold w Base.b Base.d;fun_prop) h.width
  have haxis:=step (fun v=>L v.1 v.2) (by unfold L Base.a Base.d;fun_prop) h.axis
  have hactive:=step (fun v=>cap v.1 v.2) (by unfold cap L Base.a Base.d;fun_prop) h.active
  have hamplitude:=step (fun v=>pressure v.1 v.2) (by unfold pressure L w Base.a Base.b Base.d;fun_prop) h.amplitude
  have hdisc:=step (fun v=>D v.1) (by unfold D Base.a Base.b Base.h;fun_prop) h.disc
  have safe (z:ℝ) (hz:z^2=1) : ∀ᶠ v:Base×ℝ in 𝓝 (P,r), 0<margin v.1 v.2 z :=
    continuousAt_const.eventually_lt (cmargin h.pos
      (scale_live h.root h.surplus h.width (root_value h.pos h.disc.le hz))) (h.safe hz)
  filter_upwards [hpos,htime,hsurplus,hwidth,haxis,hactive,hamplitude,hdisc,safe 1 (by norm_num),
    safe (-1) (by norm_num)] with v ha ht hu hw hl he hp hd hv hz hr
  exact ⟨ha,ht,hr,hu,hw,hl,he,hp,all_poles ha hd.le hv hz,hd⟩
def strip (P:Base) : Prop := ∃r,Tract P r
theorem strip.near (h:strip P) : ∀ᶠ Q in 𝓝 P,strip Q := by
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