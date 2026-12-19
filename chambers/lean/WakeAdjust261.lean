import WakeCubic261
import WakeStern261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Wake
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {w:Site→Plane} {x y z:ℝ} {c:Knot v}

open Inlet (Sheet)
variable {a:Sheet} {p:Params}

open Keel (marginA valueS Clears)
open Fade.Route (direction walk_deriv begin_walk)
open ChamberTimeIntegral (jDir)
variable {d:Site} {r:ℝ}
def plan (v d:Site) (t:ℝ):=left v+t • d
theorem zero_g (h:Water v) (hs:valueS v=0):Fade.g (decode v)=0:=by
  obtain ⟨_,k⟩:=h.peak
  rw [Fade.ga (focus k h.weak).2,show Fade.score _=0 from hs,mul_zero,zero_div]
theorem adjust (h:Water v) (ht:Tangent v d) (hs:valueS v=0) (hf:Dropping v d) (hy:0<y):
    Tangent v (plan v d y) ∧ Dropping v (plan v d y):=by
  constructor
  · rw [Tangent,plan,map_add,map_smul,ht,left_tangent h,smul_zero,add_zero]
  intro hn z hz he
  rw [plan,map_add,map_smul,lowers h hn hz he,zero_g h hs,mul_zero,zero_add,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hy (hf hn z hz he)
theorem pressured (h:Water v) (hs:valueS v=0) (hk:Proper v):∃x:ℝ,0≤x ∧
    ∀t>0,Clears v (plan v (-direction v x) t):=by
  by_cases hi:circuit (F v)
  swap;exact ⟨0,le_rfl,fun _ _=>.inl hi⟩
  obtain ⟨m,hm,hh⟩:=h.high.curl hi
  obtain ⟨z⟩:=hm.curve h.high hh
  obtain ⟨c,_,hc,_,hh,_⟩:=ChamberSingleLoop.general (heavy h hs.le) z
  obtain ⟨p⟩:=make hm h.high hc hh.2.1
  obtain ⟨x,hx,hd,_⟩:=ChamberWeakPath.variation hk.1 c
  have he:=p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv hk.1 x) (begin_walk hk.1 x).symm
  have hv:=he.unique (Route.measure hk.1 x p)
  refine ⟨x,hx.1.le,fun t ht=>.inr ⟨c,p,?_,?_⟩⟩
  · change 0<fderiv ℝ p.gap v (vector jDir)
    rw [p.measure];exact hh.2.2.1
  rw [plan,map_add,map_smul,map_neg,flow h p hh,zero_g h hs,neg_zero,zero_mul,zero_add,smul_eq_mul,hv]
  exact mul_pos ht (neg_pos.mpr hd)
theorem sinking (h:Water v) (hk:Proper v) (hx:0≤x):
    Tangent v (-direction v x) ∧ Dropping v (-direction v x):=by
  refine ⟨by rw [Tangent,map_neg,(Keel.fixed_score hk x).1,neg_zero],?_⟩
  intro hn y hy hz
  have hr:Wall (decode v) (-y):=⟨neg_pos.mpr hy,by rwa [neg_neg]⟩
  obtain ⟨s,hs,hd⟩:=ChamberWeakPath.opens hk.1 hx hk.2 (-y) hr.1 hr.2 (hr.at_min (h.high.well hn)) (fun _=>y) (by fun_prop) (by simp)
  have hi:=(smooth_R h hy.ne).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (walk_deriv hk.1 x) (begin_walk hk.1 x).symm
  rw [map_neg,hi.unique hd];exact neg_neg_of_pos hs
def fits (d:Site) (r:ℝ):=d.1.1=0 ∧ d.1.2≤0 ∧ r*d.2.1<d.1.2
theorem fits.west (h:fits d r) (hr:0<r):d.2.1<0:=neg_of_mul_neg_right (h.2.2.trans_le h.2.1) hr.le
theorem budget (h:Water v) (ha:2≤v.2.1) (hr:0<r) (hd:d.1.1=0) (hu:d.1.2≤0):
    ∀ᶠ t in 𝓝[>] (0:ℝ),fits (plan v d t) r:=by
  have hc:Continuous (plan v d):=by unfold plan;fun_prop
  have he:(plan v d 0)=left v:=by simp [plan]
  have hw:(left v).2.1<0:=Fade.west (p:=decode v) ha h.high.bound.1.2.1
  have hz:(left v).1=0:=rfl
  have hi:r*(plan v d 0).2.1<(plan v d 0).1.2:=by rw [he,hz];exact mul_neg_of_pos_of_neg hr hw
  filter_upwards [eventually_mem_nhdsWithin,
    ((continuousAt_const.mul hc.continuousAt.snd.fst).eventually_lt hc.continuousAt.fst.snd hi).filter_mono nhdsWithin_le_nhds] with t ht h₁
  have hv:(plan v d t).1=t • d.1:=by simp [plan,hz]
  exact ⟨by rw [hv];simp [hd],by rw [hv];exact mul_nonpos_of_nonneg_of_nonpos ht.le hu,h₁⟩
structure Escape (v d:Site) (r:ℝ):Prop where
  fits:fits d r
  low:fderiv ℝ valueS v d<0
  tangent:Tangent v d
  drop:Dropping v d
  clear:Clears v d
theorem departure (h:Water v) (he:See f v) (ho:One f) (hs:valueS v=0)
    (ha:Fade.start v.1.1≤v.2.1) (hr:0<r):∃d,Escape v d r:=by
  have hb:2≤v.2.1:=((Fade.above h.high.mode.2.2.1 h.high.bound.1.2.1).trans_le ha).le
  rcases ha.eq_or_lt with ha|ha
  · have hi:=still h he ho ha.ge hs
    obtain ⟨ht,hd,hu⟩:=stern h
    obtain ⟨t,hp,hf⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
      (budget (d:=lever v) h hb hr rfl (by norm_num [lever]))).exists
    have hk:=adjust h ht hs hd hp
    refine ⟨_,hf,?_,hk.1,hk.2,.inl hi⟩
    rw [plan,map_add,map_smul,matched h hs ha,zero_add,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hp hu
  have hk:=proper h.high h.excess ⟨h.weak,hs,(Fade.star h.high.mode.1 h.high.mode.2.2.1).mpr ha⟩
  obtain ⟨x,hx,hi⟩:=pressured h hs hk
  obtain ⟨ht,hd⟩:=sinking h hk hx
  let d:= -direction v x
  have hg:Continuous (fun t=>fderiv ℝ valueS v (plan v d t)):=by unfold plan;fun_prop
  have hh:fderiv ℝ valueS v (plan v d 0)<0:=by simpa [plan] using crossed h hs ha
  obtain ⟨t,hp,hf,hu⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    ((budget (d:=d) h hb hr (by simp [d,direction]) (by simpa [d,direction])).and
    ((hg.continuousAt.eventually_lt_const hh).filter_mono nhdsWithin_le_nhds))).exists
  have hh:=adjust h ht hs hd hp
  exact ⟨_,hf,hu,hh.1,hh.2,hi _ hp⟩
end Chambers.Sct.Jump.Shoal.Wake
