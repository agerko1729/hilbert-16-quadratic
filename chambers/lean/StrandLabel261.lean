import StrandRecover261

/-! A label records the approach of genuine regular
    two-orbit parameters to a weak sheet point. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
def Strong (w:Site):=Place w ∧ Well (decode w) ∧ 0<(decode w).α
def Marked (f:Coeff) (w:Site):=Strong w ∧ JoinedIn U f (F w)
def Label (f:Coeff) (v:Site):=(field f).cycles.encard=2 ∧ v∈closure {w | Marked f w}

theorem entrance (h:Terminal f):∃ v,Proper v ∧ Label f v:=by
  obtain ⟨u,v,h,hv,hq,_⟩:=h
  refine ⟨v,proper (h.well hv) (h.excess hv) hq,h.two,closure_mono ?_ hv⟩
  intro w hw
  exact ⟨⟨hw.2.2.1,h.well (subset_closure hw),(h.pressure hw).1.2.2.1⟩,hw.2.2.2⟩
theorem Label.rains (h:Label f v) (k:Peak v a) (hq:Quint v):
    ∃ᶠ w:Node in 𝓝 (0,v),Outer a w.2 w.1 ∧ Marked f w.2:=by
  intro he
  obtain ⟨P,hP,T,hT,ht⟩:=mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hr,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp hP
  obtain ⟨w,hw,ht',ha,hb⟩:=((mem_closure_iff_frequently.mp h.2).and_eventually
    ((show ∀ᶠ w in 𝓝 v,w∈T from hT).and (k.place.and (small k hq hr.2)))).exists
  have hu:=hw.2.target_mem
  obtain ⟨x,hx⟩:=(ha hw.1.1 hu).outer hu ((count hw.2).symm.trans h.1)
  exact ht (show (x,w)∈P ×ˢ T from ⟨hh ⟨hr.1.trans hx.hit.ray.pos,hb _ hx.downward⟩,ht'⟩) ⟨hx,hw⟩
theorem Label.proper (h:Label f (tower z)) (hd:Domain z):Proper (tower z):=by
  refine ⟨hd.wall,hd.1,?_⟩
  intro y hy
  by_contra! hn
  have ht:ContinuousAt (fun v=>(decode v).R y) (tower z):=at_R hd.1 continuousAt_const hy.ne
  obtain ⟨w,hw,hh⟩:=((mem_closure_iff_frequently.mp h.2).and_eventually (ht.eventually_lt_const hn)).exists
  exact hh.not_ge (hw.1.2.1.opposite _ hy)

namespace Patch
variable (k:Peak v a) (hq:Quint v) {H:Signed (decode v).field (a v)} (s:Solve H)
def Quarter:Set Key:={w | 0<rod w ∧ bias w<0 ∧ 0<gain w}
def Border:Set Key:={w | 0<rod w ∧ bias w<0 ∧ gain w=0}
theorem convex:Convex ℝ Quarter:=by
  have h:Quarter=univ ×ˢ ((Ioi (0:ℝ) ×ˢ Iio (0:ℝ)) ×ˢ Ioi (0:ℝ)):=by ext; simp [Quarter,rod,bias,gain,and_assoc]
  rw [h]
  exact convex_univ.prod (((convex_Ioi _).prod (convex_Iio _)).prod (convex_Ioi _))
include k hq
theorem Solve.regular:∀ᶠ w in 𝓝 (locus v),w∈Quarter → Dry (s.map w) →
    Strong (s.map w) ∧ (¬circuit (F (s.map w)) → F (s.map w)∈U):=by
  have hd:Domain (axis v):=(proper k.well k.excess hq).domain
  obtain ⟨r,hr,he⟩:=safe k hq
  have hm:=s.upto k hq
  have hp:∀ᶠ w:Key in 𝓝 (locus v),rod w<r:=
    (show ContinuousAt rod (locus v) by unfold rod;fun_prop).eventually_lt_const hr
  filter_upwards [continuousAt_fst.eventually hd.near,hm.eventually (environment k),hm.eventually he,
    hp,s.signed k hq] with w hd hk he hp hh hw ht
  have ha:0<(decode (s.map w)).α:=by
    change 0<(decode (paint w.1 (s.e w) (rod w^2*bias w))).α
    rw [alpha_paint hd]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hw.1) hw.2.1)) (add_pos one_pos hd.pos)
  have hi:=hk ha.le ht
  have heq:=hi.solve.self_of_nhds
  have hl:loneSink (F (s.map w)) (a (s.map w)):=by
    refine ⟨⟨heq,hi.pos.trans_eq (Ascend.determinant ..),?_⟩,(Ascend.trace ..).symm.trans_lt (hi.tr_neg ha)⟩
    intro m hm hn
    exact (Ascend.determinant ..).symm.trans_lt (others hi.well.bound hi.eval hi.height hi.pos m
      (ht.high hi.well.mode hm).le hn ((Ascend.evalu ..).trans hm))
  refine ⟨⟨⟨hi.well.mode,_,hi.height,hl⟩,hi.well,ha⟩,fun hc=>he (here hi ha ht hc) _ ⟨hw.1,hp⟩ ?_⟩
  rw [hh hw.1];exact mul_pos (pow_pos hw.1 _) hw.2.2

theorem Solve.label (h:Label f v):
    ∃ᶠ w in 𝓝 (locus v),w∈Border ∧ Outer a (s.map w) (rod w) ∧ Marked f (s.map w):=by
  apply (key_tends k hq H).frequently
  refine ((h.rains k hq).and_eventually (s.recovery k hq)).mono ?_
  rintro w ⟨⟨ho,hw⟩,hh⟩
  obtain ⟨he,hb⟩:=hh ho.hit hw.1.2.2
  rw [he];exact ⟨⟨ho.hit.ray.pos,hb,rfl⟩,ho,hw⟩
end Patch
end Chambers.Sct.Jump.Fade
