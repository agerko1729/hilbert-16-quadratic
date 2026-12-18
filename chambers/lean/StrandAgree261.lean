import StrandRail261

/-! The turning ordinate of each continued
    branch is unique. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

namespace Rail
variable {v:Site} {m:Plane} {j b d t s:ℝ}
variable (r:Rail v m j b) (k:Rail v m j d)
theorem same {t s:ℝ} (ht:t≤s) (hs:s≤0) (he:r.z t=k.z s):b=d:=by
  let x (u:ℝ):=r.z (u+(t-s))
  have hx (u:ℝ) (hu:u∈Icc s 0):HasDerivAt x ((field (j • F v)).eval (x u)) u:=by
    have h:= (r.ode (u+(t-s)) (by linarith [hu.2])).scomp u ((hasDerivAt_id' u).add_const (t-s))
    simpa only [x,field_eval,one_smul,comp_def] using h
  have hy (u:ℝ) (hu:u∈Icc s 0):HasDerivAt k.z ((field (j • F v)).eval (k.z u)) u:=by
    rw [field_eval];exact k.ode _ hu.2
  have hs':x s=k.z s:=by simpa [x] using he
  have hh:r.z (t-s)=k.z 0:=by
    simpa [x] using FourCycles.Field.segment_unique hx hy hs' (right_mem_Icc.mpr hs)
  rcases ht.eq_or_lt with ht|ht
  · rw [ht,sub_self,r.start,k.start] at hh;exact congrArg Prod.snd hh
  have hm:=r.down _ (sub_neg.mpr ht)
  rw [hh,k.still] at hm
  exact hm.false.elim
include r k in
theorem equal_turn (h:Crest v m):b=d:=by
  have hj:j≠0:=by have hi:=r.sign;intro e;norm_num [e] at hi
  let u:Strand.Site:=(j • F v,m)
  have he:vel u.1 u.2=0:=by
    change vel (j • F v) m=0
    rw [scaled,show (decode v).field.eval m=0 from (Ascend.evalu ..).trans h.eval,smul_zero]
  have hd:Strand.Good (Strand.mat u):=by
    constructor
    · change Affine.determinant (Affine.jac (j • F v) m)<0
      rw [Affine.determinant_jac,smul_det,r.sign,one_mul];exact h.neg
    simpa [Strand.mat,u,Affine.jac,F,Bautin.model] using mul_ne_zero hj (r.pos.trans (r.small.trans r.top)).ne'
  obtain ⟨T⟩:=Strand.thread hd
  obtain ⟨c⟩:=T.chart
  have hs{n} (l:Rail v m j n):∀ᶠ t in atBot,l.z t=c.path (u,l.y t-m.2):=
    c.lands he l.limit ((eventually_le_atBot (0:ℝ)).mono fun _ ht=>l.ode _ ht)
  obtain ⟨a,ha⟩:=eventually_atBot.mp ((hs r).and ((hs k).and (eventually_le_atBot (0:ℝ))))
  have h₀:= (ha a le_rfl).2.2
  obtain ⟨y,hy,hy'⟩:=exists_between (max_lt (r.distance h₀) (k.distance h₀))
  obtain ⟨s,hs,hs'⟩:=r.crosses h₀ ((le_max_left ..).trans_lt hy) hy'
  obtain ⟨t,ht,ht'⟩:=k.crosses h₀ ((le_max_right ..).trans_lt hy) hy'
  have he:r.z s=k.z t:=by rw [(ha s hs.le).1,(ha t ht.le).2.1,hs',ht']
  rcases le_total s t with hst|hst
  · exact r.same k hst (ht.le.trans h₀) he
  exact (k.same r hst (hs.le.trans h₀) he.symm).symm

theorem of_knot (c:Knot v) (hc:Crest v m) (hw:Well (decode v)) (he:(decode v).A+c.h=m.2)
    (hj:j^2=1):Nonempty (Rail v m j ((decode v).A-c.M)):=by
  obtain ⟨a,ha⟩:=data hc hw he
  obtain ⟨L⟩:=ha.way hj
  obtain ⟨h⟩:=turn L hj hw.mode.2.2.1
  have hh: a v=m:=(ha.solve.self_of_nhds).unique hw hc
  rw [←hh,←h.value]
  exact (h.rail ha hj).self_of_nhds
end Rail
theorem circuit_height {v:Site} {m:Plane} {b d:ℝ} (hw:Well (decode v)) (hc:Crest v m)
    (r:Rail v m 1 b) (s:Rail v m (-1) d) (he:circuit (F v)):b=d:=by
  obtain ⟨n,hk,hh⟩:=hw.curl he
  have h:=hk.unique hw hc
  subst n
  obtain ⟨z⟩:=hc.curve hw hh
  have hk:ChamberSingleLoop.Profile (decode v):=⟨hw.mode.2.2.1,hw.bound.1.2.1,hw.bound.2.1,hw.mode.2.1,hw.bound.2.2.1⟩
  obtain ⟨c,_,he,_⟩:=z.retime (ChamberSingleLoop.region hk z)
  exact (r.equal_turn (Rail.of_knot c hc hw he r.sign).some hc).trans
    (s.equal_turn (Rail.of_knot c hc hw he s.sign).some hc).symm
end Chambers.Sct.Jump.Wire
