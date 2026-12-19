import PorticoCord261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Hill
open Chambers.Lift (up affine_up)
open Data (model)
open Hinge.Pier (Yard)
variable {N:Network f} {u:Data}
def cold (u:Data):Set Space:={q|saddle (model u) q ∧ 0<q.2 ∧ tr (model u) (affine q)≤0}
lemma expanse (h:Data.Tower u) {S:Set Space} (hh: S⊆(cold u)ᶜ):Limit.AffineLocal.Expands (model u) S:=by
  refine ⟨by rw [(Data.home h.base).low];norm_num,?_⟩
  intro z hS hzs hw
  have ht:0<tr (model u) (affine z):=lt_of_not_ge fun hn=>hh hS ⟨hzs,hw,hn⟩
  have hv:Chambers.radial (model u) z=0:=by
    have hx:=congrArg Prod.snd hzs.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Chambers.Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw ht
def rock (u:Data):=Data.knot u (hot u)
lemma station (h:Data.Tower u):Data.H u (hot u)=0 ∧ 0<Data.P u (hot u):=by
  obtain ⟨x,t,y,hi⟩:=h.base.three h.up.ne'
  rw [minimal hi]
  exact ⟨by rw [hi.poly];ring,pos_of_mul_pos_right hi.2.2.2.1 h.up.le⟩
lemma only (h:Data.Tower u) (hp:vel (model u) p=0) (hn:p≠0)
    (hh:∃ᶠz:Coeff×Plane in 𝓝 (model u,p),Hinge.Aligned z.1 z.2):p=rock u ∧ 0<tr (model u) p:=by
  have hi:=Data.align hp h.hearth.taut (Hinge.All.limit h.base (hh.mono fun _ h=>h.all))
  obtain ⟨ha,hb⟩:=guide h hp hn (hi.fair (Data.home h.base) Data.rot.rot hp hn)
  obtain ⟨v,_,he,_⟩:=Data.locate hp hb.ne'
  have hv:v=hot u:=mul_right_cancel₀ hb.ne' (by rw [←ha,he];unfold Data.knot;ring)
  exact ⟨by rw [rock,←hv,he],Data.trace.symm ▸ hb⟩
lemma converge (h:Data.Tower u) {V:Set Plane} (hm:V∈𝓝 (rock u)):
    ∀ᶠg in 𝓝 (model u),vel g 0=0→∀p,vel g p=0→p≠0→Hinge.Aligned g p→p∈V:=by
  have hr:=Data.home h.base
  obtain ⟨b,hb,hv⟩:=Zeros.exists_bijections (leading_of_good_infinity hr.inf) hr.simple
  have hc:∀ᶠg in 𝓝 (model u),∀p∈zeros (model u),vel g 0=0→b p g≠0→Hinge.Aligned g (b p g)→b p g∈V:=by
    apply (Zeros.finite (leading_of_good_infinity hr.inf) hr.simple).eventually_all.mpr
    intro p hp
    rcases eq_or_ne p 0 with rfl|hn
    · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hb _ hp).unique] with v hi hz hn
      exact (hn (hi hz)).elim
    have hj:Tendsto (b p) (𝓝 (model u)) (𝓝 p):=by simpa only [(hb _ hp).start] using (hb _ hp).continuous.tendsto
    by_cases he:p=rock u
    · exact (hj.eventually (he.symm ▸ hm)).mono fun _ h _ _ _=>h
    by_contra! hi
    exact he (only h hp hn ((tendsto_id.prodMk_nhds hj).frequently (hi.mono fun _ h=>h.2.2.1))).1
  filter_upwards [hv,hc] with g hv hc hz p hp hn hh
  obtain ⟨q,hq,rfl⟩:=hv.2.2 hp
  exact hc q hq hz hn hh
lemma exclude (h:Data.Tower u) {w:Space} (hw:w∈cold u):
    ∃V:Set Space,IsOpen V ∧ w∈V ∧ ∀ᶠg in 𝓝 (model u),∀p,Hinge.Aligned g p→up p∉V:=by
  have hr:=Data.home h.base
  have he:vel (model u) (affine w)=0:=(finite_zero hw.2.1.ne' hw.1.2.1).2
  have hn:affine w≠0:=fun hh=>by
    have ht:=(hw.1.2.2.resolve_right (fun h=>hw.2.1.ne' h.1)).2
    rw [hh] at ht;exact ht.not_ge hr.det.le
  have hi:∀ᶠz:Coeff×Plane in 𝓝 (model u,affine w),¬Hinge.Aligned z.1 z.2:=
    not_frequently.mp fun hh=>hw.2.2.not_gt (only h he hn hh).2
  have hc:ContinuousAt affine w:=by have hv:=hw.2.1.ne';unfold affine;fun_prop
  have hh:=((continuousAt_fst (p:=(model u,w))).prodMk (hc.comp_of_eq continuousAt_snd rfl)).eventually hi
  rw [nhds_prod_eq] at hh
  obtain ⟨P,hP,Q,hQ,hh⟩:=eventually_prod_iff.mp hh
  exact ⟨interior Q,isOpen_interior,mem_interior_iff_mem_nhds.mpr hQ,hP.mono fun _ h p hp hv=>hh h (interior_subset hv) (by simpa only [comp_apply,affine_up] using hp)⟩
lemma patch (h:Data.Tower u):∃ S:Set Space,IsClosed S ∧ Limit.AffineLocal.Expands (model u) S ∧
    ∀ᶠg in 𝓝 (model u),∀p,Hinge.Aligned g p→up p∈S:=by
  have hr:=Data.home h.base
  have hz:(cold u).Finite:= (Quay.upper (S:=univ) hr.simple hr.inf).finite.subset (by
    intro z hz;exact ⟨hz.1.1,hz.1.2.1⟩)
  have hi (w:Space):∃V:Set Space,IsOpen V ∧ (w∈cold u→w∈V) ∧ ∀ᶠg in 𝓝 (model u),∀p,Hinge.Aligned g p→up p∉V:=by
    by_cases hw:w∈cold u
    · obtain ⟨V,hv,ha,hb⟩:=exclude h hw;exact ⟨V,hv,fun _=>ha,hb⟩
    exact ⟨∅,isOpen_empty,fun he=>(hw he).elim,Eventually.of_forall fun _ _ _=>notMem_empty _⟩
  choose V hv ha hb using hi
  let S: Set Space:=(⋃w∈cold u,V w)ᶜ
  refine ⟨S,(isOpen_biUnion fun w _=>hv w).isClosed_compl,expanse h (fun w hw hh=>hw (mem_iUnion₂_of_mem hh (ha w hh))),?_⟩
  filter_upwards [hz.eventually_all.mpr (fun w _=>hb w)] with g hg p hp hh
  obtain ⟨w,hw,hh⟩:=mem_iUnion₂.mp hh
  exact hg w hw p hp hh
end Hill
end Chambers.Portico
