import LagunaSound261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem Sec.Live.high_if {c:Sec} (h:c.Live) (hq:c.q≠0) (hl:LeadingRegular c.model.W) (hh:leadingTag c.model.W=0):0<leadResultant c.model.W:=by
  change (if leadResultant c.model.W<0 then _ else 0)=0 at hh
  by_contra! he
  rcases he.eq_or_lt with he|he
  swap
  · rw [ite_eq_left he] at hh;split_ifs at hh;norm_num at hh
  have ht:c.idx≠0:=mul_ne_zero (neg_ne_zero.mpr h.nm) (by positivity)
  have hv:(c.C,c.A-1)≠(0:Plane):=by
    intro e
    have ha:c.A-1=0:=congrArg Prod.snd e
    have hc:c.C=0:=congrArg Prod.fst e
    rw [Sec.C,ha,zero_add] at hc
    exact mul_ne_zero h.na (mul_ne_zero hq ht) hc
  apply hl _ hv
  simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,Sec.model,Base.a,Base.b,Base.d,Base.h] at he
  ext <;> simp [hom,Base.W,SecWeak.S,Sec.model,Base.a,Base.b,Base.d,Base.h] <;>linarith only [he]

end Lagoon
namespace Sheet
open Lagoon (Sec swirl)
variable {a:Sheet}
theorem Plateau.rectangle (h:a.Plateau) (hx:0<x) (hn:x≠1) (hp:x∈a.poles):(a.arm x).rect=a.F 0:=by
  have he:=a.at_point 0 hx.ne'
  rw [(a.prod_eq _).mpr hp,mul_zero,zero_div] at he
  have ht:=congrArg Prod.fst he
  simp [F,vel,hom,point] at ht
  have hl:(a.arm x).last=a.C:=by
    change (1-x+a.ω^2)/((1-x)/x)-a.q*x^2-a.B*x=a.C
    rw [h.sqω]
    field_simp [hx.ne',sub_ne_zero.mpr hn.symm] at ht ⊢
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn.symm)
    linear_combination -ht
  unfold Sec.rect
  rw [hl,show (a.arm x).ω=a.ω from rfl,h.sqω];rfl

namespace Plateau
variable (h:a.Plateau)
include h
theorem leading:0<a.P:=by unfold P;linarith only [h.1.1]
theorem split:a.Split:=h.2.2
theorem coefs:a.B=1+a.q-a.q*(a.w+a.u+a.v) ∧ a.C=a.q*a.w*a.u*a.v:=by
  unfold B C;constructor <;>ring
theorem hl (t:ℝ):LeadingRegular (a.F t):=leading_of_good_infinity (h.range t).sector.infty.1
theorem direct:(a.arm a.w).Live:=h.live
theorem rect:(a.arm a.w).rect=a.F 0:=h.rectangle h.wp h.wn.ne (by simp [poles])
theorem push:Pushes (a.arm a.w).mat 0 (a.ω • (a.arm a.w).model.W) (a.F 0):=h.rect ▸ h.direct.push
theorem index:0<(a.arm a.w).model.a:=by
  have ht:=(h.push.eigenvalues (1,0)).2
  rw [add_zero,h.direct.peg,smul_det,Base.W,(SecWeak.other ..).2.2] at ht
  exact neg_neg_iff_pos.mp (neg_of_mul_neg_right (ht.symm.trans_lt (h.saddle _)) (sq_nonneg _))
theorem positive_swirl (p:Plane) (hp:vel (a.F 0) p=0) (hn:p≠0) (hr:p≠point a.w):
    0<swirl (a.F 0) (point a.w) p:=by
  have haux (x y:ℝ) (hx:x∈a.poles) (hu:x<0)
      (hb:a.B=1+a.q-a.q*(a.w+x+y)) (hc:a.C=a.q*a.w*x*y):
      0<swirl (a.F 0) (point a.w) (point x):=by
    have hw:=h.split.2.1
    rw [a.wake (by simp [poles]) hx hw.ne' hu.ne hb hc]
    have hf:=a.gust_le h.1 hw (hu.trans one_pos)
    have hk:0<a.gust a.w 1:=by unfold gust;linarith only [h.split.2.2]
    have hv:=sub_pos.mpr (hu.trans hw)
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hv.ne' (mul_ne_zero hw.ne' hu.ne))) (mul_pos hv (hk.trans hf))
  have hh:=h.root hp
  have he:=(a.read hp).2.symm
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hh
  rcases hh with hh|hh|hh|hh <;>rw [hh] at he
  · exact (hn (by rw [he];ext <;>simp [point])).elim
  · rw [he];exact haux _ _ (by simp [poles]) h.un h.coefs.1 h.coefs.2
  · rw [he];exact haux _ a.u (by simp [poles]) h.split.1 (by rw [h.coefs.1];ring) (by rw [h.coefs.2];ring)
  exact (hr he).elim
theorem screen:Lagoon.Screen (a.arm a.w).model:=by
  refine ⟨h.index,Lagoon.regular h.push (h.hl 0),?_⟩
  intro p hp hn hr
  have hs:=h.positive_swirl _ (Lagoon.forward h.push hp)
    (fun e=>hn (Lagoon.inj h.push (e.trans (act_zero _).symm))) (fun e=>hr (Lagoon.inj h.push (e.trans h.direct.peg.symm)))
  have he:vel (a.arm a.w).model.W (1,0)=0:=(SecWeak.other ..).1
  have hk:=Lagoon.sees h.push he hp
  rw [h.direct.peg] at hk
  exact pos_of_mul_pos_right (hs.trans_eq hk) (mul_pos h.direct.direct h.frequency).le
theorem sectorial:Cut.Sectorial (a.arm a.w).model:=h.screen.sectorial
theorem root_prod:a.Δ=a.q*(1-a.w)*(a.u-1)*(a.v-1):=by unfold Δ;ring
theorem ratio:(a.arm a.w).α^2=(1-a.w)/(a.q*(a.u-1)*(a.v-1)):=by
  have he:=h.pos.ne'
  rw [root_prod h] at he
  have ht:=sub_ne_zero.mpr h.split.2.2.ne'
  change ((1-a.w)/a.ω)^2=_
  rw [div_pow,h.sqω,h.root_prod]
  field_simp
theorem strength:(a.arm a.w).strength=((a.P*a.u+a.B)*(a.P*a.v+a.B))/(a.w*(a.u-1)*(a.v-1)*a.P^2):=by
  have he:=h.pos.ne'
  rw [root_prod h,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at he
  obtain ⟨⟨⟨hq,hm⟩,hi⟩,hw⟩:=he
  have hp:=h.leading.ne'
  have hr:=h.split.2.1.ne'
  rw [h.direct.go hp,h.ratio]
  change 1+(1-a.w)/a.w+(1-a.w)/(a.q*(a.u-1)*(a.v-1))*(2+(1-a.w)/a.w-(a.P*a.w+a.B)/a.w+
    2*((a.P*a.w+a.B)/a.w)/(a.P*((1-a.w)/a.w))+(1+a.q)*((a.P*a.w+a.B)/a.w)/a.P*(1-((a.P*a.w+a.B)/a.w)/(a.P*((1-a.w)/a.w))))=_
  field_simp
  rw [h.coefs.1];unfold P;ring

theorem positiveZ:0<a.helm.α:=div_pos (sub_pos.mpr h.split.2.2) h.frequency
theorem d:0<a.helm.d:=div_pos (mul_pos h.positiveZ (add_pos (mul_pos h.leading h.split.2.1) h.bp)) h.split.2.1

theorem high:0<leadResultant a.helm.model.W:=by
  have hi:=((h.range 0).sector.pull h.push h.direct.direct).infty.2.2
  exact h.live.high_if h.1.1.ne' (Lagoon.regular h.push (h.hl _)) (Lagoon.tag_scale _ _ h.frequency.ne' hi)
theorem finite_model:(zeros a.helm.model.W).Finite:=by
  have ht:Injective (act a.helm.mat):=Lagoon.inj h.push
  exact ((h.few 0).preimage ht.injOn).subset (fun _ he=>Lagoon.forward h.push he)
theorem negative (he:a.u=a.v) (hz:vel (a.F 0) p=0) (hn:p≠0):det (a.F 0) p≤0:=by
  have hp:=h.root hz
  have hu:=(a.read hz).2.symm
  simp only [poles,mem_insert_iff,mem_singleton_iff,he] at hp
  have hh:det (a.F 0) (point a.v)=0:=by
    have hv:=a.det_at (x:=a.v) (by simp [poles]) h.split.1.ne 0
    simp only [slope,he,sub_self,mul_zero,zero_mul,add_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_right h.split.1.ne
  rcases hp with hr|hr|hr|hr <;>rw [hr] at hu
  · exact (hn (by rw [hu];ext <;>simp [point])).elim
  · rw [hu,hh]
  · rw [hu,hh]
  rw [hu];exact (h.saddle _).le
theorem only (hf:Hit.Breath (a.F 0)):Lagoon.Uniform a.helm.model.W ∨
    ∀p,vel a.helm.model.W p=0 → p≠0 → det a.helm.model.W p≤0:=by
  rcases h.2.1.eq_or_lt with he|he
  · right
    intro p hp hn
    have h₁:=h.negative he (Lagoon.forward h.push hp) (fun e=>hn (Lagoon.inj h.push (e.trans (act_zero _).symm)))
    have hk:det (a.F 0) (act (a.arm a.w).mat p)=a.ω^2*det (a.arm a.w).model.W p:=by
      simpa only [add_zero,smul_det] using (h.push.eigenvalues p).2
    exact nonpos_of_mul_nonpos_right (hk.symm.trans_le h₁) (sq_pos_of_pos h.frequency)
  have hi:a.Side:=⟨(show a.Stair from ⟨he,h.split⟩).valid h.1,h.split⟩
  exact .inl (Lagoon.uniform_pull h.push h.frequency.ne' (hi.good.split_weak h.split (hi.breathe hf)).uniform)
end Plateau
end Sheet
end Chambers.Sct.Inlet
