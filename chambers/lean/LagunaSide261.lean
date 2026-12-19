import LagunaShore261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Lagoon (Sec swirl)
variable {a:Sheet}
def Side (a:Sheet):=a.Valid ∧ a.Split
def helm (a:Sheet):=a.arm a.w
namespace Side
variable (h:a.Side)
include h
theorem good:a.Valid:=h.1
theorem split:a.Split:=h.2
theorem stair:a.Stair:=⟨h.1.2.1,h.2⟩
theorem bp:0<a.B:=h.stair.b h.good.1.1.le
theorem un:a.u<0:=h.good.2.1.trans h.2.1
theorem coefs:a.B=1+a.q-a.q*(a.w+a.u+a.v) ∧ a.C=a.q*a.w*a.u*a.v:=by
  unfold B C;constructor <;>ring
theorem live:(a.arm a.w).Live:=h.1.arm h.2.2.1 h.2.2.2.ne
theorem rect:(a.arm a.w).rect=a.F 0:=h.1.rect h.2.2.1 h.2.2.2.ne (by simp [poles])
theorem push:Pushes (a.arm a.w).mat 0 (a.ω • (a.arm a.w).model.W) (a.F 0):=h.rect ▸ h.live.push
theorem sec:(a.arm a.w).model.first=(a.arm a.w).m^2*(1+(a.arm a.w).α^2)/a.ω*a.sign:=by
  have hc:=congrFun h.rect 5
  change (a.arm a.w).last=a.C at hc
  rw [h.live.first,hc]
  change _*((a.P+a.B)*((a.q+a.B+a.C-1)/a.ω^2+a.q)-a.P)=_
  rw [h.good.sum_val,h.good.sqω,mul_div_cancel_left₀ _ h.good.pos.ne'];rfl
theorem sign:(a.arm a.w).model.first<0 ↔ a.sign<0:=by
  rw [h.sec]
  have hm:=h.live.nm;have hn:=h.good.frequency
  have he:0<(a.arm a.w).m^2*(1+(a.arm a.w).α^2)/a.ω:=by positivity
  exact ⟨fun hh=>neg_of_mul_neg_right hh he.le,mul_neg_of_pos_of_neg he⟩
theorem determinant:det (a.F 0) (point a.w)<0:=by
  have hm:=a.det_at (x:=a.w) (by simp [poles]) h.2.2.1.ne' 0
  have hp:a.slope a.w<0:=by
    have he:a.slope a.w=(a.w-1)*(a.w-a.u)*(a.w-a.v):=by unfold slope;ring
    rw [he]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h.2.2.2) (sub_pos.mpr h.good.sorted.2.2)) (sub_pos.mpr h.good.sorted.2.1)
  exact neg_of_mul_neg_left (hm.trans_lt (mul_neg_of_pos_of_neg h.good.1.1 hp)) h.2.2.1.le
theorem index:0<(a.arm a.w).model.a:=by
  have ht:=(h.push.eigenvalues (1,0)).2
  rw [add_zero,h.live.peg,smul_det,Base.W,(SecWeak.other ..).2.2] at ht
  exact neg_neg_iff_pos.mp (neg_of_mul_neg_right (ht.symm.trans_lt h.determinant) (sq_nonneg _))
theorem positive_swirl (p:Plane) (hp:vel (a.F 0) p=0) (hn:p≠0) (hr:p≠point a.w):
    0<swirl (a.F 0) (point a.w) p:=by
  have haux (x y:ℝ) (hx:x∈a.poles) (hu:x<0)
      (hb:a.B=1+a.q-a.q*(a.w+x+y)) (hc:a.C=a.q*a.w*x*y):
      0<swirl (a.F 0) (point a.w) (point x):=by
    have hw:=h.2.2.1
    rw [a.wake (by simp [poles]) hx hw.ne' hu.ne hb hc]
    have hf:=a.gust_le h.good.1 hw (hu.trans one_pos)
    have hk:0<a.gust a.w 1:=by unfold gust;linarith only [h.2.2.2]
    have hv:=sub_pos.mpr (hu.trans hw)
    exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hv.ne' (mul_ne_zero hw.ne' hu.ne))) (mul_pos hv (hk.trans hf))
  have hh:=h.good.root hp
  have he:=(a.read hp).2.symm
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hh
  rcases hh with hh|hh|hh|hh <;>rw [hh] at he
  · exact (hn (by rw [he];ext <;>simp [point])).elim
  · rw [he];exact haux _ _ (by simp [poles]) h.un h.coefs.1 h.coefs.2
  · rw [he];exact haux _ a.u (by simp [poles]) h.2.1 (by rw [h.coefs.1];ring) (by rw [h.coefs.2];ring)
  exact (hr he).elim
theorem screen:Lagoon.Screen (a.arm a.w).model:=by
  refine ⟨h.index,Lagoon.regular h.push (h.good.hl 0),?_⟩
  intro p hp hn hr
  have hs:=h.positive_swirl _ (Lagoon.forward h.push hp)
    (fun e=>hn (Lagoon.inj h.push (e.trans (act_zero _).symm))) (fun e=>hr (Lagoon.inj h.push (e.trans h.live.peg.symm)))
  have he:vel (a.arm a.w).model.W (1,0)=0:=(SecWeak.other ..).1
  have hk:=Lagoon.sees h.push he hp
  rw [h.live.peg] at hk
  exact pos_of_mul_pos_right (hs.trans_eq hk) (mul_pos h.live.direct h.good.frequency).le
theorem sectorial:Cut.Sectorial (a.arm a.w).model:=h.screen.sectorial
theorem root_prod:a.Δ=a.q*(1-a.w)*(a.u-1)*(a.v-1):=by unfold Δ;ring
theorem ratio:(a.arm a.w).α^2=(1-a.w)/(a.q*(a.u-1)*(a.v-1)):=by
  have he:=h.good.pos.ne'
  rw [root_prod h] at he
  have ht:=sub_ne_zero.mpr h.split.2.2.ne'
  change ((1-a.w)/a.ω)^2=_
  rw [div_pow,h.good.sqω,h.root_prod]
  field_simp
theorem strength:(a.arm a.w).strength=((a.P*a.u+a.B)*(a.P*a.v+a.B))/(a.w*(a.u-1)*(a.v-1)*a.P^2):=by
  have he:=h.good.pos.ne'
  rw [root_prod h,mul_ne_zero_iff,mul_ne_zero_iff,mul_ne_zero_iff] at he
  obtain ⟨⟨⟨hq,hm⟩,hi⟩,hw⟩:=he
  have hp:=h.good.leading.ne'
  have hr:=h.split.2.1.ne'
  rw [h.live.go hp,h.ratio]
  change 1+(1-a.w)/a.w+(1-a.w)/(a.q*(a.u-1)*(a.v-1))*(2+(1-a.w)/a.w-(a.P*a.w+a.B)/a.w+
    2*((a.P*a.w+a.B)/a.w)/(a.P*((1-a.w)/a.w))+(1+a.q)*((a.P*a.w+a.B)/a.w)/a.P*(1-((a.P*a.w+a.B)/a.w)/(a.P*((1-a.w)/a.w))))=_
  field_simp
  rw [h.coefs.1];unfold P;ring

theorem z:0<a.helm.α:=div_pos (sub_pos.mpr h.2.2.2) h.good.frequency
theorem d:0<a.helm.d:=div_pos (mul_pos h.z (add_pos (mul_pos h.good.leading h.2.2.1) h.bp)) h.2.2.1
theorem pressure (ht:a.P*a.v+a.B<0):0<a.helm.strength:=by
  have hu:a.P*a.u+a.B<0:=by linarith only [mul_lt_mul_of_pos_left h.1.2.1 h.good.leading,ht]
  have hv:=sub_neg.mpr (h.2.1.trans one_pos)
  have hw:=sub_neg.mpr (h.un.trans one_pos)
  unfold helm
  rw [h.strength]
  exact div_pos (mul_pos_of_neg_of_neg hu ht)
    (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h.2.2.1 hw) hv) (sq_pos_of_pos h.good.leading))
end Side
end Sheet
end Chambers.Sct.Inlet
