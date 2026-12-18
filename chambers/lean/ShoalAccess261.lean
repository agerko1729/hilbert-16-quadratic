import ShoalDamp261
import SctBackDeep261

/-! Dense entry into the generic two-sided saddle chart
    for an upper sink with more than one cycle. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open Chambers.Affine
variable {g:Coeff}
def Two (f:Coeff):=(Zeros.saddles f).ncard=2
theorem Two.along (h:Two f) (hj:JoinedIn U f g):Two g:=
  (congrArg (fun z:Chambers.Profile=>z.2.1) (profile_eq (mk_eq_of_joined hj.joined_subtype))).symm.trans h
theorem Two.wet (h:Two (F v)) (hw:High (decode v)):Wet v:=by
  by_contra hn
  have he:=hw.well hn
  obtain ⟨x,y,hxy,hp⟩:=ncard_eq_two.mp h
  have hi(m:Plane)(hm:m∈Zeros.saddles (F v)):North v m:=
    ⟨⟨hm.1,hm.2⟩,he.saddles hm.1 hm.2⟩
  exact hxy ((hi x (by simp [hp])).unique hw (hi y (by simp [hp])))
theorem contains (h:p.indefinite) (hp:deep p) (ht:Two (Bautin.model p)):Place (recode p):=by
  have hd:=deep_bound hp
  have ha:=p.A_gt hp.1
  have hk:=p.k_gt hd.1.2.1
  have hh:High p:=⟨h,hd,by linarith only [hd.1.2.1,ha]⟩
  have he:(1+p.A)*p.θ<p.β:=by
    linarith only [hp.2,mul_pos (mul_pos (add_pos one_pos h.1) hd.1.2.2.2)
      (show 0<125*p.k-32 by linarith only [hk])]
  exact ⟨h,hh,he,Two.wet (v:=recode p) ht hh,hp.1.2.2.1⟩
def RouteTo (f:Coeff):=∃ v,Fixed v ∧ Place v ∧ JoinedIn U f (F v)
theorem RouteTo.pull (hk:RouteTo g) (h:JoinedIn U f g):RouteTo f:=by
  obtain ⟨v,hv,hp,hj⟩:=hk;exact ⟨v,hv,hp,h.trans hj⟩
theorem generic (h:Sct.Face f) (hu:f∈U) (hs:Two f) (hz:vel f 0=0) (ht:tr f 0<0)
    (hm:1<(sizes f 0).2) (hn:Bridge.dual f≠0):RouteTo f:=by
  have he:¬shallow f:=by
    intro hb
    have hp:=h.pushes
    rw [←Perturb.coefficients_field (Chart.process f),h.spec] at hp
    obtain ⟨hz,he⟩:=center hp hz
    have hh:=h.repels hn hb hz h.height (he.trans_lt ht)
    have hk:Tests.Narrow (field f) 0:=by
      apply Tests.Narrow.unpush hp;rw [act_zero,zero_add,Perturb.field_coefficients]
      exact hh.subsingle h.height
    exact hm.not_ge (encard_le_one_iff_subsingleton.mpr hk)
  unfold shallow at he
  push Not at he
  obtain ⟨hB,w,hw⟩:=he
  let b:=Binest.raw (Chart.process f)
  have hp:Pushes (Chart.shear f) (Chart.offset f) f b.make:=by
    rw [Binest.make_raw (Chart.processed h.mixed h.level)];exact h.pushes
  have hq:w.params.q<1/2:=(hw.1.2.1.2.1).trans (by norm_num)
  have hv:Fixed (recode w.params):=⟨hw.1.2.1.2.1,h.nonexcept (right_ne_zero_of_mul hn) w hq⟩
  have ht:0<w.change.scale:=inv_pos.mpr (mul_pos hB w.hs)
  have hh:=hp.joined (Chart.shear_direct h.mixed) hu
  have hj:=hh.trans (Ascend.directed_model (p:=b) w ht hh.target_mem)
  exact ⟨_,hv,contains (h.positive.indefinite w) hw (hs.along hj),hj⟩
theorem enter (h:Sct.Face f) (hu:f∈U) (hs:Two f) (hz:vel f 0=0) (ht:tr f 0<0) (hm:1<(sizes f 0).2):RouteTo f:=by
  have hi:=h.sector.infty.1
  have hv:Tendsto (Wheel.tilt f) (𝓝 0) (𝓝 f):=by simpa only [Wheel.tilt_base] using (Wheel.tilt_cont f).tendsto 0
  obtain ⟨u,hn,he,hh⟩:=((Bridge.dual_tilt h.level hi h.vertical).and_eventually (hv.eventually ((keep_size hu hz).and h.near))).exists
  have heq:vel (Wheel.tilt f u) 0=0:=by simp [Wheel.tilt_vel,hz]
  obtain ⟨hj,he⟩:=he heq
  exact (generic (hh h.level) hj.target_mem (hs.along hj) heq ((Wheel.tilt_trace ..).trans_lt ht) (by rw [he];exact hm) hn).pull hj

end Chambers.Sct.Jump.Shoal
