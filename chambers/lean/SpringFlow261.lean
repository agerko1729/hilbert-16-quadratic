import SpringMouth261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
open Chambers.Affine
namespace Slope
variable {r:ℝ} {z:Plane}
theorem enters (h:Land f p M N m) (hp:0<Chambers.det p.make m) (hr:Ray p r) (hz:Hot p r z):
    ∀ᶠu in 𝓝 ((0:ℝ),z),u.1<0→vel (line p N u.1) u.2=0→0<side (slide p N u.1) r u.2:=by
  have hc:Continuous (fun u:ℝ×Plane=>side (slide p N u.1) r u.2):=by unfold side slide beta;fun_prop
  rcases hz.a.eq_or_lt with he|he
  · have hf:=split hr hz.zero
    rw [←he,zero_mul,zero_add] at hf
    let V:=fun t=>p.B*(-cross p r N+t*p.q*p.B)
    have hd:Continuous (fun u:ℝ×Plane=>V u.1*bend (slide p N u.1) r u.2):=by
      unfold V bend cross weight D side beta slide;fun_prop
    have hj:0<V 0*bend (slide p N 0) r z:=by simpa [V] using sign_shift h hp hr hz he.symm
    filter_upwards [hd.continuousAt.eventually_const_lt hj] with u hu ht hh
    have hw:=split (hr.slides u.1 N) hh
    rw [fee_t,hf,zero_add,mul_assoc u.1] at hw
    let X:=side (slide p N u.1) r u.2
    let Y:=bend (slide p N u.1) r u.2
    change X*Y+u.1*V u.1=0 at hw
    have hk:X*Y^2= -u.1*(V u.1*Y):=by linear_combination Y*hw
    exact pos_of_mul_pos_left (hk.symm ▸ mul_pos (neg_pos.mpr ht) hu) (sq_nonneg Y)
  filter_upwards [hc.continuousAt.eventually_const_lt (show 0<side (slide p N 0) r z by simpa using he)] with v hv _ _
  exact hv
def Strict (p:Raw) (r:ℝ):=∃z,Hot p r z ∧ 0<side p r z
theorem aboard (h:Land f p M N m) (hp:0<Chambers.det p.make m) (hr:Ray p r) (hz:Hot p r z):
    ∃t, t∈course f p N ∧ Strict (slide p N t) r:=by
  obtain ⟨a,ha⟩:=Zeros.branch_exists hz.zero hz.det.ne
  have hv:=toField p N
  have ht:=ha.continuous.tendsto.comp hv
  rw [ha.start] at ht
  have hb:∀ᶠt in 𝓝 (0:ℝ),t<0→Strict (slide p N t) r:=by
    filter_upwards [hv.eventually ha.solves,(tendsto_id.prodMk_nhds ht).eventually (enters h hp hr hz),
      (hv.prodMk_nhds ht).eventually (Zeros.det_continuous.continuousAt.eventually_lt_const hz.det),
      (hv.prodMk_nhds ht).eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt hz.heat),
      ht.snd_nhds.eventually (Ioi_mem_nhds hz.y)] with t he hh hd hk hy hu
    have ho:=hh hu he
    exact ⟨_,⟨he,hd,hk,hy,ho.le⟩,ho⟩
  obtain ⟨t,ht,hu⟩:=((mem_closure_iff_frequently.mp h.approach).and_eventually hb).exists
  exact ⟨t,ht,hu (h.past _ ht)⟩
theorem earlier (h:Land f p M N m) (hp:0<tr p.make m) (hr:Ray p r):
    ∃t, t∈course f p N ∧ Strict (slide p N t) r:=by
  obtain ⟨z,hz⟩:=escape h hp hr
  exact aboard h (h.room hp).det hr hz
end Slope
end Chambers.Rock.Spring