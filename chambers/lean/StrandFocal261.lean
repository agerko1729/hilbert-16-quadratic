import StrandDescent261
import StrandHeat261
import LocalLaunch261

/-! The focal coefficients at the limiting mark
    split the surviving and shrinking cases. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
def score (p:Params):=p.θ/p.β-p.f p.p
theorem limits (h:Bed f u) (hv:v∈shell f u): (decode v).pStar≤(decode v).p ∧ 0≤score (decode v):=by
  have hw:=h.well hv
  have hq:0<v.1.1:=hw.mode.2.2.1
  have hk:0<1-v.1.1:=sub_pos.mpr hw.mode.2.2.2
  have hA:0<v.2.1:=hw.mode.1
  have hb:0<(decode v).β:= (mul_pos (show 0<1+(decode v).A by linarith [hw.mode.1]) hw.bound.1.2.2.2).trans_le hw.bound.2.2.2
  have hg:ContinuousAt (fun w=>(decode w).p-(decode w).pStar) v:=by
    unfold Params.p Params.pStar Params.k decode;fun_prop (disch:=positivity)
  have hf:ContinuousAt (fun w=>(decode w).f (decode w).p) v:=by
    unfold Params.p Params.f Params.k decode;fun_prop (disch:=positivity)
  have hs:ContinuousAt (fun w=>score (decode w)) v:=
    ((at_theta hq hw.mode.2.2.2).div (at_beta hq hA) hb.ne').sub hf
  exact ⟨sub_nonneg.mp (hv_near hv hg (fun w hw=>sub_nonneg.mpr (h.pressure hw).1.2.2.2.2.1.le)),
    hv_near hv hs (fun w hw=>sub_nonneg.mpr (h.pressure hw).1.2.2.2.2.2.le)⟩

theorem focus (k:Peak v a) (hz:(decode v).α=0):a v=Focus.mark (decode v) ∧ Focus.Weak (decode v):=by
  obtain ⟨m,hy,hl,he,hd,_,_,_,hh⟩:=limiting_mark _ k.well.bound
  have hm:a v=m:=by by_contra hn;exact k.pos.not_gt (hh _ k.height.le hn k.eval)
  rw [hm]
  exact weak_at_limit k.well.bound ⟨hy,hl⟩ he hd hz

theorem rises (k:Peak v a) (hz:(decode v).α=0) (h:Down a v x)
    (hs:0≤score (decode v)):0<score (decode v):=by
  refine hs.lt_of_ne ?_
  intro he
  have heq:=sub_eq_zero.mp he.symm
  obtain ⟨i,hd⟩:=h
  change deriv (Confinement.delta (decode v).field (a v)) x≤0 at hd
  rw [delta_eq i.ray i.zero,sub_nonpos] at hd
  obtain ⟨G,hG,hr⟩:=i.ray.orbit i.zero i.fix
  have hu:launch (a v) x∈G∩markRay (a v):=hG.symm ▸ mem_singleton _
  have hh:G⊆upperHalfPlane:=by rw [hr.periodic.eq_of_mem i.periodic hu.1 i.launch_mem];exact i.upper
  have hp:=(decode v).saddleRange_of_cases (.inl k.well.mode)
  obtain ⟨L,_,d,h⟩:=Saddle.flights_of_return hp hh hr
  rw [h,Real.exp_le_one_iff,sub_nonpos] at hd
  have hw:=(focus k hz).2
  exact hd.not_gt (Saddle.weak_equal_repels hp (by linarith [hw.lo]) hw.kp hz hw.beta k.well.bound.1.2.2.2 heq _)

theorem tiny (k:Peak v a) (hz:(decode v).α=0):∃ r>0,∀ᶠ w in 𝓝 v,∀ x∈Ioc 0 r,HasRay (decode w).field (a w) x:=by
  obtain ⟨he,hw⟩:=focus k hz
  have ht:ZeroTrace (decode v).field (a v):=he.symm ▸ hw.zt
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  have hc:=((Jump.smooth k.q).prod k.smooth).continuousAt
  refine ⟨R/2,half_pos hR,?_⟩
  filter_upwards [hc.eventually hg,k.solve] with w hh hs x hx
  have he':(decode w).field.eval (a w)=0:=(Ascend.evalu ..).trans hs
  simpa only [Flow.field_coefficients] using hh x ((abs_of_pos hx.1).trans_lt (hx.2.trans_lt (half_lt_self hR))) he' hx.1

def Push (v:Site) (a:Site→Plane):=∀ᶠ t in 𝓝[>] (0:ℝ),0<D a (t,v)
theorem pushes (k:Peak v a) {n:ℕ} {s:ℝ} (hz:(decode v).α=0) (h:Focus.Test (decode v) n s)
    (hs:0<s):Push v a:=by
  obtain ⟨he,hw⟩:=focus k hz
  obtain ⟨g,b,hb,hc,heq,_,ht⟩:=(h.order_sign hw).2
  filter_upwards [eventually_mem_nhdsWithin,ht,(hc.eventually_const_lt ((mul_pos hb hs).trans_eq heq.symm)).filter_mono nhdsWithin_le_nhds]
    with t ht hv hh
  change 0<rayReturn (decode v).field (a v) t-t
  rw [he,hv];exact mul_pos (pow_pos ht _) hh

theorem positive (k:Peak v a) (hz:(decode v).α=0) (hs:0<score (decode v)):Push v a:=
  pushes k hz ((focus k hz).2.cubic (sub_ne_zero.mp hs.ne')) hs
end Chambers.Sct.Jump.Fade
