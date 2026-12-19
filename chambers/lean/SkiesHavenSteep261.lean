import SkiesHavenCrossed261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Gust
open Chambers.Affine Trine Chart Wheel
variable {w z:Data} {d u t:ℝ} {f:Coeff}

open Wave
variable {p C:ℝ} {x y:Box}
theorem steep (hx:Base p x) (hy:Base p y) (ha:Wave.a x=Wave.a y) (hb:Wave.b x=Wave.b y) (hc:Wave.c x<Wave.c y)
    (hd:1<p*Wave.b x):(Wave.t p x<Wave.t p y) ∧ (0<Wave.t p x→0≤Wave.L p x→Wave.L p x<Wave.L p y):=by
  have hq:=hx.aligned
  have hr:=hy.aligned
  unfold T at hq hr
  rw [←ha,←hb] at hr
  have ht:Wave.t p x<Wave.t p y:=by
    apply lt_of_mul_lt_mul_left _ hx.rp.le
    linarith only [hq,hr,mul_lt_mul_of_pos_left hc hx.kp]
  refine ⟨ht,fun h₁ h₂=>?_⟩
  have hg:0<Echo.gain p x:=by
    apply pos_of_mul_pos_left _ (mul_pos hx.ap hx.gap).le
    rw [Echo.gain_eq hx];exact Echo.width hx h₁ h₂
  have hk:0≤k p*(Wave.a x+Wave.b x)-2:=by
    unfold k;linarith only [hd,mul_lt_mul_of_pos_left hx.outer hx.power,hx.ap,hx.gap]
  have hu:Wave.t p x/Wave.c x≤Wave.t p y/Wave.c y:=by
    rw [div_le_div_iff₀ hx.cp hy.cp]
    apply le_of_mul_le_mul_left _ hx.rp
    linarith only [congrArg (· * Wave.c y) hq,congrArg (· * Wave.c x) hr,mul_le_mul_of_nonneg_left hc.le hk]
  have he:Echo.gain p x=Echo.gain p y:=by unfold Echo.gain;rw [ha,hb]
  rw [Echo.lift hx,Echo.lift hy,←he,mul_add,mul_add,mul_one_div,mul_one_div]
  linarith only [mul_lt_mul_of_pos_right ht hg,hu]

theorem basis_above (h:w.Roots) (ht:Weak w) (hu:test w<0) (hm:w.m<0)
    (hh:Holds (-1) w f) (he:0≤ell w):Basis (-1) f:=by
  let x:=Wave.point w
  let p:=w.k-1
  have hx:Base p x:=Wave.base h
  have hk:data p w.C x=w:=Wave.back h ht
  have h₁:=hx.idH h.hC
  have h₃:=hx.idL h.hC
  rw [hk] at h₁ h₃
  have hv:H w<0:=lt_of_not_ge fun hq=>(show Land w from ⟨h,ht,hu.le,hq⟩).ell.not_ge he
  have hs:0<Wave.t p x:=pos_of_mul_neg_right (h₁.symm.trans_lt hv) (neg_nonpos.mpr h.hC.le)
  rw [coeff h,h₃] at he
  have he':0≤Wave.L p x:=nonneg_of_mul_nonneg_right he (mul_pos h.hC (span_pos h))
  have hc':1<p*Wave.b x:=(eq_south h.hC).mp (by rwa [hk])
  let X:=fun u:ℝ=>(Wave.a x,Wave.b x,u)
  let Z:=fun u=>data p w.C (X u)
  let t:=Wave.c x
  have hz:Z t=w:=hk
  have hv:Data.Smooth Z t:=by constructor <;>unfold Z X data cut Wave.a Wave.b Wave.c <;>fun_prop
  have hq:(Z t).Roots:=hz.symm ▸ h
  have ha:∀ᶠu in 𝓝 t,(Z u).m<0:=(smooth_m hv).eventually_lt_const (by dsimp only;rwa [hz])
  have hi:=Holds.kept (F:=Z) (t:=t) (hz.symm ▸ hh) hv
  obtain ⟨u,hu,ha,hi⟩:=((show ∀ᶠu in 𝓝[>] t,t<u from self_mem_nhdsWithin).and ((ha.and hi).filter_mono nhdsWithin_le_nhds)).exists
  have hy:Base p (X u):=⟨hx.power,hx.gap,hx.outer,hx.side.trans hu⟩
  have hj:0<ell (Z u):=Echo.ellpos h.hC hy (he'.trans_lt ((steep hx hy rfl rfl hu hc').2 hs he'))
  have hh:test (Z u)<0:=(eq_south h.hC).mpr hc'
  have h₀:=hy.roots h.hC
  have h₁:=hy.weak h.hC
  have h₂:=mul_neg_of_neg_of_pos neg_one_lt_zero hj
  have h₃:0≤(-1)*(Z u).m:=(mul_pos_of_neg_of_neg neg_one_lt_zero ha).le
  exact (bridge h₀ h₁ hh h₂ h₃).mp (hi (small h₀ hh h₁ h₂ h₃))
end Chambers.Skies.Median.Coast.Gust