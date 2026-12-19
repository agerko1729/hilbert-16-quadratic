import SkiesEchoLinked261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
variable {p C R:ℝ} {x y:Box}
def tall (a b g:ℝ):=a+b+3*(1+1/g)
def rise (a b g:ℝ):=g+1/a+1/b
def body (a b g:ℝ):Box:=(a,b,tall a b g)
def crown (C a b g:ℝ):=data (rise a b g) C (body a b g)
theorem build {a b g:ℝ} (hb:0<b) (ha:b<a) (hg:0<g):Peak (rise a b g) (body a b g):=by
  let p:=rise a b g
  let x:=body a b g
  have hv:0<a:=hb.trans ha
  have hp:Base p x:=by
    refine ⟨?_,hb,ha,?_⟩
    · unfold p rise;positivity
    change 1<a+b+3*(1+1/g);linarith only [hb,hv,one_div_pos.mpr hg]
  have he:gain p x=g:=by unfold gain p rise x body Wave.a Wave.b;ring
  have ht:1+1/g<t p x:=by
    have hq:=hp.aligned
    have hr:r p<3*k p:=by unfold r k;linarith only [hp.power]
    have hT:T x=3*(1+1/g):=by unfold T x body tall c Wave.a Wave.b;ring
    rw [hT] at hq
    apply lt_of_mul_lt_mul_left _ hp.rp.le
    linarith only [hq,mul_lt_mul_of_pos_right hr (add_pos zero_lt_one (one_div_pos.mpr hg))]
  have hi:1<t p x:=(lt_add_of_pos_right _ (one_div_pos.mpr hg)).trans ht
  have hj:1/g<t p x:=(lt_add_of_pos_left _ zero_lt_one).trans ht
  refine ⟨hp,hi,?_⟩
  change 0<L p x
  rw [lift hp,he,sub_pos]
  exact ((div_lt_iff₀ hg).mp hj).trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (one_div_pos.mpr hp.cp)) (zero_lt_one.trans hi))
theorem Peak.climb (h:Peak p x) (ha:a x=a y) (hb:b x=b y) (hc:c x≤c y):Peak p y:=by
  have hv:Base p y:=⟨h.power,by rw [←hb];exact h.gap,by rw [←ha,←hb];exact h.outer,h.side.trans_le hc⟩
  have hq:=h.aligned
  have hr:=hv.aligned
  unfold T at hq hr
  rw [←ha,←hb] at hr
  have ht:t p x≤t p y:=by
    apply le_of_mul_le_mul_left _ h.rp
    linarith only [hq,hr,mul_le_mul_of_nonneg_left hc h.kp.le]
  have hk:0≤k p*(a x+b x)-2:=by
    unfold k
    linarith only [h.high.lower,mul_lt_mul_of_pos_left h.outer h.power,h.ap,h.gap]
  have hu:t p x/c x≤t p y/c y:=by
    rw [div_le_div_iff₀ h.cp hv.cp]
    apply le_of_mul_le_mul_left _ h.rp
    linarith only [congrArg (· * c y) hq,congrArg (· * c x) hr,mul_le_mul_of_nonneg_left hc hk]
  have he:gain p x=gain p y:=by unfold gain;rw [ha,hb]
  refine ⟨hv,h.active.trans_le ht,h.sign.trans_le ?_⟩
  rw [Echo.lift h.toBase,Echo.lift hv,←he,mul_add,mul_add,mul_one_div,mul_one_div]
  linarith only [mul_le_mul_of_nonneg_right ht h.gains.le,hu]
theorem Peak.vertical (hc:0<C) (h:Peak p x) (ha:a x=a y) (hb:b x=b y) (hu:c x≤c y):
    Lane (-1) (data p C x) (data p C y):=by
  let F:=fun u:ℝ=>(a x,b x,u)
  have hf (u:ℝ) (hv:u∈Icc (c x) (c y)):Peak p (F u):=h.climb rfl rfl hv.1
  have hg (u:ℝ):Data.Smooth (fun u=>data p C (F u)) u:=by constructor <;>unfold data cut F a b c <;>fun_prop
  have hj:=Median.arc hu (fun u _=>hg u) (fun u hv=>(hf u hv).roots hc) (fun u hv=>(hf u hv).lift hc)
  have h₁:F (c x)=x:=rfl
  have h₂:F (c y)=y:=by unfold F;rw [ha,hb];rfl
  rwa [h₁,h₂] at hj
theorem Peak.climbs (hc:0<C) (h:Peak p x):Lane (-1) (data p C x) (crown C (a x) (b x) (gain p x)):=by
  let y:=body (a x) (b x) (gain p x)
  have he:rise (a x) (b x) (gain p x)=p:=by unfold rise gain;ring
  have hz:Peak p y:=he ▸ build h.gap h.outer h.gains
  unfold crown;rw [he]
  rcases le_total (c x) (c y) with hh|hh
  · exact h.vertical (y:=y) hc rfl rfl hh
  exact (hz.vertical (y:=x) hc rfl rfl hh).symm
end Chambers.Skies.Median.Coast.Wave.Echo