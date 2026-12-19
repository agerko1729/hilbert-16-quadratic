import PorticoLanding261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {B:Face}
def Tilt (f:Coeff) (K:Set Plane) (p v:Plane):=∀w,(p,w)∈cone f K →0<wedge w v
lemma lean_at (h:Guard f K) (hp:B.e∈rim K) (hv:Tilt f K B.e v):
    ∀ᶠs:Plane×ℝ in 𝓝 ((B.X v,B.Y v),0),
    0<Wheel.spin f (B.boundary h s.2)→s.1.1<B.slopeAt h s.2*s.1.2:=by
  let u:Plane:=(B.X v,B.Y v)
  have hc:Continuous (fun z:(Plane×ℝ)×(Plane×Plane)=>
      z.1.1.2*B.radius h z.1.2*B.X z.2.2-z.1.1.1*(B.Y z.2.2-z.1.2*B.X z.2.2)):=by
    have hh:=B.continuous_radius h;unfold Face.X Face.Y act;fun_prop
  have hh:Continuous (fun z:(Plane×ℝ)×(Plane×Plane)=>B.boundary h z.1.2):=(B.continuous_boundary h).comp continuous_fst.snd
  have h₀:B.boundary h 0=B.e:=by rw [Face.boundary,B.starts h hp,B.mid]
  have hm:∀ᶠs:Plane×ℝ in 𝓝 (u,0),∀z∈cone f K,B.boundary h s.2=z.1 →
      0<s.1.2*B.radius h s.2*B.X z.2-s.1.1*(B.Y z.2-s.2*B.X z.2):=by
    apply (compact_cone h).eventually_forall_of_forall_eventually
    rintro ⟨p,q⟩ ha
    by_cases hn:B.e=p
    swap
    · filter_upwards [((isOpen_ne_fun hh continuous_snd.fst).mem_nhds (x:=((u,0),p,q)) (by simpa [h₀] using hn))] with w hw he
      exact (hw he).elim
    subst p
    have hd:=mul_pos B.posN (hv q ha)
    rw [←act_wedge] at hd
    change 0<B.X q*B.Y v-B.Y q*B.X v at hd
    have hu:0<u.2*B.radius h 0*B.X q-u.1*(B.Y q-0*B.X q):=by
      rw [B.starts h hp,mul_one,zero_mul,sub_zero];unfold u;linarith only [hd]
    exact ((hc.tendsto ((u,0),B.e,q)).eventually_const_lt hu).mono fun _ h _=>h
  filter_upwards [hm] with z hx hs
  rcases z with ⟨⟨a,b⟩,x⟩
  let p:=B.boundary h x
  have hn:vel f p≠0:=spin_move hs
  have hq:=hx _ (actual (B.mem h x) hn) rfl
  let r:=B.radius h x
  have hw:0<b*r*B.X (vel f p)-a*(B.Y (vel f p)-x*B.X (vel f p)):=by
    have hk:=mul_pos (norm_pos_iff.mpr hn) hq
    change 0<‖vel f p‖*(b*r*B.X (ray (vel f p))-a*(B.Y (ray (vel f p))-x*B.X (ray (vel f p)))) at hk
    rw [←recovered hn];unfold Face.X Face.Y;rw [act_scale]
    change 0<b*r*(‖vel f p‖*B.X (ray (vel f p)))-a*(‖vel f p‖*B.Y (ray (vel f p))-x*(‖vel f p‖*B.X (ray (vel f p))))
    linarith only [hk]
  have hd:0<B.angular f r x:=B.positive h.toRotor _ _ hs
  change a<r*B.growth f r x/B.angular f r x*b
  rw [div_mul_eq_mul_div,lt_div_iff₀ hd]
  apply lt_of_mul_lt_mul_left _ (B.pos h x).le
  unfold Face.X Face.Y at hw
  rw [←B.speed,show p=B.point x r from rfl,B.point_frame,Polar.polar (B.base h.toRotor)] at hw
  change r*(a*B.angular f r x)<r*(r*B.growth f r x*b)
  unfold Face.angular Face.growth Polar.rate Polar.K Polar.H
  nlinarith only [hw]
lemma leaning (h:Guard f K) (hp:B.e∈rim K) (ha:(zeros f).Finite) (hv:Tilt f K B.e v):
    ∀ᶠz:Plane×ℝ in 𝓝 ((B.X v,B.Y v),0),∃d,z.1.1<d*z.1.2 ∧ B.radius h z.2=1+d*z.2:=by
  obtain ⟨S,hS,T,hT,hh⟩:=mem_nhds_prod_iff.mp (lean_at h hp hv)
  obtain ⟨l,r,hr,hi⟩:=mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hT (puncture h hp ha))
  have hd (x y:ℝ) (hxy:x<y) (hh:Ioo x y⊆Ioo l r) (hn:0∉Ioo x y):
      ∃s∈Ioo x y,B.radius h y-B.radius h x=B.slopeAt h s*(y-x):=by
    have he (s:ℝ) (hs:s∈Ioo x y):=B.rim_d h ((hi (hh hs)).2 (fun he=>hn (he ▸ hs)))
    obtain ⟨s,hs,hv⟩:=exists_deriv_eq_slope _ hxy (B.continuous_radius h).continuousOn (fun _ h=>(he _ h).differentiableAt.differentiableWithinAt)
    rw [(he s hs).deriv] at hv
    exact ⟨s,hs,((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hv).symm⟩
  filter_upwards [prod_mem_nhds hS (Ioo_mem_nhds hr.1 hr.2)] with z hz
  rcases z with ⟨a,t⟩
  have hm (x:ℝ) (hx:x∈Ioo l r) (hn:x≠0):a.1<B.slopeAt h x*a.2:=hh (show (a,x)∈S×ˢT from ⟨hz.1,(hi hx).1⟩) ((hi hx).2 hn)
  rcases lt_trichotomy t 0 with he|rfl|he
  · obtain ⟨s,hs,ht⟩:=hd _ _ he (Ioo_subset_Ioo hz.2.1.le hr.2.le) (by simp)
    rw [B.starts h hp] at ht
    exact ⟨_,hm _ ⟨hz.2.1.trans hs.1,hs.2.trans hr.2⟩ hs.2.ne,by linarith only [ht]⟩
  · obtain ⟨s,hs,hs'⟩:=exists_between hr.2
    exact ⟨_,hm _ ⟨hr.1.trans hs,hs'⟩ hs.ne',by simp [B.starts h hp]⟩
  obtain ⟨s,hs,ht⟩:=hd _ _ he (Ioo_subset_Ioo hr.1.le hz.2.2.le) (by simp)
  rw [B.starts h hp] at ht
  exact ⟨_,hm _ ⟨hr.1.trans hs.1,hs.2.trans hz.2.2⟩ hs.1.ne',by linarith only [ht]⟩
end Chambers.Portico
