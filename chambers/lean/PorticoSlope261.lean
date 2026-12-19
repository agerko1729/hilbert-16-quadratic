import PorticoTangent261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {B:Face}
def Bound (f:Coeff) (K:Set Plane) (p v:Plane):=0<wedge p v ∧ ∀w,(p,w)∈cone f K →0<wedge w v
lemma rise (h:0<wedge B.e v):0<B.Y v:=by
  have hd:=mul_pos B.posN h
  rw [←act_wedge,←B.mid,B.point_frame] at hd
  simpa only [Face.Y,wedge,one_mul,mul_zero,zero_mul,sub_zero] using hd
lemma project (h:Guard f K) (hp:B.e∈rim K) (hv:Bound f K B.e v):∃a,B.X v<a*B.Y v ∧
    ∀ᶠx in 𝓝 (0:ℝ),0<Wheel.spin f (B.boundary h x)→a<B.slopeAt h x:=by
  let u:=B.X v/B.Y v
  have hy:=rise hv.1
  have hc:Continuous (fun z:(ℝ×ℝ)×(Plane×Plane)=>
      B.radius h z.1.2*B.X z.2.2-z.1.1*(B.Y z.2.2-z.1.2*B.X z.2.2)):=by
    have hh:=B.continuous_radius h;unfold Face.X Face.Y act;fun_prop
  have hh:Continuous (fun z:(ℝ×ℝ)×(Plane×Plane)=>B.boundary h z.1.2):=(B.continuous_boundary h).comp continuous_fst.snd
  have h₀:B.boundary h 0=B.e:=by rw [Face.boundary,B.starts h hp,B.mid]
  have hm:∀ᶠs:ℝ×ℝ in 𝓝 (u,0),∀z∈cone f K,B.boundary h s.2=z.1 →
      0<B.radius h s.2*B.X z.2-s.1*(B.Y z.2-s.2*B.X z.2):=by
    apply (compact_cone h).eventually_forall_of_forall_eventually
    rintro ⟨p,q⟩ ha
    by_cases hn:B.e=p
    swap
    · filter_upwards [((isOpen_ne_fun hh continuous_snd.fst).mem_nhds (x:=((u,0),p,q)) (by simpa [h₀] using hn))] with w hw he
      exact (hw he).elim
    subst p
    have hd:=mul_pos B.posN (hv.2 q ha)
    rw [←act_wedge] at hd
    change 0<B.X q*B.Y v-B.Y q*B.X v at hd
    have hu:0<B.radius h 0*B.X q-u*(B.Y q-0*B.X q):=by
      rw [B.starts h hp,one_mul,zero_mul,sub_zero,sub_pos];unfold u;rw [div_mul_eq_mul_div,div_lt_iff₀ hy];linarith
    exact ((hc.tendsto ((u,0),B.e,q)).eventually_const_lt hu).mono fun _ h _=>h
  obtain ⟨S,hS,T,hT,he⟩:=mem_nhds_prod_iff.mp hm
  obtain ⟨a,ha,ha'⟩:= ((show ∀ᶠa in 𝓝[>] u,a∈S from nhdsWithin_le_nhds hS).and eventually_mem_nhdsWithin).exists
  refine ⟨a,(div_lt_iff₀ hy).mp ha',?_⟩
  filter_upwards [hT] with x hx hs
  let p:=B.boundary h x
  have hn:vel f p≠0:=spin_move hs
  have hq:=he (show (a,x)∈S ×ˢ T from ⟨ha,hx⟩) _ (actual (B.mem h x) hn) rfl
  let r:=B.radius h x
  have hw:0<r*B.X (vel f p)-a*(B.Y (vel f p)-x*B.X (vel f p)):=by
    have hk:=mul_pos (norm_pos_iff.mpr hn) hq
    change 0<‖vel f p‖*(r*B.X (ray (vel f p))-a*(B.Y (ray (vel f p))-x*B.X (ray (vel f p)))) at hk
    rw [←recovered hn];unfold Face.X Face.Y;rw [act_scale]
    change 0<r*(‖vel f p‖*B.X (ray (vel f p)))-a*(‖vel f p‖*B.Y (ray (vel f p))-x*(‖vel f p‖*B.X (ray (vel f p))))
    linarith only [hk]
  have hd:0<B.angular f r x:=B.positive h.toRotor _ _ hs
  apply (lt_div_iff₀ hd).mpr
  apply lt_of_mul_lt_mul_left _ (B.pos h x).le
  unfold Face.X Face.Y at hw
  rw [←B.speed,show p=B.point x r from rfl,B.point_frame,Polar.polar (B.base h.toRotor)] at hw
  change r*(a*B.angular f r x)<r*(r*B.growth f r x)
  unfold Face.angular Face.growth Polar.rate Polar.K Polar.H
  nlinarith only [hw]
end Chambers.Portico
