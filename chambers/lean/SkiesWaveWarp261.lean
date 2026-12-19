import SkiesWaveFlux261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
def rad (C:ℝ):=ZU C ∘ flipY
def zone (C d:ℝ):Set Plane:={q | 0<1+C*(flipY q).2 ∧ (rad C q).1<d}
def warp (p:ℝ) (x:Box) (e l:ℝ) (u:Plane):Plane:=(top p x u.1 l,run p x e u.1 u.2 l)
variable {p C e l z u h j n s t d:ℝ} {x y:Box} {P:ℝ→Plane} {q:Plane}
theorem wall (hz:0<1+C*q.2):ContinuousAt (ZU C) q:=by
  have hv:ContinuousAt (Z C) q:=by unfold Z;fun_prop (disch:=positivity)
  unfold ZU speed;fun_prop
theorem chart_c (hc:0<C) (hz:0<1+q.1):ContinuousAt (fun q:Plane=>xy C q.1 q.2) q:=by
  unfold xy;fun_prop (disch:=positivity)
theorem warp_c (hg:G x q.1≠0):ContinuousAt (warp p x e l) q:=by
  have hx:ContinuousAt (φ p x) q.1:=(Dφ hg).continuousAt
  unfold warp top run ψ χ Wave.d;fun_prop
theorem warp0 (p:ℝ) (x:Box) (e l:ℝ):warp p x e l 0=0:=by ext <;>simp [warp,top,run,ψ,φ]
theorem wall_open (C d:ℝ):IsOpen (zone C d):=by
  refine isOpen_iff_mem_nhds.mpr fun q hq=>?_
  have hc:Continuous (fun q:Plane=>1+C*(flipY q).2):=by unfold flipY;fun_prop
  have ht:ContinuousAt (rad C) q:=(wall hq.1).comp (by unfold flipY;fun_prop)
  exact ((hc.tendsto q).eventually (lt_mem_nhds hq.1)).and (ht.fst.eventually_lt_const hq.2)
theorem wall0 (hd:0<d):0∈zone C d:=by simpa [zone,rad,encode_zero,flipY_zero] using hd
theorem out_c (hc:0<C) (hz:0<1+C*(flipY q).2) (hg:G x (rad C q).1≠0) (ht:0<1+top p x (rad C q).1 l):
    ContinuousAt (out p C x e l) q:=by
  have hr:ContinuousAt (rad C) q:=(wall hz).comp (by unfold flipY;fun_prop)
  exact (chart_c (q:=warp p x e l (rad C q)) hc ht).comp (f:=warp p x e l ∘ rad C) (x:=q) ((warp_c hg).comp hr)
theorem out0 (p C:ℝ) (x:Box) (e l:ℝ):out p C x e l 0=0:=by
  change xy C (warp p x e l (rad C 0)).1 (warp p x e l (rad C 0)).2=0
  rw [rad,comp_apply,flipY_zero,encode_zero,warp0];exact decode_zero _
theorem gate (hc:0<C) (hy:Base p y) (hz:0<1+C*(flipY q).2) (hb:(rad C q).1<b y) (hq:q≠0)
    (hh:spin (Sct.reverse (g p C y s)) q≤0):q.2≠0 ∧ (vel (Sct.reverse (g p C y s)) q).2≠0:=by
  let z:=(rad C q).1
  let u:=(rad C q).2
  have ht:0<1+z:=xpos hz
  have he:q=flipY (xy C z u):=by
    rw [show xy C z u=flipY q from decode hc hz,flipY_twice]
  unfold spin at hh
  rw [he,counter,formula hy hc ht] at hh ⊢
  have hv:z≠0:=by
    intro hv
    have hu:u≠0:=fun hu=>hq (by rw [he,hv,hu,decode_zero,flipY_zero])
    rw [hv] at hh
    simp only [flow,xy,flipY,wedge,Prod.fst_neg,Prod.snd_neg,neg_neg,neg_zero,add_zero,
      one_pow,div_one,sub_zero,zero_div,zero_mul] at hh
    exact (show 0<C*u*u from by rw [mul_assoc];exact mul_pos hc (mul_self_pos.mpr hu)).not_ge hh
  have hu:u≠0:=by
    intro he
    have he':0<G y z:=degree hy (by linarith only [ht]) hb
    rw [he] at hh
    have ha:0<C*k p*z^2*G y z/(1+z)^3:=by have:=hy.kp;positivity
    apply ha.not_ge
    convert hh using 1
    unfold xy flow W f wedge flipY;dsimp;field_simp;ring
  constructor
  · exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hv) (mul_pos hc ht).ne')
  exact neg_ne_zero.mpr (neg_ne_zero.mpr (div_ne_zero hu (pow_ne_zero 2 ht.ne')))
end Chambers.Skies.Median.Coast.Wave