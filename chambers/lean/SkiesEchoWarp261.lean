import SkiesEchoFlux261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel Lift
open Jet.Patch (line)
def rad (C:ℝ):=ZU C
def zone (C d:ℝ):Set Plane:={q | 0<1+C*q.2 ∧ (rad C q).1<d}
def warp (p:ℝ) (x:Box) (e l:ℝ) (u:Plane):Plane:=(top p x u.1 l,run p x e u.1 u.2 l)
variable {p C e l z u h j n s t d:ℝ} {x y:Box} {P:ℝ→Plane} {q:Plane}
theorem warp_c (hg:G x q.1≠0):ContinuousAt (warp p x e l) q:=by
  have hx:ContinuousAt (φ p x) q.1:=(Dφ hg).continuousAt
  have he:=(aux hg).1.continuousAt
  unfold warp top run ψ χ Wave.d;fun_prop
theorem warp0 (p:ℝ) (x:Box) (e l:ℝ):warp p x e l 0=0:=by ext <;>simp [warp,top,run,ψ,φ,J]
theorem wall_open (C d:ℝ):IsOpen (zone C d):=by
  refine isOpen_iff_mem_nhds.mpr fun q hq=>?_
  have hc:Continuous (fun q:Plane=>1+C*q.2):=by fun_prop
  have ht:ContinuousAt (rad C) q:=wall hq.1
  exact ((hc.tendsto q).eventually (lt_mem_nhds hq.1)).and (ht.fst.eventually_lt_const hq.2)
theorem wall0 (hd:0<d):0∈zone C d:=by simpa [zone,rad,encode_zero] using hd
theorem out_c (hc:0<C) (hz:0<1+C*q.2) (hg:G x (rad C q).1≠0) (ht:0<1+top p x (rad C q).1 l):
    ContinuousAt (out p C x e l) q:=by
  have hr:ContinuousAt (rad C) q:=wall hz
  exact (chart_c (q:=warp p x e l (rad C q)) hc ht).comp (f:=warp p x e l ∘ rad C) (x:=q) ((warp_c hg).comp hr)
theorem out0 (p C:ℝ) (x:Box) (e l:ℝ):out p C x e l 0=0:=by
  change xy C (warp p x e l (rad C 0)).1 (warp p x e l (rad C 0)).2=0
  rw [rad,encode_zero,warp0];exact decode_zero _
theorem gate (hc:0<C) (hy:Base p y) (hz:0<1+C*q.2) (hb:(rad C q).1<b y) (hq:q≠0)
    (hh:spin (g p C y s) q≤0):q.2≠0 ∧ (vel (g p C y s) q).2≠0:=by
  have hv:flipY q≠0:=fun he=>hq (by rw [←flipY_twice q,he,flipY_zero])
  have hn:spin (Sct.reverse (g p C y s)) (flipY q)=spin (g p C y s) q:=by
    unfold spin;rw [counter];unfold wedge flipY;dsimp;ring
  obtain ⟨ha,hb⟩:=Wave.gate hc hy (q:=flipY q) (by rwa [flipY_twice]) (by rwa [Wave.rad,comp_apply,flipY_twice]) hv (hn.trans_le hh)
  rw [counter] at hb
  exact ⟨neg_ne_zero.mp ha,neg_ne_zero.mp (neg_ne_zero.mp hb)⟩
end Chambers.Skies.Median.Coast.Wave.Echo