import PorticoTent261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V W:Plane→Plane} {d:Coeff} {Z:Plane→ℝ} {k:Key}
structure Wing (f d:Coeff) (K:Set Plane) (V:Plane→Plane):Prop where
  smooth:ContDiff ℝ 1 V
  cone:∀p q,(p,q)∈cone f K→0<wedge (force f d V p) q
  knot:∀p∈rim K,vel f p=0→0<wedge p (force f d V p)
lemma positive (hn:p≠0) (hx:x<0):0<wedge p (kick x p):=by
  have ht:=mul_neg_of_neg_of_pos hx (sq_pos hn)
  unfold kick;simp [wedge,perp,Affine.sq] at *;linarith only [ht]
lemma counter (h:Guard f K):∃η< (0:ℝ),∀z∈cone f K,0<wedge (kick η z.1) z.2:=by
  have hc:Continuous (fun x:ℝ×(Plane×Plane)=>wedge (kick x.1 x.2.1) x.2.2):=by unfold wedge kick perp;fun_prop
  have ht:∀ᶠη in 𝓝 (0:ℝ),∀z∈cone f K,0<wedge (kick η z.1) z.2:=
    (compact_cone h).eventually_forall_of_forall_eventually fun z hz=>
      (hc.tendsto (0,z)).eventually_const_lt (by simpa [kick] using cone_pos (p:=z.1) (q:=z.2) h hz)
  exact ((eventually_mem_nhdsWithin (s:=Iio (0:ℝ))).and (ht.filter_mono nhdsWithin_le_nhds)).exists
theorem Current.wing (j:Current f d Z K) (h:Guard f K) (hf:SimpleZeros f) (hg:(zeros f).Finite):∃V,Wing f d K V:=by
  obtain ⟨V,hV,ha⟩:=divide (weighed j.smooth j.poly hg fun p hp hv=>⟨hf p hv,j.valid p hp hv⟩) h.compact_rim
  have he (p) (hp:p∈rim K):∀ᶠq in 𝓝 p,wedge (force f d V q) (vel f q)=flux f d Z q:=
    (eventually_eventually_nhds.mpr (ha p hp)).mono fun _ h=>bridge hV j.smooth h
  obtain ⟨η,hη,hb⟩:=counter h
  obtain ⟨W,hW,hw⟩:=tune j.small (kick η) hf
  have hforce:Continuous (force f d V):=force_cont hV
  have hdr:Continuous (drag f W):=drag_cont hW
  have hn (p) (hp:p∈rim K) (hz:vel f p=0):force f d V p=0 ∧ p∈stop f d Z K:=by
    refine ⟨still hforce.continuousAt hz (hf p hz) ((he p hp).mono fun q h=>h.symm ▸ j.sign q),hp,?_⟩
    rw [←(he p hp).self_of_nhds,hz];simp [wedge]
  let u:=fun z:Plane×Plane=>wedge (force f d V z.1) z.2
  let v:=fun z:Plane×Plane=>wedge (drag f W z.1) z.2
  have hc:Continuous u:=((hforce.comp continuous_fst).fst.mul continuous_snd.snd).sub ((hforce.comp continuous_fst).snd.mul continuous_snd.fst)
  have hd:Continuous v:=((hdr.comp continuous_fst).fst.mul continuous_snd.snd).sub ((hdr.comp continuous_fst).snd.mul continuous_snd.fst)
  obtain ⟨t,ht,hs⟩:=careful (compact_cone h) hc hd (by
    rintro ⟨p,q⟩ hh
    obtain ⟨hp,_,hr,_⟩:=geometry h hh
    have hm:‖vel f p‖*u (p,q)=flux f d Z p:=by
      rw [←(he p hp).self_of_nhds,←wedge_scale₂,←hr]
    constructor
    · by_cases hz:vel f p=0
      · simp [u,(hn p hp hz).1,wedge]
      exact nonneg_of_mul_nonneg_right (hm.symm ▸ j.sign p) (norm_pos_iff.mpr hz)
    intro hu
    have hz:p∈stop f d Z K:=⟨hp,by rw [←hm,hu,mul_zero]⟩
    change 0<wedge (drag f W p) q
    rw [hw p hz];exact hb _ hh)
  let D:=fun p=>V p+t • W p
  have hD (p):force f d D p=force f d V p+t • drag f W p:=by unfold D force;rw [drag_add hV hW];abel
  refine ⟨D,⟨by unfold D;fun_prop,fun p q hh=>?_,fun p hp hz=>?_⟩⟩
  · have hu:=hs (p,q) hh
    rw [hD];simp [u,v,wedge] at hu ⊢;linarith only [hu]
  obtain ⟨hp',hv⟩:=hn p hp hz
  rw [hD,hp',zero_add,wedge_scale₂,hw p hv]
  exact mul_pos ht (positive (h.nonzero hp.1) hη)
def flight (V W:Plane→Plane) (s:ℝ) (p:Plane):=(1-s) • V p+s • W p
def winged (V W:Plane→Plane) (k:Key) (s:ℝ):=warp (flight V W s) k.1
structure Glide (f d:Coeff) (K:Set Plane) (V W:Plane→Plane):Prop where
  lower:Lift f d K V
  upper:Wing f d K W
namespace Glide
variable (h:Glide f d K V W)
include h
lemma smooth (s:ℝ):ContDiff ℝ 1 (flight V W s):=by
  have hv:=h.lower.smooth;have hw:=h.upper.smooth;unfold flight;fun_prop
lemma differential:fderiv ℝ (flight V W t) p=(1-t) • fderiv ℝ V p+t • fderiv ℝ W p:=by
  have hv:=h.lower.smooth.differentiable one_ne_zero p
  have hw:=h.upper.smooth.differentiable one_ne_zero p
  exact ((hv.hasFDerivAt.const_smul (1-t)).fun_add (hw.hasFDerivAt.const_smul t)).fderiv
lemma pressure (ht:t∈Icc (0:ℝ) 1) (hp:(p,q)∈cone f K):0<wedge (force f d (flight V W t) p) q:=by
  have he:=Data.mix_pos (h.lower.cone p q hp) (h.upper.cone p q hp) ht
  have ht:wedge (force f d (flight V W t) p) q=Data.mix (wedge (force f d V p) q) (wedge (force f d W p) q) t:=by
    unfold force drag;rw [h.differential];simp [Data.mix,flight,act,wedge];ring
  rwa [ht]
lemma warp_D (k:Key) (s:ℝ) (p:Plane):DifferentiableAt ℝ (winged V W k s) p:=by
  have hd:=(h.smooth s).differentiable one_ne_zero p
  unfold winged warp;fun_prop
abbrev Patch:=Key×ℝ×Plane
lemma cv:Continuous (fun a:ℝ×Plane=>flight V W a.1 a.2):=by
  have hv:=h.lower.smooth.continuous;have hw:=h.upper.smooth.continuous
  unfold flight;fun_prop
lemma cp:Continuous (fun a:Patch=>winged V W a.1 a.2.1 a.2.2):=by
  have hv:=h.cv.comp (continuous_snd:Continuous (fun a:Patch=>a.2))
  unfold winged warp;fun_prop
lemma cd:Continuous (fun a:Patch=>fderiv ℝ (flight V W a.2.1) a.2.2):=by
  simp_rw [h.differential]
  have hv:=h.lower.smooth.continuous_fderiv one_ne_zero
  have hw:=h.upper.smooth.continuous_fderiv one_ne_zero
  fun_prop
lemma cg:Continuous (fun a:Patch=>guide f (flight V W a.2.1) a.1 a.2.2):=by
  have hu:Continuous (fun a:Patch=>vel (path f a.1) a.2.2):=by unfold path vel hom;fun_prop
  have hv:=h.cv.comp (continuous_snd:Continuous (fun a:Patch=>a.2))
  have hp:Continuous (fun a:Patch=>pull f (flight V W a.2.1) a.1 a.2.2):=by
    have hV:=h.lower.smooth.continuous;have hW:=h.upper.smooth.continuous
    unfold pull vel hom jac act;fun_prop
  exact hp.sub (h.cd.clm_apply hu)
lemma cr:Continuous (fun a:Patch=>fderiv ℝ (winged V W a.1 a.2.1) a.2.2 (-a.2.2)):=by
  have he (a:Patch):fderiv ℝ (winged V W a.1 a.2.1) a.2.2 (-a.2.2)=
    -a.2.2+a.1.1 • fderiv ℝ (flight V W a.2.1) a.2.2 (-a.2.2):=warp_eq ((h.smooth _).differentiable one_ne_zero _)
  simp_rw [he]
  have hr:Continuous (fun a:Patch=> -a.2.2):=by fun_prop
  exact hr.add (continuous_fst.fst.smul (h.cd.clm_apply hr))
end Glide
end Chambers.Portico
