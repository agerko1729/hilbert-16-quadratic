import PorticoTune261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V W:Plane→Plane} {d:Coeff} {Z:Plane→ℝ}
def kick (η:ℝ) (p:Plane):=p-η • perp p
lemma energize (h:Guard f K):∃η> (0:ℝ),∀z∈cone f K,0<wedge (kick η z.1) z.2:=by
  have hc:Continuous (fun x:ℝ×(Plane×Plane)=>wedge (kick x.1 x.2.1) x.2.2):=by unfold wedge kick perp;fun_prop
  have ht:∀ᶠη in 𝓝 (0:ℝ),∀z∈cone f K,0<wedge (kick η z.1) z.2:=
    (compact_cone h).eventually_forall_of_forall_eventually fun z hz=>
      (hc.tendsto (0,z)).eventually_const_lt (by simpa [kick] using cone_pos (p:=z.1) (q:=z.2) h hz)
  exact ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (ht.filter_mono nhdsWithin_le_nhds)).exists
lemma reverse (hn:p≠0) (hx:0<x):wedge p (kick x p)<0:=by
  have ht:=mul_pos hx (sq_pos hn)
  unfold kick; simp [wedge,perp,Affine.sq] at *;linarith only [ht]
lemma careful {S:Set (Plane×Plane)} (hS:IsCompact S) {u v:Plane×Plane→ℝ} (hu:Continuous u) (hv:Continuous v)
    (hs:∀z∈S,0≤u z ∧ (u z=0→0<v z)):∃η> (0:ℝ),∀z∈S,0<u z+η*v z:=by
  have hc:Continuous (fun z:ℝ×(Plane×Plane)=>u z.2+z.1*v z.2):=by fun_prop
  have ht:∀ᶠη in 𝓝 (0:ℝ),∀z∈S,0<η→0≤u z→0<u z+η*v z:=by
    apply hS.eventually_forall_of_forall_eventually
    intro z hz
    rcases (hs z hz).1.eq_or_lt with he|he
    · filter_upwards [((hv.comp continuous_snd).tendsto ((0:ℝ),z)).eventually_const_lt ((hs z hz).2 he.symm)] with q hq ha hb
      exact add_pos_of_nonneg_of_pos hb (mul_pos ha hq)
    exact ((hc.tendsto (0,z)).eventually_const_lt (by simpa using he)).mono fun _ h _ _=>h
  obtain ⟨η,hh,hq⟩:=((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hh,fun z hz=>hq z hz hh (hs z hz).1⟩
def stop (f d:Coeff) (Z:Plane→ℝ) (K:Set Plane):={p∈rim K|flux f d Z p=0}
structure Current (f d:Coeff) (Z:Plane→ℝ) (K:Set Plane):Prop where
  poly:Factor Z
  smooth:ContDiff ℝ 1 Z
  sign:∀p,0≤flux f d Z p
  small:(stop f d Z K).Finite
  valid:∀p∈rim K,vel f p=0→Z p=0
theorem Current.lift (j:Current f d Z K) (h:Guard f K) (hf:SimpleZeros f) (hg:(zeros f).Finite):∃V,Lift f d K V:=by
  obtain ⟨V,hV,ha⟩:=divide (weighed j.smooth j.poly hg fun p hp hv=>⟨hf p hv,j.valid p hp hv⟩) h.compact_rim
  have he (p) (hp:p∈rim K):∀ᶠq in 𝓝 p,wedge (force f d V q) (vel f q)=flux f d Z q:=
    (eventually_eventually_nhds.mpr (ha p hp)).mono fun _ h=>bridge hV j.smooth h
  obtain ⟨η,hη,hb⟩:=energize h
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
  exact mul_neg_of_pos_of_neg ht (reverse (h.nonzero hp.1) hη)
end Chambers.Portico
