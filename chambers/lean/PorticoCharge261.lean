import PorticoFrost261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V W:Plane→Plane} {d:Coeff} {Z:Plane→ℝ}
structure Charge (f d:Coeff) (Z:Plane→ℝ) (K:Set Plane):Prop where
  poly:Factor Z
  smooth:ContDiff ℝ 1 Z
  sign:∀p∈rim K,∀ᶠq in 𝓝 p,0≤flux f d Z q
  small:(stop f d Z K).Finite
  valid:∀p∈rim K,vel f p=0→Z p=0
theorem Charge.lift (j:Charge f d Z K) (h:Guard f K) (hf:SimpleZeros f) (hg:(zeros f).Finite):∃V,Lift f d K V:=by
  obtain ⟨V,hV,ha⟩:=divide (weighed j.smooth j.poly hg fun p hp hv=>⟨hf p hv,j.valid p hp hv⟩) h.compact_rim
  have he (p) (hp:p∈rim K):∀ᶠq in 𝓝 p,wedge (force f d V q) (vel f q)=flux f d Z q:=
    (eventually_eventually_nhds.mpr (ha p hp)).mono fun _ h=>bridge hV j.smooth h
  obtain ⟨η,hη,hb⟩:=energize h
  obtain ⟨W,hW,hw⟩:=tune j.small (kick η) hf
  have hforce:Continuous (force f d V):=force_cont hV
  have hdr:Continuous (drag f W):=drag_cont hW
  have hn (p) (hp:p∈rim K) (hz:vel f p=0):force f d V p=0 ∧ p∈stop f d Z K:=by
    refine ⟨still hforce.continuousAt hz (hf p hz) (((he p hp).and (j.sign p hp)).mono fun q h=>h.1.symm ▸ h.2),hp,?_⟩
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
      exact nonneg_of_mul_nonneg_right (hm.symm ▸ (j.sign p hp).self_of_nhds) (norm_pos_iff.mpr hz)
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
theorem Charge.wing (j:Charge f d Z K) (h:Guard f K) (hf:SimpleZeros f) (hg:(zeros f).Finite):∃V,Wing f d K V:=by
  obtain ⟨V,hV,ha⟩:=divide (weighed j.smooth j.poly hg fun p hp hv=>⟨hf p hv,j.valid p hp hv⟩) h.compact_rim
  have he (p) (hp:p∈rim K):∀ᶠq in 𝓝 p,wedge (force f d V q) (vel f q)=flux f d Z q:=
    (eventually_eventually_nhds.mpr (ha p hp)).mono fun _ h=>bridge hV j.smooth h
  obtain ⟨η,hη,hb⟩:=counter h
  obtain ⟨W,hW,hw⟩:=tune j.small (kick η) hf
  have hforce:Continuous (force f d V):=force_cont hV
  have hdr:Continuous (drag f W):=drag_cont hW
  have hn (p) (hp:p∈rim K) (hz:vel f p=0):force f d V p=0 ∧ p∈stop f d Z K:=by
    refine ⟨still hforce.continuousAt hz (hf p hz) (((he p hp).and (j.sign p hp)).mono fun q h=>h.1.symm ▸ h.2),hp,?_⟩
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
      exact nonneg_of_mul_nonneg_right (hm.symm ▸ (j.sign p hp).self_of_nhds) (norm_pos_iff.mpr hz)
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

theorem Charge.obstacle (h:Charge f d Z K) (e:Guard f K) (hr:Corners.Room f 0) (hp:p∈rim K) (hz:vel f p=0):
    ∀ᶠk in 𝓝 ((0,d):Key),0<k.1→¬Alone (path f k):=by
  have hf:=Zeros.finite (leading_of_good_infinity hr.inf) hr.simple
  obtain ⟨R,hR⟩:=e.compact_inner.isBounded.subset_ball (0:Plane)
  obtain ⟨V,hV⟩:=h.lift e hr.simple hf
  obtain ⟨W,hW⟩:=h.wing e hr.simple hf
  let H:Glide f d K V W:=⟨hV,hW⟩
  filter_upwards [H.mount e hf hR,hV.raised e hR hf,hW.trip e hR hp hz] with k hm hv hw ht ha
  have hc:Continuous (uncurry (winged V W k)):=H.cp.comp (continuous_const.prodMk continuous_id)
  have h₀:winged V W k 0=warp V k.1:=by unfold winged;rw [show flight V W 0=V by funext p;simp [flight]]
  have h₁:winged V W k 1=warp W k.1:=by unfold winged;rw [show flight V W 1=W by funext p;simp [flight]]
  have hs:Radial (path f k) K (winged V W k 0) R:=by rw [h₀];exact (hv ht ha.room.zero).spin
  have hh:=ha.thread hc (hm ht) hs 1 ⟨zero_le_one,le_rfl⟩
  rw [h₁] at hh;exact hw ht hh
lemma Draft.charge (h:Draft g d) (e:Guard g K) (hr:Corners.Room g 0) (hc:Charge g d Z K) (hp:p∈rim K):vel g p≠0:=by
  intro he
  obtain ⟨_,⟨hs,hg⟩,hn⟩:=(h.and_eventually (hc.obstacle e hr hp he)).exists
  exact hn hs hg

end Chambers.Portico
