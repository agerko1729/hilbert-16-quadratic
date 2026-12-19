import CorkClean261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
variable {a:Sheet} {z:ℝ}
theorem Ok.cont (h:Ok a z):ContinuousAt (step a) z:=by
  have hg:ContinuousAt (run a) z:=by unfold run front gap rN;fun_prop (disch:=exact h.fp.ne')
  have ht:ContinuousAt (tiltS a) z:=by unfold tiltS gap;fun_prop (disch:=exact h.gp.ne')
  have hb:ContinuousAt (fun z=>(kit a z).B) z:=by
    change ContinuousAt (fun z=>(sep a z+heightX a z*tiltS a z)/run a z) z
    unfold sep heightX;fun_prop (disch:=exact h.jp.ne')
  have hc:ContinuousAt (fun z=>(kit a z).C) z:=by
    change ContinuousAt (fun z=>heightX a z/run a z) z;unfold heightX;fun_prop (disch:=exact h.jp.ne')
  have hu (x:ℝ) (hx:0<1+z*x):ContinuousAt (fun z=>(kit a z).shell x) z:=by
    change ContinuousAt (fun z=>(tiltS a z+x/(1+z*x))*(kit a z).C/(kit a z).B) z
    fun_prop (disch:=first | exact h.bp.ne' | exact hx.ne')
  have hd:ContinuousAt (fun z=>(kit a z).L a) z:=by
    change ContinuousAt (fun z=>n a/((1+z*m a)*(kit a z).B)) z
    fun_prop (disch:=exact (mul_pos h.transfer h.bp).ne')
  have hq:ContinuousAt (fun z=>(kit a z).Q a (rad a)) z:=by
    change ContinuousAt (fun z=>a.q*(1+z*a.u)*(1+z*m a)/(run a z*(1+z*rad a))) z
    fun_prop (disch:=exact (mul_pos h.jp h.rp).ne')
  have hi:=hu _ h.west;have hk:=hu _ h.transfer
  unfold step Tool.view make neg posi discr
  fun_prop
theorem grow (h:a.Side) (x:ℝ):∃ z,Ok a z ∧ 0<z ∧ x<turnS a z:=by
  let t:=duration a
  have ht:0<t:=dur h
  have hf:front a t=0:=by unfold front t duration;field_simp [h.un.ne];ring
  have hr:0<rN a t:=add_pos one_pos (mul_pos ht (one_pos.trans (proto h)))
  have hc:Continuous (fun z=>rN a z*z-front a z*(x*rN a z+z*a.q)):=by unfold rN front;fun_prop
  have hv:0<rN a t*t-front a t*(x*rN a t+t*a.q):=by rw [hf,zero_mul,sub_zero];exact mul_pos hr ht
  obtain ⟨z,hz,hv⟩:=((show ∀ᶠ z in 𝓝[<] t,z∈Ioo 0 t from Ioo_mem_nhdsLT ht).and
    ((hc.continuousAt.eventually_const_lt hv).filter_mono nhdsWithin_le_nhds)).exists
  have hu:Ok a z:=⟨h,hz.1.le,hz.2⟩
  refine ⟨z,hu,hz.1,?_⟩
  apply (mul_lt_mul_iff_of_pos_right (mul_pos hu.fp hu.rp)).mp
  have he:turnS a z*(front a z*rN a z)=rN a z*z-front a z*z*a.q:=by
    unfold turnS;field_simp [hu.fp.ne',hu.rp.ne']
  rw [he];linarith only [hv]
theorem fin (h:a.Side) (ht:0<tr (a.F 0) (loc a)):∃ z,Ok a z ∧ 0<z ∧ Bow.stableNode (step a z):=by
  have hA:=mul_pos (sub_pos.mpr ((h.un.trans one_pos).trans (proto h))) ((bound h).2.2.trans (sub_pos.mp (limit h)))
  obtain ⟨z,hu,hz,hp⟩:=grow h ((4*det (a.F 0) (loc a)+1)/((rad a-a.u)*height a))
  refine ⟨z,hu,hz,(Bow.node hu.law.inside).mpr ⟨water hu.law.inside (hu.rate ht),?_⟩⟩
  rw [div_lt_iff₀ hA] at hp
  let v:=(kit a z).speed*tr ((step a z).F 0) (loc (step a z))
  have hv:4*det (a.F 0) (loc a)+1<v:=by unfold v;rw [hu.numeric.1];linarith only [hp,ht]
  have hh:4*det (a.F 0) (loc a)<v^2:=by linarith only [sq_nonneg (v-1/2),hv]
  unfold v at hh;rw [←hu.numeric.2,mul_pow] at hh
  apply (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hu.law.fast)).mp
  change _*(4*det ((step a z).F 0) (loc (step a z)))<_*tr ((step a z).F 0) (loc (step a z))^2
  linarith only [hh]
end Sheet.Bowing
end Chambers.Sct.Inlet
