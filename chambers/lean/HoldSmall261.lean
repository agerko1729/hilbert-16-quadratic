import HoldFlow261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
variable {f:Coeff} {K:Set Plane} {p:Plane}
theorem Guard.tangent (h:Guard f K) (hp:p∈rim K): ∃z:ℝ→Plane,z 0=p ∧
    HasDerivAt z (vel f (z 0)) 0 ∧ ∀t,z t∈rim K := by
  by_cases he:vel f p=0
  · exact ⟨fun _=>p,rfl,by rw [he];exact hasDerivAt_const _ _,fun _=>hp⟩
  obtain ⟨z,hz,hw,he,hK⟩:=h.rim_through hp he
  let q:=fun t:ℝ=>(z 0).2⁻¹*t
  have hq:q 0=0:=mul_zero _
  have hd:HasDerivAt q (z 0).2⁻¹ 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul (z 0).2⁻¹
  refine ⟨fun t=>affine (z (q t)),by simp [hq,he],?_,fun _=>hK _⟩
  have hh:=hz.affine_rate (t:=q 0) (by rw [hq];exact hw.ne')
  have hk:=hh.scomp 0 hd
  rw [hq,smul_smul,inv_mul_cancel₀ hw.ne',one_smul] at hk
  exact hk.congr_deriv (by simp [hq])
end Chambers.Wheel
namespace Chambers.Sct.Rich.Energy
open Wheel
variable {P:Base} {K:Set Plane}
theorem contJoint : Continuous (fun u:Base×Plane=>J u.1 u.2):=by
  unfold J T V W H a b c A C Base.first SecWeak.ell Base.h Base.d Base.a Base.b;fun_prop
theorem short : ∀ᶠ u:Base×Plane in 𝓝 (P,0),‖u.2‖^2≤2*J u.1 u.2:=by
  let F:=fun u:Base×Plane=>1+a u.1*u.2.1+W u.1*u.2.1^2+H u.1*u.2.1*u.2.2
  let G:=fun u:Base×Plane=>1+b u.1*u.2.1+c u.1*u.2.2+T u.1*u.2.1*u.2.2+V u.1*u.2.2^2
  have hf:Continuous F:=by unfold F W H a b A Base.first SecWeak.ell Base.h Base.d Base.a Base.b;fun_prop
  have hg:Continuous G:=by unfold G T V H b c A C Base.first SecWeak.ell Base.h Base.d Base.a Base.b;fun_prop
  have hv:(1/2:ℝ)<F (P,0):=by norm_num [F]
  have hw:(1/2:ℝ)<G (P,0):=by norm_num [G]
  filter_upwards [hf.continuousAt.eventually_const_lt hv,hg.continuousAt.eventually_const_lt hw] with u hv hw
  have he:J u.1 u.2=u.2.1^2*F u+u.2.2^2*G u:=by unfold J F G;dsimp;ring
  have hh:=mul_le_mul_of_nonneg_left hv.le (sq_nonneg u.2.1)
  have hk:=mul_le_mul_of_nonneg_left hw.le (sq_nonneg u.2.2)
  rw [he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |u.2.1| |u.2.2| with hn|hn
  · rw [max_eq_right hn,sq_abs];linarith only [hh,hk,sq_nonneg u.2.1]
  rw [max_eq_left hn,sq_abs];linarith only [hh,hk,sq_nonneg u.2.2]
set_option maxHeartbeats 950000 in
theorem safeRim (h:P.first<0) : ∀ᶠ u:Base×Plane in 𝓝 (P,0),∀K,Guard u.1.W K → u.2∉rim K := by
  have hp:=(still P h).and (short (P:=P))
  rw [nhds_prod_eq] at hp
  obtain ⟨H,hH,B,hB,hh⟩:=eventually_prod_iff.mp hp
  obtain ⟨δ,hδ,hs⟩:=Metric.mem_nhds_iff.mp hB
  let d:=δ/2
  have hd:0<d:=half_pos hδ
  have hd':d<δ:=half_lt_self hδ
  have ha:J P 0<d^2/2:=by simp [J];positivity
  have hj: ‖(0:Plane)‖<d:=by simpa
  filter_upwards [(continuous_fst.tendsto (P,(0:Plane))).eventually hH,contJoint.continuousAt.eventually_lt_const ha,
    ((continuous_snd.norm:Continuous (fun z:Base×Plane=>‖z.2‖)).continuousAt (x:=(P,0))).eventually_lt_const hj]
      with u h₁ h₂ h₃ K hK hx
  let S:=rim K ∩ {x:Plane|‖x‖≤d}
  have hS:IsCompact S:=hK.compact_rim.inter_right (isClosed_le continuous_norm continuous_const)
  have hu:u.2∈S:=⟨hx,h₃.le⟩
  have hc:Continuous (J u.1):=contJoint.comp (continuous_const.prodMk continuous_id)
  obtain ⟨p,hp,hm⟩:=hS.exists_isMinOn ⟨_,hu⟩ hc.continuousOn
  have hh:=hh h₁ (hs (show p∈Metric.ball 0 δ by rw [Metric.mem_ball,dist_zero_right];exact hp.2.trans_lt hd'))
  have hn:‖p‖<d:=by
    have he:=hm hu
    change J u.1 p≤J u.1 u.2 at he
    nlinarith only [show ‖p‖^2≤2*J u.1 p from hh.2,h₂,he,hd,norm_nonneg p]
  obtain ⟨z,hz,hv,hz'⟩:=hK.tangent hp.1
  have hmin:IsLocalMin (fun t=>J u.1 (z t)) 0:=by
    filter_upwards [hv.continuousAt.norm.eventually_lt_const (hz.symm ▸ hn)] with t ht
    rw [hz]
    exact hm ⟨hz' t,ht.le⟩
  have hj:=(step u.1 hv)
  have he:=hmin.hasDerivAt_eq_zero hj
  rw [hz] at he
  exact (hh.1 (hK.nonzero hp.1.1)).ne he
end Chambers.Sct.Rich.Energy