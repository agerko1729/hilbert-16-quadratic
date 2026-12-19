import SkiesCoastToe261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Run
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq cQ cP)
variable {w:Data} (g:Arc w) {f:Coeff} (v:Run f) (h:Wind w f) {t s:ℝ}
include h
theorem persists (hh:∀ᶠ s in 𝓝[<] t,v.a s∈g.cup):v.a t∈g.cup:=by
  have hs:Tendsto v.a (𝓝[<] t) (𝓝 (v.a t)):=(v.cont.tendsto t).mono_left nhdsWithin_le_nhds
  have hu:=isClosed_closure.mem_of_tendsto hs (hh.mono fun _ hx=>subset_closure hx)
  by_contra hn
  rcases g.border hu hn with he|⟨b,ha,he⟩
  · exact cannot_toe g v h he hh
  have hb:0<σ b*Q (v.a t):=he.symm ▸ g.face b ha
  have hd:g.D b (v.a t)=0:=by
    rw [he];simp [Arc.D,Arc.rim]
  have ht:=dgap g v h b ha
  rw [hd,mul_zero,zero_add] at ht
  obtain ⟨s,hs,hh⟩:=((before ht (mul_pos (v.pos t) (mul_pos h.pos hb)) hd).and hh).exists
  exact (hh.2 b).not_gt hs
theorem holds (hs:v.a s∈g.cup) (ht:s≤t):v.a t∈g.cup:=by
  by_contra he
  let S:=Icc s t∩v.a ⁻¹' g.cupᶜ
  have hc:IsCompact S:=isCompact_Icc.inter_right (g.copen.isClosed_compl.preimage v.cont)
  obtain ⟨u,hu,hm⟩:=hc.exists_isMinOn ⟨t,⟨ht,le_rfl⟩,he⟩ continuous_id.continuousOn
  have hh:s<u:=hu.1.1.lt_of_ne (fun e=>hu.2 (e ▸ hs))
  apply hu.2
  apply persists g v h
  filter_upwards [Ioo_mem_nhdsLT hh] with r hr
  exact by_contra (fun he=>hr.2.not_ge (hm ⟨⟨hr.1.le,hr.2.le.trans hu.1.2⟩,he⟩))
theorem period {T:ℝ} (hT:0<T) (ha:Periodic v.a T) (hb:∃t,g.floorY<(v.a t).2):
    range v.a⊆g.cup:=by
  let y:=fun t=>(v.a t).2
  obtain ⟨u,_,hu⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) v.cont.snd.continuousOn
  have hm (s:ℝ):y s≤y u:=by
    obtain ⟨r,hr,he⟩:=ha.exists_mem_Ioc hT s 0
    rw [zero_add] at hr
    unfold y;rw [he];exact hu ⟨hr.1.le,hr.2⟩
  have hd:IsLocalMax y u:=.of_forall hm
  have he:=hd.hasDerivAt_eq_zero (v.dy h u)
  have hn:σ h.dir≠0:=by cases h.dir <;>norm_num [σ]
  have hs:Q (v.a u)=0:=(mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (v.pos _).ne')).resolve_left hn
  obtain ⟨t,ht⟩:=hb
  have hg:=g.null_in (ht.trans_le (hm t)) hs
  rintro x ⟨s,rfl⟩
  obtain ⟨r,hr,he⟩:=ha.exists_mem_Ioc hT s u
  rw [he];exact holds g v h hg hr.1.le
end Chambers.Skies.Median.Coast.Run