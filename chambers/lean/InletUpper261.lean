import InletSheet261

/-! A return on a split shear line implies a double interval.
    This uses expansion only on the side containing the mark. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
def Upper:Set Space:={z|0≤z.1.2+z.2}
theorem upper_closed:IsClosed Upper:=isClosed_le continuous_const (continuous_fst.snd.add continuous_snd)
theorem upper_up (p:Plane):Lift.up p∈Upper ↔ 0≤1+p.2:=by
  have he:(Lift.up p).1.2+(Lift.up p).2=(Lift.speed p)⁻¹*(1+p.2):=by simp [Lift.spec];ring
  rw [Upper,mem_ofPred_eq,he,mul_nonneg_iff_of_pos_left (inv_pos.mpr (Lift.speed_pos p))]
namespace Valid
variable (h:a.Valid)
include h
theorem fits (t:ℝ):h.route.Fits Upper t:=by
  rintro x K hk _ ⟨p,hp,rfl⟩
  exact (upper_up p).mpr (a.high hk.periodic hk.pole p hp).le
theorem expands {S:Set Space} (hp:∀ p,vel (a.F t) p=0 → det (a.F t) p<0 →
    Lift.up p∈S → 0<tr (a.F t) p):Limit.Inlet.Expands (a.F t) S:=by
  refine ⟨by rw [(h.range t).sector.infty.2.2];norm_num,?_⟩
  intro z hm hz hw
  have he:=finite_zero hw.ne' hz.2.1
  have hd:=(hz.2.2.resolve_right (fun hh=>hw.ne' hh.1)).2
  have hv:radial (a.F t) z=0:=by
    have hx:=congrArg Prod.snd hz.2.1
    exact neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hw.ne')
  rw [Return.divS_affine _ hw.ne',hv,mul_zero,sub_zero]
  exact mul_pos hw (hp (affine z) he.2 hd (by rwa [Lift.up_affine hz.1 hw]))
theorem outer_rate (hw:a.w<1) (ht:0≤t) (hx:x∈a.poles) (hh:0<x) (he:x≠1):
    0<tr (a.F t) (point x):=by
  have hb (y z:ℝ) (hy:y<1) (hz:z<1) (he:a.u+a.v+a.w=x+y+z):0<(1+2*a.q)*x+a.B:=by
    unfold B
    linarith only [mul_pos h.1.1 (sub_pos.mpr hy),mul_pos h.1.1 (sub_pos.mpr hz),
      mul_pos h.1.1 hh,h.1.2,hh,congrArg (fun r=>a.q*r) he]
  simp only [poles,mem_insert_iff,mem_singleton_iff] at hx
  have ha:=h.sorted.2.2.trans hw
  have hv:=h.sorted.2.1.trans hw
  have hξ:x<1 ∧ 0<(1+2*a.q)*x+a.B:=by
    rcases hx.resolve_left he with rfl|rfl|rfl
    · exact ⟨ha,hb _ _ hv hw rfl⟩
    · exact ⟨hv,hb _ _ ha hw (by ring)⟩
    exact ⟨hw,hb _ _ ha hv (by ring)⟩
  apply pos_of_mul_pos_left _ hh.le
  rw [a.tr_point _ hh.ne']
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hξ.1) hξ.2) ht
theorem road (hw:a.w<1) (ht:0≤t):Limit.Inlet.Expands (a.F t) Upper:=by
  apply h.expands
  intro p he hd hp
  have hr:=h.root he
  obtain ⟨hn,hu⟩:=a.read he
  have hw':0<1-p.1:=by
    have hv:=a.transverse t p
    rw [he,Prod.snd_zero] at hv
    exact pos_of_mul_pos_left (by linarith only [hv]) ((upper_up p).mp hp)
  have hne:1-p.1≠1:=by
    intro ha
    have hh:point 1=(0:Plane):=by ext<;>simp [point]
    rw [ha,hh] at hu
    rw [←hu,(a.mark t).2.2] at hd
    exact h.pos.not_gt hd
  exact hu ▸ h.outer_rate hw ht hr hw' hne
theorem from_seen (hw:a.w<1) (ht:t∈h.route.seen):a.Supported:=by
  have hh:0<t:=by obtain ⟨_,_,hg⟩:=ht;exact hg.ht.1
  exact ⟨h,h.supported_of ht (fun r hr=>⟨Upper,upper_closed,h.road hw (hh.le.trans hr.1),.of_forall h.fits⟩)⟩
theorem weak_seen (hf:Hopf.first (a.F 0) 0<0):h.route.seen.Nonempty:=by
  obtain ⟨R,hR,hl⟩:=Hopf.cubic (a.mark 0).1 (a.mark 0).2.1 (h.pos.trans_eq (a.mark 0).2.2.symm) hf.ne
  let w:=fun t:ℝ=>(a.F t,(0:Plane))
  have hc:Continuous w:=a.continuous.prodMk continuous_const
  have he:Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (w 0)):=(hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 a.cap from Ioo_mem_nhdsGT h.size).and
    (he.eventually (hl 1 zero_lt_one))).exists
  have hd:tr (a.F t) 0*Hopf.first (a.F 0) 0<0:=by rw [(a.mark t).2.1];exact mul_neg_of_pos_of_neg ht.1 hf
  obtain ⟨G,hG,_⟩:=(hh (a.mark t).1).2 hd
  obtain ⟨x,hx⟩:=h.route.crossing ht hG.1.1.1 hG.1.2.2
  exact ⟨t,x,G,hx⟩
theorem split_supported (ha:a.Split) (hf:Hopf.first (a.F 0) 0<0):a.Supported:=by
  obtain ⟨t,ht⟩:=h.weak_seen hf
  exact h.from_seen ha.2.2 ht
end Valid
end Sheet

end Chambers.Sct.Inlet
